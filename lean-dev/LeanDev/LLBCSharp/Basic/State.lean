/-
  Unified Execution State (`State`) and Environment/Abstraction Operations for LLBC, LLBC+, and LLBC#
  (Figure 35 of arXiv:2404.02680).
-/
import LeanDev.LLBCSharp.Basic.Val

namespace LeanDev.LLBCSharp

/-- Finite map container from `Ident` to values `V` (instance of `Iris.Std.LawfulFiniteMap`). -/
abbrev StateF := fun V => Std.ExtTreeMap Ident V compare

/-- Variable/anonymous environment map `id ⇀_fin v`. -/
abbrev Env := StateF Val

/-- Unified state `Ω = { env : id ⇀_fin v, abs : List RegionAbs }` (Figure 35 of arXiv:2404.02680).
    When `Ω.abs = []` and all bound values satisfy `Val.isConcrete`, `Ω` is a pure concrete `LLBC` state. -/
structure State where
  env : Env
  abs : List RegionAbs := []

/-- Lookup identifier `id` in the variable environment of state `Ω`. -/
def State.get? (Ω : State) (id : Ident) : Option Val :=
  Iris.Std.PartialMap.get? (M := StateF) Ω.env id

instance : CoeFun State (fun _ => Ident → Option Val) where
  coe := State.get?

namespace State

/-- Extensionality of states: two states are equal iff they agree on all environment identifiers
    and have the same list of region abstractions. -/
@[ext]
theorem ext {Ω₁ Ω₂ : State} (henv : ∀ id, Ω₁ id = Ω₂ id) (habs : Ω₁.abs = Ω₂.abs) : Ω₁ = Ω₂ := by
  cases Ω₁; cases Ω₂
  congr
  exact Iris.Std.LawfulPartialMap.equiv_iff_eq (M := StateF).mp henv

/-- Empty state (empty environment and no region abstractions). -/
def empty : State :=
  { env := Iris.Std.PartialMap.empty (M := StateF), abs := [] }

/-- Update environment binding `Ω[id ↦ w]`. -/
def set (Ω : State) (id : Ident) (w : Val) : State :=
  { Ω with env := Iris.Std.PartialMap.insert (M := StateF) Ω.env id w }

/-- Remove environment binding `Ω \ {id}`. -/
def erase (Ω : State) (id : Ident) : State :=
  { Ω with env := Iris.Std.PartialMap.delete (M := StateF) Ω.env id }

/-- Append a region abstraction `A` to `Ω.abs`. -/
def pushAbs (Ω : State) (A : RegionAbs) : State :=
  { Ω with abs := Ω.abs ++ [A] }

/-- Append a list of region abstractions `As` to `Ω.abs`. -/
def pushAbsList (Ω : State) (As : List RegionAbs) : State :=
  { Ω with abs := Ω.abs ++ As }

/-- Look up a region abstraction by `absId` in `Ω.abs`. -/
def findAbs? (Ω : State) (absId : AbsId) : Option RegionAbs :=
  Ω.abs.find? (fun A => A.absId == absId)

/-- Lookup expected `childOutTys` schema for `absId` in `Ω.abs` (`[]` if absent). -/
def childTysOf (Ω : State) (absId : AbsId) : List LeanDev.LLBC.DataTy :=
  match Ω.findAbs? absId with
  | some A => A.childOutTys
  | none => []

/-- Look up per-edge child residual output data types from producer `prodId` to consumer `consId`. -/
def edgeChildTysOf (Ω : State) (prodId consId : AbsId) : List LeanDev.LLBC.DataTy :=
  match Ω.findAbs? prodId with
  | some A => A.edgeOutTysFor consId
  | none => []

/-- Remove region abstraction `absId` from `Ω.abs`. -/
def removeAbs (Ω : State) (absId : AbsId) : State :=
  { Ω with abs := Ω.abs.filter (fun A => A.absId != absId) }

/-- Replace the value list of region abstraction `absId` with `vals'`. -/
def updateAbsVals (Ω : State) (absId : AbsId) (vals' : List Val) : State :=
  { Ω with abs := Ω.abs.map (fun A => if A.absId == absId then { A with vals := vals' } else A) }

/-- Replace the projector list of region abstraction `absId` with `projs'`. -/
def updateAbsProjs (Ω : State) (absId : AbsId) (projs' : List AbsProj) : State :=
  { Ω with abs := Ω.abs.map (fun A => if A.absId == absId then { A with projs := projs' } else A) }

/-- Replace both values and projectors of region abstraction `absId`. -/
def updateAbs (Ω : State) (absId : AbsId) (vals' : List Val) (projs' : List AbsProj) : State :=
  { Ω with abs := Ω.abs.map (fun A => if A.absId == absId then { A with vals := vals', projs := projs' } else A) }

/-- Update `noPureShr` on abstraction `absId` in `Ω`. -/
def updateAbsNoPureShr (Ω : State) (absId : AbsId) (b : Bool) : State :=
  { Ω with abs := Ω.abs.map (fun A => if A.absId == absId then { A with noPureShr := b } else A) }

/-- Remove `aid` from `waitsOn` of every region abstraction in `Ω.abs`. -/
def removeWaitsOnAll (Ω : State) (aid : AbsId) : State :=
  { Ω with abs := Ω.abs.map (RegionAbs.removeWaitsOn aid) }

/-- Rewrite `a_old` to `a_new` in `waitsOn` of every region abstraction in `Ω.abs`. -/
def rewriteWaitsOnAll (Ω : State) (a_new a_old : AbsId) : State :=
  { Ω with abs := Ω.abs.map (RegionAbs.rewriteWaitsOn a_new a_old) }

/-- Bounded-fuel reachability in the `waitsOn` graph over `abs`. -/
def waitsReachableAux (abs : List RegionAbs) : Nat → AbsId → AbsId → Bool
  | 0, _, _ => Bool.false
  | fuel + 1, src, dst =>
    match abs.find? (fun C => C.absId == src) with
    | some C => C.waitsOn.contains dst || C.waitsOn.any (fun w => waitsReachableAux abs fuel w dst)
    | none => Bool.false

/-- Whether `dst` is reachable from `src` along one or more `waitsOn` edges in `Ω.abs`. -/
def waitsReachable (Ω : State) (src dst : AbsId) : Bool :=
  waitsReachableAux Ω.abs Ω.abs.length src dst

/-- Pointwise loan identifier substitution `[ℓ_new / ℓ_old] Ω`. -/
def substLoan (Ω : State) (ℓ_new ℓ_old : Loan) : State :=
  { env := Iris.Std.PartialMap.map (M := StateF) (Val.substLoan ℓ_new ℓ_old) Ω.env
    abs := Ω.abs.map (RegionAbs.substLoan ℓ_new ℓ_old) }

/-- Pointwise symbolic value substitution `[w / σ] Ω`. -/
def substSym (Ω : State) (σ : SymId) (w : Val) : State :=
  { env := Iris.Std.PartialMap.map (M := StateF) (Val.substSym σ w) Ω.env
    abs := Ω.abs.map (RegionAbs.substSym σ w) }

/-- α-rename borrow-bearing symbolic value `σ_old` to `σ_new` across `env` (`symB`) and `abs` (`projs`). -/
def substSymB (Ω : State) (σ_new σ_old : SymId) : State :=
  { env := Iris.Std.PartialMap.map (M := StateF) (Val.substSymB σ_new σ_old) Ω.env
    abs := Ω.abs.map (RegionAbs.substSymB σ_new σ_old) }

@[simp]
theorem get?_empty_env (id : Ident) :
    Iris.Std.PartialMap.get? (M := StateF) (Iris.Std.PartialMap.empty (M := StateF) (V := Val)) id = none :=
  Iris.Std.LawfulPartialMap.get?_empty (M := StateF) id

@[simp]
theorem empty_apply (id : Ident) : State.empty id = none :=
  get?_empty_env id

@[simp]
theorem empty_abs : State.empty.abs = [] := rfl

@[simp]
theorem set_abs (Ω : State) (id : Ident) (w : Val) : (Ω.set id w).abs = Ω.abs := rfl

@[simp]
theorem erase_abs (Ω : State) (id : Ident) : (Ω.erase id).abs = Ω.abs := rfl

@[simp]
theorem pushAbs_apply (Ω : State) (A : RegionAbs) (id : Ident) : (Ω.pushAbs A) id = Ω id := rfl

@[simp]
theorem pushAbsList_apply (Ω : State) (As : List RegionAbs) (id : Ident) :
    (Ω.pushAbsList As) id = Ω id := rfl

@[simp]
theorem removeAbs_apply (Ω : State) (absId : AbsId) (id : Ident) :
    (Ω.removeAbs absId) id = Ω id := rfl

@[simp]
theorem updateAbsVals_apply (Ω : State) (absId : AbsId) (vals' : List Val) (id : Ident) :
    (Ω.updateAbsVals absId vals') id = Ω id := rfl

@[simp]
theorem updateAbsProjs_apply (Ω : State) (absId : AbsId) (projs' : List AbsProj) (id : Ident) :
    (Ω.updateAbsProjs absId projs') id = Ω id := rfl

@[simp]
theorem updateAbs_apply (Ω : State) (absId : AbsId) (vals' : List Val) (projs' : List AbsProj) (id : Ident) :
    (Ω.updateAbs absId vals' projs') id = Ω id := rfl

@[simp]
theorem updateAbsNoPureShr_apply (Ω : State) (absId : AbsId) (b : Bool) (id : Ident) :
    (Ω.updateAbsNoPureShr absId b) id = Ω id := rfl

@[simp]
theorem removeWaitsOnAll_apply (Ω : State) (aid : AbsId) (id : Ident) :
    (Ω.removeWaitsOnAll aid) id = Ω id := rfl

@[simp]
theorem rewriteWaitsOnAll_apply (Ω : State) (a_new a_old : AbsId) (id : Ident) :
    (Ω.rewriteWaitsOnAll a_new a_old) id = Ω id := rfl

@[simp]
theorem set_removeWaitsOnAll (Ω : State) (id : Ident) (w : Val) (aid : AbsId) :
    (Ω.removeWaitsOnAll aid).set id w = (Ω.set id w).removeWaitsOnAll aid := rfl

@[simp]
theorem set_rewriteWaitsOnAll (Ω : State) (id : Ident) (w : Val) (a_new a_old : AbsId) :
    (Ω.rewriteWaitsOnAll a_new a_old).set id w = (Ω.set id w).rewriteWaitsOnAll a_new a_old := rfl

@[simp]
theorem removeWaitsOnAll_abs_map_absId (Ω : State) (aid : AbsId) :
    (Ω.removeWaitsOnAll aid).abs.map RegionAbs.absId = Ω.abs.map RegionAbs.absId := by
  simp [removeWaitsOnAll, List.map_map, Function.comp_def]

@[simp]
theorem rewriteWaitsOnAll_abs_map_absId (Ω : State) (a_new a_old : AbsId) :
    (Ω.rewriteWaitsOnAll a_new a_old).abs.map RegionAbs.absId = Ω.abs.map RegionAbs.absId := by
  simp [rewriteWaitsOnAll, List.map_map, Function.comp_def]

theorem findAbs?_removeWaitsOnAll (Ω : State) (aid a : AbsId) :
    (Ω.removeWaitsOnAll aid).findAbs? a = (Ω.findAbs? a).map (RegionAbs.removeWaitsOn aid) := by
  simp [removeWaitsOnAll, findAbs?, List.find?_map, Function.comp_def]

theorem findAbs?_rewriteWaitsOnAll (Ω : State) (a_new a_old a : AbsId) :
    (Ω.rewriteWaitsOnAll a_new a_old).findAbs? a =
      (Ω.findAbs? a).map (RegionAbs.rewriteWaitsOn a_new a_old) := by
  simp [rewriteWaitsOnAll, findAbs?, List.find?_map, Function.comp_def]

@[simp]
theorem set_apply (Ω : State) (id id' : Ident) (w : Val) :
    (Ω.set id w) id' = if id' == id then some w else Ω id' := by
  change Iris.Std.PartialMap.get? (M := StateF) (Iris.Std.PartialMap.insert (M := StateF) Ω.env id w) id' = _
  rw [Iris.Std.LawfulPartialMap.get?_insert (M := StateF)]
  by_cases h : id = id'
  · subst h; simp
  · have h' : (id' == id) = Bool.false := beq_false_of_ne (Ne.symm h)
    simp [h, h', State.get?]

@[simp]
theorem erase_apply (Ω : State) (id id' : Ident) :
    (Ω.erase id) id' = if id' == id then none else Ω id' := by
  change Iris.Std.PartialMap.get? (M := StateF) (Iris.Std.PartialMap.delete (M := StateF) Ω.env id) id' = _
  rw [Iris.Std.LawfulPartialMap.get?_delete (M := StateF)]
  by_cases h : id = id'
  · subst h; simp
  · have h' : (id' == id) = Bool.false := beq_false_of_ne (Ne.symm h)
    simp [h, h', State.get?]

@[simp]
theorem substLoan_apply (Ω : State) (ℓ_new ℓ_old : Loan) (id : Ident) :
    (Ω.substLoan ℓ_new ℓ_old) id = (Ω id).map (Val.substLoan ℓ_new ℓ_old) :=
  Iris.Std.LawfulPartialMap.get?_map (M := StateF)

@[simp]
theorem substSym_apply (Ω : State) (σ : SymId) (w : Val) (id : Ident) :
    (Ω.substSym σ w) id = (Ω id).map (Val.substSym σ w) :=
  Iris.Std.LawfulPartialMap.get?_map (M := StateF)

@[simp]
theorem substSymB_apply (Ω : State) (σ_new σ_old : SymId) (id : Ident) :
    (Ω.substSymB σ_new σ_old) id = (Ω id).map (Val.substSymB σ_new σ_old) :=
  Iris.Std.LawfulPartialMap.get?_map (M := StateF)

/-- Whether loan `ℓ` appears in any pending projector of `Ω.abs`. -/
def containsProjsLoan (Ω : State) (ℓ : Loan) : Prop :=
  ∃ A ∈ Ω.abs, A.containsProjsLoan ℓ = Bool.true

/-- Variable `x` is in the domain of `Ω` (`x ∈ dom(Ω)`). -/
def inDom (Ω : State) (x : Var) : Prop :=
  (Ω (.var x)).isSome

/-- Loan identifier `ℓ` appears anywhere in `Ω` (in `env` or in `abs`). -/
def containsLoan (Ω : State) (ℓ : Loan) : Prop :=
  (∃ id v, Ω id = some v ∧ v.containsLoan ℓ) ∨
  (∃ A ∈ Ω.abs, A.containsLoan ℓ)

/-- Loan/borrow identifier `ℓ` is fresh in state `Ω` (`ℓ ∉ Ω`):
    `ℓ` appears neither as a loan (`loanMut`, `loanShr`), nor as a borrow (`borrowMut`, `borrowShr`, `borrowRes`),
    neither in the environment (`env`) nor in any region abstraction (`abs`) (`¬ Ω.containsLoan ℓ`). -/
def FreshLoan (Ω : State) (ℓ : Loan) : Prop :=
  ¬ Ω.containsLoan ℓ

/-- Whether `borrow^{s,r} ℓ` appears anywhere in `Ω` (in `env` or in `abs`). -/
def containsBorrowShrRes (Ω : State) (ℓ : Loan) : Prop :=
  (∃ id v, Ω id = some v ∧ v.containsBorrowShrRes ℓ) ∨
  (∃ A ∈ Ω.abs, A.containsBorrowShrRes ℓ)

/-- Whether `borrow^r ℓ` (reserved borrow only) appears anywhere in `Ω` (in `env` or in `abs`). -/
def containsBorrowRes (Ω : State) (ℓ : Loan) : Prop :=
  (∃ id v, Ω id = some v ∧ v.containsBorrowRes ℓ) ∨
  (∃ A ∈ Ω.abs, A.containsBorrowRes ℓ)

theorem containsBorrowShrRes_of_containsBorrowRes {Ω : State} {ℓ : Loan}
    (h : Ω.containsBorrowRes ℓ) : Ω.containsBorrowShrRes ℓ := by
  rcases h with ⟨id, v, hid, hv⟩ | ⟨A, hA, hAbr⟩
  · exact Or.inl ⟨id, v, hid, Val.containsBorrowShrRes_of_containsBorrowRes hv⟩
  · exact Or.inr ⟨A, hA, RegionAbs.containsBorrowShrRes_of_containsBorrowRes hAbr⟩

theorem containsLoan_of_containsBorrowRes {Ω : State} {ℓ : Loan}
    (h : Ω.containsBorrowRes ℓ) : Ω.containsLoan ℓ := by
  rcases h with ⟨id, v, hid, hv⟩ | ⟨A, hA, hAbr⟩
  · exact Or.inl ⟨id, v, hid, Val.containsBorrowRes_imp_containsLoan hv⟩
  · exact Or.inr ⟨A, hA, RegionAbs.containsLoan_of_containsBorrowRes hAbr⟩

/-- Whether `loan^s ℓ _` appears anywhere in `Ω` (in `env` or in `abs`). -/
def containsLoanShr (Ω : State) (ℓ : Loan) : Prop :=
  (∃ id v, Ω id = some v ∧ v.containsLoanShr ℓ) ∨
  (∃ A ∈ Ω.abs, A.containsLoanShr ℓ)

theorem containsLoan_of_containsLoanShr {Ω : State} {ℓ : Loan}
    (h : Ω.containsLoanShr ℓ) : Ω.containsLoan ℓ := by
  rcases h with ⟨id, v, hid, hv⟩ | ⟨A, hA, hAls⟩
  · exact Or.inl ⟨id, v, hid, Val.containsLoan_of_containsLoanShr hv⟩
  · exact Or.inr ⟨A, hA, RegionAbs.containsLoan_of_containsLoanShr hAls⟩

theorem not_containsLoanShr_of_freshLoan {Ω : State} {ℓ : Loan}
    (hfresh : Ω.FreshLoan ℓ) : ¬ Ω.containsLoanShr ℓ :=
  fun h => hfresh (containsLoan_of_containsLoanShr h)

/-- Whether symbolic value `σ` appears anywhere in `Ω` (in `env` or in `abs`). -/
def containsSym (Ω : State) (σ : SymId) : Prop :=
  (∃ id v, Ω id = some v ∧ v.containsSym σ) ∨
  (∃ A ∈ Ω.abs, A.containsSym σ)

/-- Symbolic value identifier `σ` is fresh in `Ω` (`σ ∉ Ω`). -/
def FreshSym (Ω : State) (σ : SymId) : Prop :=
  ¬ Ω.containsSym σ

/-- Whether borrow-bearing symbolic value `.symB σ _` occurs inside `v`. -/
def valContainsSymB (σ : SymId) : Val → Bool
  | .symB σ' _ => σ == σ'
  | .pair v₀ v₁ => valContainsSymB σ v₀ || valContainsSymB σ v₁
  | .left v _ | .right v _ | .loanShr _ v | .borrowMut _ v => valContainsSymB σ v
  | _ => Bool.false

/-- Whether `.symB σ _` appears in `Ω.env` or any `A.vals` (ignoring `A.projs`),
    matching `IrisWP.stateValSymBs`. -/
def containsSymBInVals (Ω : State) (σ : SymId) : Prop :=
  (∃ id v, Ω id = some v ∧ valContainsSymB σ v = Bool.true) ∨
  (∃ A ∈ Ω.abs, A.vals.any (fun v => valContainsSymB σ v) = Bool.true)

/-- Computable check for `State.containsSymBInVals`. -/
def hasSymBInVals (Ω : State) (σ : SymId) : Bool :=
  (Iris.Std.FiniteMap.toList (M := StateF) Ω.env).any (fun p => valContainsSymB σ p.2) ||
  Ω.abs.any (fun A => A.vals.any (fun v => valContainsSymB σ v))

theorem hasSymBInVals_iff_containsSymBInVals {Ω : State} {σ : SymId} :
    Ω.hasSymBInVals σ = Bool.true ↔ Ω.containsSymBInVals σ := by
  simp only [hasSymBInVals, containsSymBInVals, Bool.or_eq_true, List.any_eq_true]
  constructor
  · rintro (⟨⟨id, v⟩, hmem, hsym⟩ | ⟨A, hA, hvals⟩)
    · have hget : Ω id = some v :=
        (Iris.Std.LawfulFiniteMap.toList_get (M := StateF) (m := Ω.env) (k := id) (v := v)).mp hmem
      exact Or.inl ⟨id, v, hget, hsym⟩
    · exact Or.inr ⟨A, hA, by simpa [List.any_eq_true] using hvals⟩
  · rintro (⟨id, v, hget, hsym⟩ | ⟨A, hA, hvals⟩)
    · have hmem :=
        (Iris.Std.LawfulFiniteMap.toList_get (M := StateF) (m := Ω.env) (k := id) (v := v)).mpr hget
      exact Or.inl ⟨⟨id, v⟩, hmem, hsym⟩
    · exact Or.inr ⟨A, hA, by simpa [List.any_eq_true] using hvals⟩

instance instDecidableContainsSymBInVals (Ω : State) (σ : SymId) :
    Decidable (Ω.containsSymBInVals σ) :=
  decidable_of_iff (Ω.hasSymBInVals σ = Bool.true) hasSymBInVals_iff_containsSymBInVals

theorem containsSym_of_valContainsSymB {v : Val} {σ : SymId}
    (h : valContainsSymB σ v = Bool.true) : v.containsSym σ = Bool.true := by
  induction v with
  | symB _ _ => exact h
  | pair _ _ ih₀ ih₁ =>
    simp only [valContainsSymB, Bool.or_eq_true] at h
    simp only [Val.containsSym, Bool.or_eq_true]
    exact h.imp ih₀ ih₁
  | left _ _ ih | right _ _ ih | loanShr _ _ ih | borrowMut _ _ ih => exact ih h
  | lit _ | rawPtr _ _ _ | bot _ | loanMut _ _ | borrowShr _ _ | borrowRes _ _
  | sym _ _ | ignored _ => cases h

theorem valContainsSymB_of_containsSym_false {v : Val} {σ : SymId}
    (h : v.containsSym σ = Bool.false) : valContainsSymB σ v = Bool.false := by
  cases hc : valContainsSymB σ v
  · rfl
  · have ht := containsSym_of_valContainsSymB hc
    rw [h] at ht
    cases ht

theorem not_containsSymBInVals_of_freshSym {Ω : State} {σ : SymId}
    (hfresh : Ω.FreshSym σ) : ¬ Ω.containsSymBInVals σ := by
  intro hc
  apply hfresh
  rcases hc with ⟨id, v, hid, hv⟩ | ⟨A, hA, hvals⟩
  · exact Or.inl ⟨id, v, hid, containsSym_of_valContainsSymB hv⟩
  · simp only [List.any_eq_true] at hvals
    obtain ⟨v, hv_mem, hv_sym⟩ := hvals
    refine Or.inr ⟨A, hA, ?_⟩
    simp only [RegionAbs.containsSym, RegionAbs.containsValsSym, Bool.or_eq_true, List.any_eq_true]
    exact Or.inl ⟨v, hv_mem, containsSym_of_valContainsSymB hv_sym⟩

@[simp]
theorem containsSymBInVals_updateAbsProjs (Ω : State) (absId : AbsId)
    (ps : List AbsProj) (σ : SymId) :
    (Ω.updateAbsProjs absId ps).containsSymBInVals σ ↔ Ω.containsSymBInVals σ := by
  simp only [containsSymBInVals, updateAbsProjs, State.get?, List.mem_map]
  constructor
  · rintro (h | ⟨A', ⟨A, hA, hEq⟩, hvals⟩)
    · exact Or.inl h
    · refine Or.inr ⟨A, hA, ?_⟩
      split at hEq <;> subst hEq <;> exact hvals
  · rintro (h | ⟨A, hA, hvals⟩)
    · exact Or.inl h
    · refine Or.inr ⟨_, ⟨A, hA, rfl⟩, ?_⟩
      split <;> exact hvals

/-- Whether region abstraction identifier `absId` appears in `Ω.abs`. -/
def containsAbsId (Ω : State) (absId : AbsId) : Prop :=
  ∃ A ∈ Ω.abs, A.absId = absId

/-- Region abstraction identifier `absId` is fresh in `Ω` (`absId ∉ Ω`). -/
def FreshAbsId (Ω : State) (absId : AbsId) : Prop :=
  ¬ Ω.containsAbsId absId

/-- At most one region abstraction in `Ω.abs` has identifier `absId`. -/
def UniqueAbsAt (Ω : State) (absId : AbsId) : Prop :=
  Ω.abs.countP (fun B => B.absId == absId) ≤ 1

instance instDecidableUniqueAbsAt (Ω : State) (absId : AbsId) : Decidable (Ω.UniqueAbsAt absId) :=
  inferInstanceAs (Decidable (Ω.abs.countP (fun B => B.absId == absId) ≤ 1))

/-- Whether `loan^m ℓ _` appears anywhere in `Ω` (in `env` or in `abs`). -/
def containsLoanMut (Ω : State) (ℓ : Loan) : Prop :=
  (∃ id v, Ω id = some v ∧ v.containsLoanMut ℓ) ∨
  (∃ A ∈ Ω.abs, A.containsLoanMut ℓ)

theorem containsLoan_of_containsLoanMut {Ω : State} {ℓ : Loan}
    (h : Ω.containsLoanMut ℓ) : Ω.containsLoan ℓ := by
  rcases h with ⟨id, v, hid, hv⟩ | ⟨A, hA, hAlm⟩
  · exact Or.inl ⟨id, v, hid, Val.containsLoan_of_containsLoanMut hv⟩
  · exact Or.inr ⟨A, hA, RegionAbs.containsLoan_of_containsLoanMut hAlm⟩

/-- Whether `borrow^m ℓ _` appears anywhere in `Ω` (in `env` or in `abs`). -/
def containsBorrowMut (Ω : State) (ℓ : Loan) : Prop :=
  (∃ id v, Ω id = some v ∧ v.containsBorrowMut ℓ) ∨
  (∃ A ∈ Ω.abs, A.containsBorrowMut ℓ)

theorem containsLoan_of_containsBorrowMut {Ω : State} {ℓ : Loan}
    (h : Ω.containsBorrowMut ℓ) : Ω.containsLoan ℓ := by
  rcases h with ⟨id, v, hid, hv⟩ | ⟨A, hA, hAbm⟩
  · exact Or.inl ⟨id, v, hid, Val.containsLoan_of_containsBorrowMut hv⟩
  · exact Or.inr ⟨A, hA, RegionAbs.containsLoan_of_containsBorrowMut hAbm⟩

/-- Total number of `borrow^m ℓ _` occurrences across all region abstractions in `Ω.abs`. -/
def absCountBorrowMut (Ω : State) (ℓ : Loan) : Nat :=
  (Ω.abs.map (RegionAbs.countBorrowMut ℓ)).sum

/-- At most one `borrow^m ℓ _` occurs anywhere in `Ω` (across `Ω.env` and `Ω.abs`). -/
def AtMostOneBorrowMut (Ω : State) (ℓ : Loan) : Prop :=
  (∀ id v, Ω id = some v → v.countBorrowMut ℓ ≤ 1) ∧
  (∀ id₁ id₂ v₁ v₂, id₁ ≠ id₂ → Ω id₁ = some v₁ → Ω id₂ = some v₂ →
    v₁.containsBorrowMut ℓ = Bool.true → v₂.containsBorrowMut ℓ = Bool.false) ∧
  Ω.absCountBorrowMut ℓ ≤ 1 ∧
  ¬ ((∃ id v, Ω id = some v ∧ v.containsBorrowMut ℓ = Bool.true) ∧ 1 ≤ Ω.absCountBorrowMut ℓ)

/-- Loan `ℓ` is owned by `Ω` as either a well-formed mutable loan (with at most one mutable borrow
    and no shared loans/borrows) or a shared loan (with no mutable loans/borrows). -/
def ValidSubstLoan (Ω : State) (ℓ : Loan) : Prop :=
  (Ω.containsLoanMut ℓ ∧ Ω.AtMostOneBorrowMut ℓ ∧
    ¬ Ω.containsLoanShr ℓ ∧ ¬ Ω.containsBorrowShrRes ℓ) ∨
  (Ω.containsLoanShr ℓ ∧ ¬ Ω.containsLoanMut ℓ ∧ ¬ Ω.containsBorrowMut ℓ)

theorem containsLoan_of_validSubstLoan {Ω : State} {ℓ : Loan}
    (h : Ω.ValidSubstLoan ℓ) : Ω.containsLoan ℓ := by
  rcases h with ⟨hlm, _⟩ | ⟨hls, _⟩
  · exact containsLoan_of_containsLoanMut hlm
  · exact containsLoan_of_containsLoanShr hls

end State

namespace State

theorem set_self (Ω : State) (id : Ident) (w : Val) :
    (Ω.set id w) id = some w := by
  simp

theorem set_ne (Ω : State) {id id' : Ident} (w : Val) (hne : id' ≠ id) :
    (Ω.set id w) id' = Ω id' := by
  simp [hne]

@[simp]
theorem findAbs?_set (Ω : State) (id : Ident) (w : Val) (absId : AbsId) :
    (Ω.set id w).findAbs? absId = Ω.findAbs? absId := rfl

@[simp]
theorem set_updateAbsVals (Ω : State) (id : Ident) (w : Val) (absId : AbsId) (vals' : List Val) :
    (Ω.updateAbsVals absId vals').set id w = (Ω.set id w).updateAbsVals absId vals' := rfl

@[simp]
theorem set_updateAbsProjs (Ω : State) (id : Ident) (w : Val) (absId : AbsId) (projs' : List AbsProj) :
    (Ω.updateAbsProjs absId projs').set id w = (Ω.set id w).updateAbsProjs absId projs' := rfl

@[simp]
theorem set_updateAbs (Ω : State) (id : Ident) (w : Val) (absId : AbsId)
    (vals' : List Val) (projs' : List AbsProj) :
    (Ω.updateAbs absId vals' projs').set id w = (Ω.set id w).updateAbs absId vals' projs' := rfl

@[simp]
theorem set_updateAbsNoPureShr (Ω : State) (id : Ident) (w : Val) (absId : AbsId) (b : Bool) :
    (Ω.updateAbsNoPureShr absId b).set id w = (Ω.set id w).updateAbsNoPureShr absId b := rfl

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

theorem updateAbsProjs_updateAbsProjs (Ω : State) (absId : AbsId) (projs₁ projs₂ : List AbsProj) :
    (Ω.updateAbsProjs absId projs₁).updateAbsProjs absId projs₂ = Ω.updateAbsProjs absId projs₂ := by
  cases Ω with
  | mk env abs =>
    simp only [updateAbsProjs, mk.injEq, true_and]
    induction abs with
    | nil => rfl
    | cons A As ih =>
      simp only [List.map_cons, List.cons.injEq]
      refine ⟨?_, ih⟩
      by_cases h : A.absId == absId <;> simp [h]

theorem updateAbsProjs_comm (Ω : State) {absId₁ absId₂ : AbsId} (hne : absId₁ ≠ absId₂)
    (projs₁ projs₂ : List AbsProj) :
    (Ω.updateAbsProjs absId₁ projs₁).updateAbsProjs absId₂ projs₂ =
      (Ω.updateAbsProjs absId₂ projs₂).updateAbsProjs absId₁ projs₁ := by
  cases Ω with
  | mk env abs =>
    simp only [updateAbsProjs, mk.injEq, true_and]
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

theorem findAbs?_updateAbsProjs_self {Ω : State} {absId : AbsId} {A : RegionAbs}
    (hA : Ω.findAbs? absId = some A) (projs' : List AbsProj) :
    (Ω.updateAbsProjs absId projs').findAbs? absId = some { A with projs := projs' } := by
  cases Ω with
  | mk env abs =>
    simp only [findAbs?, updateAbsProjs] at hA ⊢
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

theorem findAbs?_updateAbsProjs_ne (Ω : State) {absId absId' : AbsId}
    (hne : absId' ≠ absId) (projs' : List AbsProj) :
    (Ω.updateAbsProjs absId projs').findAbs? absId' = Ω.findAbs? absId' := by
  cases Ω with
  | mk env abs =>
    simp only [findAbs?, updateAbsProjs]
    induction abs with
    | nil => rfl
    | cons B Bs ih =>
      simp only [List.map_cons, List.find?_cons]
      cases h : B.absId == absId
      · simp only [Bool.false_eq_true, ↓reduceIte, ih]
      · have hEq : B.absId = absId := eq_of_beq h
        have h' : (B.absId == absId') = Bool.false := beq_false_of_ne (hEq ▸ Ne.symm hne)
        simp only [↓reduceIte, h', ih]

theorem findAbs?_updateAbs_self {Ω : State} {absId : AbsId} {A : RegionAbs}
    (hA : Ω.findAbs? absId = some A) (vals' : List Val) (projs' : List AbsProj) :
    (Ω.updateAbs absId vals' projs').findAbs? absId = some { A with vals := vals', projs := projs' } := by
  cases Ω with
  | mk env abs =>
    simp only [findAbs?, updateAbs] at hA ⊢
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

theorem findAbs?_updateAbs_ne (Ω : State) {absId absId' : AbsId}
    (hne : absId' ≠ absId) (vals' : List Val) (projs' : List AbsProj) :
    (Ω.updateAbs absId vals' projs').findAbs? absId' = Ω.findAbs? absId' := by
  cases Ω with
  | mk env abs =>
    simp only [findAbs?, updateAbs]
    induction abs with
    | nil => rfl
    | cons B Bs ih =>
      simp only [List.map_cons, List.find?_cons]
      cases h : B.absId == absId
      · simp only [Bool.false_eq_true, ↓reduceIte, ih]
      · have hEq : B.absId = absId := eq_of_beq h
        have h' : (B.absId == absId') = Bool.false := beq_false_of_ne (hEq ▸ Ne.symm hne)
        simp only [↓reduceIte, h', ih]

@[simp]
theorem findAbs?_updateAbsNoPureShr_self {Ω : State} {absId : AbsId} {A : RegionAbs}
    (hA : Ω.findAbs? absId = some A) (b : Bool) :
    (Ω.updateAbsNoPureShr absId b).findAbs? absId = some { A with noPureShr := b } := by
  cases Ω with
  | mk env abs =>
    simp only [findAbs?, updateAbsNoPureShr] at hA ⊢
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

@[simp]
theorem findAbs?_updateAbsNoPureShr_ne (Ω : State) {absId absId' : AbsId}
    (hne : absId' ≠ absId) (b : Bool) :
    (Ω.updateAbsNoPureShr absId b).findAbs? absId' = Ω.findAbs? absId' := by
  cases Ω with
  | mk env abs =>
    simp only [findAbs?, updateAbsNoPureShr]
    induction abs with
    | nil => rfl
    | cons B Bs ih =>
      simp only [List.map_cons, List.find?_cons]
      cases h : B.absId == absId
      · simp only [Bool.false_eq_true, ↓reduceIte, ih]
      · have hEq : B.absId = absId := eq_of_beq h
        have h' : (B.absId == absId') = Bool.false := beq_false_of_ne (hEq ▸ Ne.symm hne)
        simp only [↓reduceIte, h', ih]

end State

/-! ## Finite-Domain Freshness Existence (`FreshLoan`, `FreshSym`, `FreshAbsId`, `Unnamed`) -/

private def listMaxUnnamed : List (Ident × Val) → Nat
  | [] => 0
  | (.unnamed u, _) :: xs => max u (listMaxUnnamed xs)
  | (.var _, _) :: xs => listMaxUnnamed xs

private theorem le_listMaxUnnamed {xs : List (Ident × Val)} {u : Unnamed} {v : Val}
    (hmem : (Ident.unnamed u, v) ∈ xs) :
    u ≤ listMaxUnnamed xs := by
  induction xs with
  | nil => nomatch hmem
  | cons hd tl ih =>
    rcases hd with ⟨id, v'⟩
    cases id with
    | unnamed u' =>
      rcases List.mem_cons.mp hmem with hhd | htl
      · cases hhd; exact Nat.le_max_left _ _
      · exact Nat.le_trans (ih htl) (Nat.le_max_right _ _)
    | var x' =>
      rcases List.mem_cons.mp hmem with hhd | htl
      · nomatch hhd
      · exact ih htl

/-- Maximum anonymous variable index occurring in `Ω.env` (or `0` if none). -/
def State.maxUnnamed (Ω : State) : Nat :=
  listMaxUnnamed (Iris.Std.FiniteMap.toList (M := StateF) Ω.env)

theorem State.unnamed_eq_none_of_maxUnnamed_lt {Ω : State} {u : Unnamed}
    (h : Ω.maxUnnamed < u) :
    Ω (.unnamed u) = none := by
  cases hget : Ω (.unnamed u) with
  | none => rfl
  | some v =>
    have hmem : (Ident.unnamed u, v) ∈ Iris.Std.FiniteMap.toList (M := StateF) Ω.env :=
      (Iris.Std.LawfulFiniteMap.toList_get (M := StateF) (m := Ω.env) (k := .unnamed u) (v := v)).mpr hget
    have hle : u ≤ Ω.maxUnnamed := le_listMaxUnnamed hmem
    exact False.elim (Nat.not_lt_of_ge hle h)

/-- For any `bound : Nat`, there exists a fresh anonymous variable `u > bound` with `Ω (.unnamed u) = none`. -/
theorem State.exists_fresh_unnamed_gt (Ω : State) (bound : Nat) :
    ∃ u : Unnamed, bound < u ∧ Ω (.unnamed u) = none :=
  ⟨max bound Ω.maxUnnamed + 1, by omega, Ω.unnamed_eq_none_of_maxUnnamed_lt (by omega)⟩

/-- There always exists a fresh anonymous variable `u : Unnamed` with `Ω (.unnamed u) = none`. -/
theorem State.exists_fresh_unnamed (Ω : State) :
    ∃ u : Unnamed, Ω (.unnamed u) = none := by
  obtain ⟨u, _, hu⟩ := Ω.exists_fresh_unnamed_gt 0
  exact ⟨u, hu⟩

/-! ## Additional Pure `State` and `RegionAbs` Helpers -/

theorem State.abs_map_absId_updateAbsVals (Ω : State) (absId : AbsId) (vals' : List Val) :
    (Ω.updateAbsVals absId vals').abs.map RegionAbs.absId = Ω.abs.map RegionAbs.absId := by
  simp only [State.updateAbsVals]
  generalize Ω.abs = As
  induction As with
  | nil => rfl
  | cons B Bs ih =>
    cases hB : B.absId == absId <;>
      simp only [List.map_cons, hB, Bool.false_eq_true, ↓reduceIte, ih]

theorem State.abs_map_absId_updateAbsProjs (Ω : State) (absId : AbsId) (projs' : List AbsProj) :
    (Ω.updateAbsProjs absId projs').abs.map RegionAbs.absId = Ω.abs.map RegionAbs.absId := by
  simp only [State.updateAbsProjs]
  generalize Ω.abs = As
  induction As with
  | nil => rfl
  | cons B Bs ih =>
    cases hB : B.absId == absId <;>
      simp only [List.map_cons, hB, Bool.false_eq_true, ↓reduceIte, ih]

theorem State.abs_map_absId_updateAbs (Ω : State) (absId : AbsId)
    (vals' : List Val) (projs' : List AbsProj) :
    (Ω.updateAbs absId vals' projs').abs.map RegionAbs.absId = Ω.abs.map RegionAbs.absId := by
  simp only [State.updateAbs]
  generalize Ω.abs = As
  induction As with
  | nil => rfl
  | cons B Bs ih =>
    cases hB : B.absId == absId <;>
      simp only [List.map_cons, hB, Bool.false_eq_true, ↓reduceIte, ih]

@[simp]
theorem State.abs_map_absId_updateAbsNoPureShr (Ω : State) (absId : AbsId) (b : Bool) :
    (Ω.updateAbsNoPureShr absId b).abs.map RegionAbs.absId = Ω.abs.map RegionAbs.absId := by
  simp only [State.updateAbsNoPureShr]
  generalize Ω.abs = As
  induction As with
  | nil => rfl
  | cons B Bs ih =>
    cases hB : B.absId == absId <;>
      simp only [List.map_cons, hB, Bool.false_eq_true, ↓reduceIte, ih]

@[simp]
theorem State.containsLoan_updateAbsNoPureShr (Ω : State) (absId : AbsId) (b : Bool) (ℓ : Loan) :
    (Ω.updateAbsNoPureShr absId b).containsLoan ℓ ↔ Ω.containsLoan ℓ := by
  simp only [State.containsLoan, State.updateAbsNoPureShr, List.mem_map]
  constructor
  · rintro (h | ⟨A', ⟨A, hA, hEq⟩, hc⟩)
    · exact Or.inl h
    · refine Or.inr ⟨A, hA, ?_⟩
      split at hEq <;> subst hEq <;> exact hc
  · rintro (h | ⟨A, hA, hc⟩)
    · exact Or.inl h
    · refine Or.inr ⟨_, ⟨A, hA, rfl⟩, ?_⟩
      split <;> exact hc

@[simp]
theorem State.containsSym_updateAbsNoPureShr (Ω : State) (absId : AbsId) (b : Bool) (σ : SymId) :
    (Ω.updateAbsNoPureShr absId b).containsSym σ ↔ Ω.containsSym σ := by
  simp only [State.containsSym, State.updateAbsNoPureShr, List.mem_map]
  constructor
  · rintro (h | ⟨A', ⟨A, hA, hEq⟩, hc⟩)
    · exact Or.inl h
    · refine Or.inr ⟨A, hA, ?_⟩
      split at hEq <;> subst hEq <;> exact hc
  · rintro (h | ⟨A, hA, hc⟩)
    · exact Or.inl h
    · refine Or.inr ⟨_, ⟨A, hA, rfl⟩, ?_⟩
      split <;> exact hc

theorem State.findAbs?_removeAbs_ne (Ω : State) {absId₁ absId₂ : AbsId}
    (hne : absId₁ ≠ absId₂) :
    (Ω.removeAbs absId₂).findAbs? absId₁ = Ω.findAbs? absId₁ := by
  cases Ω with
  | mk env abs =>
    simp only [State.removeAbs, State.findAbs?]
    induction abs with
    | nil => rfl
    | cons B Bs ih =>
      simp only [List.filter_cons, List.find?_cons]
      by_cases h₁ : B.absId == absId₁
      · have hEq : B.absId = absId₁ := eq_of_beq h₁
        have h₂ : (B.absId != absId₂) = Bool.true := by
          simp [bne_iff_ne, hEq, hne]
        simp [h₁, h₂]
      · by_cases h₂ : B.absId != absId₂ <;> simp [h₁, h₂, ih]

theorem State.FreshAbsId.of_abs_map_eq {Ω₁ Ω₂ : State} {a : AbsId}
    (heq : Ω₂.abs.map RegionAbs.absId = Ω₁.abs.map RegionAbs.absId)
    (hf : Ω₁.FreshAbsId a) : Ω₂.FreshAbsId a := by
  rintro ⟨B, hB, rfl⟩
  have hmem : B.absId ∈ Ω₂.abs.map RegionAbs.absId := List.mem_map.mpr ⟨B, hB, rfl⟩
  rw [heq] at hmem
  obtain ⟨C, hC, hEq⟩ := List.mem_map.mp hmem
  exact hf ⟨C, hC, hEq⟩

theorem State.containsLoan_iff_five (Ω : State) (ℓ : Loan) :
    Ω.containsLoan ℓ ↔
      Ω.containsLoanShr ℓ ∨ Ω.containsBorrowShrRes ℓ ∨ Ω.containsLoanMut ℓ ∨
        Ω.containsBorrowMut ℓ ∨ Ω.containsProjsLoan ℓ := by
  constructor
  · rintro (⟨id, u, hid, hc⟩ | ⟨A, hA, hc⟩)
    · rcases Val.containsLoan_iff_four.mp hc with h1 | h2 | h3 | h4
      · exact Or.inl (Or.inl ⟨id, u, hid, h1⟩)
      · exact Or.inr (Or.inl (Or.inl ⟨id, u, hid, h2⟩))
      · exact Or.inr (Or.inr (Or.inl (Or.inl ⟨id, u, hid, h3⟩)))
      · exact Or.inr (Or.inr (Or.inr (Or.inl (Or.inl ⟨id, u, hid, h4⟩))))
    · simp only [RegionAbs.containsLoan, RegionAbs.containsValsLoan, Bool.or_eq_true,
        List.any_eq_true] at hc
      rcases hc with ⟨u, hu, hc⟩ | hkp
      · rcases Val.containsLoan_iff_four.mp hc with h1 | h2 | h3 | h4
        · exact Or.inl (Or.inr ⟨A, hA, List.any_eq_true.mpr ⟨u, hu, h1⟩⟩)
        · exact Or.inr (Or.inl (Or.inr ⟨A, hA, List.any_eq_true.mpr ⟨u, hu, h2⟩⟩))
        · exact Or.inr (Or.inr (Or.inl (Or.inr ⟨A, hA, List.any_eq_true.mpr ⟨u, hu, h3⟩⟩)))
        · exact Or.inr (Or.inr (Or.inr (Or.inl (Or.inr ⟨A, hA, List.any_eq_true.mpr ⟨u, hu, h4⟩⟩))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨A, hA, hkp⟩)))
  · rintro (h1 | h2 | h3 | h4 | ⟨A, hA, hkp⟩)
    · exact State.containsLoan_of_containsLoanShr h1
    · rcases h2 with ⟨id, u, hid, hc⟩ | ⟨A, hA, hc⟩
      · exact Or.inl ⟨id, u, hid, Val.containsBorrowShrRes_imp_containsLoan hc⟩
      · simp only [RegionAbs.containsBorrowShrRes, List.any_eq_true] at hc
        obtain ⟨u, hu, hc⟩ := hc
        exact Or.inr ⟨A, hA, by
          simp only [RegionAbs.containsLoan, RegionAbs.containsValsLoan, Bool.or_eq_true,
            List.any_eq_true]
          exact Or.inl ⟨u, hu, Val.containsBorrowShrRes_imp_containsLoan hc⟩⟩
    · exact State.containsLoan_of_containsLoanMut h3
    · exact State.containsLoan_of_containsBorrowMut h4
    · exact Or.inr ⟨A, hA, by simp [RegionAbs.containsLoan, hkp]⟩

theorem State.containsLoan_iff_four_of_not_projs {Ω : State} {ℓ : Loan}
    (hno_kp : ¬ Ω.containsProjsLoan ℓ) :
    Ω.containsLoan ℓ ↔
      Ω.containsLoanShr ℓ ∨ Ω.containsBorrowShrRes ℓ ∨ Ω.containsLoanMut ℓ ∨ Ω.containsBorrowMut ℓ := by
  rw [State.containsLoan_iff_five]
  constructor
  · rintro (h1 | h2 | h3 | h4 | h5)
    · exact Or.inl h1
    · exact Or.inr (Or.inl h2)
    · exact Or.inr (Or.inr (Or.inl h3))
    · exact Or.inr (Or.inr (Or.inr h4))
    · exact False.elim (hno_kp h5)
  · rintro (h1 | h2 | h3 | h4)
    · exact Or.inl h1
    · exact Or.inr (Or.inl h2)
    · exact Or.inr (Or.inr (Or.inl h3))
    · exact Or.inr (Or.inr (Or.inr (Or.inl h4)))

theorem State.substLoan_containsLoanShr_imp {Ω : State} {ℓ_new ℓ_old ℓ : Loan}
    (hc : (Ω.substLoan ℓ_new ℓ_old).containsLoanShr ℓ) :
    (ℓ = ℓ_new ∧ Ω.containsLoanShr ℓ_old) ∨ (ℓ ≠ ℓ_old ∧ Ω.containsLoanShr ℓ) := by
  rcases hc with ⟨id, u, hid, hu⟩ | ⟨A', hA', hu⟩
  · simp only [State.substLoan_apply, Option.map_eq_some_iff] at hid
    obtain ⟨v, hv, rfl⟩ := hid
    rcases Val.substLoan_containsLoanShr_imp hu with ⟨rfl, h⟩ | ⟨hne, h⟩
    · exact Or.inl ⟨rfl, Or.inl ⟨id, v, hv, h⟩⟩
    · exact Or.inr ⟨hne, Or.inl ⟨id, v, hv, h⟩⟩
  · simp only [State.substLoan, List.mem_map] at hA'
    obtain ⟨A, hA, rfl⟩ := hA'
    simp only [RegionAbs.substLoan, RegionAbs.containsLoanShr, List.any_map, List.any_eq_true] at hu
    obtain ⟨v, hv, hu⟩ := hu
    rcases Val.substLoan_containsLoanShr_imp hu with ⟨rfl, h⟩ | ⟨hne, h⟩
    · exact Or.inl ⟨rfl, Or.inr ⟨A, hA, List.any_eq_true.mpr ⟨v, hv, h⟩⟩⟩
    · exact Or.inr ⟨hne, Or.inr ⟨A, hA, List.any_eq_true.mpr ⟨v, hv, h⟩⟩⟩

theorem State.substLoan_containsLoanMut_imp {Ω : State} {ℓ_new ℓ_old ℓ : Loan}
    (hc : (Ω.substLoan ℓ_new ℓ_old).containsLoanMut ℓ) :
    (ℓ = ℓ_new ∧ Ω.containsLoanMut ℓ_old) ∨ (ℓ ≠ ℓ_old ∧ Ω.containsLoanMut ℓ) := by
  rcases hc with ⟨id, u, hid, hu⟩ | ⟨A', hA', hu⟩
  · simp only [State.substLoan_apply, Option.map_eq_some_iff] at hid
    obtain ⟨v, hv, rfl⟩ := hid
    rcases Val.substLoan_containsLoanMut_imp hu with ⟨rfl, h⟩ | ⟨hne, h⟩
    · exact Or.inl ⟨rfl, Or.inl ⟨id, v, hv, h⟩⟩
    · exact Or.inr ⟨hne, Or.inl ⟨id, v, hv, h⟩⟩
  · simp only [State.substLoan, List.mem_map] at hA'
    obtain ⟨A, hA, rfl⟩ := hA'
    simp only [RegionAbs.substLoan, RegionAbs.containsLoanMut, List.any_map, List.any_eq_true] at hu
    obtain ⟨v, hv, hu⟩ := hu
    rcases Val.substLoan_containsLoanMut_imp hu with ⟨rfl, h⟩ | ⟨hne, h⟩
    · exact Or.inl ⟨rfl, Or.inr ⟨A, hA, List.any_eq_true.mpr ⟨v, hv, h⟩⟩⟩
    · exact Or.inr ⟨hne, Or.inr ⟨A, hA, List.any_eq_true.mpr ⟨v, hv, h⟩⟩⟩

theorem State.substLoan_containsBorrowMut_imp {Ω : State} {ℓ_new ℓ_old ℓ : Loan}
    (hc : (Ω.substLoan ℓ_new ℓ_old).containsBorrowMut ℓ) :
    (ℓ = ℓ_new ∧ Ω.containsBorrowMut ℓ_old) ∨ (ℓ ≠ ℓ_old ∧ Ω.containsBorrowMut ℓ) := by
  rcases hc with ⟨id, u, hid, hu⟩ | ⟨A', hA', hu⟩
  · simp only [State.substLoan_apply, Option.map_eq_some_iff] at hid
    obtain ⟨v, hv, rfl⟩ := hid
    rcases Val.substLoan_containsBorrowMut_imp hu with ⟨rfl, h⟩ | ⟨hne, h⟩
    · exact Or.inl ⟨rfl, Or.inl ⟨id, v, hv, h⟩⟩
    · exact Or.inr ⟨hne, Or.inl ⟨id, v, hv, h⟩⟩
  · simp only [State.substLoan, List.mem_map] at hA'
    obtain ⟨A, hA, rfl⟩ := hA'
    simp only [RegionAbs.substLoan, RegionAbs.containsBorrowMut, List.any_map, List.any_eq_true] at hu
    obtain ⟨v, hv, hu⟩ := hu
    rcases Val.substLoan_containsBorrowMut_imp hu with ⟨rfl, h⟩ | ⟨hne, h⟩
    · exact Or.inl ⟨rfl, Or.inr ⟨A, hA, List.any_eq_true.mpr ⟨v, hv, h⟩⟩⟩
    · exact Or.inr ⟨hne, Or.inr ⟨A, hA, List.any_eq_true.mpr ⟨v, hv, h⟩⟩⟩

theorem State.substLoan_containsProjsLoan_imp {Ω : State} {ℓ_new ℓ_old ℓ : Loan}
    (hc : (Ω.substLoan ℓ_new ℓ_old).containsProjsLoan ℓ) :
    (ℓ = ℓ_new ∧ Ω.containsProjsLoan ℓ_old) ∨ (ℓ ≠ ℓ_old ∧ Ω.containsProjsLoan ℓ) := by
  obtain ⟨A', hA', hkp⟩ := hc
  simp only [State.substLoan, List.mem_map] at hA'
  obtain ⟨A, hA, rfl⟩ := hA'
  simp only [RegionAbs.substLoan, RegionAbs.containsProjsLoan, List.any_map, List.any_eq_true,
    Function.comp_def] at hkp
  obtain ⟨p, hp, hpc⟩ := hkp
  cases p with
  | projLoans _ _ _ | projBorrows _ _ _ => simp [AbsProj.substLoan, AbsProj.containsLoan] at hpc
  | pendingProjLoans ℓ' τ R =>
    simp only [AbsProj.substLoan, AbsProj.containsLoan] at hpc
    by_cases heq : ℓ' = ℓ_old
    · subst heq
      simp only [beq_self_eq_true, ↓reduceIte, beq_iff_eq] at hpc
      exact Or.inl ⟨hpc, A, hA, List.any_eq_true.mpr ⟨.pendingProjLoans ℓ' τ R, hp, by simp [AbsProj.containsLoan]⟩⟩
    · have hfalse : (ℓ' == ℓ_old) = Bool.false := beq_false_of_ne heq
      simp only [hfalse, Bool.false_eq_true, ↓reduceIte, beq_iff_eq] at hpc
      subst hpc
      exact Or.inr ⟨heq, A, hA, List.any_eq_true.mpr ⟨.pendingProjLoans ℓ τ R, hp, by simp [AbsProj.containsLoan]⟩⟩
  | pendingProjBorrows ℓ' τ R =>
    simp only [AbsProj.substLoan, AbsProj.containsLoan] at hpc
    by_cases heq : ℓ' = ℓ_old
    · subst heq
      simp only [beq_self_eq_true, ↓reduceIte, beq_iff_eq] at hpc
      exact Or.inl ⟨hpc, A, hA, List.any_eq_true.mpr ⟨.pendingProjBorrows ℓ' τ R, hp, by simp [AbsProj.containsLoan]⟩⟩
    · have hfalse : (ℓ' == ℓ_old) = Bool.false := beq_false_of_ne heq
      simp only [hfalse, Bool.false_eq_true, ↓reduceIte, beq_iff_eq] at hpc
      subst hpc
      exact Or.inr ⟨heq, A, hA, List.any_eq_true.mpr ⟨.pendingProjBorrows ℓ τ R, hp, by simp [AbsProj.containsLoan]⟩⟩

theorem State.updateAbsVals_pushAbs_self {Ω : State} (A : RegionAbs) (vals' : List Val)
    (hfresh : Ω.FreshAbsId A.absId) :
    (Ω.pushAbs A).updateAbsVals A.absId vals' = Ω.pushAbs { A with vals := vals' } := by
  cases Ω with
  | mk env abs =>
    simp only [State.pushAbs, State.updateAbsVals, List.map_append, List.map_cons, List.map_nil,
      beq_self_eq_true, ↓reduceIte, State.mk.injEq, true_and, List.append_cancel_right_eq]
    induction abs with
    | nil => rfl
    | cons B Bs ih =>
      have hne : (B.absId == A.absId) = Bool.false :=
        beq_false_of_ne (fun hEq => hfresh ⟨B, List.mem_cons_self, hEq⟩)
      have hfresh' : (State.mk env Bs).FreshAbsId A.absId :=
        fun ⟨C, hC, hEq⟩ => hfresh ⟨C, List.mem_cons_of_mem B hC, hEq⟩
      simp only [List.map_cons, hne, Bool.false_eq_true, ↓reduceIte, ih hfresh']

theorem State.updateAbsProjs_pushAbs_self {Ω : State} (A : RegionAbs) (projs' : List AbsProj)
    (hfresh : Ω.FreshAbsId A.absId) :
    (Ω.pushAbs A).updateAbsProjs A.absId projs' = Ω.pushAbs { A with projs := projs' } := by
  cases Ω with
  | mk env abs =>
    simp only [State.pushAbs, State.updateAbsProjs, List.map_append, List.map_cons, List.map_nil,
      beq_self_eq_true, ↓reduceIte, State.mk.injEq, true_and, List.append_cancel_right_eq]
    induction abs with
    | nil => rfl
    | cons B Bs ih =>
      have hne : (B.absId == A.absId) = Bool.false :=
        beq_false_of_ne (fun hEq => hfresh ⟨B, List.mem_cons_self, hEq⟩)
      have hfresh' : (State.mk env Bs).FreshAbsId A.absId :=
        fun ⟨C, hC, hEq⟩ => hfresh ⟨C, List.mem_cons_of_mem B hC, hEq⟩
      simp only [List.map_cons, hne, Bool.false_eq_true, ↓reduceIte, ih hfresh']

theorem State.updateAbs_pushAbs_self {Ω : State} (A : RegionAbs)
    (vals' : List Val) (projs' : List AbsProj)
    (hfresh : Ω.FreshAbsId A.absId) :
    (Ω.pushAbs A).updateAbs A.absId vals' projs' =
      Ω.pushAbs { A with vals := vals', projs := projs' } := by
  cases Ω with
  | mk env abs =>
    simp only [State.pushAbs, State.updateAbs, List.map_append, List.map_cons, List.map_nil,
      beq_self_eq_true, ↓reduceIte, State.mk.injEq, true_and, List.append_cancel_right_eq]
    induction abs with
    | nil => rfl
    | cons B Bs ih =>
      have hne : (B.absId == A.absId) = Bool.false :=
        beq_false_of_ne (fun hEq => hfresh ⟨B, List.mem_cons_self, hEq⟩)
      have hfresh' : (State.mk env Bs).FreshAbsId A.absId :=
        fun ⟨C, hC, hEq⟩ => hfresh ⟨C, List.mem_cons_of_mem B hC, hEq⟩
      simp only [List.map_cons, hne, Bool.false_eq_true, ↓reduceIte, ih hfresh']

/-! ## Pure-LLBC# Type Compatibility (`EqUpToRegions`, `Ty.eraseRegions`, `Ty.stripRefs`) -/

/-- Structural equality of LLBC# types up to region variable annotations on `&^ρ τ` and `&^ρ mut τ`. -/
inductive EqUpToRegions : Ty → Ty → Prop where
  | bool : EqUpToRegions .bool .bool
  | int : EqUpToRegions .int .int
  | unit : EqUpToRegions .unit .unit
  | pair {τ₀ τ₁ τ₀' τ₁' : Ty} (h₀ : EqUpToRegions τ₀ τ₀') (h₁ : EqUpToRegions τ₁ τ₁') :
      EqUpToRegions (.pair τ₀ τ₁) (.pair τ₀' τ₁')
  | sum {τ₀ τ₁ τ₀' τ₁' : Ty} (h₀ : EqUpToRegions τ₀ τ₀') (h₁ : EqUpToRegions τ₁ τ₁') :
      EqUpToRegions (.sum τ₀ τ₁) (.sum τ₀' τ₁')
  | ref (ρ ρ' : RegionVar) {τ τ' : Ty} (h : EqUpToRegions τ τ') :
      EqUpToRegions (.ref ρ τ) (.ref ρ' τ')
  | refMut (ρ ρ' : RegionVar) {τ τ' : Ty} (h : EqUpToRegions τ τ') :
      EqUpToRegions (.refMut ρ τ) (.refMut ρ' τ')
  | rawPtr {τ τ' : Ty} (h : EqUpToRegions τ τ') :
      EqUpToRegions (.rawPtr τ) (.rawPtr τ')
  | unsafeCell {τ τ' : Ty} (h : EqUpToRegions τ τ') :
      EqUpToRegions (.unsafeCell τ) (.unsafeCell τ')
  | adt {s s' : LLBC.AdtSpec} (h : LLBC.AdtSpec.EqUpToRegions s s') :
      EqUpToRegions (.adt s) (.adt s')

/-- Structural decision procedure for `EqUpToRegions`. -/
def decEqUpToRegions : (τ₁ τ₂ : Ty) → Decidable (EqUpToRegions τ₁ τ₂)
  | .bool, .bool => isTrue .bool
  | .int, .int => isTrue .int
  | .unit, .unit => isTrue .unit
  | .pair τ₀ τ₁, .pair τ₀' τ₁' =>
    match decEqUpToRegions τ₀ τ₀', decEqUpToRegions τ₁ τ₁' with
    | isTrue h₀, isTrue h₁ => isTrue (.pair h₀ h₁)
    | isFalse h₀, _ => isFalse (by intro h; cases h; exact h₀ ‹_›)
    | _, isFalse h₁ => isFalse (by intro h; cases h; exact h₁ ‹_›)
  | .sum τ₀ τ₁, .sum τ₀' τ₁' =>
    match decEqUpToRegions τ₀ τ₀', decEqUpToRegions τ₁ τ₁' with
    | isTrue h₀, isTrue h₁ => isTrue (.sum h₀ h₁)
    | isFalse h₀, _ => isFalse (by intro h; cases h; exact h₀ ‹_›)
    | _, isFalse h₁ => isFalse (by intro h; cases h; exact h₁ ‹_›)
  | .ref ρ τ, .ref ρ' τ' =>
    match decEqUpToRegions τ τ' with
    | isTrue h => isTrue (.ref ρ ρ' h)
    | isFalse h => isFalse (by intro h'; cases h'; exact h ‹_›)
  | .refMut ρ τ, .refMut ρ' τ' =>
    match decEqUpToRegions τ τ' with
    | isTrue h => isTrue (.refMut ρ ρ' h)
    | isFalse h => isFalse (by intro h'; cases h'; exact h ‹_›)
  | .rawPtr τ, .rawPtr τ' =>
    match decEqUpToRegions τ τ' with
    | isTrue h => isTrue (.rawPtr h)
    | isFalse h => isFalse (by intro h'; cases h'; exact h ‹_›)
  | .unsafeCell τ, .unsafeCell τ' =>
    match decEqUpToRegions τ τ' with
    | isTrue h => isTrue (.unsafeCell h)
    | isFalse h => isFalse (by intro h'; cases h'; exact h ‹_›)
  | .adt s, .adt s' =>
    match LLBC.decAdtSpecEqUpToRegions s s' with
    | isTrue h => isTrue (.adt h)
    | isFalse h => isFalse (by intro h'; cases h'; exact h ‹_›)
  | .bool, .int | .bool, .unit | .bool, .pair _ _ | .bool, .sum _ _ | .bool, .ref _ _ | .bool, .refMut _ _ | .bool, .rawPtr _ | .bool, .unsafeCell _ | .bool, .adt _
  | .int, .bool | .int, .unit | .int, .pair _ _ | .int, .sum _ _ | .int, .ref _ _ | .int, .refMut _ _ | .int, .rawPtr _ | .int, .unsafeCell _ | .int, .adt _
  | .unit, .bool | .unit, .int | .unit, .pair _ _ | .unit, .sum _ _ | .unit, .ref _ _ | .unit, .refMut _ _ | .unit, .rawPtr _ | .unit, .unsafeCell _ | .unit, .adt _
  | .pair _ _, .bool | .pair _ _, .int | .pair _ _, .unit | .pair _ _, .sum _ _ | .pair _ _, .ref _ _ | .pair _ _, .refMut _ _ | .pair _ _, .rawPtr _ | .pair _ _, .unsafeCell _ | .pair _ _, .adt _
  | .sum _ _, .bool | .sum _ _, .int | .sum _ _, .unit | .sum _ _, .pair _ _ | .sum _ _, .ref _ _ | .sum _ _, .refMut _ _ | .sum _ _, .rawPtr _ | .sum _ _, .unsafeCell _ | .sum _ _, .adt _
  | .ref _ _, .bool | .ref _ _, .int | .ref _ _, .unit | .ref _ _, .pair _ _ | .ref _ _, .sum _ _ | .ref _ _, .refMut _ _ | .ref _ _, .rawPtr _ | .ref _ _, .unsafeCell _ | .ref _ _, .adt _
  | .refMut _ _, .bool | .refMut _ _, .int | .refMut _ _, .unit | .refMut _ _, .pair _ _ | .refMut _ _, .sum _ _ | .refMut _ _, .ref _ _ | .refMut _ _, .rawPtr _ | .refMut _ _, .unsafeCell _ | .refMut _ _, .adt _
  | .rawPtr _, .bool | .rawPtr _, .int | .rawPtr _, .unit | .rawPtr _, .pair _ _ | .rawPtr _, .sum _ _ | .rawPtr _, .ref _ _ | .rawPtr _, .refMut _ _ | .rawPtr _, .unsafeCell _ | .rawPtr _, .adt _
  | .unsafeCell _, .bool | .unsafeCell _, .int | .unsafeCell _, .unit | .unsafeCell _, .pair _ _ | .unsafeCell _, .sum _ _ | .unsafeCell _, .ref _ _ | .unsafeCell _, .refMut _ _ | .unsafeCell _, .rawPtr _ | .unsafeCell _, .adt _
  | .adt _, .bool | .adt _, .int | .adt _, .unit | .adt _, .pair _ _ | .adt _, .sum _ _ | .adt _, .ref _ _ | .adt _, .refMut _ _ | .adt _, .rawPtr _ | .adt _, .unsafeCell _ =>
    isFalse (by intro h; cases h)

instance instDecidableEqUpToRegions (τ₁ τ₂ : Ty) : Decidable (EqUpToRegions τ₁ τ₂) :=
  decEqUpToRegions τ₁ τ₂

@[refl]
theorem EqUpToRegions.refl (τ : Ty) : EqUpToRegions τ τ := by
  induction τ with
  | bool => exact .bool
  | int => exact .int
  | unit => exact .unit
  | pair _ _ ih₀ ih₁ => exact .pair ih₀ ih₁
  | sum _ _ ih₀ ih₁ => exact .sum ih₀ ih₁
  | ref ρ _ ih => exact .ref ρ ρ ih
  | refMut ρ _ ih => exact .refMut ρ ρ ih
  | rawPtr _ ih => exact .rawPtr ih
  | unsafeCell _ ih => exact .unsafeCell ih
  | adt s => exact .adt (LLBC.AdtSpec.EqUpToRegions.refl s)

@[symm]
theorem EqUpToRegions.symm {τ₁ τ₂ : Ty} (h : EqUpToRegions τ₁ τ₂) : EqUpToRegions τ₂ τ₁ := by
  induction h with
  | bool => exact .bool
  | int => exact .int
  | unit => exact .unit
  | pair _ _ ih₀ ih₁ => exact .pair ih₀ ih₁
  | sum _ _ ih₀ ih₁ => exact .sum ih₀ ih₁
  | ref ρ ρ' _ ih => exact .ref ρ' ρ ih
  | refMut ρ ρ' _ ih => exact .refMut ρ' ρ ih
  | rawPtr _ ih => exact .rawPtr ih
  | unsafeCell _ ih => exact .unsafeCell ih
  | adt h => exact .adt h.symm

theorem EqUpToRegions.trans {τ₁ τ₂ τ₃ : Ty}
    (h₁₂ : EqUpToRegions τ₁ τ₂) (h₂₃ : EqUpToRegions τ₂ τ₃) : EqUpToRegions τ₁ τ₃ := by
  induction h₁₂ generalizing τ₃ with
  | bool => cases h₂₃; exact .bool
  | int => cases h₂₃; exact .int
  | unit => cases h₂₃; exact .unit
  | pair _ _ ih₀ ih₁ =>
    cases h₂₃ with
    | pair h₀' h₁' => exact .pair (ih₀ h₀') (ih₁ h₁')
  | sum _ _ ih₀ ih₁ =>
    cases h₂₃ with
    | sum h₀' h₁' => exact .sum (ih₀ h₀') (ih₁ h₁')
  | ref ρ _ _ ih =>
    cases h₂₃ with
    | ref _ ρ'' h' => exact .ref ρ ρ'' (ih h')
  | refMut ρ _ _ ih =>
    cases h₂₃ with
    | refMut _ ρ'' h' => exact .refMut ρ ρ'' (ih h')
  | rawPtr _ ih =>
    cases h₂₃ with
    | rawPtr h' => exact .rawPtr (ih h')
  | unsafeCell _ ih =>
    cases h₂₃ with
    | unsafeCell h' => exact .unsafeCell (ih h')
  | adt h₁ =>
    cases h₂₃ with
    | adt h₂ => exact .adt (h₁.trans h₂)

instance : Trans EqUpToRegions EqUpToRegions EqUpToRegions := ⟨EqUpToRegions.trans⟩

/-- Erase region variables from an LLBC# type, normalizing all region identifiers to `0`. -/
def Ty.eraseRegions : Ty → Ty
  | .bool => .bool
  | .int => .int
  | .unit => .unit
  | .pair τ₀ τ₁ => .pair τ₀.eraseRegions τ₁.eraseRegions
  | .sum τ₀ τ₁ => .sum τ₀.eraseRegions τ₁.eraseRegions
  | .ref _ τ => .ref 0 τ.eraseRegions
  | .refMut _ τ => .refMut 0 τ.eraseRegions
  | .rawPtr τ => .rawPtr τ.eraseRegions
  | .unsafeCell τ => .unsafeCell τ.eraseRegions
  | .adt s => .adt s.eraseRegions

/-- Strip all reference wrappers (`&^ρ τ` and `&^ρ mut τ`) recursively from an LLBC# type. -/
def Ty.stripRefs : Ty → Ty
  | .bool => .bool
  | .int => .int
  | .unit => .unit
  | .pair τ₀ τ₁ => .pair τ₀.stripRefs τ₁.stripRefs
  | .sum τ₀ τ₁ => .sum τ₀.stripRefs τ₁.stripRefs
  | .ref _ τ | .refMut _ τ => τ.stripRefs
  | .rawPtr τ => .rawPtr τ.stripRefs
  | .unsafeCell τ => .unsafeCell τ.stripRefs
  | .adt s => .adt s.stripRefs

/-- All region variables occurring in an LLBC# type `τ`. -/
def Ty.allRegions : Ty → List RegionVar
  | .bool | .int | .unit | .rawPtr _ => []
  | .pair τ₀ τ₁ | .sum τ₀ τ₁ => τ₀.allRegions ++ τ₁.allRegions
  | .ref ρ τ | .refMut ρ τ => ρ :: τ.allRegions
  | .unsafeCell τ => τ.allRegions
  | .adt s => s.allRegions

/-- All non-`'static` region variables occurring in an LLBC# type `τ`. -/
def Ty.nonStaticRegions (τ : Ty) : List RegionVar :=
  τ.allRegions.filter (· != staticRegion)

private theorem llbcTyList_mem_allRegions_iff (ρ : RegionVar) :
    ∀ (τs : LLBC.TyList), ρ ∈ τs.allRegions ↔ τs.containsRegion ρ = Bool.true
  | .nil => by simp [LLBC.TyList.allRegions, LLBC.TyList.containsRegion]
  | .cons τ τs => by
      simp only [LLBC.TyList.allRegions, LLBC.TyList.containsRegion, List.mem_append,
        Bool.or_eq_true, llbcTy_mem_allRegions_iff ρ τ, llbcTyList_mem_allRegions_iff ρ τs]
where
  llbcTy_mem_allRegions_iff (ρ : RegionVar) :
      ∀ (τ : LLBC.Ty), ρ ∈ τ.allRegions ↔ τ.containsRegion ρ = Bool.true
    | .bool | .int | .unit | .rawPtr _ => by
        simp [LLBC.Ty.allRegions, LLBC.Ty.containsRegion]
    | .pair τ₀ τ₁ | .sum τ₀ τ₁ => by
        simp only [LLBC.Ty.allRegions, LLBC.Ty.containsRegion, List.mem_append, Bool.or_eq_true,
          llbcTy_mem_allRegions_iff ρ τ₀, llbcTy_mem_allRegions_iff ρ τ₁]
    | .ref ρ' τ | .refMut ρ' τ => by
        simp only [LLBC.Ty.allRegions, LLBC.Ty.containsRegion, List.mem_cons, Bool.or_eq_true,
          beq_iff_eq, llbcTy_mem_allRegions_iff ρ τ]
    | .unsafeCell τ => llbcTy_mem_allRegions_iff ρ τ
    | .adt (.mk _ args _ _ _ rs _) => by
        simp only [LLBC.Ty.allRegions, LLBC.AdtSpec.allRegions, LLBC.Ty.containsRegion,
          LLBC.AdtSpec.containsRegion, List.mem_append, Bool.or_eq_true, List.contains_iff_mem,
          llbcTyList_mem_allRegions_iff ρ args]

theorem Ty.mem_allRegions_iff_containsRegion (ρ : RegionVar) :
    ∀ (τ : Ty), ρ ∈ τ.allRegions ↔ τ.containsRegion ρ = Bool.true
  | .bool | .int | .unit | .rawPtr _ => by simp [Ty.allRegions, Ty.containsRegion]
  | .pair τ₀ τ₁ | .sum τ₀ τ₁ => by
      simp only [Ty.allRegions, Ty.containsRegion, List.mem_append, Bool.or_eq_true,
        Ty.mem_allRegions_iff_containsRegion ρ τ₀, Ty.mem_allRegions_iff_containsRegion ρ τ₁]
  | .ref ρ' τ | .refMut ρ' τ => by
      simp only [Ty.allRegions, Ty.containsRegion, List.mem_cons, Bool.or_eq_true, beq_iff_eq,
        Ty.mem_allRegions_iff_containsRegion ρ τ]
  | .unsafeCell τ => Ty.mem_allRegions_iff_containsRegion ρ τ
  | .adt (.mk _ args _ _ _ rs _) => by
      simp only [Ty.allRegions, LLBC.AdtSpec.allRegions, Ty.containsRegion,
        LLBC.AdtSpec.containsRegion, List.mem_append, Bool.or_eq_true, List.contains_iff_mem,
        llbcTyList_mem_allRegions_iff ρ args]

@[simp]
theorem Ty.mem_nonStaticRegions_iff (ρ : RegionVar) (τ : Ty) :
    ρ ∈ τ.nonStaticRegions ↔ ρ ∈ τ.allRegions ∧ ρ ≠ staticRegion := by
  simp [Ty.nonStaticRegions, bne_iff_ne]

theorem Ty.nonStaticRegions_eq_allRegions {τ : Ty}
    (hnc : (!τ.containsRegion staticRegion) = Bool.true) :
    τ.nonStaticRegions = τ.allRegions := by
  simp only [Bool.not_eq_true'] at hnc
  dsimp only [Ty.nonStaticRegions]
  rw [List.filter_eq_self]
  intro ρ hρ
  rw [bne_iff_ne]
  intro heq; subst heq
  have hc := (Ty.mem_allRegions_iff_containsRegion staticRegion τ).mp hρ
  rw [hnc] at hc
  cases hc

alias nonStaticRegions_eq_allRegions := Ty.nonStaticRegions_eq_allRegions

theorem Ty.nonStaticRegions_eq_allRegions_of_false {τ : Ty}
    (hnc : τ.containsRegion staticRegion = Bool.false) :
    τ.nonStaticRegions = τ.allRegions :=
  Ty.nonStaticRegions_eq_allRegions (by simp [hnc])

private def dedupRegionsAux (seen : List RegionVar) : List RegionVar → List RegionVar
  | [] => []
  | ρ :: rs => if seen.contains ρ then dedupRegionsAux seen rs else ρ :: dedupRegionsAux (ρ :: seen) rs

/-- Deduplicated list of region variables occurring in `τ`, preserving first-occurrence order. -/
def Ty.distinctRegions (τ : Ty) : List RegionVar :=
  dedupRegionsAux [] τ.allRegions

/-- Position-wise region-membership equivalence between `(τ, R)` and `(τ', R')`
    under `EqUpToRegions τ τ'` (Stage 1a exact projector matching). -/
def projMaskMatch (τ : Ty) (R : List RegionVar) (τ' : Ty) (R' : List RegionVar) : Bool :=
  decide (EqUpToRegions τ τ') &&
  (τ.allRegions.map (fun ρ => R.contains ρ) == τ'.allRegions.map (fun ρ => R'.contains ρ))

@[simp]
theorem projMaskMatch_refl (τ : Ty) (R : List RegionVar) :
    projMaskMatch τ R τ R = Bool.true := by
  simp [projMaskMatch, EqUpToRegions.refl]

theorem projMaskMatch_symm {τ τ' : Ty} {R R' : List RegionVar}
    (h : projMaskMatch τ R τ' R' = Bool.true) :
    projMaskMatch τ' R' τ R = Bool.true := by
  simp only [projMaskMatch, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h ⊢
  exact ⟨h.1.symm, h.2.symm⟩

/-- Positional region-membership bitmask of `(τ, R)` ordered along `τ.allRegions`. -/
def projPosMask (τ : Ty) (R : List RegionVar) : List Bool :=
  τ.allRegions.map (fun ρ => R.contains ρ)

/-- Sum positional bitmasks of length `n` into a vector of per-position coverage counts. -/
def maskCounts (n : Nat) : List (List Bool) → Option (List Nat)
  | [] => some (List.replicate n 0)
  | m :: ms =>
    if m.length == n then
      (maskCounts n ms).map (List.zipWith (fun b c => c + if b then 1 else 0) m)
    else none

/-- Positional mask-cover equivalence between borrow projectors `bs` and loan projectors `ls`:
    requires emptiness agreement (`bs = [] ↔ ls = []`), pairwise `EqUpToRegions` compatibility,
    disjoint coverage (`≤ 1` per position), and identical per-position coverage counts. -/
def maskCoverEq (bs ls : List (Ty × List RegionVar)) : Bool :=
  match bs with
  | [] => ls.isEmpty
  | (τ₀, _) :: _ =>
    if ls.isEmpty then Bool.false
    else
      let allAgree :=
        bs.all (fun (τ, _) => decide (EqUpToRegions τ₀ τ)) &&
        ls.all (fun (τ, _) => decide (EqUpToRegions τ₀ τ))
      if !allAgree then Bool.false
      else
        let n := τ₀.allRegions.length
        match maskCounts n (bs.map fun (τ, R) => projPosMask τ R),
              maskCounts n (ls.map fun (τ, R) => projPosMask τ R) with
        | some c_b, some c_l => (c_b == c_l) && c_b.all (fun k => k ≤ 1)
        | _, _ => Bool.false

/-- Exact positional disjoint-partition check for splitting `(τ, R)` into `(τ₁, R₁)` and `(τ₂, R₂)`
    under `EqUpToRegions`. -/
def isProjMaskSplit (τ : Ty) (R : List RegionVar)
    (τ₁ : Ty) (R₁ : List RegionVar) (τ₂ : Ty) (R₂ : List RegionVar) : Bool :=
  decide (EqUpToRegions τ τ₁) && decide (EqUpToRegions τ τ₂) &&
  (projPosMask τ R == List.zipWith (· || ·) (projPosMask τ₁ R₁) (projPosMask τ₂ R₂)) &&
  (List.zipWith (· && ·) (projPosMask τ₁ R₁) (projPosMask τ₂ R₂)).all (!·)

@[simp]
theorem maskCoverEq_nil_right_false {b : Ty × List RegionVar} {bs : List (Ty × List RegionVar)} :
    maskCoverEq (b :: bs) [] = Bool.false := rfl

@[simp]
theorem projPosMask_length (τ : Ty) (R : List RegionVar) :
    (projPosMask τ R).length = τ.allRegions.length := by
  simp [projPosMask]

private theorem llbcTyList_EqUpToRegions_allRegions_length :
    ∀ {τs₁ τs₂ : LLBC.TyList}, LLBC.TyList.EqUpToRegions τs₁ τs₂ →
      τs₁.allRegions.length = τs₂.allRegions.length
  | .nil, .nil, _ => rfl
  | .cons _ _, .cons _ _, .cons hhd htl => by
    simp only [LLBC.TyList.allRegions, List.length_append]
    have h1 := llbcTy_EqUpToRegions_allRegions_length hhd
    have h2 := llbcTyList_EqUpToRegions_allRegions_length htl
    omega
where
  llbcTy_EqUpToRegions_allRegions_length :
      ∀ {τ₁ τ₂ : LLBC.Ty}, LLBC.Ty.EqUpToRegions τ₁ τ₂ →
        τ₁.allRegions.length = τ₂.allRegions.length
    | .bool, .bool, _ => rfl
    | .int, .int, _ => rfl
    | .unit, .unit, _ => rfl
    | .pair _ _, .pair _ _, .pair h₀ h₁ => by
      simp only [LLBC.Ty.allRegions, List.length_append]
      have ha := llbcTy_EqUpToRegions_allRegions_length h₀
      have hb := llbcTy_EqUpToRegions_allRegions_length h₁
      omega
    | .sum _ _, .sum _ _, .sum h₀ h₁ => by
      simp only [LLBC.Ty.allRegions, List.length_append]
      have ha := llbcTy_EqUpToRegions_allRegions_length h₀
      have hb := llbcTy_EqUpToRegions_allRegions_length h₁
      omega
    | .ref _ _, .ref _ _, .ref _ _ h => by
      simp only [LLBC.Ty.allRegions, List.length_cons]
      exact congrArg Nat.succ (llbcTy_EqUpToRegions_allRegions_length h)
    | .refMut _ _, .refMut _ _, .refMut _ _ h => by
      simp only [LLBC.Ty.allRegions, List.length_cons]
      exact congrArg Nat.succ (llbcTy_EqUpToRegions_allRegions_length h)
    | .rawPtr _, .rawPtr _, .rawPtr _ => by
      simp [LLBC.Ty.allRegions]
    | .unsafeCell _, .unsafeCell _, .unsafeCell h => by
      simp only [LLBC.Ty.allRegions]
      exact llbcTy_EqUpToRegions_allRegions_length h
    | .adt _, .adt _, .adt (.mk hlen hargs) => by
      simp only [LLBC.AdtSpec.allRegions, LLBC.Ty.allRegions, List.length_append]
      have ha := llbcTyList_EqUpToRegions_allRegions_length hargs
      omega

theorem EqUpToRegions.allRegions_length {τ₁ τ₂ : Ty} (h : EqUpToRegions τ₁ τ₂) :
    τ₁.allRegions.length = τ₂.allRegions.length := by
  induction h with
  | bool | int | unit => rfl
  | pair _ _ ih₀ ih₁ | sum _ _ ih₀ ih₁ =>
    simp only [Ty.allRegions, List.length_append]
    omega
  | ref _ _ _ ih | refMut _ _ _ ih =>
    simp only [Ty.allRegions, List.length_cons]
    omega
  | rawPtr _ => simp [Ty.allRegions]
  | unsafeCell _ ih => simp only [Ty.allRegions]; exact ih
  | adt hadt =>
    cases hadt with
    | mk hlen hargs =>
      simp only [Ty.allRegions, LLBC.AdtSpec.allRegions, List.length_append]
      have ha := llbcTyList_EqUpToRegions_allRegions_length hargs
      omega

theorem isProjMaskSplit_eqUpToRegions {τ τ₁ τ₂ : Ty} {R R₁ R₂ : List RegionVar}
    (h : isProjMaskSplit τ R τ₁ R₁ τ₂ R₂ = Bool.true) :
    EqUpToRegions τ τ₁ ∧ EqUpToRegions τ τ₂ := by
  simp only [isProjMaskSplit, Bool.and_eq_true, decide_eq_true_eq] at h
  exact ⟨h.1.1.1, h.1.1.2⟩

private theorem projPosMask_pair (a b : Ty) (R : List RegionVar) :
    projPosMask (.pair a b) R = projPosMask a R ++ projPosMask b R := by
  simp [projPosMask, Ty.allRegions, List.map_append]

private theorem projPosMask_sum (a b : Ty) (R : List RegionVar) :
    projPosMask (.sum a b) R = projPosMask a R ++ projPosMask b R := by
  simp [projPosMask, Ty.allRegions, List.map_append]

private theorem list_zipWith_append {α β γ : Type _} (f : α → β → γ) :
    ∀ {xs₁ xs₂ : List α} {ys₁ ys₂ : List β}, xs₁.length = ys₁.length →
      List.zipWith f (xs₁ ++ xs₂) (ys₁ ++ ys₂) =
        List.zipWith f xs₁ ys₁ ++ List.zipWith f xs₂ ys₂
  | [], _, [], _, _ => rfl
  | _ :: xs₁, xs₂, _ :: ys₁, ys₂, hlen => by
    simp only [List.cons_append, List.zipWith_cons_cons, List.cons.injEq, true_and]
    exact list_zipWith_append f (Nat.succ.inj hlen)

private theorem list_append_inj_of_length {α : Type _} :
    ∀ {a₁ a₂ b₁ b₂ : List α}, a₁.length = b₁.length → a₁ ++ a₂ = b₁ ++ b₂ →
      a₁ = b₁ ∧ a₂ = b₂
  | [], a₂, [], b₂, _, heq => ⟨rfl, heq⟩
  | _ :: _, _, _ :: _, _, hlen, heq => by
    simp only [List.cons_append, List.cons.injEq] at heq
    have ⟨ht1, ht2⟩ := list_append_inj_of_length (Nat.succ.inj hlen) heq.2
    exact ⟨by rw [heq.1, ht1], ht2⟩

theorem isProjMaskSplit_pair {a b τ₁ τ₂ : Ty} {R R₁ R₂ : List RegionVar}
    (h : isProjMaskSplit (.pair a b) R τ₁ R₁ τ₂ R₂ = Bool.true) :
    ∃ a₁ b₁ a₂ b₂, τ₁ = .pair a₁ b₁ ∧ τ₂ = .pair a₂ b₂ ∧
      isProjMaskSplit a R a₁ R₁ a₂ R₂ = Bool.true ∧
      isProjMaskSplit b R b₁ R₁ b₂ R₂ = Bool.true := by
  simp only [isProjMaskSplit, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq,
    List.all_eq_true] at h
  rcases h with ⟨⟨⟨heq₁, heq₂⟩, hzip⟩, hand⟩
  cases heq₁ with | @pair _ _ a₁ b₁ ha₁ hb₁ =>
  cases heq₂ with | @pair _ _ a₂ b₂ ha₂ hb₂ =>
  have hlen12' : (projPosMask a₁ R₁).length = (projPosMask a₂ R₂).length := by
    simp only [projPosMask_length]; exact (ha₁.symm.trans ha₂).allRegions_length
  rw [projPosMask_pair, projPosMask_pair, projPosMask_pair,
    list_zipWith_append _ hlen12'] at hzip
  rw [projPosMask_pair, projPosMask_pair, list_zipWith_append _ hlen12'] at hand
  have hlen_zw : (projPosMask a R).length =
      (List.zipWith (· || ·) (projPosMask a₁ R₁) (projPosMask a₂ R₂)).length := by
    simp only [List.length_zipWith, projPosMask_length]
    have h1 := ha₁.allRegions_length
    have h2 := ha₂.allRegions_length
    omega
  have ⟨hzip_a, hzip_b⟩ := list_append_inj_of_length hlen_zw hzip
  refine ⟨a₁, b₁, a₂, b₂, rfl, rfl, ?_, ?_⟩
  · simp only [isProjMaskSplit, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, List.all_eq_true]
    exact ⟨⟨⟨ha₁, ha₂⟩, hzip_a⟩, fun x hx => hand x (List.mem_append_left _ hx)⟩
  · simp only [isProjMaskSplit, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, List.all_eq_true]
    exact ⟨⟨⟨hb₁, hb₂⟩, hzip_b⟩, fun x hx => hand x (List.mem_append_right _ hx)⟩

theorem isProjMaskSplit_sum {a b τ₁ τ₂ : Ty} {R R₁ R₂ : List RegionVar}
    (h : isProjMaskSplit (.sum a b) R τ₁ R₁ τ₂ R₂ = Bool.true) :
    ∃ a₁ b₁ a₂ b₂, τ₁ = .sum a₁ b₁ ∧ τ₂ = .sum a₂ b₂ ∧
      isProjMaskSplit a R a₁ R₁ a₂ R₂ = Bool.true ∧
      isProjMaskSplit b R b₁ R₁ b₂ R₂ = Bool.true := by
  simp only [isProjMaskSplit, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq,
    List.all_eq_true] at h
  rcases h with ⟨⟨⟨heq₁, heq₂⟩, hzip⟩, hand⟩
  cases heq₁ with | @sum _ _ a₁ b₁ ha₁ hb₁ =>
  cases heq₂ with | @sum _ _ a₂ b₂ ha₂ hb₂ =>
  have hlen12' : (projPosMask a₁ R₁).length = (projPosMask a₂ R₂).length := by
    simp only [projPosMask_length]; exact (ha₁.symm.trans ha₂).allRegions_length
  rw [projPosMask_sum, projPosMask_sum, projPosMask_sum,
    list_zipWith_append _ hlen12'] at hzip
  rw [projPosMask_sum, projPosMask_sum, list_zipWith_append _ hlen12'] at hand
  have hlen_zw : (projPosMask a R).length =
      (List.zipWith (· || ·) (projPosMask a₁ R₁) (projPosMask a₂ R₂)).length := by
    simp only [List.length_zipWith, projPosMask_length]
    have h1 := ha₁.allRegions_length
    have h2 := ha₂.allRegions_length
    omega
  have ⟨hzip_a, hzip_b⟩ := list_append_inj_of_length hlen_zw hzip
  refine ⟨a₁, b₁, a₂, b₂, rfl, rfl, ?_, ?_⟩
  · simp only [isProjMaskSplit, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, List.all_eq_true]
    exact ⟨⟨⟨ha₁, ha₂⟩, hzip_a⟩, fun x hx => hand x (List.mem_append_left _ hx)⟩
  · simp only [isProjMaskSplit, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, List.all_eq_true]
    exact ⟨⟨⟨hb₁, hb₂⟩, hzip_b⟩, fun x hx => hand x (List.mem_append_right _ hx)⟩

theorem isProjMaskSplit_refMut {ρ : RegionVar} {a τ₁ τ₂ : Ty} {R R₁ R₂ : List RegionVar}
    (h : isProjMaskSplit (.refMut ρ a) R τ₁ R₁ τ₂ R₂ = Bool.true) :
    ∃ ρ₁ a₁ ρ₂ a₂, τ₁ = .refMut ρ₁ a₁ ∧ τ₂ = .refMut ρ₂ a₂ ∧
      R.contains ρ = (R₁.contains ρ₁ || R₂.contains ρ₂) ∧
      !(R₁.contains ρ₁ && R₂.contains ρ₂) = Bool.true ∧
      isProjMaskSplit a R a₁ R₁ a₂ R₂ = Bool.true := by
  simp only [isProjMaskSplit, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq,
    List.all_eq_true] at h
  rcases h with ⟨⟨⟨heq₁, heq₂⟩, hzip⟩, hand⟩
  cases heq₁ with | refMut _ ρ₁ ha₁ =>
  cases heq₂ with | refMut _ ρ₂ ha₂ =>
  simp only [projPosMask, Ty.allRegions, List.map_cons, List.zipWith_cons_cons,
    List.cons.injEq] at hzip hand
  refine ⟨ρ₁, _, ρ₂, _, rfl, rfl, hzip.1, hand _ List.mem_cons_self, ?_⟩
  simp only [isProjMaskSplit, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, List.all_eq_true]
  exact ⟨⟨⟨ha₁, ha₂⟩, hzip.2⟩, fun x hx => hand x (List.mem_cons_of_mem _ hx)⟩

theorem isProjMaskSplit_ref {ρ : RegionVar} {a τ₁ τ₂ : Ty} {R R₁ R₂ : List RegionVar}
    (h : isProjMaskSplit (.ref ρ a) R τ₁ R₁ τ₂ R₂ = Bool.true) :
    ∃ ρ₁ a₁ ρ₂ a₂, τ₁ = .ref ρ₁ a₁ ∧ τ₂ = .ref ρ₂ a₂ ∧
      R.contains ρ = (R₁.contains ρ₁ || R₂.contains ρ₂) ∧
      !(R₁.contains ρ₁ && R₂.contains ρ₂) = Bool.true ∧
      isProjMaskSplit a R a₁ R₁ a₂ R₂ = Bool.true := by
  simp only [isProjMaskSplit, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq,
    List.all_eq_true] at h
  rcases h with ⟨⟨⟨heq₁, heq₂⟩, hzip⟩, hand⟩
  cases heq₁ with | ref _ ρ₁ ha₁ =>
  cases heq₂ with | ref _ ρ₂ ha₂ =>
  simp only [projPosMask, Ty.allRegions, List.map_cons, List.zipWith_cons_cons,
    List.cons.injEq] at hzip hand
  refine ⟨ρ₁, _, ρ₂, _, rfl, rfl, hzip.1, hand _ List.mem_cons_self, ?_⟩
  simp only [isProjMaskSplit, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, List.all_eq_true]
  exact ⟨⟨⟨ha₁, ha₂⟩, hzip.2⟩, fun x hx => hand x (List.mem_cons_of_mem _ hx)⟩

theorem isProjMaskSplit_unsafeCell {a τ₁ τ₂ : Ty} {R R₁ R₂ : List RegionVar}
    (h : isProjMaskSplit (.unsafeCell a) R τ₁ R₁ τ₂ R₂ = Bool.true) :
    ∃ a₁ a₂, τ₁ = .unsafeCell a₁ ∧ τ₂ = .unsafeCell a₂ ∧
      isProjMaskSplit a R a₁ R₁ a₂ R₂ = Bool.true := by
  simp only [isProjMaskSplit, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq,
    List.all_eq_true] at h
  rcases h with ⟨⟨⟨heq₁, heq₂⟩, hzip⟩, hand⟩
  cases heq₁ with | unsafeCell ha₁ =>
  cases heq₂ with | unsafeCell ha₂ =>
  simp only [projPosMask, Ty.allRegions] at hzip hand ⊢
  refine ⟨_, _, rfl, rfl, ?_⟩
  simp only [isProjMaskSplit, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, List.all_eq_true]
  exact ⟨⟨⟨ha₁, ha₂⟩, hzip⟩, hand⟩

/-- Whether a type contains any mutable reference `&^ρ mut τ` or mut-kind ADT region/type arg. -/
def Ty.hasMutBorrows : Ty → Bool
  | .bool | .int | .unit | .rawPtr _ => Bool.false
  | .pair τ₀ τ₁ | .sum τ₀ τ₁ => τ₀.hasMutBorrows || τ₁.hasMutBorrows
  | .ref _ τ | .unsafeCell τ => τ.hasMutBorrows
  | .refMut _ _ => Bool.true
  | .adt s => s.hasMutBorrowsIn s.allRegions

/-- Whether a function signature involves any mutable borrows (`&^ρ mut τ`) in either its
parameters or its return type, or explicitly opts into emitting backward closures (`emitBack`). -/
def FunDecl.hasMutSignature (fd : FunDecl) : Bool :=
  fd.emitBack || fd.params.any (fun (_, τ) => τ.hasMutBorrows) || fd.retTy.hasMutBorrows

theorem FunDecl.hasMutSignature_eq_false_iff (fd : FunDecl) :
    fd.hasMutSignature = Bool.false ↔
      fd.emitBack = Bool.false ∧
      fd.params.any (fun (_, τ) => τ.hasMutBorrows) = Bool.false ∧
      fd.retTy.hasMutBorrows = Bool.false := by
  simp [FunDecl.hasMutSignature, and_assoc]

/-- Signature region & `'static`-shape well-formedness for `fd : FunDecl`. -/
def FunDecl.regionsStaticWF (fd : FunDecl) : Bool :=
  !fd.regions.contains staticRegion &&
  (!fd.regions.isEmpty || !fd.emitBack) &&
  fd.outlives.all (fun (r₁, r₂) => r₁ != staticRegion && r₂ != staticRegion) &&
  fd.params.all (fun (_, τ) =>
    τ.staticShapeOk && τ.nonStaticRegions.all fd.regions.contains) &&
  fd.locals.all (fun (_, τ) => τ.staticShapeOk) &&
  fd.retTy.staticShapeOk &&
  fd.retTy.nonStaticRegions.all fd.regions.contains &&
  fd.body.staticShapeOk

/-- Whether a type contains any non-`'static` mutable reference `&^ρ mut τ` (`ρ ≠ staticRegion`)
    or mut-kind non-`'static` ADT region/type arg. -/
def Ty.hasNonStaticMutBorrows : Ty → Bool
  | .bool | .int | .unit | .rawPtr _ => Bool.false
  | .pair τ₀ τ₁ | .sum τ₀ τ₁ => τ₀.hasNonStaticMutBorrows || τ₁.hasNonStaticMutBorrows
  | .ref _ τ | .unsafeCell τ => τ.hasNonStaticMutBorrows
  | .refMut ρ τ => (ρ != staticRegion) || τ.hasNonStaticMutBorrows
  | .adt s => s.hasMutBorrowsIn (s.allRegions.filter (· != staticRegion))

/-- Whether a function signature involves any non-`'static` mutable borrows in its parameters
    or return type, or explicitly opts into emitting backward closures (`emitBack`). -/
def FunDecl.hasNonStaticMutSignature (fd : FunDecl) : Bool :=
  fd.emitBack ||
  fd.params.any (fun (_, τ) => τ.hasNonStaticMutBorrows) ||
  fd.retTy.hasNonStaticMutBorrows

theorem FunDecl.hasNonStaticMutSignature_eq_false_iff (fd : FunDecl) :
    fd.hasNonStaticMutSignature = Bool.false ↔
      fd.emitBack = Bool.false ∧
      fd.params.any (fun (_, τ) => τ.hasNonStaticMutBorrows) = Bool.false ∧
      fd.retTy.hasNonStaticMutBorrows = Bool.false := by
  simp [FunDecl.hasNonStaticMutSignature, and_assoc]

private theorem llbcTyList_hasMutBorrowsIn_nil :
    ∀ (τs : LLBC.TyList), τs.hasMutBorrowsIn [] = Bool.false
  | .nil => rfl
  | .cons τ τs => by
      simp [LLBC.TyList.hasMutBorrowsIn, llbcTy_hasMutBorrowsIn_nil τ,
        llbcTyList_hasMutBorrowsIn_nil τs]
where
  llbcTy_hasMutBorrowsIn_nil :
      ∀ (τ : LLBC.Ty), τ.hasMutBorrowsIn [] = Bool.false
    | .bool | .int | .unit | .rawPtr _ => rfl
    | .pair τ₀ τ₁ | .sum τ₀ τ₁ => by
        simp [LLBC.Ty.hasMutBorrowsIn, llbcTy_hasMutBorrowsIn_nil τ₀,
          llbcTy_hasMutBorrowsIn_nil τ₁]
    | .ref _ τ | .unsafeCell τ => llbcTy_hasMutBorrowsIn_nil τ
    | .refMut _ τ => by simp [LLBC.Ty.hasMutBorrowsIn, llbcTy_hasMutBorrowsIn_nil τ]
    | .adt (.mk _ args _ _ _ rs bms) => by
        simp [LLBC.Ty.hasMutBorrowsIn, LLBC.AdtSpec.hasMutBorrowsIn,
          llbcTyList_hasMutBorrowsIn_nil args]

private theorem llbcTyList_hasMutBorrowsIn_mono {R₁ R₂ : List RegionVar}
    (hsub : ∀ r, R₁.contains r = Bool.true → R₂.contains r = Bool.true) :
    ∀ (τs : LLBC.TyList), τs.hasMutBorrowsIn R₁ = Bool.true → τs.hasMutBorrowsIn R₂ = Bool.true
  | .nil, h => h
  | .cons τ τs, h => by
      simp only [LLBC.TyList.hasMutBorrowsIn, Bool.or_eq_true] at h ⊢
      exact h.imp (llbcTy_hasMutBorrowsIn_mono hsub τ) (llbcTyList_hasMutBorrowsIn_mono hsub τs)
where
  llbcTy_hasMutBorrowsIn_mono {R₁ R₂ : List RegionVar}
      (hsub : ∀ r, R₁.contains r = Bool.true → R₂.contains r = Bool.true) :
      ∀ (τ : LLBC.Ty), τ.hasMutBorrowsIn R₁ = Bool.true → τ.hasMutBorrowsIn R₂ = Bool.true
    | .bool, h | .int, h | .unit, h | .rawPtr _, h => h
    | .pair τ₀ τ₁, h | .sum τ₀ τ₁, h => by
        simp only [LLBC.Ty.hasMutBorrowsIn, Bool.or_eq_true] at h ⊢
        exact h.imp (llbcTy_hasMutBorrowsIn_mono hsub τ₀) (llbcTy_hasMutBorrowsIn_mono hsub τ₁)
    | .ref _ τ, h | .unsafeCell τ, h => llbcTy_hasMutBorrowsIn_mono hsub τ h
    | .refMut ρ τ, h => by
        simp only [LLBC.Ty.hasMutBorrowsIn, Bool.or_eq_true] at h ⊢
        exact h.imp (hsub ρ) (llbcTy_hasMutBorrowsIn_mono hsub τ)
    | .adt (.mk _ args _ _ _ rs bms), h => by
        simp only [LLBC.Ty.hasMutBorrowsIn, LLBC.AdtSpec.hasMutBorrowsIn, Bool.or_eq_true,
          List.any_eq_true, Bool.and_eq_true] at h ⊢
        rcases h with ⟨⟨ρ, bm⟩, hmem, hr, hbm⟩ | hargs
        · exact Or.inl ⟨⟨ρ, bm⟩, hmem, hsub ρ hr, hbm⟩
        · exact Or.inr (llbcTyList_hasMutBorrowsIn_mono hsub args hargs)

theorem Ty.hasNonStaticMutBorrows_imp_hasMutBorrows {τ : Ty}
    (h : τ.hasNonStaticMutBorrows = Bool.true) : τ.hasMutBorrows = Bool.true := by
  induction τ with
  | bool | int | unit | rawPtr _ => exact h
  | pair _ _ ih₀ ih₁ | sum _ _ ih₀ ih₁ =>
      simp only [Ty.hasNonStaticMutBorrows, Bool.or_eq_true] at h
      simp only [Ty.hasMutBorrows, Bool.or_eq_true]
      exact h.imp ih₀ ih₁
  | ref _ _ ih | unsafeCell _ ih =>
      exact ih h
  | refMut _ _ _ => rfl
  | adt s =>
      cases s with
      | mk n args sz m f rs bms =>
        have hsub : ∀ r, ((LLBC.AdtSpec.mk n args sz m f rs bms).allRegions.filter
            (· != staticRegion)).contains r = Bool.true →
            (LLBC.AdtSpec.mk n args sz m f rs bms).allRegions.contains r = Bool.true := by
          intro r hr
          rw [List.contains_iff_mem] at hr ⊢
          exact (List.mem_filter.mp hr).1
        exact llbcTyList_hasMutBorrowsIn_mono.llbcTy_hasMutBorrowsIn_mono hsub
          (.adt (.mk n args sz m f rs bms)) h

theorem Ty.hasNonStaticMutBorrows_eq_false_of_nonStaticRegions_nil {τ : Ty}
    (h : τ.nonStaticRegions = []) : τ.hasNonStaticMutBorrows = Bool.false := by
  induction τ with
  | bool | int | unit | rawPtr _ => rfl
  | pair τ₀ τ₁ ih₀ ih₁ | sum τ₀ τ₁ ih₀ ih₁ =>
      simp only [Ty.nonStaticRegions, Ty.allRegions, List.filter_append,
        List.append_eq_nil_iff] at h
      simp [Ty.hasNonStaticMutBorrows, ih₀ h.1, ih₁ h.2]
  | ref ρ τ ih =>
      have hτ : τ.nonStaticRegions = [] := by
        simp only [Ty.nonStaticRegions, Ty.allRegions, List.filter_cons] at h
        split at h
        · cases h
        · exact h
      exact ih hτ
  | unsafeCell τ ih =>
      exact ih h
  | refMut ρ τ ih =>
      have hρ : (ρ != staticRegion) = Bool.false := by
        cases hne : (ρ != staticRegion)
        · rfl
        · have hm : ρ ∈ (Ty.refMut ρ τ).nonStaticRegions := by
            simp [Ty.nonStaticRegions, Ty.allRegions, hne]
          rw [h] at hm; cases hm
      have hτ : τ.nonStaticRegions = [] := by
        simp only [Ty.nonStaticRegions, Ty.allRegions, List.filter_cons, hρ,
          Bool.false_eq_true, ↓reduceIte] at h
        exact h
      simp [Ty.hasNonStaticMutBorrows, hρ, ih hτ]
  | adt s =>
      cases s with
      | mk n args sz m f rs bms =>
        dsimp only [Ty.nonStaticRegions, Ty.allRegions, Ty.hasNonStaticMutBorrows] at h ⊢
        rw [h]
        exact llbcTyList_hasMutBorrowsIn_nil.llbcTy_hasMutBorrowsIn_nil (.adt (.mk n args sz m f rs bms))

theorem Ty.hasNonStaticMutBorrows_eq_hasMutBorrows_of_not_containsStatic {τ : Ty}
    (hnc : (!τ.containsRegion staticRegion) = Bool.true) :
    τ.hasNonStaticMutBorrows = τ.hasMutBorrows := by
  induction τ with
  | bool | int | unit | rawPtr _ => rfl
  | pair τ₀ τ₁ ih₀ ih₁ | sum τ₀ τ₁ ih₀ ih₁ =>
      simp only [Ty.containsRegion, Bool.not_or, Bool.and_eq_true] at hnc
      simp [Ty.hasNonStaticMutBorrows, Ty.hasMutBorrows, ih₀ hnc.1, ih₁ hnc.2]
  | ref _ _ ih =>
      simp only [Ty.containsRegion, Bool.not_or, Bool.and_eq_true] at hnc
      exact ih hnc.2
  | unsafeCell _ ih =>
      exact ih hnc
  | refMut ρ _ _ =>
      simp only [Ty.containsRegion, Bool.not_or, Bool.and_eq_true] at hnc
      have hne : (ρ != staticRegion) = Bool.true := by
        rw [bne_iff_ne]
        intro heq; subst heq
        simp at hnc
      simp [Ty.hasNonStaticMutBorrows, Ty.hasMutBorrows, hne]
  | adt s =>
      have hfilt : s.allRegions.filter (· != staticRegion) = s.allRegions :=
        Ty.nonStaticRegions_eq_allRegions (τ := .adt s) hnc
      dsimp only [Ty.hasNonStaticMutBorrows, Ty.hasMutBorrows]
      rw [hfilt]

alias hasNonStaticMutBorrows_eq_hasMutBorrows_of_not_containsStatic :=
  Ty.hasNonStaticMutBorrows_eq_hasMutBorrows_of_not_containsStatic

theorem FunDecl.hasNonStaticMutSignature_eq_hasMutSignature_of_not_containsStatic {fd : FunDecl}
    (hparams : ∀ p ∈ fd.params, (!p.2.containsRegion staticRegion) = Bool.true)
    (hret : (!fd.retTy.containsRegion staticRegion) = Bool.true) :
    fd.hasNonStaticMutSignature = fd.hasMutSignature := by
  have hp_eq : fd.params.any (fun (_, τ) => τ.hasNonStaticMutBorrows) =
      fd.params.any (fun (_, τ) => τ.hasMutBorrows) := by
    refine Bool.eq_iff_iff.mpr ?_
    simp only [List.any_eq_true]
    exact ⟨fun ⟨p, hp, hb⟩ => ⟨p, hp, by rwa [← Ty.hasNonStaticMutBorrows_eq_hasMutBorrows_of_not_containsStatic (hparams p hp)]⟩,
      fun ⟨p, hp, hb⟩ => ⟨p, hp, by rwa [Ty.hasNonStaticMutBorrows_eq_hasMutBorrows_of_not_containsStatic (hparams p hp)]⟩⟩
  simp [FunDecl.hasNonStaticMutSignature, FunDecl.hasMutSignature, hp_eq,
    Ty.hasNonStaticMutBorrows_eq_hasMutBorrows_of_not_containsStatic hret]

theorem FunDecl.regionsStaticWF_not_contains_static {fd : FunDecl}
    (hwf : fd.regionsStaticWF = Bool.true) :
    fd.regions.contains staticRegion = Bool.false := by
  simp only [FunDecl.regionsStaticWF, Bool.and_eq_true, Bool.not_eq_true'] at hwf
  exact hwf.1.1.1.1.1.1.1

theorem FunDecl.regionsStaticWF_outlives {fd : FunDecl}
    (hwf : fd.regionsStaticWF = Bool.true) :
    ∀ p ∈ fd.outlives, p.1 ≠ staticRegion ∧ p.2 ≠ staticRegion := by
  simp only [FunDecl.regionsStaticWF, Bool.and_eq_true, List.all_eq_true, bne_iff_ne] at hwf
  intro p hp
  exact hwf.1.1.1.1.1.2 p hp

theorem FunDecl.regionsStaticWF_params_staticShapeOk {fd : FunDecl}
    (hwf : fd.regionsStaticWF = Bool.true) :
    ∀ p ∈ fd.params, p.2.staticShapeOk = Bool.true := by
  simp only [FunDecl.regionsStaticWF, Bool.and_eq_true, List.all_eq_true] at hwf
  intro p hp
  exact (hwf.1.1.1.1.2 p hp).1

theorem FunDecl.regionsStaticWF_params_nonStaticRegions {fd : FunDecl}
    (hwf : fd.regionsStaticWF = Bool.true) :
    ∀ p ∈ fd.params, ∀ ρ ∈ p.2.nonStaticRegions, ρ ∈ fd.regions := by
  simp only [FunDecl.regionsStaticWF, Bool.and_eq_true, List.all_eq_true,
    List.contains_iff_mem] at hwf
  intro p hp ρ hρ
  exact (hwf.1.1.1.1.2 p hp).2 ρ hρ

theorem FunDecl.regionsStaticWF_locals_staticShapeOk {fd : FunDecl}
    (hwf : fd.regionsStaticWF = Bool.true) :
    ∀ p ∈ fd.locals, p.2.staticShapeOk = Bool.true := by
  simp only [FunDecl.regionsStaticWF, Bool.and_eq_true, List.all_eq_true] at hwf
  intro p hp
  exact hwf.1.1.1.2 p hp

theorem FunDecl.regionsStaticWF_ret_staticShapeOk {fd : FunDecl}
    (hwf : fd.regionsStaticWF = Bool.true) :
    fd.retTy.staticShapeOk = Bool.true := by
  simp only [FunDecl.regionsStaticWF, Bool.and_eq_true] at hwf
  exact hwf.1.1.2

theorem FunDecl.regionsStaticWF_ret_nonStaticRegions {fd : FunDecl}
    (hwf : fd.regionsStaticWF = Bool.true) :
    ∀ ρ ∈ fd.retTy.nonStaticRegions, ρ ∈ fd.regions := by
  simp only [FunDecl.regionsStaticWF, Bool.and_eq_true, List.all_eq_true,
    List.contains_iff_mem] at hwf
  exact hwf.1.2

theorem FunDecl.regionsStaticWF_body_staticShapeOk {fd : FunDecl}
    (hwf : fd.regionsStaticWF = Bool.true) :
    fd.body.staticShapeOk = Bool.true := by
  simp only [FunDecl.regionsStaticWF, Bool.and_eq_true] at hwf
  exact hwf.2

theorem FunDecl.hasNonStaticMutSignature_and_not_isEmpty_eq_of_regionsStaticWF {fd : FunDecl}
    (hwf : fd.regionsStaticWF = Bool.true) :
    (fd.hasNonStaticMutSignature && !fd.regions.isEmpty) = fd.hasNonStaticMutSignature := by
  cases hregs : fd.regions with
  | cons _ _ => simp
  | nil =>
    simp only [FunDecl.regionsStaticWF, hregs, List.isEmpty_nil, Bool.not_true,
      Bool.false_or, Bool.and_eq_true, Bool.not_eq_true', List.all_eq_true,
      List.contains_nil, Bool.false_eq_true] at hwf
    have hemit : fd.emitBack = Bool.false := hwf.1.1.1.1.1.1.2
    have hparams : fd.params.any (fun (_, τ) => τ.hasNonStaticMutBorrows) = Bool.false := by
      rw [List.any_eq_false]
      intro ⟨x, τ⟩ hp
      have hnil : τ.nonStaticRegions = [] :=
        List.eq_nil_iff_forall_not_mem.mpr fun ρ hρ => (hwf.1.1.1.1.2 (x, τ) hp).2 ρ hρ
      simp [Ty.hasNonStaticMutBorrows_eq_false_of_nonStaticRegions_nil hnil]
    have hret_nil : fd.retTy.nonStaticRegions = [] :=
      List.eq_nil_iff_forall_not_mem.mpr fun ρ hρ => hwf.1.2 ρ hρ
    have hret : fd.retTy.hasNonStaticMutBorrows = Bool.false :=
      Ty.hasNonStaticMutBorrows_eq_false_of_nonStaticRegions_nil hret_nil
    simp [FunDecl.hasNonStaticMutSignature, hemit, hparams, hret]

alias hasNonStaticMutSignature_and_not_isEmpty_eq_of_regionsStaticWF :=
  FunDecl.hasNonStaticMutSignature_and_not_isEmpty_eq_of_regionsStaticWF

@[simp]
theorem Ty.eraseRegions_idem (τ : Ty) :
    τ.eraseRegions.eraseRegions = τ.eraseRegions := by
  induction τ <;> simp [Ty.eraseRegions, *]

@[simp]
theorem Ty.sizeof_eraseRegions (τ : Ty) :
    τ.eraseRegions.sizeof = τ.sizeof := by
  induction τ <;> simp [Ty.eraseRegions, Ty.sizeof, *]

@[simp]
theorem Ty.stripRefs_eraseRegions (τ : Ty) :
    τ.eraseRegions.stripRefs = τ.stripRefs := by
  induction τ <;> simp [Ty.eraseRegions, Ty.stripRefs, *]

theorem eqUpToRegions_iff_eraseRegions_eq {τ₁ τ₂ : Ty} :
    EqUpToRegions τ₁ τ₂ ↔ τ₁.eraseRegions = τ₂.eraseRegions := by
  constructor
  · intro h
    induction h with
    | adt h => simp [Ty.eraseRegions, LLBC.eraseRegions_eq_of_adtSpec_eqUpToRegions h]
    | _ => simp [Ty.eraseRegions, *]
  · intro h
    induction τ₁ generalizing τ₂ with
    | bool => cases τ₂ <;> simp [Ty.eraseRegions] at h; exact .bool
    | int => cases τ₂ <;> simp [Ty.eraseRegions] at h; exact .int
    | unit => cases τ₂ <;> simp [Ty.eraseRegions] at h; exact .unit
    | pair _ _ ih₀ ih₁ =>
      cases τ₂ <;> simp [Ty.eraseRegions] at h
      exact .pair (ih₀ h.1) (ih₁ h.2)
    | sum _ _ ih₀ ih₁ =>
      cases τ₂ <;> simp [Ty.eraseRegions] at h
      exact .sum (ih₀ h.1) (ih₁ h.2)
    | ref ρ _ ih =>
      cases τ₂ <;> simp [Ty.eraseRegions] at h
      exact .ref ρ _ (ih h)
    | refMut ρ _ ih =>
      cases τ₂ <;> simp [Ty.eraseRegions] at h
      exact .refMut ρ _ (ih h)
    | rawPtr _ ih =>
      cases τ₂ <;> simp [Ty.eraseRegions] at h
      exact .rawPtr (ih h)
    | unsafeCell _ ih =>
      cases τ₂ <;> simp [Ty.eraseRegions] at h
      exact .unsafeCell (ih h)
    | adt s =>
      cases τ₂ with
      | adt s' =>
        simp [Ty.eraseRegions] at h
        exact .adt (LLBC.adtSpecEqUpToRegions_iff_eraseRegions_eq.mpr h)
      | _ => simp [Ty.eraseRegions] at h

theorem sizeof_eq_of_eqUpToRegions {τ₁ τ₂ : Ty} (h : EqUpToRegions τ₁ τ₂) :
    τ₁.sizeof = τ₂.sizeof := by
  induction h with
  | adt h => exact LLBC.AdtSpec.EqUpToRegions.sizeof_eq h
  | _ => simp [Ty.sizeof, *]

/-! ## State-Aware Value Typing & Environment Type Preservation (`stateValTy`, `envTypesPreserved`) -/

/-- Search a value for the underlying value of a shared loan `^ˢℓ w`. -/
def Val.findSharedLoan? (ℓ : Loan) : Val → Option Val
  | .loanShr ℓ' w =>
    if ℓ' == ℓ then some w else w.findSharedLoan? ℓ
  | .pair v₀ v₁ => v₀.findSharedLoan? ℓ <|> v₁.findSharedLoan? ℓ
  | .left v _ | .right v _ | .borrowMut _ v => v.findSharedLoan? ℓ
  | .lit _ | .rawPtr _ _ _ | .bot _ | .loanMut _ _ | .borrowShr _ _ | .borrowRes _ _ | .sym _ _ | .symB _ _ | .ignored _ => none

/-- Count `.loanShr` nodes inside a value. -/
def Val.countLoanShrNodes : Val → Nat
  | .loanShr _ v => 1 + v.countLoanShrNodes
  | .pair v₀ v₁ => v₀.countLoanShrNodes + v₁.countLoanShrNodes
  | .left v _ | .right v _ | .borrowMut _ v => v.countLoanShrNodes
  | _ => 0

/-- Count total `.loanShr` nodes across a list of values. -/
def valListLoanShrCount : List Val → Nat
  | [] => 0
  | v :: vs => v.countLoanShrNodes + valListLoanShrCount vs

/-- Count total `.loanShr` nodes across all values in a list of region abstractions. -/
def absListLoanShrCount : List RegionAbs → Nat
  | [] => 0
  | A :: As => valListLoanShrCount A.vals + absListLoanShrCount As

/-- Single structural pass of `Val.expandShrLoansAux`: replaces each top-level or nested
    `.borrowShr ℓ τ` found in `As` using `recFuel`, matching `v` structurally so all
    non-`.borrowShr` constructors reduce definitionally. -/
def Val.expandShrLoansStep (As : List RegionAbs) (recFuel : Val → Val) : Val → Val
  | .pair v₀ v₁ => .pair (v₀.expandShrLoansStep As recFuel) (v₁.expandShrLoansStep As recFuel)
  | .left v τ => .left (v.expandShrLoansStep As recFuel) τ
  | .right v τ => .right (v.expandShrLoansStep As recFuel) τ
  | .borrowMut ℓ v => .borrowMut ℓ (v.expandShrLoansStep As recFuel)
  | .loanShr ℓ v => .loanShr ℓ (v.expandShrLoansStep As recFuel)
  | .borrowShr ℓ τ =>
    match As.findSome? (fun A => A.vals.findSome? (Val.findSharedLoan? ℓ)) with
    | some w => recFuel w
    | none => .borrowShr ℓ τ
  | v => v

/-- Fuel-bounded recursive expansion of `.borrowShr ℓ τ` in `v` via shared loans in `As`.
    Uses structural recursion on `fuel` over `Val.expandShrLoansStep` so all constructors
    reduce definitionally at `fuel + 1` (and hence in `Val.expandShrLoans`). -/
def Val.expandShrLoansAux (As : List RegionAbs) : Nat → Val → Val
  | 0, v => v
  | fuel + 1, v => v.expandShrLoansStep As (fun w => w.expandShrLoansAux As fuel)

/-- Recursively replace `.borrowShr ℓ τ` in `v` with the value `w` of `.loanShr ℓ w` in `As` when present. -/
def Val.expandShrLoans (As : List RegionAbs) (v : Val) : Val :=
  v.expandShrLoansStep As (fun w => w.expandShrLoansAux As (absListLoanShrCount As))

section ExpandShrLoansLemmas

@[simp]
theorem Val.expandShrLoansAux_lit (As : List RegionAbs) (fuel : Nat) (l : Lit) :
    (Val.lit l).expandShrLoansAux As fuel = .lit l := by
  cases fuel <;> rfl

@[simp]
theorem Val.expandShrLoansAux_rawPtr (As : List RegionAbs) (fuel bi off : Nat) (τ : Ty) :
    (Val.rawPtr bi off τ).expandShrLoansAux As fuel = .rawPtr bi off τ := by
  cases fuel <;> rfl

@[simp]
theorem Val.expandShrLoansAux_left (As : List RegionAbs) (fuel : Nat) (v : Val) (τ₁ : Ty) :
    (Val.left v τ₁).expandShrLoansAux As fuel = .left (v.expandShrLoansAux As fuel) τ₁ := by
  cases fuel <;> rfl

@[simp]
theorem Val.expandShrLoansAux_right (As : List RegionAbs) (fuel : Nat) (v : Val) (τ₀ : Ty) :
    (Val.right v τ₀).expandShrLoansAux As fuel = .right (v.expandShrLoansAux As fuel) τ₀ := by
  cases fuel <;> rfl

@[simp]
theorem Val.expandShrLoansAux_pair (As : List RegionAbs) (fuel : Nat) (v₀ v₁ : Val) :
    (Val.pair v₀ v₁).expandShrLoansAux As fuel =
      .pair (v₀.expandShrLoansAux As fuel) (v₁.expandShrLoansAux As fuel) := by
  cases fuel <;> rfl

@[simp]
theorem Val.expandShrLoansAux_bot (As : List RegionAbs) (fuel : Nat) (τ : Ty) :
    (Val.bot τ).expandShrLoansAux As fuel = .bot τ := by
  cases fuel <;> rfl

@[simp]
theorem Val.expandShrLoansAux_loanMut (As : List RegionAbs) (fuel : Nat) (ℓ : Loan) (τ : Ty) :
    (Val.loanMut ℓ τ).expandShrLoansAux As fuel = .loanMut ℓ τ := by
  cases fuel <;> rfl

@[simp]
theorem Val.expandShrLoansAux_borrowMut (As : List RegionAbs) (fuel : Nat) (ℓ : Loan) (v : Val) :
    (Val.borrowMut ℓ v).expandShrLoansAux As fuel = .borrowMut ℓ (v.expandShrLoansAux As fuel) := by
  cases fuel <;> rfl

@[simp]
theorem Val.expandShrLoansAux_loanShr (As : List RegionAbs) (fuel : Nat) (ℓ : Loan) (v : Val) :
    (Val.loanShr ℓ v).expandShrLoansAux As fuel = .loanShr ℓ (v.expandShrLoansAux As fuel) := by
  cases fuel <;> rfl

@[simp]
theorem Val.expandShrLoansAux_borrowRes (As : List RegionAbs) (fuel : Nat) (ℓ : Loan) (τ : Ty) :
    (Val.borrowRes ℓ τ).expandShrLoansAux As fuel = .borrowRes ℓ τ := by
  cases fuel <;> rfl

@[simp]
theorem Val.expandShrLoansAux_sym (As : List RegionAbs) (fuel : Nat) (σ : SymId) (τ : Ty) :
    (Val.sym σ τ).expandShrLoansAux As fuel = .sym σ τ := by
  cases fuel <;> rfl

@[simp]
theorem Val.expandShrLoansAux_symB (As : List RegionAbs) (fuel : Nat) (σ : SymId) (τ : Ty) :
    (Val.symB σ τ).expandShrLoansAux As fuel = .symB σ τ := by
  cases fuel <;> rfl

@[simp]
theorem Val.expandShrLoansAux_ignored (As : List RegionAbs) (fuel : Nat) (τ : Ty) :
    (Val.ignored τ).expandShrLoansAux As fuel = .ignored τ := by
  cases fuel <;> rfl

@[simp]
theorem Val.expandShrLoansAux_mkSym (As : List RegionAbs) (fuel : Nat) (σ : SymId) (τ : Ty) :
    (Val.mkSym σ τ).expandShrLoansAux As fuel = Val.mkSym σ τ := by
  cases h : τ.hasBorrows <;> simp [Val.mkSym, h]

@[simp]
theorem Val.expandShrLoansAux_zero (As : List RegionAbs) (v : Val) :
    v.expandShrLoansAux As 0 = v := by
  induction v with
  | pair _ _ ih₀ ih₁ => simp [ih₀, ih₁]
  | left _ _ ih | right _ _ ih | borrowMut _ _ ih | loanShr _ _ ih => simp [ih]
  | _ => rfl

@[simp]
theorem Val.expandShrLoansAux_borrowShr_succ (As : List RegionAbs) (fuel : Nat) (ℓ : Loan) (τ : Ty) :
    (Val.borrowShr ℓ τ).expandShrLoansAux As (fuel + 1) =
      match As.findSome? (fun A => A.vals.findSome? (Val.findSharedLoan? ℓ)) with
      | some w => w.expandShrLoansAux As fuel
      | none => .borrowShr ℓ τ := rfl

theorem Val.expandShrLoansAux_borrowShr_of_some {As : List RegionAbs} {fuel : Nat} {ℓ : Loan}
    {τ : Ty} {w : Val}
    (h : As.findSome? (fun A => A.vals.findSome? (Val.findSharedLoan? ℓ)) = some w) :
    (Val.borrowShr ℓ τ).expandShrLoansAux As (fuel + 1) = w.expandShrLoansAux As fuel := by
  simp [h]

theorem Val.expandShrLoansAux_borrowShr_of_none {As : List RegionAbs} {fuel : Nat} {ℓ : Loan}
    {τ : Ty}
    (h : As.findSome? (fun A => A.vals.findSome? (Val.findSharedLoan? ℓ)) = none) :
    (Val.borrowShr ℓ τ).expandShrLoansAux As (fuel + 1) = .borrowShr ℓ τ := by
  simp [h]

@[simp]
theorem Val.expandShrLoans_lit (As : List RegionAbs) (l : Lit) :
    (Val.lit l).expandShrLoans As = .lit l :=
  Val.expandShrLoansAux_lit As (absListLoanShrCount As + 1) l

@[simp]
theorem Val.expandShrLoans_rawPtr (As : List RegionAbs) (bi off : Nat) (τ : Ty) :
    (Val.rawPtr bi off τ).expandShrLoans As = .rawPtr bi off τ :=
  Val.expandShrLoansAux_rawPtr As (absListLoanShrCount As + 1) bi off τ

@[simp]
theorem Val.expandShrLoans_left (As : List RegionAbs) (v : Val) (τ₁ : Ty) :
    (Val.left v τ₁).expandShrLoans As = .left (v.expandShrLoans As) τ₁ := rfl

@[simp]
theorem Val.expandShrLoans_right (As : List RegionAbs) (v : Val) (τ₀ : Ty) :
    (Val.right v τ₀).expandShrLoans As = .right (v.expandShrLoans As) τ₀ := rfl

@[simp]
theorem Val.expandShrLoans_pair (As : List RegionAbs) (v₀ v₁ : Val) :
    (Val.pair v₀ v₁).expandShrLoans As = .pair (v₀.expandShrLoans As) (v₁.expandShrLoans As) := rfl

@[simp]
theorem Val.expandShrLoans_bot (As : List RegionAbs) (τ : Ty) :
    (Val.bot τ).expandShrLoans As = .bot τ :=
  Val.expandShrLoansAux_bot As (absListLoanShrCount As + 1) τ

@[simp]
theorem Val.expandShrLoans_loanMut (As : List RegionAbs) (ℓ : Loan) (τ : Ty) :
    (Val.loanMut ℓ τ).expandShrLoans As = .loanMut ℓ τ :=
  Val.expandShrLoansAux_loanMut As (absListLoanShrCount As + 1) ℓ τ

@[simp]
theorem Val.expandShrLoans_borrowMut (As : List RegionAbs) (ℓ : Loan) (v : Val) :
    (Val.borrowMut ℓ v).expandShrLoans As = .borrowMut ℓ (v.expandShrLoans As) := rfl

@[simp]
theorem Val.expandShrLoans_loanShr (As : List RegionAbs) (ℓ : Loan) (v : Val) :
    (Val.loanShr ℓ v).expandShrLoans As = .loanShr ℓ (v.expandShrLoans As) := rfl

@[simp]
theorem Val.expandShrLoans_borrowRes (As : List RegionAbs) (ℓ : Loan) (τ : Ty) :
    (Val.borrowRes ℓ τ).expandShrLoans As = .borrowRes ℓ τ :=
  Val.expandShrLoansAux_borrowRes As (absListLoanShrCount As + 1) ℓ τ

@[simp]
theorem Val.expandShrLoans_sym (As : List RegionAbs) (σ : SymId) (τ : Ty) :
    (Val.sym σ τ).expandShrLoans As = .sym σ τ :=
  Val.expandShrLoansAux_sym As (absListLoanShrCount As + 1) σ τ

@[simp]
theorem Val.expandShrLoans_symB (As : List RegionAbs) (σ : SymId) (τ : Ty) :
    (Val.symB σ τ).expandShrLoans As = .symB σ τ :=
  Val.expandShrLoansAux_symB As (absListLoanShrCount As + 1) σ τ

@[simp]
theorem Val.expandShrLoans_ignored (As : List RegionAbs) (τ : Ty) :
    (Val.ignored τ).expandShrLoans As = .ignored τ :=
  Val.expandShrLoansAux_ignored As (absListLoanShrCount As + 1) τ

@[simp]
theorem Val.expandShrLoans_mkSym (As : List RegionAbs) (σ : SymId) (τ : Ty) :
    (Val.mkSym σ τ).expandShrLoans As = Val.mkSym σ τ :=
  Val.expandShrLoansAux_mkSym As (absListLoanShrCount As + 1) σ τ

@[simp]
theorem Val.expandShrLoans_borrowShr (As : List RegionAbs) (ℓ : Loan) (τ : Ty) :
    (Val.borrowShr ℓ τ).expandShrLoans As =
      match As.findSome? (fun A => A.vals.findSome? (Val.findSharedLoan? ℓ)) with
      | some w => w.expandShrLoansAux As (absListLoanShrCount As)
      | none => .borrowShr ℓ τ := rfl

theorem Val.expandShrLoans_borrowShr_of_some {As : List RegionAbs} {ℓ : Loan} {τ : Ty} {w : Val}
    (h : As.findSome? (fun A => A.vals.findSome? (Val.findSharedLoan? ℓ)) = some w) :
    (Val.borrowShr ℓ τ).expandShrLoans As = w.expandShrLoansAux As (absListLoanShrCount As) := by
  simp [h]

theorem Val.expandShrLoans_borrowShr_of_none {As : List RegionAbs} {ℓ : Loan} {τ : Ty}
    (h : As.findSome? (fun A => A.vals.findSome? (Val.findSharedLoan? ℓ)) = none) :
    (Val.borrowShr ℓ τ).expandShrLoans As = .borrowShr ℓ τ := by
  simp [h]

theorem Val.allLoansShr_length_eq_countLoanShrNodes (v : Val) :
    v.allLoansShr.length = v.countLoanShrNodes := by
  induction v <;> simp [Val.allLoansShr, Val.countLoanShrNodes, *] <;> omega

theorem valListLoanShrCount_eq_flatMap_length (vs : List Val) :
    (vs.flatMap Val.allLoansShr).length = valListLoanShrCount vs := by
  induction vs with
  | nil => rfl
  | cons v vs ih =>
    simp [valListLoanShrCount, Val.allLoansShr_length_eq_countLoanShrNodes, ih]

theorem absListLoanShrCount_eq_flatMap_length (As : List RegionAbs) :
    (As.flatMap (fun A => A.vals.flatMap Val.allLoansShr)).length = absListLoanShrCount As := by
  induction As with
  | nil => rfl
  | cons A As ih =>
    simp only [List.flatMap_cons, List.length_append, absListLoanShrCount,
      valListLoanShrCount_eq_flatMap_length, ih]

theorem Val.countLoanShrNodes_pos_of_findSharedLoan? {v w : Val} {ℓ : Loan}
    (h : v.findSharedLoan? ℓ = some w) : 1 ≤ v.countLoanShrNodes := by
  induction v generalizing w with
  | loanShr _ u =>
    simp only [Val.countLoanShrNodes]
    omega
  | pair v₀ v₁ ih₀ ih₁ =>
    simp only [Val.findSharedLoan?] at h
    cases h₀ : v₀.findSharedLoan? ℓ with
    | some _ => have := ih₀ h₀; simp [Val.countLoanShrNodes]; omega
    | none => simp only [h₀] at h; have := ih₁ h; simp [Val.countLoanShrNodes]; omega
  | left _ _ ih | right _ _ ih | borrowMut _ _ ih =>
    exact ih h
  | _ => simp [Val.findSharedLoan?] at h

private theorem nodup_length_le_of_subset {α : Type _} [DecidableEq α] {l₁ l₂ : List α}
    (hnd : l₁.Nodup) (hsub : ∀ x ∈ l₁, x ∈ l₂) : l₁.length ≤ l₂.length := by
  induction l₁ generalizing l₂ with
  | nil => simp
  | cons a t ih =>
    have ha : a ∈ l₂ := hsub a List.mem_cons_self
    obtain ⟨hnot, hnd'⟩ := List.nodup_cons.mp hnd
    have hsub' : ∀ x ∈ t, x ∈ l₂.erase a := fun x hx =>
      (List.mem_erase_of_ne (fun he => hnot (by subst he; exact hx))).mpr
        (hsub x (List.mem_cons_of_mem a hx))
    have hlen := ih hnd' hsub'
    have hperm := (List.perm_cons_erase ha).length_eq
    simp only [List.length_cons] at hperm ⊢
    omega

theorem absListLoanShrCount_ge_of_nodup_loans {As : List RegionAbs} {ls : List Loan}
    (hnd : ls.Nodup)
    (hmem : ∀ ℓ ∈ ls, ∃ A ∈ As, ∃ z ∈ A.vals, z.containsLoanShr ℓ = Bool.true) :
    ls.length ≤ absListLoanShrCount As := by
  rw [← absListLoanShrCount_eq_flatMap_length]
  refine nodup_length_le_of_subset hnd fun ℓ hℓ => ?_
  obtain ⟨A, hA, z, hz, hc⟩ := hmem ℓ hℓ
  exact List.mem_flatMap.mpr ⟨A, hA, List.mem_flatMap.mpr ⟨z, hz, Val.mem_allLoansShr_iff.mpr hc⟩⟩

end ExpandShrLoansLemmas

/-- Search the environment and region abstractions of `Ω` for the underlying value of a shared loan `^ˢℓ w`. -/
def State.findSharedLoanVal? (Ω : State) (ℓ : Loan) : Option Val :=
  let envMatch := (Iris.Std.FiniteMap.toList (M := StateF) Ω.env).findSome? (fun (_, v) => v.findSharedLoan? ℓ)
  let absMatch := Ω.abs.findSome? (fun A => A.vals.findSome? (fun v => v.findSharedLoan? ℓ))
  envMatch <|> absMatch

/-- Region-erased LLBC# type of a value `v` (context-free, since `borrow^{s,r}` carry their pointee type). -/
def stateValTy (_Ω : State) (v : Val) : Ty :=
  v.ty.eraseRegions

@[simp]
theorem stateValTy_eq (Ω : State) (v : Val) :
    stateValTy Ω v = v.ty.eraseRegions := rfl

@[simp]
theorem stateValTy_eraseRegions (Ω : State) (v : Val) :
    (stateValTy Ω v).eraseRegions = stateValTy Ω v :=
  Ty.eraseRegions_idem v.ty

@[simp]
theorem eqUpToRegions_eraseRegions_left_iff {τ₁ τ₂ : Ty} :
    EqUpToRegions τ₁.eraseRegions τ₂ ↔ EqUpToRegions τ₁ τ₂ := by
  simp [eqUpToRegions_iff_eraseRegions_eq]

@[simp]
theorem eqUpToRegions_eraseRegions_right_iff {τ₁ τ₂ : Ty} :
    EqUpToRegions τ₁ τ₂.eraseRegions ↔ EqUpToRegions τ₁ τ₂ := by
  simp [eqUpToRegions_iff_eraseRegions_eq]

@[simp]
theorem eqUpToRegions_stateValTy_iff {Ω : State} {v : Val} {τ : Ty} :
    EqUpToRegions (stateValTy Ω v) τ ↔ EqUpToRegions v.ty τ := by
  simp [stateValTy_eq, eqUpToRegions_iff_eraseRegions_eq]

@[simp]
theorem eqUpToRegions_stateValTy_right_iff {Ω : State} {τ : Ty} {v : Val} :
    EqUpToRegions τ (stateValTy Ω v) ↔ EqUpToRegions τ v.ty := by
  simp [stateValTy_eq, eqUpToRegions_iff_eraseRegions_eq]

/-- Whether a value is `⊥_τ` (`.bot τ`). -/
def Val.isBot : Val → Bool
  | .bot _ => Bool.true
  | _ => Bool.false

/-- Check whether every environment variable present in both `Ω` and `Ω'` preserves its
LLBC# type up to region annotations (`EqUpToRegions`). -/
def State.envTypesPreserved (Ω Ω' : State) : Bool :=
  (Iris.Std.FiniteMap.toList (M := StateF) Ω.env).all (fun (id, w) =>
    match Ω' id with
    | some w' => decide (EqUpToRegions (stateValTy Ω' w') (stateValTy Ω w))
    | none => Bool.true)

@[simp]
theorem State.envTypesPreserved_refl (Ω : State) :
    Ω.envTypesPreserved Ω = Bool.true := by
  simp only [State.envTypesPreserved, List.all_eq_true]
  intro ⟨id, w⟩ hmem
  have hget : Ω id = some w :=
    (Iris.Std.LawfulFiniteMap.toList_get (M := StateF) (m := Ω.env) (k := id) (v := w)).mp hmem
  simp [hget, EqUpToRegions.refl]

theorem State.eqUpToRegions_of_envTypesPreserved {Ω Ω' : State}
    (h : Ω.envTypesPreserved Ω' = Bool.true) {id : Ident} {w w' : Val}
    (hw : Ω id = some w) (hw' : Ω' id = some w') :
    EqUpToRegions (stateValTy Ω' w') (stateValTy Ω w) := by
  simp only [State.envTypesPreserved, List.all_eq_true] at h
  have hmem : (id, w) ∈ Iris.Std.FiniteMap.toList (M := StateF) Ω.env :=
    (Iris.Std.LawfulFiniteMap.toList_get (M := StateF) (m := Ω.env) (k := id) (v := w)).mpr hw
  have hspec := h (id, w) hmem
  simp only [hw', decide_eq_true_eq] at hspec
  exact hspec

theorem State.stateValTy_eq_of_envTypesPreserved {Ω Ω' : State}
    (h : Ω.envTypesPreserved Ω' = Bool.true) {id : Ident} {w w' : Val}
    (hw : Ω id = some w) (hw' : Ω' id = some w') :
    stateValTy Ω' w' = stateValTy Ω w := by
  have hrel := State.eqUpToRegions_of_envTypesPreserved h hw hw'
  have her := eqUpToRegions_iff_eraseRegions_eq.mp hrel
  rw [stateValTy_eraseRegions, stateValTy_eraseRegions] at her
  exact her

end LeanDev.LLBCSharp
