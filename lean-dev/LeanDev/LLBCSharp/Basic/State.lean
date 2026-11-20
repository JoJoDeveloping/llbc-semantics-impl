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

/-- Construct a concrete/environment-only state from `env : Env`. -/
def ofEnv (env : Env) : State :=
  { env := env, abs := [] }

/-- Pure concrete LLBC state: no region abstractions (`abs = []`) and all bound values are concrete. -/
def isConcrete (Ω : State) : Prop :=
  Ω.abs = [] ∧ ∀ id v, Ω id = some v → v.isConcrete = Bool.true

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

/-- Remove region abstraction `absId` from `Ω.abs`. -/
def removeAbs (Ω : State) (absId : AbsId) : State :=
  { Ω with abs := Ω.abs.filter (fun A => A.absId != absId) }

/-- Replace the value list of region abstraction `absId` with `vals'`. -/
def updateAbsVals (Ω : State) (absId : AbsId) (vals' : List Val) : State :=
  { Ω with abs := Ω.abs.map (fun A => if A.absId == absId then { A with vals := vals' } else A) }

/-- Pointwise loan identifier substitution `[ℓ_new / ℓ_old] Ω`. -/
def substLoan (Ω : State) (ℓ_new ℓ_old : Loan) : State :=
  { env := Iris.Std.PartialMap.map (M := StateF) (Val.substLoan ℓ_new ℓ_old) Ω.env
    abs := Ω.abs.map (RegionAbs.substLoan ℓ_new ℓ_old) }

/-- Pointwise symbolic value substitution `[w / σ] Ω`. -/
def substSym (Ω : State) (σ : SymId) (w : Val) : State :=
  { env := Iris.Std.PartialMap.map (M := StateF) (Val.substSym σ w) Ω.env
    abs := Ω.abs.map (RegionAbs.substSym σ w) }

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
theorem ofEnv_abs (env : Env) : (State.ofEnv env).abs = [] := rfl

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

/-- Whether any borrow (`borrow^m`, `borrow^s`, or `borrow^r`) appears anywhere in `Ω` (in `env` or in `abs`). -/
def containsAnyBorrow (Ω : State) : Prop :=
  (∃ id v, Ω id = some v ∧ v.hasNoBorrows = Bool.false) ∨
  (∃ A ∈ Ω.abs, ∃ v ∈ A.vals, v.hasNoBorrows = Bool.false)

/-- Upper bound contribution of an identifier `id` for variable shifting:
    `x.toList.length + 1` for `.var x`, and `0` for `.unnamed _`. -/
def _root_.LeanDev.LLBCSharp.Ident.varShiftBound : Ident → Nat
  | .var x => x.toList.length + 1
  | .unnamed _ => 0

/-- Canonical shift amount `k` such that `shiftVar k x` is fresh in `Ω` for every variable `x`
    whenever `Ω` has at least one bound program variable, and `0` when `Ω` has no bound program variables. -/
def freshVarShift (Ω : State) : Nat :=
  (Iris.Std.FiniteMap.toList (M := StateF) Ω.env).foldr (fun p acc => max p.1.varShiftBound acc) 0

private theorem foldr_varShiftBound_le_iff (xs : List (Ident × Val)) (k : Nat) :
    xs.foldr (fun p acc => max p.1.varShiftBound acc) 0 ≤ k ↔
      ∀ p ∈ xs, p.1.varShiftBound ≤ k := by
  induction xs with
  | nil => simp
  | cons hd tl ih =>
    simp only [List.foldr_cons, Nat.max_le, ih, List.mem_cons, forall_eq_or_imp]

theorem freshVarShift_le_iff (Ω : State) (k : Nat) :
    Ω.freshVarShift ≤ k ↔ ∀ x : Var, (Ω (.var x)).isSome → x.toList.length + 1 ≤ k := by
  simp only [freshVarShift, foldr_varShiftBound_le_iff]
  constructor
  · intro h x hx
    obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp hx
    have hmem : (Ident.var x, v) ∈ Iris.Std.FiniteMap.toList (M := StateF) Ω.env :=
      (Iris.Std.LawfulFiniteMap.toList_get (M := StateF) (m := Ω.env) (k := .var x) (v := v)).mpr hv
    exact h (Ident.var x, v) hmem
  · intro h ⟨id, v⟩ hmem
    have hv : Ω id = some v :=
      (Iris.Std.LawfulFiniteMap.toList_get (M := StateF) (m := Ω.env) (k := id) (v := v)).mp hmem
    cases id with
    | unnamed _ => exact Nat.zero_le k
    | var x =>
      exact h x (by simp [hv])

theorem freshVarShift_eq_of_var_dom_iff {Ω₁ Ω₂ : State}
    (hdom : ∀ x : Var, (Ω₁ (.var x)).isSome ↔ (Ω₂ (.var x)).isSome) :
    Ω₁.freshVarShift = Ω₂.freshVarShift := by
  apply Nat.le_antisymm
  · rw [freshVarShift_le_iff]
    intro x hx
    exact (freshVarShift_le_iff Ω₂ Ω₂.freshVarShift).mp (Nat.le_refl _) x ((hdom x).mp hx)
  · rw [freshVarShift_le_iff]
    intro x hx
    exact (freshVarShift_le_iff Ω₁ Ω₁.freshVarShift).mp (Nat.le_refl _) x ((hdom x).mpr hx)

@[simp]
theorem freshVarShift_empty : State.empty.freshVarShift = 0 := by
  rw [← Nat.le_zero, freshVarShift_le_iff]
  intro x hx
  simp at hx

@[simp]
theorem freshVarShift_set_unnamed (Ω : State) (u : Unnamed) (v : Val) :
    (Ω.set (.unnamed u) v).freshVarShift = Ω.freshVarShift := by
  apply freshVarShift_eq_of_var_dom_iff
  intro x
  simp

@[simp]
theorem freshVarShift_erase_unnamed (Ω : State) (u : Unnamed) :
    (Ω.erase (.unnamed u)).freshVarShift = Ω.freshVarShift := by
  apply freshVarShift_eq_of_var_dom_iff
  intro x
  simp

@[simp]
theorem freshVarShift_pushAbs (Ω : State) (A : RegionAbs) :
    (Ω.pushAbs A).freshVarShift = Ω.freshVarShift := rfl

@[simp]
theorem freshVarShift_pushAbsList (Ω : State) (As : List RegionAbs) :
    (Ω.pushAbsList As).freshVarShift = Ω.freshVarShift := rfl

@[simp]
theorem freshVarShift_removeAbs (Ω : State) (absId : AbsId) :
    (Ω.removeAbs absId).freshVarShift = Ω.freshVarShift := rfl

@[simp]
theorem freshVarShift_substLoan (Ω : State) (ℓ_new ℓ_old : Loan) :
    (Ω.substLoan ℓ_new ℓ_old).freshVarShift = Ω.freshVarShift := by
  apply freshVarShift_eq_of_var_dom_iff
  intro x
  simp

@[simp]
theorem freshVarShift_substSym (Ω : State) (σ : SymId) (w : Val) :
    (Ω.substSym σ w).freshVarShift = Ω.freshVarShift := by
  apply freshVarShift_eq_of_var_dom_iff
  intro x
  simp

theorem freshVarShift_fresh (Ω : State) (x : Var) :
    Ω (.var (shiftVar Ω.freshVarShift x)) = none := by
  cases h : Ω (.var (shiftVar Ω.freshVarShift x)) with
  | none => rfl
  | some v =>
    have hle := (freshVarShift_le_iff Ω Ω.freshVarShift).mp (Nat.le_refl _)
      (shiftVar Ω.freshVarShift x) (by simp [h])
    rw [shiftVar_length] at hle
    omega

end State

namespace State

theorem set_self (Ω : State) (id : Ident) (w : Val) :
    (Ω.set id w) id = some w := by
  simp

theorem set_ne (Ω : State) {id id' : Ident} (w : Val) (hne : id' ≠ id) :
    (Ω.set id w) id' = Ω id' := by
  simp [hne]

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

end State

/-! ## Finite-Domain Freshness Existence (`FreshLoan`, `FreshSym`, `FreshAbsId`, `Unnamed`) -/

/-- Maximum loan identifier occurring anywhere in `Ω` (or `0` if none). -/
def State.maxLoan (Ω : State) : Nat :=
  max
    ((Iris.Std.FiniteMap.toList (M := StateF) Ω.env).foldr (fun kv acc => max kv.2.maxLoan acc) 0)
    (Ω.abs.foldr (fun A acc => max (A.vals.foldr (fun v acc' => max v.maxLoan acc') 0) acc) 0)

theorem foldr_val_maxLoan_le {vs : List Val} {v : Val} (hv : v ∈ vs) :
    v.maxLoan ≤ vs.foldr (fun v acc => max v.maxLoan acc) 0 := by
  induction vs with
  | nil => nomatch hv
  | cons hd tl ih =>
    rcases List.mem_cons.mp hv with rfl | htl
    · exact Nat.le_max_left _ _
    · exact Nat.le_trans (ih htl) (Nat.le_max_right _ _)

theorem foldr_abs_maxLoan_le {As : List RegionAbs} {A : RegionAbs} {v : Val}
    (hA : A ∈ As) (hv : v ∈ A.vals) :
    v.maxLoan ≤ As.foldr (fun A acc => max (A.vals.foldr (fun v acc' => max v.maxLoan acc') 0) acc) 0 := by
  induction As with
  | nil => nomatch hA
  | cons hd tl ih =>
    rcases List.mem_cons.mp hA with rfl | htl
    · exact Nat.le_trans (foldr_val_maxLoan_le hv) (Nat.le_max_left _ _)
    · exact Nat.le_trans (ih htl) (Nat.le_max_right _ _)

theorem foldr_env_maxLoan_le {xs : List (Ident × Val)} {id : Ident} {v : Val}
    (hmem : (id, v) ∈ xs) :
    v.maxLoan ≤ xs.foldr (fun kv acc => max kv.2.maxLoan acc) 0 := by
  induction xs with
  | nil => nomatch hmem
  | cons hd tl ih =>
    rcases List.mem_cons.mp hmem with rfl | htl
    · exact Nat.le_max_left _ _
    · exact Nat.le_trans (ih htl) (Nat.le_max_right _ _)

theorem State.le_maxLoan_of_containsLoan {Ω : State} {ℓ : Loan}
    (h : Ω.containsLoan ℓ) :
    ℓ ≤ Ω.maxLoan := by
  rcases h with ⟨id, v, hlook, hcon⟩ | ⟨A, hA, hcon⟩
  · have hmem : (id, v) ∈ Iris.Std.FiniteMap.toList (M := StateF) Ω.env :=
      (Iris.Std.LawfulFiniteMap.toList_get (M := StateF) (m := Ω.env) (k := id) (v := v)).mpr hlook
    exact Nat.le_trans (Val.le_maxLoan_of_containsLoan hcon)
      (Nat.le_trans (foldr_env_maxLoan_le hmem) (Nat.le_max_left _ _))
  · simp only [RegionAbs.containsLoan, List.any_eq_true] at hcon
    obtain ⟨v, hv, hcon_v⟩ := hcon
    exact Nat.le_trans (Val.le_maxLoan_of_containsLoan hcon_v)
      (Nat.le_trans (foldr_abs_maxLoan_le hA hv) (Nat.le_max_right _ _))

theorem State.freshLoan_of_maxLoan_lt {Ω : State} {ℓ : Loan}
    (h : Ω.maxLoan < ℓ) :
    Ω.FreshLoan ℓ := by
  intro hcon
  exact Nat.not_lt_of_ge (State.le_maxLoan_of_containsLoan hcon) h

/-- For any `bound : Nat`, there exists a loan `ℓ > bound` that is fresh in `Ω` (both `env` and `abs`). -/
theorem State.exists_fresh_loan_gt (Ω : State) (bound : Nat) :
    ∃ ℓ : Loan, bound < ℓ ∧ Ω.FreshLoan ℓ :=
  ⟨max bound Ω.maxLoan + 1, by omega, State.freshLoan_of_maxLoan_lt (by omega)⟩

/-- Maximum symbolic ID occurring anywhere in `Ω` (or `0` if none). -/
def State.maxSym (Ω : State) : Nat :=
  max
    ((Iris.Std.FiniteMap.toList (M := StateF) Ω.env).foldr (fun kv acc => max kv.2.maxSym acc) 0)
    (Ω.abs.foldr (fun A acc => max (A.vals.foldr (fun v acc' => max v.maxSym acc') 0) acc) 0)

theorem foldr_val_maxSym_le {vs : List Val} {v : Val} (hv : v ∈ vs) :
    v.maxSym ≤ vs.foldr (fun v acc => max v.maxSym acc) 0 := by
  induction vs with
  | nil => nomatch hv
  | cons hd tl ih =>
    rcases List.mem_cons.mp hv with rfl | htl
    · exact Nat.le_max_left _ _
    · exact Nat.le_trans (ih htl) (Nat.le_max_right _ _)

theorem foldr_abs_maxSym_le {As : List RegionAbs} {A : RegionAbs} {v : Val}
    (hA : A ∈ As) (hv : v ∈ A.vals) :
    v.maxSym ≤ As.foldr (fun A acc => max (A.vals.foldr (fun v acc' => max v.maxSym acc') 0) acc) 0 := by
  induction As with
  | nil => nomatch hA
  | cons hd tl ih =>
    rcases List.mem_cons.mp hA with rfl | htl
    · exact Nat.le_trans (foldr_val_maxSym_le hv) (Nat.le_max_left _ _)
    · exact Nat.le_trans (ih htl) (Nat.le_max_right _ _)

theorem foldr_env_maxSym_le {xs : List (Ident × Val)} {id : Ident} {v : Val}
    (hmem : (id, v) ∈ xs) :
    v.maxSym ≤ xs.foldr (fun kv acc => max kv.2.maxSym acc) 0 := by
  induction xs with
  | nil => nomatch hmem
  | cons hd tl ih =>
    rcases List.mem_cons.mp hmem with rfl | htl
    · exact Nat.le_max_left _ _
    · exact Nat.le_trans (ih htl) (Nat.le_max_right _ _)

theorem State.le_maxSym_of_containsSym {Ω : State} {σ : SymId}
    (h : Ω.containsSym σ) :
    σ ≤ Ω.maxSym := by
  rcases h with ⟨id, v, hlook, hcon⟩ | ⟨A, hA, hcon⟩
  · have hmem : (id, v) ∈ Iris.Std.FiniteMap.toList (M := StateF) Ω.env :=
      (Iris.Std.LawfulFiniteMap.toList_get (M := StateF) (m := Ω.env) (k := id) (v := v)).mpr hlook
    exact Nat.le_trans (Val.le_maxSym_of_containsSym hcon)
      (Nat.le_trans (foldr_env_maxSym_le hmem) (Nat.le_max_left _ _))
  · simp only [RegionAbs.containsSym, List.any_eq_true] at hcon
    obtain ⟨v, hv, hcon_v⟩ := hcon
    exact Nat.le_trans (Val.le_maxSym_of_containsSym hcon_v)
      (Nat.le_trans (foldr_abs_maxSym_le hA hv) (Nat.le_max_right _ _))

theorem State.freshSym_of_maxSym_lt {Ω : State} {σ : SymId}
    (h : Ω.maxSym < σ) :
    Ω.FreshSym σ := by
  intro hcon
  exact Nat.not_lt_of_ge (State.le_maxSym_of_containsSym hcon) h

/-- For any `bound : Nat`, there exists a symbolic ID `σ > bound` that is fresh in `Ω`. -/
theorem State.exists_fresh_sym_gt (Ω : State) (bound : Nat) :
    ∃ σ : SymId, bound < σ ∧ Ω.FreshSym σ :=
  ⟨max bound Ω.maxSym + 1, by omega, State.freshSym_of_maxSym_lt (by omega)⟩

/-- Maximum region abstraction ID occurring in `Ω.abs` (or `0` if none). -/
def State.maxAbsId (Ω : State) : Nat :=
  Ω.abs.foldr (fun A acc => max A.absId acc) 0

theorem foldr_abs_maxAbsId_le {As : List RegionAbs} {A : RegionAbs}
    (hA : A ∈ As) :
    A.absId ≤ As.foldr (fun A acc => max A.absId acc) 0 := by
  induction As with
  | nil => nomatch hA
  | cons hd tl ih =>
    rcases List.mem_cons.mp hA with rfl | htl
    · exact Nat.le_max_left _ _
    · exact Nat.le_trans (ih htl) (Nat.le_max_right _ _)

theorem State.le_maxAbsId_of_containsAbsId {Ω : State} {absId : AbsId}
    (h : Ω.containsAbsId absId) :
    absId ≤ Ω.maxAbsId := by
  obtain ⟨A, hA, rfl⟩ := h
  exact foldr_abs_maxAbsId_le hA

theorem State.freshAbsId_of_maxAbsId_lt {Ω : State} {absId : AbsId}
    (h : Ω.maxAbsId < absId) :
    Ω.FreshAbsId absId := by
  intro hcon
  exact Nat.not_lt_of_ge (State.le_maxAbsId_of_containsAbsId hcon) h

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

theorem State.le_maxUnnamed_of_isSome {Ω : State} {u : Unnamed}
    (h : (Ω (.unnamed u)).isSome = Bool.true) :
    u ≤ Ω.maxUnnamed := by
  cases hle : Nat.decLe u Ω.maxUnnamed with
  | isTrue hle' => exact hle'
  | isFalse hgt =>
    have hlt : Ω.maxUnnamed < u := Nat.lt_of_not_le hgt
    rw [Ω.unnamed_eq_none_of_maxUnnamed_lt hlt] at h
    contradiction

/-- For any `bound : Nat`, there exists a fresh anonymous variable `u > bound` with `Ω (.unnamed u) = none`. -/
theorem State.exists_fresh_unnamed_gt (Ω : State) (bound : Nat) :
    ∃ u : Unnamed, bound < u ∧ Ω (.unnamed u) = none :=
  ⟨max bound Ω.maxUnnamed + 1, by omega, Ω.unnamed_eq_none_of_maxUnnamed_lt (by omega)⟩

/-- There always exists a fresh anonymous variable `u : Unnamed` with `Ω (.unnamed u) = none`. -/
theorem State.exists_fresh_unnamed (Ω : State) :
    ∃ u : Unnamed, Ω (.unnamed u) = none := by
  obtain ⟨u, _, hu⟩ := Ω.exists_fresh_unnamed_gt 0
  exact ⟨u, hu⟩

/-- Given two states `Ω₁` and `Ω₂`, there exists a fresh `u : Unnamed` unbound in both. -/
theorem State.exists_common_fresh_unnamed (Ω₁ Ω₂ : State) :
    ∃ u : Unnamed, Ω₁ (.unnamed u) = none ∧ Ω₂ (.unnamed u) = none :=
  ⟨max Ω₁.maxUnnamed Ω₂.maxUnnamed + 1,
    Ω₁.unnamed_eq_none_of_maxUnnamed_lt (by omega),
    Ω₂.unnamed_eq_none_of_maxUnnamed_lt (by omega)⟩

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

theorem State.findAbs?_removeAbs_self (Ω : State) (absId : AbsId) :
    (Ω.removeAbs absId).findAbs? absId = none := by
  cases Ω with
  | mk env abs =>
    simp only [State.removeAbs, State.findAbs?]
    induction abs with
    | nil => rfl
    | cons B Bs ih =>
      simp only [List.filter_cons]
      by_cases h : B.absId != absId
      · have hfalse : (B.absId == absId) = Bool.false := by
          simpa [bne] using h
        simp [h, hfalse, ih]
      · simp [h, ih]

theorem State.FreshAbsId.of_abs_map_eq {Ω₁ Ω₂ : State} {a : AbsId}
    (heq : Ω₂.abs.map RegionAbs.absId = Ω₁.abs.map RegionAbs.absId)
    (hf : Ω₁.FreshAbsId a) : Ω₂.FreshAbsId a := by
  rintro ⟨B, hB, rfl⟩
  have hmem : B.absId ∈ Ω₂.abs.map RegionAbs.absId := List.mem_map.mpr ⟨B, hB, rfl⟩
  rw [heq] at hmem
  obtain ⟨C, hC, hEq⟩ := List.mem_map.mp hmem
  exact hf ⟨C, hC, hEq⟩

theorem State.containsLoan_iff_four (Ω : State) (ℓ : Loan) :
    Ω.containsLoan ℓ ↔
      Ω.containsLoanShr ℓ ∨ Ω.containsBorrowShrRes ℓ ∨ Ω.containsLoanMut ℓ ∨ Ω.containsBorrowMut ℓ := by
  constructor
  · rintro (⟨id, u, hid, hc⟩ | ⟨A, hA, hc⟩)
    · rcases Val.containsLoan_iff_four.mp hc with h1 | h2 | h3 | h4
      · exact Or.inl (Or.inl ⟨id, u, hid, h1⟩)
      · exact Or.inr (Or.inl (Or.inl ⟨id, u, hid, h2⟩))
      · exact Or.inr (Or.inr (Or.inl (Or.inl ⟨id, u, hid, h3⟩)))
      · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨id, u, hid, h4⟩)))
    · simp only [RegionAbs.containsLoan, List.any_eq_true] at hc
      obtain ⟨u, hu, hc⟩ := hc
      rcases Val.containsLoan_iff_four.mp hc with h1 | h2 | h3 | h4
      · exact Or.inl (Or.inr ⟨A, hA, List.any_eq_true.mpr ⟨u, hu, h1⟩⟩)
      · exact Or.inr (Or.inl (Or.inr ⟨A, hA, List.any_eq_true.mpr ⟨u, hu, h2⟩⟩))
      · exact Or.inr (Or.inr (Or.inl (Or.inr ⟨A, hA, List.any_eq_true.mpr ⟨u, hu, h3⟩⟩)))
      · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨A, hA, List.any_eq_true.mpr ⟨u, hu, h4⟩⟩)))
  · rintro (h1 | h2 | h3 | h4)
    · exact State.containsLoan_of_containsLoanShr h1
    · rcases h2 with ⟨id, u, hid, hc⟩ | ⟨A, hA, hc⟩
      · exact Or.inl ⟨id, u, hid, Val.containsBorrowShrRes_imp_containsLoan hc⟩
      · simp only [RegionAbs.containsBorrowShrRes, List.any_eq_true] at hc
        obtain ⟨u, hu, hc⟩ := hc
        exact Or.inr ⟨A, hA, List.any_eq_true.mpr ⟨u, hu, Val.containsBorrowShrRes_imp_containsLoan hc⟩⟩
    · exact State.containsLoan_of_containsLoanMut h3
    · exact State.containsLoan_of_containsBorrowMut h4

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

theorem State.updateAbsVals_pushAbs_ne (Ω : State) (A : RegionAbs) (a : AbsId) (vals' : List Val)
    (hne : a ≠ A.absId) :
    (Ω.pushAbs A).updateAbsVals a vals' = (Ω.updateAbsVals a vals').pushAbs A := by
  simp only [State.updateAbsVals, State.pushAbs]
  congr 1
  simp only [List.map_append, List.map_singleton]
  have : (A.absId == a) = Bool.false := beq_false_of_ne hne.symm
  simp [this]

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

alias State.updateAbsVals_pushAbs_self_local := State.updateAbsVals_pushAbs_self

theorem State.mem_abs_of_findAbs? {Ω : State} {absId : AbsId} {A : RegionAbs}
    (hA : Ω.findAbs? absId = some A) : A ∈ Ω.abs ∧ A.absId = absId := by
  simp only [State.findAbs?] at hA
  exact ⟨List.mem_of_find?_eq_some hA,
    eq_of_beq (List.find?_some (p := fun (B : RegionAbs) => B.absId == absId) hA)⟩

theorem State.findAbs?_pushAbs_ne (Ω : State) {A : RegionAbs} {absId : AbsId}
    (hne : absId ≠ A.absId) :
    (Ω.pushAbs A).findAbs? absId = Ω.findAbs? absId := by
  cases Ω with
  | mk env abs =>
    simp only [State.pushAbs, State.findAbs?]
    induction abs with
    | nil =>
      have hfalse : (A.absId == absId) = Bool.false := beq_false_of_ne hne.symm
      simp [hfalse]
    | cons B Bs ih =>
      simp only [List.cons_append, List.find?_cons]
      split <;> simp [ih]

theorem State.uniqueAbsAt_of_pushAbs {Ω : State} {A : RegionAbs} {a : AbsId}
    (h : (Ω.pushAbs A).UniqueAbsAt a) : Ω.UniqueAbsAt a := by
  simp only [State.UniqueAbsAt, State.pushAbs] at h ⊢
  rw [List.countP_append] at h
  exact Nat.le_trans (Nat.le_add_right _ _) h

theorem State.findAbs?_pushAbsList_mem_or_old {Ω : State} {As : List RegionAbs}
    {absId : AbsId} {A : RegionAbs}
    (hfind : (Ω.pushAbsList As).findAbs? absId = some A) :
    A ∈ As ∨ Ω.findAbs? absId = some A := by
  simp only [State.findAbs?, State.pushAbsList, List.find?_append] at hfind
  cases h : Ω.abs.find? (fun B => B.absId == absId) with
  | some A' =>
    rw [h] at hfind
    injection hfind with hEq
    subst hEq
    exact Or.inr h
  | none =>
    rw [h] at hfind
    exact Or.inl (List.mem_of_find?_eq_some hfind)

theorem State.findAbs?_pushAbs_eq_or_old {Ω : State} {A₀ : RegionAbs}
    {absId : AbsId} {A : RegionAbs}
    (hfind : (Ω.pushAbs A₀).findAbs? absId = some A) :
    A = A₀ ∨ Ω.findAbs? absId = some A := by
  rcases State.findAbs?_pushAbsList_mem_or_old (As := [A₀]) hfind with hmem | hold
  · exact Or.inl (List.mem_singleton.mp hmem)
  · exact Or.inr hold

theorem State.findAbs?_pushAbsList_of_ne {Ω : State} {As : List RegionAbs}
    {absId : AbsId} (hne : ∀ B ∈ As, absId ≠ B.absId) :
    (Ω.pushAbsList As).findAbs? absId = Ω.findAbs? absId := by
  simp only [State.findAbs?, State.pushAbsList, List.find?_append]
  cases h : Ω.abs.find? (fun B => B.absId == absId) with
  | some A => rfl
  | none =>
    simp only [Option.none_or]
    rw [List.find?_eq_none]
    intro B hB hEq
    exact hne B hB (eq_of_beq hEq).symm

theorem State.updateAbsVals_pushAbsList_of_ne {Ω : State} {As : List RegionAbs}
    {absId : AbsId} (hne : ∀ B ∈ As, absId ≠ B.absId) (vals' : List Val) :
    (Ω.pushAbsList As).updateAbsVals absId vals' = (Ω.updateAbsVals absId vals').pushAbsList As := by
  apply State.ext
  · intro _; rfl
  · simp only [State.updateAbsVals, State.pushAbsList, List.map_append]
    congr 1
    have hmap : As.map (fun A => if A.absId == absId then { A with vals := vals' } else A) = As := by
      induction As with
      | nil => rfl
      | cons B Bs ih =>
        have hne_B : (B.absId == absId) = false := beq_false_of_ne (fun h => hne B (List.mem_cons.mpr (Or.inl rfl)) h.symm)
        simp only [List.map_cons, hne_B, List.cons.injEq]
        exact ⟨rfl, ih (fun C hC => hne C (List.mem_cons_of_mem _ hC))⟩
    rw [hmap]

theorem State.uniqueAbsAt_pushAbsList_of_ne {Ω : State} {As : List RegionAbs}
    {a : AbsId} (hne : ∀ B ∈ As, a ≠ B.absId) :
    (Ω.pushAbsList As).UniqueAbsAt a ↔ Ω.UniqueAbsAt a := by
  simp only [State.UniqueAbsAt, State.pushAbsList, List.countP_append]
  have hzero : As.countP (fun B => B.absId == a) = 0 := by
    rw [List.countP_eq_zero]
    intro B hB
    simp only [Bool.not_eq_true]
    exact beq_false_of_ne (fun h => hne B hB h.symm)
  rw [hzero, Nat.add_zero]

theorem State.UniqueAbsAt.eq_of_findAbs? {Ω : State} {absId : AbsId} {A : RegionAbs}
    (huniq : Ω.UniqueAbsAt absId) (hf : Ω.findAbs? absId = some A) :
    ∀ B ∈ Ω.abs, (B.absId == absId) = Bool.true → B = A := by
  simp only [State.UniqueAbsAt, State.findAbs?] at huniq hf
  generalize Ω.abs = As at huniq hf
  induction As with
  | nil => simp at hf
  | cons C As ih =>
    simp only [List.find?] at hf
    cases hc : C.absId == absId
    · rw [hc] at hf
      have huniq' : As.countP (fun B => B.absId == absId) ≤ 1 := by
        simpa [List.countP_cons, hc] using huniq
      intro B hB hBeq
      rcases List.mem_cons.mp hB with rfl | hB_tl
      · rw [hc] at hBeq; cases hBeq
      · exact ih huniq' hf B hB_tl hBeq
    · rw [hc] at hf; simp only [Option.some.injEq] at hf; subst hf
      have hzero : As.countP (fun B => B.absId == absId) = 0 := by
        simp only [List.countP_cons, hc, ↓reduceIte] at huniq; omega
      intro B hB hBeq
      rcases List.mem_cons.mp hB with rfl | hB_tl
      · rfl
      · exfalso
        have hnone := List.countP_eq_zero.mp hzero B hB_tl
        exact hnone hBeq

theorem eq_of_findAbs?_local {Ω : State} {absId : AbsId} {A : RegionAbs}
    (huniq : Ω.UniqueAbsAt absId) (hf : Ω.findAbs? absId = some A) :
    ∀ B ∈ Ω.abs, B.absId = absId → B = A :=
  fun B hB hEq => State.UniqueAbsAt.eq_of_findAbs? huniq hf B hB (beq_iff_eq.mpr hEq)

alias uniqueAbsAt_eq_of_findAbs := eq_of_findAbs?_local

theorem eq_of_findAbs?_of_uniqueAbsAt {Ω : State} {a : AbsId} {A B : RegionAbs}
    (hfind : Ω.findAbs? a = some A) (huniq : Ω.UniqueAbsAt a)
    (hB : B ∈ Ω.abs) (hEq : B.absId = a) : B = A :=
  eq_of_findAbs?_local huniq hfind B hB hEq

theorem State.updateAbsVals_self_of_findAbs? {Ω : State} {A : RegionAbs}
    (hA : Ω.findAbs? A.absId = some A) (huniq : Ω.UniqueAbsAt A.absId) :
    Ω.updateAbsVals A.absId A.vals = Ω := by
  apply State.ext
  · intro _; rfl
  · simp only [State.updateAbsVals]
    have hBeq := State.UniqueAbsAt.eq_of_findAbs? huniq hA
    generalize Ω.abs = As at hBeq
    induction As with
    | nil => rfl
    | cons B Bs ih =>
      simp only [List.map_cons, List.cons.injEq]
      have hB_mem : B ∈ B :: Bs := by simp
      have ih' := ih (fun C hC => hBeq C (List.mem_cons_of_mem _ hC))
      refine ⟨?_, ih'⟩
      cases hc : B.absId == A.absId
      · rfl
      · have hB_eq : B = A := hBeq B hB_mem hc
        rw [hB_eq]
        simp

theorem State.findAbs?_pushAbsList_of_mem {Ω : State} {As : List RegionAbs} {B : RegionAbs}
    (hfresh : Ω.FreshAbsId B.absId) (hnodup : (As.map RegionAbs.absId).Nodup) (hB : B ∈ As) :
    (Ω.pushAbsList As).findAbs? B.absId = some B := by
  simp only [State.findAbs?, State.pushAbsList, List.find?_append]
  have hnone : Ω.abs.find? (fun C => C.absId == B.absId) = none :=
    List.find?_eq_none.mpr fun C hC hEq => hfresh ⟨C, hC, eq_of_beq hEq⟩
  rw [hnone, Option.none_or]
  induction As with
  | nil => nomatch hB
  | cons A As ih =>
    simp only [List.map_cons, List.nodup_cons] at hnodup
    rcases List.mem_cons.mp hB with rfl | hB_tl
    · simp [List.find?]
    · have hne : (A.absId == B.absId) = Bool.false :=
        beq_false_of_ne fun e => hnodup.1 (e ▸ List.mem_map_of_mem hB_tl)
      simp [List.find?, hne, ih hnodup.2 hB_tl]

theorem findAbs?_pushAbsList_of_mem {Ω : State} {As : List RegionAbs} {B : RegionAbs}
    (hfresh : ∀ A ∈ As, Ω.FreshAbsId A.absId)
    (hnodup : (As.map RegionAbs.absId).Nodup)
    (hB : B ∈ As) :
    (Ω.pushAbsList As).findAbs? B.absId = some B :=
  State.findAbs?_pushAbsList_of_mem (hfresh B hB) hnodup hB

theorem State.updateAbsVals_pushAbsList_of_fresh {Ω : State} {As : List RegionAbs}
    {absId : AbsId} (hfresh : Ω.FreshAbsId absId) (vals' : List Val) :
    (Ω.pushAbsList As).updateAbsVals absId vals' =
      Ω.pushAbsList (As.map (fun C => if C.absId == absId then { C with vals := vals' } else C)) := by
  apply State.ext
  · intro _; rfl
  · simp only [State.updateAbsVals, State.pushAbsList, List.map_append]
    congr 1
    exact RegionAbs.map_set_vals_eq_self fun hm =>
      let ⟨C, hC, hid⟩ := List.mem_map.mp hm
      hfresh ⟨C, hC, hid⟩

theorem updateAbsVals_pushAbsList_of_fresh {Ω : State} (As : List RegionAbs) {a : AbsId}
    (vals' : List Val) (hfresh : Ω.FreshAbsId a) :
    (Ω.pushAbsList As).updateAbsVals a vals' =
      Ω.pushAbsList (As.map (fun C => if C.absId == a then { C with vals := vals' } else C)) :=
  State.updateAbsVals_pushAbsList_of_fresh hfresh vals'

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

abbrev Ty.EqUpToRegions : Ty → Ty → Prop := LeanDev.LLBCSharp.EqUpToRegions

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
  | .bool, .int | .bool, .unit | .bool, .pair _ _ | .bool, .sum _ _ | .bool, .ref _ _ | .bool, .refMut _ _ | .bool, .rawPtr _
  | .int, .bool | .int, .unit | .int, .pair _ _ | .int, .sum _ _ | .int, .ref _ _ | .int, .refMut _ _ | .int, .rawPtr _
  | .unit, .bool | .unit, .int | .unit, .pair _ _ | .unit, .sum _ _ | .unit, .ref _ _ | .unit, .refMut _ _ | .unit, .rawPtr _
  | .pair _ _, .bool | .pair _ _, .int | .pair _ _, .unit | .pair _ _, .sum _ _ | .pair _ _, .ref _ _ | .pair _ _, .refMut _ _ | .pair _ _, .rawPtr _
  | .sum _ _, .bool | .sum _ _, .int | .sum _ _, .unit | .sum _ _, .pair _ _ | .sum _ _, .ref _ _ | .sum _ _, .refMut _ _ | .sum _ _, .rawPtr _
  | .ref _ _, .bool | .ref _ _, .int | .ref _ _, .unit | .ref _ _, .pair _ _ | .ref _ _, .sum _ _ | .ref _ _, .refMut _ _ | .ref _ _, .rawPtr _
  | .refMut _ _, .bool | .refMut _ _, .int | .refMut _ _, .unit | .refMut _ _, .pair _ _ | .refMut _ _, .sum _ _ | .refMut _ _, .ref _ _ | .refMut _ _, .rawPtr _
  | .rawPtr _, .bool | .rawPtr _, .int | .rawPtr _, .unit | .rawPtr _, .pair _ _ | .rawPtr _, .sum _ _ | .rawPtr _, .ref _ _ | .rawPtr _, .refMut _ _ =>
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

/-- Strip all reference wrappers (`&^ρ τ` and `&^ρ mut τ`) recursively from an LLBC# type. -/
def Ty.stripRefs : Ty → Ty
  | .bool => .bool
  | .int => .int
  | .unit => .unit
  | .pair τ₀ τ₁ => .pair τ₀.stripRefs τ₁.stripRefs
  | .sum τ₀ τ₁ => .sum τ₀.stripRefs τ₁.stripRefs
  | .ref _ τ | .refMut _ τ => τ.stripRefs
  | .rawPtr τ => .rawPtr τ.stripRefs

/-- All region variables occurring in an LLBC# type `τ`. -/
def Ty.allRegions : Ty → List RegionVar
  | .bool | .int | .unit | .rawPtr _ => []
  | .pair τ₀ τ₁ | .sum τ₀ τ₁ => τ₀.allRegions ++ τ₁.allRegions
  | .ref ρ τ | .refMut ρ τ => ρ :: τ.allRegions

/-- Whether a type contains any mutable reference `&^ρ mut τ`. -/
def Ty.hasMutBorrows : Ty → Bool
  | .bool | .int | .unit | .rawPtr _ => Bool.false
  | .pair τ₀ τ₁ | .sum τ₀ τ₁ => τ₀.hasMutBorrows || τ₁.hasMutBorrows
  | .ref _ τ => τ.hasMutBorrows
  | .refMut _ _ => Bool.true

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
    induction h <;> simp [Ty.eraseRegions, *]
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

theorem sizeof_eq_of_eqUpToRegions {τ₁ τ₂ : Ty} (h : EqUpToRegions τ₁ τ₂) :
    τ₁.sizeof = τ₂.sizeof := by
  induction h <;> simp [Ty.sizeof, *]

/-! ## State-Aware Value Typing & Environment Type Preservation (`stateValTy`, `envTypesPreserved`) -/

/-- Search a value for the underlying value of a shared loan `^ˢℓ w`. -/
def Val.findSharedLoan? (ℓ : Loan) : Val → Option Val
  | .loanShr ℓ' w =>
    if ℓ' == ℓ then some w else w.findSharedLoan? ℓ
  | .pair v₀ v₁ => v₀.findSharedLoan? ℓ <|> v₁.findSharedLoan? ℓ
  | .left v _ | .right v _ | .borrowMut _ v => v.findSharedLoan? ℓ
  | .lit _ | .rawPtr _ _ _ | .bot _ | .loanMut _ _ | .borrowShr _ _ | .borrowRes _ _ | .sym _ _ | .ignored _ => none

/-- Replace `.borrowShr ℓ τ` in `v` with the value `w` of `.loanShr ℓ w` in `As` when present. -/
def Val.expandShrLoans (As : List RegionAbs) : Val → Val
  | .pair v₀ v₁ => .pair (v₀.expandShrLoans As) (v₁.expandShrLoans As)
  | .left v τ => .left (v.expandShrLoans As) τ
  | .right v τ => .right (v.expandShrLoans As) τ
  | .borrowMut ℓ v => .borrowMut ℓ (v.expandShrLoans As)
  | .loanShr ℓ v => .loanShr ℓ (v.expandShrLoans As)
  | .borrowShr ℓ τ =>
    match As.findSome? (fun A => A.vals.findSome? (Val.findSharedLoan? ℓ)) with
    | some w => w
    | none => .borrowShr ℓ τ
  | v => v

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
