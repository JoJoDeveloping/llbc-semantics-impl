/-
  ITree-Instrumented LLBC# State (`EnvStateITree`)
  First-order `DataVal`/`SemEnv E` state layer replacing `EnvState` (`HLLC`-free).
-/
import LeanDev.LLBCSharp.Basic.Syntax
import LeanDev.LLBCSharp.Basic.Holes
import LeanDev.LLBCSharp.Basic.DataVal
import LeanDev.LLBCSharp.Basic.SemanticsBase
import LeanDev.ITree.ITree

namespace LeanDev.LLBCSharp

/-! ## 1. Structured Variable Keys (`VarKey`) & Active Loan/Borrow Helpers -/

/-- Structured variable keys replacing disambiguated string prefixes. -/
inductive VarKey where
  | prog (x : Var)
  | anon (u : Unnamed)
  | sym (σ : SymId)
  deriving DecidableEq, Repr, Inhabited

/-- Map an LLBC# `Ident` to its structured `VarKey`. -/
def identKey : Ident → VarKey
  | .var x => .prog x
  | .unnamed u => .anon u

@[simp]
theorem identKey_var (x : Var) : identKey (.var x) = .prog x := rfl

@[simp]
theorem identKey_unnamed (u : Unnamed) : identKey (.unnamed u) = .anon u := rfl

@[simp]
theorem identKey_inj {id₁ id₂ : Ident} : identKey id₁ = identKey id₂ ↔ id₁ = id₂ := by
  cases id₁ <;> cases id₂ <;> simp [identKey]

@[simp]
theorem identKey_ne_sym (id : Ident) (σ : SymId) : identKey id ≠ .sym σ := by
  cases id <;> simp [identKey]

@[simp]
theorem sym_ne_identKey (σ : SymId) (id : Ident) : .sym σ ≠ identKey id := by
  cases id <;> simp [identKey]

/-- Look up a `DataVal` for a typed loan `(ℓ, τ)` in `table`, falling back to `defaultValOfDataTy τ`. -/
def lookupLoanDataVal (table : List ((Loan × DataTy) × DataVal)) (p : Loan × DataTy) : DataVal :=
  match table.findSome? (fun (q, dv) => if q == p then some dv else none) with
  | some dv => dv
  | none => defaultValOfDataTy p.2

/-- Look up a `DataVal` for a typed slot `(k, τ)` in `table`, falling back to `defaultValOfDataTy τ`. -/
def lookupSlotDataVal (table : List ((SlotKey × DataTy) × DataVal)) (p : SlotKey × DataTy) : DataVal :=
  match table.findSome? (fun (q, dv) => if q == p then some dv else none) with
  | some dv => dv
  | none => defaultValOfDataTy p.2

/-- Ordered list of active mutable loan IDs inside an LLBC# value. -/
def Val.activeLoansMutI : Val → List Loan
  | .lit _ | .rawPtr _ _ _ | .bot _ | .borrowShr _ _ | .borrowRes _ _ | .sym _ _ | .symB _ _ | .ignored _ => []
  | .left v _ | .right v _ | .borrowMut _ v | .loanShr _ v => v.activeLoansMutI
  | .pair v₀ v₁ => v₀.activeLoansMutI ++ v₁.activeLoansMutI
  | .loanMut ℓ _ => [ℓ]

/-- Ordered list of active mutable `(Loan, DataTy)` pairs inside an LLBC# value. -/
def Val.activeLoansMutData : Val → List (Loan × DataTy)
  | .lit _ | .rawPtr _ _ _ | .bot _ | .borrowShr _ _ | .borrowRes _ _ | .sym _ _ | .symB _ _ | .ignored _ => []
  | .left v _ | .right v _ | .borrowMut _ v | .loanShr _ v => v.activeLoansMutData
  | .pair v₀ v₁ => v₀.activeLoansMutData ++ v₁.activeLoansMutData
  | .loanMut ℓ τ => [(ℓ, eraseTyData τ)]

/-- Ordered list of active mutable borrow `(Loan, Val)` pairs inside an LLBC# value. -/
def Val.activeBorrowsMutI : Val → List (Loan × Val)
  | .lit _ | .rawPtr _ _ _ | .bot _ | .loanMut _ _ | .borrowShr _ _ | .borrowRes _ _ | .sym _ _ | .symB _ _ | .ignored _ => []
  | .left v _ | .right v _ | .loanShr _ v => v.activeBorrowsMutI
  | .pair v₀ v₁ => v₀.activeBorrowsMutI ++ v₁.activeBorrowsMutI
  | .borrowMut ℓ v => [(ℓ, v)]

/-- Ordered list of active mutable borrow `(Loan, DataTy)` pairs inside an LLBC# value. -/
def Val.activeBorrowsMutData : Val → List (Loan × DataTy)
  | .lit _ | .rawPtr _ _ _ | .bot _ | .loanMut _ _ | .borrowShr _ _ | .borrowRes _ _ | .sym _ _ | .symB _ _ | .ignored _ => []
  | .left v _ | .right v _ | .loanShr _ v => v.activeBorrowsMutData
  | .pair v₀ v₁ => v₀.activeBorrowsMutData ++ v₁.activeBorrowsMutData
  | .borrowMut ℓ v => [(ℓ, eraseTyData v.ty)]

/-- Optional `(SlotKey, DataTy)` input slot induced by a `projLoans` projector. -/
def AbsProj.projLoansSlotData? : AbsProj → Option (SlotKey × DataTy)
  | .projLoans σ τ R => (giveBackDataTy? R τ).map (fun dty => (.symProj σ R, dty))
  | _ => none

/-- Optional `(SlotKey, DataTy)` output slot induced by a `projBorrows` projector. -/
def AbsProj.projBorrowsSlotData? : AbsProj → Option (SlotKey × DataTy)
  | .projBorrows σ τ R => (giveBackDataTy? R τ).map (fun dty => (.symProj σ R, dty))
  | _ => none

/-- Optional `(SlotKey, DataTy)` input slot induced by a `pendingProjLoans` projector. -/
def AbsProj.pendingProjLoansSlotData? : AbsProj → Option (SlotKey × DataTy)
  | .pendingProjLoans ℓ τ R => (giveBackDataTy? R τ).map (fun dty => (.pending ℓ R, dty))
  | _ => none

/-- Optional `(SlotKey, DataTy)` output slot induced by a `pendingProjBorrows` projector. -/
def AbsProj.pendingProjBorrowsSlotData? : AbsProj → Option (SlotKey × DataTy)
  | .pendingProjBorrows ℓ τ R => (giveBackDataTy? R τ).map (fun dty => (.pending ℓ R, dty))
  | _ => none

/-- Ordered list of active mutable loans in a region abstraction `A`. -/
def RegionAbs.loansMutI (A : RegionAbs) : List Loan :=
  A.vals.flatMap Val.activeLoansMutI

/-- Ordered list of active mutable `(Loan, DataTy)` pairs in a region abstraction `A`. -/
def RegionAbs.loansMutData (A : RegionAbs) : List (Loan × DataTy) :=
  A.vals.flatMap Val.activeLoansMutData

/-- Ordered list of active mutable borrows in a region abstraction `A`. -/
def RegionAbs.borrowsMutI (A : RegionAbs) : List (Loan × Val) :=
  A.vals.flatMap Val.activeBorrowsMutI

/-- Ordered list of active mutable borrow `(Loan, DataTy)` pairs in a region abstraction `A`. -/
def RegionAbs.borrowsMutData (A : RegionAbs) : List (Loan × DataTy) :=
  A.vals.flatMap Val.activeBorrowsMutData

/-- Ordered list of symbolic projector input slots `(SlotKey.symProj σ R, dty)` in `A.projs`. -/
def RegionAbs.projLoansData (A : RegionAbs) : List (SlotKey × DataTy) :=
  A.projs.filterMap AbsProj.projLoansSlotData?

/-- Ordered list of symbolic projector output slots `(SlotKey.symProj σ R, dty)` in `A.projs`. -/
def RegionAbs.projBorrowsData (A : RegionAbs) : List (SlotKey × DataTy) :=
  A.projs.filterMap AbsProj.projBorrowsSlotData?

/-- Ordered list of pending projector input slots `(SlotKey.pending ℓ R, dty)` in `A.projs`. -/
def RegionAbs.pendingProjLoansData (A : RegionAbs) : List (SlotKey × DataTy) :=
  A.projs.filterMap AbsProj.pendingProjLoansSlotData?

/-- Ordered list of pending projector output slots `(SlotKey.pending ℓ R, dty)` in `A.projs`. -/
def RegionAbs.pendingProjBorrowsData (A : RegionAbs) : List (SlotKey × DataTy) :=
  A.projs.filterMap AbsProj.pendingProjBorrowsSlotData?

/-- Ordered list of child residual input slots `(SlotKey.childOut prodId A.absId idx, dty)` induced by
    `A.waitsOn` and an edge output schema `edgeChildTys : prodId → consId → List DataTy`. -/
def RegionAbs.childOutSlotData (edgeChildTys : AbsId → AbsId → List DataTy) (A : RegionAbs) :
    List (SlotKey × DataTy) :=
  A.waitsOn.flatMap (fun pid => (edgeChildTys pid A.absId).mapIdx (fun idx dty => (.childOut pid A.absId idx, dty)))

@[simp]
theorem RegionAbs.projLoansData_nil_projs (absId : AbsId) (regions : List RegionVar)
    (vals : List Val) (waitsOn : List AbsId := [])
    (edgeOutTys : List (AbsId × List DataTy) := []) (noPureShr : Bool := Bool.false) :
    (RegionAbs.mk absId regions vals [] waitsOn edgeOutTys noPureShr).projLoansData = [] := rfl

@[simp]
theorem RegionAbs.projBorrowsData_nil_projs (absId : AbsId) (regions : List RegionVar)
    (vals : List Val) (waitsOn : List AbsId := [])
    (edgeOutTys : List (AbsId × List DataTy) := []) (noPureShr : Bool := Bool.false) :
    (RegionAbs.mk absId regions vals [] waitsOn edgeOutTys noPureShr).projBorrowsData = [] := rfl

@[simp]
theorem RegionAbs.projLoansData_eq_nil_of_projs_nil {A : RegionAbs} (h : A.projs = []) :
    A.projLoansData = [] := by
  simp [RegionAbs.projLoansData, h]

@[simp]
theorem RegionAbs.projBorrowsData_eq_nil_of_projs_nil {A : RegionAbs} (h : A.projs = []) :
    A.projBorrowsData = [] := by
  simp [RegionAbs.projBorrowsData, h]

@[simp]
theorem RegionAbs.pendingProjLoansData_eq_nil_of_projs_nil {A : RegionAbs} (h : A.projs = []) :
    A.pendingProjLoansData = [] := by
  simp [RegionAbs.pendingProjLoansData, h]

@[simp]
theorem RegionAbs.pendingProjBorrowsData_eq_nil_of_projs_nil {A : RegionAbs} (h : A.projs = []) :
    A.pendingProjBorrowsData = [] := by
  simp [RegionAbs.pendingProjBorrowsData, h]

@[simp]
theorem RegionAbs.childOutSlotData_eq_nil_of_waitsOn_nil
    (edgeChildTys : AbsId → AbsId → List DataTy) {A : RegionAbs} (h : A.waitsOn = []) :
    A.childOutSlotData edgeChildTys = [] := by
  simp [RegionAbs.childOutSlotData, h]

/-- Unified `SlotKey`-indexed input slots for `A.absId`'s backward closure. -/
@[reducible] def RegionAbs.inSlotData (A : RegionAbs) : List (SlotKey × DataTy) :=
  A.loansMutData.map (fun (ℓ, τ) => (.loan ℓ, τ)) ++ A.projLoansData

/-- Unified `SlotKey`-indexed output slots for `A.absId`'s backward closure. -/
@[reducible] def RegionAbs.outSlotData (A : RegionAbs) : List (SlotKey × DataTy) :=
  A.borrowsMutData.map (fun (ℓ, τ) => (.loan ℓ, τ)) ++ A.projBorrowsData

/-- Full Stage 1b `SlotKey`-indexed input slots for `A`, extending `inSlotData` with
    `pendingProjLoansData` and `childOutSlotData`. -/
def RegionAbs.allInSlotData (edgeChildTys : AbsId → AbsId → List DataTy) (A : RegionAbs) :
    List (SlotKey × DataTy) :=
  A.inSlotData ++ A.pendingProjLoansData ++ A.childOutSlotData edgeChildTys

/-- Full Stage 1b `SlotKey`-indexed output slots for `A`, extending `outSlotData` with
    `pendingProjBorrowsData`. -/
def RegionAbs.allOutSlotData (A : RegionAbs) : List (SlotKey × DataTy) :=
  A.outSlotData ++ A.pendingProjBorrowsData

@[simp]
theorem RegionAbs.allInSlotData_of_no_pending_no_waits
    (edgeChildTys : AbsId → AbsId → List DataTy) {A : RegionAbs}
    (hp : A.pendingProjLoansData = []) (hw : A.waitsOn = []) :
    A.allInSlotData edgeChildTys = A.inSlotData := by
  simp [RegionAbs.allInSlotData, hp, hw]

@[simp]
theorem RegionAbs.allOutSlotData_of_no_pending {A : RegionAbs}
    (hp : A.pendingProjBorrowsData = []) :
    A.allOutSlotData = A.outSlotData := by
  simp [RegionAbs.allOutSlotData, hp]

/-- Ordered list of `DataTy` inputs for `A.absId`'s backward closure (matching `A.inSlotData`). -/
def RegionAbs.loanMutDataTys (A : RegionAbs) : List DataTy :=
  A.inSlotData.map Prod.snd

/-- Ordered list of `DataTy` outputs for `A.absId`'s backward closure (matching `A.outSlotData`). -/
def RegionAbs.borrowMutDataTys (A : RegionAbs) : List DataTy :=
  A.outSlotData.map Prod.snd

/-- Input arity of `A.absId`'s backward closure: count of active mutable loans in `A`. -/
def RegionAbs.numLoansMutI (A : RegionAbs) : Nat :=
  A.loansMutI.length

/-- Output arity of `A.absId`'s backward closure: count of active mutable borrows in `A`. -/
def RegionAbs.numBorrowsMutI (A : RegionAbs) : Nat :=
  A.borrowsMutI.length

/-- Total input arity of `A.absId`'s backward closure (concrete loans + projector loans). -/
def RegionAbs.numInSlots (A : RegionAbs) : Nat :=
  A.inSlotData.length

/-- Total output arity of `A.absId`'s backward closure (concrete borrows + projector borrows). -/
def RegionAbs.numOutSlots (A : RegionAbs) : Nat :=
  A.outSlotData.length

@[simp]
theorem Val.activeLoansMutData_length (v : Val) :
    v.activeLoansMutData.length = v.activeLoansMutI.length := by
  induction v <;> simp [Val.activeLoansMutData, Val.activeLoansMutI, *]

@[simp]
theorem Val.activeBorrowsMutData_length (v : Val) :
    v.activeBorrowsMutData.length = v.activeBorrowsMutI.length := by
  induction v <;> simp [Val.activeBorrowsMutData, Val.activeBorrowsMutI, *]

@[simp]
theorem RegionAbs.loansMutData_length (A : RegionAbs) :
    A.loansMutData.length = A.numLoansMutI := by
  simp only [RegionAbs.loansMutData, RegionAbs.numLoansMutI, RegionAbs.loansMutI,
    List.length_flatMap]
  congr 1
  simp

@[simp]
theorem RegionAbs.borrowsMutData_length (A : RegionAbs) :
    A.borrowsMutData.length = A.numBorrowsMutI := by
  simp only [RegionAbs.borrowsMutData, RegionAbs.numBorrowsMutI, RegionAbs.borrowsMutI,
    List.length_flatMap]
  congr 1
  simp

@[simp]
theorem RegionAbs.inSlotData_length (A : RegionAbs) :
    A.inSlotData.length = A.numLoansMutI + A.projLoansData.length := by
  simp [RegionAbs.inSlotData, RegionAbs.loansMutData_length]

@[simp]
theorem RegionAbs.outSlotData_length (A : RegionAbs) :
    A.outSlotData.length = A.numBorrowsMutI + A.projBorrowsData.length := by
  simp [RegionAbs.outSlotData, RegionAbs.borrowsMutData_length]

@[simp]
theorem RegionAbs.loanMutDataTys_length (A : RegionAbs) :
    A.loanMutDataTys.length = A.numInSlots := by
  simp [RegionAbs.loanMutDataTys, RegionAbs.numInSlots]

@[simp]
theorem RegionAbs.borrowMutDataTys_length (A : RegionAbs) :
    A.borrowMutDataTys.length = A.numOutSlots := by
  simp [RegionAbs.borrowMutDataTys, RegionAbs.numOutSlots]

theorem Val.containsSym_iff_mem_allSymsI {v : Val} {σ : SymId} :
    v.containsSym σ = Bool.true ↔ σ ∈ v.allSyms := by
  induction v with
  | sym σ' _ | symB σ' _ =>
    simp only [Val.containsSym, Val.allSyms, List.mem_singleton, beq_iff_eq]
  | pair v₀ v₁ ih₀ ih₁ =>
    simp [Val.containsSym, Val.allSyms, ih₀, ih₁]
  | left v _ ih | right v _ ih | borrowMut _ v ih | loanShr _ v ih =>
    simpa [Val.containsSym, Val.allSyms] using ih
  | lit _ | rawPtr _ _ _ | bot _ | loanMut _ _ | borrowShr _ _ | borrowRes _ _ | ignored _ =>
    simp [Val.containsSym, Val.allSyms]

/-- All symbolic value IDs occurring inside a `RegionAbs`. -/
def RegionAbs.allSymsI (A : RegionAbs) : List SymId :=
  A.vals.flatMap Val.allSyms ++ A.projs.filterMap AbsProj.symId?

theorem RegionAbs.containsSym_iff_mem_allSymsI {A : RegionAbs} {σ : SymId} :
    A.containsSym σ = Bool.true ↔ σ ∈ A.allSymsI := by
  simp only [RegionAbs.containsSym, RegionAbs.containsValsSym, RegionAbs.containsProjsSym,
    RegionAbs.allSymsI, Bool.or_eq_true, List.any_eq_true, List.mem_append, List.mem_flatMap,
    List.mem_filterMap, Val.containsSym_iff_mem_allSymsI, AbsProj.containsSym_iff_symId?]

/-- All symbolic value IDs occurring anywhere in `Ω` (in `Ω.env` or `Ω.abs`). -/
def State.allSymsI (Ω : State) : List SymId :=
  (Iris.Std.FiniteMap.toList (M := StateF) Ω.env).flatMap (fun p => p.2.allSyms) ++
  Ω.abs.flatMap RegionAbs.allSymsI

theorem State.containsSym_iff_mem_allSymsI {Ω : State} {σ : SymId} :
    Ω.containsSym σ ↔ σ ∈ Ω.allSymsI := by
  simp only [State.containsSym, State.allSymsI, List.mem_append, List.mem_flatMap,
    Val.containsSym_iff_mem_allSymsI, RegionAbs.containsSym_iff_mem_allSymsI]
  constructor
  · rintro (⟨id, v, hid, hmem⟩ | ⟨A, hA, hmem⟩)
    · left
      refine ⟨(id, v), ?_, hmem⟩
      exact (Iris.Std.LawfulFiniteMap.toList_get (M := StateF) (m := Ω.env) (k := id) (v := v)).mpr hid
    · right
      exact ⟨A, hA, hmem⟩
  · rintro (⟨⟨id, v⟩, hpair, hmem⟩ | ⟨A, hA, hmem⟩)
    · left
      refine ⟨id, v, ?_, hmem⟩
      exact (Iris.Std.LawfulFiniteMap.toList_get (M := StateF) (m := Ω.env) (k := id) (v := v)).mp hpair
    · right
      exact ⟨A, hA, hmem⟩

/-- All shared loan IDs occurring inside a `RegionAbs`. -/
def RegionAbs.allLoansShrI (A : RegionAbs) : List Loan :=
  A.vals.flatMap Val.allLoansShr

/-- All shared loan IDs occurring anywhere in `Ω` (in `Ω.env` or `Ω.abs`). -/
def State.allLoansShrI (Ω : State) : List Loan :=
  (Iris.Std.FiniteMap.toList (M := StateF) Ω.env).flatMap (fun p => p.2.allLoansShr) ++
  Ω.abs.flatMap RegionAbs.allLoansShrI

private theorem exists_mem_of_findSome? {α β : Type} {f : α → Option β} {xs : List α} {b : β}
    (h : xs.findSome? f = some b) : ∃ a ∈ xs, f a = some b := by
  induction xs with
  | nil => cases h
  | cons x xs ih =>
    simp only [List.findSome?] at h
    cases hx : f x with
    | some b' => rw [hx] at h; cases h; exact ⟨x, .head _, hx⟩
    | none => rw [hx] at h; obtain ⟨a, ha, hfa⟩ := ih h; exact ⟨a, .tail _ ha, hfa⟩

/-! ## 2. Semantic Environment (`DataEnv`, `BackClosure E`, `BackEnv E`, `SemEnv E`) -/

/-- Variable/symbolic-value runtime environment mapping structured `VarKey`s to `DataVal`s. -/
abbrev DataEnv := List (VarKey × DataVal)

namespace DataEnv

def empty : DataEnv := []

/-- Look up key `x` in `ρ`. -/
def lookup? : DataEnv → VarKey → Option DataVal
  | [], _ => none
  | (k, v) :: rest, x => if k = x then some v else lookup? rest x

/-- Remove all bindings for `x` from `ρ`. -/
def erase : DataEnv → VarKey → DataEnv
  | [], _ => []
  | (k, v) :: rest, x => if k = x then erase rest x else (k, v) :: erase rest x

/-- Set `x` to `v` in `ρ`, removing any shadowed bindings for `x`. -/
def set (ρ : DataEnv) (x : VarKey) (v : DataVal) : DataEnv :=
  (x, v) :: ρ.erase x

/-- Set `x` to `dv` when `dv? = some dv`, leaving `ρ` unchanged when `dv? = none`. -/
def setOpt (ρ : DataEnv) (x : VarKey) : Option DataVal → DataEnv
  | some dv => ρ.set x dv
  | none => ρ

@[simp]
theorem lookup?_empty (x : VarKey) : empty.lookup? x = none := rfl

@[simp]
theorem lookup?_nil (x : VarKey) : DataEnv.lookup? [] x = none := rfl

@[simp]
theorem lookup?_erase (ρ : DataEnv) (x y : VarKey) :
    (ρ.erase x).lookup? y = if y = x then none else ρ.lookup? y := by
  induction ρ with
  | nil =>
    by_cases h : y = x <;> simp [erase, lookup?, h]
  | cons hd tl ih =>
    rcases hd with ⟨k, v⟩
    simp only [erase, lookup?]
    by_cases hkx : k = x
    · subst hkx
      by_cases hyk : y = k
      · subst hyk; simp [ih]
      · have hky : k ≠ y := Ne.symm hyk
        simp [hyk, hky, ih]
    · simp only [hkx, ↓reduceIte, lookup?]
      by_cases hky : k = y
      · subst hky
        have hyx : k ≠ x := hkx
        simp [hyx]
      · simp [hky, ih]

@[simp]
theorem lookup?_set (ρ : DataEnv) (x y : VarKey) (v : DataVal) :
    (ρ.set x v).lookup? y = if y = x then some v else ρ.lookup? y := by
  simp only [set, lookup?]
  by_cases h : y = x
  · subst h; simp
  · have hxy : x ≠ y := Ne.symm h
    simp [hxy, h, lookup?_erase]

@[simp]
theorem lookup?_setOpt_some (ρ : DataEnv) (x y : VarKey) (dv : DataVal) :
    (ρ.setOpt x (some dv)).lookup? y = (ρ.set x dv).lookup? y := rfl

@[simp]
theorem lookup?_setOpt_none (ρ : DataEnv) (x y : VarKey) :
    (ρ.setOpt x none).lookup? y = ρ.lookup? y := rfl

end DataEnv

/-- Semantic backward closure for a region abstraction: takes released loan `DataVal`s
    and returns released borrow `DataVal`s in `ITree (BaseE ⊕ₑ E)`. -/
abbrev BackClosure (E : LeanDev.ITree.Effect) :=
  List DataVal → LeanDev.ITree.ITree (LeanDev.ITree.BaseE ⊕ₑ E) (List DataVal)

/-- Partially apply `BackClosure` at all `SlotKey.childOut prodId consId idx` slots using `childOuts`.
    Slots matching `(prodId, consId)` in `origSlots` are filled from `childOuts[idx]?` (defaulting via
    `defaultValOfDataTy`), and the remaining slots receive `remInputs` matching `remSlots`. -/
def BackClosure.partialApplyChildOut {E : LeanDev.ITree.Effect}
    (prodId consId : AbsId) (childOuts : List DataVal)
    (origSlots remSlots : List (SlotKey × DataTy))
    (parentBack : BackClosure E) : BackClosure E := fun remInputs =>
  let childTable : List ((SlotKey × DataTy) × DataVal) :=
    (origSlots.filter (fun (k, _) =>
      match k with
      | .childOut pid cid _ => pid == prodId && cid == consId
      | _ => false)).map (fun (k, dty) =>
        let dv := match k with
          | .childOut _ _ idx => childOuts[idx]?.getD (defaultValOfDataTy dty)
          | _ => defaultValOfDataTy dty
        ((k, dty), dv))
  let remTable := remSlots.zip remInputs
  parentBack (origSlots.map (lookupSlotDataVal (childTable ++ remTable)))

/-- Backward-closure environment mapping `AbsId` to `BackClosure E`. -/
abbrev BackEnv (E : LeanDev.ITree.Effect) := List (AbsId × BackClosure E)

namespace BackEnv

def empty {E : LeanDev.ITree.Effect} : BackEnv E := []

/-- Look up backward closure `a` in `β`. -/
def lookup? {E : LeanDev.ITree.Effect} : BackEnv E → AbsId → Option (BackClosure E)
  | [], _ => none
  | (k, f) :: rest, a => if k = a then some f else lookup? rest a

/-- Remove all bindings for `a` from `β`. -/
def erase {E : LeanDev.ITree.Effect} : BackEnv E → AbsId → BackEnv E
  | [], _ => []
  | (k, f) :: rest, a => if k = a then erase rest a else (k, f) :: erase rest a

/-- Set `a` to `f` in `β`, removing any shadowed bindings for `a`. -/
def set {E : LeanDev.ITree.Effect} (β : BackEnv E) (a : AbsId) (f : BackClosure E) : BackEnv E :=
  (a, f) :: β.erase a

@[simp]
theorem lookup?_empty {E : LeanDev.ITree.Effect} (a : AbsId) :
    (empty : BackEnv E).lookup? a = none := rfl

@[simp]
theorem lookup?_nil {E : LeanDev.ITree.Effect} (a : AbsId) :
    BackEnv.lookup? (E := E) [] a = none := rfl

@[simp]
theorem lookup?_erase {E : LeanDev.ITree.Effect} (β : BackEnv E) (a b : AbsId) :
    (β.erase a).lookup? b = if b = a then none else β.lookup? b := by
  induction β with
  | nil => by_cases h : b = a <;> simp [erase, lookup?, h]
  | cons hd tl ih =>
    rcases hd with ⟨k, f⟩
    simp only [erase, lookup?]
    by_cases hka : k = a
    · subst hka
      by_cases hbk : b = k
      · subst hbk; simp [ih]
      · simp [hbk, Ne.symm hbk, ih]
    · simp only [hka, ↓reduceIte, lookup?]
      by_cases hkb : k = b
      · subst hkb; simp [hka]
      · simp [hkb, ih]

@[simp]
theorem lookup?_set {E : LeanDev.ITree.Effect} (β : BackEnv E) (a b : AbsId) (f : BackClosure E) :
    (β.set a f).lookup? b = if b = a then some f else β.lookup? b := by
  simp only [set, lookup?]
  by_cases h : b = a
  · subst h; simp
  · simp [Ne.symm h, h, lookup?_erase]

end BackEnv

/-- Combined semantic environment with variable bindings `vars` and backward closures `backs`. -/
structure SemEnv (E : LeanDev.ITree.Effect) where
  vars : DataEnv := []
  backs : BackEnv E := []

namespace SemEnv

def empty {E : LeanDev.ITree.Effect} : SemEnv E := {}

instance {E : LeanDev.ITree.Effect} : Inhabited (SemEnv E) := ⟨{}⟩

def getVar {E : LeanDev.ITree.Effect} (ρ : SemEnv E) (k : VarKey) : Option DataVal :=
  ρ.vars.lookup? k

def setVar {E : LeanDev.ITree.Effect} (ρ : SemEnv E) (k : VarKey) (v : DataVal) : SemEnv E :=
  { ρ with vars := ρ.vars.set k v }

def setVarOpt {E : LeanDev.ITree.Effect} (ρ : SemEnv E) (k : VarKey) (v? : Option DataVal) :
    SemEnv E :=
  { ρ with vars := ρ.vars.setOpt k v? }

def getBack {E : LeanDev.ITree.Effect} (ρ : SemEnv E) (a : AbsId) : Option (BackClosure E) :=
  ρ.backs.lookup? a

def setBack {E : LeanDev.ITree.Effect} (ρ : SemEnv E) (a : AbsId) (f : BackClosure E) : SemEnv E :=
  { ρ with backs := ρ.backs.set a f }

@[simp]
theorem getVar_empty {E : LeanDev.ITree.Effect} (k : VarKey) :
    (empty : SemEnv E).getVar k = none := rfl

@[simp]
theorem getBack_empty {E : LeanDev.ITree.Effect} (a : AbsId) :
    (empty : SemEnv E).getBack a = none := rfl

@[simp]
theorem getVar_setVar {E : LeanDev.ITree.Effect} (ρ : SemEnv E) (k₁ k₂ : VarKey) (v : DataVal) :
    (ρ.setVar k₁ v).getVar k₂ = if k₂ = k₁ then some v else ρ.getVar k₂ := by
  simp [getVar, setVar]

@[simp]
theorem getVar_setVarOpt_some {E : LeanDev.ITree.Effect} (ρ : SemEnv E) (k₁ k₂ : VarKey) (v : DataVal) :
    (ρ.setVarOpt k₁ (some v)).getVar k₂ = (ρ.setVar k₁ v).getVar k₂ := rfl

@[simp]
theorem getVar_setVarOpt_none {E : LeanDev.ITree.Effect} (ρ : SemEnv E) (k₁ k₂ : VarKey) :
    (ρ.setVarOpt k₁ none).getVar k₂ = ρ.getVar k₂ := rfl

@[simp]
theorem getVar_setBack {E : LeanDev.ITree.Effect} (ρ : SemEnv E) (a : AbsId)
    (f : BackClosure E) (k : VarKey) :
    (ρ.setBack a f).getVar k = ρ.getVar k := rfl

@[simp]
theorem getBack_setBack {E : LeanDev.ITree.Effect} (ρ : SemEnv E) (a₁ a₂ : AbsId)
    (f : BackClosure E) :
    (ρ.setBack a₁ f).getBack a₂ = if a₂ = a₁ then some f else ρ.getBack a₂ := by
  simp [getBack, setBack]

@[simp]
theorem getBack_setVar {E : LeanDev.ITree.Effect} (ρ : SemEnv E) (k : VarKey)
    (v : DataVal) (a : AbsId) :
    (ρ.setVar k v).getBack a = ρ.getBack a := rfl

@[simp]
theorem getBack_setVarOpt {E : LeanDev.ITree.Effect} (ρ : SemEnv E) (k : VarKey)
    (v? : Option DataVal) (a : AbsId) :
    (ρ.setVarOpt k v?).getBack a = ρ.getBack a := rfl

end SemEnv

/-! ## 3. Relational Value & Hole Evaluation on `(Ω : State, ρ : DataEnv)` -/

/-- Interpret an LLBC# literal as an LLBC literal. -/
def evalLitData : Lit → LeanDev.LLBC.Lit
  | .bool b => .bool b
  | .int n => .int n
  | .unit => .unit

/-- Combine two optional `DataVal`s into an optional pair value. -/
def pairDataOpt : Option DataVal → Option DataVal → Option DataVal
  | some w₀, some w₁ => some (.pair w₀ w₁)
  | _, _ => none

@[simp]
theorem pairDataOpt_some_some (w₀ w₁ : DataVal) :
    pairDataOpt (some w₀) (some w₁) = some (.pair w₀ w₁) := rfl

/-- Extract the first component of an optional `DataVal` pair. -/
def fstDataOpt : Option DataVal → Option DataVal
  | some (.pair p₀ _) => some p₀
  | _ => none

/-- Extract the second component of an optional `DataVal` pair. -/
def sndDataOpt : Option DataVal → Option DataVal
  | some (.pair _ p₁) => some p₁
  | _ => none

/-- Extract the `inl` payload of an optional `DataVal` sum. -/
def inlDataOpt : Option DataVal → Option DataVal
  | some (.inl p) => some p
  | _ => none

/-- Extract the `inr` payload of an optional `DataVal` sum. -/
def inrDataOpt : Option DataVal → Option DataVal
  | some (.inr p) => some p
  | _ => none

@[simp] theorem fstDataOpt_some_pair (p₀ p₁ : DataVal) : fstDataOpt (some (.pair p₀ p₁)) = some p₀ := rfl
@[simp] theorem sndDataOpt_some_pair (p₀ p₁ : DataVal) : sndDataOpt (some (.pair p₀ p₁)) = some p₁ := rfl
@[simp] theorem inlDataOpt_some_inl (p : DataVal) : inlDataOpt (some (.inl p)) = some p := rfl
@[simp] theorem inrDataOpt_some_inr (p : DataVal) : inrDataOpt (some (.inr p)) = some p := rfl

/-- Relational value evaluation in `(Ω, ρ)`, chasing `.borrowShr` and `.borrowRes` and
    resolving symbolic values in `ρ`. -/
inductive EvalValData (Ω : State) (ρ : DataEnv) : Val → Option DataVal → Prop where
  | lit (l : Lit) :
      EvalValData Ω ρ (.lit l) (some (.lit (evalLitData l)))
  | rawPtr (bi off : Nat) (τ : Ty) :
      EvalValData Ω ρ (.rawPtr bi off τ) (some (.rawPtr bi off))
  | sym (σ : SymId) (τ : Ty) :
      EvalValData Ω ρ (.sym σ τ) (ρ.lookup? (.sym σ))
  | symB (σ : SymId) (τ : Ty) :
      EvalValData Ω ρ (.symB σ τ) (ρ.lookup? (.sym σ))
  | pair {v₀ v₁ : Val} {dv₀? dv₁? : Option DataVal}
      (h₀ : EvalValData Ω ρ v₀ dv₀?)
      (h₁ : EvalValData Ω ρ v₁ dv₁?) :
      EvalValData Ω ρ (.pair v₀ v₁) (pairDataOpt dv₀? dv₁?)
  | left {v : Val} (τ : Ty) {dv? : Option DataVal}
      (hv : EvalValData Ω ρ v dv?) :
      EvalValData Ω ρ (.left v τ) (dv?.map .inl)
  | right {v : Val} (τ : Ty) {dv? : Option DataVal}
      (hv : EvalValData Ω ρ v dv?) :
      EvalValData Ω ρ (.right v τ) (dv?.map .inr)
  | borrowMut (ℓ : Loan) {v : Val} {dv? : Option DataVal}
      (hv : EvalValData Ω ρ v dv?) :
      EvalValData Ω ρ (.borrowMut ℓ v) dv?
  | loanShr (ℓ : Loan) {v : Val} {dv? : Option DataVal}
      (hv : EvalValData Ω ρ v dv?) :
      EvalValData Ω ρ (.loanShr ℓ v) dv?
  | borrowShr {ℓ : Loan} (τ : Ty) {w : Val} {dv? : Option DataVal}
      (hfind : Ω.findSharedLoanVal? ℓ = some w)
      (heval : EvalValData Ω ρ w dv?) :
      EvalValData Ω ρ (.borrowShr ℓ τ) dv?
  | borrowRes {ℓ : Loan} (τ : Ty) {w : Val} {dv? : Option DataVal}
      (hfind : Ω.findSharedLoanVal? ℓ = some w)
      (heval : EvalValData Ω ρ w dv?) :
      EvalValData Ω ρ (.borrowRes ℓ τ) dv?
  | bot (τ : Ty) :
      EvalValData Ω ρ (.bot τ) none
  | loanMut (ℓ : Loan) (τ : Ty) :
      EvalValData Ω ρ (.loanMut ℓ τ) none
  | ignored (τ : Ty) :
      EvalValData Ω ρ (.ignored τ) none

theorem EvalValData.det {Ω : State} {ρ : DataEnv} {v : Val} {dv₀? dv₁? : Option DataVal}
    (h₀ : EvalValData Ω ρ v dv₀?) (h₁ : EvalValData Ω ρ v dv₁?) : dv₀? = dv₁? := by
  induction h₀ generalizing dv₁? with
  | lit _ | rawPtr _ _ _ | sym _ _ | symB _ _ | bot _ | loanMut _ _ | ignored _ =>
    cases h₁; rfl
  | pair _ _ ih₀ ih₁ =>
    cases h₁ with
    | pair g₀ g₁ => rw [ih₀ g₀, ih₁ g₁]
  | left _ _ ih =>
    cases h₁ with
    | left _ gv => rw [ih gv]
  | right _ _ ih =>
    cases h₁ with
    | right _ gv => rw [ih gv]
  | borrowMut _ _ ih =>
    cases h₁ with
    | borrowMut _ gv => exact ih gv
  | loanShr _ _ ih =>
    cases h₁ with
    | loanShr _ gv => exact ih gv
  | borrowShr _ hfind _ ih =>
    cases h₁ with
    | borrowShr _ hfind' gw => rw [hfind] at hfind'; cases hfind'; exact ih gw
  | borrowRes _ hfind _ ih =>
    cases h₁ with
    | borrowRes _ hfind' gw => rw [hfind] at hfind'; cases hfind'; exact ih gw

/-- Relational value evaluation with default fallback: same as `EvalValData` except `.bot τ`,
    `.loanMut ℓ τ`, and `.ignored τ` evaluate to `some (defaultDataVal τ)`. -/
inductive EvalValDefaultData (Ω : State) (ρ : DataEnv) : Val → Option DataVal → Prop where
  | lit (l : Lit) :
      EvalValDefaultData Ω ρ (.lit l) (some (.lit (evalLitData l)))
  | rawPtr (bi off : Nat) (τ : Ty) :
      EvalValDefaultData Ω ρ (.rawPtr bi off τ) (some (.rawPtr bi off))
  | sym (σ : SymId) (τ : Ty) :
      EvalValDefaultData Ω ρ (.sym σ τ) (ρ.lookup? (.sym σ))
  | symB (σ : SymId) (τ : Ty) :
      EvalValDefaultData Ω ρ (.symB σ τ) (ρ.lookup? (.sym σ))
  | pair {v₀ v₁ : Val} {dv₀? dv₁? : Option DataVal}
      (h₀ : EvalValDefaultData Ω ρ v₀ dv₀?)
      (h₁ : EvalValDefaultData Ω ρ v₁ dv₁?) :
      EvalValDefaultData Ω ρ (.pair v₀ v₁) (pairDataOpt dv₀? dv₁?)
  | left {v : Val} (τ : Ty) {dv? : Option DataVal}
      (hv : EvalValDefaultData Ω ρ v dv?) :
      EvalValDefaultData Ω ρ (.left v τ) (dv?.map .inl)
  | right {v : Val} (τ : Ty) {dv? : Option DataVal}
      (hv : EvalValDefaultData Ω ρ v dv?) :
      EvalValDefaultData Ω ρ (.right v τ) (dv?.map .inr)
  | borrowMut (ℓ : Loan) {v : Val} {dv? : Option DataVal}
      (hv : EvalValDefaultData Ω ρ v dv?) :
      EvalValDefaultData Ω ρ (.borrowMut ℓ v) dv?
  | loanShr (ℓ : Loan) {v : Val} {dv? : Option DataVal}
      (hv : EvalValDefaultData Ω ρ v dv?) :
      EvalValDefaultData Ω ρ (.loanShr ℓ v) dv?
  | borrowShr {ℓ : Loan} (τ : Ty) {w : Val} {dv? : Option DataVal}
      (hfind : Ω.findSharedLoanVal? ℓ = some w)
      (heval : EvalValDefaultData Ω ρ w dv?) :
      EvalValDefaultData Ω ρ (.borrowShr ℓ τ) dv?
  | borrowRes {ℓ : Loan} (τ : Ty) {w : Val} {dv? : Option DataVal}
      (hfind : Ω.findSharedLoanVal? ℓ = some w)
      (heval : EvalValDefaultData Ω ρ w dv?) :
      EvalValDefaultData Ω ρ (.borrowRes ℓ τ) dv?
  | bot (τ : Ty) :
      EvalValDefaultData Ω ρ (.bot τ) (some (defaultDataVal τ))
  | loanMut (ℓ : Loan) (τ : Ty) :
      EvalValDefaultData Ω ρ (.loanMut ℓ τ) (some (defaultDataVal τ))
  | ignored (τ : Ty) :
      EvalValDefaultData Ω ρ (.ignored τ) (some (defaultDataVal τ))

theorem EvalValDefaultData.det {Ω : State} {ρ : DataEnv} {v : Val} {dv₀? dv₁? : Option DataVal}
    (h₀ : EvalValDefaultData Ω ρ v dv₀?) (h₁ : EvalValDefaultData Ω ρ v dv₁?) : dv₀? = dv₁? := by
  induction h₀ generalizing dv₁? with
  | lit _ | rawPtr _ _ _ | sym _ _ | symB _ _ | bot _ | loanMut _ _ | ignored _ =>
    cases h₁; rfl
  | pair _ _ ih₀ ih₁ =>
    cases h₁ with
    | pair g₀ g₁ => rw [ih₀ g₀, ih₁ g₁]
  | left _ _ ih =>
    cases h₁ with
    | left _ gv => rw [ih gv]
  | right _ _ ih =>
    cases h₁ with
    | right _ gv => rw [ih gv]
  | borrowMut _ _ ih =>
    cases h₁ with
    | borrowMut _ gv => exact ih gv
  | loanShr _ _ ih =>
    cases h₁ with
    | loanShr _ gv => exact ih gv
  | borrowShr _ hfind _ ih =>
    cases h₁ with
    | borrowShr _ hfind' gw => rw [hfind] at hfind'; cases hfind'; exact ih gw
  | borrowRes _ hfind _ ih =>
    cases h₁ with
    | borrowRes _ hfind' gw => rw [hfind] at hfind'; cases hfind'; exact ih gw

/-- Walk a `Hole` in `ρ` starting from `ρ.lookup? (identKey x)` (`none` on `.abs _ _`). -/
def evalHolePrevData? (ρ : DataEnv) : Hole → Option DataVal
  | .id x => ρ.lookup? (identKey x)
  | .abs _ _ => none
  | .step h .fst => fstDataOpt (evalHolePrevData? ρ h)
  | .step h .snd => sndDataOpt (evalHolePrevData? ρ h)
  | .step h .left => inlDataOpt (evalHolePrevData? ρ h)
  | .step h .right => inrDataOpt (evalHolePrevData? ρ h)
  | .step h .borrowMut => evalHolePrevData? ρ h
  | .step h .loanShr => evalHolePrevData? ρ h

/-- Pure hole reading on `DataEnv` (identical to `evalHolePrevData?`). -/
abbrev readHoleData? : DataEnv → Hole → Option DataVal := evalHolePrevData?

/-- Pure state-aware hole reading on `(Ω, ρ)` mirroring `holeToExprStateHLLC`. -/
def readHoleStateData? (Ω : State) (ρ : DataEnv) (h : Hole) : Option DataVal :=
  match (Ω.lookup h).map Val.stripLoans with
  | some (.sym σ _) | some (.symB σ _) => ρ.lookup? (.sym σ)
  | some (.borrowMut _ (.sym σ _)) | some (.borrowMut _ (.symB σ _)) => ρ.lookup? (.sym σ)
  | some (.bot _) | some (.loanMut _ _) | none => none
  | _ => readHoleData? ρ h

/-- Plug `rhs : DataVal` into `ρ`'s root value along `h`, returning `some (id_root, dv_upd)`
    when all pair projections succeed. -/
def holeUpdateData? (ρ : DataEnv) : Hole → DataVal → Option (Ident × DataVal)
  | .id x, rhs => some (x, rhs)
  | .abs _ _, _ => none
  | .step h .borrowMut, rhs => holeUpdateData? ρ h rhs
  | .step h .loanShr, rhs => holeUpdateData? ρ h rhs
  | .step h .left, rhs => holeUpdateData? ρ h (.inl rhs)
  | .step h .right, rhs => holeUpdateData? ρ h (.inr rhs)
  | .step h .fst, rhs =>
    match evalHolePrevData? ρ h with
    | some (.pair _ p₁) => holeUpdateData? ρ h (.pair rhs p₁)
    | _ => none
  | .step h .snd, rhs =>
    match evalHolePrevData? ρ h with
    | some (.pair p₀ _) => holeUpdateData? ρ h (.pair p₀ rhs)
    | _ => none

theorem readHoleData?_eq_none_of_insideAbs {ρ : DataEnv} {h : Hole}
    (habs : h.insideAbs = Bool.true) : readHoleData? ρ h = none := by
  induction h with
  | id _ => simp [Hole.insideAbs] at habs
  | abs _ _ => rfl
  | step h δ ih =>
    have hh : readHoleData? ρ h = none := ih habs
    cases δ <;> simp [readHoleData?, evalHolePrevData?, hh, fstDataOpt, sndDataOpt, inlDataOpt, inrDataOpt]

theorem holeNotInsideAbs_read {ρ : DataEnv} {h : Hole} {dv : DataVal}
    (hrd : readHoleData? ρ h = some dv) : h.insideAbs = Bool.false := by
  cases habs : h.insideAbs with
  | false => rfl
  | true =>
    rw [readHoleData?_eq_none_of_insideAbs habs] at hrd
    cases hrd

theorem insideAbs_false_of_holeUpdateData?_some {ρ : DataEnv} {h : Hole} {rhs : DataVal}
    {id : Ident} {dv : DataVal} (hupd : holeUpdateData? ρ h rhs = some (id, dv)) :
    h.insideAbs = Bool.false := by
  induction h generalizing rhs with
  | id _ => rfl
  | abs _ _ => cases hupd
  | step h δ ih =>
    cases δ with
    | borrowMut | loanShr | left | right => exact ih hupd
    | fst | snd =>
      simp only [holeUpdateData?] at hupd
      split at hupd <;> try contradiction
      exact ih hupd

@[simp]
theorem readHoleStateData?_none {Ω : State} {ρ : DataEnv} {h : Hole}
    (hlook : Ω.lookup h = none) : readHoleStateData? Ω ρ h = none := by
  simp [readHoleStateData?, hlook]

theorem readHoleStateData?_sym {Ω : State} {ρ : DataEnv} {h : Hole} {σ : SymId} {τ : Ty}
    (hlook : (Ω.lookup h).map Val.stripLoans = some (.sym σ τ)) :
    readHoleStateData? Ω ρ h = ρ.lookup? (.sym σ) := by
  simp [readHoleStateData?, hlook]

theorem readHoleStateData?_symB {Ω : State} {ρ : DataEnv} {h : Hole} {σ : SymId} {τ : Ty}
    (hlook : (Ω.lookup h).map Val.stripLoans = some (.symB σ τ)) :
    readHoleStateData? Ω ρ h = ρ.lookup? (.sym σ) := by
  simp [readHoleStateData?, hlook]

theorem readHoleStateData?_borrowMut_sym {Ω : State} {ρ : DataEnv} {h : Hole}
    {ℓ : Loan} {σ : SymId} {τ : Ty}
    (hlook : (Ω.lookup h).map Val.stripLoans = some (.borrowMut ℓ (.sym σ τ))) :
    readHoleStateData? Ω ρ h = ρ.lookup? (.sym σ) := by
  simp [readHoleStateData?, hlook]

theorem readHoleStateData?_borrowMut_symB {Ω : State} {ρ : DataEnv} {h : Hole}
    {ℓ : Loan} {σ : SymId} {τ : Ty}
    (hlook : (Ω.lookup h).map Val.stripLoans = some (.borrowMut ℓ (.symB σ τ))) :
    readHoleStateData? Ω ρ h = ρ.lookup? (.sym σ) := by
  simp [readHoleStateData?, hlook]

@[simp]
theorem readHoleStateData?_bot {Ω : State} {ρ : DataEnv} {h : Hole} {τ : Ty}
    (hlook : (Ω.lookup h).map Val.stripLoans = some (.bot τ)) :
    readHoleStateData? Ω ρ h = none := by
  simp [readHoleStateData?, hlook]

@[simp]
theorem readHoleStateData?_loanMut {Ω : State} {ρ : DataEnv} {h : Hole} {ℓ : Loan} {τ : Ty}
    (hlook : (Ω.lookup h).map Val.stripLoans = some (.loanMut ℓ τ)) :
    readHoleStateData? Ω ρ h = none := by
  simp [readHoleStateData?, hlook]

theorem EvalValData.exists_of_isIntOrSymInt {Ω : State} (ρ : DataEnv) {v : Val}
    (hv : v.isIntOrSymInt = Bool.true) :
    ∃ dv?, EvalValData Ω ρ v dv? := by
  cases v <;> simp [Val.isIntOrSymInt] at hv
  case lit l => exact ⟨_, .lit l⟩
  case sym σ τ => exact ⟨_, .sym σ τ⟩

/-- Recursively bind any `.sym σ _` or `.symB σ _` inside `v` to the corresponding component of `dv` in `ρ`
    (falling back to `defaultDataVal` on mismatched sum/pair wrappers so all `v.allSyms` are bound). -/
def bindValSymsData : Val → DataVal → DataEnv → DataEnv
  | .sym σ _, dv, ρ | .symB σ _, dv, ρ => ρ.set (.sym σ) dv
  | .pair v₀ v₁, .pair dv₀ dv₁, ρ =>
    bindValSymsData v₁ dv₁ (bindValSymsData v₀ dv₀ ρ)
  | .pair v₀ v₁, _, ρ =>
    bindValSymsData v₁ (defaultDataVal v₁.ty) (bindValSymsData v₀ (defaultDataVal v₀.ty) ρ)
  | .left v _, .inl dv, ρ => bindValSymsData v dv ρ
  | .left v _, _, ρ => bindValSymsData v (defaultDataVal v.ty) ρ
  | .right v _, .inr dv, ρ => bindValSymsData v dv ρ
  | .right v _, _, ρ => bindValSymsData v (defaultDataVal v.ty) ρ
  | .borrowMut _ v, dv, ρ => bindValSymsData v dv ρ
  | .loanShr _ v, dv, ρ => bindValSymsData v dv ρ
  | _, _, ρ => ρ

/-- Lift `bindValSymsData` to `SemEnv E`, leaving backward closures unchanged. -/
def SemEnv.bindValSyms {E : LeanDev.ITree.Effect} (v : Val) (dv : DataVal) (ρ : SemEnv E) :
    SemEnv E :=
  { ρ with vars := bindValSymsData v dv ρ.vars }

@[simp]
theorem getBack_bindValSyms {E : LeanDev.ITree.Effect} (v : Val) (dv : DataVal) (ρ : SemEnv E)
    (a : AbsId) :
    (SemEnv.bindValSyms v dv ρ).getBack a = ρ.getBack a := rfl

theorem isSome_lookup?_bindValSymsData_of_isSome (v : Val) (dv : DataVal) (vars : DataEnv)
    (k : VarKey) (h : (vars.lookup? k).isSome = Bool.true) :
    ((bindValSymsData v dv vars).lookup? k).isSome = Bool.true := by
  induction v generalizing dv vars with
  | sym σ' _ | symB σ' _ =>
    simp only [bindValSymsData, DataEnv.lookup?_set]
    split <;> simp [h]
  | pair v₀ v₁ ih₀ ih₁ =>
    cases dv <;> simp only [bindValSymsData] <;> exact ih₁ _ _ (ih₀ _ _ h)
  | left v _ ih | right v _ ih =>
    cases dv <;> simp only [bindValSymsData] <;> exact ih _ _ h
  | borrowMut _ v ih | loanShr _ v ih =>
    exact ih dv vars h
  | lit _ | rawPtr _ _ _ | bot _ | loanMut _ _ | borrowShr _ _ | borrowRes _ _ | ignored _ =>
    exact h

theorem sym_bound_bindValSymsData (v : Val) (dv : DataVal) (vars : DataEnv) :
    ∀ σ ∈ v.allSyms, ((bindValSymsData v dv vars).lookup? (.sym σ)).isSome = Bool.true := by
  induction v generalizing dv vars with
  | sym σ' _ | symB σ' _ =>
    intro σ hσ
    simp only [Val.allSyms, List.mem_singleton] at hσ
    subst hσ
    simp [bindValSymsData]
  | pair v₀ v₁ ih₀ ih₁ =>
    intro σ hσ
    simp only [Val.allSyms, List.mem_append] at hσ
    rcases hσ with h₀ | h₁
    · cases dv <;> simp only [bindValSymsData] <;>
        exact isSome_lookup?_bindValSymsData_of_isSome v₁ _ _ (.sym σ) (ih₀ _ vars σ h₀)
    · cases dv <;> simp only [bindValSymsData] <;> exact ih₁ _ _ σ h₁
  | left v _ ih | right v _ ih =>
    intro σ hσ
    simp only [Val.allSyms] at hσ
    cases dv <;> exact ih _ _ σ hσ
  | borrowMut _ v ih | loanShr _ v ih =>
    intro σ hσ
    exact ih dv vars σ hσ
  | lit _ | rawPtr _ _ _ | bot _ | loanMut _ _ | borrowShr _ _ | borrowRes _ _ | ignored _ =>
    intro σ hσ
    simp [Val.allSyms] at hσ

theorem lookup?_bindValSymsData_of_ne (v : Val) (dv : DataVal) (vars : DataEnv)
    {k : VarKey} (hne : ∀ σ ∈ v.allSyms, k ≠ .sym σ) :
    (bindValSymsData v dv vars).lookup? k = vars.lookup? k := by
  induction v generalizing dv vars with
  | sym σ' _ | symB σ' _ =>
    have h := hne σ' (by simp [Val.allSyms])
    simp [bindValSymsData, h]
  | pair v₀ v₁ ih₀ ih₁ =>
    have h₀ : ∀ σ ∈ v₀.allSyms, k ≠ .sym σ := fun σ hs => hne σ (by simp [Val.allSyms, hs])
    have h₁ : ∀ σ ∈ v₁.allSyms, k ≠ .sym σ := fun σ hs => hne σ (by simp [Val.allSyms, hs])
    cases dv <;> simp only [bindValSymsData] <;> rw [ih₁ _ _ h₁, ih₀ _ _ h₀]
  | left v _ ih | right v _ ih =>
    have h : ∀ σ ∈ v.allSyms, k ≠ .sym σ := fun σ hs => hne σ (by simpa [Val.allSyms] using hs)
    cases dv <;> simp only [bindValSymsData] <;> exact ih _ _ h
  | borrowMut _ v ih | loanShr _ v ih =>
    exact ih dv vars (fun σ hs => hne σ (by simpa [Val.allSyms] using hs))
  | lit _ | rawPtr _ _ _ | bot _ | loanMut _ _ | borrowShr _ _ | borrowRes _ _ | ignored _ =>
    rfl

@[simp]
theorem lookup?_bindValSymsData_identKey (v : Val) (dv : DataVal) (vars : DataEnv) (id : Ident) :
    (bindValSymsData v dv vars).lookup? (identKey id) = vars.lookup? (identKey id) :=
  lookup?_bindValSymsData_of_ne v dv vars (fun σ _ => identKey_ne_sym id σ)

@[simp]
theorem getVar_bindValSyms_identKey {E : LeanDev.ITree.Effect} (v : Val) (dv : DataVal)
    (ρ : SemEnv E) (id : Ident) :
    (SemEnv.bindValSyms v dv ρ).getVar (identKey id) = ρ.getVar (identKey id) :=
  lookup?_bindValSymsData_identKey v dv ρ.vars id

/-! ## 4. Bundled `EnvStateITree`, `SemWF`, and `ValLiveAgreeData` -/

/-- Bundled state combining an LLBC# `State` (`Ω`) and an ITree semantic environment (`ρ`). -/
structure EnvStateITree (E : LeanDev.ITree.Effect) where
  Ω : State
  ρ : SemEnv E := {}

/-- Whether symbolic value `σ` occurs in any value in `Ω` (in `env` or in `A.vals`),
    ignoring `A.projs`. -/
def State.containsValsSym (Ω : State) (σ : SymId) : Prop :=
  (∃ id v, Ω id = some v ∧ v.containsSym σ = Bool.true) ∨
  (∃ A ∈ Ω.abs, A.containsValsSym σ = Bool.true)

theorem State.containsSym_of_containsValsSym {Ω : State} {σ : SymId}
    (h : Ω.containsValsSym σ) : Ω.containsSym σ := by
  rcases h with ⟨id, v, hid, hsym⟩ | ⟨A, hA, hsym⟩
  · exact .inl ⟨id, v, hid, hsym⟩
  · exact .inr ⟨A, hA, by simp [RegionAbs.containsSym, hsym]⟩

theorem State.not_freshSym_of_containsValsSym {Ω : State} {σ : SymId}
    (h : Ω.containsValsSym σ) : ¬ Ω.FreshSym σ :=
  fun hf => hf (State.containsSym_of_containsValsSym h)

namespace EnvStateITree

instance {E : LeanDev.ITree.Effect} : CoeFun (EnvStateITree E) (fun _ => Ident → Option Val) where
  coe S id := S.Ω id

def FreshLoan {E : LeanDev.ITree.Effect} (S : EnvStateITree E) (ℓ : Loan) : Prop :=
  S.Ω.FreshLoan ℓ

def FreshSym {E : LeanDev.ITree.Effect} (S : EnvStateITree E) (σ : SymId) : Prop :=
  S.Ω.FreshSym σ

def lookup {E : LeanDev.ITree.Effect} (S : EnvStateITree E) (h : Hole) : Option Val :=
  S.Ω.lookup h

/-- Transition `_S` to target LLBC# state `Ω'` and semantic environment `ρ'`. -/
def stepTo {E : LeanDev.ITree.Effect} (_S : EnvStateITree E) (Ω' : State)
    (ρ' : SemEnv E := _S.ρ) : EnvStateITree E :=
  { Ω := Ω', ρ := ρ' }

@[simp]
theorem Ω_stepTo {E : LeanDev.ITree.Effect} (S : EnvStateITree E) (Ω' : State) (ρ' : SemEnv E) :
    (S.stepTo Ω' ρ').Ω = Ω' := rfl

@[simp]
theorem ρ_stepTo {E : LeanDev.ITree.Effect} (S : EnvStateITree E) (Ω' : State) (ρ' : SemEnv E) :
    (S.stepTo Ω' ρ').ρ = ρ' := rfl

@[simp]
theorem coe_stepTo {E : LeanDev.ITree.Effect} (S : EnvStateITree E) (Ω' : State)
    (ρ_mid : SemEnv E) (id : Ident) :
    (S.stepTo Ω' ρ_mid) id = Ω' id := rfl

@[simp]
theorem coe_mk {E : LeanDev.ITree.Effect} (Ω : State) (ρ : SemEnv E) (id : Ident) :
    ({ Ω := Ω, ρ := ρ : EnvStateITree E } : Ident → Option Val) id = Ω id := rfl

@[simp]
theorem lookup_eq {E : LeanDev.ITree.Effect} (S : EnvStateITree E) (h : Hole) :
    S.lookup h = S.Ω.lookup h := rfl

/-- Bundled well-formedness invariant connecting `S.Ω` and `S.ρ`. -/
structure SemWF {E : LeanDev.ITree.Effect} (S : EnvStateITree E) : Prop where
  /-- Every symbolic value `σ` occurring in a value of `S.Ω` is bound in `S.ρ.vars`. -/
  sym_bound : ∀ σ, S.Ω.containsValsSym σ → ∃ dv, S.ρ.getVar (.sym σ) = some dv
  /-- Every region abstraction `A ∈ S.Ω.abs` has a backward closure bound in `S.ρ.backs`. -/
  abs_bound : ∀ A ∈ S.Ω.abs, ∃ f, S.ρ.getBack A.absId = some f

/-! ### `SemWF` Preservation Helpers across `State` Operations -/

theorem containsSym_set {Ω : State} {id : Ident} {w : Val} {σ : SymId}
    (h : (Ω.set id w).containsSym σ) :
    w.containsSym σ = Bool.true ∨ Ω.containsSym σ := by
  rcases h with ⟨id', v, hid, hsym⟩ | ⟨A, hA, hsym⟩
  · rw [State.set_apply] at hid
    by_cases heq : id' == id
    · simp only [heq, ↓reduceIte, Option.some.injEq] at hid
      subst hid; exact .inl hsym
    · simp only [heq] at hid
      exact .inr (.inl ⟨id', v, hid, hsym⟩)
  · exact .inr (.inr ⟨A, hA, hsym⟩)

theorem containsSym_updateAbsVals {Ω : State} {absId : AbsId} {vals' : List Val} {σ : SymId}
    (h : (Ω.updateAbsVals absId vals').containsSym σ) :
    (∃ v ∈ vals', v.containsSym σ = Bool.true) ∨ Ω.containsSym σ := by
  rcases h with ⟨id', v, hid, hsym⟩ | ⟨B, hB, hsym⟩
  · exact .inr (.inl ⟨id', v, hid, hsym⟩)
  · simp only [State.updateAbsVals, List.mem_map] at hB
    rcases hB with ⟨A, hA, rfl⟩
    by_cases heq : A.absId == absId
    · simp only [heq, ↓reduceIte, RegionAbs.containsSym, RegionAbs.containsValsSym,
        RegionAbs.containsProjsSym, Bool.or_eq_true, List.any_eq_true] at hsym
      rcases hsym with hv | ⟨p, hp, hps⟩
      · exact .inl hv
      · exact .inr (.inr ⟨A, hA, by
          simp only [RegionAbs.containsSym, RegionAbs.containsProjsSym, Bool.or_eq_true, List.any_eq_true]
          exact .inr ⟨p, hp, hps⟩⟩)
    · simp only [heq] at hsym
      exact .inr (.inr ⟨A, hA, hsym⟩)

private theorem val_containsSym_of_findSharedLoan? {v w : Val} {ℓ : Loan} {σ : SymId}
    (hfind : v.findSharedLoan? ℓ = some w) (hsym : w.containsSym σ = Bool.true) :
    v.containsSym σ = Bool.true := by
  induction v generalizing w with
  | loanShr ℓ' v₀ ih =>
    simp only [Val.findSharedLoan?] at hfind
    by_cases hℓ : ℓ' == ℓ
    · simp only [hℓ, ↓reduceIte, Option.some.injEq] at hfind
      subst hfind; exact hsym
    · simp only [hℓ] at hfind
      exact ih hfind hsym
  | pair v₀ v₁ ih₀ ih₁ =>
    simp only [Val.findSharedLoan?] at hfind
    cases h₀ : v₀.findSharedLoan? ℓ with
    | some w₀ =>
      rw [h₀] at hfind; cases hfind
      simp [Val.containsSym, ih₀ h₀ hsym]
    | none =>
      rw [h₀] at hfind
      change v₁.findSharedLoan? ℓ = some w at hfind
      simp [Val.containsSym, ih₁ hfind hsym]
  | left v _ ih | right v _ ih | borrowMut _ v ih =>
    exact ih hfind hsym
  | lit _ | rawPtr _ _ _ | bot _ | loanMut _ _ | borrowShr _ _ | borrowRes _ _ | sym _ _ | symB _ _ | ignored _ =>
    simp [Val.findSharedLoan?] at hfind

theorem containsSym_of_findSharedLoanVal? {Ω : State} {ℓ : Loan} {w : Val} {σ : SymId}
    (hfind : Ω.findSharedLoanVal? ℓ = some w) (hsym : w.containsSym σ = Bool.true) :
    Ω.containsSym σ := by
  unfold State.findSharedLoanVal? at hfind
  cases henv : (Iris.Std.FiniteMap.toList (M := StateF) Ω.env).findSome? (fun (_, v) => v.findSharedLoan? ℓ) with
  | some w₀ =>
    rw [henv] at hfind; cases hfind
    obtain ⟨⟨id, v⟩, hmem, hv⟩ := exists_mem_of_findSome? henv
    have hid := (Iris.Std.LawfulFiniteMap.toList_get (M := StateF) (m := Ω.env) (k := id) (v := v)).mp hmem
    exact .inl ⟨id, v, hid, val_containsSym_of_findSharedLoan? hv hsym⟩
  | none =>
    rw [henv] at hfind
    change Ω.abs.findSome? (fun A => A.vals.findSome? (fun v => v.findSharedLoan? ℓ)) = some w at hfind
    obtain ⟨A, hA, hvals⟩ := exists_mem_of_findSome? hfind
    obtain ⟨v, hv_mem, hv⟩ := exists_mem_of_findSome? hvals
    exact .inr ⟨A, hA, by
      simp only [RegionAbs.containsSym, RegionAbs.containsValsSym, Bool.or_eq_true, List.any_eq_true]
      exact Or.inl ⟨v, hv_mem, val_containsSym_of_findSharedLoan? hv hsym⟩⟩

theorem containsSym_of_lookup {Ω : State} {h : Hole} {v : Val} {σ : SymId}
    (hlook : Ω.lookup h = some v) (hsym : v.containsSym σ = Bool.true) :
    Ω.containsSym σ := by
  induction h generalizing v with
  | id id' => exact .inl ⟨id', v, hlook, hsym⟩
  | abs absId idx =>
    simp only [State.lookup] at hlook
    cases hA : Ω.findAbs? absId with
    | none => rw [hA] at hlook; cases hlook
    | some A =>
      rw [hA] at hlook
      have hA_mem : A ∈ Ω.abs := List.mem_of_find?_eq_some hA
      have hv_mem : v ∈ A.vals := List.mem_of_getElem? hlook
      exact .inr ⟨A, hA_mem, by
        simp only [RegionAbs.containsSym, RegionAbs.containsValsSym, Bool.or_eq_true, List.any_eq_true]
        exact Or.inl ⟨v, hv_mem, hsym⟩⟩
  | step h δ ih =>
    cases δ <;> simp only [State.lookup] at hlook
    · split at hlook <;> try contradiction
      cases hlook; rename_i v₁ hpair; exact ih hpair (by simp [Val.containsSym, hsym])
    · split at hlook <;> try contradiction
      cases hlook; rename_i v₀ _ hpair; exact ih hpair (by simp [Val.containsSym, hsym])
    · split at hlook <;> try contradiction
      cases hlook; rename_i τ₁ hleft; exact ih hleft hsym
    · split at hlook <;> try contradiction
      cases hlook; rename_i τ₀ hright; exact ih hright hsym
    · split at hlook <;> try contradiction
      cases hlook; rename_i ℓ _ hbor; exact ih hbor hsym
    · split at hlook <;> try contradiction
      cases hlook; rename_i ℓ _ hloan; exact ih hloan hsym

theorem containsSym_of_update {Ω Ω' : State} {h : Hole} {w : Val} {σ : SymId}
    (hupd : Ω.update h w = some Ω') (hsym : Ω'.containsSym σ) :
    w.containsSym σ = Bool.true ∨ Ω.containsSym σ := by
  induction h generalizing w Ω' with
  | id id' =>
    simp only [State.update, Option.some.injEq] at hupd
    subst hupd; exact containsSym_set hsym
  | abs absId idx =>
    simp only [State.update] at hupd
    cases hA : Ω.findAbs? absId with
    | none => rw [hA] at hupd; cases hupd
    | some A =>
      by_cases hidx : idx < A.vals.length
      · simp only [hA, hidx, ↓reduceIte, Option.some.injEq] at hupd
        subst hupd
        rcases containsSym_updateAbsVals hsym with ⟨v, hv_mem, hv_sym⟩ | hΩ
        · rcases List.mem_or_eq_of_mem_set hv_mem with hvA | rfl
          · exact .inr (.inr ⟨A, List.mem_of_find?_eq_some hA, by
              simp only [RegionAbs.containsSym, RegionAbs.containsValsSym, Bool.or_eq_true, List.any_eq_true]
              exact Or.inl ⟨v, hvA, hv_sym⟩⟩)
          · exact .inl hv_sym
        · exact .inr hΩ
      · simp [hA, hidx] at hupd
  | step h δ ih =>
    cases δ <;> simp only [State.update] at hupd
    · split at hupd <;> try contradiction
      rename_i v₀ v₁ hlook
      rcases ih hupd hsym with hpair | hΩ
      · simp only [Val.containsSym, Bool.or_eq_true] at hpair
        rcases hpair with hw | hv₁
        · exact .inl hw
        · exact .inr (containsSym_of_lookup hlook (by simp [Val.containsSym, hv₁]))
      · exact .inr hΩ
    · split at hupd <;> try contradiction
      rename_i v₀ v₁ hlook
      rcases ih hupd hsym with hpair | hΩ
      · simp only [Val.containsSym, Bool.or_eq_true] at hpair
        rcases hpair with hv₀ | hw
        · exact .inr (containsSym_of_lookup hlook (by simp [Val.containsSym, hv₀]))
        · exact .inl hw
      · exact .inr hΩ
    · split at hupd <;> try contradiction
      simpa [Val.containsSym] using ih hupd hsym
    · split at hupd <;> try contradiction
      simpa [Val.containsSym] using ih hupd hsym
    · split at hupd <;> try contradiction
      simpa [Val.containsSym] using ih hupd hsym
    · split at hupd <;> try contradiction
      simpa [Val.containsSym] using ih hupd hsym

theorem containsValsSym_set {Ω : State} {id : Ident} {w : Val} {σ : SymId}
    (h : (Ω.set id w).containsValsSym σ) :
    w.containsSym σ = Bool.true ∨ Ω.containsValsSym σ := by
  rcases h with ⟨id', v, hid, hsym⟩ | ⟨A, hA, hsym⟩
  · rw [State.set_apply] at hid
    by_cases heq : id' == id
    · simp only [heq, ↓reduceIte, Option.some.injEq] at hid
      subst hid; exact .inl hsym
    · simp only [heq] at hid
      exact .inr (.inl ⟨id', v, hid, hsym⟩)
  · exact .inr (.inr ⟨A, hA, hsym⟩)

theorem containsValsSym_updateAbsVals {Ω : State} {absId : AbsId} {vals' : List Val} {σ : SymId}
    (h : (Ω.updateAbsVals absId vals').containsValsSym σ) :
    (∃ v ∈ vals', v.containsSym σ = Bool.true) ∨ Ω.containsValsSym σ := by
  rcases h with ⟨id', v, hid, hsym⟩ | ⟨B, hB, hsym⟩
  · exact .inr (.inl ⟨id', v, hid, hsym⟩)
  · simp only [State.updateAbsVals, List.mem_map] at hB
    rcases hB with ⟨A, hA, rfl⟩
    by_cases heq : A.absId == absId
    · simp only [heq, ↓reduceIte, RegionAbs.containsValsSym, List.any_eq_true] at hsym
      exact .inl hsym
    · simp only [heq] at hsym
      exact .inr (.inr ⟨A, hA, hsym⟩)

theorem containsValsSym_of_findSharedLoanVal? {Ω : State} {ℓ : Loan} {w : Val} {σ : SymId}
    (hfind : Ω.findSharedLoanVal? ℓ = some w) (hsym : w.containsSym σ = Bool.true) :
    Ω.containsValsSym σ := by
  unfold State.findSharedLoanVal? at hfind
  cases henv : (Iris.Std.FiniteMap.toList (M := StateF) Ω.env).findSome? (fun (_, v) => v.findSharedLoan? ℓ) with
  | some w₀ =>
    rw [henv] at hfind; cases hfind
    obtain ⟨⟨id, v⟩, hmem, hv⟩ := exists_mem_of_findSome? henv
    have hid := (Iris.Std.LawfulFiniteMap.toList_get (M := StateF) (m := Ω.env) (k := id) (v := v)).mp hmem
    exact .inl ⟨id, v, hid, val_containsSym_of_findSharedLoan? hv hsym⟩
  | none =>
    rw [henv] at hfind
    change Ω.abs.findSome? (fun A => A.vals.findSome? (fun v => v.findSharedLoan? ℓ)) = some w at hfind
    obtain ⟨A, hA, hvals⟩ := exists_mem_of_findSome? hfind
    obtain ⟨v, hv_mem, hv⟩ := exists_mem_of_findSome? hvals
    exact .inr ⟨A, hA, by
      simp only [RegionAbs.containsValsSym, List.any_eq_true]
      exact ⟨v, hv_mem, val_containsSym_of_findSharedLoan? hv hsym⟩⟩

theorem containsValsSym_of_lookup {Ω : State} {h : Hole} {v : Val} {σ : SymId}
    (hlook : Ω.lookup h = some v) (hsym : v.containsSym σ = Bool.true) :
    Ω.containsValsSym σ := by
  induction h generalizing v with
  | id id' => exact .inl ⟨id', v, hlook, hsym⟩
  | abs absId idx =>
    simp only [State.lookup] at hlook
    cases hA : Ω.findAbs? absId with
    | none => rw [hA] at hlook; cases hlook
    | some A =>
      rw [hA] at hlook
      have hA_mem : A ∈ Ω.abs := List.mem_of_find?_eq_some hA
      have hv_mem : v ∈ A.vals := List.mem_of_getElem? hlook
      exact .inr ⟨A, hA_mem, by
        simp only [RegionAbs.containsValsSym, List.any_eq_true]
        exact ⟨v, hv_mem, hsym⟩⟩
  | step h δ ih =>
    cases δ <;> simp only [State.lookup] at hlook
    · split at hlook <;> try contradiction
      cases hlook; rename_i v₁ hpair; exact ih hpair (by simp [Val.containsSym, hsym])
    · split at hlook <;> try contradiction
      cases hlook; rename_i v₀ _ hpair; exact ih hpair (by simp [Val.containsSym, hsym])
    · split at hlook <;> try contradiction
      cases hlook; rename_i τ₁ hleft; exact ih hleft hsym
    · split at hlook <;> try contradiction
      cases hlook; rename_i τ₀ hright; exact ih hright hsym
    · split at hlook <;> try contradiction
      cases hlook; rename_i ℓ _ hbor; exact ih hbor hsym
    · split at hlook <;> try contradiction
      cases hlook; rename_i ℓ _ hloan; exact ih hloan hsym

theorem containsValsSym_of_update {Ω Ω' : State} {h : Hole} {w : Val} {σ : SymId}
    (hupd : Ω.update h w = some Ω') (hsym : Ω'.containsValsSym σ) :
    w.containsSym σ = Bool.true ∨ Ω.containsValsSym σ := by
  induction h generalizing w Ω' with
  | id id' =>
    simp only [State.update, Option.some.injEq] at hupd
    subst hupd; exact containsValsSym_set hsym
  | abs absId idx =>
    simp only [State.update] at hupd
    cases hA : Ω.findAbs? absId with
    | none => rw [hA] at hupd; cases hupd
    | some A =>
      by_cases hidx : idx < A.vals.length
      · simp only [hA, hidx, ↓reduceIte, Option.some.injEq] at hupd
        subst hupd
        rcases containsValsSym_updateAbsVals hsym with ⟨v, hv_mem, hv_sym⟩ | hΩ
        · rcases List.mem_or_eq_of_mem_set hv_mem with hvA | rfl
          · exact .inr (.inr ⟨A, List.mem_of_find?_eq_some hA, by
              simp only [RegionAbs.containsValsSym, List.any_eq_true]
              exact ⟨v, hvA, hv_sym⟩⟩)
          · exact .inl hv_sym
        · exact .inr hΩ
      · simp [hA, hidx] at hupd
  | step h δ ih =>
    cases δ <;> simp only [State.update] at hupd
    · split at hupd <;> try contradiction
      rename_i v₀ v₁ hlook
      rcases ih hupd hsym with hpair | hΩ
      · simp only [Val.containsSym, Bool.or_eq_true] at hpair
        rcases hpair with hw | hv₁
        · exact .inl hw
        · exact .inr (containsValsSym_of_lookup hlook (by simp [Val.containsSym, hv₁]))
      · exact .inr hΩ
    · split at hupd <;> try contradiction
      rename_i v₀ v₁ hlook
      rcases ih hupd hsym with hpair | hΩ
      · simp only [Val.containsSym, Bool.or_eq_true] at hpair
        rcases hpair with hv₀ | hw
        · exact .inr (containsValsSym_of_lookup hlook (by simp [Val.containsSym, hv₀]))
        · exact .inl hw
      · exact .inr hΩ
    · split at hupd <;> try contradiction
      simpa [Val.containsSym] using ih hupd hsym
    · split at hupd <;> try contradiction
      simpa [Val.containsSym] using ih hupd hsym
    · split at hupd <;> try contradiction
      simpa [Val.containsSym] using ih hupd hsym
    · split at hupd <;> try contradiction
      simpa [Val.containsSym] using ih hupd hsym

theorem abs_of_update {Ω Ω' : State} {h : Hole} {w : Val} {B : RegionAbs}
    (hupd : Ω.update h w = some Ω') (hB : B ∈ Ω'.abs) :
    ∃ A ∈ Ω.abs, B.absId = A.absId := by
  induction h generalizing w Ω' with
  | id id' =>
    simp only [State.update, Option.some.injEq] at hupd
    subst hupd; exact ⟨B, hB, rfl⟩
  | abs absId idx =>
    simp only [State.update] at hupd
    cases hA : Ω.findAbs? absId with
    | none => rw [hA] at hupd; cases hupd
    | some A₀ =>
      by_cases hidx : idx < A₀.vals.length
      · simp only [hA, hidx, ↓reduceIte, Option.some.injEq] at hupd
        subst hupd
        simp only [State.updateAbsVals, List.mem_map] at hB
        rcases hB with ⟨A, hA_mem, rfl⟩
        by_cases heq : A.absId == absId <;> simp [heq] <;> exact ⟨A, hA_mem, rfl⟩
      · simp [hA, hidx] at hupd
  | step h δ ih =>
    cases δ <;> simp only [State.update] at hupd <;>
      (split at hupd <;> try contradiction) <;> exact ih hupd hB

theorem SemWF.of_update {E : LeanDev.ITree.Effect} {S : EnvStateITree E} {Ω' : State}
    {h : Hole} {w : Val} (hwf : S.SemWF) (hupd : S.Ω.update h w = some Ω')
    (hw : ∀ σ, w.containsSym σ = Bool.true → ∃ dv, S.ρ.getVar (.sym σ) = some dv) :
    (S.stepTo Ω' S.ρ).SemWF where
  sym_bound σ hcon := by
    rcases containsValsSym_of_update hupd hcon with hws | hΩ
    · exact hw σ hws
    · exact hwf.sym_bound σ hΩ
  abs_bound B hB := by
    obtain ⟨A, hA, hid⟩ := abs_of_update hupd hB
    exact hid ▸ hwf.abs_bound A hA

theorem SemWF.set_sym {E : LeanDev.ITree.Effect} {S : EnvStateITree E} (hwf : S.SemWF)
    (σ' : SymId) (dv : DataVal) :
    (S.stepTo S.Ω (S.ρ.setVar (.sym σ') dv)).SemWF where
  sym_bound σ hnot := by
    by_cases heq : σ = σ'
    · subst heq; exact ⟨dv, by simp⟩
    · obtain ⟨w, hw⟩ := hwf.sym_bound σ hnot
      exact ⟨w, by simp [heq, hw]⟩
  abs_bound A hA := by
    obtain ⟨f, hf⟩ := hwf.abs_bound A hA
    exact ⟨f, by simp [hf]⟩

end EnvStateITree

theorem EvalValData.congr_sym {Ω : State} {ρ₀ ρ₁ : DataEnv} {v : Val} {dv? : Option DataVal}
    (heval : EvalValData Ω ρ₀ v dv?)
    (hvin : ∀ σ, v.containsSym σ = Bool.true → ¬ Ω.FreshSym σ)
    (hsym : ∀ σ, ¬ Ω.FreshSym σ → ρ₀.lookup? (.sym σ) = ρ₁.lookup? (.sym σ)) :
    EvalValData Ω ρ₁ v dv? := by
  induction heval with
  | lit l => exact .lit l
  | rawPtr bi off τ => exact .rawPtr bi off τ
  | sym σ τ =>
    rw [hsym σ (hvin σ (by simp [Val.containsSym]))]
    exact .sym σ τ
  | symB σ τ =>
    rw [hsym σ (hvin σ (by simp [Val.containsSym]))]
    exact .symB σ τ
  | pair _ _ ih₀ ih₁ =>
    exact .pair
      (ih₀ (fun σ h => hvin σ (by simp [Val.containsSym, h])))
      (ih₁ (fun σ h => hvin σ (by simp [Val.containsSym, h])))
  | left τ _ ih => exact .left τ (ih (fun σ h => hvin σ (by simpa [Val.containsSym] using h)))
  | right τ _ ih => exact .right τ (ih (fun σ h => hvin σ (by simpa [Val.containsSym] using h)))
  | borrowMut ℓ _ ih => exact .borrowMut ℓ (ih (fun σ h => hvin σ (by simpa [Val.containsSym] using h)))
  | loanShr ℓ _ ih => exact .loanShr ℓ (ih (fun σ h => hvin σ (by simpa [Val.containsSym] using h)))
  | borrowShr τ hfind _ ih =>
    exact .borrowShr τ hfind (ih (fun _ h hf => hf (EnvStateITree.containsSym_of_findSharedLoanVal? hfind h)))
  | borrowRes τ hfind _ ih =>
    exact .borrowRes τ hfind (ih (fun _ h hf => hf (EnvStateITree.containsSym_of_findSharedLoanVal? hfind h)))
  | bot τ => exact .bot τ
  | loanMut ℓ τ => exact .loanMut ℓ τ
  | ignored τ => exact .ignored τ

theorem EvalValDefaultData.isSome_of_sym_bound {Ω : State} {ρ : DataEnv} {v : Val}
    {dv? : Option DataVal}
    (heval : EvalValDefaultData Ω ρ v dv?)
    (hvin : ∀ σ, v.containsSym σ = Bool.true → ¬ Ω.FreshSym σ)
    (hsym : ∀ σ, ¬ Ω.FreshSym σ → ∃ dv, ρ.lookup? (.sym σ) = some dv) :
    dv?.isSome = Bool.true := by
  induction heval with
  | lit _ | rawPtr _ _ _ | bot _ | loanMut _ _ | ignored _ => rfl
  | sym σ _ | symB σ _ =>
    obtain ⟨dv, hdv⟩ := hsym σ (hvin σ (by simp [Val.containsSym]))
    simp [hdv]
  | pair _ _ ih₀ ih₁ =>
    rcases Option.isSome_iff_exists.mp (ih₀ (fun σ h => hvin σ (by simp [Val.containsSym, h]))) with ⟨d₀, hd₀⟩
    rcases Option.isSome_iff_exists.mp (ih₁ (fun σ h => hvin σ (by simp [Val.containsSym, h]))) with ⟨d₁, hd₁⟩
    simp [hd₀, hd₁]
  | left _ _ ih | right _ _ ih =>
    rcases Option.isSome_iff_exists.mp (ih (fun σ h => hvin σ (by simpa [Val.containsSym] using h))) with ⟨d, hd⟩
    simp [hd]
  | borrowMut _ _ ih | loanShr _ _ ih =>
    exact ih (fun σ h => hvin σ (by simpa [Val.containsSym] using h))
  | borrowShr _ hfind _ ih | borrowRes _ hfind _ ih =>
    exact ih (fun _ h hf => hf (EnvStateITree.containsSym_of_findSharedLoanVal? hfind h))

theorem EvalValDefaultData.of_evalValData_some {Ω : State} {ρ : DataEnv} {v : Val} {dv : DataVal}
    (h : EvalValData Ω ρ v (some dv)) :
    EvalValDefaultData Ω ρ v (some dv) := by
  generalize hout : (some dv : Option DataVal) = out at h
  induction h generalizing dv with
  | lit l => cases hout; exact .lit l
  | rawPtr bi off τ => cases hout; exact .rawPtr bi off τ
  | sym σ τ => exact .sym σ τ
  | symB σ τ => exact .symB σ τ
  | @pair _ _ dv₀? dv₁? _ _ ih₀ ih₁ =>
    cases dv₀? with
    | none => simp [pairDataOpt] at hout
    | some a =>
      cases dv₁? with
      | none => simp [pairDataOpt] at hout
      | some b =>
        simp only [pairDataOpt_some_some, Option.some.injEq] at hout; subst hout
        exact .pair (ih₀ rfl) (ih₁ rfl)
  | @left _ τ dv? _ ih =>
    cases dv? with
    | none => simp at hout
    | some a => simp only [Option.map_some, Option.some.injEq] at hout; subst hout; exact .left τ (ih rfl)
  | @right _ τ dv? _ ih =>
    cases dv? with
    | none => simp at hout
    | some a => simp only [Option.map_some, Option.some.injEq] at hout; subst hout; exact .right τ (ih rfl)
  | borrowMut ℓ _ ih => exact .borrowMut ℓ (ih hout)
  | loanShr ℓ _ ih => exact .loanShr ℓ (ih hout)
  | borrowShr τ hfind _ ih => exact .borrowShr τ hfind (ih hout)
  | borrowRes τ hfind _ ih => exact .borrowRes τ hfind (ih hout)
  | bot _ | loanMut _ _ | ignored _ => cases hout

/-! ## Live-Subvalue Agreement (`ValLiveAgreeData`) -/

/-- Structural agreement between two `DataVal`s on the live (non-`⊥`, non-`.loanMut`,
    non-`.ignored`) subtrees of an LLBC# value `w`. -/
inductive ValLiveAgreeData : Val → DataVal → DataVal → Prop where
  | lit (l : Lit) (dv : DataVal) :
      ValLiveAgreeData (.lit l) dv dv
  | rawPtr (bi off : Nat) (τ : Ty) (dv : DataVal) :
      ValLiveAgreeData (.rawPtr bi off τ) dv dv
  | sym (σ : SymId) (τ : Ty) (dv : DataVal) :
      ValLiveAgreeData (.sym σ τ) dv dv
  | symB (σ : SymId) (τ : Ty) (dv : DataVal) :
      ValLiveAgreeData (.symB σ τ) dv dv
  | pair {v₀ v₁ : Val} {a₀ b₀ a₁ b₁ : DataVal}
      (h₀ : ValLiveAgreeData v₀ a₀ a₁) (h₁ : ValLiveAgreeData v₁ b₀ b₁) :
      ValLiveAgreeData (.pair v₀ v₁) (.pair a₀ b₀) (.pair a₁ b₁)
  | left {v : Val} (τ : Ty) {a₀ a₁ : DataVal}
      (hv : ValLiveAgreeData v a₀ a₁) :
      ValLiveAgreeData (.left v τ) (.inl a₀) (.inl a₁)
  | right {v : Val} (τ : Ty) {a₀ a₁ : DataVal}
      (hv : ValLiveAgreeData v a₀ a₁) :
      ValLiveAgreeData (.right v τ) (.inr a₀) (.inr a₁)
  | borrowMut (ℓ : Loan) {v : Val} {dv₀ dv₁ : DataVal}
      (hv : ValLiveAgreeData v dv₀ dv₁) :
      ValLiveAgreeData (.borrowMut ℓ v) dv₀ dv₁
  | loanShr (ℓ : Loan) {v : Val} {dv₀ dv₁ : DataVal}
      (hv : ValLiveAgreeData v dv₀ dv₁) :
      ValLiveAgreeData (.loanShr ℓ v) dv₀ dv₁
  | borrowShr (ℓ : Loan) (τ : Ty) (dv : DataVal) :
      ValLiveAgreeData (.borrowShr ℓ τ) dv dv
  | borrowRes (ℓ : Loan) (τ : Ty) (dv : DataVal) :
      ValLiveAgreeData (.borrowRes ℓ τ) dv dv
  | bot (τ : Ty) (dv₀ dv₁ : DataVal) :
      ValLiveAgreeData (.bot τ) dv₀ dv₁
  | loanMut (ℓ : Loan) (τ : Ty) (dv₀ dv₁ : DataVal) :
      ValLiveAgreeData (.loanMut ℓ τ) dv₀ dv₁
  | ignored (τ : Ty) (dv₀ dv₁ : DataVal) :
      ValLiveAgreeData (.ignored τ) dv₀ dv₁

end LeanDev.LLBCSharp
