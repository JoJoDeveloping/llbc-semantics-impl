import LeanDev.LLBCSharp.Basic.Syntax
import LeanDev.LLBCSharp.Basic.Holes
import LeanDev.HLLC

/-!
# HLLC-Instrumented LLBC# State (`EnvState`)

This file provides the state layer for the HLLC-instrumented drop-in replacement
of `LeanDev.LLBCSharp.Basic`. It bundles an LLBC# state `Ω : State` with an
HLLC runtime environment `ρ : HLLCEnv` (mapping disambiguated variable names to
`HLLC.Val`s), together with variable naming prefixes (`progVar`, `anonVar`,
`symVar`, `backVar`, `tmpVar`), active-loan/borrow arity helpers on region
abstractions, and value interpretation (`evalVal`).
-/

namespace LeanDev.LLBCSharp

/-! ## Disambiguated Variable Naming Prefixes -/

/-- HLLC variable name for an LLBC# program variable `x`. -/
def progVar (x : Var) : Var := "v_" ++ x

/-- HLLC variable name for an LLBC# unnamed return slot `_i`. -/
def anonVar (u : Unnamed) : Var := "_unnamed_" ++ String.ofList (List.replicate u '_')

/-- HLLC variable name for a symbolic value `σ`. -/
def symVar (σ : SymId) : Var := "_sym_" ++ String.ofList (List.replicate σ '_')

/-- HLLC variable name for the backward function closure of region abstraction `a`. -/
def backVar (a : AbsId) : Var := "_back_" ++ String.ofList (List.replicate a '_')

/-- HLLC variable name for a locally-scoped temporary variable at index `idx`. -/
def tmpVar (idx : Nat) : Var := "_tmp_" ++ String.ofList (List.replicate idx '_')

/-- Map an LLBC# `Ident` to its disambiguated HLLC variable name. -/
def identToHLLC : Ident → Var
  | .var x => progVar x
  | .unnamed u => anonVar u

theorem progVar_inj {x y : Var} : progVar x = progVar y ↔ x = y := by
  constructor
  · intro h
    have h0 := congrArg (fun s => s.toList.drop 2) h
    simp [progVar] at h0
    exact String.ext_iff.mpr h0
  · intro h; subst h; rfl

theorem anonVar_inj {u₁ u₂ : Unnamed} : anonVar u₁ = anonVar u₂ ↔ u₁ = u₂ := by
  constructor
  · intro h
    have h0 := congrArg (fun s => s.toList.length) h
    simp [anonVar] at h0
    omega
  · intro h; subst h; rfl

theorem symVar_inj {σ₁ σ₂ : SymId} : symVar σ₁ = symVar σ₂ ↔ σ₁ = σ₂ := by
  constructor
  · intro h
    have h0 := congrArg (fun s => s.toList.length) h
    simp [symVar] at h0
    omega
  · intro h; subst h; rfl

theorem backVar_inj {a₁ a₂ : AbsId} : backVar a₁ = backVar a₂ ↔ a₁ = a₂ := by
  constructor
  · intro h
    have h0 := congrArg (fun s => s.toList.length) h
    simp [backVar] at h0
    omega
  · intro h; subst h; rfl

theorem tmpVar_inj {i₁ i₂ : Nat} : tmpVar i₁ = tmpVar i₂ ↔ i₁ = i₂ := by
  constructor
  · intro h
    have h0 := congrArg (fun s => s.toList.length) h
    simp [tmpVar] at h0
    omega
  · intro h; subst h; rfl

theorem progVar_ne_anonVar (x : Var) (u : Unnamed) : progVar x ≠ anonVar u := by
  intro h
  have h0 := congrArg (fun s => s.toList.head?) h
  simp [progVar, anonVar] at h0

theorem progVar_ne_symVar (x : Var) (σ : SymId) : progVar x ≠ symVar σ := by
  intro h
  have h0 := congrArg (fun s => s.toList.head?) h
  simp [progVar, symVar] at h0

theorem progVar_ne_backVar (x : Var) (a : AbsId) : progVar x ≠ backVar a := by
  intro h
  have h0 := congrArg (fun s => s.toList.head?) h
  simp [progVar, backVar] at h0

theorem progVar_ne_tmpVar (x : Var) (idx : Nat) : progVar x ≠ tmpVar idx := by
  intro h
  have h0 := congrArg (fun s => s.toList.head?) h
  simp [progVar, tmpVar] at h0

theorem anonVar_ne_symVar (u : Unnamed) (σ : SymId) : anonVar u ≠ symVar σ := by
  intro h
  have h0 := congrArg (fun s => s.toList.drop 1 |>.head?) h
  simp [anonVar, symVar] at h0

theorem anonVar_ne_backVar (u : Unnamed) (a : AbsId) : anonVar u ≠ backVar a := by
  intro h
  have h0 := congrArg (fun s => s.toList.drop 1 |>.head?) h
  simp [anonVar, backVar] at h0

theorem anonVar_ne_tmpVar (u : Unnamed) (idx : Nat) : anonVar u ≠ tmpVar idx := by
  intro h
  have h0 := congrArg (fun s => s.toList.drop 1 |>.head?) h
  simp [anonVar, tmpVar] at h0

theorem symVar_ne_backVar (σ : SymId) (a : AbsId) : symVar σ ≠ backVar a := by
  intro h
  have h0 := congrArg (fun s => s.toList.drop 1 |>.head?) h
  simp [symVar, backVar] at h0

theorem symVar_ne_tmpVar (σ : SymId) (idx : Nat) : symVar σ ≠ tmpVar idx := by
  intro h
  have h0 := congrArg (fun s => s.toList.drop 1 |>.head?) h
  simp [symVar, tmpVar] at h0

theorem backVar_ne_tmpVar (a : AbsId) (idx : Nat) : backVar a ≠ tmpVar idx := by
  intro h
  have h0 := congrArg (fun s => s.toList.drop 1 |>.head?) h
  simp [backVar, tmpVar] at h0

theorem identToHLLC_inj {id₁ id₂ : Ident} : identToHLLC id₁ = identToHLLC id₂ ↔ id₁ = id₂ := by
  cases id₁ with
  | var x =>
    cases id₂ with
    | var y => simp [identToHLLC, progVar_inj]
    | unnamed u =>
      simp only [identToHLLC]
      exact ⟨fun h => False.elim (progVar_ne_anonVar x u h), fun h => by cases h⟩
  | unnamed u =>
    cases id₂ with
    | var y =>
      simp only [identToHLLC]
      exact ⟨fun h => False.elim (progVar_ne_anonVar y u h.symm), fun h => by cases h⟩
    | unnamed v => simp [identToHLLC, anonVar_inj]

theorem identToHLLC_ne_symVar (id : Ident) (σ : SymId) : identToHLLC id ≠ symVar σ := by
  cases id with
  | var x => exact progVar_ne_symVar x σ
  | unnamed u => exact anonVar_ne_symVar u σ

theorem identToHLLC_ne_backVar (id : Ident) (a : AbsId) : identToHLLC id ≠ backVar a := by
  cases id with
  | var x => exact progVar_ne_backVar x a
  | unnamed u => exact anonVar_ne_backVar u a

theorem identToHLLC_ne_tmpVar (id : Ident) (idx : Nat) : identToHLLC id ≠ tmpVar idx := by
  cases id with
  | var x => exact progVar_ne_tmpVar x idx
  | unnamed u => exact anonVar_ne_tmpVar u idx

/-! ## Type Erasure, Default Values, and Active Mutable Loan & Borrow Helpers -/

/-- Type erasure from LLBC# types to HLLC types. -/
def eraseTySharp : Ty → HLLC.Ty
  | .bool => .bool
  | .int => .int
  | .unit => .unit
  | .pair τ₀ τ₁ => .pair (eraseTySharp τ₀) (eraseTySharp τ₁)
  | .sum τ₀ τ₁ => .sum (eraseTySharp τ₀) (eraseTySharp τ₁)
  | .ref _ τ => eraseTySharp τ
  | .refMut _ τ => eraseTySharp τ

@[simp]
theorem eraseTySharp_eraseRegions (τ : Ty) :
    eraseTySharp τ.eraseRegions = eraseTySharp τ := by
  induction τ <;> simp [Ty.eraseRegions, eraseTySharp, *]

theorem eraseTySharp_eq_of_eqUpToRegions {τ₁ τ₂ : Ty} (h : EqUpToRegions τ₁ τ₂) :
    eraseTySharp τ₁ = eraseTySharp τ₂ := by
  induction h <;> simp [eraseTySharp, *]

/-- Canonical default HLLC value of type `eraseTySharp τ`. -/
def defaultHLLCVal : Ty → HLLC.Val
  | .bool => .lit (.bool Bool.false)
  | .int => .lit (.int 0)
  | .unit => .lit .unit
  | .pair τ₀ τ₁ => .pair (defaultHLLCVal τ₀) (defaultHLLCVal τ₁)
  | .sum τ₀ _ => .inl (defaultHLLCVal τ₀)
  | .ref _ τ | .refMut _ τ => defaultHLLCVal τ

/-- Canonical default HLLC value of an HLLC type `τ`. -/
def defaultValOfHLLCTy : HLLC.Ty → HLLC.Val
  | .bool => .lit (.bool Bool.false)
  | .int => .lit (.int 0)
  | .unit => .lit .unit
  | .pair τ₀ τ₁ => .pair (defaultValOfHLLCTy τ₀) (defaultValOfHLLCTy τ₁)
  | .sum τ₀ _ => .inl (defaultValOfHLLCTy τ₀)
  | .fn _ τ_ret => .lam (tmpVar 0) (.val (defaultValOfHLLCTy τ_ret))

/-- Look up an HLLC expression for a typed loan `(ℓ, τ)` in `table`, falling back to `defaultValOfHLLCTy τ`. -/
def lookupLoanExpr (table : List ((Loan × HLLC.Ty) × HLLC.Expr)) (p : Loan × HLLC.Ty) : HLLC.Expr :=
  match table.findSome? (fun (q, e) => if q == p then some e else none) with
  | some e => e
  | none => .val (defaultValOfHLLCTy p.2)

/-- Look up a variable expression `.var x` for a typed loan `(ℓ, τ)` in `table`, falling back to `defaultValOfHLLCTy τ`. -/
def lookupLoanVarExpr (table : List ((Loan × HLLC.Ty) × Var)) (p : Loan × HLLC.Ty) : HLLC.Expr :=
  lookupLoanExpr (table.map (fun (q, x) => (q, .var x))) p

/-- Ordered list of active mutable loan IDs inside an LLBC# value. -/
def Val.activeLoansMut : Val → List Loan
  | .lit _ | .bot _ | .borrowShr _ _ | .borrowRes _ _ | .sym _ _ | .ignored _ => []
  | .left v _ | .right v _ | .borrowMut _ v | .loanShr _ v => v.activeLoansMut
  | .pair v₀ v₁ => v₀.activeLoansMut ++ v₁.activeLoansMut
  | .loanMut ℓ _ => [ℓ]

/-- Ordered list of active mutable `(Loan, HLLC.Ty)` pairs inside an LLBC# value. -/
def Val.activeLoansMutTyped : Val → List (Loan × HLLC.Ty)
  | .lit _ | .bot _ | .borrowShr _ _ | .borrowRes _ _ | .sym _ _ | .ignored _ => []
  | .left v _ | .right v _ | .borrowMut _ v | .loanShr _ v => v.activeLoansMutTyped
  | .pair v₀ v₁ => v₀.activeLoansMutTyped ++ v₁.activeLoansMutTyped
  | .loanMut ℓ τ => [(ℓ, eraseTySharp τ)]

/-- Ordered list of active mutable borrow `(Loan, Val)` pairs inside an LLBC# value. -/
def Val.activeBorrowsMut : Val → List (Loan × Val)
  | .lit _ | .bot _ | .loanMut _ _ | .borrowShr _ _ | .borrowRes _ _ | .sym _ _ | .ignored _ => []
  | .left v _ | .right v _ | .loanShr _ v => v.activeBorrowsMut
  | .pair v₀ v₁ => v₀.activeBorrowsMut ++ v₁.activeBorrowsMut
  | .borrowMut ℓ v => [(ℓ, v)]

/-- Ordered list of active mutable borrow `(Loan, HLLC.Ty)` pairs inside an LLBC# value. -/
def Val.activeBorrowsMutTyped : Val → List (Loan × HLLC.Ty)
  | .lit _ | .bot _ | .loanMut _ _ | .borrowShr _ _ | .borrowRes _ _ | .sym _ _ | .ignored _ => []
  | .left v _ | .right v _ | .loanShr _ v => v.activeBorrowsMutTyped
  | .pair v₀ v₁ => v₀.activeBorrowsMutTyped ++ v₁.activeBorrowsMutTyped
  | .borrowMut ℓ v => [(ℓ, eraseTySharp v.ty)]

/-- Ordered list of active mutable loans in a region abstraction `A`. -/
def RegionAbs.loansMut (A : RegionAbs) : List Loan :=
  A.vals.flatMap Val.activeLoansMut

/-- Ordered list of active mutable `(Loan, HLLC.Ty)` pairs in a region abstraction `A`. -/
def RegionAbs.loansMutTyped (A : RegionAbs) : List (Loan × HLLC.Ty) :=
  A.vals.flatMap Val.activeLoansMutTyped

/-- Ordered list of active mutable borrows in a region abstraction `A`. -/
def RegionAbs.borrowsMut (A : RegionAbs) : List (Loan × Val) :=
  A.vals.flatMap Val.activeBorrowsMut

/-- Ordered list of active mutable borrow `(Loan, HLLC.Ty)` pairs in a region abstraction `A`. -/
def RegionAbs.borrowsMutTyped (A : RegionAbs) : List (Loan × HLLC.Ty) :=
  A.vals.flatMap Val.activeBorrowsMutTyped

/-- Ordered list of HLLC input types for `backVar A.absId` (corresponding to `A.loansMut`). -/
def RegionAbs.loanMutTys (A : RegionAbs) : List HLLC.Ty :=
  A.loansMutTyped.map Prod.snd

/-- Ordered list of HLLC output types for `backVar A.absId` (corresponding to `A.borrowsMut`). -/
def RegionAbs.borrowMutTys (A : RegionAbs) : List HLLC.Ty :=
  A.borrowsMutTyped.map Prod.snd

/-- Input arity of `backVar A.absId`: count of active mutable loans in `A`. -/
def RegionAbs.numLoansMut (A : RegionAbs) : Nat :=
  A.loansMut.length

/-- Output arity of `backVar A.absId`: count of active mutable borrows in `A`. -/
def RegionAbs.numBorrowsMut (A : RegionAbs) : Nat :=
  A.borrowsMut.length

/-- Find the 0-based position of mutable loan `ℓ` among `A.loansMut`. -/
def RegionAbs.indexOfLoanMut? (A : RegionAbs) (ℓ : Loan) : Option Nat :=
  A.loansMut.idxOf? ℓ

/-- Find the 0-based position of mutable borrow `ℓ` among `A.borrowsMut`. -/
def RegionAbs.indexOfBorrowMut? (A : RegionAbs) (ℓ : Loan) : Option Nat :=
  (A.borrowsMut.map Prod.fst).idxOf? ℓ

/-! ## HLLC Tuple Helpers for Multi-Loan / Multi-Borrow Closures -/

/-- Build a right-nested HLLC tuple expression from a list of expressions. -/
def mkTupleExpr : List HLLC.Expr → HLLC.Expr
  | [] => .val (.lit .unit)
  | [e] => e
  | e :: es => .pair e (mkTupleExpr es)

/-- Build a right-nested HLLC tuple value from a list of values. -/
def mkTupleVal : List HLLC.Val → HLLC.Val
  | [] => .lit .unit
  | [v] => v
  | v :: vs => .pair v (mkTupleVal vs)

/-- Build a right-nested HLLC tuple type from a list of types. -/
def mkTupleTy : List HLLC.Ty → HLLC.Ty
  | [] => .unit
  | [τ] => τ
  | τ :: τs => .pair τ (mkTupleTy τs)

/-- Canonical HLLC function type of the backward closure `backVar A.absId` for region abstraction `A`. -/
def RegionAbs.backFnTy (A : RegionAbs) : HLLC.Ty :=
  .fn (mkTupleTy A.loanMutTys) (mkTupleTy A.borrowMutTys)

/-- Destructure a right-nested tuple expression `e_tup` into variables `xs` around `body`.
`tmpBase` is the starting index for fresh temporary tuple-splitting variables. -/
def letTuple (xs : List Var) (e_tup : HLLC.Expr) (body : HLLC.Expr) (tmpBase : Nat := 0) : HLLC.Expr :=
  match xs with
  | [] => .letIn (tmpVar tmpBase) e_tup body
  | [x] => .letIn x e_tup body
  | x :: rest =>
    let t := tmpVar tmpBase
    .letIn t e_tup
      (.letIn x (.fst (.var t))
        (letTuple rest (.snd (.var t)) body (tmpBase + 1)))

/-- Insert `x` at 0-based position `i` in `xs`. -/
def insertAtList {α : Type} (i : Nat) (x : α) : List α → List α
  | [] => [x]
  | y :: ys =>
    match i with
    | 0 => x :: y :: ys
    | i' + 1 => y :: insertAtList i' x ys

/-- Remove the element at 0-based position `i` in `xs`. -/
def removeAtList {α : Type} (i : Nat) : List α → List α
  | [] => []
  | y :: ys =>
    match i with
    | 0 => ys
    | i' + 1 => y :: removeAtList i' ys

/-! ## HLLC Runtime Environment (`HLLCEnv`) -/

/-- Runtime environment mapping disambiguated variable names to HLLC values. -/
abbrev HLLCEnv := List (Var × HLLC.Val)

namespace HLLCEnv

def empty : HLLCEnv := []

/-- Look up variable `x` in `ρ`. -/
def lookup? : HLLCEnv → Var → Option HLLC.Val
  | [], _ => none
  | (k, v) :: rest, x => if k = x then some v else lookup? rest x

/-- Remove all bindings for `x` from `ρ`. -/
def erase : HLLCEnv → Var → HLLCEnv
  | [], _ => []
  | (k, v) :: rest, x => if k = x then erase rest x else (k, v) :: erase rest x

/-- Set `x` to `v` in `ρ`, removing any shadowed bindings for `x`. -/
def set (ρ : HLLCEnv) (x : Var) (v : HLLC.Val) : HLLCEnv :=
  (x, v) :: ρ.erase x

/-- Well-formedness predicate: `ρ` contains no `tmpVar` bindings. -/
def NoTmpVars (ρ : HLLCEnv) : Prop :=
  ∀ idx, ρ.lookup? (tmpVar idx) = none

@[simp]
theorem lookup?_empty (x : Var) : empty.lookup? x = none := rfl

@[simp]
theorem lookup?_erase (ρ : HLLCEnv) (x y : Var) :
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
theorem lookup?_set (ρ : HLLCEnv) (x y : Var) (v : HLLC.Val) :
    (ρ.set x v).lookup? y = if y = x then some v else ρ.lookup? y := by
  simp only [set, lookup?]
  by_cases h : y = x
  · subst h; simp
  · have hxy : x ≠ y := Ne.symm h
    simp [hxy, h, lookup?_erase]

theorem noTmpVars_empty : empty.NoTmpVars := by
  intro idx; rfl

theorem noTmpVars_erase {ρ : HLLCEnv} (h : ρ.NoTmpVars) (x : Var) :
    (ρ.erase x).NoTmpVars := by
  intro idx
  rw [lookup?_erase]
  split
  · rfl
  · exact h idx

theorem noTmpVars_set {ρ : HLLCEnv} (h : ρ.NoTmpVars) {x : Var} (hx : ∀ idx, x ≠ tmpVar idx)
    (v : HLLC.Val) : (ρ.set x v).NoTmpVars := by
  intro idx
  rw [lookup?_set]
  have hne : tmpVar idx ≠ x := Ne.symm (hx idx)
  simp [hne, h idx]

/-- Set `x` to `hv` when `hv? = some hv`, leaving `ρ` unchanged when `hv? = none`. -/
def setOpt (ρ : HLLCEnv) (x : Var) : Option HLLC.Val → HLLCEnv
  | some hv => ρ.set x hv
  | none => ρ

@[simp]
theorem lookup?_setOpt_some (ρ : HLLCEnv) (x y : Var) (hv : HLLC.Val) :
    (ρ.setOpt x (some hv)).lookup? y = (ρ.set x hv).lookup? y := rfl

@[simp]
theorem lookup?_setOpt_none (ρ : HLLCEnv) (x y : Var) :
    (ρ.setOpt x none).lookup? y = ρ.lookup? y := rfl

theorem lookup?_setOpt_of_ne (ρ : HLLCEnv) {x y : Var} (hne : y ≠ x) (hv? : Option HLLC.Val) :
    (ρ.setOpt x hv?).lookup? y = ρ.lookup? y := by
  cases hv? with
  | none => rfl
  | some hv => simp [setOpt, hne]

theorem noTmpVars_setOpt {ρ : HLLCEnv} (h : ρ.NoTmpVars) {x : Var} (hx : ∀ idx, x ≠ tmpVar idx)
    (hv? : Option HLLC.Val) : (ρ.setOpt x hv?).NoTmpVars := by
  cases hv? with
  | none => exact h
  | some hv => exact noTmpVars_set h hx hv

end HLLCEnv

/-! ## Enumeration of Symbolic Values in Values and States (`allSyms`) -/

theorem Val.containsSym_iff_mem_allSyms {v : Val} {σ : SymId} :
    v.containsSym σ = Bool.true ↔ σ ∈ v.allSyms := by
  induction v with
  | sym σ' _ =>
    simp only [Val.containsSym, Val.allSyms, List.mem_singleton, beq_iff_eq]
  | pair v₀ v₁ ih₀ ih₁ =>
    simp [Val.containsSym, Val.allSyms, ih₀, ih₁]
  | left v _ ih | right v _ ih | borrowMut _ v ih | loanShr _ v ih =>
    simpa [Val.containsSym, Val.allSyms] using ih
  | lit _ | bot _ | loanMut _ _ | borrowShr _ _ | borrowRes _ _ | ignored _ =>
    simp [Val.containsSym, Val.allSyms]

/-- All symbolic value IDs occurring inside a `RegionAbs`. -/
def RegionAbs.allSyms (A : RegionAbs) : List SymId :=
  A.vals.flatMap Val.allSyms

theorem RegionAbs.containsSym_iff_mem_allSyms {A : RegionAbs} {σ : SymId} :
    A.containsSym σ = Bool.true ↔ σ ∈ A.allSyms := by
  simp [RegionAbs.containsSym, RegionAbs.allSyms, Val.containsSym_iff_mem_allSyms]

/-- All symbolic value IDs occurring anywhere in `Ω` (in `Ω.env` or `Ω.abs`). -/
def State.allSyms (Ω : State) : List SymId :=
  (Iris.Std.FiniteMap.toList (M := StateF) Ω.env).flatMap (fun p => p.2.allSyms) ++
  Ω.abs.flatMap RegionAbs.allSyms

theorem State.containsSym_iff_mem_allSyms {Ω : State} {σ : SymId} :
    Ω.containsSym σ ↔ σ ∈ Ω.allSyms := by
  simp only [State.containsSym, State.allSyms, List.mem_append, List.mem_flatMap,
    Val.containsSym_iff_mem_allSyms, RegionAbs.containsSym_iff_mem_allSyms]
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

/-! ## Enumeration of Shared Loans (`allLoansShr`) and Cycle-Guard Measure -/

theorem Val.mem_allLoansShr_of_findSharedLoan? {v w : Val} {ℓ : Loan}
    (h : v.findSharedLoan? ℓ = some w) : ℓ ∈ v.allLoansShr := by
  induction v generalizing w with
  | loanShr ℓ' v₀ ih =>
    simp only [Val.findSharedLoan?] at h
    by_cases hℓ : ℓ' == ℓ
    · have heq : ℓ' = ℓ := eq_of_beq hℓ
      subst heq; simp [Val.allLoansShr]
    · simp only [hℓ] at h
      simp [Val.allLoansShr, ih h]
  | pair v₀ v₁ ih₀ ih₁ =>
    simp only [Val.findSharedLoan?] at h
    cases h₀ : v₀.findSharedLoan? ℓ with
    | some w₀ => simp [Val.allLoansShr, ih₀ h₀]
    | none =>
      rw [h₀] at h
      change v₁.findSharedLoan? ℓ = some w at h
      simp [Val.allLoansShr, ih₁ h]
  | left v _ ih | right v _ ih | borrowMut _ v ih =>
    simpa [Val.findSharedLoan?, Val.allLoansShr] using ih h
  | lit _ | bot _ | loanMut _ _ | borrowShr _ _ | borrowRes _ _ | sym _ _ | ignored _ =>
    simp [Val.findSharedLoan?] at h

/-- All shared loan IDs occurring inside a `RegionAbs`. -/
def RegionAbs.allLoansShr (A : RegionAbs) : List Loan :=
  A.vals.flatMap Val.allLoansShr

/-- All shared loan IDs occurring anywhere in `Ω` (in `Ω.env` or `Ω.abs`). -/
def State.allLoansShr (Ω : State) : List Loan :=
  (Iris.Std.FiniteMap.toList (M := StateF) Ω.env).flatMap (fun p => p.2.allLoansShr) ++
  Ω.abs.flatMap RegionAbs.allLoansShr

private theorem exists_mem_of_findSome? {α β : Type} {f : α → Option β} {xs : List α} {b : β}
    (h : xs.findSome? f = some b) : ∃ a ∈ xs, f a = some b := by
  induction xs with
  | nil => cases h
  | cons x xs ih =>
    simp only [List.findSome?] at h
    cases hx : f x with
    | some b' => rw [hx] at h; cases h; exact ⟨x, .head _, hx⟩
    | none => rw [hx] at h; obtain ⟨a, ha, hfa⟩ := ih h; exact ⟨a, .tail _ ha, hfa⟩

theorem State.mem_allLoansShr_of_findSharedLoanVal? {Ω : State} {ℓ : Loan} {w : Val}
    (h : Ω.findSharedLoanVal? ℓ = some w) : ℓ ∈ Ω.allLoansShr := by
  unfold State.findSharedLoanVal? at h
  simp only [State.allLoansShr, List.mem_append, List.mem_flatMap, RegionAbs.allLoansShr]
  cases henv : (Iris.Std.FiniteMap.toList (M := StateF) Ω.env).findSome? (fun (_, v) => v.findSharedLoan? ℓ) with
  | some w₀ =>
    obtain ⟨⟨id, v⟩, hmem, hv⟩ := exists_mem_of_findSome? henv
    exact .inl ⟨(id, v), hmem, Val.mem_allLoansShr_of_findSharedLoan? hv⟩
  | none =>
    rw [henv] at h
    change Ω.abs.findSome? (fun A => A.vals.findSome? (fun v => v.findSharedLoan? ℓ)) = some w at h
    obtain ⟨A, hA, hvals⟩ := exists_mem_of_findSome? h
    obtain ⟨v, hv_mem, hv⟩ := exists_mem_of_findSome? hvals
    exact .inr ⟨A, hA, v, hv_mem, Val.mem_allLoansShr_of_findSharedLoan? hv⟩

/-! ## Value Interpretation (`EvalVal`, `EvalValWithPrev`) and Symbolic Value Binding (`bindValSymsEnv`) -/

/-- Interpret an LLBC# literal as an HLLC literal. -/
def evalLit : Lit → LeanDev.LLBC.Lit
  | .bool b => .bool b
  | .int n => .int n
  | .unit => .unit

/-- Combine two optional HLLC values into an optional pair value. -/
def pairHLLCOpt : Option HLLC.Val → Option HLLC.Val → Option HLLC.Val
  | some w₀, some w₁ => some (.pair w₀ w₁)
  | _, _ => none

@[simp]
theorem pairHLLCOpt_some_some (w₀ w₁ : HLLC.Val) :
    pairHLLCOpt (some w₀) (some w₁) = some (.pair w₀ w₁) := rfl

/-- Relational value evaluation in `(Ω, ρ)`, chasing both `.borrowShr` and `.borrowRes` and
resolving symbolic values in `ρ`. -/
inductive EvalVal (Ω : State) (ρ : HLLCEnv) : Val → Option HLLC.Val → Prop where
  | lit (l : Lit) :
      EvalVal Ω ρ (.lit l) (some (.lit (evalLit l)))
  | sym (σ : SymId) (τ : Ty) :
      EvalVal Ω ρ (.sym σ τ) (ρ.lookup? (symVar σ))
  | pair {v₀ v₁ : Val} {hv₀? hv₁? : Option HLLC.Val}
      (h₀ : EvalVal Ω ρ v₀ hv₀?)
      (h₁ : EvalVal Ω ρ v₁ hv₁?) :
      EvalVal Ω ρ (.pair v₀ v₁) (pairHLLCOpt hv₀? hv₁?)
  | left {v : Val} (τ : Ty) {hv? : Option HLLC.Val}
      (hv : EvalVal Ω ρ v hv?) :
      EvalVal Ω ρ (.left v τ) (hv?.map .inl)
  | right {v : Val} (τ : Ty) {hv? : Option HLLC.Val}
      (hv : EvalVal Ω ρ v hv?) :
      EvalVal Ω ρ (.right v τ) (hv?.map .inr)
  | borrowMut (ℓ : Loan) {v : Val} {hv? : Option HLLC.Val}
      (hv : EvalVal Ω ρ v hv?) :
      EvalVal Ω ρ (.borrowMut ℓ v) hv?
  | loanShr (ℓ : Loan) {v : Val} {hv? : Option HLLC.Val}
      (hv : EvalVal Ω ρ v hv?) :
      EvalVal Ω ρ (.loanShr ℓ v) hv?
  | borrowShr {ℓ : Loan} (τ : Ty) {w : Val} {hv? : Option HLLC.Val}
      (hfind : Ω.findSharedLoanVal? ℓ = some w)
      (heval : EvalVal Ω ρ w hv?) :
      EvalVal Ω ρ (.borrowShr ℓ τ) hv?
  | borrowRes {ℓ : Loan} (τ : Ty) {w : Val} {hv? : Option HLLC.Val}
      (hfind : Ω.findSharedLoanVal? ℓ = some w)
      (heval : EvalVal Ω ρ w hv?) :
      EvalVal Ω ρ (.borrowRes ℓ τ) hv?
  | bot (τ : Ty) :
      EvalVal Ω ρ (.bot τ) none
  | loanMut (ℓ : Loan) (τ : Ty) :
      EvalVal Ω ρ (.loanMut ℓ τ) none
  | ignored (τ : Ty) :
      EvalVal Ω ρ (.ignored τ) none

theorem EvalVal.det {Ω : State} {ρ : HLLCEnv} {v : Val} {hv₀? hv₁? : Option HLLC.Val}
    (h₀ : EvalVal Ω ρ v hv₀?) (h₁ : EvalVal Ω ρ v hv₁?) : hv₀? = hv₁? := by
  induction h₀ generalizing hv₁? with
  | lit _ | sym _ _ | bot _ | loanMut _ _ | ignored _ =>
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

theorem EvalVal.exists_some_of_isPlainVal (Ω : State) {ρ : HLLCEnv} {v : Val}
    (hplain : v.isPlainVal = Bool.true)
    (hsym : ∀ σ ∈ v.allSyms, ∃ hv, ρ.lookup? (symVar σ) = some hv) :
    ∃ hv, EvalVal Ω ρ v (some hv) := by
  induction v with
  | lit l => exact ⟨.lit (evalLit l), .lit l⟩
  | sym σ τ =>
    obtain ⟨hv, hlook⟩ := hsym σ (by simp [Val.allSyms])
    exact ⟨hv, hlook ▸ .sym σ τ⟩
  | pair v₀ v₁ ih₀ ih₁ =>
    simp only [Val.isPlainVal, Bool.and_eq_true] at hplain
    obtain ⟨w₀, h₀⟩ := ih₀ hplain.1 (fun σ h => hsym σ (by simp [Val.allSyms, h]))
    obtain ⟨w₁, h₁⟩ := ih₁ hplain.2 (fun σ h => hsym σ (by simp [Val.allSyms, h]))
    exact ⟨.pair w₀ w₁, .pair h₀ h₁⟩
  | left v τ ih =>
    obtain ⟨w, hv⟩ := ih hplain (fun σ h => hsym σ (by simpa [Val.allSyms] using h))
    exact ⟨.inl w, .left τ hv⟩
  | right v τ ih =>
    obtain ⟨w, hv⟩ := ih hplain (fun σ h => hsym σ (by simpa [Val.allSyms] using h))
    exact ⟨.inr w, .right τ hv⟩
  | bot _ | loanMut _ _ | borrowMut _ _ | borrowShr _ _ | borrowRes _ _ | loanShr _ _ | ignored _ =>
    simp [Val.isPlainVal] at hplain

/-- Extract the first component of an optional HLLC pair value. -/
def fstHLLCOpt : Option HLLC.Val → Option HLLC.Val
  | some (.pair p₀ _) => some p₀
  | _ => none

/-- Extract the second component of an optional HLLC pair value. -/
def sndHLLCOpt : Option HLLC.Val → Option HLLC.Val
  | some (.pair _ p₁) => some p₁
  | _ => none

/-- Extract the `inl` payload of an optional HLLC sum value. -/
def inlPrevHLLCOpt : Option HLLC.Val → Option HLLC.Val
  | some (.inl p) => some p
  | _ => none

/-- Extract the `inr` payload of an optional HLLC sum value. -/
def inrPrevHLLCOpt : Option HLLC.Val → Option HLLC.Val
  | some (.inr p) => some p
  | _ => none

/-- Partial-root value evaluation preserving `prev?` at `.bot` / `.loanMut` leaves. -/
inductive EvalValWithPrev (Ω : State) (ρ : HLLCEnv) :
    Val → Option HLLC.Val → Option HLLC.Val → Prop where
  | lit (l : Lit) (prev? : Option HLLC.Val) :
      EvalValWithPrev Ω ρ (.lit l) prev? (some (.lit (evalLit l)))
  | sym (σ : SymId) (τ : Ty) (prev? : Option HLLC.Val) :
      EvalValWithPrev Ω ρ (.sym σ τ) prev? (ρ.lookup? (symVar σ))
  | pair {v₀ v₁ : Val} {prev? hv₀? hv₁? : Option HLLC.Val}
      (h₀ : EvalValWithPrev Ω ρ v₀ (fstHLLCOpt prev?) hv₀?)
      (h₁ : EvalValWithPrev Ω ρ v₁ (sndHLLCOpt prev?) hv₁?) :
      EvalValWithPrev Ω ρ (.pair v₀ v₁) prev? (pairHLLCOpt hv₀? hv₁?)
  | left {v : Val} (τ : Ty) {prev? hv? : Option HLLC.Val}
      (hv : EvalValWithPrev Ω ρ v (inlPrevHLLCOpt prev?) hv?) :
      EvalValWithPrev Ω ρ (.left v τ) prev? (hv?.map .inl)
  | right {v : Val} (τ : Ty) {prev? hv? : Option HLLC.Val}
      (hv : EvalValWithPrev Ω ρ v (inrPrevHLLCOpt prev?) hv?) :
      EvalValWithPrev Ω ρ (.right v τ) prev? (hv?.map .inr)
  | borrowMut (ℓ : Loan) {v : Val} {prev? hv? : Option HLLC.Val}
      (hv : EvalValWithPrev Ω ρ v prev? hv?) :
      EvalValWithPrev Ω ρ (.borrowMut ℓ v) prev? hv?
  | loanShr (ℓ : Loan) {v : Val} {prev? hv? : Option HLLC.Val}
      (hv : EvalValWithPrev Ω ρ v prev? hv?) :
      EvalValWithPrev Ω ρ (.loanShr ℓ v) prev? hv?
  | borrowShr {ℓ : Loan} (τ : Ty) (prev? : Option HLLC.Val) {w : Val} {hv? : Option HLLC.Val}
      (hfind : Ω.findSharedLoanVal? ℓ = some w)
      (heval : EvalVal Ω ρ w hv?) :
      EvalValWithPrev Ω ρ (.borrowShr ℓ τ) prev? hv?
  | borrowRes {ℓ : Loan} (τ : Ty) (prev? : Option HLLC.Val) {w : Val} {hv? : Option HLLC.Val}
      (hfind : Ω.findSharedLoanVal? ℓ = some w)
      (heval : EvalVal Ω ρ w hv?) :
      EvalValWithPrev Ω ρ (.borrowRes ℓ τ) prev? hv?
  | bot (τ : Ty) (prev? : Option HLLC.Val) :
      EvalValWithPrev Ω ρ (.bot τ) prev? prev?
  | loanMut (ℓ : Loan) (τ : Ty) (prev? : Option HLLC.Val) :
      EvalValWithPrev Ω ρ (.loanMut ℓ τ) prev? prev?
  | ignored (τ : Ty) (prev? : Option HLLC.Val) :
      EvalValWithPrev Ω ρ (.ignored τ) prev? none

theorem EvalValWithPrev.det {Ω : State} {ρ : HLLCEnv} {v : Val}
    {prev? hv₀? hv₁? : Option HLLC.Val}
    (h₀ : EvalValWithPrev Ω ρ v prev? hv₀?) (h₁ : EvalValWithPrev Ω ρ v prev? hv₁?) :
    hv₀? = hv₁? := by
  induction h₀ generalizing hv₁? with
  | lit _ _ | sym _ _ _ | bot _ _ | loanMut _ _ _ | ignored _ _ =>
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
  | borrowShr _ _ hfind hw =>
    cases h₁ with
    | borrowShr _ _ hfind' gw => rw [hfind] at hfind'; cases hfind'; exact hw.det gw
  | borrowRes _ _ hfind hw =>
    cases h₁ with
    | borrowRes _ _ hfind' gw => rw [hfind] at hfind'; cases hfind'; exact hw.det gw

/-- Recursively bind any `.sym σ _` inside a value `v` to the corresponding component of `hv` in `ρ`
(falling back to `defaultHLLCVal` on mismatched sum/pair wrappers so all `v.allSyms` are bound). -/
def bindValSymsEnv : Val → HLLC.Val → HLLCEnv → HLLCEnv
  | .sym σ _, hv, ρ => ρ.set (symVar σ) hv
  | .pair v₀ v₁, .pair hv₀ hv₁, ρ =>
    bindValSymsEnv v₁ hv₁ (bindValSymsEnv v₀ hv₀ ρ)
  | .pair v₀ v₁, _, ρ =>
    bindValSymsEnv v₁ (defaultHLLCVal v₁.ty) (bindValSymsEnv v₀ (defaultHLLCVal v₀.ty) ρ)
  | .left v _, .inl hv, ρ => bindValSymsEnv v hv ρ
  | .left v _, _, ρ => bindValSymsEnv v (defaultHLLCVal v.ty) ρ
  | .right v _, .inr hv, ρ => bindValSymsEnv v hv ρ
  | .right v _, _, ρ => bindValSymsEnv v (defaultHLLCVal v.ty) ρ
  | .borrowMut _ v, hv, ρ => bindValSymsEnv v hv ρ
  | .loanShr _ v, hv, ρ => bindValSymsEnv v hv ρ
  | _, _, ρ => ρ

/-- Bind any `.sym σ _` inside `v` using `hv?` (falling back to `defaultHLLCVal v.ty` when `hv? = none`). -/
def bindValSymsOptEnv (v : Val) (hv? : Option HLLC.Val) (ρ : HLLCEnv) : HLLCEnv :=
  bindValSymsEnv v (hv?.getD (defaultHLLCVal v.ty)) ρ

theorem HLLCEnv.noTmpVars_bindValSymsEnv (v : Val) (hv : HLLC.Val) {ρ : HLLCEnv}
    (h : ρ.NoTmpVars) : (bindValSymsEnv v hv ρ).NoTmpVars := by
  induction v generalizing hv ρ with
  | sym σ _ =>
    exact HLLCEnv.noTmpVars_set h (symVar_ne_tmpVar σ) hv
  | pair v₀ v₁ ih₀ ih₁ =>
    cases hv with
    | pair hv₀ hv₁ => exact ih₁ hv₁ (ih₀ hv₀ h)
    | _ => exact ih₁ _ (ih₀ _ h)
  | left v _ ih =>
    cases hv with
    | inl hv' => exact ih hv' h
    | _ => exact ih _ h
  | right v _ ih =>
    cases hv with
    | inr hv' => exact ih hv' h
    | _ => exact ih _ h
  | borrowMut _ v ih | loanShr _ v ih =>
    exact ih hv h
  | lit _ | bot _ | loanMut _ _ | borrowShr _ _ | borrowRes _ _ | ignored _ =>
    exact h

theorem HLLCEnv.noTmpVars_bindValSymsOptEnv (v : Val) (hv? : Option HLLC.Val) {ρ : HLLCEnv}
    (h : ρ.NoTmpVars) : (bindValSymsOptEnv v hv? ρ).NoTmpVars :=
  HLLCEnv.noTmpVars_bindValSymsEnv v _ h

theorem HLLCEnv.lookup?_bindValSymsEnv_symVar_of_some (v : Val) (hv : HLLC.Val) {ρ : HLLCEnv}
    {σ : SymId} {w : HLLC.Val} (h : ρ.lookup? (symVar σ) = some w) :
    ∃ w', (bindValSymsEnv v hv ρ).lookup? (symVar σ) = some w' := by
  induction v generalizing hv ρ w with
  | sym σ' _ =>
    by_cases heq : σ = σ'
    · subst heq; exact ⟨hv, by simp [bindValSymsEnv]⟩
    · have hne : symVar σ ≠ symVar σ' := fun hc => heq (symVar_inj.mp hc)
      exact ⟨w, by simp [bindValSymsEnv, hne, h]⟩
  | pair v₀ v₁ ih₀ ih₁ =>
    cases hv with
    | pair hv₀ hv₁ => obtain ⟨w₀, h₀⟩ := ih₀ hv₀ h; exact ih₁ hv₁ h₀
    | _ => obtain ⟨w₀, h₀⟩ := ih₀ _ h; exact ih₁ _ h₀
  | left v _ ih =>
    cases hv with
    | inl hv' => exact ih hv' h
    | _ => exact ih _ h
  | right v _ ih =>
    cases hv with
    | inr hv' => exact ih hv' h
    | _ => exact ih _ h
  | borrowMut _ v ih | loanShr _ v ih => exact ih hv h
  | lit _ | bot _ | loanMut _ _ | borrowShr _ _ | borrowRes _ _ | ignored _ => exact ⟨w, h⟩

theorem HLLCEnv.lookup?_bindValSymsEnv_of_mem_allSyms {v : Val} (hv : HLLC.Val) (ρ : HLLCEnv)
    {σ : SymId} (hmem : σ ∈ v.allSyms) :
    ∃ w, (bindValSymsEnv v hv ρ).lookup? (symVar σ) = some w := by
  induction v generalizing hv ρ with
  | sym σ' _ =>
    simp only [Val.allSyms, List.mem_singleton] at hmem
    subst hmem; exact ⟨hv, by simp [bindValSymsEnv]⟩
  | pair v₀ v₁ ih₀ ih₁ =>
    rcases List.mem_append.mp hmem with h₀ | h₁
    · cases hv with
      | pair hv₀ hv₁ =>
        obtain ⟨w₀, hw₀⟩ := ih₀ hv₀ ρ h₀
        exact HLLCEnv.lookup?_bindValSymsEnv_symVar_of_some v₁ hv₁ hw₀
      | _ =>
        obtain ⟨w₀, hw₀⟩ := ih₀ _ ρ h₀
        exact HLLCEnv.lookup?_bindValSymsEnv_symVar_of_some v₁ _ hw₀
    · cases hv with
      | pair hv₀ hv₁ => exact ih₁ hv₁ _ h₁
      | _ => exact ih₁ _ _ h₁
  | left v _ ih =>
    cases hv with
    | inl hv' => exact ih hv' ρ hmem
    | _ => exact ih _ ρ hmem
  | right v _ ih =>
    cases hv with
    | inr hv' => exact ih hv' ρ hmem
    | _ => exact ih _ ρ hmem
  | borrowMut _ v ih | loanShr _ v ih => exact ih hv ρ hmem
  | lit _ | bot _ | loanMut _ _ | borrowShr _ _ | borrowRes _ _ | ignored _ =>
    simp [Val.allSyms] at hmem

theorem HLLCEnv.lookup?_bindValSymsEnv_backVar (v : Val) (hv : HLLC.Val) (ρ : HLLCEnv) (a : AbsId) :
    (bindValSymsEnv v hv ρ).lookup? (backVar a) = ρ.lookup? (backVar a) := by
  induction v generalizing hv ρ with
  | sym σ _ =>
    simp [bindValSymsEnv, (symVar_ne_backVar σ a).symm]
  | pair v₀ v₁ ih₀ ih₁ =>
    cases hv with
    | pair hv₀ hv₁ => simp [bindValSymsEnv, ih₁, ih₀]
    | _ => simp [bindValSymsEnv, ih₁, ih₀]
  | left v _ ih =>
    cases hv with
    | inl hv' => exact ih hv' ρ
    | _ => exact ih _ ρ
  | right v _ ih =>
    cases hv with
    | inr hv' => exact ih hv' ρ
    | _ => exact ih _ ρ
  | borrowMut _ v ih | loanShr _ v ih => exact ih hv ρ
  | lit _ | bot _ | loanMut _ _ | borrowShr _ _ | borrowRes _ _ | ignored _ => rfl

/-- Extract the root `Ident` of a `Hole` if it is rooted at an environment identifier. -/
def Hole.rootIdent? : Hole → Option Ident
  | .id x => some x
  | .abs _ _ => none
  | .step h _ => h.rootIdent?

/-- Refresh `identToHLLC id` in `ρ` after updating `Ω_upd`: when `Ω_upd id = some w` with
`w.isBot = Bool.false`, re-evaluates `w` with previous subtree `ρ.lookup? (identToHLLC id)` and
updates `identToHLLC id` via `setOpt`; when `Ω_upd id = none` or `w.isBot = Bool.true`, leaves `ρ` unchanged. -/
inductive RefreshIdentEnv (Ω_upd : State) (id : Ident) (ρ : HLLCEnv) : HLLCEnv → Prop where
  | active {w : Val} {hv? : Option HLLC.Val}
      (hlook : Ω_upd id = some w)
      (hnotBot : w.isBot = Bool.false)
      (heval : EvalValWithPrev Ω_upd ρ w (ρ.lookup? (identToHLLC id)) hv?) :
      RefreshIdentEnv Ω_upd id ρ (ρ.setOpt (identToHLLC id) hv?)
  | inactive
      (hinact : Ω_upd id = none ∨ ∃ w, Ω_upd id = some w ∧ w.isBot = Bool.true) :
      RefreshIdentEnv Ω_upd id ρ ρ

theorem RefreshIdentEnv.det {Ω_upd : State} {id : Ident} {ρ ρ₀ ρ₁ : HLLCEnv}
    (h₀ : RefreshIdentEnv Ω_upd id ρ ρ₀) (h₁ : RefreshIdentEnv Ω_upd id ρ ρ₁) :
    ρ₀ = ρ₁ := by
  cases h₀ with
  | active hlook₀ hnotBot₀ heval₀ =>
    cases h₁ with
    | active hlook₁ _ heval₁ =>
      rw [hlook₀] at hlook₁; cases hlook₁
      rw [heval₀.det heval₁]
    | inactive hinact₁ =>
      rcases hinact₁ with hnone | ⟨w, hlook₁, hbot⟩
      · rw [hlook₀] at hnone; cases hnone
      · rw [hlook₀] at hlook₁; cases hlook₁; rw [hnotBot₀] at hbot; cases hbot
  | inactive hinact₀ =>
    cases h₁ with
    | active hlook₁ hnotBot₁ _ =>
      rcases hinact₀ with hnone | ⟨w, hlook₀, hbot⟩
      · rw [hlook₁] at hnone; cases hnone
      · rw [hlook₁] at hlook₀; cases hlook₀; rw [hnotBot₁] at hbot; cases hbot
    | inactive _ => rfl

theorem RefreshIdentEnv.noTmpVars {Ω_upd : State} {id : Ident} {ρ ρ' : HLLCEnv}
    (href : RefreshIdentEnv Ω_upd id ρ ρ') (hno : ρ.NoTmpVars) : ρ'.NoTmpVars := by
  cases href with
  | active _ _ _ => exact HLLCEnv.noTmpVars_setOpt hno (identToHLLC_ne_tmpVar id) _
  | inactive _ => exact hno

theorem RefreshIdentEnv.lookup?_symVar {Ω_upd : State} {id : Ident} {ρ ρ' : HLLCEnv}
    (href : RefreshIdentEnv Ω_upd id ρ ρ') (σ : SymId) :
    ρ'.lookup? (symVar σ) = ρ.lookup? (symVar σ) := by
  cases href with
  | active _ _ _ => exact HLLCEnv.lookup?_setOpt_of_ne ρ (identToHLLC_ne_symVar id σ).symm _
  | inactive _ => rfl

theorem RefreshIdentEnv.lookup?_backVar {Ω_upd : State} {id : Ident} {ρ ρ' : HLLCEnv}
    (href : RefreshIdentEnv Ω_upd id ρ ρ') (a : AbsId) :
    ρ'.lookup? (backVar a) = ρ.lookup? (backVar a) := by
  cases href with
  | active _ _ _ => exact HLLCEnv.lookup?_setOpt_of_ne ρ (identToHLLC_ne_backVar id a).symm _
  | inactive _ => rfl

/-- Refresh the environment root identifier of hole `h` (if any) in `ρ` after updating `Ω_upd`. -/
inductive RefreshHoleRootEnv (Ω_upd : State) (h : Hole) (ρ : HLLCEnv) : HLLCEnv → Prop where
  | someRoot {id : Ident} {ρ' : HLLCEnv}
      (hroot : h.rootIdent? = some id)
      (href : RefreshIdentEnv Ω_upd id ρ ρ') :
      RefreshHoleRootEnv Ω_upd h ρ ρ'
  | noneRoot
      (hroot : h.rootIdent? = none) :
      RefreshHoleRootEnv Ω_upd h ρ ρ

theorem RefreshHoleRootEnv.det {Ω_upd : State} {h : Hole} {ρ ρ₀ ρ₁ : HLLCEnv}
    (h₀ : RefreshHoleRootEnv Ω_upd h ρ ρ₀) (h₁ : RefreshHoleRootEnv Ω_upd h ρ ρ₁) :
    ρ₀ = ρ₁ := by
  cases h₀ with
  | someRoot hroot₀ href₀ =>
    cases h₁ with
    | someRoot hroot₁ href₁ => rw [hroot₀] at hroot₁; cases hroot₁; exact href₀.det href₁
    | noneRoot hroot₁ => rw [hroot₀] at hroot₁; cases hroot₁
  | noneRoot hroot₀ =>
    cases h₁ with
    | someRoot hroot₁ _ => rw [hroot₀] at hroot₁; cases hroot₁
    | noneRoot _ => rfl

theorem RefreshHoleRootEnv.noTmpVars {Ω_upd : State} {h : Hole} {ρ ρ' : HLLCEnv}
    (href : RefreshHoleRootEnv Ω_upd h ρ ρ') (hno : ρ.NoTmpVars) : ρ'.NoTmpVars := by
  cases href with
  | someRoot _ hr => exact hr.noTmpVars hno
  | noneRoot _ => exact hno

theorem RefreshHoleRootEnv.lookup?_symVar {Ω_upd : State} {h : Hole} {ρ ρ' : HLLCEnv}
    (href : RefreshHoleRootEnv Ω_upd h ρ ρ') (σ : SymId) :
    ρ'.lookup? (symVar σ) = ρ.lookup? (symVar σ) := by
  cases href with
  | someRoot _ hr => exact hr.lookup?_symVar σ
  | noneRoot _ => rfl

theorem RefreshHoleRootEnv.lookup?_backVar {Ω_upd : State} {h : Hole} {ρ ρ' : HLLCEnv}
    (href : RefreshHoleRootEnv Ω_upd h ρ ρ') (a : AbsId) :
    ρ'.lookup? (backVar a) = ρ.lookup? (backVar a) := by
  cases href with
  | someRoot _ hr => exact hr.lookup?_backVar a
  | noneRoot _ => rfl

/-! ## Bundled LLBC# + HLLC State (`EnvState`) -/

/-- Bundled state combining an LLBC# `State` (`Ω`) and an HLLC runtime environment (`ρ`). -/
structure EnvState where
  Ω : State
  ρ : HLLCEnv := []

namespace EnvState

instance : CoeFun EnvState (fun _ => Ident → Option Val) where
  coe S id := S.Ω id

def empty : EnvState := { Ω := State.empty, ρ := HLLCEnv.empty }

def ofState (Ω : State) (ρ : HLLCEnv := []) : EnvState := { Ω, ρ }

def isConcrete (S : EnvState) : Prop := S.Ω.isConcrete

def set (S : EnvState) (id : Ident) (w : Val) : EnvState :=
  { S with Ω := S.Ω.set id w }

def setRho (S : EnvState) (x : Var) (hv : HLLC.Val) : EnvState :=
  { S with ρ := S.ρ.set x hv }

def eraseRho (S : EnvState) (x : Var) : EnvState :=
  { S with ρ := S.ρ.erase x }

def setWithHLLC (S : EnvState) (id : Ident) (w : Val) (hv : HLLC.Val) : EnvState :=
  { Ω := S.Ω.set id w, ρ := S.ρ.set (identToHLLC id) hv }

def erase (S : EnvState) (id : Ident) : EnvState :=
  { S with Ω := S.Ω.erase id }

def eraseWithHLLC (S : EnvState) (id : Ident) : EnvState :=
  { Ω := S.Ω.erase id, ρ := S.ρ.erase (identToHLLC id) }

def pushAbs (S : EnvState) (A : RegionAbs) : EnvState :=
  { S with Ω := S.Ω.pushAbs A }

def pushAbsWithClosure (S : EnvState) (A : RegionAbs) (f : HLLC.Val) : EnvState :=
  { Ω := S.Ω.pushAbs A, ρ := S.ρ.set (backVar A.absId) f }

def pushAbsList (S : EnvState) (As : List RegionAbs) : EnvState :=
  { S with Ω := S.Ω.pushAbsList As }

def findAbs? (S : EnvState) (absId : AbsId) : Option RegionAbs :=
  S.Ω.findAbs? absId

def removeAbs (S : EnvState) (absId : AbsId) : EnvState :=
  { S with Ω := S.Ω.removeAbs absId }

def removeAbsWithHLLC (S : EnvState) (absId : AbsId) : EnvState :=
  { Ω := S.Ω.removeAbs absId, ρ := S.ρ.erase (backVar absId) }

def updateAbsVals (S : EnvState) (absId : AbsId) (vals' : List Val) : EnvState :=
  { S with Ω := S.Ω.updateAbsVals absId vals' }

def substLoan (S : EnvState) (ℓ_new ℓ_old : Loan) : EnvState :=
  { S with Ω := S.Ω.substLoan ℓ_new ℓ_old }

def substSym (S : EnvState) (σ : SymId) (w : Val) : EnvState :=
  { S with Ω := S.Ω.substSym σ w }

def inDom (S : EnvState) (x : Var) : Prop := S.Ω.inDom x

def FreshLoan (S : EnvState) (ℓ : Loan) : Prop := S.Ω.FreshLoan ℓ

def FreshSym (S : EnvState) (σ : SymId) : Prop := S.Ω.FreshSym σ

def FreshAbsId (S : EnvState) (absId : AbsId) : Prop := S.Ω.FreshAbsId absId

def UniqueAbsAt (S : EnvState) (absId : AbsId) : Prop := S.Ω.UniqueAbsAt absId

def ValidSubstLoan (S : EnvState) (ℓ : Loan) : Prop := S.Ω.ValidSubstLoan ℓ

def freshVarShift (S : EnvState) : Unnamed := S.Ω.freshVarShift

def lookup (S : EnvState) (h : Hole) : Option Val := S.Ω.lookup h

def update (S : EnvState) (h : Hole) (w : Val) : Option EnvState :=
  (S.Ω.update h w).map (fun Ω' => { S with Ω := Ω' })

/-- Transition `_S` to target LLBC# state `Ω'` and HLLC environment `ρ'`. -/
def stepTo (_S : EnvState) (Ω' : State) (ρ' : HLLCEnv := _S.ρ) : EnvState :=
  { Ω := Ω', ρ := ρ' }

@[simp]
theorem Ω_stepTo (S : EnvState) (Ω' : State) (ρ' : HLLCEnv) :
    (S.stepTo Ω' ρ').Ω = Ω' := rfl

@[simp]
theorem ρ_stepTo (S : EnvState) (Ω' : State) (ρ' : HLLCEnv) :
    (S.stepTo Ω' ρ').ρ = ρ' := rfl

/-- Bundled well-formedness invariant connecting `S.Ω` and `S.ρ`. -/
structure RhoWF (S : EnvState) : Prop where
  /-- Every symbolic value `σ` occurring in `S.Ω` is bound in `S.ρ`. -/
  sym_bound : ∀ σ, ¬S.Ω.FreshSym σ → ∃ v, S.ρ.lookup? (symVar σ) = some v
  /-- Every region abstraction `A ∈ S.Ω.abs` has a backward closure bound at `backVar A.absId`. -/
  abs_bound : ∀ A ∈ S.Ω.abs, ∃ x body, S.ρ.lookup? (backVar A.absId) = some (.lam x body)
  /-- `S.ρ` never binds any `tmpVar`. -/
  no_tmp : S.ρ.NoTmpVars

theorem rhoWF_empty : empty.RhoWF where
  sym_bound σ hnot := by
    exfalso
    apply hnot
    rintro (⟨id, v, hid, _⟩ | ⟨A, hA, _⟩)
    · simp [empty] at hid
    · cases hA
  abs_bound A hA := by cases hA
  no_tmp := HLLCEnv.noTmpVars_empty

theorem rhoWF_of_isConcrete {Ω : State} {ρ : HLLCEnv}
    (hconc : Ω.isConcrete) (hno : ρ.NoTmpVars) :
    ({ Ω := Ω, ρ := ρ } : EnvState).RhoWF where
  sym_bound σ hnot := by
    exfalso
    apply hnot
    rintro (⟨id, v, hid, hsym⟩ | ⟨A, hA, _⟩)
    · rw [Val.containsSym_eq_false_of_isConcrete (hconc.2 id v hid) σ] at hsym
      cases hsym
    · rw [hconc.1] at hA
      cases hA
  abs_bound A hA := by
    rw [hconc.1] at hA
    cases hA
  no_tmp := hno

@[simp]
theorem coe_stepTo (S : EnvState) (Ω' : State) (ρ_mid : HLLCEnv) (id : Ident) :
    (S.stepTo Ω' ρ_mid) id = Ω' id := rfl

@[simp]
theorem findAbs?_stepTo (S : EnvState) (Ω' : State) (ρ_mid : HLLCEnv) (absId : AbsId) :
    (S.stepTo Ω' ρ_mid).findAbs? absId = Ω'.findAbs? absId := rfl

@[simp]
theorem isConcrete_stepTo (S : EnvState) (Ω' : State) (ρ_mid : HLLCEnv) :
    (S.stepTo Ω' ρ_mid).isConcrete ↔ Ω'.isConcrete := Iff.rfl

@[simp]
theorem coe_mk (Ω : State) (ρ : HLLCEnv) (id : Ident) :
    ({ Ω := Ω, ρ := ρ : EnvState } : Ident → Option Val) id = Ω id := rfl

@[simp]
theorem coe_empty (id : Ident) : (empty : EnvState) id = none :=
  State.empty_apply id

@[simp]
theorem coe_set (S : EnvState) (id id' : Ident) (w : Val) :
    (S.set id w) id' = (S.Ω.set id w) id' := rfl

@[simp]
theorem coe_erase (S : EnvState) (id id' : Ident) :
    (S.erase id) id' = (S.Ω.erase id) id' := rfl

@[simp]
theorem Ω_empty : empty.Ω = State.empty := rfl

@[simp]
theorem Ω_set (S : EnvState) (id : Ident) (w : Val) : (S.set id w).Ω = S.Ω.set id w := rfl

@[simp]
theorem Ω_erase (S : EnvState) (id : Ident) : (S.erase id).Ω = S.Ω.erase id := rfl

@[simp]
theorem Ω_pushAbs (S : EnvState) (A : RegionAbs) : (S.pushAbs A).Ω = S.Ω.pushAbs A := rfl

@[simp]
theorem Ω_pushAbsList (S : EnvState) (As : List RegionAbs) :
    (S.pushAbsList As).Ω = S.Ω.pushAbsList As := rfl

@[simp]
theorem Ω_removeAbs (S : EnvState) (absId : AbsId) :
    (S.removeAbs absId).Ω = S.Ω.removeAbs absId := rfl

@[simp]
theorem Ω_updateAbsVals (S : EnvState) (absId : AbsId) (vals' : List Val) :
    (S.updateAbsVals absId vals').Ω = S.Ω.updateAbsVals absId vals' := rfl

@[simp]
theorem Ω_substLoan (S : EnvState) (ℓ_new ℓ_old : Loan) :
    (S.substLoan ℓ_new ℓ_old).Ω = S.Ω.substLoan ℓ_new ℓ_old := rfl

@[simp]
theorem Ω_substSym (S : EnvState) (σ : SymId) (w : Val) :
    (S.substSym σ w).Ω = S.Ω.substSym σ w := rfl

@[simp]
theorem ρ_set (S : EnvState) (id : Ident) (w : Val) : (S.set id w).ρ = S.ρ := rfl

@[simp]
theorem ρ_erase (S : EnvState) (id : Ident) : (S.erase id).ρ = S.ρ := rfl

@[simp]
theorem ρ_pushAbs (S : EnvState) (A : RegionAbs) : (S.pushAbs A).ρ = S.ρ := rfl

@[simp]
theorem ρ_pushAbsList (S : EnvState) (As : List RegionAbs) :
    (S.pushAbsList As).ρ = S.ρ := rfl

@[simp]
theorem ρ_removeAbs (S : EnvState) (absId : AbsId) :
    (S.removeAbs absId).ρ = S.ρ := rfl

@[simp]
theorem ρ_updateAbsVals (S : EnvState) (absId : AbsId) (vals' : List Val) :
    (S.updateAbsVals absId vals').ρ = S.ρ := rfl

@[simp]
theorem ρ_substLoan (S : EnvState) (ℓ_new ℓ_old : Loan) :
    (S.substLoan ℓ_new ℓ_old).ρ = S.ρ := rfl

@[simp]
theorem ρ_substSym (S : EnvState) (σ : SymId) (w : Val) :
    (S.substSym σ w).ρ = S.ρ := rfl

@[simp]
theorem lookup_eq (S : EnvState) (h : Hole) : S.lookup h = S.Ω.lookup h := rfl

theorem update_Ω_eq {S S' : EnvState} {h : Hole} {w : Val}
    (h_up : S.update h w = some S') :
    S.Ω.update h w = some S'.Ω := by
  unfold update at h_up
  cases h_opt : S.Ω.update h w with
  | none => simp [h_opt] at h_up
  | some Ω' =>
    simp [h_opt] at h_up
    cases h_up
    rfl

theorem update_ρ_eq {S S' : EnvState} {h : Hole} {w : Val}
    (h_up : S.update h w = some S') :
    S'.ρ = S.ρ := by
  unfold update at h_up
  cases h_opt : S.Ω.update h w with
  | none => simp [h_opt] at h_up
  | some Ω' =>
    simp [h_opt] at h_up
    cases h_up
    rfl

theorem exists_update_of_Ω_update {S : EnvState} {h : Hole} {w : Val} {Ω' : State}
    (h_up : S.Ω.update h w = some Ω') :
    ∃ ρ', S.update h w = some { Ω := Ω', ρ := ρ' } := by
  unfold update
  simp [h_up]

/-! ### `RhoWF` Preservation Helpers across `State` Operations -/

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

theorem containsSym_erase {Ω : State} {id : Ident} {σ : SymId}
    (h : (Ω.erase id).containsSym σ) : Ω.containsSym σ := by
  rcases h with ⟨id', v, hid, hsym⟩ | ⟨A, hA, hsym⟩
  · rw [State.erase_apply] at hid
    by_cases heq : id' == id
    · simp [heq] at hid
    · simp only [heq] at hid
      exact .inl ⟨id', v, hid, hsym⟩
  · exact .inr ⟨A, hA, hsym⟩

theorem containsSym_pushAbs {Ω : State} {A : RegionAbs} {σ : SymId}
    (h : (Ω.pushAbs A).containsSym σ) :
    A.containsSym σ = Bool.true ∨ Ω.containsSym σ := by
  rcases h with ⟨id', v, hid, hsym⟩ | ⟨B, hB, hsym⟩
  · exact .inr (.inl ⟨id', v, hid, hsym⟩)
  · simp only [State.pushAbs, List.mem_append, List.mem_singleton] at hB
    rcases hB with hB | rfl
    · exact .inr (.inr ⟨B, hB, hsym⟩)
    · exact .inl hsym

theorem containsSym_pushAbsList {Ω : State} {As : List RegionAbs} {σ : SymId}
    (h : (Ω.pushAbsList As).containsSym σ) :
    (∃ A ∈ As, A.containsSym σ = Bool.true) ∨ Ω.containsSym σ := by
  rcases h with ⟨id', v, hid, hsym⟩ | ⟨B, hB, hsym⟩
  · exact .inr (.inl ⟨id', v, hid, hsym⟩)
  · simp only [State.pushAbsList, List.mem_append] at hB
    rcases hB with hB | hB
    · exact .inr (.inr ⟨B, hB, hsym⟩)
    · exact .inl ⟨B, hB, hsym⟩

theorem containsSym_removeAbs {Ω : State} {absId : AbsId} {σ : SymId}
    (h : (Ω.removeAbs absId).containsSym σ) : Ω.containsSym σ := by
  rcases h with ⟨id', v, hid, hsym⟩ | ⟨B, hB, hsym⟩
  · exact .inl ⟨id', v, hid, hsym⟩
  · simp only [State.removeAbs, List.mem_filter] at hB
    exact .inr ⟨B, hB.1, hsym⟩

theorem containsSym_updateAbsVals {Ω : State} {absId : AbsId} {vals' : List Val} {σ : SymId}
    (h : (Ω.updateAbsVals absId vals').containsSym σ) :
    (∃ v ∈ vals', v.containsSym σ = Bool.true) ∨ Ω.containsSym σ := by
  rcases h with ⟨id', v, hid, hsym⟩ | ⟨B, hB, hsym⟩
  · exact .inr (.inl ⟨id', v, hid, hsym⟩)
  · simp only [State.updateAbsVals, List.mem_map] at hB
    rcases hB with ⟨A, hA, rfl⟩
    by_cases heq : A.absId == absId
    · simp only [heq, ↓reduceIte, RegionAbs.containsSym, List.any_eq_true] at hsym
      exact .inl hsym
    · simp only [heq] at hsym
      exact .inr (.inr ⟨A, hA, hsym⟩)

private theorem val_containsSym_substLoan (ℓ_new ℓ_old : Loan) (v : Val) (σ : SymId) :
    (v.substLoan ℓ_new ℓ_old).containsSym σ = v.containsSym σ := by
  induction v <;> simp [Val.substLoan, Val.containsSym, *]

theorem containsSym_substLoan {Ω : State} {ℓ_new ℓ_old : Loan} {σ : SymId}
    (h : (Ω.substLoan ℓ_new ℓ_old).containsSym σ) : Ω.containsSym σ := by
  rcases h with ⟨id', v, hid, hsym⟩ | ⟨B, hB, hsym⟩
  · rw [State.substLoan_apply] at hid
    rcases Option.map_eq_some_iff.mp hid with ⟨v₀, hv₀, rfl⟩
    rw [val_containsSym_substLoan] at hsym
    exact .inl ⟨id', v₀, hv₀, hsym⟩
  · simp only [State.substLoan, List.mem_map] at hB
    rcases hB with ⟨A, hA, rfl⟩
    simp only [RegionAbs.substLoan, RegionAbs.containsSym, List.any_map] at hsym
    refine .inr ⟨A, hA, ?_⟩
    simp only [RegionAbs.containsSym, List.any_eq_true] at hsym ⊢
    rcases hsym with ⟨v₀, hv₀, hsym₀⟩
    exact ⟨v₀, hv₀, by simpa [val_containsSym_substLoan] using hsym₀⟩

private theorem val_containsSym_substSym {σ₀ σ : SymId} {w v : Val}
    (h : (Val.substSym σ₀ w v).containsSym σ = Bool.true) :
    w.containsSym σ = Bool.true ∨ v.containsSym σ = Bool.true := by
  induction v with
  | sym σ' τ =>
    simp only [Val.substSym] at h
    by_cases hc : (σ' == σ₀) && (w.sizeof == τ.sizeof)
    · simp only [hc, ↓reduceIte] at h; exact .inl h
    · simp only [hc] at h; exact .inr h
  | pair v₀ v₁ ih₀ ih₁ =>
    simp only [Val.substSym, Val.containsSym, Bool.or_eq_true] at h ⊢
    rcases h with h₀ | h₁
    · rcases ih₀ h₀ with hw | hv₀; exact .inl hw; exact .inr (.inl hv₀)
    · rcases ih₁ h₁ with hw | hv₁; exact .inl hw; exact .inr (.inr hv₁)
  | left v _ ih | right v _ ih | borrowMut _ v ih | loanShr _ v ih =>
    exact ih h
  | lit _ | bot _ | loanMut _ _ | borrowShr _ _ | borrowRes _ _ | ignored _ =>
    simp [Val.substSym, Val.containsSym] at h

theorem containsSym_substSym {Ω : State} {σ₀ σ : SymId} {w : Val}
    (h : (Ω.substSym σ₀ w).containsSym σ) :
    w.containsSym σ = Bool.true ∨ Ω.containsSym σ := by
  rcases h with ⟨id', v, hid, hsym⟩ | ⟨B, hB, hsym⟩
  · rw [State.substSym_apply] at hid
    rcases Option.map_eq_some_iff.mp hid with ⟨v₀, hv₀, rfl⟩
    rcases val_containsSym_substSym hsym with hw | hv₀_sym
    · exact .inl hw
    · exact .inr (.inl ⟨id', v₀, hv₀, hv₀_sym⟩)
  · simp only [State.substSym, List.mem_map] at hB
    rcases hB with ⟨A, hA, rfl⟩
    simp only [RegionAbs.substSym, RegionAbs.containsSym, List.any_map, List.any_eq_true] at hsym
    rcases hsym with ⟨v₀, hv₀, hsym₀⟩
    rcases val_containsSym_substSym hsym₀ with hw | hv₀_sym
    · exact .inl hw
    · exact .inr (.inr ⟨A, hA, List.any_eq_true.mpr ⟨v₀, hv₀, hv₀_sym⟩⟩)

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
  | lit _ | bot _ | loanMut _ _ | borrowShr _ _ | borrowRes _ _ | sym _ _ | ignored _ =>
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
    exact .inr ⟨A, hA, List.any_eq_true.mpr ⟨v, hv_mem, val_containsSym_of_findSharedLoan? hv hsym⟩⟩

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
      exact .inr ⟨A, hA_mem, List.any_eq_true.mpr ⟨v, hv_mem, hsym⟩⟩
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
          · exact .inr (.inr ⟨A, List.mem_of_find?_eq_some hA, List.any_eq_true.mpr ⟨v, hvA, hv_sym⟩⟩)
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

end EnvState

end LeanDev.LLBCSharp
