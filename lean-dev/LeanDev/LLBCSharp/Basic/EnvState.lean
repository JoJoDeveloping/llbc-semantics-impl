import LeanDev.LLBCSharp.Basic.Syntax
import LeanDev.LLBCSharp.Basic.Holes
import LeanDev.HLLC.Syntax
import LeanDev.HLLC.Typing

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

/-- HLLC variable name for an assignment's locally-scoped temporary variable at index `idx`. -/
def tmpAssnVar (idx : Nat) : Var := "_tmp_assn_" ++ String.ofList (List.replicate idx '_')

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

theorem progVar_ne_tmpAssnVar (x : Var) (idx : Nat) : progVar x ≠ tmpAssnVar idx := by
  intro h
  have h0 := congrArg (fun s => s.toList.head?) h
  simp [progVar, tmpAssnVar] at h0

theorem anonVar_ne_tmpAssnVar (u : Unnamed) (idx : Nat) : anonVar u ≠ tmpAssnVar idx := by
  intro h
  have h0 := congrArg (fun s => s.toList.drop 1 |>.head?) h
  simp [anonVar, tmpAssnVar] at h0

theorem symVar_ne_tmpAssnVar (σ : SymId) (idx : Nat) : symVar σ ≠ tmpAssnVar idx := by
  intro h
  have h0 := congrArg (fun s => s.toList.drop 1 |>.head?) h
  simp [symVar, tmpAssnVar] at h0

theorem backVar_ne_tmpAssnVar (a : AbsId) (idx : Nat) : backVar a ≠ tmpAssnVar idx := by
  intro h
  have h0 := congrArg (fun s => s.toList.drop 1 |>.head?) h
  simp [backVar, tmpAssnVar] at h0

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

theorem identToHLLC_ne_tmpAssnVar (id : Ident) (idx : Nat) : identToHLLC id ≠ tmpAssnVar idx := by
  cases id with
  | var x => exact progVar_ne_tmpAssnVar x idx
  | unnamed u => exact anonVar_ne_tmpAssnVar u idx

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
  | .rawPtr _ => .ptr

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
  | .rawPtr _ => .rawPtr 0 0

/-- Canonical default HLLC value of an HLLC type `τ`. -/
def defaultValOfHLLCTy : HLLC.Ty → HLLC.Val
  | .bool => .lit (.bool Bool.false)
  | .int => .lit (.int 0)
  | .unit => .lit .unit
  | .pair τ₀ τ₁ => .pair (defaultValOfHLLCTy τ₀) (defaultValOfHLLCTy τ₁)
  | .sum τ₀ _ => .inl (defaultValOfHLLCTy τ₀)
  | .fn _ τ_ret => .lam (tmpVar 0) (.val (defaultValOfHLLCTy τ_ret))
  | .ptr => .rawPtr 0 0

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
  | .lit _ | .rawPtr _ _ _ | .bot _ | .borrowShr _ _ | .borrowRes _ _ | .sym _ _ | .ignored _ => []
  | .left v _ | .right v _ | .borrowMut _ v | .loanShr _ v => v.activeLoansMut
  | .pair v₀ v₁ => v₀.activeLoansMut ++ v₁.activeLoansMut
  | .loanMut ℓ _ => [ℓ]

/-- Ordered list of active mutable `(Loan, HLLC.Ty)` pairs inside an LLBC# value. -/
def Val.activeLoansMutTyped : Val → List (Loan × HLLC.Ty)
  | .lit _ | .rawPtr _ _ _ | .bot _ | .borrowShr _ _ | .borrowRes _ _ | .sym _ _ | .ignored _ => []
  | .left v _ | .right v _ | .borrowMut _ v | .loanShr _ v => v.activeLoansMutTyped
  | .pair v₀ v₁ => v₀.activeLoansMutTyped ++ v₁.activeLoansMutTyped
  | .loanMut ℓ τ => [(ℓ, eraseTySharp τ)]

/-- Ordered list of active mutable borrow `(Loan, Val)` pairs inside an LLBC# value. -/
def Val.activeBorrowsMut : Val → List (Loan × Val)
  | .lit _ | .rawPtr _ _ _ | .bot _ | .loanMut _ _ | .borrowShr _ _ | .borrowRes _ _ | .sym _ _ | .ignored _ => []
  | .left v _ | .right v _ | .loanShr _ v => v.activeBorrowsMut
  | .pair v₀ v₁ => v₀.activeBorrowsMut ++ v₁.activeBorrowsMut
  | .borrowMut ℓ v => [(ℓ, v)]

/-- Ordered list of active mutable borrow `(Loan, HLLC.Ty)` pairs inside an LLBC# value. -/
def Val.activeBorrowsMutTyped : Val → List (Loan × HLLC.Ty)
  | .lit _ | .rawPtr _ _ _ | .bot _ | .loanMut _ _ | .borrowShr _ _ | .borrowRes _ _ | .sym _ _ | .ignored _ => []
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
  | lit _ | rawPtr _ _ _ | bot _ | loanMut _ _ | borrowShr _ _ | borrowRes _ _ | ignored _ =>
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

/-! ## Pure Closure Evaluation and Semantic Equivalences -/
-- (`EvalPureHLLC` and `ClosureEquiv` removed with `HLLC.Semantics`.)

/-- Whether an HLLC value contains no `.lam` closures anywhere in its tree. -/
def hllcValHasNoLam : HLLC.Val → Bool
  | .lit _ | .rawPtr _ _ => true
  | .pair v₀ v₁ => hllcValHasNoLam v₀ && hllcValHasNoLam v₁
  | .inl v | .inr v => hllcValHasNoLam v
  | .lam _ _ => false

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
  | rawPtr (bi off : Nat) (τ : Ty) :
      EvalVal Ω ρ (.rawPtr bi off τ) (some (.rawPtr bi off))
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
  | lit _ | rawPtr _ _ _ | sym _ _ | bot _ | loanMut _ _ | ignored _ =>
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

/-- Walk a `Hole` in `ρ` starting from `ρ.lookup? (identToHLLC x)` (`none` on `.abs _ _`). -/
def evalHolePrev? (ρ : HLLCEnv) : Hole → Option HLLC.Val
  | .id x => ρ.lookup? (identToHLLC x)
  | .abs _ _ => none
  | .step h .fst => fstHLLCOpt (evalHolePrev? ρ h)
  | .step h .snd => sndHLLCOpt (evalHolePrev? ρ h)
  | .step h .left => inlPrevHLLCOpt (evalHolePrev? ρ h)
  | .step h .right => inrPrevHLLCOpt (evalHolePrev? ρ h)
  | .step h .borrowMut => evalHolePrev? ρ h
  | .step h .loanShr => evalHolePrev? ρ h

/-- Relational value evaluation mirroring `TranslateValHLLC`: same as `EvalVal` except `.bot τ`,
`.loanMut ℓ τ`, and `.ignored τ` evaluate to `some (defaultHLLCVal τ)` instead of `none`. -/
inductive EvalValDefault (Ω : State) (ρ : HLLCEnv) : Val → Option HLLC.Val → Prop where
  | lit (l : Lit) :
      EvalValDefault Ω ρ (.lit l) (some (.lit (evalLit l)))
  | rawPtr (bi off : Nat) (τ : Ty) :
      EvalValDefault Ω ρ (.rawPtr bi off τ) (some (.rawPtr bi off))
  | sym (σ : SymId) (τ : Ty) :
      EvalValDefault Ω ρ (.sym σ τ) (ρ.lookup? (symVar σ))
  | pair {v₀ v₁ : Val} {hv₀? hv₁? : Option HLLC.Val}
      (h₀ : EvalValDefault Ω ρ v₀ hv₀?)
      (h₁ : EvalValDefault Ω ρ v₁ hv₁?) :
      EvalValDefault Ω ρ (.pair v₀ v₁) (pairHLLCOpt hv₀? hv₁?)
  | left {v : Val} (τ : Ty) {hv? : Option HLLC.Val}
      (hv : EvalValDefault Ω ρ v hv?) :
      EvalValDefault Ω ρ (.left v τ) (hv?.map .inl)
  | right {v : Val} (τ : Ty) {hv? : Option HLLC.Val}
      (hv : EvalValDefault Ω ρ v hv?) :
      EvalValDefault Ω ρ (.right v τ) (hv?.map .inr)
  | borrowMut (ℓ : Loan) {v : Val} {hv? : Option HLLC.Val}
      (hv : EvalValDefault Ω ρ v hv?) :
      EvalValDefault Ω ρ (.borrowMut ℓ v) hv?
  | loanShr (ℓ : Loan) {v : Val} {hv? : Option HLLC.Val}
      (hv : EvalValDefault Ω ρ v hv?) :
      EvalValDefault Ω ρ (.loanShr ℓ v) hv?
  | borrowShr {ℓ : Loan} (τ : Ty) {w : Val} {hv? : Option HLLC.Val}
      (hfind : Ω.findSharedLoanVal? ℓ = some w)
      (heval : EvalValDefault Ω ρ w hv?) :
      EvalValDefault Ω ρ (.borrowShr ℓ τ) hv?
  | borrowRes {ℓ : Loan} (τ : Ty) {w : Val} {hv? : Option HLLC.Val}
      (hfind : Ω.findSharedLoanVal? ℓ = some w)
      (heval : EvalValDefault Ω ρ w hv?) :
      EvalValDefault Ω ρ (.borrowRes ℓ τ) hv?
  | bot (τ : Ty) :
      EvalValDefault Ω ρ (.bot τ) (some (defaultHLLCVal τ))
  | loanMut (ℓ : Loan) (τ : Ty) :
      EvalValDefault Ω ρ (.loanMut ℓ τ) (some (defaultHLLCVal τ))
  | ignored (τ : Ty) :
      EvalValDefault Ω ρ (.ignored τ) (some (defaultHLLCVal τ))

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
  | lit _ | rawPtr _ _ _ | bot _ | loanMut _ _ | borrowShr _ _ | borrowRes _ _ | ignored _ =>
    exact h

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
  | lit _ | rawPtr _ _ _ | bot _ | loanMut _ _ | borrowShr _ _ | borrowRes _ _ | ignored _ => rfl

/-! ## Bundled LLBC# + HLLC State (`EnvState`) -/

/-- Bundled state combining an LLBC# `State` (`Ω`) and an HLLC runtime environment (`ρ`). -/
structure EnvState where
  Ω : State
  ρ : HLLCEnv := []

namespace EnvState

instance : CoeFun EnvState (fun _ => Ident → Option Val) where
  coe S id := S.Ω id

def FreshLoan (S : EnvState) (ℓ : Loan) : Prop := S.Ω.FreshLoan ℓ

def FreshSym (S : EnvState) (σ : SymId) : Prop := S.Ω.FreshSym σ

def lookup (S : EnvState) (h : Hole) : Option Val := S.Ω.lookup h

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

@[simp]
theorem coe_stepTo (S : EnvState) (Ω' : State) (ρ_mid : HLLCEnv) (id : Ident) :
    (S.stepTo Ω' ρ_mid) id = Ω' id := rfl

@[simp]
theorem coe_mk (Ω : State) (ρ : HLLCEnv) (id : Ident) :
    ({ Ω := Ω, ρ := ρ : EnvState } : Ident → Option Val) id = Ω id := rfl

@[simp]
theorem lookup_eq (S : EnvState) (h : Hole) : S.lookup h = S.Ω.lookup h := rfl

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
  | lit _ | rawPtr _ _ _ | bot _ | loanMut _ _ | borrowShr _ _ | borrowRes _ _ | sym _ _ | ignored _ =>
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

/-! ## Live-Subvalue Agreement (`ValLiveAgree`) -/

/-- Structural agreement between two HLLC values on the live (non-`⊥`, non-`.loanMut`, non-`.ignored`)
subtrees of an LLBC# value `w`. -/
inductive ValLiveAgree : Val → HLLC.Val → HLLC.Val → Prop where
  | lit (l : Lit) (hv : HLLC.Val) :
      ValLiveAgree (.lit l) hv hv
  | rawPtr (bi off : Nat) (τ : Ty) (hv : HLLC.Val) :
      ValLiveAgree (.rawPtr bi off τ) hv hv
  | sym (σ : SymId) (τ : Ty) (hv : HLLC.Val) :
      ValLiveAgree (.sym σ τ) hv hv
  | pair {v₀ v₁ : Val} {a₀ b₀ a₁ b₁ : HLLC.Val}
      (h₀ : ValLiveAgree v₀ a₀ a₁) (h₁ : ValLiveAgree v₁ b₀ b₁) :
      ValLiveAgree (.pair v₀ v₁) (.pair a₀ b₀) (.pair a₁ b₁)
  | left {v : Val} (τ : Ty) {a₀ a₁ : HLLC.Val}
      (hv : ValLiveAgree v a₀ a₁) :
      ValLiveAgree (.left v τ) (.inl a₀) (.inl a₁)
  | right {v : Val} (τ : Ty) {a₀ a₁ : HLLC.Val}
      (hv : ValLiveAgree v a₀ a₁) :
      ValLiveAgree (.right v τ) (.inr a₀) (.inr a₁)
  | borrowMut (ℓ : Loan) {v : Val} {hv₀ hv₁ : HLLC.Val}
      (hv : ValLiveAgree v hv₀ hv₁) :
      ValLiveAgree (.borrowMut ℓ v) hv₀ hv₁
  | loanShr (ℓ : Loan) {v : Val} {hv₀ hv₁ : HLLC.Val}
      (hv : ValLiveAgree v hv₀ hv₁) :
      ValLiveAgree (.loanShr ℓ v) hv₀ hv₁
  | borrowShr (ℓ : Loan) (τ : Ty) (hv : HLLC.Val) :
      ValLiveAgree (.borrowShr ℓ τ) hv hv
  | borrowRes (ℓ : Loan) (τ : Ty) (hv : HLLC.Val) :
      ValLiveAgree (.borrowRes ℓ τ) hv hv
  | bot (τ : Ty) (hv₀ hv₁ : HLLC.Val) :
      ValLiveAgree (.bot τ) hv₀ hv₁
  | loanMut (ℓ : Loan) (τ : Ty) (hv₀ hv₁ : HLLC.Val) :
      ValLiveAgree (.loanMut ℓ τ) hv₀ hv₁
  | ignored (τ : Ty) (hv₀ hv₁ : HLLC.Val) :
      ValLiveAgree (.ignored τ) hv₀ hv₁

theorem EvalVal.congr_sym {Ω : State} {ρ₀ ρ₁ : HLLCEnv} {v : Val} {hv? : Option HLLC.Val}
    (heval : EvalVal Ω ρ₀ v hv?)
    (hvin : ∀ σ, v.containsSym σ = Bool.true → ¬ Ω.FreshSym σ)
    (hsym : ∀ σ, ¬ Ω.FreshSym σ → ρ₀.lookup? (symVar σ) = ρ₁.lookup? (symVar σ)) :
    EvalVal Ω ρ₁ v hv? := by
  induction heval with
  | lit l => exact .lit l
  | rawPtr bi off τ => exact .rawPtr bi off τ
  | sym σ τ =>
    rw [hsym σ (hvin σ (by simp [Val.containsSym]))]
    exact .sym σ τ
  | pair _ _ ih₀ ih₁ =>
    exact .pair
      (ih₀ (fun σ h => hvin σ (by simp [Val.containsSym, h])))
      (ih₁ (fun σ h => hvin σ (by simp [Val.containsSym, h])))
  | left τ _ ih => exact .left τ (ih (fun σ h => hvin σ (by simpa [Val.containsSym] using h)))
  | right τ _ ih => exact .right τ (ih (fun σ h => hvin σ (by simpa [Val.containsSym] using h)))
  | borrowMut ℓ _ ih => exact .borrowMut ℓ (ih (fun σ h => hvin σ (by simpa [Val.containsSym] using h)))
  | loanShr ℓ _ ih => exact .loanShr ℓ (ih (fun σ h => hvin σ (by simpa [Val.containsSym] using h)))
  | borrowShr τ hfind _ ih =>
    exact .borrowShr τ hfind (ih (fun _ h hf => hf (EnvState.containsSym_of_findSharedLoanVal? hfind h)))
  | borrowRes τ hfind _ ih =>
    exact .borrowRes τ hfind (ih (fun _ h hf => hf (EnvState.containsSym_of_findSharedLoanVal? hfind h)))
  | bot τ => exact .bot τ
  | loanMut ℓ τ => exact .loanMut ℓ τ
  | ignored τ => exact .ignored τ


/-! ## Symbolic Value Binding in HLLC Expressions (`bindValSyms`) -/

/-- Recursively bind any `.sym σ _` inside a value `v` to projections of HLLC expression `e` around `k`. -/
def bindValSyms : Val → HLLC.Expr → HLLC.Expr → HLLC.Expr
  | .sym σ _, e, k => .letIn (symVar σ) e k
  | .pair v₀ v₁, e, k =>
    bindValSyms v₀ (.fst e) (bindValSyms v₁ (.snd e) k)
  | .left v _, e, k =>
    bindValSyms v (.matchSum e (tmpVar 0) (.var (tmpVar 0)) (tmpVar 0) .panic) k
  | .right v _, e, k =>
    bindValSyms v (.matchSum e (tmpVar 0) .panic (tmpVar 0) (.var (tmpVar 0))) k
  | .borrowMut _ v, e, k => bindValSyms v e k
  | .loanShr _ v, e, k => bindValSyms v e k
  | _, _, k => k

/-! ## HLLC Hole Expressions, Functional Updates, and Value Translation -/

/-- Read the HLLC expression corresponding to a `Hole` using disambiguated variable
names (`identToHLLC` and `tmpVar`). -/
def holeToExprHLLC : Hole → Option HLLC.Expr
  | .id x => some (.var (identToHLLC x))
  | .abs _ _ => none
  | .step h .fst => (holeToExprHLLC h).map .fst
  | .step h .snd => (holeToExprHLLC h).map .snd
  | .step h .borrowMut => holeToExprHLLC h
  | .step h .loanShr => holeToExprHLLC h
  | .step h .left =>
    (holeToExprHLLC h).map (fun e => .matchSum e (tmpVar 0) (.var (tmpVar 0)) (tmpVar 0) .panic)
  | .step h .right =>
    (holeToExprHLLC h).map (fun e => .matchSum e (tmpVar 0) .panic (tmpVar 0) (.var (tmpVar 0)))

/-- Read a hole `h` in state `Ω` using `symVar σ` when `Ω.lookup h` (after stripping outer shared loans)
resolves to a symbolic value or a mutable borrow of a symbolic value. -/
def holeToExprStateHLLC (Ω : State) (h : Hole) : Option HLLC.Expr :=
  match (Ω.lookup h).map Val.stripLoans with
  | some (.sym σ _) => some (.var (symVar σ))
  | some (.borrowMut _ (.sym σ _)) => some (.var (symVar σ))
  | some (.bot _) | some (.loanMut _ _) | none => none
  | _ => holeToExprHLLC h

/-- Functional update of a `Hole` with `rhs` using disambiguated variable names (`identToHLLC`). -/
def holeUpdateExprHLLC : Hole → HLLC.Expr → Option (Var × HLLC.Expr)
  | .id x, rhs => some (identToHLLC x, rhs)
  | .abs _ _, _ => none
  | .step h .borrowMut, rhs => holeUpdateExprHLLC h rhs
  | .step h .loanShr, rhs => holeUpdateExprHLLC h rhs
  | .step h .left, rhs => holeUpdateExprHLLC h (.inl rhs)
  | .step h .right, rhs => holeUpdateExprHLLC h (.inr rhs)
  | .step h .fst, rhs =>
    match holeToExprHLLC h with
    | some e => holeUpdateExprHLLC h (.pair rhs (.snd e))
    | none => none
  | .step h .snd, rhs =>
    match holeToExprHLLC h with
    | some e => holeUpdateExprHLLC h (.pair (.fst e) rhs)
    | none => none

/-- Fuel-free relational translation of an LLBC# `Val` in state `Ω` into an HLLC expression,
chasing both `.borrowShr ℓ` and `.borrowRes ℓ` in `Ω`. -/
inductive TranslateValHLLC (Ω : State) : Val → HLLC.Expr → Prop where
  | lit (l : Lit) :
      TranslateValHLLC Ω (.lit l) (.val (.lit (evalLit l)))
  | rawPtr (bi off : Nat) (τ : Ty) :
      TranslateValHLLC Ω (.rawPtr bi off τ) (.val (.rawPtr bi off))
  | sym (σ : SymId) (τ : Ty) :
      TranslateValHLLC Ω (.sym σ τ) (.var (symVar σ))
  | pair {v₀ v₁ : Val} {e₀ e₁ : HLLC.Expr}
      (h₀ : TranslateValHLLC Ω v₀ e₀)
      (h₁ : TranslateValHLLC Ω v₁ e₁) :
      TranslateValHLLC Ω (.pair v₀ v₁) (.pair e₀ e₁)
  | left {v : Val} (τ : Ty) {e : HLLC.Expr}
      (h : TranslateValHLLC Ω v e) :
      TranslateValHLLC Ω (.left v τ) (.inl e)
  | right {v : Val} (τ : Ty) {e : HLLC.Expr}
      (h : TranslateValHLLC Ω v e) :
      TranslateValHLLC Ω (.right v τ) (.inr e)
  | borrowMut (ℓ : Loan) {v : Val} {e : HLLC.Expr}
      (h : TranslateValHLLC Ω v e) :
      TranslateValHLLC Ω (.borrowMut ℓ v) e
  | loanShr (ℓ : Loan) {v : Val} {e : HLLC.Expr}
      (h : TranslateValHLLC Ω v e) :
      TranslateValHLLC Ω (.loanShr ℓ v) e
  | borrowShr {ℓ : Loan} (τ : Ty) {w : Val} {e : HLLC.Expr}
      (hfind : Ω.findSharedLoanVal? ℓ = some w)
      (hw : TranslateValHLLC Ω w e) :
      TranslateValHLLC Ω (.borrowShr ℓ τ) e
  | borrowRes {ℓ : Loan} (τ : Ty) {w : Val} {e : HLLC.Expr}
      (hfind : Ω.findSharedLoanVal? ℓ = some w)
      (hw : TranslateValHLLC Ω w e) :
      TranslateValHLLC Ω (.borrowRes ℓ τ) e
  | bot (τ : Ty) :
      TranslateValHLLC Ω (.bot τ) (.val (defaultHLLCVal τ))
  | loanMut (ℓ : Loan) (τ : Ty) :
      TranslateValHLLC Ω (.loanMut ℓ τ) (.val (defaultHLLCVal τ))
  | ignored (τ : Ty) :
      TranslateValHLLC Ω (.ignored τ) (.val (defaultHLLCVal τ))

/-- Read a hole `h` in state `Ω`, falling back to `TranslateValHLLC Ω v` when `holeToExprStateHLLC Ω h = none`. -/
inductive HoleOrValToExprHLLC (Ω : State) (h : Hole) (v : Val) : HLLC.Expr → Prop where
  | someHole {e : HLLC.Expr} (hsome : holeToExprStateHLLC Ω h = some e) :
      HoleOrValToExprHLLC Ω h v e
  | noneHole {e : HLLC.Expr} (hnone : holeToExprStateHLLC Ω h = none)
      (htr : TranslateValHLLC Ω v e) :
      HoleOrValToExprHLLC Ω h v e


/-! ## 0. Type-Compatibility Bridge Lemmas (`eraseTySharp` ↔ `Ty.stripRefs`) -/


theorem holeToExprHLLC_ne_none {h : Hole} (hnot : h.insideAbs = Bool.false) :
    ∃ e, holeToExprHLLC h = some e := by
  induction h with
  | id x => exact ⟨.var (identToHLLC x), rfl⟩
  | abs _ _ => simp [Hole.insideAbs] at hnot
  | step h step ih =>
    simp only [Hole.insideAbs] at hnot
    obtain ⟨e, he⟩ := ih hnot
    cases step with
    | fst => exact ⟨.fst e, by simp [holeToExprHLLC, he]⟩
    | snd => exact ⟨.snd e, by simp [holeToExprHLLC, he]⟩
    | borrowMut => exact ⟨e, by simp [holeToExprHLLC, he]⟩
    | loanShr => exact ⟨e, by simp [holeToExprHLLC, he]⟩
    | left => exact ⟨.matchSum e (tmpVar 0) (.var (tmpVar 0)) (tmpVar 0) .panic, by simp [holeToExprHLLC, he]⟩
    | right => exact ⟨.matchSum e (tmpVar 0) .panic (tmpVar 0) (.var (tmpVar 0)), by simp [holeToExprHLLC, he]⟩


end LeanDev.LLBCSharp
