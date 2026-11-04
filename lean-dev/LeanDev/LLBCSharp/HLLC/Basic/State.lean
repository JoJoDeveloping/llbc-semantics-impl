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
  | .lit _ | .bot _ | .borrowShr _ | .borrowRes _ | .sym _ _ | .ignored _ => []
  | .left v _ | .right v _ | .borrowMut _ v | .loanShr _ v => v.activeLoansMut
  | .pair v₀ v₁ => v₀.activeLoansMut ++ v₁.activeLoansMut
  | .loanMut ℓ _ => [ℓ]

/-- Ordered list of active mutable `(Loan, HLLC.Ty)` pairs inside an LLBC# value. -/
def Val.activeLoansMutTyped : Val → List (Loan × HLLC.Ty)
  | .lit _ | .bot _ | .borrowShr _ | .borrowRes _ | .sym _ _ | .ignored _ => []
  | .left v _ | .right v _ | .borrowMut _ v | .loanShr _ v => v.activeLoansMutTyped
  | .pair v₀ v₁ => v₀.activeLoansMutTyped ++ v₁.activeLoansMutTyped
  | .loanMut ℓ τ => [(ℓ, eraseTySharp τ)]

/-- Ordered list of active mutable borrow `(Loan, Val)` pairs inside an LLBC# value. -/
def Val.activeBorrowsMut : Val → List (Loan × Val)
  | .lit _ | .bot _ | .loanMut _ _ | .borrowShr _ | .borrowRes _ | .sym _ _ | .ignored _ => []
  | .left v _ | .right v _ | .loanShr _ v => v.activeBorrowsMut
  | .pair v₀ v₁ => v₀.activeBorrowsMut ++ v₁.activeBorrowsMut
  | .borrowMut ℓ v => [(ℓ, v)]

/-- Ordered list of active mutable borrow `(Loan, HLLC.Ty)` pairs inside an LLBC# value. -/
def Val.activeBorrowsMutTyped : Val → List (Loan × HLLC.Ty)
  | .lit _ | .bot _ | .loanMut _ _ | .borrowShr _ | .borrowRes _ | .sym _ _ | .ignored _ => []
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

/-- Ensure symbolic value `σ` is bound in `ρ` (defaulting to `.lit .unit` if unbound). -/
def ensureSym (ρ : HLLCEnv) (σ : SymId) : HLLCEnv :=
  match ρ.lookup? (symVar σ) with
  | some _ => ρ
  | none => ρ.set (symVar σ) (.lit .unit)

/-- Ensure every symbolic value in `σs` is bound in `ρ`. -/
def ensureSyms (ρ : HLLCEnv) (σs : List SymId) : HLLCEnv :=
  σs.foldl ensureSym ρ

/-- Ensure region abstraction `a` has a `.lam` closure bound at `backVar a` in `ρ`. -/
def ensureAbs (ρ : HLLCEnv) (a : AbsId) : HLLCEnv :=
  match ρ.lookup? (backVar a) with
  | some (.lam _ _) => ρ
  | _ => ρ.set (backVar a) (.lam (tmpVar 0) (.val (.lit .unit)))

/-- Ensure every region abstraction in `As` has a `.lam` closure bound in `ρ`. -/
def ensureAbsList (ρ : HLLCEnv) (As : List RegionAbs) : HLLCEnv :=
  As.foldl (fun acc A => acc.ensureAbs A.absId) ρ

theorem lookup?_ensureSym_self (ρ : HLLCEnv) (σ : SymId) :
    ∃ v, (ρ.ensureSym σ).lookup? (symVar σ) = some v := by
  unfold ensureSym
  cases h : ρ.lookup? (symVar σ) with
  | some v => exact ⟨v, h⟩
  | none => exact ⟨.lit .unit, by simp⟩

theorem lookup?_ensureSym_of_some {ρ : HLLCEnv} {x : Var} {v : HLLC.Val}
    (h : ρ.lookup? x = some v) (σ : SymId) :
    (ρ.ensureSym σ).lookup? x = some v := by
  unfold ensureSym
  cases hs : ρ.lookup? (symVar σ) with
  | some _ => exact h
  | none =>
    have hne : x ≠ symVar σ := fun heq => by subst heq; rw [h] at hs; cases hs
    simp [hne, h]

theorem lookup?_ensureSyms_of_some {ρ : HLLCEnv} {x : Var} {v : HLLC.Val}
    (h : ρ.lookup? x = some v) (σs : List SymId) :
    (ρ.ensureSyms σs).lookup? x = some v := by
  induction σs generalizing ρ with
  | nil => exact h
  | cons σ rest ih =>
    exact ih (lookup?_ensureSym_of_some h σ)

theorem lookup?_ensureSyms_of_mem (ρ : HLLCEnv) {σ : SymId} {σs : List SymId}
    (h : σ ∈ σs) :
    ∃ v, (ρ.ensureSyms σs).lookup? (symVar σ) = some v := by
  induction σs generalizing ρ with
  | nil => cases h
  | cons σ₀ rest ih =>
    rcases List.mem_cons.mp h with rfl | hmem
    · obtain ⟨v, hv⟩ := lookup?_ensureSym_self ρ σ
      exact ⟨v, lookup?_ensureSyms_of_some hv rest⟩
    · exact ih (ρ.ensureSym σ₀) hmem

theorem noTmpVars_ensureSym {ρ : HLLCEnv} (h : ρ.NoTmpVars) (σ : SymId) :
    (ρ.ensureSym σ).NoTmpVars := by
  unfold ensureSym
  cases ρ.lookup? (symVar σ) with
  | some _ => exact h
  | none => exact noTmpVars_set h (symVar_ne_tmpVar σ) (.lit .unit)

theorem noTmpVars_ensureSyms {ρ : HLLCEnv} (h : ρ.NoTmpVars) (σs : List SymId) :
    (ρ.ensureSyms σs).NoTmpVars := by
  induction σs generalizing ρ with
  | nil => exact h
  | cons σ rest ih => exact ih (noTmpVars_ensureSym h σ)

theorem lookup?_ensureAbs_self (ρ : HLLCEnv) (a : AbsId) :
    ∃ x body, (ρ.ensureAbs a).lookup? (backVar a) = some (.lam x body) := by
  unfold ensureAbs
  cases h : ρ.lookup? (backVar a) with
  | none => exact ⟨tmpVar 0, .val (.lit .unit), by simp⟩
  | some v =>
    cases v with
    | lam x body => exact ⟨x, body, h⟩
    | lit _ | pair _ _ | inl _ | inr _ =>
      exact ⟨tmpVar 0, .val (.lit .unit), by simp⟩

theorem lookup?_ensureAbs_lam_of_lam {ρ : HLLCEnv} {b : AbsId} {x : Var} {body : HLLC.Expr}
    (h : ρ.lookup? (backVar b) = some (.lam x body)) (a : AbsId) :
    ∃ x' body', (ρ.ensureAbs a).lookup? (backVar b) = some (.lam x' body') := by
  by_cases hab : b = a
  · subst hab; exact lookup?_ensureAbs_self ρ b
  · unfold ensureAbs
    have hne : backVar b ≠ backVar a := fun heq => hab (backVar_inj.mp heq)
    cases h_look : ρ.lookup? (backVar a) with
    | none => exact ⟨x, body, by simp [hne, h]⟩
    | some v =>
      cases v <;> exact ⟨x, body, by simp [hne, h]⟩

theorem lookup?_ensureAbsList_lam_of_lam {ρ : HLLCEnv} {b : AbsId} {x : Var} {body : HLLC.Expr}
    (h : ρ.lookup? (backVar b) = some (.lam x body)) (As : List RegionAbs) :
    ∃ x' body', (ρ.ensureAbsList As).lookup? (backVar b) = some (.lam x' body') := by
  induction As generalizing ρ x body with
  | nil => exact ⟨x, body, h⟩
  | cons A rest ih =>
    obtain ⟨x', body', h'⟩ := lookup?_ensureAbs_lam_of_lam h A.absId
    exact ih h'

theorem lookup?_ensureAbsList_of_mem (ρ : HLLCEnv) {A : RegionAbs} {As : List RegionAbs}
    (h : A ∈ As) :
    ∃ x body, (ρ.ensureAbsList As).lookup? (backVar A.absId) = some (.lam x body) := by
  induction As generalizing ρ with
  | nil => cases h
  | cons A₀ rest ih =>
    rcases List.mem_cons.mp h with rfl | hmem
    · obtain ⟨x, body, h₀⟩ := lookup?_ensureAbs_self ρ A.absId
      exact lookup?_ensureAbsList_lam_of_lam h₀ rest
    · exact ih (ρ.ensureAbs A₀.absId) hmem

theorem lookup?_ensureAbs_symVar (ρ : HLLCEnv) (a : AbsId) (σ : SymId) :
    (ρ.ensureAbs a).lookup? (symVar σ) = ρ.lookup? (symVar σ) := by
  unfold ensureAbs
  have hne : symVar σ ≠ backVar a := symVar_ne_backVar σ a
  cases h : ρ.lookup? (backVar a) with
  | none => simp [hne]
  | some v => cases v <;> simp [hne]

theorem lookup?_ensureAbsList_symVar (ρ : HLLCEnv) (As : List RegionAbs) (σ : SymId) :
    (ρ.ensureAbsList As).lookup? (symVar σ) = ρ.lookup? (symVar σ) := by
  induction As generalizing ρ with
  | nil => rfl
  | cons A rest ih =>
    change ((ρ.ensureAbs A.absId).ensureAbsList rest).lookup? (symVar σ) = _
    rw [ih, lookup?_ensureAbs_symVar]

theorem noTmpVars_ensureAbs {ρ : HLLCEnv} (h : ρ.NoTmpVars) (a : AbsId) :
    (ρ.ensureAbs a).NoTmpVars := by
  unfold ensureAbs
  cases h_look : ρ.lookup? (backVar a) with
  | none => exact noTmpVars_set h (backVar_ne_tmpVar a) (.lam (tmpVar 0) (.val (.lit .unit)))
  | some v =>
    cases v with
    | lam _ _ => exact h
    | _ => exact noTmpVars_set h (backVar_ne_tmpVar a) (.lam (tmpVar 0) (.val (.lit .unit)))

theorem noTmpVars_ensureAbsList {ρ : HLLCEnv} (h : ρ.NoTmpVars) (As : List RegionAbs) :
    (ρ.ensureAbsList As).NoTmpVars := by
  induction As generalizing ρ with
  | nil => exact h
  | cons A rest ih => exact ih (noTmpVars_ensureAbs h A.absId)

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
  | lit _ | bot _ | loanMut _ _ | borrowShr _ | borrowRes _ | ignored _ =>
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

/-- Synchronize `ρ` with `Ω` by ensuring all symbolic values and region abstractions in `Ω` are bound in `ρ`. -/
def HLLCEnv.syncToState (ρ : HLLCEnv) (Ω : State) : HLLCEnv :=
  (ρ.ensureSyms Ω.allSyms).ensureAbsList Ω.abs

theorem HLLCEnv.noTmpVars_syncToState {ρ : HLLCEnv} (h : ρ.NoTmpVars) (Ω : State) :
    (ρ.syncToState Ω).NoTmpVars :=
  HLLCEnv.noTmpVars_ensureAbsList (HLLCEnv.noTmpVars_ensureSyms h Ω.allSyms) Ω.abs

theorem HLLCEnv.sym_bound_syncToState (ρ : HLLCEnv) (Ω : State) {σ : SymId}
    (hnot : ¬Ω.FreshSym σ) :
    ∃ v, (ρ.syncToState Ω).lookup? (symVar σ) = some v := by
  have hcon : Ω.containsSym σ := Classical.not_not.mp hnot
  have hmem : σ ∈ Ω.allSyms := State.containsSym_iff_mem_allSyms.mp hcon
  unfold syncToState
  rw [lookup?_ensureAbsList_symVar]
  exact lookup?_ensureSyms_of_mem ρ hmem

theorem HLLCEnv.abs_bound_syncToState (ρ : HLLCEnv) (Ω : State) {A : RegionAbs}
    (hA : A ∈ Ω.abs) :
    ∃ x body, (ρ.syncToState Ω).lookup? (backVar A.absId) = some (.lam x body) := by
  unfold syncToState
  exact lookup?_ensureAbsList_of_mem (ρ.ensureSyms Ω.allSyms) hA

/-! ## Value Interpretation (`evalVal`) and Symbolic Value Binding (`bindValSymsEnv`) -/

/-- Interpret an LLBC# literal as an HLLC literal. -/
def evalLit : Lit → LeanDev.LLBC.Lit
  | .bool b => .bool b
  | .int n => .int n
  | .unit => .unit

/-- Search a value for the underlying value of a shared loan `^ˢℓ w`. -/
def Val.findSharedLoan? (ℓ : Loan) : Val → Option Val
  | .loanShr ℓ' w =>
    if ℓ' == ℓ then some w else w.findSharedLoan? ℓ
  | .pair v₀ v₁ => v₀.findSharedLoan? ℓ <|> v₁.findSharedLoan? ℓ
  | .left v _ | .right v _ | .borrowMut _ v => v.findSharedLoan? ℓ
  | .lit _ | .bot _ | .loanMut _ _ | .borrowShr _ | .borrowRes _ | .sym _ _ | .ignored _ => none

/-- Replace `.borrowShr ℓ` in `v` with the value `w` of `.loanShr ℓ w` in `As` when present. -/
def Val.expandShrLoans (As : List RegionAbs) : Val → Val
  | .pair v₀ v₁ => .pair (v₀.expandShrLoans As) (v₁.expandShrLoans As)
  | .left v τ => .left (v.expandShrLoans As) τ
  | .right v τ => .right (v.expandShrLoans As) τ
  | .borrowMut ℓ v => .borrowMut ℓ (v.expandShrLoans As)
  | .loanShr ℓ v => .loanShr ℓ (v.expandShrLoans As)
  | .borrowShr ℓ =>
    match As.findSome? (fun A => A.vals.findSome? (Val.findSharedLoan? ℓ)) with
    | some w => w
    | none => .borrowShr ℓ
  | v => v

/-- Search the environment and region abstractions of `Ω` for the underlying value of a shared loan `^ˢℓ w`. -/
def State.findSharedLoanVal? (Ω : State) (ℓ : Loan) : Option Val :=
  let envMatch := (Iris.Std.FiniteMap.toList (M := StateF) Ω.env).findSome? (fun (_, v) => v.findSharedLoan? ℓ)
  let absMatch := Ω.abs.findSome? (fun A => A.vals.findSome? (fun v => v.findSharedLoan? ℓ))
  envMatch <|> absMatch

/-- Fuel-bounded helper for `evalVal`, where fuel is only consumed when chasing `.borrowShr ℓ` in `Ω`. -/
def evalValAux : Nat → State → HLLCEnv → Val → Option HLLC.Val
  | _, _, _, .lit l => some (.lit (evalLit l))
  | n, Ω, ρ, .pair v₀ v₁ => do
    let w₀ ← evalValAux n Ω ρ v₀
    let w₁ ← evalValAux n Ω ρ v₁
    some (.pair w₀ w₁)
  | n, Ω, ρ, .left v _ => do
    let w ← evalValAux n Ω ρ v
    some (.inl w)
  | n, Ω, ρ, .right v _ => do
    let w ← evalValAux n Ω ρ v
    some (.inr w)
  | n, Ω, ρ, .borrowMut _ v => evalValAux n Ω ρ v
  | n, Ω, ρ, .loanShr _ v => evalValAux n Ω ρ v
  | _, _, ρ, .sym σ _ => ρ.lookup? (symVar σ)
  | n + 1, Ω, ρ, .borrowShr ℓ => do
    let w ← Ω.findSharedLoanVal? ℓ
    evalValAux n Ω ρ w
  | 0, _, _, .borrowShr _ => none
  | _, _, _, .bot _ | _, _, _, .loanMut _ _ | _, _, _, .borrowRes _ | _, _, _, .ignored _ => none

/-- Interpret an LLBC# value in state `(Ω, ρ)` as an `HLLC.Val`, chasing shared loans/borrows
and resolving symbolic values in `ρ`. -/
def evalVal (Ω : State) (ρ : HLLCEnv) (v : Val) : Option HLLC.Val :=
  evalValAux 16 Ω ρ v

/-- Recursively bind any `.sym σ _` inside a value `v` to the corresponding component of `hv` in `ρ`. -/
def bindValSymsEnv : Val → HLLC.Val → HLLCEnv → HLLCEnv
  | .sym σ _, hv, ρ => ρ.set (symVar σ) hv
  | .pair v₀ v₁, .pair hv₀ hv₁, ρ =>
    bindValSymsEnv v₁ hv₁ (bindValSymsEnv v₀ hv₀ ρ)
  | .left v _, .inl hv, ρ => bindValSymsEnv v hv ρ
  | .right v _, .inr hv, ρ => bindValSymsEnv v hv ρ
  | .borrowMut _ v, hv, ρ => bindValSymsEnv v hv ρ
  | .loanShr _ v, hv, ρ => bindValSymsEnv v hv ρ
  | _, _, ρ => ρ

/-- Bind any `.sym σ _` inside `v` when `hv? = some hv`, leaving `ρ` unchanged when `hv? = none`. -/
def bindValSymsOptEnv (v : Val) (hv? : Option HLLC.Val) (ρ : HLLCEnv) : HLLCEnv :=
  match hv? with
  | some hv => bindValSymsEnv v hv ρ
  | none => ρ

theorem HLLCEnv.noTmpVars_bindValSymsEnv (v : Val) (hv : HLLC.Val) {ρ : HLLCEnv}
    (h : ρ.NoTmpVars) : (bindValSymsEnv v hv ρ).NoTmpVars := by
  induction v generalizing hv ρ with
  | sym σ _ =>
    exact HLLCEnv.noTmpVars_set h (symVar_ne_tmpVar σ) hv
  | pair v₀ v₁ ih₀ ih₁ =>
    cases hv with
    | pair hv₀ hv₁ => exact ih₁ hv₁ (ih₀ hv₀ h)
    | _ => exact h
  | left v _ ih =>
    cases hv with
    | inl hv' => exact ih hv' h
    | _ => exact h
  | right v _ ih =>
    cases hv with
    | inr hv' => exact ih hv' h
    | _ => exact h
  | borrowMut _ v ih | loanShr _ v ih =>
    exact ih hv h
  | lit _ | bot _ | loanMut _ _ | borrowShr _ | borrowRes _ | ignored _ =>
    exact h

theorem HLLCEnv.noTmpVars_bindValSymsOptEnv (v : Val) (hv? : Option HLLC.Val) {ρ : HLLCEnv}
    (h : ρ.NoTmpVars) : (bindValSymsOptEnv v hv? ρ).NoTmpVars := by
  cases hv? with
  | none => exact h
  | some hv => exact HLLCEnv.noTmpVars_bindValSymsEnv v hv h

/-- Extract the root `Ident` of a `Hole` if it is rooted at an environment identifier. -/
def Hole.rootIdent? : Hole → Option Ident
  | .id x => some x
  | .abs _ _ => none
  | .step h _ => h.rootIdent?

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

def setEval (S : EnvState) (id : Ident) (w : Val) : EnvState :=
  let ρ' := match evalVal S.Ω S.ρ w with
    | some hv => S.ρ.set (identToHLLC id) hv
    | none => S.ρ
  { Ω := S.Ω.set id w, ρ := ρ' }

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

def substSymWithHLLC (S : EnvState) (σ : SymId) (w : Val) : EnvState :=
  let Ω' := S.Ω.substSym σ w
  let ρ' := match evalVal Ω' S.ρ w with
    | some hv => S.ρ.set (symVar σ) hv
    | none => S.ρ
  { Ω := Ω', ρ := ρ' }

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

def updateWithHLLC (S : EnvState) (h : Hole) (w : Val) : Option EnvState := do
  let Ω' ← S.Ω.update h w
  let ρ' := match h.rootIdent? with
    | some id =>
      match Ω' id >>= evalVal Ω' S.ρ with
      | some hv => S.ρ.set (identToHLLC id) hv
      | none => S.ρ
    | none => S.ρ
  some { Ω := Ω', ρ := ρ' }

/-- Transition `S` to target LLBC# state `Ω'` while synchronizing `ρ_mid` with `Ω'`. -/
def stepTo (S : EnvState) (Ω' : State) (ρ_mid : HLLCEnv := S.ρ) : EnvState :=
  { Ω := Ω', ρ := ρ_mid.syncToState Ω' }

@[simp]
theorem Ω_stepTo (S : EnvState) (Ω' : State) (ρ_mid : HLLCEnv) :
    (S.stepTo Ω' ρ_mid).Ω = Ω' := rfl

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

theorem rhoWF_stepTo (S : EnvState) (Ω' : State) {ρ_mid : HLLCEnv}
    (hno_tmp : ρ_mid.NoTmpVars) :
    (S.stepTo Ω' ρ_mid).RhoWF where
  sym_bound _ hnot := HLLCEnv.sym_bound_syncToState ρ_mid Ω' hnot
  abs_bound _ hA := HLLCEnv.abs_bound_syncToState ρ_mid Ω' hA
  no_tmp := HLLCEnv.noTmpVars_syncToState hno_tmp Ω'

theorem rhoWF_stepTo_self (S : EnvState) (Ω' : State) (hwf : S.RhoWF) :
    (S.stepTo Ω' S.ρ).RhoWF :=
  S.rhoWF_stepTo Ω' hwf.no_tmp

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

end EnvState

end LeanDev.LLBCSharp
