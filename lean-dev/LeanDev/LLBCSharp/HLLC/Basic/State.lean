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
def progVar (x : Var) : Var := s!"v_{x}"

/-- HLLC variable name for an LLBC# unnamed return slot `_i`. -/
def anonVar (u : Unnamed) : Var := s!"_unnamed_{u}"

/-- HLLC variable name for a symbolic value `σ`. -/
def symVar (σ : SymId) : Var := s!"_sym_{σ}"

/-- HLLC variable name for the backward function closure of region abstraction `a`. -/
def backVar (a : AbsId) : Var := s!"_back_{a}"

/-- HLLC variable name for a locally-scoped temporary variable at index `idx`. -/
def tmpVar (idx : Nat) : Var := s!"_tmp_{idx}"

/-- Map an LLBC# `Ident` to its disambiguated HLLC variable name. -/
def identToHLLC : Ident → Var
  | .var x => progVar x
  | .unnamed u => anonVar u

theorem progVar_ne_anonVar (x : Var) (u : Unnamed) : progVar x ≠ anonVar u := by
  intro h
  have h0 := congrArg (fun s => s.toList.head?) h
  simp [progVar, anonVar, toString] at h0

theorem progVar_ne_symVar (x : Var) (σ : SymId) : progVar x ≠ symVar σ := by
  intro h
  have h0 := congrArg (fun s => s.toList.head?) h
  simp [progVar, symVar, toString] at h0

theorem progVar_ne_backVar (x : Var) (a : AbsId) : progVar x ≠ backVar a := by
  intro h
  have h0 := congrArg (fun s => s.toList.head?) h
  simp [progVar, backVar, toString] at h0

theorem progVar_ne_tmpVar (x : Var) (idx : Nat) : progVar x ≠ tmpVar idx := by
  intro h
  have h0 := congrArg (fun s => s.toList.head?) h
  simp [progVar, tmpVar, toString] at h0

theorem anonVar_ne_symVar (u : Unnamed) (σ : SymId) : anonVar u ≠ symVar σ := by
  intro h
  have h0 := congrArg (fun s => s.toList.drop 1 |>.head?) h
  simp [anonVar, symVar, toString] at h0

theorem anonVar_ne_backVar (u : Unnamed) (a : AbsId) : anonVar u ≠ backVar a := by
  intro h
  have h0 := congrArg (fun s => s.toList.drop 1 |>.head?) h
  simp [anonVar, backVar, toString] at h0

theorem anonVar_ne_tmpVar (u : Unnamed) (idx : Nat) : anonVar u ≠ tmpVar idx := by
  intro h
  have h0 := congrArg (fun s => s.toList.drop 1 |>.head?) h
  simp [anonVar, tmpVar, toString] at h0

theorem symVar_ne_backVar (σ : SymId) (a : AbsId) : symVar σ ≠ backVar a := by
  intro h
  have h0 := congrArg (fun s => s.toList.drop 1 |>.head?) h
  simp [symVar, backVar, toString] at h0

theorem symVar_ne_tmpVar (σ : SymId) (idx : Nat) : symVar σ ≠ tmpVar idx := by
  intro h
  have h0 := congrArg (fun s => s.toList.drop 1 |>.head?) h
  simp [symVar, tmpVar, toString] at h0

theorem backVar_ne_tmpVar (a : AbsId) (idx : Nat) : backVar a ≠ tmpVar idx := by
  intro h
  have h0 := congrArg (fun s => s.toList.drop 1 |>.head?) h
  simp [backVar, tmpVar, toString] at h0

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

/-! ## Active Mutable Loan & Borrow Arity Helpers -/

/-- Ordered list of active mutable loan IDs inside an LLBC# value. -/
def Val.activeLoansMut : Val → List Loan
  | .lit _ | .bot _ | .borrowShr _ | .borrowRes _ | .sym _ _ | .ignored _ => []
  | .left v _ | .right v _ | .borrowMut _ v | .loanShr _ v => v.activeLoansMut
  | .pair v₀ v₁ => v₀.activeLoansMut ++ v₁.activeLoansMut
  | .loanMut ℓ _ => [ℓ]

/-- Ordered list of active mutable borrow `(Loan, Val)` pairs inside an LLBC# value. -/
def Val.activeBorrowsMut : Val → List (Loan × Val)
  | .lit _ | .bot _ | .loanMut _ _ | .borrowShr _ | .borrowRes _ | .sym _ _ | .ignored _ => []
  | .left v _ | .right v _ | .loanShr _ v => v.activeBorrowsMut
  | .pair v₀ v₁ => v₀.activeBorrowsMut ++ v₁.activeBorrowsMut
  | .borrowMut ℓ v => [(ℓ, v)]

/-- Ordered list of active mutable loans in a region abstraction `A`. -/
def RegionAbs.loansMut (A : RegionAbs) : List Loan :=
  A.vals.flatMap Val.activeLoansMut

/-- Ordered list of active mutable borrows in a region abstraction `A`. -/
def RegionAbs.borrowsMut (A : RegionAbs) : List (Loan × Val) :=
  A.vals.flatMap Val.activeBorrowsMut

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

end HLLCEnv

/-! ## Value Interpretation (`evalVal`) -/

/-- Interpret an LLBC# literal as an HLLC literal. -/
def evalLit : Lit → LeanDev.LLBC.Lit
  | .bool b => .bool b
  | .int n => .int n
  | .unit => .unit

/-- Interpret an LLBC# value in state `(Ω, ρ)` as an `HLLC.Val`, chasing shared loans
and resolving symbolic values in `ρ`. -/
def evalVal (Ω : State) (ρ : HLLCEnv) : Val → Option HLLC.Val
  | .lit l => some (.lit (evalLit l))
  | .pair v₀ v₁ => do
    let w₀ ← evalVal Ω ρ v₀
    let w₁ ← evalVal Ω ρ v₁
    some (.pair w₀ w₁)
  | .left v _ => do
    let w ← evalVal Ω ρ v
    some (.inl w)
  | .right v _ => do
    let w ← evalVal Ω ρ v
    some (.inr w)
  | .borrowMut _ v => evalVal Ω ρ v
  | .loanShr _ v => evalVal Ω ρ v
  | .sym σ _ => ρ.lookup? (symVar σ)
  | .borrowShr _ℓ => none
  | .bot _ | .loanMut _ _ | .borrowRes _ | .ignored _ => none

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

/-- Bundled well-formedness invariant connecting `S.Ω` and `S.ρ`. -/
structure WF (S : EnvState) : Prop where
  /-- Every symbolic value `σ` occurring in `S.Ω` is bound in `S.ρ`. -/
  sym_bound : ∀ σ, ¬S.Ω.FreshSym σ → ∃ v, S.ρ.lookup? (symVar σ) = some v
  /-- Every region abstraction `A ∈ S.Ω.abs` has a backward closure bound at `backVar A.absId`. -/
  abs_bound : ∀ A ∈ S.Ω.abs, ∃ x body, S.ρ.lookup? (backVar A.absId) = some (.lam x body)
  /-- `S.ρ` never binds any `tmpVar`. -/
  no_tmp : S.ρ.NoTmpVars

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
