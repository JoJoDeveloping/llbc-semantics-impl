import LeanDev.LLBC.Extern
import LeanDev.Translation.Syntax
import LeanDev.LLBCSharp.Basic.Val
import LeanDev.LLBCSharp.Basic.RefinementBase

/-!
# Generic `LLBC#` AST, Parametric ADT Specs, `SizeEq`, and Instantiation (`Generic/Syntax.lean`)

Provides a self-contained generic syntax layer for polymorphic `LLBC` functions outside both
TCB `LLBC/*` and the existing monomorphic `LLBCSharp/{Basic,StateWF,IrisWP}` stack:

1. **Generic Types & Parametric ADT Specs**: `TyVar`, `TyParamDecl`, `GSizeExpr`, `GFlagExpr`,
   `GTyList`, `GAdtSpec`, `GTy` (with `.tvar α`), `GTy.ofLLBCTy`, and parametric wrappers
   `gCellSpec`, `gMutexSpec`, `gMutexGuardSpec`.
2. **Type Substitution & Predicates**: `TySubst`, `substGTy`, `substGTySym`, `GTy.isTvarFree`,
   `GTy.eqUpToRegions`, `GTy.sizeofGround`, `GTy.containsRegion`, `GTy.isCopyOf`,
   `GTy.hasBorrowsOf`, `GTy.allExplicitRegions`.
3. **Semantic Size Equivalence**: `SizeEq` and decidable `sizeEqBool` with soundness theorem
   `sizeEqBool_sound` and equivalence lemmas.
4. **Generic Programs & Monomorphization**: `GPlace`, `GOperand`, `GRval`, `GStmt`, `GFunSig`,
   `GFunDecl`, `GProg`, `instRegions`, `instOutlives`, `substGFunSig`, `substGFunDecl`.
5. **Valid Instantiations**: plain-`Prop` `ValidTySubst`, decidable `validTySubstBool`,
   `validTySubstBool_sound`, and substitution lemmas (`substGTy_ofLLBCTy`,
   `sizeof_substGTy_of_isTvarFree`, `instRegions_nodup`).
-/

namespace LeanDev.LLBCSharp.Generic

/-! ## Section 1: Generic Type Parameters, Parametric `GAdtSpec`, & `GTy` -/

/-- Type variable identifier (`α ∈ TyVar`). -/
abbrev TyVar := Nat

/-- Syntactic declaration of a generic type parameter with optional implicit region,
    trait/borrow bounds, and region outlives bounds (`T : 'a`). -/
structure TyParamDecl where
  id : TyVar
  implicitRegion : Option LLBC.RegionVar := none
  isCopy : Bool := false
  isFreeze : Bool := false
  isSend : Bool := false
  isSync : Bool := false
  noBorrows : Bool := false
  outlivesRegions : List LLBC.RegionVar := []
  isStatic : Bool := false
  deriving DecidableEq, Repr, Inhabited

/-- Parametric size expression for `GAdtSpec.szMinusOne`, evaluated over the instantiated
    `LLBC.Ty.sizeof` values of an ADT's type arguments. -/
inductive GSizeExpr where
  | const (n : Nat)
  | arg (i : Nat)
  | add (a b : GSizeExpr)
  | subOne (a : GSizeExpr)
  deriving DecidableEq, Repr, Inhabited

/-- Evaluate a `GSizeExpr` against the list of type-argument cell sizes. -/
def GSizeExpr.eval (szs : List Nat) : GSizeExpr → Nat
  | .const n => n
  | .arg i => szs.getD i 0
  | .add a b => a.eval szs + b.eval szs
  | .subOne a => a.eval szs - 1

/-- Parametric trait-flag expression for `GAdtSpec`, evaluated over the `AdtFlags` of
    the instantiated type arguments. -/
inductive GFlagExpr where
  | const (b : Bool)
  | argCopy (i : Nat)
  | argFreeze (i : Nat)
  | argSend (i : Nat)
  | argSync (i : Nat)
  | and (a b : GFlagExpr)
  | or (a b : GFlagExpr)
  | not (a : GFlagExpr)
  deriving DecidableEq, Repr, Inhabited

/-- Default empty `AdtFlags` fallback used by out-of-bounds `GFlagExpr` argument lookups. -/
def defaultAdtFlags : LLBC.AdtFlags :=
  { isFreeze := false, isSend := false, isSync := false, isCopy := false }

/-- Evaluate a `GFlagExpr` against a list of per-argument `AdtFlags`. -/
def GFlagExpr.eval (fs : List LLBC.AdtFlags) : GFlagExpr → Bool
  | .const b => b
  | .argCopy i => (fs.getD i defaultAdtFlags).isCopy
  | .argFreeze i => (fs.getD i defaultAdtFlags).isFreeze
  | .argSend i => (fs.getD i defaultAdtFlags).isSend
  | .argSync i => (fs.getD i defaultAdtFlags).isSync
  | .and a b => a.eval fs && b.eval fs
  | .or a b => a.eval fs || b.eval fs
  | .not a => !a.eval fs

mutual
/-- List of generic type arguments carried by a `GAdtSpec`. -/
inductive GTyList where
  | nil
  | cons (hd : GTy) (tl : GTyList)
  deriving DecidableEq, Repr, Inhabited

/-- Parametric nominal ADT specification mirroring `LLBC.AdtSpec` outside TCB `LLBC/*`. -/
inductive GAdtSpec where
  | mk (name : LLBC.AdtName)
       (typeArgs : GTyList)
       (szMinusOne : GSizeExpr)
       (model : LLBC.ModelTy)
       (isFreeze : GFlagExpr)
       (isSend : GFlagExpr)
       (isSync : GFlagExpr)
       (isCopy : GFlagExpr := .const false)
       (regionArgs : List LLBC.RegionVar := [])
       (regionBackModels : List (Option LLBC.ModelTy) := [])
  deriving DecidableEq, Repr, Inhabited

/-- Generic `LLBC` types extended with type variables `.tvar α` and parametric `GAdtSpec`. -/
inductive GTy where
  | bool
  | int
  | unit
  | pair (τ₀ τ₁ : GTy)
  | sum (τ₀ τ₁ : GTy)
  | ref (ρ : LLBC.RegionVar) (τ : GTy)
  | refMut (ρ : LLBC.RegionVar) (τ : GTy)
  | rawPtr (τ : GTy)
  | unsafeCell (τ : GTy)
  | adt (s : GAdtSpec)
  | tvar (α : TyVar)
  deriving DecidableEq, Repr, Inhabited
end

/-- Leaf induction principle for `GTy` treating `.adt s` as a base case. -/
@[induction_eliminator]
theorem GTy.leaf_ind {motive : GTy → Prop}
    (bool : motive .bool)
    (int : motive .int)
    (unit : motive .unit)
    (pair : ∀ τ₀ τ₁, motive τ₀ → motive τ₁ → motive (.pair τ₀ τ₁))
    (sum : ∀ τ₀ τ₁, motive τ₀ → motive τ₁ → motive (.sum τ₀ τ₁))
    (ref : ∀ ρ τ, motive τ → motive (.ref ρ τ))
    (refMut : ∀ ρ τ, motive τ → motive (.refMut ρ τ))
    (rawPtr : ∀ τ, motive τ → motive (.rawPtr τ))
    (unsafeCell : ∀ τ, motive τ → motive (.unsafeCell τ))
    (adt : ∀ s, motive (.adt s))
    (tvar : ∀ α, motive (.tvar α)) :
    ∀ τ, motive τ :=
  @GTy.rec
    (motive_1 := fun _ => True)
    (motive_2 := fun _ => True)
    (motive_3 := motive)
    trivial
    (fun _ _ _ _ => trivial)
    (fun _ _ _ _ _ _ _ _ _ _ _ => trivial)
    bool int unit pair sum ref refMut rawPtr unsafeCell (fun s _ => adt s) tvar

namespace GTyList

/-- Convert a `List GTy` into a `GTyList`. -/
def ofList : List GTy → GTyList
  | [] => .nil
  | τ :: τs => .cons τ (ofList τs)

/-- Convert a `GTyList` into a `List GTy`. -/
def toList : GTyList → List GTy
  | .nil => []
  | .cons τ τs => τ :: toList τs

@[simp] theorem toList_ofList (τs : List GTy) : (ofList τs).toList = τs := by
  induction τs with
  | nil => rfl
  | cons _ _ ih => simp [ofList, toList, ih]

@[simp] theorem ofList_toList (τs : GTyList) : ofList τs.toList = τs := by
  match τs with
  | .nil => rfl
  | .cons _ tl => simp [toList, ofList, ofList_toList tl]

end GTyList

namespace GAdtSpec

def name : GAdtSpec → LLBC.AdtName
  | .mk n _ _ _ _ _ _ _ _ _ => n

def typeArgs : GAdtSpec → GTyList
  | .mk _ args _ _ _ _ _ _ _ _ => args

def szMinusOne : GAdtSpec → GSizeExpr
  | .mk _ _ sz _ _ _ _ _ _ _ => sz

def model : GAdtSpec → LLBC.ModelTy
  | .mk _ _ _ m _ _ _ _ _ _ => m

def isFreeze : GAdtSpec → GFlagExpr
  | .mk _ _ _ _ f _ _ _ _ _ => f

def isSend : GAdtSpec → GFlagExpr
  | .mk _ _ _ _ _ s _ _ _ _ => s

def isSync : GAdtSpec → GFlagExpr
  | .mk _ _ _ _ _ _ sy _ _ _ => sy

def isCopy : GAdtSpec → GFlagExpr
  | .mk _ _ _ _ _ _ _ cp _ _ => cp

def regionArgs : GAdtSpec → List LLBC.RegionVar
  | .mk _ _ _ _ _ _ _ _ rs _ => rs

def regionBackModels : GAdtSpec → List (Option LLBC.ModelTy)
  | .mk _ _ _ _ _ _ _ _ _ bms => bms

end GAdtSpec

mutual
/-- Embed a concrete `LLBC.TyList` into `GTyList`. -/
def GTyList.ofLLBCTyList : LLBC.TyList → GTyList
  | .nil => .nil
  | .cons τ τs => .cons (GTy.ofLLBCTy τ) (GTyList.ofLLBCTyList τs)

/-- Embed a concrete `LLBC.AdtSpec` into `GAdtSpec`. -/
def GAdtSpec.ofLLBCAdtSpec : LLBC.AdtSpec → GAdtSpec
  | .mk nm args szm1 m f rs bms =>
    .mk nm (GTyList.ofLLBCTyList args) (.const szm1) m
      (.const f.isFreeze) (.const f.isSend) (.const f.isSync) (.const f.isCopy) rs bms

/-- Embed a concrete `LLBC.Ty` into `GTy`. -/
def GTy.ofLLBCTy : LLBC.Ty → GTy
  | .bool => .bool
  | .int => .int
  | .unit => .unit
  | .pair τ₀ τ₁ => .pair (GTy.ofLLBCTy τ₀) (GTy.ofLLBCTy τ₁)
  | .sum τ₀ τ₁ => .sum (GTy.ofLLBCTy τ₀) (GTy.ofLLBCTy τ₁)
  | .ref ρ τ => .ref ρ (GTy.ofLLBCTy τ)
  | .refMut ρ τ => .refMut ρ (GTy.ofLLBCTy τ)
  | .rawPtr τ => .rawPtr (GTy.ofLLBCTy τ)
  | .unsafeCell τ => .unsafeCell (GTy.ofLLBCTy τ)
  | .adt s => .adt (GAdtSpec.ofLLBCAdtSpec s)
end

/-- Generic `GAdtSpec` for `Cell<τ>`, instantiating definitionally to `CellLib.cellSpec`. -/
def gCellSpec (τ : GTy) : GAdtSpec :=
  .mk "Cell" (.cons τ .nil) (.subOne (.arg 0)) .nat
    (.const false) (.argSend 0) (.const false)

/-- Generic `GAdtSpec` for `Mutex<τ>`, instantiating definitionally to `MutexGuardLib.mutexSpec`. -/
def gMutexSpec (τ : GTy) : GAdtSpec :=
  .mk "Mutex" (.cons τ .nil) (.arg 0) .nat
    (.const false) (.argSend 0) (.argSend 0)

/-- Generic `GAdtSpec` for `MutexGuard<'ρ, τ>`, instantiating definitionally to
    `MutexGuardLib.mutexGuardSpec`. -/
def gMutexGuardSpec (ρ : LLBC.RegionVar) (τ : GTy) : GAdtSpec :=
  .mk "MutexGuard" (.cons τ .nil) (.const 0) (.prod .nat .nat)
    (.const false) (.const false) (.argSync 0) (.const false) [ρ] [none]

/-! ## Section 2: Type-Level Substitution & Predicates -/

/-- Substitution mapping generic type variable IDs to concrete `LLBC.Ty`s. -/
abbrev TySubst := TyVar → LLBC.Ty

/-- Extract `LLBC.AdtFlags` from a concrete `LLBC.Ty`. -/
def llbcTyFlags (τ : LLBC.Ty) : LLBC.AdtFlags :=
  { isFreeze := τ.isFreeze, isSend := τ.isSend, isSync := τ.isSync, isCopy := τ.isCopy }

mutual
/-- Substitute `θ` into a `GTyList`, yielding a concrete `LLBC.TyList`. -/
def substGTyList (θ : TySubst) : GTyList → LLBC.TyList
  | .nil => .nil
  | .cons τ τs => .cons (substGTy θ τ) (substGTyList θ τs)

/-- Substitute `θ` into a `GAdtSpec`, yielding a concrete `LLBC.AdtSpec`. -/
def substGAdtSpec (θ : TySubst) : GAdtSpec → LLBC.AdtSpec
  | .mk nm args szm1 m fr se sy cp rs bms =>
    let cargs := substGTyList θ args
    let szs := cargs.toList.map LLBC.Ty.sizeof
    let fs := cargs.toList.map llbcTyFlags
    .mk nm cargs (szm1.eval szs) m
      { isFreeze := fr.eval fs, isSend := se.eval fs, isSync := sy.eval fs, isCopy := cp.eval fs }
      rs bms

/-- Substitute `θ` into a `GTy`, yielding a concrete `LLBC.Ty`. -/
def substGTy (θ : TySubst) : GTy → LLBC.Ty
  | .bool => .bool
  | .int => .int
  | .unit => .unit
  | .pair τ₀ τ₁ => .pair (substGTy θ τ₀) (substGTy θ τ₁)
  | .sum τ₀ τ₁ => .sum (substGTy θ τ₀) (substGTy θ τ₁)
  | .ref ρ τ => .ref ρ (substGTy θ τ)
  | .refMut ρ τ => .refMut ρ (substGTy θ τ)
  | .rawPtr τ => .rawPtr (substGTy θ τ)
  | .unsafeCell τ => .unsafeCell (substGTy θ τ)
  | .adt s => .adt (substGAdtSpec θ s)
  | .tvar α => θ α
end

/-- Symbolic type obtained by substituting `θ` into `τ` and lifting to `LLBCSharp.Ty`. -/
def substGTySym (θ : TySubst) (τ : GTy) : LLBCSharp.Ty :=
  LLBCSharp.toSymbolicTy (substGTy θ τ)

theorem substGTyList_toList (θ : TySubst) (args : GTyList) :
    (substGTyList θ args).toList = args.toList.map (substGTy θ) := by
  match args with
  | .nil => rfl
  | .cons τ τs => simp [substGTyList, LLBC.TyList.toList, GTyList.toList, substGTyList_toList θ τs]

mutual
@[simp] theorem substGTyList_ofLLBCTyList (θ : TySubst) :
    ∀ τs : LLBC.TyList, substGTyList θ (GTyList.ofLLBCTyList τs) = τs
  | .nil => rfl
  | .cons τ τs => by
    simp [GTyList.ofLLBCTyList, substGTyList, substGTy_ofLLBCTy θ τ, substGTyList_ofLLBCTyList θ τs]

@[simp] theorem substGAdtSpec_ofLLBCAdtSpec (θ : TySubst) :
    ∀ s : LLBC.AdtSpec, substGAdtSpec θ (GAdtSpec.ofLLBCAdtSpec s) = s
  | .mk nm args szm1 m ⟨fr, se, sy, cp⟩ rs bms => by
    simp [GAdtSpec.ofLLBCAdtSpec, substGAdtSpec, GSizeExpr.eval, GFlagExpr.eval,
      substGTyList_ofLLBCTyList θ args]

@[simp] theorem substGTy_ofLLBCTy (θ : TySubst) :
    ∀ τ : LLBC.Ty, substGTy θ (GTy.ofLLBCTy τ) = τ
  | .bool => rfl
  | .int => rfl
  | .unit => rfl
  | .pair τ₀ τ₁ => by simp [GTy.ofLLBCTy, substGTy, substGTy_ofLLBCTy θ τ₀, substGTy_ofLLBCTy θ τ₁]
  | .sum τ₀ τ₁ => by simp [GTy.ofLLBCTy, substGTy, substGTy_ofLLBCTy θ τ₀, substGTy_ofLLBCTy θ τ₁]
  | .ref ρ τ => by simp [GTy.ofLLBCTy, substGTy, substGTy_ofLLBCTy θ τ]
  | .refMut ρ τ => by simp [GTy.ofLLBCTy, substGTy, substGTy_ofLLBCTy θ τ]
  | .rawPtr τ => by simp [GTy.ofLLBCTy, substGTy, substGTy_ofLLBCTy θ τ]
  | .unsafeCell τ => by simp [GTy.ofLLBCTy, substGTy, substGTy_ofLLBCTy θ τ]
  | .adt s => by simp [GTy.ofLLBCTy, substGTy, substGAdtSpec_ofLLBCAdtSpec θ s]
end

mutual
/-- Whether `τs : GTyList` contains no `.tvar` occurrences. -/
def GTyList.isTvarFree : GTyList → Bool
  | .nil => true
  | .cons τ τs => τ.isTvarFree && τs.isTvarFree

/-- Whether `s : GAdtSpec` contains no `.tvar` occurrences. -/
def GAdtSpec.isTvarFree : GAdtSpec → Bool
  | .mk _ args _ _ _ _ _ _ _ _ => args.isTvarFree

/-- Whether `τ : GTy` contains no `.tvar` occurrences. -/
def GTy.isTvarFree : GTy → Bool
  | .bool | .int | .unit => true
  | .pair τ₀ τ₁ | .sum τ₀ τ₁ => τ₀.isTvarFree && τ₁.isTvarFree
  | .ref _ τ | .refMut _ τ | .rawPtr τ | .unsafeCell τ => τ.isTvarFree
  | .adt s => s.isTvarFree
  | .tvar _ => false
end

mutual
/-- Decidable structural equality up to region identifiers on `GTyList`. -/
def GTyList.eqUpToRegions : GTyList → GTyList → Bool
  | .nil, .nil => true
  | .cons τ₁ τs₁, .cons τ₂ τs₂ => τ₁.eqUpToRegions τ₂ && τs₁.eqUpToRegions τs₂
  | _, _ => false

/-- Decidable structural equality up to region identifiers on `GAdtSpec`. -/
def GAdtSpec.eqUpToRegions : GAdtSpec → GAdtSpec → Bool
  | .mk nm₁ args₁ sz₁ m₁ fr₁ se₁ sy₁ cp₁ rs₁ bms₁,
    .mk nm₂ args₂ sz₂ m₂ fr₂ se₂ sy₂ cp₂ rs₂ bms₂ =>
    nm₁ == nm₂ && args₁.eqUpToRegions args₂ && sz₁ == sz₂ && m₁ == m₂ &&
      fr₁ == fr₂ && se₁ == se₂ && sy₁ == sy₂ && cp₁ == cp₂ &&
      rs₁.length == rs₂.length && bms₁ == bms₂

/-- Decidable structural equality up to region identifiers on `GTy`. -/
def GTy.eqUpToRegions : GTy → GTy → Bool
  | .bool, .bool => true
  | .int, .int => true
  | .unit, .unit => true
  | .pair a₀ a₁, .pair b₀ b₁ | .sum a₀ a₁, .sum b₀ b₁ =>
    a₀.eqUpToRegions b₀ && a₁.eqUpToRegions b₁
  | .ref _ a, .ref _ b | .refMut _ a, .refMut _ b
  | .rawPtr a, .rawPtr b | .unsafeCell a, .unsafeCell b => a.eqUpToRegions b
  | .adt s₁, .adt s₂ => s₁.eqUpToRegions s₂
  | .tvar α, .tvar β => α == β
  | _, _ => false
end

mutual
/-- Ground cell size of `τs : GTyList` (meaningful when `isTvarFree = true`). -/
def GTyList.sizeofGroundList : GTyList → List Nat
  | .nil => []
  | .cons τ τs => τ.sizeofGround :: τs.sizeofGroundList

/-- Ground cell size of `s : GAdtSpec`. -/
def GAdtSpec.sizeofGround : GAdtSpec → Nat
  | .mk _ args szm1 _ _ _ _ _ _ _ => szm1.eval args.sizeofGroundList + 1

/-- Ground cell size of `τ : GTy` (meaningful when `isTvarFree = true`; defaults `.tvar` to `1`). -/
def GTy.sizeofGround : GTy → Nat
  | .bool | .int | .unit | .ref _ _ | .refMut _ _ | .rawPtr _ | .tvar _ => 1
  | .pair τ₀ τ₁ => τ₀.sizeofGround + τ₁.sizeofGround
  | .sum τ₀ τ₁ => 1 + max τ₀.sizeofGround τ₁.sizeofGround
  | .unsafeCell τ => τ.sizeofGround
  | .adt s => s.sizeofGround
end

mutual
/-- Whether explicit region `ρ` (or a type parameter's `implicitRegion`) appears in `τs`. -/
def GTyList.containsRegion (tps : List TyParamDecl) (ρ : LLBC.RegionVar) : GTyList → Bool
  | .nil => false
  | .cons τ τs => τ.containsRegion tps ρ || τs.containsRegion tps ρ

/-- Whether explicit region `ρ` (or a type parameter's `implicitRegion`) appears in `s`. -/
def GAdtSpec.containsRegion (tps : List TyParamDecl) (ρ : LLBC.RegionVar) : GAdtSpec → Bool
  | .mk _ args _ _ _ _ _ _ rs _ => rs.contains ρ || args.containsRegion tps ρ

/-- Whether region `ρ` appears in `τ : GTy` (with `.tvar α` checking `implicitRegion == some ρ`). -/
def GTy.containsRegion (tps : List TyParamDecl) (ρ : LLBC.RegionVar) : GTy → Bool
  | .bool | .int | .unit | .rawPtr _ => false
  | .pair τ₀ τ₁ | .sum τ₀ τ₁ => τ₀.containsRegion tps ρ || τ₁.containsRegion tps ρ
  | .ref ρ' τ | .refMut ρ' τ => (ρ == ρ') || τ.containsRegion tps ρ
  | .unsafeCell τ => τ.containsRegion tps ρ
  | .adt s => s.containsRegion tps ρ
  | .tvar α =>
    match tps.find? (·.id == α) with
    | some tp => tp.implicitRegion == some ρ
    | none => false
end

/-- Generic `isCopy` check parameterized by declared type-parameter bounds `tps`. -/
def GTy.isCopyOf (tps : List TyParamDecl) : GTy → Bool
  | .bool | .int | .unit | .ref _ _ | .rawPtr _ => true
  | .pair τ₀ τ₁ | .sum τ₀ τ₁ => τ₀.isCopyOf tps && τ₁.isCopyOf tps
  | .refMut _ _ | .unsafeCell _ | .adt _ => false
  | .tvar α =>
    match tps.find? (·.id == α) with
    | some tp => tp.isCopy
    | none => false

mutual
/-- Whether any type in `τs : GTyList` may contain borrows under `tps`. -/
def GTyList.hasBorrowsOf (tps : List TyParamDecl) : GTyList → Bool
  | .nil => false
  | .cons τ τs => τ.hasBorrowsOf tps || τs.hasBorrowsOf tps

/-- Whether `s : GAdtSpec` may contain borrows under `tps`. -/
def GAdtSpec.hasBorrowsOf (tps : List TyParamDecl) : GAdtSpec → Bool
  | .mk _ args _ _ _ _ _ _ rs _ => !rs.isEmpty || args.hasBorrowsOf tps

/-- Conservative `hasBorrows` check under `tps`: `.tvar α` is borrow-free only when
    `tps` declares `noBorrows = true` for `α`. -/
def GTy.hasBorrowsOf (tps : List TyParamDecl) : GTy → Bool
  | .bool | .int | .unit | .rawPtr _ => false
  | .pair τ₀ τ₁ | .sum τ₀ τ₁ => τ₀.hasBorrowsOf tps || τ₁.hasBorrowsOf tps
  | .ref _ _ | .refMut _ _ => true
  | .unsafeCell τ => τ.hasBorrowsOf tps
  | .adt s => s.hasBorrowsOf tps
  | .tvar α =>
    match tps.find? (·.id == α) with
    | some tp => !tp.noBorrows
    | none => true
end

mutual
/-- Collect all explicit region identifiers appearing in a `GTyList`. -/
def GTyList.allExplicitRegions : GTyList → List LLBC.RegionVar
  | .nil => []
  | .cons τ τs => τ.allExplicitRegions ++ τs.allExplicitRegions

/-- Collect all explicit region identifiers appearing in a `GAdtSpec`. -/
def GAdtSpec.allExplicitRegions : GAdtSpec → List LLBC.RegionVar
  | .mk _ args _ _ _ _ _ _ rs _ => rs ++ args.allExplicitRegions

/-- Collect all explicit region identifiers appearing in a `GTy`. -/
def GTy.allExplicitRegions : GTy → List LLBC.RegionVar
  | .bool | .int | .unit | .rawPtr _ | .tvar _ => []
  | .pair τ₀ τ₁ | .sum τ₀ τ₁ => τ₀.allExplicitRegions ++ τ₁.allExplicitRegions
  | .ref ρ τ | .refMut ρ τ => ρ :: τ.allExplicitRegions
  | .unsafeCell τ => τ.allExplicitRegions
  | .adt s => s.allExplicitRegions
end

mutual
/-- Collect all type variables appearing in `GTyList`. -/
def GTyList.typeVars : GTyList → List TyVar
  | .nil => []
  | .cons τ τs => τ.typeVars ++ τs.typeVars

/-- Collect all type variables appearing in `GAdtSpec`. -/
def GAdtSpec.typeVars : GAdtSpec → List TyVar
  | .mk _ args _ _ _ _ _ _ _ _ => args.typeVars

/-- Collect all type variables appearing in `GTy`. -/
def GTy.typeVars : GTy → List TyVar
  | .bool | .int | .unit => []
  | .pair τ₀ τ₁ | .sum τ₀ τ₁ => τ₀.typeVars ++ τ₁.typeVars
  | .ref _ τ | .refMut _ τ | .rawPtr τ | .unsafeCell τ => τ.typeVars
  | .adt s => s.typeVars
  | .tvar α => [α]
end

mutual
/-- Conservative `noRawPtrRegions` check on `GTyList` under `tps`. -/
def GTyList.noRawPtrRegionsOf (tps : List TyParamDecl) : GTyList → Bool
  | .nil => true
  | .cons τ τs => τ.noRawPtrRegionsOf tps && τs.noRawPtrRegionsOf tps

/-- Conservative `noRawPtrRegions` check on `GAdtSpec` under `tps`. -/
def GAdtSpec.noRawPtrRegionsOf (tps : List TyParamDecl) : GAdtSpec → Bool
  | .mk _ args _ _ _ _ _ _ _ _ => args.noRawPtrRegionsOf tps

/-- Conservative `noRawPtrRegions` check on `GTy` under `tps`. -/
def GTy.noRawPtrRegionsOf (tps : List TyParamDecl) : GTy → Bool
  | .bool | .int | .unit => true
  | .pair τ₀ τ₁ | .sum τ₀ τ₁ => τ₀.noRawPtrRegionsOf tps && τ₁.noRawPtrRegionsOf tps
  | .ref _ τ | .refMut _ τ | .unsafeCell τ => τ.noRawPtrRegionsOf tps
  | .rawPtr τ => !τ.hasBorrowsOf tps && τ.noRawPtrRegionsOf tps
  | .adt s => s.noRawPtrRegionsOf tps
  | .tvar α => (tps.find? (·.id == α)).isSome
end

mutual
/-- Conservative `noRawPtrRegions` check on `GTyList` under `tps`. -/
def GTyList.noRawPtrRegionsGen (tps : List TyParamDecl) : GTyList → Bool
  | .nil => true
  | .cons τ τs => τ.noRawPtrRegionsGen tps && τs.noRawPtrRegionsGen tps

/-- Conservative `noRawPtrRegions` check on `GAdtSpec` under `tps`. -/
def GAdtSpec.noRawPtrRegionsGen (tps : List TyParamDecl) : GAdtSpec → Bool
  | .mk _ args _ _ _ _ _ _ _ _ => args.noRawPtrRegionsGen tps

/-- Conservative `noRawPtrRegions` check on `GTy` under `tps`
    (when `tps = []`, `.tvar _` returns `true` while `.rawPtr (.tvar _)` is still rejected). -/
def GTy.noRawPtrRegionsGen (tps : List TyParamDecl) : GTy → Bool
  | .bool | .int | .unit => true
  | .pair τ₀ τ₁ | .sum τ₀ τ₁ => τ₀.noRawPtrRegionsGen tps && τ₁.noRawPtrRegionsGen tps
  | .ref _ τ | .refMut _ τ | .unsafeCell τ => τ.noRawPtrRegionsGen tps
  | .rawPtr τ => !τ.hasBorrowsOf tps && τ.noRawPtrRegionsGen tps
  | .adt s => s.noRawPtrRegionsGen tps
  | .tvar α => if tps.isEmpty then true else (tps.find? (·.id == α)).isSome
end

mutual
/-- Check that every type variable appearing in `GTyList` is declared in `tps`. -/
def GTyList.tvarIn (tps : List TyParamDecl) : GTyList → Bool
  | .nil => true
  | .cons τ τs => τ.tvarIn tps && τs.tvarIn tps

/-- Check that every type variable appearing in `GAdtSpec` is declared in `tps`. -/
def GAdtSpec.tvarIn (tps : List TyParamDecl) : GAdtSpec → Bool
  | .mk _ args _ _ _ _ _ _ _ _ => args.tvarIn tps

/-- Check that every type variable appearing in `GTy` is declared in `tps`. -/
def GTy.tvarIn (tps : List TyParamDecl) : GTy → Bool
  | .bool | .int | .unit => true
  | .pair τ₀ τ₁ | .sum τ₀ τ₁ => τ₀.tvarIn tps && τ₁.tvarIn tps
  | .ref _ τ | .refMut _ τ | .rawPtr τ | .unsafeCell τ => τ.tvarIn tps
  | .adt s => s.tvarIn tps
  | .tvar α => tps.any (fun tp => tp.id == α)
end

mutual
/-- Conservative check for whether any type in `GTyList` could mention `staticRegion`. -/
def GTyList.mayContainStaticOf (tps : List TyParamDecl) : GTyList → Bool
  | .nil => false
  | .cons τ τs => τ.mayContainStaticOf tps || τs.mayContainStaticOf tps

/-- Conservative check for whether `GAdtSpec` could mention `staticRegion`. -/
def GAdtSpec.mayContainStaticOf (tps : List TyParamDecl) : GAdtSpec → Bool
  | .mk _ args _ _ _ _ _ _ rs _ => rs.contains LLBCSharp.staticRegion || args.mayContainStaticOf tps

/-- Conservative check for whether `substGTySym θ τ` could contain `staticRegion`
    (either explicitly, on unbound `.tvar α`, or via a borrow-capable `tp.isStatic = true`
    type parameter). -/
def GTy.mayContainStaticOf (tps : List TyParamDecl) : GTy → Bool
  | .bool | .int | .unit | .rawPtr _ => false
  | .pair τ₀ τ₁ | .sum τ₀ τ₁ => τ₀.mayContainStaticOf tps || τ₁.mayContainStaticOf tps
  | .ref ρ τ | .refMut ρ τ => (ρ == LLBCSharp.staticRegion) || τ.mayContainStaticOf tps
  | .unsafeCell τ => τ.mayContainStaticOf tps
  | .adt s => s.mayContainStaticOf tps
  | .tvar α =>
    match tps.find? (·.id == α) with
    | some tp => tp.isStatic && !tp.noBorrows
    | none => true
end

abbrev GTyList.mayContainStatic := GTyList.mayContainStaticOf
abbrev GAdtSpec.mayContainStatic := GAdtSpec.mayContainStaticOf
abbrev GTy.mayContainStatic := GTy.mayContainStaticOf

/-- Generic flat-pointee `'static` shape check on `GTy` under declared type-parameter bounds `tps`
    (mirroring `LLBCSharp.Ty.staticShapeOk`):
    returns `true` on `.bool | .int | .unit | .rawPtr _`, requires
    `!τ.hasBorrowsOf tps && τ.noRawPtrRegionsGen tps` directly under `&'static τ` / `&'static mut τ`,
    forbids potentially `'static`-containing types inside `.sum`, `.adt`, `.unsafeCell`, and
    non-`'static` `.ref` / `.refMut`, and requires `.tvar α` to be declared in `tps`. -/
def GTy.staticShapeOkOf (tps : List TyParamDecl) : GTy → Bool
  | .bool | .int | .unit | .rawPtr _ => true
  | .pair τ₀ τ₁ => τ₀.staticShapeOkOf tps && τ₁.staticShapeOkOf tps
  | .sum τ₀ τ₁ =>
      !τ₀.mayContainStaticOf tps && !τ₁.mayContainStaticOf tps &&
      τ₀.staticShapeOkOf tps && τ₁.staticShapeOkOf tps
  | .ref ρ τ | .refMut ρ τ =>
      if ρ == LLBCSharp.staticRegion then !τ.hasBorrowsOf tps && τ.noRawPtrRegionsGen tps
      else !τ.mayContainStaticOf tps && τ.staticShapeOkOf tps
  | .unsafeCell τ => !τ.mayContainStaticOf tps && τ.staticShapeOkOf tps
  | .adt s => !s.mayContainStaticOf tps
  | .tvar α => (tps.find? (·.id == α)).isSome

abbrev GTy.staticShapeOkGen := GTy.staticShapeOkOf

mutual
/-- Conservative check for whether any type in `GTyList` may contain non-`'static` mutable borrows under `tps`. -/
def GTyList.hasNonStaticMutBorrowsGen (tps : List TyParamDecl) : GTyList → Bool
  | .nil => false
  | .cons τ τs => τ.hasNonStaticMutBorrowsGen tps || τs.hasNonStaticMutBorrowsGen tps

/-- Conservative check for whether `GAdtSpec` may contain non-`'static` mutable borrows under `tps`. -/
def GAdtSpec.hasNonStaticMutBorrowsGen (tps : List TyParamDecl) : GAdtSpec → Bool
  | .mk _ args _ _ _ _ _ _ rs bms =>
    ((List.range rs.length).any fun idx =>
      match rs[idx]?, bms[idx]? with
      | some ρ, some (some _) => ρ != LLBCSharp.staticRegion
      | _, _ => false) ||
    args.hasNonStaticMutBorrowsGen tps

/-- Conservative `hasNonStaticMutBorrows` check on `GTy` under `tps`:
    `.refMut staticRegion τ` only checks `τ.hasNonStaticMutBorrowsGen tps`, and `.tvar α`
    has no non-`'static` mutable borrows when `tp.noBorrows || tp.isStatic`. -/
def GTy.hasNonStaticMutBorrowsGen (tps : List TyParamDecl) : GTy → Bool
  | .bool | .int | .unit | .rawPtr _ => false
  | .pair τ₀ τ₁ | .sum τ₀ τ₁ => τ₀.hasNonStaticMutBorrowsGen tps || τ₁.hasNonStaticMutBorrowsGen tps
  | .ref _ τ | .unsafeCell τ => τ.hasNonStaticMutBorrowsGen tps
  | .refMut ρ τ => (ρ != LLBCSharp.staticRegion) || τ.hasNonStaticMutBorrowsGen tps
  | .adt s => s.hasNonStaticMutBorrowsGen tps
  | .tvar α =>
    match tps.find? (·.id == α) with
    | some tp => !(tp.noBorrows || tp.isStatic)
    | none => true
end

alias GTy.hasNonStaticMutBorrowsOf := GTy.hasNonStaticMutBorrowsGen

/-! ## Section 3: Semantic `SizeEq` and Decidable `sizeEqBool` -/

/-- Semantic size equality across all type substitutions `θ : TySubst`. -/
def SizeEq (τ₁ τ₂ : GTy) : Prop :=
  ∀ θ : TySubst, (substGTy θ τ₁).sizeof = (substGTy θ τ₂).sizeof

theorem sizeEq_refl (τ : GTy) : SizeEq τ τ := fun _ => rfl

theorem sizeEq_symm {τ₁ τ₂ : GTy} (h : SizeEq τ₁ τ₂) : SizeEq τ₂ τ₁ :=
  fun θ => (h θ).symm

theorem sizeEq_trans {τ₁ τ₂ τ₃ : GTy} (h₁ : SizeEq τ₁ τ₂) (h₂ : SizeEq τ₂ τ₃) : SizeEq τ₁ τ₃ :=
  fun θ => (h₁ θ).trans (h₂ θ)

theorem sizeof_substGTySym_eq_of_sizeEq {τ₁ τ₂ : GTy} (h : SizeEq τ₁ τ₂) (θ : TySubst) :
    (substGTySym θ τ₁).sizeof = (substGTySym θ τ₂).sizeof := by
  simp only [substGTySym, LLBCSharp.toSymbolicTy_sizeof]
  exact h θ

mutual
theorem substGTyList_isTvarFree_eq (θ₁ θ₂ : TySubst) :
    ∀ {args : GTyList}, args.isTvarFree = true →
      substGTyList θ₁ args = substGTyList θ₂ args
  | .nil, _ => rfl
  | .cons a tl, ha => by
    simp only [GTyList.isTvarFree, Bool.and_eq_true] at ha
    simp [substGTyList, substGTy_isTvarFree_eq θ₁ θ₂ ha.1, substGTyList_isTvarFree_eq θ₁ θ₂ ha.2]

theorem substGTy_isTvarFree_eq (θ₁ θ₂ : TySubst) :
    ∀ {τ : GTy}, τ.isTvarFree = true → substGTy θ₁ τ = substGTy θ₂ τ
  | .bool, _ | .int, _ | .unit, _ => rfl
  | .pair τ₀ τ₁, hfree | .sum τ₀ τ₁, hfree => by
    simp only [GTy.isTvarFree, Bool.and_eq_true] at hfree
    simp [substGTy, substGTy_isTvarFree_eq θ₁ θ₂ hfree.1, substGTy_isTvarFree_eq θ₁ θ₂ hfree.2]
  | .ref _ τ, hfree | .refMut _ τ, hfree | .rawPtr τ, hfree | .unsafeCell τ, hfree => by
    dsimp only [GTy.isTvarFree] at hfree
    exact congrArg _ (substGTy_isTvarFree_eq θ₁ θ₂ hfree)
  | .tvar _, hfree => by simp [GTy.isTvarFree] at hfree
  | .adt s, hfree => by
    rcases s with ⟨nm, args, szm1, m, fr, se, sy, cp, rs, bms⟩
    dsimp only [GTy.isTvarFree, GAdtSpec.isTvarFree] at hfree
    simp [substGTy, substGAdtSpec, substGTyList_isTvarFree_eq θ₁ θ₂ hfree]
end

mutual
theorem sizeof_substGTyList_of_isTvarFree (θ : TySubst) :
    ∀ {args : GTyList}, args.isTvarFree = true →
      (substGTyList θ args).toList.map LLBC.Ty.sizeof = args.sizeofGroundList
  | .nil, _ => rfl
  | .cons τ τs, hfree => by
    simp only [GTyList.isTvarFree, Bool.and_eq_true] at hfree
    simp [substGTyList, LLBC.TyList.toList, GTyList.sizeofGroundList,
      sizeof_substGTy_of_isTvarFree θ hfree.1, sizeof_substGTyList_of_isTvarFree θ hfree.2]

theorem sizeof_substGAdtSpec_of_isTvarFree (θ : TySubst) :
    ∀ {s : GAdtSpec}, s.isTvarFree = true →
      (substGAdtSpec θ s).sizeof = s.sizeofGround
  | .mk nm args szm1 m fr se sy cp rs bms, hfree => by
    dsimp only [GAdtSpec.isTvarFree] at hfree
    simp [substGAdtSpec, LLBC.AdtSpec.sizeof, GAdtSpec.sizeofGround,
      sizeof_substGTyList_of_isTvarFree θ hfree]

theorem sizeof_substGTy_of_isTvarFree (θ : TySubst) :
    ∀ {τ : GTy}, τ.isTvarFree = true → (substGTy θ τ).sizeof = τ.sizeofGround
  | .bool, _ | .int, _ | .unit, _ | .ref _ _, _ | .refMut _ _, _ | .rawPtr _, _ => rfl
  | .pair τ₀ τ₁, hfree => by
    simp only [GTy.isTvarFree, Bool.and_eq_true] at hfree
    simp [substGTy, LLBC.Ty.sizeof, GTy.sizeofGround,
      sizeof_substGTy_of_isTvarFree θ hfree.1, sizeof_substGTy_of_isTvarFree θ hfree.2]
  | .sum τ₀ τ₁, hfree => by
    simp only [GTy.isTvarFree, Bool.and_eq_true] at hfree
    simp [substGTy, LLBC.Ty.sizeof, GTy.sizeofGround,
      sizeof_substGTy_of_isTvarFree θ hfree.1, sizeof_substGTy_of_isTvarFree θ hfree.2]
  | .unsafeCell τ, hfree => by
    dsimp only [GTy.isTvarFree] at hfree
    simp [substGTy, LLBC.Ty.sizeof, GTy.sizeofGround, sizeof_substGTy_of_isTvarFree θ hfree]
  | .adt s, hfree => by
    simp [substGTy, LLBC.Ty.sizeof, GTy.sizeofGround, sizeof_substGAdtSpec_of_isTvarFree θ hfree]
  | .tvar _, hfree => by simp [GTy.isTvarFree] at hfree
end

private theorem llbcTyFlags_eq_of_eqUpToRegions :
    ∀ {τ₁ τ₂ : LLBC.Ty}, LLBC.Ty.EqUpToRegions τ₁ τ₂ →
      τ₁.sizeof = τ₂.sizeof ∧ llbcTyFlags τ₁ = llbcTyFlags τ₂
  | _, _, .bool | _, _, .int | _, _, .unit => ⟨rfl, rfl⟩
  | _, _, .pair h₀ h₁ => by
    obtain ⟨hs0, hf0⟩ := llbcTyFlags_eq_of_eqUpToRegions h₀
    obtain ⟨hs1, hf1⟩ := llbcTyFlags_eq_of_eqUpToRegions h₁
    simp only [llbcTyFlags, LLBC.AdtFlags.mk.injEq] at hf0 hf1 ⊢
    rcases hf0 with ⟨hf0a, hf0b, hf0c, hf0d⟩
    rcases hf1 with ⟨hf1a, hf1b, hf1c, hf1d⟩
    exact ⟨by simp [LLBC.Ty.sizeof, hs0, hs1],
      by simp [LLBC.Ty.isFreeze, hf0a, hf1a],
      by simp [LLBC.Ty.isSend, hf0b, hf1b],
      by simp [LLBC.Ty.isSync, hf0c, hf1c],
      by simp [LLBC.Ty.isCopy, hf0d, hf1d]⟩
  | _, _, .sum h₀ h₁ => by
    obtain ⟨hs0, hf0⟩ := llbcTyFlags_eq_of_eqUpToRegions h₀
    obtain ⟨hs1, hf1⟩ := llbcTyFlags_eq_of_eqUpToRegions h₁
    simp only [llbcTyFlags, LLBC.AdtFlags.mk.injEq] at hf0 hf1 ⊢
    rcases hf0 with ⟨hf0a, hf0b, hf0c, hf0d⟩
    rcases hf1 with ⟨hf1a, hf1b, hf1c, hf1d⟩
    exact ⟨by simp [LLBC.Ty.sizeof, hs0, hs1],
      by simp [LLBC.Ty.isFreeze, hf0a, hf1a],
      by simp [LLBC.Ty.isSend, hf0b, hf1b],
      by simp [LLBC.Ty.isSync, hf0c, hf1c],
      by simp [LLBC.Ty.isCopy, hf0d, hf1d]⟩
  | _, _, .ref _ _ h => by
    obtain ⟨_, hf⟩ := llbcTyFlags_eq_of_eqUpToRegions h
    simp only [llbcTyFlags, LLBC.AdtFlags.mk.injEq] at hf ⊢
    rcases hf with ⟨_, _, hfc, _⟩
    exact ⟨rfl, rfl, by simp [LLBC.Ty.isSend, hfc], by simp [LLBC.Ty.isSync, hfc], rfl⟩
  | _, _, .refMut _ _ h => by
    obtain ⟨_, hf⟩ := llbcTyFlags_eq_of_eqUpToRegions h
    simp only [llbcTyFlags, LLBC.AdtFlags.mk.injEq] at hf ⊢
    rcases hf with ⟨_, hfb, hfc, _⟩
    exact ⟨rfl, rfl, by simp [LLBC.Ty.isSend, hfb], by simp [LLBC.Ty.isSync, hfc], rfl⟩
  | _, _, .rawPtr _ => by
    exact ⟨rfl, rfl⟩
  | _, _, .unsafeCell h => by
    obtain ⟨hs, hf⟩ := llbcTyFlags_eq_of_eqUpToRegions h
    simp only [llbcTyFlags, LLBC.AdtFlags.mk.injEq] at hf ⊢
    rcases hf with ⟨_, hfb, hfc, _⟩
    exact ⟨hs, rfl, by simp [LLBC.Ty.isSend, hfb], by simp [LLBC.Ty.isSync], rfl⟩
  | _, _, .adt (.mk _ _) => ⟨rfl, rfl⟩

mutual
private theorem eqUpToRegions_substGTyList (θ : TySubst) :
    ∀ {args₁ args₂ : GTyList}, args₁.eqUpToRegions args₂ = true →
      LLBC.TyList.EqUpToRegions (substGTyList θ args₁) (substGTyList θ args₂)
  | .nil, .nil, _ => .nil
  | .cons τ₁ τs₁, .cons τ₂ τs₂, h => by
    simp only [GTyList.eqUpToRegions, Bool.and_eq_true] at h
    exact .cons (eqUpToRegions_substGTy θ h.1) (eqUpToRegions_substGTyList θ h.2)
  | .nil, .cons _ _, h | .cons _ _, .nil, h => by simp [GTyList.eqUpToRegions] at h

private theorem eqUpToRegions_substGAdtSpec (θ : TySubst) :
    ∀ {s₁ s₂ : GAdtSpec}, s₁.eqUpToRegions s₂ = true →
      LLBC.AdtSpec.EqUpToRegions (substGAdtSpec θ s₁) (substGAdtSpec θ s₂)
  | .mk nm₁ args₁ sz₁ m₁ fr₁ se₁ sy₁ cp₁ rs₁ bms₁,
    .mk nm₂ args₂ sz₂ m₂ fr₂ se₂ sy₂ cp₂ rs₂ bms₂, h => by
    simp only [GAdtSpec.eqUpToRegions, Bool.and_eq_true, beq_iff_eq] at h
    rcases h with ⟨⟨⟨⟨⟨⟨⟨⟨⟨rfl, hargs⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, hrs⟩, rfl⟩
    have hlist := eqUpToRegions_substGTyList θ hargs
    have hmap : ∀ {l₁ l₂ : LLBC.TyList}, LLBC.TyList.EqUpToRegions l₁ l₂ →
        l₁.toList.map LLBC.Ty.sizeof = l₂.toList.map LLBC.Ty.sizeof ∧
        l₁.toList.map llbcTyFlags = l₂.toList.map llbcTyFlags := by
      let rec go : ∀ {l₁ l₂ : LLBC.TyList}, LLBC.TyList.EqUpToRegions l₁ l₂ →
          l₁.toList.map LLBC.Ty.sizeof = l₂.toList.map LLBC.Ty.sizeof ∧
          l₁.toList.map llbcTyFlags = l₂.toList.map llbcTyFlags
        | _, _, .nil => ⟨rfl, rfl⟩
        | _, _, .cons hhd htl => by
          obtain ⟨hsz, hfl⟩ := llbcTyFlags_eq_of_eqUpToRegions hhd
          have ih := go htl
          simp [LLBC.TyList.toList, hsz, hfl, ih.1, ih.2]
      exact @go
    obtain ⟨hsz, hfl⟩ := hmap hlist
    simp only [substGAdtSpec, hsz, hfl]
    exact .mk hrs hlist

private theorem eqUpToRegions_substGTy (θ : TySubst) :
    ∀ {τ₁ τ₂ : GTy}, τ₁.eqUpToRegions τ₂ = true →
      LLBC.Ty.EqUpToRegions (substGTy θ τ₁) (substGTy θ τ₂)
  | .bool, .bool, _ => .bool
  | .int, .int, _ => .int
  | .unit, .unit, _ => .unit
  | .pair a₀ a₁, .pair b₀ b₁, h => by
    simp only [GTy.eqUpToRegions, Bool.and_eq_true] at h
    exact .pair (eqUpToRegions_substGTy θ h.1) (eqUpToRegions_substGTy θ h.2)
  | .sum a₀ a₁, .sum b₀ b₁, h => by
    simp only [GTy.eqUpToRegions, Bool.and_eq_true] at h
    exact .sum (eqUpToRegions_substGTy θ h.1) (eqUpToRegions_substGTy θ h.2)
  | .ref ρ a, .ref ρ' b, h => .ref ρ ρ' (eqUpToRegions_substGTy θ h)
  | .refMut ρ a, .refMut ρ' b, h => .refMut ρ ρ' (eqUpToRegions_substGTy θ h)
  | .rawPtr a, .rawPtr b, h => .rawPtr (eqUpToRegions_substGTy θ h)
  | .unsafeCell a, .unsafeCell b, h => .unsafeCell (eqUpToRegions_substGTy θ h)
  | .adt s₁, .adt s₂, h => .adt (eqUpToRegions_substGAdtSpec θ h)
  | .tvar α, .tvar β, h => by
    simp only [GTy.eqUpToRegions, beq_iff_eq] at h
    subst h
    exact LLBC.Ty.EqUpToRegions.refl _
  | .bool, .int, h | .bool, .unit, h | .bool, .pair _ _, h | .bool, .sum _ _, h
  | .bool, .ref _ _, h | .bool, .refMut _ _, h | .bool, .rawPtr _, h
  | .bool, .unsafeCell _, h | .bool, .adt _, h | .bool, .tvar _, h
  | .int, .bool, h | .int, .unit, h | .int, .pair _ _, h | .int, .sum _ _, h
  | .int, .ref _ _, h | .int, .refMut _ _, h | .int, .rawPtr _, h
  | .int, .unsafeCell _, h | .int, .adt _, h | .int, .tvar _, h
  | .unit, .bool, h | .unit, .int, h | .unit, .pair _ _, h | .unit, .sum _ _, h
  | .unit, .ref _ _, h | .unit, .refMut _ _, h | .unit, .rawPtr _, h
  | .unit, .unsafeCell _, h | .unit, .adt _, h | .unit, .tvar _, h
  | .pair _ _, .bool, h | .pair _ _, .int, h | .pair _ _, .unit, h | .pair _ _, .sum _ _, h
  | .pair _ _, .ref _ _, h | .pair _ _, .refMut _ _, h | .pair _ _, .rawPtr _, h
  | .pair _ _, .unsafeCell _, h | .pair _ _, .adt _, h | .pair _ _, .tvar _, h
  | .sum _ _, .bool, h | .sum _ _, .int, h | .sum _ _, .unit, h | .sum _ _, .pair _ _, h
  | .sum _ _, .ref _ _, h | .sum _ _, .refMut _ _, h | .sum _ _, .rawPtr _, h
  | .sum _ _, .unsafeCell _, h | .sum _ _, .adt _, h | .sum _ _, .tvar _, h
  | .ref _ _, .bool, h | .ref _ _, .int, h | .ref _ _, .unit, h | .ref _ _, .pair _ _, h
  | .ref _ _, .sum _ _, h | .ref _ _, .refMut _ _, h | .ref _ _, .rawPtr _, h
  | .ref _ _, .unsafeCell _, h | .ref _ _, .adt _, h | .ref _ _, .tvar _, h
  | .refMut _ _, .bool, h | .refMut _ _, .int, h | .refMut _ _, .unit, h | .refMut _ _, .pair _ _, h
  | .refMut _ _, .sum _ _, h | .refMut _ _, .ref _ _, h | .refMut _ _, .rawPtr _, h
  | .refMut _ _, .unsafeCell _, h | .refMut _ _, .adt _, h | .refMut _ _, .tvar _, h
  | .rawPtr _, .bool, h | .rawPtr _, .int, h | .rawPtr _, .unit, h | .rawPtr _, .pair _ _, h
  | .rawPtr _, .sum _ _, h | .rawPtr _, .ref _ _, h | .rawPtr _, .refMut _ _, h
  | .rawPtr _, .unsafeCell _, h | .rawPtr _, .adt _, h | .rawPtr _, .tvar _, h
  | .unsafeCell _, .bool, h | .unsafeCell _, .int, h | .unsafeCell _, .unit, h | .unsafeCell _, .pair _ _, h
  | .unsafeCell _, .sum _ _, h | .unsafeCell _, .ref _ _, h | .unsafeCell _, .refMut _ _, h
  | .unsafeCell _, .rawPtr _, h | .unsafeCell _, .adt _, h | .unsafeCell _, .tvar _, h
  | .adt _, .bool, h | .adt _, .int, h | .adt _, .unit, h | .adt _, .pair _ _, h
  | .adt _, .sum _ _, h | .adt _, .ref _ _, h | .adt _, .refMut _ _, h
  | .adt _, .rawPtr _, h | .adt _, .unsafeCell _, h | .adt _, .tvar _, h
  | .tvar _, .bool, h | .tvar _, .int, h | .tvar _, .unit, h | .tvar _, .pair _ _, h
  | .tvar _, .sum _ _, h | .tvar _, .ref _ _, h | .tvar _, .refMut _ _, h
  | .tvar _, .rawPtr _, h | .tvar _, .unsafeCell _, h | .tvar _, .adt _, h => by
    simp [GTy.eqUpToRegions] at h
end

theorem sizeEq_of_eqUpToRegions {τ₁ τ₂ : GTy} (h : τ₁.eqUpToRegions τ₂ = true) : SizeEq τ₁ τ₂ :=
  fun θ => (llbcTyFlags_eq_of_eqUpToRegions (eqUpToRegions_substGTy θ h)).1

/-- Strip outer `.unsafeCell` wrappers (`sizeof` is invariant under `.unsafeCell`). -/
def GTy.unwrapUnsafeCell : GTy → GTy
  | .unsafeCell τ => τ.unwrapUnsafeCell
  | τ => τ

theorem sizeof_substGTy_unwrapUnsafeCell (θ : TySubst) (τ : GTy) :
    (substGTy θ τ.unwrapUnsafeCell).sizeof = (substGTy θ τ).sizeof := by
  induction τ with
  | unsafeCell τ ih => simpa [GTy.unwrapUnsafeCell, substGTy, LLBC.Ty.sizeof] using ih
  | _ => rfl

/-- Whether a `GTy` is a guaranteed 1-cell primitive or pointer/reference shape. -/
def GTy.isOneCell : GTy → Bool
  | .bool | .int | .unit | .ref _ _ | .refMut _ _ | .rawPtr _ => true
  | _ => false

theorem sizeof_substGTy_of_isOneCell (θ : TySubst) {τ : GTy} (h : τ.isOneCell = true) :
    (substGTy θ τ).sizeof = 1 := by
  cases τ <;> simp_all [GTy.isOneCell, substGTy, LLBC.Ty.sizeof]

private theorem sizeOf_unwrapUnsafeCell_le (t : GTy) : sizeOf t.unwrapUnsafeCell ≤ sizeOf t := by
  induction t with
  | unsafeCell t ih =>
    dsimp [GTy.unwrapUnsafeCell]
    simp_wf; omega
  | _ => exact Nat.le_refl _

private theorem sizeOf_adt_typeArgs_lt (s : GAdtSpec) : sizeOf s.typeArgs < sizeOf (GTy.adt s) := by
  rcases s with ⟨_, _, _, _, _, _, _, _, _, _⟩
  dsimp [GAdtSpec.typeArgs]
  simp only [GTy.adt.sizeOf_spec, GAdtSpec.mk.sizeOf_spec]
  omega

private theorem sizeOf_lt_of_unwrap_pair_fst {τ a b : GTy} (h : τ.unwrapUnsafeCell = .pair a b) :
    sizeOf a < sizeOf τ := by
  have h0 := sizeOf_unwrapUnsafeCell_le τ; rw [h] at h0; simp only [GTy.pair.sizeOf_spec] at h0; omega

private theorem sizeOf_lt_of_unwrap_pair_snd {τ a b : GTy} (h : τ.unwrapUnsafeCell = .pair a b) :
    sizeOf b < sizeOf τ := by
  have h0 := sizeOf_unwrapUnsafeCell_le τ; rw [h] at h0; simp only [GTy.pair.sizeOf_spec] at h0; omega

private theorem sizeOf_lt_of_unwrap_sum_fst {τ a b : GTy} (h : τ.unwrapUnsafeCell = .sum a b) :
    sizeOf a < sizeOf τ := by
  have h0 := sizeOf_unwrapUnsafeCell_le τ; rw [h] at h0; simp only [GTy.sum.sizeOf_spec] at h0; omega

private theorem sizeOf_lt_of_unwrap_sum_snd {τ a b : GTy} (h : τ.unwrapUnsafeCell = .sum a b) :
    sizeOf b < sizeOf τ := by
  have h0 := sizeOf_unwrapUnsafeCell_le τ; rw [h] at h0; simp only [GTy.sum.sizeOf_spec] at h0; omega

private theorem sizeOf_lt_of_unwrap_adt {τ : GTy} {s : GAdtSpec} (h : τ.unwrapUnsafeCell = .adt s) :
    sizeOf s.typeArgs < sizeOf τ := by
  have h0 := sizeOf_unwrapUnsafeCell_le τ; have h1 := sizeOf_adt_typeArgs_lt s; rw [h] at h0; omega

/-- Joint structural checker for `sizeEqBool` and `sizeEqBoolList`. -/
def sizeEqBoolAux : Sum (GTy × GTy) (GTyList × GTyList) → Bool
  | .inr (.nil, .nil) => true
  | .inr (.cons τ₁ τs₁, .cons τ₂ τs₂) =>
    sizeEqBoolAux (.inl (τ₁, τ₂)) && sizeEqBoolAux (.inr (τs₁, τs₂))
  | .inr (_, _) => false
  | .inl (τ₁, τ₂) =>
    if τ₁.eqUpToRegions τ₂ then true
    else if τ₁.isTvarFree && τ₂.isTvarFree then τ₁.sizeofGround == τ₂.sizeofGround
    else
      if τ₁.unwrapUnsafeCell.isOneCell && τ₂.unwrapUnsafeCell.isOneCell then true
      else
        match _hu₁ : τ₁.unwrapUnsafeCell, τ₂.unwrapUnsafeCell with
        | .pair a₀ a₁, .pair b₀ b₁ | .sum a₀ a₁, .sum b₀ b₁ =>
          sizeEqBoolAux (.inl (a₀, b₀)) && sizeEqBoolAux (.inl (a₁, b₁))
        | .adt s₁, .adt s₂ =>
          s₁.szMinusOne == s₂.szMinusOne && sizeEqBoolAux (.inr (s₁.typeArgs, s₂.typeArgs))
        | .tvar α, .tvar β => α == β
        | _, _ => false
termination_by x => match x with | .inl (τ₁, _) => sizeOf τ₁ | .inr (xs, _) => sizeOf xs
decreasing_by
  all_goals simp_wf
  all_goals first
    | omega
    | exact sizeOf_lt_of_unwrap_pair_fst (by assumption)
    | exact sizeOf_lt_of_unwrap_pair_snd (by assumption)
    | exact sizeOf_lt_of_unwrap_sum_fst (by assumption)
    | exact sizeOf_lt_of_unwrap_sum_snd (by assumption)
    | exact sizeOf_lt_of_unwrap_adt (by assumption)

/-- Decidable sound check for `SizeEq τ₁ τ₂` (handles region-invariant equality, ground size
    coercions, `.unsafeCell` unwrapping, `.pair`/`.sum`, and matching `.adt` specs). -/
def sizeEqBool (τ₁ τ₂ : GTy) : Bool := sizeEqBoolAux (.inl (τ₁, τ₂))

/-- Pointwise `sizeEqBool` on `GTyList`. -/
def sizeEqBoolList (xs ys : GTyList) : Bool := sizeEqBoolAux (.inr (xs, ys))

theorem sizeEqBoolAux_sound : ∀ x : Sum (GTy × GTy) (GTyList × GTyList),
    sizeEqBoolAux x = true →
    match x with
    | .inl (τ₁, τ₂) => SizeEq τ₁ τ₂
    | .inr (xs, ys) => ∀ θ : TySubst,
        (substGTyList θ xs).toList.map LLBC.Ty.sizeof =
        (substGTyList θ ys).toList.map LLBC.Ty.sizeof
  | .inr (.nil, .nil), _ => fun _ => rfl
  | .inr (.cons x xs, .cons y ys), h => fun θ => by
    unfold sizeEqBoolAux at h
    simp only [Bool.and_eq_true] at h
    have hx := sizeEqBoolAux_sound (.inl (x, y)) h.1 θ
    have hxs := sizeEqBoolAux_sound (.inr (xs, ys)) h.2 θ
    simp only [substGTyList, LLBC.TyList.toList, List.map_cons, hx, hxs]
  | .inr (.nil, .cons _ _), h | .inr (.cons _ _, .nil), h => by
    simp [sizeEqBoolAux] at h
  | .inl (τ₁, τ₂), h => by
    intro θ
    unfold sizeEqBoolAux at h
    by_cases heq : τ₁.eqUpToRegions τ₂ = true
    · exact sizeEq_of_eqUpToRegions heq θ
    · simp only [heq, Bool.false_eq_true, ↓reduceIte] at h
      by_cases hfree : (τ₁.isTvarFree && τ₂.isTvarFree) = true
      · simp only [hfree, ↓reduceIte, beq_iff_eq] at h
        simp only [Bool.and_eq_true] at hfree
        rw [sizeof_substGTy_of_isTvarFree θ hfree.1, sizeof_substGTy_of_isTvarFree θ hfree.2, h]
      · simp only [hfree, Bool.false_eq_true, ↓reduceIte] at h
        rw [← sizeof_substGTy_unwrapUnsafeCell θ τ₁, ← sizeof_substGTy_unwrapUnsafeCell θ τ₂]
        by_cases hone : (τ₁.unwrapUnsafeCell.isOneCell && τ₂.unwrapUnsafeCell.isOneCell) = true
        · simp only [Bool.and_eq_true] at hone
          rw [sizeof_substGTy_of_isOneCell θ hone.1, sizeof_substGTy_of_isOneCell θ hone.2]
        · simp only [hone, Bool.false_eq_true, ↓reduceIte] at h
          split at h
          · rename_i a₀ a₁ b₀ b₁ hu₁ hu₂
            rw [hu₁, hu₂]
            simp only [Bool.and_eq_true] at h
            have h₀ := sizeEqBoolAux_sound (.inl (a₀, b₀)) h.1 θ
            have h₁ := sizeEqBoolAux_sound (.inl (a₁, b₁)) h.2 θ
            simp [substGTy, LLBC.Ty.sizeof, h₀, h₁]
          · rename_i a₀ a₁ b₀ b₁ hu₁ hu₂
            rw [hu₁, hu₂]
            simp only [Bool.and_eq_true] at h
            have h₀ := sizeEqBoolAux_sound (.inl (a₀, b₀)) h.1 θ
            have h₁ := sizeEqBoolAux_sound (.inl (a₁, b₁)) h.2 θ
            simp [substGTy, LLBC.Ty.sizeof, h₀, h₁]
          · rename_i s₁ s₂ hu₁ hu₂
            rw [hu₁, hu₂]
            simp only [Bool.and_eq_true, beq_iff_eq] at h
            have hargs := sizeEqBoolAux_sound (.inr (s₁.typeArgs, s₂.typeArgs)) h.2 θ
            rcases s₁ with ⟨nm₁, args₁, sz₁, m₁, fr₁, se₁, sy₁, cp₁, rs₁, bms₁⟩
            rcases s₂ with ⟨nm₂, args₂, sz₂, m₂, fr₂, se₂, sy₂, cp₂, rs₂, bms₂⟩
            dsimp only [GAdtSpec.szMinusOne, GAdtSpec.typeArgs] at h hargs
            simp [substGTy, substGAdtSpec, LLBC.Ty.sizeof, LLBC.AdtSpec.sizeof, h.1, hargs]
          · rename_i α β hu₁ hu₂
            rw [hu₁, hu₂]
            simp only [beq_iff_eq] at h
            subst h; rfl
          · cases h
termination_by x => match x with | .inl (τ₁, _) => sizeOf τ₁ | .inr (xs, _) => sizeOf xs
decreasing_by
  all_goals simp_wf
  all_goals first
    | omega
    | exact sizeOf_lt_of_unwrap_pair_fst (by assumption)
    | exact sizeOf_lt_of_unwrap_pair_snd (by assumption)
    | exact sizeOf_lt_of_unwrap_sum_fst (by assumption)
    | exact sizeOf_lt_of_unwrap_sum_snd (by assumption)
    | exact sizeOf_lt_of_unwrap_adt (by assumption)

theorem sizeEqBool_sound {τ₁ τ₂ : GTy} (h : sizeEqBool τ₁ τ₂ = true) : SizeEq τ₁ τ₂ :=
  sizeEqBoolAux_sound (.inl (τ₁, τ₂)) h

theorem sizeEqBoolList_sound {xs ys : GTyList} (h : sizeEqBoolList xs ys = true) :
    ∀ θ : TySubst, (substGTyList θ xs).toList.map LLBC.Ty.sizeof =
      (substGTyList θ ys).toList.map LLBC.Ty.sizeof :=
  sizeEqBoolAux_sound (.inr (xs, ys)) h

/-! ## Section 4: Generic Places, Operands, Rvalues, Statements, & Declarations -/

/-- Generic place (`p ::= x : GTy | *p | p.f`). -/
inductive GPlace where
  | var (x : LLBC.Var) (τ : GTy := .int)
  | deref (p : GPlace)
  | proj (p : GPlace) (f : LLBC.Field)
  deriving DecidableEq, Repr, Inhabited

/-- Pointee type of a `GTy`. -/
def GTy.derefTy : GTy → GTy
  | .ref _ τ | .refMut _ τ | .rawPtr τ | .unsafeCell τ => τ
  | τ => τ

/-- Field type of a pair or sum `GTy`. -/
def GTy.projTy : GTy → LLBC.Field → GTy
  | .pair τ₀ _, .fst => τ₀
  | .pair _ τ₁, .snd => τ₁
  | .sum τ₀ _, .left => τ₀
  | .sum _ τ₁, .right => τ₁
  | τ, _ => τ

/-- Generic type of a `GPlace`. -/
def GPlace.ty : GPlace → GTy
  | .var _ τ => τ
  | .deref p => p.ty.derefTy
  | .proj p f => p.ty.projTy f

/-- Generic operand. -/
inductive GOperand where
  | move (p : GPlace)
  | copy (p : GPlace)
  | lit (l : LLBC.Lit)
  | left (op : GOperand) (τ₁ : GTy := .unit)
  | right (op : GOperand) (τ₀ : GTy := .unit)
  | pair (op₀ op₁ : GOperand)
  deriving DecidableEq, Repr, Inhabited

/-- Generic rvalue. -/
inductive GRval where
  | op (o : GOperand)
  | unop (uop : LLBC.UnOp) (o : GOperand)
  | binop (bop : LLBC.BinOp) (o₀ o₁ : GOperand)
  | mutBorrow (p : GPlace)
  | sharedBorrow (p : GPlace)
  | reservedBorrow (p : GPlace)
  | rawPtr (p : GPlace)
  deriving DecidableEq, Repr, Inhabited

/-- Generic statement. -/
inductive GStmt where
  | skip
  | seq (s₀ s₁ : GStmt)
  | assign (p : GPlace) (rv : GRval)
  | ite (cond : GOperand) (s₀ s₁ : GStmt)
  | matchSum (p : GPlace) (s₀ s₁ : GStmt)
  | output (p : GPlace)
  | ret
  | panic
  | abort
  | loop (s : GStmt)
  | brk (i : Nat)
  | cont (i : Nat)
  | callUnwind (dest : GPlace) (fnName : LLBC.FunName) (args : List GOperand) (onUnwind : GStmt)
  deriving DecidableEq, Repr, Inhabited

/-- Alias for unwinding panic (`UnwindResume`). -/
@[match_pattern] abbrev GStmt.unwind : GStmt := .panic

/-- Generic function call statement with an explicit unwind-edge statement defaulting to `.panic`. -/
@[match_pattern] abbrev GStmt.call (dest : GPlace) (fnName : LLBC.FunName) (args : List GOperand)
    (onUnwind : GStmt := .panic) : GStmt :=
  .callUnwind dest fnName args onUnwind

/-- Generic function signature (for external/abstract generic declarations). -/
structure GFunSig where
  name : LLBC.FunName
  tyParams : List TyParamDecl := []
  regions : List LLBC.RegionVar := []
  params : List (LLBC.Var × GTy)
  retTy : GTy
  emitBack : Bool := false
  outlives : List (LLBC.RegionVar × LLBC.RegionVar) := []
  pureShrOk : Bool := true
  noUnwind : Bool := Bool.false
  deriving DecidableEq, Repr, Inhabited

/-- Generic function declaration with type parameters and generic body
    (residual borrow slots are inferred purely from the instantiated signature). -/
structure GFunDecl where
  name : LLBC.FunName
  tyParams : List TyParamDecl := []
  regions : List LLBC.RegionVar := []
  params : List (LLBC.Var × GTy)
  locals : List (LLBC.Var × GTy)
  retVar : LLBC.Var
  retTy : GTy
  body : GStmt
  outlives : List (LLBC.RegionVar × LLBC.RegionVar) := []
  deriving DecidableEq, Repr, Inhabited

/-- Conservative generic check for whether `gsig : GFunSig` has a non-`'static` mutable signature. -/
def GFunSig.hasNonStaticMutSignatureGen (gsig : GFunSig) : Bool :=
  gsig.emitBack ||
  gsig.params.any (fun (_, τ) => τ.hasNonStaticMutBorrowsGen gsig.tyParams) ||
  gsig.retTy.hasNonStaticMutBorrowsGen gsig.tyParams

/-- Conservative generic check for whether `gfd : GFunDecl` has a non-`'static` mutable signature. -/
def GFunDecl.hasNonStaticMutSignatureGen (gfd : GFunDecl) : Bool :=
  gfd.params.any (fun (_, τ) => τ.hasNonStaticMutBorrowsGen gfd.tyParams) ||
  gfd.retTy.hasNonStaticMutBorrowsGen gfd.tyParams

/-- Generic program (`List GFunDecl`). -/
abbrev GProg := List GFunDecl

/-- Look up a generic function declaration by name. -/
def GProg.findFun? (prog : GProg) (f : LLBC.FunName) : Option GFunDecl :=
  prog.find? (fun d => d.name == f)

/-- Check `GTy.staticShapeOkGen` on the root variable annotation of a `GPlace`. -/
def GPlace.staticShapeOkGen (tps : List TyParamDecl) : GPlace → Bool
  | .var _ τ => τ.staticShapeOkGen tps
  | .deref p | .proj p _ => p.staticShapeOkGen tps

abbrev GPlace.staticShapeOkOf := GPlace.staticShapeOkGen

/-- Check `GTy.staticShapeOkGen` on all type annotations inside a `GOperand`. -/
def GOperand.staticShapeOkGen (tps : List TyParamDecl) : GOperand → Bool
  | .move p | .copy p => p.staticShapeOkGen tps
  | .lit _ => true
  | .left op τ₁ => op.staticShapeOkGen tps && τ₁.staticShapeOkGen tps
  | .right op τ₀ => op.staticShapeOkGen tps && τ₀.staticShapeOkGen tps
  | .pair op₀ op₁ => op₀.staticShapeOkGen tps && op₁.staticShapeOkGen tps

abbrev GOperand.staticShapeOkOf := GOperand.staticShapeOkGen

/-- Check `GTy.staticShapeOkGen` on all type annotations inside a `GRval`. -/
def GRval.staticShapeOkGen (tps : List TyParamDecl) : GRval → Bool
  | .op o | .unop _ o => o.staticShapeOkGen tps
  | .binop _ o₀ o₁ => o₀.staticShapeOkGen tps && o₁.staticShapeOkGen tps
  | .mutBorrow p | .sharedBorrow p | .reservedBorrow p | .rawPtr p => p.staticShapeOkGen tps

abbrev GRval.staticShapeOkOf := GRval.staticShapeOkGen

/-- Conservative syntactic check for whether a generic statement `s` may unwind under `fnMayUnwind`. -/
def GStmt.mayUnwindWith (fnMayUnwind : LLBC.FunName → Bool) : GStmt → Bool
  | .skip | .assign _ _ | .output _ | .ret | .abort | .brk _ | .cont _ => Bool.false
  | .panic => Bool.true
  | .seq s₀ s₁ | .ite _ s₀ s₁ | .matchSum _ s₀ s₁ =>
    s₀.mayUnwindWith fnMayUnwind || s₁.mayUnwindWith fnMayUnwind
  | .loop s => s.mayUnwindWith fnMayUnwind
  | .call _ fnName _ onUnwind =>
    fnMayUnwind fnName && onUnwind.mayUnwindWith fnMayUnwind

/-- One monotone fixpoint step of `GProg.mayUnwindGen`. -/
def gProgMayUnwindStep (gprog : GProg) (gexterns : List GFunSig)
    (cur : LLBC.FunName → Bool) (fn : LLBC.FunName) : Bool :=
  match gprog.find? (·.name == fn) with
  | some gfd => gfd.body.mayUnwindWith cur
  | none =>
    match gexterns.find? (·.name == fn) with
    | some sig => !sig.noUnwind
    | none => Bool.true

/-- Bounded fixpoint iteration for `GProg.mayUnwindGen`. -/
def gProgMayUnwindIter (gprog : GProg) (gexterns : List GFunSig) :
    Nat → (LLBC.FunName → Bool)
  | 0 => fun fn =>
    match gprog.find? (·.name == fn) with
    | some _ => Bool.false
    | none =>
      match gexterns.find? (·.name == fn) with
      | some sig => !sig.noUnwind
      | none => Bool.true
  | k + 1 => gProgMayUnwindStep gprog gexterns (gProgMayUnwindIter gprog gexterns k)

/-- Syntactic conservative check for whether `fn` may unwind in `(gprog, gexterns)`. -/
def GProg.mayUnwindGen (gprog : GProg) (gexterns : List GFunSig) (fn : LLBC.FunName) : Bool :=
  gProgMayUnwindIter gprog gexterns gprog.length fn

/-- Check `GTy.staticShapeOkGen` recursively on all type annotations in a `GStmt`. -/
def GStmt.staticShapeOkGen (tps : List TyParamDecl) : GStmt → Bool
  | .skip | .ret | .panic | .abort | .brk _ | .cont _ => true
  | .seq s₀ s₁ => s₀.staticShapeOkGen tps && s₁.staticShapeOkGen tps
  | .assign p rv => p.staticShapeOkGen tps && rv.staticShapeOkGen tps
  | .ite cond s₀ s₁ => cond.staticShapeOkGen tps && s₀.staticShapeOkGen tps && s₁.staticShapeOkGen tps
  | .matchSum p s₀ s₁ => p.staticShapeOkGen tps && s₀.staticShapeOkGen tps && s₁.staticShapeOkGen tps
  | .output p => p.staticShapeOkGen tps
  | .loop s => s.staticShapeOkGen tps
  | .call dest _ args onUnwind =>
    dest.staticShapeOkGen tps && args.all (GOperand.staticShapeOkGen tps) &&
      onUnwind.staticShapeOkGen tps

abbrev GStmt.staticShapeOkOf := GStmt.staticShapeOkGen

/-- Whether `p` never dereferences or projects directly through a `.tvar` place. -/
def GPlace.noDerefProjTvar : GPlace → Bool
  | .var _ _ => true
  | .deref p | .proj p _ =>
    p.noDerefProjTvar && match p.ty with | .tvar _ => false | _ => true

/-- Substitute `θ` into a `GPlace`. -/
def substGPlace (θ : TySubst) : GPlace → LLBC.Place
  | .var x τ => .var x (substGTy θ τ)
  | .deref p => .deref (substGPlace θ p)
  | .proj p f => .proj (substGPlace θ p) f

theorem substGPlace_ty (θ : TySubst) {p : GPlace} (hp : p.noDerefProjTvar = true) :
    (substGPlace θ p).ty = substGTy θ p.ty := by
  induction p with
  | var _ _ => rfl
  | deref p ih =>
    simp only [GPlace.noDerefProjTvar, Bool.and_eq_true] at hp
    simp only [substGPlace, LLBC.Place.ty, GPlace.ty, ih hp.1]
    cases hpt : p.ty <;> simp_all [GTy.derefTy, substGTy, LLBC.Ty.derefTy]
  | proj p f ih =>
    simp only [GPlace.noDerefProjTvar, Bool.and_eq_true] at hp
    simp only [substGPlace, LLBC.Place.ty, GPlace.ty, ih hp.1]
    cases hpt : p.ty <;> cases f <;> simp_all [GTy.projTy, substGTy, LLBC.Ty.projTy]

/-- Substitute `θ` into a `GOperand`. -/
def substGOperand (θ : TySubst) : GOperand → LLBC.Operand
  | .move p => .move (substGPlace θ p)
  | .copy p => .copy (substGPlace θ p)
  | .lit l => .lit l
  | .left op τ₁ => .left (substGOperand θ op) (substGTy θ τ₁)
  | .right op τ₀ => .right (substGOperand θ op) (substGTy θ τ₀)
  | .pair o₀ o₁ => .pair (substGOperand θ o₀) (substGOperand θ o₁)

/-- Substitute `θ` into a `GRval`. -/
def substGRval (θ : TySubst) : GRval → LLBC.Rval
  | .op o => .op (substGOperand θ o)
  | .unop uop o => .unop uop (substGOperand θ o)
  | .binop bop o₀ o₁ => .binop bop (substGOperand θ o₀) (substGOperand θ o₁)
  | .mutBorrow p => .mutBorrow (substGPlace θ p)
  | .sharedBorrow p => .sharedBorrow (substGPlace θ p)
  | .reservedBorrow p => .reservedBorrow (substGPlace θ p)
  | .rawPtr p => .rawPtr (substGPlace θ p)

/-- Substitute `θ` into a `GStmt`. -/
def substGStmt (θ : TySubst) : GStmt → LLBC.Stmt
  | .skip => .skip
  | .seq s₀ s₁ => .seq (substGStmt θ s₀) (substGStmt θ s₁)
  | .assign p rv => .assign (substGPlace θ p) (substGRval θ rv)
  | .ite c s₀ s₁ => .ite (substGOperand θ c) (substGStmt θ s₀) (substGStmt θ s₁)
  | .matchSum p s₀ s₁ => .matchSum (substGPlace θ p) (substGStmt θ s₀) (substGStmt θ s₁)
  | .output p => .output (substGPlace θ p)
  | .ret => .ret
  | .panic => .panic
  | .abort => .abort
  | .loop s => .loop (substGStmt θ s)
  | .brk i => .brk i
  | .cont i => .cont i
  | .call dest fnName args onUnwind =>
    .call (substGPlace θ dest) fnName (args.map (substGOperand θ)) (substGStmt θ onUnwind)

/-- Deduplicate region list against `seen`, preserving order of first occurrence. -/
def dedupRegionsAux (seen : List LLBC.RegionVar) : List LLBC.RegionVar → List LLBC.RegionVar
  | [] => []
  | r :: rs => if seen.contains r then dedupRegionsAux seen rs else r :: dedupRegionsAux (r :: seen) rs

theorem mem_dedupRegionsAux {seen xs : List LLBC.RegionVar} {r : LLBC.RegionVar} :
    r ∈ dedupRegionsAux seen xs ↔ r ∈ xs ∧ r ∉ seen := by
  induction xs generalizing seen with
  | nil => simp [dedupRegionsAux]
  | cons a rest ih =>
    simp only [dedupRegionsAux]
    by_cases hseen : seen.contains a
    · have hmem : a ∈ seen := List.contains_iff_mem.mp hseen
      simp only [hseen, ↓reduceIte, ih, List.mem_cons]
      exact ⟨fun ⟨h1, h2⟩ => ⟨Or.inr h1, h2⟩, fun ⟨h1, h2⟩ =>
        ⟨h1.elim (fun ha => absurd (ha ▸ hmem) h2) id, h2⟩⟩
    · have hnmem : a ∉ seen := fun h => hseen (List.contains_iff_mem.mpr h)
      simp only [hseen, Bool.false_eq_true, ↓reduceIte]
      constructor
      · intro hmem
        rcases List.mem_cons.mp hmem with rfl | htail
        · exact ⟨List.mem_cons_self, hnmem⟩
        · obtain ⟨h1, h2⟩ := ih.mp htail
          exact ⟨List.mem_cons_of_mem _ h1, fun hs => h2 (List.mem_cons_of_mem _ hs)⟩
      · rintro ⟨h1, h2⟩
        rcases List.mem_cons.mp h1 with rfl | htail
        · exact List.mem_cons_self
        · by_cases hne : r = a
          · exact hne ▸ List.mem_cons_self
          · exact List.mem_cons_of_mem _ (ih.mpr ⟨htail, fun hs =>
              (List.mem_cons.mp hs).elim hne h2⟩)

theorem nodup_dedupRegionsAux (seen xs : List LLBC.RegionVar) :
    (dedupRegionsAux seen xs).Nodup := by
  induction xs generalizing seen with
  | nil => exact List.nodup_nil
  | cons a rest ih =>
    simp only [dedupRegionsAux]
    by_cases hseen : seen.contains a
    · simp only [hseen, ↓reduceIte]; exact ih seen
    · simp only [hseen, Bool.false_eq_true, ↓reduceIte, List.nodup_cons]
      exact ⟨fun hm => (mem_dedupRegionsAux.mp hm).2 List.mem_cons_self, ih (a :: seen)⟩

/-- Instantiate function regions: preserves `baseRegions` order and appends deduplicated
    fresh non-`'static` regions introduced by `(LLBCSharp.toSymbolicTy (θ tp.id)).nonStaticRegions`. -/
def instRegions (tps : List TyParamDecl) (baseRegions : List LLBC.RegionVar) (θ : TySubst) :
    List LLBC.RegionVar :=
  let extra := tps.flatMap (fun tp => (LLBCSharp.toSymbolicTy (θ tp.id)).nonStaticRegions)
  baseRegions ++ dedupRegionsAux baseRegions extra

theorem instRegions_nodup {tps : List TyParamDecl} {baseRegions : List LLBC.RegionVar}
    (θ : TySubst) (hnd : baseRegions.Nodup) :
    (instRegions tps baseRegions θ).Nodup := by
  unfold instRegions
  refine List.nodup_append.mpr ⟨hnd, nodup_dedupRegionsAux baseRegions _, fun r₁ hr₁ r₂ hr₂ heq => ?_⟩
  exact (mem_dedupRegionsAux.mp hr₂).2 (heq ▸ hr₁)

private theorem nodup_append_eraseDups_aux {α : Type _} :
    ∀ {xs ys : List α}, xs.Nodup → ys.Nodup → (∀ a ∈ xs, a ∉ ys) → (xs ++ ys).Nodup
  | [], _, _, hy, _ => hy
  | x :: xs, ys, hx, hy, hdisj => by
    rw [List.nodup_cons] at hx
    rw [List.cons_append, List.nodup_cons]
    exact ⟨fun hm => (List.mem_append.mp hm).elim hx.1 (hdisj x List.mem_cons_self),
      nodup_append_eraseDups_aux hx.2 hy (fun a ha => hdisj a (List.mem_cons_of_mem _ ha))⟩

private theorem nodup_reverse_eraseDups_aux {α : Type _} :
    ∀ {xs : List α}, xs.Nodup → xs.reverse.Nodup
  | [], _ => .nil
  | x :: xs, h => by
    rw [List.nodup_cons] at h
    rw [List.reverse_cons]
    exact nodup_append_eraseDups_aux (nodup_reverse_eraseDups_aux h.2)
      (List.nodup_cons.mpr ⟨List.not_mem_nil, .nil⟩)
      (fun a ha hax => h.1 (by simp only [List.mem_singleton] at hax; subst hax; simpa using ha))

private theorem nodup_eraseDupsBy_loop_aux {α : Type _} [BEq α] (r : α → α → Bool) [LawfulBEq α]
    (h_eq : ∀ x y, r x y = (x == y)) (xs acc : List α) (hacc : acc.Nodup) :
    (List.eraseDupsBy.loop r xs acc).Nodup := by
  induction xs generalizing acc with
  | nil =>
    dsimp only [List.eraseDupsBy.loop]
    exact nodup_reverse_eraseDups_aux hacc
  | cons x xs ih =>
    simp only [List.eraseDupsBy.loop]
    split
    · exact ih acc hacc
    · rename_i hnot
      refine ih (x :: acc) (List.nodup_cons.mpr ⟨fun hmem => ?_, hacc⟩)
      have htrue : (acc.any fun y => r x y) = true :=
        List.any_eq_true.mpr ⟨x, hmem, by rw [h_eq]; exact beq_self_eq_true x⟩
      rw [htrue] at hnot
      exact Bool.noConfusion hnot

/-- Shared `Nodup` preservation lemma for `List.eraseDups`. -/
theorem nodup_eraseDups {α : Type _} [BEq α] [LawfulBEq α] (xs : List α) :
    xs.eraseDups.Nodup :=
  nodup_eraseDupsBy_loop_aux (· == ·) (fun _ _ => rfl) xs [] .nil

/-- `List.eraseDups` is the identity on any already-`Nodup` list. -/
theorem eraseDups_eq_self_of_nodup {α : Type _} [BEq α] [LawfulBEq α] :
    ∀ {xs : List α}, xs.Nodup → xs.eraseDups = xs
  | [], _ => rfl
  | x :: xs, hnd => by
    rw [List.nodup_cons] at hnd
    rw [List.eraseDups_cons]
    have hflt : xs.filter (fun b => !b == x) = xs := by
      rw [List.filter_eq_self]
      intro b hb
      have hne : b ≠ x := fun h => hnd.1 (h ▸ hb)
      simp [hne]
    rw [hflt, eraseDups_eq_self_of_nodup hnd.2]

theorem dedupRegionsAux_congr :
    ∀ {xs s₁ s₂ : List LLBC.RegionVar},
      (∀ z ∈ xs, s₁.contains z = s₂.contains z) →
      dedupRegionsAux s₁ xs = dedupRegionsAux s₂ xs
  | [], _, _, _ => rfl
  | x :: xs, s₁, s₂, h => by
    dsimp only [dedupRegionsAux]
    rw [h x List.mem_cons_self]
    cases hs : s₂.contains x
    · simp only [Bool.false_eq_true, ↓reduceIte]
      congr 1
      apply dedupRegionsAux_congr
      intro z hz
      apply Bool.eq_iff_iff.mpr
      simp only [List.contains_iff_mem, List.mem_cons]
      have hz' := Bool.eq_iff_iff.mp (h z (List.mem_cons_of_mem _ hz))
      simp only [List.contains_iff_mem] at hz'
      exact or_congr Iff.rfl hz'
    · simp only [↓reduceIte]
      exact dedupRegionsAux_congr (fun z hz => h z (List.mem_cons_of_mem _ hz))

theorem dedupRegionsAux_cons_not_mem (a : LLBC.RegionVar) (seen ys : List LLBC.RegionVar)
    (ha : a ∉ ys) :
    dedupRegionsAux (a :: seen) ys = dedupRegionsAux seen ys :=
  dedupRegionsAux_congr (fun z hz => by
    have hne : z ≠ a := fun h => ha (h ▸ hz)
    apply Bool.eq_iff_iff.mpr
    simp only [List.contains_iff_mem, List.mem_cons, hne, false_or])

theorem dedupRegionsAux_append_disj (seen xs ys : List LLBC.RegionVar)
    (hdisj : ∀ x ∈ xs, x ∉ ys) :
    dedupRegionsAux seen (xs ++ ys) = dedupRegionsAux seen xs ++ dedupRegionsAux seen ys := by
  induction xs generalizing seen with
  | nil => rfl
  | cons x xs ih =>
    have hx : x ∉ ys := hdisj x List.mem_cons_self
    have hdisj' : ∀ z ∈ xs, z ∉ ys := fun z hz => hdisj z (List.mem_cons_of_mem _ hz)
    simp only [List.cons_append, dedupRegionsAux]
    cases hcx : seen.contains x
    · simp only [Bool.false_eq_true, ↓reduceIte, List.cons_append]
      rw [ih (x :: seen) hdisj', dedupRegionsAux_cons_not_mem x seen ys hx]
    · simp only [↓reduceIte]
      exact ih seen hdisj'

theorem dedupRegionsAux_disj_seen (seen xs : List LLBC.RegionVar)
    (hdisj : ∀ x ∈ xs, x ∉ seen) :
    dedupRegionsAux seen xs = dedupRegionsAux [] xs :=
  dedupRegionsAux_congr (fun z hz => by
    have hz' : z ∉ seen := hdisj z hz
    apply Bool.eq_iff_iff.mpr
    simp only [List.contains_iff_mem, List.not_mem_nil, iff_false]
    exact hz')

private theorem any_beq_eq_contains_regionVar (x : LLBC.RegionVar) :
    ∀ (acc : List LLBC.RegionVar), (acc.any fun y => x == y) = acc.contains x
  | [] => rfl
  | a :: as => by
    have hcomm : (x == a) = (a == x) := by
      rw [Bool.eq_iff_iff, beq_iff_eq, beq_iff_eq]
      exact @eq_comm _ x a
    have hcont : (a :: as).contains x = ((a == x) || as.contains x) := by
      rw [Bool.eq_iff_iff, List.contains_iff_mem, List.mem_cons, Bool.or_eq_true, beq_iff_eq,
        List.contains_iff_mem]
      exact or_congr (@eq_comm _ x a) Iff.rfl
    dsimp only [List.any_cons]
    rw [hcomm, any_beq_eq_contains_regionVar x as, hcont]

theorem eraseDupsBy_loop_eq_dedupRegionsAux :
    ∀ (xs acc : List LLBC.RegionVar),
      List.eraseDupsBy.loop (· == ·) xs acc = acc.reverse ++ dedupRegionsAux acc xs
  | [], acc => by simp [List.eraseDupsBy.loop, dedupRegionsAux]
  | x :: xs, acc => by
    dsimp only [List.eraseDupsBy.loop, dedupRegionsAux]
    rw [any_beq_eq_contains_regionVar x acc]
    cases hc : acc.contains x
    · simp only [Bool.false_eq_true, ↓reduceIte]
      rw [eraseDupsBy_loop_eq_dedupRegionsAux xs (x :: acc), List.reverse_cons, List.append_assoc,
        List.singleton_append]
    · simp only [↓reduceIte]
      exact eraseDupsBy_loop_eq_dedupRegionsAux xs acc

theorem dedupRegionsAux_nil_eq_eraseDups (xs : List LLBC.RegionVar) :
    dedupRegionsAux [] xs = xs.eraseDups := by
  have h := eraseDupsBy_loop_eq_dedupRegionsAux xs []
  simpa [List.eraseDups, List.eraseDupsBy] using h.symm

/-- Instantiate outlives edges: combines `baseOutlives` with `(ρ_in, ρ_out)` for each
    unique non-`'static` region `ρ_in` inside `θ tp.id` and declared `ρ_out ∈ tp.outlivesRegions`. -/
def instOutlives (tps : List TyParamDecl) (baseOutlives : List (LLBC.RegionVar × LLBC.RegionVar))
    (θ : TySubst) : List (LLBC.RegionVar × LLBC.RegionVar) :=
  baseOutlives ++ tps.flatMap (fun tp =>
    (LLBCSharp.toSymbolicTy (θ tp.id)).nonStaticRegions.eraseDups.flatMap fun ρ_in =>
      tp.outlivesRegions.map fun ρ_out => (ρ_in, ρ_out))

theorem instRegions_eq_of_not_containsStatic {tps : List TyParamDecl}
    (baseRegions : List LLBC.RegionVar) (θ : TySubst)
    (hnc : ∀ tp ∈ tps, (LLBCSharp.toSymbolicTy (θ tp.id)).containsRegion LLBCSharp.staticRegion = false) :
    instRegions tps baseRegions θ =
      baseRegions ++ dedupRegionsAux baseRegions
        (tps.flatMap (fun tp => (LLBCSharp.toSymbolicTy (θ tp.id)).allRegions)) := by
  have hflat : tps.flatMap (fun tp => (LLBCSharp.toSymbolicTy (θ tp.id)).nonStaticRegions) =
      tps.flatMap (fun tp => (LLBCSharp.toSymbolicTy (θ tp.id)).allRegions) := by
    induction tps with
    | nil => rfl
    | cons tp rest ih =>
      simp [LLBCSharp.Ty.nonStaticRegions_eq_allRegions_of_false (hnc tp List.mem_cons_self),
        ih (fun t ht => hnc t (List.mem_cons_of_mem _ ht))]
  unfold instRegions
  dsimp only
  rw [hflat]

theorem instOutlives_eq_of_not_containsStatic {tps : List TyParamDecl}
    (baseOutlives : List (LLBC.RegionVar × LLBC.RegionVar)) (θ : TySubst)
    (hnc : ∀ tp ∈ tps, (LLBCSharp.toSymbolicTy (θ tp.id)).containsRegion LLBCSharp.staticRegion = false) :
    instOutlives tps baseOutlives θ =
      baseOutlives ++ tps.flatMap (fun tp =>
        (LLBCSharp.toSymbolicTy (θ tp.id)).allRegions.eraseDups.flatMap fun ρ_in =>
          tp.outlivesRegions.map fun ρ_out => (ρ_in, ρ_out)) := by
  unfold instOutlives
  congr 1
  induction tps with
  | nil => rfl
  | cons tp rest ih =>
    simp [LLBCSharp.Ty.nonStaticRegions_eq_allRegions_of_false (hnc tp List.mem_cons_self),
      ih (fun t ht => hnc t (List.mem_cons_of_mem _ ht))]

theorem instRegions_not_contains_static {tps : List TyParamDecl}
    {baseRegions : List LLBC.RegionVar} (θ : TySubst)
    (hbase : baseRegions.contains LLBCSharp.staticRegion = false) :
    (instRegions tps baseRegions θ).contains LLBCSharp.staticRegion = false := by
  apply Bool.eq_false_iff.mpr
  intro hcont
  have hmem := List.contains_iff_mem.mp hcont
  unfold instRegions at hmem
  rcases List.mem_append.mp hmem with hb | hex
  · rw [List.contains_iff_mem.mpr hb] at hbase; cases hbase
  · have ⟨hex', _⟩ := mem_dedupRegionsAux.mp hex
    obtain ⟨tp, _, hns⟩ := List.mem_flatMap.mp hex'
    exact (LLBCSharp.Ty.mem_nonStaticRegions_iff _ _).mp hns |>.2 rfl

theorem instOutlives_not_static {tps : List TyParamDecl}
    {baseOutlives : List (LLBC.RegionVar × LLBC.RegionVar)} (θ : TySubst)
    (hbase : ∀ p ∈ baseOutlives, p.1 ≠ LLBCSharp.staticRegion ∧ p.2 ≠ LLBCSharp.staticRegion)
    (htpOutl : ∀ tp ∈ tps, ∀ r ∈ tp.outlivesRegions, r ≠ LLBCSharp.staticRegion) :
    ∀ p ∈ instOutlives tps baseOutlives θ, p.1 ≠ LLBCSharp.staticRegion ∧ p.2 ≠ LLBCSharp.staticRegion := by
  intro p hp
  unfold instOutlives at hp
  rcases List.mem_append.mp hp with hb | hex
  · exact hbase p hb
  · obtain ⟨tp, htp, h1⟩ := List.mem_flatMap.mp hex
    obtain ⟨ρ_in, hρ_in, h2⟩ := List.mem_flatMap.mp h1
    obtain ⟨ρ_out, hρ_out, rfl⟩ := List.mem_map.mp h2
    have hρ_ns := List.mem_eraseDups.mp hρ_in
    exact ⟨((LLBCSharp.Ty.mem_nonStaticRegions_iff _ _).mp hρ_ns).2, htpOutl tp htp ρ_out hρ_out⟩

/-- Instantiate a `GFunSig` under `θ`. -/
def substGFunSig (θ : TySubst) (gsig : GFunSig) : LLBC.FunSig :=
  { name := gsig.name
    regions := instRegions gsig.tyParams gsig.regions θ
    params := gsig.params.map (fun (x, τ) => (x, substGTy θ τ))
    retTy := substGTy θ gsig.retTy
    emitBack := gsig.emitBack
    outlives := instOutlives gsig.tyParams gsig.outlives θ
    pureShrOk := gsig.pureShrOk }

/-- Instantiate a `GFunDecl` under `θ` into a `LLBCSharp.SafeFunDecl` (residual slots are
    inferred automatically from the instantiated signature). -/
def substGFunDecl (θ : TySubst) (gfd : GFunDecl) : LLBCSharp.SafeFunDecl :=
  { decl :=
      { name := gfd.name
        regions := instRegions gfd.tyParams gfd.regions θ
        params := gfd.params.map (fun (x, τ) => (x, substGTy θ τ))
        locals := gfd.locals.map (fun (x, τ) => (x, substGTy θ τ))
        retVar := gfd.retVar
        retTy := substGTy θ gfd.retTy
        body := substGStmt θ gfd.body
        outlives := instOutlives gfd.tyParams gfd.outlives θ } }

/-- Instantiate a `GProg` under `θ` into a `LLBCSharp.SafeProg`. -/
def substGProg (θ : TySubst) (gprog : GProg) : LLBCSharp.SafeProg :=
  gprog.map (fun gfd => substGFunDecl θ gfd)

/-! ## Section 5: Plain-`Prop` `ValidTySubst` & Decidable Checker -/

/-- Plain-`Prop` admissibility condition on a ground type instantiation `θ : TySubst`
    for type parameters `tps` and base function regions `fnRegions`:
    every instantiated type satisfies Stage 1a/2b borrow-shape invariants (`noRefInRef`, `flatMut`,
    `isFlatSymForget`, `noRawPtrRegions`, `allRegions.length ≤ 1`), respects declared
    trait/`noBorrows` bounds, keeps its inner regions fresh wrt `fnRegions`, and keeps distinct
    type parameters' inner regions disjoint. -/
def ValidTySubst (tps : List TyParamDecl) (fnRegions : List LLBC.RegionVar) (θ : TySubst) : Prop :=
  ∀ tp ∈ tps,
    let τ := θ tp.id
    let τs := LLBCSharp.toSymbolicTy τ
    τs.noRefInRef = true ∧
    τs.flatMut = true ∧
    τs.isFlatSymForget = true ∧
    τs.noRawPtrRegions = true ∧
    τs.allRegions.length ≤ 1 ∧
    (tp.isCopy = true → τ.isCopy = true) ∧
    (tp.isFreeze = true → τ.isFreeze = true) ∧
    (tp.isSend = true → τ.isSend = true) ∧
    (tp.isSync = true → τ.isSync = true) ∧
    (tp.noBorrows = true → τs.hasBorrows = false) ∧
    (∀ ρ ∈ τs.allRegions, ρ ∉ fnRegions) ∧
    (∀ tp' ∈ tps, tp'.id ≠ tp.id →
      ∀ ρ ∈ τs.allRegions, ρ ∉ (LLBCSharp.toSymbolicTy (θ tp'.id)).allRegions) ∧
    τs.containsRegion LLBCSharp.staticRegion = false ∧
    (tp.isStatic = true → τs.nonStaticRegions = [])

/-- Decidable checker for `ValidTySubst` (for 1-line `by decide` instantiation proofs). -/
def validTySubstBool (tps : List TyParamDecl) (fnRegions : List LLBC.RegionVar) (θ : TySubst) : Bool :=
  tps.all fun tp =>
    let τ := θ tp.id
    let τs := LLBCSharp.toSymbolicTy τ
    τs.noRefInRef &&
    τs.flatMut &&
    τs.isFlatSymForget &&
    τs.noRawPtrRegions &&
    decide (τs.allRegions.length ≤ 1) &&
    (!tp.isCopy || τ.isCopy) &&
    (!tp.isFreeze || τ.isFreeze) &&
    (!tp.isSend || τ.isSend) &&
    (!tp.isSync || τ.isSync) &&
    (!tp.noBorrows || !τs.hasBorrows) &&
    τs.allRegions.all (fun ρ => !fnRegions.contains ρ) &&
    (tps.all fun tp' =>
      (tp'.id == tp.id) ||
      τs.allRegions.all (fun ρ => !(LLBCSharp.toSymbolicTy (θ tp'.id)).allRegions.contains ρ)) &&
    !τs.containsRegion LLBCSharp.staticRegion &&
    (!tp.isStatic || τs.nonStaticRegions.isEmpty)

theorem validTySubstBool_sound {tps : List TyParamDecl} {fnRegions : List LLBC.RegionVar}
    {θ : TySubst} (h : validTySubstBool tps fnRegions θ = true) :
    ValidTySubst tps fnRegions θ := by
  intro tp htp
  simp only [validTySubstBool, List.all_eq_true, Bool.and_eq_true, Bool.not_eq_true',
    decide_eq_true_eq, Bool.or_eq_true, beq_iff_eq, List.isEmpty_iff] at h
  have htp_ok := h tp htp
  rcases htp_ok with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h3, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩, h10⟩, h11⟩, h12⟩, h13⟩, h14⟩, h15⟩, h16⟩
  refine ⟨h3, h4, h5, h6, h7, ?_, ?_, ?_, ?_, ?_, ?_, ?_, h15, ?_⟩
  · intro hc; simp [hc] at h8; exact h8
  · intro hf; simp [hf] at h9; exact h9
  · intro hs; simp [hs] at h10; exact h10
  · intro hsy; simp [hsy] at h11; exact hsy ▸ h11
  · intro hnb; simp [hnb] at h12; exact h12
  · intro ρ hρ hmem
    have hfalse := h13 ρ hρ
    rw [List.contains_iff_mem.mpr hmem] at hfalse
    cases hfalse
  · intro tp' htp' hne ρ hρ hmem
    rcases h14 tp' htp' with heq | hdisj
    · exact absurd heq hne
    · have hfalse := hdisj ρ hρ
      rw [List.contains_iff_mem.mpr hmem] at hfalse
      cases hfalse
  · intro hst; simp [hst] at h16; exact h16

theorem ValidTySubst.not_containsStatic {tps : List TyParamDecl} {fnRegions : List LLBC.RegionVar}
    {θ : TySubst} (hval : ValidTySubst tps fnRegions θ) {tp : TyParamDecl} (htp : tp ∈ tps) :
    (LLBCSharp.toSymbolicTy (θ tp.id)).containsRegion LLBCSharp.staticRegion = false :=
  (hval tp htp).2.2.2.2.2.2.2.2.2.2.2.2.1

theorem ValidTySubst.isStatic_nonStaticRegions_nil {tps : List TyParamDecl}
    {fnRegions : List LLBC.RegionVar} {θ : TySubst} (hval : ValidTySubst tps fnRegions θ)
    {tp : TyParamDecl} (htp : tp ∈ tps) (hst : tp.isStatic = true) :
    (LLBCSharp.toSymbolicTy (θ tp.id)).nonStaticRegions = [] :=
  (hval tp htp).2.2.2.2.2.2.2.2.2.2.2.2.2 hst

theorem ValidTySubst.nonStaticRegions_eq_allRegions {tps : List TyParamDecl}
    {fnRegions : List LLBC.RegionVar} {θ : TySubst} (hval : ValidTySubst tps fnRegions θ)
    {tp : TyParamDecl} (htp : tp ∈ tps) :
    (LLBCSharp.toSymbolicTy (θ tp.id)).nonStaticRegions =
      (LLBCSharp.toSymbolicTy (θ tp.id)).allRegions :=
  LLBCSharp.Ty.nonStaticRegions_eq_allRegions_of_false (hval.not_containsStatic htp)

theorem ValidTySubst.instRegions_eq {tps : List TyParamDecl} {fnRegions : List LLBC.RegionVar}
    {θ : TySubst} (hval : ValidTySubst tps fnRegions θ) (baseRegions : List LLBC.RegionVar) :
    instRegions tps baseRegions θ =
      baseRegions ++ dedupRegionsAux baseRegions
        (tps.flatMap (fun tp => (LLBCSharp.toSymbolicTy (θ tp.id)).allRegions)) :=
  instRegions_eq_of_not_containsStatic baseRegions θ fun _ htp => hval.not_containsStatic htp

theorem ValidTySubst.instOutlives_eq {tps : List TyParamDecl} {fnRegions : List LLBC.RegionVar}
    {θ : TySubst} (hval : ValidTySubst tps fnRegions θ)
    (baseOutlives : List (LLBC.RegionVar × LLBC.RegionVar)) :
    instOutlives tps baseOutlives θ =
      baseOutlives ++ tps.flatMap (fun tp =>
        (LLBCSharp.toSymbolicTy (θ tp.id)).allRegions.eraseDups.flatMap fun ρ_in =>
          tp.outlivesRegions.map fun ρ_out => (ρ_in, ρ_out)) :=
  instOutlives_eq_of_not_containsStatic baseOutlives θ fun _ htp => hval.not_containsStatic htp

/-- Admissibility condition on a `'static` ground type instantiation `θ : TySubst`
    for `'static`-bounded type parameters `tps` (consumed by `Generic/SubstStatic.lean`,
    allowing borrow-bearing `'static` types such as `&'static Int`, `&'static mut Int`,
    and pairs thereof): requires `tp.isStatic = true`, `τs.staticShapeOk = true`,
    `τs.noRawPtrRegions = true`, `τs.nonStaticRegions = []`, and declared trait/`noBorrows` bounds. -/
def ValidStaticTySubst (tps : List TyParamDecl) (θ : TySubst) : Prop :=
  ∀ tp ∈ tps,
    let τ := θ tp.id
    let τs := LLBCSharp.toSymbolicTy τ
    tp.isStatic = true ∧
    τs.staticShapeOk = true ∧
    τs.noRawPtrRegions = true ∧
    τs.nonStaticRegions = [] ∧
    (tp.isCopy = true → τ.isCopy = true) ∧
    (tp.isFreeze = true → τ.isFreeze = true) ∧
    (tp.isSend = true → τ.isSend = true) ∧
    (tp.isSync = true → τ.isSync = true) ∧
    (tp.noBorrows = true → τs.hasBorrows = false)

/-- Decidable checker for `ValidStaticTySubst` (for 1-line `by decide` instantiation proofs). -/
def validStaticTySubstBool (tps : List TyParamDecl) (θ : TySubst) : Bool :=
  tps.all fun tp =>
    let τ := θ tp.id
    let τs := LLBCSharp.toSymbolicTy τ
    tp.isStatic &&
    τs.staticShapeOk &&
    τs.noRawPtrRegions &&
    τs.nonStaticRegions.isEmpty &&
    (!tp.isCopy || τ.isCopy) &&
    (!tp.isFreeze || τ.isFreeze) &&
    (!tp.isSend || τ.isSend) &&
    (!tp.isSync || τ.isSync) &&
    (!tp.noBorrows || !τs.hasBorrows)

theorem validStaticTySubst_of_bool {tps : List TyParamDecl} {θ : TySubst}
    (h : validStaticTySubstBool tps θ = true) :
    ValidStaticTySubst tps θ := by
  intro tp htp
  simp only [validStaticTySubstBool, List.all_eq_true, Bool.and_eq_true, Bool.not_eq_true',
    Bool.or_eq_true, List.isEmpty_iff] at h
  rcases h tp htp with ⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, hnr⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩
  refine ⟨h1, h2, hnr, h3, ?_, ?_, ?_, ?_, ?_⟩
  · intro hc; simp [hc] at h4; exact h4
  · intro hf; simp [hf] at h5; exact h5
  · intro hs; simp [hs] at h6; exact h6
  · intro hsy; simp [hsy] at h7; exact h7
  · intro hnb; simp [hnb] at h8; exact h8

alias validStaticTySubstBool_sound := validStaticTySubst_of_bool

theorem ValidStaticTySubst.instRegions_eq_base {tps : List TyParamDecl} {θ : TySubst}
    (hval : ValidStaticTySubst tps θ) (baseRegions : List LLBC.RegionVar) :
    instRegions tps baseRegions θ = baseRegions := by
  unfold instRegions
  have hnil : tps.flatMap (fun tp => (LLBCSharp.toSymbolicTy (θ tp.id)).nonStaticRegions) = [] :=
    List.flatMap_eq_nil_iff.mpr fun tp htp => (hval tp htp).2.2.2.1
  simp [hnil, dedupRegionsAux]

theorem ValidStaticTySubst.instOutlives_eq_base {tps : List TyParamDecl} {θ : TySubst}
    (hval : ValidStaticTySubst tps θ)
    (baseOutlives : List (LLBC.RegionVar × LLBC.RegionVar)) :
    instOutlives tps baseOutlives θ = baseOutlives := by
  unfold instOutlives
  have hnil : tps.flatMap (fun tp =>
      (LLBCSharp.toSymbolicTy (θ tp.id)).nonStaticRegions.eraseDups.flatMap fun ρ_in =>
        tp.outlivesRegions.map fun ρ_out => (ρ_in, ρ_out)) = [] := by
    refine List.flatMap_eq_nil_iff.mpr fun tp htp => ?_
    rw [(hval tp htp).2.2.2.1]
    rfl
  simp [hnil]

/-! ## Section 6: Unified `staticShapeOk` & `hasNonStaticMutBorrows` Substitution Bridges -/

private theorem toSymbolicTy_eq_ofLLBCTy_syntax :
    ∀ τ : LLBC.Ty, LLBCSharp.toSymbolicTy τ = LLBCSharp.Ty.ofLLBCTy τ
  | .bool | .int | .unit | .adt _ => rfl
  | .pair τ₀ τ₁ => by
      simp [LLBCSharp.toSymbolicTy, LLBCSharp.Ty.ofLLBCTy,
        toSymbolicTy_eq_ofLLBCTy_syntax τ₀, toSymbolicTy_eq_ofLLBCTy_syntax τ₁]
  | .sum τ₀ τ₁ => by
      simp [LLBCSharp.toSymbolicTy, LLBCSharp.Ty.ofLLBCTy,
        toSymbolicTy_eq_ofLLBCTy_syntax τ₀, toSymbolicTy_eq_ofLLBCTy_syntax τ₁]
  | .ref _ τ | .refMut _ τ | .rawPtr τ | .unsafeCell τ => by
      simp [LLBCSharp.toSymbolicTy, LLBCSharp.Ty.ofLLBCTy, toSymbolicTy_eq_ofLLBCTy_syntax τ]

private theorem llbcHasNoRegions_of_noBorrows_noRawPtr :
    ∀ {τ : LLBC.Ty}, τ.hasBorrows = false → LLBCSharp.llbcTyNoRawPtrRegions τ = true →
      LLBCSharp.llbcHasNoRegions τ = true
  | .bool, _, _ | .int, _, _ | .unit, _, _ => rfl
  | .pair τ₀ τ₁, hb, hnr | .sum τ₀ τ₁, hb, hnr => by
      simp only [LLBC.Ty.hasBorrows, Bool.or_eq_false_iff] at hb
      simp only [LLBCSharp.llbcTyNoRawPtrRegions, Bool.and_eq_true] at hnr
      simp [LLBCSharp.llbcHasNoRegions,
        llbcHasNoRegions_of_noBorrows_noRawPtr hb.1 hnr.1,
        llbcHasNoRegions_of_noBorrows_noRawPtr hb.2 hnr.2]
  | .ref _ _, hb, _ | .refMut _ _, hb, _ => by simp [LLBC.Ty.hasBorrows] at hb
  | .rawPtr _, _, hnr => hnr
  | .unsafeCell τ, hb, hnr => llbcHasNoRegions_of_noBorrows_noRawPtr (τ := τ) hb hnr
  | .adt (.mk _ args _ _ _ rs _), hb, hnr => by
      rw [LLBC.Ty.hasBorrows, LLBC.AdtSpec.hasBorrows_eq] at hb
      simp only [LLBC.AdtSpec.regionArgs, LLBC.AdtSpec.typeArgs,
        Bool.or_eq_false_iff, Bool.not_eq_false'] at hb
      dsimp only [LLBCSharp.llbcTyNoRawPtrRegions, LLBCSharp.adtSpecNoRawPtrRegions] at hnr
      simp [LLBCSharp.llbcHasNoRegions, LLBCSharp.llbcAdtHasNoRegions, hb.1,
        llbcListHasNoRegions_of_noBorrows_noRawPtr hb.2 hnr]
where
  llbcListHasNoRegions_of_noBorrows_noRawPtr :
      ∀ {τs : LLBC.TyList}, τs.hasBorrows = false → LLBCSharp.llbcTyListNoRawPtrRegions τs = true →
        LLBCSharp.llbcListHasNoRegions τs = true
    | .nil, _, _ => rfl
    | .cons τ τs, hb, hnr => by
        simp only [LLBC.TyList.hasBorrows, Bool.or_eq_false_iff] at hb
        simp only [LLBCSharp.llbcTyListNoRawPtrRegions, Bool.and_eq_true] at hnr
        simp [LLBCSharp.llbcListHasNoRegions,
          llbcHasNoRegions_of_noBorrows_noRawPtr hb.1 hnr.1,
          llbcListHasNoRegions_of_noBorrows_noRawPtr hb.2 hnr.2]

private theorem symTy_hasNoRegions_of_noBorrows_noRawPtr {τ : LLBCSharp.Ty}
    (hb : τ.hasBorrows = false) (hnr : τ.noRawPtrRegions = true) :
    τ.hasNoRegions = true := by
  induction τ with
  | bool | int | unit => rfl
  | pair _ _ ih₀ ih₁ | sum _ _ ih₀ ih₁ =>
      simp only [LLBCSharp.Ty.hasBorrows, Bool.or_eq_false_iff] at hb
      simp only [LLBCSharp.Ty.noRawPtrRegions, Bool.and_eq_true] at hnr
      simp [LLBCSharp.Ty.hasNoRegions, ih₀ hb.1 hnr.1, ih₁ hb.2 hnr.2]
  | ref _ _ | refMut _ _ => simp [LLBCSharp.Ty.hasBorrows] at hb
  | rawPtr _ => exact hnr
  | unsafeCell _ ih => exact ih hb hnr
  | adt s =>
      cases s with
      | mk _ args _ _ _ rs _ =>
        rw [LLBCSharp.Ty.hasBorrows, LLBC.AdtSpec.hasBorrows_eq] at hb
        simp only [LLBC.AdtSpec.regionArgs, LLBC.AdtSpec.typeArgs,
          Bool.or_eq_false_iff, Bool.not_eq_false'] at hb
        dsimp only [LLBCSharp.Ty.noRawPtrRegions, LLBCSharp.adtSpecNoRawPtrRegions] at hnr
        simp [LLBCSharp.Ty.hasNoRegions, LLBCSharp.llbcAdtHasNoRegions, hb.1,
          llbcHasNoRegions_of_noBorrows_noRawPtr.llbcListHasNoRegions_of_noBorrows_noRawPtr hb.2 hnr]

mutual
private theorem llbcList_containsRegion_false (ρ : LLBC.RegionVar) :
    ∀ (τs : LLBC.TyList), τs.hasBorrows = false → τs.containsRegion ρ = false
  | .nil, _ => rfl
  | .cons τ τs, hb => by
      simp only [LLBC.TyList.hasBorrows, Bool.or_eq_false_iff] at hb
      simp [LLBC.TyList.containsRegion,
        llbcTy_containsRegion_false ρ τ hb.1,
        llbcList_containsRegion_false ρ τs hb.2]

private theorem llbcTy_containsRegion_false (ρ : LLBC.RegionVar) :
    ∀ (τ : LLBC.Ty), τ.hasBorrows = false → τ.containsRegion ρ = false
  | .bool, _ | .int, _ | .unit, _ | .rawPtr _, _ => rfl
  | .pair τ₀ τ₁, hb | .sum τ₀ τ₁, hb => by
      simp only [LLBC.Ty.hasBorrows, Bool.or_eq_false_iff] at hb
      simp [LLBC.Ty.containsRegion,
        llbcTy_containsRegion_false ρ τ₀ hb.1,
        llbcTy_containsRegion_false ρ τ₁ hb.2]
  | .ref _ _, hb | .refMut _ _, hb => by simp [LLBC.Ty.hasBorrows] at hb
  | .unsafeCell τ₀, hb => llbcTy_containsRegion_false ρ τ₀ hb
  | .adt (.mk _ args _ _ _ rs _), hb => by
      rw [LLBC.Ty.hasBorrows, LLBC.AdtSpec.hasBorrows_eq] at hb
      simp only [LLBC.AdtSpec.regionArgs, LLBC.AdtSpec.typeArgs,
        Bool.or_eq_false_iff, Bool.not_eq_false'] at hb
      rw [List.isEmpty_iff.mp hb.1]
      simp [LLBC.Ty.containsRegion, LLBC.AdtSpec.containsRegion,
        llbcList_containsRegion_false ρ args hb.2]
end

private theorem symTy_containsRegion_false_of_hasBorrows_false (ρ : LLBC.RegionVar) :
    ∀ (τ : LLBCSharp.Ty), τ.hasBorrows = false → τ.containsRegion ρ = false
  | .bool, _ | .int, _ | .unit, _ | .rawPtr _, _ => rfl
  | .pair τ₀ τ₁, hb | .sum τ₀ τ₁, hb => by
      simp only [LLBCSharp.Ty.hasBorrows, Bool.or_eq_false_iff] at hb
      simp [LLBCSharp.Ty.containsRegion,
        symTy_containsRegion_false_of_hasBorrows_false ρ τ₀ hb.1,
        symTy_containsRegion_false_of_hasBorrows_false ρ τ₁ hb.2]
  | .ref _ _, hb | .refMut _ _, hb => by simp [LLBCSharp.Ty.hasBorrows] at hb
  | .unsafeCell τ₀, hb => symTy_containsRegion_false_of_hasBorrows_false ρ τ₀ hb
  | .adt (.mk _ args _ _ _ rs _), hb => by
      rw [LLBCSharp.Ty.hasBorrows, LLBC.AdtSpec.hasBorrows_eq] at hb
      simp only [LLBC.AdtSpec.regionArgs, LLBC.AdtSpec.typeArgs,
        Bool.or_eq_false_iff, Bool.not_eq_false'] at hb
      rw [List.isEmpty_iff.mp hb.1]
      simp [LLBCSharp.Ty.containsRegion, LLBC.AdtSpec.containsRegion,
        llbcList_containsRegion_false ρ args hb.2]

mutual
private theorem substGTyList_hasBorrows_false_of_tp (tps : List TyParamDecl) (θ : TySubst)
    (hnb : ∀ tp ∈ tps, tp.noBorrows = true → (LLBCSharp.toSymbolicTy (θ tp.id)).hasBorrows = false) :
    ∀ (args : GTyList), args.hasBorrowsOf tps = false → (substGTyList θ args).hasBorrows = false
  | .nil, _ => rfl
  | .cons hd tl, h => by
      simp only [GTyList.hasBorrowsOf, Bool.or_eq_false_iff] at h
      have hhd := substGTySym_hasBorrows_false_of_tp tps θ hnb hd h.1
      rw [substGTySym, toSymbolicTy_eq_ofLLBCTy_syntax, ← LLBCSharp.llbcTyHasBorrows_eq_ofLLBCTy] at hhd
      simp [substGTyList, LLBC.TyList.hasBorrows, hhd,
        substGTyList_hasBorrows_false_of_tp tps θ hnb tl h.2]

private theorem substGAdtSpec_hasBorrows_false_of_tp (tps : List TyParamDecl) (θ : TySubst)
    (hnb : ∀ tp ∈ tps, tp.noBorrows = true → (LLBCSharp.toSymbolicTy (θ tp.id)).hasBorrows = false) :
    ∀ (s : GAdtSpec), s.hasBorrowsOf tps = false → (substGAdtSpec θ s).hasBorrows = false
  | .mk _ args _ _ _ _ _ _ rs _, h => by
      simp only [GAdtSpec.hasBorrowsOf, Bool.or_eq_false_iff, Bool.not_eq_false'] at h
      rw [substGAdtSpec, LLBC.AdtSpec.hasBorrows_eq]
      simp [LLBC.AdtSpec.regionArgs, LLBC.AdtSpec.typeArgs, List.isEmpty_iff.mp h.1,
        substGTyList_hasBorrows_false_of_tp tps θ hnb args h.2]

theorem substGTySym_hasBorrows_false_of_tp (tps : List TyParamDecl) (θ : TySubst)
    (hnb : ∀ tp ∈ tps, tp.noBorrows = true → (LLBCSharp.toSymbolicTy (θ tp.id)).hasBorrows = false) :
    ∀ (τ : GTy), τ.hasBorrowsOf tps = false → (substGTySym θ τ).hasBorrows = false
  | .bool, _ | .int, _ | .unit, _ | .rawPtr _, _ => rfl
  | .pair τ₀ τ₁, h | .sum τ₀ τ₁, h => by
      simp only [GTy.hasBorrowsOf, Bool.or_eq_false_iff] at h
      have h0 := substGTySym_hasBorrows_false_of_tp tps θ hnb τ₀ h.1
      have h1 := substGTySym_hasBorrows_false_of_tp tps θ hnb τ₁ h.2
      dsimp only [substGTySym, substGTy, LLBCSharp.toSymbolicTy, LLBCSharp.Ty.hasBorrows] at h0 h1 ⊢
      simp [h0, h1]
  | .ref _ _, h | .refMut _ _, h => by simp [GTy.hasBorrowsOf] at h
  | .unsafeCell τ₀, h => substGTySym_hasBorrows_false_of_tp tps θ hnb τ₀ h
  | .adt s, h => substGAdtSpec_hasBorrows_false_of_tp tps θ hnb s h
  | .tvar α, h => by
      dsimp only [GTy.hasBorrowsOf] at h
      cases hf : tps.find? (·.id == α) with
      | none => rw [hf] at h; cases h
      | some tp =>
        rw [hf, Bool.not_eq_false'] at h
        have hmem := List.mem_of_find?_eq_some hf
        have heq : tp.id = α := beq_iff_eq.mp (List.find?_some (p := fun tp : TyParamDecl => tp.id == α) hf)
        rw [← heq]; exact hnb tp hmem h
end

mutual
private theorem substGTyList_noRawPtrRegions_of_tp (tps : List TyParamDecl) (θ : TySubst)
    (hnb : ∀ tp ∈ tps, tp.noBorrows = true → (LLBCSharp.toSymbolicTy (θ tp.id)).hasBorrows = false)
    (hnr : ∀ tp ∈ tps, (LLBCSharp.toSymbolicTy (θ tp.id)).noRawPtrRegions = true) :
    ∀ (args : GTyList), args.noRawPtrRegionsOf tps = true →
      LLBCSharp.llbcTyListNoRawPtrRegions (substGTyList θ args) = true
  | .nil, _ => rfl
  | .cons hd tl, h => by
      simp only [GTyList.noRawPtrRegionsOf, Bool.and_eq_true] at h
      have hhd := substGTySym_noRawPtrRegions_of_tp tps θ hnb hnr hd h.1
      rw [substGTySym, toSymbolicTy_eq_ofLLBCTy_syntax, ← LLBCSharp.llbcTyNoRawPtrRegions_eq_ofLLBCTy] at hhd
      simp [substGTyList, LLBCSharp.llbcTyListNoRawPtrRegions, hhd,
        substGTyList_noRawPtrRegions_of_tp tps θ hnb hnr tl h.2]

private theorem substGAdtSpec_noRawPtrRegions_of_tp (tps : List TyParamDecl) (θ : TySubst)
    (hnb : ∀ tp ∈ tps, tp.noBorrows = true → (LLBCSharp.toSymbolicTy (θ tp.id)).hasBorrows = false)
    (hnr : ∀ tp ∈ tps, (LLBCSharp.toSymbolicTy (θ tp.id)).noRawPtrRegions = true) :
    ∀ (s : GAdtSpec), s.noRawPtrRegionsOf tps = true →
      LLBCSharp.adtSpecNoRawPtrRegions (substGAdtSpec θ s) = true
  | .mk _ args _ _ _ _ _ _ _ _, h =>
      substGTyList_noRawPtrRegions_of_tp tps θ hnb hnr args h

theorem substGTySym_noRawPtrRegions_of_tp (tps : List TyParamDecl) (θ : TySubst)
    (hnb : ∀ tp ∈ tps, tp.noBorrows = true → (LLBCSharp.toSymbolicTy (θ tp.id)).hasBorrows = false)
    (hnr : ∀ tp ∈ tps, (LLBCSharp.toSymbolicTy (θ tp.id)).noRawPtrRegions = true) :
    ∀ (τ : GTy), τ.noRawPtrRegionsOf tps = true → (substGTySym θ τ).noRawPtrRegions = true
  | .bool, _ | .int, _ | .unit, _ => rfl
  | .pair τ₀ τ₁, h | .sum τ₀ τ₁, h => by
      simp only [GTy.noRawPtrRegionsOf, Bool.and_eq_true] at h
      have h0 := substGTySym_noRawPtrRegions_of_tp tps θ hnb hnr τ₀ h.1
      have h1 := substGTySym_noRawPtrRegions_of_tp tps θ hnb hnr τ₁ h.2
      dsimp only [substGTySym, substGTy, LLBCSharp.toSymbolicTy, LLBCSharp.Ty.noRawPtrRegions] at h0 h1 ⊢
      simp [h0, h1]
  | .ref _ τ₀, h | .refMut _ τ₀, h | .unsafeCell τ₀, h =>
      substGTySym_noRawPtrRegions_of_tp tps θ hnb hnr τ₀ h
  | .rawPtr τ₀, h => by
      simp only [GTy.noRawPtrRegionsOf, Bool.and_eq_true, Bool.not_eq_true'] at h
      exact symTy_hasNoRegions_of_noBorrows_noRawPtr
        (substGTySym_hasBorrows_false_of_tp tps θ hnb τ₀ h.1)
        (substGTySym_noRawPtrRegions_of_tp tps θ hnb hnr τ₀ h.2)
  | .adt s, h => substGAdtSpec_noRawPtrRegions_of_tp tps θ hnb hnr s h
  | .tvar α, h => by
      dsimp only [GTy.noRawPtrRegionsOf] at h
      cases hf : tps.find? (·.id == α) with
      | none => rw [hf] at h; cases h
      | some tp =>
        have hmem := List.mem_of_find?_eq_some hf
        have heq : tp.id = α := beq_iff_eq.mp (List.find?_some (p := fun tp : TyParamDecl => tp.id == α) hf)
        rw [← heq]; exact hnr tp hmem
end

mutual
private theorem substGTyList_containsStatic_false_of_tp (tps : List TyParamDecl) (θ : TySubst)
    (hnb : ∀ tp ∈ tps, tp.noBorrows = true → (LLBCSharp.toSymbolicTy (θ tp.id)).hasBorrows = false)
    (hns : ∀ tp ∈ tps, tp.isStatic = false →
      (LLBCSharp.toSymbolicTy (θ tp.id)).containsRegion LLBCSharp.staticRegion = false) :
    ∀ (args : GTyList), args.mayContainStaticOf tps = false →
      (substGTyList θ args).containsRegion LLBCSharp.staticRegion = false
  | .nil, _ => rfl
  | .cons hd tl, h => by
      simp only [GTyList.mayContainStaticOf, Bool.or_eq_false_iff] at h
      have hhd := substGTySym_containsStatic_false_of_tp tps θ hnb hns hd h.1
      rw [substGTySym, toSymbolicTy_eq_ofLLBCTy_syntax, ← LLBCSharp.llbcTyContainsRegion_eq_ofLLBCTy] at hhd
      simp [substGTyList, LLBC.TyList.containsRegion, hhd,
        substGTyList_containsStatic_false_of_tp tps θ hnb hns tl h.2]

private theorem substGAdtSpec_containsStatic_false_of_tp (tps : List TyParamDecl) (θ : TySubst)
    (hnb : ∀ tp ∈ tps, tp.noBorrows = true → (LLBCSharp.toSymbolicTy (θ tp.id)).hasBorrows = false)
    (hns : ∀ tp ∈ tps, tp.isStatic = false →
      (LLBCSharp.toSymbolicTy (θ tp.id)).containsRegion LLBCSharp.staticRegion = false) :
    ∀ (s : GAdtSpec), s.mayContainStaticOf tps = false →
      (substGAdtSpec θ s).containsRegion LLBCSharp.staticRegion = false
  | .mk _ args _ _ _ _ _ _ rs _, h => by
      simp only [GAdtSpec.mayContainStaticOf, Bool.or_eq_false_iff] at h
      have hargs := substGTyList_containsStatic_false_of_tp tps θ hnb hns args h.2
      dsimp only [substGAdtSpec, LLBC.AdtSpec.containsRegion]
      rw [h.1, hargs]; rfl

theorem substGTySym_containsStatic_false_of_tp (tps : List TyParamDecl) (θ : TySubst)
    (hnb : ∀ tp ∈ tps, tp.noBorrows = true → (LLBCSharp.toSymbolicTy (θ tp.id)).hasBorrows = false)
    (hns : ∀ tp ∈ tps, tp.isStatic = false →
      (LLBCSharp.toSymbolicTy (θ tp.id)).containsRegion LLBCSharp.staticRegion = false) :
    ∀ (τ : GTy), τ.mayContainStaticOf tps = false →
      (substGTySym θ τ).containsRegion LLBCSharp.staticRegion = false
  | .bool, _ | .int, _ | .unit, _ | .rawPtr _, _ => rfl
  | .pair τ₀ τ₁, h | .sum τ₀ τ₁, h => by
      simp only [GTy.mayContainStaticOf, Bool.or_eq_false_iff] at h
      have h0 := substGTySym_containsStatic_false_of_tp tps θ hnb hns τ₀ h.1
      have h1 := substGTySym_containsStatic_false_of_tp tps θ hnb hns τ₁ h.2
      dsimp only [substGTySym, substGTy, LLBCSharp.toSymbolicTy, LLBCSharp.Ty.containsRegion] at h0 h1 ⊢
      simp [h0, h1]
  | .ref ρ τ₀, h | .refMut ρ τ₀, h => by
      simp only [GTy.mayContainStaticOf, Bool.or_eq_false_iff] at h
      have hne : (LLBCSharp.staticRegion == ρ) = false := by
        cases hbe : LLBCSharp.staticRegion == ρ
        · rfl
        · have heq : ρ = LLBCSharp.staticRegion := (beq_iff_eq.mp hbe).symm
          subst heq; simp at h
      have h0 := substGTySym_containsStatic_false_of_tp tps θ hnb hns τ₀ h.2
      dsimp only [substGTySym, substGTy, LLBCSharp.toSymbolicTy, LLBCSharp.Ty.containsRegion] at h0 ⊢
      simp [hne, h0]
  | .unsafeCell τ₀, h => substGTySym_containsStatic_false_of_tp tps θ hnb hns τ₀ h
  | .adt s, h => substGAdtSpec_containsStatic_false_of_tp tps θ hnb hns s h
  | .tvar α, h => by
      dsimp only [GTy.mayContainStaticOf] at h
      cases hf : tps.find? (·.id == α) with
      | none => rw [hf] at h; cases h
      | some tp =>
        rw [hf] at h
        have hmem := List.mem_of_find?_eq_some hf
        have heq : tp.id = α := beq_iff_eq.mp (List.find?_some (p := fun tp : TyParamDecl => tp.id == α) hf)
        rw [← heq]
        cases htp_nb : tp.noBorrows
        · simp only [htp_nb, Bool.not_false, Bool.and_true] at h
          exact hns tp hmem h
        · exact symTy_containsRegion_false_of_hasBorrows_false _ _ (hnb tp hmem htp_nb)
end

mutual
private theorem noRawPtrRegionsList_of_hasBorrows_false (tps : List TyParamDecl) :
    ∀ (args : GTyList), args.hasBorrowsOf tps = false → args.noRawPtrRegionsGen tps = true →
      args.noRawPtrRegionsOf tps = true
  | .nil, _, _ => rfl
  | .cons hd tl, hb, hnr => by
      simp only [GTyList.hasBorrowsOf, Bool.or_eq_false_iff] at hb
      simp only [GTyList.noRawPtrRegionsGen, Bool.and_eq_true] at hnr
      simp [GTyList.noRawPtrRegionsOf,
        noRawPtrRegions_of_hasBorrows_false tps hd hb.1 hnr.1,
        noRawPtrRegionsList_of_hasBorrows_false tps tl hb.2 hnr.2]

private theorem noRawPtrRegionsAdt_of_hasBorrows_false (tps : List TyParamDecl) :
    ∀ (s : GAdtSpec), s.hasBorrowsOf tps = false → s.noRawPtrRegionsGen tps = true →
      s.noRawPtrRegionsOf tps = true
  | .mk _ args _ _ _ _ _ _ _ _, hb, hnr => by
      simp only [GAdtSpec.hasBorrowsOf, Bool.or_eq_false_iff] at hb
      exact noRawPtrRegionsList_of_hasBorrows_false tps args hb.2 hnr

theorem noRawPtrRegions_of_hasBorrows_false (tps : List TyParamDecl) :
    ∀ (τ : GTy), τ.hasBorrowsOf tps = false → τ.noRawPtrRegionsGen tps = true →
      τ.noRawPtrRegionsOf tps = true
  | .bool, _, _ | .int, _, _ | .unit, _, _ => rfl
  | .pair a b, hb, hnr | .sum a b, hb, hnr => by
      simp only [GTy.hasBorrowsOf, Bool.or_eq_false_iff] at hb
      simp only [GTy.noRawPtrRegionsGen, Bool.and_eq_true] at hnr
      simp [GTy.noRawPtrRegionsOf,
        noRawPtrRegions_of_hasBorrows_false tps a hb.1 hnr.1,
        noRawPtrRegions_of_hasBorrows_false tps b hb.2 hnr.2]
  | .ref _ _, hb, _ | .refMut _ _, hb, _ => by simp [GTy.hasBorrowsOf] at hb
  | .unsafeCell a, hb, hnr => noRawPtrRegions_of_hasBorrows_false tps a hb hnr
  | .rawPtr a, _, hnr => by
      simp only [GTy.noRawPtrRegionsGen, Bool.and_eq_true, Bool.not_eq_true'] at hnr
      simp [GTy.noRawPtrRegionsOf, hnr.1, noRawPtrRegions_of_hasBorrows_false tps a hnr.1 hnr.2]
  | .adt s, hb, hnr => noRawPtrRegionsAdt_of_hasBorrows_false tps s hb hnr
  | .tvar α, hb, _ => by
      dsimp only [GTy.hasBorrowsOf, GTy.noRawPtrRegionsOf] at hb ⊢
      cases hf : tps.find? (·.id == α) with
      | none => rw [hf] at hb; cases hb
      | some _ => rfl
end

theorem substGTySym_staticShapeOk_of_tp (tps : List TyParamDecl) (θ : TySubst)
    (hshape : ∀ tp ∈ tps, (LLBCSharp.toSymbolicTy (θ tp.id)).staticShapeOk = true)
    (hnr : ∀ tp ∈ tps, (LLBCSharp.toSymbolicTy (θ tp.id)).noRawPtrRegions = true)
    (hnb : ∀ tp ∈ tps, tp.noBorrows = true → (LLBCSharp.toSymbolicTy (θ tp.id)).hasBorrows = false)
    (hns : ∀ tp ∈ tps, tp.isStatic = false →
      (LLBCSharp.toSymbolicTy (θ tp.id)).containsRegion LLBCSharp.staticRegion = false) :
    ∀ {τ : GTy}, τ.staticShapeOkOf tps = true → (substGTySym θ τ).staticShapeOk = true := by
  intro τ
  induction τ with
  | bool | int | unit | rawPtr _ => intro _; rfl
  | pair τ₀ τ₁ ih₀ ih₁ =>
      intro h
      simp only [GTy.staticShapeOkOf, Bool.and_eq_true] at h
      have s0 := ih₀ h.1; have s1 := ih₁ h.2
      dsimp only [substGTySym, substGTy, LLBCSharp.toSymbolicTy, LLBCSharp.Ty.staticShapeOk] at s0 s1 ⊢
      simp [s0, s1]
  | sum τ₀ τ₁ ih₀ ih₁ =>
      intro h
      simp only [GTy.staticShapeOkOf, Bool.and_eq_true, Bool.not_eq_true'] at h
      have c0 := substGTySym_containsStatic_false_of_tp tps θ hnb hns τ₀ h.1.1.1
      have c1 := substGTySym_containsStatic_false_of_tp tps θ hnb hns τ₁ h.1.1.2
      have s0 := ih₀ h.1.2; have s1 := ih₁ h.2
      dsimp only [substGTySym, substGTy, LLBCSharp.toSymbolicTy, LLBCSharp.Ty.staticShapeOk] at c0 c1 s0 s1 ⊢
      simp [c0, c1, s0, s1]
  | ref ρ τ₀ ih | refMut ρ τ₀ ih =>
      intro h
      dsimp only [GTy.staticShapeOkOf, substGTySym, substGTy, LLBCSharp.toSymbolicTy,
        LLBCSharp.Ty.staticShapeOk] at h ⊢
      split at h
      · rename_i hρ
        simp only [hρ, ↓reduceIte, Bool.and_eq_true, Bool.not_eq_true'] at h ⊢
        exact ⟨substGTySym_hasBorrows_false_of_tp tps θ hnb τ₀ h.1,
          substGTySym_noRawPtrRegions_of_tp tps θ hnb hnr τ₀
            (noRawPtrRegions_of_hasBorrows_false tps τ₀ h.1 h.2)⟩
      · rename_i hρ
        have hρf : (ρ == LLBCSharp.staticRegion) = false := Bool.eq_false_iff.mpr hρ
        simp only [hρf, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, Bool.not_eq_true'] at h ⊢
        exact ⟨substGTySym_containsStatic_false_of_tp tps θ hnb hns τ₀ h.1, ih h.2⟩
  | unsafeCell τ₀ ih =>
      intro h
      simp only [GTy.staticShapeOkOf, Bool.and_eq_true, Bool.not_eq_true'] at h
      have c0 := substGTySym_containsStatic_false_of_tp tps θ hnb hns τ₀ h.1
      have s0 := ih h.2
      dsimp only [substGTySym, substGTy, LLBCSharp.toSymbolicTy, LLBCSharp.Ty.staticShapeOk] at c0 s0 ⊢
      simp [c0, s0]
  | adt s =>
      intro h
      simp only [GTy.staticShapeOkOf, Bool.not_eq_true'] at h
      have cs := substGAdtSpec_containsStatic_false_of_tp tps θ hnb hns s h
      dsimp only [substGTySym, substGTy, LLBCSharp.toSymbolicTy, LLBCSharp.Ty.staticShapeOk]
      rw [cs]; rfl
  | tvar α =>
      intro h
      dsimp only [GTy.staticShapeOkOf] at h
      cases hf : tps.find? (·.id == α) with
      | none => rw [hf] at h; cases h
      | some tp =>
        have hmem := List.mem_of_find?_eq_some hf
        have heq : tp.id = α := beq_iff_eq.mp (List.find?_some (p := fun tp : TyParamDecl => tp.id == α) hf)
        rw [← heq]; exact hshape tp hmem

theorem substGTySym_staticShapeOk_of_validTySubst {tps : List TyParamDecl}
    {fnRegs : List LLBC.RegionVar} {θ : TySubst} (hval : ValidTySubst tps fnRegs θ)
    {τ : GTy} (h : τ.staticShapeOkOf tps = true) :
    (substGTySym θ τ).staticShapeOk = true :=
  substGTySym_staticShapeOk_of_tp tps θ
    (fun _ htp => LLBCSharp.Ty.staticShapeOk_of_containsStatic_false (hval.not_containsStatic htp))
    (fun _ htp => (hval _ htp).2.2.2.1)
    (fun _ htp => (hval _ htp).2.2.2.2.2.2.2.2.2.1)
    (fun _ htp _ => hval.not_containsStatic htp) h

theorem substGTySym_staticShapeOk_of_validStaticTySubst {tps : List TyParamDecl}
    {θ : TySubst} (hval : ValidStaticTySubst tps θ)
    {τ : GTy} (h : τ.staticShapeOkOf tps = true) :
    (substGTySym θ τ).staticShapeOk = true :=
  substGTySym_staticShapeOk_of_tp tps θ
    (fun _ htp => (hval _ htp).2.1)
    (fun _ htp => (hval _ htp).2.2.1)
    (fun _ htp => (hval _ htp).2.2.2.2.2.2.2.2)
    (fun tp htp hns => by rw [(hval tp htp).1] at hns; cases hns) h

theorem toSymbolicPlace_substGPlace_staticShapeOk_of_tp (tps : List TyParamDecl) (θ : TySubst)
    (hty : ∀ (τ : GTy), τ.staticShapeOkGen tps = true → (substGTySym θ τ).staticShapeOk = true) :
    ∀ (p : GPlace), p.staticShapeOkGen tps = true →
      (LLBCSharp.toSymbolicPlace (substGPlace θ p)).staticShapeOk = true
  | .var _ τ, h => hty τ h
  | .deref p, h | .proj p _, h => toSymbolicPlace_substGPlace_staticShapeOk_of_tp tps θ hty p h

theorem toSymbolicOperand_substGOperand_staticShapeOk_of_tp (tps : List TyParamDecl) (θ : TySubst)
    (hty : ∀ (τ : GTy), τ.staticShapeOkGen tps = true → (substGTySym θ τ).staticShapeOk = true) :
    ∀ (o : GOperand), o.staticShapeOkGen tps = true →
      (LLBCSharp.toSymbolicOperand (substGOperand θ o)).staticShapeOk = true
  | .move p, h | .copy p, h => toSymbolicPlace_substGPlace_staticShapeOk_of_tp tps θ hty p h
  | .lit l, _ => by cases l <;> rfl
  | .left op τ₁, h => by
      simp only [GOperand.staticShapeOkGen, Bool.and_eq_true] at h
      have hτ := hty τ₁ h.2; dsimp only [substGTySym] at hτ
      simp [substGOperand, LLBCSharp.toSymbolicOperand, LLBCSharp.Operand.staticShapeOk,
        toSymbolicOperand_substGOperand_staticShapeOk_of_tp tps θ hty op h.1, hτ]
  | .right op τ₀, h => by
      simp only [GOperand.staticShapeOkGen, Bool.and_eq_true] at h
      have hτ := hty τ₀ h.2; dsimp only [substGTySym] at hτ
      simp [substGOperand, LLBCSharp.toSymbolicOperand, LLBCSharp.Operand.staticShapeOk,
        toSymbolicOperand_substGOperand_staticShapeOk_of_tp tps θ hty op h.1, hτ]
  | .pair o₀ o₁, h => by
      simp only [GOperand.staticShapeOkGen, Bool.and_eq_true] at h
      simp [substGOperand, LLBCSharp.toSymbolicOperand, LLBCSharp.Operand.staticShapeOk,
        toSymbolicOperand_substGOperand_staticShapeOk_of_tp tps θ hty o₀ h.1,
        toSymbolicOperand_substGOperand_staticShapeOk_of_tp tps θ hty o₁ h.2]

theorem toSymbolicRval_substGRval_staticShapeOk_of_tp (tps : List TyParamDecl) (θ : TySubst)
    (hty : ∀ (τ : GTy), τ.staticShapeOkGen tps = true → (substGTySym θ τ).staticShapeOk = true) :
    ∀ (rv : GRval), rv.staticShapeOkGen tps = true →
      (LLBCSharp.toSymbolicRval (substGRval θ rv)).staticShapeOk = true
  | .op o, h => toSymbolicOperand_substGOperand_staticShapeOk_of_tp tps θ hty o h
  | .unop uop o, h => by
      cases uop <;> exact toSymbolicOperand_substGOperand_staticShapeOk_of_tp tps θ hty o h
  | .binop bop o₀ o₁, h => by
      simp only [GRval.staticShapeOkGen, Bool.and_eq_true] at h
      cases bop <;> simp [substGRval, LLBCSharp.toSymbolicRval, LLBCSharp.Rval.staticShapeOk,
        toSymbolicOperand_substGOperand_staticShapeOk_of_tp tps θ hty o₀ h.1,
        toSymbolicOperand_substGOperand_staticShapeOk_of_tp tps θ hty o₁ h.2]
  | .mutBorrow p, h | .sharedBorrow p, h | .reservedBorrow p, h | .rawPtr p, h =>
      toSymbolicPlace_substGPlace_staticShapeOk_of_tp tps θ hty p h

theorem toSymbolicStmt_substGStmt_staticShapeOk_of_tp (tps : List TyParamDecl) (θ : TySubst)
    (hty : ∀ (τ : GTy), τ.staticShapeOkGen tps = true → (substGTySym θ τ).staticShapeOk = true) :
    ∀ (s : GStmt), s.staticShapeOkGen tps = true →
      (LLBCSharp.toSymbolicStmt (substGStmt θ s)).staticShapeOk = true
  | .skip, _ | .ret, _ | .panic, _ | .abort, _ | .brk _, _ | .cont _, _ => rfl
  | .seq s₀ s₁, h => by
      simp only [GStmt.staticShapeOkGen, Bool.and_eq_true] at h
      simp [substGStmt, LLBCSharp.toSymbolicStmt, LLBCSharp.Stmt.staticShapeOk,
        toSymbolicStmt_substGStmt_staticShapeOk_of_tp tps θ hty s₀ h.1,
        toSymbolicStmt_substGStmt_staticShapeOk_of_tp tps θ hty s₁ h.2]
  | .assign p rv, h => by
      simp only [GStmt.staticShapeOkGen, Bool.and_eq_true] at h
      simp [substGStmt, LLBCSharp.toSymbolicStmt, LLBCSharp.Stmt.staticShapeOk,
        toSymbolicPlace_substGPlace_staticShapeOk_of_tp tps θ hty p h.1,
        toSymbolicRval_substGRval_staticShapeOk_of_tp tps θ hty rv h.2]
  | .ite cond s₀ s₁, h => by
      simp only [GStmt.staticShapeOkGen, Bool.and_eq_true] at h
      simp [substGStmt, LLBCSharp.toSymbolicStmt, LLBCSharp.Stmt.staticShapeOk,
        toSymbolicOperand_substGOperand_staticShapeOk_of_tp tps θ hty cond h.1.1,
        toSymbolicStmt_substGStmt_staticShapeOk_of_tp tps θ hty s₀ h.1.2,
        toSymbolicStmt_substGStmt_staticShapeOk_of_tp tps θ hty s₁ h.2]
  | .matchSum p s₀ s₁, h => by
      simp only [GStmt.staticShapeOkGen, Bool.and_eq_true] at h
      simp [substGStmt, LLBCSharp.toSymbolicStmt, LLBCSharp.Stmt.staticShapeOk,
        toSymbolicPlace_substGPlace_staticShapeOk_of_tp tps θ hty p h.1.1,
        toSymbolicStmt_substGStmt_staticShapeOk_of_tp tps θ hty s₀ h.1.2,
        toSymbolicStmt_substGStmt_staticShapeOk_of_tp tps θ hty s₁ h.2]
  | .output p, h => toSymbolicPlace_substGPlace_staticShapeOk_of_tp tps θ hty p h
  | .loop s, h => toSymbolicStmt_substGStmt_staticShapeOk_of_tp tps θ hty s h
  | .call dest _ args onUnwind, h => by
      simp only [GStmt.staticShapeOkGen, Bool.and_eq_true] at h
      simp only [substGStmt, LLBCSharp.toSymbolicStmt, LLBCSharp.Stmt.staticShapeOk,
        Bool.and_eq_true]
      refine ⟨⟨toSymbolicPlace_substGPlace_staticShapeOk_of_tp tps θ hty dest h.1.1, ?_⟩,
        toSymbolicStmt_substGStmt_staticShapeOk_of_tp tps θ hty onUnwind h.2⟩
      rw [List.map_map, List.all_map]
      rw [List.all_eq_true] at h ⊢
      intro o ho
      exact toSymbolicOperand_substGOperand_staticShapeOk_of_tp tps θ hty o (h.1.2 o ho)

mutual
private theorem llbcList_hasMutBorrowsIn_false_of_noBor (R : List LLBC.RegionVar) :
    ∀ (τs : LLBC.TyList), τs.hasBorrows = false → τs.hasMutBorrowsIn R = false
  | .nil, _ => rfl
  | .cons τ τs, hb => by
      simp only [LLBC.TyList.hasBorrows, Bool.or_eq_false_iff] at hb
      simp [LLBC.TyList.hasMutBorrowsIn,
        llbcTy_hasMutBorrowsIn_false_of_noBor R τ hb.1,
        llbcList_hasMutBorrowsIn_false_of_noBor R τs hb.2]

private theorem llbcTy_hasMutBorrowsIn_false_of_noBor (R : List LLBC.RegionVar) :
    ∀ (τ : LLBC.Ty), τ.hasBorrows = false → τ.hasMutBorrowsIn R = false
  | .bool, _ | .int, _ | .unit, _ | .rawPtr _, _ => rfl
  | .pair τ₀ τ₁, hb | .sum τ₀ τ₁, hb => by
      simp only [LLBC.Ty.hasBorrows, Bool.or_eq_false_iff] at hb
      simp [LLBC.Ty.hasMutBorrowsIn,
        llbcTy_hasMutBorrowsIn_false_of_noBor R τ₀ hb.1,
        llbcTy_hasMutBorrowsIn_false_of_noBor R τ₁ hb.2]
  | .ref _ _, hb | .refMut _ _, hb => by simp [LLBC.Ty.hasBorrows] at hb
  | .unsafeCell τ₀, hb => llbcTy_hasMutBorrowsIn_false_of_noBor R τ₀ hb
  | .adt (.mk _ args _ _ _ rs _), hb => by
      rw [LLBC.Ty.hasBorrows, LLBC.AdtSpec.hasBorrows_eq] at hb
      simp only [LLBC.AdtSpec.regionArgs, LLBC.AdtSpec.typeArgs,
        Bool.or_eq_false_iff, Bool.not_eq_false'] at hb
      rw [List.isEmpty_iff.mp hb.1]
      simp [LLBC.Ty.hasMutBorrowsIn, LLBC.AdtSpec.hasMutBorrowsIn,
        llbcList_hasMutBorrowsIn_false_of_noBor R args hb.2]
end

private theorem symTy_hasMutBorrows_false_of_hasBorrows_false :
    ∀ (τ : LLBCSharp.Ty), τ.hasBorrows = false → τ.hasMutBorrows = false
  | .bool, _ | .int, _ | .unit, _ | .rawPtr _, _ => rfl
  | .pair τ₀ τ₁, hb | .sum τ₀ τ₁, hb => by
      simp only [LLBCSharp.Ty.hasBorrows, Bool.or_eq_false_iff] at hb
      simp [LLBCSharp.Ty.hasMutBorrows,
        symTy_hasMutBorrows_false_of_hasBorrows_false τ₀ hb.1,
        symTy_hasMutBorrows_false_of_hasBorrows_false τ₁ hb.2]
  | .ref _ _, hb | .refMut _ _, hb => by simp [LLBCSharp.Ty.hasBorrows] at hb
  | .unsafeCell τ₀, hb => symTy_hasMutBorrows_false_of_hasBorrows_false τ₀ hb
  | .adt (.mk _ args _ _ _ rs bms), hb => by
      rw [LLBCSharp.Ty.hasBorrows, LLBC.AdtSpec.hasBorrows_eq] at hb
      simp only [LLBC.AdtSpec.regionArgs, LLBC.AdtSpec.typeArgs,
        Bool.or_eq_false_iff, Bool.not_eq_false'] at hb
      rw [List.isEmpty_iff.mp hb.1]
      dsimp only [LLBCSharp.Ty.hasMutBorrows, LLBC.AdtSpec.hasMutBorrowsIn, LLBC.AdtSpec.allRegions]
      simp [List.zip_nil_left, llbcList_hasMutBorrowsIn_false_of_noBor _ args hb.2]

mutual
private theorem llbcList_hasMutBorrowsIn_mono_on (R R₀ : List LLBC.RegionVar) :
    ∀ (us : LLBC.TyList),
      (∀ r ∈ us.allRegions, R.contains r = true → R₀.contains r = true) →
      us.hasMutBorrowsIn R = true → us.hasMutBorrowsIn R₀ = true
  | .nil, _, hu => hu
  | .cons a as, hsub, hu => by
      simp only [LLBC.TyList.hasMutBorrowsIn, Bool.or_eq_true] at hu ⊢
      exact hu.imp
        (llbcTy_hasMutBorrowsIn_mono_on R R₀ a (fun r hr => hsub r (by simp [LLBC.TyList.allRegions, hr])))
        (llbcList_hasMutBorrowsIn_mono_on R R₀ as (fun r hr => hsub r (by simp [LLBC.TyList.allRegions, hr])))

private theorem llbcTy_hasMutBorrowsIn_mono_on (R R₀ : List LLBC.RegionVar) :
    ∀ (u : LLBC.Ty),
      (∀ r ∈ u.allRegions, R.contains r = true → R₀.contains r = true) →
      u.hasMutBorrowsIn R = true → u.hasMutBorrowsIn R₀ = true
  | .bool, _, hu | .int, _, hu | .unit, _, hu | .rawPtr _, _, hu => hu
  | .pair a b, hsub, hu | .sum a b, hsub, hu => by
      simp only [LLBC.Ty.hasMutBorrowsIn, Bool.or_eq_true] at hu ⊢
      exact hu.imp
        (llbcTy_hasMutBorrowsIn_mono_on R R₀ a (fun r hr => hsub r (by simp [LLBC.Ty.allRegions, hr])))
        (llbcTy_hasMutBorrowsIn_mono_on R R₀ b (fun r hr => hsub r (by simp [LLBC.Ty.allRegions, hr])))
  | .ref _ a, hsub, hu =>
      llbcTy_hasMutBorrowsIn_mono_on R R₀ a (fun r hr => hsub r (by simp [LLBC.Ty.allRegions, hr])) hu
  | .unsafeCell a, hsub, hu => llbcTy_hasMutBorrowsIn_mono_on R R₀ a hsub hu
  | .refMut ρ a, hsub, hu => by
      simp only [LLBC.Ty.hasMutBorrowsIn, Bool.or_eq_true] at hu ⊢
      exact hu.imp
        (hsub ρ (by simp [LLBC.Ty.allRegions]))
        (llbcTy_hasMutBorrowsIn_mono_on R R₀ a (fun r hr => hsub r (by simp [LLBC.Ty.allRegions, hr])))
  | .adt (.mk n2 a2 s2 m2 f2 rs2 bms2), hsub, hu => by
      simp only [LLBC.Ty.hasMutBorrowsIn, LLBC.AdtSpec.hasMutBorrowsIn,
        Bool.or_eq_true, List.any_eq_true, Bool.and_eq_true] at hu ⊢
      rcases hu with ⟨⟨ρ, bm⟩, hmem, hrc, hbm⟩ | hargs
      · exact Or.inl ⟨⟨ρ, bm⟩, hmem,
          hsub ρ (by simp [LLBC.Ty.allRegions, LLBC.AdtSpec.allRegions, List.of_mem_zip hmem |>.1]) hrc, hbm⟩
      · exact Or.inr (llbcList_hasMutBorrowsIn_mono_on R R₀ a2 (fun r hr =>
          hsub r (by simp [LLBC.Ty.allRegions, LLBC.AdtSpec.allRegions, hr])) hargs)
end

private theorem llbcTy_hasNonStaticMut_eq (τ : LLBC.Ty) (R : List LLBC.RegionVar)
    (hR_noSt : LLBCSharp.staticRegion ∉ R) :
    (LLBCSharp.toSymbolicTy τ).hasNonStaticMutBorrows = false → τ.hasMutBorrowsIn R = false := by
  induction τ with
  | bool | int | unit | rawPtr _ => intro _; rfl
  | pair _ _ ih₀ ih₁ | sum _ _ ih₀ ih₁ =>
      intro h
      simp only [LLBCSharp.toSymbolicTy, LLBCSharp.Ty.hasNonStaticMutBorrows, Bool.or_eq_false_iff] at h
      simp [LLBC.Ty.hasMutBorrowsIn, ih₀ h.1, ih₁ h.2]
  | ref _ _ ih | unsafeCell _ ih =>
      intro h; exact ih h
  | refMut ρ _ ih =>
      intro h
      simp only [LLBCSharp.toSymbolicTy, LLBCSharp.Ty.hasNonStaticMutBorrows,
        Bool.or_eq_false_iff, bne_eq_false_iff_eq] at h
      have hnotMem : ρ ∉ R := h.1 ▸ hR_noSt
      simp [LLBC.Ty.hasMutBorrowsIn, hnotMem, ih h.2]
  | adt s =>
      cases s with
      | mk nm args szm1 m fl rs bms =>
        intro h
        dsimp only [LLBCSharp.toSymbolicTy, LLBCSharp.Ty.hasNonStaticMutBorrows] at h
        let R₀ := (LLBC.AdtSpec.mk nm args szm1 m fl rs bms).allRegions.filter (· != LLBCSharp.staticRegion)
        apply Bool.eq_false_iff.mpr
        intro htrue
        have h0 := llbcTy_hasMutBorrowsIn_mono_on R R₀ (.adt (.mk nm args szm1 m fl rs bms))
          (fun r hr hrc => by
            have hrm : r ∈ R := List.contains_iff_mem.mp hrc
            have hne : r ≠ LLBCSharp.staticRegion := fun heq => hR_noSt (heq ▸ hrm)
            exact List.contains_iff_mem.mpr (List.mem_filter.mpr ⟨hr, bne_iff_ne.mpr hne⟩)) htrue
        dsimp only [LLBC.Ty.hasMutBorrowsIn] at h0
        rw [h] at h0; cases h0

private theorem any_zip_isSome_eq_range (rs : List LLBC.RegionVar) (bms : List (Option LLBC.ModelTy))
    (p : LLBC.RegionVar → Bool) :
    ((rs.zip bms).any (fun x => p x.1 && x.2.isSome)) =
    ((List.range rs.length).any fun idx =>
      match rs[idx]?, bms[idx]? with
      | some ρ, some (some _) => p ρ
      | _, _ => false) := by
  apply Bool.eq_iff_iff.mpr
  simp only [List.any_eq_true, List.mem_range]
  constructor
  · rintro ⟨⟨ρ, bm⟩, hzip, hp⟩
    simp only [Bool.and_eq_true, Option.isSome_iff_exists] at hp
    rcases hp with ⟨hpρ, m, rfl⟩
    obtain ⟨idx, hlt, heq⟩ := List.getElem_of_mem hzip
    have hlt_r : idx < rs.length := by simp [List.length_zip] at hlt; omega
    have hlt_b : idx < bms.length := by simp [List.length_zip] at hlt; omega
    rw [List.getElem_zip] at heq
    injection heq with h1 h2
    refine ⟨idx, hlt_r, ?_⟩
    simp [getElem?_pos rs idx hlt_r, getElem?_pos bms idx hlt_b, h1, h2, hpρ]
  · rintro ⟨idx, hlt_r, hm⟩
    rw [getElem?_pos rs idx hlt_r] at hm
    cases hb : bms[idx]? with
    | none => rw [hb] at hm; cases hm
    | some bm =>
      rw [hb] at hm
      cases bm with
      | none => cases hm
      | some m =>
        obtain ⟨hlt_b, hbm_eq⟩ := List.getElem?_eq_some_iff.mp hb
        have hlt_z : idx < (rs.zip bms).length := by simp [List.length_zip]; omega
        refine ⟨(rs.zip bms)[idx]'hlt_z, List.getElem_mem hlt_z, ?_⟩
        rw [List.getElem_zip]
        simp [hbm_eq, hm]

mutual
private theorem substGTyList_hasNonStaticMut_false_of_tp (tps : List TyParamDecl) (θ : TySubst)
    (htp_ok : ∀ tp ∈ tps,
      (tp.noBorrows = true → (LLBCSharp.toSymbolicTy (θ tp.id)).hasBorrows = false) ∧
      (tp.isStatic = true → (LLBCSharp.toSymbolicTy (θ tp.id)).nonStaticRegions = []))
    (R : List LLBC.RegionVar) (hR_noSt : LLBCSharp.staticRegion ∉ R) :
    ∀ (args : GTyList),
      args.hasNonStaticMutBorrowsGen tps = false →
      (substGTyList θ args).hasMutBorrowsIn R = false
  | .nil, _ => rfl
  | .cons hd tl, h => by
      simp only [GTyList.hasNonStaticMutBorrowsGen, Bool.or_eq_false_iff] at h
      have hhd := substGTySym_hasNonStaticMut_false_of_tp tps θ htp_ok hd h.1
      have hhd_in := llbcTy_hasNonStaticMut_eq (substGTy θ hd) R hR_noSt hhd
      simp [substGTyList, LLBC.TyList.hasMutBorrowsIn, hhd_in,
        substGTyList_hasNonStaticMut_false_of_tp tps θ htp_ok R hR_noSt tl h.2]

theorem substGTySym_hasNonStaticMut_false_of_tp (tps : List TyParamDecl) (θ : TySubst)
    (htp_ok : ∀ tp ∈ tps,
      (tp.noBorrows = true → (LLBCSharp.toSymbolicTy (θ tp.id)).hasBorrows = false) ∧
      (tp.isStatic = true → (LLBCSharp.toSymbolicTy (θ tp.id)).nonStaticRegions = [])) :
    ∀ (τ : GTy), τ.hasNonStaticMutBorrowsGen tps = false →
      (substGTySym θ τ).hasNonStaticMutBorrows = false
  | .bool, _ | .int, _ | .unit, _ | .rawPtr _, _ => rfl
  | .pair τ₀ τ₁, h | .sum τ₀ τ₁, h => by
      simp only [GTy.hasNonStaticMutBorrowsGen, Bool.or_eq_false_iff] at h
      have h0 := substGTySym_hasNonStaticMut_false_of_tp tps θ htp_ok τ₀ h.1
      have h1 := substGTySym_hasNonStaticMut_false_of_tp tps θ htp_ok τ₁ h.2
      dsimp only [substGTySym, substGTy, LLBCSharp.toSymbolicTy, LLBCSharp.Ty.hasNonStaticMutBorrows] at h0 h1 ⊢
      simp [h0, h1]
  | .ref _ τ₀, h | .unsafeCell τ₀, h =>
      substGTySym_hasNonStaticMut_false_of_tp tps θ htp_ok τ₀ h
  | .refMut ρ τ₀, h => by
      simp only [GTy.hasNonStaticMutBorrowsGen, Bool.or_eq_false_iff] at h
      have h0 := substGTySym_hasNonStaticMut_false_of_tp tps θ htp_ok τ₀ h.2
      dsimp only [substGTySym, substGTy, LLBCSharp.toSymbolicTy, LLBCSharp.Ty.hasNonStaticMutBorrows] at h0 ⊢
      simp [h.1, h0]
  | .adt (.mk nm args szm1 m fr se sy cp rs bms), h => by
      simp only [GTy.hasNonStaticMutBorrowsGen, GAdtSpec.hasNonStaticMutBorrowsGen,
        Bool.or_eq_false_iff] at h
      dsimp only [substGTySym, substGTy, LLBCSharp.toSymbolicTy, LLBCSharp.Ty.hasNonStaticMutBorrows,
        substGAdtSpec, LLBC.AdtSpec.hasMutBorrowsIn]
      let s_c := substGAdtSpec θ (.mk nm args szm1 m fr se sy cp rs bms)
      let R := s_c.allRegions.filter (· != LLBCSharp.staticRegion)
      have hR_noSt : LLBCSharp.staticRegion ∉ R := by simp [R]
      have hreg : ((rs.zip bms).any (fun (ρ, bm) => R.contains ρ && bm.isSome)) = false := by
        apply Bool.eq_false_iff.mpr
        intro htrue
        have htrue' : ((rs.zip bms).any (fun x => (x.1 != LLBCSharp.staticRegion) && x.2.isSome)) = true := by
          simp only [List.any_eq_true, Bool.and_eq_true] at htrue ⊢
          rcases htrue with ⟨⟨ρ, bm⟩, hmem, hrc, hbm⟩
          exact ⟨(ρ, bm), hmem, (List.mem_filter.mp (List.contains_iff_mem.mp hrc)).2, hbm⟩
        rw [any_zip_isSome_eq_range rs bms (fun ρ => ρ != LLBCSharp.staticRegion), h.1] at htrue'
        cases htrue'
      have hargs := substGTyList_hasNonStaticMut_false_of_tp tps θ htp_ok R hR_noSt args h.2
      change ((rs.zip bms).any (fun (ρ, bm) => R.contains ρ && bm.isSome) ||
        (substGTyList θ args).hasMutBorrowsIn R) = false
      rw [hreg, hargs]; rfl
  | .tvar α, h => by
      dsimp only [GTy.hasNonStaticMutBorrowsGen] at h
      cases hf : tps.find? (·.id == α) with
      | none => rw [hf] at h; cases h
      | some tp =>
        rw [hf, Bool.not_eq_false', Bool.or_eq_true] at h
        have hmem := List.mem_of_find?_eq_some hf
        have heq : tp.id = α := beq_iff_eq.mp (List.find?_some (p := fun tp : TyParamDecl => tp.id == α) hf)
        rw [← heq]
        dsimp only [substGTySym, substGTy]
        rcases h with hnb | hst
        · have hmb := symTy_hasMutBorrows_false_of_hasBorrows_false _ ((htp_ok tp hmem).1 hnb)
          cases hns : (LLBCSharp.toSymbolicTy (θ tp.id)).hasNonStaticMutBorrows
          · rfl
          · rw [LLBCSharp.Ty.hasNonStaticMutBorrows_imp_hasMutBorrows hns] at hmb; cases hmb
        · exact LLBCSharp.Ty.hasNonStaticMutBorrows_eq_false_of_nonStaticRegions_nil
            ((htp_ok tp hmem).2 hst)
end

theorem substGTySym_hasNonStaticMutBorrows_false_of_validTySubst {tps : List TyParamDecl}
    {fnRegs : List LLBC.RegionVar} {θ : TySubst} (hval : ValidTySubst tps fnRegs θ)
    {τ : GTy} (h : τ.hasNonStaticMutBorrowsGen tps = false) :
    (substGTySym θ τ).hasNonStaticMutBorrows = false :=
  substGTySym_hasNonStaticMut_false_of_tp tps θ
    (fun _ htp => ⟨(hval _ htp).2.2.2.2.2.2.2.2.2.1, fun hst => hval.isStatic_nonStaticRegions_nil htp hst⟩)
    τ h

theorem substGTySym_hasNonStaticMutBorrows_false_of_validStaticTySubst {tps : List TyParamDecl}
    {θ : TySubst} (hval : ValidStaticTySubst tps θ)
    {τ : GTy} (h : τ.hasNonStaticMutBorrowsGen tps = false) :
    (substGTySym θ τ).hasNonStaticMutBorrows = false :=
  substGTySym_hasNonStaticMut_false_of_tp tps θ
    (fun _ htp => ⟨(hval _ htp).2.2.2.2.2.2.2.2, fun _ => (hval _ htp).2.2.2.1⟩) τ h

end LeanDev.LLBCSharp.Generic
