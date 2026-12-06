/-
  Standalone Syntax and Semantic Domains for LLBC, LLBC+, and LLBC#
  (Figure 1 of `pdf/rules.pdf` and Figures 8, 9, 10, 35 of arXiv:2404.02680).

  This module defines a standalone copy of the LLBC AST and values extended with
  symbolic values (`σ : τ`), ignored abstraction placeholders (`_`), and region
  abstractions (`A_id { vals }`) for symbolic borrow checking (`LLBC#`) and the
  hybrid simulation language (`LLBC+`).
-/
import Std.Data.ExtTreeMap
import Iris.Std.HeapInstances
import LeanDev.LLBC.Syntax

namespace LeanDev.LLBCSharp

/-- Language mode selector for the symbolic borrow-checking semantics:
    - `llbc`: Concrete Low-Level Borrow Calculus (`pdf/rules.pdf`)
    - `llbcPlus`: Hybrid concrete/symbolic language `LLBC+` used in the simulation proof
    - `llbcSharp`: Symbolic borrow-checking language `LLBC#` (Section 4 & Appendix C of arXiv:2404.02680) -/
inductive SymMode where
  | llbc
  | llbcPlus
  | llbcSharp
  deriving DecidableEq, Repr, Inhabited

/-- Program variable identifier (`x ∈ Var`). -/
abbrev Var := String

/-- Anonymous (ghost) variable identifier (`_x ∈ Unnamed`). -/
abbrev Unnamed := Nat

/-- Environment binding identifier (`id ::= x | _x`). -/
inductive Ident where
  | var (x : Var)
  | unnamed (i : Unnamed)
  deriving DecidableEq, Repr, Inhabited

instance : Ord Ident where
  compare
    | .var x, .var y => compare x y
    | .var _, .unnamed _ => .lt
    | .unnamed _, .var _ => .gt
    | .unnamed i, .unnamed j => compare i j

instance : Std.TransOrd Ident where
  eq_swap {a b} := by
    cases a <;> cases b
    · exact String.instTransOrd.eq_swap
    · rfl
    · rfl
    · exact Nat.instTransOrd.eq_swap
  isLE_trans {a b c} hab hbc := by
    cases a <;> cases b <;> cases c
    · exact String.instTransOrd.isLE_trans hab hbc
    · rfl
    · contradiction
    · rfl
    · contradiction
    · contradiction
    · contradiction
    · exact Nat.instTransOrd.isLE_trans hab hbc

instance : Std.LawfulEqOrd Ident where
  eq_of_compare {a b} h := by
    cases a <;> cases b
    · exact congrArg Ident.var (String.instLawfulEqOrd.eq_of_compare h)
    · contradiction
    · contradiction
    · exact congrArg Ident.unnamed (Nat.instLawfulEqOrd.eq_of_compare h)

/-- Loan identifier (`ℓ ∈ Loan`). -/
abbrev Loan := Nat

/-- Symbolic value identifier (`σ ∈ SymId`). -/
abbrev SymId := Nat

/-- Region abstraction identifier (`A_id ∈ AbsId`). -/
abbrev AbsId := Nat

/-- Region (lifetime) identifier (`ρ ∈ RegionVar`). -/
abbrev RegionVar := Nat

/-- Pair and sum projections (`f ::= fst | snd | left | right`). -/
inductive Field where
  | fst
  | snd
  | left
  | right
  deriving DecidableEq, Repr, Inhabited

/-- Types (`τ` in Figure 12 of arXiv:2404.02680, extended with `unsafeCell` and open `adt`). -/
inductive Ty where
  | bool
  | int
  | unit
  | pair (τ₀ τ₁ : Ty)
  | sum (τ₀ τ₁ : Ty)
  | ref (ρ : RegionVar) (τ : Ty)
  | refMut (ρ : RegionVar) (τ : Ty)
  | rawPtr (τ : Ty)
  | unsafeCell (τ : Ty)
  | adt (s : LLBC.AdtSpec)
  deriving DecidableEq, Repr, Inhabited

namespace Ty

/-- Size of a type in low-level `PL` memory cells (`sizeof` in Figure 26 of arXiv:2404.02680). -/
def sizeof : Ty → Nat
  | .bool | .int | .unit | .ref _ _ | .refMut _ _ | .rawPtr _ => 1
  | .pair τ₀ τ₁ => τ₀.sizeof + τ₁.sizeof
  | .sum τ₀ τ₁ => 1 + max τ₀.sizeof τ₁.sizeof
  | .unsafeCell τ => τ.sizeof
  | .adt s => s.sizeof

theorem sizeof_pos (τ : Ty) : 1 ≤ τ.sizeof := by
  induction τ <;> simp [sizeof, LLBC.AdtSpec.sizeof_pos] <;> omega

/-- Cell offset of the second component of a pair type (`sizeof(τ₀)` for `τ₀ × τ₁`). -/
def fstSize : Ty → Nat
  | .pair τ₀ _ => τ₀.sizeof
  | _ => 1

/-- Pointee type of a reference, raw pointer, or `UnsafeCell` type. -/
def derefTy : Ty → Ty
  | .ref _ τ | .refMut _ τ | .rawPtr τ | .unsafeCell τ => τ
  | τ => τ

/-- Field type of a pair or sum projection. -/
def projTy : Ty → Field → Ty
  | .pair τ₀ _, .fst => τ₀
  | .pair _ τ₁, .snd => τ₁
  | .sum τ₀ _, .left => τ₀
  | .sum _ τ₁, .right => τ₁
  | τ, _ => τ

/-- Whether region `ρ` appears in type `τ` (`ρ ∈ τ` in Figure 41). -/
def containsRegion (ρ : RegionVar) : Ty → Bool
  | .bool | .int | .unit | .rawPtr _ => Bool.false
  | .pair τ₀ τ₁ | .sum τ₀ τ₁ => τ₀.containsRegion ρ || τ₁.containsRegion ρ
  | .ref ρ' τ | .refMut ρ' τ => (ρ == ρ') || τ.containsRegion ρ
  | .unsafeCell τ => τ.containsRegion ρ
  | .adt s => s.containsRegion ρ

/-- Whether any region in `R` appears in type `τ`. -/
def containsAnyRegion (R : List RegionVar) (τ : Ty) : Bool :=
  R.any (fun ρ => τ.containsRegion ρ)

/-- Whether `τ` contains any reference type (`&^ρ τ` or `&^ρ mut τ`, Figures 41–43)
    or ADT region argument. -/
def hasBorrows : Ty → Bool
  | .bool | .int | .unit | .rawPtr _ => Bool.false
  | .pair τ₀ τ₁ | .sum τ₀ τ₁ => τ₀.hasBorrows || τ₁.hasBorrows
  | .ref _ _ | .refMut _ _ => Bool.true
  | .unsafeCell τ => τ.hasBorrows
  | .adt s => s.hasBorrows

/-- Whether `τ` contains any shared reference type (`&^ρ τ` or `Adt` shared region). -/
def hasShrBorrows : Ty → Bool
  | .bool | .int | .unit | .rawPtr _ => Bool.false
  | .pair τ₀ τ₁ | .sum τ₀ τ₁ => τ₀.hasShrBorrows || τ₁.hasShrBorrows
  | .ref _ _ => Bool.true
  | .refMut _ τ | .unsafeCell τ => τ.hasShrBorrows
  | .adt s => s.hasShrBorrows

/-- Whether `τ` contains any mutable borrow in `R` (`&^ρ mut _` with `ρ ∈ R`, or `Adt` mut region in `R`). -/
def hasMutBorrowsIn (R : List RegionVar) : Ty → Bool
  | .bool | .int | .unit | .rawPtr _ => Bool.false
  | .pair τ₀ τ₁ | .sum τ₀ τ₁ => τ₀.hasMutBorrowsIn R || τ₁.hasMutBorrowsIn R
  | .ref _ τ | .unsafeCell τ => τ.hasMutBorrowsIn R
  | .refMut ρ τ => R.contains ρ || τ.hasMutBorrowsIn R
  | .adt s => s.hasMutBorrowsIn R

/-- Strict Stage-1a `flatMut` predicate on `LLBCSharp.Ty`. -/
def flatMut : Ty → Bool
  | .bool | .int | .unit | .rawPtr _ => Bool.true
  | .pair τ₀ τ₁ | .sum τ₀ τ₁ => τ₀.flatMut && τ₁.flatMut
  | .ref _ τ => τ.flatMut
  | .refMut _ τ | .unsafeCell τ => !τ.hasBorrows
  | .adt s => s.flatMut

/-- Nested-borrow shape predicate: allows arbitrary `.refMut` depth while preserving
    `!τ.hasBorrows` inside `.unsafeCell` and `flatMut` inside `.ref` / `.adt`. -/
def nestedMutShapeOk : Ty → Bool
  | .bool | .int | .unit | .rawPtr _ => Bool.true
  | .pair τ₀ τ₁ | .sum τ₀ τ₁ => τ₀.nestedMutShapeOk && τ₁.nestedMutShapeOk
  | .ref _ τ => τ.flatMut
  | .refMut _ τ => τ.nestedMutShapeOk
  | .unsafeCell τ => !τ.hasBorrows
  | .adt s => s.flatMut

theorem hasBorrows_false_imp_nestedMutShapeOk :
    ∀ {τ : Ty}, τ.hasBorrows = Bool.false → τ.nestedMutShapeOk = Bool.true
  | .bool, _ | .int, _ | .unit, _ | .rawPtr _, _ => rfl
  | .pair _ _, h | .sum _ _, h => by
    simp only [hasBorrows, Bool.or_eq_false_iff] at h
    simp [nestedMutShapeOk, hasBorrows_false_imp_nestedMutShapeOk h.1,
      hasBorrows_false_imp_nestedMutShapeOk h.2]
  | .ref _ _, h | .refMut _ _, h => by simp [hasBorrows] at h
  | .unsafeCell _, h => by simp [hasBorrows] at h; simp [nestedMutShapeOk, h]
  | .adt s, h => by
    simp only [hasBorrows, LLBC.AdtSpec.hasBorrows_eq, Bool.or_eq_false_iff] at h
    simp [nestedMutShapeOk, LLBC.AdtSpec.flatMut_eq, h.2]

theorem flatMut_imp_nestedMutShapeOk :
    ∀ {τ : Ty}, τ.flatMut = Bool.true → τ.nestedMutShapeOk = Bool.true
  | .bool, _ | .int, _ | .unit, _ | .rawPtr _, _ => rfl
  | .pair _ _, h | .sum _ _, h => by
    simp only [flatMut, Bool.and_eq_true] at h
    simp [nestedMutShapeOk, flatMut_imp_nestedMutShapeOk h.1, flatMut_imp_nestedMutShapeOk h.2]
  | .ref _ _, h => by simpa [flatMut, nestedMutShapeOk] using h
  | .refMut _ _, h => by
    simp only [flatMut, Bool.not_eq_true'] at h
    dsimp only [nestedMutShapeOk]
    exact hasBorrows_false_imp_nestedMutShapeOk h
  | .unsafeCell _, h | .adt _, h => by simpa [flatMut, nestedMutShapeOk] using h

/-- Whether a symbolic value of type `τ` has no borrows inside `UnsafeCell`/`Adt` type args
    and can be forgotten via `ToAbs`. -/
def isFlatSymForget : Ty → Bool
  | .bool | .int | .unit | .rawPtr _ | .ref _ _ | .refMut _ _ => Bool.true
  | .pair τ₀ τ₁ | .sum τ₀ τ₁ => τ₀.isFlatSymForget && τ₁.isFlatSymForget
  | .unsafeCell _ => Bool.false
  | .adt s => !s.typeArgs.hasBorrows

/-- Collect distinct outer region variables `ρ'` (with `ρ' ≠ ρ`) such that `τ` contains a
    mutable reference `&^ρ' mut τ_in` whose inner type `τ_in` has borrows, is `flatMut`, and
    contains region `ρ`. -/
def collectNestedOuterRegions (ρ : RegionVar) : Ty → List RegionVar
  | .bool | .int | .unit | .rawPtr _ | .adt _ => []
  | .pair τ₀ τ₁ | .sum τ₀ τ₁ =>
    (τ₀.collectNestedOuterRegions ρ ++ τ₁.collectNestedOuterRegions ρ).eraseDups
  | .ref _ τ | .unsafeCell τ => τ.collectNestedOuterRegions ρ
  | .refMut ρ' τ_in =>
    let rest := τ_in.collectNestedOuterRegions ρ
    if ρ' != ρ && τ_in.hasBorrows && τ_in.flatMut && τ_in.containsRegion ρ then
      (ρ' :: rest).eraseDups
    else
      rest

/-- Whether `τ` contains a self-nested mutable borrow `&^ρ mut τ_in` where `τ_in` itself
    contains `ρ` and has borrows. -/
def hasSelfNestedMut : Ty → Bool
  | .bool | .int | .unit | .rawPtr _ | .adt _ => Bool.false
  | .pair τ₀ τ₁ | .sum τ₀ τ₁ => τ₀.hasSelfNestedMut || τ₁.hasSelfNestedMut
  | .ref _ τ | .unsafeCell τ => τ.hasSelfNestedMut
  | .refMut ρ' τ_in =>
    (τ_in.hasBorrows && τ_in.containsRegion ρ') || τ_in.hasSelfNestedMut

/-- Syntactic presence of `.ref` reachable along value constructors (`pair`/`sum`) from the root of `τ`. -/
def hasTopRef : Ty → Bool
  | .pair τ₀ τ₁ | .sum τ₀ τ₁ => τ₀.hasTopRef || τ₁.hasTopRef
  | .ref _ _ => Bool.true
  | _ => Bool.false

/-- Syntactic absence of nested `.ref` below a `.ref` (closed under `pair`/`sum`/`refMut`/`unsafeCell`). -/
def noRefInRef : Ty → Bool
  | .pair τ₀ τ₁ | .sum τ₀ τ₁ => τ₀.noRefInRef && τ₁.noRefInRef
  | .ref _ τ₀ => !τ₀.hasTopRef && τ₀.noRefInRef
  | .refMut _ τ₀ | .unsafeCell τ₀ => τ₀.noRefInRef
  | _ => Bool.true

/-- Decidable agreement of shared-reference region labels at matching `.ref` positions. -/
def eqRefRegions : Ty → Ty → Bool
  | .pair a₀ a₁, .pair b₀ b₁ | .sum a₀ a₁, .sum b₀ b₁ =>
      eqRefRegions a₀ b₀ && eqRefRegions a₁ b₁
  | .ref r₀ a, .ref r₁ b => (r₀ == r₁) && eqRefRegions a b
  | .refMut _ a, .refMut _ b | .unsafeCell a, .unsafeCell b => eqRefRegions a b
  | _, _ => Bool.true

/-- Whether a type can be recursively unfolded through shared references in
    `ProjOutput.sharedUnfold` / `InitExtern.sharedUnfold` / `WellTypedArg.sharedNested`
    (plain scalars, pairs, and nested shared references — no `&mut`, ADTs, sums, cells, or raw pointers). -/
def canUnfoldShared : Ty → Bool
  | .bool | .int | .unit => Bool.true
  | .pair τ₀ τ₁ => τ₀.canUnfoldShared && τ₁.canUnfoldShared
  | .ref _ τ₀ => τ₀.canUnfoldShared
  | .rawPtr _ | .refMut _ _ | .sum _ _ | .unsafeCell _ | .adt _ => Bool.false

theorem canUnfoldShared_flatMut :
    ∀ {τ : Ty}, τ.canUnfoldShared = Bool.true → τ.flatMut = Bool.true
  | .bool, _ | .int, _ | .unit, _ => rfl
  | .pair _ _, h => by
      simp only [canUnfoldShared, Bool.and_eq_true] at h
      simp only [flatMut, Bool.and_eq_true]
      exact ⟨canUnfoldShared_flatMut h.1, canUnfoldShared_flatMut h.2⟩
  | .ref _ τ₀, h => by
      dsimp only [canUnfoldShared] at h
      exact canUnfoldShared_flatMut (τ := τ₀) h
  | .rawPtr _, h | .refMut _ _, h | .sum _ _, h | .unsafeCell _, h | .adt _, h => by
      simp [canUnfoldShared] at h

theorem canUnfoldShared_hasMutBorrowsIn_false (R : List RegionVar) :
    ∀ {τ : Ty}, τ.canUnfoldShared = Bool.true → τ.hasMutBorrowsIn R = Bool.false
  | .bool, _ | .int, _ | .unit, _ => rfl
  | .pair _ _, h => by
      simp only [canUnfoldShared, Bool.and_eq_true] at h
      simp only [hasMutBorrowsIn, Bool.or_eq_false_iff]
      exact ⟨canUnfoldShared_hasMutBorrowsIn_false R h.1,
             canUnfoldShared_hasMutBorrowsIn_false R h.2⟩
  | .ref _ τ₀, h => by
      dsimp only [canUnfoldShared] at h
      exact canUnfoldShared_hasMutBorrowsIn_false R (τ := τ₀) h
  | .rawPtr _, h | .refMut _ _, h | .sum _ _, h | .unsafeCell _, h | .adt _, h => by
      simp [canUnfoldShared] at h

theorem canUnfoldShared_hasBorrows_eq_hasTopRef :
    ∀ {τ : Ty}, τ.canUnfoldShared = Bool.true → τ.hasBorrows = τ.hasTopRef
  | .bool, _ | .int, _ | .unit, _ => rfl
  | .pair _ _, h => by
      simp only [canUnfoldShared, Bool.and_eq_true] at h
      simp only [hasBorrows, hasTopRef]
      rw [canUnfoldShared_hasBorrows_eq_hasTopRef h.1,
          canUnfoldShared_hasBorrows_eq_hasTopRef h.2]
  | .ref _ _, _ => rfl
  | .rawPtr _, h | .refMut _ _, h | .sum _ _, h | .unsafeCell _, h | .adt _, h => by
      simp [canUnfoldShared] at h

theorem canUnfoldShared_hasShrBorrows_eq_hasBorrows :
    ∀ {τ : Ty}, τ.canUnfoldShared = Bool.true → τ.hasShrBorrows = τ.hasBorrows
  | .bool, _ | .int, _ | .unit, _ => rfl
  | .pair _ _, h => by
      simp only [canUnfoldShared, Bool.and_eq_true] at h
      simp only [hasShrBorrows, hasBorrows]
      rw [canUnfoldShared_hasShrBorrows_eq_hasBorrows h.1,
          canUnfoldShared_hasShrBorrows_eq_hasBorrows h.2]
  | .ref _ _, _ => rfl
  | .rawPtr _, h | .refMut _ _, h | .sum _ _, h | .unsafeCell _, h | .adt _, h => by
      simp [canUnfoldShared] at h

theorem canUnfoldShared_false_of_hasBorrows_of_hasTopRef_false {τ : Ty}
    (hbor : τ.hasBorrows = Bool.true) (htop : τ.hasTopRef = Bool.false) :
    τ.canUnfoldShared = Bool.false := by
  cases h : τ.canUnfoldShared with
  | false => rfl
  | true =>
      rw [canUnfoldShared_hasBorrows_eq_hasTopRef h, htop] at hbor
      exact Bool.noConfusion hbor

/-- Whether `τ` implements `Copy` (excludes mutable references, `UnsafeCell`, and ADTs). -/
def isCopy : Ty → Bool
  | .bool | .int | .unit | .ref _ _ | .rawPtr _ => Bool.true
  | .pair τ₀ τ₁ | .sum τ₀ τ₁ => τ₀.isCopy && τ₁.isCopy
  | .refMut _ _ | .unsafeCell _ | .adt _ => Bool.false

/-- Whether `τ` implements `Freeze` (no unguarded interior mutability). -/
def isFreeze : Ty → Bool
  | .bool | .int | .unit | .ref _ _ | .refMut _ _ | .rawPtr _ => Bool.true
  | .pair τ₀ τ₁ | .sum τ₀ τ₁ => τ₀.isFreeze && τ₁.isFreeze
  | .unsafeCell _ => Bool.false
  | .adt s => s.flags.isFreeze

/-- Whether `τ` implements `Sync` (`&T` is thread-shareable). -/
def isSync : Ty → Bool
  | .bool | .int | .unit => Bool.true
  | .rawPtr _ | .unsafeCell _ => Bool.false
  | .pair τ₀ τ₁ | .sum τ₀ τ₁ => τ₀.isSync && τ₁.isSync
  | .ref _ τ | .refMut _ τ => τ.isSync
  | .adt s => s.flags.isSync

/-- Whether `τ` implements `Send` (`T` is safe to transfer across threads). -/
def isSend : Ty → Bool
  | .bool | .int | .unit => Bool.true
  | .rawPtr _ => Bool.false
  | .pair τ₀ τ₁ | .sum τ₀ τ₁ => τ₀.isSend && τ₁.isSend
  | .refMut _ τ => τ.isSend
  | .ref _ τ => τ.isSync
  | .unsafeCell τ => τ.isSend
  | .adt s => s.flags.isSend

end Ty

/-- Places (`p ::= x : τ | *p | p.f`). -/
inductive Place where
  | var (x : Var) (τ : Ty := .int)
  | deref (p : Place)
  | proj (p : Place) (f : Field)
  deriving DecidableEq, Repr, Inhabited

namespace Place

/-- Type of a place `p`, derived from the root variable's type and projection path. -/
def ty : Place → Ty
  | .var _ τ => τ
  | .deref p => p.ty.derefTy
  | .proj p f => p.ty.projTy f

@[simp] theorem ty_var (x : Var) (τ : Ty) : (Place.var x τ).ty = τ := rfl
@[simp] theorem ty_deref (p : Place) : (Place.deref p).ty = p.ty.derefTy := rfl
@[simp] theorem ty_proj (p : Place) (f : Field) : (Place.proj p f).ty = p.ty.projTy f := rfl

/-- Root variable of a place `p`. -/
def rootVar : Place → Var
  | .var x _ => x
  | .deref p => p.rootVar
  | .proj p _ => p.rootVar

@[simp] theorem rootVar_var (x : Var) (τ : Ty) : (Place.var x τ).rootVar = x := rfl
@[simp] theorem rootVar_deref (p : Place) : (Place.deref p).rootVar = p.rootVar := rfl
@[simp] theorem rootVar_proj (p : Place) (f : Field) : (Place.proj p f).rootVar = p.rootVar := rfl

end Place

/-- Literal constants (`true | false | () | n`). -/
inductive Lit where
  | bool (b : Bool)
  | int (n : Int)
  | unit
  deriving DecidableEq, Repr, Inhabited

/-- Operands (`op ::= move p | copy p | true | false | () | n | Left op | Right op | (op₀, op₁)`).
    `left` and `right` carry the sibling branch type (`τ₁` and `τ₀`, respectively). -/
inductive Operand where
  | move (p : Place)
  | copy (p : Place)
  | lit (l : Lit)
  | left (op : Operand) (τ₁ : Ty := .unit)
  | right (op : Operand) (τ₀ : Ty := .unit)
  | pair (op₀ op₁ : Operand)
  deriving DecidableEq, Repr, Inhabited

/-- Unary operators (`uop ::= - | ¬`). -/
inductive UnOp where
  | neg
  | not
  deriving DecidableEq, Repr, Inhabited

/-- Binary operators (`bop ::= + | - | × | ≤ | =`). -/
inductive BinOp where
  | add
  | sub
  | mul
  | le
  | eq
  deriving DecidableEq, Repr, Inhabited

/-- Assignable rvalues (`rv ::= op | uop op | op₀ bop op₁ | &mut p | &p | &reserved p | &raw p`). -/
inductive Rval where
  | op (o : Operand)
  | unop (uop : UnOp) (o : Operand)
  | binop (bop : BinOp) (o₀ o₁ : Operand)
  | mutBorrow (p : Place)
  | sharedBorrow (p : Place)
  | reservedBorrow (p : Place)
  | rawPtr (p : Place)
  deriving DecidableEq, Repr, Inhabited

/-- Function identifier (`f ∈ FunName`). -/
abbrev FunName := String

/-- Statements (`s` in Figure 1 & Figure 12). -/
inductive Stmt where
  | skip
  | seq (s₀ s₁ : Stmt)
  | assign (p : Place) (rv : Rval)
  | ite (cond : Operand) (s₀ s₁ : Stmt)
  | matchSum (p : Place) (s₀ s₁ : Stmt)
  | output (p : Place)
  | ret
  | panic
  | loop (s : Stmt)
  | brk (i : Nat)
  | cont (i : Nat)
  | call (dest : Place) (fnName : FunName) (args : List Operand)
  deriving DecidableEq, Repr, Inhabited

/-- Top-level function declaration
    `fn f<regions>(params) (locals) (retVar : retTy) { body }` (Figure 12 of arXiv:2404.02680). -/
structure FunDecl where
  name : FunName
  regions : List RegionVar := []
  params : List (Var × Ty)
  locals : List (Var × Ty)
  retVar : Var
  retTy : Ty
  body : Stmt
  emitBack : Bool := Bool.false
  remSlotTys : List (RegionVar × List Ty) := []
  outlives : List (RegionVar × RegionVar) := []
  pureShrOk : Bool := Bool.true
  remEdgeSlotTys : List ((RegionVar × RegionVar) × List Ty) := []
  deriving DecidableEq, Repr, Inhabited

/-- Collect distinct outer regions `ρ'` wrapping inner region `ρ` across `params` and `retTy`. -/
def outerRegionsOfInner (params : List (Var × Ty)) (retTy : Ty) (ρ : RegionVar) : List RegionVar :=
  let fromParams := params.flatMap (fun (_, τ) => τ.collectNestedOuterRegions ρ)
  (fromParams ++ retTy.collectNestedOuterRegions ρ).eraseDups

/-- Whether `ρ` appears inside the pointee of some outer mutable borrow `&^ρ' mut τ_in` in
    `params` or `retTy`. -/
def isNestedInnerRegion (params : List (Var × Ty)) (retTy : Ty) (ρ : RegionVar) : Bool :=
  !(outerRegionsOfInner params retTy ρ).isEmpty

/-- Whether any type in `params` or `retTy` contains a self-nested mutable borrow. -/
def hasSelfNestedMut (params : List (Var × Ty)) (retTy : Ty) : Bool :=
  params.any (fun (_, τ) => τ.hasSelfNestedMut) || retTy.hasSelfNestedMut

/-- All regions declared on `fd` that occur nested inside an outer `&^ρ' mut _` in `fd`. -/
def FunDecl.nestedInnerRegions (fd : FunDecl) : List RegionVar :=
  fd.regions.filter (fun ρ => isNestedInnerRegion fd.params fd.retTy ρ)

/-- Outer regions wrapping inner region `ρ` in `fd.params` and `fd.retTy`. -/
def FunDecl.outerRegionsOfInner (fd : FunDecl) (ρ : RegionVar) : List RegionVar :=
  LLBCSharp.outerRegionsOfInner fd.params fd.retTy ρ

/-- Whether `fd` fits the flat Stage 1a signature shape
    (no nested inner regions and no outlives constraints). -/
def FunDecl.isStage1aSig (fd : FunDecl) : Bool :=
  fd.nestedInnerRegions.isEmpty && fd.outlives.isEmpty

@[simp]
theorem FunDecl.isStage1aSig_iff (fd : FunDecl) :
    fd.isStage1aSig = Bool.true ↔ fd.nestedInnerRegions = [] ∧ fd.outlives = [] := by
  simp [FunDecl.isStage1aSig]

/-- Whether a callee's region abstractions support pure-shared backward execution:
    both `pureShrOk = true` and `emitBack = false`. -/
def FunDecl.isPureShrCallee (fd : FunDecl) : Bool :=
  fd.pureShrOk && !fd.emitBack

@[simp]
theorem FunDecl.isPureShrCallee_eq (fd : FunDecl) :
    fd.isPureShrCallee = (fd.pureShrOk && !fd.emitBack) := rfl

/-- A program is a list of function declarations (`Prog`). -/
abbrev Prog := List FunDecl

/-- Look up a function declaration by name in a program. -/
def Prog.findFun? (prog : Prog) (f : FunName) : Option FunDecl :=
  prog.find? (fun d => d.name == f)

/-! ## Call-Site Variable Renaming (`shiftVar`, `renameVars`, `shiftVars`) -/

/-- Statement evaluation outcomes (`r ::= () | return | panic | break i | continue i`). -/
inductive Outcome where
  | unit
  | ret
  | panic
  | brk (i : Nat)
  | cont (i : Nat)
  deriving DecidableEq, Repr, Inhabited

/-! ## Generic List Manipulation Helpers -/

theorem list_map_eq_self {α : Type _} {xs : List α} {f : α → α}
    (hf : ∀ x ∈ xs, f x = x) : xs.map f = xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.map_cons]
    rw [hf x List.mem_cons_self, ih (fun y hy => hf y (List.mem_cons_of_mem x hy))]

theorem list_sum_eq_zero_iff {xs : List Nat} :
    xs.sum = 0 ↔ ∀ x ∈ xs, x = 0 := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [List.sum_cons, List.mem_cons, forall_eq_or_imp]
    constructor
    · intro h
      have hx : x = 0 := by omega
      have hxs : xs.sum = 0 := by omega
      exact ⟨hx, ih.mp hxs⟩
    · rintro ⟨rfl, hxs⟩
      have := ih.mpr hxs
      omega

theorem list_perm_sum_eq {xs ys : List Nat} (hp : xs.Perm ys) :
    xs.sum = ys.sum := by
  induction hp with
  | nil => rfl
  | cons x _ ih => simp [ih]
  | swap x y zs => simp; omega
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂


end LeanDev.LLBCSharp
