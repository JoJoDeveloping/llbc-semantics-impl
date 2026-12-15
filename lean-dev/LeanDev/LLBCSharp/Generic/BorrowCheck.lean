import LeanDev.LLBCSharp.Generic.Syntax
import LeanDev.LLBCSharp.Basic.SemanticsITree

/-!
# Generic Symbolic Borrow Checking (`Generic/BorrowCheck.lean`)

Defines a genuine single-pass, ITree-free generic symbolic borrow-checking judgment
`BorrowChecksGen` (`Nonempty (GenDeriv gprog gexterns gfd)`) directly over open generic
declarations `GFunDecl` (containing `.tvar α` and `SizeEq`-guarded places/values, with
implicit type-parameter regions for borrow-bearing polymorphic values):

1. **Generic Symbolic Values, Abstractions, & States (`GVal`, `GAbsProj`, `GRegionAbs`, `GState`)**:
   - `substGVal`, `substGVal_ty`, `substGVal_sizeof_of_sizeEq`
   - `mapRegion`, `substGAbsProj?`, `substGRegionAbs?`, `substGState` (erasing vacuous implicit
     abstractions and pruning erased `absId`s from `waitsOn`).
2. **Generic Holes & Place Resolution (`GHole`, `ResolvePlaceGen`, `ReadPlaceGen`, `UpdatePlaceGen`)**:
   - Guarded by `SizeEq` / `sizeEqBool` rather than raw `sizeof` equality on `.tvar`.
3. **Static Sub-Judgments (`CopyValGen`, `EvalOpGen`, `EvalRvalGen`, `EvalArgsGen`)**.
4. **Reorganization & State Refinement (`ReorgGen`, `StateRelGen`)**.
5. **Symbolic Execution & Function Certification**:
   - `InitSymGen`, `GInstSig`, `JoinStateGen`, `SymEvalStmtGen`, `FinalSymGen`,
     `GenDeriv`, and `BorrowChecksGen`.
-/

namespace LeanDev.LLBCSharp.Generic

/-! ## Section 0: Generic Shared-Borrow Shape Helpers -/

mutual
/-- Whether any type in a `GTyList` may contain a shared borrow under `tps`. -/
def GTyList.hasShrBorrowsOf (tps : List TyParamDecl) : GTyList → Bool
  | .nil => false
  | .cons τ τs => τ.hasShrBorrowsOf tps || τs.hasShrBorrowsOf tps

/-- Whether a `GAdtSpec` may contain a shared borrow under `tps`. -/
def GAdtSpec.hasShrBorrowsOf (tps : List TyParamDecl) : GAdtSpec → Bool
  | .mk _ args _ _ _ _ _ _ _ bms => bms.any Option.isNone || args.hasShrBorrowsOf tps

/-- Conservative `hasShrBorrows` check under `tps`: `.tvar α` is shared-borrow-free only when
    the corresponding `TyParamDecl` has `noBorrows = true`. -/
def GTy.hasShrBorrowsOf (tps : List TyParamDecl) : GTy → Bool
  | .bool | .int | .unit | .rawPtr _ => false
  | .pair τ₀ τ₁ | .sum τ₀ τ₁ => τ₀.hasShrBorrowsOf tps || τ₁.hasShrBorrowsOf tps
  | .ref _ _ => true
  | .refMut _ τ | .unsafeCell τ => τ.hasShrBorrowsOf tps
  | .adt s => s.hasShrBorrowsOf tps
  | .tvar α =>
    match tps.find? (·.id == α) with
    | some tp => !tp.noBorrows
    | none => true
end

mutual
/-- Conservative `hasNoRegions` check on `GTyList` under `tps`. -/
def GTyList.hasNoRegionsGen (tps : List TyParamDecl) : GTyList → Bool
  | .nil => true
  | .cons τ τs => τ.hasNoRegionsGen tps && τs.hasNoRegionsGen tps

/-- Conservative `hasNoRegions` check on `GAdtSpec` under `tps`. -/
def GAdtSpec.hasNoRegionsGen (tps : List TyParamDecl) : GAdtSpec → Bool
  | .mk _ args _ _ _ _ _ _ rs _ => rs.isEmpty && args.hasNoRegionsGen tps

/-- Conservative `hasNoRegions` check on `GTy` under `tps`. -/
def GTy.hasNoRegionsGen (tps : List TyParamDecl) : GTy → Bool
  | .bool | .int | .unit => true
  | .pair τ₀ τ₁ | .sum τ₀ τ₁ => τ₀.hasNoRegionsGen tps && τ₁.hasNoRegionsGen tps
  | .ref _ _ | .refMut _ _ => false
  | .rawPtr τ | .unsafeCell τ => τ.hasNoRegionsGen tps
  | .adt s => s.hasNoRegionsGen tps
  | .tvar α =>
    match tps.find? (·.id == α) with
    | some tp => tp.noBorrows
    | none => false
end

mutual
/-- Whether `τs : GTyList` contains an explicit borrow constructor (`ref`, `refMut`, or
    borrow-bearing `adt`) invariant under any `TySubst` (returns `false` on `.tvar _`). -/
def GTyList.hasExplicitBorrowsGen : GTyList → Bool
  | .nil => false
  | .cons τ τs => τ.hasExplicitBorrowsGen || τs.hasExplicitBorrowsGen

/-- Whether `s : GAdtSpec` contains an explicit borrow invariant under any `TySubst`. -/
def GAdtSpec.hasExplicitBorrowsGen : GAdtSpec → Bool
  | .mk _ args _ _ _ _ _ _ rs _ => !rs.isEmpty || args.hasExplicitBorrowsGen

/-- Whether `τ : GTy` contains an explicit borrow constructor (`ref`, `refMut`, or
    borrow-bearing `adt`) invariant under any `TySubst` (returns `false` on `.tvar _`). -/
def GTy.hasExplicitBorrowsGen : GTy → Bool
  | .bool | .int | .unit | .rawPtr _ | .tvar _ => false
  | .pair τ₀ τ₁ | .sum τ₀ τ₁ => τ₀.hasExplicitBorrowsGen || τ₁.hasExplicitBorrowsGen
  | .ref _ _ | .refMut _ _ => true
  | .unsafeCell τ => τ.hasExplicitBorrowsGen
  | .adt s => s.hasExplicitBorrowsGen
end

mutual
/-- Strict `noRawPtrRegions` check on `GTyList` under `tps` (requires `.tvar α` to be bound in `tps`). -/
def GTyList.noRawPtrRegionsStrictGen (tps : List TyParamDecl) : GTyList → Bool
  | .nil => true
  | .cons τ τs => τ.noRawPtrRegionsStrictGen tps && τs.noRawPtrRegionsStrictGen tps

/-- Strict `noRawPtrRegions` check on `GAdtSpec` under `tps`. -/
def GAdtSpec.noRawPtrRegionsStrictGen (tps : List TyParamDecl) : GAdtSpec → Bool
  | .mk _ args _ _ _ _ _ _ _ _ => args.noRawPtrRegionsStrictGen tps

/-- Strict `noRawPtrRegions` check on `GTy` under `tps` (requires `.tvar α` to be bound in `tps` even when `tps = []`). -/
def GTy.noRawPtrRegionsStrictGen (tps : List TyParamDecl) : GTy → Bool
  | .bool | .int | .unit => true
  | .pair τ₀ τ₁ | .sum τ₀ τ₁ => τ₀.noRawPtrRegionsStrictGen tps && τ₁.noRawPtrRegionsStrictGen tps
  | .ref _ τ | .refMut _ τ | .unsafeCell τ => τ.noRawPtrRegionsStrictGen tps
  | .rawPtr τ => !τ.hasBorrowsOf tps && τ.noRawPtrRegionsStrictGen tps
  | .adt s => s.noRawPtrRegionsStrictGen tps
  | .tvar α => (tps.find? (·.id == α)).isSome
end

/-- Conservative `flatMut` check on `GTy` under `tps`. -/
def GTy.flatMutGen (tps : List TyParamDecl) : GTy → Bool
  | .bool | .int | .unit | .rawPtr _ => true
  | .pair τ₀ τ₁ | .sum τ₀ τ₁ => τ₀.flatMutGen tps && τ₁.flatMutGen tps
  | .ref _ τ => τ.flatMutGen tps
  | .refMut _ τ | .unsafeCell τ => !τ.hasBorrowsOf tps
  | .adt s => !s.typeArgs.hasBorrowsOf tps
  | .tvar α => (tps.find? (·.id == α)).isSome

/-- Conservative `hasTopRef` check on `GTy` under `tps`. -/
def GTy.hasTopRefGen (tps : List TyParamDecl) : GTy → Bool
  | .pair τ₀ τ₁ | .sum τ₀ τ₁ => τ₀.hasTopRefGen tps || τ₁.hasTopRefGen tps
  | .ref _ _ => true
  | .tvar α => match tps.find? (·.id == α) with
    | some tp => !tp.noBorrows
    | none => true
  | _ => false

/-- Conservative `noRefInRef` check on `GTy` under `tps`. -/
def GTy.noRefInRefGen (tps : List TyParamDecl) : GTy → Bool
  | .pair τ₀ τ₁ | .sum τ₀ τ₁ => τ₀.noRefInRefGen tps && τ₁.noRefInRefGen tps
  | .ref _ τ => !τ.hasTopRefGen tps && τ.noRefInRefGen tps
  | .refMut _ τ | .unsafeCell τ => τ.noRefInRefGen tps
  | .tvar α => (tps.find? (·.id == α)).isSome
  | _ => true

/-- Conservative `nestedMutShapeOk` check on `GTy` under `tps`. -/
def GTy.nestedMutShapeOkGen (tps : List TyParamDecl) : GTy → Bool
  | .bool | .int | .unit | .rawPtr _ => true
  | .pair τ₀ τ₁ | .sum τ₀ τ₁ => τ₀.nestedMutShapeOkGen tps && τ₁.nestedMutShapeOkGen tps
  | .ref _ τ => τ.flatMutGen tps
  | .refMut _ τ => τ.nestedMutShapeOkGen tps
  | .unsafeCell τ => !τ.hasBorrowsOf tps
  | .adt s => !s.typeArgs.hasBorrowsOf tps
  | .tvar α => (tps.find? (·.id == α)).isSome

/-- Conservative `isFlatSymForget` check on `GTy` under `tps`. -/
def GTy.isFlatSymForgetGen (tps : List TyParamDecl) : GTy → Bool
  | .bool | .int | .unit | .rawPtr _ | .ref _ _ | .refMut _ _ => true
  | .pair τ₀ τ₁ | .sum τ₀ τ₁ => τ₀.isFlatSymForgetGen tps && τ₁.isFlatSymForgetGen tps
  | .unsafeCell _ => false
  | .adt s => !s.typeArgs.hasBorrowsOf tps
  | .tvar α => (tps.find? (·.id == α)).isSome

/-- Generic `isSymProjHead` check on `GTy`. -/
def GTy.isSymProjHeadGen : GTy → Bool
  | .adt _ | .sum _ _ => true
  | _ => false

mutual
/-- Conservative `hasMutBorrowsIn` check on `GTyList` under `tps`. -/
def GTyList.hasMutBorrowsInGen (tps : List TyParamDecl) (R : List LLBC.RegionVar) : GTyList → Bool
  | .nil => false
  | .cons τ τs => τ.hasMutBorrowsInGen tps R || τs.hasMutBorrowsInGen tps R

/-- Conservative `hasMutBorrowsIn` check on `GAdtSpec` under `tps`. -/
def GAdtSpec.hasMutBorrowsInGen (tps : List TyParamDecl) (R : List LLBC.RegionVar) : GAdtSpec → Bool
  | .mk _ args _ _ _ _ _ _ rs bms =>
    ((List.range rs.length).any fun idx =>
      match rs[idx]?, bms[idx]? with
      | some ρ, some (some _) => R.contains ρ
      | _, _ => false) ||
    args.hasMutBorrowsInGen tps R

/-- Conservative `hasMutBorrowsIn` check on `GTy` under `tps`. -/
def GTy.hasMutBorrowsInGen (tps : List TyParamDecl) (R : List LLBC.RegionVar) : GTy → Bool
  | .bool | .int | .unit | .rawPtr _ => false
  | .pair τ₀ τ₁ | .sum τ₀ τ₁ => τ₀.hasMutBorrowsInGen tps R || τ₁.hasMutBorrowsInGen tps R
  | .ref _ τ | .unsafeCell τ => τ.hasMutBorrowsInGen tps R
  | .refMut ρ τ => R.contains ρ || τ.hasMutBorrowsInGen tps R
  | .adt s => s.hasMutBorrowsInGen tps R
  | .tvar α =>
    match tps.find? (·.id == α) with
    | some tp =>
      if tp.noBorrows then false
      else match tp.implicitRegion with
        | some r_tp => R.contains r_tp
        | none => true
    | none => true
end

mutual
/-- Collect generic region variables (including borrow-bearing `tp.implicitRegion`) in `GTyList`. -/
def GTyList.allRegionsGen (tps : List TyParamDecl) : GTyList → List LLBC.RegionVar
  | .nil => []
  | .cons τ τs => τ.allRegionsGen tps ++ τs.allRegionsGen tps

/-- Collect generic region variables in `GAdtSpec`. -/
def GAdtSpec.allRegionsGen (tps : List TyParamDecl) : GAdtSpec → List LLBC.RegionVar
  | .mk _ args _ _ _ _ _ _ rs _ => rs ++ args.allRegionsGen tps

/-- Collect generic region variables (including borrow-bearing `tp.implicitRegion`) in `GTy`. -/
def GTy.allRegionsGen (tps : List TyParamDecl) : GTy → List LLBC.RegionVar
  | .bool | .int | .unit | .rawPtr _ => []
  | .pair τ₀ τ₁ | .sum τ₀ τ₁ => τ₀.allRegionsGen tps ++ τ₁.allRegionsGen tps
  | .ref ρ τ | .refMut ρ τ => ρ :: τ.allRegionsGen tps
  | .unsafeCell τ => τ.allRegionsGen tps
  | .adt s => s.allRegionsGen tps
  | .tvar α =>
    match tps.find? (·.id == α) with
    | some tp =>
      if tp.noBorrows then []
      else match tp.implicitRegion with
        | some r_tp => [r_tp]
        | none => []
    | none => []
end

/-! ## Section 1: `GVal`, `GAbsProj`, `GRegionAbs`, `GState`, & Lowering -/

/-- Generic symbolic/runtime value (`GVal`) mirroring `LLBCSharp.Val` over `GTy`. -/
inductive GVal where
  | lit (l : LLBC.Lit)
  | unit
  | bot (τ : GTy := .int)
  | ignored (τ : GTy := .int)
  | pair (v₀ v₁ : GVal)
  | left (v : GVal) (τ₁ : GTy := .unit)
  | right (τ₀ : GTy := .unit) (v : GVal)
  | sym (σ : LLBCSharp.SymId) (τ : GTy)
  | symB (σ : LLBCSharp.SymId) (τ : GTy)
  | borrowMut (ℓ : LLBC.Loan) (v : GVal)
  | loanMut (ℓ : LLBC.Loan) (τ : GTy := .int)
  | borrowShr (ℓ : LLBC.Loan) (τ : GTy)
  | loanShr (ℓ : LLBC.Loan) (v : GVal)
  | resBorrowMut (ℓ : LLBC.Loan) (τ : GTy)
  deriving DecidableEq, Repr, Inhabited

namespace GVal

/-- Canonical generic type of a `GVal`. -/
def ty : GVal → GTy
  | .lit (.bool _) => .bool
  | .lit (.int _) => .int
  | .lit .unit | .unit => .unit
  | .bot τ | .ignored τ | .loanMut _ τ | .sym _ τ | .symB _ τ => τ
  | .borrowShr _ τ => .ref 0 τ
  | .resBorrowMut _ τ => .refMut 0 τ
  | .pair v₀ v₁ => .pair v₀.ty v₁.ty
  | .left v τ₁ => .sum v.ty τ₁
  | .right τ₀ v => .sum τ₀ v.ty
  | .borrowMut _ v => .refMut 0 v.ty
  | .loanShr _ v => v.ty

/-- Smart constructor choosing `.symB` when `τ.hasBorrowsOf tps` holds and `.sym` otherwise. -/
def mkSym (tps : List TyParamDecl) (σ : LLBCSharp.SymId) (τ : GTy) : GVal :=
  if τ.hasBorrowsOf tps then .symB σ τ else .sym σ τ

/-- Whether `v` is `.bot`. -/
def isBot : GVal → Bool
  | .bot _ => true
  | _ => false

/-- Whether `v` contains an outer loan (`loan^m` or `loan^s` not under `borrow`). -/
def hasOuterLoan : GVal → Bool
  | .loanMut _ _ | .loanShr _ _ => true
  | .pair v₀ v₁ => v₀.hasOuterLoan || v₁.hasOuterLoan
  | .left v _ | .right _ v => v.hasOuterLoan
  | _ => false

/-- Whether `v` can be moved (`⊥, loan^{s,m}, borrow^r, _ ∉ v`). -/
def canMove : GVal → Bool
  | .bot _ | .loanMut _ _ | .loanShr _ _ | .resBorrowMut _ _ | .ignored _ => false
  | .lit _ | .unit | .borrowShr _ _ | .sym _ _ | .symB _ _ => true
  | .left v _ | .right _ v | .borrowMut _ v => v.canMove
  | .pair v₀ v₁ => v₀.canMove && v₁.canMove

/-- Alias for `canMove` matching `LLBCSharp.Val.canTakeMutBor`. -/
abbrev canTakeMutBor : GVal → Bool := canMove

/-- Whether `v` allows taking a shared/reserved borrow (`⊥, loan^m, borrow^r, _ ∉ v`). -/
def canTakeImmBor : GVal → Bool
  | .bot _ | .loanMut _ _ | .resBorrowMut _ _ | .ignored _ => false
  | .lit _ | .unit | .borrowShr _ _ | .sym _ _ | .symB _ _ => true
  | .left v _ | .right _ v | .borrowMut _ v | .loanShr _ v => v.canTakeImmBor
  | .pair v₀ v₁ => v₀.canTakeImmBor && v₁.canTakeImmBor

/-- Whether `v` can end a mutable borrow (`loan^{s,m}, borrow^r, _ ∉ v`). -/
def canEndMutBor : GVal → Bool
  | .loanMut _ _ | .loanShr _ _ | .resBorrowMut _ _ | .ignored _ => false
  | .lit _ | .unit | .bot _ | .borrowShr _ _ | .sym _ _ | .symB _ _ => true
  | .left v _ | .right _ v | .borrowMut _ v => v.canEndMutBor
  | .pair v₀ v₁ => v₀.canEndMutBor && v₁.canEndMutBor

/-- Whether `v` can be overwritten in an assignment (`loan^{s,m}, borrow^r, _ ∉ v`). -/
abbrev canOverwriteInAssign : GVal → Bool := canEndMutBor

/-- Whether `v` is a plain value under `tps` (no loans, borrows, bottoms, `.symB`, or `.ignored`). -/
def isPlain (tps : List TyParamDecl) : GVal → Bool
  | .lit _ | .unit => true
  | .left v _ | .right _ v => v.isPlain tps
  | .pair v₀ v₁ => v₀.isPlain tps && v₁.isPlain tps
  | .sym _ τ => !τ.hasBorrowsOf tps
  | _ => false

/-- Whether `v` is plain or `.ignored` under `tps`. -/
def isPlainOrIgnored (tps : List TyParamDecl) : GVal → Bool
  | .ignored _ => true
  | v => v.isPlain tps

/-- Whether `v` contains no borrows or loans (allowing `.sym` of borrow-free types). -/
def hasNoLoansOrBorrows (tps : List TyParamDecl) : GVal → Bool
  | .lit _ | .unit | .bot _ | .ignored _ => true
  | .sym _ τ => !τ.hasBorrowsOf tps
  | .left v _ | .right _ v => v.hasNoLoansOrBorrows tps
  | .pair v₀ v₁ => v₀.hasNoLoansOrBorrows tps && v₁.hasNoLoansOrBorrows tps
  | _ => false

/-- Whether `v` contains only plain data and shared borrows under `tps`
    (no loans, mutable borrows, reserved borrows, or borrow-bearing `.symB`s),
    safe to drop when a `'static` abstraction's shared loan ends (`dropStaticLoanShr`). -/
def isShrDropVal (tps : List TyParamDecl) : GVal → Bool
  | .lit _ | .unit | .bot _ | .ignored _ | .borrowShr _ _ => true
  | .sym _ τ | .symB _ τ => !τ.hasBorrowsOf tps
  | .left v _ | .right _ v => v.isShrDropVal tps
  | .pair v₀ v₁ => v₀.isShrDropVal tps && v₁.isShrDropVal tps
  | .loanShr _ _ | .loanMut _ _ | .borrowMut _ _ | .resBorrowMut _ _ => false

/-- Whether loan `ℓ` appears anywhere in `v`. -/
def containsLoan (ℓ : LLBC.Loan) : GVal → Bool
  | .loanMut ℓ' _ | .borrowShr ℓ' _ | .resBorrowMut ℓ' _ => ℓ == ℓ'
  | .borrowMut ℓ' v | .loanShr ℓ' v => (ℓ == ℓ') || v.containsLoan ℓ
  | .left v _ | .right _ v => v.containsLoan ℓ
  | .pair v₀ v₁ => v₀.containsLoan ℓ || v₁.containsLoan ℓ
  | _ => false

/-- Whether `.loanMut ℓ` appears in `v`. -/
def containsLoanMut (ℓ : LLBC.Loan) : GVal → Bool
  | .loanMut ℓ' _ => ℓ == ℓ'
  | .borrowMut _ v | .loanShr _ v | .left v _ | .right _ v => v.containsLoanMut ℓ
  | .pair v₀ v₁ => v₀.containsLoanMut ℓ || v₁.containsLoanMut ℓ
  | _ => false

/-- Whether `.loanShr ℓ` appears in `v` (recursive, mirroring `LLBCSharp.Val.containsLoanShr`). -/
def containsLoanShr (ℓ : LLBC.Loan) : GVal → Bool
  | .loanShr ℓ' v => (ℓ == ℓ') || v.containsLoanShr ℓ
  | .borrowMut _ v | .left v _ | .right _ v => v.containsLoanShr ℓ
  | .pair v₀ v₁ => v₀.containsLoanShr ℓ || v₁.containsLoanShr ℓ
  | _ => false

/-- Whether `.borrowMut ℓ` appears in `v`. -/
def containsBorrowMut (ℓ : LLBC.Loan) : GVal → Bool
  | .borrowMut ℓ' v => (ℓ == ℓ') || v.containsBorrowMut ℓ
  | .loanShr _ v | .left v _ | .right _ v => v.containsBorrowMut ℓ
  | .pair v₀ v₁ => v₀.containsBorrowMut ℓ || v₁.containsBorrowMut ℓ
  | _ => false

/-- Number of `.borrowMut ℓ` occurrences in `v`. -/
def countBorrowMut (ℓ : LLBC.Loan) : GVal → Nat
  | .borrowMut ℓ' v => (if ℓ == ℓ' then 1 else 0) + v.countBorrowMut ℓ
  | .loanShr _ v | .left v _ | .right _ v => v.countBorrowMut ℓ
  | .pair v₀ v₁ => v₀.countBorrowMut ℓ + v₁.countBorrowMut ℓ
  | _ => 0

/-- Whether `.borrowShr ℓ` or `.resBorrowMut ℓ` appears in `v`. -/
def containsBorrowShrRes (ℓ : LLBC.Loan) : GVal → Bool
  | .borrowShr ℓ' _ | .resBorrowMut ℓ' _ => ℓ == ℓ'
  | .borrowMut _ v | .loanShr _ v | .left v _ | .right _ v => v.containsBorrowShrRes ℓ
  | .pair v₀ v₁ => v₀.containsBorrowShrRes ℓ || v₁.containsBorrowShrRes ℓ
  | _ => false

/-- Whether `.resBorrowMut ℓ` (reserved borrow only) appears in `v`. -/
def containsBorrowRes (ℓ : LLBC.Loan) : GVal → Bool
  | .resBorrowMut ℓ' _ => ℓ == ℓ'
  | .borrowMut _ v | .loanShr _ v | .left v _ | .right _ v => v.containsBorrowRes ℓ
  | .pair v₀ v₁ => v₀.containsBorrowRes ℓ || v₁.containsBorrowRes ℓ
  | _ => false

/-- Whether symbolic identifier `σ` appears anywhere in `v`. -/
def containsSym (σ : LLBCSharp.SymId) : GVal → Bool
  | .sym σ' _ | .symB σ' _ => σ == σ'
  | .left v _ | .right _ v | .borrowMut _ v | .loanShr _ v => v.containsSym σ
  | .pair v₀ v₁ => v₀.containsSym σ || v₁.containsSym σ
  | _ => false

/-- Strip outermost `.loanShr` wrappers (e.g., before matching a symbolic `Bool` or sum). -/
def stripLoans : GVal → GVal
  | .loanShr _ v => v.stripLoans
  | v => v

/-- Rename `ℓ_old ↦ ℓ_new` across loans and borrows in `v`. -/
def substLoan (ℓ_new ℓ_old : LLBC.Loan) : GVal → GVal
  | .loanMut ℓ τ => .loanMut (if ℓ == ℓ_old then ℓ_new else ℓ) τ
  | .borrowMut ℓ v => .borrowMut (if ℓ == ℓ_old then ℓ_new else ℓ) (v.substLoan ℓ_new ℓ_old)
  | .loanShr ℓ v => .loanShr (if ℓ == ℓ_old then ℓ_new else ℓ) (v.substLoan ℓ_new ℓ_old)
  | .borrowShr ℓ τ => .borrowShr (if ℓ == ℓ_old then ℓ_new else ℓ) τ
  | .resBorrowMut ℓ τ => .resBorrowMut (if ℓ == ℓ_old then ℓ_new else ℓ) τ
  | .pair v₀ v₁ => .pair (v₀.substLoan ℓ_new ℓ_old) (v₁.substLoan ℓ_new ℓ_old)
  | .left v τ₁ => .left (v.substLoan ℓ_new ℓ_old) τ₁
  | .right τ₀ v => .right τ₀ (v.substLoan ℓ_new ℓ_old)
  | v => v

/-- Substitute borrow-free `.sym σ_old` with value `w` inside `v`. -/
def substSym (σ_old : LLBCSharp.SymId) (w : GVal) : GVal → GVal
  | .sym σ τ => if σ == σ_old then w else .sym σ τ
  | .borrowMut ℓ v => .borrowMut ℓ (substSym σ_old w v)
  | .loanShr ℓ v => .loanShr ℓ (substSym σ_old w v)
  | .pair v₀ v₁ => .pair (substSym σ_old w v₀) (substSym σ_old w v₁)
  | .left v τ₁ => .left (substSym σ_old w v) τ₁
  | .right τ₀ v => .right τ₀ (substSym σ_old w v)
  | v => v

/-- Rename `.symB σ_old` to `.symB σ_new` inside `v`. -/
def substSymB (σ_new σ_old : LLBCSharp.SymId) : GVal → GVal
  | .symB σ τ => .symB (if σ == σ_old then σ_new else σ) τ
  | .borrowMut ℓ v => .borrowMut ℓ (v.substSymB σ_new σ_old)
  | .loanShr ℓ v => .loanShr ℓ (v.substSymB σ_new σ_old)
  | .pair v₀ v₁ => .pair (v₀.substSymB σ_new σ_old) (v₁.substSymB σ_new σ_old)
  | .left v τ₁ => .left (v.substSymB σ_new σ_old) τ₁
  | .right τ₀ v => .right τ₀ (v.substSymB σ_new σ_old)
  | v => v

/-- Whether `v` contains no loans (`loanMut`/`loanShr`) anywhere inside (recursive). -/
def hasNoLoansGen : GVal → Bool
  | .lit _ | .unit | .bot _ | .ignored _ | .sym _ _ | .symB _ _
  | .borrowShr _ _ | .resBorrowMut _ _ => true
  | .left v _ | .right _ v | .borrowMut _ v => v.hasNoLoansGen
  | .pair v₀ v₁ => v₀.hasNoLoansGen && v₁.hasNoLoansGen
  | .loanMut _ _ | .loanShr _ _ => false

/-- Whether `v` has a shared or reserved borrow outside any `.loanShr` wrapper. -/
def hasTopBorrowShrResGen : GVal → Bool
  | .borrowShr _ _ | .resBorrowMut _ _ => true
  | .pair v₀ v₁ => v₀.hasTopBorrowShrResGen || v₁.hasTopBorrowShrResGen
  | .left v _ | .right _ v | .borrowMut _ v => v.hasTopBorrowShrResGen
  | _ => false

/-- Whether `v` contains no borrows, bottoms, `.symB`, or `.ignored` (mirroring `Val.hasNoBorrowsOrBot`). -/
def hasNoBorrowsOrBotGen : GVal → Bool
  | .lit _ | .unit | .loanMut _ _ | .sym _ _ => true
  | .left v _ | .right _ v | .loanShr _ v => v.hasNoBorrowsOrBotGen
  | .pair v₀ v₁ => v₀.hasNoBorrowsOrBotGen && v₁.hasNoBorrowsOrBotGen
  | .bot _ | .borrowMut _ _ | .borrowShr _ _ | .resBorrowMut _ _ | .symB _ _ | .ignored _ => false

/-- Whether `v` is a `.symB` node. -/
def isSymBGen : GVal → Bool
  | .symB _ _ => true
  | _ => false

end GVal

/-- Lower a `GVal` to a concrete `LLBCSharp.Val` under `θ : TySubst`, optionally expanding
    flat borrow-bearing `.symB σ τ` of concrete type `.refMut _ τ_in` (`!τ_in.hasBorrows`)
    into `.borrowMut (loanOf σ) (.sym σ τ_in)` when `expandRefMut = true`. -/
def substGValWith (expandRefMut : Bool) (loanOf : LLBCSharp.SymId → LLBC.Loan)
    (θ : TySubst) : GVal → LLBCSharp.Val
  | .lit l => .lit (LLBCSharp.toSymbolicLit l)
  | .unit => .unit
  | .bot τ => .bot (substGTySym θ τ)
  | .ignored τ => .ignored (substGTySym θ τ)
  | .pair v₀ v₁ => .pair (substGValWith expandRefMut loanOf θ v₀) (substGValWith expandRefMut loanOf θ v₁)
  | .left v τ₁ => .left (substGValWith expandRefMut loanOf θ v) (substGTySym θ τ₁)
  | .right τ₀ v => .right (substGValWith expandRefMut loanOf θ v) (substGTySym θ τ₀)
  | .sym σ τ => .sym σ (substGTySym θ τ)
  | .symB σ τ =>
    let τs := substGTySym θ τ
    if expandRefMut then
      match τs with
      | .refMut _ τ_in =>
        if !τ_in.hasBorrows then .borrowMut (loanOf σ) (.sym σ τ_in) else .symB σ τs
      | _ => if τs.hasBorrows then .symB σ τs else .sym σ τs
    else
      if τs.hasBorrows then .symB σ τs else .sym σ τs
  | .borrowMut ℓ v => .borrowMut ℓ (substGValWith expandRefMut loanOf θ v)
  | .loanMut ℓ τ => .loanMut ℓ (substGTySym θ τ)
  | .borrowShr ℓ τ => .borrowShr ℓ (substGTySym θ τ)
  | .loanShr ℓ v => .loanShr ℓ (substGValWith expandRefMut loanOf θ v)
  | .resBorrowMut ℓ τ => .borrowRes ℓ (substGTySym θ τ)

/-- Lower a `GVal` to a concrete `LLBCSharp.Val` under `θ : TySubst` (nested/DAG mode,
    keeping `.symB` unexpanded as `.symB σ (substGTySym θ τ)` when borrow-bearing). -/
def substGVal (θ : TySubst) : GVal → LLBCSharp.Val :=
  substGValWith false (fun _ => 0) θ

theorem substGValWith_ty (expandRefMut : Bool) (loanOf : LLBCSharp.SymId → LLBC.Loan)
    (θ : TySubst) :
    ∀ v : GVal, LLBCSharp.EqUpToRegions (substGValWith expandRefMut loanOf θ v).ty (substGTySym θ v.ty)
  | .lit l => by cases l <;> exact .refl _
  | .unit | .bot _ | .ignored _ | .loanMut _ _ | .borrowShr _ _ | .resBorrowMut _ _ | .sym _ _ =>
    .refl _
  | .symB σ τ => by
    dsimp only [substGValWith, GVal.ty]
    cases expandRefMut
    · simp only [Bool.false_eq_true, ↓reduceIte]
      cases (substGTySym θ τ).hasBorrows <;> exact .refl _
    · simp only [↓reduceIte]
      cases hτ : substGTySym θ τ with
      | refMut ρ τ_in =>
        dsimp only []
        cases !τ_in.hasBorrows
        · exact .refl _
        · exact .refMut 0 ρ (.refl τ_in)
      | _ => cases LLBCSharp.Ty.hasBorrows _ <;> exact .refl _
  | .pair v₀ v₁ => by
    simpa [substGValWith, LLBCSharp.Val.ty, GVal.ty, substGTySym, substGTy, LLBCSharp.toSymbolicTy] using
      LLBCSharp.EqUpToRegions.pair
        (substGValWith_ty expandRefMut loanOf θ v₀) (substGValWith_ty expandRefMut loanOf θ v₁)
  | .left v τ₁ => by
    simpa [substGValWith, LLBCSharp.Val.ty, GVal.ty, substGTySym, substGTy, LLBCSharp.toSymbolicTy] using
      LLBCSharp.EqUpToRegions.sum (substGValWith_ty expandRefMut loanOf θ v) (.refl _)
  | .right τ₀ v => by
    simpa [substGValWith, LLBCSharp.Val.ty, GVal.ty, substGTySym, substGTy, LLBCSharp.toSymbolicTy] using
      LLBCSharp.EqUpToRegions.sum (.refl _) (substGValWith_ty expandRefMut loanOf θ v)
  | .borrowMut _ v => by
    simpa [substGValWith, LLBCSharp.Val.ty, GVal.ty, substGTySym, substGTy, LLBCSharp.toSymbolicTy] using
      LLBCSharp.EqUpToRegions.refMut 0 0 (substGValWith_ty expandRefMut loanOf θ v)
  | .loanShr _ v => substGValWith_ty expandRefMut loanOf θ v

theorem substGVal_ty (θ : TySubst) : ∀ v : GVal, (substGVal θ v).ty = substGTySym θ v.ty
  | .lit l => by cases l <;> rfl
  | .unit | .bot _ | .ignored _ | .loanMut _ _ | .borrowShr _ _ | .resBorrowMut _ _ | .sym _ _ => rfl
  | .symB σ τ => by
    dsimp only [substGVal, substGValWith, GVal.ty]
    cases (substGTySym θ τ).hasBorrows <;> rfl
  | .pair v₀ v₁ => by
    have ih₀ := substGVal_ty θ v₀
    have ih₁ := substGVal_ty θ v₁
    simpa [substGVal, substGValWith, LLBCSharp.Val.ty, GVal.ty, substGTySym, substGTy,
      LLBCSharp.toSymbolicTy] using And.intro ih₀ ih₁
  | .left v τ₁ => by
    have ih := substGVal_ty θ v
    simpa [substGVal, substGValWith, LLBCSharp.Val.ty, GVal.ty, substGTySym, substGTy,
      LLBCSharp.toSymbolicTy] using ih
  | .right τ₀ v => by
    have ih := substGVal_ty θ v
    simpa [substGVal, substGValWith, LLBCSharp.Val.ty, GVal.ty, substGTySym, substGTy,
      LLBCSharp.toSymbolicTy] using ih
  | .borrowMut _ v => by
    have ih := substGVal_ty θ v
    simpa [substGVal, substGValWith, LLBCSharp.Val.ty, GVal.ty, substGTySym, substGTy,
      LLBCSharp.toSymbolicTy] using ih
  | .loanShr _ v => substGVal_ty θ v

private theorem sizeof_eq_of_eqUpToRegions :
    ∀ {τ₁ τ₂ : LLBCSharp.Ty}, LLBCSharp.EqUpToRegions τ₁ τ₂ → τ₁.sizeof = τ₂.sizeof
  | _, _, .bool | _, _, .int | _, _, .unit => rfl
  | _, _, .pair h₀ h₁ => by
    simp [LLBCSharp.Ty.sizeof, sizeof_eq_of_eqUpToRegions h₀, sizeof_eq_of_eqUpToRegions h₁]
  | _, _, .sum h₀ h₁ => by
    simp [LLBCSharp.Ty.sizeof, sizeof_eq_of_eqUpToRegions h₀, sizeof_eq_of_eqUpToRegions h₁]
  | _, _, .ref _ _ _ | _, _, .refMut _ _ _ | _, _, .rawPtr _ => rfl
  | _, _, .unsafeCell h => by simpa [LLBCSharp.Ty.sizeof] using sizeof_eq_of_eqUpToRegions h
  | _, _, .adt h => h.sizeof_eq

theorem substGValWith_sizeof_of_sizeEq (expandRefMut : Bool) (loanOf : LLBCSharp.SymId → LLBC.Loan)
    (θ : TySubst) {v : GVal} {τ : GTy} (h : SizeEq v.ty τ) :
    (substGValWith expandRefMut loanOf θ v).sizeof = (substGTySym θ τ).sizeof := by
  rw [← LLBCSharp.Val.sizeof_ty, sizeof_eq_of_eqUpToRegions (substGValWith_ty expandRefMut loanOf θ v)]
  exact sizeof_substGTySym_eq_of_sizeEq h θ

theorem substGVal_sizeof_of_sizeEq (θ : TySubst) {v : GVal} {τ : GTy} (h : SizeEq v.ty τ) :
    (substGVal θ v).sizeof = (substGTySym θ τ).sizeof :=
  substGValWith_sizeof_of_sizeEq false (fun _ => 0) θ h

theorem substGValWith_hasOuterLoan (expandRefMut : Bool) (loanOf : LLBCSharp.SymId → LLBC.Loan)
    (θ : TySubst) :
    ∀ v : GVal, (substGValWith expandRefMut loanOf θ v).hasOuterLoan = v.hasOuterLoan
  | .lit l => by cases l <;> rfl
  | .unit | .bot _ | .ignored _ | .borrowMut _ _ | .borrowShr _ _ | .resBorrowMut _ _
  | .loanMut _ _ | .loanShr _ _ | .sym _ _ => rfl
  | .symB _ τ => by
    dsimp only [substGValWith, GVal.hasOuterLoan]
    cases expandRefMut
    · cases (substGTySym θ τ).hasBorrows <;> rfl
    · cases hτ : substGTySym θ τ
      all_goals
        first | (cases LLBCSharp.Ty.hasBorrows _ <;> rfl) | (dsimp only; cases !LLBCSharp.Ty.hasBorrows _ <;> rfl)
  | .pair v₀ v₁ => by
    simp [substGValWith, LLBCSharp.Val.hasOuterLoan, GVal.hasOuterLoan,
      substGValWith_hasOuterLoan expandRefMut loanOf θ v₀,
      substGValWith_hasOuterLoan expandRefMut loanOf θ v₁]
  | .left v _ => by
    simpa [substGValWith, LLBCSharp.Val.hasOuterLoan, GVal.hasOuterLoan] using
      substGValWith_hasOuterLoan expandRefMut loanOf θ v
  | .right _ v => by
    simpa [substGValWith, LLBCSharp.Val.hasOuterLoan, GVal.hasOuterLoan] using
      substGValWith_hasOuterLoan expandRefMut loanOf θ v

theorem substGValWith_canMove (expandRefMut : Bool) (loanOf : LLBCSharp.SymId → LLBC.Loan)
    (θ : TySubst) {v : GVal} (h : v.canMove = true) :
    (substGValWith expandRefMut loanOf θ v).canMove = true := by
  induction v with
  | lit _ | unit | borrowShr _ _ | sym _ _ => rfl
  | symB σ τ =>
    dsimp only [substGValWith]
    cases expandRefMut
    · cases (substGTySym θ τ).hasBorrows <;> rfl
    · cases substGTySym θ τ
      all_goals
        first | (cases LLBCSharp.Ty.hasBorrows _ <;> rfl) | (dsimp only; cases !LLBCSharp.Ty.hasBorrows _ <;> rfl)
  | pair v₀ v₁ ih₀ ih₁ =>
    simp only [GVal.canMove, Bool.and_eq_true] at h
    simp [substGValWith, LLBCSharp.Val.canTakeMutBor, ih₀ h.1, ih₁ h.2]
  | left v _ ih | right _ v ih | borrowMut _ v ih =>
    simpa [GVal.canMove, substGValWith, LLBCSharp.Val.canTakeMutBor] using ih h
  | bot _ | ignored _ | loanMut _ _ | loanShr _ _ | resBorrowMut _ _ => cases h

theorem substGVal_canMove (θ : TySubst) {v : GVal} (h : v.canMove = true) :
    (substGVal θ v).canMove = true :=
  substGValWith_canMove false (fun _ => 0) θ h

/-- Generic symbolic/pending projector entry inside `GRegionAbs.projs`. -/
inductive GAbsProj where
  | projLoans (σ : LLBCSharp.SymId) (τ : GTy) (R : List LLBC.RegionVar)
  | projBorrows (σ : LLBCSharp.SymId) (τ : GTy) (R : List LLBC.RegionVar)
  | pendingProjLoans (ℓ : LLBC.Loan) (τ : GTy) (R : List LLBC.RegionVar)
  | pendingProjBorrows (ℓ : LLBC.Loan) (τ : GTy) (R : List LLBC.RegionVar)
  deriving DecidableEq, Repr, Inhabited

namespace GAbsProj

def ty : GAbsProj → GTy
  | .projLoans _ τ _ | .projBorrows _ τ _
  | .pendingProjLoans _ τ _ | .pendingProjBorrows _ τ _ => τ

def regions : GAbsProj → List LLBC.RegionVar
  | .projLoans _ _ R | .projBorrows _ _ R
  | .pendingProjLoans _ _ R | .pendingProjBorrows _ _ R => R

def containsLoan (ℓ : LLBC.Loan) : GAbsProj → Bool
  | .pendingProjLoans ℓ' _ _ | .pendingProjBorrows ℓ' _ _ => ℓ == ℓ'
  | _ => false

def containsSym (σ : LLBCSharp.SymId) : GAbsProj → Bool
  | .projLoans σ' _ _ | .projBorrows σ' _ _ => σ == σ'
  | _ => false

def isPending : GAbsProj → Bool
  | .pendingProjLoans _ _ _ | .pendingProjBorrows _ _ _ => true
  | _ => false

def isActiveProj : GAbsProj → Bool
  | .projLoans _ _ _ | .pendingProjLoans _ _ _ | .pendingProjBorrows _ _ _ => true
  | _ => false

def substLoan (ℓ_new ℓ_old : LLBC.Loan) : GAbsProj → GAbsProj
  | .pendingProjLoans ℓ τ R => .pendingProjLoans (if ℓ == ℓ_old then ℓ_new else ℓ) τ R
  | .pendingProjBorrows ℓ τ R => .pendingProjBorrows (if ℓ == ℓ_old then ℓ_new else ℓ) τ R
  | p => p

def substSymB (σ_new σ_old : LLBCSharp.SymId) : GAbsProj → GAbsProj
  | .projLoans σ τ R => .projLoans (if σ == σ_old then σ_new else σ) τ R
  | .projBorrows σ τ R => .projBorrows (if σ == σ_old then σ_new else σ) τ R
  | p => p

def resolvePendingLoan (ℓ : LLBC.Loan) (σ_new : LLBCSharp.SymId) : GAbsProj → GAbsProj
  | .pendingProjLoans ℓ' τ R =>
    if ℓ' == ℓ then .projLoans σ_new τ R else .pendingProjLoans ℓ' τ R
  | p => p

def isPendingProjBorrowsGen : GAbsProj → Bool
  | .pendingProjBorrows _ _ _ => true
  | _ => false

def isProjLoansGen : GAbsProj → Bool
  | .projLoans _ _ _ => true
  | _ => false

def isProjBorrowsGen : GAbsProj → Bool
  | .projBorrows _ _ _ => true
  | _ => false

end GAbsProj

/-- Generic region abstraction (`isImplicit` marks `pipe_{r_α}` / `main_{r_α}` introduced for
    a generic type parameter `tp` with `noBorrows = false`). -/
structure GRegionAbs where
  absId : LLBCSharp.AbsId
  regions : List LLBC.RegionVar := []
  vals : List GVal := []
  projs : List GAbsProj := []
  waitsOn : List LLBCSharp.AbsId := []
  edgeOutIds : List LLBCSharp.AbsId := []
  isImplicit : Bool := false
  isPipe : Bool := false
  noPureShr : Bool := false
  deriving DecidableEq, Repr, Inhabited

namespace GRegionAbs

def containsLoan (ℓ : LLBC.Loan) (A : GRegionAbs) : Bool :=
  A.vals.any (GVal.containsLoan ℓ) || A.projs.any (GAbsProj.containsLoan ℓ)

def containsLoanMut (ℓ : LLBC.Loan) (A : GRegionAbs) : Bool :=
  A.vals.any (GVal.containsLoanMut ℓ)

def containsLoanShr (ℓ : LLBC.Loan) (A : GRegionAbs) : Bool :=
  A.vals.any (GVal.containsLoanShr ℓ)

def containsBorrowMut (ℓ : LLBC.Loan) (A : GRegionAbs) : Bool :=
  A.vals.any (GVal.containsBorrowMut ℓ)

def countBorrowMut (ℓ : LLBC.Loan) (A : GRegionAbs) : Nat :=
  (A.vals.map (GVal.countBorrowMut ℓ)).sum

def containsBorrowShrRes (ℓ : LLBC.Loan) (A : GRegionAbs) : Bool :=
  A.vals.any (GVal.containsBorrowShrRes ℓ)

def containsBorrowRes (ℓ : LLBC.Loan) (A : GRegionAbs) : Bool :=
  A.vals.any (GVal.containsBorrowRes ℓ)

def isStatic (A : GRegionAbs) : Bool :=
  !A.isImplicit && (A.regions == [LLBCSharp.staticRegion])

def containsSym (σ : LLBCSharp.SymId) (A : GRegionAbs) : Bool :=
  A.vals.any (GVal.containsSym σ) || A.projs.any (GAbsProj.containsSym σ)

def hasNoActiveLoans (A : GRegionAbs) : Bool :=
  A.vals.all GVal.hasNoLoansGen && !A.projs.any GAbsProj.isActiveProj

def projLoansData (A : GRegionAbs) : List (LLBCSharp.SlotKey × GTy) :=
  A.projs.filterMap fun
    | .projLoans σ τ R => some (.symProj σ R, τ)
    | _ => none

def projBorrowsData (A : GRegionAbs) : List (LLBCSharp.SlotKey × GTy) :=
  A.projs.filterMap fun
    | .projBorrows σ τ R => some (.symProj σ R, τ)
    | _ => none

def pendingProjLoansData (A : GRegionAbs) : List (LLBCSharp.SlotKey × GTy) :=
  A.projs.filterMap fun
    | .pendingProjLoans ℓ τ R => some (.pending ℓ R, τ)
    | _ => none

def pendingProjBorrowsData (A : GRegionAbs) : List (LLBCSharp.SlotKey × GTy) :=
  A.projs.filterMap fun
    | .pendingProjBorrows ℓ τ R => some (.pending ℓ R, τ)
    | _ => none

def uniqProjCancelGen (A₀ A₁ : GRegionAbs) : Bool :=
  (List.range A₀.projs.length).all (fun i₀ =>
    (List.range A₀.projs.length).all (fun j₀ =>
      if i₀ == j₀ then true
      else match A₀.projs[i₀]?, A₀.projs[j₀]? with
      | some (.projLoans σ _ R₀), some (.projLoans σ' _ R₀') =>
        if σ == σ' then
          A₁.projs.all (fun p₁ =>
            match p₁ with
            | .projBorrows σ₁ _ R₁ =>
              if σ₁ == σ then !(R₀.any (R₁.contains ·) && R₀'.any (R₁.contains ·))
              else true
            | _ => true)
        else true
      | _, _ => true)) &&
  (List.range A₁.projs.length).all (fun i₁ =>
    (List.range A₁.projs.length).all (fun j₁ =>
      if i₁ == j₁ then true
      else match A₁.projs[i₁]?, A₁.projs[j₁]? with
      | some (.projBorrows σ _ R₁), some (.projBorrows σ' _ R₁') =>
        if σ == σ' then
          A₀.projs.all (fun p₀ =>
            match p₀ with
            | .projLoans σ₀ _ R₀ =>
              if σ₀ == σ then !(R₀.any (R₁.contains ·) && R₀.any (R₁'.contains ·))
              else true
            | _ => true)
        else true
      | _, _ => true))

def substLoan (ℓ_new ℓ_old : LLBC.Loan) (A : GRegionAbs) : GRegionAbs :=
  { A with
    vals := A.vals.map (GVal.substLoan ℓ_new ℓ_old)
    projs := A.projs.map (GAbsProj.substLoan ℓ_new ℓ_old) }

def substSymB (σ_new σ_old : LLBCSharp.SymId) (A : GRegionAbs) : GRegionAbs :=
  { A with
    vals := A.vals.map (GVal.substSymB σ_new σ_old)
    projs := A.projs.map (GAbsProj.substSymB σ_new σ_old) }

end GRegionAbs

/-- Ordered association-list insert/update preserving key order. -/
def assocSet {α β : Type} [BEq α] (k : α) (v : β) : List (α × β) → List (α × β)
  | [] => [(k, v)]
  | (k', v') :: rest => if k' == k then (k, v) :: rest else (k', v') :: assocSet k v rest

/-- Ordered association-list delete. -/
def assocErase {α β : Type} [BEq α] (k : α) : List (α × β) → List (α × β)
  | [] => []
  | (k', v') :: rest => if k' == k then assocErase k rest else (k', v') :: assocErase k rest

/-- Generic symbolic execution state. -/
structure GState where
  env : List (LLBCSharp.Ident × GVal) := []
  abs : List GRegionAbs := []
  nextLoan : Nat := 0
  nextSym : Nat := 0
  nextAbs : Nat := 0
  deriving DecidableEq, Repr, Inhabited

namespace GState

def lookupIdent? (Ω : GState) (id : LLBCSharp.Ident) : Option GVal := Ω.env.lookup id
def lookupVar? (Ω : GState) (x : LLBC.Var) : Option GVal := Ω.lookupIdent? (.var x)
def setIdent (Ω : GState) (id : LLBCSharp.Ident) (v : GVal) : GState := { Ω with env := assocSet id v Ω.env }
def updateVar (Ω : GState) (x : LLBC.Var) (v : GVal) : GState := Ω.setIdent (.var x) v
def eraseIdent (Ω : GState) (id : LLBCSharp.Ident) : GState := { Ω with env := assocErase id Ω.env }
def inDom (Ω : GState) (x : LLBC.Var) : Prop := (Ω.lookupVar? x).isSome = true
def lookupAbs? (Ω : GState) (aid : LLBCSharp.AbsId) : Option GRegionAbs := Ω.abs.find? (fun A => A.absId == aid)
def updateAbs (Ω : GState) (aid : LLBCSharp.AbsId) (vals' : List GVal) (projs' : List GAbsProj) : GState :=
  { Ω with abs := Ω.abs.map (fun A => if A.absId == aid then { A with vals := vals', projs := projs' } else A) }
def updateAbsVals (Ω : GState) (aid : LLBCSharp.AbsId) (vals' : List GVal) : GState :=
  { Ω with abs := Ω.abs.map (fun A => if A.absId == aid then { A with vals := vals' } else A) }
def updateAbsProjs (Ω : GState) (aid : LLBCSharp.AbsId) (projs' : List GAbsProj) : GState :=
  { Ω with abs := Ω.abs.map (fun A => if A.absId == aid then { A with projs := projs' } else A) }
def updateAbsNoPureShr (Ω : GState) (aid : LLBCSharp.AbsId) (b : Bool) : GState :=
  { Ω with abs := Ω.abs.map (fun A => if A.absId == aid then { A with noPureShr := b } else A) }
def removeAbs (Ω : GState) (aid : LLBCSharp.AbsId) : GState :=
  { Ω with abs := Ω.abs.filter (fun A => A.absId != aid) }
def pushAbs (Ω : GState) (A : GRegionAbs) : GState := { Ω with abs := Ω.abs ++ [A] }
def pushAbsList (Ω : GState) (As : List GRegionAbs) : GState := { Ω with abs := Ω.abs ++ As }
def removeWaitsOnAll (Ω : GState) (aid : LLBCSharp.AbsId) : GState :=
  { Ω with abs := Ω.abs.map (fun A => { A with waitsOn := A.waitsOn.filter (· != aid) }) }
def rewriteWaitsOnAll (Ω : GState) (aid_new aid_old : LLBCSharp.AbsId) : GState :=
  { Ω with abs := Ω.abs.map (fun A =>
      { A with waitsOn := (A.waitsOn.map (fun w => if w == aid_old then aid_new else w)).eraseDups }) }
def UniqueAbsAt (Ω : GState) (aid : LLBCSharp.AbsId) : Prop := (Ω.abs.filter (fun A => A.absId == aid)).length ≤ 1
def containsLoan (Ω : GState) (ℓ : LLBC.Loan) : Bool :=
  Ω.env.any (fun p => p.2.containsLoan ℓ) || Ω.abs.any (GRegionAbs.containsLoan ℓ)
def containsLoanMut (Ω : GState) (ℓ : LLBC.Loan) : Bool :=
  Ω.env.any (fun p => p.2.containsLoanMut ℓ) || Ω.abs.any (GRegionAbs.containsLoanMut ℓ)
def containsBorrowMut (Ω : GState) (ℓ : LLBC.Loan) : Bool :=
  Ω.env.any (fun p => p.2.containsBorrowMut ℓ) || Ω.abs.any (GRegionAbs.containsBorrowMut ℓ)
def containsLoanShr (Ω : GState) (ℓ : LLBC.Loan) : Bool :=
  Ω.env.any (fun p => p.2.containsLoanShr ℓ) ||
    Ω.abs.any (GRegionAbs.containsLoanShr ℓ)

/-- Decidable active-lookup `.loanShr ℓ` check (respecting `lookupIdent?` shadowing and non-erased
    explicit/static abstractions) that lowers unconditionally to `State.containsLoanShr`. -/
def hasLiveLoanShr (Ω : GState) (ℓ : LLBC.Loan) : Bool :=
  (Ω.env.map Prod.fst).any (fun id =>
    match Ω.lookupIdent? id with
    | some w => w.containsLoanShr ℓ
    | none => false) ||
  Ω.abs.any (fun B => !B.isImplicit && B.containsLoanShr ℓ)
def containsBorrowShrRes (Ω : GState) (ℓ : LLBC.Loan) : Bool :=
  Ω.env.any (fun p => p.2.containsBorrowShrRes ℓ) || Ω.abs.any (GRegionAbs.containsBorrowShrRes ℓ)
def containsBorrowRes (Ω : GState) (ℓ : LLBC.Loan) : Bool :=
  Ω.env.any (fun p => p.2.containsBorrowRes ℓ) || Ω.abs.any (GRegionAbs.containsBorrowRes ℓ)
def containsSym (Ω : GState) (σ : LLBCSharp.SymId) : Bool :=
  Ω.env.any (fun p => p.2.containsSym σ) || Ω.abs.any (GRegionAbs.containsSym σ)
def hasAbsId (Ω : GState) (aid : LLBCSharp.AbsId) : Bool := Ω.abs.any (fun A => A.absId == aid)
def FreshLoan (Ω : GState) (ℓ : LLBC.Loan) : Prop := Ω.containsLoan ℓ = false
def FreshSym (Ω : GState) (σ : LLBCSharp.SymId) : Prop := Ω.containsSym σ = false
def FreshAbsId (Ω : GState) (aid : LLBCSharp.AbsId) : Prop := Ω.hasAbsId aid = false
def absCountBorrowMut (Ω : GState) (ℓ : LLBC.Loan) : Nat :=
  (Ω.abs.map (GRegionAbs.countBorrowMut ℓ)).sum
def AtMostOneBorrowMut (Ω : GState) (ℓ : LLBC.Loan) : Prop :=
  (∀ id v, Ω.lookupIdent? id = some v → v.countBorrowMut ℓ ≤ 1) ∧
  (∀ id₁ id₂ v₁ v₂, id₁ ≠ id₂ → Ω.lookupIdent? id₁ = some v₁ → Ω.lookupIdent? id₂ = some v₂ →
    v₁.containsBorrowMut ℓ = true → v₂.containsBorrowMut ℓ = false) ∧
  Ω.absCountBorrowMut ℓ ≤ 1 ∧
  ¬ ((∃ id v, Ω.lookupIdent? id = some v ∧ v.containsBorrowMut ℓ = true) ∧ 1 ≤ Ω.absCountBorrowMut ℓ)
def ValidSubstLoan (Ω : GState) (ℓ : LLBC.Loan) : Prop :=
  (Ω.containsLoanMut ℓ = true ∧ Ω.AtMostOneBorrowMut ℓ ∧
    Ω.containsLoanShr ℓ = false ∧ Ω.containsBorrowShrRes ℓ = false) ∨
  (Ω.containsLoanShr ℓ = true ∧ Ω.containsLoanMut ℓ = false ∧ Ω.containsBorrowMut ℓ = false)
def resolvePendingLoanProjs (Ω : GState) (ℓ : LLBC.Loan) (σ_new : LLBCSharp.SymId) : GState :=
  { Ω with abs := Ω.abs.map fun B => { B with projs := B.projs.map (GAbsProj.resolvePendingLoan ℓ σ_new) } }
def substLoan (Ω : GState) (ℓ_new ℓ_old : LLBC.Loan) : GState :=
  { Ω with env := Ω.env.map (fun (id, v) => (id, v.substLoan ℓ_new ℓ_old)), abs := Ω.abs.map (GRegionAbs.substLoan ℓ_new ℓ_old) }
def substSym (Ω : GState) (σ_old : LLBCSharp.SymId) (w : GVal) : GState :=
  { Ω with env := Ω.env.map (fun (id, v) => (id, GVal.substSym σ_old w v)), abs := Ω.abs.map (fun A => { A with vals := A.vals.map (GVal.substSym σ_old w) }) }
def substSymB (Ω : GState) (σ_new σ_old : LLBCSharp.SymId) : GState :=
  { Ω with env := Ω.env.map (fun (id, v) => (id, v.substSymB σ_new σ_old)), abs := Ω.abs.map (GRegionAbs.substSymB σ_new σ_old) }
def hasNoEnvOrValsSym (Ω : GState) (σ : LLBCSharp.SymId) : Bool :=
  Ω.env.all (fun p => !p.2.containsSym σ) &&
  Ω.abs.all (fun A => A.vals.all (fun v => !v.containsSym σ))
def waitsReachableAux (abs : List GRegionAbs) : Nat → LLBCSharp.AbsId → LLBCSharp.AbsId → Bool
  | 0, _, _ => false
  | fuel + 1, src, dst =>
    match abs.find? (fun C => C.absId == src) with
    | some C => C.waitsOn.contains dst || C.waitsOn.any (fun w => waitsReachableAux abs fuel w dst)
    | none => false
def waitsReachable (Ω : GState) (src dst : LLBCSharp.AbsId) : Bool :=
  waitsReachableAux Ω.abs Ω.abs.length src dst
def bindVars (Ω : GState) : List (LLBC.Var × GVal) → GState
  | [] => Ω
  | (x, v) :: rest => (Ω.setIdent (.var x) v).bindVars rest
def bindBotVars (Ω : GState) : List (LLBC.Var × GTy) → GState
  | [] => Ω
  | (x, τ) :: rest => (Ω.setIdent (.var x) (.bot τ)).bindBotVars rest

private theorem le_foldl_max_aux {α : Type} (f : α → Nat) :
    ∀ (xs : List α) (init : Nat), init ≤ xs.foldl (fun m x => max m (f x)) init ∧
      ∀ x ∈ xs, f x ≤ xs.foldl (fun m x => max m (f x)) init
  | [], init => ⟨Nat.le_refl _, fun _ h => by cases h⟩
  | a :: rest, init => by
    have ih := le_foldl_max_aux f rest (max init (f a))
    refine ⟨Nat.le_trans (Nat.le_max_left _ _) ih.1, fun x hx => ?_⟩
    rcases List.mem_cons.mp hx with rfl | htl
    · exact Nat.le_trans (Nat.le_max_right _ _) ih.1
    · exact ih.2 x htl

def freshStaticId (Ω : GState) (ids : List LLBCSharp.AbsId) : LLBCSharp.AbsId :=
  max (Ω.abs.foldl (fun m A => max m A.absId) 0) (ids.foldl max 0) + 1

theorem freshStaticId_spec (Ω : GState) (ids : List LLBCSharp.AbsId) :
    Ω.freshStaticId ids ∉ ids ∧ Ω.FreshAbsId (Ω.freshStaticId ids) := by
  refine ⟨fun hmem => ?_, ?_⟩
  · have hle : Ω.freshStaticId ids ≤ ids.foldl max 0 :=
      (le_foldl_max_aux (fun x => x) ids 0).2 _ hmem
    have hmax : ids.foldl max 0 ≤ max (Ω.abs.foldl (fun m A => max m A.absId) 0) (ids.foldl max 0) :=
      Nat.le_max_right _ _
    exact Nat.not_succ_le_self _ (Nat.le_trans hle hmax)
  · dsimp only [FreshAbsId, hasAbsId, freshStaticId]
    rw [List.any_eq_false]
    intro A hA
    simp only [Bool.not_eq_true, beq_eq_false_iff_ne, ne_eq]
    intro heq
    have hle : A.absId ≤ Ω.abs.foldl (fun m B => max m B.absId) 0 :=
      (le_foldl_max_aux GRegionAbs.absId Ω.abs 0).2 A hA
    have hmax : Ω.abs.foldl (fun m B => max m B.absId) 0 ≤
        max (Ω.abs.foldl (fun m B => max m B.absId) 0) (ids.foldl max 0) :=
      Nat.le_max_left _ _
    have hlt := Nat.le_trans hle hmax
    rw [heq] at hlt
    exact Nat.not_succ_le_self _ hlt

end GState

theorem foldl_max_succ_not_mem (xs : List Nat) : xs.foldl max 0 + 1 ∉ xs := by
  intro hmem
  have hle : xs.foldl max 0 + 1 ≤ xs.foldl max 0 :=
    (GState.le_foldl_max_aux (fun x => x) xs 0).2 _ hmem
  omega

/-- Lower a generic region `ρ`: if `ρ` is the implicit region of some `tp ∈ tps`, return
    the concrete inner regions `(substGTySym θ (.tvar tp.id)).allRegions` (`[]` when
    borrow-free, `[c]` when 1-region borrow-bearing); otherwise keep `[ρ]`. -/
def mapRegion (tps : List TyParamDecl) (θ : TySubst) (ρ : LLBC.RegionVar) :
    List LLBC.RegionVar :=
  match tps.find? (fun tp => tp.implicitRegion == some ρ) with
  | some tp => (substGTySym θ (.tvar tp.id)).allRegions
  | none => [ρ]

/-- Lower a `GAbsProj` under `(tps, θ)`, dropping it (`none`) when its mapped regions are `[]`. -/
def substGAbsProj? (tps : List TyParamDecl) (θ : TySubst) :
    GAbsProj → Option LLBCSharp.AbsProj
  | .projLoans σ τ R =>
    let R' := R.flatMap (mapRegion tps θ)
    if R'.isEmpty then none else some (.projLoans σ (substGTySym θ τ) R')
  | .projBorrows σ τ R =>
    let R' := R.flatMap (mapRegion tps θ)
    if R'.isEmpty then none else some (.projBorrows σ (substGTySym θ τ) R')
  | .pendingProjLoans ℓ τ R =>
    let R' := R.flatMap (mapRegion tps θ)
    if R'.isEmpty then none else some (.pendingProjLoans ℓ (substGTySym θ τ) R')
  | .pendingProjBorrows ℓ τ R =>
    let R' := R.flatMap (mapRegion tps θ)
    if R'.isEmpty then none else some (.pendingProjBorrows ℓ (substGTySym θ τ) R')

/-- Whether an implicit generic `GRegionAbs` collapses to empty regions under `(tps, θ)`. -/
def GRegionAbs.isErased (tps : List TyParamDecl) (θ : TySubst) (A : GRegionAbs) : Bool :=
  A.isImplicit && (A.regions.flatMap (mapRegion tps θ)).isEmpty

/-- Lower a `GRegionAbs` under `(tps, θ)`, erasing vacuous implicit abstractions,
    pruning erased `absId`s from `waitsOn`/`edgeOutIds`, and optionally expanding
    flat `.refMut _ τ_in` projectors when `expandRefMut = true`. -/
def substGRegionAbsWith? (expandRefMut : Bool) (loanOf : LLBCSharp.SymId → LLBC.Loan)
    (tps : List TyParamDecl) (θ : TySubst)
    (keptIds : List LLBCSharp.AbsId) (A : GRegionAbs) : Option LLBCSharp.RegionAbs :=
  if A.isErased tps θ then none
  else
    let mappedVals := A.vals.map (substGValWith expandRefMut loanOf θ)
    let extraVals : List LLBCSharp.Val :=
      if expandRefMut then
        A.projs.filterMap fun
          | .projBorrows σ τ R =>
            let R' := R.flatMap (mapRegion tps θ)
            match substGTySym θ τ with
            | .refMut _ τ_in =>
              if !R'.isEmpty && !τ_in.hasBorrows then some (.borrowMut (loanOf σ) (.ignored τ_in)) else none
            | _ => none
          | .projLoans σ τ R =>
            let R' := R.flatMap (mapRegion tps θ)
            match substGTySym θ τ with
            | .refMut _ τ_in =>
              if !R'.isEmpty && !τ_in.hasBorrows then some (.loanMut (loanOf σ) τ_in) else none
            | _ => none
          | _ => none
      else []
    let mappedProjs : List LLBCSharp.AbsProj :=
      if expandRefMut then
        A.projs.filterMap fun p =>
          match p with
          | .projBorrows _ τ R =>
            let R' := R.flatMap (mapRegion tps θ)
            match substGTySym θ τ with
            | .refMut _ τ_in =>
              if !R'.isEmpty && !τ_in.hasBorrows then none else substGAbsProj? tps θ p
            | _ => substGAbsProj? tps θ p
          | .projLoans _ τ R =>
            let R' := R.flatMap (mapRegion tps θ)
            match substGTySym θ τ with
            | .refMut _ τ_in =>
              if !R'.isEmpty && !τ_in.hasBorrows then none else substGAbsProj? tps θ p
            | _ => substGAbsProj? tps θ p
          | _ => substGAbsProj? tps θ p
      else
        A.projs.filterMap (substGAbsProj? tps θ)
    some
      { absId := A.absId
        regions := A.regions.flatMap (mapRegion tps θ)
        vals := mappedVals ++ extraVals
        projs := mappedProjs
        waitsOn := A.waitsOn.filter (keptIds.contains ·)
        edgeOutTys := (A.edgeOutIds.filter (keptIds.contains ·)).map (·, [])
        noPureShr := A.noPureShr }

/-- Lower a `GRegionAbs` under `(tps, θ)` (nested/DAG mode). -/
def substGRegionAbs? (tps : List TyParamDecl) (θ : TySubst)
    (keptIds : List LLBCSharp.AbsId) (A : GRegionAbs) : Option LLBCSharp.RegionAbs :=
  substGRegionAbsWith? false (fun _ => 0) tps θ keptIds A

/-- Lower a `GState` to a concrete `LLBCSharp.State` with configurable `.refMut` expansion. -/
def substGStateWith (expandRefMut : Bool) (loanOf : LLBCSharp.SymId → LLBC.Loan)
    (tps : List TyParamDecl) (θ : TySubst) (Ω : GState) : LLBCSharp.State :=
  let env' : LLBCSharp.Env :=
    Ω.env.foldr (fun (id, v) m =>
        Iris.Std.PartialMap.insert (M := LLBCSharp.StateF) m id (substGValWith expandRefMut loanOf θ v))
      (Iris.Std.PartialMap.empty (M := LLBCSharp.StateF))
  let keptIds := (Ω.abs.filter (fun A => !A.isErased tps θ)).map GRegionAbs.absId
  { env := env'
    abs := Ω.abs.filterMap (substGRegionAbsWith? expandRefMut loanOf tps θ keptIds) }

/-- Lower a `GState` to a concrete `LLBCSharp.State`, mapping values, regions, and abstractions
    while erasing vacuous implicit abstractions and pruning their IDs from `waitsOn`/`edgeOutIds`. -/
def substGState (tps : List TyParamDecl) (θ : TySubst) (Ω : GState) : LLBCSharp.State :=
  substGStateWith false (fun _ => 0) tps θ Ω

/-! ## Section 2: `GHole`, `ResolvePlaceGen`, `ReadPlaceGen`, & `UpdatePlaceGen` -/

/-- Generic value/state hole (`GHole`). -/
inductive GHole where
  | hole
  | pairL (h : GHole) (v₁ : GVal)
  | pairR (v₀ : GVal) (h : GHole)
  | sumLeft (h : GHole) (τ₁ : GTy)
  | sumRight (τ₀ : GTy) (h : GHole)
  | borrowMut (ℓ : LLBC.Loan) (h : GHole)
  | loanShr (ℓ : LLBC.Loan) (h : GHole)
  | inVar (x : LLBCSharp.Ident) (h : GHole)
  | inAbs (aid : LLBCSharp.AbsId) (idx : Nat) (h : GHole)
  deriving DecidableEq, Repr, Inhabited

namespace GHole

/-- Plug `v` into a value-level `GHole`. -/
def fill (v : GVal) : GHole → GVal
  | .hole => v
  | .pairL h v₁ => .pair (h.fill v) v₁
  | .pairR v₀ h => .pair v₀ (h.fill v)
  | .sumLeft h τ₁ => .left (h.fill v) τ₁
  | .sumRight τ₀ h => .right τ₀ (h.fill v)
  | .borrowMut ℓ h => .borrowMut ℓ (h.fill v)
  | .loanShr ℓ h => .loanShr ℓ (h.fill v)
  | .inVar _ h | .inAbs _ _ h => h.fill v

/-- Look up the sub-value addressed by a value-level `GHole` inside `v`. -/
def lookupVal? : GVal → GHole → Option GVal
  | v, .hole => some v
  | .pair v₀ _, .pairL h _ => lookupVal? v₀ h
  | .pair _ v₁, .pairR _ h => lookupVal? v₁ h
  | .left v _, .sumLeft h _ => lookupVal? v h
  | .right _ v, .sumRight _ h => lookupVal? v h
  | .borrowMut _ v, .borrowMut _ h => lookupVal? v h
  | .loanShr _ v, .loanShr _ h => lookupVal? v h
  | _, _ => none

/-- Update the sub-value addressed by a value-level `GHole` inside `v` with `w`. -/
def updateVal? : GVal → GHole → GVal → Option GVal
  | _, .hole, w => some w
  | .pair v₀ v₁, .pairL h _, w => (updateVal? v₀ h w).map (fun v₀' => .pair v₀' v₁)
  | .pair v₀ v₁, .pairR _ h, w => (updateVal? v₁ h w).map (fun v₁' => .pair v₀ v₁')
  | .left v τ₁, .sumLeft h _, w => (updateVal? v h w).map (fun v' => .left v' τ₁)
  | .right τ₀ v, .sumRight _ h, w => (updateVal? v h w).map (fun v' => .right τ₀ v')
  | .borrowMut ℓ v, .borrowMut _ h, w => (updateVal? v h w).map (fun v' => .borrowMut ℓ v')
  | .loanShr ℓ v, .loanShr _ h, w => (updateVal? v h w).map (fun v' => .loanShr ℓ v')
  | _, _, _ => none

/-- Append step `h_inner` inside the leaf of a rooted `GHole`. -/
def appendStep : GHole → GHole → GHole
  | .hole, s => s | .pairL h v₁, s => .pairL (h.appendStep s) v₁ | .pairR v₀ h, s => .pairR v₀ (h.appendStep s)
  | .sumLeft h τ₁, s => .sumLeft (h.appendStep s) τ₁ | .sumRight τ₀ h, s => .sumRight τ₀ (h.appendStep s)
  | .borrowMut ℓ h, s => .borrowMut ℓ (h.appendStep s) | .loanShr ℓ h, s => .loanShr ℓ (h.appendStep s)
  | .inVar x h, s => .inVar x (h.appendStep s) | .inAbs aid idx h, s => .inAbs aid idx (h.appendStep s)

def insideAbs : GHole → Bool
  | .inAbs _ _ _ => true
  | .pairL h _ | .pairR _ h | .sumLeft h _ | .sumRight _ h | .borrowMut _ h | .loanShr _ h => h.insideAbs
  | _ => false

def insideBorrowedValue : GHole → Bool
  | .borrowMut _ _ | .loanShr _ _ => true
  | .pairL h _ | .pairR _ h | .sumLeft h _ | .sumRight _ h | .inVar _ h | .inAbs _ _ h => h.insideBorrowedValue
  | .hole => false

def insideSharedValue : GHole → Bool
  | .loanShr _ _ => true
  | .pairL h _ | .pairR _ h | .sumLeft h _ | .sumRight _ h | .borrowMut _ h | .inVar _ h | .inAbs _ _ h =>
    h.insideSharedValue
  | .hole => false

def absId? : GHole → Option LLBCSharp.AbsId
  | .inAbs aid _ _ => some aid | _ => none

def UniqueAbsIn (h : GHole) (Ω : GState) : Prop :=
  match h.absId? with | some aid => Ω.UniqueAbsAt aid | none => True

def insideStaticAbs (Ω : GState) (h : GHole) : Bool :=
  match h.absId?.bind Ω.lookupAbs? with
  | some A => A.regions.contains LLBCSharp.staticRegion
  | none => false

end GHole

/-- Lower a value-level `GHole` prefixed by `base` into `LLBCSharp.Hole`. -/
def substGValHole (base : LLBCSharp.Hole) : GHole → LLBCSharp.Hole
  | .hole => base | .pairL h _ => substGValHole (.step base .fst) h | .pairR _ h => substGValHole (.step base .snd) h
  | .sumLeft h _ => substGValHole (.step base .left) h | .sumRight _ h => substGValHole (.step base .right) h
  | .borrowMut _ h => substGValHole (.step base .borrowMut) h | .loanShr _ h => substGValHole (.step base .loanShr) h
  | .inVar x h => substGValHole (.id x) h | .inAbs aid idx h => substGValHole (.abs aid idx) h

/-- Lower a rooted `GHole` into `LLBCSharp.Hole`. -/
def substGHole : GHole → LLBCSharp.Hole
  | .inVar x h => substGValHole (.id x) h | .inAbs aid idx h => substGValHole (.abs aid idx) h
  | _ => .id (.unnamed 0)

namespace GState
def lookupHole? (Ω : GState) : GHole → Option GVal
  | .inVar id h => (Ω.lookupIdent? id).bind (fun v => GHole.lookupVal? v h)
  | .inAbs aid idx h => (Ω.lookupAbs? aid).bind (fun A => (A.vals[idx]?).bind (fun v => GHole.lookupVal? v h))
  | _ => none
def updateHole? (Ω : GState) : GHole → GVal → Option GState
  | .inVar id h, w => (Ω.lookupIdent? id).bind (fun v => (GHole.updateVal? v h w).map (fun v' => Ω.setIdent id v'))
  | .inAbs aid idx h, w =>
    (Ω.lookupAbs? aid).bind (fun A =>
      if idx < A.vals.length then
        (A.vals[idx]?).bind (fun v => (GHole.updateVal? v h w).map (fun v' => Ω.updateAbsVals aid (A.vals.set idx v')))
      else none)
  | _, _ => none
end GState

mutual
/-- Generic place-to-hole resolution `Ω ⊢ p ⇒^k h` with `sizeEqBool` projection guard. -/
inductive ResolvePlaceGen (Ω : GState) : LLBCSharp.Cap → GPlace → GHole → Type where
  | base {k : LLBCSharp.Cap} {x : LLBC.Var} {τ : GTy} (hdom : Ω.inDom x) :
      ResolvePlaceGen Ω k (.var x τ) (.inVar (.var x) .hole)
  | projPairFst {k : LLBCSharp.Cap} {p : GPlace} {h : GHole} {v₀ v₁ : GVal}
      (hp : ResolvePlaceInGen Ω k p h) (hlook : Ω.lookupHole? h = some (.pair v₀ v₁)) :
      ResolvePlaceGen Ω k (.proj p .fst) (h.appendStep (.pairL .hole v₁))
  | projPairSnd {k : LLBCSharp.Cap} {p : GPlace} {h : GHole} {v₀ v₁ : GVal}
      (hp : ResolvePlaceInGen Ω k p h) (hlook : Ω.lookupHole? h = some (.pair v₀ v₁))
      (hpair : ∃ τ₀ τ₁, p.ty = .pair τ₀ τ₁)
      (hnoTvar : p.noDerefProjTvar = true) (hfst : sizeEqBool v₀.ty (p.ty.projTy .fst) = true) :
      ResolvePlaceGen Ω k (.proj p .snd) (h.appendStep (.pairR v₀ .hole))
  | projSumLeft {k : LLBCSharp.Cap} {p : GPlace} {h : GHole} {v : GVal} {τ₁ : GTy}
      (hp : ResolvePlaceInGen Ω k p h) (hlook : Ω.lookupHole? h = some (.left v τ₁)) :
      ResolvePlaceGen Ω k (.proj p .left) (h.appendStep (.sumLeft .hole τ₁))
  | projSumRight {k : LLBCSharp.Cap} {p : GPlace} {h : GHole} {v : GVal} {τ₀ : GTy}
      (hp : ResolvePlaceInGen Ω k p h) (hlook : Ω.lookupHole? h = some (.right τ₀ v)) :
      ResolvePlaceGen Ω k (.proj p .right) (h.appendStep (.sumRight τ₀ .hole))
  | derefMutBorrow {k : LLBCSharp.Cap} {p : GPlace} {h : GHole} {ℓ : LLBC.Loan} {v : GVal}
      (hk : k = .imm ∨ k = .mut) (hp : ResolvePlaceInGen Ω k p h) (hlook : Ω.lookupHole? h = some (.borrowMut ℓ v)) :
      ResolvePlaceGen Ω k (.deref p) (h.appendStep (.borrowMut ℓ .hole))
  | derefSharedBorrow {p : GPlace} {h h_loan : GHole} {ℓ : LLBC.Loan} {τ_b : GTy} {v : GVal}
      (hp : ResolvePlaceInGen Ω .imm p h) (hlook : Ω.lookupHole? h = some (.borrowShr ℓ τ_b))
      (hloan : Ω.lookupHole? h_loan = some (.loanShr ℓ v)) :
      ResolvePlaceGen Ω .imm (.deref p) h_loan

/-- Generic inner place-to-hole resolution stepping through `.loanShr` under `.imm`. -/
inductive ResolvePlaceInGen (Ω : GState) : LLBCSharp.Cap → GPlace → GHole → Type where
  | sub {k : LLBCSharp.Cap} {p : GPlace} {h : GHole} (hp : ResolvePlaceGen Ω k p h) :
      ResolvePlaceInGen Ω k p h
  | sharedLoan {p : GPlace} {h : GHole} {ℓ : LLBC.Loan} {v : GVal}
      (hp : ResolvePlaceInGen Ω .imm p h) (hlook : Ω.lookupHole? h = some (.loanShr ℓ v)) :
      ResolvePlaceInGen Ω .imm p (h.appendStep (.loanShr ℓ .hole))
end

/-- Generic read judgment `⊢ Ω(p) ⇒^k v`, guarded by `sizeEqBool v.ty p.ty = true`. -/
inductive ReadPlaceGen (Ω : GState) (k : LLBCSharp.Cap) (p : GPlace) (v : GVal) : Type where
  | mk {h : GHole} (hnoTvar : p.noDerefProjTvar = true) (hres : ResolvePlaceGen Ω k p h)
      (hlook : Ω.lookupHole? h = some v) (hsize : sizeEqBool v.ty p.ty = true) :
      ReadPlaceGen Ω k p v

/-- Generic mutable place update `Ω[p ← w] = Ω'` exposing overwritten value `v_p` and
    guarded by `SizeEq` and `eqUpToRegions`. -/
inductive UpdatePlaceGen (Ω : GState) (p : GPlace) (w v_p : GVal) (Ω' : GState) : Type where
  | mk {h : GHole} (hnoTvar : p.noDerefProjTvar = true) (hres : ResolvePlaceGen Ω .mut p h)
      (hlook : Ω.lookupHole? h = some v_p) (hoverwrite : v_p.canOverwriteInAssign = true)
      (hupd : Ω.updateHole? h w = some Ω') (hsize_p : sizeEqBool v_p.ty p.ty = true)
      (hsize_w : sizeEqBool w.ty p.ty = true)
      (hty_p : v_p.ty.eqUpToRegions p.ty = true)
      (hty_w : w.ty.eqUpToRegions p.ty = true) :
      UpdatePlaceGen Ω p w v_p Ω'

/-! ## Section 3: Generic Copy, Operand, & Rvalue Evaluation -/

/-- Generic copy judgment parameterized by `tps`. -/
inductive CopyValGen (tps : List TyParamDecl) (Ω : GState) : GVal → GVal → Type where
  | scalar (l : LLBC.Lit) : CopyValGen tps Ω (.lit l) (.lit l)
  | unit : CopyValGen tps Ω .unit .unit
  | sharedBorrow (ℓ : LLBC.Loan) (τ : GTy) :
      CopyValGen tps Ω (.borrowShr ℓ τ) (.borrowShr ℓ τ)
  | sharedLoan {ℓ : LLBC.Loan} {v v' : GVal}
      (hcopy : CopyValGen tps Ω v v') :
      CopyValGen tps Ω (.loanShr ℓ v) v'
  | sumLeft {v v' : GVal} {τ₁ : GTy}
      (hcopy : CopyValGen tps Ω v v') :
      CopyValGen tps Ω (.left v τ₁) (.left v' τ₁)
  | sumRight {v v' : GVal} {τ₀ : GTy}
      (hcopy : CopyValGen tps Ω v v') :
      CopyValGen tps Ω (.right τ₀ v) (.right τ₀ v')
  | pair {v₀ v'₀ v₁ v'₁ : GVal}
      (hcopy₀ : CopyValGen tps Ω v₀ v'₀)
      (hcopy₁ : CopyValGen tps Ω v₁ v'₁)
      (hdisj : ∀ σ, v'₀.containsSym σ = true → v'₁.containsSym σ = false) :
      CopyValGen tps Ω (.pair v₀ v₁) (.pair v'₀ v'₁)
  | sym {σ σ' : LLBCSharp.SymId} {τ : GTy}
      (hfresh : Ω.FreshSym σ')
      (hcopy : τ.isCopyOf tps = true) :
      CopyValGen tps Ω (.sym σ τ) (.sym σ' τ)

/-- Generic shared/reserved borrow loan step. -/
inductive SharedLoanStepGen (Ω : GState) (v : GVal) : GVal → LLBC.Loan → Type where
  | reuse {ℓ : LLBC.Loan} {v'' : GVal}
      (heq : v = .loanShr ℓ v'') :
      SharedLoanStepGen Ω v v ℓ
  | fresh {ℓ : LLBC.Loan}
      (hnot : ∀ ℓ₀ w, v ≠ .loanShr ℓ₀ w)
      (hfresh : Ω.FreshLoan ℓ) :
      SharedLoanStepGen Ω v (.loanShr ℓ v) ℓ

/-- Generic operand evaluation `Ω ⊢ op ⇓ (v, Ω')`. -/
inductive EvalOpGen (tps : List TyParamDecl) : GState → GOperand → GVal → GState → Type where
  | move {Ω Ω' : GState} {p : GPlace} {h : GHole} {v : GVal}
      (hnoTvar : p.noDerefProjTvar = true)
      (hres : ResolvePlaceGen Ω .mov p h)
      (hlook : Ω.lookupHole? h = some v)
      (hvalid : v.canMove = true)
      (hupd : Ω.updateHole? h (.bot p.ty) = some Ω')
      (hsize : sizeEqBool v.ty p.ty = true) :
      EvalOpGen tps Ω (.move p) v Ω'
  | copy {Ω : GState} {p : GPlace} {v v' : GVal}
      (hread : ReadPlaceGen Ω .imm p v)
      (hcopy : CopyValGen tps Ω v v') :
      EvalOpGen tps Ω (.copy p) v' Ω
  | const {Ω : GState} (l : LLBC.Lit) :
      EvalOpGen tps Ω (.lit l) (.lit l) Ω
  | unit {Ω : GState} :
      EvalOpGen tps Ω (.lit .unit) .unit Ω
  | sumLeft {Ω Ω' : GState} {op : GOperand} {τ₁ : GTy} {v : GVal}
      (heval : EvalOpGen tps Ω op v Ω') :
      EvalOpGen tps Ω (.left op τ₁) (.left v τ₁) Ω'
  | sumRight {Ω Ω' : GState} {op : GOperand} {τ₀ : GTy} {v : GVal}
      (heval : EvalOpGen tps Ω op v Ω') :
      EvalOpGen tps Ω (.right op τ₀) (.right τ₀ v) Ω'
  | pair {Ω₀ Ω₁ Ω₂ : GState} {op₀ op₁ : GOperand} {v₀ v₁ : GVal}
      (heval₀ : EvalOpGen tps Ω₀ op₀ v₀ Ω₁)
      (heval₁ : EvalOpGen tps Ω₁ op₁ v₁ Ω₂)
      (hdisj : ∀ σ, v₀.containsSym σ = true →
        (∀ id w, Ω₁.lookupIdent? id = some w → w.containsSym σ = false) →
        v₁.containsSym σ = false) :
      EvalOpGen tps Ω₀ (.pair op₀ op₁) (.pair v₀ v₁) Ω₂

/-- Generic assignable rvalue evaluation `Ω ⊢ rv ⇓ (v, Ω')`. -/
inductive EvalRvalGen (tps : List TyParamDecl) : GState → GRval → GVal → GState → Type where
  | op {Ω Ω' : GState} {o : GOperand} {v : GVal}
      (heval : EvalOpGen tps Ω o v Ω') :
      EvalRvalGen tps Ω (.op o) v Ω'
  | mutBorrow {Ω Ω' : GState} {p : GPlace} {h : GHole} {v : GVal} {ℓ : LLBC.Loan} {τ : GTy}
      (hnoTvar : p.noDerefProjTvar = true)
      (hres : ResolvePlaceGen Ω .mut p h)
      (hlook : Ω.lookupHole? h = some v)
      (hvalid : v.canTakeMutBor = true)
      (hfresh : Ω.FreshLoan ℓ)
      (hupd : Ω.updateHole? h (.loanMut ℓ τ) = some Ω')
      (hsize : sizeEqBool v.ty τ = true)
      (hty : v.ty.eqUpToRegions τ = true) :
      EvalRvalGen tps Ω (.mutBorrow p) (.borrowMut ℓ v) Ω'
  | sharedBorrow {Ω Ω' : GState} {p : GPlace} {h : GHole} {v v' : GVal} {ℓ : LLBC.Loan}
      (hnoTvar : p.noDerefProjTvar = true)
      (hres : ResolvePlaceGen Ω .imm p h)
      (hlook : Ω.lookupHole? h = some v)
      (hvalid : v.canTakeImmBor = true)
      (hloan : SharedLoanStepGen Ω v v' ℓ)
      (hupd : Ω.updateHole? h v' = some Ω')
      (huniq : h.UniqueAbsIn Ω) :
      EvalRvalGen tps Ω (.sharedBorrow p) (.borrowShr ℓ v.ty) Ω'
  | reservedBorrow {Ω Ω' : GState} {p : GPlace} {h : GHole} {v v' : GVal} {ℓ : LLBC.Loan}
      (hnoTvar : p.noDerefProjTvar = true)
      (hres : ResolvePlaceGen Ω .mut p h)
      (hlook : Ω.lookupHole? h = some v)
      (hvalid : v.canTakeImmBor = true)
      (hloan : SharedLoanStepGen Ω v v' ℓ)
      (hupd : Ω.updateHole? h v' = some Ω') :
      EvalRvalGen tps Ω (.reservedBorrow p) (.resBorrowMut ℓ v.ty) Ω'
  | unOpNeg {Ω Ω' : GState} {o : GOperand} {n : Int}
      (heval : EvalOpGen tps Ω o (.lit (.int n)) Ω') :
      EvalRvalGen tps Ω (.unop .neg o) (.lit (.int (-n))) Ω'
  | unOpNot {Ω Ω' : GState} {o : GOperand} {b : Bool}
      (heval : EvalOpGen tps Ω o (.lit (.bool b)) Ω') :
      EvalRvalGen tps Ω (.unop .not o) (.lit (.bool (!b))) Ω'
  | binOpAdd {Ω₀ Ω₁ Ω₂ : GState} {o₀ o₁ : GOperand} {n₀ n₁ : Int}
      (heval₀ : EvalOpGen tps Ω₀ o₀ (.lit (.int n₀)) Ω₁)
      (heval₁ : EvalOpGen tps Ω₁ o₁ (.lit (.int n₁)) Ω₂) :
      EvalRvalGen tps Ω₀ (.binop .add o₀ o₁) (.lit (.int (n₀ + n₁))) Ω₂
  | binOpSub {Ω₀ Ω₁ Ω₂ : GState} {o₀ o₁ : GOperand} {n₀ n₁ : Int}
      (heval₀ : EvalOpGen tps Ω₀ o₀ (.lit (.int n₀)) Ω₁)
      (heval₁ : EvalOpGen tps Ω₁ o₁ (.lit (.int n₁)) Ω₂) :
      EvalRvalGen tps Ω₀ (.binop .sub o₀ o₁) (.lit (.int (n₀ - n₁))) Ω₂
  | binOpMul {Ω₀ Ω₁ Ω₂ : GState} {o₀ o₁ : GOperand} {n₀ n₁ : Int}
      (heval₀ : EvalOpGen tps Ω₀ o₀ (.lit (.int n₀)) Ω₁)
      (heval₁ : EvalOpGen tps Ω₁ o₁ (.lit (.int n₁)) Ω₂) :
      EvalRvalGen tps Ω₀ (.binop .mul o₀ o₁) (.lit (.int (n₀ * n₁))) Ω₂
  | binOpLe {Ω₀ Ω₁ Ω₂ : GState} {o₀ o₁ : GOperand} {n₀ n₁ : Int}
      (heval₀ : EvalOpGen tps Ω₀ o₀ (.lit (.int n₀)) Ω₁)
      (heval₁ : EvalOpGen tps Ω₁ o₁ (.lit (.int n₁)) Ω₂) :
      EvalRvalGen tps Ω₀ (.binop .le o₀ o₁) (.lit (.bool (decide (n₀ ≤ n₁)))) Ω₂
  | binOpEq {Ω₀ Ω₁ Ω₂ : GState} {o₀ o₁ : GOperand} {n₀ n₁ : Int}
      (heval₀ : EvalOpGen tps Ω₀ o₀ (.lit (.int n₀)) Ω₁)
      (heval₁ : EvalOpGen tps Ω₁ o₁ (.lit (.int n₁)) Ω₂) :
      EvalRvalGen tps Ω₀ (.binop .eq o₀ o₁) (.lit (.bool (decide (n₀ = n₁)))) Ω₂

/-- Left-to-right operand list evaluation for function call arguments. -/
inductive EvalArgsGen (tps : List TyParamDecl) : GState → List GOperand → List GVal → GState → Type where
  | nil (Ω : GState) : EvalArgsGen tps Ω [] [] Ω
  | cons {Ω₀ Ω₁ Ω₂ : GState} {o : GOperand} {os : List GOperand} {v : GVal} {vs : List GVal}
      (hhead : EvalOpGen tps Ω₀ o v Ω₁)
      (htail : EvalArgsGen tps Ω₁ os vs Ω₂) :
      EvalArgsGen tps Ω₀ (o :: os) (v :: vs) Ω₂

/-! ## Section 4: Generic Reorganization & State Refinement (`ReorgGen`, `StateRelGen`) -/

/-- Release abstraction values into fresh `.unnamed` slots on `endAbstraction`. -/
inductive ReleaseAbsValsGen (tps : List TyParamDecl) :
    GState → List GVal → GState → List (LLBCSharp.Unnamed × GVal) → Type where
  | nil (Ω : GState) : ReleaseAbsValsGen tps Ω [] Ω []
  | plain {Ω Ω' : GState} {v : GVal} {vs : List GVal} {rels : List (LLBCSharp.Unnamed × GVal)}
      (hplain : v.hasNoLoansOrBorrows tps = true)
      (hrest : ReleaseAbsValsGen tps Ω vs Ω' rels) :
      ReleaseAbsValsGen tps Ω (v :: vs) Ω' rels
  | sharedBorrow {Ω Ω' : GState} {ℓ : LLBC.Loan} {τ : GTy} {vs : List GVal}
      {u : LLBCSharp.Unnamed} {rels : List (LLBCSharp.Unnamed × GVal)}
      (hfresh : Ω.lookupIdent? (.unnamed u) = none)
      (hrest : ReleaseAbsValsGen tps (Ω.setIdent (.unnamed u) (.borrowShr ℓ τ)) vs Ω' rels) :
      ReleaseAbsValsGen tps Ω (.borrowShr ℓ τ :: vs) Ω' ((u, .borrowShr ℓ τ) :: rels)
  | mutBorrow {Ω Ω' : GState} {ℓ : LLBC.Loan} {v' : GVal} {vs : List GVal}
      {u : LLBCSharp.Unnamed} {σ : LLBCSharp.SymId} {τ : GTy}
      {rels : List (LLBCSharp.Unnamed × GVal)}
      (hfreshAnon : Ω.lookupIdent? (.unnamed u) = none)
      (hfreshSym : Ω.FreshSym σ)
      (hnonNested : τ.hasBorrowsOf tps = false)
      (hsize : sizeEqBool v'.ty τ = true)
      (hty : v'.ty.eqUpToRegions τ = true)
      (hv' : v'.isPlainOrIgnored tps = true)
      (hnr : τ.noRawPtrRegionsGen tps = true)
      (hrest : ReleaseAbsValsGen tps (Ω.setIdent (.unnamed u) (.borrowMut ℓ (.sym σ τ))) vs Ω' rels) :
      ReleaseAbsValsGen tps Ω (.borrowMut ℓ v' :: vs) Ω' ((u, .borrowMut ℓ (.sym σ τ)) :: rels)
  | mutBorrowPending {Ω Ω' : GState} {ℓ : LLBC.Loan} {vs : List GVal}
      {u : LLBCSharp.Unnamed} {σ_new : LLBCSharp.SymId} {τ_in : GTy}
      {rels : List (LLBCSharp.Unnamed × GVal)}
      (hbor : τ_in.hasBorrowsOf tps = true)
      (hshape : τ_in.nestedMutShapeOkGen tps = true)
      (hnoRef : τ_in.noRefInRefGen tps = true)
      (hexpBor : τ_in.hasExplicitBorrowsGen = true ∨ ∀ B ∈ Ω.abs, ∀ τ R, .pendingProjLoans ℓ τ R ∉ B.projs)
      (hfreshAnon : Ω.lookupIdent? (.unnamed u) = none)
      (hfreshSym : Ω.FreshSym σ_new)
      (hrest : ReleaseAbsValsGen tps
        ((Ω.setIdent (.unnamed u) (.borrowMut ℓ (.symB σ_new τ_in))).resolvePendingLoanProjs ℓ σ_new)
        vs Ω' rels) :
      ReleaseAbsValsGen tps Ω (.borrowMut ℓ (.ignored τ_in) :: vs) Ω'
        ((u, .borrowMut ℓ (.symB σ_new τ_in)) :: rels)

/-- Generic freshness guard for `ReleaseAbsValsGen.mutBorrowPending` w.r.t. an abstraction's `projs`. -/
def ReleaseAbsValsGen.freshForProjsGen {tps : List TyParamDecl} (projs : List GAbsProj) :
    ∀ {Ω Ω' : GState} {vs : List GVal} {rels : List (LLBCSharp.Unnamed × GVal)},
      ReleaseAbsValsGen tps Ω vs Ω' rels → Prop
  | _, _, _, _, .nil _ => True
  | _, _, _, _, .plain _ hrest => hrest.freshForProjsGen projs
  | _, _, _, _, .sharedBorrow _ hrest => hrest.freshForProjsGen projs
  | _, _, _, _, .mutBorrow _ _ _ _ _ _ _ hrest => hrest.freshForProjsGen projs
  | _, _, _, _, .mutBorrowPending (σ_new := σ_new) _ _ _ _ _ _ hrest =>
    projs.any (fun p => p.containsSym σ_new) = false ∧ hrest.freshForProjsGen projs

/-- Release symbolic borrow projectors (`projBorrows`) against unique ancestor `projLoans`
    slots when ending a nested abstraction (`endAbstractionNested`). -/
inductive ReleaseAbsProjsGen (tps : List TyParamDecl) :
    GState → List GAbsProj → GState → Type where
  | nil (Ω : GState) : ReleaseAbsProjsGen tps Ω [] Ω
  | projBorrows {Ω Ω' : GState} {σ : LLBCSharp.SymId} {τ τ' : GTy} {R R' : List LLBC.RegionVar}
      {ps : List GAbsProj} {ancId : LLBCSharp.AbsId}
      {A_anc : GRegionAbs} {pre suf : List GAbsProj}
      (hanc : Ω.lookupAbs? ancId = some A_anc)
      (huniq : Ω.UniqueAbsAt ancId)
      (hprojs : A_anc.projs = pre ++ [.projLoans σ τ' R'] ++ suf)
      (huniqSlot : ∀ p ∈ pre ++ suf, ¬ (p.isProjLoansGen = true ∧ p.containsSym σ = true))
      (huniqLender : ∀ B ∈ Ω.abs, B.absId ≠ ancId → ∀ p ∈ B.projs,
        ¬ (p.isProjLoansGen = true ∧ p.containsSym σ = true))
      (hty : τ = τ')
      (hregs : R = R')
      (hnr : τ.noRawPtrRegionsStrictGen tps = true)
      (hnoVac : A_anc.isImplicit = false ∨ τ.hasExplicitBorrowsGen = true)
      (hrest : ReleaseAbsProjsGen tps (Ω.updateAbsProjs ancId (pre ++ suf)) ps Ω') :
      ReleaseAbsProjsGen tps Ω (.projBorrows σ τ R :: ps) Ω'

/-- Split a generic nested give-back value wrt inner regions `R`. -/
def splitPendingByTyGen (tps : List TyParamDecl) (R : List LLBC.RegionVar) :
    GVal → GTy → GVal × List GVal × List GAbsProj
  | .pair v₀ v₁, .pair τ₀ τ₁ =>
    let (o₀, vs₀, ps₀) := splitPendingByTyGen tps R v₀ τ₀
    let (o₁, vs₁, ps₁) := splitPendingByTyGen tps R v₁ τ₁
    (.pair o₀ o₁, vs₀ ++ vs₁, ps₀ ++ ps₁)
  | .left v₀ _, .sum τ₀ τ₁ =>
    let (o₀, vs₀, ps₀) := splitPendingByTyGen tps R v₀ τ₀
    (.left o₀ τ₁, vs₀, ps₀)
  | .right _ v₁, .sum τ₀ τ₁ =>
    let (o₁, vs₁, ps₁) := splitPendingByTyGen tps R v₁ τ₁
    (.right τ₀ o₁, vs₁, ps₁)
  | .borrowMut ℓ w, .refMut ρ' τ' =>
    if R.contains ρ' then
      let (wo, ws, ps) := splitPendingByTyGen tps R w τ'
      (wo, [.borrowMut ℓ (.ignored τ')] ++ ws, ps)
    else
      let (wo, ws, ps) := splitPendingByTyGen tps R w τ'
      (.borrowMut ℓ wo, ws, ps)
  | .loanMut ℓ τ', .refMut _ _ =>
    if R.any (fun r => τ'.containsRegion tps r) then
      (.loanMut ℓ τ', [], [.pendingProjBorrows ℓ τ' R])
    else (.loanMut ℓ τ', [], [])
  | .symB σ _, τ =>
    if R.any (fun r => τ.containsRegion tps r) then (.ignored τ, [], [.projBorrows σ τ R])
    else (.symB σ τ, [], [])
  | v, _ => (v, [], [])

/-- Target pipe entry for `ReorgGen.splitPendingMutBorrow`. -/
structure GSplitPendingTarget where
  pipeId : LLBCSharp.AbsId
  R_reg : List LLBC.RegionVar
  pre_p : List GAbsProj
  suf_p : List GAbsProj
  deriving DecidableEq, Repr, Inhabited

/-- Apply `splitPendingByTyGen` across one or more target pipe abstractions. -/
def updateGAbsListMulti (tps : List TyParamDecl) (Ω : GState)
    (targets : List GSplitPendingTarget) (v_gb : GVal) (τ_in : GTy) : GState :=
  { Ω with
    abs := Ω.abs.map fun A =>
      match targets.find? (fun t => t.pipeId == A.absId) with
      | some t =>
        let (_, pipeVals, pipeProjs) := splitPendingByTyGen tps t.R_reg v_gb τ_in
        { A with vals := A.vals ++ pipeVals, projs := t.pre_p ++ t.suf_p ++ pipeProjs }
      | none => A }

/-- Generic state reorganization `Ω ⊢_reorg Ω'` (ending borrows, abstractions, and splitting pending borrows). -/
inductive ReorgGen (tps : List TyParamDecl) : GState → GState → Type where
  | refl (Ω : GState) : ReorgGen tps Ω Ω
  | trans {Ω₀ Ω₁ Ω₂ : GState} (h₀₁ : ReorgGen tps Ω₀ Ω₁) (h₁₂ : ReorgGen tps Ω₁ Ω₂) : ReorgGen tps Ω₀ Ω₂
  | endMutBorrow {Ω Ω₁ Ω' : GState} {h_loan h_borrow : GHole} {ℓ : LLBC.Loan} {τ : GTy} {v : GVal}
      (hloan : Ω.lookupHole? h_loan = some (.loanMut ℓ τ)) (hbor : Ω.lookupHole? h_borrow = some (.borrowMut ℓ v))
      (hnotInBor : h_borrow.insideBorrowedValue = false) (hnotInAbs : h_borrow.insideAbs = false)
      (hvalid : v.canEndMutBor = true) (hupd₁ : Ω.updateHole? h_borrow (.bot (.refMut 0 v.ty)) = some Ω₁)
      (hupd₂ : Ω₁.updateHole? h_loan v = some Ω') (hsize : sizeEqBool v.ty τ = true)
      (hty : v.ty.eqUpToRegions τ = true)
      (hplain_abs : h_loan.insideAbs = true → v.isPlain tps = true ∧ τ.hasBorrowsOf tps = false)
      (hnr : h_loan.insideAbs = true → τ.noRawPtrRegionsGen tps = true)
      (huniq : h_loan.UniqueAbsIn Ω)
      (hnoPending : ∀ B ∈ Ω.abs, ∀ p ∈ B.projs, ¬ (p = .pendingProjBorrows ℓ p.ty p.regions))
      (hnotStatic : h_loan.insideStaticAbs Ω = false := by decide) :
      ReorgGen tps Ω Ω'
  | endShrBorrow {Ω Ω' : GState} {h h_loan : GHole} {ℓ : LLBC.Loan} {v v' : GVal}
      (hlook : Ω.lookupHole? h = some v) (hv : ∃ τ_b, v = .borrowShr ℓ τ_b ∨ v = .resBorrowMut ℓ τ_b)
      (hnotInBor : h.insideBorrowedValue = false) (hnotInAbs : h.insideAbs = false)
      (hloan : Ω.lookupHole? h_loan = some (.loanShr ℓ v')) (hupd : Ω.updateHole? h (.bot v.ty) = some Ω') :
      ReorgGen tps Ω Ω'
  | endSharedLoan {Ω Ω' : GState} {h : GHole} {ℓ : LLBC.Loan} {v : GVal}
      (hlook : Ω.lookupHole? h = some (.loanShr ℓ v)) (hnoBor : Ω.containsBorrowShrRes ℓ = false)
      (hupd : Ω.updateHole? h v = some Ω')
      (hfres_abs : h.insideAbs = true → Ω'.FreshLoan ℓ)
      (hnoTopBsr : h.insideAbs = true → v.hasTopBorrowShrResGen = false)
      (huniq : h.UniqueAbsIn Ω)
      (hnotTopStatic : h.insideStaticAbs Ω = true → h.insideSharedValue = true := by decide) :
      ReorgGen tps Ω Ω'
  | activateReserved {Ω Ω₁ Ω₂ Ω₃ Ω' : GState} {h_loan h_borrow : GHole} {ℓ : LLBC.Loan} {τ τ_b : GTy} {v : GVal}
      (hloan : Ω.lookupHole? h_loan = some (.loanShr ℓ v)) (hbor : Ω.lookupHole? h_borrow = some (.resBorrowMut ℓ τ_b))
      (hloanNotAbs : h_loan.insideAbs = false) (hborNotAbs : h_borrow.insideAbs = false)
      (hvalid : v.canEndMutBor = true) (hnotInShr : h_loan.insideSharedValue = false)
      (hclear₁ : Ω.updateHole? h_borrow (.bot (.refMut 0 τ_b)) = some Ω₁)
      (hclear₂ : Ω₁.updateHole? h_loan v = some Ω₂) (hnoLoan : Ω₂.FreshLoan ℓ)
      (hupd₁ : Ω.updateHole? h_borrow (.borrowMut ℓ v) = some Ω₃)
      (hupd₂ : Ω₃.updateHole? h_loan (.loanMut ℓ τ) = some Ω')
      (hsize : sizeEqBool v.ty τ = true) (hty : v.ty.eqUpToRegions τ = true) :
      ReorgGen tps Ω Ω'
  | endAbstraction {Ω Ω' : GState} {A : GRegionAbs} {rels : List (LLBCSharp.Unnamed × GVal)}
      (hA : Ω.lookupAbs? A.absId = some A) (hnoLoans : A.hasNoActiveLoans = true)
      (hwaits : A.waitsOn = []) (hnoWaiter : ∀ C ∈ Ω.abs, A.absId ∉ C.waitsOn)
      (hnoEdgeOut : ∀ C ∈ Ω.abs, C.absId ≠ A.absId → A.absId ∉ C.edgeOutIds)
      (hrel : ReleaseAbsValsGen tps (Ω.removeAbs A.absId) A.vals Ω' rels)
      (hprojs : A.projs = []) (huniq : Ω.UniqueAbsAt A.absId)
      (hnotStatic : A.regions.contains LLBCSharp.staticRegion = false := by decide) :
      ReorgGen tps Ω Ω'
  | endAbstractionNested {Ω Ω_mid Ω_p : GState} {A : GRegionAbs}
      {rels : List (LLBCSharp.Unnamed × GVal)}
      (hA : Ω.lookupAbs? A.absId = some A) (hnoLoans : A.hasNoActiveLoans = true)
      (hwaits : A.waitsOn = [])
      (hnoEdgeOut : ∀ C ∈ Ω.abs, C.absId ≠ A.absId → A.absId ∉ C.edgeOutIds)
      (hrel : ReleaseAbsValsGen tps (Ω.removeAbs A.absId) A.vals Ω_mid rels)
      (hfreshProjs : hrel.freshForProjsGen A.projs)
      (hrelProjs : ReleaseAbsProjsGen tps Ω_mid A.projs Ω_p)
      (huniq : Ω.UniqueAbsAt A.absId)
      (hnotStatic : A.regions.contains LLBCSharp.staticRegion = false := by decide) :
      ReorgGen tps Ω (Ω_p.removeWaitsOnAll A.absId)
  | splitPendingMutBorrow {Ω Ω₁ Ω₂ : GState} {h_loan h_borrow : GHole}
      {ℓ : LLBC.Loan} {τ_in : GTy} {v_gb : GVal} {targets : List GSplitPendingTarget}
      (htargets_ne : targets ≠ []) (htargets_nd : (targets.map GSplitPendingTarget.pipeId).Nodup)
      (htargets_disj : targets.Pairwise (fun t₁ t₂ => t₁.R_reg.Disjoint t₂.R_reg))
      (hloan : Ω.lookupHole? h_loan = some (.loanMut ℓ τ_in)) (hloanAbs : h_loan.insideAbs = true)
      (hbor : Ω.lookupHole? h_borrow = some (.borrowMut ℓ v_gb))
      (hnotInBor : h_borrow.insideBorrowedValue = false) (hnotInAbs : h_borrow.insideAbs = false)
      (hborTy : τ_in.hasBorrowsOf tps = true) (hsize : sizeEqBool v_gb.ty τ_in = true)
      (hty_gb : v_gb.ty.eqUpToRegions τ_in = true)
      (hupd₁ : Ω.updateHole? h_borrow (.bot (.refMut 0 v_gb.ty)) = some Ω₁)
      (hupd₂ : Ω₁.updateHole? h_loan (splitPendingByTyGen tps (targets.flatMap GSplitPendingTarget.R_reg) v_gb τ_in).1 = some Ω₂)
      (hpipes : ∀ t ∈ targets, ∃ A_pipe, Ω₂.lookupAbs? t.pipeId = some A_pipe ∧ Ω₂.UniqueAbsAt t.pipeId ∧
        A_pipe.projs = t.pre_p ++ [.pendingProjBorrows ℓ τ_in t.R_reg] ++ t.suf_p)
      (huniqLoan : h_loan.UniqueAbsIn Ω) :
      ReorgGen tps Ω (updateGAbsListMulti tps Ω₂ targets v_gb τ_in)
  | dropStaticMut {Ω Ω' : GState} {h_bor : GHole} {ℓ : LLBC.Loan} {v_plain : GVal}
      {A : GRegionAbs} {τ : GTy}
      (hlook : Ω.lookupHole? h_bor = some (.borrowMut ℓ v_plain))
      (hnotInBor : h_bor.insideBorrowedValue = false := by decide)
      (hnotInAbs : h_bor.insideAbs = false := by decide)
      (hplain : v_plain.isPlain tps = true := by decide)
      (hA : A ∈ Ω.abs)
      (hnotImp : A.isImplicit = false := by decide)
      (hregs : A.regions = [LLBCSharp.staticRegion] := by decide)
      (hnoImpStatic : tps.all (fun tp => tp.implicitRegion != some LLBCSharp.staticRegion) = true := by decide)
      (hloan : .loanMut ℓ τ ∈ A.vals)
      (hnoBor : τ.hasBorrowsOf tps = false := by decide)
      (hnr : τ.noRawPtrRegionsOf tps = true := by decide)
      (hupd : Ω.updateHole? h_bor (.bot (.refMut 0 v_plain.ty)) = some Ω') :
      ReorgGen tps Ω Ω'
  | dropStaticLoanMut {Ω : GState} {A : GRegionAbs} {ℓ : LLBC.Loan} {τ : GTy}
      {pre suf : List GVal}
      (hA : Ω.lookupAbs? A.absId = some A)
      (hnotImp : A.isImplicit = false := by decide)
      (hregs : A.regions = [LLBCSharp.staticRegion] := by decide)
      (hprojs : A.projs = [] := by decide)
      (hnoImpStatic : tps.all (fun tp => tp.implicitRegion != some LLBCSharp.staticRegion) = true := by decide)
      (hvals : A.vals = pre ++ [.loanMut ℓ τ] ++ suf)
      (hnoBor : Ω.containsBorrowMut ℓ = false := by decide)
      (hfreshLoan : (Ω.updateAbsVals A.absId (pre ++ suf)).FreshLoan ℓ)
      (huniq : Ω.UniqueAbsAt A.absId) :
      ReorgGen tps Ω (Ω.updateAbsVals A.absId (pre ++ suf))
  | dropStaticLoanShr {Ω : GState} {A : GRegionAbs} {ℓ : LLBC.Loan} {v : GVal}
      {pre suf : List GVal}
      (hA : Ω.lookupAbs? A.absId = some A)
      (hnotImp : A.isImplicit = false := by decide)
      (hregs : A.regions = [LLBCSharp.staticRegion] := by decide)
      (hprojs : A.projs = [] := by decide)
      (hnoImpStatic : tps.all (fun tp => tp.implicitRegion != some LLBCSharp.staticRegion) = true := by decide)
      (hvals : A.vals = pre ++ [.loanShr ℓ v] ++ suf)
      (hnoBor : Ω.containsBorrowShrRes ℓ = false := by decide)
      (hdrop : v.isShrDropVal tps = true := by decide)
      (hfreshLoan : (Ω.updateAbsVals A.absId (pre ++ suf)).FreshLoan ℓ)
      (huniq : Ω.UniqueAbsAt A.absId)
      (hborHasLoan : ∀ ℓ', v.containsBorrowShrRes ℓ' = true → Ω.hasLiveLoanShr ℓ' = true := by
        intro ℓ' h; revert ℓ' h; decide) :
      ReorgGen tps Ω (Ω.updateAbsVals A.absId (pre ++ suf))
  | freezeStatic {Ω Ω₁ : GState} {h_bor : GHole} {ℓ_leak ℓ_s : LLBC.Loan} {v_plain : GVal}
      {A : GRegionAbs} {τ : GTy} {pre suf : List GVal}
      (hlook : Ω.lookupHole? h_bor = some (.borrowMut ℓ_leak (.loanShr ℓ_s v_plain)))
      (hnotInBor : h_bor.insideBorrowedValue = false := by decide)
      (hnotInAbs : h_bor.insideAbs = false := by decide)
      (hplain : v_plain.isPlain tps = true := by decide)
      (hty : v_plain.ty.eqUpToRegions τ = true := by decide)
      (hupd : Ω.updateHole? h_bor (.bot (.refMut 0 v_plain.ty)) = some Ω₁)
      (hnoBorMut : Ω₁.containsBorrowMut ℓ_leak = false := by decide)
      (hA : Ω₁.lookupAbs? A.absId = some A)
      (hnotImp : A.isImplicit = false := by decide)
      (hregs : A.regions = [LLBCSharp.staticRegion] := by decide)
      (hprojs : A.projs = [] := by decide)
      (hnoImpStatic : tps.all (fun tp => tp.implicitRegion != some LLBCSharp.staticRegion) = true := by decide)
      (hvals : A.vals = pre ++ [.loanMut ℓ_leak τ] ++ suf)
      (hnoBor : τ.hasBorrowsOf tps = false := by decide)
      (hnr : τ.noRawPtrRegionsOf tps = true := by decide)
      (huniq : Ω₁.UniqueAbsAt A.absId)
      (hfreshLeak : (Ω₁.updateAbsVals A.absId (pre ++ suf)).FreshLoan ℓ_leak)
      (hnoBorRes : Ω₁.containsBorrowRes ℓ_s = false := by decide) :
      ReorgGen tps Ω (Ω₁.updateAbsVals A.absId (pre ++ [.loanShr ℓ_s v_plain] ++ suf))
  | clearStaticAbs {Ω : GState} {A : GRegionAbs}
      (hA : Ω.lookupAbs? A.absId = some A)
      (hnotImp : A.isImplicit = false := by decide)
      (hregs : A.regions = [LLBCSharp.staticRegion] := by decide)
      (hnoImpStatic : tps.all (fun tp => tp.implicitRegion != some LLBCSharp.staticRegion) = true := by decide)
      (hempty : A.vals = [] ∧ A.projs = [])
      (hwaits : A.waitsOn = [] := by decide)
      (hnoWaiter : ∀ C ∈ Ω.abs, A.absId ∉ C.waitsOn)
      (hnoEdgeOut : ∀ C ∈ Ω.abs, C.absId ≠ A.absId → A.absId ∉ C.edgeOutIds)
      (huniq : Ω.UniqueAbsAt A.absId) :
      ReorgGen tps Ω (Ω.removeAbs A.absId)

/-- Generic `ToAbs` lifting a `GVal` into fresh `GRegionAbs` abstractions. -/
inductive ToAbsGen (tps : List TyParamDecl) : GVal → List GRegionAbs → Type where
  | empty {v : GVal} (hplain : v.hasNoLoansOrBorrows tps = true) : ToAbsGen tps v []
  | plain (absId : LLBCSharp.AbsId) (regions : List LLBC.RegionVar) {v : GVal}
      (hplain : v.isPlain tps = true)
      (hnoStaticReg : regions.contains LLBCSharp.staticRegion = false := by decide) :
      ToAbsGen tps v [{ absId := absId, regions := regions, vals := [v] }]
  | sumLeft {v : GVal} {τ₁ : GTy} {As : List GRegionAbs} (hinner : ToAbsGen tps v As) : ToAbsGen tps (.left v τ₁) As
  | sumRight {τ₀ : GTy} {v : GVal} {As : List GRegionAbs} (hinner : ToAbsGen tps v As) : ToAbsGen tps (.right τ₀ v) As
  | pair {v₀ v₁ : GVal} {As₀ As₁ : List GRegionAbs} (h₀ : ToAbsGen tps v₀ As₀) (h₁ : ToAbsGen tps v₁ As₁)
      (hdisj : ∀ id ∈ As₀.map GRegionAbs.absId, id ∉ As₁.map GRegionAbs.absId) :
      ToAbsGen tps (.pair v₀ v₁) (As₀ ++ As₁)
  | sharedBorrow (absId : LLBCSharp.AbsId) (regions : List LLBC.RegionVar) (ℓ : LLBC.Loan) (τ : GTy)
      (hnoStaticReg : regions.contains LLBCSharp.staticRegion = false := by decide) :
      ToAbsGen tps (.borrowShr ℓ τ) [{ absId := absId, regions := regions, vals := [.borrowShr ℓ τ] }]
  | sharedLoan (absId : LLBCSharp.AbsId) (regions : List LLBC.RegionVar) (ℓ : LLBC.Loan) (v : GVal)
      (hnoStaticReg : regions.contains LLBCSharp.staticRegion = false := by decide) :
      ToAbsGen tps (.loanShr ℓ v) [{ absId := absId, regions := regions, vals := [.loanShr ℓ v] }]
  | mutLoan (absId : LLBCSharp.AbsId) (regions : List LLBC.RegionVar) (ℓ : LLBC.Loan) (τ : GTy)
      (hnoStaticReg : regions.contains LLBCSharp.staticRegion = false := by decide) :
      ToAbsGen tps (.loanMut ℓ τ) [{ absId := absId, regions := regions, vals := [.loanMut ℓ τ] }]
  | mutBorrow {ℓ : LLBC.Loan} {v : GVal} {As : List GRegionAbs}
      (absId : LLBCSharp.AbsId) (regions : List LLBC.RegionVar) {τ : GTy}
      (hnoBorBot : v.hasNoBorrowsOrBotGen = true) (hinner : ToAbsGen tps v As)
      (hnotMem : absId ∉ As.map GRegionAbs.absId) (hsize : sizeEqBool v.ty τ = true) (hty : v.ty = τ)
      (hnoStaticReg : regions.contains LLBCSharp.staticRegion = false := by decide) :
      ToAbsGen tps (.borrowMut ℓ v)
        [{ absId := absId, regions := regions, vals := .borrowMut ℓ (.ignored τ) :: As.flatMap GRegionAbs.vals,
           projs := As.flatMap GRegionAbs.projs }]
  | symB (absId : LLBCSharp.AbsId) (regions : List LLBC.RegionVar) (σ : LLBCSharp.SymId) (τ : GTy)
      (hreg : regions ≠ [])
      (hflat : τ.flatMutGen tps = true) (hforget : τ.isFlatSymForgetGen tps = true)
      (hregs : (∃ tp ∈ tps, ∃ r_tp, tp.noBorrows = false ∧ tp.implicitRegion = some r_tp ∧
          τ = .tvar tp.id ∧ regions = [r_tp]) ∨
        (τ.hasBorrowsOf [] = true ∧ regions = (τ.allRegionsGen tps).eraseDups))
      (hnoStaticReg : regions.contains LLBCSharp.staticRegion = false := by decide)
      (hnoStaticTy : τ.mayContainStaticOf tps = Bool.false ∨ ∃ tp ∈ tps, τ = .tvar tp.id := by decide) :
      ToAbsGen tps (.symB σ τ) [{ absId := absId, regions := regions, isImplicit := true, projs := regions.map (fun r => .projBorrows σ τ [r]) }]

/-- Generic region abstraction merge `⊢ A₀ ⋈ A₁ = A`. -/
inductive MergeAbsGen : GRegionAbs → GRegionAbs → GRegionAbs → Type where
  | union (A₀ A₁ : GRegionAbs) (absId : LLBCSharp.AbsId)
      (hwaits : A₀.absId ∉ A₁.waitsOn ∧ A₁.absId ∉ A₀.waitsOn)
      (hsameKind : A₀.isImplicit = A₁.isImplicit ∧ A₀.isPipe = A₁.isPipe)
      (hstatic : ((!A₀.regions.contains LLBCSharp.staticRegion && !A₁.regions.contains LLBCSharp.staticRegion) ||
        (A₀.isStatic && A₁.isStatic)) = true := by decide) :
      MergeAbsGen A₀ A₁
        { absId := absId, regions := (A₀.regions ++ A₁.regions).eraseDups,
          vals := A₀.vals ++ A₁.vals, projs := A₀.projs ++ A₁.projs,
          waitsOn := (A₀.waitsOn ++ A₁.waitsOn).eraseDups.filter (fun id => id != A₀.absId && id != A₁.absId && id != absId),
          edgeOutIds := A₀.edgeOutIds ++ A₁.edgeOutIds,
          isImplicit := A₀.isImplicit, isPipe := A₀.isPipe, noPureShr := A₀.noPureShr || A₁.noPureShr }
  | mutCancel {A₀ A₁ A : GRegionAbs} {ℓ : LLBC.Loan} {τ τ' : GTy} {pre₀ suf₀ pre₁ suf₁ : List GVal}
      (hvals₀ : A₀.vals = pre₀ ++ [.loanMut ℓ τ] ++ suf₀) (hvals₁ : A₁.vals = pre₁ ++ [.borrowMut ℓ (.ignored τ')] ++ suf₁)
      (hsz : sizeEqBool τ τ' = true) (hty : τ = τ')
      (hmerge : MergeAbsGen { A₀ with vals := pre₀ ++ suf₀ } { A₁ with vals := pre₁ ++ suf₁ } A) :
      MergeAbsGen A₀ A₁ A
  | sharedCancel {A₀ A₁ A : GRegionAbs} {ℓ : LLBC.Loan} {τ : GTy} {v : GVal} {pre₁ suf₁ : List GVal}
      (hloan : GVal.loanShr ℓ v ∈ A₀.vals) (hvals₁ : A₁.vals = pre₁ ++ [.borrowShr ℓ τ] ++ suf₁)
      (hmerge : MergeAbsGen A₀ { A₁ with vals := pre₁ ++ suf₁ } A) :
      MergeAbsGen A₀ A₁ A
  | projCancel {A₀ A₁ A : GRegionAbs} {σ : LLBCSharp.SymId} {τ τ' : GTy} {R R' : List LLBC.RegionVar}
      {pre₀ suf₀ pre₁ suf₁ : List GAbsProj}
      (hprojs₀ : A₀.projs = pre₀ ++ [.projLoans σ τ R] ++ suf₀) (hprojs₁ : A₁.projs = pre₁ ++ [.projBorrows σ τ' R'] ++ suf₁)
      (hsz : sizeEqBool τ τ' = true) (hty : τ = τ') (hregs : R = R')
      (hnr : τ.noRawPtrRegionsGen [] = true)
      (hmerge : MergeAbsGen { A₀ with projs := pre₀ ++ suf₀ } { A₁ with projs := pre₁ ++ suf₁ } A) :
      MergeAbsGen A₀ A₁ A

/-- Generic state refinement `Ω_l ≤_gen Ω_r`. -/
inductive StateRelGen (tps : List TyParamDecl) : GState → GState → Type where
  | refl (Ω : GState) : StateRelGen tps Ω Ω
  | trans {Ω₀ Ω₁ Ω₂ : GState}
      (h₀₁ : StateRelGen tps Ω₀ Ω₁) (h₁₂ : StateRelGen tps Ω₁ Ω₂) :
      StateRelGen tps Ω₀ Ω₂
  | toSymbolic {Ω_l Ω_r : GState} {h : GHole} {v : GVal} {σ : LLBCSharp.SymId} {τ : GTy}
      (hlook : Ω_l.lookupHole? h = some v)
      (hnotInAbs : h.insideAbs = false)
      (hplain : v.isPlain tps = true)
      (hfresh : Ω_l.FreshSym σ)
      (hupd : Ω_l.updateHole? h (.sym σ τ) = some Ω_r)
      (hsize : sizeEqBool v.ty τ = true)
      (hty : v.ty = τ)
      (huniq : h.UniqueAbsIn Ω_l) :
      StateRelGen tps Ω_l Ω_r
  | moveValue {Ω_l Ω₁ : GState} {h : GHole} {v : GVal} {u : LLBCSharp.Unnamed} {τ : GTy}
      (hlook : Ω_l.lookupHole? h = some v)
      (hnoOuter : v.hasOuterLoan = false)
      (hnotInBor : h.insideBorrowedValue = false)
      (hnotInAbs : h.insideAbs = false)
      (hupd : Ω_l.updateHole? h (.bot τ) = some Ω₁)
      (hfresh : Ω₁.lookupIdent? (.unnamed u) = none)
      (hsize : sizeEqBool v.ty τ = true)
      (hnotBot : v.isBot = false)
      (hty : v.ty.eqUpToRegions τ = true) :
      StateRelGen tps Ω_l (Ω₁.setIdent (.unnamed u) v)
  | toAbs {Ω_l : GState} {u : LLBCSharp.Unnamed} {v : GVal} {As : List GRegionAbs}
      (hlook : Ω_l.lookupIdent? (.unnamed u) = some v)
      (htoAbs : ToAbsGen tps v As)
      (hnodup : (As.map GRegionAbs.absId).Nodup)
      (hfresh : ∀ A ∈ As, Ω_l.FreshAbsId A.absId) :
      StateRelGen tps Ω_l ((Ω_l.eraseIdent (.unnamed u)).pushAbsList As)
  | toAbsSymB {Ω_l : GState} {u : LLBCSharp.Unnamed} {σ : LLBCSharp.SymId} {τ : GTy}
      {absId : LLBCSharp.AbsId} {regions : List LLBC.RegionVar}
      (hlook : Ω_l.lookupIdent? (.unnamed u) = some (.symB σ τ))
      (hfresh : Ω_l.FreshAbsId absId)
      (hreg : regions ≠ [])
      (hflat : τ.flatMutGen tps = true)
      (hforget : τ.isFlatSymForgetGen tps = true)
      (hregs : (∃ tp ∈ tps, ∃ r_tp, tp.noBorrows = false ∧ tp.implicitRegion = some r_tp ∧
          τ = .tvar tp.id ∧ regions = [r_tp]) ∨
        (τ.hasBorrowsOf [] = true ∧ regions = (τ.allRegionsGen tps).eraseDups))
      (hnoStaticReg : regions.contains LLBCSharp.staticRegion = false := by decide)
      (hnoStaticTy : τ.mayContainStaticOf tps = Bool.false ∨ ∃ tp ∈ tps, τ = .tvar tp.id := by decide) :
      StateRelGen tps Ω_l
        ((Ω_l.eraseIdent (.unnamed u)).pushAbs
          { absId := absId, regions := regions, isImplicit := true
            projs := regions.map (fun r => .projBorrows σ τ [r]) })
  | substSymBAt {Ω_l : GState} (h : GHole) (σ_new σ_old : LLBCSharp.SymId) (τ : GTy)
      (hlook : Ω_l.lookupHole? h = some (.symB σ_old τ))
      (hnotInAbs : h.insideAbs = false)
      (hfresh : Ω_l.FreshSym σ_new)
      (hunique : (Ω_l.updateHole? h (.bot τ)).map (·.hasNoEnvOrValsSym σ_old) = some true)
      (hprojsTy : ∀ A ∈ Ω_l.abs, ∀ p ∈ A.projs, p.containsSym σ_old = true →
        A.isImplicit = true ∧ p.ty = τ ∧ ∀ r ∈ p.regions, r ∈ τ.allRegionsGen tps)
      (hnr : τ.noRawPtrRegionsStrictGen tps = true) :
      StateRelGen tps Ω_l (Ω_l.substSymB σ_new σ_old)
  | substLoan {Ω_l : GState} (ℓ_new ℓ_old : LLBC.Loan)
      (hfresh : Ω_l.FreshLoan ℓ_new)
      (hvalid : Ω_l.ValidSubstLoan ℓ_old) :
      StateRelGen tps Ω_l (Ω_l.substLoan ℓ_new ℓ_old)
  | reborrowMutBorrow {Ω_l Ω₁ : GState} {h : GHole} {ℓ₀ ℓ₁ : LLBC.Loan} {v : GVal}
      {τ : GTy} {u : LLBCSharp.Unnamed}
      (hlook : Ω_l.lookupHole? h = some (.borrowMut ℓ₀ v))
      (hfreshLoan : Ω_l.FreshLoan ℓ₁)
      (hupd : Ω_l.updateHole? h (.borrowMut ℓ₁ v) = some Ω₁)
      (hfreshAnon : Ω₁.lookupIdent? (.unnamed u) = none)
      (hsize : sizeEqBool v.ty τ = true)
      (hty : v.ty.eqUpToRegions τ = true)
      (huniq : h.UniqueAbsIn Ω_l)
      (hnotInShr : h.insideSharedValue = false)
      (hnotInAbs : h.insideAbs = false) :
      StateRelGen tps Ω_l (Ω₁.setIdent (.unnamed u) (.borrowMut ℓ₀ (.loanMut ℓ₁ τ)))
  | mergeAbs {Ω_l : GState} {A₀ A₁ A : GRegionAbs}
      (hA₀ : Ω_l.lookupAbs? A₀.absId = some A₀) (hA₁ : Ω_l.lookupAbs? A₁.absId = some A₁)
      (hne : A₀.absId ≠ A₁.absId) (hmerge : MergeAbsGen A₀ A₁ A)
      (huniq₀ : Ω_l.UniqueAbsAt A₀.absId) (huniq₁ : Ω_l.UniqueAbsAt A₁.absId)
      (hfreshAbs : ((Ω_l.removeAbs A₀.absId).removeAbs A₁.absId).FreshAbsId A.absId)
      (hnoDupShr : ∀ ℓ : LLBC.Loan, A₁.containsBorrowShrRes ℓ = true → A.containsBorrowShrRes ℓ = false →
        ((Ω_l.removeAbs A₀.absId).removeAbs A₁.absId).containsLoanShr ℓ = false)
      (hnoDupMut : ∀ ℓ : LLBC.Loan, A₀.containsLoanMut ℓ = true → A.containsLoanMut ℓ = false →
        ((Ω_l.removeAbs A₀.absId).removeAbs A₁.absId).FreshLoan ℓ ∧ A.containsLoan ℓ = false)
      (hnoUncancMut : ∀ ℓ : LLBC.Loan, A₀.containsLoanMut ℓ = true → A₁.containsBorrowMut ℓ = true →
        A.containsLoanMut ℓ = false)
      (hnoUncancProj : ∀ (σ : LLBCSharp.SymId) (τ₀ τ₁ : GTy) (R₀ R₁ : List LLBC.RegionVar),
        GAbsProj.projLoans σ τ₀ R₀ ∈ A₀.projs → GAbsProj.projBorrows σ τ₁ R₁ ∈ A₁.projs →
        GAbsProj.projLoans σ τ₀ R₀ ∉ A.projs ∧ GAbsProj.projBorrows σ τ₁ R₁ ∉ A.projs)
      (hdisjProjBorrows : ∀ p ∈ A₀.projBorrowsData, ∀ q ∈ A₁.projBorrowsData, p.1 ≠ q.1)
      (huniqProjCancel : A₀.uniqProjCancelGen A₁ = true) (hwaits₀ : A₀.waitsOn = []) (hwaits₁ : A₁.waitsOn = [])
      (hnoWaiter : ∀ C ∈ Ω_l.abs, C.absId ≠ A₀.absId → C.absId ≠ A₁.absId →
        A₀.absId ∉ C.waitsOn ∧ A₁.absId ∉ C.waitsOn)
      (hnoCancelBorrow : ∀ ℓ τ R, (∃ C ∈ Ω_l.abs, GAbsProj.pendingProjLoans ℓ τ R ∈ C.projs) →
        (GVal.borrowMut ℓ (.ignored τ) ∈ A₀.vals ∨ GVal.borrowMut ℓ (.ignored τ) ∈ A₁.vals) →
          GVal.borrowMut ℓ (.ignored τ) ∈ A.vals)
      (hnoCancelLoan : ∀ ℓ τ R, (∃ C ∈ Ω_l.abs, GAbsProj.pendingProjBorrows ℓ τ R ∈ C.projs) →
        (A₀.containsLoanMut ℓ = true ∨ A₁.containsLoanMut ℓ = true) → A.containsLoanMut ℓ = true)
      (hnoPending₀ : ∀ p ∈ A₀.projs, p.isPending = false) (hnoPending₁ : ∀ p ∈ A₁.projs, p.isPending = false)
      (hchild₀ : A₀.edgeOutIds = []) (hchild₁ : A₁.edgeOutIds = [])
      (hnoImpStatic : tps.all (fun tp => tp.implicitRegion != some LLBCSharp.staticRegion) = true := by decide) :
      StateRelGen tps Ω_l (((Ω_l.removeAbs A₀.absId).removeAbs A₁.absId).pushAbs A)
  | mergeAbsWaits {Ω_l : GState} {A₀ A₁ A : GRegionAbs}
      (hA₀ : Ω_l.lookupAbs? A₀.absId = some A₀) (hA₁ : Ω_l.lookupAbs? A₁.absId = some A₁)
      (hne : A₀.absId ≠ A₁.absId) (hmerge : MergeAbsGen A₀ A₁ A)
      (huniq₀ : Ω_l.UniqueAbsAt A₀.absId) (huniq₁ : Ω_l.UniqueAbsAt A₁.absId)
      (hfreshAbs : ((Ω_l.removeAbs A₀.absId).removeAbs A₁.absId).FreshAbsId A.absId)
      (hnoDupShr : ∀ ℓ : LLBC.Loan, A₁.containsBorrowShrRes ℓ = true → A.containsBorrowShrRes ℓ = false →
        ((Ω_l.removeAbs A₀.absId).removeAbs A₁.absId).containsLoanShr ℓ = false)
      (hnoDupMut : ∀ ℓ : LLBC.Loan, A₀.containsLoanMut ℓ = true → A.containsLoanMut ℓ = false →
        ((Ω_l.removeAbs A₀.absId).removeAbs A₁.absId).FreshLoan ℓ ∧ A.containsLoan ℓ = false)
      (hnoUncancMut : ∀ ℓ : LLBC.Loan, A₀.containsLoanMut ℓ = true → A₁.containsBorrowMut ℓ = true →
        A.containsLoanMut ℓ = false)
      (hnoUncancProj : ∀ (σ : LLBCSharp.SymId) (τ₀ τ₁ : GTy) (R₀ R₁ : List LLBC.RegionVar),
        GAbsProj.projLoans σ τ₀ R₀ ∈ A₀.projs → GAbsProj.projBorrows σ τ₁ R₁ ∈ A₁.projs →
        GAbsProj.projLoans σ τ₀ R₀ ∉ A.projs ∧ GAbsProj.projBorrows σ τ₁ R₁ ∉ A.projs)
      (hdisjProjBorrows : ∀ p ∈ A₀.projBorrowsData, ∀ q ∈ A₁.projBorrowsData, p.1 ≠ q.1)
      (huniqProjCancel : A₀.uniqProjCancelGen A₁ = true)
      (hnoBoth : ∀ C ∈ Ω_l.abs, C.absId ≠ A₀.absId → C.absId ≠ A₁.absId → ¬ (A₀.absId ∈ C.waitsOn ∧ A₁.absId ∈ C.waitsOn))
      (hdisjWaits : ∀ w, w ∈ A₀.waitsOn → w ∉ A₁.waitsOn)
      (hdisjPendingLoans : ∀ p ∈ A₀.pendingProjLoansData, ∀ q ∈ A₁.pendingProjLoansData, p.1 ≠ q.1)
      (hdisjPendingBorrows : ∀ p ∈ A₀.pendingProjBorrowsData, ∀ q ∈ A₁.pendingProjBorrowsData, p.1 ≠ q.1)
      (hnoReach : Ω_l.waitsReachable A₀.absId A₁.absId = false ∧ Ω_l.waitsReachable A₁.absId A₀.absId = false)
      (hnoCancelBorrow : ∀ ℓ τ R, (∃ C ∈ Ω_l.abs, GAbsProj.pendingProjLoans ℓ τ R ∈ C.projs) →
        (GVal.borrowMut ℓ (.ignored τ) ∈ A₀.vals ∨ GVal.borrowMut ℓ (.ignored τ) ∈ A₁.vals) →
          GVal.borrowMut ℓ (.ignored τ) ∈ A.vals)
      (hnoCancelLoan : ∀ ℓ τ R, (∃ C ∈ Ω_l.abs, GAbsProj.pendingProjBorrows ℓ τ R ∈ C.projs) →
        (A₀.containsLoanMut ℓ = true ∨ A₁.containsLoanMut ℓ = true) → A.containsLoanMut ℓ = true)
      (hnoImpStatic : tps.all (fun tp => tp.implicitRegion != some LLBCSharp.staticRegion) = true := by decide) :
      StateRelGen tps Ω_l
        (((((Ω_l.removeAbs A₀.absId).removeAbs A₁.absId).rewriteWaitsOnAll A.absId A₀.absId).rewriteWaitsOnAll
          A.absId A₁.absId).pushAbs A)
  | mergeParentChildWaits {Ω_l : GState} {A₀ A₁ A' : GRegionAbs}
      (hA₀ : Ω_l.lookupAbs? A₀.absId = some A₀) (hA₁ : Ω_l.lookupAbs? A₁.absId = some A₁)
      (hne : A₀.absId ≠ A₁.absId) (hchild : A₁.absId ∈ A₀.waitsOn) (huniqW : A₀.waitsOn.Nodup)
      (hnoPending₀ : ∀ p ∈ A₀.projs, p.isPending = false) (hnoPending₁ : ∀ p ∈ A₁.projs, p.isPending = false)
      (hmerge : MergeAbsGen { A₀ with waitsOn := A₀.waitsOn.erase A₁.absId } A₁ A')
      (huniq₀ : Ω_l.UniqueAbsAt A₀.absId) (huniq₁ : Ω_l.UniqueAbsAt A₁.absId)
      (hfreshAbs : ((Ω_l.removeAbs A₀.absId).removeAbs A₁.absId).FreshAbsId A'.absId)
      (hnoDupShr : ∀ ℓ : LLBC.Loan, A₁.containsBorrowShrRes ℓ = true → A'.containsBorrowShrRes ℓ = false →
        ((Ω_l.removeAbs A₀.absId).removeAbs A₁.absId).containsLoanShr ℓ = false)
      (hnoDupMut : ∀ ℓ : LLBC.Loan, A₀.containsLoanMut ℓ = true → A'.containsLoanMut ℓ = false →
        ((Ω_l.removeAbs A₀.absId).removeAbs A₁.absId).FreshLoan ℓ ∧ A'.containsLoan ℓ = false)
      (hnoUncancMut : ∀ ℓ : LLBC.Loan, A₀.containsLoanMut ℓ = true → A₁.containsBorrowMut ℓ = true →
        A'.containsLoanMut ℓ = false)
      (hnoUncancProj : ∀ (σ : LLBCSharp.SymId) (τ₀ τ₁ : GTy) (R₀ R₁ : List LLBC.RegionVar),
        GAbsProj.projLoans σ τ₀ R₀ ∈ A₀.projs → GAbsProj.projBorrows σ τ₁ R₁ ∈ A₁.projs →
        GAbsProj.projLoans σ τ₀ R₀ ∉ A'.projs ∧ GAbsProj.projBorrows σ τ₁ R₁ ∉ A'.projs)
      (hdisjProjBorrows : ∀ p ∈ A₀.projBorrowsData, ∀ q ∈ A₁.projBorrowsData, p.1 ≠ q.1)
      (huniqProjCancel : A₀.uniqProjCancelGen A₁ = true)
      (hnoOtherWaiter : ∀ C ∈ Ω_l.abs, C.absId ≠ A₀.absId → C.absId ≠ A₁.absId → A₁.absId ∉ C.waitsOn)
      (hdisjWaits : ∀ w, w ∈ A₀.waitsOn → w ≠ A₁.absId → w ∉ A₁.waitsOn)
      (hnoReach₁₀ : Ω_l.waitsReachable A₁.absId A₀.absId = false)
      (hnoCancelBorrow : ∀ ℓ τ R, (∃ C ∈ Ω_l.abs, GAbsProj.pendingProjLoans ℓ τ R ∈ C.projs) →
        (GVal.borrowMut ℓ (.ignored τ) ∈ A₀.vals ∨ GVal.borrowMut ℓ (.ignored τ) ∈ A₁.vals) →
          GVal.borrowMut ℓ (.ignored τ) ∈ A'.vals)
      (hnoCancelLoan : ∀ ℓ τ R, (∃ C ∈ Ω_l.abs, GAbsProj.pendingProjBorrows ℓ τ R ∈ C.projs) →
        (A₀.containsLoanMut ℓ = true ∨ A₁.containsLoanMut ℓ = true) → A'.containsLoanMut ℓ = true)
      (hnoImpStatic : tps.all (fun tp => tp.implicitRegion != some LLBCSharp.staticRegion) = true := by decide) :
      StateRelGen tps Ω_l
        (((((Ω_l.removeAbs A₀.absId).removeAbs A₁.absId).rewriteWaitsOnAll A'.absId A₀.absId).rewriteWaitsOnAll
          A'.absId A₁.absId).pushAbs { A' with edgeOutIds := A₀.edgeOutIds })
  | absPerm {Ω_l : GState} {A : GRegionAbs} {vals' : List GVal}
      (hA : Ω_l.lookupAbs? A.absId = some A)
      (hperm : A.vals.Perm vals')
      (huniq : Ω_l.UniqueAbsAt A.absId) :
      StateRelGen tps Ω_l (Ω_l.updateAbsVals A.absId vals')
  | absPermProjs {Ω_l : GState} {A : GRegionAbs} {projs' : List GAbsProj}
      (hA : Ω_l.lookupAbs? A.absId = some A)
      (hperm : A.projs.Perm projs')
      (hpendNodup : A.pendingProjLoansData.Nodup ∧ A.pendingProjBorrowsData.Nodup)
      (huniq : Ω_l.UniqueAbsAt A.absId) :
      StateRelGen tps Ω_l (Ω_l.updateAbsProjs A.absId projs')
  | absClearValue {Ω_l : GState} {A : GRegionAbs} {v : GVal} {pre suf : List GVal}
      (hA : Ω_l.lookupAbs? A.absId = some A)
      (hclear : v.hasNoLoansOrBorrows tps = true)
      (hvals : A.vals = pre ++ [v] ++ suf)
      (huniq : Ω_l.UniqueAbsAt A.absId) :
      StateRelGen tps Ω_l (Ω_l.updateAbsVals A.absId (pre ++ suf))
  | absTaintNoPureShr {Ω_l : GState} {A : GRegionAbs}
      (hA : Ω_l.lookupAbs? A.absId = some A)
      (hfalse : A.noPureShr = false)
      (hnoPureWaiter : ∀ C ∈ Ω_l.abs, A.absId ∈ C.waitsOn → C.noPureShr = true)
      (huniq : Ω_l.UniqueAbsAt A.absId)
      (hnotStatic : A.regions.contains LLBCSharp.staticRegion = false := by decide) :
      StateRelGen tps Ω_l (Ω_l.updateAbsNoPureShr A.absId true)
  | dropStaticMut {Ω_l Ω_r : GState} {h_bor : GHole} {ℓ : LLBC.Loan} {v_plain : GVal}
      {A : GRegionAbs} {τ : GTy}
      (hlook : Ω_l.lookupHole? h_bor = some (.borrowMut ℓ v_plain))
      (hnotInBor : h_bor.insideBorrowedValue = false := by decide)
      (hnotInAbs : h_bor.insideAbs = false := by decide)
      (hplain : v_plain.isPlain tps = true := by decide)
      (hA : A ∈ Ω_l.abs)
      (hnotImp : A.isImplicit = false := by decide)
      (hregs : A.regions = [LLBCSharp.staticRegion] := by decide)
      (hnoImpStatic : tps.all (fun tp => tp.implicitRegion != some LLBCSharp.staticRegion) = true := by decide)
      (hloan : .loanMut ℓ τ ∈ A.vals)
      (hnoBor : τ.hasBorrowsOf tps = false := by decide)
      (hnr : τ.noRawPtrRegionsOf tps = true := by decide)
      (hupd : Ω_l.updateHole? h_bor (.bot (.refMut 0 v_plain.ty)) = some Ω_r) :
      StateRelGen tps Ω_l Ω_r
  | dropStaticLoanMut {Ω_l : GState} {A : GRegionAbs} {ℓ : LLBC.Loan} {τ : GTy}
      {pre suf : List GVal}
      (hA : Ω_l.lookupAbs? A.absId = some A)
      (hnotImp : A.isImplicit = false := by decide)
      (hregs : A.regions = [LLBCSharp.staticRegion] := by decide)
      (hprojs : A.projs = [] := by decide)
      (hnoImpStatic : tps.all (fun tp => tp.implicitRegion != some LLBCSharp.staticRegion) = true := by decide)
      (hvals : A.vals = pre ++ [.loanMut ℓ τ] ++ suf)
      (hnoBor : Ω_l.containsBorrowMut ℓ = false := by decide)
      (hfreshLoan : (Ω_l.updateAbsVals A.absId (pre ++ suf)).FreshLoan ℓ)
      (huniq : Ω_l.UniqueAbsAt A.absId) :
      StateRelGen tps Ω_l (Ω_l.updateAbsVals A.absId (pre ++ suf))
  | dropStaticShr {Ω_l Ω_r : GState} {h : GHole} {ℓ_s : LLBC.Loan} {τ : GTy}
      {A : GRegionAbs}
      (hlook : Ω_l.lookupHole? h = some (.borrowShr ℓ_s τ))
      (hnotInBor : h.insideBorrowedValue = false := by decide)
      (hnotInAbs : h.insideAbs = false := by decide)
      (hA : A ∈ Ω_l.abs)
      (hnotImp : A.isImplicit = false := by decide)
      (hregs : A.regions = [LLBCSharp.staticRegion] := by decide)
      (hnoImpStatic : tps.all (fun tp => tp.implicitRegion != some LLBCSharp.staticRegion) = true := by decide)
      (hloan : A.containsLoanShr ℓ_s = true := by decide)
      (hupd : Ω_l.updateHole? h (.bot (.ref 0 τ)) = some Ω_r) :
      StateRelGen tps Ω_l Ω_r
  | dropStaticLoanShr {Ω_l : GState} {A : GRegionAbs} {ℓ : LLBC.Loan} {v : GVal}
      {pre suf : List GVal}
      (hA : Ω_l.lookupAbs? A.absId = some A)
      (hnotImp : A.isImplicit = false := by decide)
      (hregs : A.regions = [LLBCSharp.staticRegion] := by decide)
      (hprojs : A.projs = [] := by decide)
      (hnoImpStatic : tps.all (fun tp => tp.implicitRegion != some LLBCSharp.staticRegion) = true := by decide)
      (hvals : A.vals = pre ++ [.loanShr ℓ v] ++ suf)
      (hnoBor : Ω_l.containsBorrowShrRes ℓ = false := by decide)
      (hdrop : v.isShrDropVal tps = true := by decide)
      (hfreshLoan : (Ω_l.updateAbsVals A.absId (pre ++ suf)).FreshLoan ℓ)
      (huniq : Ω_l.UniqueAbsAt A.absId)
      (hborHasLoan : ∀ ℓ', v.containsBorrowShrRes ℓ' = true → Ω_l.hasLiveLoanShr ℓ' = true := by
        intro ℓ' h; revert ℓ' h; decide) :
      StateRelGen tps Ω_l (Ω_l.updateAbsVals A.absId (pre ++ suf))
  | clearStaticAbs {Ω_l : GState} {A : GRegionAbs}
      (hA : Ω_l.lookupAbs? A.absId = some A)
      (hnotImp : A.isImplicit = false := by decide)
      (hregs : A.regions = [LLBCSharp.staticRegion] := by decide)
      (hnoImpStatic : tps.all (fun tp => tp.implicitRegion != some LLBCSharp.staticRegion) = true := by decide)
      (hempty : A.vals = [] ∧ A.projs = [])
      (hwaits : A.waitsOn = [] := by decide)
      (hnoWaiter : ∀ C ∈ Ω_l.abs, A.absId ∉ C.waitsOn)
      (hnoEdgeOut : ∀ C ∈ Ω_l.abs, C.absId ≠ A.absId → A.absId ∉ C.edgeOutIds)
      (huniq : Ω_l.UniqueAbsAt A.absId) :
      StateRelGen tps Ω_l (Ω_l.removeAbs A.absId)
  | introEmptyAbs {Ω_l : GState} {absId : LLBCSharp.AbsId} {regions : List LLBC.RegionVar}
      (hfresh : Ω_l.FreshAbsId absId)
      (hnoDangling : ∀ C ∈ Ω_l.abs, absId ∉ C.waitsOn ∧ absId ∉ C.edgeOutIds := by decide)
      (hstaticReg : (!regions.contains LLBCSharp.staticRegion ||
        (regions == [LLBCSharp.staticRegion] &&
          tps.all (fun tp => tp.implicitRegion != some LLBCSharp.staticRegion))) = true := by decide) :
      StateRelGen tps Ω_l (Ω_l.pushAbs { absId := absId, regions := regions, vals := [] })

/-! ## Section 5: `InitSymGen`, `GInstSig`, `JoinStateGen`, `SymEvalStmtGen`, `FinalSymGen`, & `BorrowChecksGen` -/

/-- Whether a `GAbsProj` is `.pendingProjLoans`. -/
def GAbsProj.isPendingProjLoans : GAbsProj → Bool
  | .pendingProjLoans _ _ _ => true
  | _ => false

/-- Generic link between `pipe_{r_tp}` and `main_{r_tp}` abstractions on `FinalSymGen`,
    mirroring `LLBCSharp.InternalLink`. -/
inductive GInternalLink where
  | mutLoan (ℓ : LLBC.Loan) (τ : GTy)
  | symProj (σ : LLBCSharp.SymId) (τ : GTy)
  deriving DecidableEq, Repr

namespace GInternalLink

def pipeVals : GInternalLink → List GVal
  | .mutLoan ℓ τ => [.borrowMut ℓ (.ignored τ)]
  | .symProj _ _ => []

def pipeProjs (ρ : LLBC.RegionVar) : GInternalLink → List GAbsProj
  | .mutLoan _ _ => []
  | .symProj σ τ => [.projBorrows σ τ [ρ]]

def mainVals : GInternalLink → List GVal
  | .mutLoan ℓ τ => [.loanMut ℓ τ]
  | .symProj _ _ => []

def mainProjs (ρ : LLBC.RegionVar) : GInternalLink → List GAbsProj
  | .mutLoan _ _ => []
  | .symProj σ τ => [.projLoans σ τ [ρ]]

def mutBeforeSymProjGen (tps : List TyParamDecl) : List GInternalLink → Bool
  | [] => true
  | .mutLoan _ τ :: rest => !τ.hasBorrowsOf tps && mutBeforeSymProjGen tps rest
  | .symProj _ _ :: rest =>
    rest.all (fun | .symProj _ _ => true | _ => false)

end GInternalLink

def GAbsMap.containsLoan (A : LLBC.RegionVar → List GVal × List GAbsProj)
    (P M : LLBC.RegionVar → List GAbsProj) (ℓ : LLBC.Loan) : Prop :=
  ∃ r, (A r).1.any (GVal.containsLoan ℓ) = true ∨
    (A r).2.any (GAbsProj.containsLoan ℓ) = true ∨
    (P r).any (GAbsProj.containsLoan ℓ) = true ∨
    (M r).any (GAbsProj.containsLoan ℓ) = true

def GAbsMap.containsSym (A : LLBC.RegionVar → List GVal × List GAbsProj)
    (P M : LLBC.RegionVar → List GAbsProj) (σ : LLBCSharp.SymId) : Prop :=
  ∃ r, (A r).1.any (GVal.containsSym σ) = true ∨
    (A r).2.any (GAbsProj.containsSym σ) = true ∨
    (P r).any (GAbsProj.containsSym σ) = true ∨
    (M r).any (GAbsProj.containsSym σ) = true

def DisjGAbsLoan
    (A₀ : LLBC.RegionVar → List GVal × List GAbsProj) (P₀ M₀ : LLBC.RegionVar → List GAbsProj)
    (A₁ : LLBC.RegionVar → List GVal × List GAbsProj) (P₁ M₁ : LLBC.RegionVar → List GAbsProj) :
    Prop :=
  ∀ ℓ, GAbsMap.containsLoan A₀ P₀ M₀ ℓ → ¬ GAbsMap.containsLoan A₁ P₁ M₁ ℓ

def DisjGAbsSym
    (A₀ : LLBC.RegionVar → List GVal × List GAbsProj) (P₀ M₀ : LLBC.RegionVar → List GAbsProj)
    (A₁ : LLBC.RegionVar → List GVal × List GAbsProj) (P₁ M₁ : LLBC.RegionVar → List GAbsProj) :
    Prop :=
  ∀ σ, GAbsMap.containsSym A₀ P₀ M₀ σ → ¬ GAbsMap.containsSym A₁ P₁ M₁ σ

def DisjProjOutputGen (v₀ : GVal)
    (A₀ : LLBC.RegionVar → List GVal × List GAbsProj) (P₀ M₀ : LLBC.RegionVar → List GAbsProj)
    (v₁ : GVal)
    (A₁ : LLBC.RegionVar → List GVal × List GAbsProj) (P₁ M₁ : LLBC.RegionVar → List GAbsProj) :
    Prop :=
  (∀ ℓ, (v₀.containsLoan ℓ = true ∨ GAbsMap.containsLoan A₀ P₀ M₀ ℓ) →
    v₁.containsLoan ℓ = false ∧ ¬ GAbsMap.containsLoan A₁ P₁ M₁ ℓ) ∧
  (∀ σ, (v₀.containsSym σ = true ∨ GAbsMap.containsSym A₀ P₀ M₀ σ) →
    v₁.containsSym σ = false ∧ ¬ GAbsMap.containsSym A₁ P₁ M₁ σ)

def DisjProjOutputGenList (v₀ : GVal)
    (A₀ : LLBC.RegionVar → List GVal × List GAbsProj) (P₀ M₀ : LLBC.RegionVar → List GAbsProj)
    (vs : List GVal)
    (A₁ : LLBC.RegionVar → List GVal × List GAbsProj) (P₁ M₁ : LLBC.RegionVar → List GAbsProj) :
    Prop :=
  (∀ ℓ, (v₀.containsLoan ℓ = true ∨ GAbsMap.containsLoan A₀ P₀ M₀ ℓ) →
    vs.any (GVal.containsLoan ℓ) = false ∧ ¬ GAbsMap.containsLoan A₁ P₁ M₁ ℓ) ∧
  (∀ σ, (v₀.containsSym σ = true ∨ GAbsMap.containsSym A₀ P₀ M₀ σ) →
    vs.any (GVal.containsSym σ) = false ∧ ¬ GAbsMap.containsSym A₁ P₁ M₁ σ)

/-- Generic output projection for `InitSymGen`, `GInstSig`, and `FinalSymGen`, separating
    explicit region abstractions `(A_main)`, implicit nested pipe projectors `(P_pipe)`,
    and implicit main projectors `(P_main)`, with freshness wrt `Ω` and pairwise disjointness. -/
inductive ProjOutputGen (tps : List TyParamDecl) (Ω : GState) :
    GTy → GVal → (LLBC.RegionVar → List GVal × List GAbsProj) →
    (LLBC.RegionVar → List GAbsProj) → (LLBC.RegionVar → List GAbsProj) → Type where
  | symbolic {τ : GTy} {σ : LLBCSharp.SymId}
      (hnoBor : τ.hasBorrowsOf tps = false)
      (hfreshSym : Ω.FreshSym σ) :
      ProjOutputGen tps Ω τ (.sym σ τ) (fun _ => ([], [])) (fun _ => []) (fun _ => [])
  | pair {τ₀ τ₁ : GTy} {v₀ v₁ : GVal}
      {A₀ A₁ : LLBC.RegionVar → List GVal × List GAbsProj}
      {P₀ P₁ M₀ M₁ : LLBC.RegionVar → List GAbsProj}
      (h₀ : ProjOutputGen tps Ω τ₀ v₀ A₀ P₀ M₀)
      (h₁ : ProjOutputGen tps Ω τ₁ v₁ A₁ P₁ M₁)
      (hdisj : DisjProjOutputGen v₀ A₀ P₀ M₀ v₁ A₁ P₁ M₁) :
      ProjOutputGen tps Ω (.pair τ₀ τ₁) (.pair v₀ v₁)
        (fun r => ((A₀ r).1 ++ (A₁ r).1, (A₀ r).2 ++ (A₁ r).2))
        (fun r => P₀ r ++ P₁ r) (fun r => M₀ r ++ M₁ r)
  | shared {ρ : LLBC.RegionVar} {τ : GTy} {σ : LLBCSharp.SymId} {ℓ : LLBC.Loan}
      (hnoBor : τ.hasBorrowsOf tps = false)
      (hfreshSym : Ω.FreshSym σ) (hfreshLoan : Ω.FreshLoan ℓ) :
      ProjOutputGen tps Ω (.ref ρ τ) (.borrowShr ℓ τ)
        (fun r => (if r == ρ then [.loanShr ℓ (.sym σ τ)] else [], []))
        (fun _ => []) (fun _ => [])
  | mutPlain {ρ : LLBC.RegionVar} {τ : GTy} {σ : LLBCSharp.SymId} {ℓ : LLBC.Loan}
      (hnoBor : τ.hasBorrowsOf tps = false)
      (hfreshSym : Ω.FreshSym σ) (hfreshLoan : Ω.FreshLoan ℓ) :
      ProjOutputGen tps Ω (.refMut ρ τ) (.borrowMut ℓ (.sym σ τ))
        (fun r => (if r == ρ then [.loanMut ℓ τ] else [], []))
        (fun _ => []) (fun _ => [])
  | mutNestedTvar {ρ : LLBC.RegionVar} {tp : TyParamDecl} {r_tp : LLBC.RegionVar}
      {ℓ : LLBC.Loan} {σ : LLBCSharp.SymId}
      (htp : tp ∈ tps) (hnb : tp.noBorrows = false) (hreg : tp.implicitRegion = some r_tp)
      (hnoSelf : r_tp ≠ ρ) (hfreshSym : Ω.FreshSym σ) (hfreshLoan : Ω.FreshLoan ℓ) :
      ProjOutputGen tps Ω (.refMut ρ (.tvar tp.id)) (.borrowMut ℓ (.symB σ (.tvar tp.id)))
        (fun r => (if r == ρ then [.loanMut ℓ (.tvar tp.id)] else [], []))
        (fun r => if r == r_tp then [.pendingProjBorrows ℓ (.tvar tp.id) [r_tp]] else [])
        (fun r => if r == r_tp then [.projLoans σ (.tvar tp.id) [r_tp]] else [])
  | symProjTvar {tp : TyParamDecl} {r_tp : LLBC.RegionVar} {σ : LLBCSharp.SymId}
      (htp : tp ∈ tps) (hnb : tp.noBorrows = false) (hreg : tp.implicitRegion = some r_tp)
      (hfreshSym : Ω.FreshSym σ) :
      ProjOutputGen tps Ω (.tvar tp.id) (.symB σ (.tvar tp.id))
        (fun _ => ([], [])) (fun _ => [])
        (fun r => if r == r_tp then [.projLoans σ (.tvar tp.id) [r_tp]] else [])
  | symProjAdt {s : GAdtSpec} {σ : LLBCSharp.SymId}
      (hbor : (GTy.adt s).hasBorrowsOf tps = true)
      (hregs : s.regionArgs ≠ []) (hfreshSym : Ω.FreshSym σ) :
      ProjOutputGen tps Ω (.adt s) (.symB σ (.adt s))
        (fun r => ([], if s.regionArgs.contains r then [.projLoans σ (.adt s) [r]] else []))
        (fun _ => []) (fun _ => [])

/-- List-level `ProjOutputGen`. -/
inductive ProjOutputGenList (tps : List TyParamDecl) (Ω : GState) :
    List GTy → List GVal → (LLBC.RegionVar → List GVal × List GAbsProj) →
    (LLBC.RegionVar → List GAbsProj) → (LLBC.RegionVar → List GAbsProj) → Type where
  | nil : ProjOutputGenList tps Ω [] [] (fun _ => ([], [])) (fun _ => []) (fun _ => [])
  | cons {τ : GTy} {τs : List GTy} {v : GVal} {vs : List GVal}
      {A_h A_t : LLBC.RegionVar → List GVal × List GAbsProj}
      {P_h P_t M_h M_t : LLBC.RegionVar → List GAbsProj}
      (hh : ProjOutputGen tps Ω τ v A_h P_h M_h)
      (ht : ProjOutputGenList tps Ω τs vs A_t P_t M_t)
      (hdisj : DisjProjOutputGenList v A_h P_h M_h vs A_t P_t M_t) :
      ProjOutputGenList tps Ω (τ :: τs) (v :: vs)
        (fun r => ((A_h r).1 ++ (A_t r).1, (A_h r).2 ++ (A_t r).2))
        (fun r => P_h r ++ P_t r) (fun r => M_h r ++ M_t r)

/-- External environment projection for `InitSymGen` with freshness wrt `Ω` and disjointness. -/
inductive InitExternGen (tps : List TyParamDecl) (Ω : GState) :
    GTy → (LLBC.RegionVar → List GVal × List GAbsProj) →
    (LLBC.RegionVar → List GAbsProj) → (LLBC.RegionVar → List GAbsProj) → Type where
  | symbolic {τ : GTy} (hnoBor : τ.hasBorrowsOf tps = false) :
      InitExternGen tps Ω τ (fun _ => ([], [])) (fun _ => []) (fun _ => [])
  | pair {τ₀ τ₁ : GTy} {A₀ A₁ : LLBC.RegionVar → List GVal × List GAbsProj}
      {P₀ P₁ M₀ M₁ : LLBC.RegionVar → List GAbsProj}
      (h₀ : InitExternGen tps Ω τ₀ A₀ P₀ M₀)
      (h₁ : InitExternGen tps Ω τ₁ A₁ P₁ M₁)
      (hdisjLoan : DisjGAbsLoan A₀ P₀ M₀ A₁ P₁ M₁)
      (hdisjSym : DisjGAbsSym A₀ P₀ M₀ A₁ P₁ M₁) :
      InitExternGen tps Ω (.pair τ₀ τ₁)
        (fun r => ((A₀ r).1 ++ (A₁ r).1, (A₀ r).2 ++ (A₁ r).2))
        (fun r => P₀ r ++ P₁ r) (fun r => M₀ r ++ M₁ r)
  | shared {ρ : LLBC.RegionVar} {τ : GTy} {ℓ : LLBC.Loan}
      (hnoBor : τ.hasBorrowsOf tps = false) (hfreshLoan : Ω.FreshLoan ℓ) :
      InitExternGen tps Ω (.ref ρ τ)
        (fun r => (if r == ρ then [.borrowShr ℓ τ] else [], []))
        (fun _ => []) (fun _ => [])
  | mutPlain {ρ : LLBC.RegionVar} {τ : GTy} {ℓ : LLBC.Loan}
      (hnoBor : τ.hasBorrowsOf tps = false) (hfreshLoan : Ω.FreshLoan ℓ) :
      InitExternGen tps Ω (.refMut ρ τ)
        (fun r => (if r == ρ then [.borrowMut ℓ (.ignored τ)] else [], []))
        (fun _ => []) (fun _ => [])
  | mutNestedTvar {ρ : LLBC.RegionVar} {tp : TyParamDecl} {r_tp : LLBC.RegionVar}
      {ℓ_ext : LLBC.Loan} {σ_ext : LLBCSharp.SymId}
      (htp : tp ∈ tps) (hnb : tp.noBorrows = false) (hreg : tp.implicitRegion = some r_tp)
      (hnoSelf : r_tp ≠ ρ) (hfreshLoan : Ω.FreshLoan ℓ_ext) (hfreshSym : Ω.FreshSym σ_ext) :
      InitExternGen tps Ω (.refMut ρ (.tvar tp.id))
        (fun r => (if r == ρ then [.borrowMut ℓ_ext (.ignored (.tvar tp.id))] else [], []))
        (fun r => if r == r_tp then [.pendingProjLoans ℓ_ext (.tvar tp.id) [r_tp]] else [])
        (fun r => if r == r_tp then [.projBorrows σ_ext (.tvar tp.id) [r_tp]] else [])
  | symProjTvar {tp : TyParamDecl} {r_tp : LLBC.RegionVar} {σ_ext : LLBCSharp.SymId}
      (htp : tp ∈ tps) (hnb : tp.noBorrows = false) (hreg : tp.implicitRegion = some r_tp)
      (hfreshSym : Ω.FreshSym σ_ext) :
      InitExternGen tps Ω (.tvar tp.id)
        (fun _ => ([], [])) (fun _ => [])
        (fun r => if r == r_tp then [.projBorrows σ_ext (.tvar tp.id) [r_tp]] else [])
  | symProjAdt {s : GAdtSpec} {σ_ext : LLBCSharp.SymId}
      (hbor : (GTy.adt s).hasBorrowsOf tps = true)
      (hregs : s.regionArgs ≠ []) (hfreshSym : Ω.FreshSym σ_ext) :
      InitExternGen tps Ω (.adt s)
        (fun r => ([], if s.regionArgs.contains r then [.projBorrows σ_ext (.adt s) [r]] else []))
        (fun _ => []) (fun _ => [])

/-- List-level `InitExternGen`. -/
inductive InitExternGenList (tps : List TyParamDecl) (Ω : GState) :
    List GTy → (LLBC.RegionVar → List GVal × List GAbsProj) →
    (LLBC.RegionVar → List GAbsProj) → (LLBC.RegionVar → List GAbsProj) → Type where
  | nil : InitExternGenList tps Ω [] (fun _ => ([], [])) (fun _ => []) (fun _ => [])
  | cons {τ : GTy} {τs : List GTy}
      {A_h A_t : LLBC.RegionVar → List GVal × List GAbsProj}
      {P_h P_t M_h M_t : LLBC.RegionVar → List GAbsProj}
      (hh : InitExternGen tps Ω τ A_h P_h M_h)
      (ht : InitExternGenList tps Ω τs A_t P_t M_t)
      (hdisjLoan : DisjGAbsLoan A_h P_h M_h A_t P_t M_t)
      (hdisjSym : DisjGAbsSym A_h P_h M_h A_t P_t M_t) :
      InitExternGenList tps Ω (τ :: τs)
        (fun r => ((A_h r).1 ++ (A_t r).1, (A_h r).2 ++ (A_t r).2))
        (fun r => P_h r ++ P_t r) (fun r => M_h r ++ M_t r)

/-- Implicit borrow-bearing type parameters `(tp, r_tp)` of `gfd`. -/
def GFunDecl.implicitRegions (gfd : GFunDecl) : List (TyParamDecl × LLBC.RegionVar) :=
  gfd.tyParams.filterMap fun tp =>
    if tp.noBorrows then none else tp.implicitRegion.map (fun r => (tp, r))

/-- Whether `r_tp` occurs nested inside `&^ρ mut ...` in `gfd.params` or `gfd.retTy`,
    collecting all enclosing explicit regions `ρ ∈ gfd.regions`. -/
def GTy.collectOuterOfImplicit (r_tp : LLBC.RegionVar) (tps : List TyParamDecl) :
    GTy → List LLBC.RegionVar
  | .pair τ₀ τ₁ | .sum τ₀ τ₁ =>
    (τ₀.collectOuterOfImplicit r_tp tps ++ τ₁.collectOuterOfImplicit r_tp tps).eraseDups
  | .ref _ τ | .unsafeCell τ => τ.collectOuterOfImplicit r_tp tps
  | .refMut ρ τ_in =>
    let rest := τ_in.collectOuterOfImplicit r_tp tps
    if ρ != r_tp && τ_in.containsRegion tps r_tp then (ρ :: rest).eraseDups else rest
  | _ => []

/-- Whether `r_in` occurs nested inside `&^ρ mut ...` in `τ`, collecting enclosing `ρ`. -/
def GTy.collectOuterOf (r_in : LLBC.RegionVar) (tps : List TyParamDecl) :
    GTy → List LLBC.RegionVar
  | .pair τ₀ τ₁ | .sum τ₀ τ₁ =>
    (τ₀.collectOuterOf r_in tps ++ τ₁.collectOuterOf r_in tps).eraseDups
  | .ref _ τ | .unsafeCell τ => τ.collectOuterOf r_in tps
  | .refMut ρ τ_in =>
    let rest := τ_in.collectOuterOf r_in tps
    if ρ != r_in && τ_in.containsRegion tps r_in then (ρ :: rest).eraseDups else rest
  | _ => []

def GFunDecl.outerRegionsOfImplicit (gfd : GFunDecl) (r_tp : LLBC.RegionVar) :
    List LLBC.RegionVar :=
  ((gfd.params.flatMap (fun (_, τ) => τ.collectOuterOfImplicit r_tp gfd.tyParams)) ++
    gfd.retTy.collectOuterOfImplicit r_tp gfd.tyParams).eraseDups

/-- Build explicit (`isImplicit := false`) and implicit (`pipe_{r_tp}`, `main_{r_tp}`,
    `isImplicit := true`) region abstractions for `gfd`, populating `edgeOutIds` and
    `impLinks`. -/
def buildGenAbsList (gfd : GFunDecl)
    (absIds pipeIds mainImpIds : List LLBCSharp.AbsId)
    (A_main : LLBC.RegionVar → List GVal × List GAbsProj)
    (P_pipe M_imp : LLBC.RegionVar → List GAbsProj)
    (pipeVals : LLBC.RegionVar → List GVal := fun _ => [])
    (impLinks : LLBC.RegionVar → List GInternalLink := fun _ => []) : List GRegionAbs :=
  let mainPairs := absIds.zip gfd.regions
  let imps := gfd.implicitRegions.map Prod.snd
  let pipePairs := pipeIds.zip imps
  let impMainPairs := mainImpIds.zip imps
  let explicitAbs := mainPairs.map fun (aid, ρ) =>
    let outEdges := (imps.filter (fun r_in =>
        (gfd.outerRegionsOfImplicit r_in).contains ρ)).filterMap fun r_in =>
      (pipePairs.find? (fun p => p.2 == r_in)).map Prod.fst
    { absId := aid
      regions := [ρ]
      vals := (A_main ρ).1
      projs := (A_main ρ).2
      waitsOn := []
      edgeOutIds := outEdges
      isImplicit := false
      isPipe := false : GRegionAbs }
  let implicitAbs := imps.flatMap fun r_tp =>
    let outers := (gfd.outerRegionsOfImplicit r_tp).filterMap (fun ρ =>
      (mainPairs.find? (fun p => p.2 == ρ)).map Prod.fst)
    let id_main := ((impMainPairs.find? (fun p => p.2 == r_tp)).map Prod.fst).getD 0
    if outers.isEmpty then
      [ { absId := id_main, regions := [r_tp],
          vals := (impLinks r_tp).flatMap GInternalLink.mainVals,
          projs := M_imp r_tp ++ (impLinks r_tp).flatMap (GInternalLink.mainProjs r_tp),
          waitsOn := [], edgeOutIds := [], isImplicit := true, isPipe := false } ]
    else
      let id_pipe := ((pipePairs.find? (fun p => p.2 == r_tp)).map Prod.fst).getD 0
      [ { absId := id_pipe, regions := [r_tp],
          vals := pipeVals r_tp ++ (impLinks r_tp).flatMap GInternalLink.pipeVals,
          projs := P_pipe r_tp ++ (impLinks r_tp).flatMap (GInternalLink.pipeProjs r_tp),
          waitsOn := outers, edgeOutIds := [id_main], isImplicit := true, isPipe := true },
        { absId := id_main, regions := [r_tp],
          vals := (impLinks r_tp).flatMap GInternalLink.mainVals,
          projs := M_imp r_tp ++ (impLinks r_tp).flatMap (GInternalLink.mainProjs r_tp),
          waitsOn := [id_pipe], edgeOutIds := [], isImplicit := true, isPipe := false } ]
  explicitAbs ++ implicitAbs

/-- Construct the singleton generic `'static` region abstraction `[A_static]` when `vals` is
    non-empty, or `[]` when `vals = []` (mirroring `LLBCSharp.mkStaticOutAbs`). -/
def mkStaticOutGAbs (id : LLBCSharp.AbsId) (vals : List GVal) : List GRegionAbs :=
  if vals.isEmpty then []
  else [{ absId := id, regions := [LLBCSharp.staticRegion], vals := vals, projs := [],
          isImplicit := false, isPipe := false, noPureShr := false }]

@[simp] theorem mkStaticOutGAbs_nil (id : LLBCSharp.AbsId) : mkStaticOutGAbs id [] = [] := rfl

theorem mkStaticOutGAbs_cons (id : LLBCSharp.AbsId) (v : GVal) (vs : List GVal) :
    mkStaticOutGAbs id (v :: vs) =
      [{ absId := id, regions := [LLBCSharp.staticRegion], vals := v :: vs, projs := [],
         isImplicit := false, isPipe := false, noPureShr := false }] := rfl

theorem mem_mkStaticOutGAbs {id : LLBCSharp.AbsId} {vals : List GVal} {A : GRegionAbs}
    (h : A ∈ mkStaticOutGAbs id vals) :
    vals ≠ [] ∧ A = { absId := id, regions := [LLBCSharp.staticRegion], vals := vals, projs := [],
                      isImplicit := false, isPipe := false, noPureShr := false } := by
  cases vals with
  | nil => simp [mkStaticOutGAbs] at h
  | cons v vs =>
    simp only [mkStaticOutGAbs_cons, List.mem_singleton] at h
    exact ⟨List.cons_ne_nil v vs, h⟩

/-- Generic initial state `Ω₀` for borrow-checking `gfd`. -/
inductive InitSymGen (gfd : GFunDecl) (absIds : List LLBCSharp.AbsId)
    (A_ext : LLBC.RegionVar → List GVal × List GAbsProj)
    (P_ext M_ext : LLBC.RegionVar → List GAbsProj)
    (paramVals : List GVal) (Ω₀ : GState) : Type where
  | mk {pipeIds mainImpIds : List LLBCSharp.AbsId}
      {A_out : LLBC.RegionVar → List GVal × List GAbsProj}
      {P_out M_out : LLBC.RegionVar → List GAbsProj} {A_in : List GRegionAbs}
      {staticId : LLBCSharp.AbsId}
      (hlenAbs : absIds.length = gfd.regions.length)
      (hlenPipe : pipeIds.length = gfd.implicitRegions.length)
      (hlenImp : mainImpIds.length = gfd.implicitRegions.length)
      (hnodupAll : (absIds ++ pipeIds ++ mainImpIds).Nodup)
      (hnodupVars : (gfd.retVar :: (gfd.params.map Prod.fst ++ gfd.locals.map Prod.fst)).Nodup)
      (hnodupRegs : (gfd.regions ++ gfd.implicitRegions.map Prod.snd).Nodup)
      (hext : InitExternGenList gfd.tyParams (GState.mk [] [] 0 0 0) (gfd.params.map Prod.snd) A_ext P_ext M_ext)
      (hparams : ProjOutputGenList gfd.tyParams (GState.mk [] [] 0 0 0) (gfd.params.map Prod.snd) paramVals A_out P_out M_out)
      (hdisjExtParams : ∀ ℓ, GAbsMap.containsLoan A_ext P_ext M_ext ℓ →
        (paramVals.any (fun v => v.containsLoan ℓ)) = false ∧ ¬ GAbsMap.containsLoan A_out P_out M_out ℓ)
      (hdisjExtParamsSym : ∀ σ, GAbsMap.containsSym A_ext P_ext M_ext σ →
        (paramVals.any (fun v => v.containsSym σ)) = false ∧ ¬ GAbsMap.containsSym A_out P_out M_out σ)
      (hA_in : A_in = buildGenAbsList gfd absIds pipeIds mainImpIds
        (fun r => ((A_ext r).1 ++ (A_out r).1, (A_ext r).2 ++ (A_out r).2))
        (fun r => P_ext r ++ P_out r) (fun r => M_ext r ++ M_out r) ++
        mkStaticOutGAbs staticId (A_out LLBCSharp.staticRegion).1)
      (hΩ : Ω₀ =
        ((((GState.mk [] [] 0 0 0).bindVars ((gfd.params.map Prod.fst).zip paramVals)).bindBotVars
          gfd.locals).setIdent (.var gfd.retVar) (.bot gfd.retTy)).pushAbsList A_in)
      (hstaticDisj : staticId ∉ absIds ++ pipeIds ++ mainImpIds := by
        first | decide | exact foldl_max_succ_not_mem _)
      (hnoStaticReg : gfd.regions.contains LLBCSharp.staticRegion = false := by decide)
      (hnoImpStatic : gfd.tyParams.all (fun tp => tp.implicitRegion != some LLBCSharp.staticRegion) = true := by decide)
      (hnoImpRegsStatic : (gfd.tyParams.filterMap fun tp => if tp.noBorrows then none else tp.implicitRegion).contains
        LLBCSharp.staticRegion = false := by decide)
      (hparamShape : (gfd.params.map Prod.snd).all (GTy.staticShapeOkOf gfd.tyParams) = true := by decide) :
      InitSymGen gfd absIds A_ext P_ext M_ext paramVals Ω₀

mutual
/-- Substitute generic type variables `tyInst : TyVar → GTy` inside `GTyList`. -/
def substGTyListGen (tyInst : TyVar → GTy) : GTyList → GTyList
  | .nil => .nil | .cons τ τs => .cons (substGTyGen tyInst τ) (substGTyListGen tyInst τs)
/-- Substitute generic type variables `tyInst : TyVar → GTy` inside `GAdtSpec`. -/
def substGAdtSpecGen (tyInst : TyVar → GTy) : GAdtSpec → GAdtSpec
  | .mk nm args szm1 m fr se sy cp rs bms => .mk nm (substGTyListGen tyInst args) szm1 m fr se sy cp rs bms
/-- Substitute generic type variables `tyInst : TyVar → GTy` inside `GTy`. -/
def substGTyGen (tyInst : TyVar → GTy) : GTy → GTy
  | .bool => .bool | .int => .int | .unit => .unit
  | .pair τ₀ τ₁ => .pair (substGTyGen tyInst τ₀) (substGTyGen tyInst τ₁)
  | .sum τ₀ τ₁ => .sum (substGTyGen tyInst τ₀) (substGTyGen tyInst τ₁)
  | .ref ρ τ => .ref ρ (substGTyGen tyInst τ) | .refMut ρ τ => .refMut ρ (substGTyGen tyInst τ)
  | .rawPtr τ => .rawPtr (substGTyGen tyInst τ) | .unsafeCell τ => .unsafeCell (substGTyGen tyInst τ)
  | .adt s => .adt (substGAdtSpecGen tyInst s) | .tvar α => tyInst α
end

mutual
/-- Rename regions in `GTyList` via `regMap` (keeping `staticRegion` fixed). -/
def mapRegionsGTyList (regMap : LLBC.RegionVar → LLBC.RegionVar) : GTyList → GTyList
  | .nil => .nil | .cons τ τs => .cons (mapRegionsGTy regMap τ) (mapRegionsGTyList regMap τs)
/-- Rename regions in `GAdtSpec` via `regMap` (keeping `staticRegion` fixed). -/
def mapRegionsGAdtSpec (regMap : LLBC.RegionVar → LLBC.RegionVar) : GAdtSpec → GAdtSpec
  | .mk nm args szm1 m fr se sy cp rs bms =>
    .mk nm (mapRegionsGTyList regMap args) szm1 m fr se sy cp
      (rs.map (fun ρ => if ρ == LLBCSharp.staticRegion then LLBCSharp.staticRegion else regMap ρ)) bms
/-- Rename regions in `GTy` via `regMap` (keeping `staticRegion` fixed). -/
def mapRegionsGTy (regMap : LLBC.RegionVar → LLBC.RegionVar) : GTy → GTy
  | .bool => .bool | .int => .int | .unit => .unit
  | .pair τ₀ τ₁ => .pair (mapRegionsGTy regMap τ₀) (mapRegionsGTy regMap τ₁)
  | .sum τ₀ τ₁ => .sum (mapRegionsGTy regMap τ₀) (mapRegionsGTy regMap τ₁)
  | .ref ρ τ =>
    .ref (if ρ == LLBCSharp.staticRegion then LLBCSharp.staticRegion else regMap ρ) (mapRegionsGTy regMap τ)
  | .refMut ρ τ =>
    .refMut (if ρ == LLBCSharp.staticRegion then LLBCSharp.staticRegion else regMap ρ) (mapRegionsGTy regMap τ)
  | .rawPtr τ => .rawPtr (mapRegionsGTy regMap τ) | .unsafeCell τ => .unsafeCell (mapRegionsGTy regMap τ)
  | .adt s => .adt (mapRegionsGAdtSpec regMap s) | .tvar α => .tvar α
end

/-- Positional region-membership bitmask of `(τ, R)` under `tps`. -/
def projPosMaskGen (tps : List TyParamDecl) (τ : GTy) (R : List LLBC.RegionVar) : List Bool :=
  (τ.allRegionsGen tps).map (fun ρ => R.contains ρ)

/-- Generic positional mask-cover equivalence between borrow and loan projectors. -/
def maskCoverEqGen (tps : List TyParamDecl) (bs ls : List (GTy × List LLBC.RegionVar)) : Bool :=
  match bs with
  | [] => ls.isEmpty
  | (τ₀, _) :: _ =>
    if ls.isEmpty then false
    else if !(bs.all (fun (τ, _) => τ₀.eqUpToRegions τ) && ls.all (fun (τ, _) => τ₀.eqUpToRegions τ)) then false
    else match LLBCSharp.maskCounts (τ₀.allRegionsGen tps).length (bs.map fun (τ, R) => projPosMaskGen tps τ R),
               LLBCSharp.maskCounts (τ₀.allRegionsGen tps).length (ls.map fun (τ, R) => projPosMaskGen tps τ R) with
      | some c_b, some c_l => (c_b == c_l) && c_b.all (fun k => k ≤ 1)
      | _, _ => false

/-- Generic check that call-site `projBorrows` partition `Ω.abs` `projLoans` per symbolic ID. -/
def projPartitionOkGen (tps : List TyParamDecl) (Ω : GState) (inProjs : List GAbsProj) : Bool :=
  let borSyms := LLBCSharp.dedupSymsAux [] (inProjs.filterMap fun | .projBorrows σ _ _ => some σ | _ => none)
  borSyms.all fun σ =>
    let bs := inProjs.filterMap fun | .projBorrows σ' τ' R' => if σ' == σ then some (τ', R') else none | _ => none
    let ls := Ω.abs.flatMap fun A => A.projs.filterMap fun
      | .projLoans σ' τ R => if σ' == σ then some (τ, R) else none | _ => none
    maskCoverEqGen tps bs ls

/-- Generic check that opaque shared borrow regions do not leak into `retTy`. -/
def opaqueSharedRetArgOkGen (tps : List TyParamDecl) (v : GVal) (τ retTy : GTy) : Bool :=
  match v, τ with
  | .pair v₀ v₁, .pair τ₀ τ₁ => opaqueSharedRetArgOkGen tps v₀ τ₀ retTy && opaqueSharedRetArgOkGen tps v₁ τ₁ retTy
  | .left v₀ _, .sum τ₀ _ => opaqueSharedRetArgOkGen tps v₀ τ₀ retTy
  | .right _ v₁, .sum _ τ₁ => opaqueSharedRetArgOkGen tps v₁ τ₁ retTy
  | .borrowShr _ _, .ref ρ_b τ_in =>
    if τ_in.hasBorrowsOf tps then (τ_in.allRegionsGen tps).all (fun r => r == ρ_b || !retTy.containsRegion tps r)
    else true
  | _, _ => true

/-- List version of `opaqueSharedRetArgOkGen`. -/
def opaqueSharedRetOkGen (tps : List TyParamDecl) : List GVal → List GTy → GTy → Bool
  | [], [], _ => true
  | v :: vs, τ :: τs, retTy => opaqueSharedRetArgOkGen tps v τ retTy && opaqueSharedRetOkGen tps vs τs retTy
  | _, _, _ => false

/-- Erase region parameters of `GTy` to canonical data-shape form. -/
def GTy.eraseDataGen : GTy → GTy
  | .bool => .bool | .int => .int | .unit => .unit
  | .rawPtr _ => .rawPtr .unit | .unsafeCell _ => .unsafeCell .unit | .ref _ _ | .refMut _ _ => .unit
  | .pair τ₀ τ₁ => .pair τ₀.eraseDataGen τ₁.eraseDataGen
  | .sum τ₀ τ₁ => .sum τ₀.eraseDataGen τ₁.eraseDataGen
  | .adt s => .adt (.mk s.name .nil (.const 0) s.model (.const false) (.const false) (.const false) (.const false) [] [])
  | .tvar α => .tvar α

/-- Convert a `ModelTy` from `GAdtSpec.regionBackModels` to canonical `GTy`. -/
def modelTyToBackGTy (name : LLBC.AdtName) : LLBC.ModelTy → GTy
  | .int => .int | .bool => .bool | .unit => .unit
  | .prod a b => .pair (modelTyToBackGTy name a) (modelTyToBackGTy name b)
  | .sum a b => .sum (modelTyToBackGTy name a) (modelTyToBackGTy name b)
  | .nat => .adt (.mk name .nil (.const 0) .nat (.const false) (.const false) (.const false) (.const false) [] [])
  | .list a => .adt (.mk name .nil (.const 0) (.list a) (.const false) (.const false) (.const false) (.const false) [] [])

def combinePairGTy : Option GTy → Option GTy → Option GTy
  | none, none => none | some d, none | none, some d => some d | some d₀, some d₁ => some (.pair d₀ d₁)

mutual
def giveBackGTyListGen? (tps : List TyParamDecl) (R : List LLBC.RegionVar) : GTyList → Option GTy
  | .nil => none
  | .cons τ τs => combinePairGTy (giveBackGTyGen? tps R τ) (giveBackGTyListGen? tps R τs)
def combineAdtBackGTysGen (tps : List TyParamDecl) (R : List LLBC.RegionVar) : GAdtSpec → Option GTy
  | .mk nm args _ _ _ _ _ _ rs bms =>
    let regBack := (rs.zip bms).foldl (fun acc (ρ, bm) => match bm with
      | some m => if R.contains ρ then combinePairGTy acc (some (modelTyToBackGTy nm m)) else acc | none => acc) none
    combinePairGTy regBack (giveBackGTyListGen? tps R args)
def giveBackGTyGen? (tps : List TyParamDecl) (R : List LLBC.RegionVar) : GTy → Option GTy
  | .bool | .int | .unit | .rawPtr _ | .unsafeCell _ | .ref _ _ => none
  | .refMut ρ τ => if R.contains ρ then some τ.eraseDataGen else giveBackGTyGen? tps R τ
  | .pair τ₀ τ₁ => combinePairGTy (giveBackGTyGen? tps R τ₀) (giveBackGTyGen? tps R τ₁)
  | .sum τ₀ τ₁ => match giveBackGTyGen? tps R τ₀, giveBackGTyGen? tps R τ₁ with
    | none, none => none | o₀, o₁ => some (.sum (o₀.getD .unit) (o₁.getD .unit))
  | .adt s => combineAdtBackGTysGen tps R s
  | .tvar α => if (GTy.tvar α).hasMutBorrowsInGen tps R then some (.tvar α) else none
end

/-- Whether `τ` contains a self-nested `&^ρ mut τ_in` under `tps`. -/
def GTy.hasSelfNestedMutGen (tps : List TyParamDecl) : GTy → Bool
  | .pair τ₀ τ₁ | .sum τ₀ τ₁ => τ₀.hasSelfNestedMutGen tps || τ₁.hasSelfNestedMutGen tps
  | .ref _ τ | .unsafeCell τ => τ.hasSelfNestedMutGen tps
  | .refMut ρ τ_in => (τ_in.hasBorrowsOf tps && τ_in.containsRegion tps ρ) || τ_in.hasSelfNestedMutGen tps
  | _ => false

/-- Whether `τ` contains any nested `&^ρ' mut τ_in` under `tps`. -/
def GTy.hasNestedMutGen (tps : List TyParamDecl) : GTy → Bool
  | .pair τ₀ τ₁ | .sum τ₀ τ₁ => τ₀.hasNestedMutGen tps || τ₁.hasNestedMutGen tps
  | .ref _ τ | .unsafeCell τ => τ.hasNestedMutGen tps
  | .refMut _ τ_in => (τ_in.hasBorrowsOf tps && τ_in.flatMutGen tps) || τ_in.hasNestedMutGen tps
  | _ => false

/-- Generic check forbidding nested mutable borrows inside `.sum`/`.ref`/`.unsafeCell`. -/
def GTy.noNestedMutInSumGen (tps : List TyParamDecl) : GTy → Bool
  | .pair τ₀ τ₁ => τ₀.noNestedMutInSumGen tps && τ₁.noNestedMutInSumGen tps
  | .sum τ₀ τ₁ => !τ₀.hasNestedMutGen tps && !τ₁.hasNestedMutGen tps &&
      !τ₀.hasMutBorrowsInGen tps (τ₀.allRegionsGen tps) && !τ₁.hasMutBorrowsInGen tps (τ₁.allRegionsGen tps)
  | .ref _ τ_in | .unsafeCell τ_in => !τ_in.hasNestedMutGen tps
  | .refMut _ τ_in => !τ_in.hasNestedMutGen tps && τ_in.noNestedMutInSumGen tps
  | _ => true

def GTy.mayEmitDirectMutProjGen (tps : List TyParamDecl) (ρ : LLBC.RegionVar) : GTy → Bool
  | .pair τ₀ τ₁ => τ₀.mayEmitDirectMutProjGen tps ρ || τ₁.mayEmitDirectMutProjGen tps ρ
  | .sum τ₀ τ₁ => (giveBackGTyGen? tps [ρ] (.sum τ₀ τ₁)).isSome
  | .adt s => (GTy.adt s).hasBorrowsOf tps && (giveBackGTyGen? tps [ρ] (.adt s)).isSome
  | .tvar α => (GTy.tvar α).hasBorrowsOf tps && (GTy.tvar α).containsRegion tps ρ
  | _ => false

def GTy.nestedPairCleanGen (tps : List TyParamDecl) (ρ : LLBC.RegionVar) : GTy → Bool
  | .pair τ₀ τ₁ => τ₀.nestedPairCleanGen tps ρ && τ₁.nestedPairCleanGen tps ρ
  | .sum τ₀ τ₁ => (giveBackGTyGen? tps [ρ] (.sum τ₀ τ₁)).isNone
  | _ => true

def GTy.nestedParamInnerCleanGen (tps : List TyParamDecl) (ρ : LLBC.RegionVar) : GTy → Bool
  | .pair τ₀ τ₁ => τ₀.nestedParamInnerCleanGen tps ρ && τ₁.nestedParamInnerCleanGen tps ρ
  | .refMut ρ' τ_in =>
    if ρ' != ρ && τ_in.hasBorrowsOf tps && τ_in.flatMutGen tps && τ_in.containsRegion tps ρ then τ_in.nestedPairCleanGen tps ρ else true
  | _ => true

def GTy.nestedMutInnerDataTysGen (tps : List TyParamDecl) (ρ : LLBC.RegionVar) : GTy → List GTy
  | .pair τ₀ τ₁ => τ₀.nestedMutInnerDataTysGen tps ρ ++ τ₁.nestedMutInnerDataTysGen tps ρ
  | .refMut ρ' τ_in =>
    if ρ' != ρ && τ_in.hasBorrowsOf tps && τ_in.flatMutGen tps && τ_in.containsRegion tps ρ then (giveBackGTyGen? tps [ρ] τ_in).toList else []
  | _ => []

def GTy.nestedMutInnerDataTysForOuterGen (tps : List TyParamDecl) (ρ_out ρ_in : LLBC.RegionVar) : GTy → List GTy
  | .pair τ₀ τ₁ => τ₀.nestedMutInnerDataTysForOuterGen tps ρ_out ρ_in ++ τ₁.nestedMutInnerDataTysForOuterGen tps ρ_out ρ_in
  | .refMut ρ' τ_in =>
    if ρ' == ρ_out && ρ' != ρ_in && τ_in.hasBorrowsOf tps && τ_in.flatMutGen tps && τ_in.containsRegion tps ρ_in then
      (giveBackGTyGen? tps [ρ_in] τ_in).toList else []
  | _ => []

def GTy.nestedChildEraseOkGen (tps : List TyParamDecl) (r : LLBC.RegionVar) : GTy → Bool
  | .pair τ₀ τ₁ => τ₀.nestedChildEraseOkGen tps r && τ₁.nestedChildEraseOkGen tps r
  | .refMut _ τ_in =>
    if τ_in.hasBorrowsOf tps && τ_in.flatMutGen tps && τ_in.containsRegion tps r then giveBackGTyGen? tps [r] τ_in == some τ_in.eraseDataGen else true
  | _ => true

def GTy.noNestedMutUnderRegionGen (tps : List TyParamDecl) (r : LLBC.RegionVar) : GTy → Bool
  | .pair τ₀ τ₁ => τ₀.noNestedMutUnderRegionGen tps r && τ₁.noNestedMutUnderRegionGen tps r
  | .refMut ρ' τ_in => if ρ' == r then !(τ_in.hasBorrowsOf tps && τ_in.nestedMutShapeOkGen tps) else true
  | _ => true

def GTy.nestedRetChildPairsGen (tps : List TyParamDecl) (r : LLBC.RegionVar) : GTy → List (LLBC.RegionVar × GTy)
  | .pair τ₀ τ₁ => τ₀.nestedRetChildPairsGen tps r ++ τ₁.nestedRetChildPairsGen tps r
  | .refMut ρ' τ_in =>
    if τ_in.hasBorrowsOf tps && τ_in.flatMutGen tps && τ_in.containsRegion tps r then
      match giveBackGTyGen? tps [r] τ_in with
      | some dty => if dty == τ_in.eraseDataGen then [(ρ', dty)] else [] | none => []
    else []
  | _ => []

/-- Generic 2-level nested signature well-shapedness check matching `wellShapedNested2Sig`. -/
def wellShapedNested2SigGen (tps : List TyParamDecl) (regions : List LLBC.RegionVar)
    (paramTys : List GTy) (retTy : GTy) : Bool :=
  let imps := tps.filterMap fun tp => if tp.noBorrows then none else tp.implicitRegion
  let allRegs := regions ++ imps
  let outerOf := fun r => ((paramTys.flatMap (GTy.collectOuterOf r tps)) ++ retTy.collectOuterOf r tps).eraseDups
  let nestedInner := allRegs.filter (fun r => !(outerOf r).isEmpty)
  if nestedInner.isEmpty then true
  else
    allRegs.Nodup && paramTys.all (fun τ => !τ.hasSelfNestedMutGen tps) && !retTy.hasSelfNestedMutGen tps &&
    paramTys.all (GTy.noNestedMutInSumGen tps) && retTy.noNestedMutInSumGen tps &&
    nestedInner.all (fun ρ =>
      (outerOf ρ).all (fun ρ' => allRegs.contains ρ' && !nestedInner.contains ρ') &&
      (((outerOf ρ).filter (fun ρ' => allRegs.contains ρ')).flatMap (fun ρ_out =>
        (nestedInner.filter (fun ρ_in => (outerOf ρ_in).contains ρ_out)).flatMap
          (fun ρ_in => retTy.nestedMutInnerDataTysForOuterGen tps ρ_out ρ_in)) == retTy.nestedMutInnerDataTysGen tps ρ) &&
      paramTys.all (GTy.nestedParamInnerCleanGen tps ρ) &&
      ((paramTys.flatMap (GTy.nestedMutInnerDataTysGen tps ρ)).isEmpty || paramTys.all (fun τ => !τ.mayEmitDirectMutProjGen tps ρ)) &&
      ((retTy.nestedMutInnerDataTysGen tps ρ).isEmpty || !retTy.mayEmitDirectMutProjGen tps ρ) &&
      decide ((outerOf ρ).length ≤ 1) &&
      (((outerOf ρ).filter (fun ρ' => allRegs.contains ρ' && !(retTy.nestedMutInnerDataTysForOuterGen tps ρ' ρ).isEmpty)).length ≤ 1) &&
      paramTys.all (GTy.noNestedMutUnderRegionGen tps ρ) &&
      retTy.nestedChildEraseOkGen tps ρ && retTy.noNestedMutUnderRegionGen tps ρ &&
      (retTy.nestedRetChildPairsGen tps ρ == ((outerOf ρ).filter (fun ρ' => allRegs.contains ρ')).flatMap
        (fun ρ' => (retTy.nestedMutInnerDataTysForOuterGen tps ρ' ρ).map fun dty => (ρ', dty))))

def subHasConcreteMutGen (tps : List TyParamDecl) (r : LLBC.RegionVar) : GVal → GTy → Bool
  | .pair v₀ v₁, .pair τ₀ τ₁ => subHasConcreteMutGen tps r v₀ τ₀ || subHasConcreteMutGen tps r v₁ τ₁
  | .symB _ _, _ => false | _, τ => (giveBackGTyGen? tps [r] τ).isSome

def subHasSymMutGen (tps : List TyParamDecl) (r : LLBC.RegionVar) : GVal → GTy → Bool
  | .pair v₀ v₁, .pair τ₀ τ₁ => subHasSymMutGen tps r v₀ τ₀ || subHasSymMutGen tps r v₁ τ₁
  | .symB _ _, τ => (giveBackGTyGen? tps [r] τ).isSome | _, _ => false

def valHasConcreteNestedMutGen (tps : List TyParamDecl) (r : LLBC.RegionVar) : GVal → GTy → Bool
  | .pair v₀ v₁, .pair τ₀ τ₁ => valHasConcreteNestedMutGen tps r v₀ τ₀ || valHasConcreteNestedMutGen tps r v₁ τ₁
  | .borrowMut _ v_in, .refMut ρ' τ_in =>
    if ρ' != r && τ_in.hasBorrowsOf tps && τ_in.flatMutGen tps && τ_in.containsRegion tps r then subHasConcreteMutGen tps r v_in τ_in else false
  | _, _ => false

def valHasSymNestedMutGen (tps : List TyParamDecl) (r : LLBC.RegionVar) : GVal → GTy → Bool
  | .pair v₀ v₁, .pair τ₀ τ₁ => valHasSymNestedMutGen tps r v₀ τ₀ || valHasSymNestedMutGen tps r v₁ τ₁
  | .borrowMut _ v_in, .refMut ρ' τ_in =>
    if ρ' != r && τ_in.hasBorrowsOf tps && τ_in.flatMutGen tps && τ_in.containsRegion tps r then subHasSymMutGen tps r v_in τ_in else false
  | _, _ => false

def nestedArgMutOrderAuxGen (tps : List TyParamDecl) (r : LLBC.RegionVar) : GVal → GTy → Bool
  | .pair v₀ v₁, .pair τ₀ τ₁ => nestedArgMutOrderAuxGen tps r v₀ τ₀ && nestedArgMutOrderAuxGen tps r v₁ τ₁ &&
    !(valHasSymNestedMutGen tps r v₀ τ₀ && valHasConcreteNestedMutGen tps r v₁ τ₁)
  | .borrowMut _ v_in, .refMut ρ' τ_in =>
    if ρ' != r && τ_in.hasBorrowsOf tps && τ_in.flatMutGen tps && τ_in.containsRegion tps r then
      !(subHasConcreteMutGen tps r v_in τ_in && subHasSymMutGen tps r v_in τ_in) else true
  | _, _ => true

def nestedArgMutOrderListGen (tps : List TyParamDecl) (r : LLBC.RegionVar) : List GVal → List GTy → Bool
  | [], [] => true
  | v :: vs, τ :: τs => nestedArgMutOrderAuxGen tps r v τ &&
    !(valHasSymNestedMutGen tps r v τ && (vs.zip τs).any fun p => valHasConcreteNestedMutGen tps r p.1 p.2) &&
    nestedArgMutOrderListGen tps r vs τs
  | _, _ => false

/-- Generic nested-argument concrete-before-`.symB` ordering check. -/
def nestedArgMutOrderOkGen (tps : List TyParamDecl) (regions : List LLBC.RegionVar)
    (argVals : List GVal) (paramTys : List GTy) : Bool :=
  regions.all (fun r => nestedArgMutOrderListGen tps r argVals paramTys)

/-- Generic call-site argument well-typedness judgment with Stage 1b nested `&^ρ' mut` support. -/
inductive WellTypedArgGen (tps : List TyParamDecl) (Ω : GState) (regions : List LLBC.RegionVar) :
    Bool → GVal → GTy → Type where
  | symbolic {allowAny : Bool} {v : GVal} {τ : GTy}
      (hnoBor : τ.hasBorrowsOf tps = false) (hplain : v.isPlain tps = true)
      (hsz : sizeEqBool v.ty τ = true) (hty : v.ty = τ) : WellTypedArgGen tps Ω regions allowAny v τ
  | pair {allowAny : Bool} {v₀ v₁ : GVal} {τ₀ τ₁ : GTy}
      (h₀ : WellTypedArgGen tps Ω regions allowAny v₀ τ₀) (h₁ : WellTypedArgGen tps Ω regions allowAny v₁ τ₁) :
      WellTypedArgGen tps Ω regions allowAny (.pair v₀ v₁) (.pair τ₀ τ₁)
  | sumLeft {allowAny : Bool} {v : GVal} {τ₁' τ₀ τ₁ : GTy}
      (hinner : WellTypedArgGen tps Ω regions allowAny v τ₀) (heq₁ : τ₁'.eqUpToRegions τ₁ = true) :
      WellTypedArgGen tps Ω regions allowAny (.left v τ₁') (.sum τ₀ τ₁)
  | sumRight {allowAny : Bool} {v : GVal} {τ₀' τ₀ τ₁ : GTy}
      (hinner : WellTypedArgGen tps Ω regions allowAny v τ₁) (heq₀ : τ₀'.eqUpToRegions τ₀ = true) :
      WellTypedArgGen tps Ω regions allowAny (.right τ₀' v) (.sum τ₀ τ₁)
  | shared {allowAny : Bool} {ℓ : LLBC.Loan} {ρ : LLBC.RegionVar} {τ : GTy} {h_loan : GHole} {v_shr : GVal}
      (hmem : ρ ∈ regions) (hnoBor : τ.hasBorrowsOf tps = false)
      (hloan : Ω.lookupHole? h_loan = some (.loanShr ℓ v_shr)) (hplain : v_shr.isPlain tps = true)
      (hsz : sizeEqBool v_shr.ty τ = true) (hty : v_shr.ty = τ) :
      WellTypedArgGen tps Ω regions allowAny (.borrowShr ℓ τ) (.ref ρ τ)
  | mutPlain {allowAny : Bool} {ℓ : LLBC.Loan} {v₀ : GVal} {ρ : LLBC.RegionVar} {τ : GTy}
      (hmem : ρ ∈ regions) (hnoBor : τ.hasBorrowsOf tps = false) (hplain : v₀.isPlain tps = true)
      (hsz : sizeEqBool v₀.ty τ = true) (hty : v₀.ty = τ) :
      WellTypedArgGen tps Ω regions allowAny (.borrowMut ℓ v₀) (.refMut ρ τ)
  | mutNested {allowAny : Bool} {ℓ : LLBC.Loan} {v_in : GVal} {ρ' : LLBC.RegionVar} {τ_in : GTy}
      (hmem : ρ' ∈ regions) (hbor : τ_in.hasBorrowsOf tps = true) (hflat : τ_in.flatMutGen tps = true)
      (hnoSelf : τ_in.containsRegion tps ρ' = false) (hinner : WellTypedArgGen tps Ω regions true v_in τ_in) :
      WellTypedArgGen tps Ω regions allowAny (.borrowMut ℓ v_in) (.refMut ρ' τ_in)
  | symProj {allowAny : Bool} {σ : LLBCSharp.SymId} {τ_sv τ : GTy}
      (hbor : τ.hasBorrowsOf tps = true) (hflat : τ.flatMutGen tps = true)
      (hregs : ∀ r, τ.containsRegion tps r = true → r ∈ regions) (heq : τ_sv.eqUpToRegions τ = true)
      (hhead : allowAny = true ∨ τ.isSymProjHeadGen = true ∨ ∃ α, τ = .tvar α)
      (hnoRefInRef : τ.noRefInRefGen tps = true) (hnoRawPtr : τ.noRawPtrRegionsGen tps = true) :
      WellTypedArgGen tps Ω regions allowAny (.symB σ τ_sv) τ
  | staticShared {ℓ : LLBC.Loan} {τ : GTy} {h_loan : GHole} {A : GRegionAbs} {v_shr : GVal}
      (hnoBor : τ.hasBorrowsOf tps = false)
      (hnr : τ.noRawPtrRegionsGen tps = true := by decide)
      (hroot : h_loan.absId? = some A.absId := by decide)
      (hA : Ω.lookupAbs? A.absId = some A)
      (hregs : A.regions = [LLBCSharp.staticRegion] := by decide)
      (hnotImp : A.isImplicit = false := by decide)
      (hnoImpStatic : tps.all (fun tp => tp.implicitRegion != some LLBCSharp.staticRegion) = true := by decide)
      (hloan : Ω.lookupHole? h_loan = some (.loanShr ℓ v_shr))
      (hplain : v_shr.isPlain tps = true)
      (hsz : sizeEqBool v_shr.ty τ = true)
      (hty : v_shr.ty = τ) :
      WellTypedArgGen tps Ω regions false (.borrowShr ℓ τ) (.ref LLBCSharp.staticRegion τ)
  | staticMut {ℓ : LLBC.Loan} {v₀ : GVal} {τ : GTy} {A : GRegionAbs}
      (hnoBor : τ.hasBorrowsOf tps = false)
      (hnr : τ.noRawPtrRegionsGen tps = true := by decide)
      (hA : A ∈ Ω.abs)
      (hregs : A.regions = [LLBCSharp.staticRegion] := by decide)
      (hnotImp : A.isImplicit = false := by decide)
      (hnoImpStatic : tps.all (fun tp => tp.implicitRegion != some LLBCSharp.staticRegion) = true := by decide)
      (hloan : .loanMut ℓ τ ∈ A.vals)
      (hplain : v₀.isPlain tps = true)
      (hsz : sizeEqBool v₀.ty τ = true)
      (hty : v₀.ty = τ) :
      WellTypedArgGen tps Ω regions false (.borrowMut ℓ v₀) (.refMut LLBCSharp.staticRegion τ)

/-- List-level `WellTypedArgGen` at top level (`allowAny = false`). -/
inductive WellTypedArgsGen (tps : List TyParamDecl) (Ω : GState) (regions : List LLBC.RegionVar) :
    List GVal → List GTy → Type where
  | nil : WellTypedArgsGen tps Ω regions [] []
  | cons {v : GVal} {vs : List GVal} {τ : GTy} {τs : List GTy}
      (hhead : WellTypedArgGen tps Ω regions false v τ) (htail : WellTypedArgsGen tps Ω regions vs τs) :
      WellTypedArgsGen tps Ω regions (v :: vs) (τ :: τs)

/-- Generic call-site input projection for `GInstSig`. -/
inductive ProjInputGen (tps : List TyParamDecl) (ρ : LLBC.RegionVar) :
    GVal → GTy → List GVal → List GAbsProj → List GAbsProj → Type where
  | ignore {v : GVal} {τ : GTy} (hnoReg : τ.containsRegion tps ρ = false) : ProjInputGen tps ρ v τ [] [] []
  | pair {v₀ v₁ : GVal} {τ₀ τ₁ : GTy} {vs₀ vs₁ : List GVal} {m₀ m₁ p₀ p₁ : List GAbsProj}
      (h₀ : ProjInputGen tps ρ v₀ τ₀ vs₀ m₀ p₀) (h₁ : ProjInputGen tps ρ v₁ τ₁ vs₁ m₁ p₁) :
      ProjInputGen tps ρ (.pair v₀ v₁) (.pair τ₀ τ₁) (vs₀ ++ vs₁) (m₀ ++ m₁) (p₀ ++ p₁)
  | sumLeft {v : GVal} {τ₁' τ₀ τ₁ : GTy} {vs : List GVal} {m p : List GAbsProj}
      (hinner : ProjInputGen tps ρ v τ₀ vs m p) (heq₁ : τ₁'.eqUpToRegions τ₁ = true)
      (hnoMut : !(.sum τ₀ τ₁ : GTy).hasMutBorrowsInGen tps [ρ] = true) :
      ProjInputGen tps ρ (.left v τ₁') (.sum τ₀ τ₁) vs m p
  | sumRight {v : GVal} {τ₀' τ₀ τ₁ : GTy} {vs : List GVal} {m p : List GAbsProj}
      (hinner : ProjInputGen tps ρ v τ₁ vs m p) (heq₀ : τ₀'.eqUpToRegions τ₀ = true)
      (hnoMut : !(.sum τ₀ τ₁ : GTy).hasMutBorrowsInGen tps [ρ] = true) :
      ProjInputGen tps ρ (.right τ₀' v) (.sum τ₀ τ₁) vs m p
  | shared {ℓ : LLBC.Loan} {τ : GTy} (hnoBor : τ.hasBorrowsOf tps = false) :
      ProjInputGen tps ρ (.borrowShr ℓ τ) (.ref ρ τ) [.borrowShr ℓ τ] [] []
  | mutPlain {ℓ : LLBC.Loan} {v : GVal} {τ : GTy}
      (hnoBor : τ.hasBorrowsOf tps = false) (hv : v.isPlain tps = true) :
      ProjInputGen tps ρ (.borrowMut ℓ v) (.refMut ρ τ) [.borrowMut ℓ (.ignored τ)] [] []
  | mutNested {ℓ : LLBC.Loan} {v_in : GVal} {ρ' : LLBC.RegionVar} {τ_in : GTy}
      {vs_in : List GVal} {m_in p_in : List GAbsProj}
      (hbor : τ_in.hasBorrowsOf tps = true) (hflat : τ_in.flatMutGen tps = true)
      (hnoSelf : τ_in.containsRegion tps ρ' = false) (hinner : ProjInputGen tps ρ v_in τ_in vs_in m_in p_in) :
      ProjInputGen tps ρ (.borrowMut ℓ v_in) (.refMut ρ' τ_in)
        (if ρ == ρ' then [.borrowMut ℓ (.ignored τ_in)] else vs_in) (if ρ == ρ' then [] else m_in)
        (if ρ != ρ' && τ_in.containsRegion tps ρ then [.pendingProjLoans ℓ τ_in [ρ]] ++ p_in else [])
  | symProj {σ : LLBCSharp.SymId} {τ_sv τ : GTy}
      (hreg : τ.containsRegion tps ρ = true) (hflat : τ.flatMutGen tps = true)
      (hnoRefInRef : τ.noRefInRefGen tps = true) (heq : τ_sv.eqUpToRegions τ = true) :
      ProjInputGen tps ρ (.symB σ τ_sv) τ [] [.projBorrows σ τ [ρ]] []

/-- List-level `ProjInputGen` across `(argVals, paramTys)`. -/
inductive ProjInputsGen (tps : List TyParamDecl) (ρ : LLBC.RegionVar) :
    List GVal → List GTy → List GVal → List GAbsProj → List GAbsProj → Type where
  | nil : ProjInputsGen tps ρ [] [] [] [] []
  | cons {v : GVal} {vs : List GVal} {τ : GTy} {τs : List GTy} {vh vt : List GVal} {mh mt ph pt : List GAbsProj}
      (hh : ProjInputGen tps ρ v τ vh mh ph) (ht : ProjInputsGen tps ρ vs τs vt mt pt) :
      ProjInputsGen tps ρ (v :: vs) (τ :: τs) (vh ++ vt) (mh ++ mt) (ph ++ pt)

/-- Build call-site region abstractions for `GInstSig` in caller context `tps`, iterating
    `(regions ++ imps)` in `flatMap` order and matching `buildNestedAbsList` 1-to-1. -/
def buildCallAbsList (tps : List TyParamDecl) (regions : List LLBC.RegionVar)
    (absIds pipeIds mainImpIds : List LLBCSharp.AbsId) (paramTys : List GTy) (retTy : GTy)
    (A_in_vals : LLBC.RegionVar → List GVal) (A_in_projs P_in : LLBC.RegionVar → List GAbsProj)
    (A_out : LLBC.RegionVar → List GVal × List GAbsProj) (P_out M_out : LLBC.RegionVar → List GAbsProj)
    (noPureShr : Bool) : List GRegionAbs :=
  let imps := tps.filterMap fun tp => if tp.noBorrows then none else tp.implicitRegion
  let allRegs := regions ++ imps
  let outerOf := fun r => ((paramTys.flatMap (GTy.collectOuterOf r tps)) ++ retTy.collectOuterOf r tps).eraseDups
  let nestedRegs := allRegs.filter (fun r => !(outerOf r).isEmpty)
  let mainPairs := absIds.zip regions ++ mainImpIds.zip imps
  let pipePairs := pipeIds.zip nestedRegs
  allRegs.flatMap fun r =>
    let id_main := ((mainPairs.find? (fun p => p.2 == r)).map Prod.fst).getD 0
    let isImp := !(regions.contains r)
    let outers := (outerOf r).filterMap (fun ρ => (mainPairs.find? (fun p => p.2 == ρ)).map Prod.fst)
    let outEdges := (nestedRegs.filter (fun r_in => (outerOf r_in).contains r)).filterMap fun r_in =>
      (pipePairs.find? (fun p => p.2 == r_in)).map Prod.fst
    if (outerOf r).isEmpty then
      [ { absId := id_main, regions := [r], vals := A_in_vals r ++ (A_out r).1,
          projs := A_in_projs r ++ (A_out r).2 ++ M_out r, waitsOn := [], edgeOutIds := outEdges,
          isImplicit := isImp, isPipe := false, noPureShr := noPureShr } ]
    else
      let id_pipe := ((pipePairs.find? (fun p => p.2 == r)).map Prod.fst).getD 0
      [ { absId := id_pipe, regions := [r], vals := [], projs := P_in r ++ P_out r, waitsOn := outers,
          edgeOutIds := [id_main], isImplicit := isImp, isPipe := true, noPureShr := noPureShr },
        { absId := id_main, regions := [r], vals := A_in_vals r ++ (A_out r).1,
          projs := A_in_projs r ++ (A_out r).2 ++ M_out r, waitsOn := [id_pipe],
          edgeOutIds := [], isImplicit := isImp, isPipe := false, noPureShr := noPureShr } ]

/-- Implicit regions of borrow-bearing type parameters in `tps`. -/
abbrev implicitRegsGen (tps : List TyParamDecl) : List LLBC.RegionVar :=
  tps.filterMap fun tp => if tp.noBorrows then none else tp.implicitRegion

/-- Generic call-site argument typing & projection (`GInstSig`), explicitly constructing `newAbs`. -/
inductive GInstSig (tps : List TyParamDecl) (sig : GFunSig)
    (tyInst : TyVar → GTy) (regMap : LLBC.RegionVar → LLBC.RegionVar)
    (Ω : GState) (argVals : List GVal) (retVal : GVal) (newAbs : List GRegionAbs) (Ω' : GState) : Type where
  | mk {paramTys : List GTy} {retTy : GTy} {absIds pipeIds mainImpIds : List LLBCSharp.AbsId}
      {A_in_vals : LLBC.RegionVar → List GVal} {A_in_projs P_in : LLBC.RegionVar → List GAbsProj}
      {A_out : LLBC.RegionVar → List GVal × List GAbsProj} {P_out M_out : LLBC.RegionVar → List GAbsProj}
      {staticId : LLBCSharp.AbsId}
      (hparamTys : paramTys = sig.params.map (fun (_, τ) => mapRegionsGTy regMap (substGTyGen tyInst τ)))
      (hretTy : retTy = mapRegionsGTy regMap (substGTyGen tyInst sig.retTy))
      (hnodupRegs : (sig.regions.map regMap).Nodup) (hlenAbs : absIds.length = (sig.regions.map regMap).length)
      (hlenPipe : pipeIds.length = ((sig.regions.map regMap ++ implicitRegsGen tps).filter
        (fun r => !(((paramTys.flatMap (GTy.collectOuterOf r tps)) ++ retTy.collectOuterOf r tps).eraseDups).isEmpty)).length)
      (hlenImp : mainImpIds.length = (implicitRegsGen tps).length)
      (hnodupAbs : (absIds ++ pipeIds ++ mainImpIds).Nodup) (hfreshAbs : ∀ id ∈ absIds ++ pipeIds ++ mainImpIds, Ω.FreshAbsId id)
      (htyped : WellTypedArgsGen tps Ω (sig.regions.map regMap ++ implicitRegsGen tps) argVals paramTys)
      (hin : ∀ ρ ∈ sig.regions.map regMap ++ implicitRegsGen tps,
        Nonempty (ProjInputsGen tps ρ argVals paramTys (A_in_vals ρ) (A_in_projs ρ) (P_in ρ)))
      (hout : ProjOutputGen tps Ω retTy retVal A_out P_out M_out)
      (hshrValid : ∀ v ∈ argVals, ∀ ℓ, v.containsBorrowShrRes ℓ = true → ∃ h v_shr, Ω.lookupHole? h = some (.loanShr ℓ v_shr))
      (hdisjOut : ∀ v ∈ argVals, ∀ ℓ, (retVal.containsLoan ℓ = true ∨ GAbsMap.containsLoan A_out P_out M_out ℓ) → v.containsLoan ℓ = false)
      (hretValTy : sizeEqBool retVal.ty retTy = true)
      (hprojPart : projPartitionOkGen tps Ω ((sig.regions.map regMap ++ implicitRegsGen tps).flatMap (fun ρ => A_in_projs ρ)) = true)
      (hopaqueRet : opaqueSharedRetOkGen tps argVals paramTys retTy = true)
      (hself : (paramTys.all (fun τ => !τ.hasSelfNestedMutGen tps) && !retTy.hasSelfNestedMutGen tps) = true)
      (hws2 : wellShapedNested2SigGen tps (sig.regions.map regMap) paramTys retTy = true)
      (hord : nestedArgMutOrderOkGen tps (sig.regions.map regMap ++ implicitRegsGen tps) argVals paramTys = true)
      (hnewAbs : newAbs = buildCallAbsList tps (sig.regions.map regMap) absIds pipeIds mainImpIds
        paramTys retTy A_in_vals A_in_projs P_in A_out P_out M_out (!(sig.pureShrOk && !sig.emitBack)) ++
        mkStaticOutGAbs staticId (A_out LLBCSharp.staticRegion).1)
      (hΩ' : Ω' = Ω.pushAbsList newAbs)
      (hstaticId : staticId ∉ absIds ++ pipeIds ++ mainImpIds ∧ Ω.FreshAbsId staticId := by
        first | decide | exact Ω.freshStaticId_spec _)
      (hnoStaticReg : sig.regions.contains LLBCSharp.staticRegion = false ∧
        (sig.regions.map regMap).contains LLBCSharp.staticRegion = false := by decide)
      (hnoImpStatic : tps.all (fun tp => tp.implicitRegion != some LLBCSharp.staticRegion) = true := by decide)
      (hparamShape : paramTys.all (GTy.staticShapeOkOf tps) = true := by decide)
      (hretShape : retTy.staticShapeOkOf tps = true := by decide) :
      GInstSig tps sig tyInst regMap Ω argVals retVal newAbs Ω'

/-- Generic panic-edge call-site argument typing & projection (`GInstSigPanic`), preserving `sig`'s
    `outerOf` topology over `(paramTys, retTy)` while omitting return-value projection `ProjOutputGen`
    and `'static` output abstractions. -/
inductive GInstSigPanic (tps : List TyParamDecl) (sig : GFunSig)
    (tyInst : TyVar → GTy) (regMap : LLBC.RegionVar → LLBC.RegionVar)
    (Ω : GState) (argVals : List GVal) (newAbs : List GRegionAbs) (Ω' : GState) : Type where
  | mk {paramTys : List GTy} {retTy : GTy} {absIds pipeIds mainImpIds : List LLBCSharp.AbsId}
      {A_in_vals : LLBC.RegionVar → List GVal} {A_in_projs P_in : LLBC.RegionVar → List GAbsProj}
      (hparamTys : paramTys = sig.params.map (fun (_, τ) => mapRegionsGTy regMap (substGTyGen tyInst τ)))
      (hretTy : retTy = mapRegionsGTy regMap (substGTyGen tyInst sig.retTy))
      (hnodupRegs : (sig.regions.map regMap).Nodup)
      (hlenAbs : absIds.length = (sig.regions.map regMap).length)
      (hlenPipe : pipeIds.length = ((sig.regions.map regMap ++ implicitRegsGen tps).filter
        (fun r => !(((paramTys.flatMap (GTy.collectOuterOf r tps)) ++ retTy.collectOuterOf r tps).eraseDups).isEmpty)).length)
      (hlenImp : mainImpIds.length = (implicitRegsGen tps).length)
      (hnodupAbs : (absIds ++ pipeIds ++ mainImpIds).Nodup)
      (hfreshAbs : ∀ id ∈ absIds ++ pipeIds ++ mainImpIds, Ω.FreshAbsId id)
      (htyped : WellTypedArgsGen tps Ω (sig.regions.map regMap ++ implicitRegsGen tps) argVals paramTys)
      (hin : ∀ ρ ∈ sig.regions.map regMap ++ implicitRegsGen tps,
        Nonempty (ProjInputsGen tps ρ argVals paramTys (A_in_vals ρ) (A_in_projs ρ) (P_in ρ)))
      (hshrValid : ∀ v ∈ argVals, ∀ ℓ, v.containsBorrowShrRes ℓ = true →
        ∃ h v_shr, Ω.lookupHole? h = some (.loanShr ℓ v_shr))
      (hprojPart : projPartitionOkGen tps Ω ((sig.regions.map regMap ++ implicitRegsGen tps).flatMap (fun ρ => A_in_projs ρ)) = true)
      (hself : (paramTys.all (fun τ => !τ.hasSelfNestedMutGen tps) && !retTy.hasSelfNestedMutGen tps) = true)
      (hws2 : wellShapedNested2SigGen tps (sig.regions.map regMap) paramTys retTy = true)
      (hord : nestedArgMutOrderOkGen tps (sig.regions.map regMap ++ implicitRegsGen tps) argVals paramTys = true)
      (hnewAbs : newAbs = buildCallAbsList tps (sig.regions.map regMap) absIds pipeIds mainImpIds
        paramTys retTy A_in_vals A_in_projs P_in (fun _ => ([], [])) (fun _ => []) (fun _ => [])
        (!(sig.pureShrOk && !sig.emitBack)))
      (hΩ' : Ω' = Ω.pushAbsList newAbs)
      (hnoStaticReg : sig.regions.contains LLBCSharp.staticRegion = false ∧
        (sig.regions.map regMap).contains LLBCSharp.staticRegion = false := by decide)
      (hnoImpStatic : tps.all (fun tp => tp.implicitRegion != some LLBCSharp.staticRegion) = true := by decide)
      (hparamShape : paramTys.all (GTy.staticShapeOkOf tps) = true := by decide)
      (hretShape : retTy.staticShapeOkOf tps = true := by decide) :
      GInstSigPanic tps sig tyInst regMap Ω argVals newAbs Ω'

/-- Extract the panic-edge `newAbs_panic` list directly from a `GInstSig` witness
    (preserving `absIds`, `pipeIds`, `mainImpIds`, `A_in_vals`, `A_in_projs`, `P_in`
    while zeroing `A_out`, `P_out`, `M_out`, and `mkStaticOutGAbs`). -/
def GInstSig.panicAbs {tps : List TyParamDecl} {sig : GFunSig}
    {tyInst : TyVar → GTy} {regMap : LLBC.RegionVar → LLBC.RegionVar}
    {Ω : GState} {argVals : List GVal} {retVal : GVal} {newAbs : List GRegionAbs} {Ω' : GState} :
    GInstSig tps sig tyInst regMap Ω argVals retVal newAbs Ω' → List GRegionAbs
  | .mk (paramTys := paramTys) (retTy := retTy) (absIds := absIds) (pipeIds := pipeIds)
      (mainImpIds := mainImpIds) (A_in_vals := A_in_vals) (A_in_projs := A_in_projs)
      (P_in := P_in) .. =>
    buildCallAbsList tps (sig.regions.map regMap) absIds pipeIds mainImpIds
      paramTys retTy A_in_vals A_in_projs P_in (fun _ => ([], [])) (fun _ => []) (fun _ => [])
      (!(sig.pureShrOk && !sig.emitBack))

/-- Project any `GInstSig` witness onto its canonical `GInstSigPanic` companion over `Ω`. -/
def GInstSig.toPanic {tps : List TyParamDecl} {sig : GFunSig}
    {tyInst : TyVar → GTy} {regMap : LLBC.RegionVar → LLBC.RegionVar}
    {Ω : GState} {argVals : List GVal} {retVal : GVal} {newAbs : List GRegionAbs} {Ω' : GState}
    (h : GInstSig tps sig tyInst regMap Ω argVals retVal newAbs Ω') :
    GInstSigPanic tps sig tyInst regMap Ω argVals h.panicAbs (Ω.pushAbsList h.panicAbs) :=
  match h with
  | .mk hparamTys hretTy hnodupRegs hlenAbs hlenPipe hlenImp hnodupAbs hfreshAbs htyped hin
      _ hshrValid _ _ hprojPart _ hself hws2 hord _ _ _ hnoStaticReg hnoImpStatic hparamShape hretShape =>
    .mk hparamTys hretTy hnodupRegs hlenAbs hlenPipe hlenImp hnodupAbs hfreshAbs htyped hin
      hshrValid hprojPart hself hws2 hord rfl rfl hnoStaticReg hnoImpStatic hparamShape hretShape

/-- Generic branch-exit join judgment relating two branch-exit states to a unified joined state. -/
inductive JoinStateGen (tps : List TyParamDecl) :
    LLBCSharp.Outcome × GState → LLBCSharp.Outcome × GState → LLBCSharp.Outcome × GState → Type where
  | mk {r : LLBCSharp.Outcome} {Ω₀ Ω₁ Ω_j : GState}
      (h₀ : StateRelGen tps Ω₀ Ω_j) (h₁ : StateRelGen tps Ω₁ Ω_j) :
      JoinStateGen tps (r, Ω₀) (r, Ω₁) (r, Ω_j)

private def GFlagExpr.evalMinMax (minFs maxFs : List LLBC.AdtFlags) : GFlagExpr → Bool × Bool
  | .const b => (b, b)
  | .argCopy i => ((minFs.getD i defaultAdtFlags).isCopy, (maxFs.getD i defaultAdtFlags).isCopy)
  | .argFreeze i => ((minFs.getD i defaultAdtFlags).isFreeze, (maxFs.getD i defaultAdtFlags).isFreeze)
  | .argSend i => ((minFs.getD i defaultAdtFlags).isSend, (maxFs.getD i defaultAdtFlags).isSend)
  | .argSync i => ((minFs.getD i defaultAdtFlags).isSync, (maxFs.getD i defaultAdtFlags).isSync)
  | .and a b => let r0 := a.evalMinMax minFs maxFs; let r1 := b.evalMinMax minFs maxFs; (r0.1 && r1.1, r0.2 && r1.2)
  | .or a b => let r0 := a.evalMinMax minFs maxFs; let r1 := b.evalMinMax minFs maxFs; (r0.1 || r1.1, r0.2 || r1.2)
  | .not a => let r := a.evalMinMax minFs maxFs; (!r.2, !r.1)

mutual
def GTyList.flagsMinMaxGen (tps : List TyParamDecl) : GTyList → List (LLBC.AdtFlags × LLBC.AdtFlags)
  | .nil => [] | .cons τ τs => τ.flagsMinMaxGen tps :: τs.flagsMinMaxGen tps
def GAdtSpec.flagsMinMaxGen (tps : List TyParamDecl) : GAdtSpec → LLBC.AdtFlags × LLBC.AdtFlags
  | .mk _ args _ _ fr se sy cp _ _ =>
    let fs := args.flagsMinMaxGen tps; let minFs := fs.map Prod.fst; let maxFs := fs.map Prod.snd
    let rFr := fr.evalMinMax minFs maxFs; let rSe := se.evalMinMax minFs maxFs
    let rSy := sy.evalMinMax minFs maxFs; let rCp := cp.evalMinMax minFs maxFs
    (⟨rFr.1, rSe.1, rSy.1, rCp.1⟩, ⟨rFr.2, rSe.2, rSy.2, rCp.2⟩)
def GTy.flagsMinMaxGen (tps : List TyParamDecl) : GTy → LLBC.AdtFlags × LLBC.AdtFlags
  | .bool | .int | .unit => (⟨true, true, true, true⟩, ⟨true, true, true, true⟩)
  | .rawPtr _ => (⟨true, false, false, true⟩, ⟨true, false, false, true⟩)
  | .pair τ₀ τ₁ | .sum τ₀ τ₁ => let a := τ₀.flagsMinMaxGen tps; let b := τ₁.flagsMinMaxGen tps
    (⟨a.1.isFreeze && b.1.isFreeze, a.1.isSend && b.1.isSend, a.1.isSync && b.1.isSync, a.1.isCopy && b.1.isCopy⟩,
     ⟨a.2.isFreeze && b.2.isFreeze, a.2.isSend && b.2.isSend, a.2.isSync && b.2.isSync, a.2.isCopy && b.2.isCopy⟩)
  | .ref _ τ => let a := τ.flagsMinMaxGen tps; (⟨true, a.1.isSync, a.1.isSync, true⟩, ⟨true, a.2.isSync, a.2.isSync, true⟩)
  | .refMut _ τ => let a := τ.flagsMinMaxGen tps; (⟨true, a.1.isSend, a.1.isSync, false⟩, ⟨true, a.2.isSend, a.2.isSync, false⟩)
  | .unsafeCell τ => let a := τ.flagsMinMaxGen tps; (⟨false, a.1.isSend, false, false⟩, ⟨false, a.2.isSend, false, false⟩)
  | .adt s => s.flagsMinMaxGen tps
  | .tvar α => match tps.find? (·.id == α) with
    | some tp => (⟨tp.isFreeze, tp.isSend, tp.isSync, tp.isCopy⟩, ⟨true, true, true, true⟩)
    | none => (defaultAdtFlags, ⟨true, true, true, true⟩)
end

/-- Conservative `isFreeze` check on `GTy` under `tps`. -/
def GTy.isFreezeGen (tps : List TyParamDecl) (τ : GTy) : Bool := (τ.flagsMinMaxGen tps).1.isFreeze
/-- Conservative `isSend` check on `GTy` under `tps`. -/
def GTy.isSendGen (tps : List TyParamDecl) (τ : GTy) : Bool := (τ.flagsMinMaxGen tps).1.isSend
/-- Conservative `isSync` check on `GTy` under `tps`. -/
def GTy.isSyncGen (tps : List TyParamDecl) (τ : GTy) : Bool := (τ.flagsMinMaxGen tps).1.isSync

/-- Generic type-instantiation bound & region-disjointness check for `callSymbolic`. -/
def ValidTyInstGen (tps : List TyParamDecl) (sigRegs : List LLBC.RegionVar)
    (sigTps : List TyParamDecl) (tyInst : TyVar → GTy) (regMap : LLBC.RegionVar → LLBC.RegionVar) : Prop :=
  ∀ tp ∈ sigTps,
    let raw := tyInst tp.id
    let τ := mapRegionsGTy regMap raw
    let nonStaticRegs := (τ.allRegionsGen tps).filter (· != LLBCSharp.staticRegion)
    τ.noRefInRefGen tps = true ∧ τ.flatMutGen tps = true ∧ τ.isFlatSymForgetGen tps = true ∧
    τ.noRawPtrRegionsGen tps = true ∧ nonStaticRegs.length ≤ 1 ∧
    (tp.isCopy = true → τ.isCopyOf tps = true) ∧ (tp.isFreeze = true → τ.isFreezeGen tps = true) ∧
    (tp.isSend = true → τ.isSendGen tps = true) ∧ (tp.isSync = true → τ.isSyncGen tps = true) ∧
    (tp.noBorrows = true → τ.hasBorrowsOf tps = false) ∧
    (tp.outlivesRegions ≠ [] → τ.hasBorrowsOf tps = false) ∧
    (∀ ρ ∈ nonStaticRegs, ρ ∉ sigRegs) ∧
    (∀ tp' ∈ sigTps, tp'.id ≠ tp.id →
      ∀ ρ ∈ nonStaticRegs,
        ρ ∉ ((mapRegionsGTy regMap (tyInst tp'.id)).allRegionsGen tps).filter (· != LLBCSharp.staticRegion)) ∧
    τ.staticShapeOkGen tps = true ∧
    (∀ r ∈ raw.allExplicitRegions, r ≠ LLBCSharp.staticRegion → regMap r ≠ LLBCSharp.staticRegion) ∧
    (tp.isStatic = false → raw.mayContainStatic tps = false) ∧
    (tp.isStatic = true →
      (∀ r ∈ raw.allExplicitRegions, r = LLBCSharp.staticRegion) ∧
      raw.tvarIn (tps.filter fun d => d.isStatic || d.noBorrows) = true)

/-- Decidable checker for `ValidTyInstGen`. -/
def validTyInstGenBool (tps : List TyParamDecl) (sigRegs : List LLBC.RegionVar)
    (sigTps : List TyParamDecl) (tyInst : TyVar → GTy) (regMap : LLBC.RegionVar → LLBC.RegionVar) : Bool :=
  sigTps.all fun tp =>
    let raw := tyInst tp.id
    let τ := mapRegionsGTy regMap raw
    let nonStaticRegs := (τ.allRegionsGen tps).filter (· != LLBCSharp.staticRegion)
    τ.noRefInRefGen tps &&
    τ.flatMutGen tps &&
    τ.isFlatSymForgetGen tps &&
    τ.noRawPtrRegionsGen tps &&
    decide (nonStaticRegs.length ≤ 1) &&
    (!tp.isCopy || τ.isCopyOf tps) &&
    (!tp.isFreeze || τ.isFreezeGen tps) &&
    (!tp.isSend || τ.isSendGen tps) &&
    (!tp.isSync || τ.isSyncGen tps) &&
    (!tp.noBorrows || !τ.hasBorrowsOf tps) &&
    (tp.outlivesRegions.isEmpty || !τ.hasBorrowsOf tps) &&
    nonStaticRegs.all (fun ρ => !sigRegs.contains ρ) &&
    (sigTps.all fun tp' =>
      (tp'.id == tp.id) ||
      let ns' := ((mapRegionsGTy regMap (tyInst tp'.id)).allRegionsGen tps).filter (· != LLBCSharp.staticRegion)
      nonStaticRegs.all (fun ρ => !ns'.contains ρ)) &&
    τ.staticShapeOkGen tps &&
    raw.allExplicitRegions.all (fun r => r == LLBCSharp.staticRegion || regMap r != LLBCSharp.staticRegion) &&
    (tp.isStatic || !raw.mayContainStatic tps) &&
    (!tp.isStatic ||
      (raw.allExplicitRegions.all (· == LLBCSharp.staticRegion) &&
       raw.tvarIn (tps.filter fun d => d.isStatic || d.noBorrows)))

theorem validTyInstGen_of_bool {tps : List TyParamDecl} {sigRegs : List LLBC.RegionVar}
    {sigTps : List TyParamDecl} {tyInst : TyVar → GTy} {regMap : LLBC.RegionVar → LLBC.RegionVar}
    (h : validTyInstGenBool tps sigRegs sigTps tyInst regMap = true) :
    ValidTyInstGen tps sigRegs sigTps tyInst regMap := by
  intro tp htp
  simp only [validTyInstGenBool, List.all_eq_true, Bool.and_eq_true, Bool.not_eq_true',
    Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq, bne_iff_ne, List.isEmpty_iff] at h
  rcases h tp htp with
    ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩, h10⟩, h11⟩, h12⟩, h13⟩, h14⟩, h15⟩, h16⟩, h17⟩
  refine ⟨h1, h2, h3, h4, h5, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, h14, ?_, ?_, ?_⟩
  · intro hc; simp [hc] at h6; exact h6
  · intro hf; simp [hf] at h7; exact h7
  · intro hs; simp [hs] at h8; exact h8
  · intro hsy; simp [hsy] at h9; exact hsy ▸ h9
  · intro hnb; simp [hnb] at h10; exact h10
  · intro houtl; exact h11.resolve_left houtl
  · intro ρ hρ hm
    have hfalse := h12 ρ hρ
    rw [List.contains_iff_mem.mpr hm] at hfalse; cases hfalse
  · intro tp' htp' hne ρ hρ hm
    have hdisj := (h13 tp' htp').resolve_left hne ρ hρ
    rw [List.contains_iff_mem.mpr hm] at hdisj; cases hdisj
  · intro r hr hne; exact (h15 r hr).resolve_left hne
  · intro hns; simp [hns] at h16; exact h16
  · intro hst; simp [hst] at h17; exact h17

mutual
/-- Generic symbolic multi-path statement evaluation `gprog; gexterns ⊢ Ω ⊢ s ⇝ S`. -/
inductive SymEvalStmtGen (tps : List TyParamDecl) (gprog : GProg) (gexterns : List GFunSig) :
    GState → GStmt → List (LLBCSharp.Outcome × GState) → Type where
  | reorg {Ω₀ Ω₁ : GState} {s : GStmt} {S : List (LLBCSharp.Outcome × GState)}
      (hreorg : ReorgGen tps Ω₀ Ω₁) (heval : SymEvalStmtGen tps gprog gexterns Ω₁ s S) :
      SymEvalStmtGen tps gprog gexterns Ω₀ s S
  | skip (Ω : GState) : SymEvalStmtGen tps gprog gexterns Ω .skip [(.unit, Ω)]
  | seq {Ω : GState} {s₀ s₁ : GStmt} {S₀ S : List (LLBCSharp.Outcome × GState)}
      (heval₀ : SymEvalStmtGen tps gprog gexterns Ω s₀ S₀) (hcont : SymEvalContGen tps gprog gexterns S₀ s₁ S) :
      SymEvalStmtGen tps gprog gexterns Ω (.seq s₀ s₁) S
  | ifTrue {Ω Ω' : GState} {op : GOperand} {s₀ s₁ : GStmt} {S : List (LLBCSharp.Outcome × GState)}
      (hcond : EvalOpGen tps Ω op (.lit (.bool true)) Ω') (heval : SymEvalStmtGen tps gprog gexterns Ω' s₀ S) :
      SymEvalStmtGen tps gprog gexterns Ω (.ite op s₀ s₁) S
  | ifFalse {Ω Ω' : GState} {op : GOperand} {s₀ s₁ : GStmt} {S : List (LLBCSharp.Outcome × GState)}
      (hcond : EvalOpGen tps Ω op (.lit (.bool false)) Ω') (heval : SymEvalStmtGen tps gprog gexterns Ω' s₁ S) :
      SymEvalStmtGen tps gprog gexterns Ω (.ite op s₀ s₁) S
  | ifSymbolic {Ω Ω' : GState} {op : GOperand} {v : GVal} {σ : LLBCSharp.SymId}
      {s₀ s₁ : GStmt} {S₀ S₁ : List (LLBCSharp.Outcome × GState)}
      (hcond : EvalOpGen tps Ω op v Ω') (hsym : v.stripLoans = .sym σ .bool)
      (heval₀ : SymEvalStmtGen tps gprog gexterns (Ω'.substSym σ (.lit (.bool true))) s₀ S₀)
      (heval₁ : SymEvalStmtGen tps gprog gexterns (Ω'.substSym σ (.lit (.bool false))) s₁ S₁) :
      SymEvalStmtGen tps gprog gexterns Ω (.ite op s₀ s₁) (S₀ ++ S₁)
  | matchSumLeft {Ω : GState} {p : GPlace} {s₀ s₁ : GStmt} {v w : GVal} {τ₁ : GTy}
      {S : List (LLBCSharp.Outcome × GState)}
      (hread : ReadPlaceGen Ω .imm p v) (hleft : v.stripLoans = .left w τ₁)
      (heval : SymEvalStmtGen tps gprog gexterns Ω s₀ S) : SymEvalStmtGen tps gprog gexterns Ω (.matchSum p s₀ s₁) S
  | matchSumRight {Ω : GState} {p : GPlace} {s₀ s₁ : GStmt} {v w : GVal} {τ₀ : GTy}
      {S : List (LLBCSharp.Outcome × GState)}
      (hread : ReadPlaceGen Ω .imm p v) (hright : v.stripLoans = .right τ₀ w)
      (heval : SymEvalStmtGen tps gprog gexterns Ω s₁ S) : SymEvalStmtGen tps gprog gexterns Ω (.matchSum p s₀ s₁) S
  | output {Ω : GState} {p : GPlace} {v v' : GVal}
      (hread : ReadPlaceGen Ω .imm p v) (hcopy : CopyValGen tps Ω v v') :
      SymEvalStmtGen tps gprog gexterns Ω (.output p) [(.unit, Ω)]
  | assign {Ω Ω' Ω'' : GState} {p : GPlace} {rv : GRval} {v v_p : GVal} {u : LLBCSharp.Unnamed}
      (hrv : EvalRvalGen tps Ω rv v Ω') (hupd : UpdatePlaceGen Ω' p v v_p Ω'')
      (hfresh : Ω''.lookupIdent? (.unnamed u) = none) :
      SymEvalStmtGen tps gprog gexterns Ω (.assign p rv) [(.unit, Ω''.setIdent (.unnamed u) v_p)]
  | ret (Ω : GState) : SymEvalStmtGen tps gprog gexterns Ω .ret [(.ret, Ω)]
  | panic (Ω : GState) : SymEvalStmtGen tps gprog gexterns Ω .panic [(.panic, Ω)]
  | abort (Ω : GState) : SymEvalStmtGen tps gprog gexterns Ω .abort []
  | brk (Ω : GState) (i : Nat) : SymEvalStmtGen tps gprog gexterns Ω (.brk i) [(.brk i, Ω)]
  | cont (Ω : GState) (i : Nat) : SymEvalStmtGen tps gprog gexterns Ω (.cont i) [(.cont i, Ω)]
  | callSymbolic {Ω₀ Ω_n Ω_abs Ω' : GState} {dest : GPlace} {fnName : LLBC.FunName}
      {args : List GOperand} {onUnwind : GStmt} {sig : GFunSig} {tyInst : TyVar → GTy}
      {regMap : LLBC.RegionVar → LLBC.RegionVar}
      {argVals : List GVal} {newAbs : List GRegionAbs} {v_out v_p : GVal} {u : LLBCSharp.Unnamed}
      (hname : sig.name = fnName)
      (hsig : sig ∈ gexterns ∨ ∃ gfd ∈ gprog, sig =
        { name := gfd.name, tyParams := gfd.tyParams, regions := gfd.regions,
          params := gfd.params, retTy := gfd.retTy, outlives := gfd.outlives })
      (houtlives : sig.outlives = []) (hnodupRegs : (sig.regions.map regMap).Nodup)
      (hregDisjImp : ∀ tp ∈ tps, tp.noBorrows = false → ∀ r ∈ tp.implicitRegion, r ∉ sig.regions.map regMap)
      (htyInst : ValidTyInstGen tps (sig.regions.map regMap) sig.tyParams tyInst regMap)
      (hret_regs : ∀ ρ ∈ sig.retTy.allExplicitRegions, ρ = LLBCSharp.staticRegion ∨ ρ ∈ sig.regions)
      (hargs : EvalArgsGen tps Ω₀ args argVals Ω_n)
      (hinst : GInstSig tps sig tyInst regMap Ω_n argVals v_out newAbs Ω_abs)
      (hupd : UpdatePlaceGen Ω_abs dest v_out v_p Ω') (hfresh : Ω'.lookupIdent? (.unnamed u) = none)
      (hnoUnw : sig.noUnwind = Bool.true ∨ gprog.mayUnwindGen gexterns fnName = Bool.false := by decide) :
      SymEvalStmtGen tps gprog gexterns Ω₀ (.call dest fnName args onUnwind)
        [(.unit, Ω'.setIdent (.unnamed u) v_p)]
  | callSymbolicWithPanic {Ω₀ Ω_n Ω_abs Ω_panic_abs Ω' : GState} {dest : GPlace} {fnName : LLBC.FunName}
      {args : List GOperand} {onUnwind : GStmt} {sig : GFunSig} {tyInst : TyVar → GTy}
      {regMap : LLBC.RegionVar → LLBC.RegionVar}
      {argVals : List GVal} {newAbs newAbs_panic : List GRegionAbs} {v_out v_p : GVal}
      {u : LLBCSharp.Unnamed} {S_unw : List (LLBCSharp.Outcome × GState)}
      (hname : sig.name = fnName)
      (hsig : sig ∈ gexterns ∨ ∃ gfd ∈ gprog, sig =
        { name := gfd.name, tyParams := gfd.tyParams, regions := gfd.regions,
          params := gfd.params, retTy := gfd.retTy, outlives := gfd.outlives })
      (houtlives : sig.outlives = []) (hnodupRegs : (sig.regions.map regMap).Nodup)
      (hregDisjImp : ∀ tp ∈ tps, tp.noBorrows = false → ∀ r ∈ tp.implicitRegion, r ∉ sig.regions.map regMap)
      (htyInst : ValidTyInstGen tps (sig.regions.map regMap) sig.tyParams tyInst regMap)
      (hret_regs : ∀ ρ ∈ sig.retTy.allExplicitRegions, ρ = LLBCSharp.staticRegion ∨ ρ ∈ sig.regions)
      (hargs : EvalArgsGen tps Ω₀ args argVals Ω_n)
      (hinst : GInstSig tps sig tyInst regMap Ω_n argVals v_out newAbs Ω_abs)
      (hupd : UpdatePlaceGen Ω_abs dest v_out v_p Ω') (hfresh : Ω'.lookupIdent? (.unnamed u) = none)
      (hinst_panic : GInstSigPanic tps sig tyInst regMap Ω_n argVals newAbs_panic Ω_panic_abs)
      (hunw : SymEvalStmtGen tps gprog gexterns Ω_panic_abs onUnwind S_unw) :
      SymEvalStmtGen tps gprog gexterns Ω₀ (.call dest fnName args onUnwind)
        ((.unit, Ω'.setIdent (.unnamed u) v_p) :: S_unw)
  | postReorg {Ω : GState} {s : GStmt} {S₀ S : List (LLBCSharp.Outcome × GState)}
      (heval : SymEvalStmtGen tps gprog gexterns Ω s S₀)
      (hreorg : ∀ p ∈ S₀, ∃ q ∈ S, p.1 = q.1 ∧ Nonempty (ReorgGen tps p.2 q.2))
      (hback : ∀ q ∈ S, ∃ p ∈ S₀, p.1 = q.1 ∧ Nonempty (ReorgGen tps p.2 q.2)) :
      SymEvalStmtGen tps gprog gexterns Ω s S
  | join {Ω : GState} {s : GStmt} {S₀ S : List (LLBCSharp.Outcome × GState)}
      (heval : SymEvalStmtGen tps gprog gexterns Ω s S₀)
      (hjoin : ∀ p ∈ S₀, ∃ q ∈ S, p.1 = q.1 ∧ Nonempty (StateRelGen tps p.2 q.2))
      (hback : ∀ q ∈ S, ∃ p ∈ S₀, p.1 = q.1 ∧ Nonempty (StateRelGen tps p.2 q.2)) :
      SymEvalStmtGen tps gprog gexterns Ω s S
  | postSplitPendingAndClear {Ω₀ Ω Ω₁ Ω₂ : GState} {s : GStmt} {r : LLBCSharp.Outcome}
      {aid : LLBCSharp.AbsId} {A : GRegionAbs} {pre suf : List GVal} {h_borrow : GHole}
      {ℓ : LLBC.Loan} {τ_in : GTy} {v_gb : GVal} {targets : List GSplitPendingTarget}
      (heval : SymEvalStmtGen tps gprog gexterns Ω₀ s [(r, Ω)])
      (htargets_ne : targets ≠ [])
      (htargets_nd : (targets.map GSplitPendingTarget.pipeId).Nodup)
      (htargets_disj : targets.Pairwise (fun t₁ t₂ => t₁.R_reg.Disjoint t₂.R_reg))
      (hpipe_ne : ∀ t ∈ targets, t.pipeId ≠ aid)
      (hA : Ω.lookupAbs? aid = some A)
      (hA_vals : A.vals = pre ++ [.loanMut ℓ τ_in] ++ suf)
      (huniqA : Ω.UniqueAbsAt aid)
      (hbor : Ω.lookupHole? h_borrow = some (.borrowMut ℓ v_gb))
      (hnotInBor : h_borrow.insideBorrowedValue = false)
      (hnotInAbs : h_borrow.insideAbs = false)
      (hborTy : τ_in.hasBorrowsOf tps = true)
      (hshape : τ_in.nestedMutShapeOkGen tps = true)
      (hnr : τ_in.noRawPtrRegionsGen tps = true)
      (hsize : sizeEqBool v_gb.ty τ_in = true)
      (hty_gb : v_gb.ty.eqUpToRegions τ_in = true)
      (hsplit_ign : (splitPendingByTyGen tps (targets.flatMap GSplitPendingTarget.R_reg) v_gb τ_in).1 = .ignored τ_in)
      (hupd₁ : Ω.updateHole? h_borrow (.bot (.refMut 0 v_gb.ty)) = some Ω₁)
      (hupd₂ : Ω₁.updateHole? (.inAbs aid pre.length .hole) (.ignored τ_in) = some Ω₂)
      (hpipes : ∀ t ∈ targets, ∃ A_pipe,
        Ω₂.lookupAbs? t.pipeId = some A_pipe ∧ Ω₂.UniqueAbsAt t.pipeId ∧
        A_pipe.projs = t.pre_p ++ [.pendingProjBorrows ℓ τ_in t.R_reg] ++ t.suf_p ∧
        A_pipe.waitsOn.contains aid = true)
      (hother_pend : ∀ B ∈ Ω₂.abs,
        ∀ p ∈ (match targets.find? (fun t => t.pipeId == B.absId) with
          | some t => t.pre_p ++ t.suf_p | none => B.projs),
          ¬ (p.isPendingProjBorrowsGen = true ∧
            (p.containsLoan ℓ = true ∨
              ∃ t ∈ targets, ∃ p' ∈ (splitPendingByTyGen tps t.R_reg v_gb τ_in).2.2,
                ∃ ℓ', p'.containsLoan ℓ' = true ∧ p.containsLoan ℓ' = true)))
      (hfree_end : τ_in.hasExplicitBorrowsGen = true ∨
        (v_gb.isSymBGen = true ∧
         ∀ t ∈ targets, ∃ A_pipe, Ω₂.lookupAbs? t.pipeId = some A_pipe ∧
           A_pipe.isImplicit = true ∧
           ∀ r ∈ t.R_reg, r ∈ A_pipe.regions ∧
             ∃ tp ∈ tps, tp.noBorrows = false ∧ tp.implicitRegion = some r ∧ τ_in = .tvar tp.id))
      (hnotStatic : A.regions.contains LLBCSharp.staticRegion = false := by decide) :
      SymEvalStmtGen tps gprog gexterns Ω₀ s
        [(r, (updateGAbsListMulti tps Ω₂ targets v_gb τ_in).updateAbsVals aid (pre ++ suf))]

/-- Sequential continuation helper for `SymEvalStmtGen`. -/
inductive SymEvalContGen (tps : List TyParamDecl) (gprog : GProg) (gexterns : List GFunSig) :
    List (LLBCSharp.Outcome × GState) → GStmt → List (LLBCSharp.Outcome × GState) → Type where
  | nil (s : GStmt) : SymEvalContGen tps gprog gexterns [] s []
  | consUnit {Ω : GState} {S₀ S₁ S : List (LLBCSharp.Outcome × GState)} {s : GStmt}
      (heval : SymEvalStmtGen tps gprog gexterns Ω s S₁) (hrest : SymEvalContGen tps gprog gexterns S₀ s S) :
      SymEvalContGen tps gprog gexterns ((.unit, Ω) :: S₀) s (S₁ ++ S)
  | consOther {r : LLBCSharp.Outcome} {Ω : GState} {S₀ S : List (LLBCSharp.Outcome × GState)} {s : GStmt}
      (hne : r ≠ .unit) (hrest : SymEvalContGen tps gprog gexterns S₀ s S) :
      SymEvalContGen tps gprog gexterns ((r, Ω) :: S₀) s ((r, Ω) :: S)
end

@[match_pattern] abbrev SymEvalStmtGen.callSymbolicNoUnwind := @SymEvalStmtGen.callSymbolic
@[match_pattern] abbrev SymEvalStmtGen.callSymbolicUnwind := @SymEvalStmtGen.callSymbolicWithPanic

/-- Generic final-state check matching return value projection and signature abstractions. -/
inductive FinalSymGen (gfd : GFunDecl) (absIds : List LLBCSharp.AbsId)
    (A_ext : LLBC.RegionVar → List GVal × List GAbsProj) (P_ext M_ext : LLBC.RegionVar → List GAbsProj)
    (Ω₀ Ω' Ω₁ : GState) : Type where
  | mk {pipeIds mainImpIds : List LLBCSharp.AbsId}
      {A_out : LLBC.RegionVar → List GVal × List GAbsProj} {P_out M_out : LLBC.RegionVar → List GAbsProj}
      {impLinks : LLBC.RegionVar → List GInternalLink} {v_out : GVal} {A_sig : List GRegionAbs}
      {staticId : LLBCSharp.AbsId}
      (hlenPipe : pipeIds.length = gfd.implicitRegions.length)
      (hlenImp : mainImpIds.length = gfd.implicitRegions.length) (hnodupAll : (absIds ++ pipeIds ++ mainImpIds).Nodup)
      (hpipe₀ : ∀ p ∈ pipeIds.zip (gfd.implicitRegions.map Prod.snd), gfd.outerRegionsOfImplicit p.2 ≠ [] →
        ∃ A ∈ Ω₀.abs, A.absId = p.1 ∧ A.regions = [p.2] ∧ A.projs.filter GAbsProj.isPendingProjLoans = P_ext p.2)
      (hret₀ : ProjOutputGen gfd.tyParams Ω₀ gfd.retTy v_out A_out P_out M_out)
      (hret' : ProjOutputGen gfd.tyParams Ω' gfd.retTy v_out A_out P_out M_out)
      (hlinksOrder : ∀ p ∈ gfd.implicitRegions, GInternalLink.mutBeforeSymProjGen gfd.tyParams (impLinks p.2) = true)
      (houter_links : ∀ r, ((∀ p ∈ gfd.implicitRegions, p.2 ≠ r) ∨ gfd.outerRegionsOfImplicit r = []) → impLinks r = [])
      (hA_sig : A_sig = buildGenAbsList gfd absIds pipeIds mainImpIds
        (fun r => ((A_out r).1 ++ (A_ext r).1, (A_out r).2 ++ (A_ext r).2))
        (fun r => P_out r ++ P_ext r) (fun r => M_out r ++ M_ext r) (fun _ => []) impLinks ++
        mkStaticOutGAbs staticId (A_out LLBCSharp.staticRegion).1)
      (hΩ₁ : Ω₁ = ((((GState.mk [] [] 0 0 0).bindBotVars gfd.params).bindBotVars
        gfd.locals).setIdent (.var gfd.retVar) v_out).pushAbsList A_sig)
      (hrel : StateRelGen gfd.tyParams Ω' Ω₁)
      (hstaticDisj : staticId ∉ absIds ++ pipeIds ++ mainImpIds := by
        first | decide | exact foldl_max_succ_not_mem _)
      (hnoStaticReg : gfd.regions.contains LLBCSharp.staticRegion = false := by decide)
      (hnoImpStatic : gfd.tyParams.all (fun tp => tp.implicitRegion != some LLBCSharp.staticRegion) = true := by decide)
      (hretShape : gfd.retTy.staticShapeOkOf gfd.tyParams = true := by decide) :
      FinalSymGen gfd absIds A_ext P_ext M_ext Ω₀ Ω' Ω₁

/-- Generic panic-edge final-state check (`FinalSymGenPanic`), binding `gfd.params`, `gfd.locals`,
    and `gfd.retVar` to `.bot`, omitting return-value projection `ProjOutputGen` and `'static`
    output abstractions while preserving `gfd`'s `outerRegionsOfImplicit` topology and `impLinks`. -/
inductive FinalSymGenPanic (gfd : GFunDecl) (absIds : List LLBCSharp.AbsId)
    (A_ext : LLBC.RegionVar → List GVal × List GAbsProj) (P_ext M_ext : LLBC.RegionVar → List GAbsProj)
    (Ω₀ Ω' Ω₁ : GState) : Type where
  | mk {pipeIds mainImpIds : List LLBCSharp.AbsId}
      {impLinks : LLBC.RegionVar → List GInternalLink} {A_sig : List GRegionAbs}
      (hlenPipe : pipeIds.length = gfd.implicitRegions.length)
      (hlenImp : mainImpIds.length = gfd.implicitRegions.length)
      (hnodupAll : (absIds ++ pipeIds ++ mainImpIds).Nodup)
      (hpipe₀ : ∀ p ∈ pipeIds.zip (gfd.implicitRegions.map Prod.snd), gfd.outerRegionsOfImplicit p.2 ≠ [] →
        ∃ A ∈ Ω₀.abs, A.absId = p.1 ∧ A.regions = [p.2] ∧ A.projs.filter GAbsProj.isPendingProjLoans = P_ext p.2)
      (hlinksOrder : ∀ p ∈ gfd.implicitRegions, GInternalLink.mutBeforeSymProjGen gfd.tyParams (impLinks p.2) = true)
      (houter_links : ∀ r, ((∀ p ∈ gfd.implicitRegions, p.2 ≠ r) ∨ gfd.outerRegionsOfImplicit r = []) → impLinks r = [])
      (hA_sig : A_sig = buildGenAbsList gfd absIds pipeIds mainImpIds
        A_ext P_ext M_ext (fun _ => []) impLinks)
      (hΩ₁ : Ω₁ = ((((GState.mk [] [] 0 0 0).bindBotVars gfd.params).bindBotVars
        gfd.locals).setIdent (.var gfd.retVar) (.bot gfd.retTy)).pushAbsList A_sig)
      (hrel : StateRelGen gfd.tyParams Ω' Ω₁)
      (hnoStaticReg : gfd.regions.contains LLBCSharp.staticRegion = false := by decide)
      (hnoImpStatic : gfd.tyParams.all (fun tp => tp.implicitRegion != some LLBCSharp.staticRegion) = true := by decide)
      (hretShape : gfd.retTy.staticShapeOkOf gfd.tyParams = true := by decide) :
      FinalSymGenPanic gfd absIds A_ext P_ext M_ext Ω₀ Ω' Ω₁

/-- Single finite generic borrow-checking derivation over an open `GFunDecl`. -/
inductive GenDeriv (gprog : GProg) (gexterns : List GFunSig) (gfd : GFunDecl) : Type where
  | mk {absIds : List LLBCSharp.AbsId}
      {A_ext : LLBC.RegionVar → List GVal × List GAbsProj}
      {P_ext M_ext : LLBC.RegionVar → List GAbsProj}
      {paramVals : List GVal} {Ω₀ : GState} {S : List (LLBCSharp.Outcome × GState)}
      (hinit : InitSymGen gfd absIds A_ext P_ext M_ext paramVals Ω₀)
      (heval : SymEvalStmtGen gfd.tyParams gprog gexterns Ω₀ gfd.body S)
      (hexit : ∀ p ∈ S,
        (∃ Ω₁_p, p.1 = .panic ∧
          Nonempty (FinalSymGenPanic gfd absIds A_ext P_ext M_ext Ω₀ p.2 Ω₁_p)) ∨
        (∃ Ω₁, p.1 = .ret ∧
          Nonempty (FinalSymGen gfd absIds A_ext P_ext M_ext Ω₀ p.2 Ω₁))) :
      GenDeriv gprog gexterns gfd

/-- Plain-`Prop` generic borrow-checking judgment (`Nonempty (GenDeriv ...)`). -/
def BorrowChecksGen (gprog : GProg) (gexterns : List GFunSig) (gfd : GFunDecl) : Prop :=
  Nonempty (GenDeriv gprog gexterns gfd)

end LeanDev.LLBCSharp.Generic
