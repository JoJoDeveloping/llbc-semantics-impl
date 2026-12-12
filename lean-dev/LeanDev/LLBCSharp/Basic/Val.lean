/-
  Runtime and Symbolic Values (`Val`) and Region Abstractions (`RegionAbs`) for LLBC, LLBC+, and LLBC#
  (Figure 35 of arXiv:2404.02680).
-/
import LeanDev.LLBCSharp.Basic.Syntax
import LeanDev.LLBC.DataVal

namespace LeanDev.LLBCSharp

/-- Runtime and symbolic values (`v` in Figure 35 of arXiv:2404.02680):
    - Concrete LLBC constructs: `lit`, `left`, `right`, `pair`, `bot`, `loanMut`, `borrowMut`,
      `loanShr`, `borrowShr`, `borrowRes`
    - Symbolic values: `sym σ τ` (strictly borrow-free) and `symB σ τ` (borrow-bearing)
    - Ignored placeholder in region abstractions: `ignored` (`_`) -/
inductive Val where
  | lit (l : Lit)
  | rawPtr (bi : Nat) (off : Nat) (τ : Ty := .int)
  | left (v : Val) (τ₁ : Ty := .unit)
  | right (v : Val) (τ₀ : Ty := .unit)
  | pair (v₀ v₁ : Val)
  | bot (τ : Ty := .int)
  | loanMut (ℓ : Loan) (τ : Ty := .int)
  | borrowMut (ℓ : Loan) (v : Val)
  | loanShr (ℓ : Loan) (v : Val)
  | borrowShr (ℓ : Loan) (τ : Ty)
  | borrowRes (ℓ : Loan) (τ : Ty)
  | sym (σ : SymId) (τ : Ty)
  | symB (σ : SymId) (τ : Ty)
  | ignored (τ : Ty := .int)
  deriving DecidableEq, Repr, Inhabited

@[match_pattern] abbrev Val.true : Val := .lit (.bool Bool.true)
@[match_pattern] abbrev Val.false : Val := .lit (.bool Bool.false)
@[match_pattern] abbrev Val.unit : Val := .lit .unit
@[match_pattern] abbrev Val.int (n : Int) : Val := .lit (.int n)

namespace Val

/-- Smart constructor choosing `.symB` when `τ.hasBorrows` is true and `.sym` otherwise. -/
def mkSym (σ : SymId) (τ : Ty) : Val :=
  if τ.hasBorrows then .symB σ τ else .sym σ τ

/-- Size of a runtime or symbolic value in low-level `PL` memory cells (`sizeof` in Figure 31 of arXiv:2404.02680). -/
def sizeof : Val → Nat
  | .lit _ | .rawPtr _ _ _ | .borrowMut _ _ | .borrowShr _ _ | .borrowRes _ _ => 1
  | .bot τ | .loanMut _ τ | .sym _ τ | .symB _ τ | .ignored τ => τ.sizeof
  | .pair v₀ v₁ => v₀.sizeof + v₁.sizeof
  | .left v τ₁ => 1 + max v.sizeof τ₁.sizeof
  | .right v τ₀ => 1 + max τ₀.sizeof v.sizeof
  | .loanShr _ v => v.sizeof

/-- Pure concrete LLBC value: contains no symbolic values `sym`/`symB` and no `ignored` placeholders `_`. -/
def isConcrete : Val → Bool
  | .lit _ | .rawPtr _ _ _ | .bot _ | .loanMut _ _ | .borrowShr _ _ | .borrowRes _ _ => Bool.true
  | .left v _ | .right v _ | .borrowMut _ v | .loanShr _ v => v.isConcrete
  | .pair v₀ v₁ => v₀.isConcrete && v₁.isConcrete
  | .sym _ _ | .symB _ _ | .ignored _ => Bool.false

/-- Environment value: contains no `ignored` placeholder `_` (which only occurs in abstractions). -/
def isEnvVal : Val → Bool
  | .lit _ | .rawPtr _ _ _ | .bot _ | .loanMut _ _ | .borrowShr _ _ | .borrowRes _ _ | .sym _ _ | .symB _ _ => Bool.true
  | .left v _ | .right v _ | .borrowMut _ v | .loanShr _ v => v.isEnvVal
  | .pair v₀ v₁ => v₀.isEnvVal && v₁.isEnvVal
  | .ignored _ => Bool.false

/-- `⊥, loan^{s,m}, borrow^r ∉ v`: condition for `E-Move` and `E-MutBorrow`. -/
def canTakeMutBor : Val → Bool
  | .bot _ | .loanMut _ _ | .loanShr _ _ | .borrowRes _ _ | .ignored _ => Bool.false
  | .lit _ | .rawPtr _ _ _ | .borrowShr _ _ | .sym _ _ | .symB _ _ => Bool.true
  | .left v _ | .right v _ | .borrowMut _ v => v.canTakeMutBor
  | .pair v₀ v₁ => v₀.canTakeMutBor && v₁.canTakeMutBor

/-- Alias for `canTakeMutBor` used in `E-Move`. -/
abbrev canMove : Val → Bool := canTakeMutBor

/-- `⊥, loan^m, borrow^r ∉ v`: condition for `E-SharedBorrow` and `E-ReservedBorrow`. -/
def canTakeImmBor : Val → Bool
  | .bot _ | .loanMut _ _ | .borrowRes _ _ | .ignored _ => Bool.false
  | .lit _ | .rawPtr _ _ _ | .borrowShr _ _ | .sym _ _ | .symB _ _ => Bool.true
  | .left v _ | .right v _ | .borrowMut _ v | .loanShr _ v => v.canTakeImmBor
  | .pair v₀ v₁ => v₀.canTakeImmBor && v₁.canTakeImmBor

/-- `loan^{s,m}, borrow^r ∉ v`: condition for `Reorg-End-MutBorrow` and `Reorg-Activate-Reserved`. -/
def canEndMutBor : Val → Bool
  | .loanMut _ _ | .loanShr _ _ | .borrowRes _ _ | .ignored _ => Bool.false
  | .lit _ | .rawPtr _ _ _ | .bot _ | .borrowShr _ _ | .sym _ _ | .symB _ _ => Bool.true
  | .left v _ | .right v _ | .borrowMut _ v => v.canEndMutBor
  | .pair v₀ v₁ => v₀.canEndMutBor && v₁.canEndMutBor

/-- `⊥, loan^s, borrow^r ∉ v`: condition for `Reorg-Split-Pending-MutBorrow` (permits `loan^m`, `borrow^s`). -/
def canSplitPendingMut : Val → Bool
  | .bot _ | .loanShr _ _ | .borrowRes _ _ | .ignored _ => Bool.false
  | .lit _ | .rawPtr _ _ _ | .loanMut _ _ | .borrowShr _ _ | .sym _ _ | .symB _ _ => Bool.true
  | .left v _ | .right v _ | .borrowMut _ v => v.canSplitPendingMut
  | .pair v₀ v₁ => v₀.canSplitPendingMut && v₁.canSplitPendingMut

/-- Whether `v` has an outer `loan^{s,m}` (a loan not nested under `borrow^m`),
    used in `E-Assign` and `Le-MoveValue`. -/
def hasOuterLoan : Val → Bool
  | .loanMut _ _ | .loanShr _ _ => Bool.true
  | .left v _ | .right v _ => v.hasOuterLoan
  | .pair v₀ v₁ => v₀.hasOuterLoan || v₁.hasOuterLoan
  | .lit _ | .rawPtr _ _ _ | .bot _ | .borrowMut _ _ | .borrowShr _ _ | .borrowRes _ _ | .sym _ _ | .symB _ _ | .ignored _ => Bool.false

/-- Condition for overwriting `v_p` in `E-Assign` (`¬ v_p.hasOuterLoan`). -/
def canOverwriteInAssign (v : Val) : Bool :=
  !v.hasOuterLoan

/-- `no borrows, loans ∈ v` (used in `Reorg-End-Abstraction`, `ToAbs-Empty`, `Le-Abs-ClearValue`). -/
def hasNoLoansOrBorrows : Val → Bool
  | .lit _ | .rawPtr _ _ _ | .bot _ | .sym _ _ | .ignored _ => Bool.true
  | .left v _ | .right v _ => v.hasNoLoansOrBorrows
  | .pair v₀ v₁ => v₀.hasNoLoansOrBorrows && v₁.hasNoLoansOrBorrows
  | .loanMut _ _ | .borrowMut _ _ | .loanShr _ _ | .borrowShr _ _ | .borrowRes _ _ | .symB _ _ => Bool.false

/-- Whether `v` contains no mutable or shared loans (`loan^m`, `loan^s`) anywhere. -/
def hasNoLoans : Val → Bool
  | .lit _ | .rawPtr _ _ _ | .bot _ | .borrowShr _ _ | .borrowRes _ _ | .sym _ _ | .symB _ _ | .ignored _ => Bool.true
  | .left v _ | .right v _ | .borrowMut _ v => v.hasNoLoans
  | .pair v₀ v₁ => v₀.hasNoLoans && v₁.hasNoLoans
  | .loanMut _ _ | .loanShr _ _ => Bool.false

/-- `no borrows ∈ v` (used in `ProjInput-Mut`, Figure 41). -/
def hasNoBorrows : Val → Bool
  | .lit _ | .rawPtr _ _ _ | .bot _ | .loanMut _ _ | .sym _ _ | .ignored _ => Bool.true
  | .left v _ | .right v _ | .loanShr _ v => v.hasNoBorrows
  | .pair v₀ v₁ => v₀.hasNoBorrows && v₁.hasNoBorrows
  | .borrowMut _ _ | .borrowShr _ _ | .borrowRes _ _ | .symB _ _ => Bool.false

/-- `no borrows, ⊥, ignored ∈ v` (used in `ToAbs-MutBorrow`, Figure 38). -/
def hasNoBorrowsOrBot : Val → Bool
  | .lit _ | .rawPtr _ _ _ | .loanMut _ _ | .sym _ _ => Bool.true
  | .left v _ | .right v _ | .loanShr _ v => v.hasNoBorrowsOrBot
  | .pair v₀ v₁ => v₀.hasNoBorrowsOrBot && v₁.hasNoBorrowsOrBot
  | .bot _ | .borrowMut _ _ | .borrowShr _ _ | .borrowRes _ _ | .symB _ _ | .ignored _ => Bool.false

/-- `borrow^{s,m,r}, loan^{s,m}, ⊥ ∉ v` (used in `Le-ToSymbolic`, `Le-Reborrow-SharedLoan`,
    `Le-Reborrow-SharedBorrow`, Figures 8 & 37). -/
def isPlainVal : Val → Bool
  | .lit _ | .rawPtr _ _ _ | .sym _ _ => Bool.true
  | .left v _ | .right v _ => v.isPlainVal
  | .pair v₀ v₁ => v₀.isPlainVal && v₁.isPlainVal
  | .bot _ | .loanMut _ _ | .borrowMut _ _ | .loanShr _ _ | .borrowShr _ _ | .borrowRes _ _ | .symB _ _ | .ignored _ => Bool.false

theorem isEnvVal_of_isPlainVal {v : Val} (h : v.isPlainVal = Bool.true) :
    v.isEnvVal = Bool.true := by
  induction v <;> simp_all [isPlainVal, isEnvVal]

/-- Whether `v` is either an `.ignored τ` placeholder or a plain value (`v.isPlainVal`),
    used in `ReleaseAbsVals.mutBorrow` (`Reorg-End-Abstraction`, Figure 36). -/
def isPlainOrIgnored : Val → Bool
  | .ignored _ => Bool.true
  | v => v.isPlainVal

theorem hasNoLoansOrBorrows_of_isPlainOrIgnored {v : Val}
    (h : v.isPlainOrIgnored = Bool.true) : v.hasNoLoansOrBorrows = Bool.true := by
  have hp : ∀ u : Val, u.isPlainVal = Bool.true → u.hasNoLoansOrBorrows = Bool.true := by
    intro u hu; induction u <;> simp_all [isPlainVal, hasNoLoansOrBorrows]
  cases v with
  | ignored _ => rfl
  | _ => exact hp _ h

/-- Extract the outermost shared loan identifier, if `v` is a `.loanShr`. -/
def outerLoanShr? : Val → Option Loan
  | .loanShr ℓ _ => some ℓ
  | _ => none

/-- Whether `v` contains no directly stacked shared loans `loan^s ℓ₁ (loan^s ℓ₂ w)`.
    Nested loans separated by constructors (e.g. `loan^s ℓ₁ (pair (loan^s ℓ₂ w) …)`) are permitted. -/
def noStackedLoanShr : Val → Bool
  | .lit _ | .rawPtr _ _ _ | .bot _ | .loanMut _ _ | .borrowShr _ _ | .borrowRes _ _ | .sym _ _ | .symB _ _ | .ignored _ => Bool.true
  | .left v _ | .right v _ | .borrowMut _ v => v.noStackedLoanShr
  | .pair v₀ v₁ => v₀.noStackedLoanShr && v₁.noStackedLoanShr
  | .loanShr _ v => v.outerLoanShr?.isNone && v.noStackedLoanShr

theorem outerLoanShr?_isNone_iff {v : Val} :
    v.outerLoanShr?.isNone = Bool.true ↔ ∀ ℓ w, v ≠ .loanShr ℓ w := by
  cases v <;> simp [outerLoanShr?]

theorem outerLoanShr?_isNone_of_isPlainVal {v : Val} (h : v.isPlainVal = Bool.true) :
    v.outerLoanShr?.isNone = Bool.true := by
  cases v <;> simp_all [isPlainVal, outerLoanShr?]

theorem noStackedLoanShr_of_isPlainVal {v : Val} (h : v.isPlainVal = Bool.true) :
    v.noStackedLoanShr = Bool.true := by
  induction v <;> simp_all [isPlainVal, noStackedLoanShr]

/-- Canonical runtime/symbolic type of a value `v`. -/
def ty : Val → Ty
  | .lit (.int _) => .int
  | .lit (.bool _) => .bool
  | .lit .unit => .unit
  | .rawPtr _ _ τ => .rawPtr τ
  | .left v τ₁ => .sum v.ty τ₁
  | .right v τ₀ => .sum τ₀ v.ty
  | .pair v₀ v₁ => .pair v₀.ty v₁.ty
  | .bot τ | .loanMut _ τ | .sym _ τ | .symB _ τ | .ignored τ => τ
  | .borrowMut _ v => .refMut 0 v.ty
  | .loanShr _ v => v.ty
  | .borrowShr _ τ => .ref 0 τ
  | .borrowRes _ τ => .refMut 0 τ

@[simp]
theorem sizeof_ty (v : Val) : v.ty.sizeof = v.sizeof := by
  induction v with
  | lit l => cases l <;> rfl
  | rawPtr _ _ _ => rfl
  | left v τ₁ ih => simp [ty, Ty.sizeof, sizeof, ih]
  | right v τ₀ ih => simp [ty, Ty.sizeof, sizeof, ih]
  | pair v₀ v₁ ih₀ ih₁ => simp [ty, Ty.sizeof, sizeof, ih₀, ih₁]
  | bot _ | loanMut _ _ | sym _ _ | symB _ _ | ignored _ | borrowMut _ _ | borrowShr _ _ | borrowRes _ _ => rfl
  | loanShr _ _ ih => exact ih

/-- Whether every `.loanMut _ τ` and `.borrowMut _ w` leaf in `v` is non-nested
    (`!(τ.hasBorrows && τ.nestedMutShapeOk)` / `!(w.ty.hasBorrows && w.ty.nestedMutShapeOk)`). -/
def noNestedMutSlots : Val → Bool
  | .lit _ | .rawPtr _ _ _ | .bot _ | .borrowShr _ _ | .borrowRes _ _
  | .sym _ _ | .symB _ _ | .ignored _ => Bool.true
  | .left v _ | .right v _ | .loanShr _ v => v.noNestedMutSlots
  | .pair v₀ v₁ => v₀.noNestedMutSlots && v₁.noNestedMutSlots
  | .loanMut _ τ => !(τ.hasBorrows && τ.nestedMutShapeOk)
  | .borrowMut _ v => !(v.ty.hasBorrows && v.ty.nestedMutShapeOk) && v.noNestedMutSlots

theorem not_nestedMutShapeOk_imp_not_flatMut {τ : Ty}
    (h : (τ.hasBorrows && τ.nestedMutShapeOk) = Bool.false) :
    (τ.hasBorrows && τ.flatMut) = Bool.false := by
  cases hb : τ.hasBorrows
  · rfl
  · simp only [hb, Bool.true_and] at h ⊢
    cases hf : τ.flatMut
    · rfl
    · rw [Ty.flatMut_imp_nestedMutShapeOk hf] at h
      cases h

theorem noNestedMutSlots_eq_true_of_not_hasBorrows {τ : Ty}
    (h : τ.hasBorrows = Bool.false) :
    !(τ.hasBorrows && τ.nestedMutShapeOk) = Bool.true := by
  simp [h]

theorem noNestedMutSlots_eq_true_of_hasNoLoansOrBorrows {v : Val}
    (h : v.hasNoLoansOrBorrows = Bool.true) : v.noNestedMutSlots = Bool.true := by
  induction v <;> simp_all [hasNoLoansOrBorrows, noNestedMutSlots]

/-- Whether `v` is a plain value (`borrow^{s,m,r}, loan^{s,m}, ⊥ ∉ v`) of type `τ` (`v : τ` in
    `Le-ToSymbolic`, `Le-Reborrow-SharedLoan`, `Le-Reborrow-SharedBorrow`, Figures 8 & 37). -/
def hasPlainTy : Val → Ty → Bool
  | .lit (.int _), .int => Bool.true
  | .lit (.bool _), .bool => Bool.true
  | .lit .unit, .unit => Bool.true
  | .rawPtr _ _ τ', .rawPtr τ => τ' == τ
  | .left v τ₁', .sum τ₀ τ₁ => (τ₁' == τ₁) && v.hasPlainTy τ₀
  | .right v τ₀', .sum τ₀ τ₁ => (τ₀' == τ₀) && v.hasPlainTy τ₁
  | .pair v₀ v₁, .pair τ₀ τ₁ => v₀.hasPlainTy τ₀ && v₁.hasPlainTy τ₁
  | .sym _ τ', τ => τ' == τ
  | _, _ => Bool.false

theorem hasPlainTy_iff {v : Val} {τ : Ty} :
    v.hasPlainTy τ = Bool.true ↔ v.isPlainVal = Bool.true ∧ v.ty = τ := by
  induction v generalizing τ with
  | lit l =>
    cases l <;> cases τ <;> simp [hasPlainTy, isPlainVal, ty]
  | rawPtr _ _ τ' =>
    cases τ <;> simp [hasPlainTy, isPlainVal, ty]
  | left v τ₁' ih =>
    cases τ <;> simp [hasPlainTy, isPlainVal, ty, ih]
    exact ⟨fun ⟨h₁, h₂, h₃⟩ => ⟨h₂, h₃, h₁⟩, fun ⟨h₁, h₂, h₃⟩ => ⟨h₃, h₁, h₂⟩⟩
  | right v τ₀' ih =>
    cases τ <;> simp [hasPlainTy, isPlainVal, ty, ih]
    exact ⟨fun ⟨h₁, h₂, h₃⟩ => ⟨h₂, h₁, h₃⟩, fun ⟨h₁, h₂, h₃⟩ => ⟨h₂, h₁, h₃⟩⟩
  | pair v₀ v₁ ih₀ ih₁ =>
    cases τ <;> simp [hasPlainTy, isPlainVal, ty, ih₀, ih₁]
    exact ⟨fun ⟨⟨h₁, h₂⟩, h₃, h₄⟩ => ⟨⟨h₁, h₃⟩, h₂, h₄⟩, fun ⟨⟨h₁, h₂⟩, h₃, h₄⟩ => ⟨⟨h₁, h₃⟩, h₂, h₄⟩⟩
  | sym σ' τ' =>
    simp [hasPlainTy, isPlainVal, ty]
  | bot _ | loanMut _ _ | borrowMut _ _ | loanShr _ _ | borrowShr _ _ | borrowRes _ _ | symB _ _ | ignored _ =>
    simp [hasPlainTy, isPlainVal]

theorem isPlainVal_of_hasPlainTy {v : Val} {τ : Ty} (h : v.hasPlainTy τ = Bool.true) :
    v.isPlainVal = Bool.true :=
  (hasPlainTy_iff.mp h).1

/-- `no symbolic values, borrows, loans ∈ v` (used in `Le-AnonValue`, Figure 37). -/
def isAnonClearable : Val → Bool
  | .lit _ | .rawPtr _ _ _ | .bot _ => Bool.true
  | .left v _ | .right v _ => v.isAnonClearable
  | .pair v₀ v₁ => v₀.isAnonClearable && v₁.isAnonClearable
  | .loanMut _ _ | .borrowMut _ _ | .loanShr _ _ | .borrowShr _ _ | .borrowRes _ _ | .sym _ _ | .symB _ _ | .ignored _ => Bool.false

/-- Whether loan identifier `ℓ` appears anywhere in `v`. -/
def containsLoan (ℓ : Loan) : Val → Bool
  | .lit _ | .rawPtr _ _ _ | .bot _ | .sym _ _ | .symB _ _ | .ignored _ => Bool.false
  | .loanMut ℓ' _ | .borrowShr ℓ' _ | .borrowRes ℓ' _ => ℓ == ℓ'
  | .borrowMut ℓ' v | .loanShr ℓ' v => (ℓ == ℓ') || v.containsLoan ℓ
  | .left v _ | .right v _ => v.containsLoan ℓ
  | .pair v₀ v₁ => v₀.containsLoan ℓ || v₁.containsLoan ℓ

/-- Whether `borrow^s ℓ` or `borrow^r ℓ` appears anywhere in `v`. -/
def containsBorrowShrRes (ℓ : Loan) : Val → Bool
  | .borrowShr ℓ' _ | .borrowRes ℓ' _ => ℓ == ℓ'
  | .lit _ | .rawPtr _ _ _ | .bot _ | .loanMut _ _ | .sym _ _ | .symB _ _ | .ignored _ => Bool.false
  | .left v _ | .right v _ | .borrowMut _ v | .loanShr _ v => v.containsBorrowShrRes ℓ
  | .pair v₀ v₁ => v₀.containsBorrowShrRes ℓ || v₁.containsBorrowShrRes ℓ

/-- Whether `borrow^r ℓ` (reserved borrow only) appears anywhere in `v`. -/
def containsBorrowRes (ℓ : Loan) : Val → Bool
  | .borrowRes ℓ' _ => ℓ == ℓ'
  | .lit _ | .rawPtr _ _ _ | .bot _ | .loanMut _ _ | .borrowShr _ _ | .sym _ _ | .symB _ _ | .ignored _ => Bool.false
  | .left v _ | .right v _ | .borrowMut _ v | .loanShr _ v => v.containsBorrowRes ℓ
  | .pair v₀ v₁ => v₀.containsBorrowRes ℓ || v₁.containsBorrowRes ℓ

theorem containsBorrowShrRes_of_containsBorrowRes {v : Val} {ℓ : Loan}
    (h : v.containsBorrowRes ℓ = Bool.true) : v.containsBorrowShrRes ℓ = Bool.true := by
  induction v with
  | borrowRes _ _ => exact h
  | lit _ | rawPtr _ _ _ | bot _ | loanMut _ _ | borrowShr _ _ | sym _ _ | symB _ _ | ignored _ =>
    simp [containsBorrowRes] at h
  | left _ _ ih | right _ _ ih | borrowMut _ _ ih | loanShr _ _ ih => exact ih h
  | pair v₀ v₁ ih₀ ih₁ =>
    simp only [containsBorrowRes, Bool.or_eq_true] at h
    simp only [containsBorrowShrRes, Bool.or_eq_true]
    exact h.imp ih₀ ih₁

/-- Recursive borrow-free plain-or-`loanShr` payload predicate for `'static` shared loans:
    permits `.lit`, `.rawPtr`, `.sym`, `.pair`, `.left`, `.right`, and non-stacked `.loanShr ℓ' w`
    where `w.outerLoanShr?.isNone && w.isStaticShrPayload`. -/
def isStaticShrPayload : Val → Bool
  | .lit _ | .rawPtr _ _ _ | .sym _ _ => Bool.true
  | .pair v₀ v₁ => v₀.isStaticShrPayload && v₁.isStaticShrPayload
  | .left v _ | .right v _ => v.isStaticShrPayload
  | .loanShr _ w => w.outerLoanShr?.isNone && w.isStaticShrPayload
  | _ => Bool.false

theorem isStaticShrPayload_of_isPlainVal {v : Val}
    (h : v.isPlainVal = Bool.true) : v.isStaticShrPayload = Bool.true := by
  induction v with
  | lit _ | rawPtr _ _ _ | sym _ _ => rfl
  | left _ _ ih | right _ _ ih => exact ih h
  | pair _ _ ih₀ ih₁ =>
      simp only [isPlainVal, Bool.and_eq_true] at h
      simp [isStaticShrPayload, ih₀ h.1, ih₁ h.2]
  | bot _ | loanMut _ _ | borrowMut _ _ | loanShr _ _ | borrowShr _ _
  | borrowRes _ _ | symB _ _ | ignored _ =>
      simp [isPlainVal] at h

theorem hasNoBorrows_of_isStaticShrPayload {v : Val}
    (h : v.isStaticShrPayload = Bool.true) : v.hasNoBorrows = Bool.true := by
  induction v with
  | lit _ | rawPtr _ _ _ | sym _ _ => rfl
  | left _ _ ih | right _ _ ih => exact ih h
  | pair _ _ ih₀ ih₁ =>
      simp only [isStaticShrPayload, Bool.and_eq_true] at h
      simp [hasNoBorrows, ih₀ h.1, ih₁ h.2]
  | loanShr _ _ ih =>
      simp only [isStaticShrPayload, Bool.and_eq_true] at h
      exact ih h.2
  | bot _ | loanMut _ _ | borrowMut _ _ | borrowShr _ _ | borrowRes _ _
  | symB _ _ | ignored _ =>
      simp [isStaticShrPayload] at h

theorem noStackedLoanShr_of_isStaticShrPayload {v : Val}
    (h : v.isStaticShrPayload = Bool.true) : v.noStackedLoanShr = Bool.true := by
  induction v with
  | lit _ | rawPtr _ _ _ | sym _ _ => rfl
  | left _ _ ih | right _ _ ih => exact ih h
  | pair _ _ ih₀ ih₁ =>
      simp only [isStaticShrPayload, Bool.and_eq_true] at h
      simp [noStackedLoanShr, ih₀ h.1, ih₁ h.2]
  | loanShr _ _ ih =>
      simp only [isStaticShrPayload, Bool.and_eq_true] at h
      simp [noStackedLoanShr, h.1, ih h.2]
  | bot _ | loanMut _ _ | borrowMut _ _ | borrowShr _ _ | borrowRes _ _
  | symB _ _ | ignored _ =>
      simp [isStaticShrPayload] at h

theorem isPlainVal_of_isStaticShrPayload_hasNoLoans {v : Val}
    (h : v.isStaticShrPayload = Bool.true) (hnl : v.hasNoLoans = Bool.true) :
    v.isPlainVal = Bool.true := by
  induction v with
  | lit _ | rawPtr _ _ _ | sym _ _ => rfl
  | left _ _ ih | right _ _ ih => exact ih h hnl
  | pair _ _ ih₀ ih₁ =>
      simp only [isStaticShrPayload, hasNoLoans, Bool.and_eq_true] at h hnl
      simp [isPlainVal, ih₀ h.1 hnl.1, ih₁ h.2 hnl.2]
  | loanShr _ _ _ =>
      simp [hasNoLoans] at hnl
  | bot _ | loanMut _ _ | borrowMut _ _ | borrowShr _ _ | borrowRes _ _
  | symB _ _ | ignored _ =>
      simp [isStaticShrPayload] at h

/-- Whether `v` is an allowed value entry in a `'static` region abstraction `A_static`:
    either `.loanMut _ U` (`!U.hasBorrows && U.noRawPtrRegions`) or `.loanShr _ v_s`
    (`v_s.outerLoanShr?.isNone && v_s.isStaticShrPayload`). -/
def isStaticAbsVal : Val → Bool
  | .loanMut _ U => !U.hasBorrows && U.noRawPtrRegions
  | .loanShr _ v_s => v_s.outerLoanShr?.isNone && v_s.isStaticShrPayload
  | _ => Bool.false

theorem noStackedLoanShr_of_isStaticAbsVal {v : Val}
    (h : v.isStaticAbsVal = Bool.true) : v.noStackedLoanShr = Bool.true := by
  cases v with
  | loanMut _ _ => rfl
  | loanShr _ v_s =>
      simp only [isStaticAbsVal, Bool.and_eq_true] at h
      simp [noStackedLoanShr, h.1, noStackedLoanShr_of_isStaticShrPayload h.2]
  | _ => simp [isStaticAbsVal] at h

/-- Whether `loan^s ℓ _` appears anywhere in `v`. -/
def containsLoanShr (ℓ : Loan) : Val → Bool
  | .loanShr ℓ' v => (ℓ == ℓ') || v.containsLoanShr ℓ
  | .lit _ | .rawPtr _ _ _ | .bot _ | .loanMut _ _ | .borrowShr _ _ | .borrowRes _ _ | .sym _ _ | .symB _ _ | .ignored _ => Bool.false
  | .left v _ | .right v _ | .borrowMut _ v => v.containsLoanShr ℓ
  | .pair v₀ v₁ => v₀.containsLoanShr ℓ || v₁.containsLoanShr ℓ

theorem containsLoan_of_containsLoanShr {v : Val} {ℓ : Loan}
    (h : v.containsLoanShr ℓ = Bool.true) : v.containsLoan ℓ = Bool.true := by
  induction v with
  | loanShr ℓ' v ih =>
    simp only [containsLoanShr, Bool.or_eq_true] at h
    simp only [containsLoan, Bool.or_eq_true]
    exact h.imp id ih
  | lit _ | rawPtr _ _ _ | bot _ | loanMut _ _ | borrowShr _ _ | borrowRes _ _ | sym _ _ | symB _ _ | ignored _ =>
    simp [containsLoanShr] at h
  | left _ _ ih | right _ _ ih =>
    exact ih h
  | borrowMut ℓ' v ih =>
    simp only [containsLoan, Bool.or_eq_true]
    exact Or.inr (ih h)
  | pair v₀ v₁ ih₀ ih₁ =>
    simp only [containsLoanShr, Bool.or_eq_true] at h
    simp only [containsLoan, Bool.or_eq_true]
    exact h.imp ih₀ ih₁

/-- Whether `loan^m ℓ _` appears anywhere in `v`. -/
def containsLoanMut (ℓ : Loan) : Val → Bool
  | .loanMut ℓ' _ => ℓ == ℓ'
  | .lit _ | .rawPtr _ _ _ | .bot _ | .borrowShr _ _ | .borrowRes _ _ | .sym _ _ | .symB _ _ | .ignored _ => Bool.false
  | .left v _ | .right v _ | .borrowMut _ v | .loanShr _ v => v.containsLoanMut ℓ
  | .pair v₀ v₁ => v₀.containsLoanMut ℓ || v₁.containsLoanMut ℓ

theorem containsLoan_of_containsLoanMut {v : Val} {ℓ : Loan}
    (h : v.containsLoanMut ℓ = Bool.true) : v.containsLoan ℓ = Bool.true := by
  induction v with
  | loanMut ℓ' _ => exact h
  | lit _ | rawPtr _ _ _ | bot _ | borrowShr _ _ | borrowRes _ _ | sym _ _ | symB _ _ | ignored _ =>
    simp [containsLoanMut] at h
  | left _ _ ih | right _ _ ih => exact ih h
  | borrowMut ℓ' v ih | loanShr ℓ' v ih =>
    simp only [containsLoan, Bool.or_eq_true]
    exact Or.inr (ih h)
  | pair v₀ v₁ ih₀ ih₁ =>
    simp only [containsLoanMut, Bool.or_eq_true] at h
    simp only [containsLoan, Bool.or_eq_true]
    exact h.imp ih₀ ih₁

/-- Whether `borrow^m ℓ _` appears anywhere in `v`. -/
def containsBorrowMut (ℓ : Loan) : Val → Bool
  | .borrowMut ℓ' v => (ℓ == ℓ') || v.containsBorrowMut ℓ
  | .lit _ | .rawPtr _ _ _ | .bot _ | .loanMut _ _ | .borrowShr _ _ | .borrowRes _ _ | .sym _ _ | .symB _ _ | .ignored _ => Bool.false
  | .left v _ | .right v _ | .loanShr _ v => v.containsBorrowMut ℓ
  | .pair v₀ v₁ => v₀.containsBorrowMut ℓ || v₁.containsBorrowMut ℓ

theorem containsLoan_of_containsBorrowMut {v : Val} {ℓ : Loan}
    (h : v.containsBorrowMut ℓ = Bool.true) : v.containsLoan ℓ = Bool.true := by
  induction v with
  | borrowMut ℓ' v ih =>
    simp only [containsBorrowMut, Bool.or_eq_true] at h
    simp only [containsLoan, Bool.or_eq_true]
    exact h.imp id ih
  | lit _ | rawPtr _ _ _ | bot _ | loanMut _ _ | borrowShr _ _ | borrowRes _ _ | sym _ _ | symB _ _ | ignored _ =>
    simp [containsBorrowMut] at h
  | left _ _ ih | right _ _ ih => exact ih h
  | loanShr ℓ' v ih =>
    simp only [containsLoan, Bool.or_eq_true]
    exact Or.inr (ih h)
  | pair v₀ v₁ ih₀ ih₁ =>
    simp only [containsBorrowMut, Bool.or_eq_true] at h
    simp only [containsLoan, Bool.or_eq_true]
    exact h.imp ih₀ ih₁

/-- Number of occurrences of `borrow^m ℓ _` anywhere in `v`. -/
def countBorrowMut (ℓ : Loan) : Val → Nat
  | .borrowMut ℓ' v => (if ℓ == ℓ' then 1 else 0) + v.countBorrowMut ℓ
  | .lit _ | .rawPtr _ _ _ | .bot _ | .loanMut _ _ | .borrowShr _ _ | .borrowRes _ _ | .sym _ _ | .symB _ _ | .ignored _ => 0
  | .left v _ | .right v _ | .loanShr _ v => v.countBorrowMut ℓ
  | .pair v₀ v₁ => v₀.countBorrowMut ℓ + v₁.countBorrowMut ℓ

theorem containsBorrowMut_iff_countBorrowMut_pos {v : Val} {ℓ : Loan} :
    v.containsBorrowMut ℓ = Bool.true ↔ 1 ≤ v.countBorrowMut ℓ := by
  induction v with
  | borrowMut ℓ' v ih =>
    simp only [containsBorrowMut, countBorrowMut, Bool.or_eq_true]
    by_cases hEq : (ℓ == ℓ') = Bool.true
    · simp [hEq]
    · simp only [Bool.not_eq_true] at hEq
      simp [hEq, ih]
  | lit _ | rawPtr _ _ _ | bot _ | loanMut _ _ | borrowShr _ _ | borrowRes _ _ | sym _ _ | symB _ _ | ignored _ =>
    simp [containsBorrowMut, countBorrowMut]
  | left _ _ ih | right _ _ ih | loanShr _ _ ih =>
    exact ih
  | pair v₀ v₁ ih₀ ih₁ =>
    simp only [containsBorrowMut, countBorrowMut, Bool.or_eq_true, ih₀, ih₁]
    omega

theorem countBorrowMut_eq_zero_of_containsBorrowMut_false {v : Val} {ℓ : Loan}
    (h : v.containsBorrowMut ℓ = Bool.false) : v.countBorrowMut ℓ = 0 := by
  apply Classical.byContradiction
  intro hne
  have hpos : 1 ≤ v.countBorrowMut ℓ := Nat.pos_of_ne_zero hne
  have htr := containsBorrowMut_iff_countBorrowMut_pos.mpr hpos
  rw [h] at htr
  cases htr

/-- All shared loan identifiers (`loan^s ℓ _`) occurring anywhere in `v`. -/
def allLoansShr : Val → List Loan
  | .loanShr ℓ v => ℓ :: v.allLoansShr
  | .lit _ | .rawPtr _ _ _ | .bot _ | .loanMut _ _ | .borrowShr _ _ | .borrowRes _ _ | .sym _ _ | .symB _ _ | .ignored _ => []
  | .left v _ | .right v _ | .borrowMut _ v => v.allLoansShr
  | .pair v₀ v₁ => v₀.allLoansShr ++ v₁.allLoansShr

theorem allLoansShr_eq_nil_of_isPlainVal {v : Val} (h : v.isPlainVal = Bool.true) :
    v.allLoansShr = [] := by
  induction v <;> simp_all [isPlainVal, allLoansShr]

theorem mem_allLoansShr_iff {v : Val} {ℓ : Loan} :
    ℓ ∈ v.allLoansShr ↔ v.containsLoanShr ℓ = Bool.true := by
  induction v with
  | loanShr ℓ' v ih =>
    simp only [allLoansShr, containsLoanShr, List.mem_cons, Bool.or_eq_true, beq_iff_eq, ih]
  | lit _ | rawPtr _ _ _ | bot _ | loanMut _ _ | borrowShr _ _ | borrowRes _ _ | sym _ _ | symB _ _ | ignored _ =>
    simp [allLoansShr, containsLoanShr]
  | left _ _ ih | right _ _ ih | borrowMut _ _ ih =>
    exact ih
  | pair v₀ v₁ ih₀ ih₁ =>
    simp only [allLoansShr, containsLoanShr, List.mem_append, Bool.or_eq_true, ih₀, ih₁]

/-- Whether symbolic value identifier `σ` appears anywhere in `v`. -/
def containsSym (σ : SymId) : Val → Bool
  | .sym σ' _ | .symB σ' _ => σ == σ'
  | .lit _ | .rawPtr _ _ _ | .bot _ | .loanMut _ _ | .borrowShr _ _ | .borrowRes _ _ | .ignored _ => Bool.false
  | .left v _ | .right v _ | .borrowMut _ v | .loanShr _ v => v.containsSym σ
  | .pair v₀ v₁ => v₀.containsSym σ || v₁.containsSym σ

/-- All symbolic value identifiers occurring anywhere in `v`. -/
def allSyms : Val → List SymId
  | .sym σ _ | .symB σ _ => [σ]
  | .lit _ | .rawPtr _ _ _ | .bot _ | .loanMut _ _ | .borrowShr _ _ | .borrowRes _ _ | .ignored _ => []
  | .left v _ | .right v _ | .borrowMut _ v | .loanShr _ v => v.allSyms
  | .pair v₀ v₁ => v₀.allSyms ++ v₁.allSyms

theorem mem_allSyms_of_containsSym {v : Val} {σ : SymId}
    (h : v.containsSym σ = Bool.true) : σ ∈ v.allSyms := by
  induction v with
  | sym σ' _ | symB σ' _ =>
    simp only [containsSym, beq_iff_eq] at h
    subst h; simp [allSyms]
  | lit _ | rawPtr _ _ _ | bot _ | loanMut _ _ | borrowShr _ _ | borrowRes _ _ | ignored _ =>
    simp [containsSym] at h
  | left _ _ ih | right _ _ ih | borrowMut _ _ ih | loanShr _ _ ih =>
    exact ih h
  | pair v₀ v₁ ih₀ ih₁ =>
    simp only [containsSym, Bool.or_eq_true] at h
    simp only [allSyms, List.mem_append]
    exact h.imp ih₀ ih₁

/-- Whether `v₀` and `v₁` share no symbolic value identifiers. -/
def disjointSym (v₀ v₁ : Val) : Bool :=
  v₀.allSyms.all fun σ => !v₁.containsSym σ

theorem containsSym_false_of_disjointSym {v₀ v₁ : Val} {σ : SymId}
    (hdisj : v₀.disjointSym v₁ = Bool.true)
    (hv₀ : v₀.containsSym σ = Bool.true) :
    v₁.containsSym σ = Bool.false := by
  simp only [disjointSym, List.all_eq_true, Bool.not_eq_true'] at hdisj
  exact hdisj σ (mem_allSyms_of_containsSym hv₀)

/-- Strip outer `loan^s` wrappers (used in `E-Match`). -/
def stripLoans : Val → Val
  | .loanShr _ v => v.stripLoans
  | v => v

@[simp]
theorem sizeof_stripLoans (v : Val) :
    v.stripLoans.sizeof = v.sizeof := by
  induction v <;> simp_all [stripLoans, sizeof]

@[simp]
theorem ty_stripLoans (v : Val) :
    v.stripLoans.ty = v.ty := by
  induction v <;> simp_all [stripLoans, ty]

/-- Substitute loan identifier `ℓ_new` for `ℓ_old` (`[ℓ_new / ℓ_old] v`). -/
def substLoan (ℓ_new ℓ_old : Loan) : Val → Val
  | .lit l => .lit l
  | .rawPtr bi off τ => .rawPtr bi off τ
  | .bot τ => .bot τ
  | .sym σ τ => .sym σ τ
  | .symB σ τ => .symB σ τ
  | .ignored τ => .ignored τ
  | .left v τ₁ => .left (v.substLoan ℓ_new ℓ_old) τ₁
  | .right v τ₀ => .right (v.substLoan ℓ_new ℓ_old) τ₀
  | .pair v₀ v₁ => .pair (v₀.substLoan ℓ_new ℓ_old) (v₁.substLoan ℓ_new ℓ_old)
  | .loanMut ℓ τ => .loanMut (if ℓ == ℓ_old then ℓ_new else ℓ) τ
  | .borrowMut ℓ v => .borrowMut (if ℓ == ℓ_old then ℓ_new else ℓ) (v.substLoan ℓ_new ℓ_old)
  | .loanShr ℓ v => .loanShr (if ℓ == ℓ_old then ℓ_new else ℓ) (v.substLoan ℓ_new ℓ_old)
  | .borrowShr ℓ τ => .borrowShr (if ℓ == ℓ_old then ℓ_new else ℓ) τ
  | .borrowRes ℓ τ => .borrowRes (if ℓ == ℓ_old then ℓ_new else ℓ) τ

@[simp]
theorem sizeof_substLoan (ℓ_new ℓ_old : Loan) (v : Val) :
    (v.substLoan ℓ_new ℓ_old).sizeof = v.sizeof := by
  induction v <;> simp_all [substLoan, sizeof]

@[simp]
theorem ty_substLoan (ℓ_new ℓ_old : Loan) (v : Val) :
    (v.substLoan ℓ_new ℓ_old).ty = v.ty := by
  induction v <;> simp_all [substLoan, ty]

theorem outerLoanShr?_isNone_substLoan (ℓ_new ℓ_old : Loan) (v : Val) :
    (v.substLoan ℓ_new ℓ_old).outerLoanShr?.isNone = v.outerLoanShr?.isNone := by
  cases v <;> simp [substLoan, outerLoanShr?]

@[simp]
theorem noStackedLoanShr_substLoan (ℓ_new ℓ_old : Loan) (v : Val) :
    (v.substLoan ℓ_new ℓ_old).noStackedLoanShr = v.noStackedLoanShr := by
  induction v with
  | lit _ | rawPtr _ _ _ | bot _ | loanMut _ _ | borrowShr _ _ | borrowRes _ _ | sym _ _ | symB _ _ | ignored _ => rfl
  | left _ _ ih | right _ _ ih | borrowMut _ _ ih =>
    simp [substLoan, noStackedLoanShr, ih]
  | pair _ _ ih₀ ih₁ =>
    simp [substLoan, noStackedLoanShr, ih₀, ih₁]
  | loanShr _ _ ih =>
    simp [substLoan, noStackedLoanShr, outerLoanShr?_isNone_substLoan, ih]

@[simp]
theorem hasPlainTy_substLoan (ℓ_new ℓ_old : Loan) (v : Val) (τ : Ty) :
    (v.substLoan ℓ_new ℓ_old).hasPlainTy τ = v.hasPlainTy τ := by
  induction v generalizing τ <;> cases τ <;> simp_all [substLoan, hasPlainTy]

/-- Substitute value `w` for symbolic value `σ` (`[w / σ] v`, used in `E-IfThenElse-Symbolic`,
    `E-Match-Symbolic`, and `Reorg-Symbolic*` in Figure 36). -/
def substSym (σ : SymId) (w : Val) : Val → Val
  | .sym σ' τ => if (σ' == σ) && (w.sizeof == τ.sizeof) then w else .sym σ' τ
  | .symB σ' τ => if (σ' == σ) && (w.sizeof == τ.sizeof) then w else .symB σ' τ
  | .lit l => .lit l
  | .rawPtr bi off τ => .rawPtr bi off τ
  | .bot τ => .bot τ
  | .ignored τ => .ignored τ
  | .left v τ₁ => .left (substSym σ w v) τ₁
  | .right v τ₀ => .right (substSym σ w v) τ₀
  | .pair v₀ v₁ => .pair (substSym σ w v₀) (substSym σ w v₁)
  | .loanMut ℓ τ => .loanMut ℓ τ
  | .borrowMut ℓ v => .borrowMut ℓ (substSym σ w v)
  | .loanShr ℓ v => .loanShr ℓ (substSym σ w v)
  | .borrowShr ℓ τ => .borrowShr ℓ τ
  | .borrowRes ℓ τ => .borrowRes ℓ τ

@[simp]
theorem sizeof_substSym (σ : SymId) (w v : Val) :
    (Val.substSym σ w v).sizeof = v.sizeof := by
  induction v with
  | sym σ' τ | symB σ' τ =>
    simp only [substSym]
    split
    · rename_i h
      simp only [Bool.and_eq_true, beq_iff_eq] at h
      exact h.2
    · rfl
  | _ => simp_all [substSym, sizeof]

/-- α-rename borrow-bearing symbolic value `σ_old` to `σ_new` in `v` (leaves `.sym` unchanged). -/
def substSymB (σ_new σ_old : SymId) : Val → Val
  | .symB σ τ => .symB (if σ == σ_old then σ_new else σ) τ
  | .left v τ₁ => .left (v.substSymB σ_new σ_old) τ₁
  | .right v τ₀ => .right (v.substSymB σ_new σ_old) τ₀
  | .pair v₀ v₁ => .pair (v₀.substSymB σ_new σ_old) (v₁.substSymB σ_new σ_old)
  | .borrowMut ℓ v => .borrowMut ℓ (v.substSymB σ_new σ_old)
  | .loanShr ℓ v => .loanShr ℓ (v.substSymB σ_new σ_old)
  | v => v

@[simp]
theorem sizeof_substSymB (σ_new σ_old : SymId) (v : Val) :
    (v.substSymB σ_new σ_old).sizeof = v.sizeof := by
  induction v <;> simp_all [substSymB, sizeof]

@[simp]
theorem ty_substSymB (σ_new σ_old : SymId) (v : Val) :
    (v.substSymB σ_new σ_old).ty = v.ty := by
  induction v <;> simp_all [substSymB, ty]

@[simp]
theorem mkSym_eq_sym (σ : SymId) {τ : Ty} (h : τ.hasBorrows = Bool.false) :
    Val.mkSym σ τ = .sym σ τ := by
  simp [mkSym, h]

@[simp]
theorem mkSym_eq_symB (σ : SymId) {τ : Ty} (h : τ.hasBorrows = Bool.true) :
    Val.mkSym σ τ = .symB σ τ := by
  simp [mkSym, h]

@[simp]
theorem mkSym_ty (σ : SymId) (τ : Ty) : (Val.mkSym σ τ).ty = τ := by
  unfold mkSym; split <;> rfl

@[simp]
theorem mkSym_sizeof (σ : SymId) (τ : Ty) : (Val.mkSym σ τ).sizeof = τ.sizeof := by
  unfold mkSym; split <;> rfl

@[simp]
theorem mkSym_isEnvVal (σ : SymId) (τ : Ty) : (Val.mkSym σ τ).isEnvVal = Bool.true := by
  unfold mkSym; split <;> rfl

@[simp]
theorem mkSym_canTakeMutBor (σ : SymId) (τ : Ty) : (Val.mkSym σ τ).canTakeMutBor = Bool.true := by
  unfold mkSym; split <;> rfl

@[simp]
theorem mkSym_canTakeImmBor (σ : SymId) (τ : Ty) : (Val.mkSym σ τ).canTakeImmBor = Bool.true := by
  unfold mkSym; split <;> rfl

@[simp]
theorem mkSym_canEndMutBor (σ : SymId) (τ : Ty) : (Val.mkSym σ τ).canEndMutBor = Bool.true := by
  unfold mkSym; split <;> rfl

@[simp]
theorem mkSym_hasOuterLoan (σ : SymId) (τ : Ty) : (Val.mkSym σ τ).hasOuterLoan = Bool.false := by
  unfold mkSym; split <;> rfl

@[simp]
theorem mkSym_noStackedLoanShr (σ : SymId) (τ : Ty) : (Val.mkSym σ τ).noStackedLoanShr = Bool.true := by
  unfold mkSym; split <;> rfl

@[simp]
theorem mkSym_containsLoan (σ : SymId) (τ : Ty) (ℓ : Loan) : (Val.mkSym σ τ).containsLoan ℓ = Bool.false := by
  unfold mkSym; split <;> rfl

@[simp]
theorem mkSym_containsBorrowShrRes (σ : SymId) (τ : Ty) (ℓ : Loan) :
    (Val.mkSym σ τ).containsBorrowShrRes ℓ = Bool.false := by
  unfold mkSym; split <;> rfl

@[simp]
theorem mkSym_containsBorrowRes (σ : SymId) (τ : Ty) (ℓ : Loan) :
    (Val.mkSym σ τ).containsBorrowRes ℓ = Bool.false := by
  unfold mkSym; split <;> rfl

@[simp]
theorem mkSym_containsLoanShr (σ : SymId) (τ : Ty) (ℓ : Loan) :
    (Val.mkSym σ τ).containsLoanShr ℓ = Bool.false := by
  unfold mkSym; split <;> rfl

@[simp]
theorem mkSym_containsLoanMut (σ : SymId) (τ : Ty) (ℓ : Loan) :
    (Val.mkSym σ τ).containsLoanMut ℓ = Bool.false := by
  unfold mkSym; split <;> rfl

@[simp]
theorem mkSym_containsBorrowMut (σ : SymId) (τ : Ty) (ℓ : Loan) :
    (Val.mkSym σ τ).containsBorrowMut ℓ = Bool.false := by
  unfold mkSym; split <;> rfl

@[simp]
theorem mkSym_containsSym (σ σ' : SymId) (τ : Ty) :
    (Val.mkSym σ τ).containsSym σ' = (σ' == σ) := by
  unfold mkSym; split <;> rfl

end Val

/-! ## Symbolic Projectors (`AbsProj`) & Backward-Closure Slot Keys (`SlotKey`) -/

/-- Symbolic projector / pending nested projector entry inside `RegionAbs.projs`:
    - `projLoans σ τ R`: lender-side symbolic loan projector for `σ : τ` restricted to `R`
    - `projBorrows σ τ R`: consumer-side symbolic borrow projector for `σ : τ` restricted to `R` -/
inductive AbsProj where
  | projLoans          (σ : SymId) (τ : Ty) (R : List RegionVar)
  | projBorrows        (σ : SymId) (τ : Ty) (R : List RegionVar)
  | pendingProjLoans   (ℓ : Loan) (τ : Ty) (R : List RegionVar)
  | pendingProjBorrows (ℓ : Loan) (τ : Ty) (R : List RegionVar)
  deriving DecidableEq, Repr, Inhabited

/-- Backward-closure input/output slot key (concrete loan `ℓ`, symbolic projector `(σ, R)`,
    pending nested projector `(ℓ, R)`, or per-edge child-abstraction residual `(prodId, consId, idx)`). -/
inductive SlotKey where
  | loan     (ℓ : Loan)
  | symProj  (σ : SymId) (R : List RegionVar)
  | pending  (ℓ : Loan) (R : List RegionVar)
  | childOut (prodId consId : AbsId) (idx : Nat)
  deriving DecidableEq, Repr, Inhabited

namespace AbsProj

/-- Optional symbolic value identifier carried by an `AbsProj` (`none` for `pendingProj*`). -/
def symId? : AbsProj → Option SymId
  | .projLoans σ _ _ | .projBorrows σ _ _ => some σ
  | .pendingProjLoans _ _ _ | .pendingProjBorrows _ _ _ => none

/-- Symbolic value identifier carried by an `AbsProj` (`0` for `pendingProj*`). -/
def symId : AbsProj → SymId
  | .projLoans σ _ _ | .projBorrows σ _ _ => σ
  | .pendingProjLoans _ _ _ | .pendingProjBorrows _ _ _ => 0

/-- Optional loan identifier carried by an `AbsProj` (`some ℓ` for `pendingProj*`). -/
def loan? : AbsProj → Option Loan
  | .pendingProjLoans ℓ _ _ | .pendingProjBorrows ℓ _ _ => some ℓ
  | .projLoans _ _ _ | .projBorrows _ _ _ => none

/-- Type carried by an `AbsProj`. -/
def ty : AbsProj → Ty
  | .projLoans _ τ _ | .projBorrows _ τ _
  | .pendingProjLoans _ τ _ | .pendingProjBorrows _ τ _ => τ

/-- Region filter carried by an `AbsProj`. -/
def regions : AbsProj → List RegionVar
  | .projLoans _ _ R | .projBorrows _ _ R
  | .pendingProjLoans _ _ R | .pendingProjBorrows _ _ R => R

/-- Whether symbolic identifier `σ` appears in this projector (`false` for `pendingProj*`). -/
def containsSym (σ : SymId) : AbsProj → Bool
  | .projLoans σ' _ _ | .projBorrows σ' _ _ => σ == σ'
  | .pendingProjLoans _ _ _ | .pendingProjBorrows _ _ _ => Bool.false

/-- Whether loan identifier `ℓ` appears in this projector (`pendingProj*.ℓ`). -/
def containsLoan (ℓ : Loan) : AbsProj → Bool
  | .pendingProjLoans ℓ' _ _ | .pendingProjBorrows ℓ' _ _ => ℓ == ℓ'
  | .projLoans _ _ _ | .projBorrows _ _ _ => Bool.false

/-- Substitute loan identifier `ℓ_new` for `ℓ_old` in `pendingProj*`. -/
def substLoan (ℓ_new ℓ_old : Loan) : AbsProj → AbsProj
  | .pendingProjLoans ℓ τ R => .pendingProjLoans (if ℓ == ℓ_old then ℓ_new else ℓ) τ R
  | .pendingProjBorrows ℓ τ R => .pendingProjBorrows (if ℓ == ℓ_old then ℓ_new else ℓ) τ R
  | p => p

/-- α-rename symbolic identifier `σ_old` to `σ_new` in an `AbsProj`. -/
def substSymB (σ_new σ_old : SymId) : AbsProj → AbsProj
  | .projLoans σ τ R => .projLoans (if σ == σ_old then σ_new else σ) τ R
  | .projBorrows σ τ R => .projBorrows (if σ == σ_old then σ_new else σ) τ R
  | .pendingProjLoans ℓ τ R => .pendingProjLoans ℓ τ R
  | .pendingProjBorrows ℓ τ R => .pendingProjBorrows ℓ τ R

/-- Whether this entry is a `projLoans`. -/
def isProjLoans : AbsProj → Bool
  | .projLoans _ _ _ => Bool.true
  | _ => Bool.false

/-- Whether this entry is a `projBorrows`. -/
def isProjBorrows : AbsProj → Bool
  | .projBorrows _ _ _ => Bool.true
  | _ => Bool.false

/-- Whether this entry is a `pendingProjLoans`. -/
def isPendingProjLoans : AbsProj → Bool
  | .pendingProjLoans _ _ _ => Bool.true
  | _ => Bool.false

/-- Whether this entry is a `pendingProjBorrows`. -/
def isPendingProjBorrows : AbsProj → Bool
  | .pendingProjBorrows _ _ _ => Bool.true
  | _ => Bool.false

/-- Whether this entry is either pending nested projector (`pendingProjLoans` or `pendingProjBorrows`). -/
def isPending (p : AbsProj) : Bool :=
  p.isPendingProjLoans || p.isPendingProjBorrows

/-- Whether this entry blocks ending the enclosing abstraction (`projLoans`, `pendingProjLoans`,
    or `pendingProjBorrows`). -/
def isActiveProj : AbsProj → Bool
  | .projLoans _ _ _ | .pendingProjLoans _ _ _ | .pendingProjBorrows _ _ _ => Bool.true
  | _ => Bool.false

@[simp]
theorem containsSym_iff_symId? {σ : SymId} {p : AbsProj} :
    p.containsSym σ = Bool.true ↔ p.symId? = some σ := by
  cases p <;> simp [containsSym, symId?] <;> exact eq_comm

theorem containsSym_imp_symId {σ : SymId} {p : AbsProj}
    (h : p.containsSym σ = Bool.true) : σ = p.symId := by
  cases p <;> simp [containsSym, symId] at h ⊢ <;> exact h

theorem containsSym_iff_symId_of_not_pending {σ : SymId} {p : AbsProj}
    (hp : p.isPending = Bool.false) :
    p.containsSym σ = Bool.true ↔ σ = p.symId := by
  cases p <;> simp [isPending, isPendingProjLoans, isPendingProjBorrows, containsSym, symId] at hp ⊢ <;>
    exact eq_comm

end AbsProj

/-- A region abstraction `A_id(regions) { vals; projs }` (Figure 35 + Stage 1a/1b symbolic projectors). -/
structure RegionAbs where
  absId : AbsId
  regions : List RegionVar := []
  vals : List Val
  projs : List AbsProj := []
  waitsOn : List AbsId := []
  edgeOutTys : List (AbsId × List LeanDev.LLBC.DataTy) := []
  noPureShr : Bool := Bool.false
  deriving DecidableEq, Repr, Inhabited

namespace RegionAbs

/-- Consumer abstraction identifiers in `A.edgeOutTys`, in canonical order. -/
def consumers (A : RegionAbs) : List AbsId :=
  A.edgeOutTys.map Prod.fst

/-- Residual child-output data types emitted along edge `A.absId → consId`. -/
def edgeOutTysFor (A : RegionAbs) (consId : AbsId) : List LeanDev.LLBC.DataTy :=
  (A.edgeOutTys.find? (fun p => p.1 == consId)).elim [] Prod.snd

/-- Flattened list of all residual child-output data types across all consumer edges of `A`. -/
def childOutTys (A : RegionAbs) : List LeanDev.LLBC.DataTy :=
  A.edgeOutTys.flatMap Prod.snd

/-- Whether loan identifier `ℓ` appears in any value of `A.vals`. -/
def containsValsLoan (ℓ : Loan) (A : RegionAbs) : Bool :=
  A.vals.any (fun v => v.containsLoan ℓ)

/-- Whether loan identifier `ℓ` appears in any pending projector entry of `A.projs`. -/
def containsProjsLoan (ℓ : Loan) (A : RegionAbs) : Bool :=
  A.projs.any (fun p => p.containsLoan ℓ)

/-- Whether loan identifier `ℓ` appears in `A` (either in `A.vals` or in `A.projs`). -/
def containsLoan (ℓ : Loan) (A : RegionAbs) : Bool :=
  A.containsValsLoan ℓ || A.containsProjsLoan ℓ

/-- Whether `borrow^{s,r} ℓ` appears in any value of `A`. -/
def containsBorrowShrRes (ℓ : Loan) (A : RegionAbs) : Bool :=
  A.vals.any (fun v => v.containsBorrowShrRes ℓ)

/-- Whether `borrow^r ℓ` (reserved borrow only) appears in any value of `A`. -/
def containsBorrowRes (ℓ : Loan) (A : RegionAbs) : Bool :=
  A.vals.any (fun v => v.containsBorrowRes ℓ)

theorem containsBorrowShrRes_of_containsBorrowRes {ℓ : Loan} {A : RegionAbs}
    (h : A.containsBorrowRes ℓ = Bool.true) : A.containsBorrowShrRes ℓ = Bool.true := by
  simp only [containsBorrowRes, List.any_eq_true] at h
  obtain ⟨v, hv, hbr⟩ := h
  exact List.any_eq_true.mpr ⟨v, hv, Val.containsBorrowShrRes_of_containsBorrowRes hbr⟩

/-- Whether `loan^s ℓ _` appears in any value of `A`. -/
def containsLoanShr (ℓ : Loan) (A : RegionAbs) : Bool :=
  A.vals.any (fun v => v.containsLoanShr ℓ)

theorem containsLoan_of_containsLoanShr {ℓ : Loan} {A : RegionAbs}
    (h : A.containsLoanShr ℓ = Bool.true) : A.containsLoan ℓ = Bool.true := by
  simp only [containsLoanShr, List.any_eq_true] at h
  obtain ⟨v, hv, hls⟩ := h
  simp only [containsLoan, containsValsLoan, Bool.or_eq_true, List.any_eq_true]
  exact Or.inl ⟨v, hv, Val.containsLoan_of_containsLoanShr hls⟩

/-- Whether `loan^m ℓ _` appears in any value of `A`. -/
def containsLoanMut (ℓ : Loan) (A : RegionAbs) : Bool :=
  A.vals.any (fun v => v.containsLoanMut ℓ)

theorem containsLoan_of_containsLoanMut {ℓ : Loan} {A : RegionAbs}
    (h : A.containsLoanMut ℓ = Bool.true) : A.containsLoan ℓ = Bool.true := by
  simp only [containsLoanMut, List.any_eq_true] at h
  obtain ⟨v, hv, hlm⟩ := h
  simp only [containsLoan, containsValsLoan, Bool.or_eq_true, List.any_eq_true]
  exact Or.inl ⟨v, hv, Val.containsLoan_of_containsLoanMut hlm⟩

/-- Whether `borrow^m ℓ _` appears in any value of `A`. -/
def containsBorrowMut (ℓ : Loan) (A : RegionAbs) : Bool :=
  A.vals.any (fun v => v.containsBorrowMut ℓ)

theorem containsLoan_of_containsBorrowMut {ℓ : Loan} {A : RegionAbs}
    (h : A.containsBorrowMut ℓ = Bool.true) : A.containsLoan ℓ = Bool.true := by
  simp only [containsBorrowMut, List.any_eq_true] at h
  obtain ⟨v, hv, hbm⟩ := h
  simp only [containsLoan, containsValsLoan, Bool.or_eq_true, List.any_eq_true]
  exact Or.inl ⟨v, hv, Val.containsLoan_of_containsBorrowMut hbm⟩

/-- Number of occurrences of `borrow^m ℓ _` across all values of `A`. -/
def countBorrowMut (ℓ : Loan) (A : RegionAbs) : Nat :=
  (A.vals.map (Val.countBorrowMut ℓ)).sum

theorem containsBorrowMut_iff_countBorrowMut_pos {ℓ : Loan} {A : RegionAbs} :
    A.containsBorrowMut ℓ = Bool.true ↔ 1 ≤ A.countBorrowMut ℓ := by
  rcases A with ⟨absId, regions, vals, projs, waitsOn, edgeOutTys, noPureShr⟩
  simp only [containsBorrowMut, countBorrowMut]
  induction vals with
  | nil => simp
  | cons v vs ih =>
    simp only [List.any_cons, List.map_cons, List.sum_cons, Bool.or_eq_true,
      Val.containsBorrowMut_iff_countBorrowMut_pos, ih]
    omega

/-- Whether symbolic value `σ` appears in any value of `A.vals`. -/
def containsValsSym (σ : SymId) (A : RegionAbs) : Bool :=
  A.vals.any (fun v => v.containsSym σ)

/-- Whether symbolic value `σ` appears in any projector of `A.projs`. -/
def containsProjsSym (σ : SymId) (A : RegionAbs) : Bool :=
  A.projs.any (fun p => p.containsSym σ)

/-- Whether symbolic value `σ` appears in `A` (in `A.vals` or in `A.projs`). -/
def containsSym (σ : SymId) (A : RegionAbs) : Bool :=
  A.containsValsSym σ || A.containsProjsSym σ

/-- Whether `A` has no active loans (`loan^m`/`loan^s` in `vals` and active projectors in `projs`). -/
def hasNoLoans (A : RegionAbs) : Bool :=
  A.vals.all Val.hasNoLoans && A.projs.all (fun p => !p.isActiveProj)

/-- Alias for `hasNoLoans` used in `ReleaseAbsProjsI` / `endAbstraction`. -/
abbrev hasNoActiveLoans : RegionAbs → Bool := hasNoLoans

/-- Whether `A` can end (`hasNoLoans` and `waitsOn` is empty). -/
def canEnd (A : RegionAbs) : Bool :=
  A.hasNoLoans && A.waitsOn.isEmpty

/-- Whether `A` is a `'static` region abstraction (`A.regions == [staticRegion]`). -/
def isStatic (A : RegionAbs) : Bool :=
  A.regions == [staticRegion]

@[simp]
theorem isStatic_iff (A : RegionAbs) :
    A.isStatic = Bool.true ↔ A.regions = [staticRegion] := by
  simp [isStatic]

/-- Strict flat invariant satisfied by every `'static` region abstraction `A_static`. -/
def staticWF (A : RegionAbs) : Bool :=
  A.projs.isEmpty && A.waitsOn.isEmpty && A.edgeOutTys.isEmpty && !A.noPureShr &&
  A.vals.all Val.isStaticAbsVal

theorem staticWF_iff (A : RegionAbs) :
    A.staticWF = Bool.true ↔
      A.projs = [] ∧ A.waitsOn = [] ∧ A.edgeOutTys = [] ∧ A.noPureShr = Bool.false ∧
      ∀ v ∈ A.vals, Val.isStaticAbsVal v = Bool.true := by
  simp [staticWF, and_assoc]

/-- Remove abstraction identifier `aid` from `A.waitsOn`. -/
def removeWaitsOn (aid : AbsId) (A : RegionAbs) : RegionAbs :=
  { A with waitsOn := A.waitsOn.filter (fun id => id != aid) }

/-- Rewrite abstraction identifier `a_old` to `a_new` in `A.waitsOn` and `A.edgeOutTys` consumers. -/
def rewriteWaitsOn (a_new a_old : AbsId) (A : RegionAbs) : RegionAbs :=
  { A with
    waitsOn := A.waitsOn.map (fun id => if id == a_old then a_new else id)
    edgeOutTys := A.edgeOutTys.map (fun (cid, tys) => (if cid == a_old then a_new else cid, tys)) }

@[simp] theorem removeWaitsOn_absId (aid : AbsId) (A : RegionAbs) :
    (A.removeWaitsOn aid).absId = A.absId := rfl
@[simp] theorem removeWaitsOn_regions (aid : AbsId) (A : RegionAbs) :
    (A.removeWaitsOn aid).regions = A.regions := rfl
@[simp] theorem removeWaitsOn_vals (aid : AbsId) (A : RegionAbs) :
    (A.removeWaitsOn aid).vals = A.vals := rfl
@[simp] theorem removeWaitsOn_projs (aid : AbsId) (A : RegionAbs) :
    (A.removeWaitsOn aid).projs = A.projs := rfl
@[simp] theorem removeWaitsOn_containsLoan (ℓ : Loan) (aid : AbsId) (A : RegionAbs) :
    (A.removeWaitsOn aid).containsLoan ℓ = A.containsLoan ℓ := rfl
@[simp] theorem removeWaitsOn_containsSym (σ : SymId) (aid : AbsId) (A : RegionAbs) :
    (A.removeWaitsOn aid).containsSym σ = A.containsSym σ := rfl
@[simp] theorem removeWaitsOn_hasNoLoans (aid : AbsId) (A : RegionAbs) :
    (A.removeWaitsOn aid).hasNoLoans = A.hasNoLoans := rfl
@[simp] theorem removeWaitsOn_edgeOutTys (aid : AbsId) (A : RegionAbs) :
    (A.removeWaitsOn aid).edgeOutTys = A.edgeOutTys := rfl
@[simp] theorem removeWaitsOn_consumers (aid : AbsId) (A : RegionAbs) :
    (A.removeWaitsOn aid).consumers = A.consumers := rfl
@[simp] theorem removeWaitsOn_edgeOutTysFor (aid consId : AbsId) (A : RegionAbs) :
    (A.removeWaitsOn aid).edgeOutTysFor consId = A.edgeOutTysFor consId := rfl
@[simp] theorem removeWaitsOn_childOutTys (aid : AbsId) (A : RegionAbs) :
    (A.removeWaitsOn aid).childOutTys = A.childOutTys := rfl
@[simp] theorem removeWaitsOn_noPureShr (aid : AbsId) (A : RegionAbs) :
    (A.removeWaitsOn aid).noPureShr = A.noPureShr := rfl

@[simp] theorem rewriteWaitsOn_absId (a_new a_old : AbsId) (A : RegionAbs) :
    (A.rewriteWaitsOn a_new a_old).absId = A.absId := rfl
@[simp] theorem rewriteWaitsOn_regions (a_new a_old : AbsId) (A : RegionAbs) :
    (A.rewriteWaitsOn a_new a_old).regions = A.regions := rfl
@[simp] theorem rewriteWaitsOn_vals (a_new a_old : AbsId) (A : RegionAbs) :
    (A.rewriteWaitsOn a_new a_old).vals = A.vals := rfl
@[simp] theorem rewriteWaitsOn_projs (a_new a_old : AbsId) (A : RegionAbs) :
    (A.rewriteWaitsOn a_new a_old).projs = A.projs := rfl
@[simp] theorem rewriteWaitsOn_containsLoan (ℓ : Loan) (a_new a_old : AbsId) (A : RegionAbs) :
    (A.rewriteWaitsOn a_new a_old).containsLoan ℓ = A.containsLoan ℓ := rfl
@[simp] theorem rewriteWaitsOn_containsSym (σ : SymId) (a_new a_old : AbsId) (A : RegionAbs) :
    (A.rewriteWaitsOn a_new a_old).containsSym σ = A.containsSym σ := rfl
@[simp] theorem rewriteWaitsOn_hasNoLoans (a_new a_old : AbsId) (A : RegionAbs) :
    (A.rewriteWaitsOn a_new a_old).hasNoLoans = A.hasNoLoans := rfl
@[simp] theorem rewriteWaitsOn_edgeOutTys (a_new a_old : AbsId) (A : RegionAbs) :
    (A.rewriteWaitsOn a_new a_old).edgeOutTys =
      A.edgeOutTys.map (fun (cid, tys) => (if cid == a_old then a_new else cid, tys)) := rfl
@[simp] theorem rewriteWaitsOn_consumers (a_new a_old : AbsId) (A : RegionAbs) :
    (A.rewriteWaitsOn a_new a_old).consumers =
      A.consumers.map (fun cid => if cid == a_old then a_new else cid) := by
  simp only [consumers, rewriteWaitsOn, List.map_map]
  rfl
@[simp] theorem rewriteWaitsOn_childOutTys (a_new a_old : AbsId) (A : RegionAbs) :
    (A.rewriteWaitsOn a_new a_old).childOutTys = A.childOutTys := by
  simp only [childOutTys, rewriteWaitsOn]
  induction A.edgeOutTys with
  | nil => rfl
  | cons hd tl ih =>
    rcases hd with ⟨cid, tys⟩
    simp only [List.map_cons, List.flatMap_cons, ih]
@[simp] theorem rewriteWaitsOn_noPureShr (a_new a_old : AbsId) (A : RegionAbs) :
    (A.rewriteWaitsOn a_new a_old).noPureShr = A.noPureShr := rfl

/-- Substitute loan identifier `ℓ_new` for `ℓ_old` in `A` (both `vals` and `projs`). -/
def substLoan (ℓ_new ℓ_old : Loan) (A : RegionAbs) : RegionAbs :=
  { A with
    vals := A.vals.map (Val.substLoan ℓ_new ℓ_old)
    projs := A.projs.map (AbsProj.substLoan ℓ_new ℓ_old) }

/-- Substitute value `w` for symbolic value `σ` in `A.vals`. -/
def substSym (σ : SymId) (w : Val) (A : RegionAbs) : RegionAbs :=
  { A with vals := A.vals.map (Val.substSym σ w) }

/-- α-rename borrow-bearing symbolic value `σ_old` to `σ_new` in `A` (`vals` and `projs`). -/
def substSymB (σ_new σ_old : SymId) (A : RegionAbs) : RegionAbs :=
  { A with
    vals := A.vals.map (Val.substSymB σ_new σ_old)
    projs := A.projs.map (AbsProj.substSymB σ_new σ_old) }

@[simp] theorem substLoan_edgeOutTys (ℓ_new ℓ_old : Loan) (A : RegionAbs) :
    (A.substLoan ℓ_new ℓ_old).edgeOutTys = A.edgeOutTys := rfl
@[simp] theorem substLoan_consumers (ℓ_new ℓ_old : Loan) (A : RegionAbs) :
    (A.substLoan ℓ_new ℓ_old).consumers = A.consumers := rfl
@[simp] theorem substLoan_edgeOutTysFor (ℓ_new ℓ_old : Loan) (consId : AbsId) (A : RegionAbs) :
    (A.substLoan ℓ_new ℓ_old).edgeOutTysFor consId = A.edgeOutTysFor consId := rfl
@[simp] theorem substLoan_childOutTys (ℓ_new ℓ_old : Loan) (A : RegionAbs) :
    (A.substLoan ℓ_new ℓ_old).childOutTys = A.childOutTys := rfl
@[simp] theorem substLoan_noPureShr (ℓ_new ℓ_old : Loan) (A : RegionAbs) :
    (A.substLoan ℓ_new ℓ_old).noPureShr = A.noPureShr := rfl

@[simp] theorem substSym_edgeOutTys (σ : SymId) (w : Val) (A : RegionAbs) :
    (A.substSym σ w).edgeOutTys = A.edgeOutTys := rfl
@[simp] theorem substSym_consumers (σ : SymId) (w : Val) (A : RegionAbs) :
    (A.substSym σ w).consumers = A.consumers := rfl
@[simp] theorem substSym_edgeOutTysFor (σ : SymId) (w : Val) (consId : AbsId) (A : RegionAbs) :
    (A.substSym σ w).edgeOutTysFor consId = A.edgeOutTysFor consId := rfl
@[simp] theorem substSym_childOutTys (σ : SymId) (w : Val) (A : RegionAbs) :
    (A.substSym σ w).childOutTys = A.childOutTys := rfl
@[simp] theorem substSym_noPureShr (σ : SymId) (w : Val) (A : RegionAbs) :
    (A.substSym σ w).noPureShr = A.noPureShr := rfl

@[simp] theorem substSymB_edgeOutTys (σ_new σ_old : SymId) (A : RegionAbs) :
    (A.substSymB σ_new σ_old).edgeOutTys = A.edgeOutTys := rfl
@[simp] theorem substSymB_consumers (σ_new σ_old : SymId) (A : RegionAbs) :
    (A.substSymB σ_new σ_old).consumers = A.consumers := rfl
@[simp] theorem substSymB_edgeOutTysFor (σ_new σ_old : SymId) (consId : AbsId) (A : RegionAbs) :
    (A.substSymB σ_new σ_old).edgeOutTysFor consId = A.edgeOutTysFor consId := rfl
@[simp] theorem substSymB_childOutTys (σ_new σ_old : SymId) (A : RegionAbs) :
    (A.substSymB σ_new σ_old).childOutTys = A.childOutTys := rfl
@[simp] theorem substSymB_noPureShr (σ_new σ_old : SymId) (A : RegionAbs) :
    (A.substSymB σ_new σ_old).noPureShr = A.noPureShr := rfl

@[simp] theorem removeWaitsOn_isStatic (aid : AbsId) (A : RegionAbs) :
    (A.removeWaitsOn aid).isStatic = A.isStatic := rfl
@[simp] theorem rewriteWaitsOn_isStatic (a_new a_old : AbsId) (A : RegionAbs) :
    (A.rewriteWaitsOn a_new a_old).isStatic = A.isStatic := rfl
@[simp] theorem substLoan_isStatic (ℓ_new ℓ_old : Loan) (A : RegionAbs) :
    (A.substLoan ℓ_new ℓ_old).isStatic = A.isStatic := rfl
@[simp] theorem substSym_isStatic (σ : SymId) (w : Val) (A : RegionAbs) :
    (A.substSym σ w).isStatic = A.isStatic := rfl
@[simp] theorem substSymB_isStatic (σ_new σ_old : SymId) (A : RegionAbs) :
    (A.substSymB σ_new σ_old).isStatic = A.isStatic := rfl

theorem edgeOutTysFor_of_nodup (edges : List (AbsId × List LeanDev.LLBC.DataTy))
    (hnodup : (edges.map Prod.fst).Nodup) {cid : AbsId}
    {tys : List LeanDev.LLBC.DataTy} (hmem : (cid, tys) ∈ edges) :
    ((edges.find? (fun p => p.1 == cid)).elim [] Prod.snd) = tys := by
  induction edges with
  | nil => cases hmem
  | cons hd tl ih =>
    rcases hd with ⟨c, ts⟩
    simp only [List.map_cons, List.nodup_cons, List.mem_map, Prod.exists] at hnodup
    rcases List.mem_cons.mp hmem with hEq | htl
    · injection hEq with hc hts; subst hc hts
      simp [List.find?]
    · have hne : c ≠ cid := by
        intro heq; subst heq
        exact hnodup.1 ⟨c, tys, htl, rfl⟩
      have hbeq : (c == cid) = Bool.false := beq_false_of_ne hne
      simp only [List.find?, hbeq]
      exact ih hnodup.2 htl

theorem edgeOutTysFor_eq_of_mem_of_nodup {A : RegionAbs} (hnodup : A.consumers.Nodup)
    {cid : AbsId} {tys : List LeanDev.LLBC.DataTy} (hmem : (cid, tys) ∈ A.edgeOutTys) :
    A.edgeOutTysFor cid = tys :=
  edgeOutTysFor_of_nodup A.edgeOutTys hnodup hmem

theorem edgeOutTysFor_eq_nil_of_not_mem {A : RegionAbs} {cid : AbsId}
    (hnot : cid ∉ A.consumers) : A.edgeOutTysFor cid = [] := by
  simp only [edgeOutTysFor, consumers, List.mem_map, Prod.exists, not_exists, not_and] at hnot ⊢
  have aux : ∀ (edges : List (AbsId × List LeanDev.LLBC.DataTy)),
      (∀ a b, (a, b) ∈ edges → a ≠ cid) →
      (edges.find? (fun p => p.1 == cid)).elim [] Prod.snd = [] := by
    intro edges hne_all
    induction edges with
    | nil => rfl
    | cons hd tl ih =>
      rcases hd with ⟨c, ts⟩
      have hne : c ≠ cid := hne_all c ts List.mem_cons_self
      have hbeq : (c == cid) = Bool.false := beq_false_of_ne hne
      simp only [List.find?, hbeq]
      exact ih (fun a b hm => hne_all a b (List.mem_cons_of_mem _ hm))
  exact aux A.edgeOutTys hnot

theorem edgeOutTys_find?_append_of_not_mem (l₁ l₂ : List (AbsId × List LeanDev.LLBC.DataTy))
    {cid : AbsId} (hnot : cid ∉ l₁.map Prod.fst) :
    ((l₁ ++ l₂).find? (fun p => p.1 == cid)).elim [] Prod.snd =
      (l₂.find? (fun p => p.1 == cid)).elim [] Prod.snd := by
  induction l₁ with
  | nil => rfl
  | cons hd tl ih =>
    rcases hd with ⟨c, ts⟩
    have hne : c ≠ cid := fun h => hnot (by simp [h])
    simp only [List.cons_append, List.find?, beq_false_of_ne hne]
    exact ih (fun h => hnot (by simp [h]))

theorem childOutTys_eq_flatMap_edgeOutTysFor {A : RegionAbs} (hnodup : A.consumers.Nodup) :
    A.childOutTys = A.consumers.flatMap A.edgeOutTysFor := by
  simp only [childOutTys, consumers]
  have aux : ∀ (edges : List (AbsId × List LeanDev.LLBC.DataTy)),
      (edges.map Prod.fst).Nodup →
      edges.flatMap Prod.snd =
        (edges.map Prod.fst).flatMap (fun c => (edges.find? (fun p => p.1 == c)).elim [] Prod.snd) := by
    intro edges hn
    induction edges with
    | nil => rfl
    | cons hd tl ih =>
      rcases hd with ⟨c, ts⟩
      simp only [List.map_cons, List.nodup_cons, List.mem_map, Prod.exists] at hn
      simp only [List.flatMap_cons, List.map_cons, List.find?, beq_self_eq_true, Option.elim_some]
      congr 1
      rw [ih hn.2]
      have hcongr : ∀ (l : List AbsId),
          (∀ c' ∈ l, c' ∈ tl.map Prod.fst) →
          l.flatMap (fun x => (tl.find? (fun p => p.1 == x)).elim [] Prod.snd) =
          l.flatMap (fun x => (match c == x with | true => some (c, ts) | false => tl.find? (fun p => p.1 == x)).elim [] Prod.snd) := by
        intro l hl
        induction l with
        | nil => rfl
        | cons x xs ihl =>
          rcases List.mem_map.mp (hl x List.mem_cons_self) with ⟨⟨c'', ts''⟩, hm'', rfl⟩
          have hne : c ≠ c'' := fun h => hn.1 ⟨c'', ts'', hm'', h.symm⟩
          have hbeq : (c == c'') = Bool.false := beq_false_of_ne hne
          simp only [List.flatMap_cons, hbeq]
          congr 1
          exact ihl (fun y hy => hl y (List.mem_cons_of_mem _ hy))
      exact hcongr (tl.map Prod.fst) (fun _ h => h)
  exact aux A.edgeOutTys hnodup

end RegionAbs

/-! ## General Value, Loan, and RegionAbs Helpers -/

theorem Val.containsLoan_false_of_hasNoLoansOrBorrows {v : Val}
    (hv : v.hasNoLoansOrBorrows = Bool.true) (ℓ : Loan) :
    v.containsLoan ℓ = Bool.false := by
  induction v with
  | lit _ | rawPtr _ _ _ | bot _ | sym _ _ | ignored _ => rfl
  | left v _ ih | right v _ ih =>
    simp [Val.hasNoLoansOrBorrows] at hv
    exact ih hv
  | pair v₀ v₁ ih₀ ih₁ =>
    simp [Val.hasNoLoansOrBorrows] at hv
    simp [Val.containsLoan, ih₀ hv.1, ih₁ hv.2]
  | loanMut _ _ | borrowMut _ _ | loanShr _ _ | borrowShr _ _ | borrowRes _ _ | symB _ _ =>
    simp [Val.hasNoLoansOrBorrows] at hv

theorem Val.containsLoan_false_of_isPlainVal {v : Val}
    (h : v.isPlainVal = Bool.true) (ℓ : Loan) :
    v.containsLoan ℓ = Bool.false := by
  induction v with
  | lit _ | rawPtr _ _ _ | sym _ _ => rfl
  | left v _ ih | right v _ ih => exact ih h
  | pair v₀ v₁ ih₀ ih₁ =>
    simp only [Val.isPlainVal, Bool.and_eq_true] at h
    simp [Val.containsLoan, ih₀ h.1, ih₁ h.2]
  | bot _ | loanMut _ _ | borrowMut _ _ | loanShr _ _ | borrowShr _ _ | borrowRes _ _ | symB _ _ | ignored _ =>
    cases h

theorem Val.containsBorrowShrRes_imp_containsLoan {v : Val} {ℓ : Loan}
    (h : v.containsBorrowShrRes ℓ = Bool.true) :
    v.containsLoan ℓ = Bool.true := by
  induction v with
  | lit _ | rawPtr _ _ _ | bot _ | loanMut _ _ | sym _ _ | symB _ _ | ignored _ =>
    simp [Val.containsBorrowShrRes] at h
  | borrowShr ℓ' _ | borrowRes ℓ' _ =>
    simpa [Val.containsBorrowShrRes, Val.containsLoan] using h
  | left v _ ih | right v _ ih =>
    exact ih (by simpa [Val.containsBorrowShrRes] using h)
  | borrowMut ℓ' v ih | loanShr ℓ' v ih =>
    have hv := ih (by simpa [Val.containsBorrowShrRes] using h)
    simp [Val.containsLoan, hv]
  | pair v₀ v₁ ih₀ ih₁ =>
    simp only [Val.containsBorrowShrRes, Bool.or_eq_true] at h
    rcases h with h₀ | h₁
    · simp [Val.containsLoan, ih₀ h₀]
    · simp [Val.containsLoan, ih₁ h₁]

theorem Val.containsBorrowRes_imp_containsLoan {v : Val} {ℓ : Loan}
    (h : v.containsBorrowRes ℓ = Bool.true) :
    v.containsLoan ℓ = Bool.true :=
  Val.containsBorrowShrRes_imp_containsLoan (Val.containsBorrowShrRes_of_containsBorrowRes h)

theorem RegionAbs.containsLoan_of_containsBorrowRes {ℓ : Loan} {A : RegionAbs}
    (h : A.containsBorrowRes ℓ = Bool.true) :
    A.containsLoan ℓ = Bool.true := by
  simp only [RegionAbs.containsBorrowRes, List.any_eq_true] at h
  obtain ⟨v, hv, hbr⟩ := h
  simp only [RegionAbs.containsLoan, RegionAbs.containsValsLoan, Bool.or_eq_true, List.any_eq_true]
  exact Or.inl ⟨v, hv, Val.containsBorrowRes_imp_containsLoan hbr⟩

theorem Val.containsLoan_eq_four_or (v : Val) (ℓ : Loan) :
    v.containsLoan ℓ =
      (v.containsLoanShr ℓ || v.containsBorrowShrRes ℓ || v.containsLoanMut ℓ || v.containsBorrowMut ℓ) := by
  induction v with
  | lit _ | rawPtr _ _ _ | bot _ | sym _ _ | symB _ _ | ignored _ | loanMut _ _ | borrowShr _ _ | borrowRes _ _ =>
    simp [Val.containsLoan, Val.containsLoanShr, Val.containsBorrowShrRes,
      Val.containsLoanMut, Val.containsBorrowMut]
  | left _ _ ih | right _ _ ih =>
    simpa [Val.containsLoan, Val.containsLoanShr, Val.containsBorrowShrRes,
      Val.containsLoanMut, Val.containsBorrowMut] using ih
  | borrowMut ℓ' v ih =>
    simp only [Val.containsLoan, Val.containsLoanShr, Val.containsBorrowShrRes,
      Val.containsLoanMut, Val.containsBorrowMut, ih]
    cases (ℓ == ℓ') <;> cases v.containsLoanShr ℓ <;> cases v.containsBorrowShrRes ℓ <;>
      cases v.containsLoanMut ℓ <;> cases v.containsBorrowMut ℓ <;> rfl
  | loanShr ℓ' v ih =>
    simp only [Val.containsLoan, Val.containsLoanShr, Val.containsBorrowShrRes,
      Val.containsLoanMut, Val.containsBorrowMut, ih]
    cases (ℓ == ℓ') <;> cases v.containsLoanShr ℓ <;> cases v.containsBorrowShrRes ℓ <;>
      cases v.containsLoanMut ℓ <;> cases v.containsBorrowMut ℓ <;> rfl
  | pair v₀ v₁ ih₀ ih₁ =>
    simp only [Val.containsLoan, Val.containsLoanShr, Val.containsBorrowShrRes,
      Val.containsLoanMut, Val.containsBorrowMut, ih₀, ih₁]
    cases v₀.containsLoanShr ℓ <;> cases v₀.containsBorrowShrRes ℓ <;>
      cases v₀.containsLoanMut ℓ <;> cases v₀.containsBorrowMut ℓ <;>
      cases v₁.containsLoanShr ℓ <;> cases v₁.containsBorrowShrRes ℓ <;>
      cases v₁.containsLoanMut ℓ <;> cases v₁.containsBorrowMut ℓ <;> rfl

theorem Val.containsLoan_iff_four {v : Val} {ℓ : Loan} :
    v.containsLoan ℓ = Bool.true ↔
      v.containsLoanShr ℓ = Bool.true ∨
      v.containsBorrowShrRes ℓ = Bool.true ∨
      v.containsLoanMut ℓ = Bool.true ∨
      v.containsBorrowMut ℓ = Bool.true := by
  rw [Val.containsLoan_eq_four_or]
  simp only [Bool.or_eq_true, or_assoc]

theorem Val.substLoan_containsLoanShr_imp {v : Val} {ℓ_new ℓ_old ℓ : Loan}
    (hc : (v.substLoan ℓ_new ℓ_old).containsLoanShr ℓ = Bool.true) :
    (ℓ = ℓ_new ∧ v.containsLoanShr ℓ_old = Bool.true) ∨ (ℓ ≠ ℓ_old ∧ v.containsLoanShr ℓ = Bool.true) := by
  induction v with
  | lit _ | rawPtr _ _ _ | bot _ | loanMut _ _ | borrowShr _ _ | borrowRes _ _ | sym _ _ | symB _ _ | ignored _ =>
    simp [Val.substLoan, Val.containsLoanShr] at hc
  | left _ _ ih | right _ _ ih | borrowMut _ _ ih =>
    simpa [Val.substLoan, Val.containsLoanShr] using ih hc
  | pair v₀ v₁ ih₀ ih₁ =>
    simp only [Val.substLoan, Val.containsLoanShr, Bool.or_eq_true] at hc
    rcases hc with h₀ | h₁
    · rcases ih₀ h₀ with ⟨rfl, h⟩ | ⟨hne, h⟩
      · exact Or.inl ⟨rfl, by simp [Val.containsLoanShr, h]⟩
      · exact Or.inr ⟨hne, by simp [Val.containsLoanShr, h]⟩
    · rcases ih₁ h₁ with ⟨rfl, h⟩ | ⟨hne, h⟩
      · exact Or.inl ⟨rfl, by simp [Val.containsLoanShr, h]⟩
      · exact Or.inr ⟨hne, by simp [Val.containsLoanShr, h]⟩
  | loanShr ℓ' v ih =>
    simp only [Val.substLoan, Val.containsLoanShr, Bool.or_eq_true] at hc
    rcases hc with hhead | htail
    · by_cases heq : ℓ' = ℓ_old
      · subst heq; simp only [beq_self_eq_true, ↓reduceIte, beq_iff_eq] at hhead
        exact Or.inl ⟨hhead, by simp [Val.containsLoanShr]⟩
      · have hfalse : (ℓ' == ℓ_old) = Bool.false := beq_false_of_ne heq
        simp only [hfalse, Bool.false_eq_true, ↓reduceIte, beq_iff_eq] at hhead
        subst hhead
        exact Or.inr ⟨heq, by simp [Val.containsLoanShr]⟩
    · rcases ih htail with ⟨rfl, h⟩ | ⟨hne, h⟩
      · exact Or.inl ⟨rfl, by simp [Val.containsLoanShr, h]⟩
      · exact Or.inr ⟨hne, by simp [Val.containsLoanShr, h]⟩

theorem Val.substLoan_containsLoanMut_imp {v : Val} {ℓ_new ℓ_old ℓ : Loan}
    (hc : (v.substLoan ℓ_new ℓ_old).containsLoanMut ℓ = Bool.true) :
    (ℓ = ℓ_new ∧ v.containsLoanMut ℓ_old = Bool.true) ∨ (ℓ ≠ ℓ_old ∧ v.containsLoanMut ℓ = Bool.true) := by
  induction v with
  | lit _ | rawPtr _ _ _ | bot _ | borrowShr _ _ | borrowRes _ _ | sym _ _ | symB _ _ | ignored _ =>
    simp [Val.substLoan, Val.containsLoanMut] at hc
  | loanMut ℓ' _ =>
    simp only [Val.substLoan, Val.containsLoanMut] at hc
    by_cases heq : ℓ' = ℓ_old
    · subst heq; simp only [beq_self_eq_true, ↓reduceIte, beq_iff_eq] at hc
      exact Or.inl ⟨hc, by simp [Val.containsLoanMut]⟩
    · have hfalse : (ℓ' == ℓ_old) = Bool.false := beq_false_of_ne heq
      simp only [hfalse, Bool.false_eq_true, ↓reduceIte, beq_iff_eq] at hc
      subst hc; exact Or.inr ⟨heq, by simp [Val.containsLoanMut]⟩
  | left _ _ ih | right _ _ ih | borrowMut _ _ ih | loanShr _ _ ih =>
    simpa [Val.substLoan, Val.containsLoanMut] using ih hc
  | pair v₀ v₁ ih₀ ih₁ =>
    simp only [Val.substLoan, Val.containsLoanMut, Bool.or_eq_true] at hc
    rcases hc with h₀ | h₁
    · rcases ih₀ h₀ with ⟨rfl, h⟩ | ⟨hne, h⟩
      · exact Or.inl ⟨rfl, by simp [Val.containsLoanMut, h]⟩
      · exact Or.inr ⟨hne, by simp [Val.containsLoanMut, h]⟩
    · rcases ih₁ h₁ with ⟨rfl, h⟩ | ⟨hne, h⟩
      · exact Or.inl ⟨rfl, by simp [Val.containsLoanMut, h]⟩
      · exact Or.inr ⟨hne, by simp [Val.containsLoanMut, h]⟩

theorem Val.substLoan_containsBorrowMut_imp {v : Val} {ℓ_new ℓ_old ℓ : Loan}
    (hc : (v.substLoan ℓ_new ℓ_old).containsBorrowMut ℓ = Bool.true) :
    (ℓ = ℓ_new ∧ v.containsBorrowMut ℓ_old = Bool.true) ∨ (ℓ ≠ ℓ_old ∧ v.containsBorrowMut ℓ = Bool.true) := by
  induction v with
  | lit _ | rawPtr _ _ _ | bot _ | loanMut _ _ | borrowShr _ _ | borrowRes _ _ | sym _ _ | symB _ _ | ignored _ =>
    simp [Val.substLoan, Val.containsBorrowMut] at hc
  | left _ _ ih | right _ _ ih | loanShr _ _ ih =>
    simpa [Val.substLoan, Val.containsBorrowMut] using ih hc
  | pair v₀ v₁ ih₀ ih₁ =>
    simp only [Val.substLoan, Val.containsBorrowMut, Bool.or_eq_true] at hc
    rcases hc with h₀ | h₁
    · rcases ih₀ h₀ with ⟨rfl, h⟩ | ⟨hne, h⟩
      · exact Or.inl ⟨rfl, by simp [Val.containsBorrowMut, h]⟩
      · exact Or.inr ⟨hne, by simp [Val.containsBorrowMut, h]⟩
    · rcases ih₁ h₁ with ⟨rfl, h⟩ | ⟨hne, h⟩
      · exact Or.inl ⟨rfl, by simp [Val.containsBorrowMut, h]⟩
      · exact Or.inr ⟨hne, by simp [Val.containsBorrowMut, h]⟩
  | borrowMut ℓ' v ih =>
    simp only [Val.substLoan, Val.containsBorrowMut, Bool.or_eq_true] at hc
    rcases hc with hhead | htail
    · by_cases heq : ℓ' = ℓ_old
      · subst heq; simp only [beq_self_eq_true, ↓reduceIte, beq_iff_eq] at hhead
        exact Or.inl ⟨hhead, by simp [Val.containsBorrowMut]⟩
      · have hfalse : (ℓ' == ℓ_old) = Bool.false := beq_false_of_ne heq
        simp only [hfalse, Bool.false_eq_true, ↓reduceIte, beq_iff_eq] at hhead
        subst hhead; exact Or.inr ⟨heq, by simp [Val.containsBorrowMut]⟩
    · rcases ih htail with ⟨rfl, h⟩ | ⟨hne, h⟩
      · exact Or.inl ⟨rfl, by simp [Val.containsBorrowMut, h]⟩
      · exact Or.inr ⟨hne, by simp [Val.containsBorrowMut, h]⟩

end LeanDev.LLBCSharp
