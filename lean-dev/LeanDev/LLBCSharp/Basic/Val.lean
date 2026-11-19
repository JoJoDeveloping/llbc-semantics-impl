/-
  Runtime and Symbolic Values (`Val`) and Region Abstractions (`RegionAbs`) for LLBC, LLBC+, and LLBC#
  (Figure 35 of arXiv:2404.02680).
-/
import LeanDev.LLBCSharp.Basic.Syntax

namespace LeanDev.LLBCSharp

/-- Runtime and symbolic values (`v` in Figure 35 of arXiv:2404.02680):
    - Concrete LLBC constructs: `lit`, `left`, `right`, `pair`, `bot`, `loanMut`, `borrowMut`,
      `loanShr`, `borrowShr`, `borrowRes`
    - Symbolic value: `sym σ τ` (`σ : τ`)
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
  | ignored (τ : Ty := .int)
  deriving DecidableEq, Repr, Inhabited

@[match_pattern] abbrev Val.true : Val := .lit (.bool Bool.true)
@[match_pattern] abbrev Val.false : Val := .lit (.bool Bool.false)
@[match_pattern] abbrev Val.unit : Val := .lit .unit
@[match_pattern] abbrev Val.int (n : Int) : Val := .lit (.int n)

namespace Val

/-- Size of a runtime or symbolic value in low-level `PL` memory cells (`sizeof` in Figure 31 of arXiv:2404.02680). -/
def sizeof : Val → Nat
  | .lit _ | .rawPtr _ _ _ | .borrowMut _ _ | .borrowShr _ _ | .borrowRes _ _ => 1
  | .bot τ | .loanMut _ τ | .sym _ τ | .ignored τ => τ.sizeof
  | .pair v₀ v₁ => v₀.sizeof + v₁.sizeof
  | .left v τ₁ => 1 + max v.sizeof τ₁.sizeof
  | .right v τ₀ => 1 + max τ₀.sizeof v.sizeof
  | .loanShr _ v => v.sizeof

theorem sizeof_pos (v : Val) : 1 ≤ v.sizeof := by
  induction v with
  | lit _ | rawPtr _ _ _ | borrowMut _ _ | borrowShr _ _ | borrowRes _ _ => simp [sizeof]
  | bot τ | loanMut _ τ | sym _ τ | ignored τ => exact τ.sizeof_pos
  | pair v₀ v₁ ih₀ ih₁ => simp only [sizeof]; omega
  | left v τ₁ _ | right v τ₀ _ => simp only [sizeof]; omega
  | loanShr _ v ih => exact ih

/-- Pure concrete LLBC value: contains no symbolic values `sym` and no `ignored` placeholders `_`. -/
def isConcrete : Val → Bool
  | .lit _ | .rawPtr _ _ _ | .bot _ | .loanMut _ _ | .borrowShr _ _ | .borrowRes _ _ => Bool.true
  | .left v _ | .right v _ | .borrowMut _ v | .loanShr _ v => v.isConcrete
  | .pair v₀ v₁ => v₀.isConcrete && v₁.isConcrete
  | .sym _ _ | .ignored _ => Bool.false

/-- Environment value: contains no `ignored` placeholder `_` (which only occurs in abstractions). -/
def isEnvVal : Val → Bool
  | .lit _ | .rawPtr _ _ _ | .bot _ | .loanMut _ _ | .borrowShr _ _ | .borrowRes _ _ | .sym _ _ => Bool.true
  | .left v _ | .right v _ | .borrowMut _ v | .loanShr _ v => v.isEnvVal
  | .pair v₀ v₁ => v₀.isEnvVal && v₁.isEnvVal
  | .ignored _ => Bool.false

/-- `⊥, loan^{s,m}, borrow^r ∉ v`: condition for `E-Move` and `E-MutBorrow`. -/
def canTakeMutBor : Val → Bool
  | .bot _ | .loanMut _ _ | .loanShr _ _ | .borrowRes _ _ | .ignored _ => Bool.false
  | .lit _ | .rawPtr _ _ _ | .borrowShr _ _ | .sym _ _ => Bool.true
  | .left v _ | .right v _ | .borrowMut _ v => v.canTakeMutBor
  | .pair v₀ v₁ => v₀.canTakeMutBor && v₁.canTakeMutBor

/-- Alias for `canTakeMutBor` used in `E-Move`. -/
abbrev canMove : Val → Bool := canTakeMutBor

/-- `⊥, loan^{s,m}, ignored ∉ v`: condition for rvalue/stack values (`AssignWrite` / `AssignSwapVar`). -/
def canBeRval : Val → Bool
  | .bot _ | .loanMut _ _ | .loanShr _ _ | .ignored _ => Bool.false
  | .lit _ | .rawPtr _ _ _ | .borrowShr _ _ | .borrowRes _ _ | .sym _ _ => Bool.true
  | .left v _ | .right v _ | .borrowMut _ v => v.canBeRval
  | .pair v₀ v₁ => v₀.canBeRval && v₁.canBeRval

/-- `⊥, loan^m, borrow^r ∉ v`: condition for `E-SharedBorrow` and `E-ReservedBorrow`. -/
def canTakeImmBor : Val → Bool
  | .bot _ | .loanMut _ _ | .borrowRes _ _ | .ignored _ => Bool.false
  | .lit _ | .rawPtr _ _ _ | .borrowShr _ _ | .sym _ _ => Bool.true
  | .left v _ | .right v _ | .borrowMut _ v | .loanShr _ v => v.canTakeImmBor
  | .pair v₀ v₁ => v₀.canTakeImmBor && v₁.canTakeImmBor

/-- `loan^{s,m}, borrow^r ∉ v`: condition for `Reorg-End-MutBorrow` and `Reorg-Activate-Reserved`. -/
def canEndMutBor : Val → Bool
  | .loanMut _ _ | .loanShr _ _ | .borrowRes _ _ | .ignored _ => Bool.false
  | .lit _ | .rawPtr _ _ _ | .bot _ | .borrowShr _ _ | .sym _ _ => Bool.true
  | .left v _ | .right v _ | .borrowMut _ v => v.canEndMutBor
  | .pair v₀ v₁ => v₀.canEndMutBor && v₁.canEndMutBor

/-- Whether `v` has an outer `loan^{s,m}` (a loan not nested under `borrow^m`),
    used in `E-Assign` and `Le-MoveValue`. -/
def hasOuterLoan : Val → Bool
  | .loanMut _ _ | .loanShr _ _ => Bool.true
  | .left v _ | .right v _ => v.hasOuterLoan
  | .pair v₀ v₁ => v₀.hasOuterLoan || v₁.hasOuterLoan
  | .lit _ | .rawPtr _ _ _ | .bot _ | .borrowMut _ _ | .borrowShr _ _ | .borrowRes _ _ | .sym _ _ | .ignored _ => Bool.false

/-- Condition for overwriting `v_p` in `E-Assign` (`¬ v_p.hasOuterLoan`). -/
def canOverwriteInAssign (v : Val) : Bool :=
  !v.hasOuterLoan

/-- `no borrows, loans ∈ v` (used in `Reorg-End-Abstraction`, `ToAbs-Empty`, `Le-Abs-ClearValue`). -/
def hasNoLoansOrBorrows : Val → Bool
  | .lit _ | .rawPtr _ _ _ | .bot _ | .sym _ _ | .ignored _ => Bool.true
  | .left v _ | .right v _ => v.hasNoLoansOrBorrows
  | .pair v₀ v₁ => v₀.hasNoLoansOrBorrows && v₁.hasNoLoansOrBorrows
  | .loanMut _ _ | .borrowMut _ _ | .loanShr _ _ | .borrowShr _ _ | .borrowRes _ _ => Bool.false

/-- `no borrows ∈ v` (used in `ProjInput-Mut`, Figure 41). -/
def hasNoBorrows : Val → Bool
  | .lit _ | .rawPtr _ _ _ | .bot _ | .loanMut _ _ | .sym _ _ | .ignored _ => Bool.true
  | .left v _ | .right v _ | .loanShr _ v => v.hasNoBorrows
  | .pair v₀ v₁ => v₀.hasNoBorrows && v₁.hasNoBorrows
  | .borrowMut _ _ | .borrowShr _ _ | .borrowRes _ _ => Bool.false

/-- `no borrows, ⊥, ignored ∈ v` (used in `ToAbs-MutBorrow`, Figure 38). -/
def hasNoBorrowsOrBot : Val → Bool
  | .lit _ | .rawPtr _ _ _ | .loanMut _ _ | .sym _ _ => Bool.true
  | .left v _ | .right v _ | .loanShr _ v => v.hasNoBorrowsOrBot
  | .pair v₀ v₁ => v₀.hasNoBorrowsOrBot && v₁.hasNoBorrowsOrBot
  | .bot _ | .borrowMut _ _ | .borrowShr _ _ | .borrowRes _ _ | .ignored _ => Bool.false

/-- `borrow^{s,m,r}, loan^{s,m}, ⊥ ∉ v` (used in `Le-ToSymbolic`, `Le-Reborrow-SharedLoan`,
    `Le-Reborrow-SharedBorrow`, Figures 8 & 37). -/
def isPlainVal : Val → Bool
  | .lit _ | .rawPtr _ _ _ | .sym _ _ => Bool.true
  | .left v _ | .right v _ => v.isPlainVal
  | .pair v₀ v₁ => v₀.isPlainVal && v₁.isPlainVal
  | .bot _ | .loanMut _ _ | .borrowMut _ _ | .loanShr _ _ | .borrowShr _ _ | .borrowRes _ _ | .ignored _ => Bool.false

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

theorem isPlainVal_of_isPlainOrIgnored_of_isEnvVal {v : Val}
    (h : v.isPlainOrIgnored = Bool.true) (henv : v.isEnvVal = Bool.true) :
    v.isPlainVal = Bool.true := by
  cases v with
  | ignored _ => simp [isEnvVal] at henv
  | _ => exact h

/-- Extract the outermost shared loan identifier, if `v` is a `.loanShr`. -/
def outerLoanShr? : Val → Option Loan
  | .loanShr ℓ _ => some ℓ
  | _ => none

/-- Whether `v` contains no directly stacked shared loans `loan^s ℓ₁ (loan^s ℓ₂ w)`.
    Nested loans separated by constructors (e.g. `loan^s ℓ₁ (pair (loan^s ℓ₂ w) …)`) are permitted. -/
def noStackedLoanShr : Val → Bool
  | .lit _ | .rawPtr _ _ _ | .bot _ | .loanMut _ _ | .borrowShr _ _ | .borrowRes _ _ | .sym _ _ | .ignored _ => Bool.true
  | .left v _ | .right v _ | .borrowMut _ v => v.noStackedLoanShr
  | .pair v₀ v₁ => v₀.noStackedLoanShr && v₁.noStackedLoanShr
  | .loanShr _ v => v.outerLoanShr?.isNone && v.noStackedLoanShr

theorem outerLoanShr?_eq_none_iff {v : Val} :
    v.outerLoanShr? = none ↔ ∀ ℓ w, v ≠ .loanShr ℓ w := by
  cases v <;> simp [outerLoanShr?]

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
  | .bot τ | .loanMut _ τ | .sym _ τ | .ignored τ => τ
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
  | bot _ | loanMut _ _ | sym _ _ | ignored _ | borrowMut _ _ | borrowShr _ _ | borrowRes _ _ => rfl
  | loanShr _ _ ih => exact ih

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
  | bot _ | loanMut _ _ | borrowMut _ _ | loanShr _ _ | borrowShr _ _ | borrowRes _ _ | ignored _ =>
    simp [hasPlainTy, isPlainVal]

theorem isPlainVal_of_hasPlainTy {v : Val} {τ : Ty} (h : v.hasPlainTy τ = Bool.true) :
    v.isPlainVal = Bool.true :=
  (hasPlainTy_iff.mp h).1

theorem ty_eq_of_hasPlainTy {v : Val} {τ : Ty} (h : v.hasPlainTy τ = Bool.true) :
    v.ty = τ :=
  (hasPlainTy_iff.mp h).2

/-- `no symbolic values, borrows, loans ∈ v` (used in `Le-AnonValue`, Figure 37). -/
def isAnonClearable : Val → Bool
  | .lit _ | .rawPtr _ _ _ | .bot _ => Bool.true
  | .left v _ | .right v _ => v.isAnonClearable
  | .pair v₀ v₁ => v₀.isAnonClearable && v₁.isAnonClearable
  | .loanMut _ _ | .borrowMut _ _ | .loanShr _ _ | .borrowShr _ _ | .borrowRes _ _ | .sym _ _ | .ignored _ => Bool.false

/-- Whether loan identifier `ℓ` appears anywhere in `v`. -/
def containsLoan (ℓ : Loan) : Val → Bool
  | .lit _ | .rawPtr _ _ _ | .bot _ | .sym _ _ | .ignored _ => Bool.false
  | .loanMut ℓ' _ | .borrowShr ℓ' _ | .borrowRes ℓ' _ => ℓ == ℓ'
  | .borrowMut ℓ' v | .loanShr ℓ' v => (ℓ == ℓ') || v.containsLoan ℓ
  | .left v _ | .right v _ => v.containsLoan ℓ
  | .pair v₀ v₁ => v₀.containsLoan ℓ || v₁.containsLoan ℓ

/-- Whether `borrow^s ℓ` or `borrow^r ℓ` appears anywhere in `v`. -/
def containsBorrowShrRes (ℓ : Loan) : Val → Bool
  | .borrowShr ℓ' _ | .borrowRes ℓ' _ => ℓ == ℓ'
  | .lit _ | .rawPtr _ _ _ | .bot _ | .loanMut _ _ | .sym _ _ | .ignored _ => Bool.false
  | .left v _ | .right v _ | .borrowMut _ v | .loanShr _ v => v.containsBorrowShrRes ℓ
  | .pair v₀ v₁ => v₀.containsBorrowShrRes ℓ || v₁.containsBorrowShrRes ℓ

/-- Whether `loan^s ℓ _` appears anywhere in `v`. -/
def containsLoanShr (ℓ : Loan) : Val → Bool
  | .loanShr ℓ' v => (ℓ == ℓ') || v.containsLoanShr ℓ
  | .lit _ | .rawPtr _ _ _ | .bot _ | .loanMut _ _ | .borrowShr _ _ | .borrowRes _ _ | .sym _ _ | .ignored _ => Bool.false
  | .left v _ | .right v _ | .borrowMut _ v => v.containsLoanShr ℓ
  | .pair v₀ v₁ => v₀.containsLoanShr ℓ || v₁.containsLoanShr ℓ

theorem containsLoan_of_containsLoanShr {v : Val} {ℓ : Loan}
    (h : v.containsLoanShr ℓ = Bool.true) : v.containsLoan ℓ = Bool.true := by
  induction v with
  | loanShr ℓ' v ih =>
    simp only [containsLoanShr, Bool.or_eq_true] at h
    simp only [containsLoan, Bool.or_eq_true]
    exact h.imp id ih
  | lit _ | rawPtr _ _ _ | bot _ | loanMut _ _ | borrowShr _ _ | borrowRes _ _ | sym _ _ | ignored _ =>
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
  | .lit _ | .rawPtr _ _ _ | .bot _ | .borrowShr _ _ | .borrowRes _ _ | .sym _ _ | .ignored _ => Bool.false
  | .left v _ | .right v _ | .borrowMut _ v | .loanShr _ v => v.containsLoanMut ℓ
  | .pair v₀ v₁ => v₀.containsLoanMut ℓ || v₁.containsLoanMut ℓ

theorem containsLoan_of_containsLoanMut {v : Val} {ℓ : Loan}
    (h : v.containsLoanMut ℓ = Bool.true) : v.containsLoan ℓ = Bool.true := by
  induction v with
  | loanMut ℓ' _ => exact h
  | lit _ | rawPtr _ _ _ | bot _ | borrowShr _ _ | borrowRes _ _ | sym _ _ | ignored _ =>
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
  | .lit _ | .rawPtr _ _ _ | .bot _ | .loanMut _ _ | .borrowShr _ _ | .borrowRes _ _ | .sym _ _ | .ignored _ => Bool.false
  | .left v _ | .right v _ | .loanShr _ v => v.containsBorrowMut ℓ
  | .pair v₀ v₁ => v₀.containsBorrowMut ℓ || v₁.containsBorrowMut ℓ

theorem containsLoan_of_containsBorrowMut {v : Val} {ℓ : Loan}
    (h : v.containsBorrowMut ℓ = Bool.true) : v.containsLoan ℓ = Bool.true := by
  induction v with
  | borrowMut ℓ' v ih =>
    simp only [containsBorrowMut, Bool.or_eq_true] at h
    simp only [containsLoan, Bool.or_eq_true]
    exact h.imp id ih
  | lit _ | rawPtr _ _ _ | bot _ | loanMut _ _ | borrowShr _ _ | borrowRes _ _ | sym _ _ | ignored _ =>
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
  | .lit _ | .rawPtr _ _ _ | .bot _ | .loanMut _ _ | .borrowShr _ _ | .borrowRes _ _ | .sym _ _ | .ignored _ => 0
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
  | lit _ | rawPtr _ _ _ | bot _ | loanMut _ _ | borrowShr _ _ | borrowRes _ _ | sym _ _ | ignored _ =>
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
  | .lit _ | .rawPtr _ _ _ | .bot _ | .loanMut _ _ | .borrowShr _ _ | .borrowRes _ _ | .sym _ _ | .ignored _ => []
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
  | lit _ | rawPtr _ _ _ | bot _ | loanMut _ _ | borrowShr _ _ | borrowRes _ _ | sym _ _ | ignored _ =>
    simp [allLoansShr, containsLoanShr]
  | left _ _ ih | right _ _ ih | borrowMut _ _ ih =>
    exact ih
  | pair v₀ v₁ ih₀ ih₁ =>
    simp only [allLoansShr, containsLoanShr, List.mem_append, Bool.or_eq_true, ih₀, ih₁]

/-- Whether symbolic value identifier `σ` appears anywhere in `v`. -/
def containsSym (σ : SymId) : Val → Bool
  | .sym σ' _ => σ == σ'
  | .lit _ | .rawPtr _ _ _ | .bot _ | .loanMut _ _ | .borrowShr _ _ | .borrowRes _ _ | .ignored _ => Bool.false
  | .left v _ | .right v _ | .borrowMut _ v | .loanShr _ v => v.containsSym σ
  | .pair v₀ v₁ => v₀.containsSym σ || v₁.containsSym σ

theorem containsSym_eq_false_of_isConcrete {v : Val} (hv : v.isConcrete = Bool.true) (σ : SymId) :
    v.containsSym σ = Bool.false := by
  induction v <;> simp_all [isConcrete, containsSym]

/-- All symbolic value identifiers occurring anywhere in `v`. -/
def allSyms : Val → List SymId
  | .sym σ _ => [σ]
  | .lit _ | .rawPtr _ _ _ | .bot _ | .loanMut _ _ | .borrowShr _ _ | .borrowRes _ _ | .ignored _ => []
  | .left v _ | .right v _ | .borrowMut _ v | .loanShr _ v => v.allSyms
  | .pair v₀ v₁ => v₀.allSyms ++ v₁.allSyms

theorem mem_allSyms_of_containsSym {v : Val} {σ : SymId}
    (h : v.containsSym σ = Bool.true) : σ ∈ v.allSyms := by
  induction v with
  | sym σ' _ =>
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
  | lit _ | rawPtr _ _ _ | bot _ | loanMut _ _ | borrowShr _ _ | borrowRes _ _ | sym _ _ | ignored _ => rfl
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
  | sym σ' τ =>
    simp only [substSym]
    split
    · rename_i h
      simp only [Bool.and_eq_true, beq_iff_eq] at h
      exact h.2
    · rfl
  | _ => simp_all [substSym, sizeof]

end Val

/-- A region abstraction `A_id(regions) { vals }` (Figure 35 of arXiv:2404.02680). -/
structure RegionAbs where
  absId : AbsId
  regions : List RegionVar := []
  vals : List Val
  deriving DecidableEq, Repr, Inhabited

namespace RegionAbs

/-- Whether loan identifier `ℓ` appears in any value of `A`. -/
def containsLoan (ℓ : Loan) (A : RegionAbs) : Bool :=
  A.vals.any (fun v => v.containsLoan ℓ)

/-- Whether `borrow^{s,r} ℓ` appears in any value of `A`. -/
def containsBorrowShrRes (ℓ : Loan) (A : RegionAbs) : Bool :=
  A.vals.any (fun v => v.containsBorrowShrRes ℓ)

/-- Whether `loan^s ℓ _` appears in any value of `A`. -/
def containsLoanShr (ℓ : Loan) (A : RegionAbs) : Bool :=
  A.vals.any (fun v => v.containsLoanShr ℓ)

theorem containsLoan_of_containsLoanShr {ℓ : Loan} {A : RegionAbs}
    (h : A.containsLoanShr ℓ = Bool.true) : A.containsLoan ℓ = Bool.true := by
  simp only [containsLoanShr, List.any_eq_true] at h
  obtain ⟨v, hv, hls⟩ := h
  simp only [containsLoan, List.any_eq_true]
  exact ⟨v, hv, Val.containsLoan_of_containsLoanShr hls⟩

/-- Whether `loan^m ℓ _` appears in any value of `A`. -/
def containsLoanMut (ℓ : Loan) (A : RegionAbs) : Bool :=
  A.vals.any (fun v => v.containsLoanMut ℓ)

theorem containsLoan_of_containsLoanMut {ℓ : Loan} {A : RegionAbs}
    (h : A.containsLoanMut ℓ = Bool.true) : A.containsLoan ℓ = Bool.true := by
  simp only [containsLoanMut, List.any_eq_true] at h
  obtain ⟨v, hv, hlm⟩ := h
  simp only [containsLoan, List.any_eq_true]
  exact ⟨v, hv, Val.containsLoan_of_containsLoanMut hlm⟩

/-- Whether `borrow^m ℓ _` appears in any value of `A`. -/
def containsBorrowMut (ℓ : Loan) (A : RegionAbs) : Bool :=
  A.vals.any (fun v => v.containsBorrowMut ℓ)

theorem containsLoan_of_containsBorrowMut {ℓ : Loan} {A : RegionAbs}
    (h : A.containsBorrowMut ℓ = Bool.true) : A.containsLoan ℓ = Bool.true := by
  simp only [containsBorrowMut, List.any_eq_true] at h
  obtain ⟨v, hv, hbm⟩ := h
  simp only [containsLoan, List.any_eq_true]
  exact ⟨v, hv, Val.containsLoan_of_containsBorrowMut hbm⟩

/-- Number of occurrences of `borrow^m ℓ _` across all values of `A`. -/
def countBorrowMut (ℓ : Loan) (A : RegionAbs) : Nat :=
  (A.vals.map (Val.countBorrowMut ℓ)).sum

theorem containsBorrowMut_iff_countBorrowMut_pos {ℓ : Loan} {A : RegionAbs} :
    A.containsBorrowMut ℓ = Bool.true ↔ 1 ≤ A.countBorrowMut ℓ := by
  rcases A with ⟨absId, regions, vals⟩
  simp only [containsBorrowMut, countBorrowMut]
  induction vals with
  | nil => simp
  | cons v vs ih =>
    simp only [List.any_cons, List.map_cons, List.sum_cons, Bool.or_eq_true,
      Val.containsBorrowMut_iff_countBorrowMut_pos, ih]
    omega

/-- Whether symbolic value `σ` appears in any value of `A`. -/
def containsSym (σ : SymId) (A : RegionAbs) : Bool :=
  A.vals.any (fun v => v.containsSym σ)

/-- Substitute loan identifier `ℓ_new` for `ℓ_old` in `A`. -/
def substLoan (ℓ_new ℓ_old : Loan) (A : RegionAbs) : RegionAbs :=
  { A with vals := A.vals.map (Val.substLoan ℓ_new ℓ_old) }

/-- Substitute value `w` for symbolic value `σ` in `A`. -/
def substSym (σ : SymId) (w : Val) (A : RegionAbs) : RegionAbs :=
  { A with vals := A.vals.map (Val.substSym σ w) }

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
  | loanMut _ _ | borrowMut _ _ | loanShr _ _ | borrowShr _ _ | borrowRes _ _ =>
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
  | bot _ | loanMut _ _ | borrowMut _ _ | loanShr _ _ | borrowShr _ _ | borrowRes _ _ | ignored _ =>
    cases h

theorem Val.containsBorrowShrRes_imp_containsLoan {v : Val} {ℓ : Loan}
    (h : v.containsBorrowShrRes ℓ = Bool.true) :
    v.containsLoan ℓ = Bool.true := by
  induction v with
  | lit _ | rawPtr _ _ _ | bot _ | loanMut _ _ | sym _ _ | ignored _ =>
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

theorem Val.containsLoan_eq_four_or (v : Val) (ℓ : Loan) :
    v.containsLoan ℓ =
      (v.containsLoanShr ℓ || v.containsBorrowShrRes ℓ || v.containsLoanMut ℓ || v.containsBorrowMut ℓ) := by
  induction v with
  | lit _ | rawPtr _ _ _ | bot _ | sym _ _ | ignored _ | loanMut _ _ | borrowShr _ _ | borrowRes _ _ =>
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
  | lit _ | rawPtr _ _ _ | bot _ | loanMut _ _ | borrowShr _ _ | borrowRes _ _ | sym _ _ | ignored _ =>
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
  | lit _ | rawPtr _ _ _ | bot _ | borrowShr _ _ | borrowRes _ _ | sym _ _ | ignored _ =>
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
  | lit _ | rawPtr _ _ _ | bot _ | loanMut _ _ | borrowShr _ _ | borrowRes _ _ | sym _ _ | ignored _ =>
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

/-- Maximum loan identifier occurring anywhere in a value `v` (or `0` if none). -/
def Val.maxLoan : Val → Nat
  | .lit _ | .rawPtr _ _ _ | .bot _ | .sym _ _ | .ignored _ => 0
  | .left v _ | .right v _ => v.maxLoan
  | .pair v₀ v₁ => max v₀.maxLoan v₁.maxLoan
  | .loanMut ℓ _ | .borrowShr ℓ _ | .borrowRes ℓ _ => ℓ
  | .borrowMut ℓ v | .loanShr ℓ v => max ℓ v.maxLoan

theorem Val.containsLoan_false_of_maxLoan_lt {v : Val} {ℓ₀ : Loan}
    (h : v.maxLoan < ℓ₀) :
    v.containsLoan ℓ₀ = Bool.false := by
  induction v with
  | lit _ | rawPtr _ _ _ | bot _ | sym _ _ | ignored _ => rfl
  | left v _ ih | right v _ ih => exact ih h
  | pair v₀ v₁ ih₀ ih₁ =>
    simp only [Val.maxLoan, Nat.max_lt] at h
    simp [Val.containsLoan, ih₀ h.1, ih₁ h.2]
  | loanMut ℓ _ | borrowShr ℓ _ | borrowRes ℓ _ =>
    simp only [Val.maxLoan] at h
    exact beq_false_of_ne (Nat.ne_of_gt h)
  | borrowMut ℓ v ih | loanShr ℓ v ih =>
    simp only [Val.maxLoan, Nat.max_lt] at h
    have hne : (ℓ₀ == ℓ) = Bool.false := beq_false_of_ne (Nat.ne_of_gt h.1)
    simp [Val.containsLoan, hne, ih h.2]

theorem Val.le_maxLoan_of_containsLoan {v : Val} {ℓ : Loan}
    (h : v.containsLoan ℓ = Bool.true) :
    ℓ ≤ v.maxLoan := by
  cases hle : Nat.decLe ℓ v.maxLoan with
  | isTrue hle' => exact hle'
  | isFalse hgt =>
    have hlt : v.maxLoan < ℓ := Nat.lt_of_not_le hgt
    rw [Val.containsLoan_false_of_maxLoan_lt hlt] at h
    contradiction

/-- Maximum symbolic value ID occurring anywhere in a value `v` (or `0` if none). -/
def Val.maxSym : Val → Nat
  | .lit _ | .rawPtr _ _ _ | .bot _ | .loanMut _ _ | .borrowShr _ _ | .borrowRes _ _ | .ignored _ => 0
  | .sym σ _ => σ
  | .left v _ | .right v _ | .borrowMut _ v | .loanShr _ v => v.maxSym
  | .pair v₀ v₁ => max v₀.maxSym v₁.maxSym

theorem Val.containsSym_false_of_maxSym_lt {v : Val} {σ₀ : SymId}
    (h : v.maxSym < σ₀) :
    v.containsSym σ₀ = Bool.false := by
  induction v with
  | lit _ | rawPtr _ _ _ | bot _ | loanMut _ _ | borrowShr _ _ | borrowRes _ _ | ignored _ => rfl
  | sym σ _ =>
    simp only [Val.maxSym] at h
    exact beq_false_of_ne (Nat.ne_of_gt h)
  | left v _ ih | right v _ ih | borrowMut _ v ih | loanShr _ v ih =>
    exact ih h
  | pair v₀ v₁ ih₀ ih₁ =>
    simp only [Val.maxSym, Nat.max_lt] at h
    simp [Val.containsSym, ih₀ h.1, ih₁ h.2]

theorem Val.le_maxSym_of_containsSym {v : Val} {σ : SymId}
    (h : v.containsSym σ = Bool.true) :
    σ ≤ v.maxSym := by
  cases hle : Nat.decLe σ v.maxSym with
  | isTrue hle' => exact hle'
  | isFalse hgt =>
    have hlt : v.maxSym < σ := Nat.lt_of_not_le hgt
    rw [Val.containsSym_false_of_maxSym_lt hlt] at h
    contradiction

theorem RegionAbs.map_set_vals_eq_self {As : List RegionAbs} {absId : AbsId} {vals' : List Val}
    (hnotMem : absId ∉ As.map RegionAbs.absId) :
    As.map (fun C => if C.absId == absId then { C with vals := vals' } else C) = As := by
  induction As with
  | nil => rfl
  | cons A As ih =>
    simp only [List.map_cons, List.mem_cons, not_or] at hnotMem ⊢
    have hne : (A.absId == absId) = Bool.false := beq_false_of_ne (Ne.symm hnotMem.1)
    rw [hne, ih hnotMem.2]
    rfl

theorem map_updateAbs_eq_self {As : List RegionAbs} {a : AbsId} (vals' : List Val)
    (hne : ∀ C ∈ As, C.absId ≠ a) :
    As.map (fun C => if C.absId == a then { C with vals := vals' } else C) = As :=
  RegionAbs.map_set_vals_eq_self (fun hm => let ⟨C, hC, hEq⟩ := List.mem_map.mp hm; hne C hC hEq)

theorem RegionAbs.map_absId_set_vals (As : List RegionAbs) (absId : AbsId) (vals' : List Val) :
    (As.map (fun C => if C.absId == absId then { C with vals := vals' } else C)).map RegionAbs.absId =
      As.map RegionAbs.absId := by
  induction As with
  | nil => rfl
  | cons A As ih =>
    simp only [List.map_cons, ih]
    split <;> rfl

alias map_updateAbs_absId := RegionAbs.map_absId_set_vals

theorem RegionAbs.flatMap_vals_getElem?_set {As : List RegionAbs}
    (hnodup : (As.map RegionAbs.absId).Nodup)
    {idx : Nat} {u : Val} (hget : (As.flatMap RegionAbs.vals)[idx]? = some u) (u' : Val) :
    ∃ B ∈ As, ∃ j, B.vals[j]? = some u ∧
      (As.map (fun C => if C.absId == B.absId then { C with vals := B.vals.set j u' } else C)).flatMap RegionAbs.vals =
        (As.flatMap RegionAbs.vals).set idx u' := by
  induction As generalizing idx with
  | nil => simp at hget
  | cons A As ih =>
    simp only [List.map_cons, List.nodup_cons] at hnodup
    simp only [List.flatMap_cons] at hget ⊢
    by_cases hlt : idx < A.vals.length
    · refine ⟨A, List.mem_cons_self .., idx, ?_, ?_⟩
      · rwa [List.getElem?_append_left hlt] at hget
      · simp only [List.map_cons, beq_self_eq_true, ↓reduceIte,
          RegionAbs.map_set_vals_eq_self hnodup.1, List.flatMap_cons]
        exact (List.set_append_left idx u' (s := A.vals) (t := As.flatMap RegionAbs.vals) hlt).symm
    · have hle : A.vals.length ≤ idx := by omega
      rw [List.getElem?_append_right hle] at hget
      obtain ⟨B, hB_mem, j, hBj, hset_tl⟩ := ih hnodup.2 hget
      have hne_AB : (A.absId == B.absId) = Bool.false :=
        beq_false_of_ne (fun hEq => hnodup.1 (hEq ▸ List.mem_map_of_mem hB_mem))
      refine ⟨B, List.mem_cons_of_mem _ hB_mem, j, hBj, ?_⟩
      simp only [List.map_cons, hne_AB, Bool.false_eq_true, ↓reduceIte, List.flatMap_cons, hset_tl]
      exact (List.set_append_right idx u' (s := A.vals) (t := As.flatMap RegionAbs.vals) hle).symm

theorem flatMap_vals_getElem?_set_of_nodup {As : List RegionAbs} {idx : Nat} {w : Val}
    (hnodup : (As.map RegionAbs.absId).Nodup)
    (hget : (As.flatMap RegionAbs.vals)[idx]? = some w) (w' : Val) :
    ∃ B ∈ As, ∃ idx_B, B.vals[idx_B]? = some w ∧
      (As.flatMap RegionAbs.vals).set idx w' =
        (As.map (fun C => if C.absId == B.absId then { C with vals := B.vals.set idx_B w' } else C)).flatMap
          RegionAbs.vals := by
  obtain ⟨B, hB, idx_B, hgetB, hset⟩ := RegionAbs.flatMap_vals_getElem?_set hnodup hget w'
  exact ⟨B, hB, idx_B, hgetB, hset.symm⟩

end LeanDev.LLBCSharp
