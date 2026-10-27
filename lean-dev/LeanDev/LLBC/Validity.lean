/-
  LLBC Value and State Validity (`Val.wf`, `State.WF`) and Preservation Proofs

  Overview of File Structure:
  - Section 1: Definitions (Specification / TCB)
      * Value well-formedness (`Val.isLoanShr`, `Val.noBot`, `Val.wf`)
      * Loan and borrow occurrence counts (`Val.countLoanMut`, `Val.countBorrowMut`,
        `Val.countLoanShr`, `Val.countBorrowShrRes`)
      * State-level predicates (`State.valAt`, `State.HasPos`, `State.AtMostOne`,
        `State.wfVals`, `State.containsLoanMut`, `State.containsBorrowMut`, `State.containsLoanShr`)
      * State validity (`State.WF`) and value-state pair validity (`ValStateWF`)
  - Section 2: Value Well-Formedness & Capability Lemmas
  - Section 3: Loan & Borrow Occurrence Count Lemmas (`Val`, `CopyVal`, `AdditiveMetric`)
  - Section 4: Hole Prefix, Lookup, Update, and Disjointness Lemmas (`Hole`, `State`)
  - Section 5: State Metric Conservation Laws (`State.valAt`, `State.HasPos`, `State.AtMostOne`)
  - Section 6: State Value Well-Formedness (`State.wfVals`) & Place Resolution (`ResolvePlace`)
  - Section 7: Properties of Valid States (`State.WF`) & Empty State Theorem (`State.WF.empty`)
  - Section 8: Preservation of Validity Under LLBC Evaluation
      (`EvalOp.preserves_wf`, `SharedLoanStep.preserves_wf`, `EvalRval.preserves_wf`,
       `Reorg.preserves_wf`, `StepEvalStmt.preserves_wf`, `StepEvalStmt.wf_of_empty`)
-/
import LeanDev.LLBC.Semantics

namespace LeanDev.LLBC

/-!
================================================================================
## Section 1: Definitions
================================================================================
-/

namespace Val

/-! ### 1.1 Value Well-Formedness Predicates -/

/-- Whether `v` is a top-level shared loan `loan^s ℓ v'`. -/
def isLoanShr : Val → Bool
  | .loanShr _ _ => Bool.true
  | _ => Bool.false

/-- Whether `⊥` does not appear anywhere in `v`. -/
def noBot : Val → Bool
  | .bot _ => Bool.false
  | .lit _ | .loanMut _ _ | .borrowShr _ | .borrowRes _ | .ptr _ => Bool.true
  | .left v _ | .right v _ | .borrowMut _ v | .loanShr _ v | .loc _ v => v.noBot
  | .pair v₀ v₁ => v₀.noBot && v₁.noBot

/-- Well-formed LLBC value (`Val.wf`):
    1. Pure LLBC value (`isLLBC`: contains no `loc` or `ptr`).
    2. No directly nested shared loans (`loan^s ℓ₁ (loan^s ℓ₂ v)`).
    3. Every shared loan `loan^s ℓ v` has `v.canTakeImmBor` (`⊥, loan^m, borrow^r ∉ v`).
    4. Every mutable borrow `borrow^m ℓ v` has `v.noBot` (`⊥ ∉ v`). -/
def wf : Val → Bool
  | .lit _ | .bot _ | .loanMut _ _ | .borrowShr _ | .borrowRes _ => Bool.true
  | .loc _ _ | .ptr _ => Bool.false
  | .left v _ | .right v _ => v.wf
  | .pair v₀ v₁ => v₀.wf && v₁.wf
  | .borrowMut _ v => v.noBot && v.wf
  | .loanShr _ v => !v.isLoanShr && v.canTakeImmBor && v.wf

/-! ### 1.2 Loan and Borrow Occurrence Counts -/

/-- Number of occurrences of `loan^m ℓ` in `v`. -/
def countLoanMut (ℓ : Loan) : Val → Nat
  | .loanMut ℓ' _ => if ℓ == ℓ' then 1 else 0
  | .left v _ | .right v _ | .borrowMut _ v | .loanShr _ v | .loc _ v => v.countLoanMut ℓ
  | .pair v₀ v₁ => v₀.countLoanMut ℓ + v₁.countLoanMut ℓ
  | .lit _ | .bot _ | .borrowShr _ | .borrowRes _ | .ptr _ => 0

/-- Number of occurrences of `borrow^m ℓ _` in `v`. -/
def countBorrowMut (ℓ : Loan) : Val → Nat
  | .borrowMut ℓ' v => (if ℓ == ℓ' then 1 else 0) + v.countBorrowMut ℓ
  | .left v _ | .right v _ | .loanShr _ v | .loc _ v => v.countBorrowMut ℓ
  | .pair v₀ v₁ => v₀.countBorrowMut ℓ + v₁.countBorrowMut ℓ
  | .lit _ | .bot _ | .loanMut _ _ | .borrowShr _ | .borrowRes _ | .ptr _ => 0

/-- Number of occurrences of `loan^s ℓ _` in `v`. -/
def countLoanShr (ℓ : Loan) : Val → Nat
  | .loanShr ℓ' v => (if ℓ == ℓ' then 1 else 0) + v.countLoanShr ℓ
  | .left v _ | .right v _ | .borrowMut _ v | .loc _ v => v.countLoanShr ℓ
  | .pair v₀ v₁ => v₀.countLoanShr ℓ + v₁.countLoanShr ℓ
  | .lit _ | .bot _ | .loanMut _ _ | .borrowShr _ | .borrowRes _ | .ptr _ => 0

/-- Number of occurrences of `borrow^s ℓ` or `borrow^r ℓ` in `v`. -/
def countBorrowShrRes (ℓ : Loan) : Val → Nat
  | .borrowShr ℓ' | .borrowRes ℓ' => if ℓ == ℓ' then 1 else 0
  | .left v _ | .right v _ | .borrowMut _ v | .loanShr _ v | .loc _ v => v.countBorrowShrRes ℓ
  | .pair v₀ v₁ => v₀.countBorrowShrRes ℓ + v₁.countBorrowShrRes ℓ
  | .lit _ | .bot _ | .loanMut _ _ | .ptr _ => 0

end Val

/-! ### 1.3 State-Level Predicates and Validity (`State.WF`) -/

namespace State

/-- Evaluate counter `f` at identifier `id` in state `Ω` (`0` if unbound). -/
def valAt (Ω : State) (f : Val → Nat) (id : Ident) : Nat :=
  match Ω id with
  | some v => f v
  | none => 0

/-- Whether `f` is positive on at least one binding in `Ω`. -/
def HasPos (Ω : State) (f : Val → Nat) : Prop :=
  ∃ id, Ω.valAt f id > 0

/-- Total count of `f` across all bindings in `Ω` is at most `1`. -/
def AtMostOne (Ω : State) (f : Val → Nat) : Prop :=
  (∀ id, Ω.valAt f id ≤ 1) ∧
  (∀ id₁ id₂, Ω.valAt f id₁ > 0 → Ω.valAt f id₂ > 0 → id₁ = id₂)

/-- All values bound in `Ω` satisfy `Val.wf`. -/
def wfVals (Ω : State) : Prop :=
  ∀ id v, Ω id = some v → v.wf = Bool.true

/-- Whether `loan^m ℓ` appears anywhere in `Ω`. -/
def containsLoanMut (Ω : State) (ℓ : Loan) : Prop :=
  Ω.HasPos (Val.countLoanMut ℓ)

/-- Whether `borrow^m ℓ _` appears anywhere in `Ω`. -/
def containsBorrowMut (Ω : State) (ℓ : Loan) : Prop :=
  Ω.HasPos (Val.countBorrowMut ℓ)

/-- Whether `loan^s ℓ _` appears anywhere in `Ω`. -/
def containsLoanShr (Ω : State) (ℓ : Loan) : Prop :=
  Ω.HasPos (Val.countLoanShr ℓ)

/-- Well-formedness (validity) of an LLBC state `Ω`:
    1. `wfVals`: Every bound value `v` is a well-formed LLBC value (`v.wf = true`:
       pure LLBC value with no `loc`/`ptr`, no directly nested shared loans
       `loan^s ℓ₁ (loan^s ℓ₂ w)`, `w.canTakeImmBor = true` inside every `loan^s ℓ w`,
       and `w.noBot = true` inside every `borrow^m ℓ w`).
    2. `borrowMut_has_loanMut`: Every outstanding mutable borrow `borrow^m ℓ v` has a
       matching mutable loan `loan^m ℓ` in `Ω`.
    3. `borrowShrRes_has_loanShr`: Every outstanding shared borrow `borrow^s ℓ` or reserved
       borrow `borrow^r ℓ` has a matching shared loan `loan^s ℓ v` in `Ω`.
    4. `loanMut_disjoint_loanShr`: No loan identifier `ℓ` is simultaneously a mutable loan
       and a shared loan in `Ω`.
    5. `unique_loanMut`: Each mutable loan `loan^m ℓ` occurs at most once in `Ω`.
    6. `unique_borrowMut`: Each mutable borrow `borrow^m ℓ _` occurs at most once in `Ω`.
    7. `unique_loanShr`: Each shared loan `loan^s ℓ _` occurs at most once in `Ω`. -/
structure WF (Ω : State) : Prop where
  wfVals : Ω.wfVals
  borrowMut_has_loanMut : ∀ ℓ, Ω.HasPos (Val.countBorrowMut ℓ) → Ω.HasPos (Val.countLoanMut ℓ)
  borrowShrRes_has_loanShr : ∀ ℓ, Ω.HasPos (Val.countBorrowShrRes ℓ) → Ω.HasPos (Val.countLoanShr ℓ)
  loanMut_disjoint_loanShr : ∀ ℓ, ¬ (Ω.HasPos (Val.countLoanMut ℓ) ∧ Ω.HasPos (Val.countLoanShr ℓ))
  unique_loanMut : ∀ ℓ, Ω.AtMostOne (Val.countLoanMut ℓ)
  unique_borrowMut : ∀ ℓ, Ω.AtMostOne (Val.countBorrowMut ℓ)
  unique_loanShr : ∀ ℓ, Ω.AtMostOne (Val.countLoanShr ℓ)

end State

/-! ### 1.4 Value-State Pair Validity (`ValStateWF`) -/

/-- Joint well-formedness of an evaluated value-state pair `(v, Ω)` in LLBC:
    - `state_wf`: `Ω` is a well-formed LLBC state (`Ω.WF`).
    - `val_wf`: `v` is a well-formed LLBC value (`v.wf = true`).
    - `val_noBot`: `v` contains no `⊥` (`v.noBot = true`).
    - `val_no_loanMut`, `val_no_loanShr`: `v` contains no loans.
    - `val_borrowMut_has_loanMut`: every `borrow^m ℓ` in `v` has a `loan^m ℓ` in `Ω`.
    - `val_borrowShrRes_has_loanShr`: every `borrow^{s,r} ℓ` in `v` has a `loan^s ℓ` in `Ω`.
    - `val_unique_borrowMut`: each `borrow^m ℓ` occurs at most once in `v`, and if it occurs in `v`
      then it does not occur in `Ω`. -/
structure ValStateWF (v : Val) (Ω : State) : Prop where
  state_wf : Ω.WF
  val_wf : v.wf = Bool.true
  val_noBot : v.noBot = Bool.true
  val_no_loanMut : ∀ ℓ, v.countLoanMut ℓ = 0
  val_no_loanShr : ∀ ℓ, v.countLoanShr ℓ = 0
  val_borrowMut_has_loanMut : ∀ ℓ, v.countBorrowMut ℓ > 0 → Ω.HasPos (Val.countLoanMut ℓ)
  val_borrowShrRes_has_loanShr : ∀ ℓ, v.countBorrowShrRes ℓ > 0 → Ω.HasPos (Val.countLoanShr ℓ)
  val_unique_borrowMut : ∀ ℓ, v.countBorrowMut ℓ ≤ 1 ∧ (v.countBorrowMut ℓ > 0 → ¬ Ω.HasPos (Val.countBorrowMut ℓ))

/-!
================================================================================
## Section 2: Value Well-Formedness & Capability Lemmas
================================================================================
-/

namespace Val

/-- Every well-formed LLBC value is a pure LLBC value (no `loc` or `ptr`). -/
theorem wf_imp_isLLBC {v : Val} (h : v.wf = Bool.true) : v.isLLBC = Bool.true := by
  induction v with
  | lit _ | bot _ | loanMut _ _ | borrowShr _ | borrowRes _ => rfl
  | loc _ _ | ptr _ => simp [wf] at h
  | left v _ ih | right v _ ih =>
    simp [wf] at h
    simpa [isLLBC] using ih h
  | pair v₀ v₁ ih₀ ih₁ =>
    simp [wf] at h
    simp [isLLBC, ih₀ h.1, ih₁ h.2]
  | borrowMut _ v ih =>
    simp [wf] at h
    simpa [isLLBC] using ih h.2
  | loanShr _ v ih =>
    simp [wf] at h
    simpa [isLLBC] using ih h.2

/-- A value that can be shared-borrowed (`canTakeImmBor`) contains no `⊥`. -/
theorem canTakeImmBor_imp_noBot {v : Val} (h : v.canTakeImmBor = Bool.true) :
    v.noBot = Bool.true := by
  induction v with
  | lit _ | borrowShr _ | ptr _ => rfl
  | bot _ | loanMut _ _ | borrowRes _ => simp [canTakeImmBor] at h
  | left v _ ih | right v _ ih | borrowMut _ v ih | loanShr _ v ih | loc _ v ih =>
    simp [canTakeImmBor] at h
    simpa [noBot] using ih h
  | pair v₀ v₁ ih₀ ih₁ =>
    simp [canTakeImmBor] at h
    simp [noBot, ih₀ h.1, ih₁ h.2]

/-- A value that can be mutably borrowed (`canTakeMutBor`) can also be shared-borrowed (`canTakeImmBor`). -/
theorem canTakeMutBor_imp_canTakeImmBor {v : Val} (h : v.canTakeMutBor = Bool.true) :
    v.canTakeImmBor = Bool.true := by
  induction v with
  | lit _ | borrowShr _ | ptr _ => rfl
  | bot _ | loanMut _ _ | loanShr _ _ | borrowRes _ => simp [canTakeMutBor] at h
  | left v _ ih | right v _ ih | borrowMut _ v ih | loc _ v ih =>
    simp [canTakeMutBor] at h
    simpa [canTakeImmBor] using ih h
  | pair v₀ v₁ ih₀ ih₁ =>
    simp [canTakeMutBor] at h
    simp [canTakeImmBor, ih₀ h.1, ih₁ h.2]

/-- A value that can be mutably borrowed (`canTakeMutBor`) contains no `⊥`. -/
theorem canTakeMutBor_imp_noBot {v : Val} (h : v.canTakeMutBor = Bool.true) :
    v.noBot = Bool.true :=
  canTakeImmBor_imp_noBot (canTakeMutBor_imp_canTakeImmBor h)

/-- A value that can be mutably borrowed (`canTakeMutBor`) is not a `loan^s`. -/
theorem canTakeMutBor_imp_not_isLoanShr {v : Val} (h : v.canTakeMutBor = Bool.true) :
    v.isLoanShr = Bool.false := by
  cases v <;> simp_all [canTakeMutBor, isLoanShr]

/-- A value inside an endable mutable borrow (`canEndMutBor`) is not a `loan^s`. -/
theorem canEndMutBor_imp_not_isLoanShr {v : Val} (h : v.canEndMutBor = Bool.true) :
    v.isLoanShr = Bool.false := by
  cases v <;> simp_all [canEndMutBor, isLoanShr]

/-- A value that satisfies `canEndMutBor` and `noBot` also satisfies `canTakeMutBor`. -/
theorem canTakeMutBor_of_canEndMutBor_noBot {v : Val}
    (hend : v.canEndMutBor = Bool.true) (hno : v.noBot = Bool.true) :
    v.canTakeMutBor = Bool.true := by
  induction v with
  | lit _ | borrowShr _ | ptr _ => rfl
  | bot _ => simp [noBot] at hno
  | loanMut _ _ | loanShr _ _ | borrowRes _ => simp [canEndMutBor] at hend
  | left v _ ih | right v _ ih | borrowMut _ v ih | loc _ v ih =>
    simp [canEndMutBor] at hend
    simp [noBot] at hno
    simpa [canTakeMutBor] using ih hend hno
  | pair v₀ v₁ ih₀ ih₁ =>
    simp [canEndMutBor] at hend
    simp [noBot] at hno
    simp [canTakeMutBor, ih₀ hend.1 hno.1, ih₁ hend.2 hno.2]

/-- A value that can be mutably borrowed (`canTakeMutBor`) also satisfies `canEndMutBor`. -/
theorem canEndMutBor_of_canTakeMutBor {v : Val} (h : v.canTakeMutBor = Bool.true) :
    v.canEndMutBor = Bool.true := by
  induction v with
  | lit _ | borrowShr _ | ptr _ => rfl
  | bot _ | loanMut _ _ | loanShr _ _ | borrowRes _ => simp [canTakeMutBor] at h
  | left v _ ih | right v _ ih | borrowMut _ v ih | loc _ v ih =>
    simp [canTakeMutBor] at h
    simpa [canEndMutBor] using ih h
  | pair v₀ v₁ ih₀ ih₁ =>
    simp [canTakeMutBor] at h
    simp [canEndMutBor, ih₀ h.1, ih₁ h.2]

/-- On a well-formed LLBC value (`v.wf = true`), `stripLoansAndLocs` strips at most one outer `loan^s`
    (since `v` has no `loc` and no directly nested `loan^s`). -/
theorem stripLoansAndLocs_of_wf {v : Val} (hwf : v.wf = Bool.true) :
    v.stripLoansAndLocs = match v with | .loanShr _ w => w | _ => v := by
  cases v with
  | loc _ _ => simp [Val.wf] at hwf
  | loanShr ℓ w =>
    simp [Val.wf] at hwf
    rcases hwf with ⟨⟨hnot_ls, _⟩, hw_wf⟩
    cases w <;> simp [Val.isLoanShr, Val.wf, Val.stripLoansAndLocs] at hnot_ls hw_wf ⊢
  | _ => rfl

/-!
================================================================================
## Section 3: Loan & Borrow Occurrence Count Lemmas
================================================================================
-/

/-! ### 3.1 Zero-Count and Equivalence Lemmas on `Val` -/

theorem countLoanMut_eq_zero_of_canEndMutBor {v : Val} (h : v.canEndMutBor = Bool.true) (ℓ : Loan) :
    v.countLoanMut ℓ = 0 := by
  induction v with
  | lit _ | bot _ | borrowShr _ | ptr _ => rfl
  | loanMut _ _ | loanShr _ _ | borrowRes _ => simp [canEndMutBor] at h
  | left v _ ih | right v _ ih | borrowMut _ v ih | loc _ v ih =>
    simp [canEndMutBor] at h
    simpa [countLoanMut] using ih h
  | pair v₀ v₁ ih₀ ih₁ =>
    simp [canEndMutBor] at h
    simp [countLoanMut, ih₀ h.1, ih₁ h.2]

theorem countLoanShr_eq_zero_of_canEndMutBor {v : Val} (h : v.canEndMutBor = Bool.true) (ℓ : Loan) :
    v.countLoanShr ℓ = 0 := by
  induction v with
  | lit _ | bot _ | borrowShr _ | ptr _ => rfl
  | loanMut _ _ | loanShr _ _ | borrowRes _ => simp [canEndMutBor] at h
  | left v _ ih | right v _ ih | borrowMut _ v ih | loc _ v ih =>
    simp [canEndMutBor] at h
    simpa [countLoanShr] using ih h
  | pair v₀ v₁ ih₀ ih₁ =>
    simp [canEndMutBor] at h
    simp [countLoanShr, ih₀ h.1, ih₁ h.2]

theorem countLoanMut_eq_zero_of_canTakeImmBor {v : Val} (h : v.canTakeImmBor = Bool.true) (ℓ : Loan) :
    v.countLoanMut ℓ = 0 := by
  induction v with
  | lit _ | borrowShr _ | ptr _ => rfl
  | bot _ | loanMut _ _ | borrowRes _ => simp [canTakeImmBor] at h
  | left v _ ih | right v _ ih | borrowMut _ v ih | loanShr _ v ih | loc _ v ih =>
    simp [canTakeImmBor] at h
    simpa [countLoanMut] using ih h
  | pair v₀ v₁ ih₀ ih₁ =>
    simp [canTakeImmBor] at h
    simp [countLoanMut, ih₀ h.1, ih₁ h.2]

theorem countLoanMut_eq_zero_of_canTakeMutBor {v : Val} (h : v.canTakeMutBor = Bool.true) (ℓ : Loan) :
    v.countLoanMut ℓ = 0 :=
  countLoanMut_eq_zero_of_canEndMutBor (canEndMutBor_of_canTakeMutBor h) ℓ

theorem countLoanShr_eq_zero_of_canTakeMutBor {v : Val} (h : v.canTakeMutBor = Bool.true) (ℓ : Loan) :
    v.countLoanShr ℓ = 0 :=
  countLoanShr_eq_zero_of_canEndMutBor (canEndMutBor_of_canTakeMutBor h) ℓ

theorem containsBorrowShrRes_iff_countBorrowShrRes_pos (v : Val) (ℓ : Loan) :
    v.containsBorrowShrRes ℓ = Bool.true ↔ v.countBorrowShrRes ℓ > 0 := by
  induction v with
  | lit _ | bot _ | loanMut _ _ | ptr _ =>
    simp [containsBorrowShrRes, countBorrowShrRes]
  | borrowShr ℓ' | borrowRes ℓ' =>
    simp [containsBorrowShrRes, countBorrowShrRes]
    by_cases h : ℓ = ℓ' <;> simp [h]
  | left v _ ih | right v _ ih | borrowMut _ v ih | loanShr _ v ih | loc _ v ih =>
    simpa [containsBorrowShrRes, countBorrowShrRes] using ih
  | pair v₀ v₁ ih₀ ih₁ =>
    simp only [containsBorrowShrRes, countBorrowShrRes, Bool.or_eq_true, ih₀, ih₁]
    omega

theorem counts_eq_zero_of_containsLoan_false {v : Val} {ℓ : Loan}
    (h : v.containsLoan ℓ = Bool.false) :
    v.countLoanMut ℓ = 0 ∧ v.countBorrowMut ℓ = 0 ∧
    v.countLoanShr ℓ = 0 ∧ v.countBorrowShrRes ℓ = 0 := by
  induction v with
  | lit _ | bot _ =>
    simp [countLoanMut, countBorrowMut, countLoanShr, countBorrowShrRes]
  | loanMut ℓ' _ | borrowShr ℓ' | borrowRes ℓ' | ptr ℓ' =>
    simp [containsLoan] at h
    simp [countLoanMut, countBorrowMut, countLoanShr, countBorrowShrRes, h]
  | left v _ ih | right v _ ih =>
    simp [containsLoan] at h
    simpa [countLoanMut, countBorrowMut, countLoanShr, countBorrowShrRes] using ih h
  | borrowMut ℓ' v ih | loanShr ℓ' v ih | loc ℓ' v ih =>
    simp [containsLoan] at h
    obtain ⟨hne, hv⟩ := h
    obtain ⟨h₁, h₂, h₃, h₄⟩ := ih hv
    simp [countLoanMut, countBorrowMut, countLoanShr, countBorrowShrRes, hne, h₁, h₂, h₃, h₄]
  | pair v₀ v₁ ih₀ ih₁ =>
    simp [containsLoan] at h
    obtain ⟨h₀, h₁⟩ := h
    obtain ⟨a₀, b₀, c₀, d₀⟩ := ih₀ h₀
    obtain ⟨a₁, b₁, c₁, d₁⟩ := ih₁ h₁
    simp [countLoanMut, countBorrowMut, countLoanShr, countBorrowShrRes, a₀, b₀, c₀, d₀, a₁, b₁, c₁, d₁]

end Val

/-! ### 3.2 `CopyVal` Well-Formedness and Count Properties -/

/-- Copying a well-formed LLBC value produces a well-formed value with `canTakeMutBor = true`,
    no loans or mutable borrows, and at most as many shared borrows as the source value. -/
theorem CopyVal.wf_and_counts {v v' : Val} (hcopy : CopyVal v v') (hwf : v.wf = Bool.true) :
    v'.wf = Bool.true ∧ v'.canTakeMutBor = Bool.true ∧
    ∀ ℓ, v'.countLoanMut ℓ = 0 ∧ v'.countBorrowMut ℓ = 0 ∧
         v'.countLoanShr ℓ = 0 ∧ v'.countBorrowShrRes ℓ ≤ v.countBorrowShrRes ℓ := by
  induction hcopy with
  | scalar l =>
    refine ⟨rfl, rfl, fun ℓ => ⟨rfl, rfl, rfl, Nat.le_refl _⟩⟩
  | sharedBorrow ℓ₀ =>
    refine ⟨rfl, rfl, fun ℓ => ⟨rfl, rfl, rfl, Nat.le_refl _⟩⟩
  | ptr ℓ₀ =>
    simp [Val.wf] at hwf
  | sharedLoan _ ih =>
    simp [Val.wf] at hwf
    obtain ⟨hwf', hmut', hcnt⟩ := ih hwf.2
    refine ⟨hwf', hmut', fun ℓ => ?_⟩
    obtain ⟨c₁, c₂, c₃, c₄⟩ := hcnt ℓ
    exact ⟨c₁, c₂, c₃, by simpa [Val.countBorrowShrRes] using c₄⟩
  | loc _ _ =>
    simp [Val.wf] at hwf
  | sumLeft _ ih =>
    simp [Val.wf] at hwf
    obtain ⟨hwf', hmut', hcnt⟩ := ih hwf
    refine ⟨by simpa [Val.wf] using hwf', by simpa [Val.canTakeMutBor] using hmut', fun ℓ => ?_⟩
    simpa [Val.countLoanMut, Val.countBorrowMut, Val.countLoanShr, Val.countBorrowShrRes] using hcnt ℓ
  | sumRight _ ih =>
    simp [Val.wf] at hwf
    obtain ⟨hwf', hmut', hcnt⟩ := ih hwf
    refine ⟨by simpa [Val.wf] using hwf', by simpa [Val.canTakeMutBor] using hmut', fun ℓ => ?_⟩
    simpa [Val.countLoanMut, Val.countBorrowMut, Val.countLoanShr, Val.countBorrowShrRes] using hcnt ℓ
  | pair _ _ ih₀ ih₁ =>
    simp [Val.wf] at hwf
    obtain ⟨hwf₀, hmut₀, hcnt₀⟩ := ih₀ hwf.1
    obtain ⟨hwf₁, hmut₁, hcnt₁⟩ := ih₁ hwf.2
    refine ⟨by simp [Val.wf, hwf₀, hwf₁], by simp [Val.canTakeMutBor, hmut₀, hmut₁], fun ℓ => ?_⟩
    obtain ⟨a₀, b₀, c₀, d₀⟩ := hcnt₀ ℓ
    obtain ⟨a₁, b₁, c₁, d₁⟩ := hcnt₁ ℓ
    refine ⟨by simp [Val.countLoanMut, a₀, a₁], by simp [Val.countBorrowMut, b₀, b₁],
            by simp [Val.countLoanShr, c₀, c₁], ?_⟩
    simp only [Val.countBorrowShrRes]
    omega

/-! ### 3.3 Additive Value Metrics (`AdditiveMetric`) -/

/-- A proof-internal helper predicate for a value counter `f : Val → Nat` that distributes
    additively over value constructors, enabling uniform reasoning about hole lookups and updates. -/
structure AdditiveMetric (f : Val → Nat) : Prop where
  bot : ∀ τ, f (.bot τ) = 0
  pair : ∀ v₀ v₁, f (.pair v₀ v₁) = f v₀ + f v₁
  left : ∀ v τ₁, f (.left v τ₁) = f v
  right : ∀ v τ₀, f (.right v τ₀) = f v
  borrowMut_add : ∀ ℓ v w, f (.borrowMut ℓ w) + f v = f (.borrowMut ℓ v) + f w
  borrowMut_le : ∀ ℓ v, f v ≤ f (.borrowMut ℓ v)
  loanShr_add : ∀ ℓ v w, f (.loanShr ℓ w) + f v = f (.loanShr ℓ v) + f w
  loanShr_le : ∀ ℓ v, f v ≤ f (.loanShr ℓ v)
  loc_add : ∀ ℓ v w, f (.loc ℓ w) + f v = f (.loc ℓ v) + f w
  loc_le : ∀ ℓ v, f v ≤ f (.loc ℓ v)

theorem AdditiveMetric.countLoanMut (ℓ : Loan) : AdditiveMetric (Val.countLoanMut ℓ) where
  bot _ := rfl
  pair _ _ := rfl
  left _ _ := rfl
  right _ _ := rfl
  borrowMut_add _ _ _ := by simp [Val.countLoanMut]; omega
  borrowMut_le _ _ := by simp [Val.countLoanMut]
  loanShr_add _ _ _ := by simp [Val.countLoanMut]; omega
  loanShr_le _ _ := by simp [Val.countLoanMut]
  loc_add _ _ _ := by simp [Val.countLoanMut]; omega
  loc_le _ _ := by simp [Val.countLoanMut]

theorem AdditiveMetric.countBorrowMut (ℓ : Loan) : AdditiveMetric (Val.countBorrowMut ℓ) where
  bot _ := rfl
  pair _ _ := rfl
  left _ _ := rfl
  right _ _ := rfl
  borrowMut_add _ _ _ := by simp [Val.countBorrowMut]; omega
  borrowMut_le _ _ := by simp [Val.countBorrowMut]
  loanShr_add _ _ _ := by simp [Val.countBorrowMut]; omega
  loanShr_le _ _ := by simp [Val.countBorrowMut]
  loc_add _ _ _ := by simp [Val.countBorrowMut]; omega
  loc_le _ _ := by simp [Val.countBorrowMut]

theorem AdditiveMetric.countLoanShr (ℓ : Loan) : AdditiveMetric (Val.countLoanShr ℓ) where
  bot _ := rfl
  pair _ _ := rfl
  left _ _ := rfl
  right _ _ := rfl
  borrowMut_add _ _ _ := by simp [Val.countLoanShr]; omega
  borrowMut_le _ _ := by simp [Val.countLoanShr]
  loanShr_add _ _ _ := by simp [Val.countLoanShr]; omega
  loanShr_le _ _ := by simp [Val.countLoanShr]
  loc_add _ _ _ := by simp [Val.countLoanShr]; omega
  loc_le _ _ := by simp [Val.countLoanShr]

theorem AdditiveMetric.countBorrowShrRes (ℓ : Loan) : AdditiveMetric (Val.countBorrowShrRes ℓ) where
  bot _ := rfl
  pair _ _ := rfl
  left _ _ := rfl
  right _ _ := rfl
  borrowMut_add _ _ _ := by simp [Val.countBorrowShrRes]; omega
  borrowMut_le _ _ := by simp [Val.countBorrowShrRes]
  loanShr_add _ _ _ := by simp [Val.countBorrowShrRes]; omega
  loanShr_le _ _ := by simp [Val.countBorrowShrRes]
  loc_add _ _ _ := by simp [Val.countBorrowShrRes]; omega
  loc_le _ _ := by simp [Val.countBorrowShrRes]

/-!
================================================================================
## Section 4: Hole Prefix, Lookup, Update, and Disjointness Lemmas
================================================================================
-/

/-! ### 4.1 Hole Prefix and Path Properties (`Hole`) -/

private theorem Hole.isPrefixOf_refl (h : Hole) : h.IsPrefixOf h := by
  cases h <;> simp [Hole.IsPrefixOf]

private theorem Hole.id_base_isPrefixOf (h : Hole) : (Hole.id h.base).IsPrefixOf h := by
  induction h with
  | id i => simp [Hole.base, Hole.IsPrefixOf]
  | step h δ ih => exact Or.inr ih

private theorem Hole.lookup_eq_of_isPrefixOf {Ω₁ Ω₂ : State} {h₀ h₂ : Hole}
    (hpref : h₀.IsPrefixOf h₂) (heq : Ω₁.lookup h₀ = Ω₂.lookup h₀) :
    Ω₁.lookup h₂ = Ω₂.lookup h₂ := by
  induction h₂ with
  | id j =>
    simp [Hole.IsPrefixOf] at hpref
    subst hpref; exact heq
  | step h₂ δ ih =>
    simp [Hole.IsPrefixOf] at hpref
    rcases hpref with rfl | hpref
    · exact heq
    · have ih' := ih hpref
      cases δ <;> simp [State.lookup, ih']

private theorem Hole.exists_step_isPrefixOf {h₁ h₂ : Hole}
    (hpref : h₁.IsPrefixOf h₂) (hne : h₁ ≠ h₂) :
    ∃ δ, (h₁.step δ).IsPrefixOf h₂ := by
  induction h₂ with
  | id j =>
    simp [Hole.IsPrefixOf] at hpref
    exact False.elim (hne hpref)
  | step h₂ δ ih =>
    simp [Hole.IsPrefixOf] at hpref
    rcases hpref with rfl | hpref
    · exact False.elim (hne rfl)
    · by_cases heq : h₁ = h₂
      · subst heq
        exact ⟨δ, Or.inl rfl⟩
      · obtain ⟨δ₀, h₀⟩ := ih hpref heq
        exact ⟨δ₀, Or.inr h₀⟩

namespace State

/-! ### 4.2 Hole Lookup, Update, and Disjointness (`State`) -/

private theorem empty_lookup (h : Hole) : State.empty.lookup h = none := by
  induction h with
  | id i => rfl
  | step h δ ih => cases δ <;> simp [lookup, ih]

private theorem lookup_none_of_isPrefixOf {Ω : State} {h₀ h : Hole}
    (hpref : h₀.IsPrefixOf h) (hnone : Ω.lookup h₀ = none) :
    Ω.lookup h = none := by
  rw [Hole.lookup_eq_of_isPrefixOf hpref (hnone.trans (empty_lookup h₀).symm)]
  exact empty_lookup h

private theorem lookup_canEndMutBor_of_isPrefixOf {Ω : State} {h₀ h : Hole} {v₀ v : Val}
    (hpref : h₀.IsPrefixOf h) (hlook₀ : Ω.lookup h₀ = some v₀)
    (hend₀ : v₀.canEndMutBor = Bool.true) (hlook : Ω.lookup h = some v) :
    v.canEndMutBor = Bool.true := by
  induction h generalizing v with
  | id j =>
    simp [Hole.IsPrefixOf] at hpref
    subst hpref
    rw [hlook₀] at hlook
    cases hlook
    exact hend₀
  | step h' δ ih =>
    simp [Hole.IsPrefixOf] at hpref
    rcases hpref with rfl | hpref
    · rw [hlook₀] at hlook
      cases hlook
      exact hend₀
    · cases δ <;> simp only [lookup] at hlook <;> split at hlook <;> try contradiction
      · rename_i u₀ u₁ hpair
        cases hlook
        have hp := ih hpref hpair
        simp [Val.canEndMutBor] at hp
        exact hp.1
      · rename_i u₀ u₁ hpair
        cases hlook
        have hp := ih hpref hpair
        simp [Val.canEndMutBor] at hp
        exact hp.2
      · rename_i u₀ hleft
        cases hlook
        have hl := ih hpref hleft
        simpa [Val.canEndMutBor] using hl
      · rename_i u₀ hright
        cases hlook
        have hr := ih hpref hright
        simpa [Val.canEndMutBor] using hr
      · rename_i ℓ u₀ hbor
        cases hlook
        have hb := ih hpref hbor
        simpa [Val.canEndMutBor] using hb
      · rename_i ℓ u₀ hloan
        have hl := ih hpref hloan
        simp [Val.canEndMutBor] at hl
      · rename_i ℓ u₀ hloc
        cases hlook
        have hl := ih hpref hloc
        simpa [Val.canEndMutBor] using hl

private theorem lookup_of_update {Ω Ω' : State} {h : Hole} {w : Val} (hupd : Ω.update h w = some Ω') :
    Ω'.lookup h = some w := by
  induction h generalizing w Ω' with
  | id i =>
    simp [update] at hupd
    subst hupd
    simp [lookup, set]
  | step h δ ih =>
    cases δ <;> simp only [update] at hupd
    all_goals
      split at hupd <;> try contradiction
      have hlook' := ih hupd
      simp [lookup, hlook']

private theorem lookup_set_ne_base (Ω : State) {h : Hole} {id : Ident} (v₀ : Val) (hne : h.base ≠ id) :
    (Ω.set id v₀).lookup h = Ω.lookup h := by
  induction h with
  | id i =>
    simp [Hole.base] at hne
    simp [lookup, set_ne _ _ hne]
  | step h δ ih =>
    have hne' : h.base ≠ id := hne
    cases δ <;> simp [lookup, ih hne']

private theorem lookup_of_update_disjoint {Ω Ω' : State} {h₁ h₂ : Hole} {w : Val}
    (hupd : Ω.update h₁ w = some Ω')
    (hdisj : h₁.Disjoint h₂) :
    Ω'.lookup h₂ = Ω.lookup h₂ := by
  rcases hdisj with ⟨hnot₁, hnot₂⟩
  induction h₁ generalizing w Ω' with
  | id i =>
    simp [State.update] at hupd
    subst hupd
    have hne : h₂.base ≠ i := by
      intro heq
      apply hnot₁
      rw [← heq]
      exact Hole.id_base_isPrefixOf h₂
    exact lookup_set_ne_base Ω w hne
  | step h₁ δ₁ ih =>
    have hnot₂' : ¬ h₂.IsPrefixOf h₁ := fun h => hnot₂ (Or.inr h)
    by_cases hpref : h₁.IsPrefixOf h₂
    · have hne : h₁ ≠ h₂ := by
        intro heq; subst heq; exact hnot₂' (Hole.isPrefixOf_refl _)
      obtain ⟨δ₂, hstep₂⟩ := Hole.exists_step_isPrefixOf hpref hne
      have hne_δ : δ₁ ≠ δ₂ := by
        intro heq; subst heq; exact hnot₁ hstep₂
      have hstep_eq : Ω'.lookup (h₁.step δ₂) = Ω.lookup (h₁.step δ₂) := by
        cases δ₁ <;> simp only [State.update] at hupd <;> split at hupd <;> try contradiction
        all_goals
          rename_i hlook₁
          have hlook₁' := lookup_of_update hupd
          cases δ₂ <;> try (exact False.elim (hne_δ rfl))
          all_goals simp [State.lookup, hlook₁, hlook₁']
      exact Hole.lookup_eq_of_isPrefixOf hstep₂ hstep_eq
    · cases δ₁ <;> simp only [State.update] at hupd <;> split at hupd <;> try contradiction
      all_goals exact ih hupd hpref hnot₂'

theorem disjoint_borrowMut_loanMut {Ω : State} {h_bor h_loan : Hole} {ℓ ℓ' : Loan} {τ' : Ty} {v : Val}
    (hbor : Ω.lookup h_bor = some (.borrowMut ℓ v))
    (hloan : Ω.lookup h_loan = some (.loanMut ℓ' τ'))
    (hvalid : v.canEndMutBor = Bool.true) :
    h_bor.Disjoint h_loan := by
  have hne : h_bor ≠ h_loan := by
    intro heq; subst heq; rw [hbor] at hloan; cases hloan
  constructor
  · intro hpref
    obtain ⟨δ, hstep⟩ := Hole.exists_step_isPrefixOf hpref hne
    cases δ with
    | borrowMut =>
      have hlook_step : Ω.lookup (h_bor.step .borrowMut) = some v := by
        simp [lookup, hbor]
      have hbad := lookup_canEndMutBor_of_isPrefixOf hstep hlook_step hvalid hloan
      simp [Val.canEndMutBor] at hbad
    | _ =>
      have hbad := lookup_none_of_isPrefixOf (Ω := Ω) hstep (by simp [lookup, hbor])
      rw [hloan] at hbad; cases hbad
  · intro hpref
    obtain ⟨δ, hstep⟩ := Hole.exists_step_isPrefixOf hpref hne.symm
    have hnone : Ω.lookup (h_loan.step δ) = none := by
      cases δ <;> simp [lookup, hloan]
    have hbad := lookup_none_of_isPrefixOf hstep hnone
    rw [hbor] at hbad; cases hbad

theorem disjoint_borrowRes_loanShr {Ω : State} {h_bor h_loan : Hole} {ℓ ℓ' : Loan} {v : Val}
    (hbor : Ω.lookup h_bor = some (.borrowRes ℓ))
    (hloan : Ω.lookup h_loan = some (.loanShr ℓ' v))
    (hvalid : v.canEndMutBor = Bool.true) :
    h_bor.Disjoint h_loan := by
  have hne : h_bor ≠ h_loan := by
    intro heq; subst heq; rw [hbor] at hloan; cases hloan
  constructor
  · intro hpref
    obtain ⟨δ, hstep⟩ := Hole.exists_step_isPrefixOf hpref hne
    have hnone : Ω.lookup (h_bor.step δ) = none := by
      cases δ <;> simp [lookup, hbor]
    have hbad := lookup_none_of_isPrefixOf hstep hnone
    rw [hloan] at hbad; cases hbad
  · intro hpref
    obtain ⟨δ, hstep⟩ := Hole.exists_step_isPrefixOf hpref hne.symm
    cases δ with
    | loanShr =>
      have hlook_step : Ω.lookup (h_loan.step .loanShr) = some v := by
        simp [lookup, hloan]
      have hbad := lookup_canEndMutBor_of_isPrefixOf hstep hlook_step hvalid hbor
      simp [Val.canEndMutBor] at hbad
    | _ =>
      have hbad := lookup_none_of_isPrefixOf (Ω := Ω) hstep (by simp [lookup, hloan])
      rw [hbor] at hbad; cases hbad

/-!
================================================================================
## Section 5: State Metric (`valAt`, `HasPos`, `AtMostOne`) Conservation Laws
================================================================================
-/

/-! ### 5.1 Base, Empty State, and `set` Lemmas -/

@[simp]
theorem valAt_empty (f : Val → Nat) (id : Ident) : State.empty.valAt f id = 0 := rfl

theorem not_hasPos_empty (f : Val → Nat) : ¬ State.empty.HasPos f := by
  rintro ⟨id, h⟩
  simp [valAt_empty] at h

theorem atMostOne_empty (f : Val → Nat) : State.empty.AtMostOne f := by
  refine ⟨fun _ => by simp, fun _ _ h₁ _ => by simp at h₁⟩

@[simp]
theorem valAt_set_self (Ω : State) (f : Val → Nat) (id : Ident) (w : Val) :
    (Ω.set id w).valAt f id = f w := by
  simp [valAt, set]

theorem valAt_set_ne (Ω : State) (f : Val → Nat) {id id' : Ident} (w : Val) (hne : id' ≠ id) :
    (Ω.set id w).valAt f id' = Ω.valAt f id' := by
  simp [valAt, set_ne _ _ hne]

theorem not_hasPos_iff (Ω : State) (f : Val → Nat) :
    ¬ Ω.HasPos f ↔ ∀ id, Ω.valAt f id = 0 := by
  constructor
  · intro h id
    by_cases hne : Ω.valAt f id = 0
    · exact hne
    · exact False.elim (h ⟨id, Nat.pos_of_ne_zero hne⟩)
  · rintro h ⟨id, hid⟩
    rw [h id] at hid
    omega

/-! ### 5.2 Single-Hole Lookup and Update Conservation Laws -/

theorem lookup_le_valAt_base {f : Val → Nat} (hf : AdditiveMetric f)
    {Ω : State} {h : Hole} {v : Val} (hlook : Ω.lookup h = some v) :
    f v ≤ Ω.valAt f h.base := by
  induction h generalizing v with
  | id i =>
    simp [lookup] at hlook
    simp [Hole.base, valAt, hlook]
  | step h δ ih =>
    cases δ <;> simp only [lookup] at hlook <;> split at hlook <;> try contradiction
    · rename_i v₀ v₁ hpair
      cases hlook
      have hle := ih hpair
      rw [hf.pair] at hle
      simpa [Hole.base] using Nat.le_trans (Nat.le_add_right _ _) hle
    · rename_i v₀ v₁ hpair
      cases hlook
      have hle := ih hpair
      rw [hf.pair] at hle
      simpa [Hole.base] using Nat.le_trans (Nat.le_add_left _ _) hle
    · rename_i v₀ hleft
      cases hlook
      have hle := ih hleft
      rw [hf.left] at hle
      simpa [Hole.base] using hle
    · rename_i v₀ hright
      cases hlook
      have hle := ih hright
      rw [hf.right] at hle
      simpa [Hole.base] using hle
    · rename_i ℓ v₀ hbor
      cases hlook
      have hle := ih hbor
      simpa [Hole.base] using Nat.le_trans (hf.borrowMut_le ℓ v) hle
    · rename_i ℓ v₀ hloan
      cases hlook
      have hle := ih hloan
      simpa [Hole.base] using Nat.le_trans (hf.loanShr_le ℓ v) hle
    · rename_i ℓ v₀ hloc
      cases hlook
      have hle := ih hloc
      simpa [Hole.base] using Nat.le_trans (hf.loc_le ℓ v) hle

theorem lookup_pos_imp_hasPos {f : Val → Nat} (hf : AdditiveMetric f)
    {Ω : State} {h : Hole} {v : Val} (hlook : Ω.lookup h = some v) (hpos : f v > 0) :
    Ω.HasPos f := by
  have hle := lookup_le_valAt_base hf hlook
  exact ⟨h.base, by omega⟩

theorem update_valAt {f : Val → Nat} (hf : AdditiveMetric f)
    {Ω Ω' : State} {h : Hole} {v w : Val}
    (hlook : Ω.lookup h = some v) (hupd : Ω.update h w = some Ω') :
    (Ω'.valAt f h.base + f v = Ω.valAt f h.base + f w) ∧
    (∀ id, id ≠ h.base → Ω'.valAt f id = Ω.valAt f id) := by
  induction h generalizing v w Ω' with
  | id i =>
    simp [lookup] at hlook
    simp [update] at hupd
    subst hupd
    refine ⟨?_, fun id hne => valAt_set_ne Ω f w hne⟩
    simp [Hole.base, valAt, set, hlook]
    omega
  | step h δ ih =>
    cases δ <;> simp only [lookup] at hlook <;> simp only [update] at hupd
    · split at hlook <;> try contradiction
      rename_i v₀ v₁ hpair
      cases hlook
      simp only [hpair] at hupd
      obtain ⟨heq, hne⟩ := ih hpair hupd
      refine ⟨?_, hne⟩
      have hp₁ := hf.pair v v₁
      have hp₂ := hf.pair w v₁
      simp only [Hole.base] at heq ⊢
      omega
    · split at hlook <;> try contradiction
      rename_i v₀ v₁ hpair
      cases hlook
      simp only [hpair] at hupd
      obtain ⟨heq, hne⟩ := ih hpair hupd
      refine ⟨?_, hne⟩
      have hp₁ := hf.pair v₀ v
      have hp₂ := hf.pair v₀ w
      simp only [Hole.base] at heq ⊢
      omega
    · split at hlook <;> try contradiction
      rename_i v₀ τ₁ hleft
      cases hlook
      simp only [hleft] at hupd
      obtain ⟨heq, hne⟩ := ih hleft hupd
      refine ⟨?_, hne⟩
      have hl₁ := hf.left v τ₁
      have hl₂ := hf.left w τ₁
      simp only [Hole.base] at heq ⊢
      omega
    · split at hlook <;> try contradiction
      rename_i v₀ τ₀ hright
      cases hlook
      simp only [hright] at hupd
      obtain ⟨heq, hne⟩ := ih hright hupd
      refine ⟨?_, hne⟩
      have hr₁ := hf.right v τ₀
      have hr₂ := hf.right w τ₀
      simp only [Hole.base] at heq ⊢
      omega
    · split at hlook <;> try contradiction
      rename_i ℓ v₀ hbor
      cases hlook
      simp only [hbor] at hupd
      obtain ⟨heq, hne⟩ := ih hbor hupd
      refine ⟨?_, hne⟩
      have hb := hf.borrowMut_add ℓ v w
      simp only [Hole.base] at heq ⊢
      omega
    · split at hlook <;> try contradiction
      rename_i ℓ v₀ hloan
      cases hlook
      simp only [hloan] at hupd
      obtain ⟨heq, hne⟩ := ih hloan hupd
      refine ⟨?_, hne⟩
      have hl := hf.loanShr_add ℓ v w
      simp only [Hole.base] at heq ⊢
      omega
    · split at hlook <;> try contradiction
      rename_i ℓ v₀ hloc
      cases hlook
      simp only [hloc] at hupd
      obtain ⟨heq, hne⟩ := ih hloc hupd
      refine ⟨?_, hne⟩
      have hl := hf.loc_add ℓ v w
      simp only [Hole.base] at heq ⊢
      omega

theorem update_hasPos_of_le {f : Val → Nat} (hf : AdditiveMetric f)
    {Ω Ω' : State} {h : Hole} {v w : Val}
    (hlook : Ω.lookup h = some v) (hupd : Ω.update h w = some Ω')
    (hle : f v ≤ f w) (hpos : Ω.HasPos f) :
    Ω'.HasPos f := by
  obtain ⟨heq, hne⟩ := update_valAt hf hlook hupd
  obtain ⟨id, hid⟩ := hpos
  by_cases hid_eq : id = h.base
  · subst hid_eq
    exact ⟨h.base, by omega⟩
  · exact ⟨id, by rw [hne id hid_eq]; exact hid⟩

theorem update_hasPos_of_pos {f : Val → Nat} (hf : AdditiveMetric f)
    {Ω Ω' : State} {h : Hole} {v w : Val}
    (hlook : Ω.lookup h = some v) (hupd : Ω.update h w = some Ω')
    (hw : f w > 0) :
    Ω'.HasPos f := by
  obtain ⟨heq, _⟩ := update_valAt hf hlook hupd
  have hle := lookup_le_valAt_base hf hlook
  exact ⟨h.base, by omega⟩

theorem update_hasPos_inv {f : Val → Nat} (hf : AdditiveMetric f)
    {Ω Ω' : State} {h : Hole} {v w : Val}
    (hlook : Ω.lookup h = some v) (hupd : Ω.update h w = some Ω')
    (hpos' : Ω'.HasPos f) :
    Ω.HasPos f ∨ f w > 0 := by
  obtain ⟨heq, hne⟩ := update_valAt hf hlook hupd
  obtain ⟨id, hid⟩ := hpos'
  by_cases hid_eq : id = h.base
  · subst hid_eq
    by_cases hw : f w > 0
    · exact Or.inr hw
    · exact Or.inl ⟨h.base, by omega⟩
  · rw [hne id hid_eq] at hid
    exact Or.inl ⟨id, hid⟩

theorem update_hasPos_inv_of_le {f : Val → Nat} (hf : AdditiveMetric f)
    {Ω Ω' : State} {h : Hole} {v w : Val}
    (hlook : Ω.lookup h = some v) (hupd : Ω.update h w = some Ω')
    (hle : f w ≤ f v) (hpos' : Ω'.HasPos f) :
    Ω.HasPos f := by
  obtain ⟨heq, hne⟩ := update_valAt hf hlook hupd
  obtain ⟨id, hid⟩ := hpos'
  by_cases hid_eq : id = h.base
  · subst hid_eq
    exact ⟨h.base, by omega⟩
  · rw [hne id hid_eq] at hid
    exact ⟨id, hid⟩

theorem atMostOne_mono {Ω Ω' : State} {f : Val → Nat}
    (h : Ω.AtMostOne f) (hle : ∀ id, Ω'.valAt f id ≤ Ω.valAt f id) :
    Ω'.AtMostOne f := by
  refine ⟨fun id => Nat.le_trans (hle id) (h.1 id), fun id₁ id₂ h₁ h₂ => ?_⟩
  exact h.2 id₁ id₂ (Nat.lt_of_lt_of_le h₁ (hle id₁)) (Nat.lt_of_lt_of_le h₂ (hle id₂))

theorem update_atMostOne_of_le {f : Val → Nat} (hf : AdditiveMetric f)
    {Ω Ω' : State} {h : Hole} {v w : Val}
    (hlook : Ω.lookup h = some v) (hupd : Ω.update h w = some Ω')
    (hle : f w ≤ f v) (hamo : Ω.AtMostOne f) :
    Ω'.AtMostOne f := by
  obtain ⟨heq, hne⟩ := update_valAt hf hlook hupd
  apply atMostOne_mono hamo
  intro id
  by_cases hid : id = h.base
  · subst hid; omega
  · rw [hne id hid]; exact Nat.le_refl _

theorem update_atMostOne_of_not_hasPos {f : Val → Nat} (hf : AdditiveMetric f)
    {Ω Ω' : State} {h : Hole} {v w : Val}
    (hlook : Ω.lookup h = some v) (hupd : Ω.update h w = some Ω')
    (hno : ¬ Ω.HasPos f) (hw : f w ≤ 1) :
    Ω'.AtMostOne f := by
  obtain ⟨heq, hne⟩ := update_valAt hf hlook hupd
  have hzero := (not_hasPos_iff Ω f).mp hno
  have hv_zero : f v = 0 := by
    have hle := lookup_le_valAt_base hf hlook
    rw [hzero h.base] at hle
    omega
  have hbase : Ω'.valAt f h.base = f w := by
    have := hzero h.base
    omega
  refine ⟨fun id => ?_, fun id₁ id₂ h₁ h₂ => ?_⟩
  · by_cases hid : id = h.base
    · subst hid; omega
    · rw [hne id hid, hzero id]; omega
  · have eq₁ : id₁ = h.base := by
      by_cases hne₁ : id₁ = h.base
      · exact hne₁
      · rw [hne id₁ hne₁, hzero id₁] at h₁
        omega
    have eq₂ : id₂ = h.base := by
      by_cases hne₂ : id₂ = h.base
      · exact hne₂
      · rw [hne id₂ hne₂, hzero id₂] at h₂
        omega
    exact eq₁.trans eq₂.symm

theorem update_zero_of_atMostOne {f : Val → Nat} (hf : AdditiveMetric f)
    {Ω Ω' : State} {h : Hole} {v w : Val}
    (hlook : Ω.lookup h = some v) (hupd : Ω.update h w = some Ω')
    (hamo : Ω.AtMostOne f) (hv : f v ≥ 1) (hw : f w = 0) :
    f v = 1 ∧ ¬ Ω'.HasPos f := by
  obtain ⟨heq, hne⟩ := update_valAt hf hlook hupd
  have hle := lookup_le_valAt_base hf hlook
  have hle1 := hamo.1 h.base
  have hv1 : f v = 1 := by omega
  refine ⟨hv1, (not_hasPos_iff Ω' f).mpr (fun id => ?_)⟩
  by_cases hid : id = h.base
  · subst hid; omega
  · rw [hne id hid]
    by_cases hpos : Ω.valAt f id = 0
    · exact hpos
    · have hgt : Ω.valAt f id > 0 := Nat.pos_of_ne_zero hpos
      have hgt_base : Ω.valAt f h.base > 0 := by omega
      exact False.elim (hid (hamo.2 id h.base hgt hgt_base))

theorem update_move_split {f : Val → Nat} (hf : AdditiveMetric f)
    {Ω Ω' : State} {h : Hole} {v w : Val}
    (hlook : Ω.lookup h = some v) (hupd : Ω.update h w = some Ω')
    (hamo : Ω.AtMostOne f) (hw : f w = 0) :
    Ω'.AtMostOne f ∧ f v ≤ 1 ∧ (f v > 0 → ¬ Ω'.HasPos f) := by
  have hamo' := update_atMostOne_of_le hf hlook hupd (by omega) hamo
  have hle := lookup_le_valAt_base hf hlook
  have hle1 := hamo.1 h.base
  refine ⟨hamo', by omega, fun hpos => ?_⟩
  exact (update_zero_of_atMostOne hf hlook hupd hamo hpos hw).2

/-! ### 5.3 Two-Identifier and Two-Hole Transfer Laws -/

theorem transfer_hasPos_and_atMostOne {Ω₀ Ω₁ : State} {f : Val → Nat} (i₁ i₂ : Ident)
    (hother : ∀ id, id ≠ i₁ → id ≠ i₂ → Ω₁.valAt f id = Ω₀.valAt f id)
    (hsum : Ω₁.valAt f i₁ + (if i₁ = i₂ then 0 else Ω₁.valAt f i₂) =
            Ω₀.valAt f i₁ + (if i₁ = i₂ then 0 else Ω₀.valAt f i₂)) :
    (Ω₁.HasPos f ↔ Ω₀.HasPos f) ∧ (Ω₀.AtMostOne f → Ω₁.AtMostOne f) := by
  have hpos_pair : (Ω₁.valAt f i₁ > 0 ∨ Ω₁.valAt f i₂ > 0) ↔
                  (Ω₀.valAt f i₁ > 0 ∨ Ω₀.valAt f i₂ > 0) := by
    by_cases heq : i₁ = i₂
    · subst heq
      simp only [↓reduceIte, Nat.add_zero, or_self] at hsum ⊢
      omega
    · simp only [heq, ↓reduceIte] at hsum
      omega
  constructor
  · constructor
    · rintro ⟨id, hid⟩
      by_cases h₁ : id = i₁
      · subst id
        rcases hpos_pair.mp (Or.inl hid) with h | h
        · exact ⟨i₁, h⟩
        · exact ⟨i₂, h⟩
      · by_cases h₂ : id = i₂
        · subst id
          rcases hpos_pair.mp (Or.inr hid) with h | h
          · exact ⟨i₁, h⟩
          · exact ⟨i₂, h⟩
        · rw [hother id h₁ h₂] at hid
          exact ⟨id, hid⟩
    · rintro ⟨id, hid⟩
      by_cases h₁ : id = i₁
      · subst id
        rcases hpos_pair.mpr (Or.inl hid) with h | h
        · exact ⟨i₁, h⟩
        · exact ⟨i₂, h⟩
      · by_cases h₂ : id = i₂
        · subst id
          rcases hpos_pair.mpr (Or.inr hid) with h | h
          · exact ⟨i₁, h⟩
          · exact ⟨i₂, h⟩
        · rw [← hother id h₁ h₂] at hid
          exact ⟨id, hid⟩
  · intro hamo
    have hpair_le1 : Ω₀.valAt f i₁ + (if i₁ = i₂ then 0 else Ω₀.valAt f i₂) ≤ 1 := by
      by_cases heq : i₁ = i₂
      · subst heq
        simpa using hamo.1 i₁
      · simp only [heq, ↓reduceIte]
        have hle₁ := hamo.1 i₁
        have hle₂ := hamo.1 i₂
        by_cases hp₁ : Ω₀.valAt f i₁ > 0
        · by_cases hp₂ : Ω₀.valAt f i₂ > 0
          · exact False.elim (heq (hamo.2 i₁ i₂ hp₁ hp₂))
          · omega
        · omega
    have hpair1_le1 : Ω₁.valAt f i₁ + (if i₁ = i₂ then 0 else Ω₁.valAt f i₂) ≤ 1 := by
      omega
    refine ⟨fun id => ?_, fun a b ha hb => ?_⟩
    · by_cases h₁ : id = i₁
      · subst id; omega
      · by_cases h₂ : id = i₂
        · subst id
          simp only [Ne.symm h₁, ↓reduceIte] at hpair1_le1
          omega
        · rw [hother id h₁ h₂]
          exact hamo.1 id
    · have h_in_or_old : ∀ x, Ω₁.valAt f x > 0 →
          ((x = i₁ ∨ x = i₂) ∧ (Ω₀.valAt f i₁ > 0 ∨ Ω₀.valAt f i₂ > 0)) ∨
          (x ≠ i₁ ∧ x ≠ i₂ ∧ Ω₀.valAt f x > 0) := by
        intro x hx
        by_cases hx₁ : x = i₁
        · subst x
          exact Or.inl ⟨Or.inl rfl, hpos_pair.mp (Or.inl hx)⟩
        · by_cases hx₂ : x = i₂
          · subst x
            exact Or.inl ⟨Or.inr rfl, hpos_pair.mp (Or.inr hx)⟩
          · rw [hother x hx₁ hx₂] at hx
            exact Or.inr ⟨hx₁, hx₂, hx⟩
      rcases h_in_or_old a ha with ⟨ha_in, hp_a⟩ | ⟨ha₁, ha₂, ha₀⟩ <;>
      rcases h_in_or_old b hb with ⟨hb_in, hp_b⟩ | ⟨hb₁, hb₂, hb₀⟩
      · by_cases heq : i₁ = i₂
        · rcases ha_in with rfl | rfl <;> rcases hb_in with rfl | rfl <;> first | rfl | exact heq | exact heq.symm
        · simp only [heq, ↓reduceIte] at hpair1_le1
          rcases ha_in with rfl | rfl <;> rcases hb_in with rfl | rfl
          · rfl
          · omega
          · omega
          · rfl
      · rcases hp_a with hp₀ | hp₀
        · exact False.elim (hb₁ (hamo.2 b i₁ hb₀ hp₀))
        · exact False.elim (hb₂ (hamo.2 b i₂ hb₀ hp₀))
      · rcases hp_b with hp₀ | hp₀
        · exact False.elim (ha₁ (hamo.2 a i₁ ha₀ hp₀))
        · exact False.elim (ha₂ (hamo.2 a i₂ ha₀ hp₀))
      · exact hamo.2 a b ha₀ hb₀

theorem two_update_valAt {f : Val → Nat} (hf : AdditiveMetric f)
    {Ω Ω₁ Ω' : State} {h₁ h₂ : Hole} {v₁ w₁ v₂ w₂ : Val}
    (hlook₁ : Ω.lookup h₁ = some v₁) (hupd₁ : Ω.update h₁ w₁ = some Ω₁)
    (hlook₂ : Ω₁.lookup h₂ = some v₂) (hupd₂ : Ω₁.update h₂ w₂ = some Ω') :
    (∀ id, id ≠ h₁.base → id ≠ h₂.base → Ω'.valAt f id = Ω.valAt f id) ∧
    (Ω'.valAt f h₁.base + (if h₁.base = h₂.base then 0 else Ω'.valAt f h₂.base)) + (f v₁ + f v₂) =
      (Ω.valAt f h₁.base + (if h₁.base = h₂.base then 0 else Ω.valAt f h₂.base)) + (f w₁ + f w₂) := by
  obtain ⟨heq₁, hne₁⟩ := update_valAt hf hlook₁ hupd₁
  obtain ⟨heq₂, hne₂⟩ := update_valAt hf hlook₂ hupd₂
  refine ⟨fun id hid₁ hid₂ => by rw [hne₂ id hid₂, hne₁ id hid₁], ?_⟩
  by_cases hbase : h₁.base = h₂.base
  · simp only [hbase, ↓reduceIte, Nat.add_zero] at heq₁ ⊢
    omega
  · have h₁_eq := hne₂ h₁.base hbase
    have h₂_eq := hne₁ h₂.base (Ne.symm hbase)
    simp only [hbase, ↓reduceIte]
    omega

theorem two_update_transfer {f : Val → Nat} (hf : AdditiveMetric f)
    {Ω Ω₁ Ω' : State} {h₁ h₂ : Hole} {v₁ w₁ v₂ w₂ : Val}
    (hlook₁ : Ω.lookup h₁ = some v₁) (hupd₁ : Ω.update h₁ w₁ = some Ω₁)
    (hlook₂ : Ω₁.lookup h₂ = some v₂) (hupd₂ : Ω₁.update h₂ w₂ = some Ω')
    (hsum_val : f w₁ + f w₂ = f v₁ + f v₂) :
    (Ω'.HasPos f ↔ Ω.HasPos f) ∧ (Ω.AtMostOne f → Ω'.AtMostOne f) := by
  obtain ⟨hother, hsum⟩ := two_update_valAt hf hlook₁ hupd₁ hlook₂ hupd₂
  exact transfer_hasPos_and_atMostOne h₁.base h₂.base hother (by omega)

theorem two_update_parallel_transfer {f : Val → Nat} (hf : AdditiveMetric f)
    {Ω Ω₁ Ω₂ Ω₃ Ω' : State} {h₁ h₂ : Hole} {v₁ w₁' w₁ v₂ w₂' w₂ : Val}
    (hlook₁ : Ω.lookup h₁ = some v₁)
    (hclear₁ : Ω.update h₁ w₁' = some Ω₁)
    (hlook₂_clear : Ω₁.lookup h₂ = some v₂)
    (hclear₂ : Ω₁.update h₂ w₂' = some Ω₂)
    (hupd₁ : Ω.update h₁ w₁ = some Ω₃)
    (hlook₂_upd : Ω₃.lookup h₂ = some v₂)
    (hupd₂ : Ω₃.update h₂ w₂ = some Ω')
    (hsum_val : f w₁ + f w₂ = f w₁' + f w₂') :
    (Ω'.HasPos f ↔ Ω₂.HasPos f) ∧ (Ω₂.AtMostOne f → Ω'.AtMostOne f) := by
  obtain ⟨hother₂, hsum₂⟩ := two_update_valAt hf hlook₁ hclear₁ hlook₂_clear hclear₂
  obtain ⟨hother', hsum'⟩ := two_update_valAt hf hlook₁ hupd₁ hlook₂_upd hupd₂
  apply transfer_hasPos_and_atMostOne h₁.base h₂.base
  · intro id hid₁ hid₂
    rw [hother' id hid₁ hid₂, hother₂ id hid₁ hid₂]
  · omega

/-!
================================================================================
## Section 6: State Value Well-Formedness (`State.wfVals`) & Place Resolution
================================================================================
-/

/-! ### 6.1 Lookup and Update Preservation for `State.wfVals` -/

theorem wfVals_empty : State.empty.wfVals := by
  intro _ _ h
  cases h

theorem wfVals_imp_isLLBC {Ω : State} (hΩ : Ω.wfVals) : Ω.isLLBC :=
  fun id v h => Val.wf_imp_isLLBC (hΩ id v h)

theorem wfVals_set {Ω : State} (hΩ : Ω.wfVals) (id : Ident) {w : Val} (hw : w.wf = Bool.true) :
    (Ω.set id w).wfVals := by
  intro id' v h
  simp only [set_apply] at h
  split at h
  · cases h; exact hw
  · exact hΩ id' v h

theorem wfVals_erase {Ω : State} (hΩ : Ω.wfVals) (id : Ident) :
    (Ω.erase id).wfVals := by
  intro id' v h
  simp only [erase_apply] at h
  split at h
  · cases h
  · exact hΩ id' v h

theorem lookup_wf {Ω : State} (hΩ : Ω.wfVals) {h : Hole} {v : Val}
    (hlook : Ω.lookup h = some v) : v.wf = Bool.true := by
  induction h generalizing v with
  | id i => exact hΩ i v hlook
  | step h δ ih =>
    cases δ <;> simp only [lookup] at hlook <;> split at hlook <;> try contradiction
    · rename_i v₀ v₁ hpair
      cases hlook
      have hp := ih hpair
      simp [Val.wf] at hp
      exact hp.1
    · rename_i v₀ v₁ hpair
      cases hlook
      have hp := ih hpair
      simp [Val.wf] at hp
      exact hp.2
    · rename_i v₀ hleft
      cases hlook
      have hl := ih hleft
      simpa [Val.wf] using hl
    · rename_i v₀ hright
      cases hlook
      have hr := ih hright
      simpa [Val.wf] using hr
    · rename_i ℓ v₀ hbor
      cases hlook
      have hb := ih hbor
      simp [Val.wf] at hb
      exact hb.2
    · rename_i ℓ v₀ hloan
      cases hlook
      have hl := ih hloan
      simp [Val.wf] at hl
      exact hl.2
    · rename_i ℓ v₀ hloc
      have hl := ih hloc
      simp [Val.wf] at hl

theorem lookup_noBot_of_insideBorrowedValue {Ω : State} (hΩ : Ω.wfVals) {h : Hole} {v : Val}
    (hlook : Ω.lookup h = some v) (hbor : h.insideBorrowedValue = Bool.true) :
    v.noBot = Bool.true := by
  induction h generalizing v with
  | id i => simp [Hole.insideBorrowedValue] at hbor
  | step h δ ih =>
    simp [Hole.insideBorrowedValue] at hbor
    cases δ <;> simp only [lookup] at hlook <;> split at hlook <;> try contradiction
    · rename_i v₀ v₁ hpair
      cases hlook
      simp [ValStep.isBorrowed] at hbor
      have hp := ih hpair hbor
      simp [Val.noBot] at hp
      exact hp.1
    · rename_i v₀ v₁ hpair
      cases hlook
      simp [ValStep.isBorrowed] at hbor
      have hp := ih hpair hbor
      simp [Val.noBot] at hp
      exact hp.2
    · rename_i v₀ hleft
      cases hlook
      simp [ValStep.isBorrowed] at hbor
      have hl := ih hleft hbor
      simpa [Val.noBot] using hl
    · rename_i v₀ hright
      cases hlook
      simp [ValStep.isBorrowed] at hbor
      have hr := ih hright hbor
      simpa [Val.noBot] using hr
    · rename_i ℓ v₀ hbm
      cases hlook
      have hwf := lookup_wf hΩ hbm
      simp [Val.wf] at hwf
      exact hwf.1
    · rename_i ℓ v₀ hls
      cases hlook
      have hwf := lookup_wf hΩ hls
      simp [Val.wf] at hwf
      exact Val.canTakeImmBor_imp_noBot hwf.1.2
    · rename_i ℓ v₀ hloc
      have hwf := lookup_wf hΩ hloc
      simp [Val.wf] at hwf

theorem lookup_canTakeImmBor_of_insideSharedValue {Ω : State} (hΩ : Ω.wfVals) {h : Hole} {v : Val}
    (hlook : Ω.lookup h = some v) (hshr : h.insideSharedValue = Bool.true) :
    v.canTakeImmBor = Bool.true := by
  induction h generalizing v with
  | id i => simp [Hole.insideSharedValue] at hshr
  | step h δ ih =>
    simp [Hole.insideSharedValue] at hshr
    cases δ <;> simp only [lookup] at hlook <;> split at hlook <;> try contradiction
    · rename_i v₀ v₁ hpair
      cases hlook
      simp [ValStep.isShared] at hshr
      have hp := ih hpair hshr
      simp [Val.canTakeImmBor] at hp
      exact hp.1
    · rename_i v₀ v₁ hpair
      cases hlook
      simp [ValStep.isShared] at hshr
      have hp := ih hpair hshr
      simp [Val.canTakeImmBor] at hp
      exact hp.2
    · rename_i v₀ hleft
      cases hlook
      simp [ValStep.isShared] at hshr
      have hl := ih hleft hshr
      simpa [Val.canTakeImmBor] using hl
    · rename_i v₀ hright
      cases hlook
      simp [ValStep.isShared] at hshr
      have hr := ih hright hshr
      simpa [Val.canTakeImmBor] using hr
    · rename_i ℓ v₀ hbm
      cases hlook
      simp [ValStep.isShared] at hshr
      have hb := ih hbm hshr
      simpa [Val.canTakeImmBor] using hb
    · rename_i ℓ v₀ hls
      cases hlook
      have hwf := lookup_wf hΩ hls
      simp [Val.wf] at hwf
      exact hwf.1.2
    · rename_i ℓ v₀ hloc
      have hwf := lookup_wf hΩ hloc
      simp [Val.wf] at hwf

theorem not_insideSharedValue_of_lookup_loanMut {Ω : State} (hΩ : Ω.wfVals) {h : Hole} {ℓ : Loan} {τ : Ty}
    (hlook : Ω.lookup h = some (.loanMut ℓ τ)) :
    h.insideSharedValue = Bool.false := by
  cases hshr : h.insideSharedValue
  · rfl
  · have hbad := lookup_canTakeImmBor_of_insideSharedValue hΩ hlook hshr
    simp [Val.canTakeImmBor] at hbad

theorem not_insideSharedValue_of_lookup_borrowRes {Ω : State} (hΩ : Ω.wfVals) {h : Hole} {ℓ : Loan}
    (hlook : Ω.lookup h = some (.borrowRes ℓ)) :
    h.insideSharedValue = Bool.false := by
  cases hshr : h.insideSharedValue
  · rfl
  · have hbad := lookup_canTakeImmBor_of_insideSharedValue hΩ hlook hshr
    simp [Val.canTakeImmBor] at hbad

theorem Hole.insideSharedValue_imp_insideBorrowedValue {h : Hole}
    (hshr : h.insideSharedValue = Bool.true) :
    h.insideBorrowedValue = Bool.true := by
  induction h with
  | id i => simp [Hole.insideSharedValue] at hshr
  | step h δ ih =>
    simp [Hole.insideSharedValue] at hshr
    simp [Hole.insideBorrowedValue]
    rcases hshr with hδ | hshr
    · cases δ <;> simp [ValStep.isShared, ValStep.isBorrowed] at hδ ⊢
    · exact Or.inr (ih hshr)

theorem update_wfVals {Ω Ω' : State} (hΩ : Ω.wfVals) {h : Hole} {w : Val}
    (hupd : Ω.update h w = some Ω')
    (hw : w.wf = Bool.true)
    (hbor : h.insideBorrowedValue = Bool.true → w.noBot = Bool.true)
    (hshr : h.insideSharedValue = Bool.true → w.canTakeImmBor = Bool.true)
    (hnest : ∀ h₀, h = .step h₀ .loanShr → w.isLoanShr = Bool.false) :
    Ω'.wfVals := by
  induction h generalizing w Ω' with
  | id i =>
    simp [update] at hupd
    subst hupd
    exact wfVals_set hΩ i hw
  | step h δ ih =>
    cases δ <;> simp only [update] at hupd <;> split at hupd <;> try contradiction
    · rename_i v₀ v₁ hpair
      have hp_wf := lookup_wf hΩ hpair
      simp [Val.wf] at hp_wf
      apply ih hupd (by simp [Val.wf, hw, hp_wf.2])
      · intro hb
        have hb' : (h.step .fst).insideBorrowedValue = Bool.true := by
          simp [Hole.insideBorrowedValue, hb]
        have hp_nb := lookup_noBot_of_insideBorrowedValue hΩ hpair hb
        simp [Val.noBot] at hp_nb
        simp [Val.noBot, hbor hb', hp_nb.2]
      · intro hs
        have hs' : (h.step .fst).insideSharedValue = Bool.true := by
          simp [Hole.insideSharedValue, hs]
        have hp_imm := lookup_canTakeImmBor_of_insideSharedValue hΩ hpair hs
        simp [Val.canTakeImmBor] at hp_imm
        simp [Val.canTakeImmBor, hshr hs', hp_imm.2]
      · intro _ _; rfl
    · rename_i v₀ v₁ hpair
      have hp_wf := lookup_wf hΩ hpair
      simp [Val.wf] at hp_wf
      apply ih hupd (by simp [Val.wf, hp_wf.1, hw])
      · intro hb
        have hb' : (h.step .snd).insideBorrowedValue = Bool.true := by
          simp [Hole.insideBorrowedValue, hb]
        have hp_nb := lookup_noBot_of_insideBorrowedValue hΩ hpair hb
        simp [Val.noBot] at hp_nb
        simp [Val.noBot, hp_nb.1, hbor hb']
      · intro hs
        have hs' : (h.step .snd).insideSharedValue = Bool.true := by
          simp [Hole.insideSharedValue, hs]
        have hp_imm := lookup_canTakeImmBor_of_insideSharedValue hΩ hpair hs
        simp [Val.canTakeImmBor] at hp_imm
        simp [Val.canTakeImmBor, hp_imm.1, hshr hs']
      · intro _ _; rfl
    · rename_i v₀ hleft
      apply ih hupd (by simpa [Val.wf] using hw)
      · intro hb
        have hb' : (h.step .left).insideBorrowedValue = Bool.true := by
          simp [Hole.insideBorrowedValue, hb]
        simpa [Val.noBot] using hbor hb'
      · intro hs
        have hs' : (h.step .left).insideSharedValue = Bool.true := by
          simp [Hole.insideSharedValue, hs]
        simpa [Val.canTakeImmBor] using hshr hs'
      · intro _ _; rfl
    · rename_i v₀ hright
      apply ih hupd (by simpa [Val.wf] using hw)
      · intro hb
        have hb' : (h.step .right).insideBorrowedValue = Bool.true := by
          simp [Hole.insideBorrowedValue, hb]
        simpa [Val.noBot] using hbor hb'
      · intro hs
        have hs' : (h.step .right).insideSharedValue = Bool.true := by
          simp [Hole.insideSharedValue, hs]
        simpa [Val.canTakeImmBor] using hshr hs'
      · intro _ _; rfl
    · rename_i ℓ v₀ hbm
      have hb' : (h.step .borrowMut).insideBorrowedValue = Bool.true := by
        simp [Hole.insideBorrowedValue, ValStep.isBorrowed]
      have hnb := hbor hb'
      apply ih hupd (by simp [Val.wf, hnb, hw])
      · intro _; simpa [Val.noBot] using hnb
      · intro hs
        have hs' : (h.step .borrowMut).insideSharedValue = Bool.true := by
          simp [Hole.insideSharedValue, hs]
        simpa [Val.canTakeImmBor] using hshr hs'
      · intro _ _; rfl
    · rename_i ℓ v₀ hls
      have hs' : (h.step .loanShr).insideSharedValue = Bool.true := by
        simp [Hole.insideSharedValue, ValStep.isShared]
      have himm := hshr hs'
      have hnot_ls := hnest h rfl
      apply ih hupd (by simp [Val.wf, hnot_ls, himm, hw])
      · intro _; simpa [Val.noBot] using Val.canTakeImmBor_imp_noBot himm
      · intro _; simpa [Val.canTakeImmBor] using himm
      · intro h₀ heq
        subst heq
        simp [lookup] at hls
        split at hls <;> try contradiction
        rename_i ℓ₀ v₀' hls₀
        cases hls
        have hwf₀ := lookup_wf hΩ hls₀
        simp [Val.wf, Val.isLoanShr] at hwf₀
    · rename_i ℓ v₀ hloc
      have hwf := lookup_wf hΩ hloc
      simp [Val.wf] at hwf

theorem update_wfVals_of_not_insideBorrowedValue {Ω Ω' : State} (hΩ : Ω.wfVals) {h : Hole} {w : Val}
    (hupd : Ω.update h w = some Ω') (hw : w.wf = Bool.true)
    (hnot : h.insideBorrowedValue = Bool.false) :
    Ω'.wfVals := by
  apply update_wfVals hΩ hupd hw
  · intro hb; rw [hnot] at hb; cases hb
  · intro hs
    have hb := Hole.insideSharedValue_imp_insideBorrowedValue hs
    rw [hnot] at hb; cases hb
  · intro h₀ heq
    have hs : h.insideSharedValue = Bool.true := by
      subst heq; simp [Hole.insideSharedValue, ValStep.isShared]
    have hb := Hole.insideSharedValue_imp_insideBorrowedValue hs
    rw [hnot] at hb; cases hb

theorem update_wfVals_of_not_insideSharedValue {Ω Ω' : State} (hΩ : Ω.wfVals) {h : Hole} {w : Val}
    (hupd : Ω.update h w = some Ω') (hw : w.wf = Bool.true) (hnb : w.noBot = Bool.true)
    (hnot : h.insideSharedValue = Bool.false) :
    Ω'.wfVals := by
  apply update_wfVals hΩ hupd hw
  · intro _; exact hnb
  · intro hs; rw [hnot] at hs; cases hs
  · intro h₀ heq
    have hs : h.insideSharedValue = Bool.true := by
      subst heq; simp [Hole.insideSharedValue, ValStep.isShared]
    rw [hnot] at hs; cases hs

theorem update_wfVals_of_canTakeImmBor {Ω Ω' : State} (hΩ : Ω.wfVals) {h : Hole} {w : Val}
    (hupd : Ω.update h w = some Ω') (hw : w.wf = Bool.true) (himm : w.canTakeImmBor = Bool.true)
    (hnest : ∀ h₀, h = .step h₀ .loanShr → w.isLoanShr = Bool.false) :
    Ω'.wfVals := by
  apply update_wfVals hΩ hupd hw
  · intro _; exact Val.canTakeImmBor_imp_noBot himm
  · intro _; exact himm
  · exact hnest

end State

/-! ### 6.2 Place Resolution Capability and Hole Invariants -/

/-- Resolving a place with `.mov` capability in LLBC never yields a hole inside a borrowed value. -/
theorem resolvePlace_mov_not_insideBorrowedValue {Ω : State} {p : Place} {h : Hole}
    (hres : ResolvePlace .llbc Ω .mov p h) :
    h.insideBorrowedValue = Bool.false := by
  induction p generalizing h with
  | var x _ =>
    cases hres
    rfl
  | deref p _ =>
    cases hres with
    | derefMutBorrow _ hk => rcases hk with hk | hk <;> cases hk
    | derefPtrLocVal hm => rcases hm with hm | hm <;> cases hm
    | derefPtrLoc hm => rcases hm with hm | hm <;> cases hm
  | proj p f ih =>
    cases hres with
    | projPairFst hp _ =>
      cases hp with
      | sub hp' => simpa [Hole.insideBorrowedValue, ValStep.isBorrowed] using ih hp'
    | projPairSnd hp _ =>
      cases hp with
      | sub hp' => simpa [Hole.insideBorrowedValue, ValStep.isBorrowed] using ih hp'
    | projSumLeft hp _ =>
      cases hp with
      | sub hp' => simpa [Hole.insideBorrowedValue, ValStep.isBorrowed] using ih hp'
    | projSumRight hp _ =>
      cases hp with
      | sub hp' => simpa [Hole.insideBorrowedValue, ValStep.isBorrowed] using ih hp'

/-- Resolving a place with `.mut` capability in LLBC never yields a hole inside a shared loan. -/
theorem resolvePlace_mut_not_insideSharedValue {Ω : State} {p : Place} {h : Hole}
    (hres : ResolvePlace .llbc Ω .mut p h) :
    h.insideSharedValue = Bool.false := by
  induction p generalizing h with
  | var x _ =>
    cases hres
    rfl
  | deref p ih =>
    cases hres with
    | derefMutBorrow _ _ hp _ =>
      cases hp with
      | sub hp' => simpa [Hole.insideSharedValue, ValStep.isShared] using ih hp'
    | derefPtrLocVal hm => rcases hm with hm | hm <;> cases hm
    | derefPtrLoc hm => rcases hm with hm | hm <;> cases hm
  | proj p f ih =>
    cases hres with
    | projPairFst hp _ =>
      cases hp with
      | sub hp' => simpa [Hole.insideSharedValue, ValStep.isShared] using ih hp'
    | projPairSnd hp _ =>
      cases hp with
      | sub hp' => simpa [Hole.insideSharedValue, ValStep.isShared] using ih hp'
    | projSumLeft hp _ =>
      cases hp with
      | sub hp' => simpa [Hole.insideSharedValue, ValStep.isShared] using ih hp'
    | projSumRight hp _ =>
      cases hp with
      | sub hp' => simpa [Hole.insideSharedValue, ValStep.isShared] using ih hp'

/-- If `ResolvePlace .llbc` returns a hole ending in `.loanShr`, that hole must itself hold a `loan^s`. -/
theorem resolvePlace_step_loanShr_imp {Ω : State} {k : Cap} {p : Place} {h : Hole}
    (hres : ResolvePlace .llbc Ω k p h) :
    ∀ h₀, h = .step h₀ .loanShr → ∃ ℓ v, Ω.lookup h = some (.loanShr ℓ v) := by
  intro h₀ heq
  cases hres with
  | base => cases heq
  | projPairFst => cases heq
  | projPairSnd => cases heq
  | projSumLeft => cases heq
  | projSumRight => cases heq
  | derefMutBorrow => cases heq
  | derefSharedBorrow _ _ _ hloan => exact ⟨_, _, hloan⟩
  | derefPtrLocVal hm => rcases hm with hm | hm <;> cases hm
  | derefPtrLoc hm => rcases hm with hm | hm <;> cases hm
  | derefPtrSharedLoan hm => cases hm

/-- In a state with well-formed values (`Ω.wfVals`), `ResolvePlace .llbc` never returns a hole
    whose last step is `.loanShr` (because shared loans cannot be directly nested). -/
theorem resolvePlace_not_step_loanShr_of_wfVals {Ω : State} (hΩ : Ω.wfVals)
    {k : Cap} {p : Place} {h : Hole} (hres : ResolvePlace .llbc Ω k p h) :
    ∀ h₀, h ≠ .step h₀ .loanShr := by
  intro h₀ heq
  obtain ⟨ℓ, v, hloan⟩ := resolvePlace_step_loanShr_imp hres h₀ heq
  subst heq
  simp [State.lookup] at hloan
  split at hloan <;> try contradiction
  rename_i ℓ₀ v₀ hls₀
  cases hloan
  have hwf := Ω.lookup_wf hΩ hls₀
  simp [Val.wf, Val.isLoanShr] at hwf

/-! ============================================================================
    ## Section 7: Properties of Valid States (`State.WF`) & Empty State Theorem
    ============================================================================ -/

namespace State

/-! ### 7.1 Fresh Loans and Hole Existence Helpers -/

theorem containsBorrowShrRes_iff_hasPos (Ω : State) (ℓ : Loan) :
    Ω.containsBorrowShrRes ℓ ↔ Ω.HasPos (Val.countBorrowShrRes ℓ) := by
  constructor
  · rintro ⟨id, v, hid, hv⟩
    rw [Val.containsBorrowShrRes_iff_countBorrowShrRes_pos] at hv
    exact ⟨id, by simpa [valAt, hid] using hv⟩
  · rintro ⟨id, hid⟩
    simp only [valAt] at hid
    split at hid <;> try omega
    rename_i v heq
    exact ⟨id, v, heq, (Val.containsBorrowShrRes_iff_countBorrowShrRes_pos v ℓ).mpr hid⟩

theorem freshLoan_not_hasPos {Ω : State} {ℓ : Loan} (hfresh : Ω.FreshLoan ℓ) :
    ¬ Ω.HasPos (Val.countLoanMut ℓ) ∧
    ¬ Ω.HasPos (Val.countBorrowMut ℓ) ∧
    ¬ Ω.HasPos (Val.countLoanShr ℓ) ∧
    ¬ Ω.HasPos (Val.countBorrowShrRes ℓ) := by
  have hno : ∀ id v, Ω id = some v → v.containsLoan ℓ = Bool.false := by
    intro id v hid
    cases hc : v.containsLoan ℓ
    · rfl
    · exact False.elim (hfresh ⟨id, v, hid, hc⟩)
  refine ⟨?_, ?_, ?_, ?_⟩
  all_goals
    rintro ⟨id, hid⟩
    simp only [valAt] at hid
    split at hid <;> try omega
    rename_i v heq
    have ⟨c₁, c₂, c₃, c₄⟩ := Val.counts_eq_zero_of_containsLoan_false (hno id v heq)
    omega

theorem freshLoan_lookup_counts_zero {Ω : State} {h : Hole} {v : Val} {ℓ : Loan}
    (hfresh : Ω.FreshLoan ℓ) (hlook : Ω.lookup h = some v) :
    v.countLoanMut ℓ = 0 ∧ v.countBorrowMut ℓ = 0 ∧
    v.countLoanShr ℓ = 0 ∧ v.countBorrowShrRes ℓ = 0 := by
  have ⟨h₁, h₂, h₃, h₄⟩ := freshLoan_not_hasPos hfresh
  have z₁ := (not_hasPos_iff Ω _).mp h₁ h.base
  have z₂ := (not_hasPos_iff Ω _).mp h₂ h.base
  have z₃ := (not_hasPos_iff Ω _).mp h₃ h.base
  have z₄ := (not_hasPos_iff Ω _).mp h₄ h.base
  have l₁ := lookup_le_valAt_base (AdditiveMetric.countLoanMut ℓ) hlook
  have l₂ := lookup_le_valAt_base (AdditiveMetric.countBorrowMut ℓ) hlook
  have l₃ := lookup_le_valAt_base (AdditiveMetric.countLoanShr ℓ) hlook
  have l₄ := lookup_le_valAt_base (AdditiveMetric.countBorrowShrRes ℓ) hlook
  omega

/-- If `v.countLoanMut ℓ > 0` for a pure LLBC value `v` at hole `h`, there is a sub-hole holding `loan^m ℓ`. -/
theorem exists_hole_of_countLoanMut_pos {Ω : State} {h : Hole} {v : Val} {ℓ : Loan}
    (hlook : Ω.lookup h = some v) (hpos : v.countLoanMut ℓ > 0) (hisLLBC : v.isLLBC = Bool.true) :
    ∃ h' τ, Ω.lookup h' = some (.loanMut ℓ τ) := by
  induction v generalizing h with
  | lit _ | bot _ | borrowShr _ | borrowRes _ | ptr _ =>
    simp [Val.countLoanMut] at hpos
  | loc _ _ =>
    simp [Val.isLLBC] at hisLLBC
  | loanMut ℓ' τ =>
    by_cases heq : ℓ = ℓ'
    · subst heq; exact ⟨h, τ, hlook⟩
    · simp [Val.countLoanMut, heq] at hpos
  | left v _ ih =>
    simp [Val.countLoanMut] at hpos
    simp [Val.isLLBC] at hisLLBC
    exact ih (h := h.step .left) (by simp [lookup, hlook]) hpos hisLLBC
  | right v _ ih =>
    simp [Val.countLoanMut] at hpos
    simp [Val.isLLBC] at hisLLBC
    exact ih (h := h.step .right) (by simp [lookup, hlook]) hpos hisLLBC
  | borrowMut ℓ' v ih =>
    simp [Val.countLoanMut] at hpos
    simp [Val.isLLBC] at hisLLBC
    exact ih (h := h.step .borrowMut) (by simp [lookup, hlook]) hpos hisLLBC
  | loanShr ℓ' v ih =>
    simp [Val.countLoanMut] at hpos
    simp [Val.isLLBC] at hisLLBC
    exact ih (h := h.step .loanShr) (by simp [lookup, hlook]) hpos hisLLBC
  | pair v₀ v₁ ih₀ ih₁ =>
    simp [Val.countLoanMut] at hpos
    simp [Val.isLLBC] at hisLLBC
    by_cases h₀ : v₀.countLoanMut ℓ > 0
    · exact ih₀ (h := h.step .fst) (by simp [lookup, hlook]) h₀ hisLLBC.1
    · have h₁ : v₁.countLoanMut ℓ > 0 := by omega
      exact ih₁ (h := h.step .snd) (by simp [lookup, hlook]) h₁ hisLLBC.2

/-- If `v.countLoanShr ℓ > 0` for a pure LLBC value `v` at hole `h`, there is a sub-hole holding `loan^s ℓ w`. -/
theorem exists_hole_of_countLoanShr_pos {Ω : State} {h : Hole} {v : Val} {ℓ : Loan}
    (hlook : Ω.lookup h = some v) (hpos : v.countLoanShr ℓ > 0) (hisLLBC : v.isLLBC = Bool.true) :
    ∃ h' w, Ω.lookup h' = some (.loanShr ℓ w) := by
  induction v generalizing h with
  | lit _ | bot _ | loanMut _ _ | borrowShr _ | borrowRes _ | ptr _ =>
    simp [Val.countLoanShr] at hpos
  | loc _ _ =>
    simp [Val.isLLBC] at hisLLBC
  | left v _ ih =>
    simp [Val.countLoanShr] at hpos
    simp [Val.isLLBC] at hisLLBC
    exact ih (h := h.step .left) (by simp [lookup, hlook]) hpos hisLLBC
  | right v _ ih =>
    simp [Val.countLoanShr] at hpos
    simp [Val.isLLBC] at hisLLBC
    exact ih (h := h.step .right) (by simp [lookup, hlook]) hpos hisLLBC
  | borrowMut ℓ' v ih =>
    simp [Val.countLoanShr] at hpos
    simp [Val.isLLBC] at hisLLBC
    exact ih (h := h.step .borrowMut) (by simp [lookup, hlook]) hpos hisLLBC
  | loanShr ℓ' v ih =>
    simp [Val.isLLBC] at hisLLBC
    by_cases heq : ℓ = ℓ'
    · subst heq
      exact ⟨h, v, hlook⟩
    · simp [Val.countLoanShr, heq] at hpos
      exact ih (h := h.step .loanShr) (by simp [lookup, hlook]) hpos hisLLBC
  | pair v₀ v₁ ih₀ ih₁ =>
    simp [Val.countLoanShr] at hpos
    simp [Val.isLLBC] at hisLLBC
    by_cases h₀ : v₀.countLoanShr ℓ > 0
    · exact ih₀ (h := h.step .fst) (by simp [lookup, hlook]) h₀ hisLLBC.1
    · have h₁ : v₁.countLoanShr ℓ > 0 := by omega
      exact ih₁ (h := h.step .snd) (by simp [lookup, hlook]) h₁ hisLLBC.2

/-! ### 7.2 Empty State Validity and Sanity Properties of `State.WF` -/

/-- The empty state is well-formed. -/
theorem WF.empty : State.empty.WF where
  wfVals := wfVals_empty
  borrowMut_has_loanMut _ h := False.elim (not_hasPos_empty _ h)
  borrowShrRes_has_loanShr _ h := False.elim (not_hasPos_empty _ h)
  loanMut_disjoint_loanShr _ h := not_hasPos_empty _ h.1
  unique_loanMut _ := atMostOne_empty _
  unique_borrowMut _ := atMostOne_empty _
  unique_loanShr _ := atMostOne_empty _

/-- Every well-formed state is a pure LLBC state. -/
theorem WF.isLLBC {Ω : State} (hΩ : Ω.WF) : Ω.isLLBC :=
  wfVals_imp_isLLBC hΩ.wfVals

/-- Looking up any hole in a well-formed state yields a well-formed value. -/
theorem WF.lookup_wf {Ω : State} (hΩ : Ω.WF) {h : Hole} {v : Val}
    (hlook : Ω.lookup h = some v) : v.wf = Bool.true :=
  State.lookup_wf hΩ.wfVals hlook

/-- A well-formed state never contains directly nested shared loans `loan^s ℓ₁ (loan^s ℓ₂ v)`. -/
theorem WF.no_nested_loanShr {Ω : State} (hΩ : Ω.WF) (h : Hole) (ℓ₁ ℓ₂ : Loan) (v : Val) :
    Ω.lookup h ≠ some (.loanShr ℓ₁ (.loanShr ℓ₂ v)) := by
  intro hlook
  have hwf := hΩ.lookup_wf hlook
  simp [Val.wf, Val.isLoanShr] at hwf

/-- Every hole holding `borrow^m ℓ v` in a well-formed state has a corresponding hole holding `loan^m ℓ`. -/
theorem WF.borrowMut_hole_has_loanMut_hole {Ω : State} (hΩ : Ω.WF) {h : Hole} {ℓ : Loan} {v : Val}
    (hlook : Ω.lookup h = some (.borrowMut ℓ v)) :
    ∃ h_loan τ, Ω.lookup h_loan = some (.loanMut ℓ τ) := by
  have hpos_bm : Ω.HasPos (Val.countBorrowMut ℓ) :=
    lookup_pos_imp_hasPos (AdditiveMetric.countBorrowMut ℓ) hlook (by simp [Val.countBorrowMut]; omega)
  obtain ⟨id, hid⟩ := hΩ.borrowMut_has_loanMut ℓ hpos_bm
  simp only [valAt] at hid
  split at hid <;> try omega
  rename_i w heq
  exact exists_hole_of_countLoanMut_pos (h := .id id) heq hid (hΩ.isLLBC id w heq)

/-- Every hole holding `borrow^s ℓ` in a well-formed state has a corresponding hole holding `loan^s ℓ v`. -/
theorem WF.borrowShr_hole_has_loanShr_hole {Ω : State} (hΩ : Ω.WF) {h : Hole} {ℓ : Loan}
    (hlook : Ω.lookup h = some (.borrowShr ℓ)) :
    ∃ h_loan v, Ω.lookup h_loan = some (.loanShr ℓ v) := by
  have hpos_bs : Ω.HasPos (Val.countBorrowShrRes ℓ) :=
    lookup_pos_imp_hasPos (AdditiveMetric.countBorrowShrRes ℓ) hlook (by simp [Val.countBorrowShrRes])
  obtain ⟨id, hid⟩ := hΩ.borrowShrRes_has_loanShr ℓ hpos_bs
  simp only [valAt] at hid
  split at hid <;> try omega
  rename_i w heq
  exact exists_hole_of_countLoanShr_pos (h := .id id) heq hid (hΩ.isLLBC id w heq)

/-- Every hole holding `borrow^r ℓ` in a well-formed state has a corresponding hole holding `loan^s ℓ v`. -/
theorem WF.borrowRes_hole_has_loanShr_hole {Ω : State} (hΩ : Ω.WF) {h : Hole} {ℓ : Loan}
    (hlook : Ω.lookup h = some (.borrowRes ℓ)) :
    ∃ h_loan v, Ω.lookup h_loan = some (.loanShr ℓ v) := by
  have hpos_br : Ω.HasPos (Val.countBorrowShrRes ℓ) :=
    lookup_pos_imp_hasPos (AdditiveMetric.countBorrowShrRes ℓ) hlook (by simp [Val.countBorrowShrRes])
  obtain ⟨id, hid⟩ := hΩ.borrowShrRes_has_loanShr ℓ hpos_br
  simp only [valAt] at hid
  split at hid <;> try omega
  rename_i w heq
  exact exists_hole_of_countLoanShr_pos (h := .id id) heq hid (hΩ.isLLBC id w heq)

/-- In `.llbc` mode on a valid state `Ω.WF`, `ResolvePlaceIn` unwraps at most one `loan^s`
    beyond `ResolvePlace` (because directly nested shared loans are impossible). -/
theorem WF.resolvePlaceIn_unwraps_at_most_one_loanShr {Ω : State} (hΩ : Ω.WF)
    {k : Cap} {p : Place} {h : Hole} (hres : ResolvePlaceIn .llbc Ω k p h) :
    ResolvePlace .llbc Ω k p h ∨
    ∃ h₀ ℓ v, h = .step h₀ .loanShr ∧ k = .imm ∧
      ResolvePlace .llbc Ω .imm p h₀ ∧ Ω.lookup h₀ = some (.loanShr ℓ v) := by
  cases hres with
  | sub hp => exact Or.inl hp
  | sharedLoan _ hp hlook =>
    cases hp with
    | sub hp₀ => exact Or.inr ⟨_, _, _, rfl, rfl, hp₀, hlook⟩
    | sharedLoan _ _ hlook₀ =>
      simp [State.lookup] at hlook
      split at hlook <;> try contradiction
      rename_i ℓ₀ v₀ heq₀
      rw [hlook₀] at heq₀
      cases heq₀
      cases hlook
      exact False.elim (hΩ.no_nested_loanShr _ _ _ _ hlook₀)
    | loc hm => rcases hm with hm | hm <;> cases hm
  | loc hm => rcases hm with hm | hm <;> cases hm

end State

/-- Reading any place in `.llbc` mode from a valid state yields a well-formed LLBC value. -/
theorem ReadPlace.val_wf {Ω : State} {k : Cap} {p : Place} {v : Val}
    (hread : ReadPlace .llbc Ω k p v) (hΩ : Ω.WF) :
    v.wf = Bool.true := by
  rcases hread with ⟨_, hlook⟩
  exact hΩ.lookup_wf hlook

/-! ============================================================================
    ## Section 8: Preservation of Validity Under LLBC Evaluation
    ============================================================================ -/

/-! ### 8.1 Value-State Pair Helpers (`ValStateWF`) -/

/-- Any literal value forms a valid value-state pair with any valid state `Ω`. -/
theorem ValStateWF.of_lit {Ω : State} (hΩ : Ω.WF) (l : Lit) : ValStateWF (.lit l) Ω where
  state_wf := hΩ
  val_wf := rfl
  val_noBot := rfl
  val_no_loanMut _ := rfl
  val_no_loanShr _ := rfl
  val_borrowMut_has_loanMut _ h := by simp [Val.countBorrowMut] at h
  val_borrowShrRes_has_loanShr _ h := by simp [Val.countBorrowShrRes] at h
  val_unique_borrowMut _ := ⟨by simp [Val.countBorrowMut], fun h => by simp [Val.countBorrowMut] at h⟩

/-- Binding a valid value `v` to a fresh identifier `id` in `Ω` yields a valid state `Ω.set id v`. -/
theorem ValStateWF.set_fresh_wf {v : Val} {Ω : State} (hv : ValStateWF v Ω)
    {id : Ident} (hfresh : Ω id = none) :
    (Ω.set id v).WF := by
  have hvalAt_eq : ∀ (f : Val → Nat), (Ω.set id v).valAt f id = f v := by
    intro f; simp [State.valAt, State.set]
  have hvalAt_ne : ∀ (f : Val → Nat) id', id' ≠ id → (Ω.set id v).valAt f id' = Ω.valAt f id' := by
    intro f id' hne; simp [State.valAt, State.set, hne]
  have hvalAt_zero : ∀ (f : Val → Nat), Ω.valAt f id = 0 := by
    intro f; simp [State.valAt, hfresh]
  have hhasPos_iff : ∀ (f : Val → Nat), (Ω.set id v).HasPos f ↔ Ω.HasPos f ∨ f v > 0 := by
    intro f
    constructor
    · rintro ⟨id', hid'⟩
      by_cases heq : id' = id
      · subst heq; rw [hvalAt_eq] at hid'; exact Or.inr hid'
      · rw [hvalAt_ne f id' heq] at hid'; exact Or.inl ⟨id', hid'⟩
    · rintro (⟨id', hid'⟩ | hpos)
      · by_cases heq : id' = id
        · subst heq; rw [hvalAt_zero] at hid'; omega
        · exact ⟨id', by rw [hvalAt_ne f id' heq]; exact hid'⟩
      · exact ⟨id, by rw [hvalAt_eq]; exact hpos⟩
  have hamo_of_zero : ∀ (f : Val → Nat), f v = 0 → Ω.AtMostOne f → (Ω.set id v).AtMostOne f := by
    intro f hfv hamo
    apply State.atMostOne_mono hamo
    intro id'
    by_cases heq : id' = id
    · subst heq; rw [hvalAt_eq, hfv]; omega
    · rw [hvalAt_ne f id' heq]; exact Nat.le_refl _
  refine {
    wfVals := State.wfVals_set hv.state_wf.wfVals id hv.val_wf
    borrowMut_has_loanMut := fun ℓ hpos => by
      rw [hhasPos_iff, hv.val_no_loanMut ℓ]
      rcases (hhasPos_iff _).mp hpos with hpos_Ω | hpos_v
      · exact Or.inl (hv.state_wf.borrowMut_has_loanMut ℓ hpos_Ω)
      · exact Or.inl (hv.val_borrowMut_has_loanMut ℓ hpos_v)
    borrowShrRes_has_loanShr := fun ℓ hpos => by
      rw [hhasPos_iff, hv.val_no_loanShr ℓ]
      rcases (hhasPos_iff _).mp hpos with hpos_Ω | hpos_v
      · exact Or.inl (hv.state_wf.borrowShrRes_has_loanShr ℓ hpos_Ω)
      · exact Or.inl (hv.val_borrowShrRes_has_loanShr ℓ hpos_v)
    loanMut_disjoint_loanShr := fun ℓ ⟨h₁, h₂⟩ => by
      have h₁' : Ω.HasPos (Val.countLoanMut ℓ) := by
        rcases (hhasPos_iff _).mp h₁ with h | h
        · exact h
        · rw [hv.val_no_loanMut ℓ] at h; omega
      have h₂' : Ω.HasPos (Val.countLoanShr ℓ) := by
        rcases (hhasPos_iff _).mp h₂ with h | h
        · exact h
        · rw [hv.val_no_loanShr ℓ] at h; omega
      exact hv.state_wf.loanMut_disjoint_loanShr ℓ ⟨h₁', h₂'⟩
    unique_loanMut := fun ℓ =>
      hamo_of_zero _ (hv.val_no_loanMut ℓ) (hv.state_wf.unique_loanMut ℓ)
    unique_borrowMut := fun ℓ => by
      obtain ⟨hv_le1, hv_disj⟩ := hv.val_unique_borrowMut ℓ
      have hamo := hv.state_wf.unique_borrowMut ℓ
      refine ⟨fun id' => ?_, fun id₁ id₂ h₁ h₂ => ?_⟩
      · by_cases heq : id' = id
        · subst heq; rw [hvalAt_eq]; exact hv_le1
        · rw [hvalAt_ne _ id' heq]; exact hamo.1 id'
      · by_cases h₁_eq : id₁ = id <;> by_cases h₂_eq : id₂ = id
        · exact h₁_eq.trans h₂_eq.symm
        · subst h₁_eq
          rw [hvalAt_eq] at h₁
          rw [hvalAt_ne _ id₂ h₂_eq] at h₂
          exact False.elim (hv_disj h₁ ⟨id₂, h₂⟩)
        · subst h₂_eq
          rw [hvalAt_eq] at h₂
          rw [hvalAt_ne _ id₁ h₁_eq] at h₁
          exact False.elim (hv_disj h₂ ⟨id₁, h₁⟩)
        · rw [hvalAt_ne _ id₁ h₁_eq] at h₁
          rw [hvalAt_ne _ id₂ h₂_eq] at h₂
          exact hamo.2 id₁ id₂ h₁ h₂
    unique_loanShr := fun ℓ =>
      hamo_of_zero _ (hv.val_no_loanShr ℓ) (hv.state_wf.unique_loanShr ℓ)
  }

/-! ### 8.2 Operand Evaluation (`EvalOp.preserves_wf`) -/

/-- Evaluating an operand in `.llbc` mode from a valid state produces a valid value-state pair
    `ValStateWF v Ω'` and preserves all existing loans. -/
theorem EvalOp.preserves_wf {Ω Ω' : State} {op : Operand} {v : Val}
    (heval : EvalOp .llbc Ω op v Ω') (hΩ : Ω.WF) :
    ValStateWF v Ω' ∧ v.canTakeMutBor = Bool.true ∧
    (∀ ℓ, Ω.HasPos (Val.countLoanMut ℓ) → Ω'.HasPos (Val.countLoanMut ℓ)) ∧
    (∀ ℓ, Ω.HasPos (Val.countLoanShr ℓ) → Ω'.HasPos (Val.countLoanShr ℓ)) ∧
    (∀ ℓ, ¬ Ω.HasPos (Val.countBorrowMut ℓ) → v.countBorrowMut ℓ = 0 ∧ ¬ Ω'.HasPos (Val.countBorrowMut ℓ)) := by
  induction heval with
  | @move Ω Ω' p h v hres hlook hvalid hupd _ =>
    have hnot_bor := resolvePlace_mov_not_insideBorrowedValue hres
    have hwf_v := hΩ.lookup_wf hlook
    have hwfVals' := State.update_wfVals_of_not_insideBorrowedValue hΩ.wfVals hupd rfl hnot_bor
    have hlm_eq : ∀ ℓ, Ω'.HasPos (Val.countLoanMut ℓ) ↔ Ω.HasPos (Val.countLoanMut ℓ) := by
      intro ℓ
      have hz := Val.countLoanMut_eq_zero_of_canTakeMutBor hvalid ℓ
      constructor
      · exact State.update_hasPos_inv_of_le (AdditiveMetric.countLoanMut ℓ) hlook hupd (by simp [Val.countLoanMut, hz])
      · exact State.update_hasPos_of_le (AdditiveMetric.countLoanMut ℓ) hlook hupd (by simp [Val.countLoanMut, hz])
    have hls_eq : ∀ ℓ, Ω'.HasPos (Val.countLoanShr ℓ) ↔ Ω.HasPos (Val.countLoanShr ℓ) := by
      intro ℓ
      have hz := Val.countLoanShr_eq_zero_of_canTakeMutBor hvalid ℓ
      constructor
      · exact State.update_hasPos_inv_of_le (AdditiveMetric.countLoanShr ℓ) hlook hupd (by simp [Val.countLoanShr, hz])
      · exact State.update_hasPos_of_le (AdditiveMetric.countLoanShr ℓ) hlook hupd (by simp [Val.countLoanShr, hz])
    have hΩ' : Ω'.WF := {
      wfVals := hwfVals'
      borrowMut_has_loanMut := fun ℓ hpos' => by
        have hpos := State.update_hasPos_inv_of_le (AdditiveMetric.countBorrowMut ℓ) hlook hupd
          (by simp [Val.countBorrowMut]) hpos'
        exact (hlm_eq ℓ).mpr (hΩ.borrowMut_has_loanMut ℓ hpos)
      borrowShrRes_has_loanShr := fun ℓ hpos' => by
        have hpos := State.update_hasPos_inv_of_le (AdditiveMetric.countBorrowShrRes ℓ) hlook hupd
          (by simp [Val.countBorrowShrRes]) hpos'
        exact (hls_eq ℓ).mpr (hΩ.borrowShrRes_has_loanShr ℓ hpos)
      loanMut_disjoint_loanShr := fun ℓ ⟨h₁, h₂⟩ =>
        hΩ.loanMut_disjoint_loanShr ℓ ⟨(hlm_eq ℓ).mp h₁, (hls_eq ℓ).mp h₂⟩
      unique_loanMut := fun ℓ =>
        State.update_atMostOne_of_le (AdditiveMetric.countLoanMut ℓ) hlook hupd
          (by simp [Val.countLoanMut]) (hΩ.unique_loanMut ℓ)
      unique_borrowMut := fun ℓ =>
        State.update_atMostOne_of_le (AdditiveMetric.countBorrowMut ℓ) hlook hupd
          (by simp [Val.countBorrowMut]) (hΩ.unique_borrowMut ℓ)
      unique_loanShr := fun ℓ =>
        State.update_atMostOne_of_le (AdditiveMetric.countLoanShr ℓ) hlook hupd
          (by simp [Val.countLoanShr]) (hΩ.unique_loanShr ℓ)
    }
    have hv_wf : ValStateWF v Ω' := {
      state_wf := hΩ'
      val_wf := hwf_v
      val_noBot := Val.canTakeMutBor_imp_noBot hvalid
      val_no_loanMut := Val.countLoanMut_eq_zero_of_canTakeMutBor hvalid
      val_no_loanShr := Val.countLoanShr_eq_zero_of_canTakeMutBor hvalid
      val_borrowMut_has_loanMut := fun ℓ hpos_v => by
        have hpos_Ω := State.lookup_pos_imp_hasPos (AdditiveMetric.countBorrowMut ℓ) hlook hpos_v
        exact (hlm_eq ℓ).mpr (hΩ.borrowMut_has_loanMut ℓ hpos_Ω)
      val_borrowShrRes_has_loanShr := fun ℓ hpos_v => by
        have hpos_Ω := State.lookup_pos_imp_hasPos (AdditiveMetric.countBorrowShrRes ℓ) hlook hpos_v
        exact (hls_eq ℓ).mpr (hΩ.borrowShrRes_has_loanShr ℓ hpos_Ω)
      val_unique_borrowMut := fun ℓ => by
        have hsplit := State.update_move_split (AdditiveMetric.countBorrowMut ℓ) hlook hupd
          (hΩ.unique_borrowMut ℓ) rfl
        exact ⟨hsplit.2.1, hsplit.2.2⟩
    }
    refine ⟨hv_wf, hvalid, fun ℓ => (hlm_eq ℓ).mpr, fun ℓ => (hls_eq ℓ).mpr, fun ℓ hno => ?_⟩
    have hv_zero : v.countBorrowMut ℓ = 0 := by
      by_cases hpos : v.countBorrowMut ℓ = 0
      · exact hpos
      · exact False.elim (hno (State.lookup_pos_imp_hasPos (AdditiveMetric.countBorrowMut ℓ) hlook (Nat.pos_of_ne_zero hpos)))
    refine ⟨hv_zero, fun hpos' => hno ?_⟩
    exact State.update_hasPos_inv_of_le (AdditiveMetric.countBorrowMut ℓ) hlook hupd (by simp [Val.countBorrowMut]) hpos'
  | @copy Ω p v v' hread hcopy =>
    cases hread with
    | mk hres hlook =>
      have hwf_v := hΩ.lookup_wf hlook
      obtain ⟨hwf_v', hmut_v', hcnt⟩ := hcopy.wf_and_counts hwf_v
      have hv_wf : ValStateWF v' Ω := {
        state_wf := hΩ
        val_wf := hwf_v'
        val_noBot := Val.canTakeMutBor_imp_noBot hmut_v'
        val_no_loanMut := fun ℓ => (hcnt ℓ).1
        val_no_loanShr := fun ℓ => (hcnt ℓ).2.2.1
        val_borrowMut_has_loanMut := fun ℓ hpos => by
          rw [(hcnt ℓ).2.1] at hpos; omega
        val_borrowShrRes_has_loanShr := fun ℓ hpos' => by
          have hle := (hcnt ℓ).2.2.2
          have hpos_v : v.countBorrowShrRes ℓ > 0 := by omega
          have hpos_Ω := State.lookup_pos_imp_hasPos (AdditiveMetric.countBorrowShrRes ℓ) hlook hpos_v
          exact hΩ.borrowShrRes_has_loanShr ℓ hpos_Ω
        val_unique_borrowMut := fun ℓ => by
          rw [(hcnt ℓ).2.1]
          exact ⟨by omega, fun h => by omega⟩
      }
      exact ⟨hv_wf, hmut_v', fun _ h => h, fun _ h => h, fun ℓ hno => ⟨(hcnt ℓ).2.1, hno⟩⟩
  | const l =>
    exact ⟨ValStateWF.of_lit hΩ l, rfl, fun _ h => h, fun _ h => h, fun _ hno => ⟨rfl, hno⟩⟩
  | sumLeft _ ih =>
    obtain ⟨hv, hmut, hlm, hls, hbm⟩ := ih hΩ
    refine ⟨{
      state_wf := hv.state_wf
      val_wf := by simpa [Val.wf] using hv.val_wf
      val_noBot := by simpa [Val.noBot] using hv.val_noBot
      val_no_loanMut := fun ℓ => by simpa [Val.countLoanMut] using hv.val_no_loanMut ℓ
      val_no_loanShr := fun ℓ => by simpa [Val.countLoanShr] using hv.val_no_loanShr ℓ
      val_borrowMut_has_loanMut := fun ℓ hpos => hv.val_borrowMut_has_loanMut ℓ (by simpa [Val.countBorrowMut] using hpos)
      val_borrowShrRes_has_loanShr := fun ℓ hpos => hv.val_borrowShrRes_has_loanShr ℓ (by simpa [Val.countBorrowShrRes] using hpos)
      val_unique_borrowMut := fun ℓ => by simpa [Val.countBorrowMut] using hv.val_unique_borrowMut ℓ
    }, by simpa [Val.canTakeMutBor] using hmut, hlm, hls, fun ℓ hno => ?_⟩
    simpa [Val.countBorrowMut] using hbm ℓ hno
  | sumRight _ ih =>
    obtain ⟨hv, hmut, hlm, hls, hbm⟩ := ih hΩ
    refine ⟨{
      state_wf := hv.state_wf
      val_wf := by simpa [Val.wf] using hv.val_wf
      val_noBot := by simpa [Val.noBot] using hv.val_noBot
      val_no_loanMut := fun ℓ => by simpa [Val.countLoanMut] using hv.val_no_loanMut ℓ
      val_no_loanShr := fun ℓ => by simpa [Val.countLoanShr] using hv.val_no_loanShr ℓ
      val_borrowMut_has_loanMut := fun ℓ hpos => hv.val_borrowMut_has_loanMut ℓ (by simpa [Val.countBorrowMut] using hpos)
      val_borrowShrRes_has_loanShr := fun ℓ hpos => hv.val_borrowShrRes_has_loanShr ℓ (by simpa [Val.countBorrowShrRes] using hpos)
      val_unique_borrowMut := fun ℓ => by simpa [Val.countBorrowMut] using hv.val_unique_borrowMut ℓ
    }, by simpa [Val.canTakeMutBor] using hmut, hlm, hls, fun ℓ hno => ?_⟩
    simpa [Val.countBorrowMut] using hbm ℓ hno
  | @pair Ω₀ Ω₁ Ω₂ op₀ op₁ v₀ v₁ heval₀ heval₁ ih₀ ih₁ =>
    obtain ⟨hv₀, hmut₀, hlm₀, hls₀, hbm₀⟩ := ih₀ hΩ
    obtain ⟨hv₁, hmut₁, hlm₁, hls₁, hbm₁⟩ := ih₁ hv₀.state_wf
    refine ⟨{
      state_wf := hv₁.state_wf
      val_wf := by simp [Val.wf, hv₀.val_wf, hv₁.val_wf]
      val_noBot := by simp [Val.noBot, hv₀.val_noBot, hv₁.val_noBot]
      val_no_loanMut := fun ℓ => by simp [Val.countLoanMut, hv₀.val_no_loanMut ℓ, hv₁.val_no_loanMut ℓ]
      val_no_loanShr := fun ℓ => by simp [Val.countLoanShr, hv₀.val_no_loanShr ℓ, hv₁.val_no_loanShr ℓ]
      val_borrowMut_has_loanMut := fun ℓ hpos => by
        simp [Val.countBorrowMut] at hpos
        by_cases h₀ : v₀.countBorrowMut ℓ > 0
        · exact hlm₁ ℓ (hv₀.val_borrowMut_has_loanMut ℓ h₀)
        · exact hv₁.val_borrowMut_has_loanMut ℓ (by omega)
      val_borrowShrRes_has_loanShr := fun ℓ hpos => by
        simp [Val.countBorrowShrRes] at hpos
        by_cases h₀ : v₀.countBorrowShrRes ℓ > 0
        · exact hls₁ ℓ (hv₀.val_borrowShrRes_has_loanShr ℓ h₀)
        · exact hv₁.val_borrowShrRes_has_loanShr ℓ (by omega)
      val_unique_borrowMut := fun ℓ => by
        simp only [Val.countBorrowMut]
        obtain ⟨hle₀, hno₁⟩ := hv₀.val_unique_borrowMut ℓ
        obtain ⟨hle₁, hno₂⟩ := hv₁.val_unique_borrowMut ℓ
        by_cases hp₀ : v₀.countBorrowMut ℓ > 0
        · obtain ⟨hz₁, hno_Ω₂⟩ := hbm₁ ℓ (hno₁ hp₀)
          exact ⟨by omega, fun _ => hno_Ω₂⟩
        · have hz₀ : v₀.countBorrowMut ℓ = 0 := by omega
          exact ⟨by omega, fun hpos => hno₂ (by omega)⟩
    }, by simp [Val.canTakeMutBor, hmut₀, hmut₁],
       fun ℓ h => hlm₁ ℓ (hlm₀ ℓ h),
       fun ℓ h => hls₁ ℓ (hls₀ ℓ h),
       fun ℓ hno₀ => ?_⟩
    obtain ⟨hz₀, hno₁⟩ := hbm₀ ℓ hno₀
    obtain ⟨hz₁, hno₂⟩ := hbm₁ ℓ hno₁
    exact ⟨by simp [Val.countBorrowMut, hz₀, hz₁], hno₂⟩

/-! ### 8.3 Shared Loan Steps and Rvalue Evaluation (`SharedLoanStep.preserves_wf`, `EvalRval.preserves_wf`) -/

/-- Creating or reusing a shared loan (`SharedLoanStep`) at a resolved place in a valid state
    preserves `State.WF` and ensures `loan^s ℓ` is present in the updated state. -/
theorem SharedLoanStep.preserves_wf {Ω Ω' : State} {k : Cap} {p : Place} {h : Hole}
    {v₀ v' : Val} {ℓ : Loan} (hΩ : Ω.WF)
    (hres : ResolvePlace .llbc Ω k p h)
    (hlook : Ω.lookup h = some v₀)
    (hvalid : v₀.canTakeImmBor = Bool.true)
    (hloan : SharedLoanStep Ω v₀ v' ℓ)
    (hupd : Ω.update h v' = some Ω') :
    Ω'.WF ∧ Ω'.HasPos (Val.countLoanShr ℓ) := by
  have hwf_v₀ := hΩ.lookup_wf hlook
  have hnot_step_ls := resolvePlace_not_step_loanShr_of_wfVals hΩ.wfVals hres
  rcases hloan with ⟨v'', rfl, rfl⟩ | ⟨hnot_ls, hfresh, rfl⟩
  · have hls_self : Ω'.HasPos (Val.countLoanShr ℓ) :=
      State.update_hasPos_of_pos (AdditiveMetric.countLoanShr ℓ) hlook hupd
        (by simp [Val.countLoanShr]; omega)
    refine ⟨{
      wfVals := State.update_wfVals_of_canTakeImmBor hΩ.wfVals hupd hwf_v₀ hvalid
        (fun h₀ heq => False.elim (hnot_step_ls h₀ heq))
      borrowMut_has_loanMut := fun ℓ' hpos' => by
        have hpos := State.update_hasPos_inv_of_le (AdditiveMetric.countBorrowMut ℓ') hlook hupd
          (Nat.le_refl _) hpos'
        exact State.update_hasPos_of_le (AdditiveMetric.countLoanMut ℓ') hlook hupd
          (Nat.le_refl _) (hΩ.borrowMut_has_loanMut ℓ' hpos)
      borrowShrRes_has_loanShr := fun ℓ' hpos' => by
        have hpos := State.update_hasPos_inv_of_le (AdditiveMetric.countBorrowShrRes ℓ') hlook hupd
          (Nat.le_refl _) hpos'
        exact State.update_hasPos_of_le (AdditiveMetric.countLoanShr ℓ') hlook hupd
          (Nat.le_refl _) (hΩ.borrowShrRes_has_loanShr ℓ' hpos)
      loanMut_disjoint_loanShr := fun ℓ' ⟨h₁, h₂⟩ =>
        hΩ.loanMut_disjoint_loanShr ℓ'
          ⟨State.update_hasPos_inv_of_le (AdditiveMetric.countLoanMut ℓ') hlook hupd (Nat.le_refl _) h₁,
           State.update_hasPos_inv_of_le (AdditiveMetric.countLoanShr ℓ') hlook hupd (Nat.le_refl _) h₂⟩
      unique_loanMut := fun ℓ' =>
        State.update_atMostOne_of_le (AdditiveMetric.countLoanMut ℓ') hlook hupd
          (Nat.le_refl _) (hΩ.unique_loanMut ℓ')
      unique_borrowMut := fun ℓ' =>
        State.update_atMostOne_of_le (AdditiveMetric.countBorrowMut ℓ') hlook hupd
          (Nat.le_refl _) (hΩ.unique_borrowMut ℓ')
      unique_loanShr := fun ℓ' =>
        State.update_atMostOne_of_le (AdditiveMetric.countLoanShr ℓ') hlook hupd
          (Nat.le_refl _) (hΩ.unique_loanShr ℓ')
    }, hls_self⟩
  · have hnot_isLoanShr : v₀.isLoanShr = Bool.false := by
      cases hv₀ : v₀ <;> simp [Val.isLoanShr]
      rename_i ℓ₀ w₀
      exact False.elim (hnot_ls ℓ₀ w₀ hv₀)
    have hwf_v' : (Val.loanShr ℓ v₀).wf = Bool.true := by
      simp [Val.wf, hnot_isLoanShr, hvalid, hwf_v₀]
    have himm_v' : (Val.loanShr ℓ v₀).canTakeImmBor = Bool.true := by
      simpa [Val.canTakeImmBor] using hvalid
    obtain ⟨hfr_lm, hfr_bm, hfr_ls, hfr_bs⟩ := State.freshLoan_not_hasPos hfresh
    obtain ⟨_, _, hv₀_ls, _⟩ := State.freshLoan_lookup_counts_zero hfresh hlook
    have hls_self : Ω'.HasPos (Val.countLoanShr ℓ) :=
      State.update_hasPos_of_pos (AdditiveMetric.countLoanShr ℓ) hlook hupd
        (by simp [Val.countLoanShr]; omega)
    have hls_other : ∀ ℓ', ℓ' ≠ ℓ → (Ω'.HasPos (Val.countLoanShr ℓ') ↔ Ω.HasPos (Val.countLoanShr ℓ')) := by
      intro ℓ' hne
      constructor
      · exact State.update_hasPos_inv_of_le (AdditiveMetric.countLoanShr ℓ') hlook hupd
          (by simp [Val.countLoanShr, hne])
      · exact State.update_hasPos_of_le (AdditiveMetric.countLoanShr ℓ') hlook hupd
          (by simp [Val.countLoanShr, hne])
    have hlm_eq : ∀ ℓ', Ω'.HasPos (Val.countLoanMut ℓ') ↔ Ω.HasPos (Val.countLoanMut ℓ') := by
      intro ℓ'
      constructor
      · exact State.update_hasPos_inv_of_le (AdditiveMetric.countLoanMut ℓ') hlook hupd
          (by simp [Val.countLoanMut])
      · exact State.update_hasPos_of_le (AdditiveMetric.countLoanMut ℓ') hlook hupd
          (by simp [Val.countLoanMut])
    refine ⟨{
      wfVals := State.update_wfVals_of_canTakeImmBor hΩ.wfVals hupd hwf_v' himm_v'
        (fun h₀ heq => False.elim (hnot_step_ls h₀ heq))
      borrowMut_has_loanMut := fun ℓ' hpos' => by
        have hpos := State.update_hasPos_inv_of_le (AdditiveMetric.countBorrowMut ℓ') hlook hupd
          (by simp [Val.countBorrowMut]) hpos'
        exact (hlm_eq ℓ').mpr (hΩ.borrowMut_has_loanMut ℓ' hpos)
      borrowShrRes_has_loanShr := fun ℓ' hpos' => by
        have hpos := State.update_hasPos_inv_of_le (AdditiveMetric.countBorrowShrRes ℓ') hlook hupd
          (by simp [Val.countBorrowShrRes]) hpos'
        by_cases heq : ℓ' = ℓ
        · subst heq; exact hls_self
        · exact (hls_other ℓ' heq).mpr (hΩ.borrowShrRes_has_loanShr ℓ' hpos)
      loanMut_disjoint_loanShr := fun ℓ' ⟨h₁, h₂⟩ => by
        have h₁_old := (hlm_eq ℓ').mp h₁
        by_cases heq : ℓ' = ℓ
        · subst heq; exact hfr_lm h₁_old
        · exact hΩ.loanMut_disjoint_loanShr ℓ' ⟨h₁_old, (hls_other ℓ' heq).mp h₂⟩
      unique_loanMut := fun ℓ' =>
        State.update_atMostOne_of_le (AdditiveMetric.countLoanMut ℓ') hlook hupd
          (by simp [Val.countLoanMut]) (hΩ.unique_loanMut ℓ')
      unique_borrowMut := fun ℓ' =>
        State.update_atMostOne_of_le (AdditiveMetric.countBorrowMut ℓ') hlook hupd
          (by simp [Val.countBorrowMut]) (hΩ.unique_borrowMut ℓ')
      unique_loanShr := fun ℓ' => by
        by_cases heq : ℓ' = ℓ
        · subst heq
          exact State.update_atMostOne_of_not_hasPos (AdditiveMetric.countLoanShr ℓ') hlook hupd
            hfr_ls (by simp [Val.countLoanShr, hv₀_ls])
        · exact State.update_atMostOne_of_le (AdditiveMetric.countLoanShr ℓ') hlook hupd
            (by simp [Val.countLoanShr, heq]) (hΩ.unique_loanShr ℓ')
    }, hls_self⟩

/-- Evaluating an rvalue in `.llbc` mode from a valid state produces a valid value-state pair `ValStateWF v Ω'`. -/
theorem EvalRval.preserves_wf {Ω Ω' : State} {rv : Rval} {v : Val}
    (heval : EvalRval .llbc Ω rv v Ω') (hΩ : Ω.WF) :
    ValStateWF v Ω' := by
  cases heval with
  | op heval => exact (heval.preserves_wf hΩ).1
  | @mutBorrow _ _ h v₀ ℓ τ _ hres hlook hvalid hfresh hupd _ =>
    have hnot_shr := resolvePlace_mut_not_insideSharedValue hres
    have hwf_v₀ := hΩ.lookup_wf hlook
    have hnb_v₀ := Val.canTakeMutBor_imp_noBot hvalid
    have hwfVals' := State.update_wfVals_of_not_insideSharedValue hΩ.wfVals hupd rfl rfl hnot_shr
    obtain ⟨hfr_lm, hfr_bm, hfr_ls, hfr_bs⟩ := State.freshLoan_not_hasPos hfresh
    obtain ⟨hv₀_lm, hv₀_bm, hv₀_ls, hv₀_bs⟩ := State.freshLoan_lookup_counts_zero hfresh hlook
    have hlm_self : Ω'.HasPos (Val.countLoanMut ℓ) :=
      State.update_hasPos_of_pos (AdditiveMetric.countLoanMut ℓ) hlook hupd (by simp [Val.countLoanMut])
    have hlm_other : ∀ ℓ', ℓ' ≠ ℓ → (Ω'.HasPos (Val.countLoanMut ℓ') ↔ Ω.HasPos (Val.countLoanMut ℓ')) := by
      intro ℓ' hne
      have hz := Val.countLoanMut_eq_zero_of_canTakeMutBor hvalid ℓ'
      have hwz : (Val.loanMut ℓ τ).countLoanMut ℓ' = 0 := by simp [Val.countLoanMut, hne]
      constructor
      · exact State.update_hasPos_inv_of_le (AdditiveMetric.countLoanMut ℓ') hlook hupd (by omega)
      · exact State.update_hasPos_of_le (AdditiveMetric.countLoanMut ℓ') hlook hupd (by omega)
    have hls_eq : ∀ ℓ', Ω'.HasPos (Val.countLoanShr ℓ') ↔ Ω.HasPos (Val.countLoanShr ℓ') := by
      intro ℓ'
      have hz := Val.countLoanShr_eq_zero_of_canTakeMutBor hvalid ℓ'
      constructor
      · exact State.update_hasPos_inv_of_le (AdditiveMetric.countLoanShr ℓ') hlook hupd (by simp [Val.countLoanShr, hz])
      · exact State.update_hasPos_of_le (AdditiveMetric.countLoanShr ℓ') hlook hupd (by simp [Val.countLoanShr, hz])
    have hΩ' : Ω'.WF := {
      wfVals := hwfVals'
      borrowMut_has_loanMut := fun ℓ' hpos' => by
        by_cases heq : ℓ' = ℓ
        · subst heq; exact hlm_self
        · have hpos := State.update_hasPos_inv_of_le (AdditiveMetric.countBorrowMut ℓ') hlook hupd
            (by simp [Val.countBorrowMut]) hpos'
          exact (hlm_other ℓ' heq).mpr (hΩ.borrowMut_has_loanMut ℓ' hpos)
      borrowShrRes_has_loanShr := fun ℓ' hpos' => by
        have hpos := State.update_hasPos_inv_of_le (AdditiveMetric.countBorrowShrRes ℓ') hlook hupd
          (by simp [Val.countBorrowShrRes]) hpos'
        exact (hls_eq ℓ').mpr (hΩ.borrowShrRes_has_loanShr ℓ' hpos)
      loanMut_disjoint_loanShr := fun ℓ' ⟨h₁, h₂⟩ => by
        have h₂_old := (hls_eq ℓ').mp h₂
        by_cases heq : ℓ' = ℓ
        · subst heq; exact hfr_ls h₂_old
        · exact hΩ.loanMut_disjoint_loanShr ℓ' ⟨(hlm_other ℓ' heq).mp h₁, h₂_old⟩
      unique_loanMut := fun ℓ' => by
        by_cases heq : ℓ' = ℓ
        · subst heq
          exact State.update_atMostOne_of_not_hasPos (AdditiveMetric.countLoanMut ℓ') hlook hupd
            hfr_lm (by simp [Val.countLoanMut])
        · exact State.update_atMostOne_of_le (AdditiveMetric.countLoanMut ℓ') hlook hupd
            (by simp [Val.countLoanMut, heq]) (hΩ.unique_loanMut ℓ')
      unique_borrowMut := fun ℓ' =>
        State.update_atMostOne_of_le (AdditiveMetric.countBorrowMut ℓ') hlook hupd
          (by simp [Val.countBorrowMut]) (hΩ.unique_borrowMut ℓ')
      unique_loanShr := fun ℓ' =>
        State.update_atMostOne_of_le (AdditiveMetric.countLoanShr ℓ') hlook hupd
          (by simp [Val.countLoanShr]) (hΩ.unique_loanShr ℓ')
    }
    refine {
      state_wf := hΩ'
      val_wf := by simp [Val.wf, hnb_v₀, hwf_v₀]
      val_noBot := by simpa [Val.noBot] using hnb_v₀
      val_no_loanMut := fun ℓ' => by simpa [Val.countLoanMut] using Val.countLoanMut_eq_zero_of_canTakeMutBor hvalid ℓ'
      val_no_loanShr := fun ℓ' => by simpa [Val.countLoanShr] using Val.countLoanShr_eq_zero_of_canTakeMutBor hvalid ℓ'
      val_borrowMut_has_loanMut := fun ℓ' hpos => by
        by_cases heq : ℓ' = ℓ
        · subst heq; exact hlm_self
        · simp [Val.countBorrowMut, heq] at hpos
          have hpos_Ω := State.lookup_pos_imp_hasPos (AdditiveMetric.countBorrowMut ℓ') hlook hpos
          exact (hlm_other ℓ' heq).mpr (hΩ.borrowMut_has_loanMut ℓ' hpos_Ω)
      val_borrowShrRes_has_loanShr := fun ℓ' hpos => by
        simp [Val.countBorrowShrRes] at hpos
        have hpos_Ω := State.lookup_pos_imp_hasPos (AdditiveMetric.countBorrowShrRes ℓ') hlook hpos
        exact (hls_eq ℓ').mpr (hΩ.borrowShrRes_has_loanShr ℓ' hpos_Ω)
      val_unique_borrowMut := fun ℓ' => by
        by_cases heq : ℓ' = ℓ
        · subst heq
          simp [Val.countBorrowMut, hv₀_bm]
          intro hpos'
          exact hfr_bm (State.update_hasPos_inv_of_le (AdditiveMetric.countBorrowMut ℓ') hlook hupd
            (by simp [Val.countBorrowMut]) hpos')
        · simp [Val.countBorrowMut, heq]
          have hsplit := State.update_move_split (AdditiveMetric.countBorrowMut ℓ') hlook hupd
            (hΩ.unique_borrowMut ℓ') rfl
          exact ⟨hsplit.2.1, hsplit.2.2⟩
    }
  | @sharedBorrow _ _ h v₀ v' ℓ _ hres hlook hvalid hloan hupd =>
    obtain ⟨hΩ', hls_self⟩ := hloan.preserves_wf hΩ hres hlook hvalid hupd
    refine {
      state_wf := hΩ'
      val_wf := rfl
      val_noBot := rfl
      val_no_loanMut := fun _ => rfl
      val_no_loanShr := fun _ => rfl
      val_borrowMut_has_loanMut := fun _ h => by simp [Val.countBorrowMut] at h
      val_borrowShrRes_has_loanShr := fun ℓ' hpos => by
        by_cases heq : ℓ' = ℓ
        · subst heq; exact hls_self
        · simp [Val.countBorrowShrRes, heq] at hpos
      val_unique_borrowMut := fun _ => ⟨by simp [Val.countBorrowMut], fun h => by simp [Val.countBorrowMut] at h⟩
    }
  | @reservedBorrow _ _ h v₀ v' ℓ _ hres hlook hvalid hloan hupd =>
    obtain ⟨hΩ', hls_self⟩ := hloan.preserves_wf hΩ hres hlook hvalid hupd
    refine {
      state_wf := hΩ'
      val_wf := rfl
      val_noBot := rfl
      val_no_loanMut := fun _ => rfl
      val_no_loanShr := fun _ => rfl
      val_borrowMut_has_loanMut := fun _ h => by simp [Val.countBorrowMut] at h
      val_borrowShrRes_has_loanShr := fun ℓ' hpos => by
        by_cases heq : ℓ' = ℓ
        · subst heq; exact hls_self
        · simp [Val.countBorrowShrRes, heq] at hpos
      val_unique_borrowMut := fun _ => ⟨by simp [Val.countBorrowMut], fun h => by simp [Val.countBorrowMut] at h⟩
    }
  | pointer hm => rcases hm with hm | hm <;> cases hm
  | unOpNeg heval =>
    exact ValStateWF.of_lit (heval.preserves_wf hΩ).1.state_wf _
  | unOpNot heval =>
    exact ValStateWF.of_lit (heval.preserves_wf hΩ).1.state_wf _
  | binOpAdd heval₀ heval₁ =>
    have h₁ := (heval₀.preserves_wf hΩ).1.state_wf
    exact ValStateWF.of_lit (heval₁.preserves_wf h₁).1.state_wf _
  | binOpSub heval₀ heval₁ =>
    have h₁ := (heval₀.preserves_wf hΩ).1.state_wf
    exact ValStateWF.of_lit (heval₁.preserves_wf h₁).1.state_wf _
  | binOpMul heval₀ heval₁ =>
    have h₁ := (heval₀.preserves_wf hΩ).1.state_wf
    exact ValStateWF.of_lit (heval₁.preserves_wf h₁).1.state_wf _
  | binOpLe heval₀ heval₁ =>
    have h₁ := (heval₀.preserves_wf hΩ).1.state_wf
    exact ValStateWF.of_lit (heval₁.preserves_wf h₁).1.state_wf _
  | binOpEq heval₀ heval₁ =>
    have h₁ := (heval₀.preserves_wf hΩ).1.state_wf
    exact ValStateWF.of_lit (heval₁.preserves_wf h₁).1.state_wf _

/-! ### 8.4 State Reorganization (`Reorg.preserves_wf`) -/

/-- State reorganization `Ω ↪_llbc Ω'` preserves state validity `State.WF`. -/
theorem Reorg.preserves_wf {Ω Ω' : State}
    (hreorg : Reorg .llbc Ω Ω') (hΩ : Ω.WF) :
    Ω'.WF := by
  induction hreorg with
  | endMutBorrow hm hloan hbor hnotInBor hvalid hupd₁ hupd₂ hsize =>
    rename_i Ω Ω₁ Ω' h_loan h_borrow ℓ τ v
    have hdisj := State.disjoint_borrowMut_loanMut hbor hloan hvalid
    have hloan₁ : Ω₁.lookup h_loan = some (.loanMut ℓ τ) :=
      (State.lookup_of_update_disjoint hupd₁ hdisj).trans hloan
    have hwf₁ := State.update_wfVals_of_not_insideBorrowedValue hΩ.wfVals hupd₁ rfl hnotInBor
    have hnot_shr := State.not_insideSharedValue_of_lookup_loanMut hwf₁ hloan₁
    have hbm_wf := hΩ.lookup_wf hbor
    simp [Val.wf] at hbm_wf
    have hwfVals' := State.update_wfVals_of_not_insideSharedValue hwf₁ hupd₂ hbm_wf.2 hbm_wf.1 hnot_shr
    obtain ⟨hbm_eq1, hno_bm₁⟩ := State.update_zero_of_atMostOne (AdditiveMetric.countBorrowMut ℓ)
      hbor hupd₁ (hΩ.unique_borrowMut ℓ) (by simp [Val.countBorrowMut]) rfl
    have hv_bm_self : v.countBorrowMut ℓ = 0 := by
      simp [Val.countBorrowMut] at hbm_eq1
      omega
    have hno_bm_self : ¬ Ω'.HasPos (Val.countBorrowMut ℓ) := fun hpos =>
      hno_bm₁ (State.update_hasPos_inv_of_le (AdditiveMetric.countBorrowMut ℓ) hloan₁ hupd₂
        (by simp [Val.countBorrowMut, hv_bm_self]) hpos)
    have hamo_bm_self : Ω'.AtMostOne (Val.countBorrowMut ℓ) :=
      State.update_atMostOne_of_not_hasPos (AdditiveMetric.countBorrowMut ℓ) hloan₁ hupd₂
        hno_bm₁ (by simp [hv_bm_self])
    have hamo_lm₁ : Ω₁.AtMostOne (Val.countLoanMut ℓ) :=
      State.update_atMostOne_of_le (AdditiveMetric.countLoanMut ℓ) hbor hupd₁
        (by simp [Val.countLoanMut]) (hΩ.unique_loanMut ℓ)
    have hv_lm_self := Val.countLoanMut_eq_zero_of_canEndMutBor hvalid ℓ
    have hno_lm_self : ¬ Ω'.HasPos (Val.countLoanMut ℓ) :=
      (State.update_zero_of_atMostOne (AdditiveMetric.countLoanMut ℓ) hloan₁ hupd₂
        hamo_lm₁ (by simp [Val.countLoanMut]) hv_lm_self).2
    have hamo_lm_self : Ω'.AtMostOne (Val.countLoanMut ℓ) :=
      State.update_atMostOne_of_le (AdditiveMetric.countLoanMut ℓ) hloan₁ hupd₂
        (by simp [Val.countLoanMut, hv_lm_self]) hamo_lm₁
    have hbm_other : ∀ ℓ', ℓ' ≠ ℓ →
        (Ω'.HasPos (Val.countBorrowMut ℓ') ↔ Ω.HasPos (Val.countBorrowMut ℓ')) ∧
        (Ω.AtMostOne (Val.countBorrowMut ℓ') → Ω'.AtMostOne (Val.countBorrowMut ℓ')) := fun ℓ' hne =>
      State.two_update_transfer (AdditiveMetric.countBorrowMut ℓ') hbor hupd₁ hloan₁ hupd₂
        (by simp [Val.countBorrowMut, hne])
    have hlm_other : ∀ ℓ', ℓ' ≠ ℓ →
        (Ω'.HasPos (Val.countLoanMut ℓ') ↔ Ω.HasPos (Val.countLoanMut ℓ')) ∧
        (Ω.AtMostOne (Val.countLoanMut ℓ') → Ω'.AtMostOne (Val.countLoanMut ℓ')) := fun ℓ' hne =>
      State.two_update_transfer (AdditiveMetric.countLoanMut ℓ') hbor hupd₁ hloan₁ hupd₂
        (by simp [Val.countLoanMut, hne, Val.countLoanMut_eq_zero_of_canEndMutBor hvalid ℓ'])
    have hls_all : ∀ ℓ',
        (Ω'.HasPos (Val.countLoanShr ℓ') ↔ Ω.HasPos (Val.countLoanShr ℓ')) ∧
        (Ω.AtMostOne (Val.countLoanShr ℓ') → Ω'.AtMostOne (Val.countLoanShr ℓ')) := fun ℓ' =>
      State.two_update_transfer (AdditiveMetric.countLoanShr ℓ') hbor hupd₁ hloan₁ hupd₂
        (by simp [Val.countLoanShr, Val.countLoanShr_eq_zero_of_canEndMutBor hvalid ℓ'])
    have hbs_all : ∀ ℓ',
        Ω'.HasPos (Val.countBorrowShrRes ℓ') ↔ Ω.HasPos (Val.countBorrowShrRes ℓ') := fun ℓ' =>
      (State.two_update_transfer (AdditiveMetric.countBorrowShrRes ℓ') hbor hupd₁ hloan₁ hupd₂
        (by simp [Val.countBorrowShrRes])).1
    refine {
      wfVals := hwfVals'
      borrowMut_has_loanMut := fun ℓ' hpos' => by
        by_cases heq : ℓ' = ℓ
        · subst heq; exact False.elim (hno_bm_self hpos')
        · exact (hlm_other ℓ' heq).1.mpr (hΩ.borrowMut_has_loanMut ℓ' ((hbm_other ℓ' heq).1.mp hpos'))
      borrowShrRes_has_loanShr := fun ℓ' hpos' =>
        (hls_all ℓ').1.mpr (hΩ.borrowShrRes_has_loanShr ℓ' ((hbs_all ℓ').mp hpos'))
      loanMut_disjoint_loanShr := fun ℓ' ⟨h₁, h₂⟩ => by
        by_cases heq : ℓ' = ℓ
        · subst heq; exact hno_lm_self h₁
        · exact hΩ.loanMut_disjoint_loanShr ℓ' ⟨(hlm_other ℓ' heq).1.mp h₁, (hls_all ℓ').1.mp h₂⟩
      unique_loanMut := fun ℓ' => by
        by_cases heq : ℓ' = ℓ
        · subst heq; exact hamo_lm_self
        · exact (hlm_other ℓ' heq).2 (hΩ.unique_loanMut ℓ')
      unique_borrowMut := fun ℓ' => by
        by_cases heq : ℓ' = ℓ
        · subst heq; exact hamo_bm_self
        · exact (hbm_other ℓ' heq).2 (hΩ.unique_borrowMut ℓ')
      unique_loanShr := fun ℓ' => (hls_all ℓ').2 (hΩ.unique_loanShr ℓ')
    }
  | endSharedReservedBorrow hm hlook hv hnotInBor hloan hupd =>
    rename_i Ω Ω' h h_loan ℓ v v'
    have hwfVals' := State.update_wfVals_of_not_insideBorrowedValue hΩ.wfVals hupd rfl hnotInBor
    have hlm_eq : ∀ ℓ', Ω'.HasPos (Val.countLoanMut ℓ') ↔ Ω.HasPos (Val.countLoanMut ℓ') := by
      intro ℓ'
      rcases hv with rfl | rfl <;> exact ⟨
        State.update_hasPos_inv_of_le (AdditiveMetric.countLoanMut ℓ') hlook hupd (by simp [Val.countLoanMut]),
        State.update_hasPos_of_le (AdditiveMetric.countLoanMut ℓ') hlook hupd (by simp [Val.countLoanMut])⟩
    have hls_eq : ∀ ℓ', Ω'.HasPos (Val.countLoanShr ℓ') ↔ Ω.HasPos (Val.countLoanShr ℓ') := by
      intro ℓ'
      rcases hv with rfl | rfl <;> exact ⟨
        State.update_hasPos_inv_of_le (AdditiveMetric.countLoanShr ℓ') hlook hupd (by simp [Val.countLoanShr]),
        State.update_hasPos_of_le (AdditiveMetric.countLoanShr ℓ') hlook hupd (by simp [Val.countLoanShr])⟩
    refine {
      wfVals := hwfVals'
      borrowMut_has_loanMut := fun ℓ' hpos' => by
        have hpos := State.update_hasPos_inv_of_le (AdditiveMetric.countBorrowMut ℓ') hlook hupd
          (by simp [Val.countBorrowMut]) hpos'
        exact (hlm_eq ℓ').mpr (hΩ.borrowMut_has_loanMut ℓ' hpos)
      borrowShrRes_has_loanShr := fun ℓ' hpos' => by
        have hpos := State.update_hasPos_inv_of_le (AdditiveMetric.countBorrowShrRes ℓ') hlook hupd
          (by simp [Val.countBorrowShrRes]) hpos'
        exact (hls_eq ℓ').mpr (hΩ.borrowShrRes_has_loanShr ℓ' hpos)
      loanMut_disjoint_loanShr := fun ℓ' ⟨h₁, h₂⟩ =>
        hΩ.loanMut_disjoint_loanShr ℓ' ⟨(hlm_eq ℓ').mp h₁, (hls_eq ℓ').mp h₂⟩
      unique_loanMut := fun ℓ' =>
        State.update_atMostOne_of_le (AdditiveMetric.countLoanMut ℓ') hlook hupd
          (by simp [Val.countLoanMut]) (hΩ.unique_loanMut ℓ')
      unique_borrowMut := fun ℓ' =>
        State.update_atMostOne_of_le (AdditiveMetric.countBorrowMut ℓ') hlook hupd
          (by simp [Val.countBorrowMut]) (hΩ.unique_borrowMut ℓ')
      unique_loanShr := fun ℓ' =>
        State.update_atMostOne_of_le (AdditiveMetric.countLoanShr ℓ') hlook hupd
          (by simp [Val.countLoanShr]) (hΩ.unique_loanShr ℓ')
    }
  | endSharedLoan hm hlook hnoBor hnoPtr hupd =>
    rename_i Ω Ω' h ℓ v
    have hls_wf := hΩ.lookup_wf hlook
    simp [Val.wf] at hls_wf
    have hwfVals' := State.update_wfVals_of_canTakeImmBor hΩ.wfVals hupd hls_wf.2 hls_wf.1.2
      (fun _ _ => hls_wf.1.1)
    have hno_bs : ¬ Ω.HasPos (Val.countBorrowShrRes ℓ) :=
      fun hpos => hnoBor ((State.containsBorrowShrRes_iff_hasPos Ω ℓ).mpr hpos)
    have hlm_eq : ∀ ℓ', Ω'.HasPos (Val.countLoanMut ℓ') ↔ Ω.HasPos (Val.countLoanMut ℓ') := fun ℓ' => ⟨
      State.update_hasPos_inv_of_le (AdditiveMetric.countLoanMut ℓ') hlook hupd (by simp [Val.countLoanMut]),
      State.update_hasPos_of_le (AdditiveMetric.countLoanMut ℓ') hlook hupd (by simp [Val.countLoanMut])⟩
    have hls_other : ∀ ℓ', ℓ' ≠ ℓ → (Ω'.HasPos (Val.countLoanShr ℓ') ↔ Ω.HasPos (Val.countLoanShr ℓ')) := fun ℓ' hne => ⟨
      State.update_hasPos_inv_of_le (AdditiveMetric.countLoanShr ℓ') hlook hupd (by simp [Val.countLoanShr, hne]),
      State.update_hasPos_of_le (AdditiveMetric.countLoanShr ℓ') hlook hupd (by simp [Val.countLoanShr, hne])⟩
    refine {
      wfVals := hwfVals'
      borrowMut_has_loanMut := fun ℓ' hpos' => by
        have hpos := State.update_hasPos_inv_of_le (AdditiveMetric.countBorrowMut ℓ') hlook hupd
          (by simp [Val.countBorrowMut]) hpos'
        exact (hlm_eq ℓ').mpr (hΩ.borrowMut_has_loanMut ℓ' hpos)
      borrowShrRes_has_loanShr := fun ℓ' hpos' => by
        have hpos := State.update_hasPos_inv_of_le (AdditiveMetric.countBorrowShrRes ℓ') hlook hupd
          (by simp [Val.countBorrowShrRes]) hpos'
        by_cases heq : ℓ' = ℓ
        · subst heq; exact False.elim (hno_bs hpos)
        · exact (hls_other ℓ' heq).mpr (hΩ.borrowShrRes_has_loanShr ℓ' hpos)
      loanMut_disjoint_loanShr := fun ℓ' ⟨h₁, h₂⟩ => by
        have h₁_old := (hlm_eq ℓ').mp h₁
        have h₂_old := State.update_hasPos_inv_of_le (AdditiveMetric.countLoanShr ℓ') hlook hupd
          (by simp [Val.countLoanShr]) h₂
        exact hΩ.loanMut_disjoint_loanShr ℓ' ⟨h₁_old, h₂_old⟩
      unique_loanMut := fun ℓ' =>
        State.update_atMostOne_of_le (AdditiveMetric.countLoanMut ℓ') hlook hupd
          (by simp [Val.countLoanMut]) (hΩ.unique_loanMut ℓ')
      unique_borrowMut := fun ℓ' =>
        State.update_atMostOne_of_le (AdditiveMetric.countBorrowMut ℓ') hlook hupd
          (by simp [Val.countBorrowMut]) (hΩ.unique_borrowMut ℓ')
      unique_loanShr := fun ℓ' =>
        State.update_atMostOne_of_le (AdditiveMetric.countLoanShr ℓ') hlook hupd
          (by simp [Val.countLoanShr]) (hΩ.unique_loanShr ℓ')
    }
  | activateReserved hm hloan hbor hvalid hnotInShr hclear₁ hclear₂ hnoLoan hupd₁ hupd₂ hsize =>
    rename_i Ω Ω₁ Ω₂ Ω₃ Ω' h_loan h_borrow ℓ τ v
    have hdisj := State.disjoint_borrowRes_loanShr hbor hloan hvalid
    have hloan₁ : Ω₁.lookup h_loan = some (.loanShr ℓ v) :=
      (State.lookup_of_update_disjoint hclear₁ hdisj).trans hloan
    have hloan₃ : Ω₃.lookup h_loan = some (.loanShr ℓ v) :=
      (State.lookup_of_update_disjoint hupd₁ hdisj).trans hloan
    have hls_wf := hΩ.lookup_wf hloan
    simp [Val.wf] at hls_wf
    have hv_nb := Val.canTakeImmBor_imp_noBot hls_wf.1.2
    have hbor_not_shr := State.not_insideSharedValue_of_lookup_borrowRes hΩ.wfVals hbor
    have hwf₃ := State.update_wfVals_of_not_insideSharedValue hΩ.wfVals hupd₁
      (by simp [Val.wf, hv_nb, hls_wf.2]) (by simpa [Val.noBot] using hv_nb) hbor_not_shr
    have hwfVals' := State.update_wfVals_of_not_insideSharedValue hwf₃ hupd₂ rfl rfl hnotInShr
    obtain ⟨hfr_lm, hfr_bm, hfr_ls, hfr_bs⟩ := State.freshLoan_not_hasPos hnoLoan
    have hlook₂ := State.lookup_of_update hclear₂
    obtain ⟨hv_lm, hv_bm, hv_ls, hv_bs⟩ := State.freshLoan_lookup_counts_zero hnoLoan hlook₂
    have hno_lm_Ω : ¬ Ω.HasPos (Val.countLoanMut ℓ) := fun hpos =>
      hfr_lm ((State.two_update_transfer (AdditiveMetric.countLoanMut ℓ) hbor hclear₁ hloan₁ hclear₂
        (by simp [Val.countLoanMut, hv_lm])).1.mpr hpos)
    have hno_bm_Ω : ¬ Ω.HasPos (Val.countBorrowMut ℓ) := fun hpos =>
      hfr_bm ((State.two_update_transfer (AdditiveMetric.countBorrowMut ℓ) hbor hclear₁ hloan₁ hclear₂
        (by simp [Val.countBorrowMut, hv_bm])).1.mpr hpos)
    have hno_lm₃ : ¬ Ω₃.HasPos (Val.countLoanMut ℓ) := fun hpos =>
      hno_lm_Ω (State.update_hasPos_inv_of_le (AdditiveMetric.countLoanMut ℓ) hbor hupd₁
        (by simp [Val.countLoanMut, hv_lm]) hpos)
    have hlm_self : Ω'.HasPos (Val.countLoanMut ℓ) :=
      State.update_hasPos_of_pos (AdditiveMetric.countLoanMut ℓ) hloan₃ hupd₂ (by simp [Val.countLoanMut])
    have hamo_lm_self : Ω'.AtMostOne (Val.countLoanMut ℓ) :=
      State.update_atMostOne_of_not_hasPos (AdditiveMetric.countLoanMut ℓ) hloan₃ hupd₂
        hno_lm₃ (by simp [Val.countLoanMut])
    have hamo_bm₃ : Ω₃.AtMostOne (Val.countBorrowMut ℓ) :=
      State.update_atMostOne_of_not_hasPos (AdditiveMetric.countBorrowMut ℓ) hbor hupd₁
        hno_bm_Ω (by simp [Val.countBorrowMut, hv_bm])
    have hamo_bm_self : Ω'.AtMostOne (Val.countBorrowMut ℓ) :=
      State.update_atMostOne_of_le (AdditiveMetric.countBorrowMut ℓ) hloan₃ hupd₂
        (by simp [Val.countBorrowMut]) hamo_bm₃
    have hno_ls_self : ¬ Ω'.HasPos (Val.countLoanShr ℓ) := fun hpos =>
      hfr_ls ((State.two_update_parallel_transfer (AdditiveMetric.countLoanShr ℓ)
        hbor hclear₁ hloan₁ hclear₂ hupd₁ hloan₃ hupd₂ (by simp [Val.countLoanShr])).1.mp hpos)
    have hamo_ls₁ : Ω₁.AtMostOne (Val.countLoanShr ℓ) :=
      State.update_atMostOne_of_le (AdditiveMetric.countLoanShr ℓ) hbor hclear₁
        (by simp [Val.countLoanShr]) (hΩ.unique_loanShr ℓ)
    have hamo_ls₂ : Ω₂.AtMostOne (Val.countLoanShr ℓ) :=
      State.update_atMostOne_of_le (AdditiveMetric.countLoanShr ℓ) hloan₁ hclear₂
        (by simp [Val.countLoanShr]) hamo_ls₁
    have hamo_ls_self : Ω'.AtMostOne (Val.countLoanShr ℓ) :=
      (State.two_update_parallel_transfer (AdditiveMetric.countLoanShr ℓ)
        hbor hclear₁ hloan₁ hclear₂ hupd₁ hloan₃ hupd₂ (by simp [Val.countLoanShr])).2 hamo_ls₂
    have hno_bs_self : ¬ Ω'.HasPos (Val.countBorrowShrRes ℓ) := fun hpos =>
      hfr_bs ((State.two_update_parallel_transfer (AdditiveMetric.countBorrowShrRes ℓ)
        hbor hclear₁ hloan₁ hclear₂ hupd₁ hloan₃ hupd₂ (by simp [Val.countBorrowShrRes])).1.mp hpos)
    have hbm_other : ∀ ℓ', ℓ' ≠ ℓ →
        (Ω'.HasPos (Val.countBorrowMut ℓ') ↔ Ω.HasPos (Val.countBorrowMut ℓ')) ∧
        (Ω.AtMostOne (Val.countBorrowMut ℓ') → Ω'.AtMostOne (Val.countBorrowMut ℓ')) := fun ℓ' hne =>
      State.two_update_transfer (AdditiveMetric.countBorrowMut ℓ') hbor hupd₁ hloan₃ hupd₂
        (by simp [Val.countBorrowMut, hne])
    have hlm_other : ∀ ℓ', ℓ' ≠ ℓ →
        (Ω'.HasPos (Val.countLoanMut ℓ') ↔ Ω.HasPos (Val.countLoanMut ℓ')) ∧
        (Ω.AtMostOne (Val.countLoanMut ℓ') → Ω'.AtMostOne (Val.countLoanMut ℓ')) := fun ℓ' hne =>
      State.two_update_transfer (AdditiveMetric.countLoanMut ℓ') hbor hupd₁ hloan₃ hupd₂
        (by simp [Val.countLoanMut, hne])
    have hls_other : ∀ ℓ', ℓ' ≠ ℓ →
        (Ω'.HasPos (Val.countLoanShr ℓ') ↔ Ω.HasPos (Val.countLoanShr ℓ')) ∧
        (Ω.AtMostOne (Val.countLoanShr ℓ') → Ω'.AtMostOne (Val.countLoanShr ℓ')) := fun ℓ' hne =>
      State.two_update_transfer (AdditiveMetric.countLoanShr ℓ') hbor hupd₁ hloan₃ hupd₂
        (by simp [Val.countLoanShr, hne])
    have hbs_other : ∀ ℓ', ℓ' ≠ ℓ →
        (Ω'.HasPos (Val.countBorrowShrRes ℓ') ↔ Ω.HasPos (Val.countBorrowShrRes ℓ')) := fun ℓ' hne =>
      (State.two_update_transfer (AdditiveMetric.countBorrowShrRes ℓ') hbor hupd₁ hloan₃ hupd₂
        (by simp [Val.countBorrowShrRes, hne])).1
    refine {
      wfVals := hwfVals'
      borrowMut_has_loanMut := fun ℓ' hpos' => by
        by_cases heq : ℓ' = ℓ
        · subst heq; exact hlm_self
        · exact (hlm_other ℓ' heq).1.mpr (hΩ.borrowMut_has_loanMut ℓ' ((hbm_other ℓ' heq).1.mp hpos'))
      borrowShrRes_has_loanShr := fun ℓ' hpos' => by
        by_cases heq : ℓ' = ℓ
        · subst heq; exact False.elim (hno_bs_self hpos')
        · exact (hls_other ℓ' heq).1.mpr (hΩ.borrowShrRes_has_loanShr ℓ' ((hbs_other ℓ' heq).mp hpos'))
      loanMut_disjoint_loanShr := fun ℓ' ⟨h₁, h₂⟩ => by
        by_cases heq : ℓ' = ℓ
        · subst heq; exact hno_ls_self h₂
        · exact hΩ.loanMut_disjoint_loanShr ℓ' ⟨(hlm_other ℓ' heq).1.mp h₁, (hls_other ℓ' heq).1.mp h₂⟩
      unique_loanMut := fun ℓ' => by
        by_cases heq : ℓ' = ℓ
        · subst heq; exact hamo_lm_self
        · exact (hlm_other ℓ' heq).2 (hΩ.unique_loanMut ℓ')
      unique_borrowMut := fun ℓ' => by
        by_cases heq : ℓ' = ℓ
        · subst heq; exact hamo_bm_self
        · exact (hbm_other ℓ' heq).2 (hΩ.unique_borrowMut ℓ')
      unique_loanShr := fun ℓ' => by
        by_cases heq : ℓ' = ℓ
        · subst heq; exact hamo_ls_self
        · exact (hls_other ℓ' heq).2 (hΩ.unique_loanShr ℓ')
    }
  | endPointer hm => rcases hm with hm | hm <;> cases hm
  | endLoc hm => rcases hm with hm | hm <;> cases hm
  | sharedLoanToLoc hm => cases hm
  | seq _ _ ih₁ ih₂ => exact ih₂ (ih₁ hΩ)
  | none _ => exact hΩ

/-! ### 8.5 Statement Evaluation (`StepEvalStmt.preserves_wf`, `StepEvalStmt.wf_of_empty`) -/

/-- Setting a fresh identifier `id` to `.bot τ` in a valid state `Ω` preserves `State.WF`. -/
theorem State.WF.set_fresh_bot {Ω : State} (hΩ : Ω.WF) {id : Ident} {τ : Ty} (hfresh : Ω id = none) :
    (Ω.set id (.bot τ)).WF := by
  have hvalAt : ∀ (f : Val → Nat), f (.bot τ) = 0 → (Ω.set id (.bot τ)).valAt f = Ω.valAt f := by
    intro f hbot
    funext id'
    by_cases heq : id' = id
    · subst heq; simp [State.valAt, State.set, hfresh, hbot]
    · simp [State.valAt, State.set, heq]
  have hlm : ∀ ℓ, (Ω.set id (.bot τ)).valAt (Val.countLoanMut ℓ) = Ω.valAt (Val.countLoanMut ℓ) :=
    fun ℓ => hvalAt _ rfl
  have hbm : ∀ ℓ, (Ω.set id (.bot τ)).valAt (Val.countBorrowMut ℓ) = Ω.valAt (Val.countBorrowMut ℓ) :=
    fun ℓ => hvalAt _ rfl
  have hls : ∀ ℓ, (Ω.set id (.bot τ)).valAt (Val.countLoanShr ℓ) = Ω.valAt (Val.countLoanShr ℓ) :=
    fun ℓ => hvalAt _ rfl
  have hbs : ∀ ℓ, (Ω.set id (.bot τ)).valAt (Val.countBorrowShrRes ℓ) = Ω.valAt (Val.countBorrowShrRes ℓ) :=
    fun ℓ => hvalAt _ rfl
  exact {
    wfVals := State.wfVals_set hΩ.wfVals id rfl
    borrowMut_has_loanMut := fun ℓ => by
      simp only [State.HasPos, hbm ℓ, hlm ℓ]; exact hΩ.borrowMut_has_loanMut ℓ
    borrowShrRes_has_loanShr := fun ℓ => by
      simp only [State.HasPos, hbs ℓ, hls ℓ]; exact hΩ.borrowShrRes_has_loanShr ℓ
    loanMut_disjoint_loanShr := fun ℓ => by
      simp only [State.HasPos, hlm ℓ, hls ℓ]; exact hΩ.loanMut_disjoint_loanShr ℓ
    unique_loanMut := fun ℓ => by
      simp only [State.AtMostOne, hlm ℓ]; exact hΩ.unique_loanMut ℓ
    unique_borrowMut := fun ℓ => by
      simp only [State.AtMostOne, hbm ℓ]; exact hΩ.unique_borrowMut ℓ
    unique_loanShr := fun ℓ => by
      simp only [State.AtMostOne, hls ℓ]; exact hΩ.unique_loanShr ℓ
  }

/-- Erasing an identifier `id` bound to `.bot τ` preserves `valAt f` for any counter `f` with `f (.bot τ) = 0`. -/
theorem State.valAt_erase_of_bot {Ω : State} {id : Ident} {τ : Ty} (hbot : Ω id = some (.bot τ))
    {f : Val → Nat} (hf : f (.bot τ) = 0) :
    (Ω.erase id).valAt f = Ω.valAt f := by
  funext id'
  by_cases heq : id' = id
  · subst heq; simp [State.valAt, State.erase, hbot, hf]
  · simp [State.valAt, State.erase, heq]

/-- Erasing an identifier `id` bound to `.bot τ` in a valid state `Ω` preserves `State.WF`. -/
theorem State.WF.erase_of_bot {Ω : State} (hΩ : Ω.WF) {id : Ident} {τ : Ty} (hbot : Ω id = some (.bot τ)) :
    (Ω.erase id).WF := by
  have hlm : ∀ ℓ, (Ω.erase id).valAt (Val.countLoanMut ℓ) = Ω.valAt (Val.countLoanMut ℓ) :=
    fun _ => State.valAt_erase_of_bot hbot rfl
  have hbm : ∀ ℓ, (Ω.erase id).valAt (Val.countBorrowMut ℓ) = Ω.valAt (Val.countBorrowMut ℓ) :=
    fun _ => State.valAt_erase_of_bot hbot rfl
  have hls : ∀ ℓ, (Ω.erase id).valAt (Val.countLoanShr ℓ) = Ω.valAt (Val.countLoanShr ℓ) :=
    fun _ => State.valAt_erase_of_bot hbot rfl
  have hbs : ∀ ℓ, (Ω.erase id).valAt (Val.countBorrowShrRes ℓ) = Ω.valAt (Val.countBorrowShrRes ℓ) :=
    fun _ => State.valAt_erase_of_bot hbot rfl
  exact {
    wfVals := State.wfVals_erase hΩ.wfVals id
    borrowMut_has_loanMut := fun ℓ => by
      simp only [State.HasPos, hbm ℓ, hlm ℓ]; exact hΩ.borrowMut_has_loanMut ℓ
    borrowShrRes_has_loanShr := fun ℓ => by
      simp only [State.HasPos, hbs ℓ, hls ℓ]; exact hΩ.borrowShrRes_has_loanShr ℓ
    loanMut_disjoint_loanShr := fun ℓ => by
      simp only [State.HasPos, hlm ℓ, hls ℓ]; exact hΩ.loanMut_disjoint_loanShr ℓ
    unique_loanMut := fun ℓ => by
      simp only [State.AtMostOne, hlm ℓ]; exact hΩ.unique_loanMut ℓ
    unique_borrowMut := fun ℓ => by
      simp only [State.AtMostOne, hbm ℓ]; exact hΩ.unique_borrowMut ℓ
    unique_loanShr := fun ℓ => by
      simp only [State.AtMostOne, hls ℓ]; exact hΩ.unique_loanShr ℓ
  }

/-- Erasing an identifier `id` bound to `.bot τ` in `Ω` preserves `ValStateWF v Ω`. -/
theorem ValStateWF.erase_of_bot {v : Val} {Ω : State} (hv : ValStateWF v Ω)
    {id : Ident} {τ : Ty} (hbot : Ω id = some (.bot τ)) :
    ValStateWF v (Ω.erase id) := by
  have hlm : ∀ ℓ, (Ω.erase id).valAt (Val.countLoanMut ℓ) = Ω.valAt (Val.countLoanMut ℓ) :=
    fun _ => State.valAt_erase_of_bot hbot rfl
  have hbm : ∀ ℓ, (Ω.erase id).valAt (Val.countBorrowMut ℓ) = Ω.valAt (Val.countBorrowMut ℓ) :=
    fun _ => State.valAt_erase_of_bot hbot rfl
  have hls : ∀ ℓ, (Ω.erase id).valAt (Val.countLoanShr ℓ) = Ω.valAt (Val.countLoanShr ℓ) :=
    fun _ => State.valAt_erase_of_bot hbot rfl
  exact {
    state_wf := hv.state_wf.erase_of_bot hbot
    val_wf := hv.val_wf
    val_noBot := hv.val_noBot
    val_no_loanMut := hv.val_no_loanMut
    val_no_loanShr := hv.val_no_loanShr
    val_borrowMut_has_loanMut := fun ℓ => by
      simp only [State.HasPos, hlm ℓ]; exact hv.val_borrowMut_has_loanMut ℓ
    val_borrowShrRes_has_loanShr := fun ℓ => by
      simp only [State.HasPos, hls ℓ]; exact hv.val_borrowShrRes_has_loanShr ℓ
    val_unique_borrowMut := fun ℓ => by
      simp only [State.HasPos, hbm ℓ]; exact hv.val_unique_borrowMut ℓ
  }

/-- Shared helper for preserving `State.WF` across an assignment write `Ω₁[h ← v] = Ω₂`
    followed by saving the overwritten value `v_p` in a fresh anonymous variable `_u`. -/
theorem assign_write_wf_of_wfVals {Ω₁ Ω₂ : State} {h : Hole} {v v_p : Val} {u : Unnamed}
    (hΩ₁ : Ω₁.WF)
    (hwf₂ : Ω₂.wfVals)
    (hset_wf : Ω₁ (.unnamed u) = none → (Ω₁.set (.unnamed u) v).WF)
    (hlook : Ω₁.lookup h = some v_p)
    (hupd : Ω₁.update h v = some Ω₂)
    (hfresh : Ω₂ (.unnamed u) = none) :
    (Ω₂.set (.unnamed u) v_p).WF := by
  have hvp_wf := hΩ₁.lookup_wf hlook
  have hwfVals_final := State.wfVals_set hwf₂ (.unnamed u) hvp_wf
  have hu_ne_base : Ident.unnamed u ≠ h.base := by
    intro heq
    have hnone : Ω₂.lookup (.id h.base) = none := by
      simpa [State.lookup, ← heq] using hfresh
    have hbad := State.lookup_none_of_isPrefixOf (Hole.id_base_isPrefixOf h) hnone
    rw [State.lookup_of_update hupd] at hbad
    cases hbad
  have hfresh₁ : Ω₁ (.unnamed u) = none := by
    have h_eq : ∀ {h₀ : Hole} {w₀ : Val} {Ω' : State},
        Ω₁.update h₀ w₀ = some Ω' → Ident.unnamed u ≠ h₀.base → Ω' (.unnamed u) = Ω₁ (.unnamed u) := by
      intro h₀
      induction h₀ with
      | id i =>
        intro w₀ Ω' hupd₀ hne
        simp [State.update] at hupd₀
        subst hupd₀
        exact State.set_ne Ω₁ w₀ hne
      | step h₀ δ ih =>
        intro w₀ Ω' hupd₀ hne
        cases δ <;> simp only [State.update] at hupd₀ <;> split at hupd₀ <;> try contradiction
        all_goals exact ih hupd₀ hne
    rw [← h_eq hupd hu_ne_base]
    exact hfresh
  have hΩ₁_ext := hset_wf hfresh₁
  have htransfer : ∀ {f : Val → Nat}, AdditiveMetric f →
      ((Ω₂.set (.unnamed u) v_p).HasPos f ↔ (Ω₁.set (.unnamed u) v).HasPos f) ∧
      ((Ω₁.set (.unnamed u) v).AtMostOne f → (Ω₂.set (.unnamed u) v_p).AtMostOne f) := by
    intro f hf
    obtain ⟨heq_base, hne_base⟩ := State.update_valAt hf hlook hupd
    apply State.transfer_hasPos_and_atMostOne h.base (.unnamed u)
    · intro id hid₁ hid₂
      rw [State.valAt_set_ne _ _ _ hid₂, State.valAt_set_ne _ _ _ hid₂, hne_base id hid₁]
    · simp only [Ne.symm hu_ne_base, ↓reduceIte]
      have h₁ := State.valAt_set_ne Ω₂ f v_p (Ne.symm hu_ne_base)
      have h₂ := State.valAt_set_self Ω₂ f (.unnamed u) v_p
      have h₃ := State.valAt_set_ne Ω₁ f v (Ne.symm hu_ne_base)
      have h₄ := State.valAt_set_self Ω₁ f (.unnamed u) v
      omega
  exact {
    wfVals := hwfVals_final
    borrowMut_has_loanMut := fun ℓ hpos =>
      (htransfer (AdditiveMetric.countLoanMut ℓ)).1.mpr
        (hΩ₁_ext.borrowMut_has_loanMut ℓ ((htransfer (AdditiveMetric.countBorrowMut ℓ)).1.mp hpos))
    borrowShrRes_has_loanShr := fun ℓ hpos =>
      (htransfer (AdditiveMetric.countLoanShr ℓ)).1.mpr
        (hΩ₁_ext.borrowShrRes_has_loanShr ℓ ((htransfer (AdditiveMetric.countBorrowShrRes ℓ)).1.mp hpos))
    loanMut_disjoint_loanShr := fun ℓ ⟨h₁, h₂⟩ =>
      hΩ₁_ext.loanMut_disjoint_loanShr ℓ
        ⟨(htransfer (AdditiveMetric.countLoanMut ℓ)).1.mp h₁,
         (htransfer (AdditiveMetric.countLoanShr ℓ)).1.mp h₂⟩
    unique_loanMut := fun ℓ =>
      (htransfer (AdditiveMetric.countLoanMut ℓ)).2 (hΩ₁_ext.unique_loanMut ℓ)
    unique_borrowMut := fun ℓ =>
      (htransfer (AdditiveMetric.countBorrowMut ℓ)).2 (hΩ₁_ext.unique_borrowMut ℓ)
    unique_loanShr := fun ℓ =>
      (htransfer (AdditiveMetric.countLoanShr ℓ)).2 (hΩ₁_ext.unique_loanShr ℓ)
  }

theorem ValStateWF.assign_write_wf {Ω₁ Ω₂ : State} {p : Place} {h : Hole} {v v_p : Val} {u : Unnamed}
    (hv : ValStateWF v Ω₁)
    (hres : ResolvePlace .llbc Ω₁ .mut p h)
    (hlook : Ω₁.lookup h = some v_p)
    (hupd : Ω₁.update h v = some Ω₂)
    (hfresh : Ω₂ (.unnamed u) = none) :
    (Ω₂.set (.unnamed u) v_p).WF :=
  assign_write_wf_of_wfVals hv.state_wf
    (State.update_wfVals_of_not_insideSharedValue hv.state_wf.wfVals hupd hv.val_wf hv.val_noBot
      (resolvePlace_mut_not_insideSharedValue hres))
    hv.set_fresh_wf hlook hupd hfresh

theorem InitVars.preserves_wf {Ω Ω' : State} {xs : List (Var × Ty)}
    (hinit : InitVars Ω xs Ω') (hΩ : Ω.WF) :
    Ω'.WF := by
  induction hinit with
  | nil => exact hΩ
  | cons hfresh _ ih => exact ih (hΩ.set_fresh_bot hfresh)

theorem PassArgs.preserves_wf {Ω Ω' : State} {xs : List (Var × Ty)} {ops : List Operand}
    (hargs : PassArgs .llbc Ω xs ops Ω') (hΩ : Ω.WF) :
    Ω'.WF := by
  induction hargs with
  | nil => exact hΩ
  | cons hop hfresh _ _ ih =>
    exact ih ((hop.preserves_wf hΩ).1.set_fresh_wf hfresh)

theorem DropVars.preserves_wf {Ω Ω' : State} {xs : List (Var × Ty)}
    (hdrop : DropVars .llbc Ω xs Ω') (hΩ : Ω.WF) :
    Ω'.WF := by
  induction hdrop with
  | nil => exact hΩ
  | @cons Ω₀ Ω₁ _ x τ _ h v_p u hres hlook _ hupd hfresh _ _ ih =>
    have hnot_bor : h.insideBorrowedValue = Bool.false := by cases hres; rfl
    have hwf₁ := State.update_wfVals_of_not_insideBorrowedValue hΩ.wfVals hupd rfl hnot_bor
    have hwf_set := assign_write_wf_of_wfVals hΩ hwf₁ (hΩ.set_fresh_bot (τ := τ)) hlook hupd hfresh
    have hbot : (Ω₁.set (.unnamed u) v_p) (.var x) = some (.bot τ) := by
      cases hres
      simp [State.update] at hupd
      subst hupd
      simp [State.set]
    exact ih (hwf_set.erase_of_bot hbot)

theorem PopReturn.preserves_wf {Ω Ω' : State} {retVar : Var} {retTy : Ty} {dest : Place}
    (hpop : PopReturn .llbc Ω retVar retTy dest Ω') (hΩ : Ω.WF) :
    Ω'.WF := by
  cases hpop with
  | mk hmove hres hlook _ hupd hfresh _ _ =>
    have hv := (hmove.preserves_wf hΩ).1
    refine (hv.erase_of_bot (τ := retTy) ?_).assign_write_wf hres hlook hupd hfresh
    cases hmove with
    | move hres_mov _ _ hupd_mov _ =>
      cases hres_mov
      simp [State.update] at hupd_mov
      subst hupd_mov
      simp [State.set]

/-- Statement evaluation `prog, Ω ⊢_llbc s ⇝^n .done r Ω'` preserves state validity `State.WF`. -/
theorem StepEvalStmt.preserves_wf {prog : Prog} {n : Nat} {Ω Ω' : State} {s : Stmt} {r : Outcome}
    (heval : StepEvalStmt .llbc prog n Ω s (.done r Ω')) (hΩ : Ω.WF) :
    Ω'.WF := by
  generalize hres_eq : StepResult.done r Ω' = res at heval
  induction heval generalizing r Ω' with
  | zero => cases hres_eq
  | reorg hreorg _ ih => exact ih (hreorg.preserves_wf hΩ) hres_eq
  | skip => cases hres_eq; exact hΩ
  | seqUnit _ _ ih₀ ih₁ => exact ih₁ (ih₀ hΩ rfl) hres_eq
  | seqPropagate _ _ ih₀ => cases hres_eq; exact ih₀ hΩ rfl
  | seqDiv => cases hres_eq
  | ifTrue hcond _ ih => exact ih (hcond.preserves_wf hΩ).1.state_wf hres_eq
  | ifFalse hcond _ ih => exact ih (hcond.preserves_wf hΩ).1.state_wf hres_eq
  | matchSum _ _ _ ih => exact ih hΩ hres_eq
  | output => cases hres_eq; exact hΩ
  | assign hrv hres hlook _ hupd hfresh _ _ =>
    cases hres_eq
    exact (hrv.preserves_wf hΩ).assign_write_wf hres hlook hupd hfresh
  | ret => cases hres_eq; exact hΩ
  | panic => cases hres_eq; exact hΩ
  | brk => cases hres_eq; exact hΩ
  | cont => cases hres_eq; exact hΩ
  | loopBreakInner _ ih => cases hres_eq; exact ih hΩ rfl
  | loopBreakOuter _ ih => cases hres_eq; exact ih hΩ rfl
  | loopContinueInner _ _ ih₁ ih₂ => exact ih₂ (ih₁ hΩ rfl) hres_eq
  | loopContinueOuter _ ih => cases hres_eq; exact ih hΩ rfl
  | loopPanic _ ih => cases hres_eq; exact ih hΩ rfl
  | loopReturn _ ih => cases hres_eq; exact ih hΩ rfl
  | loopDiv => cases hres_eq
  | callRet _ hargs hinit _ hdrop hpop ih =>
    cases hres_eq
    have hΩ₁ := hargs.preserves_wf hΩ
    have hΩ₂ := hinit.preserves_wf hΩ₁
    have hΩ₃ := ih hΩ₂ rfl
    have hΩ₄ := hdrop.preserves_wf hΩ₃
    exact hpop.preserves_wf hΩ₄
  | callPanic _ hargs hinit _ ih =>
    cases hres_eq
    exact ih (hinit.preserves_wf (hargs.preserves_wf hΩ)) rfl
  | callDiv => cases hres_eq

/-- Any terminating LLBC statement evaluation starting from `State.empty` produces a valid (`State.WF`) state. -/
theorem StepEvalStmt.wf_of_empty {prog : Prog} {n : Nat} {Ω' : State} {s : Stmt} {r : Outcome}
    (heval : StepEvalStmt .llbc prog n State.empty s (.done r Ω')) :
    Ω'.WF :=
  heval.preserves_wf State.WF.empty

/-!
================================================================================
## Key Theorems Summary
================================================================================
-/

-- 1. Empty state validity
#check @State.WF.empty

-- 2. Sanity properties of valid states (`State.WF`)
#check @State.WF.isLLBC
#check @State.WF.lookup_wf
#check @State.WF.no_nested_loanShr
#check @State.WF.borrowMut_hole_has_loanMut_hole
#check @State.WF.borrowShr_hole_has_loanShr_hole
#check @State.WF.borrowRes_hole_has_loanShr_hole
#check @State.WF.resolvePlaceIn_unwraps_at_most_one_loanShr
#check @ReadPlace.val_wf

-- 3. Preservation of validity across all LLBC steps
#check @CopyVal.wf_and_counts
#check @EvalOp.preserves_wf
#check @SharedLoanStep.preserves_wf
#check @EvalRval.preserves_wf
#check @Reorg.preserves_wf
#check @StepEvalStmt.preserves_wf
#check @StepEvalStmt.wf_of_empty

end LeanDev.LLBC
