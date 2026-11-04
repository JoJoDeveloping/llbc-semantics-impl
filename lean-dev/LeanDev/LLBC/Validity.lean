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

theorem valAt_shiftFrame (δ : Int) (Ω : State) (f : Val → Nat) (id : Ident) :
    (Ω.shiftFrame δ).valAt f id = Ω.valAt f (id.shiftFrame (-δ)) := by
  simp [valAt, shiftFrame_apply]

theorem HasPos.shiftFrame (δ : Int) {Ω : State} {f : Val → Nat} (h : Ω.HasPos f) :
    (Ω.shiftFrame δ).HasPos f := by
  obtain ⟨id, hid⟩ := h
  refine ⟨id.shiftFrame δ, ?_⟩
  rw [valAt_shiftFrame]
  simp [Ident.shiftFrame_shiftFrame, hid]

theorem HasPos.of_shiftFrame (δ : Int) {Ω : State} {f : Val → Nat} (h : (Ω.shiftFrame δ).HasPos f) :
    Ω.HasPos f := by
  obtain ⟨id, hid⟩ := h
  rw [valAt_shiftFrame] at hid
  exact ⟨id.shiftFrame (-δ), hid⟩

@[simp]
theorem hasPos_shiftFrame_iff (δ : Int) (Ω : State) (f : Val → Nat) :
    (Ω.shiftFrame δ).HasPos f ↔ Ω.HasPos f :=
  ⟨HasPos.of_shiftFrame δ, HasPos.shiftFrame δ⟩

theorem AtMostOne.shiftFrame (δ : Int) {Ω : State} {f : Val → Nat} (h : Ω.AtMostOne f) :
    (Ω.shiftFrame δ).AtMostOne f := by
  constructor
  · intro id; rw [valAt_shiftFrame]; exact h.1 _
  · intro id₁ id₂ h₁ h₂
    rw [valAt_shiftFrame] at h₁ h₂
    have := h.2 _ _ h₁ h₂
    exact (Ident.shiftFrame_inj (-δ)).mp this

theorem wfVals.shiftFrame (δ : Int) {Ω : State} (h : Ω.wfVals) :
    (Ω.shiftFrame δ).wfVals := by
  intro id v hv
  simp only [shiftFrame_apply] at hv
  exact h (id.shiftFrame (-δ)) v hv

theorem WF.shiftFrame (δ : Int) {Ω : State} (h : Ω.WF) :
    (Ω.shiftFrame δ).WF := by
  refine ⟨h.wfVals.shiftFrame δ, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro ℓ hpos
    rw [hasPos_shiftFrame_iff] at hpos ⊢
    exact h.borrowMut_has_loanMut ℓ hpos
  · intro ℓ hpos
    rw [hasPos_shiftFrame_iff] at hpos ⊢
    exact h.borrowShrRes_has_loanShr ℓ hpos
  · intro ℓ
    rw [hasPos_shiftFrame_iff, hasPos_shiftFrame_iff]
    exact h.loanMut_disjoint_loanShr ℓ
  · intro ℓ
    exact h.unique_loanMut ℓ |>.shiftFrame δ
  · intro ℓ
    exact h.unique_borrowMut ℓ |>.shiftFrame δ
  · intro ℓ
    exact h.unique_loanShr ℓ |>.shiftFrame δ

abbrev WF.pushFrame {Ω : State} (h : Ω.WF) : Ω.pushFrame.WF :=
  h.shiftFrame 1

abbrev WF.popFrame {Ω : State} (h : Ω.WF) : Ω.popFrame.WF :=
  h.shiftFrame (-1)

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

theorem ValStateWF.shiftFrame (δ : Int) {v : Val} {Ω : State} (hv : ValStateWF v Ω) :
    ValStateWF v (Ω.shiftFrame δ) where
  state_wf := hv.state_wf.shiftFrame δ
  val_wf := hv.val_wf
  val_noBot := hv.val_noBot
  val_no_loanMut := hv.val_no_loanMut
  val_no_loanShr := hv.val_no_loanShr
  val_borrowMut_has_loanMut := fun ℓ h =>
    (State.hasPos_shiftFrame_iff δ Ω _).mpr (hv.val_borrowMut_has_loanMut ℓ h)
  val_borrowShrRes_has_loanShr := fun ℓ h =>
    (State.hasPos_shiftFrame_iff δ Ω _).mpr (hv.val_borrowShrRes_has_loanShr ℓ h)
  val_unique_borrowMut := fun ℓ =>
    ⟨(hv.val_unique_borrowMut ℓ).1,
     fun h hpos => (hv.val_unique_borrowMut ℓ).2 h ((State.hasPos_shiftFrame_iff δ Ω _).mp hpos)⟩

abbrev ValStateWF.popFrame {v : Val} {Ω : State} (hv : ValStateWF v Ω) :
    ValStateWF v Ω.popFrame :=
  hv.shiftFrame (-1)

/-!
================================================================================
## Section 2: Value Well-Formedness & Capability Lemmas
================================================================================
-/

namespace Val

/-- Every well-formed LLBC value is a pure LLBC value (no `loc` or `ptr`). -/
theorem wf_imp_isLLBC {v : Val} (h : v.wf = Bool.true) : v.isLLBC = Bool.true := by
  induction v <;> simp_all [wf, isLLBC]

/-- A value that can be shared-borrowed (`canTakeImmBor`) contains no `⊥`. -/
theorem canTakeImmBor_imp_noBot {v : Val} (h : v.canTakeImmBor = Bool.true) :
    v.noBot = Bool.true := by
  induction v <;> simp_all [canTakeImmBor, noBot]

/-- A value that can be mutably borrowed (`canTakeMutBor`) can also be shared-borrowed (`canTakeImmBor`). -/
theorem canTakeMutBor_imp_canTakeImmBor {v : Val} (h : v.canTakeMutBor = Bool.true) :
    v.canTakeImmBor = Bool.true := by
  induction v <;> simp_all [canTakeMutBor, canTakeImmBor]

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
  induction v <;> simp_all [canEndMutBor, noBot, canTakeMutBor]

/-- A value that can be mutably borrowed (`canTakeMutBor`) also satisfies `canEndMutBor`. -/
theorem canEndMutBor_of_canTakeMutBor {v : Val} (h : v.canTakeMutBor = Bool.true) :
    v.canEndMutBor = Bool.true := by
  induction v <;> simp_all [canTakeMutBor, canEndMutBor]

/-- On a well-formed LLBC value (`v.wf = true`), `stripLoansAndLocs` strips at most one outer `loan^s`
    (since `v` has no `loc` and no directly nested `loan^s`). -/
theorem stripLoansAndLocs_of_wf {v : Val} (hwf : v.wf = Bool.true) :
    v.stripLoansAndLocs = match v with | .loanShr _ w => w | _ => v := by
  cases v <;> try rfl
  · rename_i w; cases w <;> simp [Val.isLoanShr, Val.wf, Val.stripLoansAndLocs] at hwf ⊢
  · simp [Val.wf] at hwf

/-!
================================================================================
## Section 3: Loan & Borrow Occurrence Count Lemmas
================================================================================
-/

/-! ### 3.1 Zero-Count and Equivalence Lemmas on `Val` -/

theorem countLoanMut_eq_zero_of_canEndMutBor {v : Val} (h : v.canEndMutBor = Bool.true) (ℓ : Loan) :
    v.countLoanMut ℓ = 0 := by
  induction v <;> simp_all [canEndMutBor, countLoanMut]

theorem countLoanShr_eq_zero_of_canEndMutBor {v : Val} (h : v.canEndMutBor = Bool.true) (ℓ : Loan) :
    v.countLoanShr ℓ = 0 := by
  induction v <;> simp_all [canEndMutBor, countLoanShr]

theorem countLoanMut_eq_zero_of_canTakeImmBor {v : Val} (h : v.canTakeImmBor = Bool.true) (ℓ : Loan) :
    v.countLoanMut ℓ = 0 := by
  induction v <;> simp_all [canTakeImmBor, countLoanMut]

theorem countLoanMut_eq_zero_of_canTakeMutBor {v : Val} (h : v.canTakeMutBor = Bool.true) (ℓ : Loan) :
    v.countLoanMut ℓ = 0 :=
  countLoanMut_eq_zero_of_canEndMutBor (canEndMutBor_of_canTakeMutBor h) ℓ

theorem countLoanShr_eq_zero_of_canTakeMutBor {v : Val} (h : v.canTakeMutBor = Bool.true) (ℓ : Loan) :
    v.countLoanShr ℓ = 0 :=
  countLoanShr_eq_zero_of_canEndMutBor (canEndMutBor_of_canTakeMutBor h) ℓ

theorem containsBorrowShrRes_iff_countBorrowShrRes_pos (v : Val) (ℓ : Loan) :
    v.containsBorrowShrRes ℓ = Bool.true ↔ v.countBorrowShrRes ℓ > 0 := by
  induction v <;> simp_all [containsBorrowShrRes, countBorrowShrRes] <;> grind

theorem counts_eq_zero_of_containsLoan_false {v : Val} {ℓ : Loan}
    (h : v.containsLoan ℓ = Bool.false) :
    v.countLoanMut ℓ = 0 ∧ v.countBorrowMut ℓ = 0 ∧
    v.countLoanShr ℓ = 0 ∧ v.countBorrowShrRes ℓ = 0 := by
  induction v <;> simp_all [containsLoan, countLoanMut, countBorrowMut, countLoanShr, countBorrowShrRes]

end Val

/-! ### 3.2 `CopyVal` Well-Formedness and Count Properties -/

/-- Copying a well-formed LLBC value produces a well-formed value with `canTakeMutBor = true`,
    no loans or mutable borrows, and at most as many shared borrows as the source value. -/
theorem CopyVal.wf_and_counts {v v' : Val} (hcopy : CopyVal v v') (hwf : v.wf = Bool.true) :
    v'.wf = Bool.true ∧ v'.canTakeMutBor = Bool.true ∧
    ∀ ℓ, v'.countLoanMut ℓ = 0 ∧ v'.countBorrowMut ℓ = 0 ∧
         v'.countLoanShr ℓ = 0 ∧ v'.countBorrowShrRes ℓ ≤ v.countBorrowShrRes ℓ := by
  induction hcopy <;>
    simp_all [Val.wf, Val.canTakeMutBor, Val.countLoanMut, Val.countBorrowMut,
      Val.countLoanShr, Val.countBorrowShrRes]
  intro ℓ; grind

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

theorem AdditiveMetric.countLoanMut (ℓ : Loan) : AdditiveMetric (Val.countLoanMut ℓ) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> intros <;> simp [Val.countLoanMut] <;> omega

theorem AdditiveMetric.countBorrowMut (ℓ : Loan) : AdditiveMetric (Val.countBorrowMut ℓ) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> intros <;> simp [Val.countBorrowMut] <;> omega

theorem AdditiveMetric.countLoanShr (ℓ : Loan) : AdditiveMetric (Val.countLoanShr ℓ) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> intros <;> simp [Val.countLoanShr] <;> omega

theorem AdditiveMetric.countBorrowShrRes (ℓ : Loan) : AdditiveMetric (Val.countBorrowShrRes ℓ) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> intros <;> simp [Val.countBorrowShrRes] <;> omega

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
  | id j => simp_all [Hole.IsPrefixOf]
  | step h₂ δ ih =>
    rcases hpref with rfl | hpref
    · exact heq
    · cases δ <;> simp [State.lookup, ih hpref]

private theorem Hole.exists_step_isPrefixOf {h₁ h₂ : Hole}
    (hpref : h₁.IsPrefixOf h₂) (hne : h₁ ≠ h₂) :
    ∃ δ, (h₁.step δ).IsPrefixOf h₂ := by
  induction h₂ with
  | id j => simp_all [Hole.IsPrefixOf]
  | step h₂ δ ih =>
    rcases hpref with rfl | hpref
    · contradiction
    · by_cases heq : h₁ = h₂
      · exact ⟨δ, Or.inl (heq ▸ rfl)⟩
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
  | id j => simp_all [Hole.IsPrefixOf]
  | step h' δ ih =>
    rcases hpref with rfl | hpref
    · simp_all
    · cases δ <;> simp only [lookup] at hlook <;> split at hlook <;> try contradiction
      all_goals try cases hlook
      all_goals have := ih hpref ‹_›; simp_all [Val.canEndMutBor]

private theorem lookup_of_update {Ω Ω' : State} {h : Hole} {w : Val} (hupd : Ω.update h w = some Ω') :
    Ω'.lookup h = some w := by
  induction h generalizing w Ω' with
  | id i => simp [update] at hupd; subst hupd; simp [lookup]
  | step h δ ih =>
    cases δ <;> simp only [update] at hupd <;> split at hupd <;> try contradiction
    all_goals simp [lookup, ih hupd]

private theorem apply_of_update_ne_base {Ω Ω' : State} {h : Hole} {w : Val} {id : Ident}
    (hupd : Ω.update h w = some Ω') (hne : id ≠ h.base) :
    Ω' id = Ω id := by
  induction h generalizing w Ω' with
  | id i => simp [update] at hupd; subst hupd; exact set_ne Ω w hne
  | step h δ ih =>
    cases δ <;> simp only [update] at hupd <;> split at hupd <;> try contradiction
    all_goals exact ih hupd hne

private theorem lookup_set_ne_base (Ω : State) {h : Hole} {id : Ident} (v₀ : Val) (hne : h.base ≠ id) :
    (Ω.set id v₀).lookup h = Ω.lookup h := by
  induction h with
  | id i => simp_all [Hole.base, lookup]
  | step h δ ih => cases δ <;> simp [lookup, ih hne]

private theorem lookup_of_update_disjoint {Ω Ω' : State} {h₁ h₂ : Hole} {w : Val}
    (hupd : Ω.update h₁ w = some Ω')
    (hdisj : h₁.Disjoint h₂) :
    Ω'.lookup h₂ = Ω.lookup h₂ := by
  rcases hdisj with ⟨hnot₁, hnot₂⟩
  induction h₁ generalizing w Ω' with
  | id i =>
    simp [State.update] at hupd; subst hupd
    exact lookup_set_ne_base Ω w (fun heq => hnot₁ (heq ▸ Hole.id_base_isPrefixOf h₂))
  | step h₁ δ₁ ih =>
    have hnot₂' : ¬ h₂.IsPrefixOf h₁ := fun h => hnot₂ (Or.inr h)
    by_cases hpref : h₁.IsPrefixOf h₂
    · obtain ⟨δ₂, hstep₂⟩ := Hole.exists_step_isPrefixOf hpref (by rintro rfl; exact hnot₂' (Hole.isPrefixOf_refl _))
      have hne_δ : δ₁ ≠ δ₂ := by rintro rfl; exact hnot₁ hstep₂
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
  have hne : h_bor ≠ h_loan := by rintro rfl; simp_all
  refine ⟨fun hpref => ?_, fun hpref => ?_⟩
  · obtain ⟨δ, hstep⟩ := Hole.exists_step_isPrefixOf hpref hne
    by_cases hδ : δ = .borrowMut
    · subst hδ
      have := lookup_canEndMutBor_of_isPrefixOf hstep (by simp [lookup, hbor]) hvalid hloan
      simp [Val.canEndMutBor] at this
    · have := lookup_none_of_isPrefixOf (Ω := Ω) hstep (by cases δ <;> simp_all [lookup])
      simp_all
  · obtain ⟨δ, hstep⟩ := Hole.exists_step_isPrefixOf hpref hne.symm
    have := lookup_none_of_isPrefixOf (Ω := Ω) hstep (by cases δ <;> simp [lookup, hloan])
    simp_all

theorem disjoint_borrowRes_loanShr {Ω : State} {h_bor h_loan : Hole} {ℓ ℓ' : Loan} {v : Val}
    (hbor : Ω.lookup h_bor = some (.borrowRes ℓ))
    (hloan : Ω.lookup h_loan = some (.loanShr ℓ' v))
    (hvalid : v.canEndMutBor = Bool.true) :
    h_bor.Disjoint h_loan := by
  have hne : h_bor ≠ h_loan := by rintro rfl; simp_all
  refine ⟨fun hpref => ?_, fun hpref => ?_⟩
  · obtain ⟨δ, hstep⟩ := Hole.exists_step_isPrefixOf hpref hne
    have := lookup_none_of_isPrefixOf (Ω := Ω) hstep (by cases δ <;> simp [lookup, hbor])
    simp_all
  · obtain ⟨δ, hstep⟩ := Hole.exists_step_isPrefixOf hpref hne.symm
    by_cases hδ : δ = .loanShr
    · subst hδ
      have := lookup_canEndMutBor_of_isPrefixOf hstep (by simp [lookup, hloan]) hvalid hbor
      simp [Val.canEndMutBor] at this
    · have := lookup_none_of_isPrefixOf (Ω := Ω) hstep (by cases δ <;> simp_all [lookup])
      simp_all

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
  simp [HasPos]

/-! ### 5.2 Single-Hole Lookup and Update Conservation Laws -/

theorem lookup_le_valAt_base {f : Val → Nat} (hf : AdditiveMetric f)
    {Ω : State} {h : Hole} {v : Val} (hlook : Ω.lookup h = some v) :
    f v ≤ Ω.valAt f h.base := by
  induction h generalizing v with
  | id i => simp_all [lookup, Hole.base, valAt]
  | step h δ ih =>
    cases δ <;> simp only [lookup] at hlook <;> split at hlook <;> try contradiction
    all_goals
      cases hlook
      have hle := ih ‹_›
      simp only [Hole.base, hf.pair, hf.left, hf.right] at hle ⊢
      first | omega | exact Nat.le_trans (hf.borrowMut_le _ _) hle |
        exact Nat.le_trans (hf.loanShr_le _ _) hle | exact Nat.le_trans (hf.loc_le _ _) hle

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
    simp [lookup] at hlook; simp [update] at hupd; subst hupd
    exact ⟨by simp [Hole.base, valAt, hlook]; omega, fun id hne => valAt_set_ne Ω f w hne⟩
  | step h δ ih =>
    cases δ <;> simp only [lookup] at hlook <;> simp only [update] at hupd <;>
      split at hlook <;> try contradiction
    all_goals
      rename_i hprev
      cases hlook
      simp only [hprev] at hupd
      obtain ⟨heq, hne⟩ := ih hprev hupd
      simp only [Hole.base, hf.pair, hf.left, hf.right] at heq ⊢
      exact ⟨by grind [hf.borrowMut_add, hf.loanShr_add, hf.loc_add], hne⟩

theorem update_hasPos_of_le {f : Val → Nat} (hf : AdditiveMetric f)
    {Ω Ω' : State} {h : Hole} {v w : Val}
    (hlook : Ω.lookup h = some v) (hupd : Ω.update h w = some Ω')
    (hle : f v ≤ f w) (hpos : Ω.HasPos f) :
    Ω'.HasPos f := by
  obtain ⟨heq, hne⟩ := update_valAt hf hlook hupd
  obtain ⟨id, hid⟩ := hpos
  by_cases hid_eq : id = h.base
  · exact ⟨h.base, by grind⟩
  · exact ⟨id, by grind⟩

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
  · by_cases hw : f w > 0
    · exact Or.inr hw
    · exact Or.inl ⟨h.base, by grind⟩
  · exact Or.inl ⟨id, by grind⟩

theorem update_hasPos_inv_of_le {f : Val → Nat} (hf : AdditiveMetric f)
    {Ω Ω' : State} {h : Hole} {v w : Val}
    (hlook : Ω.lookup h = some v) (hupd : Ω.update h w = some Ω')
    (hle : f w ≤ f v) (hpos' : Ω'.HasPos f) :
    Ω.HasPos f := by
  obtain ⟨heq, hne⟩ := update_valAt hf hlook hupd
  obtain ⟨id, hid⟩ := hpos'
  by_cases hid_eq : id = h.base
  · exact ⟨h.base, by grind⟩
  · exact ⟨id, by grind⟩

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
  exact atMostOne_mono hamo (fun id => by by_cases id = h.base <;> grind)

theorem update_atMostOne_of_not_hasPos {f : Val → Nat} (hf : AdditiveMetric f)
    {Ω Ω' : State} {h : Hole} {v w : Val}
    (hlook : Ω.lookup h = some v) (hupd : Ω.update h w = some Ω')
    (hno : ¬ Ω.HasPos f) (hw : f w ≤ 1) :
    Ω'.AtMostOne f := by
  obtain ⟨heq, hne⟩ := update_valAt hf hlook hupd
  have hzero := (not_hasPos_iff Ω f).mp hno
  have := lookup_le_valAt_base hf hlook
  have := hzero h.base
  refine ⟨fun id => by by_cases id = h.base <;> grind,
          fun id₁ id₂ h₁ h₂ => by by_cases id₁ = h.base <;> by_cases id₂ = h.base <;> grind⟩

theorem update_zero_of_atMostOne {f : Val → Nat} (hf : AdditiveMetric f)
    {Ω Ω' : State} {h : Hole} {v w : Val}
    (hlook : Ω.lookup h = some v) (hupd : Ω.update h w = some Ω')
    (hamo : Ω.AtMostOne f) (hv : f v ≥ 1) (hw : f w = 0) :
    f v = 1 ∧ ¬ Ω'.HasPos f := by
  obtain ⟨heq, hne⟩ := update_valAt hf hlook hupd
  have := lookup_le_valAt_base hf hlook
  have := hamo.1 h.base
  refine ⟨by omega, (not_hasPos_iff Ω' f).mpr (fun id => ?_)⟩
  by_cases hid : id = h.base
  · grind
  · have := hamo.2 id h.base; grind

theorem update_move_split {f : Val → Nat} (hf : AdditiveMetric f)
    {Ω Ω' : State} {h : Hole} {v w : Val}
    (hlook : Ω.lookup h = some v) (hupd : Ω.update h w = some Ω')
    (hamo : Ω.AtMostOne f) (hw : f w = 0) :
    Ω'.AtMostOne f ∧ f v ≤ 1 ∧ (f v > 0 → ¬ Ω'.HasPos f) := by
  have hamo' := update_atMostOne_of_le hf hlook hupd (by omega) hamo
  have := lookup_le_valAt_base hf hlook
  have := hamo.1 h.base
  exact ⟨hamo', by omega, fun hpos => (update_zero_of_atMostOne hf hlook hupd hamo hpos hw).2⟩

/-! ### 5.3 Two-Identifier and Two-Hole Transfer Laws -/

theorem transfer_hasPos_and_atMostOne {Ω₀ Ω₁ : State} {f : Val → Nat} (i₁ i₂ : Ident)
    (hother : ∀ id, id ≠ i₁ → id ≠ i₂ → Ω₁.valAt f id = Ω₀.valAt f id)
    (hsum : Ω₁.valAt f i₁ + (if i₁ = i₂ then 0 else Ω₁.valAt f i₂) =
            Ω₀.valAt f i₁ + (if i₁ = i₂ then 0 else Ω₀.valAt f i₂)) :
    (Ω₁.HasPos f ↔ Ω₀.HasPos f) ∧ (Ω₀.AtMostOne f → Ω₁.AtMostOne f) := by
  have hpos_pair : (Ω₁.valAt f i₁ > 0 ∨ Ω₁.valAt f i₂ > 0) ↔
                  (Ω₀.valAt f i₁ > 0 ∨ Ω₀.valAt f i₂ > 0) := by
    by_cases i₁ = i₂ <;> grind
  refine ⟨⟨?_, ?_⟩, fun ⟨hamo₁, hamo₂⟩ => ?_⟩
  · rintro ⟨id, hid⟩
    by_cases h₁ : id = i₁
    · rcases hpos_pair.mp (Or.inl (h₁ ▸ hid)) with h | h <;> exact ⟨_, h⟩
    · by_cases h₂ : id = i₂
      · rcases hpos_pair.mp (Or.inr (h₂ ▸ hid)) with h | h <;> exact ⟨_, h⟩
      · exact ⟨id, by grind⟩
  · rintro ⟨id, hid⟩
    by_cases h₁ : id = i₁
    · rcases hpos_pair.mpr (Or.inl (h₁ ▸ hid)) with h | h <;> exact ⟨_, h⟩
    · by_cases h₂ : id = i₂
      · rcases hpos_pair.mpr (Or.inr (h₂ ▸ hid)) with h | h <;> exact ⟨_, h⟩
      · exact ⟨id, by grind⟩
  · have : Ω₁.valAt f i₁ + (if i₁ = i₂ then 0 else Ω₁.valAt f i₂) ≤ 1 := by
      have := hamo₁ i₁; have := hamo₁ i₂; have := hamo₂ i₁ i₂; by_cases i₁ = i₂ <;> grind
    refine ⟨fun id => by have := hamo₁ id; by_cases id = i₁ <;> by_cases id = i₂ <;> grind,
            fun a b ha hb => by
              have := hamo₂ a b; have := hamo₂ a i₁; have := hamo₂ a i₂
              have := hamo₂ b i₁; have := hamo₂ b i₂
              by_cases a = i₁ <;> by_cases a = i₂ <;> by_cases b = i₁ <;> by_cases b = i₂ <;>
                by_cases i₁ = i₂ <;> grind⟩

theorem two_update_valAt {f : Val → Nat} (hf : AdditiveMetric f)
    {Ω Ω₁ Ω' : State} {h₁ h₂ : Hole} {v₁ w₁ v₂ w₂ : Val}
    (hlook₁ : Ω.lookup h₁ = some v₁) (hupd₁ : Ω.update h₁ w₁ = some Ω₁)
    (hlook₂ : Ω₁.lookup h₂ = some v₂) (hupd₂ : Ω₁.update h₂ w₂ = some Ω') :
    (∀ id, id ≠ h₁.base → id ≠ h₂.base → Ω'.valAt f id = Ω.valAt f id) ∧
    (Ω'.valAt f h₁.base + (if h₁.base = h₂.base then 0 else Ω'.valAt f h₂.base)) + (f v₁ + f v₂) =
      (Ω.valAt f h₁.base + (if h₁.base = h₂.base then 0 else Ω.valAt f h₂.base)) + (f w₁ + f w₂) := by
  obtain ⟨heq₁, hne₁⟩ := update_valAt hf hlook₁ hupd₁
  obtain ⟨heq₂, hne₂⟩ := update_valAt hf hlook₂ hupd₂
  exact ⟨fun id hid₁ hid₂ => by grind, by by_cases h₁.base = h₂.base <;> grind⟩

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
    all_goals try cases hlook
    all_goals have := ih ‹_›; simp_all [Val.wf]

theorem lookup_noBot_of_insideBorrowedValue {Ω : State} (hΩ : Ω.wfVals) {h : Hole} {v : Val}
    (hlook : Ω.lookup h = some v) (hbor : h.insideBorrowedValue = Bool.true) :
    v.noBot = Bool.true := by
  induction h generalizing v with
  | id i => simp [Hole.insideBorrowedValue] at hbor
  | step h δ ih =>
    simp [Hole.insideBorrowedValue] at hbor
    cases δ <;> simp only [lookup] at hlook <;> split at hlook <;> try contradiction
    all_goals try cases hlook
    all_goals
      have hwf := lookup_wf hΩ ‹_›
      simp_all [ValStep.isBorrowed, Val.noBot, Val.wf, Val.canTakeImmBor_imp_noBot]

theorem lookup_canTakeImmBor_of_insideSharedValue {Ω : State} (hΩ : Ω.wfVals) {h : Hole} {v : Val}
    (hlook : Ω.lookup h = some v) (hshr : h.insideSharedValue = Bool.true) :
    v.canTakeImmBor = Bool.true := by
  induction h generalizing v with
  | id i => simp [Hole.insideSharedValue] at hshr
  | step h δ ih =>
    simp [Hole.insideSharedValue] at hshr
    cases δ <;> simp only [lookup] at hlook <;> split at hlook <;> try contradiction
    all_goals try cases hlook
    all_goals
      have hwf := lookup_wf hΩ ‹_›
      simp_all [ValStep.isShared, Val.canTakeImmBor, Val.wf]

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
  | id i => simp [update] at hupd; subst hupd; exact wfVals_set hΩ i hw
  | step h δ ih =>
    cases δ <;> simp only [update] at hupd <;> split at hupd <;> try contradiction
    · rename_i v₀ v₁ hpair
      have hp_wf := lookup_wf hΩ hpair
      apply ih hupd (by simp_all [Val.wf])
        (fun hb => by have := lookup_noBot_of_insideBorrowedValue hΩ hpair hb; simp_all [Hole.insideBorrowedValue, ValStep.isBorrowed, Val.noBot])
        (fun hs => by have := lookup_canTakeImmBor_of_insideSharedValue hΩ hpair hs; simp_all [Hole.insideSharedValue, ValStep.isShared, Val.canTakeImmBor])
        (fun _ _ => rfl)
    · rename_i v₀ v₁ hpair
      have hp_wf := lookup_wf hΩ hpair
      apply ih hupd (by simp_all [Val.wf])
        (fun hb => by have := lookup_noBot_of_insideBorrowedValue hΩ hpair hb; simp_all [Hole.insideBorrowedValue, ValStep.isBorrowed, Val.noBot])
        (fun hs => by have := lookup_canTakeImmBor_of_insideSharedValue hΩ hpair hs; simp_all [Hole.insideSharedValue, ValStep.isShared, Val.canTakeImmBor])
        (fun _ _ => rfl)
    · apply ih hupd (by simpa [Val.wf] using hw)
        (fun hb => by simp_all [Hole.insideBorrowedValue, ValStep.isBorrowed, Val.noBot])
        (fun hs => by simp_all [Hole.insideSharedValue, ValStep.isShared, Val.canTakeImmBor])
        (fun _ _ => rfl)
    · apply ih hupd (by simpa [Val.wf] using hw)
        (fun hb => by simp_all [Hole.insideBorrowedValue, ValStep.isBorrowed, Val.noBot])
        (fun hs => by simp_all [Hole.insideSharedValue, ValStep.isShared, Val.canTakeImmBor])
        (fun _ _ => rfl)
    · have hnb := hbor (by simp [Hole.insideBorrowedValue, ValStep.isBorrowed])
      apply ih hupd (by simp [Val.wf, hnb, hw]) (fun _ => hnb)
        (fun hs => by simp_all [Hole.insideSharedValue, ValStep.isShared, Val.canTakeImmBor])
        (fun _ _ => rfl)
    · rename_i ℓ v₀ hls
      have himm := hshr (by simp [Hole.insideSharedValue, ValStep.isShared])
      apply ih hupd (by simp [Val.wf, hnest h rfl, himm, hw])
        (fun _ => Val.canTakeImmBor_imp_noBot himm) (fun _ => himm)
      rintro h₀ rfl; simp [lookup] at hls; split at hls <;> try contradiction
      cases hls; have hwf₀ := lookup_wf hΩ ‹_›; simp [Val.wf, Val.isLoanShr] at hwf₀
    · have hwf := lookup_wf hΩ ‹_›; simp [Val.wf] at hwf

theorem update_wfVals_of_not_insideBorrowedValue {Ω Ω' : State} (hΩ : Ω.wfVals) {h : Hole} {w : Val}
    (hupd : Ω.update h w = some Ω') (hw : w.wf = Bool.true)
    (hnot : h.insideBorrowedValue = Bool.false) :
    Ω'.wfVals := by
  have hnot_s : h.insideSharedValue = Bool.false := by
    cases hs : h.insideSharedValue
    · rfl
    · have := Hole.insideSharedValue_imp_insideBorrowedValue hs; simp_all
  exact update_wfVals hΩ hupd hw (by simp [hnot]) (by simp [hnot_s])
    (by rintro h₀ rfl; simp [Hole.insideSharedValue, ValStep.isShared] at hnot_s)

theorem update_wfVals_of_not_insideSharedValue {Ω Ω' : State} (hΩ : Ω.wfVals) {h : Hole} {w : Val}
    (hupd : Ω.update h w = some Ω') (hw : w.wf = Bool.true) (hnb : w.noBot = Bool.true)
    (hnot : h.insideSharedValue = Bool.false) :
    Ω'.wfVals :=
  update_wfVals hΩ hupd hw (fun _ => hnb) (by simp [hnot])
    (by rintro h₀ rfl; simp [Hole.insideSharedValue, ValStep.isShared] at hnot)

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
  | var => cases hres; rfl
  | deref => cases hres <;> simp_all
  | proj p f ih =>
    cases hres <;> (cases ‹ResolvePlaceIn _ _ _ _ _›; simpa [Hole.insideBorrowedValue, ValStep.isBorrowed] using ih ‹_›)

/-- Resolving a place with `.mut` capability in LLBC never yields a hole inside a shared loan. -/
theorem resolvePlace_mut_not_insideSharedValue {Ω : State} {p : Place} {h : Hole}
    (hres : ResolvePlace .llbc Ω .mut p h) :
    h.insideSharedValue = Bool.false := by
  induction p generalizing h with
  | var => cases hres; rfl
  | deref p ih =>
    cases hres <;> simp_all
    cases ‹ResolvePlaceIn _ _ _ _ _›; simpa [Hole.insideSharedValue, ValStep.isShared] using ih ‹_›
  | proj p f ih =>
    cases hres <;> (cases ‹ResolvePlaceIn _ _ _ _ _›; simpa [Hole.insideSharedValue, ValStep.isShared] using ih ‹_›)

/-- If `ResolvePlace .llbc` returns a hole ending in `.loanShr`, that hole must itself hold a `loan^s`. -/
theorem resolvePlace_step_loanShr_imp {Ω : State} {k : Cap} {p : Place} {h : Hole}
    (hres : ResolvePlace .llbc Ω k p h) :
    ∀ h₀, h = .step h₀ .loanShr → ∃ ℓ v, Ω.lookup h = some (.loanShr ℓ v) := by
  rintro h₀ rfl
  cases hres <;> simp_all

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
  | lit _ | bot _ | borrowShr _ | borrowRes _ | ptr _ | loc _ _ =>
    simp [Val.countLoanMut, Val.isLLBC] at hpos hisLLBC
  | loanMut ℓ' τ =>
    by_cases heq : ℓ = ℓ' <;> simp_all [Val.countLoanMut]
    exact ⟨h, τ, hlook⟩
  | left v _ ih => exact ih (h := h.step .left) (by simp [lookup, hlook]) hpos hisLLBC
  | right v _ ih => exact ih (h := h.step .right) (by simp [lookup, hlook]) hpos hisLLBC
  | borrowMut ℓ' v ih => exact ih (h := h.step .borrowMut) (by simp [lookup, hlook]) hpos hisLLBC
  | loanShr ℓ' v ih => exact ih (h := h.step .loanShr) (by simp [lookup, hlook]) hpos hisLLBC
  | pair v₀ v₁ ih₀ ih₁ =>
    simp [Val.countLoanMut, Val.isLLBC] at hpos hisLLBC
    by_cases h₀ : v₀.countLoanMut ℓ > 0
    · exact ih₀ (h := h.step .fst) (by simp [lookup, hlook]) h₀ hisLLBC.1
    · exact ih₁ (h := h.step .snd) (by simp [lookup, hlook]) (by omega) hisLLBC.2

/-- If `v.countLoanShr ℓ > 0` for a pure LLBC value `v` at hole `h`, there is a sub-hole holding `loan^s ℓ w`. -/
theorem exists_hole_of_countLoanShr_pos {Ω : State} {h : Hole} {v : Val} {ℓ : Loan}
    (hlook : Ω.lookup h = some v) (hpos : v.countLoanShr ℓ > 0) (hisLLBC : v.isLLBC = Bool.true) :
    ∃ h' w, Ω.lookup h' = some (.loanShr ℓ w) := by
  induction v generalizing h with
  | lit _ | bot _ | loanMut _ _ | borrowShr _ | borrowRes _ | ptr _ | loc _ _ =>
    simp [Val.countLoanShr, Val.isLLBC] at hpos hisLLBC
  | left v _ ih => exact ih (h := h.step .left) (by simp [lookup, hlook]) hpos hisLLBC
  | right v _ ih => exact ih (h := h.step .right) (by simp [lookup, hlook]) hpos hisLLBC
  | borrowMut ℓ' v ih => exact ih (h := h.step .borrowMut) (by simp [lookup, hlook]) hpos hisLLBC
  | loanShr ℓ' v ih =>
    by_cases heq : ℓ = ℓ'
    · subst heq; exact ⟨h, v, hlook⟩
    · simp [Val.countLoanShr, heq] at hpos
      exact ih (h := h.step .loanShr) (by simp [lookup, hlook]) hpos hisLLBC
  | pair v₀ v₁ ih₀ ih₁ =>
    simp [Val.countLoanShr, Val.isLLBC] at hpos hisLLBC
    by_cases h₀ : v₀.countLoanShr ℓ > 0
    · exact ih₀ (h := h.step .fst) (by simp [lookup, hlook]) h₀ hisLLBC.1
    · exact ih₁ (h := h.step .snd) (by simp [lookup, hlook]) (by omega) hisLLBC.2

/-! ### 7.2 Empty State Validity and Sanity Properties of `State.WF` -/

/-- The empty state is well-formed. -/
theorem WF.empty : State.empty.WF :=
  ⟨wfVals_empty, fun _ h => (not_hasPos_empty _ h).elim,
   fun _ h => (not_hasPos_empty _ h).elim, fun _ h => not_hasPos_empty _ h.1,
   fun _ => atMostOne_empty _, fun _ => atMostOne_empty _, fun _ => atMostOne_empty _⟩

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
  obtain ⟨id, hid⟩ := hΩ.borrowMut_has_loanMut ℓ
    (lookup_pos_imp_hasPos (AdditiveMetric.countBorrowMut ℓ) hlook (by simp [Val.countBorrowMut]; omega))
  simp only [valAt] at hid; split at hid <;> try omega
  exact exists_hole_of_countLoanMut_pos (h := .id id) ‹_› hid (hΩ.isLLBC id _ ‹_›)

/-- Every hole holding `borrow^s ℓ` in a well-formed state has a corresponding hole holding `loan^s ℓ v`. -/
theorem WF.borrowShr_hole_has_loanShr_hole {Ω : State} (hΩ : Ω.WF) {h : Hole} {ℓ : Loan}
    (hlook : Ω.lookup h = some (.borrowShr ℓ)) :
    ∃ h_loan v, Ω.lookup h_loan = some (.loanShr ℓ v) := by
  obtain ⟨id, hid⟩ := hΩ.borrowShrRes_has_loanShr ℓ
    (lookup_pos_imp_hasPos (AdditiveMetric.countBorrowShrRes ℓ) hlook (by simp [Val.countBorrowShrRes]))
  simp only [valAt] at hid; split at hid <;> try omega
  exact exists_hole_of_countLoanShr_pos (h := .id id) ‹_› hid (hΩ.isLLBC id _ ‹_›)

/-- Every hole holding `borrow^r ℓ` in a well-formed state has a corresponding hole holding `loan^s ℓ v`. -/
theorem WF.borrowRes_hole_has_loanShr_hole {Ω : State} (hΩ : Ω.WF) {h : Hole} {ℓ : Loan}
    (hlook : Ω.lookup h = some (.borrowRes ℓ)) :
    ∃ h_loan v, Ω.lookup h_loan = some (.loanShr ℓ v) := by
  obtain ⟨id, hid⟩ := hΩ.borrowShrRes_has_loanShr ℓ
    (lookup_pos_imp_hasPos (AdditiveMetric.countBorrowShrRes ℓ) hlook (by simp [Val.countBorrowShrRes]))
  simp only [valAt] at hid; split at hid <;> try omega
  exact exists_hole_of_countLoanShr_pos (h := .id id) ‹_› hid (hΩ.isLLBC id _ ‹_›)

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
      simp [State.lookup, hlook₀] at hlook; subst hlook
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
theorem ValStateWF.of_lit {Ω : State} (hΩ : Ω.WF) (l : Lit) : ValStateWF (.lit l) Ω :=
  ⟨hΩ, rfl, rfl, fun _ => rfl, fun _ => rfl,
   fun _ h => by simp [Val.countBorrowMut] at h,
   fun _ h => by simp [Val.countBorrowShrRes] at h,
   fun _ => ⟨by simp [Val.countBorrowMut], fun h => by simp [Val.countBorrowMut] at h⟩⟩

/-- Binding a valid value `v` to a fresh identifier `id` in `Ω` yields a valid state `Ω.set id v`. -/
theorem ValStateWF.set_fresh_wf {v : Val} {Ω : State} (hv : ValStateWF v Ω)
    {id : Ident} (hfresh : Ω id = none) :
    (Ω.set id v).WF := by
  have hvalAt_eq (f : Val → Nat) : (Ω.set id v).valAt f id = f v := State.valAt_set_self Ω f id v
  have hvalAt_ne (f : Val → Nat) {id'} (hne : id' ≠ id) : (Ω.set id v).valAt f id' = Ω.valAt f id' :=
    State.valAt_set_ne Ω f v hne
  have hvalAt_zero (f : Val → Nat) : Ω.valAt f id = 0 := by simp [State.valAt, hfresh]
  have hhasPos_iff (f : Val → Nat) : (Ω.set id v).HasPos f ↔ Ω.HasPos f ∨ f v > 0 := by
    constructor
    · rintro ⟨id', hid'⟩
      by_cases heq : id' = id
      · exact Or.inr (by simpa [heq, hvalAt_eq] using hid')
      · exact Or.inl ⟨id', by simpa [hvalAt_ne f heq] using hid'⟩
    · rintro (⟨id', hid'⟩ | hpos)
      · by_cases heq : id' = id
        · simp [heq, hvalAt_zero] at hid'
        · exact ⟨id', by simpa [hvalAt_ne f heq] using hid'⟩
      · exact ⟨id, by simpa [hvalAt_eq] using hpos⟩
  have hamo_of_zero (f : Val → Nat) (hfv : f v = 0) (hamo : Ω.AtMostOne f) :
      (Ω.set id v).AtMostOne f :=
    State.atMostOne_mono hamo (fun id' => by
      by_cases heq : id' = id
      · simp [heq, hvalAt_eq, hfv]
      · simp [hvalAt_ne f heq])
  refine {
    wfVals := State.wfVals_set hv.state_wf.wfVals id hv.val_wf
    borrowMut_has_loanMut := fun ℓ hpos => by
      rw [hhasPos_iff, hv.val_no_loanMut ℓ]
      rcases (hhasPos_iff _).mp hpos with h | h
      · exact Or.inl (hv.state_wf.borrowMut_has_loanMut ℓ h)
      · exact Or.inl (hv.val_borrowMut_has_loanMut ℓ h)
    borrowShrRes_has_loanShr := fun ℓ hpos => by
      rw [hhasPos_iff, hv.val_no_loanShr ℓ]
      rcases (hhasPos_iff _).mp hpos with h | h
      · exact Or.inl (hv.state_wf.borrowShrRes_has_loanShr ℓ h)
      · exact Or.inl (hv.val_borrowShrRes_has_loanShr ℓ h)
    loanMut_disjoint_loanShr := fun ℓ ⟨h₁, h₂⟩ => by
      rw [hhasPos_iff, hv.val_no_loanMut ℓ] at h₁
      rw [hhasPos_iff, hv.val_no_loanShr ℓ] at h₂
      exact hv.state_wf.loanMut_disjoint_loanShr ℓ ⟨by grind, by grind⟩
    unique_loanMut := fun ℓ =>
      hamo_of_zero _ (hv.val_no_loanMut ℓ) (hv.state_wf.unique_loanMut ℓ)
    unique_borrowMut := fun ℓ => by
      obtain ⟨hv_le1, hv_disj⟩ := hv.val_unique_borrowMut ℓ
      have hamo := hv.state_wf.unique_borrowMut ℓ
      refine ⟨fun id' => ?_, fun id₁ id₂ h₁ h₂ => ?_⟩
      · by_cases heq : id' = id
        · simpa [heq, hvalAt_eq] using hv_le1
        · simpa [hvalAt_ne _ heq] using hamo.1 id'
      · by_cases h₁_eq : id₁ = id <;> by_cases h₂_eq : id₂ = id
        · exact h₁_eq.trans h₂_eq.symm
        · exact False.elim (hv_disj (by simpa [h₁_eq, hvalAt_eq] using h₁)
            ⟨id₂, by simpa [hvalAt_ne _ h₂_eq] using h₂⟩)
        · exact False.elim (hv_disj (by simpa [h₂_eq, hvalAt_eq] using h₂)
            ⟨id₁, by simpa [hvalAt_ne _ h₁_eq] using h₁⟩)
        · exact hamo.2 id₁ id₂ (by simpa [hvalAt_ne _ h₁_eq] using h₁)
            (by simpa [hvalAt_ne _ h₂_eq] using h₂)
    unique_loanShr := fun ℓ =>
      hamo_of_zero _ (hv.val_no_loanShr ℓ) (hv.state_wf.unique_loanShr ℓ)
  }

private theorem State.WF.of_update_le {Ω Ω' : State} {h : Hole} {v w : Val}
    (hΩ : Ω.WF) (hwfVals' : Ω'.wfVals)
    (hlook : Ω.lookup h = some v) (hupd : Ω.update h w = some Ω')
    (hlm : ∀ ℓ, w.countLoanMut ℓ = v.countLoanMut ℓ)
    (hbm : ∀ ℓ, w.countBorrowMut ℓ ≤ v.countBorrowMut ℓ)
    (hls : ∀ ℓ, w.countLoanShr ℓ = v.countLoanShr ℓ)
    (hbs : ∀ ℓ, w.countBorrowShrRes ℓ ≤ v.countBorrowShrRes ℓ) :
    Ω'.WF ∧
    (∀ ℓ, Ω'.HasPos (Val.countLoanMut ℓ) ↔ Ω.HasPos (Val.countLoanMut ℓ)) ∧
    (∀ ℓ, Ω'.HasPos (Val.countLoanShr ℓ) ↔ Ω.HasPos (Val.countLoanShr ℓ)) := by
  have hlm_eq (ℓ : Loan) : Ω'.HasPos (Val.countLoanMut ℓ) ↔ Ω.HasPos (Val.countLoanMut ℓ) :=
    ⟨State.update_hasPos_inv_of_le (AdditiveMetric.countLoanMut ℓ) hlook hupd (by have := hlm ℓ; omega),
     State.update_hasPos_of_le (AdditiveMetric.countLoanMut ℓ) hlook hupd (by have := hlm ℓ; omega)⟩
  have hls_eq (ℓ : Loan) : Ω'.HasPos (Val.countLoanShr ℓ) ↔ Ω.HasPos (Val.countLoanShr ℓ) :=
    ⟨State.update_hasPos_inv_of_le (AdditiveMetric.countLoanShr ℓ) hlook hupd (by have := hls ℓ; omega),
     State.update_hasPos_of_le (AdditiveMetric.countLoanShr ℓ) hlook hupd (by have := hls ℓ; omega)⟩
  refine ⟨{
    wfVals := hwfVals'
    borrowMut_has_loanMut := fun ℓ hpos' =>
      (hlm_eq ℓ).mpr (hΩ.borrowMut_has_loanMut ℓ
        (State.update_hasPos_inv_of_le (AdditiveMetric.countBorrowMut ℓ) hlook hupd (hbm ℓ) hpos'))
    borrowShrRes_has_loanShr := fun ℓ hpos' =>
      (hls_eq ℓ).mpr (hΩ.borrowShrRes_has_loanShr ℓ
        (State.update_hasPos_inv_of_le (AdditiveMetric.countBorrowShrRes ℓ) hlook hupd (hbs ℓ) hpos'))
    loanMut_disjoint_loanShr := fun ℓ ⟨h₁, h₂⟩ =>
      hΩ.loanMut_disjoint_loanShr ℓ ⟨(hlm_eq ℓ).mp h₁, (hls_eq ℓ).mp h₂⟩
    unique_loanMut := fun ℓ =>
      State.update_atMostOne_of_le (AdditiveMetric.countLoanMut ℓ) hlook hupd
        (by have := hlm ℓ; omega) (hΩ.unique_loanMut ℓ)
    unique_borrowMut := fun ℓ =>
      State.update_atMostOne_of_le (AdditiveMetric.countBorrowMut ℓ) hlook hupd
        (hbm ℓ) (hΩ.unique_borrowMut ℓ)
    unique_loanShr := fun ℓ =>
      State.update_atMostOne_of_le (AdditiveMetric.countLoanShr ℓ) hlook hupd
        (by have := hls ℓ; omega) (hΩ.unique_loanShr ℓ)
  }, hlm_eq, hls_eq⟩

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
    have hwfVals' := State.update_wfVals_of_not_insideBorrowedValue hΩ.wfVals hupd rfl
      (resolvePlace_mov_not_insideBorrowedValue hres)
    obtain ⟨hΩ', hlm_eq, hls_eq⟩ := hΩ.of_update_le hwfVals' hlook hupd
      (fun ℓ => (Val.countLoanMut_eq_zero_of_canTakeMutBor hvalid ℓ).symm)
      (fun _ => Nat.zero_le _)
      (fun ℓ => (Val.countLoanShr_eq_zero_of_canTakeMutBor hvalid ℓ).symm)
      (fun _ => Nat.zero_le _)
    have hv_wf : ValStateWF v Ω' := {
      state_wf := hΩ'
      val_wf := hΩ.lookup_wf hlook
      val_noBot := Val.canTakeMutBor_imp_noBot hvalid
      val_no_loanMut := Val.countLoanMut_eq_zero_of_canTakeMutBor hvalid
      val_no_loanShr := Val.countLoanShr_eq_zero_of_canTakeMutBor hvalid
      val_borrowMut_has_loanMut := fun ℓ hpos_v =>
        (hlm_eq ℓ).mpr (hΩ.borrowMut_has_loanMut ℓ
          (State.lookup_pos_imp_hasPos (AdditiveMetric.countBorrowMut ℓ) hlook hpos_v))
      val_borrowShrRes_has_loanShr := fun ℓ hpos_v =>
        (hls_eq ℓ).mpr (hΩ.borrowShrRes_has_loanShr ℓ
          (State.lookup_pos_imp_hasPos (AdditiveMetric.countBorrowShrRes ℓ) hlook hpos_v))
      val_unique_borrowMut := fun ℓ =>
        (State.update_move_split (AdditiveMetric.countBorrowMut ℓ) hlook hupd
          (hΩ.unique_borrowMut ℓ) rfl).2
    }
    refine ⟨hv_wf, hvalid, fun ℓ => (hlm_eq ℓ).mpr, fun ℓ => (hls_eq ℓ).mpr, fun ℓ hno => ?_⟩
    have hv_zero : v.countBorrowMut ℓ = 0 := by
      by_cases hpos : v.countBorrowMut ℓ = 0
      · exact hpos
      · exact False.elim (hno (State.lookup_pos_imp_hasPos (AdditiveMetric.countBorrowMut ℓ) hlook (Nat.pos_of_ne_zero hpos)))
    exact ⟨hv_zero, fun hpos' => hno
      (State.update_hasPos_inv_of_le (AdditiveMetric.countBorrowMut ℓ) hlook hupd (Nat.zero_le _) hpos')⟩
  | @copy Ω p v v' hread hcopy =>
    rcases hread with ⟨_, hlook⟩
    obtain ⟨hwf_v', hmut_v', hcnt⟩ := hcopy.wf_and_counts (hΩ.lookup_wf hlook)
    refine ⟨{
      state_wf := hΩ
      val_wf := hwf_v'
      val_noBot := Val.canTakeMutBor_imp_noBot hmut_v'
      val_no_loanMut := fun ℓ => (hcnt ℓ).1
      val_no_loanShr := fun ℓ => (hcnt ℓ).2.2.1
      val_borrowMut_has_loanMut := fun ℓ hpos => by rw [(hcnt ℓ).2.1] at hpos; omega
      val_borrowShrRes_has_loanShr := fun ℓ hpos' => by
        have := (hcnt ℓ).2.2.2
        exact hΩ.borrowShrRes_has_loanShr ℓ
          (State.lookup_pos_imp_hasPos (AdditiveMetric.countBorrowShrRes ℓ) hlook (by omega))
      val_unique_borrowMut := fun ℓ => by rw [(hcnt ℓ).2.1]; exact ⟨by omega, fun h => by omega⟩
    }, hmut_v', fun _ h => h, fun _ h => h, fun ℓ hno => ⟨(hcnt ℓ).2.1, hno⟩⟩
  | const l =>
    exact ⟨ValStateWF.of_lit hΩ l, rfl, fun _ h => h, fun _ h => h, fun _ hno => ⟨rfl, hno⟩⟩
  | sumLeft _ ih | sumRight _ ih =>
    obtain ⟨⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈⟩, hmut, hlm, hls, hbm⟩ := ih hΩ
    exact ⟨⟨h₁, by simpa [Val.wf] using h₂, by simpa [Val.noBot] using h₃,
      fun ℓ => by simpa [Val.countLoanMut] using h₄ ℓ,
      fun ℓ => by simpa [Val.countLoanShr] using h₅ ℓ,
      fun ℓ hpos => h₆ ℓ (by simpa [Val.countBorrowMut] using hpos),
      fun ℓ hpos => h₇ ℓ (by simpa [Val.countBorrowShrRes] using hpos),
      fun ℓ => by simpa [Val.countBorrowMut] using h₈ ℓ⟩,
      by simpa [Val.canTakeMutBor] using hmut, hlm, hls,
      fun ℓ hno => by simpa [Val.countBorrowMut] using hbm ℓ hno⟩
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
        · exact ⟨by omega, fun hpos => hno₂ (by omega)⟩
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
  · have hwfVals' := State.update_wfVals_of_canTakeImmBor hΩ.wfVals hupd hwf_v₀ hvalid
      (fun h₀ heq => False.elim (hnot_step_ls h₀ heq))
    exact ⟨(hΩ.of_update_le hwfVals' hlook hupd (fun _ => rfl) (fun _ => Nat.le_refl _)
      (fun _ => rfl) (fun _ => Nat.le_refl _)).1,
      State.update_hasPos_of_pos (AdditiveMetric.countLoanShr ℓ) hlook hupd (by simp [Val.countLoanShr]; omega)⟩
  · have hnot_isLoanShr : v₀.isLoanShr = Bool.false := by
      cases hv₀ : v₀ <;> simp [Val.isLoanShr]
      exact False.elim (hnot_ls _ _ hv₀)
    have hwf_v' : (Val.loanShr ℓ v₀).wf = Bool.true := by simp [Val.wf, hnot_isLoanShr, hvalid, hwf_v₀]
    have himm_v' : (Val.loanShr ℓ v₀).canTakeImmBor = Bool.true := by simpa [Val.canTakeImmBor] using hvalid
    obtain ⟨hfr_lm, _, hfr_ls, _⟩ := State.freshLoan_not_hasPos hfresh
    obtain ⟨_, _, hv₀_ls, _⟩ := State.freshLoan_lookup_counts_zero hfresh hlook
    have hls_self : Ω'.HasPos (Val.countLoanShr ℓ) :=
      State.update_hasPos_of_pos (AdditiveMetric.countLoanShr ℓ) hlook hupd (by simp [Val.countLoanShr]; omega)
    have hls_other (ℓ' : Loan) (hne : ℓ' ≠ ℓ) : Ω'.HasPos (Val.countLoanShr ℓ') ↔ Ω.HasPos (Val.countLoanShr ℓ') :=
      ⟨State.update_hasPos_inv_of_le (AdditiveMetric.countLoanShr ℓ') hlook hupd (by simp [Val.countLoanShr, hne]),
       State.update_hasPos_of_le (AdditiveMetric.countLoanShr ℓ') hlook hupd (by simp [Val.countLoanShr, hne])⟩
    have hlm_eq (ℓ' : Loan) : Ω'.HasPos (Val.countLoanMut ℓ') ↔ Ω.HasPos (Val.countLoanMut ℓ') :=
      ⟨State.update_hasPos_inv_of_le (AdditiveMetric.countLoanMut ℓ') hlook hupd (by simp [Val.countLoanMut]),
       State.update_hasPos_of_le (AdditiveMetric.countLoanMut ℓ') hlook hupd (by simp [Val.countLoanMut])⟩
    refine ⟨{
      wfVals := State.update_wfVals_of_canTakeImmBor hΩ.wfVals hupd hwf_v' himm_v'
        (fun h₀ heq => False.elim (hnot_step_ls h₀ heq))
      borrowMut_has_loanMut := fun ℓ' hpos' =>
        (hlm_eq ℓ').mpr (hΩ.borrowMut_has_loanMut ℓ'
          (State.update_hasPos_inv_of_le (AdditiveMetric.countBorrowMut ℓ') hlook hupd (by simp [Val.countBorrowMut]) hpos'))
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
    have hwf_v₀ := hΩ.lookup_wf hlook
    have hnb_v₀ := Val.canTakeMutBor_imp_noBot hvalid
    have hwfVals' := State.update_wfVals_of_not_insideSharedValue hΩ.wfVals hupd rfl rfl
      (resolvePlace_mut_not_insideSharedValue hres)
    obtain ⟨hfr_lm, hfr_bm, hfr_ls, _⟩ := State.freshLoan_not_hasPos hfresh
    obtain ⟨_, hv₀_bm, _, _⟩ := State.freshLoan_lookup_counts_zero hfresh hlook
    have hlm_self : Ω'.HasPos (Val.countLoanMut ℓ) :=
      State.update_hasPos_of_pos (AdditiveMetric.countLoanMut ℓ) hlook hupd (by simp [Val.countLoanMut])
    have hlm_other (ℓ' : Loan) (hne : ℓ' ≠ ℓ) : Ω'.HasPos (Val.countLoanMut ℓ') ↔ Ω.HasPos (Val.countLoanMut ℓ') := by
      have hz := Val.countLoanMut_eq_zero_of_canTakeMutBor hvalid ℓ'
      exact ⟨State.update_hasPos_inv_of_le (AdditiveMetric.countLoanMut ℓ') hlook hupd (by simp [Val.countLoanMut, hne, hz]),
             State.update_hasPos_of_le (AdditiveMetric.countLoanMut ℓ') hlook hupd (by simp [Val.countLoanMut, hne, hz])⟩
    have hls_eq (ℓ' : Loan) : Ω'.HasPos (Val.countLoanShr ℓ') ↔ Ω.HasPos (Val.countLoanShr ℓ') := by
      have hz := Val.countLoanShr_eq_zero_of_canTakeMutBor hvalid ℓ'
      exact ⟨State.update_hasPos_inv_of_le (AdditiveMetric.countLoanShr ℓ') hlook hupd (by simp [Val.countLoanShr, hz]),
             State.update_hasPos_of_le (AdditiveMetric.countLoanShr ℓ') hlook hupd (by simp [Val.countLoanShr, hz])⟩
    have hΩ' : Ω'.WF := {
      wfVals := hwfVals'
      borrowMut_has_loanMut := fun ℓ' hpos' => by
        by_cases heq : ℓ' = ℓ
        · subst heq; exact hlm_self
        · exact (hlm_other ℓ' heq).mpr (hΩ.borrowMut_has_loanMut ℓ'
            (State.update_hasPos_inv_of_le (AdditiveMetric.countBorrowMut ℓ') hlook hupd (by simp [Val.countBorrowMut]) hpos'))
      borrowShrRes_has_loanShr := fun ℓ' hpos' =>
        (hls_eq ℓ').mpr (hΩ.borrowShrRes_has_loanShr ℓ'
          (State.update_hasPos_inv_of_le (AdditiveMetric.countBorrowShrRes ℓ') hlook hupd (by simp [Val.countBorrowShrRes]) hpos'))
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
          exact (hlm_other ℓ' heq).mpr (hΩ.borrowMut_has_loanMut ℓ'
            (State.lookup_pos_imp_hasPos (AdditiveMetric.countBorrowMut ℓ') hlook hpos))
      val_borrowShrRes_has_loanShr := fun ℓ' hpos => by
        simp [Val.countBorrowShrRes] at hpos
        exact (hls_eq ℓ').mpr (hΩ.borrowShrRes_has_loanShr ℓ'
          (State.lookup_pos_imp_hasPos (AdditiveMetric.countBorrowShrRes ℓ') hlook hpos))
      val_unique_borrowMut := fun ℓ' => by
        by_cases heq : ℓ' = ℓ
        · subst heq
          refine ⟨by simp [Val.countBorrowMut, hv₀_bm], fun _ hpos' => hfr_bm ?_⟩
          exact State.update_hasPos_inv_of_le (AdditiveMetric.countBorrowMut ℓ') hlook hupd
            (by simp [Val.countBorrowMut]) hpos'
        · simp [Val.countBorrowMut, heq]
          exact (State.update_move_split (AdditiveMetric.countBorrowMut ℓ') hlook hupd
            (hΩ.unique_borrowMut ℓ') rfl).2
    }
  | @sharedBorrow _ _ h v₀ v' ℓ _ hres hlook hvalid hloan hupd
  | @reservedBorrow _ _ h v₀ v' ℓ _ hres hlook hvalid hloan hupd =>
    obtain ⟨hΩ', hls_self⟩ := hloan.preserves_wf hΩ hres hlook hvalid hupd
    refine ⟨hΩ', rfl, rfl, fun _ => rfl, fun _ => rfl,
      fun _ h => by simp [Val.countBorrowMut] at h,
      fun ℓ' hpos => by
        by_cases heq : ℓ' = ℓ
        · exact heq ▸ hls_self
        · simp [Val.countBorrowShrRes, heq] at hpos,
      fun _ => ⟨by simp [Val.countBorrowMut], fun h => by simp [Val.countBorrowMut] at h⟩⟩
  | pointer hm => rcases hm with hm | hm <;> cases hm
  | unOpNeg heval | unOpNot heval =>
    exact ValStateWF.of_lit (heval.preserves_wf hΩ).1.state_wf _
  | binOpAdd h₀ h₁ | binOpSub h₀ h₁ | binOpMul h₀ h₁ | binOpLe h₀ h₁ | binOpEq h₀ h₁ =>
    exact ValStateWF.of_lit (h₁.preserves_wf (h₀.preserves_wf hΩ).1.state_wf).1.state_wf _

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
    have hv_bm_self : v.countBorrowMut ℓ = 0 := by simp [Val.countBorrowMut] at hbm_eq1; omega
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
    have hbm_other (ℓ' : Loan) (hne : ℓ' ≠ ℓ) :=
      State.two_update_transfer (AdditiveMetric.countBorrowMut ℓ') hbor hupd₁ hloan₁ hupd₂
        (by simp [Val.countBorrowMut, hne])
    have hlm_other (ℓ' : Loan) (hne : ℓ' ≠ ℓ) :=
      State.two_update_transfer (AdditiveMetric.countLoanMut ℓ') hbor hupd₁ hloan₁ hupd₂
        (by simp [Val.countLoanMut, hne, Val.countLoanMut_eq_zero_of_canEndMutBor hvalid ℓ'])
    have hls_all (ℓ' : Loan) :=
      State.two_update_transfer (AdditiveMetric.countLoanShr ℓ') hbor hupd₁ hloan₁ hupd₂
        (by simp [Val.countLoanShr, Val.countLoanShr_eq_zero_of_canEndMutBor hvalid ℓ'])
    have hbs_all (ℓ' : Loan) :=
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
        · exact heq ▸ hamo_lm_self
        · exact (hlm_other ℓ' heq).2 (hΩ.unique_loanMut ℓ')
      unique_borrowMut := fun ℓ' => by
        by_cases heq : ℓ' = ℓ
        · exact heq ▸ hamo_bm_self
        · exact (hbm_other ℓ' heq).2 (hΩ.unique_borrowMut ℓ')
      unique_loanShr := fun ℓ' => (hls_all ℓ').2 (hΩ.unique_loanShr ℓ')
    }
  | endSharedReservedBorrow hm hlook hv hnotInBor hloan hupd =>
    have hwfVals' := State.update_wfVals_of_not_insideBorrowedValue hΩ.wfVals hupd rfl hnotInBor
    exact (hΩ.of_update_le hwfVals' hlook hupd
      (fun _ => by rcases hv with rfl | rfl <;> rfl)
      (fun _ => Nat.zero_le _)
      (fun _ => by rcases hv with rfl | rfl <;> rfl)
      (fun _ => Nat.zero_le _)).1
  | endSharedLoan hm hlook hnoBor hnoPtr hupd =>
    rename_i Ω Ω' h ℓ v
    have hls_wf := hΩ.lookup_wf hlook
    simp [Val.wf] at hls_wf
    have hwfVals' := State.update_wfVals_of_canTakeImmBor hΩ.wfVals hupd hls_wf.2 hls_wf.1.2
      (fun _ _ => hls_wf.1.1)
    have hno_bs : ¬ Ω.HasPos (Val.countBorrowShrRes ℓ) :=
      fun hpos => hnoBor ((State.containsBorrowShrRes_iff_hasPos Ω ℓ).mpr hpos)
    have hlm_eq (ℓ' : Loan) : Ω'.HasPos (Val.countLoanMut ℓ') ↔ Ω.HasPos (Val.countLoanMut ℓ') :=
      ⟨State.update_hasPos_inv_of_le (AdditiveMetric.countLoanMut ℓ') hlook hupd (by simp [Val.countLoanMut]),
       State.update_hasPos_of_le (AdditiveMetric.countLoanMut ℓ') hlook hupd (by simp [Val.countLoanMut])⟩
    have hls_other (ℓ' : Loan) (hne : ℓ' ≠ ℓ) : Ω'.HasPos (Val.countLoanShr ℓ') ↔ Ω.HasPos (Val.countLoanShr ℓ') :=
      ⟨State.update_hasPos_inv_of_le (AdditiveMetric.countLoanShr ℓ') hlook hupd (by simp [Val.countLoanShr, hne]),
       State.update_hasPos_of_le (AdditiveMetric.countLoanShr ℓ') hlook hupd (by simp [Val.countLoanShr, hne])⟩
    refine {
      wfVals := hwfVals'
      borrowMut_has_loanMut := fun ℓ' hpos' =>
        (hlm_eq ℓ').mpr (hΩ.borrowMut_has_loanMut ℓ'
          (State.update_hasPos_inv_of_le (AdditiveMetric.countBorrowMut ℓ') hlook hupd (by simp [Val.countBorrowMut]) hpos'))
      borrowShrRes_has_loanShr := fun ℓ' hpos' => by
        have hpos := State.update_hasPos_inv_of_le (AdditiveMetric.countBorrowShrRes ℓ') hlook hupd
          (by simp [Val.countBorrowShrRes]) hpos'
        by_cases heq : ℓ' = ℓ
        · subst heq; exact False.elim (hno_bs hpos)
        · exact (hls_other ℓ' heq).mpr (hΩ.borrowShrRes_has_loanShr ℓ' hpos)
      loanMut_disjoint_loanShr := fun ℓ' ⟨h₁, h₂⟩ =>
        hΩ.loanMut_disjoint_loanShr ℓ' ⟨(hlm_eq ℓ').mp h₁,
          State.update_hasPos_inv_of_le (AdditiveMetric.countLoanShr ℓ') hlook hupd (by simp [Val.countLoanShr]) h₂⟩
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
    have hwf₃ := State.update_wfVals_of_not_insideSharedValue hΩ.wfVals hupd₁
      (by simp [Val.wf, hv_nb, hls_wf.2]) (by simpa [Val.noBot] using hv_nb)
      (State.not_insideSharedValue_of_lookup_borrowRes hΩ.wfVals hbor)
    have hwfVals' := State.update_wfVals_of_not_insideSharedValue hwf₃ hupd₂ rfl rfl hnotInShr
    obtain ⟨hfr_lm, hfr_bm, hfr_ls, hfr_bs⟩ := State.freshLoan_not_hasPos hnoLoan
    obtain ⟨hv_lm, hv_bm, _, _⟩ := State.freshLoan_lookup_counts_zero hnoLoan (State.lookup_of_update hclear₂)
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
    have hamo_bm_self : Ω'.AtMostOne (Val.countBorrowMut ℓ) :=
      State.update_atMostOne_of_le (AdditiveMetric.countBorrowMut ℓ) hloan₃ hupd₂
        (by simp [Val.countBorrowMut])
        (State.update_atMostOne_of_not_hasPos (AdditiveMetric.countBorrowMut ℓ) hbor hupd₁
          hno_bm_Ω (by simp [Val.countBorrowMut, hv_bm]))
    have hno_ls_self : ¬ Ω'.HasPos (Val.countLoanShr ℓ) := fun hpos =>
      hfr_ls ((State.two_update_parallel_transfer (AdditiveMetric.countLoanShr ℓ)
        hbor hclear₁ hloan₁ hclear₂ hupd₁ hloan₃ hupd₂ (by simp [Val.countLoanShr])).1.mp hpos)
    have hamo_ls_self : Ω'.AtMostOne (Val.countLoanShr ℓ) :=
      (State.two_update_parallel_transfer (AdditiveMetric.countLoanShr ℓ)
        hbor hclear₁ hloan₁ hclear₂ hupd₁ hloan₃ hupd₂ (by simp [Val.countLoanShr])).2
        (State.update_atMostOne_of_le (AdditiveMetric.countLoanShr ℓ) hloan₁ hclear₂ (by simp [Val.countLoanShr])
          (State.update_atMostOne_of_le (AdditiveMetric.countLoanShr ℓ) hbor hclear₁ (by simp [Val.countLoanShr])
            (hΩ.unique_loanShr ℓ)))
    have hno_bs_self : ¬ Ω'.HasPos (Val.countBorrowShrRes ℓ) := fun hpos =>
      hfr_bs ((State.two_update_parallel_transfer (AdditiveMetric.countBorrowShrRes ℓ)
        hbor hclear₁ hloan₁ hclear₂ hupd₁ hloan₃ hupd₂ (by simp [Val.countBorrowShrRes])).1.mp hpos)
    have hbm_other (ℓ' : Loan) (hne : ℓ' ≠ ℓ) :=
      State.two_update_transfer (AdditiveMetric.countBorrowMut ℓ') hbor hupd₁ hloan₃ hupd₂
        (by simp [Val.countBorrowMut, hne])
    have hlm_other (ℓ' : Loan) (hne : ℓ' ≠ ℓ) :=
      State.two_update_transfer (AdditiveMetric.countLoanMut ℓ') hbor hupd₁ hloan₃ hupd₂
        (by simp [Val.countLoanMut, hne])
    have hls_other (ℓ' : Loan) (hne : ℓ' ≠ ℓ) :=
      State.two_update_transfer (AdditiveMetric.countLoanShr ℓ') hbor hupd₁ hloan₃ hupd₂
        (by simp [Val.countLoanShr, hne])
    have hbs_other (ℓ' : Loan) (hne : ℓ' ≠ ℓ) :=
      (State.two_update_transfer (AdditiveMetric.countBorrowShrRes ℓ') hbor hupd₁ hloan₃ hupd₂
        (by simp [Val.countBorrowShrRes, hne])).1
    refine {
      wfVals := hwfVals'
      borrowMut_has_loanMut := fun ℓ' hpos' => by
        by_cases heq : ℓ' = ℓ
        · exact heq ▸ hlm_self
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
        · exact heq ▸ hamo_lm_self
        · exact (hlm_other ℓ' heq).2 (hΩ.unique_loanMut ℓ')
      unique_borrowMut := fun ℓ' => by
        by_cases heq : ℓ' = ℓ
        · exact heq ▸ hamo_bm_self
        · exact (hbm_other ℓ' heq).2 (hΩ.unique_borrowMut ℓ')
      unique_loanShr := fun ℓ' => by
        by_cases heq : ℓ' = ℓ
        · exact heq ▸ hamo_ls_self
        · exact (hls_other ℓ' heq).2 (hΩ.unique_loanShr ℓ')
    }
  | endPointer hm | endLoc hm => rcases hm with hm | hm <;> cases hm
  | sharedLoanToLoc hm => cases hm
  | seq _ _ ih₁ ih₂ => exact ih₂ (ih₁ hΩ)
  | none _ => exact hΩ

/-! ### 8.5 Statement Evaluation (`StepEvalStmt.preserves_wf`, `StepEvalStmt.wf_of_empty`) -/

private theorem State.WF.of_valAt_eq_of_bot {Ω Ω' : State} (hΩ : Ω.WF) (hwf : Ω'.wfVals) (τ : Ty)
    (heq : ∀ (f : Val → Nat), f (.bot τ) = 0 → Ω'.valAt f = Ω.valAt f) : Ω'.WF := by
  have hlm (ℓ : Loan) := heq (Val.countLoanMut ℓ) rfl
  have hbm (ℓ : Loan) := heq (Val.countBorrowMut ℓ) rfl
  have hls (ℓ : Loan) := heq (Val.countLoanShr ℓ) rfl
  have hbs (ℓ : Loan) := heq (Val.countBorrowShrRes ℓ) rfl
  exact {
    wfVals := hwf
    borrowMut_has_loanMut := fun ℓ => by simp only [State.HasPos, hbm, hlm]; exact hΩ.borrowMut_has_loanMut ℓ
    borrowShrRes_has_loanShr := fun ℓ => by simp only [State.HasPos, hbs, hls]; exact hΩ.borrowShrRes_has_loanShr ℓ
    loanMut_disjoint_loanShr := fun ℓ => by simp only [State.HasPos, hlm, hls]; exact hΩ.loanMut_disjoint_loanShr ℓ
    unique_loanMut := fun ℓ => by simp only [State.AtMostOne, hlm]; exact hΩ.unique_loanMut ℓ
    unique_borrowMut := fun ℓ => by simp only [State.AtMostOne, hbm]; exact hΩ.unique_borrowMut ℓ
    unique_loanShr := fun ℓ => by simp only [State.AtMostOne, hls]; exact hΩ.unique_loanShr ℓ
  }

/-- Setting a fresh identifier `id` to `.bot τ` in a valid state `Ω` preserves `State.WF`. -/
theorem State.WF.set_fresh_bot {Ω : State} (hΩ : Ω.WF) {id : Ident} {τ : Ty} (hfresh : Ω id = none) :
    (Ω.set id (.bot τ)).WF :=
  hΩ.of_valAt_eq_of_bot (State.wfVals_set hΩ.wfVals id rfl) τ fun f hbot => by
    funext id'; by_cases heq : id' = id
    · subst heq; simp [State.valAt, State.set, hfresh, hbot]
    · simp [State.valAt, State.set_ne _ _ heq]

/-- Erasing an identifier `id` bound to `.bot τ` preserves `valAt f` for any counter `f` with `f (.bot τ) = 0`. -/
theorem State.valAt_erase_of_bot {Ω : State} {id : Ident} {τ : Ty} (hbot : Ω id = some (.bot τ))
    {f : Val → Nat} (hf : f (.bot τ) = 0) :
    (Ω.erase id).valAt f = Ω.valAt f := by
  funext id'; by_cases heq : id' = id
  · subst heq; simp [State.valAt, State.erase, hbot, hf]
  · simp [State.valAt, State.erase, heq]

/-- Erasing an identifier `id` bound to `.bot τ` in a valid state `Ω` preserves `State.WF`. -/
theorem State.WF.erase_of_bot {Ω : State} (hΩ : Ω.WF) {id : Ident} {τ : Ty} (hbot : Ω id = some (.bot τ)) :
    (Ω.erase id).WF :=
  hΩ.of_valAt_eq_of_bot (State.wfVals_erase hΩ.wfVals id) τ fun _ => State.valAt_erase_of_bot hbot

/-- Erasing an identifier `id` bound to `.bot τ` in `Ω` preserves `ValStateWF v Ω`. -/
theorem ValStateWF.erase_of_bot {v : Val} {Ω : State} (hv : ValStateWF v Ω)
    {id : Ident} {τ : Ty} (hbot : Ω id = some (.bot τ)) :
    ValStateWF v (Ω.erase id) := {
  state_wf := hv.state_wf.erase_of_bot hbot
  val_wf := hv.val_wf
  val_noBot := hv.val_noBot
  val_no_loanMut := hv.val_no_loanMut
  val_no_loanShr := hv.val_no_loanShr
  val_borrowMut_has_loanMut := fun ℓ => by
    simp only [State.HasPos, State.valAt_erase_of_bot hbot (f := Val.countLoanMut ℓ) rfl]
    exact hv.val_borrowMut_has_loanMut ℓ
  val_borrowShrRes_has_loanShr := fun ℓ => by
    simp only [State.HasPos, State.valAt_erase_of_bot hbot (f := Val.countLoanShr ℓ) rfl]
    exact hv.val_borrowShrRes_has_loanShr ℓ
  val_unique_borrowMut := fun ℓ => by
    simp only [State.HasPos, State.valAt_erase_of_bot hbot (f := Val.countBorrowMut ℓ) rfl]
    exact hv.val_unique_borrowMut ℓ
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
  have hu_ne_base : Ident.unnamed u ≠ h.base := by
    intro heq
    have hbad := State.lookup_none_of_isPrefixOf (Hole.id_base_isPrefixOf h)
      (by simpa [State.lookup, ← heq] using hfresh)
    rw [State.lookup_of_update hupd] at hbad; cases hbad
  have hfresh₁ : Ω₁ (.unnamed u) = none := by
    rwa [← State.apply_of_update_ne_base hupd hu_ne_base]
  have hΩ₁_ext := hset_wf hfresh₁
  have htransfer {f : Val → Nat} (hf : AdditiveMetric f) :
      ((Ω₂.set (.unnamed u) v_p).HasPos f ↔ (Ω₁.set (.unnamed u) v).HasPos f) ∧
      ((Ω₁.set (.unnamed u) v).AtMostOne f → (Ω₂.set (.unnamed u) v_p).AtMostOne f) := by
    obtain ⟨heq_base, hne_base⟩ := State.update_valAt hf hlook hupd
    apply State.transfer_hasPos_and_atMostOne h.base (.unnamed u)
    · intro id hid₁ hid₂
      rw [State.valAt_set_ne _ _ _ hid₂, State.valAt_set_ne _ _ _ hid₂, hne_base id hid₁]
    · simp only [Ne.symm hu_ne_base, ↓reduceIte,
        State.valAt_set_ne _ _ _ (Ne.symm hu_ne_base), State.valAt_set_self]
      omega
  exact {
    wfVals := State.wfVals_set hwf₂ (.unnamed u) (hΩ₁.lookup_wf hlook)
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
  | cons hop hfresh _ _ ih => exact ih ((hop.preserves_wf hΩ).1.set_fresh_wf hfresh)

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
      cases hres; simp [State.update] at hupd; subst hupd; simp [State.set]
    exact ih (hwf_set.erase_of_bot hbot)

theorem PopReturn.preserves_wf {Ω Ω' : State} {retVar : Var} {retTy : Ty} {dest : Place}
    (hpop : PopReturn .llbc Ω retVar retTy dest Ω') (hΩ : Ω.WF) :
    Ω'.WF := by
  rcases hpop with ⟨hmove, hres, hlook, _, hupd, hfresh, _, _⟩
  refine (((hmove.preserves_wf hΩ).1.erase_of_bot (τ := retTy) ?_).popFrame).assign_write_wf hres hlook hupd hfresh
  cases hmove with
  | move hres_mov _ _ hupd_mov _ =>
    cases hres_mov; simp [State.update] at hupd_mov; subst hupd_mov; simp [State.set]

/-- Statement evaluation `prog, Ω ⊢_llbc s ⇝^n .done r Ω'` preserves state validity `State.WF`. -/
theorem StepEvalStmt.preserves_wf {prog : Prog} {n : Nat} {Ω Ω' : State} {s : Stmt} {r : Outcome}
    (heval : StepEvalStmt .llbc prog n Ω s (.done r Ω')) (hΩ : Ω.WF) :
    Ω'.WF := by
  generalize hres_eq : StepResult.done r Ω' = res at heval
  induction heval generalizing r Ω' with
  | zero | seqDiv | loopDiv | callDiv => cases hres_eq
  | skip | output | ret | panic | brk | cont => cases hres_eq; exact hΩ
  | reorg hreorg _ ih => exact ih (hreorg.preserves_wf hΩ) hres_eq
  | postReorg _ hreorg ih => cases hres_eq; exact hreorg.preserves_wf (ih hΩ rfl)
  | seqUnit _ _ ih₀ ih₁ | loopContinueInner _ _ ih₀ ih₁ => exact ih₁ (ih₀ hΩ rfl) hres_eq
  | seqPropagate _ _ ih | loopBreakInner _ ih | loopBreakOuter _ ih
  | loopContinueOuter _ ih | loopPanic _ ih | loopReturn _ ih => cases hres_eq; exact ih hΩ rfl
  | ifTrue hcond _ ih | ifFalse hcond _ ih => exact ih (hcond.preserves_wf hΩ).1.state_wf hres_eq
  | matchSum _ _ _ ih => exact ih hΩ hres_eq
  | assign hrv hres hlook _ hupd hfresh _ _ =>
    cases hres_eq; exact (hrv.preserves_wf hΩ).assign_write_wf hres hlook hupd hfresh
  | callRet _ hargs hinit _ hdrop hpop ih =>
    cases hres_eq
    exact hpop.preserves_wf (hdrop.preserves_wf (ih (hinit.preserves_wf (hargs.preserves_wf hΩ).pushFrame) rfl))
  | callPanic _ hargs hinit _ ih =>
    cases hres_eq
    exact ih (hinit.preserves_wf (hargs.preserves_wf hΩ).pushFrame) rfl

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
