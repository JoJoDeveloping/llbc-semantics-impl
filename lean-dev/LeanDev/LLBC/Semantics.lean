/-
  Unified Operational Semantics for LLBC, HLPL, and HLPL+:
  - Figure 3 of `pdf/rules.pdf` & Figures 13, 21, 22 of arXiv:2404.02680:
    Copy, Operand, and Rvalue Evaluation
  - Figure 4 of `pdf/rules.pdf` & Figures 13, 22 of arXiv:2404.02680:
    State Reorganization Rules
  - Figure 5 of `pdf/rules.pdf` & Section 3.4 of arXiv:2404.02680:
    Step-Indexed Statement Evaluation Rules
-/
import LeanDev.LLBC.Holes

namespace LeanDev.LLBC

/-! ## Copy, Operand, and Assignable Rvalue Evaluation Rules -/

/-- Copy judgment `⊢ copy v = v'`
    (Figure 3 of `pdf/rules.pdf` and `Copy-Loc`, `Copy-Ptr` in Figure 21 of arXiv:2404.02680). -/
-- FIXME: When `LangMode` is `.llbc`, un-indexed helpers (`CopyVal`, `Val.canTakeMutBor`,
-- `Val.canTakeImmBor`, `Val.canEndMutBor`, `Val.stripLoansAndLocs`, and `Hole` steps in `Reorg`)
-- still accept HLPL(+) `.loc` and `.ptr` constructs if present in `Ω`. To match pure LLBC in
-- `pdf/rules.pdf` and `src/`, either gate these helpers on `LangMode` or require `State.isLLBC`
-- and prove its preservation under `.llbc` evaluation (analogous to `isHLPL` in `HLPLPlusStability.lean`).
inductive CopyVal : Val → Val → Prop where
  /-- `Copy-Scalar`: `v` is a literal value (boolean, integer, unit). -/
  | scalar (l : Lit) :
      CopyVal (.lit l) (.lit l)

  /-- `Copy-SharedBorrow`: `⊢ copy (borrow^s ℓ) = borrow^s ℓ`. -/
  | sharedBorrow (ℓ : Loan) :
      CopyVal (.borrowShr ℓ) (.borrowShr ℓ)

  /-- `Copy-Ptr`: `⊢ copy (ptr ℓ) = ptr ℓ` (HLPL / HLPL+). -/
  | ptr (ℓ : Loan) :
      CopyVal (.ptr ℓ) (.ptr ℓ)

  /-- `Copy-SharedLoan`: `⊢ copy v = v'` implies `⊢ copy (loan^s ℓ v) = v'`. -/
  | sharedLoan {ℓ : Loan} {v v' : Val}
      (hcopy : CopyVal v v') :
      CopyVal (.loanShr ℓ v) v'

  /-- `Copy-Loc`: `⊢ copy v = v'` implies `⊢ copy (loc ℓ v) = v'` (HLPL / HLPL+). -/
  | loc {ℓ : Loan} {v v' : Val}
      (hcopy : CopyVal v v') :
      CopyVal (.loc ℓ v) v'

  /-- `Copy-Sum` (`Left` case): `⊢ copy v = v'` implies `⊢ copy (Left v) = Left v'`. -/
  | sumLeft {v v' : Val}
      (hcopy : CopyVal v v') :
      CopyVal (.left v) (.left v')

  /-- `Copy-Sum` (`Right` case): `⊢ copy v = v'` implies `⊢ copy (Right v) = Right v'`. -/
  | sumRight {v v' : Val}
      (hcopy : CopyVal v v') :
      CopyVal (.right v) (.right v')

  /-- `Copy-Pair`: `⊢ copy v₀ = v'₀` and `⊢ copy v₁ = v'₁` implies `⊢ copy (v₀, v₁) = (v'₀, v'₁)`. -/
  | pair {v₀ v'₀ v₁ v'₁ : Val}
      (hcopy₀ : CopyVal v₀ v'₀)
      (hcopy₁ : CopyVal v₁ v'₁) :
      CopyVal (.pair v₀ v₁) (.pair v'₀ v'₁)

/-- Computable version of `CopyVal`. -/
def Val.copy : Val → Option Val
  | .lit l => some (.lit l)
  | .borrowShr ℓ => some (.borrowShr ℓ)
  | .ptr ℓ => some (.ptr ℓ)
  | .loanShr _ v => v.copy
  | .loc _ v => v.copy
  | .left v => v.copy.map .left
  | .right v => v.copy.map .right
  | .pair v₀ v₁ =>
    match v₀.copy, v₁.copy with
    | some v'₀, some v'₁ => some (.pair v'₀ v'₁)
    | _, _ => none
  | .bot | .loanMut _ | .borrowMut _ _ | .borrowRes _ => none

theorem CopyVal.iff_copy {v v' : Val} : CopyVal v v' ↔ v.copy = some v' := by
  constructor
  · intro h
    induction h with
    | scalar l => rfl
    | sharedBorrow ℓ => rfl
    | ptr ℓ => rfl
    | sharedLoan _ ih => exact ih
    | loc _ ih => exact ih
    | sumLeft _ ih => simp [Val.copy, ih]
    | sumRight _ ih => simp [Val.copy, ih]
    | pair _ _ ih₀ ih₁ => simp [Val.copy, ih₀, ih₁]
  · induction v generalizing v' with
    | lit l =>
      intro h; simp [Val.copy] at h; subst h; exact .scalar l
    | borrowShr ℓ =>
      intro h; simp [Val.copy] at h; subst h; exact .sharedBorrow ℓ
    | ptr ℓ =>
      intro h; simp [Val.copy] at h; subst h; exact .ptr ℓ
    | loanShr ℓ v ih =>
      intro h; simp [Val.copy] at h; exact .sharedLoan (ih h)
    | loc ℓ v ih =>
      intro h; simp [Val.copy] at h; exact .loc (ih h)
    | left v ih =>
      intro h; simp [Val.copy] at h
      obtain ⟨w, hw, rfl⟩ := h
      exact .sumLeft (ih hw)
    | right v ih =>
      intro h; simp [Val.copy] at h
      obtain ⟨w, hw, rfl⟩ := h
      exact .sumRight (ih hw)
    | pair v₀ v₁ ih₀ ih₁ =>
      intro h; simp [Val.copy] at h
      split at h <;> try contradiction
      rename_i w₀ w₁ hw₀ hw₁
      cases h
      exact .pair (ih₀ hw₀) (ih₁ hw₁)
    | bot | loanMut _ | borrowMut _ _ | borrowRes _ =>
      intro h; simp [Val.copy] at h

/-- Mode-indexed operand evaluation `Ω ⊢_m op ⇓ (v, Ω')`
    (Figure 3 of `pdf/rules.pdf` and Figures 21, 22 of arXiv:2404.02680). -/
inductive EvalOp (m : LangMode) : State → Operand → Val → State → Prop where
  /-- `E-Move` / `HLPL-E-Move` / `HLPL+-E-Move`: move value from `p`, leaving `⊥` behind. -/
  | move {Ω Ω' : State} {p : Place} {h : Hole} {v : Val}
      (hres : ResolvePlace m Ω .mov p h)
      (hlook : Ω.lookup h = some v)
      (hvalid : v.canMove m = Bool.true)
      (hupd : Ω.update h .bot = some Ω') :
      EvalOp m Ω (.move p) v Ω'

  /-- `E-Copy`: copy value at `p`. -/
  | copy {Ω : State} {p : Place} {v v' : Val}
      (hread : ReadPlace m Ω .imm p v)
      (hcopy : CopyVal v v') :
      EvalOp m Ω (.copy p) v' Ω

  /-- `E-Const`: literal constant operand. -/
  | const {Ω : State} (l : Lit) :
      EvalOp m Ω (.lit l) (.lit l) Ω

  /-- `E-Sum-Left`: `Left op` operand. -/
  | sumLeft {Ω Ω' : State} {op : Operand} {v : Val}
      (heval : EvalOp m Ω op v Ω') :
      EvalOp m Ω (.left op) (.left v) Ω'

  /-- `E-Sum-Right`: `Right op` operand. -/
  | sumRight {Ω Ω' : State} {op : Operand} {v : Val}
      (heval : EvalOp m Ω op v Ω') :
      EvalOp m Ω (.right op) (.right v) Ω'

  /-- `E-Pair`: `(op₀, op₁)` operand evaluated left-to-right. -/
  | pair {Ω₀ Ω₁ Ω₂ : State} {op₀ op₁ : Operand} {v₀ v₁ : Val}
      (heval₀ : EvalOp m Ω₀ op₀ v₀ Ω₁)
      (heval₁ : EvalOp m Ω₁ op₁ v₁ Ω₂) :
      EvalOp m Ω₀ (.pair op₀ op₁) (.pair v₀ v₁) Ω₂

/-- Helper for `E-SharedBorrow` and `E-ReservedBorrow` (LLBC):
    reuse existing `loan^s ℓ` if `v = loan^s ℓ v''`, otherwise wrap in a fresh `loan^s ℓ v`. -/
def SharedLoanStep (Ω : State) (v : Val) (v' : Val) (ℓ : Loan) : Prop :=
  (∃ v'', v = .loanShr ℓ v'' ∧ v' = v) ∨
  ((∀ ℓ₀ v'', v ≠ .loanShr ℓ₀ v'') ∧ Ω.FreshLoan ℓ ∧ v' = .loanShr ℓ v)

/-- Helper for `E-Pointer` (`HLPL`) and `HLPL+-E-Pointer` (`HLPL+`):
    - In `HLPL`: if `v = loc ℓ v''` then `v' = v`, else `ℓ` is fresh in `Ω` and `v' = loc ℓ v`.
    - In `HLPL+`: if `v = loc ℓ v''` or `v = loan^s ℓ v''` then `v' = v`,
      else `ℓ` is fresh in `Ω` and `v' = loc ℓ v`. -/
def PointerLocStep (m : LangMode) (Ω : State) (v : Val) (v' : Val) (ℓ : Loan) : Prop :=
  match m with
  | .llbc => False
  | .hlpl =>
    (∃ v'', v = .loc ℓ v'' ∧ v' = v) ∨
    ((∀ ℓ₀ v'', v ≠ .loc ℓ₀ v'') ∧ Ω.FreshLoan ℓ ∧ v' = .loc ℓ v)
  | .hlplPlus =>
    (∃ v'', (v = .loc ℓ v'' ∨ v = .loanShr ℓ v'') ∧ v' = v) ∨
    ((∀ ℓ₀ v'', v ≠ .loc ℓ₀ v'' ∧ v ≠ .loanShr ℓ₀ v'') ∧
      (∀ ℓ₀, v ≠ .loanMut ℓ₀) ∧ Ω.FreshLoan ℓ ∧ v' = .loc ℓ v)

/-- Whether `rv` is a borrow/pointer-taking expression (`&p`, `&mut p`, or `&reserved p`)
    at place `p`. -/
def Rval.isBorrowPlace : Rval → Option Place
  | .sharedBorrow p | .mutBorrow p | .reservedBorrow p => some p
  | _ => none

/-- Mode-indexed assignable rvalue evaluation `Ω ⊢_m rv ⇓ (v, Ω')`
    (Figure 3 of `pdf/rules.pdf` and Figures 13, 21, 22 of arXiv:2404.02680). -/
inductive EvalRval (m : LangMode) : State → Rval → Val → State → Prop where
  /-- Coercion from operand evaluation. -/
  | op {Ω Ω' : State} {o : Operand} {v : Val}
      (heval : EvalOp m Ω o v Ω') :
      EvalRval m Ω (.op o) v Ω'

  /-- `E-MutBorrow` (LLBC only): `&mut p`. -/
  | mutBorrow {Ω Ω' : State} {p : Place} {h : Hole} {v : Val} {ℓ : Loan}
      (hm : m = .llbc)
      (hres : ResolvePlace m Ω .mut p h)
      (hlook : Ω.lookup h = some v)
      (hvalid : v.canTakeMutBor = Bool.true)
      (hfresh : Ω.FreshLoan ℓ)
      (hupd : Ω.update h (.loanMut ℓ) = some Ω') :
      EvalRval m Ω (.mutBorrow p) (.borrowMut ℓ v) Ω'

  /-- `E-SharedBorrow` (LLBC only): `&p`. -/
  | sharedBorrow {Ω Ω' : State} {p : Place} {h : Hole} {v v' : Val} {ℓ : Loan}
      (hm : m = .llbc)
      (hres : ResolvePlace m Ω .imm p h)
      (hlook : Ω.lookup h = some v)
      (hvalid : v.canTakeImmBor = Bool.true)
      (hloan : SharedLoanStep Ω v v' ℓ)
      (hupd : Ω.update h v' = some Ω') :
      EvalRval m Ω (.sharedBorrow p) (.borrowShr ℓ) Ω'

  /-- `E-ReservedBorrow` (LLBC only): `&reserved p`. -/
  | reservedBorrow {Ω Ω' : State} {p : Place} {h : Hole} {v v' : Val} {ℓ : Loan}
      (hm : m = .llbc)
      (hres : ResolvePlace m Ω .mut p h)
      (hlook : Ω.lookup h = some v)
      (hvalid : v.canTakeImmBor = Bool.true)
      (hloan : SharedLoanStep Ω v v' ℓ)
      (hupd : Ω.update h v' = some Ω') :
      EvalRval m Ω (.reservedBorrow p) (.borrowRes ℓ) Ω'

  /-- `E-Pointer` / `HLPL+-E-Pointer` (HLPL and HLPL+):
      evaluates `&p`, `&mut p`, or `&reserved p` to `ptr ℓ`, wrapping the target in `loc ℓ`
      if it is not already a location (or shared loan in `HLPL+`). -/
  | pointer {Ω Ω' : State} {rv : Rval} {p : Place} {k : Cap} {h : Hole} {v v' : Val} {ℓ : Loan}
      (hm : m = .hlpl ∨ m = .hlplPlus)
      (hrv : rv.isBorrowPlace = some p)
      (hk : k = .imm ∨ k = .mut)
      (hres : ResolvePlace m Ω k p h)
      (hlook : Ω.lookup h = some v)
      (hstep : PointerLocStep m Ω v v' ℓ)
      (hupd : Ω.update h v' = some Ω') :
      EvalRval m Ω rv (.ptr ℓ) Ω'

  /-- `E-UnOp-Neg`: `-op`. -/
  | unOpNeg {Ω Ω' : State} {o : Operand} {n : Int}
      (heval : EvalOp m Ω o (.int n) Ω') :
      EvalRval m Ω (.unop .neg o) (.int (-n)) Ω'

  /-- `E-UnOp-Not`: `¬op`. -/
  | unOpNot {Ω Ω' : State} {o : Operand} {b : Bool}
      (heval : EvalOp m Ω o (.lit (.bool b)) Ω') :
      EvalRval m Ω (.unop .not o) (.lit (.bool (!b))) Ω'

  /-- `E-BinOp-Arith` (`+`): `op₀ + op₁`. -/
  | binOpAdd {Ω₀ Ω₁ Ω₂ : State} {o₀ o₁ : Operand} {n₀ n₁ : Int}
      (heval₀ : EvalOp m Ω₀ o₀ (.int n₀) Ω₁)
      (heval₁ : EvalOp m Ω₁ o₁ (.int n₁) Ω₂) :
      EvalRval m Ω₀ (.binop .add o₀ o₁) (.int (n₀ + n₁)) Ω₂

  /-- `E-BinOp-Arith` (`-`): `op₀ - op₁`. -/
  | binOpSub {Ω₀ Ω₁ Ω₂ : State} {o₀ o₁ : Operand} {n₀ n₁ : Int}
      (heval₀ : EvalOp m Ω₀ o₀ (.int n₀) Ω₁)
      (heval₁ : EvalOp m Ω₁ o₁ (.int n₁) Ω₂) :
      EvalRval m Ω₀ (.binop .sub o₀ o₁) (.int (n₀ - n₁)) Ω₂

  /-- `E-BinOp-Arith` (`×`): `op₀ × op₁`. -/
  | binOpMul {Ω₀ Ω₁ Ω₂ : State} {o₀ o₁ : Operand} {n₀ n₁ : Int}
      (heval₀ : EvalOp m Ω₀ o₀ (.int n₀) Ω₁)
      (heval₁ : EvalOp m Ω₁ o₁ (.int n₁) Ω₂) :
      EvalRval m Ω₀ (.binop .mul o₀ o₁) (.int (n₀ * n₁)) Ω₂

  /-- `E-BinOp-Cmp` (`≤`): `op₀ ≤ op₁`. -/
  | binOpLe {Ω₀ Ω₁ Ω₂ : State} {o₀ o₁ : Operand} {n₀ n₁ : Int}
      (heval₀ : EvalOp m Ω₀ o₀ (.int n₀) Ω₁)
      (heval₁ : EvalOp m Ω₁ o₁ (.int n₁) Ω₂) :
      EvalRval m Ω₀ (.binop .le o₀ o₁) (.lit (.bool (decide (n₀ ≤ n₁)))) Ω₂

  /-- `E-BinOp-Cmp` (`=`): `op₀ = op₁`. -/
  | binOpEq {Ω₀ Ω₁ Ω₂ : State} {o₀ o₁ : Operand} {n₀ n₁ : Int}
      (heval₀ : EvalOp m Ω₀ o₀ (.int n₀) Ω₁)
      (heval₁ : EvalOp m Ω₁ o₁ (.int n₁) Ω₂) :
      EvalRval m Ω₀ (.binop .eq o₀ o₁) (.lit (.bool (decide (n₀ = n₁)))) Ω₂

/-! ## State Reorganization Rules -/

/-- Mode-indexed state reorganization `Ω ↪_m Ω'`
    (Figure 4 of `pdf/rules.pdf` and Figures 13, 21, 22 of arXiv:2404.02680). -/
inductive Reorg (m : LangMode) : State → State → Prop where
  /-- `Reorg-End-MutBorrow` (LLBC / HLPL+):
      `Ω[loan^m ℓ, borrow^m ℓ v] ↪ Ω[v, ⊥]` when the borrow hole is not inside a borrowed value
      and `loan^{s,m}, borrow^r ∉ v`. -/
  | endMutBorrow {Ω Ω₁ Ω' : State} {h_loan h_borrow : Hole} {ℓ : Loan} {v : Val}
      (hm : m = .llbc ∨ m = .hlplPlus)
      (hloan : Ω.lookup h_loan = some (.loanMut ℓ))
      (hbor : Ω.lookup h_borrow = some (.borrowMut ℓ v))
      (hnotInBor : h_borrow.insideBorrowedValue = Bool.false)
      (hvalid : v.canEndMutBor = Bool.true)
      (hupd₁ : Ω.update h_borrow .bot = some Ω₁)
      (hupd₂ : Ω₁.update h_loan v = some Ω') :
      Reorg m Ω Ω'

  /-- `Reorg-End-SharedReservedBorrow` (LLBC / HLPL+):
      `Ω[v] ↪ Ω[⊥]` when `v = borrow^{s,r} ℓ`, its hole is not inside a borrowed value,
      and `loan^s ℓ v' ∈ Ω`. -/
  | endSharedReservedBorrow {Ω Ω' : State} {h h_loan : Hole} {ℓ : Loan} {v v' : Val}
      (hm : m = .llbc ∨ m = .hlplPlus)
      (hlook : Ω.lookup h = some v)
      (hv : v = .borrowShr ℓ ∨ v = .borrowRes ℓ)
      (hnotInBor : h.insideBorrowedValue = Bool.false)
      (hloan : Ω.lookup h_loan = some (.loanShr ℓ v'))
      (hupd : Ω.update h .bot = some Ω') :
      Reorg m Ω Ω'

  /-- `Reorg-End-SharedLoan` (LLBC) / `HLPL+-Reorg-End-SharedLoan` (HLPL+):
      `Ω[loan^s ℓ v] ↪ Ω[v]` when `borrow^{s,r} ℓ ∉ Ω` (and `ptr ℓ ∉ Ω` in `HLPL+`). -/
  | endSharedLoan {Ω Ω' : State} {h : Hole} {ℓ : Loan} {v : Val}
      (hm : m = .llbc ∨ m = .hlplPlus)
      (hlook : Ω.lookup h = some (.loanShr ℓ v))
      (hnoBor : ¬ Ω.containsBorrowShrRes ℓ)
      (hnoPtr : m = .hlplPlus → ¬ Ω.containsPtr ℓ)
      (hupd : Ω.update h v = some Ω') :
      Reorg m Ω Ω'

  /-- `Reorg-Activate-Reserved` (LLBC / HLPL+):
      `Ω[loan^s ℓ v, borrow^r ℓ] ↪ Ω[loan^m ℓ, borrow^m ℓ v]` when `loan^{s,m}, borrow^r ∉ v`,
      the loan hole is not inside a shared value, and `ℓ ∉ Ω[·, ·], v`. -/
  | activateReserved {Ω Ω₁ Ω₂ Ω₃ Ω' : State} {h_loan h_borrow : Hole} {ℓ : Loan} {v : Val}
      (hm : m = .llbc ∨ m = .hlplPlus)
      (hloan : Ω.lookup h_loan = some (.loanShr ℓ v))
      (hbor : Ω.lookup h_borrow = some (.borrowRes ℓ))
      (hvalid : v.canEndMutBor = Bool.true)
      (hnotInShr : h_loan.insideSharedValue = Bool.false)
      (hclear₁ : Ω.update h_borrow .bot = some Ω₁)
      (hclear₂ : Ω₁.update h_loan v = some Ω₂)
      (hnoLoan : Ω₂.FreshLoan ℓ)
      (hupd₁ : Ω.update h_borrow (.borrowMut ℓ v) = some Ω₃)
      (hupd₂ : Ω₃.update h_loan (.loanMut ℓ) = some Ω') :
      Reorg m Ω Ω'

  /-- `Reorg-End-Pointer` (HLPL / HLPL+):
      `Ω[ptr ℓ] ↪ Ω[⊥]`. -/
  | endPointer {Ω Ω' : State} {h : Hole} {ℓ : Loan}
      (hm : m = .hlpl ∨ m = .hlplPlus)
      (hlook : Ω.lookup h = some (.ptr ℓ))
      (hupd : Ω.update h .bot = some Ω') :
      Reorg m Ω Ω'

  /-- `Reorg-End-Loc` (HLPL / HLPL+):
      `Ω[loc ℓ v] ↪ Ω[v]` when `ptr ℓ ∉ Ω` (and `borrow^{s,r} ℓ ∉ Ω` in `HLPL+`). -/
  | endLoc {Ω Ω' : State} {h : Hole} {ℓ : Loan} {v : Val}
      (hm : m = .hlpl ∨ m = .hlplPlus)
      (hlook : Ω.lookup h = some (.loc ℓ v))
      (hnoPtr : ¬ Ω.containsPtr ℓ)
      (hnoBor : m = .hlplPlus → ¬ Ω.containsBorrowShrRes ℓ)
      (hupd : Ω.update h v = some Ω') :
      Reorg m Ω Ω'

  /-- `HLPL+-Reorg-SharedLoan-To-Loc` (HLPL+):
      `Ω[loan^s ℓ v] ↪ Ω[loc ℓ v]` when `borrow^{s,r} ℓ ∉ Ω`. -/
  | sharedLoanToLoc {Ω Ω' : State} {h : Hole} {ℓ : Loan} {v : Val}
      (hm : m = .hlplPlus)
      (hlook : Ω.lookup h = some (.loanShr ℓ v))
      (hnoBor : ¬ Ω.containsBorrowShrRes ℓ)
      (hupd : Ω.update h (.loc ℓ v) = some Ω') :
      Reorg m Ω Ω'

  /-- `Reorg-Seq`: transitive composition of reorganizations. -/
  | seq {Ω₀ Ω₁ Ω₂ : State}
      (h₁ : Reorg m Ω₀ Ω₁)
      (h₂ : Reorg m Ω₁ Ω₂) :
      Reorg m Ω₀ Ω₂

  /-- `Reorg-None`: reflexive reorganization. -/
  | none (Ω : State) :
      Reorg m Ω Ω

/-! ## Step-Indexed Statement Evaluation (Figure 5 of `pdf/rules.pdf` & Section 3.4 of arXiv:2404.02680) -/

/-- Helper for `E-Match`: after stripping any outer `loan^s` / `loc` wrappers,
    `v` is `Left v'` (selecting `s₀`) or `Right v'` (selecting `s₁`). -/
def MatchBranch (v : Val) (s₀ s₁ s : Stmt) : Prop :=
  (∃ v', v.stripLoansAndLocs = .left v' ∧ s = s₀) ∨
  (∃ v', v.stripLoansAndLocs = .right v' ∧ s = s₁)

/-- Result of step-indexed evaluation: either a terminating `(r, Ω')` or divergence `∞` (`.div`). -/
inductive StepResult where
  | done (r : Outcome) (Ω : State)
  | div
  deriving Inhabited

/-- Mode-indexed, step-indexed statement evaluation `Ω ⊢_m s ⇝^n res`.
    Fuel `n` is decremented on loop re-entry (`E-Step-Loop-Continue-Inner`);
    when fuel reaches `0`, evaluation returns `.div` (`∞`). -/
inductive StepEvalStmt (m : LangMode) : Nat → State → Stmt → StepResult → Prop where
  /-- `E-Step-Zero`: out of fuel produces `∞` (`.div`). -/
  | zero (Ω : State) (s : Stmt) :
      StepEvalStmt m 0 Ω s .div

  /-- `E-Step-Reorg`: reorganize state before statement evaluation. -/
  | reorg {n : Nat} {Ω₀ Ω₁ : State} {s : Stmt} {res : StepResult}
      (hreorg : Reorg m Ω₀ Ω₁)
      (heval : StepEvalStmt m (n + 1) Ω₁ s res) :
      StepEvalStmt m (n + 1) Ω₀ s res

  /-- `E-Step-Skip`: empty statement `∅`. -/
  | skip (n : Nat) (Ω : State) :
      StepEvalStmt m (n + 1) Ω .skip (.done .unit Ω)

  /-- `E-Step-Seq-Unit`: `s₀; s₁` when `s₀` finishes with `((), Ω₁)`. -/
  | seqUnit {n : Nat} {Ω₀ Ω₁ : State} {s₀ s₁ : Stmt} {res : StepResult}
      (heval₀ : StepEvalStmt m (n + 1) Ω₀ s₀ (.done .unit Ω₁))
      (heval₁ : StepEvalStmt m (n + 1) Ω₁ s₁ res) :
      StepEvalStmt m (n + 1) Ω₀ (.seq s₀ s₁) res

  /-- `E-Step-Seq-Propagate`: `s₀; s₁` when `s₀` produces non-unit outcome `r`. -/
  | seqPropagate {n : Nat} {Ω Ω' : State} {s₀ s₁ : Stmt} {r : Outcome}
      (hr : r ≠ .unit)
      (heval₀ : StepEvalStmt m (n + 1) Ω s₀ (.done r Ω')) :
      StepEvalStmt m (n + 1) Ω (.seq s₀ s₁) (.done r Ω')

  /-- `E-Step-Seq-Div`: `s₀; s₁` when `s₀` diverges (`∞`). -/
  | seqDiv {n : Nat} {Ω : State} {s₀ s₁ : Stmt}
      (heval₀ : StepEvalStmt m (n + 1) Ω s₀ .div) :
      StepEvalStmt m (n + 1) Ω (.seq s₀ s₁) .div

  /-- `E-Step-IfThenElse-T`. -/
  | ifTrue {n : Nat} {Ω Ω' : State} {op : Operand} {s₀ s₁ : Stmt} {res : StepResult}
      (hcond : EvalOp m Ω op .true Ω')
      (heval : StepEvalStmt m (n + 1) Ω' s₀ res) :
      StepEvalStmt m (n + 1) Ω (.ite op s₀ s₁) res

  /-- `E-Step-IfThenElse-F`. -/
  | ifFalse {n : Nat} {Ω Ω' : State} {op : Operand} {s₀ s₁ : Stmt} {res : StepResult}
      (hcond : EvalOp m Ω op .false Ω')
      (heval : StepEvalStmt m (n + 1) Ω' s₁ res) :
      StepEvalStmt m (n + 1) Ω (.ite op s₀ s₁) res

  /-- `E-Step-Match`. -/
  | matchSum {n : Nat} {Ω : State} {p : Place} {s₀ s₁ s : Stmt} {v : Val} {res : StepResult}
      (hread : ReadPlace m Ω .imm p v)
      (hbranch : MatchBranch v s₀ s₁ s)
      (heval : StepEvalStmt m (n + 1) Ω s res) :
      StepEvalStmt m (n + 1) Ω (.matchSum p s₀ s₁) res

  /-- `E-Step-Output`. -/
  | output {n : Nat} {Ω : State} {p : Place} {v v' : Val}
      (hread : ReadPlace m Ω .imm p v)
      (hcopy : CopyVal v v') :
      StepEvalStmt m (n + 1) Ω (.output p) (.done .unit Ω)

  /-- `E-Step-Assign` / `HLPL-E-Assign` / `HLPL+-E-Assign`. -/
  | assign {n : Nat} {Ω Ω' Ω'' : State} {p : Place} {rv : Rval} {h : Hole} {v v_p : Val} {u : Unnamed}
      (hrv : EvalRval m Ω rv v Ω')
      (hres : ResolvePlace m Ω' .mut p h)
      (hlook : Ω'.lookup h = some v_p)
      (hoverwrite : v_p.canOverwriteInAssign m = Bool.true)
      (hupd : Ω'.update h v = some Ω'')
      (hfresh : Ω'' (.unnamed u) = none) :
      StepEvalStmt m (n + 1) Ω (.assign p rv) (.done .unit (Ω''.set (.unnamed u) v_p))

  /-- `E-Step-Return`. -/
  | ret (n : Nat) (Ω : State) :
      StepEvalStmt m (n + 1) Ω .ret (.done .ret Ω)

  /-- `E-Step-Panic`. -/
  | panic (n : Nat) (Ω : State) :
      StepEvalStmt m (n + 1) Ω .panic (.done .panic Ω)

  /-- `E-Step-Break`. -/
  | brk (n : Nat) (Ω : State) (i : Nat) :
      StepEvalStmt m (n + 1) Ω (.brk i) (.done (.brk i) Ω)

  /-- `E-Step-Continue`. -/
  | cont (n : Nat) (Ω : State) (i : Nat) :
      StepEvalStmt m (n + 1) Ω (.cont i) (.done (.cont i) Ω)

  /-- `E-Step-Loop-Break-Inner`. -/
  | loopBreakInner {n : Nat} {Ω Ω' : State} {s : Stmt}
      (heval : StepEvalStmt m (n + 1) Ω s (.done (.brk 0) Ω')) :
      StepEvalStmt m (n + 1) Ω (.loop s) (.done .unit Ω')

  /-- `E-Step-Loop-Break-Outer`. -/
  | loopBreakOuter {n : Nat} {Ω Ω' : State} {s : Stmt} {i : Nat}
      (heval : StepEvalStmt m (n + 1) Ω s (.done (.brk (i + 1)) Ω')) :
      StepEvalStmt m (n + 1) Ω (.loop s) (.done (.brk i) Ω')

  /-- `E-Step-Loop-Continue-Inner`: decrements step index from `n + 1` to `n` on loop re-entry. -/
  | loopContinueInner {n : Nat} {Ω Ω' : State} {s : Stmt} {res : StepResult}
      (heval₁ : StepEvalStmt m (n + 1) Ω s (.done (.cont 0) Ω'))
      (heval₂ : StepEvalStmt m n Ω' (.loop s) res) :
      StepEvalStmt m (n + 1) Ω (.loop s) res

  /-- `E-Step-Loop-Continue-Outer`. -/
  | loopContinueOuter {n : Nat} {Ω Ω' : State} {s : Stmt} {i : Nat}
      (heval : StepEvalStmt m (n + 1) Ω s (.done (.cont (i + 1)) Ω')) :
      StepEvalStmt m (n + 1) Ω (.loop s) (.done (.cont i) Ω')

  /-- `E-Step-Loop-Panic`. -/
  | loopPanic {n : Nat} {Ω Ω' : State} {s : Stmt}
      (heval : StepEvalStmt m (n + 1) Ω s (.done .panic Ω')) :
      StepEvalStmt m (n + 1) Ω (.loop s) (.done .panic Ω')

  /-- `E-Step-Loop-Return`. -/
  | loopReturn {n : Nat} {Ω Ω' : State} {s : Stmt}
      (heval : StepEvalStmt m (n + 1) Ω s (.done .ret Ω')) :
      StepEvalStmt m (n + 1) Ω (.loop s) (.done .ret Ω')

  /-- `E-Step-Loop-Div`: loop body diverges. -/
  | loopDiv {n : Nat} {Ω : State} {s : Stmt}
      (heval : StepEvalStmt m (n + 1) Ω s .div) :
      StepEvalStmt m (n + 1) Ω (.loop s) .div

/-- A statement diverges from `Ω` in mode `m` (`Ω ⊢_m s ⇝ ∞`) if it runs out of fuel for every step index `n`. -/
def Diverges (m : LangMode) (Ω : State) (s : Stmt) : Prop :=
  ∀ n, StepEvalStmt m n Ω s .div

/-- Terminating step-indexed evaluations are monotone in the step index `n`. -/
theorem StepEvalStmt.mono_done {m : LangMode} {n : Nat} {Ω Ω' : State} {s : Stmt} {r : Outcome}
    (h : StepEvalStmt m n Ω s (.done r Ω')) {k : Nat} (hle : n ≤ k) :
    StepEvalStmt m k Ω s (.done r Ω') := by
  generalize hres : StepResult.done r Ω' = res at h
  induction h generalizing k r Ω' with
  | zero => cases hres
  | @reorg n₀ Ω₀ Ω₁ s res hreorg heval ih =>
    obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
    exact .reorg hreorg (ih (by omega) hres)
  | skip _ Ω₀ =>
    cases hres
    obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
    exact .skip k' Ω₀
  | seqUnit heval₀ heval₁ ih₀ ih₁ =>
    obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
    exact .seqUnit (ih₀ (by omega) rfl) (ih₁ (by omega) hres)
  | seqPropagate hr heval₀ ih₀ =>
    cases hres
    obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
    exact .seqPropagate hr (ih₀ (by omega) rfl)
  | seqDiv => cases hres
  | ifTrue hcond heval ih =>
    obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
    exact .ifTrue hcond (ih (by omega) hres)
  | ifFalse hcond heval ih =>
    obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
    exact .ifFalse hcond (ih (by omega) hres)
  | matchSum hread hbranch heval ih =>
    obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
    exact .matchSum hread hbranch (ih (by omega) hres)
  | output hread hcopy =>
    cases hres
    obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
    exact .output hread hcopy
  | assign hrv hres' hlook hoverwrite hupd hfresh =>
    cases hres
    obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
    exact .assign hrv hres' hlook hoverwrite hupd hfresh
  | ret _ Ω₀ =>
    cases hres
    obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
    exact .ret k' Ω₀
  | panic _ Ω₀ =>
    cases hres
    obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
    exact .panic k' Ω₀
  | brk _ Ω₀ i =>
    cases hres
    obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
    exact .brk k' Ω₀ i
  | cont _ Ω₀ i =>
    cases hres
    obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
    exact .cont k' Ω₀ i
  | loopBreakInner heval ih =>
    cases hres
    obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
    exact .loopBreakInner (ih (by omega) rfl)
  | loopBreakOuter heval ih =>
    cases hres
    obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
    exact .loopBreakOuter (ih (by omega) rfl)
  | loopContinueInner heval₁ heval₂ ih₁ ih₂ =>
    obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
    exact .loopContinueInner (ih₁ (by omega) rfl) (ih₂ (by omega) hres)
  | loopContinueOuter heval ih =>
    cases hres
    obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
    exact .loopContinueOuter (ih (by omega) rfl)
  | loopPanic heval ih =>
    cases hres
    obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
    exact .loopPanic (ih (by omega) rfl)
  | loopReturn heval ih =>
    cases hres
    obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
    exact .loopReturn (ih (by omega) rfl)
  | loopDiv => cases hres

/-! ## The `≤` Refinement Relation on `HLPL+` States (Figures 15 & 24 of arXiv:2404.02680) -/

/-- The refinement relation `Ω_l ≤ Ω_r` (`StateRel Ω_l Ω_r`) between `HLPL+` states
    (Figure 15 and Figure 24 of arXiv:2404.02680, formulated with explicit holes). -/
inductive StateRel : State → State → Prop where
  /-- Reflexivity of `≤`. -/
  | refl (Ω : State) :
      StateRel Ω Ω

  /-- Transitivity of `≤`. -/
  | trans {Ω₀ Ω₁ Ω₂ : State}
      (h₁ : StateRel Ω₀ Ω₁)
      (h₂ : StateRel Ω₁ Ω₂) :
      StateRel Ω₀ Ω₂

  /-- `Le-SharedReserved-To-Ptr`:
      `Ω[ptr ℓ] ≤ Ω[borrow^{s,r} ℓ]`. -/
  | sharedReservedToPtr {Ω_l Ω_r : State} {h : Hole} {ℓ : Loan} {v : Val}
      (hlook : Ω_r.lookup h = some v)
      (hv : v = .borrowShr ℓ ∨ v = .borrowRes ℓ)
      (hupd : Ω_r.update h (.ptr ℓ) = some Ω_l) :
      StateRel Ω_l Ω_r

  /-- `Le-MutBorrow-To-Ptr`:
      `Ω[loc ℓ v, ptr ℓ] ≤ Ω[loan^m ℓ, borrow^m ℓ v]` when `h_loan` is not inside a shared value,
      `ℓ ∉ Ω[·, ·]`, and `ℓ ∉ v`. -/
  | mutBorrowToPtr {Ω_l Ω_r Ω₁ Ω₂ Ω₃ : State} {h_loan h_borrow : Hole} {ℓ : Loan} {v : Val}
      (hloan : Ω_r.lookup h_loan = some (.loanMut ℓ))
      (hbor : Ω_r.lookup h_borrow = some (.borrowMut ℓ v))
      (hnotInShr : h_loan.insideSharedValue = Bool.false)
      (hclear₁ : Ω_r.update h_borrow .bot = some Ω₁)
      (hclear₂ : Ω₁.update h_loan .bot = some Ω₂)
      (hnoLoanCtx : Ω₂.FreshLoan ℓ)
      (hnoLoanVal : v.containsLoan ℓ = Bool.false)
      (hupd₁ : Ω_r.update h_borrow (.ptr ℓ) = some Ω₃)
      (hupd₂ : Ω₃.update h_loan (.loc ℓ v) = some Ω_l) :
      StateRel Ω_l Ω_r

  /-- `Le-RemoveAnon`:
      `Ω ≤ (Ω, _u ↦ v)` when `v` has no borrows, loans, or locations (`v.isHLPL` and `¬ v.containsLoc`). -/
  | removeAnon {Ω_r : State} {u : Unnamed} {v : Val}
      (hlook : Ω_r (.unnamed u) = some v)
      (hv : v.isHLPL = Bool.true)
      (hnoLoc : v.containsLoc = Bool.false) :
      StateRel (Ω_r.erase (.unnamed u)) Ω_r

  /-- `Le-Merge-Locs`:
      `[ℓ / ℓ'](Ω[loc ℓ v]) ≤ Ω[loc ℓ (loc ℓ' v)]` when `ℓ` and `ℓ'` do not appear
      in loans, borrows, or locations in `Ω[v]`. -/
  | mergeLocs {Ω_r Ω₁ Ω_clear : State} {h : Hole} {ℓ ℓ' : Loan} {v : Val}
      (hlook : Ω_r.lookup h = some (.loc ℓ (.loc ℓ' v)))
      (hupd : Ω_r.update h (.loc ℓ v) = some Ω₁)
      (hclear : Ω_r.update h v = some Ω_clear)
      (hnoLoan : ¬ Ω_clear.containsNonPtrLoan ℓ)
      (hnoLoan' : ¬ Ω_clear.containsNonPtrLoan ℓ') :
      StateRel (Ω₁.substLoan ℓ ℓ') Ω_r

  /-- `Le-SharedLoan-To-Loc`:
      `Ω[loc ℓ v] ≤ Ω[loan^s ℓ v]` when `borrow^{s,r} ℓ ∉ Ω[loc ℓ v]`. -/
  | sharedLoanToLoc {Ω_l Ω_r : State} {h : Hole} {ℓ : Loan} {v : Val}
      (hlook : Ω_r.lookup h = some (.loanShr ℓ v))
      (hupd : Ω_r.update h (.loc ℓ v) = some Ω_l)
      (hnoBor : ¬ Ω_l.containsBorrowShrRes ℓ) :
      StateRel Ω_l Ω_r

  /-- `Le-Subst`:
      `[ℓ_new / ℓ_old] Ω ≤ Ω` when `ℓ_new ∉ Ω` (loan/location α-renaming). -/
  | subst {Ω_r : State} {ℓ_new ℓ_old : Loan}
      (hfresh : Ω_r.FreshLoan ℓ_new) :
      StateRel (Ω_r.substLoan ℓ_new ℓ_old) Ω_r

/-- Extended relation `(v_l, Ω_l) ≤ (v_r, Ω_r)` on value-state pairs (Lemma `hlpl+-rvalue-rel`):
    preserves freshness of anonymous bindings backwards and relates `Ω_l[_u ↦ v_l] ≤ Ω_r[_u ↦ v_r]`
    for any fresh anonymous binding `_u`. -/
def ValStateRel (v_l : Val) (Ω_l : State) (v_r : Val) (Ω_r : State) : Prop :=
  (∀ u : Unnamed, Ω_r (.unnamed u) = none → Ω_l (.unnamed u) = none) ∧
  ∀ u : Unnamed, Ω_l (.unnamed u) = none → Ω_r (.unnamed u) = none →
    StateRel (Ω_l.set (.unnamed u) v_l) (Ω_r.set (.unnamed u) v_r)

end LeanDev.LLBC
