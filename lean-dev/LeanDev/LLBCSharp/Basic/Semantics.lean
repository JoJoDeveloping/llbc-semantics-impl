/-
  Operational Semantics for LLBC, LLBC+, and LLBC#:
  - Figure 3 of `pdf/rules.pdf` & Figure 36 of arXiv:2404.02680:
    Copy (`Copy-Symbolic`), Operand, and Rvalue Evaluation
  - Figure 4 of `pdf/rules.pdf` & Figure 36 of arXiv:2404.02680:
    State Reorganization Rules (`Reorg-End-Abstraction`, `Reorg-Symbolic*`)
  - Figure 5 of `pdf/rules.pdf`:
    Step-Indexed Statement Evaluation (`StepEvalStmt`) for `.llbc` and `.llbcPlus`
  - Figures 9, 10, 36, 41–44 of arXiv:2404.02680:
    Signature Projections (`ProjInput`, `ProjOutput`, `InitExtern`, `InstSig`),
    Symbolic Multi-Path Evaluation (`SymEvalStmt`), and Function Borrow Checking (`BorrowChecks`).
-/
import LeanDev.LLBCSharp.Basic.Refinement
import LeanDev.HLLC

namespace LeanDev.LLBCSharp

/-! ## Copy, Operand, and Assignable Rvalue Evaluation Rules -/

/-- Mode-indexed copy judgment `Ω ⊢_m copy v = v'`
    (Figure 3 of `pdf/rules.pdf` and `Copy-Symbolic` in Figure 36 of arXiv:2404.02680). -/
inductive CopyVal (m : SymMode) (Ω : State) : Val → Val → Prop where
  /-- `Copy-Scalar`: `v` is a literal value (boolean, integer, unit). -/
  | scalar (l : Lit) :
      CopyVal m Ω (.lit l) (.lit l)

  /-- `Copy-SharedBorrow`: `⊢ copy (borrow^s ℓ) = borrow^s ℓ`. -/
  | sharedBorrow (ℓ : Loan) :
      CopyVal m Ω (.borrowShr ℓ) (.borrowShr ℓ)

  /-- `Copy-SharedLoan`: `⊢ copy v = v'` implies `⊢ copy (loan^s ℓ v) = v'`. -/
  | sharedLoan {ℓ : Loan} {v v' : Val}
      (hcopy : CopyVal m Ω v v') :
      CopyVal m Ω (.loanShr ℓ v) v'

  /-- `Copy-Sum` (`Left` case): `⊢ copy v = v'` implies `⊢ copy (Left v) = Left v'`. -/
  | sumLeft {v v' : Val} {τ₁ : Ty}
      (hcopy : CopyVal m Ω v v') :
      CopyVal m Ω (.left v τ₁) (.left v' τ₁)

  /-- `Copy-Sum` (`Right` case): `⊢ copy v = v'` implies `⊢ copy (Right v) = Right v'`. -/
  | sumRight {v v' : Val} {τ₀ : Ty}
      (hcopy : CopyVal m Ω v v') :
      CopyVal m Ω (.right v τ₀) (.right v' τ₀)

  /-- `Copy-Pair`: `⊢ copy v₀ = v'₀` and `⊢ copy v₁ = v'₁` implies `⊢ copy (v₀, v₁) = (v'₀, v'₁)`,
      where fresh symbolic values allocated in `v'₀` and `v'₁` are disjoint. -/
  | pair {v₀ v'₀ v₁ v'₁ : Val}
      (hcopy₀ : CopyVal m Ω v₀ v'₀)
      (hcopy₁ : CopyVal m Ω v₁ v'₁)
      (hdisj : ∀ σ : SymId, v'₀.containsSym σ = Bool.true → v'₁.containsSym σ = Bool.false := by
        intro σ hv₀; simp [Val.containsSym] at hv₀) :
      CopyVal m Ω (.pair v₀ v₁) (.pair v'₀ v'₁)

  /-- `Copy-Symbolic` (`LLBC+` / `LLBC#`, Figure 36):
      `σ'` fresh in `Ω` implies `⊢ copy (σ : τ) = (σ' : τ)`. -/
  | sym {σ σ' : SymId} {τ : Ty}
      (hm : m = .llbcPlus ∨ m = .llbcSharp)
      (hfresh : Ω.FreshSym σ') :
      CopyVal m Ω (.sym σ τ) (.sym σ' τ)

/-- Computable version of concrete `CopyVal` (`.llbc`). -/
def Val.copy : Val → Option Val
  | .lit l => some (.lit l)
  | .borrowShr ℓ => some (.borrowShr ℓ)
  | .loanShr _ v => v.copy
  | .left v τ₁ => v.copy.map (fun v' => .left v' τ₁)
  | .right v τ₀ => v.copy.map (fun v' => .right v' τ₀)
  | .pair v₀ v₁ =>
    match v₀.copy, v₁.copy with
    | some v'₀, some v'₁ => some (.pair v'₀ v'₁)
    | _, _ => none
  | .bot _ | .loanMut _ _ | .borrowMut _ _ | .borrowRes _ | .sym _ _ | .ignored _ => none

theorem Val.copy_containsSym_false {v v' : Val} :
    v.copy = some v' → ∀ σ : SymId, v'.containsSym σ = Bool.false := by
  induction v generalizing v' with
  | lit _ | borrowShr _ =>
    intro h _; simp [Val.copy] at h; subst h; rfl
  | loanShr _ _ ih =>
    intro h σ; simp [Val.copy] at h; exact ih h σ
  | left _ _ ih | right _ _ ih =>
    intro h σ; simp [Val.copy] at h
    obtain ⟨w, hw, rfl⟩ := h
    exact ih hw σ
  | pair v₀ v₁ ih₀ ih₁ =>
    intro h σ; simp [Val.copy] at h
    split at h <;> try contradiction
    rename_i w₀ w₁ hw₀ hw₁
    cases h
    simp [Val.containsSym, ih₀ hw₀ σ, ih₁ hw₁ σ]
  | bot _ | loanMut _ _ | borrowMut _ _ | borrowRes _ | sym _ _ | ignored _ =>
    intro h; simp [Val.copy] at h

theorem CopyVal.sizeof_eq {m : SymMode} {Ω : State} {v v' : Val}
    (h : CopyVal m Ω v v') : v'.sizeof = v.sizeof := by
  induction h with
  | scalar _ | sharedBorrow _ | sym _ _ => rfl
  | sharedLoan _ ih => exact ih
  | sumLeft _ ih | sumRight _ ih => simp [Val.sizeof, ih]
  | pair _ _ _ ih₀ ih₁ => simp [Val.sizeof, ih₀, ih₁]

theorem CopyVal.llbc_iff_copy {Ω : State} {v v' : Val} :
    CopyVal .llbc Ω v v' ↔ v.copy = some v' := by
  constructor
  · intro h
    induction h with
    | scalar l => rfl
    | sharedBorrow ℓ => rfl
    | sharedLoan _ ih => exact ih
    | sumLeft _ ih => simp [Val.copy, ih]
    | sumRight _ ih => simp [Val.copy, ih]
    | pair _ _ _ ih₀ ih₁ => simp [Val.copy, ih₀, ih₁]
    | sym hm => simp at hm
  · induction v generalizing v' with
    | lit l =>
      intro h; simp [Val.copy] at h; subst h; exact .scalar l
    | borrowShr ℓ =>
      intro h; simp [Val.copy] at h; subst h; exact .sharedBorrow ℓ
    | loanShr ℓ v ih =>
      intro h; simp [Val.copy] at h; exact .sharedLoan (ih h)
    | left v τ₁ ih =>
      intro h; simp [Val.copy] at h
      obtain ⟨w, hw, rfl⟩ := h
      exact .sumLeft (ih hw)
    | right v τ₀ ih =>
      intro h; simp [Val.copy] at h
      obtain ⟨w, hw, rfl⟩ := h
      exact .sumRight (ih hw)
    | pair v₀ v₁ ih₀ ih₁ =>
      intro h; simp [Val.copy] at h
      split at h <;> try contradiction
      rename_i w₀ w₁ hw₀ hw₁
      cases h
      exact .pair (ih₀ hw₀) (ih₁ hw₁) (fun σ _ => Val.copy_containsSym_false hw₁ σ)
    | bot _ | loanMut _ _ | borrowMut _ _ | borrowRes _ | sym _ _ | ignored _ =>
      intro h; simp [Val.copy] at h

/-- Mode-indexed operand evaluation `Ω ⊢_m op ⇓ (v, Ω')` (Figure 3 of `pdf/rules.pdf`). -/
inductive EvalOp (m : SymMode) : State → Operand → Val → State → Prop where
  /-- `E-Move`: move value from `p`, leaving `⊥` behind. -/
  | move {Ω Ω' : State} {p : Place} {h : Hole} {v : Val}
      (hres : ResolvePlace Ω .mov p h)
      (hlook : Ω.lookup h = some v)
      (hvalid : v.canMove = Bool.true)
      (hupd : Ω.update h (.bot p.ty) = some Ω')
      (hsize : v.sizeof = p.ty.sizeof := by rfl) :
      EvalOp m Ω (.move p) v Ω'

  /-- `E-Copy`: copy value at `p`. -/
  | copy {Ω : State} {p : Place} {v v' : Val}
      (hread : ReadPlace Ω .imm p v)
      (hcopy : CopyVal m Ω v v') :
      EvalOp m Ω (.copy p) v' Ω

  /-- `E-Const`: literal constant operand. -/
  | const {Ω : State} (l : Lit) :
      EvalOp m Ω (.lit l) (.lit l) Ω

  /-- `E-Sum-Left`: `Left op` operand. -/
  | sumLeft {Ω Ω' : State} {op : Operand} {τ₁ : Ty} {v : Val}
      (heval : EvalOp m Ω op v Ω') :
      EvalOp m Ω (.left op τ₁) (.left v τ₁) Ω'

  /-- `E-Sum-Right`: `Right op` operand. -/
  | sumRight {Ω Ω' : State} {op : Operand} {τ₀ : Ty} {v : Val}
      (heval : EvalOp m Ω op v Ω') :
      EvalOp m Ω (.right op τ₀) (.right v τ₀) Ω'

  /-- `E-Pair`: `(op₀, op₁)` operand evaluated left-to-right, where fresh symbolic values
      allocated during `op₁` avoid any symbolic values already moved onto the stack in `v₀`. -/
  | pair {Ω₀ Ω₁ Ω₂ : State} {op₀ op₁ : Operand} {v₀ v₁ : Val}
      (heval₀ : EvalOp m Ω₀ op₀ v₀ Ω₁)
      (heval₁ : EvalOp m Ω₁ op₁ v₁ Ω₂)
      (hdisj : ∀ σ : SymId, v₀.containsSym σ = Bool.true →
        (∀ id w, Ω₁ id = some w → w.containsSym σ = Bool.false) →
        v₁.containsSym σ = Bool.false := by
          intro σ hv₀ _; simp [Val.containsSym] at hv₀) :
      EvalOp m Ω₀ (.pair op₀ op₁) (.pair v₀ v₁) Ω₂

/-- Helper for `E-SharedBorrow` and `E-ReservedBorrow`:
    reuse existing `loan^s ℓ` if `v = loan^s ℓ v''`, otherwise wrap in a fresh `loan^s ℓ v`. -/
def SharedLoanStep (Ω : State) (v : Val) (v' : Val) (ℓ : Loan) : Prop :=
  (∃ v'', v = .loanShr ℓ v'' ∧ v' = v) ∨
  ((∀ ℓ₀ v'', v ≠ .loanShr ℓ₀ v'') ∧ Ω.FreshLoan ℓ ∧ v' = .loanShr ℓ v)

/-- Whether `v` is an integer literal or an integer symbolic value (`n` or `σ : int`). -/
def Val.isIntOrSymInt : Val → Bool
  | .lit (.int _) | .sym _ .int => Bool.true
  | _ => Bool.false

/-- Mode-indexed assignable rvalue evaluation `Ω ⊢_m rv ⇓ (v, Ω')`
    (Figure 3 of `pdf/rules.pdf` and Section 4 of arXiv:2404.02680). -/
inductive EvalRval (m : SymMode) : State → Rval → Val → State → Prop where
  /-- Coercion from operand evaluation. -/
  | op {Ω Ω' : State} {o : Operand} {v : Val}
      (heval : EvalOp m Ω o v Ω') :
      EvalRval m Ω (.op o) v Ω'

  /-- `E-MutBorrow`: `&mut p`. -/
  | mutBorrow {Ω Ω' : State} {p : Place} {h : Hole} {v : Val} {ℓ : Loan} {τ : Ty}
      (hres : ResolvePlace Ω .mut p h)
      (hlook : Ω.lookup h = some v)
      (hvalid : v.canTakeMutBor = Bool.true)
      (hfresh : Ω.FreshLoan ℓ)
      (hupd : Ω.update h (.loanMut ℓ τ) = some Ω')
      (hsize : v.sizeof = τ.sizeof := by rfl) :
      EvalRval m Ω (.mutBorrow p) (.borrowMut ℓ v) Ω'

  /-- `E-SharedBorrow`: `&p`. -/
  | sharedBorrow {Ω Ω' : State} {p : Place} {h : Hole} {v v' : Val} {ℓ : Loan}
      (hres : ResolvePlace Ω .imm p h)
      (hlook : Ω.lookup h = some v)
      (hvalid : v.canTakeImmBor = Bool.true)
      (hloan : SharedLoanStep Ω v v' ℓ)
      (hupd : Ω.update h v' = some Ω')
      (huniq : h.UniqueAbsIn Ω := by first | trivial | decide) :
      EvalRval m Ω (.sharedBorrow p) (.borrowShr ℓ) Ω'

  /-- `E-ReservedBorrow`: `&reserved p`. -/
  | reservedBorrow {Ω Ω' : State} {p : Place} {h : Hole} {v v' : Val} {ℓ : Loan}
      (hres : ResolvePlace Ω .mut p h)
      (hlook : Ω.lookup h = some v)
      (hvalid : v.canTakeImmBor = Bool.true)
      (hloan : SharedLoanStep Ω v v' ℓ)
      (hupd : Ω.update h v' = some Ω') :
      EvalRval m Ω (.reservedBorrow p) (.borrowRes ℓ) Ω'

  /-- `E-UnOp-Neg` (concrete): `-op`. -/
  | unOpNeg {Ω Ω' : State} {o : Operand} {n : Int}
      (heval : EvalOp m Ω o (.int n) Ω') :
      EvalRval m Ω (.unop .neg o) (.int (-n)) Ω'

  /-- `E-UnOp-Not` (concrete): `¬op`. -/
  | unOpNot {Ω Ω' : State} {o : Operand} {b : Bool}
      (heval : EvalOp m Ω o (.lit (.bool b)) Ω') :
      EvalRval m Ω (.unop .not o) (.lit (.bool (!b))) Ω'

  /-- `E-BinOp-Arith` (`+`, concrete): `op₀ + op₁`. -/
  | binOpAdd {Ω₀ Ω₁ Ω₂ : State} {o₀ o₁ : Operand} {n₀ n₁ : Int}
      (heval₀ : EvalOp m Ω₀ o₀ (.int n₀) Ω₁)
      (heval₁ : EvalOp m Ω₁ o₁ (.int n₁) Ω₂) :
      EvalRval m Ω₀ (.binop .add o₀ o₁) (.int (n₀ + n₁)) Ω₂

  /-- `E-BinOp-Arith` (`-`, concrete): `op₀ - op₁`. -/
  | binOpSub {Ω₀ Ω₁ Ω₂ : State} {o₀ o₁ : Operand} {n₀ n₁ : Int}
      (heval₀ : EvalOp m Ω₀ o₀ (.int n₀) Ω₁)
      (heval₁ : EvalOp m Ω₁ o₁ (.int n₁) Ω₂) :
      EvalRval m Ω₀ (.binop .sub o₀ o₁) (.int (n₀ - n₁)) Ω₂

  /-- `E-BinOp-Arith` (`×`, concrete): `op₀ × op₁`. -/
  | binOpMul {Ω₀ Ω₁ Ω₂ : State} {o₀ o₁ : Operand} {n₀ n₁ : Int}
      (heval₀ : EvalOp m Ω₀ o₀ (.int n₀) Ω₁)
      (heval₁ : EvalOp m Ω₁ o₁ (.int n₁) Ω₂) :
      EvalRval m Ω₀ (.binop .mul o₀ o₁) (.int (n₀ * n₁)) Ω₂

  /-- `E-BinOp-Cmp` (`≤`, concrete): `op₀ ≤ op₁`. -/
  | binOpLe {Ω₀ Ω₁ Ω₂ : State} {o₀ o₁ : Operand} {n₀ n₁ : Int}
      (heval₀ : EvalOp m Ω₀ o₀ (.int n₀) Ω₁)
      (heval₁ : EvalOp m Ω₁ o₁ (.int n₁) Ω₂) :
      EvalRval m Ω₀ (.binop .le o₀ o₁) (.lit (.bool (decide (n₀ ≤ n₁)))) Ω₂

  /-- `E-BinOp-Cmp` (`=`, concrete): `op₀ = op₁`. -/
  | binOpEq {Ω₀ Ω₁ Ω₂ : State} {o₀ o₁ : Operand} {n₀ n₁ : Int}
      (heval₀ : EvalOp m Ω₀ o₀ (.int n₀) Ω₁)
      (heval₁ : EvalOp m Ω₁ o₁ (.int n₁) Ω₂) :
      EvalRval m Ω₀ (.binop .eq o₀ o₁) (.lit (.bool (decide (n₀ = n₁)))) Ω₂

  /-- `E-UnOp-Neg-Symbolic` (`LLBC+` / `LLBC#`): `-op` on symbolic integer `σ : int`. -/
  | unOpNegSym {Ω Ω' : State} {o : Operand} {σ σ' : SymId}
      (hm : m = .llbcPlus ∨ m = .llbcSharp)
      (heval : EvalOp m Ω o (.sym σ .int) Ω')
      (hfresh : Ω'.FreshSym σ') :
      EvalRval m Ω (.unop .neg o) (.sym σ' .int) Ω'

  /-- `E-UnOp-Not-Symbolic` (`LLBC+` / `LLBC#`): `¬op` on symbolic boolean `σ : bool`. -/
  | unOpNotSym {Ω Ω' : State} {o : Operand} {σ σ' : SymId}
      (hm : m = .llbcPlus ∨ m = .llbcSharp)
      (heval : EvalOp m Ω o (.sym σ .bool) Ω')
      (hfresh : Ω'.FreshSym σ') :
      EvalRval m Ω (.unop .not o) (.sym σ' .bool) Ω'

  /-- `E-BinOp-Arith-Symbolic` (`LLBC+` / `LLBC#`): `op₀ bop op₁` for `bop ∈ {+, -, ×}`
      when at least one operand is a symbolic integer. -/
  | binOpArithSym {Ω₀ Ω₁ Ω₂ : State} {bop : BinOp} {o₀ o₁ : Operand} {v₀ v₁ : Val} {σ' : SymId}
      (hm : m = .llbcPlus ∨ m = .llbcSharp)
      (hbop : bop = .add ∨ bop = .sub ∨ bop = .mul)
      (heval₀ : EvalOp m Ω₀ o₀ v₀ Ω₁)
      (heval₁ : EvalOp m Ω₁ o₁ v₁ Ω₂)
      (hv₀ : v₀.isIntOrSymInt = Bool.true)
      (hv₁ : v₁.isIntOrSymInt = Bool.true)
      (hsym : v₀.isConcrete = Bool.false ∨ v₁.isConcrete = Bool.false)
      (hfresh : Ω₂.FreshSym σ') :
      EvalRval m Ω₀ (.binop bop o₀ o₁) (.sym σ' .int) Ω₂

  /-- `E-BinOp-Cmp-Symbolic` (`LLBC+` / `LLBC#`): `op₀ bop op₁` for `bop ∈ {≤, =}`
      when at least one operand is a symbolic integer. -/
  | binOpCmpSym {Ω₀ Ω₁ Ω₂ : State} {bop : BinOp} {o₀ o₁ : Operand} {v₀ v₁ : Val} {σ' : SymId}
      (hm : m = .llbcPlus ∨ m = .llbcSharp)
      (hbop : bop = .le ∨ bop = .eq)
      (heval₀ : EvalOp m Ω₀ o₀ v₀ Ω₁)
      (heval₁ : EvalOp m Ω₁ o₁ v₁ Ω₂)
      (hv₀ : v₀.isIntOrSymInt = Bool.true)
      (hv₁ : v₁.isIntOrSymInt = Bool.true)
      (hsym : v₀.isConcrete = Bool.false ∨ v₁.isConcrete = Bool.false)
      (hfresh : Ω₂.FreshSym σ') :
      EvalRval m Ω₀ (.binop bop o₀ o₁) (.sym σ' .bool) Ω₂

/-! ## State Reorganization Rules (Figure 4 of `pdf/rules.pdf` & Figure 36 of arXiv:2404.02680) -/

/-- Helper for `Reorg-End-Abstraction` (Figure 36):
    releases all borrows in an ended region abstraction `A` into fresh anonymous variables
    (with fresh symbolic values inside mutable borrows) and drops plain values.
    Fails if `A` still contains any active loans (`loan^m` or `loan^s`). -/
inductive ReleaseAbsVals : State → List Val → State → Prop where
  | nil (Ω : State) :
      ReleaseAbsVals Ω [] Ω
  | plain {Ω Ω' : State} {v : Val} {vs : List Val}
      (hplain : v.hasNoLoansOrBorrows = Bool.true)
      (hrest : ReleaseAbsVals Ω vs Ω') :
      ReleaseAbsVals Ω (v :: vs) Ω'
  | sharedBorrow {Ω Ω' : State} {ℓ : Loan} {vs : List Val} {u : Unnamed}
      (hfresh : Ω (.unnamed u) = none)
      (hrest : ReleaseAbsVals (Ω.set (.unnamed u) (.borrowShr ℓ)) vs Ω') :
      ReleaseAbsVals Ω (.borrowShr ℓ :: vs) Ω'
  | mutBorrow {Ω Ω' : State} {ℓ : Loan} {v' : Val} {vs : List Val} {u : Unnamed} {σ : SymId} {τ : Ty}
      (hfreshAnon : Ω (.unnamed u) = none)
      (hfreshSym : Ω.FreshSym σ)
      (hrest : ReleaseAbsVals (Ω.set (.unnamed u) (.borrowMut ℓ (.sym σ τ))) vs Ω')
      (hsize : v'.sizeof = τ.sizeof := by rfl)
      (hty : v'.ty = τ := by first | rfl | assumption)
      (hv' : v'.isPlainOrIgnored = Bool.true := by rfl) :
      ReleaseAbsVals Ω (.borrowMut ℓ v' :: vs) Ω'

/-- Mode-indexed state reorganization `Ω ↪_m Ω'`
    (Figure 4 of `pdf/rules.pdf` and Figure 36 of arXiv:2404.02680). -/
inductive Reorg (m : SymMode) : State → State → Prop where
  /-- `LLBC#-Reorg-End-MutBorrow` (Figure 36):
      `Ω[loan^m ℓ, borrow^m ℓ v] ↪ Ω[v, ⊥]` when the borrow hole is not inside a borrowed value
      or a region abstraction, and `loan^{s,m}, borrow^r ∉ v`. -/
  | endMutBorrow {Ω Ω₁ Ω' : State} {h_loan h_borrow : Hole} {ℓ : Loan} {τ : Ty} {v : Val}
      (hloan : Ω.lookup h_loan = some (.loanMut ℓ τ))
      (hbor : Ω.lookup h_borrow = some (.borrowMut ℓ v))
      (hnotInBor : h_borrow.insideBorrowedValue = Bool.false)
      (hnotInAbs : h_borrow.insideAbs = Bool.false)
      (hvalid : v.canEndMutBor = Bool.true)
      (hupd₁ : Ω.update h_borrow .bot = some Ω₁)
      (hupd₂ : Ω₁.update h_loan v = some Ω')
      (hsize : v.sizeof = τ.sizeof := by rfl)
      (hplain_abs : h_loan.insideAbs = Bool.true → v.hasPlainTy τ = Bool.true := by decide)
      (huniq : h_loan.UniqueAbsIn Ω := by first | trivial | decide) :
      Reorg m Ω Ω'

  /-- `LLBC#-Reorg-End-SharedReservedBorrow` (Figure 36):
      `Ω[v] ↪ Ω[⊥]` when `v = borrow^{s,r} ℓ`, its hole is not inside a borrowed value
      or a region abstraction, and `loan^s ℓ v' ∈ Ω`. -/
  | endSharedReservedBorrow {Ω Ω' : State} {h h_loan : Hole} {ℓ : Loan} {v v' : Val}
      (hlook : Ω.lookup h = some v)
      (hv : v = .borrowShr ℓ ∨ v = .borrowRes ℓ)
      (hnotInBor : h.insideBorrowedValue = Bool.false)
      (hnotInAbs : h.insideAbs = Bool.false)
      (hloan : Ω.lookup h_loan = some (.loanShr ℓ v'))
      (hupd : Ω.update h .bot = some Ω') :
      Reorg m Ω Ω'

  /-- `Reorg-End-SharedLoan` (Figure 4 & Figure 36):
      `Ω[loan^s ℓ v] ↪ Ω[v]` when `borrow^{s,r} ℓ ∉ Ω`.
      Note that shared loans inside region abstractions (`h.insideAbs = true`) can also be ended
      once no corresponding `borrow^{s,r} ℓ` remain in `Ω` (Section 4.1 & Figure 36 of arXiv:2404.02680). -/
  | endSharedLoan {Ω Ω' : State} {h : Hole} {ℓ : Loan} {v : Val}
      (hlook : Ω.lookup h = some (.loanShr ℓ v))
      (hnoBor : ¬ Ω.containsBorrowShrRes ℓ)
      (hupd : Ω.update h v = some Ω')
      (hfres_abs : h.insideAbs = Bool.true → Ω'.FreshLoan ℓ := by intro h; cases h)
      (huniq : h.UniqueAbsIn Ω := by first | trivial | decide) :
      Reorg m Ω Ω'

  /-- `Reorg-Activate-Reserved` (Figure 4):
      `Ω[loan^s ℓ v, borrow^r ℓ] ↪ Ω[loan^m ℓ, borrow^m ℓ v]`. -/
  | activateReserved {Ω Ω₁ Ω₂ Ω₃ Ω' : State} {h_loan h_borrow : Hole} {ℓ : Loan} {τ : Ty} {v : Val}
      (hloan : Ω.lookup h_loan = some (.loanShr ℓ v))
      (hbor : Ω.lookup h_borrow = some (.borrowRes ℓ))
      (hloanNotAbs : h_loan.insideAbs = Bool.false)
      (hborNotAbs : h_borrow.insideAbs = Bool.false)
      (hvalid : v.canEndMutBor = Bool.true)
      (hnotInShr : h_loan.insideSharedValue = Bool.false)
      (hclear₁ : Ω.update h_borrow .bot = some Ω₁)
      (hclear₂ : Ω₁.update h_loan v = some Ω₂)
      (hnoLoan : Ω₂.FreshLoan ℓ)
      (hupd₁ : Ω.update h_borrow (.borrowMut ℓ v) = some Ω₃)
      (hupd₂ : Ω₃.update h_loan (.loanMut ℓ τ) = some Ω')
      (hsize : v.sizeof = τ.sizeof := by rfl) :
      Reorg m Ω Ω'

  /-- `Reorg-SymbolicPair` (Figure 36):
      `Ω[σ : (τ₀, τ₁)] ↪ Ω[(σ₀ : τ₀, σ₁ : τ₁)]` for fresh `σ₀, σ₁`. -/
  | expandPair {Ω Ω' : State} {h : Hole} {σ σ₀ σ₁ : SymId} {τ₀ τ₁ : Ty}
      (hm : m = .llbcPlus ∨ m = .llbcSharp)
      (hlook : Ω.lookup h = some (.sym σ (.pair τ₀ τ₁)))
      (hfresh₀ : Ω.FreshSym σ₀)
      (hfresh₁ : Ω.FreshSym σ₁)
      (hne : σ₀ ≠ σ₁)
      (hupd : Ω.update h (.pair (.sym σ₀ τ₀) (.sym σ₁ τ₁)) = some Ω')
      (huniq : h.UniqueAbsIn Ω := by first | trivial | decide) :
      Reorg m Ω Ω'

  /-- `Reorg-End-Abstraction` (Figure 36):
      `Ω, A { \vec{v}, \vec{borrow^s ℓ}, \vec{borrow^m ℓ' (v' : τ)} }
        ↪ Ω, \vec{_ ↦ borrow^s ℓ}, \vec{_ ↦ borrow^m ℓ' (σ : τ)}`
      when `no borrows, loans ∈ \vec{v}`, and `\vec{σ}` are fresh. -/
  | endAbstraction {Ω Ω' : State} {A : RegionAbs}
      (hm : m = .llbcPlus ∨ m = .llbcSharp)
      (hA : Ω.findAbs? A.absId = some A)
      (hrel : ReleaseAbsVals (Ω.removeAbs A.absId) A.vals Ω')
      (huniq : Ω.UniqueAbsAt A.absId := by first | trivial | decide) :
      Reorg m Ω Ω'

  /-- `Reorg-Seq`: transitive composition of reorganizations. -/
  | seq {Ω₀ Ω₁ Ω₂ : State}
      (h₁ : Reorg m Ω₀ Ω₁)
      (h₂ : Reorg m Ω₁ Ω₂) :
      Reorg m Ω₀ Ω₂

  /-- `Reorg-None`: reflexive reorganization. -/
  | none (Ω : State) :
      Reorg m Ω Ω

/-! ## Step-Indexed Statement Evaluation (`.llbc` and `.llbcPlus`) -/

/-- Helper for `E-Match`: after stripping any outer `loan^s` wrappers,
    `v` is `Left v'` (selecting `s₀`) or `Right v'` (selecting `s₁`). -/
def MatchBranch (v : Val) (s₀ s₁ s : Stmt) : Prop :=
  (∃ v' τ₁, v.stripLoans = .left v' τ₁ ∧ s = s₀) ∨
  (∃ v' τ₀, v.stripLoans = .right v' τ₀ ∧ s = s₁)

/-- Initialize callee frame variables (`retVar :: params ++ locals`) to `.bot` (`E-PushStack`). -/
inductive InitVars : State → List (Var × Ty) → State → Prop where
  | nil (Ω : State) :
      InitVars Ω [] Ω
  | cons {Ω Ω' : State} {x : Var} {τ : Ty} {xs : List (Var × Ty)}
      (hfresh : Ω (.var x) = none)
      (hrest : InitVars (Ω.set (.var x) (.bot τ)) xs Ω') :
      InitVars Ω ((x, τ) :: xs) Ω'

/-- Evaluate call arguments left-to-right and bind them to fresh callee parameters (`E-Step-Call`). -/
inductive PassArgs (m : SymMode) : State → List (Var × Ty) → List Operand → State → Prop where
  | nil (Ω : State) :
      PassArgs m Ω [] [] Ω
  | cons {Ω₀ Ω₁ Ω₂ : State} {x : Var} {τ : Ty} {xs : List (Var × Ty)} {op : Operand} {ops : List Operand} {v : Val}
      (hop : EvalOp m Ω₀ op v Ω₁)
      (hfresh : Ω₁ (.var x) = none)
      (hrest : PassArgs m (Ω₁.set (.var x) v) xs ops Ω₂)
      (hsize : v.sizeof = τ.sizeof := by rfl)
      (hdisj : ∀ op' ∈ ops, op'.mentionsVar x = Bool.false := by decide) :
      PassArgs m Ω₀ ((x, τ) :: xs) (op :: ops) Ω₂

/-- Drop callee local and parameter variables via `x_i := ⊥` and erase them from the frame (`E-PopStack`). -/
inductive DropVars (m : SymMode) : State → List (Var × Ty) → State → Prop where
  | nil (Ω : State) :
      DropVars m Ω [] Ω
  | cons {Ω₀ Ω₁ Ω₂ : State} {x : Var} {τ : Ty} {xs : List (Var × Ty)} {h : Hole} {v_p : Val} {u : Unnamed}
      (hres : ResolvePlace Ω₀ .mut (.var x τ) h)
      (hlook : Ω₀.lookup h = some v_p)
      (hoverwrite : v_p.canOverwriteInAssign = Bool.true)
      (hupd : Ω₀.update h (.bot τ) = some Ω₁)
      (hfresh : Ω₁ (.unnamed u) = none)
      (hrest : DropVars m ((Ω₁.set (.unnamed u) v_p).erase (.var x)) xs Ω₂)
      (hsize_p : v_p.sizeof = τ.sizeof := by rfl) :
      DropVars m Ω₀ ((x, τ) :: xs) Ω₂

/-- Move return value `v_ret` out of `retVar`, erase `retVar`, and assign `dest := v_ret` (`E-PopStack` + `E-Step-Call`). -/
inductive PopReturn (m : SymMode) : State → Var → Ty → Place → State → Prop where
  | mk {Ω₀ Ω₁ Ω₂ : State} {retVar : Var} {retTy : Ty} {dest : Place} {h : Hole} {v_ret v_p : Val} {u : Unnamed}
      (hmove : EvalOp m Ω₀ (.move (.var retVar retTy)) v_ret Ω₁)
      (hres : ResolvePlace (Ω₁.erase (.var retVar)) .mut dest h)
      (hlook : (Ω₁.erase (.var retVar)).lookup h = some v_p)
      (hoverwrite : v_p.canOverwriteInAssign = Bool.true)
      (hupd : (Ω₁.erase (.var retVar)).update h v_ret = some Ω₂)
      (hfresh : Ω₂ (.unnamed u) = none)
      (hsize_p : v_p.sizeof = dest.ty.sizeof := by rfl)
      (hsize_v : v_ret.sizeof = dest.ty.sizeof := by rfl) :
      PopReturn m Ω₀ retVar retTy dest (Ω₂.set (.unnamed u) v_p)

/-- Result of step-indexed evaluation: either a terminating `(r, Ω')` or divergence `∞` (`.div`). -/
inductive StepResult where
  | done (r : Outcome) (Ω : State)
  | div
  deriving Inhabited

/-- Mode-indexed, step-indexed statement evaluation `Ω ⊢_m s ⇝^n res` for `.llbc` and `.llbcPlus`
    in ambient program `prog`. -/
inductive StepEvalStmt (m : SymMode) (prog : Prog) : Nat → State → Stmt → StepResult → Prop where
  /-- `E-Step-Zero`: out of fuel produces `∞` (`.div`). -/
  | zero (Ω : State) (s : Stmt) :
      StepEvalStmt m prog 0 Ω s .div

  /-- `E-Step-Reorg`: reorganize state before statement evaluation. -/
  | reorg {n : Nat} {Ω₀ Ω₁ : State} {s : Stmt} {res : StepResult}
      (hreorg : Reorg m Ω₀ Ω₁)
      (heval : StepEvalStmt m prog (n + 1) Ω₁ s res) :
      StepEvalStmt m prog (n + 1) Ω₀ s res

  /-- `E-Step-Skip`: empty statement `∅`. -/
  | skip (n : Nat) (Ω : State) :
      StepEvalStmt m prog (n + 1) Ω .skip (.done .unit Ω)

  /-- `E-Step-Seq-Unit`: `s₀; s₁` when `s₀` finishes with `((), Ω₁)`. -/
  | seqUnit {n : Nat} {Ω₀ Ω₁ : State} {s₀ s₁ : Stmt} {res : StepResult}
      (heval₀ : StepEvalStmt m prog (n + 1) Ω₀ s₀ (.done .unit Ω₁))
      (heval₁ : StepEvalStmt m prog (n + 1) Ω₁ s₁ res) :
      StepEvalStmt m prog (n + 1) Ω₀ (.seq s₀ s₁) res

  /-- `E-Step-Seq-Propagate`: `s₀; s₁` when `s₀` produces non-unit outcome `r`. -/
  | seqPropagate {n : Nat} {Ω Ω' : State} {s₀ s₁ : Stmt} {r : Outcome}
      (hr : r ≠ .unit)
      (heval₀ : StepEvalStmt m prog (n + 1) Ω s₀ (.done r Ω')) :
      StepEvalStmt m prog (n + 1) Ω (.seq s₀ s₁) (.done r Ω')

  /-- `E-Step-Seq-Div`: `s₀; s₁` when `s₀` diverges (`∞`). -/
  | seqDiv {n : Nat} {Ω : State} {s₀ s₁ : Stmt}
      (heval₀ : StepEvalStmt m prog (n + 1) Ω s₀ .div) :
      StepEvalStmt m prog (n + 1) Ω (.seq s₀ s₁) .div

  /-- `E-Step-IfThenElse-T`. -/
  | ifTrue {n : Nat} {Ω Ω' : State} {op : Operand} {s₀ s₁ : Stmt} {res : StepResult}
      (hcond : EvalOp m Ω op .true Ω')
      (heval : StepEvalStmt m prog (n + 1) Ω' s₀ res) :
      StepEvalStmt m prog (n + 1) Ω (.ite op s₀ s₁) res

  /-- `E-Step-IfThenElse-F`. -/
  | ifFalse {n : Nat} {Ω Ω' : State} {op : Operand} {s₀ s₁ : Stmt} {res : StepResult}
      (hcond : EvalOp m Ω op .false Ω')
      (heval : StepEvalStmt m prog (n + 1) Ω' s₁ res) :
      StepEvalStmt m prog (n + 1) Ω (.ite op s₀ s₁) res

  /-- `E-Step-Match`. -/
  | matchSum {n : Nat} {Ω : State} {p : Place} {s₀ s₁ s : Stmt} {v : Val} {res : StepResult}
      (hread : ReadPlace Ω .imm p v)
      (hbranch : MatchBranch v s₀ s₁ s)
      (heval : StepEvalStmt m prog (n + 1) Ω s res) :
      StepEvalStmt m prog (n + 1) Ω (.matchSum p s₀ s₁) res

  /-- `E-Step-Output`. -/
  | output {n : Nat} {Ω : State} {p : Place} {v v' : Val}
      (hread : ReadPlace Ω .imm p v)
      (hcopy : CopyVal m Ω v v') :
      StepEvalStmt m prog (n + 1) Ω (.output p) (.done .unit Ω)

  /-- `E-Step-Assign` (Figures 7 & 16 of arXiv:2404.02680):
      evaluates rvalue `rv` to `(v, Ω')`, resolves place `p` to hole `h` in `Ω'`, overwrites `h` with `v`,
      and saves the overwritten value `v_p` in fresh anonymous variable `_u`.
      In concrete `LLBC` (`m = .llbc`), operands have already had their loans/borrows cleared by `EvalRval`
      and `v_p.canOverwriteInAssign` requires `v_p` to have no active loans (`v_p.canTakeMutBor = true`).
      In `LLBC+` and symbolic evaluation, moving `v_p` to `_u` allows ending any outstanding loans/borrows
      via subsequent reorganizations before `_u` is dropped. -/
  | assign {n : Nat} {Ω Ω' Ω'' : State} {p : Place} {rv : Rval} {h : Hole} {v v_p : Val} {u : Unnamed}
      (hrv : EvalRval m Ω rv v Ω')
      (hres : ResolvePlace Ω' .mut p h)
      (hlook : Ω'.lookup h = some v_p)
      (hoverwrite : v_p.canOverwriteInAssign = Bool.true)
      (hupd : Ω'.update h v = some Ω'')
      (hfresh : Ω'' (.unnamed u) = none)
      (hsize_p : v_p.sizeof = p.ty.sizeof := by rfl)
      (hsize_v : v.sizeof = p.ty.sizeof := by rfl) :
      StepEvalStmt m prog (n + 1) Ω (.assign p rv) (.done .unit (Ω''.set (.unnamed u) v_p))

  /-- `E-Step-Return`. -/
  | ret (n : Nat) (Ω : State) :
      StepEvalStmt m prog (n + 1) Ω .ret (.done .ret Ω)

  /-- `E-Step-Panic`: explicit panic / abort statement `panic` (Figures 2 & 7 of arXiv:2404.02680). -/
  | panic (n : Nat) (Ω : State) :
      StepEvalStmt m prog (n + 1) Ω .panic (.done .panic Ω)

  /-- `E-Step-Break`. -/
  | brk (n : Nat) (Ω : State) (i : Nat) :
      StepEvalStmt m prog (n + 1) Ω (.brk i) (.done (.brk i) Ω)

  /-- `E-Step-Continue`. -/
  | cont (n : Nat) (Ω : State) (i : Nat) :
      StepEvalStmt m prog (n + 1) Ω (.cont i) (.done (.cont i) Ω)

  /-- `E-Step-Loop-Break-Inner`. -/
  | loopBreakInner {n : Nat} {Ω Ω' : State} {s : Stmt}
      (heval : StepEvalStmt m prog (n + 1) Ω s (.done (.brk 0) Ω')) :
      StepEvalStmt m prog (n + 1) Ω (.loop s) (.done .unit Ω')

  /-- `E-Step-Loop-Break-Outer`. -/
  | loopBreakOuter {n : Nat} {Ω Ω' : State} {s : Stmt} {i : Nat}
      (heval : StepEvalStmt m prog (n + 1) Ω s (.done (.brk (i + 1)) Ω')) :
      StepEvalStmt m prog (n + 1) Ω (.loop s) (.done (.brk i) Ω')

  /-- `E-Step-Loop-Continue-Inner`: decrements step index from `n + 1` to `n` on loop re-entry. -/
  | loopContinueInner {n : Nat} {Ω Ω' : State} {s : Stmt} {res : StepResult}
      (heval₁ : StepEvalStmt m prog (n + 1) Ω s (.done (.cont 0) Ω'))
      (heval₂ : StepEvalStmt m prog n Ω' (.loop s) res) :
      StepEvalStmt m prog (n + 1) Ω (.loop s) res

  /-- `E-Step-Loop-Continue-Outer`. -/
  | loopContinueOuter {n : Nat} {Ω Ω' : State} {s : Stmt} {i : Nat}
      (heval : StepEvalStmt m prog (n + 1) Ω s (.done (.cont (i + 1)) Ω')) :
      StepEvalStmt m prog (n + 1) Ω (.loop s) (.done (.cont i) Ω')

  /-- `E-Step-Loop-Panic`. -/
  | loopPanic {n : Nat} {Ω Ω' : State} {s : Stmt}
      (heval : StepEvalStmt m prog (n + 1) Ω s (.done .panic Ω')) :
      StepEvalStmt m prog (n + 1) Ω (.loop s) (.done .panic Ω')

  /-- `E-Step-Loop-Return`. -/
  | loopReturn {n : Nat} {Ω Ω' : State} {s : Stmt}
      (heval : StepEvalStmt m prog (n + 1) Ω s (.done .ret Ω')) :
      StepEvalStmt m prog (n + 1) Ω (.loop s) (.done .ret Ω')

  /-- `E-Step-Loop-Div`: loop body diverges. -/
  | loopDiv {n : Nat} {Ω : State} {s : Stmt}
      (heval : StepEvalStmt m prog (n + 1) Ω s .div) :
      StepEvalStmt m prog (n + 1) Ω (.loop s) .div

  /-- `E-Step-Call` (return case). -/
  | callRet {n : Nat} {Ω₀ Ω₁ Ω₂ Ω₃ Ω₄ Ω₅ : State}
      {dest : Place} {fnName : FunName} {args : List Operand} {fd : FunDecl}
      (hfd : prog.findFun? fnName = some fd)
      (hargs : PassArgs m Ω₀ (fd.shiftVars Ω₀.freshVarShift).params args Ω₁)
      (hinit : InitVars Ω₁ (((fd.shiftVars Ω₀.freshVarShift).retVar, (fd.shiftVars Ω₀.freshVarShift).retTy) ::
        (fd.shiftVars Ω₀.freshVarShift).locals) Ω₂)
      (hbody : StepEvalStmt m prog n Ω₂ (fd.shiftVars Ω₀.freshVarShift).body (.done .ret Ω₃))
      (hdrop : DropVars m Ω₃ ((fd.shiftVars Ω₀.freshVarShift).params ++ (fd.shiftVars Ω₀.freshVarShift).locals) Ω₄)
      (hpop : PopReturn m Ω₄ (fd.shiftVars Ω₀.freshVarShift).retVar (fd.shiftVars Ω₀.freshVarShift).retTy dest Ω₅) :
      StepEvalStmt m prog (n + 1) Ω₀ (.call dest fnName args) (.done .unit Ω₅)

  /-- `E-Step-Call` (panic case). -/
  | callPanic {n : Nat} {Ω₀ Ω₁ Ω₂ Ω₃ : State}
      {dest : Place} {fnName : FunName} {args : List Operand} {fd : FunDecl}
      (hfd : prog.findFun? fnName = some fd)
      (hargs : PassArgs m Ω₀ (fd.shiftVars Ω₀.freshVarShift).params args Ω₁)
      (hinit : InitVars Ω₁ (((fd.shiftVars Ω₀.freshVarShift).retVar, (fd.shiftVars Ω₀.freshVarShift).retTy) ::
        (fd.shiftVars Ω₀.freshVarShift).locals) Ω₂)
      (hbody : StepEvalStmt m prog n Ω₂ (fd.shiftVars Ω₀.freshVarShift).body (.done .panic Ω₃)) :
      StepEvalStmt m prog (n + 1) Ω₀ (.call dest fnName args) (.done .panic Ω₃)

  /-- `E-Step-Call` (divergence case). -/
  | callDiv {n : Nat} {Ω₀ Ω₁ Ω₂ : State}
      {dest : Place} {fnName : FunName} {args : List Operand} {fd : FunDecl}
      (hfd : prog.findFun? fnName = some fd)
      (hargs : PassArgs m Ω₀ (fd.shiftVars Ω₀.freshVarShift).params args Ω₁)
      (hinit : InitVars Ω₁ (((fd.shiftVars Ω₀.freshVarShift).retVar, (fd.shiftVars Ω₀.freshVarShift).retTy) ::
        (fd.shiftVars Ω₀.freshVarShift).locals) Ω₂)
      (hbody : StepEvalStmt m prog n Ω₂ (fd.shiftVars Ω₀.freshVarShift).body .div) :
      StepEvalStmt m prog (n + 1) Ω₀ (.call dest fnName args) .div

/-- A statement diverges from `Ω` in mode `m` (`Ω ⊢_m s ⇝ ∞`) if it runs out of fuel for every step index `n`. -/
def Diverges (m : SymMode) (prog : Prog) (Ω : State) (s : Stmt) : Prop :=
  ∀ n, StepEvalStmt m prog n Ω s .div

/-- Terminating step-indexed evaluations are monotone in the step index `n`. -/
theorem StepEvalStmt.mono_done {m : SymMode} {prog : Prog} {n : Nat} {Ω Ω' : State} {s : Stmt} {r : Outcome}
    (h : StepEvalStmt m prog n Ω s (.done r Ω')) {k : Nat} (hle : n ≤ k) :
    StepEvalStmt m prog k Ω s (.done r Ω') := by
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
  | assign hrv hres' hlook hoverwrite hupd hfresh hsize_p hsize_v =>
    cases hres
    obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
    exact .assign hrv hres' hlook hoverwrite hupd hfresh hsize_p hsize_v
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
  | callRet hfd hargs hinit hbody hdrop hpop ih =>
    cases hres
    obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
    exact .callRet hfd hargs hinit (ih (by omega) rfl) hdrop hpop
  | callPanic hfd hargs hinit hbody ih =>
    cases hres
    obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
    exact .callPanic hfd hargs hinit (ih (by omega) rfl)
  | callDiv => cases hres

/-- Non-diverging step-indexed evaluations in mode `m` (all results `res ≠ .div`, covering
    outcomes `.unit`, `.ret`, `.panic`, `.brk i`, and `.cont i`) are upwards monotone in `n`. -/
theorem StepEvalStmt.mono_of_ne_div {m : SymMode} {prog : Prog} {n : Nat} {Ω : State} {s : Stmt} {res : StepResult}
    (h : StepEvalStmt m prog n Ω s res) (hne : res ≠ .div) {k : Nat} (hle : n ≤ k) :
    StepEvalStmt m prog k Ω s res := by
  cases res with
  | div => exact False.elim (hne rfl)
  | done r Ω' => exact h.mono_done hle

/-! ## Signature Projections, Symbolic Multi-Path Evaluation, and `BorrowChecks` (`LLBC#`, Figures 9, 10, 36, 41–44) -/

/-- Whether loan identifier `ℓ` appears in any value of `A ρ` for any region `ρ`. -/
def AbsMap.containsLoan (A : RegionVar → List Val) (ℓ : Loan) : Prop :=
  ∃ ρ, ∃ w ∈ A ρ, w.containsLoan ℓ = Bool.true

/-- Whether symbolic value `σ` appears in any value of `A ρ` for any region `ρ`. -/
def AbsMap.containsSym (A : RegionVar → List Val) (σ : SymId) : Prop :=
  ∃ ρ, ∃ w ∈ A ρ, w.containsSym σ = Bool.true

/-- Disjointness of generated symbolic value IDs and loan IDs between two `ProjOutput` derivations. -/
def DisjProjOutput (v₀ : Val) (A₀ : RegionVar → List Val)
    (v₁ : Val) (A₁ : RegionVar → List Val) : Prop :=
  (∀ σ, (v₀.containsSym σ = Bool.true ∨ AbsMap.containsSym A₀ σ) →
    v₁.containsSym σ = Bool.false ∧ ¬ AbsMap.containsSym A₁ σ) ∧
  (∀ ℓ, (v₀.containsLoan ℓ = Bool.true ∨ AbsMap.containsLoan A₀ ℓ) →
    v₁.containsLoan ℓ = Bool.false ∧ ¬ AbsMap.containsLoan A₁ ℓ)

/-- Disjointness of generated symbolic value IDs and loan IDs between a head `ProjOutput`
    and a tail `ProjOutputList`. -/
def DisjProjOutputList (v₀ : Val) (A₀ : RegionVar → List Val)
    (vs₁ : List Val) (A₁ : RegionVar → List Val) : Prop :=
  (∀ σ, (v₀.containsSym σ = Bool.true ∨ AbsMap.containsSym A₀ σ) →
    (vs₁.any (fun v => v.containsSym σ)) = Bool.false ∧ ¬ AbsMap.containsSym A₁ σ) ∧
  (∀ ℓ, (v₀.containsLoan ℓ = Bool.true ∨ AbsMap.containsLoan A₀ ℓ) →
    (vs₁.any (fun v => v.containsLoan ℓ)) = Bool.false ∧ ¬ AbsMap.containsLoan A₁ ℓ)

/-- Disjointness of generated loan IDs between two region-abstraction maps `A₀` and `A₁`. -/
def DisjAbsLoan (A₀ A₁ : RegionVar → List Val) : Prop :=
  ∀ ℓ, AbsMap.containsLoan A₀ ℓ → ¬ AbsMap.containsLoan A₁ ℓ

/-- Project input borrows for region `ρ` (`proj_input ρ (v : τ) = v'`, Figure 41). -/
inductive ProjInput (ρ : RegionVar) : Val → Ty → Val → Prop where
  /-- `ProjInput-Ignore`: `ρ ∉ τ` implies `proj_input ρ (v : τ) = _`. -/
  | ignore {v : Val} {τ : Ty}
      (hnoReg : τ.containsRegion ρ = Bool.false) :
      ProjInput ρ v τ (.ignored τ)

  /-- `ProjInput-Pair`: `proj_input ρ (v₀, v₁) = (v'₀, v'₁)`. -/
  | pair {v₀ v₁ v'₀ v'₁ : Val} {τ₀ τ₁ : Ty}
      (h₀ : ProjInput ρ v₀ τ₀ v'₀)
      (h₁ : ProjInput ρ v₁ τ₁ v'₁) :
      ProjInput ρ (.pair v₀ v₁) (.pair τ₀ τ₁) (.pair v'₀ v'₁)

  /-- `ProjInput-Shared`: `no borrows ∈ τ` implies `proj_input ρ (borrow^s ℓ : &^ρ τ) = borrow^s ℓ`. -/
  | shared {ℓ : Loan} {τ : Ty}
      (hnoBor : τ.hasBorrows = Bool.false) :
      ProjInput ρ (.borrowShr ℓ) (.ref ρ τ) (.borrowShr ℓ)

  /-- `ProjInput-Mut`: `no borrows ∈ v` implies `proj_input ρ (borrow^m ℓ v : &^ρ mut τ) = borrow^m ℓ _`. -/
  | mut {ℓ : Loan} {v : Val} {τ : Ty}
      (hnoBor : v.hasNoBorrows = Bool.true) :
      ProjInput ρ (.borrowMut ℓ v) (.refMut ρ τ) (.borrowMut ℓ (.ignored τ))

/-- Project input borrows across a list of `(v_i, τ_i)` pairs for region `ρ`. -/
inductive ProjInputs (ρ : RegionVar) : List Val → List Ty → List Val → Prop where
  | nil :
      ProjInputs ρ [] [] []
  | cons {v v' : Val} {vs vs' : List Val} {τ : Ty} {τs : List Ty}
      (hhead : ProjInput ρ v τ v')
      (htail : ProjInputs ρ vs τs vs') :
      ProjInputs ρ (v :: vs) (τ :: τs) (v' :: vs')

/-- Flatten a `ProjInput` result value into the list of active borrow values it contributes
    to a region abstraction (dropping `.ignored` and flattening `.pair`). -/
def Val.flattenProjInput : Val → List Val
  | .ignored _ => []
  | .pair v₀ v₁ => v₀.flattenProjInput ++ v₁.flattenProjInput
  | v => [v]

/-- Typing invariant on a call-site argument value `v` with respect to parameter type `τ`
    and signature regions `regions` in state `Ω` (Figures 41–44 & Lemma D.6 of arXiv:2404.02680). -/
inductive WellTypedArg (Ω : State) (regions : List RegionVar) : Val → Ty → Prop where
  /-- Plain value argument for a borrow-free type `τ`. -/
  | symbolic {v : Val} {τ : Ty}
      (hnoBor : τ.hasBorrows = Bool.false)
      (hplain : v.isPlainVal = Bool.true)
      (hsize : v.sizeof = τ.sizeof := by rfl)
      (hty : v.ty = τ := by first | rfl | assumption) :
      WellTypedArg Ω regions v τ

  /-- Pair argument `(v₀, v₁)` for `(τ₀, τ₁)`. -/
  | pair {v₀ v₁ : Val} {τ₀ τ₁ : Ty}
      (h₀ : WellTypedArg Ω regions v₀ τ₀)
      (h₁ : WellTypedArg Ω regions v₁ τ₁) :
      WellTypedArg Ω regions (.pair v₀ v₁) (.pair τ₀ τ₁)

  /-- Shared borrow argument `borrow^s ℓ` for `&^ρ τ`, backed by a plain shared loan in `Ω`. -/
  | shared {ℓ : Loan} {ρ : RegionVar} {τ : Ty} {h_loan : Hole} {v_shr : Val}
      (hmem : ρ ∈ regions)
      (hnoBor : τ.hasBorrows = Bool.false)
      (hloan : Ω.lookup h_loan = some (.loanShr ℓ v_shr))
      (hplain : v_shr.isPlainVal = Bool.true)
      (hsize : v_shr.sizeof = τ.sizeof := by rfl)
      (hty : v_shr.ty = τ := by first | rfl | assumption) :
      WellTypedArg Ω regions (.borrowShr ℓ) (.ref ρ τ)

  /-- Mutable borrow argument `borrow^m ℓ v₀` for `&^ρ mut τ` with plain inner value `v₀`. -/
  | mut {ℓ : Loan} {v₀ : Val} {ρ : RegionVar} {τ : Ty}
      (hmem : ρ ∈ regions)
      (hnoBor : τ.hasBorrows = Bool.false)
      (hplain : v₀.isPlainVal = Bool.true)
      (hsize : v₀.sizeof = τ.sizeof := by rfl)
      (hty : v₀.ty = τ := by first | rfl | assumption) :
      WellTypedArg Ω regions (.borrowMut ℓ v₀) (.refMut ρ τ)

theorem WellTypedArg.sizeof_eq {Ω : State} {regions : List RegionVar} {v : Val} {τ : Ty}
    (h : WellTypedArg Ω regions v τ) : v.sizeof = τ.sizeof := by
  induction h with
  | symbolic _ _ hsize _ => exact hsize
  | pair _ _ ih₀ ih₁ => simp [Val.sizeof, Ty.sizeof, ih₀, ih₁]
  | shared => rfl
  | «mut» => rfl

/-- Generate output value and region-abstraction loans for a return/input type `τ`
    (`proj_output \vec{ρ} τ = (v, A(ρ))`, Figure 42). -/
inductive ProjOutput (Ω : State) : Ty → Val → (RegionVar → List Val) → Prop where
  /-- `ProjOutput-Symbolic`: `no borrows ∈ τ` and `σ` fresh implies `proj_output τ = (σ : τ, ∅)`. -/
  | symbolic {τ : Ty} {σ : SymId}
      (hnoBor : τ.hasBorrows = Bool.false)
      (hfresh : Ω.FreshSym σ) :
      ProjOutput Ω τ (.sym σ τ) (fun _ => [])

  /-- `ProjOutput-Pair`: combines `proj_output` of `τ₀` and `τ₁` with disjoint fresh IDs. -/
  | pair {τ₀ τ₁ : Ty} {v₀ v₁ : Val} {A₀ A₁ : RegionVar → List Val}
      (h₀ : ProjOutput Ω τ₀ v₀ A₀)
      (h₁ : ProjOutput Ω τ₁ v₁ A₁)
      (hdisj : DisjProjOutput v₀ A₀ v₁ A₁) :
      ProjOutput Ω (.pair τ₀ τ₁) (.pair v₀ v₁) (fun ρ => A₀ ρ ++ A₁ ρ)

  /-- `ProjOutput-Shared`: `no borrows ∈ τ` and `σ, ℓ` fresh implies
      `proj_output (&^ρ τ) = (borrow^s ℓ, {ρ ↦ [loan^s ℓ (σ : τ)]})`. -/
  | shared {ρ : RegionVar} {τ : Ty} {σ : SymId} {ℓ : Loan}
      (hnoBor : τ.hasBorrows = Bool.false)
      (hfreshSym : Ω.FreshSym σ)
      (hfreshLoan : Ω.FreshLoan ℓ) :
      ProjOutput Ω (.ref ρ τ) (.borrowShr ℓ)
        (fun ρ' => if ρ' == ρ then [.loanShr ℓ (.sym σ τ)] else [])

  /-- `ProjOutput-Mut`: `no borrows ∈ τ` and `σ, ℓ` fresh implies
      `proj_output (&^ρ mut τ) = (borrow^m ℓ (σ : τ), {ρ ↦ [loan^m ℓ]})`. -/
  | mut {ρ : RegionVar} {τ : Ty} {σ : SymId} {ℓ : Loan}
      (hnoBor : τ.hasBorrows = Bool.false)
      (hfreshSym : Ω.FreshSym σ)
      (hfreshLoan : Ω.FreshLoan ℓ) :
      ProjOutput Ω (.refMut ρ τ) (.borrowMut ℓ (.sym σ τ))
        (fun ρ' => if ρ' == ρ then [.loanMut ℓ τ] else [])

/-- Generate symbolic parameter values and input abstractions across a list of parameter types
    (`\vec{τ_i}`, Figure 44), ensuring pairwise disjoint symbolic value IDs and loan IDs. -/
inductive ProjOutputList (Ω : State) : List Ty → List Val → (RegionVar → List Val) → Prop where
  | nil :
      ProjOutputList Ω [] [] (fun _ => [])
  | cons {τ : Ty} {τs : List Ty} {v : Val} {vs : List Val} {A_head A_tail : RegionVar → List Val}
      (hhead : ProjOutput Ω τ v A_head)
      (htail : ProjOutputList Ω τs vs A_tail)
      (hdisj : DisjProjOutputList v A_head vs A_tail) :
      ProjOutputList Ω (τ :: τs) (v :: vs) (fun ρ => A_head ρ ++ A_tail ρ)

/-- Generate external borrows for function state initialization (`init_extern \vec{ρ} τ = A(ρ)`, Figure 43). -/
inductive InitExtern (Ω : State) : Ty → (RegionVar → List Val) → Prop where
  /-- `InitExtern-Symbolic`: `no borrows ∈ τ` implies `init_extern τ = ∅`. -/
  | symbolic {τ : Ty}
      (hnoBor : τ.hasBorrows = Bool.false) :
      InitExtern Ω τ (fun _ => [])

  /-- `InitExtern-Pair`: combines `init_extern` of `τ₀` and `τ₁` with disjoint loan IDs. -/
  | pair {τ₀ τ₁ : Ty} {A₀ A₁ : RegionVar → List Val}
      (h₀ : InitExtern Ω τ₀ A₀)
      (h₁ : InitExtern Ω τ₁ A₁)
      (hdisj : DisjAbsLoan A₀ A₁) :
      InitExtern Ω (.pair τ₀ τ₁) (fun ρ => A₀ ρ ++ A₁ ρ)

  /-- `InitExtern-Shared`: `no borrows ∈ τ` and `ℓ` fresh implies
      `init_extern (&^ρ τ) = {ρ ↦ [borrow^s ℓ]}`. -/
  | shared {ρ : RegionVar} {τ : Ty} {ℓ : Loan}
      (hnoBor : τ.hasBorrows = Bool.false)
      (hfreshLoan : Ω.FreshLoan ℓ) :
      InitExtern Ω (.ref ρ τ) (fun ρ' => if ρ' == ρ then [.borrowShr ℓ] else [])

  /-- `InitExtern-Mut`: `no borrows ∈ τ` and `ℓ` fresh implies
      `init_extern (&^ρ mut τ) = {ρ ↦ [borrow^m ℓ _]}`. -/
  | mut {ρ : RegionVar} {τ : Ty} {ℓ : Loan}
      (hnoBor : τ.hasBorrows = Bool.false)
      (hfreshLoan : Ω.FreshLoan ℓ) :
      InitExtern Ω (.refMut ρ τ) (fun ρ' => if ρ' == ρ then [.borrowMut ℓ (.ignored τ)] else [])

/-- Generate external borrow abstractions across a list of parameter types (`\vec{τ_i}`, Figure 44),
    ensuring pairwise disjoint loan IDs across parameters. -/
inductive InitExternList (Ω : State) : List Ty → (RegionVar → List Val) → Prop where
  | nil :
      InitExternList Ω [] (fun _ => [])
  | cons {τ : Ty} {τs : List Ty} {A_head A_tail : RegionVar → List Val}
      (hhead : InitExtern Ω τ A_head)
      (htail : InitExternList Ω τs A_tail)
      (hdisj : DisjAbsLoan A_head A_tail) :
      InitExternList Ω (τ :: τs) (fun ρ => A_head ρ ++ A_tail ρ)

/-- In any `ProjOutput` derivation, the loans appearing in `A_out` are identical to those in `v_out`. -/
theorem ProjOutput.containsLoan_abs_iff {Ω : State} {τ : Ty} {v_out : Val} {A_out : RegionVar → List Val}
    (hproj : ProjOutput Ω τ v_out A_out) (ℓ : Loan) :
    AbsMap.containsLoan A_out ℓ ↔ v_out.containsLoan ℓ = Bool.true := by
  induction hproj with
  | symbolic _ _ =>
    simp [AbsMap.containsLoan, Val.containsLoan]
  | pair _ _ _ ih₀ ih₁ =>
    simp only [Val.containsLoan, Bool.or_eq_true, ← ih₀, ← ih₁]
    constructor
    · rintro ⟨ρ, w, hw, hcon⟩
      rcases List.mem_append.mp hw with hw₀ | hw₁
      · exact Or.inl ⟨ρ, w, hw₀, hcon⟩
      · exact Or.inr ⟨ρ, w, hw₁, hcon⟩
    · rintro (⟨ρ, w, hw₀, hcon⟩ | ⟨ρ, w, hw₁, hcon⟩)
      · exact ⟨ρ, w, List.mem_append_left _ hw₀, hcon⟩
      · exact ⟨ρ, w, List.mem_append_right _ hw₁, hcon⟩
  | @shared ρ τ σ ℓ₀ _ _ _ =>
    simp only [AbsMap.containsLoan, Val.containsLoan]
    constructor
    · rintro ⟨ρ', w, hw, hcon⟩
      by_cases hρ : ρ' == ρ
      · simp only [hρ, ↓reduceIte, List.mem_singleton] at hw
        subst hw; simpa [Val.containsLoan] using hcon
      · simp [hρ] at hw
    · intro hcon
      exact ⟨ρ, .loanShr ℓ₀ (.sym σ τ), by simp, by simpa [Val.containsLoan] using hcon⟩
  | @«mut» ρ τ σ ℓ₀ _ _ _ =>
    simp only [AbsMap.containsLoan, Val.containsLoan]
    constructor
    · rintro ⟨ρ', w, hw, hcon⟩
      by_cases hρ : ρ' == ρ
      · simp only [hρ, ↓reduceIte, List.mem_singleton] at hw
        subst hw; simpa [Val.containsLoan] using hcon
      · simp [hρ] at hw
    · intro hcon
      exact ⟨ρ, .loanMut ℓ₀ τ, by simp, by simpa [Val.containsLoan] using hcon⟩

/-- Instantiate a function signature at a modular call site (`inst_sig(Ω, \vec{ρ}, \vec{v}, τ_ret)`, Figure 44). -/
inductive InstSig (Ω : State) (regions : List RegionVar) (paramTys : List Ty)
    (argVals : List Val) (retTy : Ty) : List RegionAbs → Val → Prop where
  | mk {A_in A_out : RegionVar → List Val} {absIds : List AbsId} {v_out : Val}
      (hlen : absIds.length = regions.length)
      (hnodupAbs : absIds.Nodup)
      (hfreshAbs : ∀ id ∈ absIds, Ω.FreshAbsId id)
      (htyped : List.Forall₂ (WellTypedArg Ω regions) argVals paramTys)
      (hin : ∀ ρ ∈ regions, ProjInputs ρ argVals paramTys (A_in ρ))
      (hout : ProjOutput Ω retTy v_out A_out)
      (hshrValid : ∀ v ∈ argVals, ∀ ℓ, v.containsBorrowShrRes ℓ →
        ∃ h v_shr, Ω.lookup h = some (.loanShr ℓ v_shr))
      (hdisjOut : ∀ v ∈ argVals, ∀ ℓ,
        v_out.containsLoan ℓ = Bool.true → v.containsLoan ℓ = Bool.false := by
        intro v _ ℓ hv; simp [Val.containsLoan] at hv) :
      InstSig Ω regions paramTys argVals retTy
        ((absIds.zip regions).map (fun (id, ρ) =>
          { absId := id
            regions := [ρ]
            vals := (A_in ρ).flatMap Val.flattenProjInput ++ A_out ρ }))
        v_out

/-- Evaluate call argument operands left-to-right into values (`Ω₀ ⊢ \vec{op} ⇓ (\vec{v}, Ω_n)`). -/
inductive EvalArgs (m : SymMode) : State → List Operand → List Val → State → Prop where
  | nil (Ω : State) :
      EvalArgs m Ω [] [] Ω
  | cons {Ω₀ Ω₁ Ω₂ : State} {op : Operand} {ops : List Operand} {v : Val} {vs : List Val}
      (hhead : EvalOp m Ω₀ op v Ω₁)
      (htail : EvalArgs m Ω₁ ops vs Ω₂) :
      EvalArgs m Ω₀ (op :: ops) (v :: vs) Ω₂

mutual

/-- Symbolic multi-path statement evaluation `Ω ⊢_{llbc#} s ⇝ S#`
    (Figures 9 & 36 of arXiv:2404.02680), producing a non-empty list of `(Outcome × State)` branches. -/
inductive SymEvalStmt (prog : Prog) : State → Stmt → List (Outcome × State) → Prop where
  /-- `E-Reorg`: reorganize state before symbolic statement evaluation. -/
  | reorg {Ω₀ Ω₁ : State} {s : Stmt} {S : List (Outcome × State)}
      (hreorg : Reorg .llbcSharp Ω₀ Ω₁)
      (heval : SymEvalStmt prog Ω₁ s S) :
      SymEvalStmt prog Ω₀ s S

  /-- `E-Skip`: empty statement `∅`. -/
  | skip (Ω : State) :
      SymEvalStmt prog Ω .skip [(.unit, Ω)]

  /-- `E-Seq`: evaluate `s₀` to `S₀` and continue each branch in `S₀` with `s₁` (if outcome is `.unit`)
      or propagate non-unit outcomes. -/
  | seq {Ω : State} {s₀ s₁ : Stmt} {S₀ S : List (Outcome × State)}
      (heval₀ : SymEvalStmt prog Ω s₀ S₀)
      (hcont : SymEvalCont prog S₀ s₁ S) :
      SymEvalStmt prog Ω (.seq s₀ s₁) S

  /-- `E-IfThenElse-T` (concrete `true`). -/
  | ifTrue {Ω Ω' : State} {op : Operand} {s₀ s₁ : Stmt} {S : List (Outcome × State)}
      (hcond : EvalOp .llbcSharp Ω op .true Ω')
      (heval : SymEvalStmt prog Ω' s₀ S) :
      SymEvalStmt prog Ω (.ite op s₀ s₁) S

  /-- `E-IfThenElse-F` (concrete `false`). -/
  | ifFalse {Ω Ω' : State} {op : Operand} {s₀ s₁ : Stmt} {S : List (Outcome × State)}
      (hcond : EvalOp .llbcSharp Ω op .false Ω')
      (heval : SymEvalStmt prog Ω' s₁ S) :
      SymEvalStmt prog Ω (.ite op s₀ s₁) S

  /-- `E-IfThenElse-Symbolic` (Figure 36):
      when `op` evaluates to `σ : bool` (or `loan^s ℓ (σ : bool)`), branch into both
      `Ω₀ = Ω'[true / σ]` (evaluating `s₀ ⇝ S₀`) and `Ω₁ = Ω'[false / σ]` (evaluating `s₁ ⇝ S₁`). -/
  | ifSymbolic {Ω Ω' : State} {op : Operand} {v : Val} {σ : SymId}
      {s₀ s₁ : Stmt} {S₀ S₁ : List (Outcome × State)}
      (hcond : EvalOp .llbcSharp Ω op v Ω')
      (hsym : v.stripLoans = .sym σ .bool)
      (heval₀ : SymEvalStmt prog (Ω'.substSym σ .true) s₀ S₀)
      (heval₁ : SymEvalStmt prog (Ω'.substSym σ .false) s₁ S₁) :
      SymEvalStmt prog Ω (.ite op s₀ s₁) (S₀ ++ S₁)

  /-- `E-Match` (concrete `Left` or `Right`). -/
  | matchSum {Ω : State} {p : Place} {s₀ s₁ s : Stmt} {v : Val} {S : List (Outcome × State)}
      (hread : ReadPlace Ω .imm p v)
      (hbranch : MatchBranch v s₀ s₁ s)
      (heval : SymEvalStmt prog Ω s S) :
      SymEvalStmt prog Ω (.matchSum p s₀ s₁) S

  /-- `E-Match-Symbolic` (Figure 36):
      when `p` reads `σ : τ₀ + τ₁` (or `loan^s ℓ (σ : τ₀ + τ₁)`), branch into both
      `Ω₀ = Ω[Left (σ₀ : τ₀) / σ]` (evaluating `s₀ ⇝ S₀`) and
      `Ω₁ = Ω[Right (σ₁ : τ₁) / σ]` (evaluating `s₁ ⇝ S₁`) for fresh `σ₀, σ₁`. -/
  | matchSymbolic {Ω : State} {p : Place} {v : Val} {σ σ₀ σ₁ : SymId} {τ₀ τ₁ : Ty}
      {s₀ s₁ : Stmt} {S₀ S₁ : List (Outcome × State)}
      (hread : ReadPlace Ω .imm p v)
      (hsym : v.stripLoans = .sym σ (.sum τ₀ τ₁))
      (hfresh₀ : Ω.FreshSym σ₀)
      (hfresh₁ : Ω.FreshSym σ₁)
      (heval₀ : SymEvalStmt prog (Ω.substSym σ (.left (.sym σ₀ τ₀) τ₁)) s₀ S₀)
      (heval₁ : SymEvalStmt prog (Ω.substSym σ (.right (.sym σ₁ τ₁) τ₀)) s₁ S₁) :
      SymEvalStmt prog Ω (.matchSum p s₀ s₁) (S₀ ++ S₁)

  /-- `E-Output`. -/
  | output {Ω : State} {p : Place} {v v' : Val}
      (hread : ReadPlace Ω .imm p v)
      (hcopy : CopyVal .llbcSharp Ω v v') :
      SymEvalStmt prog Ω (.output p) [(.unit, Ω)]

  /-- `E-Assign`. -/
  | assign {Ω Ω' Ω'' : State} {p : Place} {rv : Rval} {h : Hole} {v v_p : Val} {u : Unnamed}
      (hrv : EvalRval .llbcSharp Ω rv v Ω')
      (hres : ResolvePlace Ω' .mut p h)
      (hlook : Ω'.lookup h = some v_p)
      (hoverwrite : v_p.canOverwriteInAssign = Bool.true)
      (hupd : Ω'.update h v = some Ω'')
      (hfresh : Ω'' (.unnamed u) = none)
      (hsize_p : v_p.sizeof = p.ty.sizeof := by rfl)
      (hsize_v : v.sizeof = p.ty.sizeof := by rfl) :
      SymEvalStmt prog Ω (.assign p rv) [(.unit, Ω''.set (.unnamed u) v_p)]

  /-- `E-Return`. -/
  | ret (Ω : State) :
      SymEvalStmt prog Ω .ret [(.ret, Ω)]

  /-- `E-Panic`. -/
  | panic (Ω : State) :
      SymEvalStmt prog Ω .panic [(.panic, Ω)]

  /-- `E-Break`. -/
  | brk (Ω : State) (i : Nat) :
      SymEvalStmt prog Ω (.brk i) [(.brk i, Ω)]

  /-- `E-Continue`. -/
  | cont (Ω : State) (i : Nat) :
      SymEvalStmt prog Ω (.cont i) [(.cont i, Ω)]

  /-- `E-Loop` (multi-branch symbolic loop evaluation via `SymEvalLoopCont`). -/
  | loop {Ω : State} {s : Stmt} {S_body S : List (Outcome × State)}
      (hbody : SymEvalStmt prog Ω s S_body)
      (hcont : SymEvalLoopCont prog S_body s S) :
      SymEvalStmt prog Ω (.loop s) S

  /-- `E-Call-Symbolic` (Figure 9 & Figure 36, `LLBC#` only):
      modularly evaluates `dest := fnName(args)` using `fd`'s signature via `InstSig`. -/
  | callSymbolic {Ω₀ Ω_n Ω_abs Ω' : State}
      {dest : Place} {fnName : FunName} {args : List Operand} {fd : FunDecl} {argVals : List Val}
      {As : List RegionAbs} {v_out v_p : Val} {h : Hole} {u : Unnamed}
      (hfd : prog.findFun? fnName = some fd)
      (hargs : EvalArgs .llbcSharp Ω₀ args argVals Ω_n)
      (hinst : InstSig Ω_n fd.regions (fd.params.map Prod.snd) argVals fd.retTy As v_out)
      (habs : Ω_abs = Ω_n.pushAbsList As)
      (hres : ResolvePlace Ω_abs .mut dest h)
      (hlook : Ω_abs.lookup h = some v_p)
      (hoverwrite : v_p.canOverwriteInAssign = Bool.true)
      (hupd : Ω_abs.update h v_out = some Ω')
      (hfresh : Ω' (.unnamed u) = none)
      (hsize_p : v_p.sizeof = dest.ty.sizeof := by rfl)
      (hsize_v : v_out.sizeof = dest.ty.sizeof := by rfl) :
      SymEvalStmt prog Ω₀ (.call dest fnName args)
        [(.unit, Ω'.set (.unnamed u) v_p)]

  /-- `E-Join` (Figure 11 of arXiv:2404.02680):
      post-states in `S₀` may be joined/weakened into `S` whenever every branch `(r, Ω₀) ∈ S₀`
      refines some branch `(r, Ω₁) ∈ S` (`StateRel Ω₀ Ω₁`, e.g. via Theorem 5.1 `join_collapse_le`)
      and every branch in `S` is refined by a branch in `S₀`. -/
  | join {Ω : State} {s : Stmt} {S₀ S : List (Outcome × State)}
      (heval : SymEvalStmt prog Ω s S₀)
      (hjoin : ∀ r Ω₀, (r, Ω₀) ∈ S₀ → ∃ Ω₁, (r, Ω₁) ∈ S ∧ StateRel Ω₀ Ω₁)
      (hback : ∀ r Ω₁, (r, Ω₁) ∈ S → ∃ Ω₀, (r, Ω₀) ∈ S₀ ∧ StateRel Ω₀ Ω₁) :
      SymEvalStmt prog Ω s S

  /-- `E-Loop` fixed-point rule (Figure 11 of arXiv:2404.02680):
      evaluate `loop s` from `Ω₀` using a loop invariant `Ω_inv` (`StateRel Ω₀ Ω_inv`)
      where the loop body evaluates `Ω_inv ⊢_{llbc#} s ⇝ S_body` and every branch `(r, Ω') ∈ S_body`
      either re-enters the loop refining the invariant (`r = .cont 0 ∧ StateRel Ω' Ω_inv`)
      or exits via `S_exit` (`SymEvalLoopCont prog S_exit s S`). -/
  | loopFixpoint {Ω₀ Ω_inv : State} {s : Stmt} {S_body S_exit S : List (Outcome × State)}
      (hinit : StateRel Ω₀ Ω_inv)
      (hbody : SymEvalStmt prog Ω_inv s S_body)
      (hinv : ∀ r Ω', (r, Ω') ∈ S_body →
        (r = .cont 0 ∧ StateRel Ω' Ω_inv) ∨ (r, Ω') ∈ S_exit)
      (hexit : ∀ r Ω', (r, Ω') ∈ S_exit → (r, Ω') ∈ S_body)
      (hcont : SymEvalLoopCont prog S_exit s S) :
      SymEvalStmt prog Ω₀ (.loop s) S

/-- Continuation helper for sequential composition `s₀; s₁` over a list of outcome branches. -/
inductive SymEvalCont (prog : Prog) : List (Outcome × State) → Stmt → List (Outcome × State) → Prop where
  | nil (s₁ : Stmt) :
      SymEvalCont prog [] s₁ []
  | consUnit {Ω : State} {rest S₁ S_rest : List (Outcome × State)} {s₁ : Stmt}
      (heval₁ : SymEvalStmt prog Ω s₁ S₁)
      (hrest : SymEvalCont prog rest s₁ S_rest) :
      SymEvalCont prog ((.unit, Ω) :: rest) s₁ (S₁ ++ S_rest)
  | consNonUnit {r : Outcome} {Ω : State} {rest S_rest : List (Outcome × State)} {s₁ : Stmt}
      (hr : r ≠ .unit)
      (hrest : SymEvalCont prog rest s₁ S_rest) :
      SymEvalCont prog ((r, Ω) :: rest) s₁ ((r, Ω) :: S_rest)

/-- Continuation helper for `loop s` over a list of body outcome branches. -/
inductive SymEvalLoopCont (prog : Prog) : List (Outcome × State) → Stmt → List (Outcome × State) → Prop where
  | nil (s : Stmt) :
      SymEvalLoopCont prog [] s []
  | consBreakInner {Ω : State} {rest S_rest : List (Outcome × State)} {s : Stmt}
      (hrest : SymEvalLoopCont prog rest s S_rest) :
      SymEvalLoopCont prog ((.brk 0, Ω) :: rest) s ((.unit, Ω) :: S_rest)
  | consBreakOuter {i : Nat} {Ω : State} {rest S_rest : List (Outcome × State)} {s : Stmt}
      (hrest : SymEvalLoopCont prog rest s S_rest) :
      SymEvalLoopCont prog ((.brk (i + 1), Ω) :: rest) s ((.brk i, Ω) :: S_rest)
  | consContinueInner {Ω : State} {rest S_loop S_rest : List (Outcome × State)} {s : Stmt}
      (hloop : SymEvalStmt prog Ω (.loop s) S_loop)
      (hrest : SymEvalLoopCont prog rest s S_rest) :
      SymEvalLoopCont prog ((.cont 0, Ω) :: rest) s (S_loop ++ S_rest)
  | consContinueOuter {i : Nat} {Ω : State} {rest S_rest : List (Outcome × State)} {s : Stmt}
      (hrest : SymEvalLoopCont prog rest s S_rest) :
      SymEvalLoopCont prog ((.cont (i + 1), Ω) :: rest) s ((.cont i, Ω) :: S_rest)
  | consPanic {Ω : State} {rest S_rest : List (Outcome × State)} {s : Stmt}
      (hrest : SymEvalLoopCont prog rest s S_rest) :
      SymEvalLoopCont prog ((.panic, Ω) :: rest) s ((.panic, Ω) :: S_rest)
  | consReturn {Ω : State} {rest S_rest : List (Outcome × State)} {s : Stmt}
      (hrest : SymEvalLoopCont prog rest s S_rest) :
      SymEvalLoopCont prog ((.ret, Ω) :: rest) s ((.ret, Ω) :: S_rest)

end

/-! ## Translation Helpers from LLBC Syntax to HLLC Expressions -/

/-- Translate a unary operator to LLBC unary operator. -/
def translateUnOp : UnOp → LLBC.UnOp
  | .neg => .neg
  | .not => .not

/-- Translate a binary operator to LLBC binary operator. -/
def translateBinOp : BinOp → LLBC.BinOp
  | .add => .add
  | .sub => .sub
  | .mul => .mul
  | .le => .le
  | .eq => .eq

/-- Translate a place `p` to an HLLC expression (erasing reference wrappers). -/
def translatePlace : Place → HLLC.Expr
  | .var x _ => .var x
  | .deref p => translatePlace p
  | .proj p .fst => .fst (translatePlace p)
  | .proj p .snd => .snd (translatePlace p)
  | .proj p .left => translatePlace p
  | .proj p .right => translatePlace p

/-- Build the updated expression for the root variable of `p` when assigning `v` to `p`. -/
def translatePlaceUpdate : Place → HLLC.Expr → HLLC.Expr
  | .var _ _, v => v
  | .deref p, v => translatePlaceUpdate p v
  | .proj p .fst, v => translatePlaceUpdate p (.pair v (.snd (translatePlace p)))
  | .proj p .snd, v => translatePlaceUpdate p (.pair (.fst (translatePlace p)) v)
  | .proj p .left, v => translatePlaceUpdate p (.inl v)
  | .proj p .right, v => translatePlaceUpdate p (.inr v)

/-- Translate an operand `op` to an HLLC expression. -/
def translateOperand : Operand → HLLC.Expr
  | .move p => translatePlace p
  | .copy p => translatePlace p
  | .lit (.bool b) => .bool b
  | .lit (.int n) => .int n
  | .lit .unit => .unit
  | .left op _ => .inl (translateOperand op)
  | .right op _ => .inr (translateOperand op)
  | .pair op₀ op₁ => .pair (translateOperand op₀) (translateOperand op₁)

/-- Translate an assignable rvalue `rv` to an HLLC expression. -/
def translateRval : Rval → HLLC.Expr
  | .op op => translateOperand op
  | .unop uop op => .unop (translateUnOp uop) (translateOperand op)
  | .binop bop op₀ op₁ => .binop (translateBinOp bop) (translateOperand op₀) (translateOperand op₁)
  | .mutBorrow p => translatePlace p
  | .sharedBorrow p => translatePlace p
  | .reservedBorrow p => translatePlace p
  | .rawPtr p => translatePlace p

/-- Helper to bind multiple backward closures from a call result. -/
def buildBackBindings (backVars : List Var) (backsExpr : HLLC.Expr) (k : HLLC.Expr) : HLLC.Expr :=
  match backVars with
  | [] => k
  | [b] => .letIn b backsExpr k
  | b :: bs =>
    HLLC.Expr.letPair b "_backs_tail" backsExpr (buildBackBindings bs (.var "_backs_tail") k)

/-- Construct an HLLC function call expression with optional backward closures. -/
def buildCallExpr (dest : Var) (fnName : FunName) (args : List Operand) (backVars : List Var) (k : HLLC.Expr) : HLLC.Expr :=
  let callE := HLLC.Expr.call fnName (args.map translateOperand)
  match backVars with
  | [] => .letIn dest callE k
  | [b] => HLLC.Expr.letPair dest b callE k
  | b :: bs =>
    HLLC.Expr.letPair dest "_backs" callE (buildBackBindings (b :: bs) (.var "_backs") k)

/-- Sum injection of expression `e` into an `m`-ary sum for the `j`-th exit branch (0-indexed). -/
def sumInj (j : Nat) (m : Nat) (e : HLLC.Expr) : HLLC.Expr :=
  if m ≤ 1 then e
  else match j with
  | 0 => .inl e
  | j' + 1 => .inr (sumInj j' (m - 1) e)

/-- Unroll an `m`-ary sum expression `e_exit` and dispatch to continuation vector `K`. -/
def matchExit (e_exit : HLLC.Expr) (K : List HLLC.Expr) (depth : Nat := 0) : HLLC.Expr :=
  match K with
  | [] => .panic
  | [k] => k
  | k :: ks =>
    let x₀ := s!"_exit_{depth}"
    let x₁ := s!"_exit_rest_{depth}"
    .matchSum e_exit x₀ k x₁ (matchExit (.var x₁) ks (depth + 1))

/-- Wrap post-loop continuations so each branch binds the accumulator variable `x_acc` to its exit payload. -/
def bindExitVars (x_acc : Var) : List HLLC.Expr → Nat → List HLLC.Expr
  | [], _ => []
  | [k], 0 => [.letIn x_acc (.var "_exit") k]
  | [k], d + 1 => [.letIn x_acc (.var s!"_exit_rest_{d}") k]
  | k :: ks, d => (.letIn x_acc (.var s!"_exit_{d}") k) :: bindExitVars x_acc ks (d + 1)

mutual

/-- Symbolic multi-path statement evaluation `Ω ⊢_{llbc#} s ⇝ (S#, K) ⇓ e` with HLLC functional translation. -/
inductive SymEvalStmtHLLC (prog : Prog) (prog_hllc : HLLC.Prog) :
    State → Stmt → List (Outcome × State) → List HLLC.Expr → HLLC.Expr → Prop where
  | reorg {Ω₀ Ω₁ : State} {s : Stmt} {S : List (Outcome × State)} {K : List HLLC.Expr} {e : HLLC.Expr}
      (hreorg : Reorg .llbcSharp Ω₀ Ω₁) (heval : SymEvalStmtHLLC prog prog_hllc Ω₁ s S K e) :
      SymEvalStmtHLLC prog prog_hllc Ω₀ s S K e
  | reorgEndMut {Ω₀ Ω₁ : State} {s : Stmt} {S : List (Outcome × State)} {K : List HLLC.Expr} {e : HLLC.Expr}
      {x : Var} {rhs : HLLC.Expr}
      (hreorg : Reorg .llbcSharp Ω₀ Ω₁) (heval : SymEvalStmtHLLC prog prog_hllc Ω₁ s S K e) :
      SymEvalStmtHLLC prog prog_hllc Ω₀ s S K (.letIn x rhs e)
  | reorgEndAbs {Ω₀ Ω₁ : State} {s : Stmt} {S : List (Outcome × State)} {K : List HLLC.Expr} {e : HLLC.Expr}
      {x y : Var} {absId : AbsId} {p : Var}
      (hreorg : Reorg .llbcSharp Ω₀ Ω₁) (heval : SymEvalStmtHLLC prog prog_hllc Ω₁ s S K e) :
      SymEvalStmtHLLC prog prog_hllc Ω₀ s S K (HLLC.Expr.letPair x y (.app (.var s!"back_{absId}") (.var p)) e)
  | skip (Ω : State) (k : HLLC.Expr) : SymEvalStmtHLLC prog prog_hllc Ω .skip [(.unit, Ω)] [k] k
  | seq {Ω : State} {s₀ s₁ : Stmt} {S₀ S : List (Outcome × State)} {K₀ K : List HLLC.Expr} {e₀ : HLLC.Expr}
      (heval₀ : SymEvalStmtHLLC prog prog_hllc Ω s₀ S₀ K₀ e₀) (hcont : SymEvalContHLLC prog prog_hllc S₀ s₁ S K K₀) :
      SymEvalStmtHLLC prog prog_hllc Ω (.seq s₀ s₁) S K e₀
  | ifTrue {Ω Ω' : State} {op : Operand} {s₀ s₁ : Stmt} {S : List (Outcome × State)} {K : List HLLC.Expr} {e : HLLC.Expr}
      (hcond : EvalOp .llbcSharp Ω op .true Ω') (heval : SymEvalStmtHLLC prog prog_hllc Ω' s₀ S K e) :
      SymEvalStmtHLLC prog prog_hllc Ω (.ite op s₀ s₁) S K e
  | ifFalse {Ω Ω' : State} {op : Operand} {s₀ s₁ : Stmt} {S : List (Outcome × State)} {K : List HLLC.Expr} {e : HLLC.Expr}
      (hcond : EvalOp .llbcSharp Ω op .false Ω') (heval : SymEvalStmtHLLC prog prog_hllc Ω' s₁ S K e) :
      SymEvalStmtHLLC prog prog_hllc Ω (.ite op s₀ s₁) S K e
  | ifSymbolic {Ω Ω' : State} {op : Operand} {v : Val} {σ : SymId} {s₀ s₁ : Stmt} {S₀ S₁ : List (Outcome × State)}
      {K₀ K₁ : List HLLC.Expr} {e₀ e₁ : HLLC.Expr} (hcond : EvalOp .llbcSharp Ω op v Ω') (hsym : v.stripLoans = .sym σ .bool)
      (heval₀ : SymEvalStmtHLLC prog prog_hllc (Ω'.substSym σ .true) s₀ S₀ K₀ e₀)
      (heval₁ : SymEvalStmtHLLC prog prog_hllc (Ω'.substSym σ .false) s₁ S₁ K₁ e₁) :
      SymEvalStmtHLLC prog prog_hllc Ω (.ite op s₀ s₁) (S₀ ++ S₁) (K₀ ++ K₁) (.ite (translateOperand op) e₀ e₁)
  | matchSum {Ω : State} {p : Place} {s₀ s₁ s : Stmt} {v : Val} {S : List (Outcome × State)} {K : List HLLC.Expr} {e : HLLC.Expr}
      (hread : ReadPlace Ω .imm p v) (hbranch : MatchBranch v s₀ s₁ s) (heval : SymEvalStmtHLLC prog prog_hllc Ω s S K e) :
      SymEvalStmtHLLC prog prog_hllc Ω (.matchSum p s₀ s₁) S K e
  | matchSymbolic {Ω : State} {p : Place} {v : Val} {σ σ₀ σ₁ : SymId} {τ₀ τ₁ : Ty} {s₀ s₁ : Stmt}
      {S₀ S₁ : List (Outcome × State)} {K₀ K₁ : List HLLC.Expr} {e₀ e₁ : HLLC.Expr} {x₀ x₁ : Var}
      (hread : ReadPlace Ω .imm p v) (hsym : v.stripLoans = .sym σ (.sum τ₀ τ₁))
      (hfresh₀ : Ω.FreshSym σ₀) (hfresh₁ : Ω.FreshSym σ₁)
      (heval₀ : SymEvalStmtHLLC prog prog_hllc (Ω.substSym σ (.left (.sym σ₀ τ₀) τ₁)) s₀ S₀ K₀ e₀)
      (heval₁ : SymEvalStmtHLLC prog prog_hllc (Ω.substSym σ (.right (.sym σ₁ τ₁) τ₀)) s₁ S₁ K₁ e₁) :
      SymEvalStmtHLLC prog prog_hllc Ω (.matchSum p s₀ s₁) (S₀ ++ S₁) (K₀ ++ K₁)
        (.matchSum (translatePlace p) x₀ e₀ x₁ e₁)
  | output {Ω : State} {p : Place} {v v' : Val} {k : HLLC.Expr}
      (hread : ReadPlace Ω .imm p v) (hcopy : CopyVal .llbcSharp Ω v v') :
      SymEvalStmtHLLC prog prog_hllc Ω (.output p) [(.unit, Ω)] [k] k
  | assign {Ω Ω' Ω'' : State} {p : Place} {rv : Rval} {h : Hole} {v v_p : Val} {u : Unnamed} {k : HLLC.Expr}
      (hrv : EvalRval .llbcSharp Ω rv v Ω') (hres : ResolvePlace Ω' .mut p h) (hlook : Ω'.lookup h = some v_p)
      (hoverwrite : v_p.canOverwriteInAssign = Bool.true) (hupd : Ω'.update h v = some Ω'')
      (hfresh : Ω'' (.unnamed u) = none) (hsize_p : v_p.sizeof = p.ty.sizeof := by rfl)
      (hsize_v : v.sizeof = p.ty.sizeof := by rfl) :
      SymEvalStmtHLLC prog prog_hllc Ω (.assign p rv) [(.unit, Ω''.set (.unnamed u) v_p)] [k]
        (.letIn p.rootVar (translatePlaceUpdate p (translateRval rv)) k)
  | assignRet {Ω Ω' Ω'' : State} {p : Place} {rv : Rval} {h : Hole} {v v_p : Val} {u : Unnamed} {k : HLLC.Expr}
      (hrv : EvalRval .llbcSharp Ω rv v Ω') (hres : ResolvePlace Ω' .mut p h) (hlook : Ω'.lookup h = some v_p)
      (hoverwrite : v_p.canOverwriteInAssign = Bool.true) (hupd : Ω'.update h v = some Ω'')
      (hfresh : Ω'' (.unnamed u) = none) (hsize_p : v_p.sizeof = p.ty.sizeof := by rfl)
      (hsize_v : v.sizeof = p.ty.sizeof := by rfl) :
      SymEvalStmtHLLC prog prog_hllc Ω (.assign p rv) [(.unit, Ω''.set (.unnamed u) v_p)] [k] k
  | ret (Ω : State) (k : HLLC.Expr) : SymEvalStmtHLLC prog prog_hllc Ω .ret [(.ret, Ω)] [k] k
  | panic (Ω : State) (k : HLLC.Expr) : SymEvalStmtHLLC prog prog_hllc Ω .panic [(.panic, Ω)] [k] .panic
  | brk (Ω : State) (i : Nat) (k : HLLC.Expr) : SymEvalStmtHLLC prog prog_hllc Ω (.brk i) [(.brk i, Ω)] [k] k
  | cont (Ω : State) (i : Nat) (k : HLLC.Expr) : SymEvalStmtHLLC prog prog_hllc Ω (.cont i) [(.cont i, Ω)] [k] k
  | loop {Ω : State} {s : Stmt} {S_body S : List (Outcome × State)} {K_body K : List HLLC.Expr} {e_body : HLLC.Expr}
      (hbody : SymEvalStmtHLLC prog prog_hllc Ω s S_body K_body e_body)
      (hcont : SymEvalLoopContHLLC prog prog_hllc S_body s S K K_body) :
      SymEvalStmtHLLC prog prog_hllc Ω (.loop s) S K e_body
  | callSymbolic {Ω₀ Ω_n Ω_abs Ω' : State} {dest : Place} {fnName : FunName} {args : List Operand} {fd : FunDecl}
      {argVals : List Val} {As : List RegionAbs} {v_out v_p : Val} {h : Hole} {u : Unnamed} {k : HLLC.Expr}
      {backVars : List Var} (hfd : prog.findFun? fnName = some fd) (hargs : EvalArgs .llbcSharp Ω₀ args argVals Ω_n)
      (hinst : InstSig Ω_n fd.regions (fd.params.map Prod.snd) argVals fd.retTy As v_out) (habs : Ω_abs = Ω_n.pushAbsList As)
      (hres : ResolvePlace Ω_abs .mut dest h) (hlook : Ω_abs.lookup h = some v_p)
      (hoverwrite : v_p.canOverwriteInAssign = Bool.true) (hupd : Ω_abs.update h v_out = some Ω')
      (hfresh : Ω' (.unnamed u) = none) (hsize_p : v_p.sizeof = dest.ty.sizeof := by rfl)
      (hsize_v : v_out.sizeof = dest.ty.sizeof := by rfl) :
      SymEvalStmtHLLC prog prog_hllc Ω₀ (.call dest fnName args) [(.unit, Ω'.set (.unnamed u) v_p)] [k]
        (buildCallExpr dest.rootVar fnName args backVars k)
  | join {Ω : State} {s : Stmt} {S₀ S : List (Outcome × State)} {K : List HLLC.Expr} {e : HLLC.Expr}
      (heval : SymEvalStmtHLLC prog prog_hllc Ω s S₀ K e)
      (hjoin : ∀ r Ω₀, (r, Ω₀) ∈ S₀ → ∃ Ω₁, (r, Ω₁) ∈ S ∧ StateRel Ω₀ Ω₁)
      (hback : ∀ r Ω₁, (r, Ω₁) ∈ S → ∃ Ω₀, (r, Ω₀) ∈ S₀ ∧ StateRel Ω₀ Ω₁)
      (hlen : S.length = S₀.length := by rfl) :
      SymEvalStmtHLLC prog prog_hllc Ω s S K e
  | loopFixpoint {Ω₀ Ω_inv : State} {s : Stmt} {S_body S_exit S : List (Outcome × State)}
      {x_acc : Var} {e_init e_body : HLLC.Expr} {K_body K_exit K : List HLLC.Expr}
      (hinit : StateRel Ω₀ Ω_inv) (hbody : SymEvalStmtHLLC prog prog_hllc Ω_inv s S_body K_body e_body)
      (hinv : ∀ r Ω', (r, Ω') ∈ S_body → (r = .cont 0 ∧ StateRel Ω' Ω_inv) ∨ (r, Ω') ∈ S_exit)
      (hexit : ∀ r Ω', (r, Ω') ∈ S_exit → (r, Ω') ∈ S_body)
      (hcont : SymEvalLoopContHLLC prog prog_hllc S_exit s S K K_exit) :
      SymEvalStmtHLLC prog prog_hllc Ω₀ (.loop s) S K
        (.letIn "_exit" (.loop e_init x_acc e_body) (matchExit (.var "_exit") (bindExitVars x_acc K 0)))

/-- Continuation helper for sequential composition with HLLC expressions. -/
inductive SymEvalContHLLC (prog : Prog) (prog_hllc : HLLC.Prog) :
    List (Outcome × State) → Stmt → List (Outcome × State) → List HLLC.Expr → List HLLC.Expr → Prop where
  | nil (s₁ : Stmt) :
      SymEvalContHLLC prog prog_hllc [] s₁ [] [] []
  | consUnit {Ω : State} {rest S₁ S_rest : List (Outcome × State)} {s₁ : Stmt}
      {K₁ K_rest K₀_rest : List HLLC.Expr} {k_unit : HLLC.Expr}
      (heval₁ : SymEvalStmtHLLC prog prog_hllc Ω s₁ S₁ K₁ k_unit)
      (hrest : SymEvalContHLLC prog prog_hllc rest s₁ S_rest K_rest K₀_rest) :
      SymEvalContHLLC prog prog_hllc ((.unit, Ω) :: rest) s₁ (S₁ ++ S_rest) (K₁ ++ K_rest) (k_unit :: K₀_rest)
  | consNonUnit {r : Outcome} {Ω : State} {rest S_rest : List (Outcome × State)} {s₁ : Stmt}
      {K_rest K₀_rest : List HLLC.Expr} {k : HLLC.Expr} (hr : r ≠ .unit)
      (hrest : SymEvalContHLLC prog prog_hllc rest s₁ S_rest K_rest K₀_rest) :
      SymEvalContHLLC prog prog_hllc ((r, Ω) :: rest) s₁ ((r, Ω) :: S_rest) (k :: K_rest) (k :: K₀_rest)

/-- Continuation helper for loops with HLLC expressions. -/
inductive SymEvalLoopContHLLC (prog : Prog) (prog_hllc : HLLC.Prog) :
    List (Outcome × State) → Stmt → List (Outcome × State) → List HLLC.Expr → List HLLC.Expr → Prop where
  | nil (s : Stmt) :
      SymEvalLoopContHLLC prog prog_hllc [] s [] [] []
  | consBreakInner {Ω : State} {rest S_rest : List (Outcome × State)} {s : Stmt}
      {K_rest K_exit_rest : List HLLC.Expr} {k : HLLC.Expr}
      (hrest : SymEvalLoopContHLLC prog prog_hllc rest s S_rest K_rest K_exit_rest) :
      SymEvalLoopContHLLC prog prog_hllc ((.brk 0, Ω) :: rest) s ((.unit, Ω) :: S_rest) (k :: K_rest) (k :: K_exit_rest)
  | consBreakOuter {i : Nat} {Ω : State} {rest S_rest : List (Outcome × State)} {s : Stmt}
      {K_rest K_exit_rest : List HLLC.Expr} {k : HLLC.Expr}
      (hrest : SymEvalLoopContHLLC prog prog_hllc rest s S_rest K_rest K_exit_rest) :
      SymEvalLoopContHLLC prog prog_hllc ((.brk (i + 1), Ω) :: rest) s ((.brk i, Ω) :: S_rest) (k :: K_rest) (k :: K_exit_rest)
  | consContinueInner {Ω : State} {rest S_loop S_rest : List (Outcome × State)} {s : Stmt}
      {K_loop K_rest K_exit_rest : List HLLC.Expr} {e_loop : HLLC.Expr}
      (hloop : SymEvalStmtHLLC prog prog_hllc Ω (.loop s) S_loop K_loop e_loop)
      (hrest : SymEvalLoopContHLLC prog prog_hllc rest s S_rest K_rest K_exit_rest) :
      SymEvalLoopContHLLC prog prog_hllc ((.cont 0, Ω) :: rest) s (S_loop ++ S_rest) (K_loop ++ K_rest) (e_loop :: K_exit_rest)
  | consContinueOuter {i : Nat} {Ω : State} {rest S_rest : List (Outcome × State)} {s : Stmt}
      {K_rest K_exit_rest : List HLLC.Expr} {k : HLLC.Expr}
      (hrest : SymEvalLoopContHLLC prog prog_hllc rest s S_rest K_rest K_exit_rest) :
      SymEvalLoopContHLLC prog prog_hllc ((.cont (i + 1), Ω) :: rest) s ((.cont i, Ω) :: S_rest) (k :: K_rest) (k :: K_exit_rest)
  | consPanic {Ω : State} {rest S_rest : List (Outcome × State)} {s : Stmt}
      {K_rest K_exit_rest : List HLLC.Expr} {k : HLLC.Expr}
      (hrest : SymEvalLoopContHLLC prog prog_hllc rest s S_rest K_rest K_exit_rest) :
      SymEvalLoopContHLLC prog prog_hllc ((.panic, Ω) :: rest) s ((.panic, Ω) :: S_rest) (k :: K_rest) (k :: K_exit_rest)
  | consReturn {Ω : State} {rest S_rest : List (Outcome × State)} {s : Stmt}
      {K_rest K_exit_rest : List HLLC.Expr} {k : HLLC.Expr}
      (hrest : SymEvalLoopContHLLC prog prog_hllc rest s S_rest K_rest K_exit_rest) :
      SymEvalLoopContHLLC prog prog_hllc ((.ret, Ω) :: rest) s ((.ret, Ω) :: S_rest) (k :: K_rest) (k :: K_exit_rest)

end

mutual

/-- Forgetting the HLLC translation recovers standard LLBC# symbolic statement evaluation. -/
theorem symEvalStmt_of_hllc {prog : Prog} {prog_hllc : HLLC.Prog} {Ω : State} {s : Stmt}
    {S : List (Outcome × State)} {K : List HLLC.Expr} {e : HLLC.Expr}
    (h : SymEvalStmtHLLC prog prog_hllc Ω s S K e) :
    SymEvalStmt prog Ω s S :=
  match h with
  | .reorg hreorg heval => .reorg hreorg (symEvalStmt_of_hllc heval)
  | .reorgEndMut hreorg heval => .reorg hreorg (symEvalStmt_of_hllc heval)
  | .reorgEndAbs hreorg heval => .reorg hreorg (symEvalStmt_of_hllc heval)
  | .skip Ω _ => .skip Ω
  | .seq heval₀ hcont => .seq (symEvalStmt_of_hllc heval₀) (symEvalCont_of_hllc hcont)
  | .ifTrue hcond heval => .ifTrue hcond (symEvalStmt_of_hllc heval)
  | .ifFalse hcond heval => .ifFalse hcond (symEvalStmt_of_hllc heval)
  | .ifSymbolic hcond hsym heval₀ heval₁ => .ifSymbolic hcond hsym (symEvalStmt_of_hllc heval₀) (symEvalStmt_of_hllc heval₁)
  | .matchSum hread hbranch heval => .matchSum hread hbranch (symEvalStmt_of_hllc heval)
  | .matchSymbolic hread hsym hfresh₀ hfresh₁ heval₀ heval₁ => .matchSymbolic hread hsym hfresh₀ hfresh₁ (symEvalStmt_of_hllc heval₀) (symEvalStmt_of_hllc heval₁)
  | .output hread hcopy => .output hread hcopy
  | .assign hrv hres hlook hover hupd hfresh hsz_p hsz_v => .assign hrv hres hlook hover hupd hfresh hsz_p hsz_v
  | .assignRet hrv hres hlook hover hupd hfresh hsz_p hsz_v => .assign hrv hres hlook hover hupd hfresh hsz_p hsz_v
  | .ret Ω _ => .ret Ω
  | .panic Ω _ => .panic Ω
  | .brk Ω i _ => .brk Ω i
  | .cont Ω i _ => .cont Ω i
  | .loop hbody hcont => .loop (symEvalStmt_of_hllc hbody) (symEvalLoopCont_of_hllc hcont)
  | .callSymbolic hfd hargs hinst habs hres hlook hover hupd hfresh hsz_p hsz_v =>
      .callSymbolic hfd hargs hinst habs hres hlook hover hupd hfresh hsz_p hsz_v
  | .join heval hjoin hback _ => .join (symEvalStmt_of_hllc heval) hjoin hback
  | .loopFixpoint hinit hbody hinv hexit hcont =>
      .loopFixpoint hinit (symEvalStmt_of_hllc hbody) hinv hexit (symEvalLoopCont_of_hllc hcont)

/-- Forgetting the HLLC translation recovers standard LLBC# statement continuation evaluation. -/
theorem symEvalCont_of_hllc {prog : Prog} {prog_hllc : HLLC.Prog}
    {S₀ S : List (Outcome × State)} {s₁ : Stmt} {K K₀ : List HLLC.Expr}
    (h : SymEvalContHLLC prog prog_hllc S₀ s₁ S K K₀) :
    SymEvalCont prog S₀ s₁ S :=
  match h with
  | .nil s₁ => .nil s₁
  | .consUnit heval₁ hrest => .consUnit (symEvalStmt_of_hllc heval₁) (symEvalCont_of_hllc hrest)
  | .consNonUnit hr hrest => .consNonUnit hr (symEvalCont_of_hllc hrest)

/-- Forgetting the HLLC translation recovers standard LLBC# loop continuation evaluation. -/
theorem symEvalLoopCont_of_hllc {prog : Prog} {prog_hllc : HLLC.Prog}
    {S_exit S : List (Outcome × State)} {s : Stmt} {K K_exit : List HLLC.Expr}
    (h : SymEvalLoopContHLLC prog prog_hllc S_exit s S K K_exit) :
    SymEvalLoopCont prog S_exit s S :=
  match h with
  | .nil s => .nil s
  | .consBreakInner hrest => .consBreakInner (symEvalLoopCont_of_hllc hrest)
  | .consBreakOuter hrest => .consBreakOuter (symEvalLoopCont_of_hllc hrest)
  | .consContinueInner hloop hrest => .consContinueInner (symEvalStmt_of_hllc hloop) (symEvalLoopCont_of_hllc hrest)
  | .consContinueOuter hrest => .consContinueOuter (symEvalLoopCont_of_hllc hrest)
  | .consPanic hrest => .consPanic (symEvalLoopCont_of_hllc hrest)
  | .consReturn hrest => .consReturn (symEvalLoopCont_of_hllc hrest)

end

abbrev SymEvalStmtHLLC.toSymEvalStmt := @symEvalStmt_of_hllc
abbrev SymEvalContHLLC.toSymEvalCont := @symEvalCont_of_hllc
abbrev SymEvalLoopContHLLC.toSymEvalLoopCont := @symEvalLoopCont_of_hllc

/-- Bind a list of `(Var, Val)` pairs in state `Ω`. -/
def State.bindVars (Ω : State) : List (Var × Val) → State
  | [] => Ω
  | (x, v) :: rest => (Ω.set (.var x) v).bindVars rest

/-- Bind a list of `(Var, Ty)` variables to `.bot τ` in state `Ω`. -/
def State.bindBotVars (Ω : State) : List (Var × Ty) → State
  | [] => Ω
  | (x, τ) :: rest => (Ω.set (.var x) (.bot τ)).bindBotVars rest

/-- Construct the initial symbolic state `Ω₀#` for borrow-checking `fd` (Figure 10). -/
def FunDecl.initSymState (fd : FunDecl) (paramVals : List Val) (A_in : List RegionAbs) : State :=
  (((State.empty.bindVars ((fd.params.map Prod.fst).zip paramVals)).bindBotVars
    fd.locals).set (.var fd.retVar) (.bot fd.retTy)).pushAbsList A_in

/-- Construct the target final symbolic state `Ω₁#` for borrow-checking `fd` (Figure 10). -/
def FunDecl.finalSymState (fd : FunDecl) (v_out : Val) (A_sig : List RegionAbs) : State :=
  (((State.empty.bindBotVars fd.params).bindBotVars
    fd.locals).set (.var fd.retVar) v_out).pushAbsList A_sig

@[simp]
theorem State.abs_bindBotVars (Ω : State) (vars : List (Var × Ty)) :
    (Ω.bindBotVars vars).abs = Ω.abs := by
  induction vars generalizing Ω with
  | nil => rfl
  | cons hd tl ih =>
    rcases hd with ⟨x, τ⟩
    simp only [bindBotVars]
    exact ih (Ω.set (.var x) (.bot τ))

@[simp]
theorem State.abs_bindVars (Ω : State) (vars : List (Var × Val)) :
    (Ω.bindVars vars).abs = Ω.abs := by
  induction vars generalizing Ω with
  | nil => rfl
  | cons hd tl ih =>
    rcases hd with ⟨x, v⟩
    simp only [bindVars]
    exact ih (Ω.set (.var x) v)

@[simp]
theorem FunDecl.initSymState_abs (fd : FunDecl) (paramVals : List Val) (A_in : List RegionAbs) :
    (fd.initSymState paramVals A_in).abs = A_in := by
  simp [initSymState, State.pushAbsList, State.set, State.empty]

theorem State.FreshAbsId.of_abs_nil {Ω : State} (h : Ω.abs = []) (absId : AbsId) :
    Ω.FreshAbsId absId := by
  intro ⟨A, hA, _⟩
  rw [h] at hA
  exact List.not_mem_nil hA

/-- `Init` judgment for function borrow-checking (Figure 44 of arXiv:2404.02680):
    constructs the initial symbolic state `Ω₀` for `fd` from `InitExternList` (`A_ext`)
    and `ProjOutputList` (`paramVals`, `A_out_params`), with initial signature
    region abstractions `A_in`. -/
inductive InitSym (fd : FunDecl) :
    List AbsId → (RegionVar → List Val) → List Val → State → Prop where
  | mk {absIds : List AbsId} {A_ext A_out_params : RegionVar → List Val}
      {paramVals : List Val} {A_in : List RegionAbs}
      (hlenAbs : absIds.length = fd.regions.length)
      (hnodupAbs : absIds.Nodup)
      (hext : InitExternList State.empty (fd.params.map Prod.snd) A_ext)
      (hparams : ProjOutputList State.empty (fd.params.map Prod.snd) paramVals A_out_params)
      (hdisjExtParams : ∀ ℓ, AbsMap.containsLoan A_ext ℓ →
        (paramVals.any (fun v => v.containsLoan ℓ)) = Bool.false ∧ ¬ AbsMap.containsLoan A_out_params ℓ)
      (hA_in : A_in = (absIds.zip fd.regions).map (fun (id, ρ) =>
        { absId := id, regions := [ρ], vals := A_ext ρ ++ A_out_params ρ }))
      (hnodupVars : (fd.retVar :: (fd.params.map Prod.fst ++ fd.locals.map Prod.fst)).Nodup := by decide)
      (hnodupRegions : fd.regions.Nodup := by decide) :
      InitSym fd absIds A_ext paramVals (fd.initSymState paramVals A_in)

/-- Inversion lemma: empty `InitExternList` yields empty external borrow map. -/
theorem InitExternList.eq_of_nil {Ω : State} {A_ext : RegionVar → List Val}
    (h : InitExternList Ω [] A_ext) : A_ext = fun _ => [] := by
  cases h; rfl

/-- Inversion lemma: empty `ProjOutputList` yields empty value list and empty region map. -/
theorem ProjOutputList.eq_of_nil {Ω : State} {vs : List Val} {A_out : RegionVar → List Val}
    (h : ProjOutputList Ω [] vs A_out) : vs = [] ∧ A_out = fun _ => [] := by
  cases h; exact ⟨rfl, rfl⟩

/-- Inversion lemma: `InitSym` on a parameterless function `fd` (`fd.params = []`) uniquely
    forces `paramVals = []`, `A_ext = fun _ => []`, and `Ω₀` to have empty region abstractions. -/
theorem InitSym.eq_of_params_nil {fd : FunDecl} {absIds : List AbsId}
    {A_ext : RegionVar → List Val} {paramVals : List Val} {Ω₀ : State}
    (hparams : fd.params = [])
    (hinit : InitSym fd absIds A_ext paramVals Ω₀) :
    absIds.length = fd.regions.length ∧
    absIds.Nodup ∧
    A_ext = (fun _ => []) ∧
    paramVals = [] ∧
    Ω₀ = fd.initSymState [] ((absIds.zip fd.regions).map (fun (id, ρ) =>
      { absId := id, regions := [ρ], vals := [] })) := by
  cases hinit with
  | mk hlenAbs hnodupAbs hext hproj hdisj hA_in _ _ =>
    have hparams_nil : fd.params.map Prod.snd = [] := by simp [hparams]
    rw [hparams_nil] at hext hproj
    have hext_eq := InitExternList.eq_of_nil hext
    have ⟨hvs_eq, hout_eq⟩ := ProjOutputList.eq_of_nil hproj
    subst hext_eq hvs_eq hout_eq
    refine ⟨hlenAbs, hnodupAbs, rfl, rfl, ?_⟩
    subst hA_in
    simp

/-- `Final` judgment for function borrow-checking (Figure 44 of arXiv:2404.02680):
    constructs the target post-state `Ω₁` for a returning branch `Ω'` of `fd` using `ProjOutput`
    on `fd.retTy` with symbolic values and loans fresh in both `Ω₀` and `Ω'`, and sharing the exact
    same external borrows `A_ext` and region abstraction IDs `absIds` from `InitSym`. -/
inductive FinalSym (fd : FunDecl) (absIds : List AbsId) (A_ext : RegionVar → List Val) (Ω₀ Ω' : State) :
    State → Prop where
  | mk {v_out : Val} {A_out_ret : RegionVar → List Val} {A_sig : List RegionAbs}
      (hret₀ : ProjOutput Ω₀ fd.retTy v_out A_out_ret)
      (hret' : ProjOutput Ω' fd.retTy v_out A_out_ret)
      (hA_sig : A_sig = (absIds.zip fd.regions).map (fun (id, ρ) =>
        { absId := id, regions := [ρ], vals := A_out_ret ρ ++ A_ext ρ })) :
      FinalSym fd absIds A_ext Ω₀ Ω' (fd.finalSymState v_out A_sig)

/-- Initial, branch post-state, and target final symbolic states `(Ω₀#, Ω#, Ω₁#)` for borrow-checking
    a returning branch of function `fd` (`Init` and `Final` in Figures 10 & 44 of arXiv:2404.02680). -/
inductive FunBorrowSpec (fd : FunDecl) : State → State → State → Prop where
  | mk {absIds : List AbsId} {A_ext : RegionVar → List Val} {paramVals : List Val} {Ω₀ Ω' Ω₁ : State}
      (hinit : InitSym fd absIds A_ext paramVals Ω₀)
      (hfinal : FinalSym fd absIds A_ext Ω₀ Ω' Ω₁) :
      FunBorrowSpec fd Ω₀ Ω' Ω₁

/-- Top-level function borrow-checking predicate (`borrow_checks` in Figures 10 & 44 of arXiv:2404.02680):
    `fd` borrow-checks in program `prog` if from its initial symbolic state `Ω₀#`,
    symbolic execution `Ω₀# ⊢_{llbc#} fd.body ⇝ S#` succeeds and every branch `(r, Ω#) ∈ S#`
    either panics (`r = .panic`) or returns (`r = .ret`) in a state refining a target final state `Ω₁#`
    whose output projection is fresh with respect to both `Ω₀#` and `Ω#`. -/
def BorrowChecks (prog : Prog) (fd : FunDecl) : Prop :=
  ∃ absIds A_ext paramVals Ω₀ S,
    InitSym fd absIds A_ext paramVals Ω₀ ∧
    SymEvalStmt prog Ω₀ fd.body S ∧
    ∀ res ∈ S,
      (∃ Ω', res = (.panic, Ω')) ∨
      (∃ Ω' Ω₁, res = (.ret, Ω') ∧ FinalSym fd absIds A_ext Ω₀ Ω' Ω₁ ∧ StateRel Ω' Ω₁)

/-- Type erasure from LLBC# types to HLLC types. -/
def eraseTySharp : Ty → HLLC.Ty
  | .bool => .bool
  | .int => .int
  | .unit => .unit
  | .pair τ₀ τ₁ => .pair (eraseTySharp τ₀) (eraseTySharp τ₁)
  | .sum τ₀ τ₁ => .sum (eraseTySharp τ₀) (eraseTySharp τ₁)
  | .ref _ τ => eraseTySharp τ
  | .refMut _ τ => eraseTySharp τ

/-- Make default function body continuations for exit branches of a function `fd`. -/
def makeFunBodyContinuations (fd : FunDecl) (S : List (Outcome × State)) : List HLLC.Expr :=
  match fd.regions, fd.params, fd.retTy with
  | [0], [(_, .bool), (x, .refMut 0 .int), (_y, .refMut 0 .int)], .refMut 0 .int =>
    S.map (fun (r, Ω') =>
      match r with
      | .ret =>
        if Ω' (.var x) == some (.bot (.refMut 0 .int)) then
          HLLC.Expr.pair (.var "x") (.lam "z" (.pair (.var "z") (.var "y")))
        else
          HLLC.Expr.pair (.var "y") (.lam "z" (.pair (.var "x") (.var "z")))
      | _ => HLLC.Expr.panic)
  | [0], [(x, .refMut 0 _)], .unit =>
    S.map (fun (r, _) =>
      match r with
      | .ret => HLLC.Expr.pair (HLLC.Expr.val HLLC.Val.unit) (.lam "_" (.var x))
      | _ => HLLC.Expr.panic)
  | [0, 1], [(_, .pair (.refMut 0 .int) (.refMut 1 .int))], .pair (.refMut 1 .int) (.refMut 0 .int) =>
    S.map (fun (r, _) =>
      match r with
      | .ret =>
        HLLC.Expr.pair (.var fd.retVar)
          (.pair (.lam "v" (.var "v")) (.lam "v" (.var "v")))
      | _ => HLLC.Expr.panic)
  | _, _, _ =>
    S.map (fun (r, _) =>
      match r with
      | .ret => if fd.retTy == Ty.unit then HLLC.Expr.val HLLC.Val.unit else HLLC.Expr.var fd.retVar
      | .panic => HLLC.Expr.panic
      | _ => HLLC.Expr.panic)

/-- Initial, branch post-state, and target final symbolic states for borrow-checking
    a returning branch of function `fd`, binding the translated expression. -/
inductive FunBorrowSpecHLLC (prog : Prog) (prog_hllc : HLLC.Prog) (fd : FunDecl) :
    State → Stmt → List (Outcome × State) → List HLLC.Expr → HLLC.Expr → Prop where
  | mk {absIds : List AbsId} {A_ext : RegionVar → List Val} {paramVals : List Val}
      {Ω₀ : State} {S : List (Outcome × State)} {K : List HLLC.Expr} {e : HLLC.Expr}
      (hinit : InitSym fd absIds A_ext paramVals Ω₀)
      (heval : SymEvalStmtHLLC prog prog_hllc Ω₀ fd.body S K e) :
      FunBorrowSpecHLLC prog prog_hllc fd Ω₀ fd.body S K e

/-- Top-level function borrow-checking predicate binding the translated HLLC function declaration. -/
def BorrowChecksHLLC (prog : Prog) (prog_hllc : HLLC.Prog) (fd : FunDecl) (fd_hllc : HLLC.FunDecl) : Prop :=
  ∃ absIds A_ext paramVals Ω₀ S K e,
    InitSym fd absIds A_ext paramVals Ω₀ ∧
    SymEvalStmtHLLC prog prog_hllc Ω₀ fd.body S K e ∧
    K = makeFunBodyContinuations fd S ∧
    fd_hllc.body = e ∧
    fd_hllc.name = fd.name ∧
    (∀ res ∈ S,
      (∃ Ω', res = (.panic, Ω')) ∨
      (∃ Ω' Ω₁, res = (.ret, Ω') ∧ FinalSym fd absIds A_ext Ω₀ Ω' Ω₁ ∧ StateRel Ω' Ω₁))

/-- `BorrowChecksHLLC` implies standard `BorrowChecks`. -/
theorem borrowChecks_of_borrowChecksHLLC {prog : Prog} {prog_hllc : HLLC.Prog}
    {fd : FunDecl} {fd_hllc : HLLC.FunDecl}
    (hbc : BorrowChecksHLLC prog prog_hllc fd fd_hllc) :
    BorrowChecks prog fd := by
  obtain ⟨absIds, A_ext, paramVals, Ω₀, S, K, e, hinit, heval, _, _, _, hres⟩ := hbc
  exact ⟨absIds, A_ext, paramVals, Ω₀, S, hinit, heval.toSymEvalStmt, hres⟩

/-! ## Additional Semantics Helpers (`AssignWrite`, `AssignSwapVar`, `StepResultRel`, `ReorgStar`) -/

/-- The write phase of `E-Assign` after evaluating the rvalue `rv` to `(v, Ω₁)`:
    resolve `p` with `.mut` to hole `h`, check `canOverwriteInAssign`, overwrite `h` with `v`,
    and save the overwritten value `v_p` in a fresh anonymous variable `_u`. -/
def AssignWrite (Ω₁ : State) (p : Place) (v : Val) (Ω₃ : State) : Prop :=
  ∃ h v_p Ω₂ u,
    ResolvePlace Ω₁ .mut p h ∧
    Ω₁.lookup h = some v_p ∧
    v_p.canOverwriteInAssign = Bool.true ∧
    Ω₁.update h v = some Ω₂ ∧
    Ω₂ (.unnamed u) = none ∧
    Ω₃ = Ω₂.set (.unnamed u) v_p ∧
    v_p.sizeof = p.ty.sizeof ∧
    v.sizeof = p.ty.sizeof

/-- Intermediate swapped-assignment relation using a fresh named variable `x` (`x ≠ p.var`):
    `Ω_in = Ω₁[x ↦ v]` (with `x ∉ dom(Ω₁)`), `p` resolves to `h` in `Ω₁` with value `v_p`
    satisfying `canOverwriteInAssign`, `Ω₁[h ← v] = Ω₂`, and `Ω₃ = Ω₂[x ↦ v_p]`. -/
def AssignSwapVar (x : Var) (p : Place) (Ω_in Ω₃ : State) : Prop :=
  ∃ v Ω₁ h v_p Ω₂,
    Ω_in = Ω₁.set (.var x) v ∧
    Ω₁ (.var x) = none ∧
    ResolvePlace Ω₁ .mut p h ∧
    Ω₁.lookup h = some v_p ∧
    v_p.canOverwriteInAssign = Bool.true ∧
    Ω₁.update h v = some Ω₂ ∧
    Ω₃ = Ω₂.set (.var x) v_p ∧
    v_p.sizeof = p.ty.sizeof ∧
    v.sizeof = p.ty.sizeof

/-- Lifting `StateRel` (`≤`) to `StepResult`:
    either both diverge (`.div`), or both terminate with the same outcome `r` and `Ω_l ≤ Ω_r`. -/
inductive StepResultRel : StepResult → StepResult → Prop where
  | div : StepResultRel .div .div
  | done {r : Outcome} {Ω_l Ω_r : State} :
      StateRel Ω_l Ω_r → StepResultRel (.done r Ω_l) (.done r Ω_r)

theorem StepResultRel.refl (res : StepResult) : StepResultRel res res := by
  cases res with
  | div => exact .div
  | done _ Ω => exact .done (StateRel.refl Ω)

theorem StepResultRel.trans {res₀ res₁ res₂ : StepResult}
    (h₁ : StepResultRel res₀ res₁) (h₂ : StepResultRel res₁ res₂) :
    StepResultRel res₀ res₂ := by
  cases h₁ with
  | div => cases h₂; exact .div
  | done hr₁ =>
    cases h₂ with
    | done hr₂ => exact .done (StateRel.trans hr₁ hr₂)

/-- Multi-step reorganization star closure `Ω₀ ⊢_m^* Ω₁`. -/
inductive ReorgStar (m : SymMode) : State → State → Prop where
  | refl (Ω : State) :
      ReorgStar m Ω Ω
  | step {Ω₀ Ω₁ Ω₂ : State}
      (hhead : Reorg m Ω₀ Ω₁)
      (htail : ReorgStar m Ω₁ Ω₂) :
      ReorgStar m Ω₀ Ω₂

/-- Prepending `ReorgStar m Ω₀ Ω₁` to `StepEvalStmt m prog (n + 1) Ω₁ s res`. -/
theorem StepEvalStmt.reorgStar {m : SymMode} {prog : Prog} {n : Nat}
    {Ω₀ Ω₁ : State} {s : Stmt} {res : StepResult}
    (hreorg : ReorgStar m Ω₀ Ω₁)
    (heval : StepEvalStmt m prog (n + 1) Ω₁ s res) :
    StepEvalStmt m prog (n + 1) Ω₀ s res := by
  induction hreorg with
  | refl _ => exact heval
  | step hhead _ ih => exact .reorg hhead (ih heval)

alias ReorgStar.prepend_stepEvalStmt := StepEvalStmt.reorgStar

end LeanDev.LLBCSharp
