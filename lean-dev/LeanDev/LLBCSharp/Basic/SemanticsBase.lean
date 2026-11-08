/-
  Static/Symbolic Sub-Judgments and Pure-`State` Helpers for LLBC, LLBC+, and LLBC#:
  - Copy (`CopyVal`), Operand (`EvalOp`), and Rvalue (`EvalRval`) Evaluation
  - `MatchBranch`, Signature Projections (`ProjInput`, `ProjOutput`, `InitExtern`, `InstSig`), `EvalArgs`
  - Decidable State/Branch Equality, Freshness & Hole Helpers, `InitSym`, `FinalSym`, `FunBorrowSpec`
-/
import LeanDev.LLBCSharp.Basic.RefinementBase

namespace LeanDev.LLBCSharp

/-! ## Copy, Operand, and Assignable Rvalue Evaluation Rules -/

/-- Mode-indexed copy judgment `Ω ⊢_m copy v = v'`
    (Figure 3 of `pdf/rules.pdf` and `Copy-Symbolic` in Figure 36 of arXiv:2404.02680). -/
inductive CopyVal (m : SymMode) (Ω : State) : Val → Val → Prop where
  /-- `Copy-Scalar`: `v` is a literal value (boolean, integer, unit). -/
  | scalar (l : Lit) :
      CopyVal m Ω (.lit l) (.lit l)

  /-- `Copy-SharedBorrow`: `⊢ copy (borrow^s ℓ) = borrow^s ℓ`. -/
  | sharedBorrow (ℓ : Loan) (τ : Ty) :
      CopyVal m Ω (.borrowShr ℓ τ) (.borrowShr ℓ τ)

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
  | .borrowShr ℓ τ => some (.borrowShr ℓ τ)
  | .loanShr _ v => v.copy
  | .left v τ₁ => v.copy.map (fun v' => .left v' τ₁)
  | .right v τ₀ => v.copy.map (fun v' => .right v' τ₀)
  | .pair v₀ v₁ =>
    match v₀.copy, v₁.copy with
    | some v'₀, some v'₁ => some (.pair v'₀ v'₁)
    | _, _ => none
  | .bot _ | .loanMut _ _ | .borrowMut _ _ | .borrowRes _ _ | .sym _ _ | .ignored _ => none

theorem Val.copy_containsSym_false {v v' : Val} :
    v.copy = some v' → ∀ σ : SymId, v'.containsSym σ = Bool.false := by
  induction v generalizing v' with
  | lit _ | borrowShr _ _ =>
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
  | bot _ | loanMut _ _ | borrowMut _ _ | borrowRes _ _ | sym _ _ | ignored _ =>
    intro h; simp [Val.copy] at h

theorem CopyVal.sizeof_eq {m : SymMode} {Ω : State} {v v' : Val}
    (h : CopyVal m Ω v v') : v'.sizeof = v.sizeof := by
  induction h with
  | scalar _ | sharedBorrow _ _ | sym _ _ => rfl
  | sharedLoan _ ih => exact ih
  | sumLeft _ ih | sumRight _ ih => simp [Val.sizeof, ih]
  | pair _ _ _ ih₀ ih₁ => simp [Val.sizeof, ih₀, ih₁]

theorem CopyVal.llbc_iff_copy {Ω : State} {v v' : Val} :
    CopyVal .llbc Ω v v' ↔ v.copy = some v' := by
  constructor
  · intro h
    induction h with
    | scalar l => rfl
    | sharedBorrow ℓ τ => rfl
    | sharedLoan _ ih => exact ih
    | sumLeft _ ih => simp [Val.copy, ih]
    | sumRight _ ih => simp [Val.copy, ih]
    | pair _ _ _ ih₀ ih₁ => simp [Val.copy, ih₀, ih₁]
    | sym hm => simp at hm
  · induction v generalizing v' with
    | lit l =>
      intro h; simp [Val.copy] at h; subst h; exact .scalar l
    | borrowShr ℓ τ =>
      intro h; simp [Val.copy] at h; subst h; exact .sharedBorrow ℓ τ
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
    | bot _ | loanMut _ _ | borrowMut _ _ | borrowRes _ _ | sym _ _ | ignored _ =>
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
      (hsize : v.sizeof = τ.sizeof := by rfl)
      (hty : EqUpToRegions v.ty τ := by first | exact .refl _ | decide | assumption) :
      EvalRval m Ω (.mutBorrow p) (.borrowMut ℓ v) Ω'

  /-- `E-SharedBorrow`: `&p`. -/
  | sharedBorrow {Ω Ω' : State} {p : Place} {h : Hole} {v v' : Val} {ℓ : Loan}
      (hres : ResolvePlace Ω .imm p h)
      (hlook : Ω.lookup h = some v)
      (hvalid : v.canTakeImmBor = Bool.true)
      (hloan : SharedLoanStep Ω v v' ℓ)
      (hupd : Ω.update h v' = some Ω')
      (huniq : h.UniqueAbsIn Ω := by first | trivial | decide) :
      EvalRval m Ω (.sharedBorrow p) (.borrowShr ℓ v.ty) Ω'

  /-- `E-ReservedBorrow`: `&reserved p`. -/
  | reservedBorrow {Ω Ω' : State} {p : Place} {h : Hole} {v v' : Val} {ℓ : Loan}
      (hres : ResolvePlace Ω .mut p h)
      (hlook : Ω.lookup h = some v)
      (hvalid : v.canTakeImmBor = Bool.true)
      (hloan : SharedLoanStep Ω v v' ℓ)
      (hupd : Ω.update h v' = some Ω') :
      EvalRval m Ω (.reservedBorrow p) (.borrowRes ℓ v.ty) Ω'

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


/-- Helper for `E-Match`: after stripping any outer `loan^s` wrappers,
    `v` is `Left v'` (selecting `s₀`) or `Right v'` (selecting `s₁`). -/
def MatchBranch (v : Val) (s₀ s₁ s : Stmt) : Prop :=
  (∃ v' τ₁, v.stripLoans = .left v' τ₁ ∧ s = s₀) ∨
  (∃ v' τ₀, v.stripLoans = .right v' τ₀ ∧ s = s₁)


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
      ProjInput ρ (.borrowShr ℓ τ) (.ref ρ τ) (.borrowShr ℓ τ)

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
      WellTypedArg Ω regions (.borrowShr ℓ τ) (.ref ρ τ)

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
      ProjOutput Ω (.ref ρ τ) (.borrowShr ℓ τ)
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
      InitExtern Ω (.ref ρ τ) (fun ρ' => if ρ' == ρ then [.borrowShr ℓ τ] else [])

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


def State.stateBeq (Ω₁ Ω₂ : State) : Bool :=
  (Iris.Std.FiniteMap.toList (M := StateF) Ω₁.env).all (fun p => Ω₂ p.1 == some p.2) &&
  (Iris.Std.FiniteMap.toList (M := StateF) Ω₂.env).all (fun p => Ω₁ p.1 == some p.2) &&
  (Ω₁.abs == Ω₂.abs)

theorem State.eq_of_stateBeq {Ω₁ Ω₂ : State} (h : Ω₁.stateBeq Ω₂ = Bool.true := by decide) :
    Ω₁ = Ω₂ := by
  simp only [State.stateBeq, Bool.and_eq_true, List.all_eq_true, beq_iff_eq] at h
  obtain ⟨⟨h₁₂, h₂₁⟩, habs⟩ := h
  apply State.ext _ habs
  intro id
  cases h₁ : Ω₁ id with
  | some v =>
    have hmem : (id, v) ∈ Iris.Std.FiniteMap.toList (M := StateF) Ω₁.env :=
      (Iris.Std.LawfulFiniteMap.toList_get (M := StateF) (m := Ω₁.env) (k := id) (v := v)).mpr h₁
    exact (h₁₂ (id, v) hmem).symm
  | none =>
    cases h₂ : Ω₂ id with
    | none => rfl
    | some w =>
      have hmem : (id, w) ∈ Iris.Std.FiniteMap.toList (M := StateF) Ω₂.env :=
        (Iris.Std.LawfulFiniteMap.toList_get (M := StateF) (m := Ω₂.env) (k := id) (v := w)).mpr h₂
      have hcontra := h₂₁ (id, w) hmem
      rw [h₁] at hcontra
      cases hcontra


/-- Decidable extensional equality check on branch lists `List (Outcome × State)`. -/
def branchListBeq : List (Outcome × State) → List (Outcome × State) → Bool
  | [], [] => true
  | (r₁, Ω₁) :: rest₁, (r₂, Ω₂) :: rest₂ =>
    r₁ == r₂ && Ω₁.stateBeq Ω₂ && branchListBeq rest₁ rest₂
  | _, _ => false

theorem branchList_eq_of_beq {S₁ S₂ : List (Outcome × State)} (h : branchListBeq S₁ S₂ = true) :
    S₁ = S₂ := by
  induction S₁ generalizing S₂ with
  | nil =>
    cases S₂ with
    | nil => rfl
    | cons hd tl => simp [branchListBeq] at h
  | cons hd₁ tl₁ ih =>
    cases S₂ with
    | nil => simp [branchListBeq] at h
    | cons hd₂ tl₂ =>
      rcases hd₁ with ⟨r₁, Ω₁⟩
      rcases hd₂ with ⟨r₂, Ω₂⟩
      simp only [branchListBeq, Bool.and_eq_true, beq_iff_eq] at h
      rcases h with ⟨⟨rfl, hΩ⟩, htl⟩
      rw [State.eq_of_stateBeq hΩ, ih htl]

/-- Computable check for whether loan `ℓ` occurs anywhere in `Ω`. -/
def State.hasLoan (Ω : State) (ℓ : Loan) : Bool :=
  (Iris.Std.FiniteMap.toList (M := StateF) Ω.env).any (fun p => p.2.containsLoan ℓ) ||
  Ω.abs.any (fun A => A.containsLoan ℓ)

theorem State.freshLoan_of_hasLoan_false {Ω : State} {ℓ : Loan}
    (h : Ω.hasLoan ℓ = Bool.false := by decide) : Ω.FreshLoan ℓ := by
  simp only [State.hasLoan, Bool.or_eq_false_iff, List.any_eq_false] at h
  rcases h with ⟨henv, habs⟩
  rintro (⟨id, v, hget, hloan⟩ | ⟨A, hA, hloan⟩)
  · have hmem : (id, v) ∈ Iris.Std.FiniteMap.toList (M := StateF) Ω.env :=
      (Iris.Std.LawfulFiniteMap.toList_get (M := StateF) (m := Ω.env) (k := id) (v := v)).mpr hget
    exact henv (id, v) hmem hloan
  · exact habs A hA hloan

/-- Computable check for whether symbolic value `σ` occurs anywhere in `Ω`. -/
def State.hasSym (Ω : State) (σ : SymId) : Bool :=
  (Iris.Std.FiniteMap.toList (M := StateF) Ω.env).any (fun p => p.2.containsSym σ) ||
  Ω.abs.any (fun A => A.containsSym σ)

theorem State.freshSym_of_hasSym_false {Ω : State} {σ : SymId}
    (h : Ω.hasSym σ = Bool.false := by decide) : Ω.FreshSym σ := by
  simp only [State.hasSym, Bool.or_eq_false_iff, List.any_eq_false] at h
  rcases h with ⟨henv, habs⟩
  rintro (⟨id, v, hget, hsym⟩ | ⟨A, hA, hsym⟩)
  · have hmem : (id, v) ∈ Iris.Std.FiniteMap.toList (M := StateF) Ω.env :=
      (Iris.Std.LawfulFiniteMap.toList_get (M := StateF) (m := Ω.env) (k := id) (v := v)).mpr hget
    exact henv (id, v) hmem hsym
  · exact habs A hA hsym

/-- Computable check for whether `borrow^{s,r} ℓ` occurs anywhere in `Ω`. -/
def State.hasBorrowShrRes (Ω : State) (ℓ : Loan) : Bool :=
  (Iris.Std.FiniteMap.toList (M := StateF) Ω.env).any (fun p => p.2.containsBorrowShrRes ℓ) ||
  Ω.abs.any (fun A => A.containsBorrowShrRes ℓ)

theorem State.not_containsBorrowShrRes_of_hasBorrowShrRes_false {Ω : State} {ℓ : Loan}
    (h : Ω.hasBorrowShrRes ℓ = Bool.false := by decide) : ¬ Ω.containsBorrowShrRes ℓ := by
  simp only [State.hasBorrowShrRes, Bool.or_eq_false_iff, List.any_eq_false] at h
  rcases h with ⟨henv, habs⟩
  rintro (⟨id, v, hget, hbor⟩ | ⟨A, hA, hbor⟩)
  · have hmem : (id, v) ∈ Iris.Std.FiniteMap.toList (M := StateF) Ω.env :=
      (Iris.Std.LawfulFiniteMap.toList_get (M := StateF) (m := Ω.env) (k := id) (v := v)).mpr hget
    exact henv (id, v) hmem hbor
  · exact habs A hA hbor

/-- Computable check for whether `loan^s ℓ _` occurs anywhere in `Ω`. -/
def State.hasLoanShr (Ω : State) (ℓ : Loan) : Bool :=
  (Iris.Std.FiniteMap.toList (M := StateF) Ω.env).any (fun p => p.2.containsLoanShr ℓ) ||
  Ω.abs.any (fun A => A.containsLoanShr ℓ)

theorem State.containsLoanShr_of_hasLoanShr_true {Ω : State} {ℓ : Loan}
    (h : Ω.hasLoanShr ℓ = Bool.true := by decide) : Ω.containsLoanShr ℓ := by
  simp only [State.hasLoanShr, Bool.or_eq_true, List.any_eq_true] at h
  rcases h with ⟨⟨id, v⟩, hmem, hls⟩ | ⟨A, hA, hls⟩
  · have hget : Ω id = some v :=
      (Iris.Std.LawfulFiniteMap.toList_get (M := StateF) (m := Ω.env) (k := id) (v := v)).mp hmem
    exact Or.inl ⟨id, v, hget, hls⟩
  · exact Or.inr ⟨A, hA, hls⟩

theorem State.not_containsLoanShr_of_hasLoanShr_false {Ω : State} {ℓ : Loan}
    (h : Ω.hasLoanShr ℓ = Bool.false := by decide) : ¬ Ω.containsLoanShr ℓ := by
  simp only [State.hasLoanShr, Bool.or_eq_false_iff, List.any_eq_false] at h
  rcases h with ⟨henv, habs⟩
  rintro (⟨id, v, hget, hls⟩ | ⟨A, hA, hls⟩)
  · have hmem : (id, v) ∈ Iris.Std.FiniteMap.toList (M := StateF) Ω.env :=
      (Iris.Std.LawfulFiniteMap.toList_get (M := StateF) (m := Ω.env) (k := id) (v := v)).mpr hget
    exact henv (id, v) hmem hls
  · exact habs A hA hls

/-- Computable check for whether `loan^m ℓ _` occurs anywhere in `Ω`. -/
def State.hasLoanMut (Ω : State) (ℓ : Loan) : Bool :=
  (Iris.Std.FiniteMap.toList (M := StateF) Ω.env).any (fun p => p.2.containsLoanMut ℓ) ||
  Ω.abs.any (fun A => A.containsLoanMut ℓ)

theorem State.not_containsLoanMut_of_hasLoanMut_false {Ω : State} {ℓ : Loan}
    (h : Ω.hasLoanMut ℓ = Bool.false := by decide) : ¬ Ω.containsLoanMut ℓ := by
  simp only [State.hasLoanMut, Bool.or_eq_false_iff, List.any_eq_false] at h
  rcases h with ⟨henv, habs⟩
  rintro (⟨id, v, hget, hlm⟩ | ⟨A, hA, hlm⟩)
  · have hmem : (id, v) ∈ Iris.Std.FiniteMap.toList (M := StateF) Ω.env :=
      (Iris.Std.LawfulFiniteMap.toList_get (M := StateF) (m := Ω.env) (k := id) (v := v)).mpr hget
    exact henv (id, v) hmem hlm
  · exact habs A hA hlm

/-- Computable check for whether `borrow^m ℓ _` occurs anywhere in `Ω`. -/
def State.hasBorrowMut (Ω : State) (ℓ : Loan) : Bool :=
  (Iris.Std.FiniteMap.toList (M := StateF) Ω.env).any (fun p => p.2.containsBorrowMut ℓ) ||
  Ω.abs.any (fun A => A.containsBorrowMut ℓ)

theorem State.not_containsBorrowMut_of_hasBorrowMut_false {Ω : State} {ℓ : Loan}
    (h : Ω.hasBorrowMut ℓ = Bool.false := by decide) : ¬ Ω.containsBorrowMut ℓ := by
  simp only [State.hasBorrowMut, Bool.or_eq_false_iff, List.any_eq_false] at h
  rcases h with ⟨henv, habs⟩
  rintro (⟨id, v, hget, hbm⟩ | ⟨A, hA, hbm⟩)
  · have hmem : (id, v) ∈ Iris.Std.FiniteMap.toList (M := StateF) Ω.env :=
      (Iris.Std.LawfulFiniteMap.toList_get (M := StateF) (m := Ω.env) (k := id) (v := v)).mpr hget
    exact henv (id, v) hmem hbm
  · exact habs A hA hbm

/-- Computable check for `Ω.ValidSubstLoan ℓ` (shared loan case). -/
def State.validSubstLoanBool (Ω : State) (ℓ : Loan) : Bool :=
  Ω.hasLoanShr ℓ && !Ω.hasLoanMut ℓ && !Ω.hasBorrowMut ℓ

theorem State.validSubstLoan_of_validSubstLoanBool {Ω : State} {ℓ : Loan}
    (h : Ω.validSubstLoanBool ℓ = Bool.true := by decide) : Ω.ValidSubstLoan ℓ := by
  simp only [State.validSubstLoanBool, Bool.and_eq_true, Bool.not_eq_true'] at h
  exact Or.inr ⟨State.containsLoanShr_of_hasLoanShr_true h.1.1,
    State.not_containsLoanMut_of_hasLoanMut_false h.1.2,
    State.not_containsBorrowMut_of_hasBorrowMut_false h.2⟩

/-- Computable check for whether abstraction ID `absId` occurs in `Ω.abs`. -/
def State.hasAbsId (Ω : State) (absId : AbsId) : Bool :=
  Ω.abs.any (fun A => A.absId == absId)

theorem State.freshAbsId_of_hasAbsId_false {Ω : State} {absId : AbsId}
    (h : Ω.hasAbsId absId = Bool.false := by decide) : Ω.FreshAbsId absId := by
  simp only [State.hasAbsId, List.any_eq_false] at h
  rintro ⟨A, hA, rfl⟩
  exact h A hA (beq_self_eq_true A.absId)

/-- Enumerate all sub-holes rooted at `base` within a value `v`. -/
def Val.allSubHoles (base : Hole) : Val → List Hole
  | .pair v₀ v₁ => base :: v₀.allSubHoles (.step base .fst) ++ v₁.allSubHoles (.step base .snd)
  | .left v _ => base :: v.allSubHoles (.step base .left)
  | .right v _ => base :: v.allSubHoles (.step base .right)
  | .borrowMut _ v => base :: v.allSubHoles (.step base .borrowMut)
  | .loanShr _ v => base :: v.allSubHoles (.step base .loanShr)
  | _ => [base]

/-- Enumerate all holes in state `Ω` (both environment and region abstractions). -/
def State.allHoles (Ω : State) : List Hole :=
  let envHoles := (Iris.Std.FiniteMap.toList (M := StateF) Ω.env).flatMap fun (id, v) =>
    v.allSubHoles (.id id)
  let absHoles := Ω.abs.flatMap fun A =>
    A.vals.zipIdx.flatMap fun (v, idx) =>
      v.allSubHoles (.abs A.absId idx)
  envHoles ++ absHoles

/-- Find the hole of `loan^s ℓ` in `Ω`. -/
def State.findSharedLoanHole? (Ω : State) (ℓ : Loan) : Option Hole :=
  Ω.allHoles.find? fun h =>
    match Ω.lookup h with
    | some (.loanShr ℓ' _) => ℓ' == ℓ
    | _ => Bool.false

/-- Find the hole of `loan^m ℓ` in `Ω`. -/
def State.findMutLoanHole? (Ω : State) (ℓ : Loan) : Option Hole :=
  Ω.allHoles.find? fun h =>
    match Ω.lookup h with
    | some (.loanMut ℓ' _) => ℓ' == ℓ
    | _ => Bool.false

/-- Find an active (non-nested, non-abstraction) `borrow^m ℓ` hole in `Ω`. -/
def State.findMutBorrowHole? (Ω : State) (ℓ : Loan) : Option Hole :=
  Ω.allHoles.find? fun h =>
    match Ω.lookup h with
    | some (.borrowMut ℓ' _) => ℓ' == ℓ && !h.insideBorrowedValue && !h.insideAbs
    | _ => Bool.false

/-- Find an active (non-nested, non-abstraction) `borrow^s ℓ` hole in `Ω`. -/
def State.findShrBorrowHole? (Ω : State) (ℓ : Loan) : Option Hole :=
  Ω.allHoles.find? fun h =>
    match Ω.lookup h with
    | some (.borrowShr ℓ' _) => ℓ' == ℓ && !h.insideBorrowedValue && !h.insideAbs
    | _ => Bool.false

/-- Advance hole `h` past any outer `loan^s` wrappers when `k = .imm`. -/
def stripSharedLoans (Ω : State) (k : Cap) (h : Hole) : Val → Hole
  | .loanShr _ v =>
    if k == .imm then stripSharedLoans Ω k (.step h .loanShr) v else h
  | _ => h

/-- Computable place resolution `Ω ⊢ p ⇒^k h`. -/
def resolvePlace? (Ω : State) (k : Cap) : Place → Option Hole
  | .var x _ =>
    if (Ω (.var x)).isSome then some (.id (.var x)) else none
  | .proj p f =>
    match resolvePlace? Ω k p with
    | none => none
    | some h₀ =>
      let h := match Ω.lookup h₀ with | some v₀ => stripSharedLoans Ω k h₀ v₀ | none => h₀
      match f, Ω.lookup h with
      | .fst, some (.pair _ _) => some (.step h .fst)
      | .snd, some (.pair v₀ _) =>
        if v₀.sizeof == p.ty.fstSize then some (.step h .snd) else none
      | .left, some (.left _ _) => some (.step h .left)
      | .right, some (.right _ _) => some (.step h .right)
      | _, _ => none
  | .deref p =>
    match resolvePlace? Ω k p with
    | none => none
    | some h₀ =>
      let h := match Ω.lookup h₀ with | some v₀ => stripSharedLoans Ω k h₀ v₀ | none => h₀
      match Ω.lookup h with
      | some (.borrowMut _ _) =>
        if k == .imm || k == .mut then some (.step h .borrowMut) else none
      | some (.borrowShr ℓ _) =>
        if k == .imm then
          match Ω.findSharedLoanHole? ℓ with
          | some h_loan =>
            match Ω.lookup h_loan with
            | some (.loanShr ℓ' _) => if ℓ' == ℓ then some h_loan else none
            | _ => none
          | none => none
        else none
      | _ => none

theorem resolvePlaceIn_stripSharedLoans {Ω : State} {k : Cap} {p : Place} {h : Hole}
    (hp : ResolvePlaceIn Ω k p h) :
    ∀ v, Ω.lookup h = some v → ResolvePlaceIn Ω k p (stripSharedLoans Ω k h v)
  | .loanShr ℓ v, hlook => by
    simp only [stripSharedLoans]
    split
    · rename_i hk
      have hk_eq : k = .imm := eq_of_beq hk
      subst hk_eq
      have hp' : ResolvePlaceIn Ω .imm p (.step h .loanShr) := .sharedLoan hp hlook
      exact resolvePlaceIn_stripSharedLoans hp' v (by simp [State.lookup, hlook])
    · exact hp
  | .lit _, _ | .left _ _, _ | .right _ _, _ | .pair _ _, _ | .bot _, _
  | .loanMut _ _, _ | .borrowMut _ _, _ | .borrowShr _ _, _ | .borrowRes _ _, _
  | .sym _ _, _ | .ignored _, _ => hp

theorem resolvePlace_of_resolvePlace? {Ω : State} {k : Cap} {p : Place} {h : Hole}
    (hres : resolvePlace? Ω k p = some h := by decide) : ResolvePlace Ω k p h := by
  induction p generalizing h with
  | var x τ =>
    simp only [resolvePlace?] at hres
    split at hres <;> try contradiction
    rename_i hdom
    injection hres with hEq; subst hEq
    exact .base hdom
  | proj p f ih =>
    simp only [resolvePlace?] at hres
    cases hp : resolvePlace? Ω k p with
    | none => simp [hp] at hres
    | some h₀ =>
      simp only [hp] at hres
      have ih₀ : ResolvePlaceIn Ω k p (match Ω.lookup h₀ with | some v₀ => stripSharedLoans Ω k h₀ v₀ | none => h₀) := by
        cases hlook₀ : Ω.lookup h₀ with
        | none => exact .sub (ih hp)
        | some v₀ => exact resolvePlaceIn_stripSharedLoans (.sub (ih hp)) v₀ hlook₀
      generalize h_in : (match Ω.lookup h₀ with | some v₀ => stripSharedLoans Ω k h₀ v₀ | none => h₀) = h₁ at hres ih₀
      cases f
      · split at hres <;> try contradiction
        rename_i v₀ v₁ hlook₁
        injection hres with hEq; subst hEq
        exact .projPairFst ih₀ hlook₁
      · split at hres <;> try contradiction
        rename_i v₀ v₁ hlook₁
        split at hres <;> try contradiction
        rename_i hsz
        injection hres with hEq; subst hEq
        exact .projPairSnd ih₀ hlook₁ (eq_of_beq hsz)
      · split at hres <;> try contradiction
        rename_i v₀ τ₁ hlook₁
        injection hres with hEq; subst hEq
        exact .projSumLeft ih₀ hlook₁
      · split at hres <;> try contradiction
        rename_i v₀ τ₀ hlook₁
        injection hres with hEq; subst hEq
        exact .projSumRight ih₀ hlook₁
  | deref p ih =>
    simp only [resolvePlace?] at hres
    cases hp : resolvePlace? Ω k p with
    | none => simp [hp] at hres
    | some h₀ =>
      simp only [hp] at hres
      have ih₀ : ResolvePlaceIn Ω k p (match Ω.lookup h₀ with | some v₀ => stripSharedLoans Ω k h₀ v₀ | none => h₀) := by
        cases hlook₀ : Ω.lookup h₀ with
        | none => exact .sub (ih hp)
        | some v₀ => exact resolvePlaceIn_stripSharedLoans (.sub (ih hp)) v₀ hlook₀
      generalize h_in : (match Ω.lookup h₀ with | some v₀ => stripSharedLoans Ω k h₀ v₀ | none => h₀) = h₁ at hres ih₀
      split at hres <;> try contradiction
      · rename_i ℓ v₀ hlook₁
        split at hres <;> try contradiction
        rename_i hk
        injection hres with hEq; subst hEq
        have hk' : k = .imm ∨ k = .mut := by
          rcases Bool.or_eq_true_iff.mp hk with h₁ | h₂
          · exact Or.inl (eq_of_beq h₁)
          · exact Or.inr (eq_of_beq h₂)
        exact .derefMutBorrow hk' ih₀ hlook₁
      · rename_i ℓ τ_b hlook₁
        split at hres <;> try contradiction
        rename_i hk
        have hk_eq : k = .imm := eq_of_beq hk
        subst hk_eq
        split at hres <;> try contradiction
        rename_i h_loan hfind
        split at hres <;> try contradiction
        rename_i ℓ' v_loan hlook_loan
        split at hres <;> try contradiction
        rename_i hℓ
        have hℓ_eq : ℓ' = ℓ := eq_of_beq hℓ
        subst hℓ_eq
        injection hres with hEq; subst hEq
        exact .derefSharedBorrow ih₀ hlook₁ hlook_loan

/-- Computable place read `⊢ Ω(p) ⇒^k v`. -/
def readPlace? (Ω : State) (k : Cap) (p : Place) : Option Val :=
  match resolvePlace? Ω k p with
  | some h =>
    match Ω.lookup h with
    | some v => if decide (v.sizeof = p.ty.sizeof) then some v else none
    | none => none
  | none => none

theorem readPlace_of_readPlace? {Ω : State} {k : Cap} {p : Place} {v : Val}
    (hrd : readPlace? Ω k p = some v := by decide) : ReadPlace Ω k p v := by
  simp only [readPlace?] at hrd
  split at hrd <;> try contradiction
  rename_i h hres
  split at hrd <;> try contradiction
  rename_i w hlook
  split at hrd <;> try contradiction
  rename_i hsz
  injection hrd with hEq; subst hEq
  exact .mk (resolvePlace_of_resolvePlace? hres) hlook (of_decide_eq_true hsz)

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


end LeanDev.LLBCSharp
