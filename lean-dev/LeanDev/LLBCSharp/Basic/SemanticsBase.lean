/-
  Static/Symbolic Sub-Judgments and Pure-`State` Helpers for LLBC, LLBC+, and LLBC#:
  - Copy (`CopyVal`), Operand (`EvalOp`), and Rvalue (`EvalRval`) Evaluation
  - `MatchBranch`, Signature Projections (`ProjInput`, `ProjOutput`, `InitExtern`, `InstSig`), `EvalArgs`
  - Decidable State/Branch Equality, Freshness & Hole Helpers, `InitSym`, `FinalSym`
-/
import LeanDev.LLBCSharp.Basic.RefinementBase
import LeanDev.LLBCSharp.Basic.DataVal
import LeanDev.LLBCSharp.Basic.SemanticsDagBase

namespace LeanDev.LLBCSharp

/-! ## Copy, Operand, and Assignable Rvalue Evaluation Rules -/

/-- Mode-indexed copy judgment `Ω ⊢_m copy v = v'`
    (Figure 3 of `pdf/rules.pdf` and `Copy-Symbolic` in Figure 36 of arXiv:2404.02680). -/
inductive CopyVal (m : SymMode) (Ω : State) : Val → Val → Prop where
  /-- `Copy-Scalar`: `v` is a literal value (boolean, integer, unit). -/
  | scalar (l : Lit) :
      CopyVal m Ω (.lit l) (.lit l)

  /-- `Copy-RawPtr`: raw pointers are `Copy` in Rust. -/
  | rawPtr (bi off : Nat) (τ : Ty) :
      CopyVal m Ω (.rawPtr bi off τ) (.rawPtr bi off τ)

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
      `σ'` fresh in `Ω` and `τ.isCopy = true` implies `⊢ copy (σ : τ) = (σ' : τ)`. -/
  | sym {σ σ' : SymId} {τ : Ty}
      (hm : m = .llbcPlus ∨ m = .llbcSharp)
      (hfresh : Ω.FreshSym σ')
      (hcopy : τ.isCopy = Bool.true := by rfl) :
      CopyVal m Ω (.sym σ τ) (.sym σ' τ)

theorem CopyVal.sizeof_eq {m : SymMode} {Ω : State} {v v' : Val}
    (h : CopyVal m Ω v v') : v'.sizeof = v.sizeof := by
  induction h with
  | scalar _ | rawPtr _ _ _ | sharedBorrow _ _ | sym _ _ _ => rfl
  | sharedLoan _ ih => exact ih
  | sumLeft _ ih | sumRight _ ih => simp [Val.sizeof, ih]
  | pair _ _ _ ih₀ ih₁ => simp [Val.sizeof, ih₀, ih₁]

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

/-- Whether loan identifier `ℓ` appears in any value or projector of `A ρ` for any region `ρ`. -/
def AbsMap.containsLoan (A : RegionVar → List Val × List AbsProj) (ℓ : Loan) : Prop :=
  ∃ ρ, (∃ w ∈ (A ρ).1, w.containsLoan ℓ = Bool.true) ∨
       (∃ p ∈ (A ρ).2, p.containsLoan ℓ = Bool.true)

/-- Whether symbolic value `σ` appears in any value or projector of `A ρ` for any region `ρ`. -/
def AbsMap.containsSym (A : RegionVar → List Val × List AbsProj) (σ : SymId) : Prop :=
  ∃ ρ, (∃ w ∈ (A ρ).1, w.containsSym σ = Bool.true) ∨
       (∃ p ∈ (A ρ).2, p.containsSym σ = Bool.true)

/-- Disjointness of generated symbolic value IDs and loan IDs between two `ProjOutput` derivations. -/
def DisjProjOutput (v₀ : Val) (A₀ : RegionVar → List Val × List AbsProj)
    (v₁ : Val) (A₁ : RegionVar → List Val × List AbsProj) : Prop :=
  (∀ σ, (v₀.containsSym σ = Bool.true ∨ AbsMap.containsSym A₀ σ) →
    v₁.containsSym σ = Bool.false ∧ ¬ AbsMap.containsSym A₁ σ) ∧
  (∀ ℓ, (v₀.containsLoan ℓ = Bool.true ∨ AbsMap.containsLoan A₀ ℓ) →
    v₁.containsLoan ℓ = Bool.false ∧ ¬ AbsMap.containsLoan A₁ ℓ)

/-- Whether loan identifier `ℓ` appears in any projector of a pipe projector map `P`. -/
def PipeProjMap.containsLoan (P : RegionVar → List AbsProj) (ℓ : Loan) : Prop :=
  ∃ ρ, ∃ p ∈ P ρ, p.containsLoan ℓ = Bool.true

/-- Whether symbolic value `σ` appears in any projector of a pipe projector map `P`. -/
def PipeProjMap.containsSym (P : RegionVar → List AbsProj) (σ : SymId) : Prop :=
  ∃ ρ, ∃ p ∈ P ρ, p.containsSym σ = Bool.true

/-- Disjointness of generated symbolic value IDs and loan IDs between two `ProjOutputNested` derivations. -/
def DisjProjOutputNested (v₀ : Val) (A₀ : RegionVar → List Val × List AbsProj) (P₀ : RegionVar → List AbsProj)
    (v₁ : Val) (A₁ : RegionVar → List Val × List AbsProj) (P₁ : RegionVar → List AbsProj) : Prop :=
  (∀ σ, (v₀.containsSym σ = Bool.true ∨ AbsMap.containsSym A₀ σ ∨ PipeProjMap.containsSym P₀ σ) →
    v₁.containsSym σ = Bool.false ∧ ¬ AbsMap.containsSym A₁ σ ∧ ¬ PipeProjMap.containsSym P₁ σ) ∧
  (∀ ℓ, (v₀.containsLoan ℓ = Bool.true ∨ AbsMap.containsLoan A₀ ℓ ∨ PipeProjMap.containsLoan P₀ ℓ) →
    v₁.containsLoan ℓ = Bool.false ∧ ¬ AbsMap.containsLoan A₁ ℓ ∧ ¬ PipeProjMap.containsLoan P₁ ℓ)

/-- Disjointness of generated symbolic value IDs and loan IDs between a head `ProjOutputNested`
    and a tail `ProjOutputNestedList`. -/
def DisjProjOutputNestedList (v₀ : Val) (A₀ : RegionVar → List Val × List AbsProj) (P₀ : RegionVar → List AbsProj)
    (vs₁ : List Val) (A₁ : RegionVar → List Val × List AbsProj) (P₁ : RegionVar → List AbsProj) : Prop :=
  (∀ σ, (v₀.containsSym σ = Bool.true ∨ AbsMap.containsSym A₀ σ ∨ PipeProjMap.containsSym P₀ σ) →
    (vs₁.any (fun v => v.containsSym σ)) = Bool.false ∧ ¬ AbsMap.containsSym A₁ σ ∧ ¬ PipeProjMap.containsSym P₁ σ) ∧
  (∀ ℓ, (v₀.containsLoan ℓ = Bool.true ∨ AbsMap.containsLoan A₀ ℓ ∨ PipeProjMap.containsLoan P₀ ℓ) →
    (vs₁.any (fun v => v.containsLoan ℓ)) = Bool.false ∧ ¬ AbsMap.containsLoan A₁ ℓ ∧ ¬ PipeProjMap.containsLoan P₁ ℓ)

/-- Disjointness of loan IDs across main and pipe region maps. -/
def DisjAbsNestedLoan (A₀ : RegionVar → List Val × List AbsProj) (P₀ : RegionVar → List AbsProj)
    (A₁ : RegionVar → List Val × List AbsProj) (P₁ : RegionVar → List AbsProj) : Prop :=
  ∀ ℓ, (AbsMap.containsLoan A₀ ℓ ∨ PipeProjMap.containsLoan P₀ ℓ) →
    ¬ AbsMap.containsLoan A₁ ℓ ∧ ¬ PipeProjMap.containsLoan P₁ ℓ

/-- Disjointness of symbolic IDs across main and pipe region maps. -/
def DisjAbsNestedSym (A₀ : RegionVar → List Val × List AbsProj) (P₀ : RegionVar → List AbsProj)
    (A₁ : RegionVar → List Val × List AbsProj) (P₁ : RegionVar → List AbsProj) : Prop :=
  ∀ σ, (AbsMap.containsSym A₀ σ ∨ PipeProjMap.containsSym P₀ σ) →
    ¬ AbsMap.containsSym A₁ σ ∧ ¬ PipeProjMap.containsSym P₁ σ

/-- Disjointness of generated symbolic value IDs and loan IDs between a head `ProjOutput`
    and a tail `ProjOutputList`. -/
def DisjProjOutputList (v₀ : Val) (A₀ : RegionVar → List Val × List AbsProj)
    (vs₁ : List Val) (A₁ : RegionVar → List Val × List AbsProj) : Prop :=
  (∀ σ, (v₀.containsSym σ = Bool.true ∨ AbsMap.containsSym A₀ σ) →
    (vs₁.any (fun v => v.containsSym σ)) = Bool.false ∧ ¬ AbsMap.containsSym A₁ σ) ∧
  (∀ ℓ, (v₀.containsLoan ℓ = Bool.true ∨ AbsMap.containsLoan A₀ ℓ) →
    (vs₁.any (fun v => v.containsLoan ℓ)) = Bool.false ∧ ¬ AbsMap.containsLoan A₁ ℓ)

/-- Disjointness of generated loan IDs between two region-abstraction maps `A₀` and `A₁`. -/
def DisjAbsLoan (A₀ A₁ : RegionVar → List Val × List AbsProj) : Prop :=
  ∀ ℓ, AbsMap.containsLoan A₀ ℓ → ¬ AbsMap.containsLoan A₁ ℓ

/-- Disjointness of generated symbolic value IDs between two region-abstraction maps `A₀` and `A₁`. -/
def DisjAbsSym (A₀ A₁ : RegionVar → List Val × List AbsProj) : Prop :=
  ∀ σ, AbsMap.containsSym A₀ σ → ¬ AbsMap.containsSym A₁ σ

/-- Whether a type is a pair type `.pair _ _`. -/
def Ty.isPair : Ty → Bool
  | .pair _ _ => Bool.true
  | _ => Bool.false

/-- Whether a type is an ADT or sum type eligible for symbolic borrow/loan projection (`symProj`). -/
def Ty.isSymProjHead : Ty → Bool
  | .adt _ | .sum _ _ => Bool.true
  | _ => Bool.false

theorem Ty.canUnfoldShared_hasMutBorrows_false :
    ∀ {τ : Ty}, τ.canUnfoldShared = Bool.true → τ.hasMutBorrows = Bool.false
  | .bool, _ | .int, _ | .unit, _ => rfl
  | .pair _ _, h => by
      simp only [Ty.canUnfoldShared, Bool.and_eq_true] at h
      simp only [Ty.hasMutBorrows, Bool.or_eq_false_iff]
      exact ⟨canUnfoldShared_hasMutBorrows_false h.1, canUnfoldShared_hasMutBorrows_false h.2⟩
  | .ref _ τ₀, h => by
      dsimp only [Ty.canUnfoldShared] at h
      exact canUnfoldShared_hasMutBorrows_false (τ := τ₀) h
  | .rawPtr _, h | .refMut _ _, h | .sum _ _, h | .unsafeCell _, h | .adt _, h => by
      simp [Ty.canUnfoldShared] at h

theorem Ty.canUnfoldShared_noRawPtrRegions :
    ∀ {τ : Ty}, τ.canUnfoldShared = Bool.true → τ.noRawPtrRegions = Bool.true
  | .bool, _ | .int, _ | .unit, _ => rfl
  | .pair _ _, h => by
      simp only [Ty.canUnfoldShared, Bool.and_eq_true] at h
      simp only [Ty.noRawPtrRegions, Bool.and_eq_true]
      exact ⟨canUnfoldShared_noRawPtrRegions h.1, canUnfoldShared_noRawPtrRegions h.2⟩
  | .ref _ τ₀, h => by
      dsimp only [Ty.canUnfoldShared] at h
      exact canUnfoldShared_noRawPtrRegions (τ := τ₀) h
  | .rawPtr _, h | .refMut _ _, h | .sum _ _, h | .unsafeCell _, h | .adt _, h => by
      simp [Ty.canUnfoldShared] at h

theorem EqUpToRegions.canUnfoldShared_eq {τ₁ τ₂ : Ty} (h : EqUpToRegions τ₁ τ₂) :
    τ₁.canUnfoldShared = τ₂.canUnfoldShared := by
  induction h <;> simp [Ty.canUnfoldShared, *]

/-- Project input borrows and symbolic projectors for region `ρ`
    (`proj_input ρ (v : τ) = (vals, projs)`). -/
inductive ProjInput (Ω : State) (ρ : RegionVar) :
    Val → Ty → List Val → List AbsProj → Prop where
  /-- `ProjInput-Ignore`: `ρ ∉ τ` implies `proj_input ρ (v : τ) = ([], [])`. -/
  | ignore {v : Val} {τ : Ty}
      (hnoReg : τ.containsRegion ρ = Bool.false) :
      ProjInput Ω ρ v τ [] []

  /-- `ProjInput-Pair`: combines `proj_input` of `(v₀, v₁) : (τ₀, τ₁)`. -/
  | pair {v₀ v₁ : Val} {τ₀ τ₁ : Ty}
      {vals₀ vals₁ : List Val} {projs₀ projs₁ : List AbsProj}
      (h₀ : ProjInput Ω ρ v₀ τ₀ vals₀ projs₀)
      (h₁ : ProjInput Ω ρ v₁ τ₁ vals₁ projs₁) :
      ProjInput Ω ρ (.pair v₀ v₁) (.pair τ₀ τ₁) (vals₀ ++ vals₁) (projs₀ ++ projs₁)

  /-- `ProjInput-Sum-Left`: projects the active left branch `v : τ₀` of `τ₀ + τ₁`. -/
  | sumLeft {v : Val} {τ₁' τ₀ τ₁ : Ty} {vals : List Val} {projs : List AbsProj}
      (hinner : ProjInput Ω ρ v τ₀ vals projs)
      (heq₁ : EqUpToRegions τ₁' τ₁)
      (hnoMut : giveBackDataTy? [ρ] (.sum τ₀ τ₁) = none := by rfl) :
      ProjInput Ω ρ (.left v τ₁') (.sum τ₀ τ₁) vals projs

  /-- `ProjInput-Sum-Right`: projects the active right branch `v : τ₁` of `τ₀ + τ₁`. -/
  | sumRight {v : Val} {τ₀' τ₀ τ₁ : Ty} {vals : List Val} {projs : List AbsProj}
      (hinner : ProjInput Ω ρ v τ₁ vals projs)
      (heq₀ : EqUpToRegions τ₀' τ₀)
      (hnoMut : giveBackDataTy? [ρ] (.sum τ₀ τ₁) = none := by rfl) :
      ProjInput Ω ρ (.right v τ₀') (.sum τ₀ τ₁) vals projs

  /-- `ProjInput-Shared`: `no borrows ∈ τ` implies `proj_input ρ (borrow^s ℓ : &^ρ τ) = ([borrow^s ℓ], [])`. -/
  | shared {ℓ : Loan} {τ : Ty}
      (hnoBor : τ.hasBorrows = Bool.false) :
      ProjInput Ω ρ (.borrowShr ℓ τ) (.ref ρ τ) [.borrowShr ℓ τ] []

  /-- `ProjInput-SharedOpaque`: opaque shared borrow `&^ρ_b τ_in` where `τ_in.flatMut = true`,
      `τ_in.hasBorrows = true`, and `τ_in.hasTopRef = false`. -/
  | sharedOpaque {ℓ : Loan} {ρ_b : RegionVar} {τ_b τ_in : Ty}
      (hmem : ρ = ρ_b ∨ τ_in.containsRegion ρ = Bool.true)
      (hflat : τ_in.flatMut = Bool.true)
      (hbor : τ_in.hasBorrows = Bool.true)
      (heq : EqUpToRegions τ_b τ_in)
      (hnoTopRef : τ_in.hasTopRef = Bool.false := by decide) :
      ProjInput Ω ρ (.borrowShr ℓ τ_b) (.ref ρ_b τ_in)
        (if ρ == ρ_b then [.borrowShr ℓ τ_in] else []) []

  /-- `ProjInput-SharedNested`: nested shared borrow `&^ρ_b τ_in` where `τ_in.canUnfoldShared = true`
      and `τ_in.hasBorrows = true`, unfolding into the shared loan value `v_shr` in `Ω`. -/
  | sharedNested {ℓ : Loan} {ρ_b : RegionVar} {τ_b τ_in : Ty} {v_shr : Val}
      {vals_in : List Val} {projs_in : List AbsProj}
      (hbor : τ_in.hasBorrows = Bool.true)
      (hunf : τ_in.canUnfoldShared = Bool.true)
      (heq : EqUpToRegions τ_b τ_in)
      (hfind : Ω.findSharedLoanVal? ℓ = some v_shr)
      (hinner : ProjInput Ω ρ v_shr τ_in vals_in projs_in) :
      ProjInput Ω ρ (.borrowShr ℓ τ_b) (.ref ρ_b τ_in)
        ((if ρ == ρ_b then [.borrowShr ℓ τ_in] else []) ++ vals_in) projs_in

  /-- `ProjInput-Mut`: `no borrows ∈ v` implies `proj_input ρ (borrow^m ℓ v : &^ρ mut τ) = ([borrow^m ℓ _], [])`. -/
  | mut {ℓ : Loan} {v : Val} {τ : Ty}
      (hnoBor : v.hasNoBorrows = Bool.true) :
      ProjInput Ω ρ (.borrowMut ℓ v) (.refMut ρ τ) [.borrowMut ℓ (.ignored τ)] []

  /-- `ProjInput-SymProj`: borrow-bearing symbolic value `.symB σ τ_sv` at region `ρ ∈ τ`. -/
  | symProj {σ : SymId} {τ_sv τ : Ty}
      (hreg : τ.containsRegion ρ = Bool.true)
      (hflat : τ.flatMut = Bool.true)
      (heq : EqUpToRegions τ_sv τ)
      (hhead : τ.isSymProjHead = Bool.true := by rfl)
      (hnoRefInRef : τ.noRefInRef = Bool.true := by decide) :
      ProjInput Ω ρ (.symB σ τ_sv) τ [] [.projBorrows σ τ [ρ]]

/-- Project input borrows and symbolic projectors across `(vs, τs)` for region `ρ`. -/
inductive ProjInputs (Ω : State) (ρ : RegionVar) :
    List Val → List Ty → List Val → List AbsProj → Prop where
  | nil :
      ProjInputs Ω ρ [] [] [] []
  | cons {v : Val} {vs : List Val} {τ : Ty} {τs : List Ty}
      {vals₁ vals₂ : List Val} {projs₁ projs₂ : List AbsProj}
      (hhead : ProjInput Ω ρ v τ vals₁ projs₁)
      (htail : ProjInputs Ω ρ vs τs vals₂ projs₂) :
      ProjInputs Ω ρ (v :: vs) (τ :: τs) (vals₁ ++ vals₂) (projs₁ ++ projs₂)

/-- Flatten a `ProjInput` result value into the list of active borrow values it contributes
    to a region abstraction (dropping `.ignored` and flattening `.pair`). -/
def Val.flattenProjInput : Val → List Val
  | .ignored _ => []
  | .pair v₀ v₁ => v₀.flattenProjInput ++ v₁.flattenProjInput
  | v => [v]

/-- Typing invariant on a call-site argument value `v` with respect to parameter type `τ` and
    signature regions `regions` in state `Ω`
    (Figures 41–44 & Lemma D.6 of arXiv:2404.02680 + Stage 1a projectors). -/
inductive WellTypedArg (Ω : State) (regions : List RegionVar) :
    Val → Ty → Prop where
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

  /-- Left sum argument `Left v τ₁'` for `τ₀ + τ₁`. -/
  | sumLeft {v : Val} {τ₁' τ₀ τ₁ : Ty}
      (hinner : WellTypedArg Ω regions v τ₀)
      (heq₁ : EqUpToRegions τ₁' τ₁) :
      WellTypedArg Ω regions (.left v τ₁') (.sum τ₀ τ₁)

  /-- Right sum argument `Right v τ₀'` for `τ₀ + τ₁`. -/
  | sumRight {v : Val} {τ₀' τ₀ τ₁ : Ty}
      (hinner : WellTypedArg Ω regions v τ₁)
      (heq₀ : EqUpToRegions τ₀' τ₀) :
      WellTypedArg Ω regions (.right v τ₀') (.sum τ₀ τ₁)

  /-- Shared borrow argument `borrow^s ℓ` for `&^ρ τ`, backed by a plain shared loan in `Ω`. -/
  | shared {ℓ : Loan} {ρ : RegionVar} {τ : Ty} {h_loan : Hole} {v_shr : Val}
      (hmem : ρ ∈ regions)
      (hnoBor : τ.hasBorrows = Bool.false)
      (hloan : Ω.lookup h_loan = some (.loanShr ℓ v_shr))
      (hplain : v_shr.isPlainVal = Bool.true)
      (hsize : v_shr.sizeof = τ.sizeof := by rfl)
      (hty : v_shr.ty = τ := by first | rfl | assumption) :
      WellTypedArg Ω regions (.borrowShr ℓ τ) (.ref ρ τ)

  /-- Opaque shared borrow argument `borrow^s ℓ τ_b` for `&^ρ_b τ_in` backed by `loan^s ℓ (symB σ τ_sv)`. -/
  | sharedOpaque {ℓ : Loan} {ρ_b : RegionVar} {τ_b τ_in τ_sv : Ty} {h_loan : Hole} {σ : SymId}
      (hmem : ρ_b ∈ regions)
      (hbor : τ_in.hasBorrows = Bool.true)
      (hflat : τ_in.flatMut = Bool.true)
      (hloan : Ω.lookup h_loan = some (.loanShr ℓ (.symB σ τ_sv)))
      (heq_b : EqUpToRegions τ_b τ_in)
      (heq_sv : EqUpToRegions τ_sv τ_in)
      (hnoRawPtr : τ_in.noRawPtrRegions = Bool.true := by decide)
      (hnoTopRef : τ_in.hasTopRef = Bool.false := by decide) :
      WellTypedArg Ω regions (.borrowShr ℓ τ_b) (.ref ρ_b τ_in)

  /-- Nested shared borrow argument `borrow^s ℓ τ_b` for `&^ρ_b τ_in` with `τ_in.canUnfoldShared = true`,
      backed by `loan^s ℓ v_shr` where `v_shr` is well-typed at `τ_in`. -/
  | sharedNested {ℓ : Loan} {ρ_b : RegionVar} {τ_b τ_in : Ty} {h_loan : Hole} {v_shr : Val}
      (hmem : ρ_b ∈ regions)
      (hbor : τ_in.hasBorrows = Bool.true)
      (hunf : τ_in.canUnfoldShared = Bool.true)
      (hloan : Ω.lookup h_loan = some (.loanShr ℓ v_shr))
      (hinner : WellTypedArg Ω regions v_shr τ_in)
      (heq_b : EqUpToRegions τ_b τ_in) :
      WellTypedArg Ω regions (.borrowShr ℓ τ_b) (.ref ρ_b τ_in)

  /-- Mutable borrow argument `borrow^m ℓ v₀` for `&^ρ mut τ` with plain inner value `v₀`. -/
  | mut {ℓ : Loan} {v₀ : Val} {ρ : RegionVar} {τ : Ty}
      (hmem : ρ ∈ regions)
      (hnoBor : τ.hasBorrows = Bool.false)
      (hplain : v₀.isPlainVal = Bool.true)
      (hsize : v₀.sizeof = τ.sizeof := by rfl)
      (hty : v₀.ty = τ := by first | rfl | assumption) :
      WellTypedArg Ω regions (.borrowMut ℓ v₀) (.refMut ρ τ)

  /-- Borrow-bearing symbolic argument `symB σ τ_sv` for `τ` with `τ.flatMut = true`. -/
  | symProj {σ : SymId} {τ_sv τ : Ty}
      (hbor : τ.hasBorrows = Bool.true)
      (hflat : τ.flatMut = Bool.true)
      (hregs : ∀ r, τ.containsRegion r = Bool.true → r ∈ regions)
      (heq : EqUpToRegions τ_sv τ)
      (hhead : τ.isSymProjHead = Bool.true := by rfl)
      (hnoRefInRef : τ.noRefInRef = Bool.true := by decide)
      (hnoRawPtr : τ.noRawPtrRegions = Bool.true := by decide) :
      WellTypedArg Ω regions (.symB σ τ_sv) τ

  /-- `'static` shared borrow argument `borrow^s ℓ τ` for `&'static τ` (`!τ.hasBorrows`),
      backed by `.loanShr ℓ v_shr` at some hole `h_loan` inside a `'static` abstraction of `Ω`. -/
  | staticShared {ℓ : Loan} {τ : Ty} {h_loan : Hole} {v_shr : Val}
      (hnoBor : τ.hasBorrows = Bool.false)
      (hinStatic : h_loan.insideStaticAbs Ω = Bool.true)
      (hloan : Ω.lookup h_loan = some (.loanShr ℓ v_shr))
      (hplain : v_shr.isPlainVal = Bool.true)
      (hsize : v_shr.sizeof = τ.sizeof := by rfl)
      (hty : v_shr.ty = τ := by first | rfl | assumption)
      (hnr : τ.noRawPtrRegions = Bool.true := by decide) :
      WellTypedArg Ω regions (.borrowShr ℓ τ) (.ref staticRegion τ)

  /-- `'static` mutable borrow argument `borrow^m ℓ v₀` for `&'static mut τ` (`!τ.hasBorrows`),
      backed by `.loanMut ℓ τ ∈ A.vals` in some `A ∈ Ω.abs` with `A.isStatic = true`. -/
  | staticMut {ℓ : Loan} {v₀ : Val} {τ : Ty} {A : RegionAbs}
      (hnoBor : τ.hasBorrows = Bool.false)
      (hA : A ∈ Ω.abs)
      (hstatic : A.isStatic = Bool.true)
      (hloan : .loanMut ℓ τ ∈ A.vals)
      (hplain : v₀.isPlainVal = Bool.true)
      (hsize : v₀.sizeof = τ.sizeof := by rfl)
      (hty : v₀.ty = τ := by first | rfl | assumption)
      (hnr : τ.noRawPtrRegions = Bool.true := by decide) :
      WellTypedArg Ω regions (.borrowMut ℓ v₀) (.refMut staticRegion τ)

/-- Well-typedness of a call-site argument with Stage 1b nested `&^ρ' mut τ_in` support.
    When `allowAnySymHead = Bool.true` (inside a nested mutable borrow), arbitrary
    `flatMut` symbolic values `.symB σ τ_sv` are permitted. -/
inductive WellTypedArgNested (Ω : State) (regions : List RegionVar) :
    Bool → Val → Ty → Prop where
  | base {allowAny : Bool} {v : Val} {τ : Ty}
      (h : WellTypedArg Ω regions v τ) :
      WellTypedArgNested Ω regions allowAny v τ
  | pair {allowAny : Bool} {v₀ v₁ : Val} {τ₀ τ₁ : Ty}
      (h₀ : WellTypedArgNested Ω regions allowAny v₀ τ₀)
      (h₁ : WellTypedArgNested Ω regions allowAny v₁ τ₁) :
      WellTypedArgNested Ω regions allowAny (.pair v₀ v₁) (.pair τ₀ τ₁)
  | sumLeft {allowAny : Bool} {v : Val} {τ₁' τ₀ τ₁ : Ty}
      (hinner : WellTypedArgNested Ω regions allowAny v τ₀)
      (heq₁ : EqUpToRegions τ₁' τ₁) :
      WellTypedArgNested Ω regions allowAny (.left v τ₁') (.sum τ₀ τ₁)
  | sumRight {allowAny : Bool} {v : Val} {τ₀' τ₀ τ₁ : Ty}
      (hinner : WellTypedArgNested Ω regions allowAny v τ₁)
      (heq₀ : EqUpToRegions τ₀' τ₀) :
      WellTypedArgNested Ω regions allowAny (.right v τ₀') (.sum τ₀ τ₁)
  | mutNested {allowAny : Bool} {ℓ : Loan} {v_in : Val} {ρ' : RegionVar} {τ_in : Ty}
      (hmem : ρ' ∈ regions)
      (hbor : τ_in.hasBorrows = Bool.true)
      (hflat : τ_in.flatMut = Bool.true)
      (hnoSelf : τ_in.containsRegion ρ' = Bool.false)
      (hinner : WellTypedArgNested Ω regions Bool.true v_in τ_in) :
      WellTypedArgNested Ω regions allowAny (.borrowMut ℓ v_in) (.refMut ρ' τ_in)
  | symProjInner {σ : SymId} {τ_sv τ : Ty}
      (hbor : τ.hasBorrows = Bool.true)
      (hflat : τ.flatMut = Bool.true)
      (hregs : ∀ r, τ.containsRegion r = Bool.true → r ∈ regions)
      (heq : EqUpToRegions τ_sv τ)
      (hnoRefInRef : τ.noRefInRef = Bool.true := by decide)
      (hnoRawPtr : τ.noRawPtrRegions = Bool.true := by decide) :
      WellTypedArgNested Ω regions Bool.true (.symB σ τ_sv) τ

/-- Well-typedness across argument lists with Stage 1b nested `&^ρ' mut` support. -/
inductive WellTypedArgsNested (Ω : State) (regions : List RegionVar) :
    List Val → List Ty → Prop where
  | nil :
      WellTypedArgsNested Ω regions [] []
  | cons {v : Val} {vs : List Val} {τ : Ty} {τs : List Ty}
      (hhead : WellTypedArgNested Ω regions Bool.false v τ)
      (htail : WellTypedArgsNested Ω regions vs τs) :
      WellTypedArgsNested Ω regions (v :: vs) (τ :: τs)

/-- Project call-site input borrows and projectors with Stage 1b nested `&^ρ' mut τ_in` support,
    returning `(directVals, nestedVals, mainProjs, pipeProjs)` for region `ρ` so direct `&^ρ mut`
    parameters always precede nested inner `&^ρ mut` slots in `A_main(ρ).vals`. -/
inductive ProjInputNested (Ω : State) (ρ : RegionVar) :
    Bool → Val → Ty → List Val → List Val → List AbsProj → List AbsProj → Prop where
  | base {allowAny : Bool} {v : Val} {τ : Ty} {vals : List Val} {projs : List AbsProj}
      (h : ProjInput Ω ρ v τ vals projs) :
      ProjInputNested Ω ρ allowAny v τ vals [] projs []
  | pair {allowAny : Bool} {v₀ v₁ : Val} {τ₀ τ₁ : Ty}
      {dir₀ dir₁ nest₀ nest₁ : List Val} {projs₀ projs₁ pipe₀ pipe₁ : List AbsProj}
      (h₀ : ProjInputNested Ω ρ allowAny v₀ τ₀ dir₀ nest₀ projs₀ pipe₀)
      (h₁ : ProjInputNested Ω ρ allowAny v₁ τ₁ dir₁ nest₁ projs₁ pipe₁) :
      ProjInputNested Ω ρ allowAny (.pair v₀ v₁) (.pair τ₀ τ₁)
        (dir₀ ++ dir₁) (nest₀ ++ nest₁) (projs₀ ++ projs₁) (pipe₀ ++ pipe₁)
  | sumLeft {allowAny : Bool} {v : Val} {τ₁' τ₀ τ₁ : Ty}
      {dir nest : List Val} {projs pipe : List AbsProj}
      (hinner : ProjInputNested Ω ρ allowAny v τ₀ dir nest projs pipe)
      (heq₁ : EqUpToRegions τ₁' τ₁)
      (hnoMut : giveBackDataTy? [ρ] (.sum τ₀ τ₁) = none := by rfl) :
      ProjInputNested Ω ρ allowAny (.left v τ₁') (.sum τ₀ τ₁) dir nest projs pipe
  | sumRight {allowAny : Bool} {v : Val} {τ₀' τ₀ τ₁ : Ty}
      {dir nest : List Val} {projs pipe : List AbsProj}
      (hinner : ProjInputNested Ω ρ allowAny v τ₁ dir nest projs pipe)
      (heq₀ : EqUpToRegions τ₀' τ₀)
      (hnoMut : giveBackDataTy? [ρ] (.sum τ₀ τ₁) = none := by rfl) :
      ProjInputNested Ω ρ allowAny (.right v τ₀') (.sum τ₀ τ₁) dir nest projs pipe
  | mutNested {allowAny : Bool} {ℓ : Loan} {v_in : Val} {ρ' : RegionVar} {τ_in : Ty}
      {innerDir innerNest : List Val} {innerProjs pipeInnerProjs : List AbsProj}
      (hbor : τ_in.hasBorrows = Bool.true)
      (hflat : τ_in.flatMut = Bool.true)
      (hnoSelf : τ_in.containsRegion ρ' = Bool.false)
      (hinner : ProjInputNested Ω ρ Bool.true v_in τ_in innerDir innerNest innerProjs pipeInnerProjs) :
      ProjInputNested Ω ρ allowAny (.borrowMut ℓ v_in) (.refMut ρ' τ_in)
        (if ρ == ρ' then [.borrowMut ℓ (.ignored τ_in)] else [])
        (if ρ == ρ' then [] else innerDir ++ innerNest)
        (if ρ == ρ' then [] else innerProjs)
        (if ρ != ρ' && τ_in.containsRegion ρ then [.pendingProjLoans ℓ τ_in [ρ]] ++ pipeInnerProjs else [])
  | symProjInner {σ : SymId} {τ_sv τ : Ty}
      (hreg : τ.containsRegion ρ = Bool.true)
      (hflat : τ.flatMut = Bool.true)
      (heq : EqUpToRegions τ_sv τ)
      (hnoRefInRef : τ.noRefInRef = Bool.true := by decide) :
      ProjInputNested Ω ρ Bool.true (.symB σ τ_sv) τ [] [] [.projBorrows σ τ [ρ]] []

/-- Project input borrows and projectors across `(vs, τs)` with Stage 1b nested support,
    returning `(directVals, nestedVals, mainProjs, pipeProjs)`. -/
inductive ProjInputsNested (Ω : State) (ρ : RegionVar) :
    List Val → List Ty → List Val → List Val → List AbsProj → List AbsProj → Prop where
  | nil :
      ProjInputsNested Ω ρ [] [] [] [] [] []
  | cons {v : Val} {vs : List Val} {τ : Ty} {τs : List Ty}
      {dir₁ dir₂ nest₁ nest₂ : List Val} {projs₁ projs₂ pipe₁ pipe₂ : List AbsProj}
      (hhead : ProjInputNested Ω ρ Bool.false v τ dir₁ nest₁ projs₁ pipe₁)
      (htail : ProjInputsNested Ω ρ vs τs dir₂ nest₂ projs₂ pipe₂) :
      ProjInputsNested Ω ρ (v :: vs) (τ :: τs)
        (dir₁ ++ dir₂) (nest₁ ++ nest₂) (projs₁ ++ projs₂) (pipe₁ ++ pipe₂)

/-- Well-typedness across argument lists `(argVals, paramTys)`. -/
inductive WellTypedArgs (Ω : State) (regions : List RegionVar) :
    List Val → List Ty → Prop where
  | nil :
      WellTypedArgs Ω regions [] []
  | cons {v : Val} {vs : List Val} {τ : Ty} {τs : List Ty}
      (hhead : WellTypedArg Ω regions v τ)
      (htail : WellTypedArgs Ω regions vs τs) :
      WellTypedArgs Ω regions (v :: vs) (τ :: τs)

/-- Generate output value and region-abstraction loans/projectors for a return/input type `τ`
    (`proj_output \vec{ρ} τ = (v, A(ρ))`, Figure 42 + Stage 1a `symProj`). -/
inductive ProjOutput (Ω : State) : Ty → Val → (RegionVar → List Val × List AbsProj) → Prop where
  /-- `ProjOutput-Symbolic`: `no borrows ∈ τ` and `σ` fresh implies `proj_output τ = (σ : τ, ∅)`. -/
  | symbolic {τ : Ty} {σ : SymId}
      (hnoBor : τ.hasBorrows = Bool.false)
      (hfresh : Ω.FreshSym σ) :
      ProjOutput Ω τ (.sym σ τ) (fun _ => ([], []))

  /-- `ProjOutput-Pair`: combines `proj_output` of `τ₀` and `τ₁` with disjoint fresh IDs. -/
  | pair {τ₀ τ₁ : Ty} {v₀ v₁ : Val} {A₀ A₁ : RegionVar → List Val × List AbsProj}
      (h₀ : ProjOutput Ω τ₀ v₀ A₀)
      (h₁ : ProjOutput Ω τ₁ v₁ A₁)
      (hdisj : DisjProjOutput v₀ A₀ v₁ A₁) :
      ProjOutput Ω (.pair τ₀ τ₁) (.pair v₀ v₁) (fun ρ => ((A₀ ρ).1 ++ (A₁ ρ).1, (A₀ ρ).2 ++ (A₁ ρ).2))

  /-- `ProjOutput-Shared`: `τ.flatMut = true` and `σ, ℓ` fresh implies
      `proj_output (&^ρ τ) = (borrow^s ℓ, {ρ ↦ [loan^s ℓ (mkSym σ τ)]})`. -/
  | shared {ρ : RegionVar} {τ : Ty} {σ : SymId} {ℓ : Loan}
      (hflat : τ.flatMut = Bool.true)
      (hfreshSym : Ω.FreshSym σ)
      (hfreshLoan : Ω.FreshLoan ℓ)
      (hnoRefInRef : τ.noRefInRef = Bool.true := by decide)
      (hnoTopRef : τ.hasTopRef = Bool.false := by decide) :
      ProjOutput Ω (.ref ρ τ) (.borrowShr ℓ τ)
        (fun ρ' => (if ρ' == ρ then [.loanShr ℓ (Val.mkSym σ τ)] else [], []))

  /-- `ProjOutput-SharedUnfold`: recursive shared reference `&^ρ τ` with `τ.canUnfoldShared = true`
      and `τ.hasBorrows = true`. -/
  | sharedUnfold {ρ : RegionVar} {τ : Ty} {ℓ : Loan} {v_in : Val}
      {A_in : RegionVar → List Val × List AbsProj}
      (hbor : τ.hasBorrows = Bool.true)
      (hunf : τ.canUnfoldShared = Bool.true)
      (hfreshLoan : Ω.FreshLoan ℓ)
      (hinner : ProjOutput Ω τ v_in A_in)
      (hdisjLoan : v_in.containsLoan ℓ = Bool.false ∧ ¬ AbsMap.containsLoan A_in ℓ) :
      ProjOutput Ω (.ref ρ τ) (.borrowShr ℓ τ)
        (fun ρ' => ((if ρ' == ρ then [.loanShr ℓ v_in] else []) ++ (A_in ρ').1, (A_in ρ').2))

  /-- `ProjOutput-Mut`: `no borrows ∈ τ` and `σ, ℓ` fresh implies
      `proj_output (&^ρ mut τ) = (borrow^m ℓ (σ : τ), {ρ ↦ [loan^m ℓ]})`. -/
  | mut {ρ : RegionVar} {τ : Ty} {σ : SymId} {ℓ : Loan}
      (hnoBor : τ.hasBorrows = Bool.false)
      (hfreshSym : Ω.FreshSym σ)
      (hfreshLoan : Ω.FreshLoan ℓ) :
      ProjOutput Ω (.refMut ρ τ) (.borrowMut ℓ (.sym σ τ))
        (fun ρ' => (if ρ' == ρ then [.loanMut ℓ τ] else [], []))

  /-- `ProjOutput-SymProj`: `τ.hasBorrows = true`, `τ.flatMut = true`, and `σ` fresh implies
      `proj_output τ = (symB σ τ, {ρ ↦ projLoans σ τ [ρ] | ρ ∈ τ})`. -/
  | symProj {τ : Ty} {σ : SymId}
      (hbor : τ.hasBorrows = Bool.true)
      (hflat : τ.flatMut = Bool.true)
      (hfresh : Ω.FreshSym σ)
      (hhead : τ.isSymProjHead = Bool.true := by rfl)
      (hnoRefInRef : τ.noRefInRef = Bool.true := by decide) :
      ProjOutput Ω τ (.symB σ τ)
        (fun ρ => if τ.containsRegion ρ then ([], [.projLoans σ τ [ρ]]) else ([], []))

/-- Generate symbolic parameter values and input abstractions across a list of parameter types
    (`\vec{τ_i}`, Figure 44), ensuring pairwise disjoint symbolic value IDs and loan IDs. -/
inductive ProjOutputList (Ω : State) : List Ty → List Val → (RegionVar → List Val × List AbsProj) → Prop where
  | nil :
      ProjOutputList Ω [] [] (fun _ => ([], []))
  | cons {τ : Ty} {τs : List Ty} {v : Val} {vs : List Val}
      {A_head A_tail : RegionVar → List Val × List AbsProj}
      (hhead : ProjOutput Ω τ v A_head)
      (htail : ProjOutputList Ω τs vs A_tail)
      (hdisj : DisjProjOutputList v A_head vs A_tail) :
      ProjOutputList Ω (τ :: τs) (v :: vs)
        (fun ρ => ((A_head ρ).1 ++ (A_tail ρ).1, (A_head ρ).2 ++ (A_tail ρ).2))

/-- Generate external borrows and symbolic projectors for function state initialization
    (`init_extern \vec{ρ} τ = A(ρ)`, Figure 43 + Stage 1a `symProj`). -/
inductive InitExtern (Ω : State) : Ty → (RegionVar → List Val × List AbsProj) → Prop where
  /-- `InitExtern-Symbolic`: `no borrows ∈ τ` implies `init_extern τ = ∅`. -/
  | symbolic {τ : Ty}
      (hnoBor : τ.hasBorrows = Bool.false) :
      InitExtern Ω τ (fun _ => ([], []))

  /-- `InitExtern-Pair`: combines `init_extern` of `τ₀` and `τ₁` with disjoint loan/symbolic IDs. -/
  | pair {τ₀ τ₁ : Ty} {A₀ A₁ : RegionVar → List Val × List AbsProj}
      (h₀ : InitExtern Ω τ₀ A₀)
      (h₁ : InitExtern Ω τ₁ A₁)
      (hdisj : DisjAbsLoan A₀ A₁)
      (hdisjSym : DisjAbsSym A₀ A₁ := by
        intro σ hσ; exfalso; obtain ⟨ρ, h⟩ := hσ; simp_all [AbsMap.containsSym]) :
      InitExtern Ω (.pair τ₀ τ₁) (fun ρ => ((A₀ ρ).1 ++ (A₁ ρ).1, (A₀ ρ).2 ++ (A₁ ρ).2))

  /-- `InitExtern-Shared`: `no borrows ∈ τ` and `ℓ` fresh implies
      `init_extern (&^ρ τ) = {ρ ↦ [borrow^s ℓ]}`. -/
  | shared {ρ : RegionVar} {τ : Ty} {ℓ : Loan}
      (hnoBor : τ.hasBorrows = Bool.false)
      (hfreshLoan : Ω.FreshLoan ℓ) :
      InitExtern Ω (.ref ρ τ) (fun ρ' => if ρ' == ρ then ([.borrowShr ℓ τ], []) else ([], []))

  /-- `InitExtern-SharedOpaque`: opaque shared borrow `&^ρ τ` with `τ.hasBorrows = true`,
      `τ.flatMut = true`, `τ.noRefInRef = true`, `τ.hasTopRef = false`, and `ℓ` fresh. -/
  | sharedOpaque {ρ : RegionVar} {τ : Ty} {ℓ : Loan}
      (hbor : τ.hasBorrows = Bool.true)
      (hflat : τ.flatMut = Bool.true)
      (hfreshLoan : Ω.FreshLoan ℓ)
      (hnoRefInRef : τ.noRefInRef = Bool.true := by decide)
      (hnoTopRef : τ.hasTopRef = Bool.false := by decide) :
      InitExtern Ω (.ref ρ τ) (fun ρ' => if ρ' == ρ then ([.borrowShr ℓ τ], []) else ([], []))

  /-- `InitExtern-SharedUnfold`: recursive shared borrow `&^ρ τ` with `τ.canUnfoldShared = true`
      and `τ.hasBorrows = true`. -/
  | sharedUnfold {ρ : RegionVar} {τ : Ty} {ℓ : Loan}
      {A_in : RegionVar → List Val × List AbsProj}
      (hbor : τ.hasBorrows = Bool.true)
      (hunf : τ.canUnfoldShared = Bool.true)
      (hfreshLoan : Ω.FreshLoan ℓ)
      (hinner : InitExtern Ω τ A_in)
      (hdisjLoan : ¬ AbsMap.containsLoan A_in ℓ) :
      InitExtern Ω (.ref ρ τ)
        (fun ρ' => ((if ρ' == ρ then [.borrowShr ℓ τ] else []) ++ (A_in ρ').1, (A_in ρ').2))

  /-- `InitExtern-Mut`: `no borrows ∈ τ` and `ℓ` fresh implies
      `init_extern (&^ρ mut τ) = {ρ ↦ [borrow^m ℓ _]}`. -/
  | mut {ρ : RegionVar} {τ : Ty} {ℓ : Loan}
      (hnoBor : τ.hasBorrows = Bool.false)
      (hfreshLoan : Ω.FreshLoan ℓ) :
      InitExtern Ω (.refMut ρ τ) (fun ρ' => if ρ' == ρ then ([.borrowMut ℓ (.ignored τ)], []) else ([], []))

  /-- `InitExtern-SymProj`: `τ.hasBorrows = true`, `τ.flatMut = true`, and `σ_ext` fresh implies
      `init_extern τ = {ρ ↦ projBorrows σ_ext τ [ρ] | ρ ∈ τ}`. -/
  | symProj {τ : Ty} {σ_ext : SymId}
      (hbor : τ.hasBorrows = Bool.true)
      (hflat : τ.flatMut = Bool.true)
      (hfresh : Ω.FreshSym σ_ext)
      (hhead : τ.isSymProjHead = Bool.true := by rfl)
      (hnoRefInRef : τ.noRefInRef = Bool.true := by decide) :
      InitExtern Ω τ (fun ρ => if τ.containsRegion ρ then ([], [.projBorrows σ_ext τ [ρ]]) else ([], []))

/-- Generate external borrow abstractions across a list of parameter types (`\vec{τ_i}`, Figure 44),
    ensuring pairwise disjoint loan and symbolic IDs across parameters. -/
inductive InitExternList (Ω : State) : List Ty → (RegionVar → List Val × List AbsProj) → Prop where
  | nil :
      InitExternList Ω [] (fun _ => ([], []))
  | cons {τ : Ty} {τs : List Ty} {A_head A_tail : RegionVar → List Val × List AbsProj}
      (hhead : InitExtern Ω τ A_head)
      (htail : InitExternList Ω τs A_tail)
      (hdisj : DisjAbsLoan A_head A_tail)
      (hdisjSym : DisjAbsSym A_head A_tail := by
        intro σ hσ; exfalso; obtain ⟨ρ, h⟩ := hσ; simp_all [AbsMap.containsSym]) :
      InitExternList Ω (τ :: τs)
        (fun ρ => ((A_head ρ).1 ++ (A_tail ρ).1, (A_head ρ).2 ++ (A_tail ρ).2))

/-- Nested-borrow generalization of `ProjOutput`: produces `(v_out, A_main, A_pipe)`,
    handling `&^ρ' mut τ_in` with `τ_in.hasBorrows ∧ τ_in.flatMut` by splitting across
    `main_{ρ'}` (`loanMut`), `pipe_ρ` (`pendingProjBorrows`), and `main_ρ` (`projLoans`). -/
inductive ProjOutputNested (Ω : State) :
    Ty → Val → (RegionVar → List Val × List AbsProj) → (RegionVar → List AbsProj) → Prop where
  | base {τ : Ty} {v : Val} {A_main : RegionVar → List Val × List AbsProj}
      (h : ProjOutput Ω τ v A_main) :
      ProjOutputNested Ω τ v A_main (fun _ => [])
  | pair {τ₀ τ₁ : Ty} {v₀ v₁ : Val}
      {A₀ A₁ : RegionVar → List Val × List AbsProj} {P₀ P₁ : RegionVar → List AbsProj}
      (h₀ : ProjOutputNested Ω τ₀ v₀ A₀ P₀)
      (h₁ : ProjOutputNested Ω τ₁ v₁ A₁ P₁)
      (hdisj : DisjProjOutputNested v₀ A₀ P₀ v₁ A₁ P₁) :
      ProjOutputNested Ω (.pair τ₀ τ₁) (.pair v₀ v₁)
        (fun ρ => ((A₀ ρ).1 ++ (A₁ ρ).1, (A₀ ρ).2 ++ (A₁ ρ).2))
        (fun ρ => P₀ ρ ++ P₁ ρ)
  | refMutNested {ρ' : RegionVar} {τ_in : Ty} {ℓ : Loan} {σ : SymId}
      (hbor : τ_in.hasBorrows = Bool.true)
      (hflat : τ_in.flatMut = Bool.true)
      (hnoSelf : τ_in.containsRegion ρ' = Bool.false)
      (hfreshLoan : Ω.FreshLoan ℓ)
      (hfreshSym : Ω.FreshSym σ)
      (hnoRefInRef : τ_in.noRefInRef = Bool.true := by decide) :
      ProjOutputNested Ω (.refMut ρ' τ_in) (.borrowMut ℓ (.symB σ τ_in))
        (fun ρ => (if ρ == ρ' then [.loanMut ℓ τ_in] else [],
                   if τ_in.containsRegion ρ then [.projLoans σ τ_in [ρ]] else []))
        (fun ρ => if τ_in.containsRegion ρ then [.pendingProjBorrows ℓ τ_in [ρ]] else [])

/-- List-level `ProjOutputNested` across parameter types. -/
inductive ProjOutputNestedList (Ω : State) :
    List Ty → List Val → (RegionVar → List Val × List AbsProj) → (RegionVar → List AbsProj) → Prop where
  | nil :
      ProjOutputNestedList Ω [] [] (fun _ => ([], [])) (fun _ => [])
  | cons {τ : Ty} {τs : List Ty} {v : Val} {vs : List Val}
      {A_head A_tail : RegionVar → List Val × List AbsProj}
      {P_head P_tail : RegionVar → List AbsProj}
      (hhead : ProjOutputNested Ω τ v A_head P_head)
      (htail : ProjOutputNestedList Ω τs vs A_tail P_tail)
      (hdisj : DisjProjOutputNestedList v A_head P_head vs A_tail P_tail) :
      ProjOutputNestedList Ω (τ :: τs) (v :: vs)
        (fun ρ => ((A_head ρ).1 ++ (A_tail ρ).1, (A_head ρ).2 ++ (A_tail ρ).2))
        (fun ρ => P_head ρ ++ P_tail ρ)

/-- Nested-borrow generalization of `InitExtern`: produces `(A_main, A_pipe)`,
    handling `&^ρ' mut τ_in` with `τ_in.hasBorrows ∧ τ_in.flatMut` by emitting
    `.borrowMut ℓ_ext (.ignored τ_in)` in `main_{ρ'}`, `.pendingProjLoans ℓ_ext τ_in [ρ]`
    in `pipe_ρ`, and `.projBorrows σ_ext τ_in [ρ]` in `main_ρ`. -/
inductive InitExternNested (Ω : State) :
    Ty → (RegionVar → List Val × List AbsProj) → (RegionVar → List AbsProj) → Prop where
  | base {τ : Ty} {A_main : RegionVar → List Val × List AbsProj}
      (h : InitExtern Ω τ A_main) :
      InitExternNested Ω τ A_main (fun _ => [])
  | pair {τ₀ τ₁ : Ty}
      {A₀ A₁ : RegionVar → List Val × List AbsProj} {P₀ P₁ : RegionVar → List AbsProj}
      (h₀ : InitExternNested Ω τ₀ A₀ P₀)
      (h₁ : InitExternNested Ω τ₁ A₁ P₁)
      (hdisjLoan : DisjAbsNestedLoan A₀ P₀ A₁ P₁)
      (hdisjSym : DisjAbsNestedSym A₀ P₀ A₁ P₁) :
      InitExternNested Ω (.pair τ₀ τ₁)
        (fun ρ => ((A₀ ρ).1 ++ (A₁ ρ).1, (A₀ ρ).2 ++ (A₁ ρ).2))
        (fun ρ => P₀ ρ ++ P₁ ρ)
  | refMutNested {ρ' : RegionVar} {τ_in : Ty} {ℓ_ext : Loan} {σ_ext : SymId}
      (hbor : τ_in.hasBorrows = Bool.true)
      (hflat : τ_in.flatMut = Bool.true)
      (hnoSelf : τ_in.containsRegion ρ' = Bool.false)
      (hfreshLoan : Ω.FreshLoan ℓ_ext)
      (hfreshSym : Ω.FreshSym σ_ext)
      (hnoRefInRef : τ_in.noRefInRef = Bool.true := by decide) :
      InitExternNested Ω (.refMut ρ' τ_in)
        (fun ρ => (if ρ == ρ' then [.borrowMut ℓ_ext (.ignored τ_in)] else [],
                   if τ_in.containsRegion ρ then [.projBorrows σ_ext τ_in [ρ]] else []))
        (fun ρ => if τ_in.containsRegion ρ then [.pendingProjLoans ℓ_ext τ_in [ρ]] else [])

/-- List-level `InitExternNested` across parameter types. -/
inductive InitExternNestedList (Ω : State) :
    List Ty → (RegionVar → List Val × List AbsProj) → (RegionVar → List AbsProj) → Prop where
  | nil :
      InitExternNestedList Ω [] (fun _ => ([], [])) (fun _ => [])
  | cons {τ : Ty} {τs : List Ty}
      {A_head A_tail : RegionVar → List Val × List AbsProj}
      {P_head P_tail : RegionVar → List AbsProj}
      (hhead : InitExternNested Ω τ A_head P_head)
      (htail : InitExternNestedList Ω τs A_tail P_tail)
      (hdisjLoan : DisjAbsNestedLoan A_head P_head A_tail P_tail)
      (hdisjSym : DisjAbsNestedSym A_head P_head A_tail P_tail) :
      InitExternNestedList Ω (τ :: τs)
        (fun ρ => ((A_head ρ).1 ++ (A_tail ρ).1, (A_head ρ).2 ++ (A_tail ρ).2))
        (fun ρ => P_head ρ ++ P_tail ρ)

/-- In any `ProjOutput` derivation, every loan in `v_out` also appears in `A_out`. -/
theorem ProjOutput.containsLoan_abs_of_val {Ω : State} {τ : Ty} {v_out : Val}
    {A_out : RegionVar → List Val × List AbsProj}
    (hproj : ProjOutput Ω τ v_out A_out) (ℓ : Loan)
    (hval : v_out.containsLoan ℓ = Bool.true) :
    AbsMap.containsLoan A_out ℓ := by
  induction hproj with
  | symbolic _ _ =>
    simp [Val.containsLoan] at hval
  | pair _ _ _ ih₀ ih₁ =>
    simp only [Val.containsLoan, Bool.or_eq_true] at hval
    rcases hval with h₀ | h₁
    · rcases ih₀ h₀ with ⟨ρ, ⟨w, hw, hc⟩ | ⟨p, hp, hc⟩⟩
      · exact ⟨ρ, Or.inl ⟨w, List.mem_append_left _ hw, hc⟩⟩
      · exact ⟨ρ, Or.inr ⟨p, List.mem_append_left _ hp, hc⟩⟩
    · rcases ih₁ h₁ with ⟨ρ, ⟨w, hw, hc⟩ | ⟨p, hp, hc⟩⟩
      · exact ⟨ρ, Or.inl ⟨w, List.mem_append_right _ hw, hc⟩⟩
      · exact ⟨ρ, Or.inr ⟨p, List.mem_append_right _ hp, hc⟩⟩
  | @shared ρ τ σ ℓ₀ _ _ _ =>
    refine ⟨ρ, Or.inl ⟨.loanShr ℓ₀ (Val.mkSym σ τ), by simp, ?_⟩⟩
    simp only [Val.containsLoan, Bool.or_eq_true]
    exact Or.inl (by simpa [Val.containsLoan] using hval)
  | @sharedUnfold ρ τ ℓ₀ v_in A_in _ _ _ _ _ _ =>
    refine ⟨ρ, Or.inl ⟨.loanShr ℓ₀ v_in, List.mem_append_left _ (by simp), ?_⟩⟩
    simp only [Val.containsLoan, Bool.or_eq_true]
    exact Or.inl (by simpa [Val.containsLoan] using hval)
  | @«mut» ρ τ σ ℓ₀ _ _ _ =>
    exact ⟨ρ, Or.inl ⟨.loanMut ℓ₀ τ, by simp, by simpa [Val.containsLoan] using hval⟩⟩
  | @symProj τ σ _ _ _ _ =>
    simp [Val.containsLoan] at hval

/-- In any `ProjOutput` derivation, every loan appearing in `A_out` is fresh in `Ω`. -/
theorem ProjOutput.freshLoan_of_containsLoan_abs {Ω : State} {τ : Ty} {v_out : Val}
    {A_out : RegionVar → List Val × List AbsProj}
    (hproj : ProjOutput Ω τ v_out A_out) (ℓ : Loan)
    (habs : AbsMap.containsLoan A_out ℓ) :
    Ω.FreshLoan ℓ := by
  induction hproj with
  | symbolic _ _ =>
    rcases habs with ⟨_, ⟨_, hw, _⟩ | ⟨_, hp, _⟩⟩
    · simp at hw
    · simp at hp
  | pair _ _ _ ih₀ ih₁ =>
    rcases habs with ⟨ρ, ⟨w, hw, hc⟩ | ⟨p, hp, hc⟩⟩
    · rcases List.mem_append.mp hw with hw₀ | hw₁
      · exact ih₀ ⟨ρ, Or.inl ⟨w, hw₀, hc⟩⟩
      · exact ih₁ ⟨ρ, Or.inl ⟨w, hw₁, hc⟩⟩
    · rcases List.mem_append.mp hp with hp₀ | hp₁
      · exact ih₀ ⟨ρ, Or.inr ⟨p, hp₀, hc⟩⟩
      · exact ih₁ ⟨ρ, Or.inr ⟨p, hp₁, hc⟩⟩
  | @shared ρ τ σ ℓ₀ _ _ hfreshLoan _ _ =>
    rcases habs with ⟨ρ', ⟨w, hw, hc⟩ | ⟨p, hp, _⟩⟩
    · by_cases hρ : ρ' == ρ
      · simp only [hρ, ↓reduceIte, List.mem_singleton] at hw
        subst hw
        cases hbor : τ.hasBorrows <;>
          simp [Val.mkSym, hbor, Val.containsLoan] at hc <;>
          subst hc <;> exact hfreshLoan
      · simp [hρ] at hw
    · simp at hp
  | @sharedUnfold ρ τ ℓ₀ v_in A_in _ _ hfreshLoan hinner _ ih =>
    rcases habs with ⟨ρ', ⟨w, hw, hc⟩ | ⟨p, hp, hc⟩⟩
    · rcases List.mem_append.mp hw with hw_head | hw_in
      · by_cases hρ : ρ' == ρ
        · simp only [hρ, ↓reduceIte, List.mem_singleton] at hw_head
          subst hw_head
          simp only [Val.containsLoan, Bool.or_eq_true, beq_iff_eq] at hc
          rcases hc with rfl | hv_in
          · exact hfreshLoan
          · exact ih (ProjOutput.containsLoan_abs_of_val hinner ℓ hv_in)
        · simp [hρ] at hw_head
      · exact ih ⟨ρ', Or.inl ⟨w, hw_in, hc⟩⟩
    · exact ih ⟨ρ', Or.inr ⟨p, hp, hc⟩⟩
  | @«mut» ρ τ σ ℓ₀ _ _ hfreshLoan =>
    rcases habs with ⟨ρ', ⟨w, hw, hc⟩ | ⟨p, hp, _⟩⟩
    · by_cases hρ : ρ' == ρ
      · simp only [hρ, ↓reduceIte, List.mem_singleton] at hw
        subst hw
        simp only [Val.containsLoan, beq_iff_eq] at hc
        subst hc; exact hfreshLoan
      · simp [hρ] at hw
    · simp at hp
  | @symProj τ σ _ _ _ _ =>
    rcases habs with ⟨ρ, ⟨w, hw, _⟩ | ⟨p, hp, hc⟩⟩
    · dsimp only at hw; split at hw <;> simp at hw
    · dsimp only at hp
      split at hp
      · simp only [List.mem_singleton] at hp; subst hp; simp [AbsProj.containsLoan] at hc
      · simp at hp

/-- Match a list of `(τ', R')` borrow-projectors 1-to-1 against a list of `(τ, R)` loan-projectors
    using `projMaskMatch`. -/
def matchProjLists : List (Ty × List RegionVar) → List (Ty × List RegionVar) → Bool
  | [], [] => Bool.true
  | (τ', R') :: bs, ls =>
    match ls.findIdx? (fun (τ, R) => projMaskMatch τ R τ' R') with
    | some idx => matchProjLists bs (ls.eraseIdx idx)
    | none => Bool.false
  | _, _ => Bool.false

def dedupSymsAux (seen : List SymId) : List SymId → List SymId
  | [] => []
  | σ :: ss => if seen.contains σ then dedupSymsAux seen ss else σ :: dedupSymsAux (σ :: seen) ss

theorem mem_dedupSymsAux {seen xs : List SymId} {σ : SymId} :
    σ ∈ dedupSymsAux seen xs ↔ σ ∈ xs ∧ σ ∉ seen := by
  induction xs generalizing seen with
  | nil => simp [dedupSymsAux]
  | cons s ss ih =>
    simp only [dedupSymsAux]
    by_cases hseen : seen.contains s
    · have hmem : s ∈ seen := List.contains_iff_mem.mp hseen
      simp only [hseen, ↓reduceIte, ih, List.mem_cons]
      constructor
      · rintro ⟨h1, h2⟩; exact ⟨Or.inr h1, h2⟩
      · rintro ⟨rfl | h1, h2⟩
        · exact False.elim (h2 hmem)
        · exact ⟨h1, h2⟩
    · have hnmem : s ∉ seen := fun h => hseen (List.contains_iff_mem.mpr h)
      simp only [hseen, Bool.false_eq_true, ↓reduceIte, List.mem_cons, ih, List.mem_cons]
      constructor
      · rintro (rfl | ⟨h1, h2⟩)
        · exact ⟨Or.inl rfl, hnmem⟩
        · exact ⟨Or.inr h1, fun h => h2 (Or.inr h)⟩
      · rintro ⟨rfl | h1, h2⟩
        · exact Or.inl rfl
        · by_cases heq : σ = s
          · exact Or.inl heq
          · exact Or.inr ⟨h1, fun h => by
              rcases h with rfl | hs
              · exact heq rfl
              · exact h2 hs⟩

/-- Decidable Stage-1a/2 check that for every symbolic ID `σ` appearing in `projBorrows` of
    `inProjs`, the call's `projBorrows` for `σ` cover the exact same region-bitmask positions as
    `Ω.abs`'s `projLoans` for `σ` (allowing caller/callee granularity splits via `maskCoverEq`). -/
def InstSig.projPartitionOk (Ω : State) (inProjs : List AbsProj) : Bool :=
  let borSyms := dedupSymsAux [] (inProjs.filterMap fun
    | .projBorrows σ _ _ => some σ
    | _ => none)
  borSyms.all fun σ =>
    let bs := inProjs.filterMap fun
      | .projBorrows σ' τ' R' => if σ' == σ then some (τ', R') else none
      | _ => none
    let ls := Ω.abs.flatMap fun A => A.projs.filterMap fun
      | .projLoans σ' τ R => if σ' == σ then some (τ, R) else none
      | _ => none
    maskCoverEq bs ls

theorem InstSig.projPartitionOk_not_fresh {Ω : State} {inProjs : List AbsProj}
    (hpart : InstSig.projPartitionOk Ω inProjs = Bool.true)
    {σ : SymId} {τ : Ty} {R : List RegionVar}
    (hmem : AbsProj.projBorrows σ τ R ∈ inProjs) :
    ¬ Ω.FreshSym σ := by
  intro hfresh
  have hσ_mem : σ ∈ dedupSymsAux [] (inProjs.filterMap fun
      | .projBorrows σ' _ _ => some σ'
      | _ => none) := by
    rw [mem_dedupSymsAux]
    exact ⟨List.mem_filterMap.mpr ⟨.projBorrows σ τ R, hmem, rfl⟩, List.not_mem_nil⟩
  dsimp only [InstSig.projPartitionOk] at hpart
  have hcover := List.all_eq_true.mp hpart σ hσ_mem
  have hbs_ne : (inProjs.filterMap fun
      | .projBorrows σ' τ' R' => if σ' == σ then some (τ', R') else none
      | _ => none) ≠ [] := by
    intro hempty
    have hmem_bs : (τ, R) ∈ inProjs.filterMap fun
        | .projBorrows σ' τ' R' => if σ' == σ then some (τ', R') else none
        | _ => none :=
      List.mem_filterMap.mpr ⟨.projBorrows σ τ R, hmem, by simp⟩
    rw [hempty] at hmem_bs
    cases hmem_bs
  have hls_nil : (Ω.abs.flatMap fun A => A.projs.filterMap fun
      | .projLoans σ' τ' R' => if σ' == σ then some (τ', R') else none
      | _ => none) = [] := by
    rw [List.eq_nil_iff_forall_not_mem]
    intro ⟨τ₁, R₁⟩ hm
    simp only [List.mem_flatMap, List.mem_filterMap] at hm
    obtain ⟨A, hA, p, hp, hcase⟩ := hm
    cases p with
    | projLoans σ' τ' R' =>
      simp only [beq_iff_eq] at hcase
      split at hcase
      · next hσ' =>
        subst hσ'
        apply hfresh
        refine Or.inr ⟨A, hA, ?_⟩
        simp only [RegionAbs.containsSym, RegionAbs.containsProjsSym, Bool.or_eq_true,
          List.any_eq_true]
        exact Or.inr ⟨.projLoans σ' τ' R', hp, by simp [AbsProj.containsSym]⟩
      · cases hcase
    | projBorrows _ _ _ | pendingProjLoans _ _ _ | pendingProjBorrows _ _ _ => cases hcase
  rcases List.exists_cons_of_ne_nil hbs_ne with ⟨b, bs, hbs_eq⟩
  rw [hbs_eq, hls_nil, maskCoverEq_nil_right_false] at hcover
  cases hcover

/-- Decidable check that for any opaque shared borrow `&^ρ_b τ_in` (`τ_in.hasBorrows = true`) passed
    in `argVals : paramTys`, the return type `retTy` does not contain any inner region of `τ_in`. -/
def opaqueSharedRetArgOk (v : Val) (τ retTy : Ty) : Bool :=
  match v, τ with
  | .pair v₀ v₁, .pair τ₀ τ₁ =>
    opaqueSharedRetArgOk v₀ τ₀ retTy && opaqueSharedRetArgOk v₁ τ₁ retTy
  | .left v₀ _, .sum τ₀ _ => opaqueSharedRetArgOk v₀ τ₀ retTy
  | .right v₁ _, .sum _ τ₁ => opaqueSharedRetArgOk v₁ τ₁ retTy
  | .borrowShr _ _, .ref ρ_b τ_in =>
    if τ_in.hasBorrows && !τ_in.canUnfoldShared then
      τ_in.allRegions.all (fun r => r == ρ_b || !retTy.containsRegion r)
    else Bool.true
  | _, _ => Bool.true

/-- Decidable list version of `opaqueSharedRetArgOk`. -/
def opaqueSharedRetOk (argVals : List Val) (paramTys : List Ty) (retTy : Ty) : Bool :=
  match argVals, paramTys with
  | [], [] => Bool.true
  | v :: vs, τ :: τs => opaqueSharedRetArgOk v τ retTy && opaqueSharedRetOk vs τs retTy
  | _, _ => Bool.false

/-- Nested inner regions of a signature `(regions, paramTys, retTy)`. -/
def nestedInnerRegionsOf (regions : List RegionVar) (paramTys : List Ty) (retTy : Ty) :
    List RegionVar :=
  regions.filter (fun ρ => isNestedInnerRegion (paramTys.map (fun τ => ("", τ))) retTy ρ)

/-- Outer regions wrapping inner region `ρ` across `(paramTys, retTy)`. -/
def outerRegionsOfInnerTys (paramTys : List Ty) (retTy : Ty) (ρ : RegionVar) :
    List RegionVar :=
  outerRegionsOfInner (paramTys.map (fun τ => ("", τ))) retTy ρ

/-- Whether `(paramTys, retTy)` contains any self-nested mutable borrow `&^ρ mut τ_in`. -/
def hasSelfNestedMutTys (paramTys : List Ty) (retTy : Ty) : Bool :=
  hasSelfNestedMut (paramTys.map (fun τ => ("", τ))) retTy

/-- Look up the `AbsId` assigned to region `ρ` in an `(AbsId × RegionVar)` table. -/
def lookupRegionAbsId? (pairs : List (AbsId × RegionVar)) (ρ : RegionVar) : Option AbsId :=
  pairs.findSome? (fun (id, r) => if r == ρ then some id else none)

/-- Whether `τ` contains any nested `&^ρ' mut τ_in` (`τ_in.hasBorrows ∧ τ_in.flatMut`). -/
def Ty.hasNestedMut : Ty → Bool
  | .pair τ₀ τ₁ => τ₀.hasNestedMut || τ₁.hasNestedMut
  | .sum τ₀ τ₁ => τ₀.hasNestedMut || τ₁.hasNestedMut
  | .ref _ τ | .unsafeCell τ => τ.hasNestedMut
  | .refMut _ τ_in => (τ_in.hasBorrows && τ_in.flatMut) || τ_in.hasNestedMut
  | _ => Bool.false

/-- Whether `τ` avoids nested mutable references inside `.sum` or `.adt` / `.ref` / `.unsafeCell`. -/
def Ty.noNestedMutInSum : Ty → Bool
  | .pair τ₀ τ₁ => τ₀.noNestedMutInSum && τ₁.noNestedMutInSum
  | .sum τ₀ τ₁ => !τ₀.hasNestedMut && !τ₁.hasNestedMut && !τ₀.hasMutBorrows && !τ₁.hasMutBorrows
  | .ref _ τ_in => !τ_in.hasNestedMut
  | .unsafeCell τ_in => !τ_in.hasNestedMut
  | .refMut _ τ_in => !τ_in.hasNestedMut && τ_in.noNestedMutInSum
  | _ => Bool.true

/-- Whether `τ` may emit a direct Stage 1a `.projBorrows` slot on `ρ` via `ProjInput.symProj`. -/
def Ty.mayEmitDirectMutProj (ρ : RegionVar) : Ty → Bool
  | .pair τ₀ τ₁ => τ₀.mayEmitDirectMutProj ρ || τ₁.mayEmitDirectMutProj ρ
  | .sum τ₀ τ₁ => (giveBackDataTy? [ρ] (.sum τ₀ τ₁)).isSome
  | .adt s => s.hasBorrows && (giveBackDataTy? [ρ] (.adt s)).isSome
  | _ => Bool.false

/-- Pair/sum cleanliness check inside nested `&^ρ' mut τ_in`: forbids `.sum` values that
    give back borrows on inner `ρ`, while allowing dual mutable borrows across `.pair`. -/
def Ty.nestedPairCleanAt (ρ : RegionVar) : Ty → Bool
  | .pair τ₀ τ₁ => τ₀.nestedPairCleanAt ρ && τ₁.nestedPairCleanAt ρ
  | .sum τ₀ τ₁ => (giveBackDataTy? [ρ] (.sum τ₀ τ₁)).isNone
  | _ => Bool.true

/-- Whether any nested `&^ρ' mut τ_in` inside `τ` satisfies `nestedPairCleanAt` on inner `ρ`. -/
def Ty.nestedParamInnerClean (ρ : RegionVar) : Ty → Bool
  | .pair τ₀ τ₁ => τ₀.nestedParamInnerClean ρ && τ₁.nestedParamInnerClean ρ
  | .refMut ρ' τ_in =>
      if ρ' != ρ && τ_in.hasBorrows && τ_in.flatMut && τ_in.containsRegion ρ then
        τ_in.nestedPairCleanAt ρ
      else Bool.true
  | _ => Bool.true

/-- Collect `giveBackDataTy? [ρ] τ_in` for nested `&^ρ' mut τ_in` (`τ_in.hasBorrows ∧ τ_in.flatMut`)
    containing inner region `ρ`. -/
def Ty.nestedMutInnerDataTysAt (ρ : RegionVar) : Ty → List DataTy
  | .pair τ₀ τ₁ => τ₀.nestedMutInnerDataTysAt ρ ++ τ₁.nestedMutInnerDataTysAt ρ
  | .refMut ρ' τ_in =>
    if ρ' != ρ && τ_in.hasBorrows && τ_in.flatMut && τ_in.containsRegion ρ then
      (giveBackDataTy? [ρ] τ_in).toList
    else []
  | _ => []

/-- Output `DataTy`s exported as `childVals` by an outer region `ρ_out` wrapping inner region
    `ρ_in` in `τ`, matching `callNestedChildTys`. -/
def Ty.nestedMutInnerDataTysForOuter (ρ_out ρ_in : RegionVar) : Ty → List DataTy
  | .pair τ₀ τ₁ =>
    τ₀.nestedMutInnerDataTysForOuter ρ_out ρ_in ++ τ₁.nestedMutInnerDataTysForOuter ρ_out ρ_in
  | .refMut ρ' τ_in =>
    if ρ' == ρ_out && ρ' != ρ_in && τ_in.hasBorrows && τ_in.flatMut && τ_in.containsRegion ρ_in then
      (giveBackDataTy? [ρ_in] τ_in).toList
    else []
  | _ => []

/-- Helper computing `outerChildDataTys` for outer region `ρ_out` from `(regions, paramTys, retTy)`. -/
def outerChildDataTysSig (regions : List RegionVar) (paramTys : List Ty) (retTy : Ty)
    (ρ_out : RegionVar) : List DataTy :=
  let nestedInner := nestedInnerRegionsOf regions paramTys retTy
  let outerOf := outerRegionsOfInnerTys paramTys retTy
  (nestedInner.filter (fun ρ_in => (outerOf ρ_in).contains ρ_out)).flatMap
    (fun ρ_in => Ty.nestedMutInnerDataTysForOuter ρ_out ρ_in retTy)

/-- Whether every nested `&^ρ' mut τ_in` slot inside `τ` containing inner `r` satisfies
    `giveBackDataTy? [r] τ_in == some (eraseTyData τ_in)`. -/
def Ty.nestedChildEraseOk (r : RegionVar) : Ty → Bool
  | .pair τ₀ τ₁ => τ₀.nestedChildEraseOk r && τ₁.nestedChildEraseOk r
  | .refMut _ τ_in =>
      if (τ_in.hasBorrows && τ_in.flatMut) && τ_in.containsRegion r then
        giveBackDataTy? [r] τ_in == some (eraseTyData τ_in)
      else Bool.true
  | _ => Bool.true

/-- Whether `τ` has no nested mutable borrow directly under `&^r mut _`. -/
def Ty.noNestedMutUnderRegion (r : RegionVar) : Ty → Bool
  | .pair τ₀ τ₁ => τ₀.noNestedMutUnderRegion r && τ₁.noNestedMutUnderRegion r
  | .refMut ρ' τ_in => if ρ' == r then !(τ_in.hasBorrows && τ_in.nestedMutShapeOk) else Bool.true
  | _ => Bool.true

/-- Ordered `(outerRegion, eraseTyData τ_in)` pairs for nested slots targeting inner `r`. -/
def Ty.nestedRetChildPairs (r : RegionVar) : Ty → List (RegionVar × DataTy)
  | .pair τ₀ τ₁ => τ₀.nestedRetChildPairs r ++ τ₁.nestedRetChildPairs r
  | .refMut ρ' τ_in =>
      if (τ_in.hasBorrows && τ_in.flatMut) && τ_in.containsRegion r then
        match giveBackDataTy? [r] τ_in with
        | some dty => if dty == eraseTyData τ_in then [(ρ', dty)] else []
        | none => []
      else []
  | _ => []

/-- Decidable Stage 1b nested return-child alignment check (Fix #13b):
    for every inner region `r`, nested slots in `retTy` align with `eraseTyData` and the
    (at most one) active outer parent in `retTy`, and no nested borrow sits directly under `r`. -/
def retNestedChildMatchesErase (regions : List RegionVar) (paramTys : List Ty)
    (retTy : Ty) : Bool :=
  let nestedInner := nestedInnerRegionsOf regions paramTys retTy
  let outerOf := outerRegionsOfInnerTys paramTys retTy
  nestedInner.all fun r =>
    let outerActive := (outerOf r).filter (fun ρ' =>
      regions.contains ρ' && !(retTy.nestedMutInnerDataTysForOuter ρ' r).isEmpty)
    (outerActive.length ≤ 1) &&
    paramTys.all (Ty.noNestedMutUnderRegion r) &&
    retTy.nestedChildEraseOk r &&
    retTy.noNestedMutUnderRegion r &&
    (retTy.nestedRetChildPairs r ==
      ((outerOf r).filter (fun ρ' => regions.contains ρ')).flatMap
        (fun ρ' => (retTy.nestedMutInnerDataTysForOuter ρ' r).map fun dty => (ρ', dty)))

/-- Recursive check inside `&^ρ' mut τ_in` whether the unique mutable leaf at `r` is a concrete `.borrowMut`. -/
def subHasConcreteMutAt (r : RegionVar) : Val → Ty → Bool
  | .pair v₀ v₁, .pair τ₀ τ₁ =>
      subHasConcreteMutAt r v₀ τ₀ || subHasConcreteMutAt r v₁ τ₁
  | .symB _ _, _ => Bool.false
  | _, τ => (giveBackDataTy? [r] τ).isSome

/-- Recursive check inside `&^ρ' mut τ_in` whether the unique mutable leaf at `r` is a `.symB`. -/
def subHasSymMutAt (r : RegionVar) : Val → Ty → Bool
  | .pair v₀ v₁, .pair τ₀ τ₁ =>
      subHasSymMutAt r v₀ τ₀ || subHasSymMutAt r v₁ τ₁
  | .symB _ _, τ => (giveBackDataTy? [r] τ).isSome
  | _, _ => Bool.false

/-- Whether `(v, τ)` contains a nested concrete mutable borrow inside `&^ρ' mut τ_in` at `r`. -/
def valHasConcreteNestedMutAt (r : RegionVar) : Val → Ty → Bool
  | .pair v₀ v₁, .pair τ₀ τ₁ =>
      valHasConcreteNestedMutAt r v₀ τ₀ || valHasConcreteNestedMutAt r v₁ τ₁
  | .borrowMut _ v_in, .refMut ρ' τ_in =>
      if ρ' != r && τ_in.hasBorrows && τ_in.flatMut && τ_in.containsRegion r then
        subHasConcreteMutAt r v_in τ_in
      else Bool.false
  | _, _ => Bool.false

/-- Whether `(v, τ)` contains a nested `.symB` inside `&^ρ' mut τ_in` at `r`. -/
def valHasSymNestedMutAt (r : RegionVar) : Val → Ty → Bool
  | .pair v₀ v₁, .pair τ₀ τ₁ =>
      valHasSymNestedMutAt r v₀ τ₀ || valHasSymNestedMutAt r v₁ τ₁
  | .borrowMut _ v_in, .refMut ρ' τ_in =>
      if ρ' != r && τ_in.hasBorrows && τ_in.flatMut && τ_in.containsRegion r then
        subHasSymMutAt r v_in τ_in
      else Bool.false
  | _, _ => Bool.false

/-- Decidable check that within `(v, τ)`, no nested `.symB` precedes a concrete nested `.borrowMut` at `r`
    and no single nested `&^ρ' mut τ_in` mixes concrete and `.symB` leaves at `r`. -/
def nestedArgMutOrderAux (r : RegionVar) : Val → Ty → Bool
  | .pair v₀ v₁, .pair τ₀ τ₁ =>
      nestedArgMutOrderAux r v₀ τ₀ && nestedArgMutOrderAux r v₁ τ₁ &&
      !(valHasSymNestedMutAt r v₀ τ₀ && valHasConcreteNestedMutAt r v₁ τ₁)
  | .borrowMut _ v_in, .refMut ρ' τ_in =>
      if ρ' != r && τ_in.hasBorrows && τ_in.flatMut && τ_in.containsRegion r then
        !(subHasConcreteMutAt r v_in τ_in && subHasSymMutAt r v_in τ_in)
      else Bool.true
  | _, _ => Bool.true

/-- Decidable list check that no nested `.symB` precedes a concrete nested `.borrowMut` at `r`. -/
def nestedArgMutOrderListAux (r : RegionVar) : List Val → List Ty → Bool
  | [], [] => Bool.true
  | v :: vs, τ :: τs =>
      nestedArgMutOrderAux r v τ &&
      !(valHasSymNestedMutAt r v τ &&
        (vs.zip τs).any fun p => valHasConcreteNestedMutAt r p.1 p.2) &&
      nestedArgMutOrderListAux r vs τs
  | _, _ => Bool.false

/-- Signature-wide check that nested param mut slots are ordered concrete-before-`.symB`. -/
def nestedArgMutOrderOk (regions : List RegionVar) (argVals : List Val) (paramTys : List Ty) : Bool :=
  regions.all (fun r => nestedArgMutOrderListAux r argVals paramTys)

/-- Decidable 2-level nested signature well-shapedness guard (Fix #13):
    vacuously `true` when `nestedInnerRegionsOf = []`; when non-empty, ensures:
    1. strictly 2-level (`nestedInner` and `outerOf` disjoint; all `outerOf` in `regions`; `outerOf.length ≤ 1`),
    2. `pipe_ρ` `childOutSlotData` order/arity matches `retTy.nestedMutInnerDataTysAt ρ`,
    3. `main_ρ.outSlotData` aligns 1-to-1 with `mainOutDataTysAt ρ`,
    4. no nested mutable borrows under `.sum`/`.ref`/`.unsafeCell`,
       and `retNestedChildMatchesErase`. -/
def wellShapedNested2Sig (regions : List RegionVar) (paramTys : List Ty) (retTy : Ty) : Bool :=
  let nestedInner := nestedInnerRegionsOf regions paramTys retTy
  if nestedInner.isEmpty then Bool.true
  else
    let outerOf := outerRegionsOfInnerTys paramTys retTy
    regions.Nodup &&
    hasSelfNestedMutTys paramTys retTy == Bool.false &&
    paramTys.all Ty.noNestedMutInSum &&
    retTy.noNestedMutInSum &&
    nestedInner.all (fun ρ =>
      (outerOf ρ).all (fun ρ' => regions.contains ρ' && !nestedInner.contains ρ') &&
      (((outerOf ρ).filter (fun ρ' => regions.contains ρ')).flatMap
        (outerChildDataTysSig regions paramTys retTy) ==
        retTy.nestedMutInnerDataTysAt ρ) &&
      paramTys.all (Ty.nestedParamInnerClean ρ) &&
      ((paramTys.flatMap (Ty.nestedMutInnerDataTysAt ρ)).isEmpty ||
        paramTys.all (fun τ => !τ.mayEmitDirectMutProj ρ)) &&
      ((retTy.nestedMutInnerDataTysAt ρ).isEmpty || !retTy.mayEmitDirectMutProj ρ) &&
      decide ((outerOf ρ).length ≤ 1)) &&
    retNestedChildMatchesErase regions paramTys retTy

section WellShapedNested2SigAccessors

private theorem wellShapedNested2Sig_unfold_ne {regions : List RegionVar}
    {paramTys : List Ty} {retTy : Ty}
    (hne : nestedInnerRegionsOf regions paramTys retTy ≠ [])
    (hws : wellShapedNested2Sig regions paramTys retTy = Bool.true) :
    regions.Nodup ∧
    hasSelfNestedMutTys paramTys retTy = Bool.false ∧
    (∀ τ ∈ paramTys, τ.noNestedMutInSum = Bool.true) ∧
    retTy.noNestedMutInSum = Bool.true ∧
    (∀ ρ ∈ nestedInnerRegionsOf regions paramTys retTy,
      (∀ ρ' ∈ outerRegionsOfInnerTys paramTys retTy ρ,
        regions.contains ρ' = Bool.true ∧
        (nestedInnerRegionsOf regions paramTys retTy).contains ρ' = Bool.false) ∧
      ((outerRegionsOfInnerTys paramTys retTy ρ).filter (fun ρ' => regions.contains ρ')).flatMap
        (outerChildDataTysSig regions paramTys retTy) = retTy.nestedMutInnerDataTysAt ρ ∧
      (∀ τ ∈ paramTys, τ.nestedParamInnerClean ρ = Bool.true) ∧
      ((paramTys.flatMap (Ty.nestedMutInnerDataTysAt ρ)).isEmpty = Bool.true ∨
        ∀ τ ∈ paramTys, τ.mayEmitDirectMutProj ρ = Bool.false) ∧
      ((retTy.nestedMutInnerDataTysAt ρ).isEmpty = Bool.true ∨
        retTy.mayEmitDirectMutProj ρ = Bool.false) ∧
      (outerRegionsOfInnerTys paramTys retTy ρ).length ≤ 1) ∧
    retNestedChildMatchesErase regions paramTys retTy = Bool.true := by
  have hne_b : (nestedInnerRegionsOf regions paramTys retTy).isEmpty = Bool.false := by
    cases h : nestedInnerRegionsOf regions paramTys retTy with
    | nil => exact absurd h hne
    | cons _ _ => rfl
  simp only [wellShapedNested2Sig, hne_b, Bool.false_eq_true, ↓reduceIte,
    Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', beq_iff_eq, decide_eq_true_eq,
    List.all_eq_true] at hws
  rcases hws with ⟨⟨⟨⟨⟨hnd, hself⟩, hns_p⟩, hns_r⟩, hper⟩, hret⟩
  refine ⟨hnd, hself, hns_p, hns_r, ?_, hret⟩
  intro ρ hρ
  rcases hper ρ hρ with ⟨⟨⟨⟨⟨ho, hch⟩, hcl⟩, hdm_p⟩, hdm_r⟩, hle⟩
  exact ⟨ho, hch, hcl, hdm_p, hdm_r, hle⟩

theorem wellShapedNested2Sig_nodup {regions : List RegionVar} {paramTys : List Ty} {retTy : Ty}
    (hne : nestedInnerRegionsOf regions paramTys retTy ≠ [])
    (hws : wellShapedNested2Sig regions paramTys retTy = Bool.true) :
    regions.Nodup :=
  (wellShapedNested2Sig_unfold_ne hne hws).1

theorem wellShapedNested2Sig_noSelfNestedMut {regions : List RegionVar}
    {paramTys : List Ty} {retTy : Ty}
    (hne : nestedInnerRegionsOf regions paramTys retTy ≠ [])
    (hws : wellShapedNested2Sig regions paramTys retTy = Bool.true) :
    hasSelfNestedMutTys paramTys retTy = Bool.false :=
  (wellShapedNested2Sig_unfold_ne hne hws).2.1

theorem wellShapedNested2Sig_params_noNestedMutInSum {regions : List RegionVar}
    {paramTys : List Ty} {retTy : Ty}
    (hne : nestedInnerRegionsOf regions paramTys retTy ≠ [])
    (hws : wellShapedNested2Sig regions paramTys retTy = Bool.true) :
    ∀ τ ∈ paramTys, τ.noNestedMutInSum = Bool.true :=
  (wellShapedNested2Sig_unfold_ne hne hws).2.2.1

theorem wellShapedNested2Sig_ret_noNestedMutInSum {regions : List RegionVar}
    {paramTys : List Ty} {retTy : Ty}
    (hne : nestedInnerRegionsOf regions paramTys retTy ≠ [])
    (hws : wellShapedNested2Sig regions paramTys retTy = Bool.true) :
    retTy.noNestedMutInSum = Bool.true :=
  (wellShapedNested2Sig_unfold_ne hne hws).2.2.2.1

theorem wellShapedNested2Sig_outer_closed {regions : List RegionVar}
    {paramTys : List Ty} {retTy : Ty}
    (hne : nestedInnerRegionsOf regions paramTys retTy ≠ [])
    (hws : wellShapedNested2Sig regions paramTys retTy = Bool.true)
    {ρ : RegionVar} (hρ : ρ ∈ nestedInnerRegionsOf regions paramTys retTy) :
    ∀ ρ' ∈ outerRegionsOfInnerTys paramTys retTy ρ,
      regions.contains ρ' = Bool.true ∧
      (nestedInnerRegionsOf regions paramTys retTy).contains ρ' = Bool.false :=
  ((wellShapedNested2Sig_unfold_ne hne hws).2.2.2.2.1 ρ hρ).1

theorem wellShapedNested2Sig_outerChildDataTys_eq {regions : List RegionVar}
    {paramTys : List Ty} {retTy : Ty}
    (hne : nestedInnerRegionsOf regions paramTys retTy ≠ [])
    (hws : wellShapedNested2Sig regions paramTys retTy = Bool.true)
    {ρ : RegionVar} (hρ : ρ ∈ nestedInnerRegionsOf regions paramTys retTy) :
    ((outerRegionsOfInnerTys paramTys retTy ρ).filter (fun ρ' => regions.contains ρ')).flatMap
      (outerChildDataTysSig regions paramTys retTy) = retTy.nestedMutInnerDataTysAt ρ :=
  ((wellShapedNested2Sig_unfold_ne hne hws).2.2.2.2.1 ρ hρ).2.1

theorem wellShapedNested2Sig_nestedParamInnerClean {regions : List RegionVar}
    {paramTys : List Ty} {retTy : Ty}
    (hne : nestedInnerRegionsOf regions paramTys retTy ≠ [])
    (hws : wellShapedNested2Sig regions paramTys retTy = Bool.true)
    {ρ : RegionVar} (hρ : ρ ∈ nestedInnerRegionsOf regions paramTys retTy) :
    ∀ τ ∈ paramTys, τ.nestedParamInnerClean ρ = Bool.true :=
  ((wellShapedNested2Sig_unfold_ne hne hws).2.2.2.2.1 ρ hρ).2.2.1

theorem wellShapedNested2Sig_param_directMut {regions : List RegionVar}
    {paramTys : List Ty} {retTy : Ty}
    (hne : nestedInnerRegionsOf regions paramTys retTy ≠ [])
    (hws : wellShapedNested2Sig regions paramTys retTy = Bool.true)
    {ρ : RegionVar} (hρ : ρ ∈ nestedInnerRegionsOf regions paramTys retTy) :
    (paramTys.flatMap (Ty.nestedMutInnerDataTysAt ρ)).isEmpty = Bool.true ∨
      ∀ τ ∈ paramTys, τ.mayEmitDirectMutProj ρ = Bool.false :=
  ((wellShapedNested2Sig_unfold_ne hne hws).2.2.2.2.1 ρ hρ).2.2.2.1

theorem wellShapedNested2Sig_ret_directMut {regions : List RegionVar}
    {paramTys : List Ty} {retTy : Ty}
    (hne : nestedInnerRegionsOf regions paramTys retTy ≠ [])
    (hws : wellShapedNested2Sig regions paramTys retTy = Bool.true)
    {ρ : RegionVar} (hρ : ρ ∈ nestedInnerRegionsOf regions paramTys retTy) :
    (retTy.nestedMutInnerDataTysAt ρ).isEmpty = Bool.true ∨
      retTy.mayEmitDirectMutProj ρ = Bool.false :=
  ((wellShapedNested2Sig_unfold_ne hne hws).2.2.2.2.1 ρ hρ).2.2.2.2.1

theorem wellShapedNested2Sig_outer_le1 {regions : List RegionVar}
    {paramTys : List Ty} {retTy : Ty}
    (hne : nestedInnerRegionsOf regions paramTys retTy ≠ [])
    (hws : wellShapedNested2Sig regions paramTys retTy = Bool.true)
    {ρ : RegionVar} (hρ : ρ ∈ nestedInnerRegionsOf regions paramTys retTy) :
    (outerRegionsOfInnerTys paramTys retTy ρ).length ≤ 1 :=
  ((wellShapedNested2Sig_unfold_ne hne hws).2.2.2.2.1 ρ hρ).2.2.2.2.2

theorem wellShapedNested2Sig_retNestedChildMatchesErase {regions : List RegionVar}
    {paramTys : List Ty} {retTy : Ty}
    (hne : nestedInnerRegionsOf regions paramTys retTy ≠ [])
    (hws : wellShapedNested2Sig regions paramTys retTy = Bool.true) :
    retNestedChildMatchesErase regions paramTys retTy = Bool.true :=
  (wellShapedNested2Sig_unfold_ne hne hws).2.2.2.2.2

end WellShapedNested2SigAccessors

/-- Build the Stage 1a/1b signature region-abstraction list for `(regions, nestedInner)`:
    - for `ρ ∉ nestedInner`: one `main_ρ` abstraction (`waitsOn := []`);
    - for `ρ ∈ nestedInner`: `[pipe_ρ, main_ρ]` with `pipe_ρ.waitsOn := (outerOf ρ).filterMap (mainAbsId)`
      and `main_ρ.waitsOn := [pipe_ρ.absId]`. -/
def buildNestedAbsList (regions nestedInner : List RegionVar)
    (absIds pipeIds : List AbsId)
    (outerOf : RegionVar → List RegionVar)
    (pipeVals : RegionVar → List Val)
    (pipeProjs : RegionVar → List AbsProj)
    (mainVals : RegionVar → List Val)
    (mainProjs : RegionVar → List AbsProj)
    (pipeChildTys : RegionVar → List DataTy := fun _ => [])
    (outerEdgeTys : RegionVar → RegionVar → List DataTy := fun _ _ => [])
    (noPureShr : Bool := Bool.false) : List RegionAbs :=
  let mainPairs := absIds.zip regions
  let pipePairs := pipeIds.zip nestedInner
  regions.flatMap fun ρ =>
    let id_main := (lookupRegionAbsId? mainPairs ρ).getD 0
    if nestedInner.contains ρ then
      let id_pipe := (lookupRegionAbsId? pipePairs ρ).getD 0
      let pipeWaits := (outerOf ρ).filterMap (lookupRegionAbsId? mainPairs)
      [ { absId := id_pipe, regions := [ρ], vals := pipeVals ρ, projs := pipeProjs ρ,
          waitsOn := pipeWaits, edgeOutTys := [(id_main, pipeChildTys ρ)],
          noPureShr := noPureShr },
        { absId := id_main, regions := [ρ], vals := mainVals ρ, projs := mainProjs ρ,
          waitsOn := [id_pipe], edgeOutTys := [], noPureShr := noPureShr } ]
    else
      let outEdges := (nestedInner.filter (fun r_in => (outerOf r_in).contains ρ)).filterMap fun r_in =>
        (lookupRegionAbsId? pipePairs r_in).map fun id_pipe => (id_pipe, outerEdgeTys ρ r_in)
      [ { absId := id_main, regions := [ρ], vals := mainVals ρ, projs := mainProjs ρ,
          waitsOn := [], edgeOutTys := outEdges, noPureShr := noPureShr } ]

def FunDecl.outerEdgeDataTysAt (fd : FunDecl) (ρ_out ρ_in : RegionVar) : List DataTy :=
  Ty.nestedMutInnerDataTysForOuter ρ_out ρ_in fd.retTy

theorem mem_buildNestedAbsList_noPureShr
    (regions nestedInner : List RegionVar)
    (absIds pipeIds : List AbsId)
    (outerOf : RegionVar → List RegionVar)
    (pipeVals : RegionVar → List Val) (pipeProjs : RegionVar → List AbsProj)
    (mainVals : RegionVar → List Val) (mainProjs : RegionVar → List AbsProj)
    (pipeChildTys : RegionVar → List DataTy)
    (outerEdgeTys : RegionVar → RegionVar → List DataTy)
    (noPureShr : Bool) :
    ∀ A ∈ buildNestedAbsList regions nestedInner absIds pipeIds outerOf
      pipeVals pipeProjs mainVals mainProjs pipeChildTys outerEdgeTys noPureShr,
      A.noPureShr = noPureShr := by
  intro A hA
  simp only [buildNestedAbsList, List.mem_flatMap] at hA
  rcases hA with ⟨ρ, _, hmem⟩
  split at hmem <;> simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
  · rcases hmem with rfl | rfl <;> rfl
  · subst hmem; rfl

private theorem flatMap_congr_left {α β : Type _} {f g : α → List β} :
    ∀ {xs : List α}, (∀ x ∈ xs, f x = g x) → xs.flatMap f = xs.flatMap g
  | [], _ => rfl
  | x :: xs, h => by
    simp only [List.flatMap_cons]
    rw [h x List.mem_cons_self, flatMap_congr_left (fun y hy => h y (List.mem_cons_of_mem x hy))]

theorem buildNestedAbsList_nil_nestedInner
    (regions absIds pipeIds : List RegionVar)
    (outerOf : RegionVar → List RegionVar)
    (pipeVals : RegionVar → List Val) (pipeProjs : RegionVar → List AbsProj)
    (mainVals : RegionVar → List Val) (mainProjs : RegionVar → List AbsProj)
    (hlen : absIds.length = regions.length) (hnd : regions.Nodup)
    (pipeChildTys : RegionVar → List DataTy := fun _ => [])
    (outerEdgeTys : RegionVar → RegionVar → List DataTy := fun _ _ => [])
    (noPureShr : Bool := Bool.false) :
    buildNestedAbsList regions [] absIds pipeIds outerOf pipeVals pipeProjs mainVals mainProjs
      pipeChildTys outerEdgeTys noPureShr =
      (absIds.zip regions).map (fun (id, ρ) =>
        { absId := id, regions := [ρ], vals := mainVals ρ, projs := mainProjs ρ,
          edgeOutTys := [], noPureShr := noPureShr }) := by
  induction regions generalizing absIds with
  | nil =>
    cases absIds with
    | nil => rfl
    | cons _ _ => simp at hlen
  | cons r rs ih =>
    cases absIds with
    | nil => simp at hlen
    | cons a as =>
      simp only [List.length_cons, Nat.succ.injEq] at hlen
      simp only [List.nodup_cons] at hnd
      have hhead : (lookupRegionAbsId? ((a, r) :: as.zip rs) r).getD 0 = a := by
        simp [lookupRegionAbsId?]
      have hne_list : ∀ ρ ∈ rs,
          lookupRegionAbsId? ((a, r) :: as.zip rs) ρ = lookupRegionAbsId? (as.zip rs) ρ := by
        intro ρ hρ
        have hne_r : r ≠ ρ := fun hEq => hnd.1 (hEq ▸ hρ)
        simp [lookupRegionAbsId?, hne_r]
      have hih := ih as hlen hnd.2
      simp only [buildNestedAbsList, List.contains_nil, Bool.false_eq_true, ↓reduceIte,
        List.filter_nil, List.filterMap_nil] at hih ⊢
      rw [List.flatMap_cons, List.zip_cons_cons, List.map_cons, List.singleton_append,
        List.cons.injEq]
      refine ⟨?_, ?_⟩
      · dsimp only; rw [hhead]
      · rw [← hih]
        exact flatMap_congr_left (fun ρ hρ => by rw [hne_list ρ hρ])

theorem not_isStatic_of_mem_buildNestedAbsList
    {regions nestedInner : List RegionVar}
    {absIds pipeIds : List AbsId}
    {outerOf : RegionVar → List RegionVar}
    {pipeVals : RegionVar → List Val} {pipeProjs : RegionVar → List AbsProj}
    {mainVals : RegionVar → List Val} {mainProjs : RegionVar → List AbsProj}
    {pipeChildTys : RegionVar → List DataTy}
    {outerEdgeTys : RegionVar → RegionVar → List DataTy}
    {noPureShr : Bool}
    (hnoStatic : regions.contains staticRegion = Bool.false)
    {A : RegionAbs}
    (hA : A ∈ buildNestedAbsList regions nestedInner absIds pipeIds outerOf
      pipeVals pipeProjs mainVals mainProjs pipeChildTys outerEdgeTys noPureShr) :
    A.isStatic = Bool.false := by
  simp only [buildNestedAbsList, List.mem_flatMap] at hA
  obtain ⟨ρ, hρ, hmem⟩ := hA
  have hne : ρ ≠ staticRegion := fun heq => by
    subst heq
    rw [List.contains_iff_mem.mpr hρ] at hnoStatic
    cases hnoStatic
  have hrf : ([ρ] == [staticRegion]) = Bool.false := by simp [hne]
  split at hmem <;> simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
  · rcases hmem with rfl | rfl <;> exact hrf
  · subst hmem; exact hrf

theorem filter_not_isStatic_buildNestedAbsList
    (regions nestedInner : List RegionVar)
    (absIds pipeIds : List AbsId)
    (outerOf : RegionVar → List RegionVar)
    (pipeVals : RegionVar → List Val) (pipeProjs : RegionVar → List AbsProj)
    (mainVals : RegionVar → List Val) (mainProjs : RegionVar → List AbsProj)
    (pipeChildTys : RegionVar → List DataTy)
    (outerEdgeTys : RegionVar → RegionVar → List DataTy)
    (noPureShr : Bool)
    (hnoStatic : regions.contains staticRegion = Bool.false) :
    (buildNestedAbsList regions nestedInner absIds pipeIds outerOf
      pipeVals pipeProjs mainVals mainProjs pipeChildTys outerEdgeTys noPureShr).filter
      (!·.isStatic) =
    buildNestedAbsList regions nestedInner absIds pipeIds outerOf
      pipeVals pipeProjs mainVals mainProjs pipeChildTys outerEdgeTys noPureShr := by
  rw [List.filter_eq_self]
  intro A hA
  simp [not_isStatic_of_mem_buildNestedAbsList hnoStatic hA]

/-- Computable check for whether abstraction ID `absId` occurs in `Ω.abs`. -/
def State.hasAbsId (Ω : State) (absId : AbsId) : Bool :=
  Ω.abs.any (fun A => A.absId == absId)

theorem State.freshAbsId_of_hasAbsId_false {Ω : State} {absId : AbsId}
    (h : Ω.hasAbsId absId = Bool.false := by decide) : Ω.FreshAbsId absId := by
  simp only [State.hasAbsId, List.any_eq_false] at h
  rintro ⟨A, hA, rfl⟩
  exact h A hA (beq_self_eq_true A.absId)

/-- Instantiate a function signature at a modular call site (`inst_sig(Ω, \vec{ρ}, \vec{v}, τ_ret)`, Figure 44). -/
inductive InstSig (Ω : State) (regions : List RegionVar) (paramTys : List Ty)
    (argVals : List Val) (retTy : Ty) :
    List RegionAbs → Val → Prop where
  | mk {A_in A_out : RegionVar → List Val × List AbsProj} {absIds : List AbsId} {v_out : Val}
      (hlen : absIds.length = regions.length)
      (hnodupAbs : absIds.Nodup)
      (hfreshAbs : ∀ id ∈ absIds, Ω.FreshAbsId id)
      (htyped : WellTypedArgs Ω regions argVals paramTys)
      (hin : ∀ ρ ∈ regions, ProjInputs Ω ρ argVals paramTys (A_in ρ).1 (A_in ρ).2)
      (hout : ProjOutput Ω retTy v_out A_out)
      (hshrValid : ∀ v ∈ argVals, ∀ ℓ, v.containsBorrowShrRes ℓ →
        ∃ h v_shr, Ω.lookup h = some (.loanShr ℓ v_shr))
      (hdisjOut : ∀ v ∈ argVals, ∀ ℓ,
        (v_out.containsLoan ℓ = Bool.true ∨ AbsMap.containsLoan A_out ℓ) →
        v.containsLoan ℓ = Bool.false := by
        intro v _ ℓ hdisj
        rcases hdisj with hv | ⟨_, ⟨_, hw, _⟩ | ⟨_, hp, _⟩⟩ <;> simp_all [Val.containsLoan])
      (hprojPart : InstSig.projPartitionOk Ω (regions.flatMap (fun ρ => (A_in ρ).2)) = Bool.true := by
        decide)
      (hopaqueRet : opaqueSharedRetOk argVals paramTys retTy = Bool.true := by decide)
      (hnested : nestedInnerRegionsOf regions paramTys retTy = [] := by decide)
      (hself : hasSelfNestedMutTys paramTys retTy = Bool.false := by decide)
      (noPureShr : Bool := Bool.false)
      (staticId : AbsId :=
        max (Ω.abs.foldl (fun m A => max m A.absId) 0) (absIds.foldl max 0) + 1)
      (hstaticDisj : staticId ∉ absIds := by decide)
      (hstaticFresh : Ω.FreshAbsId staticId := by
        first | exact State.freshAbsId_of_hasAbsId_false (by decide) | decide | assumption)
      (hnoStaticReg : regions.contains staticRegion = Bool.false := by decide)
      (hparamShape : paramTys.all Ty.staticShapeOk = Bool.true := by decide)
      (hretShape : retTy.staticShapeOk = Bool.true := by decide) :
      InstSig Ω regions paramTys argVals retTy
        ((absIds.zip regions).map (fun (id, ρ) =>
          { absId := id
            regions := [ρ]
            vals := (A_in ρ).1 ++ (A_out ρ).1
            projs := (A_in ρ).2 ++ (A_out ρ).2
            noPureShr := noPureShr }) ++
         mkStaticOutAbs staticId (A_out staticRegion).1)
        v_out
  | mkNested {A_in A_out : RegionVar → List Val × List AbsProj}
      {A_in_dir A_in_nest : RegionVar → List Val}
      {P_in P_out : RegionVar → List AbsProj}
      {absIds pipeIds : List AbsId} {v_out : Val}
      (hnested : nestedInnerRegionsOf regions paramTys retTy ≠ [])
      (hself : hasSelfNestedMutTys paramTys retTy = Bool.false := by decide)
      (hnodupReg : regions.Nodup := by decide)
      (hlen : absIds.length = regions.length)
      (hlenPipe : pipeIds.length = (nestedInnerRegionsOf regions paramTys retTy).length)
      (hnodupAbs : (absIds ++ pipeIds).Nodup)
      (hfreshAbs : ∀ id ∈ absIds ++ pipeIds, Ω.FreshAbsId id)
      (htyped : WellTypedArgsNested Ω regions argVals paramTys)
      (hin : ∀ ρ ∈ regions, ProjInputsNested Ω ρ argVals paramTys
        (A_in_dir ρ) (A_in_nest ρ) (A_in ρ).2 (P_in ρ))
      (hA_in_vals : ∀ ρ ∈ regions, (A_in ρ).1 = A_in_dir ρ ++ A_in_nest ρ := by intro _ _; rfl)
      (hout : ProjOutputNested Ω retTy v_out A_out P_out)
      (hshrValid : ∀ v ∈ argVals, ∀ ℓ, v.containsBorrowShrRes ℓ →
        ∃ h v_shr, Ω.lookup h = some (.loanShr ℓ v_shr))
      (hdisjOut : ∀ v ∈ argVals, ∀ ℓ,
        (v_out.containsLoan ℓ = Bool.true ∨ AbsMap.containsLoan A_out ℓ) →
        v.containsLoan ℓ = Bool.false := by
        intro v _ ℓ hdisj
        rcases hdisj with hv | ⟨_, ⟨_, hw, _⟩ | ⟨_, hp, _⟩⟩ <;> simp_all [Val.containsLoan])
      (hprojPart : InstSig.projPartitionOk Ω (regions.flatMap (fun ρ => (A_in ρ).2)) = Bool.true := by
        decide)
      (hopaqueRet : opaqueSharedRetOk argVals paramTys retTy = Bool.true := by decide)
      (hws2 : wellShapedNested2Sig regions paramTys retTy = Bool.true := by decide)
      (hord : nestedArgMutOrderOk regions argVals paramTys = Bool.true := by decide)
      (pipeChildTys : RegionVar → List DataTy := fun _ => [])
      (outerEdgeTys : RegionVar → RegionVar → List DataTy := fun _ _ => [])
      (noPureShr : Bool := Bool.false)
      (staticId : AbsId :=
        max (Ω.abs.foldl (fun m A => max m A.absId) 0) ((absIds ++ pipeIds).foldl max 0) + 1)
      (hstaticDisj : staticId ∉ absIds ++ pipeIds := by decide)
      (hstaticFresh : Ω.FreshAbsId staticId := by
        first | exact State.freshAbsId_of_hasAbsId_false (by decide) | decide | assumption)
      (hnoStaticReg : regions.contains staticRegion = Bool.false := by decide)
      (hparamShape : paramTys.all Ty.staticShapeOk = Bool.true := by decide)
      (hretShape : retTy.staticShapeOk = Bool.true := by decide) :
      InstSig Ω regions paramTys argVals retTy
        (buildNestedAbsList regions (nestedInnerRegionsOf regions paramTys retTy) absIds pipeIds
          (outerRegionsOfInnerTys paramTys retTy)
          (fun _ => []) (fun ρ => P_in ρ ++ P_out ρ)
          (fun ρ => (A_in ρ).1 ++ (A_out ρ).1) (fun ρ => (A_in ρ).2 ++ (A_out ρ).2)
          pipeChildTys outerEdgeTys noPureShr ++
         mkStaticOutAbs staticId (A_out staticRegion).1)
        v_out

/-- Panic-edge signature instantiation `InstSigPanic` for Stage 1a/1b modular calls:
    preserves `(regions, paramTys, retTy)`'s exact topology while omitting return-value
    projection `ProjOutput*` and `'static` output abstractions. -/
inductive InstSigPanic (Ω : State) (regions : List RegionVar) (paramTys : List Ty)
    (argVals : List Val) (retTy : Ty) :
    List RegionAbs → Prop where
  | mk {A_in : RegionVar → List Val × List AbsProj} {absIds : List AbsId}
      (hlen : absIds.length = regions.length)
      (hnodupAbs : absIds.Nodup)
      (hfreshAbs : ∀ id ∈ absIds, Ω.FreshAbsId id)
      (htyped : WellTypedArgs Ω regions argVals paramTys)
      (hin : ∀ ρ ∈ regions, ProjInputs Ω ρ argVals paramTys (A_in ρ).1 (A_in ρ).2)
      (hshrValid : ∀ v ∈ argVals, ∀ ℓ, v.containsBorrowShrRes ℓ →
        ∃ h v_shr, Ω.lookup h = some (.loanShr ℓ v_shr))
      (hprojPart : InstSig.projPartitionOk Ω (regions.flatMap (fun ρ => (A_in ρ).2)) = Bool.true := by
        decide)
      (hnested : nestedInnerRegionsOf regions paramTys retTy = [] := by decide)
      (hself : hasSelfNestedMutTys paramTys retTy = Bool.false := by decide)
      (noPureShr : Bool := Bool.false)
      (hnoStaticReg : regions.contains staticRegion = Bool.false := by decide)
      (hparamShape : paramTys.all Ty.staticShapeOk = Bool.true := by decide)
      (hretShape : retTy.staticShapeOk = Bool.true := by decide) :
      InstSigPanic Ω regions paramTys argVals retTy
        ((absIds.zip regions).map (fun (id, ρ) =>
          { absId := id
            regions := [ρ]
            vals := (A_in ρ).1
            projs := (A_in ρ).2
            noPureShr := noPureShr }))
  | mkNested {A_in : RegionVar → List Val × List AbsProj}
      {A_in_dir A_in_nest : RegionVar → List Val}
      {P_in : RegionVar → List AbsProj}
      {absIds pipeIds : List AbsId}
      (hnested : nestedInnerRegionsOf regions paramTys retTy ≠ [])
      (hself : hasSelfNestedMutTys paramTys retTy = Bool.false := by decide)
      (hnodupReg : regions.Nodup := by decide)
      (hlen : absIds.length = regions.length)
      (hlenPipe : pipeIds.length = (nestedInnerRegionsOf regions paramTys retTy).length)
      (hnodupAbs : (absIds ++ pipeIds).Nodup)
      (hfreshAbs : ∀ id ∈ absIds ++ pipeIds, Ω.FreshAbsId id)
      (htyped : WellTypedArgsNested Ω regions argVals paramTys)
      (hin : ∀ ρ ∈ regions, ProjInputsNested Ω ρ argVals paramTys
        (A_in_dir ρ) (A_in_nest ρ) (A_in ρ).2 (P_in ρ))
      (hA_in_vals : ∀ ρ ∈ regions, (A_in ρ).1 = A_in_dir ρ ++ A_in_nest ρ := by intro _ _; rfl)
      (hshrValid : ∀ v ∈ argVals, ∀ ℓ, v.containsBorrowShrRes ℓ →
        ∃ h v_shr, Ω.lookup h = some (.loanShr ℓ v_shr))
      (hprojPart : InstSig.projPartitionOk Ω (regions.flatMap (fun ρ => (A_in ρ).2)) = Bool.true := by
        decide)
      (hws2 : wellShapedNested2Sig regions paramTys retTy = Bool.true := by decide)
      (hord : nestedArgMutOrderOk regions argVals paramTys = Bool.true := by decide)
      (pipeChildTys : RegionVar → List DataTy := fun _ => [])
      (noPureShr : Bool := Bool.false)
      (hnoStaticReg : regions.contains staticRegion = Bool.false := by decide)
      (hparamShape : paramTys.all Ty.staticShapeOk = Bool.true := by decide)
      (hretShape : retTy.staticShapeOk = Bool.true := by decide) :
      InstSigPanic Ω regions paramTys argVals retTy
        (buildNestedAbsList regions (nestedInnerRegionsOf regions paramTys retTy) absIds pipeIds
          (outerRegionsOfInnerTys paramTys retTy)
          (fun _ => []) P_in
          (fun ρ => (A_in ρ).1) (fun ρ => (A_in ρ).2)
          pipeChildTys (fun _ _ => []) noPureShr)

/-- Stage 2b General DAG `InstSigDag`: standalone 1-constructor judgment supporting
    depth ≥ 3 `.refMut` chains (`nestedMutShapeOk`), multi-outer, multi-inner, and sibling
    `outlives` edges (`buildDagAbsList`), kept disjoint from Stage 1a/1b `InstSig`. -/
inductive InstSigDag (Ω : State) (regions : List RegionVar) (paramTys : List Ty)
    (argVals : List Val) (retTy : Ty) (outlives : List (RegionVar × RegionVar)) :
    List RegionAbs → Val → Prop where
  | mk {A_in A_out : RegionVar → List Val × List AbsProj}
      {A_in_dir A_in_nest : RegionVar → List Val}
      {P_in P_out : RegionVar → List AbsProj}
      {absIds pipeIds : List AbsId} {v_out : Val}
      (hdag : ¬ (nestedInnerRegionsDagOf regions paramTys retTy = [] ∧ outlives = []))
      (hself : hasSelfNestedMutTys paramTys retTy = Bool.false := by decide)
      (hnodupReg : regions.Nodup := by decide)
      (hlen : absIds.length = regions.length)
      (hlenPipe : pipeIds.length = (nestedInnerRegionsDagOf regions paramTys retTy).length)
      (hnodupAbs : (absIds ++ pipeIds).Nodup)
      (hfreshAbs : ∀ id ∈ absIds ++ pipeIds, Ω.FreshAbsId id)
      (htyped : WellTypedArgsDag Ω regions argVals paramTys)
      (hin : ∀ ρ ∈ regions, ProjInputsDag Ω ρ argVals paramTys
        (A_in_dir ρ) (A_in_nest ρ) (A_in ρ).2 (P_in ρ))
      (hA_in_vals : ∀ ρ ∈ regions, (A_in ρ).1 = A_in_dir ρ ++ A_in_nest ρ := by intro _ _; rfl)
      (hout : ProjOutputDag Ω retTy v_out A_out P_out)
      (hshrValid : ∀ v ∈ argVals, ∀ ℓ, v.containsBorrowShrRes ℓ →
        ∃ h v_shr, Ω.lookup h = some (.loanShr ℓ v_shr))
      (hdisjOut : ∀ v ∈ argVals, ∀ ℓ,
        (v_out.containsLoan ℓ = Bool.true ∨ AbsMapDag.containsLoan A_out ℓ ∨
          PipeProjMapDag.containsLoan P_out ℓ) →
        v.containsLoan ℓ = Bool.false := by
        intro v _ ℓ hdisj
        rcases hdisj with hv | ⟨_, ⟨_, hw, _⟩ | ⟨_, hp, _⟩⟩ | ⟨_, _, hp, _⟩ <;> simp_all [Val.containsLoan])
      (hprojPart : InstSig.projPartitionOk Ω (regions.flatMap (fun ρ => (A_in ρ).2)) = Bool.true := by
        decide)
      (hopaqueRet : opaqueSharedRetOk argVals paramTys retTy = Bool.true := by decide)
      (hwsDag : wellShapedDagSig regions paramTys retTy outlives = Bool.true := by decide)
      (hord : nestedArgMutOrderOkDag regions argVals paramTys = Bool.true := by decide)
      (pipeChildTys : RegionVar → List DataTy := fun _ => [])
      (outerEdgeTys : RegionVar → RegionVar → List DataTy := fun _ _ => [])
      (outlEdgeTys : RegionVar → RegionVar → List DataTy := fun _ _ => [])
      (noPureShr : Bool := Bool.false)
      (staticId : AbsId :=
        max (Ω.abs.foldl (fun m A => max m A.absId) 0) ((absIds ++ pipeIds).foldl max 0) + 1)
      (hstaticDisj : staticId ∉ absIds ++ pipeIds := by decide)
      (hstaticFresh : Ω.FreshAbsId staticId := by
        first | exact State.freshAbsId_of_hasAbsId_false (by decide) | decide | assumption)
      (hnoStaticReg : regions.contains staticRegion = Bool.false := by decide)
      (hparamShape : paramTys.all Ty.staticShapeOk = Bool.true := by decide)
      (hretShape : retTy.staticShapeOk = Bool.true := by decide) :
      InstSigDag Ω regions paramTys argVals retTy outlives
        (buildDagAbsList regions (nestedInnerRegionsDagOf regions paramTys retTy) absIds pipeIds
          (outerRegionsOfInnerDagTys paramTys retTy) outlives
          (fun _ => []) (fun ρ => P_in ρ ++ P_out ρ)
          (fun ρ => (A_in ρ).1 ++ (A_out ρ).1) (fun ρ => (A_in ρ).2 ++ (A_out ρ).2)
          pipeChildTys outerEdgeTys outlEdgeTys noPureShr ++
         mkStaticOutAbs staticId (A_out staticRegion).1)
        v_out

/-- Stage 2b General DAG panic-edge signature instantiation `InstSigDagPanic`:
    preserves `(regions, paramTys, retTy, outlives)`'s exact DAG topology while omitting
    return-value projection `ProjOutputDag` and `'static` output abstractions. -/
inductive InstSigDagPanic (Ω : State) (regions : List RegionVar) (paramTys : List Ty)
    (argVals : List Val) (retTy : Ty) (outlives : List (RegionVar × RegionVar)) :
    List RegionAbs → Prop where
  | mk {A_in : RegionVar → List Val × List AbsProj}
      {A_in_dir A_in_nest : RegionVar → List Val}
      {P_in : RegionVar → List AbsProj}
      {absIds pipeIds : List AbsId}
      (hdag : ¬ (nestedInnerRegionsDagOf regions paramTys retTy = [] ∧ outlives = []))
      (hself : hasSelfNestedMutTys paramTys retTy = Bool.false := by decide)
      (hnodupReg : regions.Nodup := by decide)
      (hlen : absIds.length = regions.length)
      (hlenPipe : pipeIds.length = (nestedInnerRegionsDagOf regions paramTys retTy).length)
      (hnodupAbs : (absIds ++ pipeIds).Nodup)
      (hfreshAbs : ∀ id ∈ absIds ++ pipeIds, Ω.FreshAbsId id)
      (htyped : WellTypedArgsDag Ω regions argVals paramTys)
      (hin : ∀ ρ ∈ regions, ProjInputsDag Ω ρ argVals paramTys
        (A_in_dir ρ) (A_in_nest ρ) (A_in ρ).2 (P_in ρ))
      (hA_in_vals : ∀ ρ ∈ regions, (A_in ρ).1 = A_in_dir ρ ++ A_in_nest ρ := by intro _ _; rfl)
      (hshrValid : ∀ v ∈ argVals, ∀ ℓ, v.containsBorrowShrRes ℓ →
        ∃ h v_shr, Ω.lookup h = some (.loanShr ℓ v_shr))
      (hprojPart : InstSig.projPartitionOk Ω (regions.flatMap (fun ρ => (A_in ρ).2)) = Bool.true := by
        decide)
      (hwsDag : wellShapedDagSig regions paramTys retTy outlives = Bool.true := by decide)
      (hord : nestedArgMutOrderOkDag regions argVals paramTys = Bool.true := by decide)
      (pipeChildTys : RegionVar → List DataTy := fun _ => [])
      (outlEdgeTys : RegionVar → RegionVar → List DataTy := fun _ _ => [])
      (noPureShr : Bool := Bool.false)
      (hnoStaticReg : regions.contains staticRegion = Bool.false := by decide)
      (hparamShape : paramTys.all Ty.staticShapeOk = Bool.true := by decide)
      (hretShape : retTy.staticShapeOk = Bool.true := by decide) :
      InstSigDagPanic Ω regions paramTys argVals retTy outlives
        (buildDagAbsList regions (nestedInnerRegionsDagOf regions paramTys retTy) absIds pipeIds
          (outerRegionsOfInnerDagTys paramTys retTy) outlives
          (fun _ => []) P_in
          (fun ρ => (A_in ρ).1) (fun ρ => (A_in ρ).2)
          pipeChildTys (fun _ _ => []) outlEdgeTys noPureShr)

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

/-- Computable check for whether `borrow^r ℓ` (reserved borrow only) occurs anywhere in `Ω`. -/
def State.hasBorrowRes (Ω : State) (ℓ : Loan) : Bool :=
  (Iris.Std.FiniteMap.toList (M := StateF) Ω.env).any (fun p => p.2.containsBorrowRes ℓ) ||
  Ω.abs.any (fun A => A.containsBorrowRes ℓ)

theorem State.not_containsBorrowRes_of_hasBorrowRes_false {Ω : State} {ℓ : Loan}
    (h : Ω.hasBorrowRes ℓ = Bool.false := by decide) : ¬ Ω.containsBorrowRes ℓ := by
  simp only [State.hasBorrowRes, Bool.or_eq_false_iff, List.any_eq_false] at h
  rcases h with ⟨henv, habs⟩
  rintro (⟨id, v, hget, hbor⟩ | ⟨A, hA, hbor⟩)
  · have hmem : (id, v) ∈ Iris.Std.FiniteMap.toList (M := StateF) Ω.env :=
      (Iris.Std.LawfulFiniteMap.toList_get (M := StateF) (m := Ω.env) (k := id) (v := v)).mpr hget
    exact henv (id, v) hmem hbor
  · exact habs A hA hbor

alias not_containsBorrowRes_of_hasBorrowRes_false :=
  State.not_containsBorrowRes_of_hasBorrowRes_false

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
  | .lit _, _ | .rawPtr _ _ _, _ | .left _ _, _ | .right _ _, _ | .pair _ _, _ | .bot _, _
  | .loanMut _ _, _ | .borrowMut _ _, _ | .borrowShr _ _, _ | .borrowRes _ _, _
  | .sym _ _, _ | .symB _ _, _ | .ignored _, _ => hp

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

/-- An internal residual link between `pipe_ρ` (output side) and `main_ρ` (input side) at `FinalSym`. -/
inductive InternalLink where
  /-- Concrete mutable link: `borrowMut ℓ (.ignored τ)` in `pipe_ρ.vals` paired with
      `loanMut ℓ τ` in `main_ρ.vals` (`swap_inner`, `get`, `rebor_pair_swap`). -/
  | mutLoan (ℓ : Loan) (τ : Ty)
  /-- Symbolic projector link: `projBorrows σ τ [ρ]` in `pipe_ρ.projs` paired with
      `projLoans σ τ [ρ]` in `main_ρ.projs` (`id`). -/
  | symProj (σ : SymId) (τ : Ty)
  deriving DecidableEq, Repr

namespace InternalLink

/-- Value entry contributed to `pipe_ρ.vals`. -/
def pipeVals : InternalLink → List Val
  | .mutLoan ℓ τ => [.borrowMut ℓ (.ignored τ)]
  | .symProj _ _ => []

/-- Projector entry contributed to `pipe_ρ.projs`. -/
def pipeProjs (ρ : RegionVar) : InternalLink → List AbsProj
  | .mutLoan _ _ => []
  | .symProj σ τ => [.projBorrows σ τ [ρ]]

/-- Value entry contributed to `main_ρ.vals`. -/
def mainVals : InternalLink → List Val
  | .mutLoan ℓ τ => [.loanMut ℓ τ]
  | .symProj _ _ => []

/-- Projector entry contributed to `main_ρ.projs`. -/
def mainProjs (ρ : RegionVar) : InternalLink → List AbsProj
  | .mutLoan _ _ => []
  | .symProj σ τ => [.projLoans σ τ [ρ]]

/-- Erased `DataTy` of the residual `Rem_ρ` slot corresponding to this internal link. -/
def dataTy (ρ : RegionVar) : InternalLink → Option DataTy
  | .mutLoan _ τ => some (eraseTyData τ)
  | .symProj _ τ => giveBackDataTy? [ρ] τ

/-- Decidable check that `links` consists of `.mutLoan _ τ` (`!τ.hasBorrows`)
    followed by `.symProj _ τ`. -/
def mutBeforeSymProj : List InternalLink → Bool
  | [] => Bool.true
  | .mutLoan _ τ :: rest => !τ.hasBorrows && mutBeforeSymProj rest
  | .symProj _ _ :: rest =>
    rest.all (fun | .symProj _ _ => Bool.true | _ => Bool.false)

/-- DAG generalization of `mutBeforeSymProj`: allows nested mutable links (`τ.nestedMutShapeOk`,
    e.g. `pipe_'b → main_'b` in depth-3 `set_mut3`) before `.symProj` links. -/
def mutBeforeSymProjDag : List InternalLink → Bool
  | [] => Bool.true
  | .mutLoan _ τ :: rest =>
      (!τ.hasBorrows || τ.nestedMutShapeOk) && mutBeforeSymProjDag rest
  | .symProj _ _ :: rest =>
      rest.all (fun | .symProj _ _ => Bool.true | _ => Bool.false)

end InternalLink

/-- `Init` judgment for function borrow-checking (Figure 44 of arXiv:2404.02680 + Stage 1b `(pipe_ρ, main_ρ)`):
    constructs the initial symbolic state `Ω₀` for `fd` from `InitExternList`/`InitExternNestedList` (`A_ext`)
    and `ProjOutputList`/`ProjOutputNestedList` (`paramVals`, `A_out_params`). -/
inductive InitSym (fd : FunDecl) :
    List AbsId → (RegionVar → List Val × List AbsProj) → List Val → State → Prop where
  | mk {absIds : List AbsId} {A_ext A_out_params : RegionVar → List Val × List AbsProj}
      {paramVals : List Val} {A_in : List RegionAbs} {staticId : AbsId}
      (hlenAbs : absIds.length = fd.regions.length)
      (hnodupAbs : absIds.Nodup)
      (hext : InitExternList State.empty (fd.params.map Prod.snd) A_ext)
      (hparams : ProjOutputList State.empty (fd.params.map Prod.snd) paramVals A_out_params)
      (hdisjExtParams : ∀ ℓ, AbsMap.containsLoan A_ext ℓ →
        (paramVals.any (fun v => v.containsLoan ℓ)) = Bool.false ∧ ¬ AbsMap.containsLoan A_out_params ℓ)
      (hdisjExtParamsSym : ∀ σ, AbsMap.containsSym A_ext σ →
        (paramVals.any (fun v => v.containsSym σ)) = Bool.false ∧ ¬ AbsMap.containsSym A_out_params σ := by
        intro σ hσ; exfalso; obtain ⟨ρ, h⟩ := hσ; simp_all [AbsMap.containsSym])
      (hA_in : A_in = (absIds.zip fd.regions).map (fun (id, ρ) =>
        { absId := id
          regions := [ρ]
          vals := (A_ext ρ).1 ++ (A_out_params ρ).1
          projs := (A_ext ρ).2 ++ (A_out_params ρ).2
          noPureShr := !fd.isPureShrCallee }) ++
        mkStaticOutAbs staticId (A_out_params staticRegion).1)
      (hnodupVars : (fd.retVar :: (fd.params.map Prod.fst ++ fd.locals.map Prod.fst)).Nodup := by decide)
      (hnodupRegions : fd.regions.Nodup := by decide)
      (hnested : fd.nestedInnerRegions = [] := by decide)
      (hself : hasSelfNestedMut fd.params fd.retTy = Bool.false := by decide)
      (houtlives : fd.outlives = [] := by decide)
      (hstaticDisj : staticId ∉ absIds := by decide)
      (hnoStaticReg : fd.regions.contains staticRegion = Bool.false := by decide)
      (hparamShape : (fd.params.map Prod.snd).all Ty.staticShapeOk = Bool.true := by decide) :
      InitSym fd absIds A_ext paramVals (fd.initSymState paramVals A_in)
  | mkNested {absIds pipeIds : List AbsId}
      {A_ext A_out_params : RegionVar → List Val × List AbsProj}
      {P_ext P_out_params : RegionVar → List AbsProj}
      {paramVals : List Val} {A_in : List RegionAbs} {staticId : AbsId}
      (hnested : fd.nestedInnerRegions ≠ [])
      (hself : hasSelfNestedMut fd.params fd.retTy = Bool.false := by decide)
      (hlenAbs : absIds.length = fd.regions.length)
      (hlenPipe : pipeIds.length = fd.nestedInnerRegions.length)
      (hnodupAbs : (absIds ++ pipeIds).Nodup)
      (hext : InitExternNestedList State.empty (fd.params.map Prod.snd) A_ext P_ext)
      (hparams : ProjOutputNestedList State.empty (fd.params.map Prod.snd) paramVals A_out_params P_out_params)
      (hdisjExtParams : ∀ ℓ, (AbsMap.containsLoan A_ext ℓ ∨ PipeProjMap.containsLoan P_ext ℓ) →
        (paramVals.any (fun v => v.containsLoan ℓ)) = Bool.false ∧
          ¬ AbsMap.containsLoan A_out_params ℓ ∧ ¬ PipeProjMap.containsLoan P_out_params ℓ)
      (hdisjExtParamsSym : ∀ σ, (AbsMap.containsSym A_ext σ ∨ PipeProjMap.containsSym P_ext σ) →
        (paramVals.any (fun v => v.containsSym σ)) = Bool.false ∧
          ¬ AbsMap.containsSym A_out_params σ ∧ ¬ PipeProjMap.containsSym P_out_params σ)
      (hA_in : A_in = buildNestedAbsList fd.regions fd.nestedInnerRegions absIds pipeIds
        fd.outerRegionsOfInner
        (fun _ => []) (fun ρ => P_ext ρ ++ P_out_params ρ)
        (fun ρ => (A_ext ρ).1 ++ (A_out_params ρ).1) (fun ρ => (A_ext ρ).2 ++ (A_out_params ρ).2)
        (fun _ => []) (fun _ _ => []) (fd.hasNonStaticMutSignature || !fd.isPureShrCallee) ++
        mkStaticOutAbs staticId (A_out_params staticRegion).1)
      (hnodupVars : (fd.retVar :: (fd.params.map Prod.fst ++ fd.locals.map Prod.fst)).Nodup := by decide)
      (hnodupRegions : fd.regions.Nodup := by decide)
      (hws2 : wellShapedNested2Sig fd.regions (fd.params.map Prod.snd) fd.retTy = Bool.true := by decide)
      (houtlives : fd.outlives = [] := by decide)
      (hstaticDisj : staticId ∉ absIds ++ pipeIds := by decide)
      (hnoStaticReg : fd.regions.contains staticRegion = Bool.false := by decide)
      (hparamShape : (fd.params.map Prod.snd).all Ty.staticShapeOk = Bool.true := by decide) :
      InitSym fd absIds A_ext paramVals (fd.initSymState paramVals A_in)

/-- Stage 2b General DAG `Init` judgment (`buildDagAbsList`), kept separate from `InitSym`. -/
inductive InitSymDag (fd : FunDecl) (absIds : List AbsId)
    (A_ext : RegionVar → List Val × List AbsProj) : List Val → State → Prop where
  | mk {pipeIds : List AbsId}
      {A_out_params : RegionVar → List Val × List AbsProj}
      {P_ext P_out_params : RegionVar → List AbsProj}
      {paramVals : List Val} {A_in : List RegionAbs} {staticId : AbsId}
      (hdag : ¬ (fd.nestedInnerRegionsDag = [] ∧ fd.outlives = []))
      (hself : hasSelfNestedMut fd.params fd.retTy = Bool.false := by decide)
      (hlenAbs : absIds.length = fd.regions.length)
      (hlenPipe : pipeIds.length = fd.nestedInnerRegionsDag.length)
      (hnodupAbs : (absIds ++ pipeIds).Nodup)
      (hext : InitExternDagList State.empty (fd.params.map Prod.snd) A_ext P_ext)
      (hparams : ProjOutputDagList State.empty (fd.params.map Prod.snd) paramVals A_out_params P_out_params)
      (hdisjExtParams : ∀ ℓ, (AbsMapDag.containsLoan A_ext ℓ ∨ PipeProjMapDag.containsLoan P_ext ℓ) →
        (paramVals.any (fun v => v.containsLoan ℓ)) = Bool.false ∧
          ¬ AbsMapDag.containsLoan A_out_params ℓ ∧ ¬ PipeProjMapDag.containsLoan P_out_params ℓ)
      (hdisjExtParamsSym : ∀ σ, (AbsMapDag.containsSym A_ext σ ∨ PipeProjMapDag.containsSym P_ext σ) →
        (paramVals.any (fun v => v.containsSym σ)) = Bool.false ∧
          ¬ AbsMapDag.containsSym A_out_params σ ∧ ¬ PipeProjMapDag.containsSym P_out_params σ)
      (hA_in : A_in = buildDagAbsList fd.regions fd.nestedInnerRegionsDag absIds pipeIds
        fd.outerRegionsOfInnerDag fd.outlives
        (fun _ => []) (fun ρ => P_ext ρ ++ P_out_params ρ)
        (fun ρ => (A_ext ρ).1 ++ (A_out_params ρ).1) (fun ρ => (A_ext ρ).2 ++ (A_out_params ρ).2)
        (fun _ => []) (fun _ _ => []) (fun _ _ => []) (fd.hasNonStaticMutSignature || !fd.isPureShrCallee) ++
        mkStaticOutAbs staticId (A_out_params staticRegion).1)
      (hnodupVars : (fd.retVar :: (fd.params.map Prod.fst ++ fd.locals.map Prod.fst)).Nodup := by decide)
      (hnodupRegions : fd.regions.Nodup := by decide)
      (hwsDag : wellShapedDagSig fd.regions (fd.params.map Prod.snd) fd.retTy fd.outlives = Bool.true := by decide)
      (hstaticDisj : staticId ∉ absIds ++ pipeIds := by decide)
      (hnoStaticReg : fd.regions.contains staticRegion = Bool.false := by decide)
      (hparamShape : (fd.params.map Prod.snd).all Ty.staticShapeOk = Bool.true := by decide) :
      InitSymDag fd absIds A_ext paramVals (fd.initSymState paramVals A_in)

/-- `Final` judgment for function borrow-checking (Figure 44 of arXiv:2404.02680 + Stage 1b `(pipe_ρ, main_ρ, Rem_ρ)`). -/
inductive FinalSym (fd : FunDecl) (absIds : List AbsId)
    (A_ext : RegionVar → List Val × List AbsProj) (Ω₀ Ω' : State) : State → Prop where
  | mk {v_out : Val} {A_out_ret : RegionVar → List Val × List AbsProj}
      {A_sig : List RegionAbs} {staticId : AbsId}
      (hret₀ : ProjOutput Ω₀ fd.retTy v_out A_out_ret)
      (hret' : ProjOutput Ω' fd.retTy v_out A_out_ret)
      (hA_sig : A_sig = (absIds.zip fd.regions).map (fun (id, ρ) =>
        { absId := id
          regions := [ρ]
          vals := (A_out_ret ρ).1 ++ (A_ext ρ).1
          projs := (A_out_ret ρ).2 ++ (A_ext ρ).2
          noPureShr := !fd.isPureShrCallee }) ++
        mkStaticOutAbs staticId (A_out_ret staticRegion).1)
      (hnested : fd.nestedInnerRegions = [] := by decide)
      (houtlives : fd.outlives = [] := by decide)
      (hstaticDisj : staticId ∉ absIds := by decide)
      (hnoStaticReg : fd.regions.contains staticRegion = Bool.false := by decide)
      (hretShape : fd.retTy.staticShapeOk = Bool.true := by decide) :
      FinalSym fd absIds A_ext Ω₀ Ω' (fd.finalSymState v_out A_sig)
  | mkNested {pipeIds : List AbsId}
      {A_ext_pipe : RegionVar → List AbsProj}
      {v_out : Val}
      {A_out_ret_main : RegionVar → List Val × List AbsProj}
      {A_out_ret_pipe : RegionVar → List AbsProj}
      {links : RegionVar → List InternalLink}
      {A_sig : List RegionAbs} {staticId : AbsId}
      (hnested : fd.nestedInnerRegions ≠ [])
      (hself : hasSelfNestedMut fd.params fd.retTy = Bool.false := by decide)
      (hlenPipe : pipeIds.length = fd.nestedInnerRegions.length)
      (hnodupAll : (absIds ++ pipeIds).Nodup)
      (hpipe₀ : ∀ p ∈ pipeIds.zip fd.nestedInnerRegions,
        ∃ A ∈ Ω₀.abs, A.absId = p.1 ∧ A.regions = [p.2] ∧
          A.projs.filter AbsProj.isPendingProjLoans = A_ext_pipe p.2)
      (hret₀ : ProjOutputNested Ω₀ fd.retTy v_out A_out_ret_main A_out_ret_pipe)
      (hret' : ProjOutputNested Ω' fd.retTy v_out A_out_ret_main A_out_ret_pipe)
      (hlinksValid : ∀ ρ ∈ fd.nestedInnerRegions, ∀ l ∈ links ρ, (l.dataTy ρ).isSome = Bool.true)
      (hlinkTys : ∀ ρ ∈ fd.nestedInnerRegions,
        (links ρ).filterMap (InternalLink.dataTy ρ) = fd.remSlotTysFor ρ)
      (houter_links : ∀ ρ, ρ ∉ fd.nestedInnerRegions → links ρ = [])
      (hlinksOrder : ∀ ρ ∈ fd.nestedInnerRegions, InternalLink.mutBeforeSymProj (links ρ) = Bool.true := by decide)
      (hA_sig : A_sig = buildNestedAbsList fd.regions fd.nestedInnerRegions absIds pipeIds
        fd.outerRegionsOfInner
        (fun ρ => (links ρ).flatMap InternalLink.pipeVals)
        (fun ρ => A_out_ret_pipe ρ ++ A_ext_pipe ρ ++ (links ρ).flatMap (InternalLink.pipeProjs ρ))
        (fun ρ => (A_out_ret_main ρ).1 ++ (A_ext ρ).1 ++ (links ρ).flatMap InternalLink.mainVals)
        (fun ρ => (A_out_ret_main ρ).2 ++ (A_ext ρ).2 ++ (links ρ).flatMap (InternalLink.mainProjs ρ))
        (fun _ => []) (fun _ _ => []) (fd.hasNonStaticMutSignature || !fd.isPureShrCallee) ++
        mkStaticOutAbs staticId (A_out_ret_main staticRegion).1)
      (hstaticDisj : staticId ∉ absIds ++ pipeIds := by decide)
      (hnoStaticReg : fd.regions.contains staticRegion = Bool.false := by decide)
      (hretShape : fd.retTy.staticShapeOk = Bool.true := by decide) :
      FinalSym fd absIds A_ext Ω₀ Ω' (fd.finalSymState v_out A_sig)

/-- Panic-edge `Final` judgment for Stage 1a/1b function borrow-checking:
    preserves `fd`'s region topology while binding `fd.retVar` to `.bot fd.retTy`,
    omitting `ProjOutput*` and `'static` output abstractions, and typing `links`
    against `fd.remSlotTysPanicFor`. -/
inductive FinalSymPanic (fd : FunDecl) (absIds : List AbsId)
    (A_ext : RegionVar → List Val × List AbsProj) (Ω₀ _Ω' : State) : State → Prop where
  | mk {A_sig : List RegionAbs}
      (hA_sig : A_sig = (absIds.zip fd.regions).map (fun (id, ρ) =>
        { absId := id
          regions := [ρ]
          vals := (A_ext ρ).1
          projs := (A_ext ρ).2
          noPureShr := !fd.isPureShrCallee }))
      (hnested : fd.nestedInnerRegions = [] := by decide)
      (houtlives : fd.outlives = [] := by decide)
      (hnoStaticReg : fd.regions.contains staticRegion = Bool.false := by decide)
      (hretShape : fd.retTy.staticShapeOk = Bool.true := by decide) :
      FinalSymPanic fd absIds A_ext Ω₀ _Ω' (fd.finalSymState (.bot fd.retTy) A_sig)
  | mkNested {pipeIds : List AbsId}
      {A_ext_pipe : RegionVar → List AbsProj}
      {links : RegionVar → List InternalLink}
      {A_sig : List RegionAbs}
      (hnested : fd.nestedInnerRegions ≠ [])
      (hself : hasSelfNestedMut fd.params fd.retTy = Bool.false := by decide)
      (hlenPipe : pipeIds.length = fd.nestedInnerRegions.length)
      (hnodupAll : (absIds ++ pipeIds).Nodup)
      (hpipe₀ : ∀ p ∈ pipeIds.zip fd.nestedInnerRegions,
        ∃ A ∈ Ω₀.abs, A.absId = p.1 ∧ A.regions = [p.2] ∧
          A.projs.filter AbsProj.isPendingProjLoans = A_ext_pipe p.2)
      (hlinksValid : ∀ ρ ∈ fd.nestedInnerRegions, ∀ l ∈ links ρ, (l.dataTy ρ).isSome = Bool.true)
      (hlinkTys : ∀ ρ ∈ fd.nestedInnerRegions,
        (links ρ).filterMap (InternalLink.dataTy ρ) = fd.remSlotTysPanicFor ρ)
      (houter_links : ∀ ρ, ρ ∉ fd.nestedInnerRegions → links ρ = [])
      (hlinksOrder : ∀ ρ ∈ fd.nestedInnerRegions, InternalLink.mutBeforeSymProj (links ρ) = Bool.true := by decide)
      (hA_sig : A_sig = buildNestedAbsList fd.regions fd.nestedInnerRegions absIds pipeIds
        fd.outerRegionsOfInner
        (fun ρ => (links ρ).flatMap InternalLink.pipeVals)
        (fun ρ => A_ext_pipe ρ ++ (links ρ).flatMap (InternalLink.pipeProjs ρ))
        (fun ρ => (A_ext ρ).1 ++ (links ρ).flatMap InternalLink.mainVals)
        (fun ρ => (A_ext ρ).2 ++ (links ρ).flatMap (InternalLink.mainProjs ρ))
        (fun _ => []) (fun _ _ => []) (fd.hasNonStaticMutSignature || !fd.isPureShrCallee))
      (hnoStaticReg : fd.regions.contains staticRegion = Bool.false := by decide)
      (hretShape : fd.retTy.staticShapeOk = Bool.true := by decide) :
      FinalSymPanic fd absIds A_ext Ω₀ _Ω' (fd.finalSymState (.bot fd.retTy) A_sig)

/-- Stage 2b General DAG `Final` judgment (`buildDagAbsList`), kept separate from `FinalSym`. -/
inductive FinalSymDag (fd : FunDecl) (absIds : List AbsId)
    (A_ext : RegionVar → List Val × List AbsProj) (Ω₀ Ω' : State) : State → Prop where
  | mk {pipeIds : List AbsId}
      {A_ext_pipe : RegionVar → List AbsProj}
      {v_out : Val}
      {A_out_ret_main : RegionVar → List Val × List AbsProj}
      {A_out_ret_pipe : RegionVar → List AbsProj}
      {pipeLinks : RegionVar → List InternalLink}
      {outlLinks : RegionVar × RegionVar → List InternalLink}
      {A_sig : List RegionAbs} {staticId : AbsId}
      (hdag : ¬ (fd.nestedInnerRegionsDag = [] ∧ fd.outlives = []))
      (hself : hasSelfNestedMut fd.params fd.retTy = Bool.false := by decide)
      (hlenPipe : pipeIds.length = fd.nestedInnerRegionsDag.length)
      (hnodupAll : (absIds ++ pipeIds).Nodup)
      (hpipe₀ : ∀ p ∈ pipeIds.zip fd.nestedInnerRegionsDag,
        ∃ A ∈ Ω₀.abs, A.absId = p.1 ∧ A.regions = [p.2] ∧
          A.projs.filter AbsProj.isPendingProjLoans = A_ext_pipe p.2)
      (hret₀ : ProjOutputDag Ω₀ fd.retTy v_out A_out_ret_main A_out_ret_pipe)
      (hret' : ProjOutputDag Ω' fd.retTy v_out A_out_ret_main A_out_ret_pipe)
      (hlinksValid : ∀ ρ ∈ fd.nestedInnerRegionsDag, ∀ l ∈ pipeLinks ρ,
        fd.hasNonStaticMutSignature = Bool.true ∨ (l.dataTy ρ).isSome = Bool.true)
      (hlinkTys : ∀ ρ ∈ fd.nestedInnerRegionsDag,
        (pipeLinks ρ).filterMap (InternalLink.dataTy ρ) = fd.remSlotTysFor ρ)
      (houter_links : ∀ ρ, ρ ∉ fd.nestedInnerRegionsDag → pipeLinks ρ = [])
      (hlinksOrder : ∀ ρ ∈ fd.nestedInnerRegionsDag, InternalLink.mutBeforeSymProjDag (pipeLinks ρ) = Bool.true := by decide)
      (houtlLinksValid : ∀ r_long ∈ fd.regions,
        ∀ r_short ∈ outlivesChildrenFor fd.regions fd.nestedInnerRegionsDag fd.outerRegionsOfInnerDag fd.outlives r_long,
          ∀ l ∈ outlLinks (r_short, r_long), (l.dataTy r_short).isSome = Bool.true)
      (houtlLinkTys : ∀ r_long ∈ fd.regions,
        ∀ r_short ∈ outlivesChildrenFor fd.regions fd.nestedInnerRegionsDag fd.outerRegionsOfInnerDag fd.outlives r_long,
          (outlLinks (r_short, r_long)).filterMap (InternalLink.dataTy r_short) =
            fd.remEdgeSlotTysFor r_short r_long)
      (houtlLinksOther : ∀ r_short r_long,
        ¬ (r_long ∈ fd.regions ∧
          r_short ∈ outlivesChildrenFor fd.regions fd.nestedInnerRegionsDag fd.outerRegionsOfInnerDag fd.outlives r_long) →
        outlLinks (r_short, r_long) = [])
      (houtlLinksOrder : ∀ r_long ∈ fd.regions,
        ∀ r_short ∈ outlivesChildrenFor fd.regions fd.nestedInnerRegionsDag fd.outerRegionsOfInnerDag fd.outlives r_long,
          InternalLink.mutBeforeSymProjDag (outlLinks (r_short, r_long)) = Bool.true := by decide)
      (houtlOutLinksOrder : ∀ r_short ∈ fd.regions,
        let outlChildren := outlivesChildrenFor fd.regions fd.nestedInnerRegionsDag
          fd.outerRegionsOfInnerDag fd.outlives
        InternalLink.mutBeforeSymProjDag
          ((fd.regions.filter (fun rl => (outlChildren rl).contains r_short)).flatMap
            (fun rl => outlLinks (r_short, rl))) = Bool.true := by decide)
      (houtlInLinksOrder : ∀ r_long ∈ fd.regions,
        let outlChildren := outlivesChildrenFor fd.regions fd.nestedInnerRegionsDag
          fd.outerRegionsOfInnerDag fd.outlives
        InternalLink.mutBeforeSymProjDag
          ((outlChildren r_long).flatMap (fun rs => outlLinks (rs, r_long))) = Bool.true := by decide)
      (hnoMutRemEmpty : fd.hasNonStaticMutSignature = Bool.false →
        fd.remSlotTys = [] ∧ fd.remEdgeSlotTys = [] := by decide)
      (hA_sig : A_sig =
        let outlChildren := outlivesChildrenFor fd.regions fd.nestedInnerRegionsDag
          fd.outerRegionsOfInnerDag fd.outlives
        buildDagAbsList fd.regions fd.nestedInnerRegionsDag absIds pipeIds
          fd.outerRegionsOfInnerDag fd.outlives
          (fun ρ => (pipeLinks ρ).flatMap InternalLink.pipeVals)
          (fun ρ => A_out_ret_pipe ρ ++ A_ext_pipe ρ ++ (pipeLinks ρ).flatMap (InternalLink.pipeProjs ρ))
          (fun ρ => (A_out_ret_main ρ).1 ++ (A_ext ρ).1 ++
            (pipeLinks ρ).flatMap InternalLink.mainVals ++
            (outlChildren ρ).flatMap (fun rs => (outlLinks (rs, ρ)).flatMap InternalLink.mainVals) ++
            (fd.regions.filter (fun rl => (outlChildren rl).contains ρ)).flatMap
              (fun rl => (outlLinks (ρ, rl)).flatMap InternalLink.pipeVals))
          (fun ρ => (A_out_ret_main ρ).2 ++ (A_ext ρ).2 ++
            (pipeLinks ρ).flatMap (InternalLink.mainProjs ρ) ++
            (outlChildren ρ).flatMap (fun rs => (outlLinks (rs, ρ)).flatMap (InternalLink.mainProjs rs)) ++
            (fd.regions.filter (fun rl => (outlChildren rl).contains ρ)).flatMap
              (fun rl => (outlLinks (ρ, rl)).flatMap (InternalLink.pipeProjs ρ)))
          (fun _ => []) (fun _ _ => []) (fun _ _ => []) (fd.hasNonStaticMutSignature || !fd.isPureShrCallee) ++
        mkStaticOutAbs staticId (A_out_ret_main staticRegion).1)
      (hstaticDisj : staticId ∉ absIds ++ pipeIds := by decide)
      (hnoStaticReg : fd.regions.contains staticRegion = Bool.false := by decide)
      (hretShape : fd.retTy.staticShapeOk = Bool.true := by decide) :
      FinalSymDag fd absIds A_ext Ω₀ Ω' (fd.finalSymState v_out A_sig)

/-- Stage 2b General DAG panic-edge `Final` judgment (`buildDagAbsList`):
    preserves `fd`'s exact DAG topology (`fd.nestedInnerRegionsDag`, `fd.outerRegionsOfInnerDag`,
    `fd.outlives`) while binding `fd.retVar` to `.bot fd.retTy`, omitting `ProjOutputDag` and
    `'static` output abstractions, and typing `pipeLinks` / `outlLinks` against
    `fd.remSlotTysPanicFor` / `fd.remEdgeSlotTysPanicFor`. -/
inductive FinalSymDagPanic (fd : FunDecl) (absIds : List AbsId)
    (A_ext : RegionVar → List Val × List AbsProj) (Ω₀ _Ω' : State) : State → Prop where
  | mk {pipeIds : List AbsId}
      {A_ext_pipe : RegionVar → List AbsProj}
      {pipeLinks : RegionVar → List InternalLink}
      {outlLinks : RegionVar × RegionVar → List InternalLink}
      {A_sig : List RegionAbs}
      (hdag : ¬ (fd.nestedInnerRegionsDag = [] ∧ fd.outlives = []))
      (hself : hasSelfNestedMut fd.params fd.retTy = Bool.false := by decide)
      (hlenPipe : pipeIds.length = fd.nestedInnerRegionsDag.length)
      (hnodupAll : (absIds ++ pipeIds).Nodup)
      (hpipe₀ : ∀ p ∈ pipeIds.zip fd.nestedInnerRegionsDag,
        ∃ A ∈ Ω₀.abs, A.absId = p.1 ∧ A.regions = [p.2] ∧
          A.projs.filter AbsProj.isPendingProjLoans = A_ext_pipe p.2)
      (hlinksValid : ∀ ρ ∈ fd.nestedInnerRegionsDag, ∀ l ∈ pipeLinks ρ,
        fd.hasNonStaticMutSignature = Bool.true ∨ (l.dataTy ρ).isSome = Bool.true)
      (hlinkTys : ∀ ρ ∈ fd.nestedInnerRegionsDag,
        (pipeLinks ρ).filterMap (InternalLink.dataTy ρ) = fd.remSlotTysPanicFor ρ)
      (houter_links : ∀ ρ, ρ ∉ fd.nestedInnerRegionsDag → pipeLinks ρ = [])
      (hlinksOrder : ∀ ρ ∈ fd.nestedInnerRegionsDag, InternalLink.mutBeforeSymProjDag (pipeLinks ρ) = Bool.true := by decide)
      (houtlLinksValid : ∀ r_long ∈ fd.regions,
        ∀ r_short ∈ outlivesChildrenFor fd.regions fd.nestedInnerRegionsDag fd.outerRegionsOfInnerDag fd.outlives r_long,
          ∀ l ∈ outlLinks (r_short, r_long), (l.dataTy r_short).isSome = Bool.true)
      (houtlLinkTys : ∀ r_long ∈ fd.regions,
        ∀ r_short ∈ outlivesChildrenFor fd.regions fd.nestedInnerRegionsDag fd.outerRegionsOfInnerDag fd.outlives r_long,
          (outlLinks (r_short, r_long)).filterMap (InternalLink.dataTy r_short) =
            fd.remEdgeSlotTysPanicFor r_short r_long)
      (houtlLinksOther : ∀ r_short r_long,
        ¬ (r_long ∈ fd.regions ∧
          r_short ∈ outlivesChildrenFor fd.regions fd.nestedInnerRegionsDag fd.outerRegionsOfInnerDag fd.outlives r_long) →
        outlLinks (r_short, r_long) = [])
      (houtlLinksOrder : ∀ r_long ∈ fd.regions,
        ∀ r_short ∈ outlivesChildrenFor fd.regions fd.nestedInnerRegionsDag fd.outerRegionsOfInnerDag fd.outlives r_long,
          InternalLink.mutBeforeSymProjDag (outlLinks (r_short, r_long)) = Bool.true := by decide)
      (houtlOutLinksOrder : ∀ r_short ∈ fd.regions,
        let outlChildren := outlivesChildrenFor fd.regions fd.nestedInnerRegionsDag
          fd.outerRegionsOfInnerDag fd.outlives
        InternalLink.mutBeforeSymProjDag
          ((fd.regions.filter (fun rl => (outlChildren rl).contains r_short)).flatMap
            (fun rl => outlLinks (r_short, rl))) = Bool.true := by decide)
      (houtlInLinksOrder : ∀ r_long ∈ fd.regions,
        let outlChildren := outlivesChildrenFor fd.regions fd.nestedInnerRegionsDag
          fd.outerRegionsOfInnerDag fd.outlives
        InternalLink.mutBeforeSymProjDag
          ((outlChildren r_long).flatMap (fun rs => outlLinks (rs, r_long))) = Bool.true := by decide)
      (hnoMutRemEmpty : fd.hasNonStaticMutSignature = Bool.false →
        (∀ ρ ∈ fd.nestedInnerRegionsDag, fd.remSlotTysPanicFor ρ = []) ∧
        (∀ r_long ∈ fd.regions,
          ∀ r_short ∈ outlivesChildrenFor fd.regions fd.nestedInnerRegionsDag
            fd.outerRegionsOfInnerDag fd.outlives r_long,
            fd.remEdgeSlotTysPanicFor r_short r_long = []) := by decide)
      (hA_sig : A_sig =
        let outlChildren := outlivesChildrenFor fd.regions fd.nestedInnerRegionsDag
          fd.outerRegionsOfInnerDag fd.outlives
        buildDagAbsList fd.regions fd.nestedInnerRegionsDag absIds pipeIds
          fd.outerRegionsOfInnerDag fd.outlives
          (fun ρ => (pipeLinks ρ).flatMap InternalLink.pipeVals)
          (fun ρ => A_ext_pipe ρ ++ (pipeLinks ρ).flatMap (InternalLink.pipeProjs ρ))
          (fun ρ => (A_ext ρ).1 ++
            (pipeLinks ρ).flatMap InternalLink.mainVals ++
            (outlChildren ρ).flatMap (fun rs => (outlLinks (rs, ρ)).flatMap InternalLink.mainVals) ++
            (fd.regions.filter (fun rl => (outlChildren rl).contains ρ)).flatMap
              (fun rl => (outlLinks (ρ, rl)).flatMap InternalLink.pipeVals))
          (fun ρ => (A_ext ρ).2 ++
            (pipeLinks ρ).flatMap (InternalLink.mainProjs ρ) ++
            (outlChildren ρ).flatMap (fun rs => (outlLinks (rs, ρ)).flatMap (InternalLink.mainProjs rs)) ++
            (fd.regions.filter (fun rl => (outlChildren rl).contains ρ)).flatMap
              (fun rl => (outlLinks (ρ, rl)).flatMap (InternalLink.pipeProjs ρ)))
          (fun _ => []) (fun _ _ => []) (fun _ _ => []) (fd.hasNonStaticMutSignature || !fd.isPureShrCallee))
      (hnoStaticReg : fd.regions.contains staticRegion = Bool.false := by decide)
      (hretShape : fd.retTy.staticShapeOk = Bool.true := by decide) :
      FinalSymDagPanic fd absIds A_ext Ω₀ _Ω' (fd.finalSymState (.bot fd.retTy) A_sig)

/-! ## Stage 1b Compatibility & Disjointness Lemmas -/

theorem ProjOutputList.length_eq {Ω : State} {τs : List Ty} {vs : List Val}
    {A : RegionVar → List Val × List AbsProj}
    (h : ProjOutputList Ω τs vs A) : vs.length = τs.length := by
  induction h with
  | nil => rfl
  | cons _ _ _ ih => simp [ih]

theorem ProjOutputNestedList.length_eq {Ω : State} {τs : List Ty} {vs : List Val}
    {A : RegionVar → List Val × List AbsProj} {P : RegionVar → List AbsProj}
    (h : ProjOutputNestedList Ω τs vs A P) : vs.length = τs.length := by
  induction h with
  | nil => rfl
  | cons _ _ _ ih => simp [ih]

theorem ProjOutputDagList.length_eq {Ω : State} {τs : List Ty} {vs : List Val}
    {A : RegionVar → List Val × List AbsProj} {P : RegionVar → List AbsProj}
    (h : ProjOutputDagList Ω τs vs A P) : vs.length = τs.length := by
  induction h with
  | nil => rfl
  | cons _ _ _ ih => simp [ih]

theorem ProjOutputNested.containsLoan_abs_of_val {Ω : State} {τ : Ty} {v_out : Val}
    {A_main : RegionVar → List Val × List AbsProj} {A_pipe : RegionVar → List AbsProj}
    (hproj : ProjOutputNested Ω τ v_out A_main A_pipe) (ℓ : Loan)
    (hval : v_out.containsLoan ℓ = Bool.true) :
    AbsMap.containsLoan A_main ℓ ∨ PipeProjMap.containsLoan A_pipe ℓ := by
  induction hproj with
  | base h =>
    exact Or.inl (ProjOutput.containsLoan_abs_of_val h ℓ hval)
  | pair _ _ _ ih₀ ih₁ =>
    simp only [Val.containsLoan, Bool.or_eq_true] at hval
    rcases hval with h₀ | h₁
    · rcases ih₀ h₀ with ⟨ρ, ⟨w, hw, hc⟩ | ⟨p, hp, hc⟩⟩ | ⟨ρ, p, hp, hc⟩
      · exact Or.inl ⟨ρ, Or.inl ⟨w, List.mem_append_left _ hw, hc⟩⟩
      · exact Or.inl ⟨ρ, Or.inr ⟨p, List.mem_append_left _ hp, hc⟩⟩
      · exact Or.inr ⟨ρ, p, List.mem_append_left _ hp, hc⟩
    · rcases ih₁ h₁ with ⟨ρ, ⟨w, hw, hc⟩ | ⟨p, hp, hc⟩⟩ | ⟨ρ, p, hp, hc⟩
      · exact Or.inl ⟨ρ, Or.inl ⟨w, List.mem_append_right _ hw, hc⟩⟩
      · exact Or.inl ⟨ρ, Or.inr ⟨p, List.mem_append_right _ hp, hc⟩⟩
      · exact Or.inr ⟨ρ, p, List.mem_append_right _ hp, hc⟩
  | @refMutNested ρ' τ_in ℓ₀ σ _ _ _ _ _ _ =>
    refine Or.inl ⟨ρ', Or.inl ⟨.loanMut ℓ₀ τ_in, by simp, ?_⟩⟩
    simpa [Val.containsLoan] using hval

theorem ProjOutputNested.freshLoan_of_containsLoan_abs {Ω : State} {τ : Ty} {v_out : Val}
    {A_main : RegionVar → List Val × List AbsProj} {A_pipe : RegionVar → List AbsProj}
    (hproj : ProjOutputNested Ω τ v_out A_main A_pipe) (ℓ : Loan)
    (habs : AbsMap.containsLoan A_main ℓ ∨ PipeProjMap.containsLoan A_pipe ℓ) :
    Ω.FreshLoan ℓ := by
  induction hproj with
  | base h =>
    rcases habs with ha | ⟨_, _, hp, _⟩
    · exact ProjOutput.freshLoan_of_containsLoan_abs h ℓ ha
    · simp at hp
  | pair _ _ _ ih₀ ih₁ =>
    rcases habs with ⟨ρ, ⟨w, hw, hc⟩ | ⟨p, hp, hc⟩⟩ | ⟨ρ, p, hp, hc⟩
    · rcases List.mem_append.mp hw with hw₀ | hw₁
      · exact ih₀ (Or.inl ⟨ρ, Or.inl ⟨w, hw₀, hc⟩⟩)
      · exact ih₁ (Or.inl ⟨ρ, Or.inl ⟨w, hw₁, hc⟩⟩)
    · rcases List.mem_append.mp hp with hp₀ | hp₁
      · exact ih₀ (Or.inl ⟨ρ, Or.inr ⟨p, hp₀, hc⟩⟩)
      · exact ih₁ (Or.inl ⟨ρ, Or.inr ⟨p, hp₁, hc⟩⟩)
    · rcases List.mem_append.mp hp with hp₀ | hp₁
      · exact ih₀ (Or.inr ⟨ρ, p, hp₀, hc⟩)
      · exact ih₁ (Or.inr ⟨ρ, p, hp₁, hc⟩)
  | @refMutNested ρ' τ_in ℓ₀ σ _ _ _ hfreshLoan _ _ =>
    rcases habs with ⟨ρ, ⟨w, hw, hc⟩ | ⟨p, hp, hc⟩⟩ | ⟨ρ, p, hp, hc⟩
    · dsimp only at hw
      split at hw
      · simp only [List.mem_singleton] at hw; subst hw
        simp only [Val.containsLoan, beq_iff_eq] at hc; subst hc; exact hfreshLoan
      · simp at hw
    · dsimp only at hp
      split at hp
      · simp only [List.mem_singleton] at hp; subst hp; simp [AbsProj.containsLoan] at hc
      · simp at hp
    · dsimp only at hp
      split at hp
      · simp only [List.mem_singleton] at hp; subst hp
        simp only [AbsProj.containsLoan, beq_iff_eq] at hc; subst hc; exact hfreshLoan
      · simp at hp

theorem InitExternNested.pendingProjLoans_only {Ω : State} {τ : Ty}
    {A_main : RegionVar → List Val × List AbsProj} {A_pipe : RegionVar → List AbsProj}
    (h : InitExternNested Ω τ A_main A_pipe) (ρ : RegionVar) :
    ∀ p ∈ A_pipe ρ, p.isPendingProjLoans = Bool.true := by
  induction h with
  | base _ => simp
  | pair _ _ _ _ ih₀ ih₁ =>
    intro p hp
    rcases List.mem_append.mp hp with hp₀ | hp₁
    · exact ih₀ p hp₀
    · exact ih₁ p hp₁
  | refMutNested _ _ _ _ _ _ =>
    intro p hp
    dsimp only at hp
    split at hp
    · simp only [List.mem_singleton] at hp; subst hp; rfl
    · simp at hp

theorem InitExternNestedList.pendingProjLoans_only {Ω : State} {τs : List Ty}
    {A_main : RegionVar → List Val × List AbsProj} {A_pipe : RegionVar → List AbsProj}
    (h : InitExternNestedList Ω τs A_main A_pipe) (ρ : RegionVar) :
    ∀ p ∈ A_pipe ρ, p.isPendingProjLoans = Bool.true := by
  induction h with
  | nil => simp
  | cons hh _ _ _ ih =>
    intro p hp
    rcases List.mem_append.mp hp with hp₀ | hp₁
    · exact InitExternNested.pendingProjLoans_only hh ρ p hp₀
    · exact ih p hp₁

theorem ProjOutputNested.pendingProjBorrows_only {Ω : State} {τ : Ty} {v : Val}
    {A_main : RegionVar → List Val × List AbsProj} {A_pipe : RegionVar → List AbsProj}
    (h : ProjOutputNested Ω τ v A_main A_pipe) (ρ : RegionVar) :
    ∀ p ∈ A_pipe ρ, p.isPendingProjBorrows = Bool.true := by
  induction h with
  | base _ => simp
  | pair _ _ _ ih₀ ih₁ =>
    intro p hp
    rcases List.mem_append.mp hp with hp₀ | hp₁
    · exact ih₀ p hp₀
    · exact ih₁ p hp₁
  | refMutNested _ _ _ _ _ _ =>
    intro p hp
    dsimp only at hp
    split at hp
    · simp only [List.mem_singleton] at hp; subst hp; rfl
    · simp at hp

theorem ProjOutputNestedList.pendingProjBorrows_only {Ω : State} {τs : List Ty} {vs : List Val}
    {A_main : RegionVar → List Val × List AbsProj} {A_pipe : RegionVar → List AbsProj}
    (h : ProjOutputNestedList Ω τs vs A_main A_pipe) (ρ : RegionVar) :
    ∀ p ∈ A_pipe ρ, p.isPendingProjBorrows = Bool.true := by
  induction h with
  | nil => simp
  | cons hh _ _ ih =>
    intro p hp
    rcases List.mem_append.mp hp with hp₀ | hp₁
    · exact ProjOutputNested.pendingProjBorrows_only hh ρ p hp₀
    · exact ih p hp₁

theorem InitSym.absIds_length {fd : FunDecl} {absIds : List AbsId}
    {A_ext : RegionVar → List Val × List AbsProj} {paramVals : List Val} {Ω₀ : State}
    (h : InitSym fd absIds A_ext paramVals Ω₀) :
    absIds.length = fd.regions.length := by
  cases h with
  | mk hlenAbs _ _ _ _ _ _ _ _ _ _ _ => exact hlenAbs
  | mkNested _ _ hlenAbs _ _ _ _ _ _ _ _ _ _ _ => exact hlenAbs

theorem InitSym.absIds_nodup {fd : FunDecl} {absIds : List AbsId}
    {A_ext : RegionVar → List Val × List AbsProj} {paramVals : List Val} {Ω₀ : State}
    (h : InitSym fd absIds A_ext paramVals Ω₀) :
    absIds.Nodup := by
  cases h with
  | mk _ hnodup _ _ _ _ _ _ _ _ _ _ => exact hnodup
  | mkNested _ _ _ _ hnodupAll _ _ _ _ _ _ _ _ _ => exact (List.nodup_append.mp hnodupAll).1

theorem InitSym.params_length {fd : FunDecl} {absIds : List AbsId}
    {A_ext : RegionVar → List Val × List AbsProj} {paramVals : List Val} {Ω₀ : State}
    (h : InitSym fd absIds A_ext paramVals Ω₀) :
    paramVals.length = fd.params.length := by
  cases h with
  | mk _ _ _ hparams _ _ _ _ _ _ _ _ =>
    simpa [List.length_map] using ProjOutputList.length_eq hparams
  | mkNested _ _ _ _ _ _ hparams _ _ _ _ _ _ _ =>
    simpa [List.length_map] using ProjOutputNestedList.length_eq hparams

theorem InitSym.nodup_vars {fd : FunDecl} {absIds : List AbsId}
    {A_ext : RegionVar → List Val × List AbsProj} {paramVals : List Val} {Ω₀ : State}
    (h : InitSym fd absIds A_ext paramVals Ω₀) :
    (fd.retVar :: (fd.params.map Prod.fst ++ fd.locals.map Prod.fst)).Nodup := by
  cases h with
  | mk _ _ _ _ _ _ _ hnd _ _ _ _ => exact hnd
  | mkNested _ _ _ _ _ _ _ _ _ _ hnd _ _ _ => exact hnd

theorem InitSym.nodup_regions {fd : FunDecl} {absIds : List AbsId}
    {A_ext : RegionVar → List Val × List AbsProj} {paramVals : List Val} {Ω₀ : State}
    (h : InitSym fd absIds A_ext paramVals Ω₀) :
    fd.regions.Nodup := by
  cases h with
  | mk _ _ _ _ _ _ _ _ hnd _ _ _ => exact hnd
  | mkNested _ _ _ _ _ _ _ _ _ _ _ hnd _ _ => exact hnd

theorem InitSym.hasSelfNestedMut_false {fd : FunDecl} {absIds : List AbsId}
    {A_ext : RegionVar → List Val × List AbsProj} {paramVals : List Val} {Ω₀ : State}
    (h : InitSym fd absIds A_ext paramVals Ω₀) :
    hasSelfNestedMut fd.params fd.retTy = Bool.false := by
  cases h with
  | mk _ _ _ _ _ _ _ _ _ _ hs _ => exact hs
  | mkNested _ hs _ _ _ _ _ _ _ _ _ _ _ _ => exact hs

theorem InstSig.hasSelfNestedMut_false {Ω : State} {regions : List RegionVar}
    {paramTys : List Ty} {argVals : List Val} {retTy : Ty}
    {As : List RegionAbs} {v_out : Val}
    (h : InstSig Ω regions paramTys argVals retTy As v_out) :
    hasSelfNestedMutTys paramTys retTy = Bool.false := by
  cases h with
  | mk _ _ _ _ _ _ _ _ _ _ _ hs _ => exact hs
  | mkNested _ hs _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => exact hs

theorem InitSymDag.absIds_length {fd : FunDecl} {absIds : List AbsId}
    {A_ext : RegionVar → List Val × List AbsProj} {paramVals : List Val} {Ω₀ : State}
    (h : InitSymDag fd absIds A_ext paramVals Ω₀) :
    absIds.length = fd.regions.length := by
  cases h with | mk _ _ hlenAbs _ _ _ _ _ _ _ _ _ _ => exact hlenAbs

theorem InitSymDag.absIds_nodup {fd : FunDecl} {absIds : List AbsId}
    {A_ext : RegionVar → List Val × List AbsProj} {paramVals : List Val} {Ω₀ : State}
    (h : InitSymDag fd absIds A_ext paramVals Ω₀) :
    absIds.Nodup := by
  cases h with | mk _ _ _ _ hnodupAll _ _ _ _ _ _ _ _ => exact (List.nodup_append.mp hnodupAll).1

theorem InitSymDag.params_length {fd : FunDecl} {absIds : List AbsId}
    {A_ext : RegionVar → List Val × List AbsProj} {paramVals : List Val} {Ω₀ : State}
    (h : InitSymDag fd absIds A_ext paramVals Ω₀) :
    paramVals.length = fd.params.length := by
  cases h with
  | mk _ _ _ _ _ _ hparams _ _ _ _ _ _ =>
    simpa [List.length_map] using ProjOutputDagList.length_eq hparams

theorem InitSymDag.nodup_vars {fd : FunDecl} {absIds : List AbsId}
    {A_ext : RegionVar → List Val × List AbsProj} {paramVals : List Val} {Ω₀ : State}
    (h : InitSymDag fd absIds A_ext paramVals Ω₀) :
    (fd.retVar :: (fd.params.map Prod.fst ++ fd.locals.map Prod.fst)).Nodup := by
  cases h with | mk _ _ _ _ _ _ _ _ _ _ hnd _ _ => exact hnd

theorem InitSymDag.nodup_regions {fd : FunDecl} {absIds : List AbsId}
    {A_ext : RegionVar → List Val × List AbsProj} {paramVals : List Val} {Ω₀ : State}
    (h : InitSymDag fd absIds A_ext paramVals Ω₀) :
    fd.regions.Nodup := by
  cases h with | mk _ _ _ _ _ _ _ _ _ _ _ hnd _ => exact hnd

theorem InitSymDag.hasSelfNestedMut_false {fd : FunDecl} {absIds : List AbsId}
    {A_ext : RegionVar → List Val × List AbsProj} {paramVals : List Val} {Ω₀ : State}
    (h : InitSymDag fd absIds A_ext paramVals Ω₀) :
    hasSelfNestedMut fd.params fd.retTy = Bool.false := by
  cases h with | mk _ hs _ _ _ _ _ _ _ _ _ _ _ => exact hs

theorem InstSigDag.hasSelfNestedMut_false {Ω : State} {regions : List RegionVar}
    {paramTys : List Ty} {argVals : List Val} {retTy : Ty}
    {outlives : List (RegionVar × RegionVar)}
    {As : List RegionAbs} {v_out : Val}
    (h : InstSigDag Ω regions paramTys argVals retTy outlives As v_out) :
    hasSelfNestedMutTys paramTys retTy = Bool.false := by
  cases h with | mk => assumption

theorem InstSigPanic.hasSelfNestedMut_false {Ω : State} {regions : List RegionVar}
    {paramTys : List Ty} {argVals : List Val} {retTy : Ty}
    {As : List RegionAbs}
    (h : InstSigPanic Ω regions paramTys argVals retTy As) :
    hasSelfNestedMutTys paramTys retTy = Bool.false := by
  cases h <;> assumption

theorem InstSigDagPanic.hasSelfNestedMut_false {Ω : State} {regions : List RegionVar}
    {paramTys : List Ty} {argVals : List Val} {retTy : Ty}
    {outlives : List (RegionVar × RegionVar)}
    {As : List RegionAbs}
    (h : InstSigDagPanic Ω regions paramTys argVals retTy outlives As) :
    hasSelfNestedMutTys paramTys retTy = Bool.false := by
  cases h with | mk => assumption

end LeanDev.LLBCSharp
