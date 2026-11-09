/-
  HLLC-Instrumented Operational Semantics and Symbolic Evaluation for LLBC, LLBC+, and LLBC#
  with Bundled HLLC Environments (`EnvState`) and Continuation Transformers:
  - Bundled Operand & Rvalue Evaluation (`CopyValEnv`, `EvalOpEnv`, `EvalRvalEnv`, `EvalArgsEnv`)
  - State Reorganization (`ReleaseAbsValsHLLC`, `ReorgHLLCM`, `ReorgHLLC`, `ReorgEnv`, `ReorgStarEnv`)
  - Fuel-Indexed Big-Step Operational Semantics (`StepEvalStmtEnv`, `DivergesEnv`)
  - Multi-Path Symbolic Evaluation (`SymEvalStmtHLLC`)
  - Function Borrow Checking (`BorrowChecksHLLC`)
-/
import LeanDev.LLBCSharp.Basic.SemanticsBase
import LeanDev.LLBCSharp.Basic.Refinement
namespace LeanDev.LLBCSharp

/-! ## Bundled `EnvState` Copy, Operand, and Rvalue Evaluation Rules -/

/-- Mode-indexed copy judgment on `EnvState` (`S ⊢_m copy v = (v', ρ')`),
explicitly binding any fresh symbolic identifiers introduced in `v'`. -/
inductive CopyValEnv (m : SymMode) : EnvState → Val → Val → HLLCEnv → Prop where
  | scalar (S : EnvState) (l : Lit) :
      CopyValEnv m S (.lit l) (.lit l) S.ρ
  | sharedBorrow (S : EnvState) (ℓ : Loan) (τ : Ty) :
      CopyValEnv m S (.borrowShr ℓ τ) (.borrowShr ℓ τ) S.ρ
  | sharedLoan {S : EnvState} {ℓ : Loan} {v v' : Val} {ρ' : HLLCEnv}
      (hcopy : CopyValEnv m S v v' ρ') :
      CopyValEnv m S (.loanShr ℓ v) v' ρ'
  | sumLeft {S : EnvState} {v v' : Val} {τ₁ : Ty} {ρ' : HLLCEnv}
      (hcopy : CopyValEnv m S v v' ρ') :
      CopyValEnv m S (.left v τ₁) (.left v' τ₁) ρ'
  | sumRight {S : EnvState} {v v' : Val} {τ₀ : Ty} {ρ' : HLLCEnv}
      (hcopy : CopyValEnv m S v v' ρ') :
      CopyValEnv m S (.right v τ₀) (.right v' τ₀) ρ'
  | pair {S : EnvState} {v₀ v'₀ v₁ v'₁ : Val} {ρ₁ ρ₂ : HLLCEnv}
      (hcopy₀ : CopyValEnv m S v₀ v'₀ ρ₁)
      (hcopy₁ : CopyValEnv m (S.stepTo S.Ω ρ₁) v₁ v'₁ ρ₂)
      (hdisj : ∀ σ : SymId, v'₀.containsSym σ = Bool.true → v'₁.containsSym σ = Bool.false := by
        intro σ hv₀; simp [Val.containsSym] at hv₀) :
      CopyValEnv m S (.pair v₀ v₁) (.pair v'₀ v'₁) ρ₂
  | sym {S : EnvState} {σ σ' : SymId} {τ : Ty} {hv : HLLC.Val}
      (hm : m = .llbcPlus ∨ m = .llbcSharp)
      (hfresh : S.FreshSym σ')
      (hlook_ρ : S.ρ.lookup? (symVar σ) = some hv) :
      CopyValEnv m S (.sym σ τ) (.sym σ' τ) (S.ρ.set (symVar σ') hv)

theorem CopyValEnv.sizeof_eq {m : SymMode} {S : EnvState} {v v' : Val} {ρ' : HLLCEnv}
    (h : CopyValEnv m S v v' ρ') : v'.sizeof = v.sizeof := by
  induction h with
  | scalar _ _ | sharedBorrow _ _ _ | sym _ _ _ => rfl
  | sharedLoan _ ih => exact ih
  | sumLeft _ ih | sumRight _ ih => simp [Val.sizeof, ih]
  | pair _ _ _ ih₀ ih₁ => simp [Val.sizeof, ih₀, ih₁]

/-- Mode-indexed operand evaluation on `EnvState` (`S ⊢_m op ⇓ (v, S')`). -/
inductive EvalOpEnv (m : SymMode) : EnvState → Operand → Val → EnvState → Prop where
  | move {S : EnvState} {Ω' : State} {p : Place} {h : Hole} {v : Val}
      (hres : ResolvePlace S.Ω .mov p h)
      (hlook : S.lookup h = some v)
      (hvalid : v.canMove = Bool.true)
      (hupd : S.Ω.update h (.bot p.ty) = some Ω')
      (hsize : v.sizeof = p.ty.sizeof := by rfl) :
      EvalOpEnv m S (.move p) v (S.stepTo Ω' S.ρ)
  | copy {S : EnvState} {p : Place} {v v' : Val} {ρ' : HLLCEnv}
      (hread : ReadPlace S.Ω .imm p v)
      (hcopy : CopyValEnv m S v v' ρ') :
      EvalOpEnv m S (.copy p) v' (S.stepTo S.Ω ρ')
  | const {S : EnvState} (l : Lit) :
      EvalOpEnv m S (.lit l) (.lit l) S
  | sumLeft {S S' : EnvState} {op : Operand} {τ₁ : Ty} {v : Val}
      (heval : EvalOpEnv m S op v S') :
      EvalOpEnv m S (.left op τ₁) (.left v τ₁) S'
  | sumRight {S S' : EnvState} {op : Operand} {τ₀ : Ty} {v : Val}
      (heval : EvalOpEnv m S op v S') :
      EvalOpEnv m S (.right op τ₀) (.right v τ₀) S'
  | pair {S₀ S₁ S₂ : EnvState} {op₀ op₁ : Operand} {v₀ v₁ : Val}
      (heval₀ : EvalOpEnv m S₀ op₀ v₀ S₁)
      (heval₁ : EvalOpEnv m S₁ op₁ v₁ S₂)
      (hdisj : ∀ σ : SymId, v₀.containsSym σ = Bool.true →
        (∀ id w, S₁.Ω id = some w → w.containsSym σ = Bool.false) →
        v₁.containsSym σ = Bool.false := by
          intro σ hv₀ _; simp [Val.containsSym] at hv₀) :
      EvalOpEnv m S₀ (.pair op₀ op₁) (.pair v₀ v₁) S₂

/-- Helper for `E-SharedBorrow` and `E-ReservedBorrow` on `EnvState`. -/
def SharedLoanStepEnv (S : EnvState) (v : Val) (v' : Val) (ℓ : Loan) : Prop :=
  (∃ v'', v = .loanShr ℓ v'' ∧ v' = v) ∨
  ((∀ ℓ₀ v'', v ≠ .loanShr ℓ₀ v'') ∧ S.FreshLoan ℓ ∧ v' = .loanShr ℓ v)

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

/-- Mode-indexed assignable rvalue evaluation on `EnvState` (`S ⊢_m rv ⇓ (v, S')`). -/
inductive EvalRvalEnv (m : SymMode) : EnvState → Rval → Val → EnvState → Prop where
  | op {S S' : EnvState} {o : Operand} {v : Val}
      (heval : EvalOpEnv m S o v S') :
      EvalRvalEnv m S (.op o) v S'
  | mutBorrow {S : EnvState} {Ω' : State} {p : Place} {h : Hole} {v : Val} {ℓ : Loan} {τ : Ty}
      (hres : ResolvePlace S.Ω .mut p h)
      (hlook : S.lookup h = some v)
      (hvalid : v.canTakeMutBor = Bool.true)
      (hfresh : S.FreshLoan ℓ)
      (hupd : S.Ω.update h (.loanMut ℓ τ) = some Ω')
      (hsize : v.sizeof = τ.sizeof := by rfl)
      (hty : EqUpToRegions v.ty τ := by first | exact .refl _ | decide | assumption) :
      EvalRvalEnv m S (.mutBorrow p) (.borrowMut ℓ v) (S.stepTo Ω' S.ρ)
  | sharedBorrow {S : EnvState} {Ω' : State} {p : Place} {h : Hole} {v v' : Val} {ℓ : Loan}
      (hres : ResolvePlace S.Ω .imm p h)
      (hlook : S.lookup h = some v)
      (hvalid : v.canTakeImmBor = Bool.true)
      (hloan : SharedLoanStepEnv S v v' ℓ)
      (hupd : S.Ω.update h v' = some Ω')
      (huniq : h.UniqueAbsIn S.Ω := by first | trivial | decide) :
      EvalRvalEnv m S (.sharedBorrow p) (.borrowShr ℓ v.ty) (S.stepTo Ω' S.ρ)
  | reservedBorrow {S : EnvState} {Ω' : State} {p : Place} {h : Hole} {v v' : Val} {ℓ : Loan}
      (hres : ResolvePlace S.Ω .mut p h)
      (hlook : S.lookup h = some v)
      (hvalid : v.canTakeImmBor = Bool.true)
      (hloan : SharedLoanStepEnv S v v' ℓ)
      (hupd : S.Ω.update h v' = some Ω') :
      EvalRvalEnv m S (.reservedBorrow p) (.borrowRes ℓ v.ty) (S.stepTo Ω' S.ρ)
  | unOpNeg {S S' : EnvState} {o : Operand} {n : Int}
      (heval : EvalOpEnv m S o (.int n) S') :
      EvalRvalEnv m S (.unop .neg o) (.int (-n)) S'
  | unOpNot {S S' : EnvState} {o : Operand} {b : Bool}
      (heval : EvalOpEnv m S o (.lit (.bool b)) S') :
      EvalRvalEnv m S (.unop .not o) (.lit (.bool (!b))) S'
  | binOpAdd {S₀ S₁ S₂ : EnvState} {o₀ o₁ : Operand} {n₀ n₁ : Int}
      (heval₀ : EvalOpEnv m S₀ o₀ (.int n₀) S₁)
      (heval₁ : EvalOpEnv m S₁ o₁ (.int n₁) S₂) :
      EvalRvalEnv m S₀ (.binop .add o₀ o₁) (.int (n₀ + n₁)) S₂
  | binOpSub {S₀ S₁ S₂ : EnvState} {o₀ o₁ : Operand} {n₀ n₁ : Int}
      (heval₀ : EvalOpEnv m S₀ o₀ (.int n₀) S₁)
      (heval₁ : EvalOpEnv m S₁ o₁ (.int n₁) S₂) :
      EvalRvalEnv m S₀ (.binop .sub o₀ o₁) (.int (n₀ - n₁)) S₂
  | binOpMul {S₀ S₁ S₂ : EnvState} {o₀ o₁ : Operand} {n₀ n₁ : Int}
      (heval₀ : EvalOpEnv m S₀ o₀ (.int n₀) S₁)
      (heval₁ : EvalOpEnv m S₁ o₁ (.int n₁) S₂) :
      EvalRvalEnv m S₀ (.binop .mul o₀ o₁) (.int (n₀ * n₁)) S₂
  | binOpLe {S₀ S₁ S₂ : EnvState} {o₀ o₁ : Operand} {n₀ n₁ : Int}
      (heval₀ : EvalOpEnv m S₀ o₀ (.int n₀) S₁)
      (heval₁ : EvalOpEnv m S₁ o₁ (.int n₁) S₂) :
      EvalRvalEnv m S₀ (.binop .le o₀ o₁) (.lit (.bool (decide (n₀ ≤ n₁)))) S₂
  | binOpEq {S₀ S₁ S₂ : EnvState} {o₀ o₁ : Operand} {n₀ n₁ : Int}
      (heval₀ : EvalOpEnv m S₀ o₀ (.int n₀) S₁)
      (heval₁ : EvalOpEnv m S₁ o₁ (.int n₁) S₂) :
      EvalRvalEnv m S₀ (.binop .eq o₀ o₁) (.lit (.bool (decide (n₀ = n₁)))) S₂
  | unOpNegSym {S S' : EnvState} {o : Operand} {σ σ' : SymId}
      (hm : m = .llbcPlus ∨ m = .llbcSharp)
      (heval : EvalOpEnv m S o (.sym σ .int) S')
      (hfresh : S'.FreshSym σ') :
      EvalRvalEnv m S (.unop .neg o) (.sym σ' .int)
        (S'.stepTo S'.Ω (S'.ρ.set (symVar σ')
          (match S'.ρ.lookup? (symVar σ) with
           | some w => (HLLC.evalUnOp .neg w).getD (defaultHLLCVal .int)
           | none => defaultHLLCVal .int)))
  | unOpNotSym {S S' : EnvState} {o : Operand} {σ σ' : SymId}
      (hm : m = .llbcPlus ∨ m = .llbcSharp)
      (heval : EvalOpEnv m S o (.sym σ .bool) S')
      (hfresh : S'.FreshSym σ') :
      EvalRvalEnv m S (.unop .not o) (.sym σ' .bool)
        (S'.stepTo S'.Ω (S'.ρ.set (symVar σ')
          (match S'.ρ.lookup? (symVar σ) with
           | some w => (HLLC.evalUnOp .not w).getD (defaultHLLCVal .bool)
           | none => defaultHLLCVal .bool)))
  | binOpArithSym {S₀ S₁ S₂ : EnvState} {bop : BinOp} {o₀ o₁ : Operand} {v₀ v₁ : Val} {σ' : SymId}
      {hv₀? hv₁? : Option HLLC.Val}
      (hm : m = .llbcPlus ∨ m = .llbcSharp)
      (hbop : bop = .add ∨ bop = .sub ∨ bop = .mul)
      (heval₀ : EvalOpEnv m S₀ o₀ v₀ S₁) (heval₁ : EvalOpEnv m S₁ o₁ v₁ S₂)
      (hv₀ : v₀.isIntOrSymInt = Bool.true) (hv₁ : v₁.isIntOrSymInt = Bool.true)
      (hsym : v₀.isConcrete = Bool.false ∨ v₁.isConcrete = Bool.false)
      (hfresh : S₂.FreshSym σ')
      (hev₀ : EvalVal S₁.Ω S₁.ρ v₀ hv₀?) (hev₁ : EvalVal S₂.Ω S₂.ρ v₁ hv₁?) :
      EvalRvalEnv m S₀ (.binop bop o₀ o₁) (.sym σ' .int)
        (S₂.stepTo S₂.Ω (S₂.ρ.set (symVar σ')
          (match hv₀?, hv₁? with
           | some w₀, some w₁ => (HLLC.evalBinOp (translateBinOp bop) w₀ w₁).getD (defaultHLLCVal .int)
           | _, _ => defaultHLLCVal .int)))
  | binOpCmpSym {S₀ S₁ S₂ : EnvState} {bop : BinOp} {o₀ o₁ : Operand} {v₀ v₁ : Val} {σ' : SymId}
      {hv₀? hv₁? : Option HLLC.Val}
      (hm : m = .llbcPlus ∨ m = .llbcSharp)
      (hbop : bop = .le ∨ bop = .eq)
      (heval₀ : EvalOpEnv m S₀ o₀ v₀ S₁) (heval₁ : EvalOpEnv m S₁ o₁ v₁ S₂)
      (hv₀ : v₀.isIntOrSymInt = Bool.true) (hv₁ : v₁.isIntOrSymInt = Bool.true)
      (hsym : v₀.isConcrete = Bool.false ∨ v₁.isConcrete = Bool.false)
      (hfresh : S₂.FreshSym σ')
      (hev₀ : EvalVal S₁.Ω S₁.ρ v₀ hv₀?) (hev₁ : EvalVal S₂.Ω S₂.ρ v₁ hv₁?) :
      EvalRvalEnv m S₀ (.binop bop o₀ o₁) (.sym σ' .bool)
        (S₂.stepTo S₂.Ω (S₂.ρ.set (symVar σ')
          (match hv₀?, hv₁? with
           | some w₀, some w₁ => (HLLC.evalBinOp (translateBinOp bop) w₀ w₁).getD (defaultHLLCVal .bool)
           | _, _ => defaultHLLCVal .bool)))

/-- Helper for `Reorg-End-Abstraction` in HLLC / `EnvState`:
    releases all borrows in an ended region abstraction `A` into fresh anonymous variables
    (with fresh symbolic values inside mutable borrows) and drops plain values,
    recording the list `pairs` of `(u, σ, τ)` triples released for each `.borrowMut`
    and `shrPairs` of `(u, ℓ, τ)` triples released for each `.borrowShr`. -/
inductive ReleaseAbsValsHLLC :
    State → List Val → State → List (Unnamed × SymId × Ty) → List (Unnamed × Loan × Ty) → Prop where
  | nil (Ω : State) :
      ReleaseAbsValsHLLC Ω [] Ω [] []
  | plain {Ω Ω' : State} {v : Val} {vs : List Val}
      {pairs : List (Unnamed × SymId × Ty)} {shrPairs : List (Unnamed × Loan × Ty)}
      (hplain : v.hasNoLoansOrBorrows = Bool.true)
      (hrest : ReleaseAbsValsHLLC Ω vs Ω' pairs shrPairs) :
      ReleaseAbsValsHLLC Ω (v :: vs) Ω' pairs shrPairs
  | sharedBorrow {Ω Ω' : State} {ℓ : Loan} {τ : Ty} {vs : List Val} {u : Unnamed}
      {pairs : List (Unnamed × SymId × Ty)} {shrPairs : List (Unnamed × Loan × Ty)}
      (hfresh : Ω (.unnamed u) = none)
      (hrest : ReleaseAbsValsHLLC (Ω.set (.unnamed u) (.borrowShr ℓ τ)) vs Ω' pairs shrPairs) :
      ReleaseAbsValsHLLC Ω (.borrowShr ℓ τ :: vs) Ω' pairs ((u, ℓ, τ) :: shrPairs)
  | mutBorrow {Ω Ω' : State} {ℓ : Loan} {v' : Val} {vs : List Val} {u : Unnamed} {σ : SymId} {τ : Ty}
      {pairs : List (Unnamed × SymId × Ty)} {shrPairs : List (Unnamed × Loan × Ty)}
      (hfreshAnon : Ω (.unnamed u) = none)
      (hfreshSym : Ω.FreshSym σ)
      (hrest : ReleaseAbsValsHLLC (Ω.set (.unnamed u) (.borrowMut ℓ (.sym σ τ))) vs Ω' pairs shrPairs)
      (hsize : v'.sizeof = τ.sizeof := by rfl)
      (hty : v'.ty = τ := by first | rfl | assumption)
      (hv' : v'.isPlainOrIgnored = Bool.true := by rfl) :
      ReleaseAbsValsHLLC Ω (.borrowMut ℓ v' :: vs) Ω' ((u, σ, τ) :: pairs) shrPairs

/-- Branch selection for `match p { Left => s₀, Right => s₁ }`. -/
abbrev MatchBranchEnv := MatchBranch

/-- Argument list evaluation on bundled `EnvState`s. -/
inductive EvalArgsEnv (m : SymMode) : EnvState → List Operand → List Val → EnvState → Prop where
  | nil (S : EnvState) :
      EvalArgsEnv m S [] [] S
  | cons {S₀ S₁ S₂ : EnvState} {op : Operand} {ops : List Operand} {v : Val} {vs : List Val}
      (hhead : EvalOpEnv m S₀ op v S₁)
      (htail : EvalArgsEnv m S₁ ops vs S₂) :
      EvalArgsEnv m S₀ (op :: ops) (v :: vs) S₂

/-! ## HLLC Translation Helpers from LLBC Syntax to HLLC Expressions -/

/-- Translate a place `p` to an HLLC expression using disambiguated variable names
(`progVar`, `symVar`, `tmpVar`), erasing reference wrappers. -/
def translatePlace (Ω : State) : Place → HLLC.Expr
  | .var x _ => .var (progVar x)
  | .deref p => translatePlace Ω p
  | .proj p .fst => .fst (translatePlace Ω p)
  | .proj p .snd => .snd (translatePlace Ω p)
  | .proj p .left =>
    match readPlace? Ω .imm (.proj p .left) with
    | some v => match v.stripLoans with
                | .sym σ _ => .var (symVar σ)
                | _ => .matchSum (translatePlace Ω p) (tmpVar 0) (.var (tmpVar 0)) (tmpVar 0) .panic
    | none => .matchSum (translatePlace Ω p) (tmpVar 0) (.var (tmpVar 0)) (tmpVar 0) .panic
  | .proj p .right =>
    match readPlace? Ω .imm (.proj p .right) with
    | some v => match v.stripLoans with
                | .sym σ _ => .var (symVar σ)
                | _ => .matchSum (translatePlace Ω p) (tmpVar 0) .panic (tmpVar 0) (.var (tmpVar 0))
    | none => .matchSum (translatePlace Ω p) (tmpVar 0) .panic (tmpVar 0) (.var (tmpVar 0))

/-- Build the updated expression for the root variable of `p` when assigning `v` to `p`. -/
def translatePlaceUpdate (Ω : State) : Place → HLLC.Expr → HLLC.Expr
  | .var _ _, v => v
  | .deref p, v => translatePlaceUpdate Ω p v
  | .proj p .fst, v => translatePlaceUpdate Ω p (.pair v (.snd (translatePlace Ω p)))
  | .proj p .snd, v => translatePlaceUpdate Ω p (.pair (.fst (translatePlace Ω p)) v)
  | .proj p .left, v => translatePlaceUpdate Ω p (.inl v)
  | .proj p .right, v => translatePlaceUpdate Ω p (.inr v)

/-- Translate an operand `op` to an HLLC expression. -/
def translateOperand (Ω : State) : Operand → HLLC.Expr
  | .move p => translatePlace Ω p
  | .copy p => translatePlace Ω p
  | .lit (.bool b) => .bool b
  | .lit (.int n) => .int n
  | .lit .unit => .unit
  | .left op _ => .inl (translateOperand Ω op)
  | .right op _ => .inr (translateOperand Ω op)
  | .pair op₀ op₁ => .pair (translateOperand Ω op₀) (translateOperand Ω op₁)

/-- Translate an assignable rvalue `rv` to an HLLC expression. -/
def translateRval (Ω : State) : Rval → HLLC.Expr
  | .op op => translateOperand Ω op
  | .unop uop op => .unop (translateUnOp uop) (translateOperand Ω op)
  | .binop bop op₀ op₁ => .binop (translateBinOp bop) (translateOperand Ω op₀) (translateOperand Ω op₁)
  | .mutBorrow p => translatePlace Ω p
  | .sharedBorrow p => translatePlace Ω p
  | .reservedBorrow p => translatePlace Ω p
  | .rawPtr p => translatePlace Ω p

/-- Construct an HLLC function call expression, unpacking the direct return value into `dest`
    and any backward closures into `backVars` using `letTuple`. -/
def buildCallExpr (Ω : State) (dest : Var) (fnName : FunName) (args : List Operand)
    (backVars : List Var) (k : HLLC.Expr) : HLLC.Expr :=
  let callE := HLLC.Expr.call fnName (args.map (translateOperand Ω))
  letTuple (dest :: backVars) callE k 1

/-- Extract the canonical list of HLLC accumulator variables for a loop invariant state `Ω`:
    all non-`⊥` environment entries (`progVar x` / `anonVar u`), all symbolic variables (`symVar σ`),
    and all region abstraction backward closure variables (`backVar A.absId`). -/
def State.loopAccVars (Ω : State) : List Var :=
  (Iris.Std.FiniteMap.toList (M := StateF) Ω.env).filterMap
    (fun (id, v) => if v.isBot then none else some (identToHLLC id)) ++
  (Ω.allSyms.map symVar) ++
  (Ω.abs.map (fun A => backVar A.absId))

/-- Pack a list of accumulator variables `accVars` into a right-nested tuple expression. -/
def accTupleExpr (accVars : List Var) : HLLC.Expr :=
  mkTupleExpr (accVars.map HLLC.Expr.var)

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
    let x₀ := tmpVar (100 + 2 * depth)
    let x₁ := tmpVar (100 + 2 * depth + 1)
    .matchSum e_exit x₀ k x₁ (matchExit (.var x₁) ks (depth + 1))

/-- Temporary variable holding the exit sum scrutinee at depth `d` in `bindExitVars` / `matchExit`. -/
def exitScrutVar : Nat → Var
  | 0 => tmpVar 99
  | d + 1 => tmpVar (100 + 2 * d + 1)

/-- Wrap loop-exit continuations so each branch unpacks its exit accumulator variables
    from its exit payload. -/
def bindExitVars : List (List Var) → List HLLC.Expr → Nat → List HLLC.Expr
  | _, [], _ => []
  | exitVarsList, [k], d =>
    [letTuple (exitVarsList.headD []) (.var (exitScrutVar d)) k 1]
  | exitVarsList, k :: ks, d =>
    (letTuple (exitVarsList.headD []) (.var (tmpVar (100 + 2 * d))) k 1) ::
      bindExitVars (exitVarsList.tailD []) ks (d + 1)

/-- Construct the HLLC loop expression for accumulator variables `accVars`,
    exit accumulator variable lists `exitVarsList`,
    translated body `e_body`, and loop-exit continuations `K_exit`. -/
def buildLoopExpr (accVars : List Var) (exitVarsList : List (List Var))
    (e_body : HLLC.Expr) (K_exit : List HLLC.Expr) : HLLC.Expr :=
  .letIn (tmpVar 99)
    (.loop (accTupleExpr accVars) (tmpVar 0)
      (letTuple accVars (.var (tmpVar 0)) e_body 1))
    (matchExit (.var (tmpVar 99)) (bindExitVars exitVarsList K_exit 0) 0)

/-! ## Reorganization Continuation Transformers (`ReorgHLLCM`, `ReorgHLLC`) -/

/-- Continuation transformer for `Reorg.endMutBorrow`:
- If `h_loan` is in `Ω.env` (`h_loan.insideAbs = false`), unconditionally updates the root variable
  (`progVar x` or `anonVar u`) with the value read from `h_borrow`.
- If `h_loan` is inside region abstraction `A` (`h_loan = .abs absId _`), partially applies
  `backVar absId` at the active mutable-loan index `i` of `ℓ` in `A`. -/
def applyReorgEndMut (Ω : State) (h_loan h_borrow : Hole) (k : HLLC.Expr) : HLLC.Expr :=
  match holeToExprStateHLLC Ω h_borrow with
  | none => k
  | some e_v =>
    match h_loan.root with
    | .abs absId _ =>
      match Ω.findAbs? absId, Ω.lookup h_loan, Ω.lookup h_borrow with
      | some A, some (.loanMut ℓ τ), some (.borrowMut _ v) =>
        match Ω.update h_borrow (.bot (.refMut 0 v.ty)) with
        | some Ω₁ =>
          match Ω₁.update h_loan v with
          | some Ω' =>
            match Ω'.findAbs? absId with
            | some A' =>
              let m' := A'.numLoansMut
              let remVars := (List.range m').map (fun j => tmpVar (1 + j))
              let remTable := (A'.loansMutTyped.zip remVars).map (fun (q, x) => (q, HLLC.Expr.var x))
              let fullTable := ((ℓ, eraseTySharp τ), e_v) :: remTable
              let fullArgs : List HLLC.Expr := A.loansMutTyped.map (lookupLoanExpr fullTable)
              let newClosure := HLLC.Expr.lam (tmpVar 0)
                (letTuple remVars (.var (tmpVar 0))
                  (.app (.var (backVar absId)) (mkTupleExpr fullArgs))
                  (1 + m'))
              .letIn (backVar absId) newClosure k
            | none => k
          | none => k
        | none => k
      | _, _, _ => k
    | _ =>
      match holeUpdateExprHLLC h_loan e_v with
      | some (x_root, e_upd) =>
        .letIn x_root e_upd k
      | none => k

/-- Continuation transformer for `Reorg.endSharedLoan` (no-op on HLLC continuations). -/
def applyReorgEndShrLoan (_ : State) (_ : Hole) (k : HLLC.Expr) : HLLC.Expr := k

/-- Continuation transformer for `Reorg.expandPair` (`σ ↦ (σ₀, σ₁)` at hole `h`). -/
def applyReorgExpandPair (Ω : State) (h : Hole) (σ₀ σ₁ : SymId) (k : HLLC.Expr) : HLLC.Expr :=
  let e_h := (holeToExprStateHLLC Ω h).getD (.val (.lit .unit))
  .letIn (symVar σ₀) (.fst e_h)
    (.letIn (symVar σ₁) (.snd e_h) k)

/-- Relational helper binding `anonVar u` for each released `.borrowShr ℓ τ` in `shrPairs`
around continuation `k` (matching right-to-left `foldr` order). -/
inductive BindShrReleasesHLLC (Ω_rem : State) :
    List (Unnamed × Loan × Ty) → HLLC.Expr → HLLC.Expr → Prop where
  | nil (k : HLLC.Expr) :
      BindShrReleasesHLLC Ω_rem [] k k
  | cons {u : Unnamed} {ℓ : Loan} {τ : Ty} {rest : List (Unnamed × Loan × Ty)}
      {k k_rest e_shr : HLLC.Expr}
      (he : TranslateValHLLC Ω_rem (.borrowShr ℓ τ) e_shr)
      (hrest : BindShrReleasesHLLC Ω_rem rest k k_rest) :
      BindShrReleasesHLLC Ω_rem ((u, ℓ, τ) :: rest) k (.letIn (anonVar u) e_shr k_rest)

theorem BindShrReleasesHLLC.det {Ω_rem : State}
    {shrPairs : List (Unnamed × Loan × Ty)} {k k₀ k₁ : HLLC.Expr}
    (h₀ : BindShrReleasesHLLC Ω_rem shrPairs k k₀)
    (h₁ : BindShrReleasesHLLC Ω_rem shrPairs k k₁) : k₀ = k₁ := by
  induction h₀ generalizing k₁ with
  | nil _ => cases h₁; rfl
  | cons he₀ _ ih =>
    cases h₁ with
    | cons he₁ g_rest =>
      rw [TranslateValHLLC.det he₀ he₁, ih g_rest]

/-- Continuation transformer for `Reorg.endAbstraction`:
evaluates `backVar A.absId ()` and binds the released symbolic variables `symVar σ_j`
and mutable-borrow anonymous aliases `anonVar u_j` around `k_shr`
(where `k_shr` binds shared-borrow aliases via `BindShrReleasesHLLC`). -/
def applyReorgEndAbs (A : RegionAbs)
    (pairs : List (Unnamed × SymId × Ty)) (k_shr : HLLC.Expr) : HLLC.Expr :=
  let symVars := pairs.map (fun (_, σ, _) => symVar σ)
  let aliasBindings := pairs.foldr (fun (u, σ, _) acc =>
    HLLC.Expr.letIn (anonVar u) (.var (symVar σ)) acc) k_shr
  let callExpr := HLLC.Expr.app (.var (backVar A.absId)) (.val (.lit .unit))
  letTuple symVars callExpr aliasBindings 1

/-- Mode-indexed state reorganization `ReorgHLLCM m Ω Ω' k e` with HLLC continuation transformation. -/
inductive ReorgHLLCM (m : SymMode) : State → State → HLLC.Expr → HLLC.Expr → Prop where
  | endMutBorrow {Ω Ω₁ Ω' : State} {h_loan h_borrow : Hole} {ℓ : Loan} {τ : Ty} {v : Val} {k : HLLC.Expr}
      (hloan : Ω.lookup h_loan = some (.loanMut ℓ τ))
      (hbor : Ω.lookup h_borrow = some (.borrowMut ℓ v))
      (hnotInBor : h_borrow.insideBorrowedValue = Bool.false)
      (hnotInAbs : h_borrow.insideAbs = Bool.false)
      (hvalid : v.canEndMutBor = Bool.true)
      (hupd₁ : Ω.update h_borrow (.bot (.refMut 0 v.ty)) = some Ω₁)
      (hupd₂ : Ω₁.update h_loan v = some Ω')
      (hsize : v.sizeof = τ.sizeof := by rfl)
      (hplain_abs : h_loan.insideAbs = Bool.true → v.hasPlainTy τ = Bool.true := by decide)
      (huniq : h_loan.UniqueAbsIn Ω := by first | trivial | decide)
      (hty : EqUpToRegions (stateValTy Ω v) τ := by first | exact .refl _ | decide | assumption) :
      ReorgHLLCM m Ω Ω' k (applyReorgEndMut Ω h_loan h_borrow k)

  | endSharedReservedBorrow {Ω Ω' : State} {h h_loan : Hole} {ℓ : Loan} {v v' : Val} {k : HLLC.Expr}
      (hlook : Ω.lookup h = some v)
      (hv : ∃ τ_b, v = .borrowShr ℓ τ_b ∨ v = .borrowRes ℓ τ_b)
      (hnotInBor : h.insideBorrowedValue = Bool.false)
      (hnotInAbs : h.insideAbs = Bool.false)
      (hloan : Ω.lookup h_loan = some (.loanShr ℓ v'))
      (hupd : Ω.update h (.bot v.ty) = some Ω') :
      ReorgHLLCM m Ω Ω' k k

  | endSharedLoan {Ω Ω' : State} {h : Hole} {ℓ : Loan} {v : Val} {k : HLLC.Expr}
      (hlook : Ω.lookup h = some (.loanShr ℓ v))
      (hnoBor : ¬ Ω.containsBorrowShrRes ℓ)
      (hupd : Ω.update h v = some Ω')
      (hfres_abs : h.insideAbs = Bool.true → Ω'.FreshLoan ℓ := by intro h; cases h)
      (huniq : h.UniqueAbsIn Ω := by first | trivial | decide) :
      ReorgHLLCM m Ω Ω' k (applyReorgEndShrLoan Ω h k)

  | activateReserved {Ω Ω₁ Ω₂ Ω₃ Ω' : State} {h_loan h_borrow : Hole} {ℓ : Loan} {τ τ_b : Ty} {v : Val} {k : HLLC.Expr}
      (hloan : Ω.lookup h_loan = some (.loanShr ℓ v))
      (hbor : Ω.lookup h_borrow = some (.borrowRes ℓ τ_b))
      (hloanNotAbs : h_loan.insideAbs = Bool.false)
      (hborNotAbs : h_borrow.insideAbs = Bool.false)
      (hvalid : v.canEndMutBor = Bool.true)
      (hnotInShr : h_loan.insideSharedValue = Bool.false)
      (hclear₁ : Ω.update h_borrow (.bot (.refMut 0 τ_b)) = some Ω₁)
      (hclear₂ : Ω₁.update h_loan v = some Ω₂)
      (hnoLoan : Ω₂.FreshLoan ℓ)
      (hupd₁ : Ω.update h_borrow (.borrowMut ℓ v) = some Ω₃)
      (hupd₂ : Ω₃.update h_loan (.loanMut ℓ τ) = some Ω')
      (hsize : v.sizeof = τ.sizeof := by rfl)
      (hty : EqUpToRegions (stateValTy Ω v) τ := by first | exact .refl _ | decide | assumption) :
      ReorgHLLCM m Ω Ω' k k

  | expandPair {Ω Ω' : State} {h : Hole} {σ σ₀ σ₁ : SymId} {τ₀ τ₁ : Ty} {k : HLLC.Expr}
      (hm : m = .llbcPlus ∨ m = .llbcSharp)
      (hlook : Ω.lookup h = some (.sym σ (.pair τ₀ τ₁)))
      (hfresh₀ : Ω.FreshSym σ₀)
      (hfresh₁ : Ω.FreshSym σ₁)
      (hne : σ₀ ≠ σ₁)
      (hupd : Ω.update h (.pair (.sym σ₀ τ₀) (.sym σ₁ τ₁)) = some Ω')
      (huniq : h.UniqueAbsIn Ω := by first | trivial | decide) :
      ReorgHLLCM m Ω Ω' k (applyReorgExpandPair Ω h σ₀ σ₁ k)

  | endAbstraction {Ω Ω' : State} {A : RegionAbs}
      {pairs : List (Unnamed × SymId × Ty)} {shrPairs : List (Unnamed × Loan × Ty)}
      {k k_shr : HLLC.Expr}
      (hm : m = .llbcPlus ∨ m = .llbcSharp)
      (hA : Ω.findAbs? A.absId = some A)
      (hrel : ReleaseAbsValsHLLC (Ω.removeAbs A.absId) A.vals Ω' pairs shrPairs)
      (hshr : BindShrReleasesHLLC (Ω.removeAbs A.absId) shrPairs k k_shr)
      (huniq : Ω.UniqueAbsAt A.absId := by first | trivial | decide) :
      ReorgHLLCM m Ω Ω' k (applyReorgEndAbs A pairs k_shr)

  | seq {Ω₀ Ω₁ Ω₂ : State} {k e₁ e₂ : HLLC.Expr}
      (h₁ : ReorgHLLCM m Ω₀ Ω₁ e₁ e₂)
      (h₂ : ReorgHLLCM m Ω₁ Ω₂ k e₁) :
      ReorgHLLCM m Ω₀ Ω₂ k e₂

  | none {Ω : State} {k : HLLC.Expr} :
      ReorgHLLCM m Ω Ω k k

/-- `LLBC#` specialization of `ReorgHLLCM`. -/
abbrev ReorgHLLC : State → State → HLLC.Expr → HLLC.Expr → Prop :=
  ReorgHLLCM .llbcSharp


/-! ## Statement Evaluation with HLLC Continuation Transformers (`SymEvalStmtHLLC`) -/

/-- Continuation transformer for `SymEvalStmtHLLC.assign` (`p := rv`, overwriting `v_p` into `.unnamed u`):
1. If `v_p` is not `.bot`, saves `translatePlace Ω p` into `anonVar u`.
2. Binds any fresh `.sym σ _` in `v` (from symbolic `copy`, `unop`, or `binop`) to `translateRval Ω rv`.
3. Updates `progVar p.rootVar` with `translatePlaceUpdate Ω p (translateRval Ω rv)`.

The value of `rv` is bound to the temporary `tmpAssnVar tmpIdx`, which defaults to the assignment's
fresh `u`, so that distinct assignments use distinct temporaries. Its `_tmp_assn_` prefix keeps it
disjoint from `tmpVar` (used by loops, closures, and `letTuple`). `tmpIdx` is kept separate from `u`
because `IdSubst.applySubst` renames `u` but leaves temporaries unchanged. -/
def applyAssignHLLC (Ω : State) (p : Place) (rv : Rval) (v v_p : Val) (u : Unnamed) (k : HLLC.Expr)
    (tmpIdx : Nat := u) : HLLC.Expr :=
  let retTmp := tmpAssnVar tmpIdx
  let e_rv := translateRval Ω rv
  let k_upd := HLLC.Expr.letIn (progVar p.rootVar) (translatePlaceUpdate Ω p (.var retTmp)) k
  let k_sym :=
    match rv with
    | .op _ | .unop _ _ | .binop _ _ _ => bindValSyms v (.var retTmp) k_upd
    | _ => k_upd
  let k_eval := HLLC.Expr.letIn retTmp e_rv k_sym
  if v_p.isBot then k_eval
  else .letIn (anonVar u) (translatePlace Ω p) k_eval

/-- Continuation transformer for `SymEvalStmtHLLC.callSymbolic` (`dest := fnName(args)`):
1. If `v_p` is not `.bot`, saves `translatePlace Ω dest` into `anonVar u`.
2. Calls `fnName(args)`, binding return value into `tmpVar 0` and backward closures into `As.map (backVar ∘ absId)`
   (or binding trivial closures when `fd.params` has no mutable borrows).
3. Binds any `.sym σ _` inside `v_out` from `tmpVar 0` and updates `progVar dest.rootVar`. -/
def applyCallSymbolicHLLC (Ω : State) (dest : Place) (fnName : FunName) (args : List Operand)
    (fd : FunDecl) (As : List RegionAbs) (v_out v_p : Val) (u : Unnamed) (k : HLLC.Expr) : HLLC.Expr :=
  let retTmp := tmpVar 0
  let hasMut := fd.params.any (fun (_, τ) => τ.hasMutBorrows)
  let backVars :=
    if hasMut then As.map (fun A => backVar A.absId)
    else []
  let k_backs :=
    if hasMut then k
    else As.foldr (fun A acc =>
      HLLC.Expr.letIn (backVar A.absId)
        (.val (.lam (tmpVar 0) (.val (defaultValOfHLLCTy (mkTupleTy A.borrowMutTys))))) acc) k
  let k_upd := bindValSyms (v_out.expandShrLoans As) (.var retTmp)
    (.letIn (progVar dest.rootVar) (translatePlaceUpdate Ω dest (.var retTmp)) k_backs)
  let k_call := buildCallExpr Ω retTmp fnName args backVars k_upd
  if v_p.isBot then k_call
  else .letIn (anonVar u) (translatePlace Ω dest) k_call

mutual

/-- Symbolic multi-path statement evaluation `Ω ⊢_{llbc#} s ⇝ (S#, K) ⇓ e` with HLLC functional translation. -/
inductive SymEvalStmtHLLC (prog : Prog) (prog_hllc : HLLC.Prog) :
    State → Stmt → List (Outcome × State) → List HLLC.Expr → HLLC.Expr → Prop where
  | reorg {Ω₀ Ω₁ : State} {s : Stmt} {S : List (Outcome × State)} {K : List HLLC.Expr} {e₀ e₁ : HLLC.Expr}
      (hreorg : ReorgHLLC Ω₀ Ω₁ e₁ e₀) (heval : SymEvalStmtHLLC prog prog_hllc Ω₁ s S K e₁) :
      SymEvalStmtHLLC prog prog_hllc Ω₀ s S K e₀
  | skip (Ω : State) (k : HLLC.Expr) : SymEvalStmtHLLC prog prog_hllc Ω .skip [(.unit, Ω)] [k] k
  | seq {Ω : State} {s₀ s₁ : Stmt} {S₀ S : List (Outcome × State)} {K₀ K : List HLLC.Expr} {e₀ : HLLC.Expr}
      (heval₀ : SymEvalStmtHLLC prog prog_hllc Ω s₀ S₀ K₀ e₀) (hcont : SymEvalContHLLC prog prog_hllc S₀ s₁ S K K₀) :
      SymEvalStmtHLLC prog prog_hllc Ω (.seq s₀ s₁) S K e₀
  | ifTrue {Ω Ω' : State} {op : Operand} {s₀ s₁ : Stmt} {S : List (Outcome × State)} {K : List HLLC.Expr} {e : HLLC.Expr}
      (hcond : EvalOp .llbcSharp Ω op .true Ω') (heval : SymEvalStmtHLLC prog prog_hllc Ω' s₀ S K e)
      (htys : Ω.envTypesPreserved Ω' = Bool.true := by decide) :
      SymEvalStmtHLLC prog prog_hllc Ω (.ite op s₀ s₁) S K e
  | ifFalse {Ω Ω' : State} {op : Operand} {s₀ s₁ : Stmt} {S : List (Outcome × State)} {K : List HLLC.Expr} {e : HLLC.Expr}
      (hcond : EvalOp .llbcSharp Ω op .false Ω') (heval : SymEvalStmtHLLC prog prog_hllc Ω' s₁ S K e)
      (htys : Ω.envTypesPreserved Ω' = Bool.true := by decide) :
      SymEvalStmtHLLC prog prog_hllc Ω (.ite op s₀ s₁) S K e
  | ifSymbolic {Ω Ω' : State} {op : Operand} {v : Val} {σ : SymId} {s₀ s₁ : Stmt} {S₀ S₁ : List (Outcome × State)}
      {K₀ K₁ : List HLLC.Expr} {e₀ e₁ : HLLC.Expr} (hcond : EvalOp .llbcSharp Ω op v Ω') (hsym : v.stripLoans = .sym σ .bool)
      (heval₀ : SymEvalStmtHLLC prog prog_hllc (Ω'.substSym σ .true) s₀ S₀ K₀ e₀)
      (heval₁ : SymEvalStmtHLLC prog prog_hllc (Ω'.substSym σ .false) s₁ S₁ K₁ e₁)
      (htys : Ω.envTypesPreserved Ω' = Bool.true := by decide) :
      SymEvalStmtHLLC prog prog_hllc Ω (.ite op s₀ s₁) (S₀ ++ S₁) (K₀ ++ K₁)
        (.ite (translateOperand Ω op) e₀ e₁)
  | matchSum {Ω : State} {p : Place} {s₀ s₁ s : Stmt} {v : Val} {S : List (Outcome × State)} {K : List HLLC.Expr} {e : HLLC.Expr}
      (hread : ReadPlace Ω .imm p v) (hbranch : MatchBranch v s₀ s₁ s) (heval : SymEvalStmtHLLC prog prog_hllc Ω s S K e) :
      SymEvalStmtHLLC prog prog_hllc Ω (.matchSum p s₀ s₁) S K e
  | matchSymbolic {Ω : State} {p : Place} {v : Val} {σ σ₀ σ₁ : SymId} {τ₀ τ₁ : Ty} {s₀ s₁ : Stmt}
      {S₀ S₁ : List (Outcome × State)} {K₀ K₁ : List HLLC.Expr} {e₀ e₁ : HLLC.Expr}
      (hread : ReadPlace Ω .imm p v) (hsym : v.stripLoans = .sym σ (.sum τ₀ τ₁))
      (hfresh₀ : Ω.FreshSym σ₀) (hfresh₁ : Ω.FreshSym σ₁)
      (heval₀ : SymEvalStmtHLLC prog prog_hllc (Ω.substSym σ (.left (.sym σ₀ τ₀) τ₁)) s₀ S₀ K₀ e₀)
      (heval₁ : SymEvalStmtHLLC prog prog_hllc (Ω.substSym σ (.right (.sym σ₁ τ₁) τ₀)) s₁ S₁ K₁ e₁) :
      SymEvalStmtHLLC prog prog_hllc Ω (.matchSum p s₀ s₁) (S₀ ++ S₁) (K₀ ++ K₁)
        (.matchSum (translatePlace Ω p) (symVar σ₀) e₀ (symVar σ₁) e₁)
  | output {Ω : State} {p : Place} {v v' : Val} {k : HLLC.Expr}
      (hread : ReadPlace Ω .imm p v) (hcopy : CopyVal .llbcSharp Ω v v') :
      SymEvalStmtHLLC prog prog_hllc Ω (.output p) [(.unit, Ω)] [k] k
  | assign {Ω Ω' Ω'' : State} {p : Place} {rv : Rval} {h : Hole} {v v_p : Val} {u : Unnamed} {k : HLLC.Expr}
      {tmpIdx : Nat}
      (hrv : EvalRval .llbcSharp Ω rv v Ω') (hres : ResolvePlace Ω' .mut p h) (hlook : Ω'.lookup h = some v_p)
      (hoverwrite : v_p.canOverwriteInAssign = Bool.true) (hupd : Ω'.update h v = some Ω'')
      (hfresh : Ω'' (.unnamed u) = none) (hsize_p : v_p.sizeof = p.ty.sizeof := by rfl)
      (hsize_v : v.sizeof = p.ty.sizeof := by rfl)
      (htys_rv : Ω.envTypesPreserved Ω' = Bool.true := by decide)
      (hty_v : EqUpToRegions (stateValTy Ω' v) p.ty := by first | exact .refl _ | decide | assumption)
      (hty_p : (v_p.isBot = Bool.false ∨ ∀ id, h ≠ .id id) →
        eraseTySharp (stateValTy Ω' v_p) = eraseTySharp p.ty := by intro _; first | rfl | decide | assumption)
      (hty_bor : h.insideBorrowedValue = Bool.true → EqUpToRegions v.ty v_p.ty :=
        by intro _; first | exact .refl _ | decide | assumption) :
      SymEvalStmtHLLC prog prog_hllc Ω (.assign p rv) [(.unit, Ω''.set (.unnamed u) v_p)] [k]
        (applyAssignHLLC Ω p rv v v_p u k tmpIdx)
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
      (hfd : prog.findFun? fnName = some fd) (hargs : EvalArgs .llbcSharp Ω₀ args argVals Ω_n)
      (hinst : InstSig Ω_n fd.regions (fd.params.map Prod.snd) argVals fd.retTy As v_out) (habs : Ω_abs = Ω_n.pushAbsList As)
      (hres : ResolvePlace Ω_abs .mut dest h) (hlook : Ω_abs.lookup h = some v_p)
      (hoverwrite : v_p.canOverwriteInAssign = Bool.true) (hupd : Ω_abs.update h v_out = some Ω')
      (hfresh : Ω' (.unnamed u) = none) (hsize_p : v_p.sizeof = dest.ty.sizeof := by rfl)
      (hsize_v : v_out.sizeof = dest.ty.sizeof := by rfl)
      (htys_args : Ω₀.envTypesPreserved Ω_n = Bool.true := by decide)
      (hret_regs : ∀ ρ ∈ fd.retTy.allRegions, ρ ∈ fd.regions := by decide)
      (hret_noMut : fd.params.any (fun (_, τ) => τ.hasMutBorrows) = Bool.false →
        fd.retTy.hasMutBorrows = Bool.false := by decide)
      (hty_out : EqUpToRegions (stateValTy Ω_abs v_out) dest.ty := by first | exact .refl _ | decide | assumption)
      (hty_p : (v_p.isBot = Bool.false ∨ ∀ id, h ≠ .id id) →
        eraseTySharp (stateValTy Ω_abs v_p) = eraseTySharp dest.ty := by intro _; first | rfl | decide | assumption)
      (hty_bor : h.insideBorrowedValue = Bool.true → EqUpToRegions v_out.ty v_p.ty :=
        by intro _; first | exact .refl _ | decide | assumption) :
      SymEvalStmtHLLC prog prog_hllc Ω₀ (.call dest fnName args) [(.unit, Ω'.set (.unnamed u) v_p)] [k]
        (applyCallSymbolicHLLC Ω₀ dest fnName args fd As v_out v_p u k)
  | join {Ω : State} {s : Stmt} {S₀ S : List (Outcome × State)} {K₀ K : List HLLC.Expr} {e : HLLC.Expr}
      (heval : SymEvalStmtHLLC prog prog_hllc Ω s S₀ K₀ e)
      (hlen₀ : S₀.length = K₀.length) (hlen : S.length = K.length)
      (hjoin : ∀ (i : Nat) (hi : i < S₀.length), ∃ (j : Nat) (hj : j < S.length),
        (S₀[i]'hi).1 = (S[j]'hj).1 ∧
        StateRelHLLC (S₀[i]'hi).2 (S[j]'hj).2 (K[j]'(by omega)) (K₀[i]'(by omega)))
      (hback : ∀ r Ω₁, (r, Ω₁) ∈ S → ∃ Ω₀' k₁ k₀, (r, Ω₀') ∈ S₀ ∧ StateRelHLLC Ω₀' Ω₁ k₁ k₀) :
      SymEvalStmtHLLC prog prog_hllc Ω s S K e
  | loopFixpoint {Ω₀ Ω_inv : State} {s : Stmt} {S_body S_exit S : List (Outcome × State)}
      {K_body K_exit K : List HLLC.Expr} {e_body e_loop : HLLC.Expr}
      (hinit : StateRelHLLC Ω₀ Ω_inv
        (buildLoopExpr Ω_inv.loopAccVars (S_exit.map (fun p => p.2.loopAccVars)) e_body K_exit) e_loop)
      (hbody : SymEvalStmtHLLC prog prog_hllc Ω_inv s S_body K_body e_body)
      (hlen_body : S_body.length = K_body.length)
      (hinv : ∀ (i : Nat) (hi : i < S_body.length),
        ((S_body[i]'hi).1 = .cont 0 ∧
          StateRelHLLC (S_body[i]'hi).2 Ω_inv (.inl (accTupleExpr Ω_inv.loopAccVars)) (K_body[i]'(by omega))) ∨
        (∃ (j : Nat) (hj : j < S_exit.length),
          S_body[i]'hi = S_exit[j]'hj ∧
          K_body[i]'(by omega) = .inr (sumInj j S_exit.length (accTupleExpr (S_exit[j]'hj).2.loopAccVars))))
      (hexit : ∀ r Ω', (r, Ω') ∈ S_exit → (r, Ω') ∈ S_body)
      (hcont : SymEvalLoopContHLLC prog prog_hllc S_exit s S K K_exit) :
      SymEvalStmtHLLC prog prog_hllc Ω₀ (.loop s) S K e_loop
  | postReorg {Ω : State} {s : Stmt} {S₀ S : List (Outcome × State)} {K₀ K : List HLLC.Expr} {e : HLLC.Expr}
      (heval : SymEvalStmtHLLC prog prog_hllc Ω s S₀ K₀ e)
      (hlen₀ : S₀.length = K₀.length) (hlen : S.length = K.length)
      (hreorg : ∀ (i : Nat) (hi : i < S₀.length), ∃ (j : Nat) (hj : j < S.length),
        (S₀[i]'hi).1 = (S[j]'hj).1 ∧
        ReorgHLLC (S₀[i]'hi).2 (S[j]'hj).2 (K[j]'(by omega)) (K₀[i]'(by omega)))
      (hback : ∀ r Ω₁, (r, Ω₁) ∈ S → ∃ Ω₀' k₁ k₀, (r, Ω₀') ∈ S₀ ∧ ReorgHLLC Ω₀' Ω₁ k₁ k₀) :
      SymEvalStmtHLLC prog prog_hllc Ω s S K e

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

/-- Statement evaluation preserves continuation length: `S.length = K.length`. -/
theorem SymEvalStmtHLLC.length_eq {prog : Prog} {prog_hllc : HLLC.Prog} {Ω : State} {s : Stmt}
    {S : List (Outcome × State)} {K : List HLLC.Expr} {e : HLLC.Expr}
    (h : SymEvalStmtHLLC prog prog_hllc Ω s S K e) :
    S.length = K.length :=
  match h with
  | .reorg _ heval => SymEvalStmtHLLC.length_eq heval
  | .skip _ _ => rfl
  | .seq _ hcont => (SymEvalContHLLC.length_eq hcont).2
  | .ifTrue _ heval _ => SymEvalStmtHLLC.length_eq heval
  | .ifFalse _ heval _ => SymEvalStmtHLLC.length_eq heval
  | .ifSymbolic _ _ heval₀ heval₁ _ => by
    simp [SymEvalStmtHLLC.length_eq heval₀, SymEvalStmtHLLC.length_eq heval₁]
  | .matchSum _ _ heval => SymEvalStmtHLLC.length_eq heval
  | .matchSymbolic _ _ _ _ heval₀ heval₁ => by
    simp [SymEvalStmtHLLC.length_eq heval₀, SymEvalStmtHLLC.length_eq heval₁]
  | .output _ _ => rfl
  | .assign _ _ _ _ _ _ _ _ _ _ _ _ => rfl
  | .ret _ _ => rfl
  | .panic _ _ => rfl
  | .brk _ _ _ => rfl
  | .cont _ _ _ => rfl
  | .loop _ hcont => (SymEvalLoopContHLLC.length_eq hcont).2
  | .callSymbolic _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => rfl
  | .join _ _ hlen _ _ => hlen
  | .loopFixpoint _ _ _ _ _ hcont => (SymEvalLoopContHLLC.length_eq hcont).2
  | .postReorg _ _ hlen _ _ => hlen

/-- Sequential continuation evaluation preserves lengths: `S₀.length = K₀.length ∧ S.length = K.length`. -/
theorem SymEvalContHLLC.length_eq {prog : Prog} {prog_hllc : HLLC.Prog}
    {S₀ S : List (Outcome × State)} {s₁ : Stmt} {K K₀ : List HLLC.Expr}
    (h : SymEvalContHLLC prog prog_hllc S₀ s₁ S K K₀) :
    S₀.length = K₀.length ∧ S.length = K.length :=
  match h with
  | .nil _ => ⟨rfl, rfl⟩
  | .consUnit heval₁ hrest =>
    let ih₁ := SymEvalStmtHLLC.length_eq heval₁
    let ⟨ih_s₀, ih_s⟩ := SymEvalContHLLC.length_eq hrest
    ⟨by simp [ih_s₀], by simp [ih₁, ih_s]⟩
  | .consNonUnit _ hrest =>
    let ⟨ih_s₀, ih_s⟩ := SymEvalContHLLC.length_eq hrest
    ⟨by simp [ih_s₀], by simp [ih_s]⟩

/-- Loop continuation evaluation preserves lengths: `S_exit.length = K_exit.length ∧ S.length = K.length`. -/
theorem SymEvalLoopContHLLC.length_eq {prog : Prog} {prog_hllc : HLLC.Prog}
    {S_exit S : List (Outcome × State)} {s : Stmt} {K K_exit : List HLLC.Expr}
    (h : SymEvalLoopContHLLC prog prog_hllc S_exit s S K K_exit) :
    S_exit.length = K_exit.length ∧ S.length = K.length :=
  match h with
  | .nil _ => ⟨rfl, rfl⟩
  | .consBreakInner hrest =>
    let ⟨ih₁, ih₂⟩ := SymEvalLoopContHLLC.length_eq hrest
    ⟨by simp [ih₁], by simp [ih₂]⟩
  | .consBreakOuter hrest =>
    let ⟨ih₁, ih₂⟩ := SymEvalLoopContHLLC.length_eq hrest
    ⟨by simp [ih₁], by simp [ih₂]⟩
  | .consContinueInner hloop hrest =>
    let ih_loop := SymEvalStmtHLLC.length_eq hloop
    let ⟨ih₁, ih₂⟩ := SymEvalLoopContHLLC.length_eq hrest
    ⟨by simp [ih₁], by simp [ih_loop, ih₂]⟩
  | .consContinueOuter hrest =>
    let ⟨ih₁, ih₂⟩ := SymEvalLoopContHLLC.length_eq hrest
    ⟨by simp [ih₁], by simp [ih₂]⟩
  | .consPanic hrest =>
    let ⟨ih₁, ih₂⟩ := SymEvalLoopContHLLC.length_eq hrest
    ⟨by simp [ih₁], by simp [ih₂]⟩
  | .consReturn hrest =>
    let ⟨ih₁, ih₂⟩ := SymEvalLoopContHLLC.length_eq hrest
    ⟨by simp [ih₁], by simp [ih₂]⟩

end


/-! ## Function Borrow Checking with HLLC Translation (`BorrowChecksHLLC`) -/

/-- Wrap a translated function body `e_body` with the initial bindings induced by `InitSym`:
1. Binds each `.sym σ _` inside `paramVals[i]` from parameter `progVar x_i`.
2. Binds each initial signature abstraction `absId ∈ absIds` to the identity closure `λ z => z`. -/
def initSymWrapHLLC (fd : FunDecl) (absIds : List AbsId) (paramVals : List Val)
    (As : List RegionAbs) (e_body : HLLC.Expr) : HLLC.Expr :=
  let withAbs := absIds.foldr (fun absId acc =>
    HLLC.Expr.letIn (backVar absId) (.val (.lam (tmpVar 0) (.var (tmpVar 0)))) acc) e_body
  ((fd.params.map Prod.fst).zip paramVals).foldr (fun (x, v_param) acc =>
    bindValSyms (v_param.expandShrLoans As) (.var (progVar x)) acc) withAbs

/-- Canonical target return expression `finalContHLLC fd absIds` at the final symbolic state `Ω₁`:
returns `(progVar fd.retVar, (backVar id_1, ..., backVar id_k))` (or `progVar fd.retVar` when
no parameters contain mutable borrows). -/
def finalContHLLC (fd : FunDecl) (absIds : List AbsId) : HLLC.Expr :=
  let e_ret :=
    if fd.retTy == .unit then HLLC.Expr.val (.lit .unit)
    else HLLC.Expr.var (progVar fd.retVar)
  if fd.params.any (fun (_, τ) => τ.hasMutBorrows) then
    let backExprs := absIds.map (fun id => HLLC.Expr.var (backVar id))
    match backExprs with
    | [] => e_ret
    | _ => .pair e_ret (mkTupleExpr backExprs)
  else e_ret

/-- Extract the erased pointee types of mutable borrows `&^ρ mut τ` at region `ρ` in type `τ`. -/
def Ty.mutBorrowTysAt (ρ : RegionVar) : Ty → List HLLC.Ty
  | .bool | .int | .unit => []
  | .pair τ₀ τ₁ | .sum τ₀ τ₁ => τ₀.mutBorrowTysAt ρ ++ τ₁.mutBorrowTysAt ρ
  | .ref _ τ => τ.mutBorrowTysAt ρ
  | .refMut ρ' τ =>
    if ρ' == ρ then [eraseTySharp τ] ++ τ.mutBorrowTysAt ρ
    else τ.mutBorrowTysAt ρ

/-- Compute the erased HLLC return type of an LLBC# function declaration `fd`, pairing the
erased direct return type with the tuple of backward closure types `τ_in → τ_out` for each
region `ρ ∈ fd.regions` whenever `fd.params` contains mutable borrows. -/
def eraseReturnTy (fd : FunDecl) : HLLC.Ty :=
  let retValTy := eraseTySharp fd.retTy
  if fd.params.any (fun (_, τ) => τ.hasMutBorrows) then
    let backTys := fd.regions.map (fun ρ =>
      HLLC.Ty.fn
        (mkTupleTy (fd.retTy.mutBorrowTysAt ρ))
        (mkTupleTy ((fd.params.map Prod.snd).flatMap (fun τ => τ.mutBorrowTysAt ρ))))
    match backTys with
    | [] => retValTy
    | _ => .pair retValTy (mkTupleTy backTys)
  else retValTy

/-- Top-level function borrow-checking predicate binding the translated HLLC function declaration:
evaluates `fd.body` from `Ω₀` to `(S, K, e_body)`, wraps `e_body` with `initSymWrapHLLC`,
sets `fd_hllc.params` and `fd_hllc.retTy` via `eraseTySharp` / `eraseReturnTy`,
and requires every returning branch `(S[i], K[i]) = ((.ret, Ω'), k_i)` to refine `Ω₁` via
`StateRelHLLC Ω' Ω₁ (finalContHLLC fd absIds) k_i`. -/
def BorrowChecksHLLC (prog : Prog) (prog_hllc : HLLC.Prog) (fd : FunDecl) (fd_hllc : HLLC.FunDecl) : Prop :=
  ∃ absIds A_ext paramVals Ω₀ S K e_body,
    InitSym fd absIds A_ext paramVals Ω₀ ∧
    SymEvalStmtHLLC prog prog_hllc Ω₀ fd.body S K e_body ∧
    ∃ (hlen : S.length = K.length),
      (∀ p ∈ fd.params, ∀ ρ ∈ p.2.allRegions, ρ ∈ fd.regions) ∧
      (∀ ρ ∈ fd.retTy.allRegions, ρ ∈ fd.regions) ∧
      fd_hllc.body = initSymWrapHLLC fd absIds paramVals Ω₀.abs e_body ∧
      fd_hllc.name = fd.name ∧
      fd_hllc.params = fd.params.map (fun (x, τ) => (progVar x, eraseTySharp τ)) ∧
      fd_hllc.retTy = eraseReturnTy fd ∧
      (∀ (i : Nat) (hi : i < S.length),
        (∃ Ω', S[i]'hi = (.panic, Ω') ∧ K[i]'(by omega) = .panic) ∨
        (∃ Ω' Ω₁, S[i]'hi = (.ret, Ω') ∧
          FinalSym fd absIds A_ext Ω₀ Ω' Ω₁ ∧
          StateRelHLLC Ω' Ω₁ (finalContHLLC fd absIds) (K[i]'(by omega))))


/-! ## Bundled `EnvState` Operational and Symbolic Judgments -/

/-- Synthesize the updated closure body for `backVar absId` when ending mutable loan `(ℓ, τ)`
with value expression `e_v` from `A` to `A'`. -/
def mkReorgEndMutClosureBody (absId : AbsId) (A A' : RegionAbs) (ℓ : Loan) (τ : Ty)
    (e_v : HLLC.Expr) : HLLC.Expr :=
  let m' := A'.numLoansMut
  let remVars := (List.range m').map (fun j => tmpVar (1 + j))
  let remTable := (A'.loansMutTyped.zip remVars).map (fun (q, x) => (q, HLLC.Expr.var x))
  let fullTable := ((ℓ, eraseTySharp τ), e_v) :: remTable
  let fullArgs : List HLLC.Expr := A.loansMutTyped.map (lookupLoanExpr fullTable)
  letTuple remVars (.var (tmpVar 0))
    (.app (.var (backVar absId)) (mkTupleExpr fullArgs))
    (1 + m')

/-- Pure HLLC value analogue of `holeUpdateExprHLLC`: plug `rhs : HLLC.Val` into `ρ`'s root
value along `h`, returning `some (id_root, hv_upd)` when all pair projections succeed. -/
def holeUpdateVal? (ρ : HLLCEnv) : Hole → HLLC.Val → Option (Ident × HLLC.Val)
  | .id x, rhs => some (x, rhs)
  | .abs _ _, _ => none
  | .step h .borrowMut, rhs => holeUpdateVal? ρ h rhs
  | .step h .loanShr, rhs => holeUpdateVal? ρ h rhs
  | .step h .left, rhs => holeUpdateVal? ρ h (.inl rhs)
  | .step h .right, rhs => holeUpdateVal? ρ h (.inr rhs)
  | .step h .fst, rhs =>
    match evalHolePrev? ρ h with
    | some (.pair _ p₁) => holeUpdateVal? ρ h (.pair rhs p₁)
    | _ => none
  | .step h .snd, rhs =>
    match evalHolePrev? ρ h with
    | some (.pair p₀ _) => holeUpdateVal? ρ h (.pair p₀ rhs)
    | _ => none

/-- Update the root environment binding of `h` in `ρ` using `holeUpdateVal?` when `hv? = some rhs`. -/
def applyHoleUpdateEnv (ρ : HLLCEnv) (h : Hole) (hv? : Option HLLC.Val) : HLLCEnv :=
  match hv?.bind (holeUpdateVal? ρ h) with
  | some (id_root, hv_upd) => ρ.set (identToHLLC id_root) hv_upd
  | none => ρ

theorem applyHoleUpdateEnv_noTmpVars {ρ : HLLCEnv} (hno : ρ.NoTmpVars) (h : Hole) (hv? : Option HLLC.Val) :
    (applyHoleUpdateEnv ρ h hv?).NoTmpVars := by
  unfold applyHoleUpdateEnv
  cases hv?.bind (holeUpdateVal? ρ h) with
  | none => exact hno
  | some p => exact HLLCEnv.noTmpVars_set hno (identToHLLC_ne_tmpVar p.1) p.2

theorem applyHoleUpdateEnv_lookup?_symVar (ρ : HLLCEnv) (h : Hole) (hv? : Option HLLC.Val) (σ : SymId) :
    (applyHoleUpdateEnv ρ h hv?).lookup? (symVar σ) = ρ.lookup? (symVar σ) := by
  unfold applyHoleUpdateEnv
  cases hv?.bind (holeUpdateVal? ρ h) with
  | none => rfl
  | some p => simp [(identToHLLC_ne_symVar p.1 σ).symm]

theorem applyHoleUpdateEnv_lookup?_backVar (ρ : HLLCEnv) (h : Hole) (hv? : Option HLLC.Val) (a : AbsId) :
    (applyHoleUpdateEnv ρ h hv?).lookup? (backVar a) = ρ.lookup? (backVar a) := by
  unfold applyHoleUpdateEnv
  cases hv?.bind (holeUpdateVal? ρ h) with
  | none => rfl
  | some p => simp [(identToHLLC_ne_backVar p.1 a).symm]

/-- Relational environment update when ending a mutable borrow at `(h_loan, h_borrow)` (with loan
`(ℓ, τ)` and borrow payload `v`) from state `Ω` resulting in `Ω'`, matching `applyReorgEndMut`:
- If `h_loan` is rooted at an environment identifier, evaluates `v` at `h_borrow` via `EvalHoleOrVal`
  and plugs the result into `h_loan` via `applyHoleUpdateEnv`.
- If `h_loan` is inside region abstraction `absId`, partially applies `backVar absId`. -/
inductive ApplyReorgEndMutEnv (Ω Ω' : State) (h_loan h_borrow : Hole) (ℓ : Loan) (τ : Ty) (v : Val)
    (ρ : HLLCEnv) : HLLCEnv → Prop where
  | absSome {absId : AbsId} {idx : Nat} {A A' : RegionAbs}
      {hv? : Option HLLC.Val} {e_tr : HLLC.Expr}
      (hroot : h_loan.root = .abs absId idx)
      (hA : Ω.findAbs? absId = some A)
      (hA' : Ω'.findAbs? absId = some A')
      (heval : EvalHoleOrVal Ω ρ h_borrow v hv?)
      (htr : HoleOrValToExprHLLC Ω h_borrow v e_tr) :
      ApplyReorgEndMutEnv Ω Ω' h_loan h_borrow ℓ τ v ρ
        (let e_v := match hv? with | some hv => .val hv | none => e_tr.substMany ρ
         ρ.set (backVar absId)
           (.lam (tmpVar 0) ((mkReorgEndMutClosureBody absId A A' ℓ τ e_v).substMany ρ)))
  | absNone {absId : AbsId} {idx : Nat}
      (hroot : h_loan.root = .abs absId idx)
      (hnone : Ω.findAbs? absId = none ∨ Ω'.findAbs? absId = none) :
      ApplyReorgEndMutEnv Ω Ω' h_loan h_borrow ℓ τ v ρ ρ
  | envRoot {hv? : Option HLLC.Val}
      (hnotAbs : ∀ absId idx, h_loan.root ≠ .abs absId idx)
      (heval : EvalHoleOrVal Ω ρ h_borrow v hv?) :
      ApplyReorgEndMutEnv Ω Ω' h_loan h_borrow ℓ τ v ρ (applyHoleUpdateEnv ρ h_loan hv?)

theorem ApplyReorgEndMutEnv.det {Ω Ω' : State} {h_loan h_borrow : Hole} {ℓ : Loan} {τ : Ty}
    {v : Val} {ρ ρ₀ ρ₁ : HLLCEnv}
    (h₀ : ApplyReorgEndMutEnv Ω Ω' h_loan h_borrow ℓ τ v ρ ρ₀)
    (h₁ : ApplyReorgEndMutEnv Ω Ω' h_loan h_borrow ℓ τ v ρ ρ₁) : ρ₀ = ρ₁ := by
  cases h₀ with
  | absSome hroot₀ hA₀ hA'₀ hev₀ htr₀ =>
    cases h₁ with
    | absSome hroot₁ hA₁ hA'₁ hev₁ htr₁ =>
      rw [hroot₀] at hroot₁; cases hroot₁
      rw [hA₀] at hA₁; cases hA₁; rw [hA'₀] at hA'₁; cases hA'₁
      cases hev₀.det hev₁; cases HoleOrValToExprHLLC.det htr₀ htr₁; rfl
    | absNone hroot₁ hnone₁ =>
      rw [hroot₀] at hroot₁; cases hroot₁
      rcases hnone₁ with h | h <;> simp [hA₀, hA'₀] at h
    | envRoot hnot₁ _ => exact False.elim (hnot₁ _ _ hroot₀)
  | absNone hroot₀ hnone₀ =>
    cases h₁ with
    | absSome hroot₁ hA₁ hA'₁ _ _ =>
      rw [hroot₀] at hroot₁; cases hroot₁
      rcases hnone₀ with h | h <;> simp [hA₁, hA'₁] at h
    | absNone _ _ => rfl
    | envRoot hnot₁ _ => exact False.elim (hnot₁ _ _ hroot₀)
  | envRoot hnot₀ hev₀ =>
    cases h₁ with
    | absSome hroot₁ _ _ _ _ => exact False.elim (hnot₀ _ _ hroot₁)
    | absNone hroot₁ _ => exact False.elim (hnot₀ _ _ hroot₁)
    | envRoot _ hev₁ => cases hev₀.det hev₁; rfl

theorem ApplyReorgEndMutEnv.noTmpVars {Ω Ω' : State} {h_loan h_borrow : Hole} {ℓ : Loan} {τ : Ty}
    {v : Val} {ρ ρ' : HLLCEnv}
    (h : ApplyReorgEndMutEnv Ω Ω' h_loan h_borrow ℓ τ v ρ ρ') (hno : ρ.NoTmpVars) : ρ'.NoTmpVars := by
  cases h with
  | absSome _ _ _ _ _ => exact HLLCEnv.noTmpVars_set hno (backVar_ne_tmpVar _) _
  | absNone _ _ => exact hno
  | envRoot _ _ => exact applyHoleUpdateEnv_noTmpVars hno _ _

theorem ApplyReorgEndMutEnv.lookup?_symVar {Ω Ω' : State} {h_loan h_borrow : Hole} {ℓ : Loan} {τ : Ty}
    {v : Val} {ρ ρ' : HLLCEnv}
    (h : ApplyReorgEndMutEnv Ω Ω' h_loan h_borrow ℓ τ v ρ ρ') (σ : SymId) :
    ρ'.lookup? (symVar σ) = ρ.lookup? (symVar σ) := by
  cases h with
  | absSome _ _ _ _ _ => simp [symVar_ne_backVar σ _]
  | absNone _ _ => rfl
  | envRoot _ _ => exact applyHoleUpdateEnv_lookup?_symVar ρ _ _ σ

theorem ApplyReorgEndMutEnv.abs_bound {Ω Ω' : State} {h_loan h_borrow : Hole} {ℓ : Loan} {τ : Ty}
    {v : Val} {ρ ρ' : HLLCEnv}
    (h : ApplyReorgEndMutEnv Ω Ω' h_loan h_borrow ℓ τ v ρ ρ') {a : AbsId}
    (hb : ∃ x body, ρ.lookup? (backVar a) = some (.lam x body)) :
    ∃ x body, ρ'.lookup? (backVar a) = some (.lam x body) := by
  cases h with
  | @absSome absId _ _ _ _ _ _ _ _ _ _ =>
    by_cases heq : backVar a = backVar absId
    · exact ⟨tmpVar 0, _, by simp only [HLLCEnv.lookup?_set, heq, ↓reduceIte]; rfl⟩
    · obtain ⟨x, body, hlook⟩ := hb
      exact ⟨x, body, by simp [heq, hlook]⟩
  | absNone _ _ => exact hb
  | envRoot _ _ => rwa [applyHoleUpdateEnv_lookup?_backVar]

/-- Unpack an optional right-nested tuple value `hv?` (matching `letTuple` in `applyReorgEndAbs`)
and bind each `(u, σ, τ)` in `pairs` to its corresponding component in `ρ`
(defaulting to `defaultHLLCVal τ` if `hv? = none` or non-pair). -/
def bindReleaseTupleEnv (ρ : HLLCEnv) : List (Unnamed × SymId × Ty) → Option HLLC.Val → HLLCEnv
  | [], _ => ρ
  | [(u, σ, τ)], hv? =>
    let v := hv?.getD (defaultHLLCVal τ)
    (ρ.set (symVar σ) v).set (anonVar u) v
  | (u, σ, _) :: rest, some (.pair v₀ v_rest) =>
    bindReleaseTupleEnv ((ρ.set (symVar σ) v₀).set (anonVar u) v₀) rest (some v_rest)
  | (u, σ, τ) :: rest, _ =>
    let d := defaultHLLCVal τ
    bindReleaseTupleEnv ((ρ.set (symVar σ) d).set (anonVar u) d) rest none

theorem HLLCEnv.noTmpVars_bindReleaseTupleEnv {ρ : HLLCEnv} (h : ρ.NoTmpVars)
    (pairs : List (Unnamed × SymId × Ty)) (hv? : Option HLLC.Val) :
    (bindReleaseTupleEnv ρ pairs hv?).NoTmpVars := by
  induction pairs generalizing ρ hv? with
  | nil => exact h
  | cons p rest ih =>
    rcases p with ⟨u, σ, τ⟩
    have hstep (w : HLLC.Val) : ((ρ.set (symVar σ) w).set (anonVar u) w).NoTmpVars :=
      HLLCEnv.noTmpVars_set (HLLCEnv.noTmpVars_set h (symVar_ne_tmpVar σ) w) (anonVar_ne_tmpVar u) w
    cases rest with
    | nil => exact hstep _
    | cons _ _ =>
      cases hv? with
      | some hv =>
        cases hv with
        | pair v₀ v_rest => exact ih (hstep v₀) (some v_rest)
        | _ => exact ih (hstep _) none
      | none => exact ih (hstep _) none

/-- Relational environment update binding `anonVar u` for each released `.borrowShr ℓ τ` in `shrPairs`. -/
inductive BindShrReleasesEnv (Ω_rem : State) :
    List (Unnamed × Loan × Ty) → HLLCEnv → HLLCEnv → Prop where
  | nil (ρ : HLLCEnv) :
      BindShrReleasesEnv Ω_rem [] ρ ρ
  | cons {u : Unnamed} {ℓ : Loan} {τ : Ty} {rest : List (Unnamed × Loan × Ty)}
      {ρ ρ_out : HLLCEnv} {hv? : Option HLLC.Val}
      (heval : EvalVal Ω_rem ρ (.borrowShr ℓ τ) hv?)
      (hrest : BindShrReleasesEnv Ω_rem rest (ρ.setOpt (anonVar u) hv?) ρ_out) :
      BindShrReleasesEnv Ω_rem ((u, ℓ, τ) :: rest) ρ ρ_out

theorem BindShrReleasesEnv.det {Ω_rem : State}
    {shrPairs : List (Unnamed × Loan × Ty)} {ρ ρ₀ ρ₁ : HLLCEnv}
    (h₀ : BindShrReleasesEnv Ω_rem shrPairs ρ ρ₀)
    (h₁ : BindShrReleasesEnv Ω_rem shrPairs ρ ρ₁) : ρ₀ = ρ₁ := by
  induction h₀ generalizing ρ₁ with
  | nil _ => cases h₁; rfl
  | cons hev₀ _ ih =>
    cases h₁ with
    | cons hev₁ g_rest =>
      cases hev₀.det hev₁; exact ih g_rest

theorem BindShrReleasesEnv.noTmpVars {Ω_rem : State}
    {shrPairs : List (Unnamed × Loan × Ty)} {ρ ρ_out : HLLCEnv}
    (h : BindShrReleasesEnv Ω_rem shrPairs ρ ρ_out) (hno : ρ.NoTmpVars) : ρ_out.NoTmpVars := by
  induction h with
  | nil _ => exact hno
  | cons _ _ ih => exact ih (HLLCEnv.noTmpVars_setOpt hno (anonVar_ne_tmpVar _) _)

/-- Evaluate the backward closure at `backVar absId` on `.lit .unit`, erase `backVar absId`,
and bind all `(u, σ, τ)` in `pairs` and `(u, ℓ, τ)` in `shrPairs`. -/
inductive ApplyReleaseAbsValsEnv (Ω_rem : State) (absId : AbsId) (ρ : HLLCEnv)
    (pairs : List (Unnamed × SymId × Ty)) (shrPairs : List (Unnamed × Loan × Ty)) :
    HLLCEnv → Prop where
  | mk {hv_out? : Option HLLC.Val} {ρ_out : HLLCEnv}
      (heval : EvalPureHLLC
        ((HLLC.Expr.app (.var (backVar absId)) (.val (.lit .unit))).substMany ρ) hv_out?)
      (hshr : BindShrReleasesEnv Ω_rem shrPairs
        (bindReleaseTupleEnv (ρ.erase (backVar absId)) pairs hv_out?) ρ_out) :
      ApplyReleaseAbsValsEnv Ω_rem absId ρ pairs shrPairs ρ_out

theorem ApplyReleaseAbsValsEnv.det {Ω_rem : State} {absId : AbsId} {ρ : HLLCEnv}
    {pairs : List (Unnamed × SymId × Ty)} {shrPairs : List (Unnamed × Loan × Ty)}
    {ρ₀ ρ₁ : HLLCEnv}
    (h₀ : ApplyReleaseAbsValsEnv Ω_rem absId ρ pairs shrPairs ρ₀)
    (h₁ : ApplyReleaseAbsValsEnv Ω_rem absId ρ pairs shrPairs ρ₁) : ρ₀ = ρ₁ := by
  cases h₀ with
  | mk hev₀ hshr₀ =>
    cases h₁ with
    | mk hev₁ hshr₁ =>
      cases hev₀.det hev₁; exact hshr₀.det hshr₁

theorem ApplyReleaseAbsValsEnv.noTmpVars {Ω_rem : State} {absId : AbsId} {ρ ρ_out : HLLCEnv}
    {pairs : List (Unnamed × SymId × Ty)} {shrPairs : List (Unnamed × Loan × Ty)}
    (h : ApplyReleaseAbsValsEnv Ω_rem absId ρ pairs shrPairs ρ_out) (hno : ρ.NoTmpVars) :
    ρ_out.NoTmpVars := by
  cases h with
  | mk _ hshr =>
    exact hshr.noTmpVars
      (HLLCEnv.noTmpVars_bindReleaseTupleEnv (HLLCEnv.noTmpVars_erase hno (backVar absId)) pairs _)

theorem lookup?_backVar_bindReleaseTupleEnv (ρ : HLLCEnv)
    (pairs : List (Unnamed × SymId × Ty)) (hv? : Option HLLC.Val) (a : AbsId) :
    (bindReleaseTupleEnv ρ pairs hv?).lookup? (backVar a) = ρ.lookup? (backVar a) := by
  induction pairs generalizing ρ hv? with
  | nil => rfl
  | cons p rest ih =>
    rcases p with ⟨u, σ, τ⟩
    have hstep (w : HLLC.Val) :
        (((ρ.set (symVar σ) w).set (anonVar u) w).lookup? (backVar a)) = ρ.lookup? (backVar a) := by
      simp [(anonVar_ne_backVar u a).symm, (symVar_ne_backVar σ a).symm]
    cases rest with
    | nil => exact hstep _
    | cons _ _ =>
      cases hv? with
      | some hv =>
        cases hv with
        | pair v₀ v_rest => exact (ih _ (some v_rest)).trans (hstep v₀)
        | _ => exact (ih _ none).trans (hstep _)
      | none => exact (ih _ none).trans (hstep _)

theorem sym_bound_bindReleaseTupleEnv {ρ : HLLCEnv}
    {pairs : List (Unnamed × SymId × Ty)} {hv? : Option HLLC.Val} {σ : SymId}
    (h : (∃ w, ρ.lookup? (symVar σ) = some w) ∨ (∃ u τ, (u, σ, τ) ∈ pairs)) :
    ∃ w', (bindReleaseTupleEnv ρ pairs hv?).lookup? (symVar σ) = some w' := by
  induction pairs generalizing ρ hv? with
  | nil =>
    rcases h with hb | ⟨_, _, hm⟩
    · exact hb
    · cases hm
  | cons p rest ih =>
    rcases p with ⟨u₀, σ₀, τ₀⟩
    have hstep (v₀ : HLLC.Val) :
        (∃ w, ((ρ.set (symVar σ₀) v₀).set (anonVar u₀) v₀).lookup? (symVar σ) = some w) ∨
        (∃ u τ, (u, σ, τ) ∈ rest) := by
      by_cases heq : symVar σ = symVar σ₀
      · exact .inl ⟨v₀, by simp [heq]⟩
      · rcases h with ⟨w, hw⟩ | ⟨u, τ, hm⟩
        · exact .inl ⟨w, by simp [(anonVar_ne_symVar u₀ σ).symm, heq, hw]⟩
        · rcases List.mem_cons.mp hm with hhd | htl
          · cases hhd; exact False.elim (heq rfl)
          · exact .inr ⟨u, τ, htl⟩
    cases rest with
    | nil =>
      rcases hstep (hv?.getD (defaultHLLCVal τ₀)) with hb | ⟨_, _, hm⟩
      · exact hb
      · cases hm
    | cons _ _ =>
      cases hv? with
      | some hv =>
        cases hv with
        | pair v₀ v_rest => exact ih (hstep v₀)
        | _ => exact ih (hstep _)
      | none => exact ih (hstep _)

theorem BindShrReleasesEnv.lookup?_symVar {Ω_rem : State}
    {shrPairs : List (Unnamed × Loan × Ty)} {ρ ρ_out : HLLCEnv}
    (h : BindShrReleasesEnv Ω_rem shrPairs ρ ρ_out) (σ : SymId) :
    ρ_out.lookup? (symVar σ) = ρ.lookup? (symVar σ) := by
  induction h with
  | nil _ => rfl
  | @cons u _ _ _ _ _ _ _ _ ih =>
    exact (ih).trans (HLLCEnv.lookup?_setOpt_of_ne _ (anonVar_ne_symVar u σ).symm _)

theorem BindShrReleasesEnv.lookup?_backVar {Ω_rem : State}
    {shrPairs : List (Unnamed × Loan × Ty)} {ρ ρ_out : HLLCEnv}
    (h : BindShrReleasesEnv Ω_rem shrPairs ρ ρ_out) (a : AbsId) :
    ρ_out.lookup? (backVar a) = ρ.lookup? (backVar a) := by
  induction h with
  | nil _ => rfl
  | @cons u _ _ _ _ _ _ _ _ ih =>
    exact (ih).trans (HLLCEnv.lookup?_setOpt_of_ne _ (anonVar_ne_backVar u a).symm _)

theorem ReleaseAbsValsHLLC.abs_eq {Ω Ω' : State} {vs : List Val}
    {pairs : List (Unnamed × SymId × Ty)} {shrPairs : List (Unnamed × Loan × Ty)}
    (h : ReleaseAbsValsHLLC Ω vs Ω' pairs shrPairs) : Ω'.abs = Ω.abs := by
  induction h with
  | nil _ => rfl
  | plain _ _ ih | sharedBorrow _ _ ih | mutBorrow _ _ _ _ _ _ ih => exact ih

theorem ReleaseAbsValsHLLC.containsSym_inv {Ω Ω' : State} {vs : List Val}
    {pairs : List (Unnamed × SymId × Ty)} {shrPairs : List (Unnamed × Loan × Ty)}
    (h : ReleaseAbsValsHLLC Ω vs Ω' pairs shrPairs) {σ : SymId} (hc : Ω'.containsSym σ) :
    Ω.containsSym σ ∨ (∃ u τ, (u, σ, τ) ∈ pairs) := by
  induction h with
  | nil _ => exact .inl hc
  | plain _ _ ih => exact ih hc
  | sharedBorrow _ _ ih =>
    rcases ih hc with hset | hp
    · rcases EnvState.containsSym_set hset with hbor | hΩ
      · simp [Val.containsSym] at hbor
      · exact .inl hΩ
    · exact .inr hp
  | @mutBorrow _ _ _ _ _ u σ₀ τ _ _ _ _ _ _ _ _ ih =>
    rcases ih hc with hset | ⟨u', τ', hm⟩
    · rcases EnvState.containsSym_set hset with hbor | hΩ
      · simp only [Val.containsSym, beq_iff_eq] at hbor
        subst hbor; exact .inr ⟨u, τ, .head _⟩
      · exact .inl hΩ
    · exact .inr ⟨u', τ', .tail _ hm⟩

/-- Single-step or multi-step reorganization on bundled `EnvState` (`ReorgEnv`),
updating both `S.Ω` and `S.ρ` in lockstep. -/
inductive ReorgEnv (m : SymMode) : EnvState → EnvState → Prop where
  | endMutBorrow {S : EnvState} {Ω₁ Ω' : State} {h_loan h_borrow : Hole} {ℓ : Loan} {τ : Ty}
      {v : Val} {ρ' : HLLCEnv}
      (hloan : S.lookup h_loan = some (.loanMut ℓ τ))
      (hbor : S.lookup h_borrow = some (.borrowMut ℓ v))
      (hnotInBor : h_borrow.insideBorrowedValue = Bool.false)
      (hnotInAbs : h_borrow.insideAbs = Bool.false)
      (hvalid : v.canEndMutBor = Bool.true)
      (hupd₁ : S.Ω.update h_borrow (.bot (.refMut 0 v.ty)) = some Ω₁)
      (hupd₂ : Ω₁.update h_loan v = some Ω')
      (happly : ApplyReorgEndMutEnv S.Ω Ω' h_loan h_borrow ℓ τ v S.ρ ρ')
      (hsize : v.sizeof = τ.sizeof := by rfl)
      (hplain_abs : h_loan.insideAbs = Bool.true → v.hasPlainTy τ = Bool.true := by decide)
      (huniq : h_loan.UniqueAbsIn S.Ω := by first | trivial | decide)
      (hty : EqUpToRegions (stateValTy S.Ω v) τ := by first | exact .refl _ | decide | assumption) :
      ReorgEnv m S (S.stepTo Ω' ρ')
  | endSharedReservedBorrow {S : EnvState} {Ω' : State} {h h_loan : Hole} {ℓ : Loan} {v v' : Val}
      (hlook : S.lookup h = some v)
      (hv : ∃ τ_b, v = .borrowShr ℓ τ_b ∨ v = .borrowRes ℓ τ_b)
      (hnotInBor : h.insideBorrowedValue = Bool.false)
      (hnotInAbs : h.insideAbs = Bool.false)
      (hloan : S.lookup h_loan = some (.loanShr ℓ v'))
      (hupd : S.Ω.update h (.bot v.ty) = some Ω') :
      ReorgEnv m S (S.stepTo Ω' S.ρ)
  | endSharedLoan {S : EnvState} {Ω' : State} {h : Hole} {ℓ : Loan} {v : Val}
      (hlook : S.lookup h = some (.loanShr ℓ v))
      (hnoBor : ¬ S.Ω.containsBorrowShrRes ℓ)
      (hupd : S.Ω.update h v = some Ω')
      (hfres_abs : h.insideAbs = Bool.true → Ω'.FreshLoan ℓ := by intro h; cases h)
      (huniq : h.UniqueAbsIn S.Ω := by first | trivial | decide) :
      ReorgEnv m S (S.stepTo Ω' S.ρ)
  | activateReserved {S : EnvState} {Ω₁ Ω₂ Ω₃ Ω' : State} {h_loan h_borrow : Hole}
      {ℓ : Loan} {τ τ_b : Ty} {v : Val} {ρ' : HLLCEnv}
      (hloan : S.lookup h_loan = some (.loanShr ℓ v))
      (hbor : S.lookup h_borrow = some (.borrowRes ℓ τ_b))
      (hloanNotAbs : h_loan.insideAbs = Bool.false)
      (hborNotAbs : h_borrow.insideAbs = Bool.false)
      (hvalid : v.canEndMutBor = Bool.true)
      (hnotInShr : h_loan.insideSharedValue = Bool.false)
      (hclear₁ : S.Ω.update h_borrow (.bot (.refMut 0 τ_b)) = some Ω₁)
      (hclear₂ : Ω₁.update h_loan v = some Ω₂)
      (hnoLoan : Ω₂.FreshLoan ℓ)
      (hupd₁ : S.Ω.update h_borrow (.borrowMut ℓ v) = some Ω₃)
      (hupd₂ : Ω₃.update h_loan (.loanMut ℓ τ) = some Ω')
      (href : RefreshHoleRootEnv Ω' h_borrow S.ρ ρ')
      (hsize : v.sizeof = τ.sizeof := by rfl)
      (hty : EqUpToRegions (stateValTy S.Ω v) τ := by first | exact .refl _ | decide | assumption) :
      ReorgEnv m S (S.stepTo Ω' ρ')
  | expandPair {S : EnvState} {Ω' : State} {h : Hole} {σ σ₀ σ₁ : SymId} {τ₀ τ₁ : Ty}
      {hv₀ hv₁ : HLLC.Val}
      (hm : m = .llbcPlus ∨ m = .llbcSharp)
      (hlook : S.lookup h = some (.sym σ (.pair τ₀ τ₁)))
      (hlook_ρ : S.ρ.lookup? (symVar σ) = some (.pair hv₀ hv₁))
      (hfresh₀ : S.FreshSym σ₀)
      (hfresh₁ : S.FreshSym σ₁)
      (hne : σ₀ ≠ σ₁)
      (hupd : S.Ω.update h (.pair (.sym σ₀ τ₀) (.sym σ₁ τ₁)) = some Ω')
      (huniq : h.UniqueAbsIn S.Ω := by first | trivial | decide) :
      ReorgEnv m S
        (S.stepTo Ω' ((S.ρ.set (symVar σ₀) hv₀).set (symVar σ₁) hv₁))
  | endAbstraction {S : EnvState} {Ω' : State} {A : RegionAbs}
      {pairs : List (Unnamed × SymId × Ty)} {shrPairs : List (Unnamed × Loan × Ty)} {ρ' : HLLCEnv}
      (hm : m = .llbcPlus ∨ m = .llbcSharp)
      (hA : S.findAbs? A.absId = some A)
      (hrel : ReleaseAbsValsHLLC (S.Ω.removeAbs A.absId) A.vals Ω' pairs shrPairs)
      (happly : ApplyReleaseAbsValsEnv (S.Ω.removeAbs A.absId) A.absId S.ρ pairs shrPairs ρ')
      (huniq : S.UniqueAbsAt A.absId := by first | trivial | decide) :
      ReorgEnv m S (S.stepTo Ω' ρ')
  | seq {S₀ S₁ S₂ : EnvState}
      (h₁ : ReorgEnv m S₀ S₁)
      (h₂ : ReorgEnv m S₁ S₂) :
      ReorgEnv m S₀ S₂
  | none {S : EnvState} :
      ReorgEnv m S S

theorem ReorgEnv.preserves_noTmpVars {m : SymMode} {S S' : EnvState}
    (h : ReorgEnv m S S') (hno : S.ρ.NoTmpVars) : S'.ρ.NoTmpVars := by
  induction h with
  | endMutBorrow _ _ _ _ _ _ _ happly _ _ _ _ => exact happly.noTmpVars hno
  | endSharedReservedBorrow _ _ _ _ _ _ | endSharedLoan _ _ _ _ _ => exact hno
  | activateReserved _ _ _ _ _ _ _ _ _ _ _ href _ _ => exact href.noTmpVars hno
  | expandPair _ _ _ _ _ _ _ _ =>
    exact HLLCEnv.noTmpVars_set (HLLCEnv.noTmpVars_set hno (symVar_ne_tmpVar _) _) (symVar_ne_tmpVar _) _
  | endAbstraction _ _ _ happly _ => exact happly.noTmpVars hno
  | seq _ _ ih₁ ih₂ => exact ih₂ (ih₁ hno)
  | none => exact hno

theorem ReorgEnv.preserves_rhoWF {m : SymMode} {S S' : EnvState}
    (h : ReorgEnv m S S') (hwf : S.RhoWF) : S'.RhoWF := by
  induction h with
  | endMutBorrow _ hbor _ _ _ hupd₁ hupd₂ happly _ _ _ _ =>
    refine { sym_bound := fun σ hnot => ?_, abs_bound := fun B hB => ?_,
             no_tmp := happly.noTmpVars hwf.no_tmp }
    · dsimp only [EnvState.stepTo] at hnot ⊢
      rw [happly.lookup?_symVar]
      rcases EnvState.containsSym_of_update hupd₂ (Classical.not_not.mp hnot) with hv | hΩ₁
      · exact hwf.sym_bound σ (fun hf => hf (EnvState.containsSym_of_lookup hbor (by simpa [Val.containsSym] using hv)))
      · rcases EnvState.containsSym_of_update hupd₁ hΩ₁ with hbot | hΩ
        · simp [Val.containsSym] at hbot
        · exact hwf.sym_bound σ (fun hf => hf hΩ)
    · dsimp only [EnvState.stepTo] at hB ⊢
      obtain ⟨A₁, hA₁, hid₁⟩ := EnvState.abs_of_update hupd₂ hB
      obtain ⟨A, hA, hid⟩ := EnvState.abs_of_update hupd₁ hA₁
      exact happly.abs_bound (hid₁.trans hid ▸ hwf.abs_bound A hA)
  | endSharedReservedBorrow _ _ _ _ _ hupd =>
    refine { sym_bound := fun σ hnot => ?_, abs_bound := fun B hB => ?_, no_tmp := hwf.no_tmp }
    · rcases EnvState.containsSym_of_update hupd (Classical.not_not.mp hnot) with hbot | hΩ
      · simp [Val.containsSym] at hbot
      · exact hwf.sym_bound σ (fun hf => hf hΩ)
    · obtain ⟨A, hA, hid⟩ := EnvState.abs_of_update hupd hB
      exact hid ▸ hwf.abs_bound A hA
  | endSharedLoan hlook _ hupd _ _ =>
    refine { sym_bound := fun σ hnot => ?_, abs_bound := fun B hB => ?_, no_tmp := hwf.no_tmp }
    · rcases EnvState.containsSym_of_update hupd (Classical.not_not.mp hnot) with hv | hΩ
      · exact hwf.sym_bound σ (fun hf => hf (EnvState.containsSym_of_lookup hlook (by simpa [Val.containsSym] using hv)))
      · exact hwf.sym_bound σ (fun hf => hf hΩ)
    · obtain ⟨A, hA, hid⟩ := EnvState.abs_of_update hupd hB
      exact hid ▸ hwf.abs_bound A hA
  | activateReserved hloan _ _ _ _ _ _ _ _ hupd₁ hupd₂ href _ _ =>
    refine { sym_bound := fun σ hnot => ?_, abs_bound := fun B hB => ?_,
             no_tmp := href.noTmpVars hwf.no_tmp }
    · dsimp only [EnvState.stepTo] at hnot ⊢
      rw [href.lookup?_symVar]
      rcases EnvState.containsSym_of_update hupd₂ (Classical.not_not.mp hnot) with hlm | hΩ₃
      · simp [Val.containsSym] at hlm
      · rcases EnvState.containsSym_of_update hupd₁ hΩ₃ with hbm | hΩ
        · exact hwf.sym_bound σ (fun hf => hf (EnvState.containsSym_of_lookup hloan (by simpa [Val.containsSym] using hbm)))
        · exact hwf.sym_bound σ (fun hf => hf hΩ)
    · dsimp only [EnvState.stepTo] at hB ⊢
      rw [href.lookup?_backVar]
      obtain ⟨A₃, hA₃, hid₃⟩ := EnvState.abs_of_update hupd₂ hB
      obtain ⟨A, hA, hid⟩ := EnvState.abs_of_update hupd₁ hA₃
      exact hid₃.trans hid ▸ hwf.abs_bound A hA
  | @expandPair S₀ _ _ σ σ₀ σ₁ τ₀ τ₁ _ _ _ _ _ _ _ _ hupd _ =>
    refine { sym_bound := fun σ' hnot => ?_, abs_bound := fun B hB => ?_,
             no_tmp := HLLCEnv.noTmpVars_set (HLLCEnv.noTmpVars_set hwf.no_tmp (symVar_ne_tmpVar _) _) (symVar_ne_tmpVar _) _ }
    · dsimp only [EnvState.stepTo] at hnot ⊢
      by_cases heq₁ : symVar σ' = symVar σ₁
      · exact ⟨_, by simp only [HLLCEnv.lookup?_set, heq₁, ↓reduceIte]; rfl⟩
      · by_cases heq₀ : symVar σ' = symVar σ₀
        · rw [heq₀] at heq₁ ⊢
          exact ⟨_, by simp only [HLLCEnv.lookup?_set, heq₁, ↓reduceIte]; rfl⟩
        · rcases EnvState.containsSym_of_update hupd (Classical.not_not.mp hnot) with hp | hΩ
          · simp only [Val.containsSym, Bool.or_eq_true, beq_iff_eq] at hp
            rcases hp with rfl | rfl
            · exact False.elim (heq₀ rfl)
            · exact False.elim (heq₁ rfl)
          · obtain ⟨w, hw⟩ := hwf.sym_bound σ' (fun hf => hf hΩ)
            exact ⟨w, by simp [heq₁, heq₀, hw]⟩
    · dsimp only [EnvState.stepTo] at hB ⊢
      simp only [HLLCEnv.lookup?_set, (symVar_ne_backVar σ₁ B.absId).symm,
        (symVar_ne_backVar σ₀ B.absId).symm, ↓reduceIte]
      obtain ⟨A, hA, hid⟩ := EnvState.abs_of_update hupd hB
      exact hid ▸ hwf.abs_bound A hA
  | @endAbstraction S₀ _ A _ _ _ _ _ hrel happly _ =>
    cases happly with
    | mk _ hshr =>
      refine { sym_bound := fun σ hnot => ?_, abs_bound := fun B hB => ?_,
               no_tmp := hshr.noTmpVars (HLLCEnv.noTmpVars_bindReleaseTupleEnv
                 (HLLCEnv.noTmpVars_erase hwf.no_tmp (backVar A.absId)) _ _) }
      · dsimp only [EnvState.stepTo] at hnot ⊢
        rw [hshr.lookup?_symVar]
        apply sym_bound_bindReleaseTupleEnv
        rcases hrel.containsSym_inv (Classical.not_not.mp hnot) with hrem | hp
        · obtain ⟨w, hw⟩ := hwf.sym_bound σ (fun hf => hf (EnvState.containsSym_removeAbs hrem))
          exact .inl ⟨w, by simp [symVar_ne_backVar σ A.absId, hw]⟩
        · exact .inr hp
      · dsimp only [EnvState.stepTo] at hB ⊢
        rw [hrel.abs_eq] at hB
        simp only [State.removeAbs, List.mem_filter, bne_iff_ne] at hB
        have hne : backVar B.absId ≠ backVar A.absId := fun heq => hB.2 (backVar_inj.mp heq)
        rw [hshr.lookup?_backVar, lookup?_backVar_bindReleaseTupleEnv]
        simp only [HLLCEnv.lookup?_erase, hne, ↓reduceIte]
        exact hwf.abs_bound B hB.1
  | seq _ _ ih₁ ih₂ => exact ih₂ (ih₁ hwf)
  | none => exact hwf

/-- Reflexive-transitive reorganization on bundled `EnvState`s. -/
inductive ReorgStarEnv (m : SymMode) : EnvState → EnvState → Prop where
  | refl (S : EnvState) :
      ReorgStarEnv m S S
  | step {S₀ S₁ S₂ : EnvState}
      (hhead : ReorgEnv m S₀ S₁)
      (htail : ReorgStarEnv m S₁ S₂) :
      ReorgStarEnv m S₀ S₂

theorem ReorgStarEnv.preserves_rhoWF {m : SymMode} {S S' : EnvState}
    (h : ReorgStarEnv m S S') (hwf : S.RhoWF) : S'.RhoWF := by
  induction h with
  | refl _ => exact hwf
  | step hhead _ ih => exact ih (hhead.preserves_rhoWF hwf)

theorem ReorgStarEnv.trans {m : SymMode} {S₀ S₁ S₂ : EnvState}
    (h₁ : ReorgStarEnv m S₀ S₁) (h₂ : ReorgStarEnv m S₁ S₂) :
    ReorgStarEnv m S₀ S₂ := by
  induction h₁ with
  | refl _ => exact h₂
  | step hhead _ ih => exact .step hhead (ih h₂)

/-- Variable initialization on bundled `EnvState`s (`E-PushStack`). -/
inductive InitVarsEnv : EnvState → List (Var × Ty) → EnvState → Prop where
  | nil (S : EnvState) :
      InitVarsEnv S [] S
  | cons {S S' : EnvState} {x : Var} {τ : Ty} {xs : List (Var × Ty)}
      (hfresh : S (.var x) = none)
      (hrest : InitVarsEnv (S.set (.var x) (.bot τ)) xs S') :
      InitVarsEnv S ((x, τ) :: xs) S'

theorem EnvState.RhoWF.set_bot {S : EnvState} (hwf : S.RhoWF) (id : Ident) (τ : Ty) :
    (S.set id (.bot τ)).RhoWF where
  sym_bound σ hnot := by
    apply hwf.sym_bound σ
    intro hf
    apply hnot
    rintro (⟨id', w, hget, hcon⟩ | hA)
    · change (S.Ω.set id (.bot τ)) id' = some w at hget
      by_cases heq : id' = id
      · subst heq; rw [State.set_self] at hget; injection hget with hw; subst hw; cases hcon
      · rw [State.set_ne _ _ heq] at hget; exact hf (Or.inl ⟨id', w, hget, hcon⟩)
    · exact hf (Or.inr hA)
  abs_bound A hA := hwf.abs_bound A hA
  no_tmp := hwf.no_tmp

theorem InitVarsEnv.preserves_noTmpVars {S S' : EnvState} {vars : List (Var × Ty)}
    (h : InitVarsEnv S vars S') (hno : S.ρ.NoTmpVars) : S'.ρ.NoTmpVars := by
  induction h with
  | nil _ => exact hno
  | cons _ _ ih => exact ih hno

theorem InitVarsEnv.preserves_rhoWF {S S' : EnvState} {vars : List (Var × Ty)}
    (h : InitVarsEnv S vars S') (hwf : S.RhoWF) : S'.RhoWF := by
  induction h with
  | nil _ => exact hwf
  | cons _ _ ih => exact ih (hwf.set_bot _ _)

theorem CopyValEnv.noTmpVars {m : SymMode} {S : EnvState} {v v' : Val} {ρ' : HLLCEnv}
    (h : CopyValEnv m S v v' ρ') (hno : S.ρ.NoTmpVars) : ρ'.NoTmpVars := by
  induction h with
  | scalar _ _ | sharedBorrow _ _ _ => exact hno
  | sharedLoan _ ih | sumLeft _ ih | sumRight _ ih => exact ih hno
  | pair _ _ _ ih₀ ih₁ => exact ih₁ (ih₀ hno)
  | sym _ _ _ => exact HLLCEnv.noTmpVars_set hno (symVar_ne_tmpVar _) _

theorem EvalOpEnv.preserves_noTmpVars {m : SymMode} {S S' : EnvState} {op : Operand} {v : Val}
    (h : EvalOpEnv m S op v S') (hno : S.ρ.NoTmpVars) : S'.ρ.NoTmpVars := by
  induction h with
  | move _ _ _ _ _ | const _ => exact hno
  | copy _ hcopy => exact hcopy.noTmpVars hno
  | sumLeft _ ih | sumRight _ ih => exact ih hno
  | pair _ _ _ ih₀ ih₁ => exact ih₁ (ih₀ hno)

theorem EvalRvalEnv.preserves_noTmpVars {m : SymMode} {S S' : EnvState} {rv : Rval} {v : Val}
    (h : EvalRvalEnv m S rv v S') (hno : S.ρ.NoTmpVars) : S'.ρ.NoTmpVars := by
  cases h with
  | op heval | unOpNeg heval | unOpNot heval => exact heval.preserves_noTmpVars hno
  | mutBorrow _ _ _ _ _ _ _ | sharedBorrow _ _ _ _ _ _ | reservedBorrow _ _ _ _ _ => exact hno
  | binOpAdd h₀ h₁ | binOpSub h₀ h₁ | binOpMul h₀ h₁ | binOpLe h₀ h₁ | binOpEq h₀ h₁ =>
    exact h₁.preserves_noTmpVars (h₀.preserves_noTmpVars hno)
  | unOpNegSym _ heval _ | unOpNotSym _ heval _ =>
    exact HLLCEnv.noTmpVars_set (heval.preserves_noTmpVars hno) (symVar_ne_tmpVar _) _
  | binOpArithSym _ _ h₀ h₁ _ _ _ _ _ _ | binOpCmpSym _ _ h₀ h₁ _ _ _ _ _ _ =>
    exact HLLCEnv.noTmpVars_set
      (h₁.preserves_noTmpVars (h₀.preserves_noTmpVars hno)) (symVar_ne_tmpVar _) _

theorem EnvState.RhoWF.of_update {S : EnvState} {Ω' : State} {h : Hole} {w : Val}
    (hwf : S.RhoWF) (hupd : S.Ω.update h w = some Ω')
    (hw : ∀ σ, w.containsSym σ = Bool.true → ∃ hv, S.ρ.lookup? (symVar σ) = some hv) :
    (S.stepTo Ω' S.ρ).RhoWF where
  sym_bound σ hnot := by
    rcases EnvState.containsSym_of_update hupd (Classical.not_not.mp hnot) with hws | hΩ
    · exact hw σ hws
    · exact hwf.sym_bound σ (fun hf => hf hΩ)
  abs_bound B hB := by
    obtain ⟨A, hA, hid⟩ := EnvState.abs_of_update hupd hB
    exact hid ▸ hwf.abs_bound A hA
  no_tmp := hwf.no_tmp

theorem EnvState.RhoWF.set_symVar {S : EnvState} (hwf : S.RhoWF) (σ' : SymId) (hv : HLLC.Val) :
    (S.stepTo S.Ω (S.ρ.set (symVar σ') hv)).RhoWF where
  sym_bound σ hnot := by
    by_cases heq : symVar σ = symVar σ'
    · exact ⟨hv, by simp [heq]⟩
    · obtain ⟨w, hw⟩ := hwf.sym_bound σ hnot
      exact ⟨w, by simp [heq, hw]⟩
  abs_bound A hA := by
    obtain ⟨x, body, hb⟩ := hwf.abs_bound A hA
    exact ⟨x, body, by simp [(symVar_ne_backVar σ' A.absId).symm, hb]⟩
  no_tmp := HLLCEnv.noTmpVars_set hwf.no_tmp (symVar_ne_tmpVar σ') hv

theorem CopyValEnv.sym_bound_and_lookup {m : SymMode} {S : EnvState} {v v' : Val} {ρ' : HLLCEnv}
    (h : CopyValEnv m S v v' ρ') :
    (∀ σ, (∃ hv, S.ρ.lookup? (symVar σ) = some hv) → (∃ hv', ρ'.lookup? (symVar σ) = some hv')) ∧
    (∀ a, ρ'.lookup? (backVar a) = S.ρ.lookup? (backVar a)) ∧
    (∀ σ, v'.containsSym σ = Bool.true → ∃ hv, ρ'.lookup? (symVar σ) = some hv) := by
  induction h with
  | scalar _ _ | sharedBorrow _ _ _ =>
    exact ⟨fun _ h => h, fun _ => rfl, fun _ hc => by simp [Val.containsSym] at hc⟩
  | sharedLoan _ ih => exact ih
  | sumLeft _ ih | sumRight _ ih =>
    exact ⟨ih.1, ih.2.1, fun σ hc => ih.2.2 σ (by simpa [Val.containsSym] using hc)⟩
  | pair _ _ _ ih₀ ih₁ =>
    refine ⟨fun σ h => ih₁.1 σ (ih₀.1 σ h), fun a => (ih₁.2.1 a).trans (ih₀.2.1 a), fun σ hc => ?_⟩
    simp only [Val.containsSym, Bool.or_eq_true] at hc
    rcases hc with hc₀ | hc₁
    · exact ih₁.1 σ (ih₀.2.2 σ hc₀)
    · exact ih₁.2.2 σ hc₁
  | @sym _ _ σ' _ _ _ _ _ =>
    refine ⟨fun σ₁ ⟨hv₁, hlook⟩ => ?_, fun a => by simp [(symVar_ne_backVar σ' a).symm], fun σ₁ hc => ?_⟩
    · by_cases heq : symVar σ₁ = symVar σ'
      · exact ⟨_, by simp only [HLLCEnv.lookup?_set, heq, ↓reduceIte]; rfl⟩
      · exact ⟨hv₁, by simp [heq, hlook]⟩
    · simp only [Val.containsSym, beq_iff_eq] at hc; subst hc
      exact ⟨_, by simp only [HLLCEnv.lookup?_set, ↓reduceIte]; rfl⟩

theorem EvalOpEnv.preserves_rhoWF_and_sym_bound {m : SymMode} {S S' : EnvState} {op : Operand} {v : Val}
    (h : EvalOpEnv m S op v S') (hwf : S.RhoWF) :
    S'.RhoWF ∧
    (∀ σ, (∃ hv, S.ρ.lookup? (symVar σ) = some hv) → (∃ hv', S'.ρ.lookup? (symVar σ) = some hv')) ∧
    (∀ σ, v.containsSym σ = Bool.true → ∃ hv, S'.ρ.lookup? (symVar σ) = some hv) := by
  induction h with
  | move _ hlook _ hupd _ =>
    refine ⟨hwf.of_update hupd (fun _ hc => by simp [Val.containsSym] at hc), fun _ h => h,
      fun σ hc => hwf.sym_bound σ (fun hf => hf (EnvState.containsSym_of_lookup hlook hc))⟩
  | copy _ hcopy =>
    obtain ⟨hmon, hback, hsym⟩ := hcopy.sym_bound_and_lookup
    refine ⟨{ sym_bound := fun σ hnot => hmon σ (hwf.sym_bound σ hnot)
              abs_bound := fun A hA => by dsimp only [EnvState.stepTo]; rw [hback]; exact hwf.abs_bound A hA
              no_tmp := hcopy.noTmpVars hwf.no_tmp }, hmon, hsym⟩
  | const _ =>
    exact ⟨hwf, fun _ h => h, fun _ hc => by simp [Val.containsSym] at hc⟩
  | sumLeft _ ih | sumRight _ ih =>
    obtain ⟨hwf', hmon, hsym⟩ := ih hwf
    exact ⟨hwf', hmon, fun σ hc => hsym σ (by simpa [Val.containsSym] using hc)⟩
  | pair _ _ _ ih₀ ih₁ =>
    obtain ⟨hwf₁, hmon₀, hsym₀⟩ := ih₀ hwf
    obtain ⟨hwf₂, hmon₁, hsym₁⟩ := ih₁ hwf₁
    refine ⟨hwf₂, fun σ h => hmon₁ σ (hmon₀ σ h), fun σ hc => ?_⟩
    simp only [Val.containsSym, Bool.or_eq_true] at hc
    rcases hc with hc₀ | hc₁
    · exact hmon₁ σ (hsym₀ σ hc₀)
    · exact hsym₁ σ hc₁

theorem EvalOpEnv.preserves_rhoWF {m : SymMode} {S S' : EnvState} {op : Operand} {v : Val}
    (h : EvalOpEnv m S op v S') (hwf : S.RhoWF) : S'.RhoWF :=
  (h.preserves_rhoWF_and_sym_bound hwf).1

theorem EvalRvalEnv.preserves_rhoWF_and_sym_bound {m : SymMode} {S S' : EnvState} {rv : Rval} {v : Val}
    (h : EvalRvalEnv m S rv v S') (hwf : S.RhoWF) :
    S'.RhoWF ∧ (∀ σ, v.containsSym σ = Bool.true → ∃ hv, S'.ρ.lookup? (symVar σ) = some hv) := by
  cases h with
  | op heval =>
    obtain ⟨hwf', _, hsym⟩ := heval.preserves_rhoWF_and_sym_bound hwf
    exact ⟨hwf', hsym⟩
  | mutBorrow _ hlook _ _ hupd _ _ =>
    refine ⟨hwf.of_update hupd (fun _ hc => by simp [Val.containsSym] at hc), fun σ hc => ?_⟩
    exact hwf.sym_bound σ (fun hf => hf (EnvState.containsSym_of_lookup hlook (by simpa [Val.containsSym] using hc)))
  | sharedBorrow _ hlook _ hloan hupd _ | reservedBorrow _ hlook _ hloan hupd =>
    refine ⟨hwf.of_update hupd (fun σ hc => ?_), fun _ hc => by simp [Val.containsSym] at hc⟩
    rcases hloan with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩
    · exact hwf.sym_bound σ (fun hf => hf (EnvState.containsSym_of_lookup hlook hc))
    · exact hwf.sym_bound σ (fun hf => hf (EnvState.containsSym_of_lookup hlook (by simpa [Val.containsSym] using hc)))
  | unOpNeg heval | unOpNot heval =>
    exact ⟨heval.preserves_rhoWF hwf, fun _ hc => by simp [Val.containsSym] at hc⟩
  | binOpAdd h₀ h₁ | binOpSub h₀ h₁ | binOpMul h₀ h₁ | binOpLe h₀ h₁ | binOpEq h₀ h₁ =>
    exact ⟨h₁.preserves_rhoWF (h₀.preserves_rhoWF hwf), fun _ hc => by simp [Val.containsSym] at hc⟩
  | unOpNegSym _ heval _ | unOpNotSym _ heval _ =>
    refine ⟨(heval.preserves_rhoWF hwf).set_symVar _ _, fun σ hc => ?_⟩
    simp only [Val.containsSym, beq_iff_eq] at hc; subst hc
    exact ⟨_, by dsimp only [EnvState.stepTo]; simp only [HLLCEnv.lookup?_set, ↓reduceIte]; rfl⟩
  | binOpArithSym _ _ h₀ h₁ _ _ _ _ _ _ | binOpCmpSym _ _ h₀ h₁ _ _ _ _ _ _ =>
    refine ⟨(h₁.preserves_rhoWF (h₀.preserves_rhoWF hwf)).set_symVar _ _, fun σ hc => ?_⟩
    simp only [Val.containsSym, beq_iff_eq] at hc; subst hc
    exact ⟨_, by dsimp only [EnvState.stepTo]; simp only [HLLCEnv.lookup?_set, ↓reduceIte]; rfl⟩

theorem EvalRvalEnv.preserves_rhoWF {m : SymMode} {S S' : EnvState} {rv : Rval} {v : Val}
    (h : EvalRvalEnv m S rv v S') (hwf : S.RhoWF) : S'.RhoWF :=
  (h.preserves_rhoWF_and_sym_bound hwf).1

/-- Argument passing on bundled `EnvState`s (`E-Step-Call`). -/
inductive PassArgsEnv (m : SymMode) : EnvState → List (Var × Ty) → List Operand → EnvState → Prop where
  | nil (S : EnvState) :
      PassArgsEnv m S [] [] S
  | cons {S₀ S₁ S₂ : EnvState} {x : Var} {τ : Ty} {xs : List (Var × Ty)}
      {op : Operand} {ops : List Operand} {v : Val} {hv? : Option HLLC.Val}
      (hop : EvalOpEnv m S₀ op v S₁)
      (heval : EvalVal S₁.Ω S₁.ρ v hv?)
      (hfresh : S₁ (.var x) = none)
      (hrest : PassArgsEnv m
        (S₁.stepTo (S₁.Ω.set (.var x) v) (S₁.ρ.setOpt (progVar x) hv?))
        xs ops S₂)
      (hsize : v.sizeof = τ.sizeof := by rfl)
      (hdisj : ∀ op' ∈ ops, op'.mentionsVar x = Bool.false := by decide) :
      PassArgsEnv m S₀ ((x, τ) :: xs) (op :: ops) S₂

theorem PassArgsEnv.preserves_noTmpVars {m : SymMode} {S₀ S₂ : EnvState}
    {params : List (Var × Ty)} {args : List Operand}
    (h : PassArgsEnv m S₀ params args S₂) (hno : S₀.ρ.NoTmpVars) : S₂.ρ.NoTmpVars := by
  induction h with
  | nil _ => exact hno
  | cons hop _ _ _ _ _ ih =>
    exact ih (HLLCEnv.noTmpVars_setOpt (hop.preserves_noTmpVars hno) (progVar_ne_tmpVar _) _)

theorem PassArgsEnv.preserves_rhoWF {m : SymMode} {S₀ S₂ : EnvState}
    {params : List (Var × Ty)} {args : List Operand}
    (h : PassArgsEnv m S₀ params args S₂) (hwf : S₀.RhoWF) : S₂.RhoWF := by
  induction h with
  | nil _ => exact hwf
  | @cons _ S₁ _ x _ _ _ _ v hv? hop _ _ _ _ _ ih =>
    obtain ⟨hwf₁, _, hsym⟩ := hop.preserves_rhoWF_and_sym_bound hwf
    refine ih { sym_bound := fun σ hnot => ?_, abs_bound := fun A hA => ?_,
                no_tmp := HLLCEnv.noTmpVars_setOpt hwf₁.no_tmp (progVar_ne_tmpVar x) hv? }
    · dsimp only [EnvState.stepTo] at hnot ⊢
      rw [HLLCEnv.lookup?_setOpt_of_ne _ (progVar_ne_symVar x σ).symm]
      rcases EnvState.containsSym_set (Classical.not_not.mp hnot) with hv | hΩ₁
      · exact hsym σ hv
      · exact hwf₁.sym_bound σ (fun hf => hf hΩ₁)
    · dsimp only [EnvState.stepTo] at hA ⊢
      rw [HLLCEnv.lookup?_setOpt_of_ne _ (progVar_ne_backVar x A.absId).symm]
      exact hwf₁.abs_bound A hA

/-- Dropping local variables on bundled `EnvState`s (`E-PopStack`). -/
inductive DropVarsEnv (m : SymMode) : EnvState → List (Var × Ty) → EnvState → Prop where
  | nil (S : EnvState) :
      DropVarsEnv m S [] S
  | cons {S₀ S₂ : EnvState} {Ω₁ : State} {x : Var} {τ : Ty} {xs : List (Var × Ty)}
      {h : Hole} {v_p : Val} {u : Unnamed} {hv_p? : Option HLLC.Val}
      (hres : ResolvePlace S₀.Ω .mut (.var x τ) h)
      (hlook : S₀.lookup h = some v_p)
      (hoverwrite : v_p.canOverwriteInAssign = Bool.true)
      (hupd : S₀.Ω.update h (.bot τ) = some Ω₁)
      (hfresh : Ω₁ (.unnamed u) = none)
      (heval : EvalHoleOrVal S₀.Ω S₀.ρ h v_p hv_p?)
      (hrest : DropVarsEnv m
        (S₀.stepTo ((Ω₁.set (.unnamed u) v_p).erase (.var x))
          ((S₀.ρ.setOpt (anonVar u) hv_p?).erase (progVar x)))
        xs S₂)
      (hsize_p : v_p.sizeof = τ.sizeof := by rfl) :
      DropVarsEnv m S₀ ((x, τ) :: xs) S₂

theorem DropVarsEnv.preserves_noTmpVars {m : SymMode} {S S' : EnvState} {vars : List (Var × Ty)}
    (h : DropVarsEnv m S vars S') (hno : S.ρ.NoTmpVars) : S'.ρ.NoTmpVars := by
  induction h with
  | nil _ => exact hno
  | cons _ _ _ _ _ _ _ _ ih =>
    exact ih (HLLCEnv.noTmpVars_erase (HLLCEnv.noTmpVars_setOpt hno (anonVar_ne_tmpVar _) _) _)

theorem DropVarsEnv.preserves_rhoWF {m : SymMode} {S S' : EnvState} {vars : List (Var × Ty)}
    (h : DropVarsEnv m S vars S') (hwf : S.RhoWF) : S'.RhoWF := by
  induction h with
  | nil _ => exact hwf
  | @cons S₀ _ Ω₁ x τ _ _ v_p u hv_p? _ hlook _ hupd _ _ _ _ ih =>
    refine ih { sym_bound := fun σ hnot => ?_, abs_bound := fun B hB => ?_,
                no_tmp := HLLCEnv.noTmpVars_erase
                  (HLLCEnv.noTmpVars_setOpt hwf.no_tmp (anonVar_ne_tmpVar u) hv_p?) (progVar x) }
    · dsimp only [EnvState.stepTo] at hnot ⊢
      simp only [HLLCEnv.lookup?_erase, (progVar_ne_symVar x σ).symm, ↓reduceIte,
        HLLCEnv.lookup?_setOpt_of_ne _ (anonVar_ne_symVar u σ).symm]
      rcases EnvState.containsSym_set (EnvState.containsSym_erase (Classical.not_not.mp hnot)) with hvp | hΩ₁
      · exact hwf.sym_bound σ (fun hf => hf (EnvState.containsSym_of_lookup hlook hvp))
      · rcases EnvState.containsSym_of_update hupd hΩ₁ with hbot | hΩ₀
        · simp [Val.containsSym] at hbot
        · exact hwf.sym_bound σ (fun hf => hf hΩ₀)
    · dsimp only [EnvState.stepTo] at hB ⊢
      simp only [HLLCEnv.lookup?_erase, (progVar_ne_backVar x B.absId).symm, ↓reduceIte,
        HLLCEnv.lookup?_setOpt_of_ne _ (anonVar_ne_backVar u B.absId).symm]
      obtain ⟨A, hA, hid⟩ := EnvState.abs_of_update hupd hB
      exact hid ▸ hwf.abs_bound A hA

/-- Relational update of `ρ` when overwriting `v_p` at place `p` (resolved to hole `h`,
saved into `.unnamed u`) resulting in `Ω_upd`, matching `applyAssignHLLC`:
- When `v_p.isBot = Bool.true`, leaves `anonVar u` untouched and refreshes `.var p.rootVar`.
- When `v_p.isBot = Bool.false`, evaluates `v_p` via `EvalHoleOrVal Ω_prev ρ h v_p hv_p?`,
  binds `anonVar u`, and refreshes `.var p.rootVar` in `Ω_upd.set (.unnamed u) v_p`. -/
inductive ApplyAssignWriteEnv (Ω_prev Ω_upd : State) (p : Place) (h : Hole) (v_p : Val) (u : Unnamed)
    (ρ : HLLCEnv) : HLLCEnv → Prop where
  | isBot {ρ' : HLLCEnv}
      (hbot : v_p.isBot = Bool.true)
      (href : RefreshIdentEnv (Ω_upd.set (.unnamed u) v_p) (.var p.rootVar) ρ ρ') :
      ApplyAssignWriteEnv Ω_prev Ω_upd p h v_p u ρ ρ'
  | notBot {hv_p? : Option HLLC.Val} {ρ' : HLLCEnv}
      (hnotBot : v_p.isBot = Bool.false)
      (heval : EvalHoleOrVal Ω_prev ρ h v_p hv_p?)
      (href : RefreshIdentEnv (Ω_upd.set (.unnamed u) v_p) (.var p.rootVar) (ρ.setOpt (anonVar u) hv_p?) ρ') :
      ApplyAssignWriteEnv Ω_prev Ω_upd p h v_p u ρ ρ'

theorem ApplyAssignWriteEnv.det {Ω_prev Ω_upd : State} {p : Place} {h : Hole} {v_p : Val} {u : Unnamed}
    {ρ ρ₀ ρ₁ : HLLCEnv}
    (h₀ : ApplyAssignWriteEnv Ω_prev Ω_upd p h v_p u ρ ρ₀)
    (h₁ : ApplyAssignWriteEnv Ω_prev Ω_upd p h v_p u ρ ρ₁) :
    ρ₀ = ρ₁ := by
  cases h₀ with
  | isBot hbot₀ href₀ =>
    cases h₁ with
    | isBot _ href₁ => exact href₀.det href₁
    | notBot hnotBot₁ _ _ => rw [hbot₀] at hnotBot₁; cases hnotBot₁
  | notBot hnotBot₀ heval₀ href₀ =>
    cases h₁ with
    | isBot hbot₁ _ => rw [hnotBot₀] at hbot₁; cases hbot₁
    | notBot _ heval₁ href₁ =>
      cases heval₀.det heval₁
      exact href₀.det href₁

theorem ApplyAssignWriteEnv.noTmpVars {Ω_prev Ω_upd : State} {p : Place} {h : Hole}
    {v_p : Val} {u : Unnamed} {ρ ρ' : HLLCEnv}
    (hw : ApplyAssignWriteEnv Ω_prev Ω_upd p h v_p u ρ ρ') (hno : ρ.NoTmpVars) :
    ρ'.NoTmpVars := by
  cases hw with
  | isBot _ href => exact href.noTmpVars hno
  | notBot _ _ href =>
    exact href.noTmpVars (HLLCEnv.noTmpVars_setOpt hno (anonVar_ne_tmpVar u) _)

theorem ApplyAssignWriteEnv.lookup?_symVar {Ω_prev Ω_upd : State} {p : Place} {h : Hole}
    {v_p : Val} {u : Unnamed} {ρ ρ' : HLLCEnv}
    (hw : ApplyAssignWriteEnv Ω_prev Ω_upd p h v_p u ρ ρ') (σ : SymId) :
    ρ'.lookup? (symVar σ) = ρ.lookup? (symVar σ) := by
  cases hw with
  | isBot _ href => exact href.lookup?_symVar σ
  | notBot _ _ href =>
    rw [href.lookup?_symVar σ]
    exact HLLCEnv.lookup?_setOpt_of_ne ρ (anonVar_ne_symVar u σ).symm _

theorem ApplyAssignWriteEnv.lookup?_backVar {Ω_prev Ω_upd : State} {p : Place} {h : Hole}
    {v_p : Val} {u : Unnamed} {ρ ρ' : HLLCEnv}
    (hw : ApplyAssignWriteEnv Ω_prev Ω_upd p h v_p u ρ ρ') (a : AbsId) :
    ρ'.lookup? (backVar a) = ρ.lookup? (backVar a) := by
  cases hw with
  | isBot _ href => exact href.lookup?_backVar a
  | notBot _ _ href =>
    rw [href.lookup?_backVar a]
    exact HLLCEnv.lookup?_setOpt_of_ne ρ (anonVar_ne_backVar u a).symm _

theorem ApplyAssignWriteEnv.rhoWF {Ω_prev Ω_upd : State} {p : Place} {h : Hole}
    {v v_p : Val} {u : Unnamed} {ρ ρ' : HLLCEnv}
    (hw : ApplyAssignWriteEnv Ω_prev Ω_upd p h v_p u ρ ρ')
    (hwf : EnvState.RhoWF { Ω := Ω_prev, ρ := ρ })
    (hlook : Ω_prev.lookup h = some v_p)
    (hupd : Ω_prev.update h v = some Ω_upd)
    (hsym : ∀ σ, v.containsSym σ = Bool.true → ∃ hv, ρ.lookup? (symVar σ) = some hv) :
    EnvState.RhoWF { Ω := Ω_upd.set (.unnamed u) v_p, ρ := ρ' } := by
  refine { sym_bound := fun σ hnot => ?_, abs_bound := fun B hB => ?_,
           no_tmp := hw.noTmpVars hwf.no_tmp }
  · rw [hw.lookup?_symVar σ]
    rcases EnvState.containsSym_set (Classical.not_not.mp hnot) with hvp | hΩ_upd
    · exact hwf.sym_bound σ (fun hf => hf (EnvState.containsSym_of_lookup hlook hvp))
    · rcases EnvState.containsSym_of_update hupd hΩ_upd with hv | hΩ_prev
      · exact hsym σ hv
      · exact hwf.sym_bound σ (fun hf => hf hΩ_prev)
  · rw [hw.lookup?_backVar B.absId]
    obtain ⟨A, hA, hid⟩ := EnvState.abs_of_update hupd hB
    exact hid ▸ hwf.abs_bound A hA

/-- Popping return value on bundled `EnvState`s (`E-PopStack` + `E-Step-Call`). -/
inductive PopReturnEnv (m : SymMode) : EnvState → Var → Ty → Place → EnvState → Prop where
  | mk {S₀ S₁ : EnvState} {Ω₂ : State} {retVar : Var} {retTy : Ty} {dest : Place}
      {h : Hole} {v_ret v_p : Val} {u : Unnamed} {ρ' : HLLCEnv}
      (hmove : EvalOpEnv m S₀ (.move (.var retVar retTy)) v_ret S₁)
      (hres : ResolvePlace (S₁.Ω.erase (.var retVar)) .mut dest h)
      (hlook : (S₁.Ω.erase (.var retVar)).lookup h = some v_p)
      (hoverwrite : v_p.canOverwriteInAssign = Bool.true)
      (hupd : (S₁.Ω.erase (.var retVar)).update h v_ret = some Ω₂)
      (hfresh : Ω₂ (.unnamed u) = none)
      (hwrite : ApplyAssignWriteEnv (S₁.Ω.erase (.var retVar)) Ω₂ dest h v_p u
        (S₁.ρ.erase (progVar retVar)) ρ')
      (hsize_p : v_p.sizeof = dest.ty.sizeof := by rfl)
      (hsize_v : v_ret.sizeof = dest.ty.sizeof := by rfl)
      (hty_bor : h.insideBorrowedValue = Bool.true → EqUpToRegions v_ret.ty v_p.ty := by
        intro _; first | exact .refl _ | decide | assumption) :
      PopReturnEnv m S₀ retVar retTy dest (S₁.stepTo (Ω₂.set (.unnamed u) v_p) ρ')

theorem PopReturnEnv.preserves_noTmpVars {m : SymMode} {S₀ S' : EnvState}
    {retVar : Var} {retTy : Ty} {dest : Place}
    (h : PopReturnEnv m S₀ retVar retTy dest S') (hno : S₀.ρ.NoTmpVars) : S'.ρ.NoTmpVars := by
  cases h with
  | mk hmove _ _ _ _ _ hwrite _ _ _ =>
    exact hwrite.noTmpVars (HLLCEnv.noTmpVars_erase (hmove.preserves_noTmpVars hno) _)

theorem PopReturnEnv.preserves_rhoWF {m : SymMode} {S₀ S' : EnvState}
    {retVar : Var} {retTy : Ty} {dest : Place}
    (h : PopReturnEnv m S₀ retVar retTy dest S') (hwf : S₀.RhoWF) : S'.RhoWF := by
  cases h with
  | mk hmove _ hlook _ hupd _ hwrite _ _ _ =>
    obtain ⟨hwf₁, _, hsym_ret⟩ := hmove.preserves_rhoWF_and_sym_bound hwf
    refine hwrite.rhoWF { sym_bound := fun σ hnot => ?_, abs_bound := fun A hA => ?_,
                          no_tmp := HLLCEnv.noTmpVars_erase hwf₁.no_tmp _ } hlook hupd (fun σ hc => ?_)
    · simp only [HLLCEnv.lookup?_erase, (progVar_ne_symVar retVar σ).symm, ↓reduceIte]
      exact hwf₁.sym_bound σ (fun hf => hf (EnvState.containsSym_erase (Classical.not_not.mp hnot)))
    · simp only [HLLCEnv.lookup?_erase, (progVar_ne_backVar retVar A.absId).symm, ↓reduceIte]
      exact hwf₁.abs_bound A hA
    · simp only [HLLCEnv.lookup?_erase, (progVar_ne_symVar retVar σ).symm, ↓reduceIte]
      exact hsym_ret σ hc

/-- Step result lifted to `EnvState`. -/
inductive StepResultEnv where
  | done (r : Outcome) (S : EnvState)
  | div
  deriving Inhabited

/-- Fuel-indexed big-step statement evaluation on bundled `EnvState`s (`S ⊢_m s ⇝^n res`). -/
inductive StepEvalStmtEnv (m : SymMode) (prog : Prog) : Nat → EnvState → Stmt → StepResultEnv → Prop where
  | zero (S : EnvState) (s : Stmt) :
      StepEvalStmtEnv m prog 0 S s .div
  | reorg {n : Nat} {S₀ S₁ : EnvState} {s : Stmt} {res : StepResultEnv}
      (hreorg : ReorgEnv m S₀ S₁)
      (heval : StepEvalStmtEnv m prog (n + 1) S₁ s res) :
      StepEvalStmtEnv m prog (n + 1) S₀ s res
  | postReorg {n : Nat} {S₀ S₁ S₂ : EnvState} {s : Stmt} {r : Outcome}
      (heval : StepEvalStmtEnv m prog (n + 1) S₀ s (.done r S₁))
      (hreorg : ReorgEnv m S₁ S₂) :
      StepEvalStmtEnv m prog (n + 1) S₀ s (.done r S₂)
  | skip (n : Nat) (S : EnvState) :
      StepEvalStmtEnv m prog (n + 1) S .skip (.done .unit S)
  | seqUnit {n : Nat} {S₀ S₁ : EnvState} {s₀ s₁ : Stmt} {res : StepResultEnv}
      (heval₀ : StepEvalStmtEnv m prog (n + 1) S₀ s₀ (.done .unit S₁))
      (heval₁ : StepEvalStmtEnv m prog (n + 1) S₁ s₁ res) :
      StepEvalStmtEnv m prog (n + 1) S₀ (.seq s₀ s₁) res
  | seqPropagate {n : Nat} {S S' : EnvState} {s₀ s₁ : Stmt} {r : Outcome}
      (hr : r ≠ .unit)
      (heval₀ : StepEvalStmtEnv m prog (n + 1) S s₀ (.done r S')) :
      StepEvalStmtEnv m prog (n + 1) S (.seq s₀ s₁) (.done r S')
  | seqDiv {n : Nat} {S : EnvState} {s₀ s₁ : Stmt}
      (heval₀ : StepEvalStmtEnv m prog (n + 1) S s₀ .div) :
      StepEvalStmtEnv m prog (n + 1) S (.seq s₀ s₁) .div
  | ifTrue {n : Nat} {S S' : EnvState} {op : Operand} {s₀ s₁ : Stmt} {res : StepResultEnv}
      (hcond : EvalOpEnv m S op .true S')
      (heval : StepEvalStmtEnv m prog (n + 1) S' s₀ res) :
      StepEvalStmtEnv m prog (n + 1) S (.ite op s₀ s₁) res
  | ifFalse {n : Nat} {S S' : EnvState} {op : Operand} {s₀ s₁ : Stmt} {res : StepResultEnv}
      (hcond : EvalOpEnv m S op .false S')
      (heval : StepEvalStmtEnv m prog (n + 1) S' s₁ res) :
      StepEvalStmtEnv m prog (n + 1) S (.ite op s₀ s₁) res
  | matchSum {n : Nat} {S : EnvState} {p : Place} {s₀ s₁ s : Stmt} {v : Val} {res : StepResultEnv}
      (hread : ReadPlace S.Ω .imm p v)
      (hbranch : MatchBranchEnv v s₀ s₁ s)
      (heval : StepEvalStmtEnv m prog (n + 1) S s res) :
      StepEvalStmtEnv m prog (n + 1) S (.matchSum p s₀ s₁) res
  | output {n : Nat} {S : EnvState} {p : Place} {v v' : Val} {ρ' : HLLCEnv}
      (hread : ReadPlace S.Ω .imm p v)
      (hcopy : CopyValEnv m S v v' ρ') :
      StepEvalStmtEnv m prog (n + 1) S (.output p) (.done .unit S)
  | assign {n : Nat} {S S' : EnvState} {Ω'' : State} {p : Place} {rv : Rval}
      {h : Hole} {v v_p : Val} {u : Unnamed} {ρ' : HLLCEnv}
      (hrv : EvalRvalEnv m S rv v S')
      (hres : ResolvePlace S'.Ω .mut p h)
      (hlook : S'.lookup h = some v_p)
      (hoverwrite : v_p.canOverwriteInAssign = Bool.true)
      (hupd : S'.Ω.update h v = some Ω'')
      (hfresh : Ω'' (.unnamed u) = none)
      (hwrite : ApplyAssignWriteEnv S'.Ω Ω'' p h v_p u S'.ρ ρ')
      (hsize_p : v_p.sizeof = p.ty.sizeof := by rfl)
      (hsize_v : v.sizeof = p.ty.sizeof := by rfl)
      (hty_bor : h.insideBorrowedValue = Bool.true → EqUpToRegions v.ty v_p.ty := by
        intro _; first | exact .refl _ | decide | assumption) :
      StepEvalStmtEnv m prog (n + 1) S (.assign p rv)
        (.done .unit (S'.stepTo (Ω''.set (.unnamed u) v_p) ρ'))
  | ret (n : Nat) (S : EnvState) :
      StepEvalStmtEnv m prog (n + 1) S .ret (.done .ret S)
  | panic (n : Nat) (S : EnvState) :
      StepEvalStmtEnv m prog (n + 1) S .panic (.done .panic S)
  | brk (n : Nat) (S : EnvState) (i : Nat) :
      StepEvalStmtEnv m prog (n + 1) S (.brk i) (.done (.brk i) S)
  | cont (n : Nat) (S : EnvState) (i : Nat) :
      StepEvalStmtEnv m prog (n + 1) S (.cont i) (.done (.cont i) S)
  | loopBreakInner {n : Nat} {S S' : EnvState} {s : Stmt}
      (heval : StepEvalStmtEnv m prog (n + 1) S s (.done (.brk 0) S')) :
      StepEvalStmtEnv m prog (n + 1) S (.loop s) (.done .unit S')
  | loopBreakOuter {n : Nat} {S S' : EnvState} {s : Stmt} {i : Nat}
      (heval : StepEvalStmtEnv m prog (n + 1) S s (.done (.brk (i + 1)) S')) :
      StepEvalStmtEnv m prog (n + 1) S (.loop s) (.done (.brk i) S')
  | loopContinueInner {n : Nat} {S S' : EnvState} {s : Stmt} {res : StepResultEnv}
      (heval₁ : StepEvalStmtEnv m prog (n + 1) S s (.done (.cont 0) S'))
      (heval₂ : StepEvalStmtEnv m prog n S' (.loop s) res) :
      StepEvalStmtEnv m prog (n + 1) S (.loop s) res
  | loopContinueOuter {n : Nat} {S S' : EnvState} {s : Stmt} {i : Nat}
      (heval : StepEvalStmtEnv m prog (n + 1) S s (.done (.cont (i + 1)) S')) :
      StepEvalStmtEnv m prog (n + 1) S (.loop s) (.done (.cont i) S')
  | loopPanic {n : Nat} {S S' : EnvState} {s : Stmt}
      (heval : StepEvalStmtEnv m prog (n + 1) S s (.done .panic S')) :
      StepEvalStmtEnv m prog (n + 1) S (.loop s) (.done .panic S')
  | loopReturn {n : Nat} {S S' : EnvState} {s : Stmt}
      (heval : StepEvalStmtEnv m prog (n + 1) S s (.done .ret S')) :
      StepEvalStmtEnv m prog (n + 1) S (.loop s) (.done .ret S')
  | loopDiv {n : Nat} {S : EnvState} {s : Stmt}
      (heval : StepEvalStmtEnv m prog (n + 1) S s .div) :
      StepEvalStmtEnv m prog (n + 1) S (.loop s) .div
  | callRet {n : Nat} {S₀ S₁ S₂ S₃ S₄ S₅ : EnvState}
      {dest : Place} {fnName : FunName} {args : List Operand} {fd : FunDecl}
      (hfd : prog.findFun? fnName = some fd)
      (hargs : PassArgsEnv m S₀ (fd.shiftVars S₀.freshVarShift).params args S₁)
      (hinit : InitVarsEnv S₁ (((fd.shiftVars S₀.freshVarShift).retVar, (fd.shiftVars S₀.freshVarShift).retTy) ::
        (fd.shiftVars S₀.freshVarShift).locals) S₂)
      (hbody : StepEvalStmtEnv m prog n S₂ (fd.shiftVars S₀.freshVarShift).body (.done .ret S₃))
      (hdrop : DropVarsEnv m S₃ ((fd.shiftVars S₀.freshVarShift).params ++ (fd.shiftVars S₀.freshVarShift).locals) S₄)
      (hpop : PopReturnEnv m S₄ (fd.shiftVars S₀.freshVarShift).retVar (fd.shiftVars S₀.freshVarShift).retTy dest S₅) :
      StepEvalStmtEnv m prog (n + 1) S₀ (.call dest fnName args) (.done .unit S₅)
  | callPanic {n : Nat} {S₀ S₁ S₂ S₃ : EnvState}
      {dest : Place} {fnName : FunName} {args : List Operand} {fd : FunDecl}
      (hfd : prog.findFun? fnName = some fd)
      (hargs : PassArgsEnv m S₀ (fd.shiftVars S₀.freshVarShift).params args S₁)
      (hinit : InitVarsEnv S₁ (((fd.shiftVars S₀.freshVarShift).retVar, (fd.shiftVars S₀.freshVarShift).retTy) ::
        (fd.shiftVars S₀.freshVarShift).locals) S₂)
      (hbody : StepEvalStmtEnv m prog n S₂ (fd.shiftVars S₀.freshVarShift).body (.done .panic S₃)) :
      StepEvalStmtEnv m prog (n + 1) S₀ (.call dest fnName args) (.done .panic S₃)
  | callDiv {n : Nat} {S₀ S₁ S₂ : EnvState}
      {dest : Place} {fnName : FunName} {args : List Operand} {fd : FunDecl}
      (hfd : prog.findFun? fnName = some fd)
      (hargs : PassArgsEnv m S₀ (fd.shiftVars S₀.freshVarShift).params args S₁)
      (hinit : InitVarsEnv S₁ (((fd.shiftVars S₀.freshVarShift).retVar, (fd.shiftVars S₀.freshVarShift).retTy) ::
        (fd.shiftVars S₀.freshVarShift).locals) S₂)
      (hbody : StepEvalStmtEnv m prog n S₂ (fd.shiftVars S₀.freshVarShift).body .div) :
      StepEvalStmtEnv m prog (n + 1) S₀ (.call dest fnName args) .div

theorem StepEvalStmtEnv.preserves_noTmpVars {m : SymMode} {prog : Prog} {n : Nat}
    {S S' : EnvState} {s : Stmt} {r : Outcome}
    (h : StepEvalStmtEnv m prog n S s (.done r S')) (hno : S.ρ.NoTmpVars) :
    S'.ρ.NoTmpVars := by
  generalize hres : StepResultEnv.done r S' = res at h
  induction h generalizing r S' with
  | zero => cases hres
  | reorg hreorg _ ih =>
    exact ih (hreorg.preserves_noTmpVars hno) hres
  | postReorg _ hreorg ih =>
    cases hres
    exact hreorg.preserves_noTmpVars (ih hno rfl)
  | skip => cases hres; exact hno
  | seqUnit _ _ ih₀ ih₁ =>
    exact ih₁ (ih₀ hno rfl) hres
  | seqPropagate _ _ ih₀ =>
    cases hres; exact ih₀ hno rfl
  | seqDiv => cases hres
  | ifTrue hcond _ ih =>
    exact ih (hcond.preserves_noTmpVars hno) hres
  | ifFalse hcond _ ih =>
    exact ih (hcond.preserves_noTmpVars hno) hres
  | matchSum _ _ _ ih =>
    exact ih hno hres
  | output => cases hres; exact hno
  | assign hrv _ _ _ _ _ hwrite _ _ _ =>
    cases hres
    exact hwrite.noTmpVars (hrv.preserves_noTmpVars hno)
  | ret | panic | brk | cont => cases hres; exact hno
  | loopBreakInner _ ih | loopBreakOuter _ ih | loopContinueOuter _ ih | loopPanic _ ih | loopReturn _ ih =>
    cases hres; exact ih hno rfl
  | loopContinueInner _ _ ih₁ ih₂ =>
    exact ih₂ (ih₁ hno rfl) hres
  | loopDiv => cases hres
  | callRet _ hargs hinit _ hdrop hpop ih =>
    cases hres
    exact hpop.preserves_noTmpVars
      (hdrop.preserves_noTmpVars
        (ih (hinit.preserves_noTmpVars (hargs.preserves_noTmpVars hno)) rfl))
  | callPanic _ hargs hinit _ ih =>
    cases hres
    exact ih (hinit.preserves_noTmpVars (hargs.preserves_noTmpVars hno)) rfl
  | callDiv => cases hres

theorem StepEvalStmtEnv.preserves_rhoWF {m : SymMode} {prog : Prog} {n : Nat}
    {S S' : EnvState} {s : Stmt} {r : Outcome}
    (h : StepEvalStmtEnv m prog n S s (.done r S')) (hwf : S.RhoWF) :
    S'.RhoWF := by
  generalize hres : StepResultEnv.done r S' = res at h
  induction h generalizing r S' with
  | zero => cases hres
  | reorg hreorg _ ih =>
    exact ih (hreorg.preserves_rhoWF hwf) hres
  | postReorg _ hreorg ih =>
    cases hres
    exact hreorg.preserves_rhoWF (ih hwf rfl)
  | skip => cases hres; exact hwf
  | seqUnit _ _ ih₀ ih₁ =>
    exact ih₁ (ih₀ hwf rfl) hres
  | seqPropagate _ _ ih₀ =>
    cases hres; exact ih₀ hwf rfl
  | seqDiv => cases hres
  | ifTrue hcond _ ih =>
    exact ih (hcond.preserves_rhoWF hwf) hres
  | ifFalse hcond _ ih =>
    exact ih (hcond.preserves_rhoWF hwf) hres
  | matchSum _ _ _ ih =>
    exact ih hwf hres
  | output => cases hres; exact hwf
  | assign hrv _ hlook _ hupd _ hwrite _ _ _ =>
    cases hres
    obtain ⟨hwf', hsym⟩ := hrv.preserves_rhoWF_and_sym_bound hwf
    exact hwrite.rhoWF hwf' hlook hupd hsym
  | ret | panic | brk | cont => cases hres; exact hwf
  | loopBreakInner _ ih | loopBreakOuter _ ih | loopContinueOuter _ ih | loopPanic _ ih | loopReturn _ ih =>
    cases hres; exact ih hwf rfl
  | loopContinueInner _ _ ih₁ ih₂ =>
    exact ih₂ (ih₁ hwf rfl) hres
  | loopDiv => cases hres
  | callRet _ hargs hinit _ hdrop hpop ih =>
    cases hres
    exact hpop.preserves_rhoWF
      (hdrop.preserves_rhoWF
        (ih (hinit.preserves_rhoWF (hargs.preserves_rhoWF hwf)) rfl))
  | callPanic _ hargs hinit _ ih =>
    cases hres
    exact ih (hinit.preserves_rhoWF (hargs.preserves_rhoWF hwf)) rfl
  | callDiv => cases hres

/-- Terminating step-indexed evaluations on `EnvState` are monotone in the step index `n`. -/
theorem StepEvalStmtEnv.mono_done {m : SymMode} {prog : Prog} {n : Nat} {S S' : EnvState} {s : Stmt} {r : Outcome}
    (h : StepEvalStmtEnv m prog n S s (.done r S')) {k : Nat} (hle : n ≤ k) :
    StepEvalStmtEnv m prog k S s (.done r S') := by
  generalize hres : StepResultEnv.done r S' = res at h
  induction h generalizing k r S' with
  | zero => cases hres
  | reorg hreorg _ ih =>
    obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
    exact .reorg hreorg (ih (by omega) hres)
  | postReorg _ hreorg ih =>
    cases hres
    obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
    exact .postReorg (ih (by omega) rfl) hreorg
  | skip _ S₀ =>
    cases hres
    obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
    exact .skip k' S₀
  | seqUnit _ _ ih₀ ih₁ =>
    obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
    exact .seqUnit (ih₀ (by omega) rfl) (ih₁ (by omega) hres)
  | seqPropagate hr _ ih₀ =>
    cases hres
    obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
    exact .seqPropagate hr (ih₀ (by omega) rfl)
  | seqDiv => cases hres
  | ifTrue hcond _ ih =>
    obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
    exact .ifTrue hcond (ih (by omega) hres)
  | ifFalse hcond _ ih =>
    obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
    exact .ifFalse hcond (ih (by omega) hres)
  | matchSum hread hbranch _ ih =>
    obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
    exact .matchSum hread hbranch (ih (by omega) hres)
  | output hread hcopy =>
    cases hres
    obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
    exact .output hread hcopy
  | assign hrv hres' hlook hoverwrite hupd hfresh hwrite hsize_p hsize_v hty_bor =>
    cases hres
    obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
    exact .assign hrv hres' hlook hoverwrite hupd hfresh hwrite hsize_p hsize_v hty_bor
  | ret _ S₀ =>
    cases hres
    obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
    exact .ret k' S₀
  | panic _ S₀ =>
    cases hres
    obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
    exact .panic k' S₀
  | brk _ S₀ i =>
    cases hres
    obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
    exact .brk k' S₀ i
  | cont _ S₀ i =>
    cases hres
    obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
    exact .cont k' S₀ i
  | loopBreakInner _ ih =>
    cases hres
    obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
    exact .loopBreakInner (ih (by omega) rfl)
  | loopBreakOuter _ ih =>
    cases hres
    obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
    exact .loopBreakOuter (ih (by omega) rfl)
  | loopContinueInner _ _ ih₁ ih₂ =>
    obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
    exact .loopContinueInner (ih₁ (by omega) rfl) (ih₂ (by omega) hres)
  | loopContinueOuter _ ih =>
    cases hres
    obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
    exact .loopContinueOuter (ih (by omega) rfl)
  | loopPanic _ ih =>
    cases hres
    obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
    exact .loopPanic (ih (by omega) rfl)
  | loopReturn _ ih =>
    cases hres
    obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
    exact .loopReturn (ih (by omega) rfl)
  | loopDiv => cases hres
  | callRet hfd hargs hinit _ hdrop hpop ih =>
    cases hres
    obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
    exact .callRet hfd hargs hinit (ih (by omega) rfl) hdrop hpop
  | callPanic hfd hargs hinit _ ih =>
    cases hres
    obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
    exact .callPanic hfd hargs hinit (ih (by omega) rfl)
  | callDiv => cases hres

theorem StepEvalStmtEnv.mono_of_ne_div {m : SymMode} {prog : Prog} {n : Nat} {S : EnvState} {s : Stmt} {res : StepResultEnv}
    (h : StepEvalStmtEnv m prog n S s res) (hne : res ≠ .div) {k : Nat} (hle : n ≤ k) :
    StepEvalStmtEnv m prog k S s res := by
  cases res with
  | div => exact False.elim (hne rfl)
  | done r S' => exact h.mono_done hle

/-- Prepending `ReorgStarEnv m S₀ S₁` to `StepEvalStmtEnv m prog (n + 1) S₁ s res`. -/
theorem StepEvalStmtEnv.reorgStar {m : SymMode} {prog : Prog} {n : Nat}
    {S₀ S₁ : EnvState} {s : Stmt} {res : StepResultEnv}
    (hreorg : ReorgStarEnv m S₀ S₁)
    (heval : StepEvalStmtEnv m prog (n + 1) S₁ s res) :
    StepEvalStmtEnv m prog (n + 1) S₀ s res := by
  induction hreorg with
  | refl _ => exact heval
  | step hhead _ ih => exact .reorg hhead (ih heval)

alias ReorgStarEnv.prepend_stepEvalStmtEnv := StepEvalStmtEnv.reorgStar

/-- Appending `ReorgStarEnv m S₁ S₂` to `StepEvalStmtEnv m prog (n + 1) S₀ s (.done r S₁)`. -/
theorem StepEvalStmtEnv.postReorgStar {m : SymMode} {prog : Prog} {n : Nat}
    {S₀ S₁ S₂ : EnvState} {s : Stmt} {r : Outcome}
    (heval : StepEvalStmtEnv m prog (n + 1) S₀ s (.done r S₁))
    (hreorg : ReorgStarEnv m S₁ S₂) :
    StepEvalStmtEnv m prog (n + 1) S₀ s (.done r S₂) := by
  induction hreorg generalizing S₀ with
  | refl _ => exact heval
  | step hhead _ ih => exact ih (.postReorg heval hhead)

/-- Divergence predicate lifted to `EnvState`. -/
def DivergesEnv (m : SymMode) (prog : Prog) (S : EnvState) (s : Stmt) : Prop :=
  ∀ n, StepEvalStmtEnv m prog n S s .div

/-- Direct place write in an assignment on bundled `EnvState`s. -/
inductive AssignWriteEnv (S₁ : EnvState) (p : Place) (v : Val) : EnvState → Prop where
  | mk {h : Hole} {v_p : Val} {Ω₂ : State} {u : Unnamed} {ρ' : HLLCEnv}
      (hres : ResolvePlace S₁.Ω .mut p h)
      (hlook : S₁.lookup h = some v_p)
      (hoverwrite : v_p.canOverwriteInAssign = Bool.true)
      (hupd : S₁.Ω.update h v = some Ω₂)
      (hfresh : Ω₂ (.unnamed u) = none)
      (hwrite : ApplyAssignWriteEnv S₁.Ω Ω₂ p h v_p u S₁.ρ ρ')
      (hsize_p : v_p.sizeof = p.ty.sizeof := by rfl)
      (hsize_v : v.sizeof = p.ty.sizeof := by rfl)
      (hty_bor : h.insideBorrowedValue = Bool.true → EqUpToRegions v.ty v_p.ty := by
        intro _; first | exact .refl _ | decide | assumption) :
      AssignWriteEnv S₁ p v (S₁.stepTo (Ω₂.set (.unnamed u) v_p) ρ')

theorem AssignWriteEnv.preserves_rhoWF {S₁ S₃ : EnvState} {p : Place} {v : Val}
    (h : AssignWriteEnv S₁ p v S₃) (hwf : S₁.RhoWF)
    (hsym : ∀ σ, v.containsSym σ = Bool.true → ∃ hv, S₁.ρ.lookup? (symVar σ) = some hv) :
    S₃.RhoWF := by
  cases h with
  | mk _ hlook _ hupd _ hwrite _ _ _ => exact hwrite.rhoWF hwf hlook hupd hsym

/-- Variable swap in an assignment on bundled `EnvState`s. -/
inductive AssignSwapVarEnv (x : Var) (p : Place) : EnvState → EnvState → Prop where
  | mk {v v_p : Val} {S₁ : EnvState} {h : Hole} {Ω₂ : State}
      {hv? hv_p? : Option HLLC.Val} {ρ₃ : HLLCEnv}
      (hfresh : S₁ (.var x) = none)
      (hres : ResolvePlace S₁.Ω .mut p h)
      (hlook : S₁.lookup h = some v_p)
      (hoverwrite : v_p.canOverwriteInAssign = Bool.true)
      (hupd : S₁.Ω.update h v = some Ω₂)
      (hev_v : EvalVal S₁.Ω S₁.ρ v hv?)
      (hev_vp : EvalHoleOrVal S₁.Ω S₁.ρ h v_p hv_p?)
      (href : RefreshIdentEnv (Ω₂.set (.var x) v_p) (.var p.rootVar) (S₁.ρ.setOpt (progVar x) hv_p?) ρ₃)
      (hsize_p : v_p.sizeof = p.ty.sizeof := by rfl)
      (hsize_v : v.sizeof = p.ty.sizeof := by rfl)
      (hty_bor : h.insideBorrowedValue = Bool.true → EqUpToRegions v.ty v_p.ty := by
        intro _; first | exact .refl _ | decide | assumption) :
      AssignSwapVarEnv x p
        (S₁.stepTo (S₁.Ω.set (.var x) v) (S₁.ρ.setOpt (progVar x) hv?))
        (S₁.stepTo (Ω₂.set (.var x) v_p) ρ₃)

theorem AssignSwapVarEnv.preserves_rhoWF {x : Var} {p : Place} {S_in S₃ : EnvState}
    (h : AssignSwapVarEnv x p S_in S₃) (hwf : S_in.RhoWF) : S₃.RhoWF := by
  cases h with
  | @mk v v_p S₁ _ Ω₂ hv? hv_p? ρ₃ hfresh _ hlook _ hupd _ _ href _ _ _ =>
    have hsym₁ (σ : SymId) (hc : (S₁.Ω.set (.var x) v).containsSym σ) :
        ∃ hv₀, S₁.ρ.lookup? (symVar σ) = some hv₀ := by
      have hb := hwf.sym_bound σ (fun hf => hf hc)
      dsimp only [EnvState.stepTo] at hb
      rwa [HLLCEnv.lookup?_setOpt_of_ne _ (progVar_ne_symVar x σ).symm] at hb
    have hΩ₁_sub (σ : SymId) (hc : S₁.Ω.containsSym σ) : (S₁.Ω.set (.var x) v).containsSym σ := by
      rcases hc with ⟨id', w, hid, hcon⟩ | hA
      · have hne : id' ≠ .var x := by intro heq; subst heq; change S₁.Ω (.var x) = none at hfresh; rw [hfresh] at hid; cases hid
        exact .inl ⟨id', w, by rwa [State.set_ne _ _ hne], hcon⟩
      · exact .inr hA
    have hno₁ : S₁.ρ.NoTmpVars := fun idx => by
      have ht := hwf.no_tmp idx
      dsimp only [EnvState.stepTo] at ht
      rwa [HLLCEnv.lookup?_setOpt_of_ne _ (progVar_ne_tmpVar x idx).symm] at ht
    refine { sym_bound := fun σ hnot => ?_, abs_bound := fun B hB => ?_,
             no_tmp := href.noTmpVars (HLLCEnv.noTmpVars_setOpt hno₁ (progVar_ne_tmpVar x) hv_p?) }
    · dsimp only [EnvState.stepTo] at hnot ⊢
      rw [href.lookup?_symVar, HLLCEnv.lookup?_setOpt_of_ne _ (progVar_ne_symVar x σ).symm]
      rcases EnvState.containsSym_set (Classical.not_not.mp hnot) with hvp | hΩ₂
      · exact hsym₁ σ (hΩ₁_sub σ (EnvState.containsSym_of_lookup hlook hvp))
      · rcases EnvState.containsSym_of_update hupd hΩ₂ with hv | hΩ₁
        · exact hsym₁ σ (.inl ⟨.var x, v, State.set_self _ _ _, hv⟩)
        · exact hsym₁ σ (hΩ₁_sub σ hΩ₁)
    · dsimp only [EnvState.stepTo] at hB ⊢
      rw [href.lookup?_backVar, HLLCEnv.lookup?_setOpt_of_ne _ (progVar_ne_backVar x B.absId).symm]
      obtain ⟨A, hA, hid⟩ := EnvState.abs_of_update hupd hB
      have hb := hwf.abs_bound A hA
      dsimp only [EnvState.stepTo] at hb
      rwa [HLLCEnv.lookup?_setOpt_of_ne _ (progVar_ne_backVar x A.absId).symm, ← hid] at hb

/-- Relational lifting of `StateRelEnv` to `StepResultEnv`. -/
inductive StepResultRelEnv : StepResultEnv → StepResultEnv → Prop where
  | done {r : Outcome} {S₀ S₁ : EnvState} (hrel : StateRelEnv S₀ S₁) :
      StepResultRelEnv (.done r S₀) (.done r S₁)
  | div :
      StepResultRelEnv .div .div

theorem StepResultRelEnv.refl (res : StepResultEnv) : StepResultRelEnv res res := by
  cases res with
  | div => exact .div
  | done r S => exact .done (StateRelEnv.refl S)

theorem StepResultRelEnv.trans {res₀ res₁ res₂ : StepResultEnv}
    (h₀₁ : StepResultRelEnv res₀ res₁) (h₁₂ : StepResultRelEnv res₁ res₂) :
    StepResultRelEnv res₀ res₂ := by
  cases h₀₁ with
  | div => cases h₁₂; exact .div
  | done hrel₀₁ =>
    cases h₁₂ with
    | done hrel₁₂ => exact .done (StateRelEnv.trans hrel₀₁ hrel₁₂)


/-! ## 3. Equivalence for Value Copy, Operands, Rvalues, and Arguments (`CopyVal`, `EvalOp`, `EvalRval`, `EvalArgs`) -/

theorem CopyValEnv.toCopyVal {m : SymMode} {S : EnvState} {v v' : Val} {ρ' : HLLCEnv}
    (h : CopyValEnv m S v v' ρ') : CopyVal m S.Ω v v' := by
  induction h with
  | scalar _ l => exact .scalar l
  | sharedBorrow _ ℓ τ => exact .sharedBorrow ℓ τ
  | sharedLoan _ ih => exact .sharedLoan ih
  | sumLeft _ ih => exact .sumLeft ih
  | sumRight _ ih => exact .sumRight ih
  | pair _ _ hdisj ih₀ ih₁ => exact .pair ih₀ ih₁ hdisj
  | sym hm hfresh _ => exact .sym hm hfresh

theorem EvalOpEnv.toEvalOp {m : SymMode} {S₀ S₁ : EnvState} {op : Operand} {v : Val}
    (h : EvalOpEnv m S₀ op v S₁) : EvalOp m S₀.Ω op v S₁.Ω := by
  induction h with
  | move hres hlook hmove hupd hsize => exact .move hres hlook hmove hupd hsize
  | copy hread hcopy => exact .copy hread hcopy.toCopyVal
  | const c => exact .const c
  | sumLeft _ ih => exact .sumLeft ih
  | sumRight _ ih => exact .sumRight ih
  | pair _ _ hdisj ih₀ ih₁ => exact .pair ih₀ ih₁ hdisj

theorem EvalRvalEnv.toEvalRval {m : SymMode} {S₀ S₁ : EnvState} {rv : Rval} {v : Val}
    (h : EvalRvalEnv m S₀ rv v S₁) : EvalRval m S₀.Ω rv v S₁.Ω := by
  cases h with
  | op hop => exact .op hop.toEvalOp
  | unOpNeg hop => exact .unOpNeg hop.toEvalOp
  | unOpNot hop => exact .unOpNot hop.toEvalOp
  | unOpNegSym hm hop hfresh => exact .unOpNegSym hm hop.toEvalOp hfresh
  | unOpNotSym hm hop hfresh => exact .unOpNotSym hm hop.toEvalOp hfresh
  | binOpAdd hop₀ hop₁ => exact .binOpAdd hop₀.toEvalOp hop₁.toEvalOp
  | binOpSub hop₀ hop₁ => exact .binOpSub hop₀.toEvalOp hop₁.toEvalOp
  | binOpMul hop₀ hop₁ => exact .binOpMul hop₀.toEvalOp hop₁.toEvalOp
  | binOpLe hop₀ hop₁ => exact .binOpLe hop₀.toEvalOp hop₁.toEvalOp
  | binOpEq hop₀ hop₁ => exact .binOpEq hop₀.toEvalOp hop₁.toEvalOp
  | binOpArithSym hm hbop hop₀ hop₁ hv₀ hv₁ hsym hfresh _ _ =>
    exact .binOpArithSym hm hbop hop₀.toEvalOp hop₁.toEvalOp hv₀ hv₁ hsym hfresh
  | binOpCmpSym hm hbop hop₀ hop₁ hv₀ hv₁ hsym hfresh _ _ =>
    exact .binOpCmpSym hm hbop hop₀.toEvalOp hop₁.toEvalOp hv₀ hv₁ hsym hfresh
  | mutBorrow hres hlook hvalid hfresh hupd hsize _ =>
    exact .mutBorrow hres hlook hvalid hfresh hupd hsize
  | sharedBorrow hres hlook hvalid hloan hupd huniq =>
    exact .sharedBorrow hres hlook hvalid hloan hupd huniq
  | reservedBorrow hres hlook hvalid hloan hupd =>
    exact .reservedBorrow hres hlook hvalid hloan hupd

theorem EvalArgsEnv.toEvalArgs {m : SymMode} {S₀ S₁ : EnvState} {ops : List Operand} {vs : List Val}
    (h : EvalArgsEnv m S₀ ops vs S₁) : EvalArgs m S₀.Ω ops vs S₁.Ω := by
  induction h with
  | nil S => exact .nil S.Ω
  | cons hhead _ ih => exact .cons hhead.toEvalOp ih


theorem BindShrReleasesHLLC.exists {Ω : State}
    (shrPairs : List (Unnamed × Loan × Ty)) (k : HLLC.Expr)
    (he : ∀ u ℓ τ, (u, ℓ, τ) ∈ shrPairs → ∃ e_shr, TranslateValHLLC Ω (.borrowShr ℓ τ) e_shr) :
    ∃ k_shr, BindShrReleasesHLLC Ω shrPairs k k_shr := by
  induction shrPairs with
  | nil => exact ⟨k, .nil k⟩
  | cons p rest ih =>
    obtain ⟨u, ℓ, τ⟩ := p
    obtain ⟨e_shr, he_shr⟩ := he u ℓ τ (by simp)
    obtain ⟨k_rest, hrest⟩ := ih (fun u' ℓ' τ' hmem => he u' ℓ' τ' (List.mem_cons_of_mem _ hmem))
    exact ⟨.letIn (anonVar u) e_shr k_rest, .cons he_shr hrest⟩

theorem CopyVal.exists_env_of_sym {m : SymMode} {S : EnvState} {v v' : Val}
    (h : CopyVal m S.Ω v v')
    (hsym : ∀ σ, v.containsSym σ = Bool.true → ∃ hv, S.ρ.lookup? (symVar σ) = some hv) :
    ∃ ρ', CopyValEnv m S v v' ρ' := by
  generalize hΩ : S.Ω = Ω at h
  induction h generalizing S with
  | scalar l => exact ⟨S.ρ, .scalar S l⟩
  | sharedBorrow ℓ τ => exact ⟨S.ρ, .sharedBorrow S ℓ τ⟩
  | sharedLoan _ ih =>
    obtain ⟨ρ', h'⟩ := ih (fun σ hc => hsym σ (by simpa [Val.containsSym] using hc)) hΩ
    exact ⟨ρ', .sharedLoan h'⟩
  | sumLeft _ ih | sumRight _ ih =>
    obtain ⟨ρ', h'⟩ := ih (fun σ hc => hsym σ (by simpa [Val.containsSym] using hc)) hΩ
    exact ⟨ρ', by first | exact .sumLeft h' | exact .sumRight h'⟩
  | pair _ _ hdisj ih₀ ih₁ =>
    obtain ⟨ρ₁, h₀⟩ := ih₀ (fun σ hc => hsym σ (by simp [Val.containsSym, hc])) hΩ
    obtain ⟨ρ₂, h₁⟩ := ih₁ (S := S.stepTo S.Ω ρ₁)
      (fun σ hc => h₀.sym_bound_and_lookup.1 σ (hsym σ (by simp [Val.containsSym, hc]))) hΩ
    exact ⟨ρ₂, .pair h₀ h₁ hdisj⟩
  | @sym σ σ' τ hm hfresh =>
    subst hΩ
    obtain ⟨hv, hlook_ρ⟩ := hsym σ (by simp [Val.containsSym])
    exact ⟨S.ρ.set (symVar σ') hv, .sym hm hfresh hlook_ρ⟩

theorem CopyVal.exists_env {m : SymMode} {S : EnvState} {v v' : Val}
    (h : CopyVal m S.Ω v v') (hwf : S.RhoWF)
    (hcon : ∀ σ, v.containsSym σ = Bool.true → ¬ S.Ω.FreshSym σ) :
    ∃ ρ', CopyValEnv m S v v' ρ' :=
  h.exists_env_of_sym (fun σ hc => hwf.sym_bound σ (hcon σ hc))

theorem EvalOp.exists_env {m : SymMode} {S₀ : EnvState} {Ω₁ : State} {op : Operand} {v : Val}
    (h : EvalOp m S₀.Ω op v Ω₁) (hwf : S₀.RhoWF) :
    ∃ ρ₁, EvalOpEnv m S₀ op v (S₀.stepTo Ω₁ ρ₁) := by
  generalize hΩ₀ : S₀.Ω = Ω₀ at h
  induction h generalizing S₀ with
  | move hres hlook hvalid hupd hsize =>
    subst hΩ₀; exact ⟨S₀.ρ, .move hres hlook hvalid hupd hsize⟩
  | copy hread hcopy =>
    subst hΩ₀
    cases hread with
    | mk hres hlook hsize =>
      obtain ⟨ρ', hcopy'⟩ := hcopy.exists_env hwf
        (fun _ hc hf => hf (EnvState.containsSym_of_lookup hlook hc))
      exact ⟨ρ', .copy (.mk hres hlook hsize) hcopy'⟩
  | const l =>
    subst hΩ₀; exact ⟨S₀.ρ, .const l⟩
  | sumLeft _ ih =>
    obtain ⟨ρ₁, h'⟩ := ih hwf hΩ₀; exact ⟨ρ₁, .sumLeft h'⟩
  | sumRight _ ih =>
    obtain ⟨ρ₁, h'⟩ := ih hwf hΩ₀; exact ⟨ρ₁, .sumRight h'⟩
  | pair _ _ hdisj ih₀ ih₁ =>
    obtain ⟨ρ₁, he₀⟩ := ih₀ hwf hΩ₀
    obtain ⟨ρ₂, he₁⟩ := ih₁ (he₀.preserves_rhoWF hwf) rfl
    exact ⟨ρ₂, .pair he₀ he₁ hdisj⟩

theorem EvalVal.exists_of_isIntOrSymInt {Ω : State} (ρ : HLLCEnv) {v : Val}
    (hv : v.isIntOrSymInt = Bool.true) :
    ∃ hv?, EvalVal Ω ρ v hv? := by
  cases v <;> simp [Val.isIntOrSymInt] at hv
  case lit l => exact ⟨_, .lit l⟩
  case sym σ τ => exact ⟨_, .sym σ τ⟩

theorem EvalRval.exists_env {m : SymMode} {S₀ : EnvState} {Ω₁ : State} {rv : Rval} {v : Val}
    (h : EvalRval m S₀.Ω rv v Ω₁) (hwf : S₀.RhoWF) :
    ∃ ρ₁, EvalRvalEnv m S₀ rv v (S₀.stepTo Ω₁ ρ₁) := by
  generalize hΩ₀ : S₀.Ω = Ω₀ at h
  cases h with
  | op hop => subst hΩ₀; obtain ⟨ρ₁, h'⟩ := hop.exists_env hwf; exact ⟨ρ₁, .op h'⟩
  | mutBorrow hres hlook hvalid hfresh hupd hsize hty =>
    subst hΩ₀; exact ⟨S₀.ρ, .mutBorrow hres hlook hvalid hfresh hupd hsize hty⟩
  | sharedBorrow hres hlook hvalid hloan hupd huniq =>
    subst hΩ₀; exact ⟨S₀.ρ, .sharedBorrow hres hlook hvalid hloan hupd huniq⟩
  | reservedBorrow hres hlook hvalid hloan hupd =>
    subst hΩ₀; exact ⟨S₀.ρ, .reservedBorrow hres hlook hvalid hloan hupd⟩
  | unOpNeg hop => subst hΩ₀; obtain ⟨ρ₁, h'⟩ := hop.exists_env hwf; exact ⟨ρ₁, .unOpNeg h'⟩
  | unOpNot hop => subst hΩ₀; obtain ⟨ρ₁, h'⟩ := hop.exists_env hwf; exact ⟨ρ₁, .unOpNot h'⟩
  | binOpAdd h₀ h₁ =>
    subst hΩ₀; obtain ⟨ρ₁, e₀⟩ := h₀.exists_env hwf
    obtain ⟨ρ₂, e₁⟩ := h₁.exists_env (e₀.preserves_rhoWF hwf); exact ⟨ρ₂, .binOpAdd e₀ e₁⟩
  | binOpSub h₀ h₁ =>
    subst hΩ₀; obtain ⟨ρ₁, e₀⟩ := h₀.exists_env hwf
    obtain ⟨ρ₂, e₁⟩ := h₁.exists_env (e₀.preserves_rhoWF hwf); exact ⟨ρ₂, .binOpSub e₀ e₁⟩
  | binOpMul h₀ h₁ =>
    subst hΩ₀; obtain ⟨ρ₁, e₀⟩ := h₀.exists_env hwf
    obtain ⟨ρ₂, e₁⟩ := h₁.exists_env (e₀.preserves_rhoWF hwf); exact ⟨ρ₂, .binOpMul e₀ e₁⟩
  | binOpLe h₀ h₁ =>
    subst hΩ₀; obtain ⟨ρ₁, e₀⟩ := h₀.exists_env hwf
    obtain ⟨ρ₂, e₁⟩ := h₁.exists_env (e₀.preserves_rhoWF hwf); exact ⟨ρ₂, .binOpLe e₀ e₁⟩
  | binOpEq h₀ h₁ =>
    subst hΩ₀; obtain ⟨ρ₁, e₀⟩ := h₀.exists_env hwf
    obtain ⟨ρ₂, e₁⟩ := h₁.exists_env (e₀.preserves_rhoWF hwf); exact ⟨ρ₂, .binOpEq e₀ e₁⟩
  | unOpNegSym hm hop hfresh =>
    subst hΩ₀; obtain ⟨ρ₁, e⟩ := hop.exists_env hwf; exact ⟨_, .unOpNegSym hm e hfresh⟩
  | unOpNotSym hm hop hfresh =>
    subst hΩ₀; obtain ⟨ρ₁, e⟩ := hop.exists_env hwf; exact ⟨_, .unOpNotSym hm e hfresh⟩
  | binOpArithSym hm hbop h₀ h₁ hv₀ hv₁ hsym hfresh =>
    subst hΩ₀; obtain ⟨ρ₁, e₀⟩ := h₀.exists_env hwf
    obtain ⟨ρ₂, e₁⟩ := h₁.exists_env (e₀.preserves_rhoWF hwf)
    obtain ⟨hv₀?, ev₀⟩ := EvalVal.exists_of_isIntOrSymInt ρ₁ hv₀
    obtain ⟨hv₁?, ev₁⟩ := EvalVal.exists_of_isIntOrSymInt ρ₂ hv₁
    exact ⟨_, .binOpArithSym hm hbop e₀ e₁ hv₀ hv₁ hsym hfresh ev₀ ev₁⟩
  | binOpCmpSym hm hbop h₀ h₁ hv₀ hv₁ hsym hfresh =>
    subst hΩ₀; obtain ⟨ρ₁, e₀⟩ := h₀.exists_env hwf
    obtain ⟨ρ₂, e₁⟩ := h₁.exists_env (e₀.preserves_rhoWF hwf)
    obtain ⟨hv₀?, ev₀⟩ := EvalVal.exists_of_isIntOrSymInt ρ₁ hv₀
    obtain ⟨hv₁?, ev₁⟩ := EvalVal.exists_of_isIntOrSymInt ρ₂ hv₁
    exact ⟨_, .binOpCmpSym hm hbop e₀ e₁ hv₀ hv₁ hsym hfresh ev₀ ev₁⟩

theorem EvalArgs.exists_env {m : SymMode} {S₀ : EnvState} {Ω₁ : State} {ops : List Operand} {vs : List Val}
    (h : EvalArgs m S₀.Ω ops vs Ω₁) (hwf : S₀.RhoWF) :
    ∃ ρ₁, EvalArgsEnv m S₀ ops vs (S₀.stepTo Ω₁ ρ₁) := by
  generalize hΩ₀ : S₀.Ω = Ω₀ at h
  induction h generalizing S₀ with
  | nil _ => subst hΩ₀; exact ⟨S₀.ρ, .nil S₀⟩
  | cons hhead _ ih =>
    subst hΩ₀
    obtain ⟨ρ₁, hh⟩ := hhead.exists_env hwf
    obtain ⟨ρ₂, ht⟩ := ih (hh.preserves_rhoWF hwf) rfl
    exact ⟨ρ₂, .cons hh ht⟩

theorem BindShrReleasesEnv.toBindShrReleasesHLLC {Ω : State}
    {shrPairs : List (Unnamed × Loan × Ty)} {ρ ρ_out : HLLCEnv}
    (h : BindShrReleasesEnv Ω shrPairs ρ ρ_out) (k : HLLC.Expr) :
    ∃ k_shr, BindShrReleasesHLLC Ω shrPairs k k_shr := by
  induction h with
  | nil _ => exact ⟨k, .nil k⟩
  | cons heval _ ih =>
    obtain ⟨e_shr, he⟩ := heval.toTranslateValHLLC
    obtain ⟨k_rest, hrest⟩ := ih
    exact ⟨.letIn (anonVar _) e_shr k_rest, .cons he hrest⟩

/-- Any bundled `ReorgEnv` step projects unconditionally to a syntactic `ReorgHLLCM` step
on the underlying `State`s for any target continuation `k₁`. -/
theorem ReorgEnv.exists_hllc {m : SymMode} {S₀ S₁ : EnvState} (h : ReorgEnv m S₀ S₁) (k₁ : HLLC.Expr) :
    ∃ k₀, ReorgHLLCM m S₀.Ω S₁.Ω k₁ k₀ := by
  induction h generalizing k₁ with
  | endMutBorrow hloan hbor hnotInBor hnotInAbs hvalid hupd₁ hupd₂ _ hsize hplain_abs huniq hty =>
    exact ⟨_, .endMutBorrow hloan hbor hnotInBor hnotInAbs hvalid hupd₁ hupd₂ hsize hplain_abs huniq hty⟩
  | endSharedReservedBorrow hlook hv hnotInBor hnotInAbs hloan hupd =>
    exact ⟨k₁, .endSharedReservedBorrow hlook hv hnotInBor hnotInAbs hloan hupd⟩
  | endSharedLoan hlook hnoBor hupd hfres_abs huniq =>
    exact ⟨_, .endSharedLoan hlook hnoBor hupd hfres_abs huniq⟩
  | activateReserved hloan hbor hloanNotAbs hborNotAbs hvalid hnotInShr hclear₁ hclear₂ hnoLoan hupd₁ hupd₂ _ hsize hty =>
    exact ⟨k₁, .activateReserved hloan hbor hloanNotAbs hborNotAbs hvalid hnotInShr hclear₁ hclear₂ hnoLoan hupd₁ hupd₂ hsize hty⟩
  | expandPair hm hlook _ hfresh₀ hfresh₁ hne hupd huniq =>
    exact ⟨_, .expandPair hm hlook hfresh₀ hfresh₁ hne hupd huniq⟩
  | endAbstraction hm hA hrel happly huniq =>
    cases happly with
    | mk _ hshr_env =>
      obtain ⟨k_shr, hshr⟩ := hshr_env.toBindShrReleasesHLLC k₁
      exact ⟨_, .endAbstraction hm hA hrel hshr huniq⟩
  | seq _ _ ih₁ ih₂ =>
    obtain ⟨k_mid, h₂⟩ := ih₂ k₁
    obtain ⟨k₀, h₁⟩ := ih₁ k_mid
    exact ⟨k₀, .seq h₁ h₂⟩
  | none =>
    exact ⟨k₁, .none⟩

end LeanDev.LLBCSharp
