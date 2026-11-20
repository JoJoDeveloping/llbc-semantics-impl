/-
  HLLC-Instrumented Operational Semantics and Symbolic Evaluation for LLBC, LLBC+, and LLBC#
  with Bundled HLLC Environments (`EnvState`) and Continuation Transformers:
  - Bundled Operand & Rvalue Evaluation (`CopyValEnv`, `EvalOpEnv`, `EvalRvalEnv`, `EvalArgsEnv`)
  - State Reorganization (`ReleaseAbsValsHLLC`, `ReorgHLLCM`, `ReorgHLLC`, `ReorgEnv`, `ReorgStarEnv`)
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
  | rawPtr (S : EnvState) (bi off : Nat) (τ : Ty) :
      CopyValEnv m S (.rawPtr bi off τ) (.rawPtr bi off τ) S.ρ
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
  | scalar _ _ | rawPtr _ _ _ _ | sharedBorrow _ _ _ | sym _ _ _ => rfl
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
  let hasMut := fd.hasMutSignature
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
  | .callSymbolic _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => rfl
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
  if fd.hasMutSignature then
    let backExprs := absIds.map (fun id => HLLC.Expr.var (backVar id))
    match backExprs with
    | [] => e_ret
    | _ => .pair e_ret (mkTupleExpr backExprs)
  else e_ret

/-- Extract the erased pointee types of mutable borrows `&^ρ mut τ` at region `ρ` in type `τ`. -/
def Ty.mutBorrowTysAt (ρ : RegionVar) : Ty → List HLLC.Ty
  | .bool | .int | .unit | .rawPtr _ => []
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
  if fd.hasMutSignature then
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
          StateRelHLLC Ω' Ω₁ (finalContHLLC fd absIds) (K[i]'(by omega)))) ∧
      (fd.params.any (fun (_, τ) => τ.hasShrBorrows) = Bool.true →
        Stmt.noEmitBackCalls prog fd.body = Bool.true)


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

theorem ReleaseAbsValsHLLC.abs_eq {Ω Ω' : State} {vs : List Val}
    {pairs : List (Unnamed × SymId × Ty)} {shrPairs : List (Unnamed × Loan × Ty)}
    (h : ReleaseAbsValsHLLC Ω vs Ω' pairs shrPairs) : Ω'.abs = Ω.abs := by
  induction h with
  | nil _ => rfl
  | plain _ _ ih | sharedBorrow _ _ ih | mutBorrow _ _ _ _ _ _ ih => exact ih

theorem CopyValEnv.noTmpVars {m : SymMode} {S : EnvState} {v v' : Val} {ρ' : HLLCEnv}
    (h : CopyValEnv m S v v' ρ') (hno : S.ρ.NoTmpVars) : ρ'.NoTmpVars := by
  induction h with
  | scalar _ _ | rawPtr _ _ _ _ | sharedBorrow _ _ _ => exact hno
  | sharedLoan _ ih | sumLeft _ ih | sumRight _ ih => exact ih hno
  | pair _ _ _ ih₀ ih₁ => exact ih₁ (ih₀ hno)
  | sym _ _ _ => exact HLLCEnv.noTmpVars_set hno (symVar_ne_tmpVar _) _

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
  | scalar _ _ | rawPtr _ _ _ _ | sharedBorrow _ _ _ =>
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

/-! ## 3. Equivalence for Value Copy, Operands, Rvalues, and Arguments (`CopyVal`, `EvalOp`, `EvalRval`, `EvalArgs`) -/

theorem CopyValEnv.toCopyVal {m : SymMode} {S : EnvState} {v v' : Val} {ρ' : HLLCEnv}
    (h : CopyValEnv m S v v' ρ') : CopyVal m S.Ω v v' := by
  induction h with
  | scalar _ l => exact .scalar l
  | rawPtr _ bi off τ => exact .rawPtr bi off τ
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


theorem CopyVal.exists_env_of_sym {m : SymMode} {S : EnvState} {v v' : Val}
    (h : CopyVal m S.Ω v v')
    (hsym : ∀ σ, v.containsSym σ = Bool.true → ∃ hv, S.ρ.lookup? (symVar σ) = some hv) :
    ∃ ρ', CopyValEnv m S v v' ρ' := by
  generalize hΩ : S.Ω = Ω at h
  induction h generalizing S with
  | scalar l => exact ⟨S.ρ, .scalar S l⟩
  | rawPtr bi off τ => exact ⟨S.ρ, .rawPtr S bi off τ⟩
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

end LeanDev.LLBCSharp
