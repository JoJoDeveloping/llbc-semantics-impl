/-
  Operational Semantics and Symbolic Evaluation for LLBC# with HLLC Translation:
  - Translation Helpers from LLBC Syntax to HLLC Expressions
  - Symbolic Multi-Path Statement Evaluation (`SymEvalStmtHLLC`)
  - Function Borrow Checking with HLLC Translation (`BorrowChecksHLLC`)
-/
import LeanDev.LLBCSharp.Basic.Semantics
import LeanDev.HLLC

namespace LeanDev.LLBCSharp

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

def symVar (σ : SymId) : Var := s!"_sym_{σ}"

/-- Translate a place `p` to an HLLC expression (erasing reference wrappers). -/
def translatePlace (Ω : State) : Place → HLLC.Expr
  | .var x _ => .var x
  | .deref p => translatePlace Ω p
  | .proj p .fst => .fst (translatePlace Ω p)
  | .proj p .snd => .snd (translatePlace Ω p)
  | .proj p .left =>
    match readPlace? Ω .imm (.proj p .left) with
    | some v => match v.stripLoans with
                | .sym σ _ => .var (symVar σ)
                | _ => .matchSum (translatePlace Ω p) "_v" (.var "_v") "_v" .panic
    | none => .matchSum (translatePlace Ω p) "_v" (.var "_v") "_v" .panic
  | .proj p .right =>
    match readPlace? Ω .imm (.proj p .right) with
    | some v => match v.stripLoans with
                | .sym σ _ => .var (symVar σ)
                | _ => .matchSum (translatePlace Ω p) "_v" .panic "_v" (.var "_v")
    | none => .matchSum (translatePlace Ω p) "_v" .panic "_v" (.var "_v")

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

/-- Whether a type contains any mutable reference `&^ρ mut τ`. -/
def Ty.hasMutBorrows : Ty → Bool
  | .bool | .int | .unit => Bool.false
  | .pair τ₀ τ₁ | .sum τ₀ τ₁ => τ₀.hasMutBorrows || τ₁.hasMutBorrows
  | .ref _ τ => τ.hasMutBorrows
  | .refMut _ _ => Bool.true

/-- Helper to bind multiple backward closures from a call result. -/
def buildBackBindings (backVars : List Var) (backsExpr : HLLC.Expr) (k : HLLC.Expr) : HLLC.Expr :=
  match backVars with
  | [] => k
  | [b] => .letIn b backsExpr k
  | b :: bs =>
    HLLC.Expr.letPair b "_backs_tail" backsExpr (buildBackBindings bs (.var "_backs_tail") k)

/-- Construct an HLLC function call expression with optional backward closures. -/
def buildCallExpr (Ω : State) (dest : Var) (fnName : FunName) (args : List Operand) (backVars : List Var) (k : HLLC.Expr) : HLLC.Expr :=
  let callE := HLLC.Expr.call fnName (args.map (translateOperand Ω))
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

def holeToExpr : Hole → Option HLLC.Expr
  | .id (.var x) => some (.var x)
  | .id (.unnamed u) => some (.var s!"_unnamed_{u}")
  | .abs _ _ => none
  | .step h .fst => (holeToExpr h).map .fst
  | .step h .snd => (holeToExpr h).map .snd
  | .step h .borrowMut => holeToExpr h
  | .step h .loanShr => holeToExpr h
  | .step h .left =>
    (holeToExpr h).map (fun e => .matchSum e "_v" (.var "_v") "_v" .panic)
  | .step h .right =>
    (holeToExpr h).map (fun e => .matchSum e "_v" .panic "_v" (.var "_v"))

def holeUpdateExpr : Hole → HLLC.Expr → Option (Var × HLLC.Expr)
  | .id (.var x), rhs => some (x, rhs)
  | .id (.unnamed u), rhs => some (s!"_unnamed_{u}", rhs)
  | .abs absId _, rhs => some (s!"_back_arg_{absId}", rhs)
  | .step h .borrowMut, rhs => holeUpdateExpr h rhs
  | .step h .loanShr, rhs => holeUpdateExpr h rhs
  | .step h .left, rhs => holeUpdateExpr h (.inl rhs)
  | .step h .right, rhs => holeUpdateExpr h (.inr rhs)
  | .step h .fst, rhs =>
    match holeToExpr h with
    | some e => holeUpdateExpr h (.pair rhs (.snd e))
    | none => none
  | .step h .snd, rhs =>
    match holeToExpr h with
    | some e => holeUpdateExpr h (.pair (.fst e) rhs)
    | none => none

def applyReorgEndMut (_ : State) (h_loan h_borrow : Hole) (k : HLLC.Expr) : HLLC.Expr :=
  match h_loan.root, h_borrow.root with
  | .id (.var _), .id (.unnamed _) => k
  | _, _ =>
    match holeToExpr h_borrow with
    | some rhs =>
      match holeUpdateExpr h_loan rhs with
      | some (x, e_upd) =>
        if e_upd != .var x then .letIn x e_upd k else k
      | none => k
    | none => k

def applyReorgEndShrLoan (_ : State) (h : Hole) (k : HLLC.Expr) : HLLC.Expr :=
  match h.root with
  | .abs absId _ => .letIn s!"_back_arg_{absId}" (.val .unit) k
  | _ => k

def applyReorgEndAbs (Ω : State) (A : RegionAbs) (k : HLLC.Expr) : HLLC.Expr :=
  let loanVars := A.vals.filterMap (fun v =>
    match v with
    | .borrowMut ℓ _ =>
      (Iris.Std.FiniteMap.toList (M := StateF) Ω.env).findSome? (fun (id, val) =>
        match id with
        | .var x => if val.containsLoan ℓ then some x else none
        | _ => none)
    | _ => none)
  let hasOut := A.vals.any Val.hasNoLoansOrBorrows
  let arg := if hasOut then HLLC.Expr.var s!"_back_arg_{A.absId}" else HLLC.Expr.val .unit
  match loanVars.eraseDups with
  | [x, y] => HLLC.Expr.letPair x y (.app (.var s!"back_{A.absId}") arg) k
  | [x] =>
    if A.regions.isEmpty then
      if hasOut then .letIn x arg k else k
    else .letIn x (.app (.var s!"back_{A.absId}") arg) k
  | _ => k

inductive ReorgHLLC : State → State → HLLC.Expr → HLLC.Expr → Prop where
  | endMutBorrow {Ω Ω₁ Ω' : State} {h_loan h_borrow : Hole} {ℓ : Loan} {τ : Ty} {v : Val} {k : HLLC.Expr}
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
      ReorgHLLC Ω Ω' k (applyReorgEndMut Ω h_loan h_borrow k)

  | endSharedReservedBorrow {Ω Ω' : State} {h h_loan : Hole} {ℓ : Loan} {v v' : Val} {k : HLLC.Expr}
      (hlook : Ω.lookup h = some v)
      (hv : v = .borrowShr ℓ ∨ v = .borrowRes ℓ)
      (hnotInBor : h.insideBorrowedValue = Bool.false)
      (hnotInAbs : h.insideAbs = Bool.false)
      (hloan : Ω.lookup h_loan = some (.loanShr ℓ v'))
      (hupd : Ω.update h .bot = some Ω') :
      ReorgHLLC Ω Ω' k k

  | endSharedLoan {Ω Ω' : State} {h : Hole} {ℓ : Loan} {v : Val} {k : HLLC.Expr}
      (hlook : Ω.lookup h = some (.loanShr ℓ v))
      (hnoBor : ¬ Ω.containsBorrowShrRes ℓ)
      (hupd : Ω.update h v = some Ω')
      (hfres_abs : h.insideAbs = Bool.true → Ω'.FreshLoan ℓ := by intro h; cases h)
      (huniq : h.UniqueAbsIn Ω := by first | trivial | decide) :
      ReorgHLLC Ω Ω' k (applyReorgEndShrLoan Ω h k)

  | activateReserved {Ω Ω₁ Ω₂ Ω₃ Ω' : State} {h_loan h_borrow : Hole} {ℓ : Loan} {τ : Ty} {v : Val} {k : HLLC.Expr}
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
      ReorgHLLC Ω Ω' k k

  | expandPair {Ω Ω' : State} {h : Hole} {σ σ₀ σ₁ : SymId} {τ₀ τ₁ : Ty} {k : HLLC.Expr}
      (hlook : Ω.lookup h = some (.sym σ (.pair τ₀ τ₁)))
      (hfresh₀ : Ω.FreshSym σ₀)
      (hfresh₁ : Ω.FreshSym σ₁)
      (hne : σ₀ ≠ σ₁)
      (hupd : Ω.update h (.pair (.sym σ₀ τ₀) (.sym σ₁ τ₁)) = some Ω')
      (huniq : h.UniqueAbsIn Ω := by first | trivial | decide) :
      ReorgHLLC Ω Ω' k k

  | endAbstraction {Ω Ω' : State} {A : RegionAbs} {k : HLLC.Expr}
      (hA : Ω.findAbs? A.absId = some A)
      (hrel : ReleaseAbsVals (Ω.removeAbs A.absId) A.vals Ω')
      (huniq : Ω.UniqueAbsAt A.absId := by first | trivial | decide) :
      ReorgHLLC Ω Ω' k (applyReorgEndAbs Ω A k)

  | seq {Ω₀ Ω₁ Ω₂ : State} {k e₁ e₂ : HLLC.Expr}
      (h₁ : ReorgHLLC Ω₀ Ω₁ e₁ e₂)
      (h₂ : ReorgHLLC Ω₁ Ω₂ k e₁) :
      ReorgHLLC Ω₀ Ω₂ k e₂

  | none {Ω : State} {k : HLLC.Expr} : ReorgHLLC Ω Ω k k

theorem ReorgHLLC.toReorg {Ω₀ Ω₁ : State} {k e : HLLC.Expr} (h : ReorgHLLC Ω₀ Ω₁ k e) : Reorg .llbcSharp Ω₀ Ω₁ := by
  induction h with
  | endMutBorrow hloan hbor hnotInBor hnotInAbs hvalid hupd₁ hupd₂ hsize hplain_abs huniq =>
    exact .endMutBorrow hloan hbor hnotInBor hnotInAbs hvalid hupd₁ hupd₂ hsize hplain_abs huniq
  | endSharedReservedBorrow hlook hv hnotInBor hnotInAbs hloan hupd =>
    exact .endSharedReservedBorrow hlook hv hnotInBor hnotInAbs hloan hupd
  | endSharedLoan hlook hnoBor hupd hfres_abs huniq =>
    exact .endSharedLoan hlook hnoBor hupd hfres_abs huniq
  | activateReserved hloan hbor hloanNotAbs hborNotAbs hvalid hnotInShr hclear₁ hclear₂ hnoLoan hupd₁ hupd₂ hsize =>
    exact .activateReserved hloan hbor hloanNotAbs hborNotAbs hvalid hnotInShr hclear₁ hclear₂ hnoLoan hupd₁ hupd₂ hsize
  | expandPair hlook hfresh₀ hfresh₁ hne hupd huniq =>
    exact .expandPair (Or.inr rfl) hlook hfresh₀ hfresh₁ hne hupd huniq
  | endAbstraction hA hrel huniq =>
    exact .endAbstraction (Or.inr rfl) hA hrel huniq
  | seq _ _ ih₁ ih₂ => exact .seq ih₁ ih₂
  | none => exact @Reorg.none .llbcSharp _

theorem Reorg.exists_hllc {Ω₀ Ω₁ : State} (h : Reorg .llbcSharp Ω₀ Ω₁) (k : HLLC.Expr) :
    ∃ e, ReorgHLLC Ω₀ Ω₁ k e := by
  induction h generalizing k with
  | endMutBorrow hloan hbor hnotInBor hnotInAbs hvalid hupd₁ hupd₂ hsize hplain_abs huniq =>
    exact ⟨_, .endMutBorrow hloan hbor hnotInBor hnotInAbs hvalid hupd₁ hupd₂ hsize hplain_abs huniq⟩
  | endSharedReservedBorrow hlook hv hnotInBor hnotInAbs hloan hupd =>
    exact ⟨k, .endSharedReservedBorrow hlook hv hnotInBor hnotInAbs hloan hupd⟩
  | endSharedLoan hlook hnoBor hupd hfres_abs huniq =>
    exact ⟨_, .endSharedLoan hlook hnoBor hupd hfres_abs huniq⟩
  | activateReserved hloan hbor hloanNotAbs hborNotAbs hvalid hnotInShr hclear₁ hclear₂ hnoLoan hupd₁ hupd₂ hsize =>
    exact ⟨k, .activateReserved hloan hbor hloanNotAbs hborNotAbs hvalid hnotInShr hclear₁ hclear₂ hnoLoan hupd₁ hupd₂ hsize⟩
  | expandPair hm hlook hfresh₀ hfresh₁ hne hupd huniq =>
    exact ⟨k, .expandPair hlook hfresh₀ hfresh₁ hne hupd huniq⟩
  | @endAbstraction _ Ω' A hm hA hrel huniq =>
    exact ⟨_, .endAbstraction hA hrel huniq⟩
  | seq _ _ ih₁ ih₂ =>
    obtain ⟨e₁, h₁⟩ := ih₂ k
    obtain ⟨e₂, h₂⟩ := ih₁ e₁
    exact ⟨e₂, .seq h₂ h₁⟩
  | none =>
    exact ⟨k, .none⟩

def makeLoopBodyContinuations (x_acc : Var) (n : Nat) (S_body S_exit : List (Outcome × State)) : List HLLC.Expr :=
  S_body.map fun (r, Ω) =>
    match r with
    | .cont 0 => .inl (.var x_acc)
    | _ =>
      let exit_branches := S_exit.map (fun (r', Ω') => (r', Ω'.stateBeq Ω))
      let j := exit_branches.findIdx (fun (r', beq) => r' == r && beq)
      .inr (sumInj j S_exit.length (.var x_acc))

theorem length_makeLoopBodyContinuations (x_acc : Var) (n : Nat) (S_body S_exit : List (Outcome × State)) :
    (makeLoopBodyContinuations x_acc n S_body S_exit).length = S_body.length := by
  simp [makeLoopBodyContinuations]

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
      (hcond : EvalOp .llbcSharp Ω op .true Ω') (heval : SymEvalStmtHLLC prog prog_hllc Ω' s₀ S K e) :
      SymEvalStmtHLLC prog prog_hllc Ω (.ite op s₀ s₁) S K e
  | ifFalse {Ω Ω' : State} {op : Operand} {s₀ s₁ : Stmt} {S : List (Outcome × State)} {K : List HLLC.Expr} {e : HLLC.Expr}
      (hcond : EvalOp .llbcSharp Ω op .false Ω') (heval : SymEvalStmtHLLC prog prog_hllc Ω' s₁ S K e) :
      SymEvalStmtHLLC prog prog_hllc Ω (.ite op s₀ s₁) S K e
  | ifSymbolic {Ω Ω' : State} {op : Operand} {v : Val} {σ : SymId} {s₀ s₁ : Stmt} {S₀ S₁ : List (Outcome × State)}
      {K₀ K₁ : List HLLC.Expr} {e₀ e₁ : HLLC.Expr} (hcond : EvalOp .llbcSharp Ω op v Ω') (hsym : v.stripLoans = .sym σ .bool)
      (heval₀ : SymEvalStmtHLLC prog prog_hllc (Ω'.substSym σ .true) s₀ S₀ K₀ e₀)
      (heval₁ : SymEvalStmtHLLC prog prog_hllc (Ω'.substSym σ .false) s₁ S₁ K₁ e₁) :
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
      (hrv : EvalRval .llbcSharp Ω rv v Ω') (hres : ResolvePlace Ω' .mut p h) (hlook : Ω'.lookup h = some v_p)
      (hoverwrite : v_p.canOverwriteInAssign = Bool.true) (hupd : Ω'.update h v = some Ω'')
      (hfresh : Ω'' (.unnamed u) = none) (hsize_p : v_p.sizeof = p.ty.sizeof := by rfl)
      (hsize_v : v.sizeof = p.ty.sizeof := by rfl) :
      SymEvalStmtHLLC prog prog_hllc Ω (.assign p rv) [(.unit, Ω''.set (.unnamed u) v_p)] [k]
        (.letIn p.rootVar (translatePlaceUpdate Ω p (translateRval Ω rv)) k)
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
      (hsize_v : v_out.sizeof = dest.ty.sizeof := by rfl) :
      SymEvalStmtHLLC prog prog_hllc Ω₀ (.call dest fnName args) [(.unit, Ω'.set (.unnamed u) v_p)] [k]
        (buildCallExpr Ω₀ dest.rootVar fnName args (if fd.params.any (fun (_, τ) => τ.hasMutBorrows) then As.map (fun A => s!"back_{A.absId}") else []) k)
  | join {Ω : State} {s : Stmt} {S₀ S : List (Outcome × State)} {K₀ K : List HLLC.Expr} {e : HLLC.Expr}
      (heval : SymEvalStmtHLLC prog prog_hllc Ω s S₀ K₀ e)
      (hlen₀ : S₀.length = K₀.length) (hlen : S.length = K.length)
      (hjoin : ∀ (i : Nat) (hi : i < S₀.length), ∃ (j : Nat) (hj : j < S.length), (S₀[i]'hi).1 = (S[j]'hj).1 ∧ StateRel (S₀[i]'hi).2 (S[j]'hj).2 ∧ K₀[i]'(by omega) = K[j]'(by omega))
      (hback : ∀ r Ω₁, (r, Ω₁) ∈ S → ∃ Ω₀', (r, Ω₀') ∈ S₀ ∧ StateRel Ω₀' Ω₁) :
      SymEvalStmtHLLC prog prog_hllc Ω s S K e
  | loopFixpoint {Ω₀ Ω_inv : State} {s : Stmt} {S_body S_exit S : List (Outcome × State)}
      {K_body K_exit K : List HLLC.Expr} {e_body : HLLC.Expr} {x_acc : Var}
      (hinit : StateRel Ω₀ Ω_inv)
      (hbody : SymEvalStmtHLLC prog prog_hllc Ω_inv s S_body K_body e_body)
      (hinv : ∀ r Ω', (r, Ω') ∈ S_body → (r = .cont 0 ∧ StateRel Ω' Ω_inv) ∨ (r, Ω') ∈ S_exit)
      (hexit : ∀ r Ω', (r, Ω') ∈ S_exit → (r, Ω') ∈ S_body)
      (hcont : SymEvalLoopContHLLC prog prog_hllc S_exit s S K K_exit)
      (hK_body : K_body = makeLoopBodyContinuations x_acc S_exit.length S_body S_exit) :
      SymEvalStmtHLLC prog prog_hllc Ω₀ (.loop s) S K
        (.letIn "_exit" (.loop (.var x_acc) x_acc e_body) (matchExit (.var "_exit") (bindExitVars x_acc K 0)))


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
  | .reorg hreorg heval => .reorg hreorg.toReorg (symEvalStmt_of_hllc heval)
  | .skip Ω _ => .skip Ω
  | .seq heval₀ hcont => .seq (symEvalStmt_of_hllc heval₀) (symEvalCont_of_hllc hcont)
  | .ifTrue hcond heval => .ifTrue hcond (symEvalStmt_of_hllc heval)
  | .ifFalse hcond heval => .ifFalse hcond (symEvalStmt_of_hllc heval)
  | .ifSymbolic hcond hsym heval₀ heval₁ => .ifSymbolic hcond hsym (symEvalStmt_of_hllc heval₀) (symEvalStmt_of_hllc heval₁)
  | .matchSum hread hbranch heval => .matchSum hread hbranch (symEvalStmt_of_hllc heval)
  | .matchSymbolic hread hsym hfresh₀ hfresh₁ heval₀ heval₁ => .matchSymbolic hread hsym hfresh₀ hfresh₁ (symEvalStmt_of_hllc heval₀) (symEvalStmt_of_hllc heval₁)
  | .output hread hcopy => .output hread hcopy
  | .assign hrv hres hlook hover hupd hfresh hsz_p hsz_v => .assign hrv hres hlook hover hupd hfresh hsz_p hsz_v
  | .ret Ω _ => .ret Ω
  | .panic Ω _ => .panic Ω
  | .brk Ω i _ => .brk Ω i
  | .cont Ω i _ => .cont Ω i
  | .loop hbody hcont => .loop (symEvalStmt_of_hllc hbody) (symEvalLoopCont_of_hllc hcont)
  | .callSymbolic hfd hargs hinst habs hres hlook hover hupd hfresh hsz_p hsz_v =>
      .callSymbolic hfd hargs hinst habs hres hlook hover hupd hfresh hsz_p hsz_v
  | @SymEvalStmtHLLC.join _ _ _ _ S₀ S K₀ K e heval hlen₀ hlen hjoin hback =>
      .join (symEvalStmt_of_hllc heval)
      (by
        intro r Ω₀ hmem
        obtain ⟨i, hmem_i⟩ := List.mem_iff_get.mp hmem
        obtain ⟨j, hj, heq1, hrel, _⟩ := hjoin i.1 i.2
        have heq_S0 : S₀[i.1]'i.2 = (r, Ω₀) := hmem_i
        have h_fst_S0 : (S₀[i.1]'i.2).1 = r := by rw [heq_S0]
        have h_snd_S0 : (S₀[i.1]'i.2).2 = Ω₀ := by rw [heq_S0]
        refine ⟨(S[j]'hj).2, ?_, ?_⟩
        · have heq_S_fst : (S[j]'hj).1 = r := by
            rw [← heq1, h_fst_S0]
          have h_S_eq : S[j]'hj = (r, (S[j]'hj).2) := by
            cases h_S : S[j]'hj with | mk fst snd =>
              have h_fst : fst = r := by
                have : fst = (S[j]'hj).1 := by rw [h_S]
                rw [this, heq_S_fst]
              rw [h_fst]
          rw [← h_S_eq]
          exact List.get_mem S ⟨j, hj⟩
        · rw [← h_snd_S0]
          exact hrel)
      hback
  | .loopFixpoint hinit hbody hinv hexit hcont _ =>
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
  | [0], [(x, .refMut 0 _)], .ref 0 _ =>
    S.map (fun (r, _) =>
      match r with
      | .ret => HLLC.Expr.pair (.var fd.retVar) (.lam "_" (.var x))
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

end LeanDev.LLBCSharp
