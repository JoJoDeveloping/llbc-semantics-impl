/-
  Compilation from `LLBC` / `HLPL` (`LeanDev.LLBC`) to the Pointer Language `PL` (`LeanDev.PL`)
  (Section 3.3 and Appendix B of arXiv:2404.02680).
-/
import LeanDev.LLBC.Syntax
import LeanDev.PL.Syntax

namespace LeanDev.PL

/-- Static cell offset of an `LLBC` field projection `f` within a value of type `τ`. -/
def compileFieldOffset (τ : LLBC.Ty) : LLBC.Field → Offset
  | .fst => 0
  | .snd => τ.fstSize
  | .left => 1
  | .right => 1

/-- Compile an `LLBC` place to a `PL` place. -/
def compilePlace : LLBC.Place → PL.Place
  | .var x _ => .var x
  | .deref p => .deref (compilePlace p)
  | .proj p f => .proj (compilePlace p) (compileFieldOffset p.ty f)

/-- Compile an `LLBC` literal constant to a `PL` literal constant. -/
def compileLit : LLBC.Lit → PL.Lit
  | .bool b => .int (if b then 1 else 0)
  | .int n => .int n
  | .unit => .unit

/-- Compile an `LLBC` operand to a `PL` operand. -/
def compileOperand : LLBC.Operand → PL.Operand
  | .move p | .copy p => .copy (compilePlace p) p.ty.sizeof
  | .lit l => .lit (compileLit l)
  | .left op τ₁ => .left (compileOperand op) τ₁.sizeof
  | .right op τ₀ => .right (compileOperand op) τ₀.sizeof
  | .pair op₀ op₁ => .pair (compileOperand op₀) (compileOperand op₁)

/-- Compile an `LLBC` unary operator to a `PL` unary operator. -/
def compileUnOp : LLBC.UnOp → PL.UnOp
  | .neg => .neg
  | .not => .not

/-- Compile an `LLBC` binary operator to a `PL` binary operator. -/
def compileBinOp : LLBC.BinOp → PL.BinOp
  | .add => .add
  | .sub => .sub
  | .mul => .mul
  | .le => .le
  | .eq => .eq

/-- Compile an `HLPL` rvalue to a `PL` rvalue. -/
def compileRval : LLBC.Rval → PL.Rval
  | .op o => .op (compileOperand o)
  | .unop uop o => .unop (compileUnOp uop) (compileOperand o)
  | .binop bop o₀ o₁ => .binop (compileBinOp bop) (compileOperand o₀) (compileOperand o₁)
  | .mutBorrow p => .rawPtr (compilePlace p)
  | .sharedBorrow p => .rawPtr (compilePlace p)
  | .reservedBorrow p => .rawPtr (compilePlace p)
  | .rawPtr p => .rawPtr (compilePlace p)

/-- Compile a typed variable declaration `(x, τ)` from `LLBC` to `PL`. -/
def compileVarDecl (xt : Var × LLBC.Ty) : Var × Nat :=
  (xt.1, xt.2.sizeof)

/-- Compile an `HLPL` statement to a `PL` statement. -/
def compileStmt : LLBC.Stmt → PL.Stmt
  | .skip => .skip
  | .seq s₀ s₁ => .seq (compileStmt s₀) (compileStmt s₁)
  | .assign p rv => .assign (compilePlace p) (compileRval rv)
  | .ite cond s₀ s₁ => .ite (compileOperand cond) (compileStmt s₀) (compileStmt s₁)
  | .matchSum p s₀ s₁ => .ite (.copy (compilePlace p) 1) (compileStmt s₁) (compileStmt s₀)
  | .output p => .output (compilePlace p)
  | .ret => .ret
  | .panic => .panic
  | .abort => .abort
  | .loop s => .loop (compileStmt s)
  | .brk i => .brk i
  | .cont i => .cont i
  | .call dest fnName args onUnwind =>
    .call (compilePlace dest) fnName (args.map compileOperand) (compileStmt onUnwind)

/-- Compile an `HLPL` function declaration to a `PL` function declaration. -/
def compileFunDecl (d : LLBC.FunDecl) : PL.FunDecl where
  name := d.name
  params := d.params.map Prod.fst
  locals := d.locals.map compileVarDecl
  retVar := d.retVar
  retSz := d.retTy.sizeof
  body := compileStmt d.body

/-- Compile an `HLPL` program to a `PL` program. -/
def compileProg (prog : LLBC.Prog) : PL.Prog :=
  prog.map compileFunDecl

@[simp]
theorem compileProg_findFun? (prog : LLBC.Prog) (f : FunName) :
    (compileProg prog).findFun? f = (prog.findFun? f).map compileFunDecl := by
  induction prog with
  | nil => rfl
  | cons d ds ih =>
    simp only [compileProg, Prog.findFun?, LLBC.Prog.findFun?, List.map_cons, List.find?_cons, compileFunDecl]
    cases d.name == f <;> first | exact ih | rfl

/-! ## End-to-End Composed Compilation (`LLBC → HLPL → PL`) -/

end LeanDev.PL
