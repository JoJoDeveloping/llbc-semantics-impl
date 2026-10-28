/-
  Compilation from `LLBC` / `HLPL` (`LeanDev.LLBC`) to the Pointer Language `PL` (`LeanDev.PL`)
  (Section 3.3 and Appendix B of arXiv:2404.02680).
-/
import LeanDev.LLBC.Compilation
import LeanDev.PL.Syntax

namespace LeanDev.PL

/-- Compile an `LLBC` type to a `PL` type. -/
def compileTy : LLBC.Ty → PL.Ty
  | .bool => .bool
  | .int => .int
  | .unit => .unit
  | .pair τ₀ τ₁ => .pair (compileTy τ₀) (compileTy τ₁)
  | .sum τ₀ τ₁ => .sum (compileTy τ₀) (compileTy τ₁)
  | .ref _ τ => .ptr (compileTy τ)
  | .refMut _ τ => .ptr (compileTy τ)

@[simp]
theorem compileTy_sizeof (τ : LLBC.Ty) :
    (compileTy τ).sizeof = τ.sizeof := by
  induction τ with
  | bool | int | unit | ref _ _ | refMut _ _ => rfl
  | pair τ₀ τ₁ ih₀ ih₁ => simp [compileTy, PL.Ty.sizeof, LLBC.Ty.sizeof, ih₀, ih₁]
  | sum τ₀ τ₁ ih₀ ih₁ => simp [compileTy, PL.Ty.sizeof, LLBC.Ty.sizeof, ih₀, ih₁]

@[simp]
theorem compileTy_derefTy (τ : LLBC.Ty) :
    (compileTy τ).derefTy = compileTy τ.derefTy := by
  cases τ <;> rfl

/-- Static cell offset of an `LLBC` field projection `f` within a value of type `τ`. -/
def compileFieldOffset (τ : LLBC.Ty) : LLBC.Field → Offset
  | .fst => 0
  | .snd => τ.fstSize
  | .left => 1
  | .right => 1

/-- Compile an `LLBC` place to a `PL` place. -/
def compilePlace : LLBC.Place → PL.Place
  | .var x τ => .var x (compileTy τ)
  | .deref p => .deref (compilePlace p)
  | .proj p f => .proj (compilePlace p) (compileFieldOffset p.ty f) (compileTy (p.ty.projTy f))

@[simp]
theorem compilePlace_ty (p : LLBC.Place) :
    (compilePlace p).ty = compileTy p.ty := by
  induction p with
  | var x τ => rfl
  | deref p ih => simp [compilePlace, LLBC.Place.ty, ih]
  | proj p f _ => rfl

@[simp]
theorem compilePlace_sizeof (p : LLBC.Place) :
    (compilePlace p).ty.sizeof = p.ty.sizeof := by
  simp [compilePlace_ty]

/-- Compile an `LLBC` literal constant to a `PL` literal constant. -/
def compileLit : LLBC.Lit → PL.Lit
  | .bool b => .bool b
  | .int n => .int n
  | .unit => .unit

/-- Compile an `LLBC` operand to a `PL` operand. -/
def compileOperand : LLBC.Operand → PL.Operand
  | .move p => .move (compilePlace p)
  | .copy p => .copy (compilePlace p)
  | .lit l => .lit (compileLit l)
  | .left op τ₁ => .left (compileOperand op) (compileTy τ₁)
  | .right op τ₀ => .right (compileOperand op) (compileTy τ₀)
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
def compileVarDecl (xt : Var × LLBC.Ty) : Var × PL.Ty :=
  (xt.1, compileTy xt.2)

/-- Compile an `HLPL` statement to a `PL` statement. -/
def compileStmt : LLBC.Stmt → PL.Stmt
  | .skip => .skip
  | .seq s₀ s₁ => .seq (compileStmt s₀) (compileStmt s₁)
  | .assign p rv => .assign (compilePlace p) (compileRval rv)
  | .ite cond s₀ s₁ => .ite (compileOperand cond) (compileStmt s₀) (compileStmt s₁)
  | .matchSum p s₀ s₁ => .matchSum (compilePlace p) (compileStmt s₀) (compileStmt s₁)
  | .output p => .output (compilePlace p)
  | .ret => .ret
  | .panic => .panic
  | .loop s => .loop (compileStmt s)
  | .brk i => .brk i
  | .cont i => .cont i
  | .call dest fnName args =>
    .call (compilePlace dest) fnName (args.map compileOperand)

/-- Compile an `HLPL` function declaration to a `PL` function declaration. -/
def compileFunDecl (d : LLBC.FunDecl) : PL.FunDecl where
  name := d.name
  params := d.params.map compileVarDecl
  locals := d.locals.map compileVarDecl
  retVar := d.retVar
  retTy := compileTy d.retTy
  body := compileStmt d.body

/-- Compile an `HLPL` program to a `PL` program. -/
def compileProg (prog : LLBC.Prog) : PL.Prog :=
  prog.map compileFunDecl

@[simp]
theorem compilePlace_renameVars (ren : Var → Var) (p : LLBC.Place) :
    compilePlace (p.renameVars ren) = (compilePlace p).renameVars ren := by
  induction p with
  | var _ _ => rfl
  | deref _ ih => simp [compilePlace, LLBC.Place.renameVars, PL.Place.renameVars, ih]
  | proj p f ih => simp [compilePlace, LLBC.Place.renameVars, PL.Place.renameVars, ih]

@[simp]
theorem compileOperand_renameVars (ren : Var → Var) (op : LLBC.Operand) :
    compileOperand (op.renameVars ren) = (compileOperand op).renameVars ren := by
  induction op with
  | move _ | copy _ | lit _ => simp [compileOperand, LLBC.Operand.renameVars, PL.Operand.renameVars]
  | left _ _ ih | right _ _ ih => simp [compileOperand, LLBC.Operand.renameVars, PL.Operand.renameVars, ih]
  | pair _ _ ih₀ ih₁ => simp [compileOperand, LLBC.Operand.renameVars, PL.Operand.renameVars, ih₀, ih₁]

@[simp]
theorem compileRval_renameVars (ren : Var → Var) (rv : LLBC.Rval) :
    compileRval (rv.renameVars ren) = (compileRval rv).renameVars ren := by
  cases rv <;> simp [compileRval, LLBC.Rval.renameVars, PL.Rval.renameVars]

@[simp]
theorem compileStmt_renameVars (ren : Var → Var) (s : LLBC.Stmt) :
    compileStmt (s.renameVars ren) = (compileStmt s).renameVars ren := by
  induction s with
  | skip | ret | panic | brk _ | cont _ => rfl
  | assign _ _ | output _ => simp [compileStmt, LLBC.Stmt.renameVars, PL.Stmt.renameVars]
  | seq _ _ ih₀ ih₁ | ite _ _ _ ih₀ ih₁ | matchSum _ _ _ ih₀ ih₁ =>
    simp [compileStmt, LLBC.Stmt.renameVars, PL.Stmt.renameVars, ih₀, ih₁]
  | loop _ ih => simp [compileStmt, LLBC.Stmt.renameVars, PL.Stmt.renameVars, ih]
  | call _ _ args =>
    simp [compileStmt, LLBC.Stmt.renameVars, PL.Stmt.renameVars, List.map_map, Function.comp_def]

@[simp]
theorem compileFunDecl_renameVars (ren : Var → Var) (d : LLBC.FunDecl) :
    compileFunDecl (d.renameVars ren) = (compileFunDecl d).renameVars ren := by
  cases d
  simp [compileFunDecl, LLBC.FunDecl.renameVars, PL.FunDecl.renameVars, compileVarDecl,
    List.map_map, Function.comp_def]

@[simp]
theorem shiftVar_eq_llbc (k : Nat) (x : Var) :
    PL.shiftVar k x = LLBC.shiftVar k x := rfl

@[simp]
theorem compileFunDecl_shiftVars (k : Nat) (d : LLBC.FunDecl) :
    compileFunDecl (d.shiftVars k) = (compileFunDecl d).shiftVars k := by
  cases k with
  | zero => rfl
  | succ k => exact compileFunDecl_renameVars (LLBC.shiftVar (k + 1)) d

@[simp]
theorem compileProg_findFun? (prog : LLBC.Prog) (f : FunName) :
    (compileProg prog).findFun? f = (prog.findFun? f).map compileFunDecl := by
  induction prog with
  | nil => rfl
  | cons d ds ih =>
    simp only [compileProg, Prog.findFun?, LLBC.Prog.findFun?, List.map_cons, List.find?_cons]
    have hname : (compileFunDecl d).name = d.name := rfl
    rw [hname]
    cases d.name == f
    · exact ih
    · rfl

/-! ## End-to-End Composed Compilation (`LLBC → HLPL → PL`) -/

/-- End-to-end compilation of an `LLBC` rvalue to `PL`, defined as the composition of
    `LLBC.compileToHLPLRval` (`LLBC → HLPL`) and `PL.compileRval` (`HLPL → PL`). -/
def compileLLBCToPLRval : LLBC.Rval → PL.Rval :=
  compileRval ∘ LLBC.compileToHLPLRval

/-- End-to-end compilation of an `LLBC` statement to `PL`, defined as the composition of
    `LLBC.compileToHLPLStmt` (`LLBC → HLPL`) and `PL.compileStmt` (`HLPL → PL`). -/
def compileLLBCToPLStmt : LLBC.Stmt → PL.Stmt :=
  compileStmt ∘ LLBC.compileToHLPLStmt

/-- End-to-end compilation of an `LLBC` function declaration to `PL`, defined as the composition of
    `LLBC.compileToHLPLFunDecl` (`LLBC → HLPL`) and `PL.compileFunDecl` (`HLPL → PL`). -/
def compileLLBCToPLFunDecl : LLBC.FunDecl → PL.FunDecl :=
  compileFunDecl ∘ LLBC.compileToHLPLFunDecl

/-- End-to-end compilation of an `LLBC` program to `PL`, defined as the composition of
    `LLBC.compileToHLPLProg` (`LLBC → HLPL`) and `PL.compileProg` (`HLPL → PL`). -/
def compileLLBCToPLProg : LLBC.Prog → PL.Prog :=
  compileProg ∘ LLBC.compileToHLPLProg

@[simp]
theorem compileLLBCToPLStmt_apply (s : LLBC.Stmt) :
    compileLLBCToPLStmt s = compileStmt (LLBC.compileToHLPLStmt s) := rfl

/-- Compile an `LLBC` statement outcome to a `PL` statement outcome. -/
def compileOutcome : LLBC.Outcome → PL.Outcome
  | .unit => .unit
  | .ret => .ret
  | .panic => .panic
  | .brk i => .brk i
  | .cont i => .cont i

@[simp]
theorem compileOutcome_inj {r₁ r₂ : LLBC.Outcome} :
    compileOutcome r₁ = compileOutcome r₂ ↔ r₁ = r₂ := by
  cases r₁ <;> cases r₂ <;> simp [compileOutcome]

@[simp]
theorem compileOutcome_ne_unit_iff {r : LLBC.Outcome} :
    compileOutcome r ≠ .unit ↔ r ≠ .unit := by
  cases r <;> simp [compileOutcome]

end LeanDev.PL
