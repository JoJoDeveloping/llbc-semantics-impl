/-
  Compilation, Decompilation, and Semantic Equivalence Between
  `LeanDev.LLBC` (mode `.llbc`) and `LeanDev.LLBCSharp` (mode `.llbc`).

  This module provides:
  1. Syntax compilation functions (`compileTy`, `compileField`, `compilePlace`,
     `compileOperand`, `compileRval`, `compileStmt`, `compileFunDecl`, `compileProg`)
     and their exact inverses (`decompile*`), with round-trip identity theorems.
  2. Value, hole, and state translations (`compileVal`, `decompileVal`, `translateVal`,
     `untranslateVal`, `compileState`, `decompileState`, `translateState`, `untranslateState`)
     between pure `LLBC` states in `LeanDev.LLBC` and concrete states in `LeanDev.LLBCSharp`.
  3. Full semantic coincidence theorems between `LeanDev.LLBC` (in `.llbc` mode) and
     `LeanDev.LLBCSharp` (in `.llbc` mode) for `ResolvePlace`, `ReadPlace`, `CopyVal`,
     `EvalOp`, `EvalRval`, `Reorg`, `StepEvalStmt`, and `Diverges`.
-/
import LeanDev.LLBC.Semantics
import LeanDev.LLBCSharp.Simulation

namespace LeanDev.LLBCSharp

/-! ## 1. Syntax Compilation and Decompilation Functions -/

/-- Compile an environment identifier from `LeanDev.LLBC` to `LeanDev.LLBCSharp`. -/
def compileIdent : LeanDev.LLBC.Ident → LeanDev.LLBCSharp.Ident
  | .var x => .var x
  | .unnamed i => .unnamed i

/-- Decompile an environment identifier from `LeanDev.LLBCSharp` to `LeanDev.LLBC`. -/
def decompileIdent : LeanDev.LLBCSharp.Ident → LeanDev.LLBC.Ident
  | .var x => .var x
  | .unnamed i => .unnamed i

@[simp]
theorem decompileIdent_compileIdent (id : LeanDev.LLBC.Ident) :
    decompileIdent (compileIdent id) = id := by
  cases id <;> rfl

@[simp]
theorem compileIdent_decompileIdent (id : LeanDev.LLBCSharp.Ident) :
    compileIdent (decompileIdent id) = id := by
  cases id <;> rfl

theorem compileIdent_injective : Function.Injective compileIdent := by
  intro a b h; simpa using congrArg decompileIdent h

theorem decompileIdent_injective : Function.Injective decompileIdent := by
  intro a b h; simpa using congrArg compileIdent h

/-- Compile a projection field from `LeanDev.LLBC` to `LeanDev.LLBCSharp`. -/
def compileField : LeanDev.LLBC.Field → LeanDev.LLBCSharp.Field
  | .fst => .fst
  | .snd => .snd
  | .left => .left
  | .right => .right

/-- Decompile a projection field from `LeanDev.LLBCSharp` to `LeanDev.LLBC`. -/
def decompileField : LeanDev.LLBCSharp.Field → LeanDev.LLBC.Field
  | .fst => .fst
  | .snd => .snd
  | .left => .left
  | .right => .right

@[simp]
theorem decompileField_compileField (f : LeanDev.LLBC.Field) :
    decompileField (compileField f) = f := by
  cases f <;> rfl

@[simp]
theorem compileField_decompileField (f : LeanDev.LLBCSharp.Field) :
    compileField (decompileField f) = f := by
  cases f <;> rfl

/-- Compile a type from `LeanDev.LLBC` to `LeanDev.LLBCSharp`. -/
def compileTy : LeanDev.LLBC.Ty → LeanDev.LLBCSharp.Ty
  | .bool => .bool
  | .int => .int
  | .unit => .unit
  | .pair τ₀ τ₁ => .pair (compileTy τ₀) (compileTy τ₁)
  | .sum τ₀ τ₁ => .sum (compileTy τ₀) (compileTy τ₁)
  | .ref ρ τ => .ref ρ (compileTy τ)
  | .refMut ρ τ => .refMut ρ (compileTy τ)

/-- Decompile a type from `LeanDev.LLBCSharp` to `LeanDev.LLBC`. -/
def decompileTy : LeanDev.LLBCSharp.Ty → LeanDev.LLBC.Ty
  | .bool => .bool
  | .int => .int
  | .unit => .unit
  | .pair τ₀ τ₁ => .pair (decompileTy τ₀) (decompileTy τ₁)
  | .sum τ₀ τ₁ => .sum (decompileTy τ₀) (decompileTy τ₁)
  | .ref ρ τ => .ref ρ (decompileTy τ)
  | .refMut ρ τ => .refMut ρ (decompileTy τ)

@[simp]
theorem decompileTy_compileTy (τ : LeanDev.LLBC.Ty) :
    decompileTy (compileTy τ) = τ := by
  induction τ <;> simp [compileTy, decompileTy, *]

@[simp]
theorem compileTy_decompileTy (τ : LeanDev.LLBCSharp.Ty) :
    compileTy (decompileTy τ) = τ := by
  induction τ <;> simp [compileTy, decompileTy, *]

@[simp]
theorem compileTy_sizeof (τ : LeanDev.LLBC.Ty) :
    (compileTy τ).sizeof = τ.sizeof := by
  induction τ <;> simp [compileTy, Ty.sizeof, LeanDev.LLBC.Ty.sizeof, *]

@[simp]
theorem decompileTy_sizeof (τ : LeanDev.LLBCSharp.Ty) :
    (decompileTy τ).sizeof = τ.sizeof := by
  induction τ <;> simp [decompileTy, Ty.sizeof, LeanDev.LLBC.Ty.sizeof, *]

@[simp]
theorem compileTy_fstSize (τ : LeanDev.LLBC.Ty) :
    (compileTy τ).fstSize = τ.fstSize := by
  cases τ <;> simp [compileTy, Ty.fstSize, LeanDev.LLBC.Ty.fstSize]

@[simp]
theorem decompileTy_fstSize (τ : LeanDev.LLBCSharp.Ty) :
    (decompileTy τ).fstSize = τ.fstSize := by
  cases τ <;> simp [decompileTy, Ty.fstSize, LeanDev.LLBC.Ty.fstSize]

@[simp]
theorem compileTy_derefTy (τ : LeanDev.LLBC.Ty) :
    (compileTy τ).derefTy = compileTy τ.derefTy := by
  cases τ <;> rfl

@[simp]
theorem decompileTy_derefTy (τ : LeanDev.LLBCSharp.Ty) :
    (decompileTy τ).derefTy = decompileTy τ.derefTy := by
  cases τ <;> rfl

@[simp]
theorem compileTy_projTy (τ : LeanDev.LLBC.Ty) (f : LeanDev.LLBC.Field) :
    (compileTy τ).projTy (compileField f) = compileTy (τ.projTy f) := by
  cases τ <;> cases f <;> rfl

@[simp]
theorem decompileTy_projTy (τ : LeanDev.LLBCSharp.Ty) (f : LeanDev.LLBCSharp.Field) :
    (decompileTy τ).projTy (decompileField f) = decompileTy (τ.projTy f) := by
  cases τ <;> cases f <;> rfl

/-- Compile a `(Var × Ty)` pair from `LeanDev.LLBC` to `LeanDev.LLBCSharp`. -/
def compileVarTy (xt : Var × LeanDev.LLBC.Ty) : Var × LeanDev.LLBCSharp.Ty :=
  (xt.1, compileTy xt.2)

/-- Decompile a `(Var × Ty)` pair from `LeanDev.LLBCSharp` to `LeanDev.LLBC`. -/
def decompileVarTy (xt : Var × LeanDev.LLBCSharp.Ty) : Var × LeanDev.LLBC.Ty :=
  (xt.1, decompileTy xt.2)

@[simp]
theorem decompileVarTy_compileVarTy (xt : Var × LeanDev.LLBC.Ty) :
    decompileVarTy (compileVarTy xt) = xt := by
  cases xt; simp [compileVarTy, decompileVarTy]

@[simp]
theorem compileVarTy_decompileVarTy (xt : Var × LeanDev.LLBCSharp.Ty) :
    compileVarTy (decompileVarTy xt) = xt := by
  cases xt; simp [compileVarTy, decompileVarTy]

/-- Compile a place from `LeanDev.LLBC` to `LeanDev.LLBCSharp`. -/
def compilePlace : LeanDev.LLBC.Place → LeanDev.LLBCSharp.Place
  | .var x τ => .var x (compileTy τ)
  | .deref p => .deref (compilePlace p)
  | .proj p f => .proj (compilePlace p) (compileField f)

/-- Decompile a place from `LeanDev.LLBCSharp` to `LeanDev.LLBC`. -/
def decompilePlace : LeanDev.LLBCSharp.Place → LeanDev.LLBC.Place
  | .var x τ => .var x (decompileTy τ)
  | .deref p => .deref (decompilePlace p)
  | .proj p f => .proj (decompilePlace p) (decompileField f)

@[simp]
theorem decompilePlace_compilePlace (p : LeanDev.LLBC.Place) :
    decompilePlace (compilePlace p) = p := by
  induction p <;> simp [compilePlace, decompilePlace, *]

@[simp]
theorem compilePlace_decompilePlace (p : LeanDev.LLBCSharp.Place) :
    compilePlace (decompilePlace p) = p := by
  induction p <;> simp [compilePlace, decompilePlace, *]

@[simp]
theorem compilePlace_ty (p : LeanDev.LLBC.Place) :
    (compilePlace p).ty = compileTy p.ty := by
  induction p <;> simp [compilePlace, LeanDev.LLBC.Place.ty, *]

@[simp]
theorem decompilePlace_ty (p : LeanDev.LLBCSharp.Place) :
    (decompilePlace p).ty = decompileTy p.ty := by
  induction p <;> simp [decompilePlace, Place.ty, *]

/-- Compile a literal from `LeanDev.LLBC` to `LeanDev.LLBCSharp`. -/
def compileLit : LeanDev.LLBC.Lit → LeanDev.LLBCSharp.Lit
  | .bool b => .bool b
  | .int n => .int n
  | .unit => .unit

/-- Decompile a literal from `LeanDev.LLBCSharp` to `LeanDev.LLBC`. -/
def decompileLit : LeanDev.LLBCSharp.Lit → LeanDev.LLBC.Lit
  | .bool b => .bool b
  | .int n => .int n
  | .unit => .unit

@[simp]
theorem decompileLit_compileLit (l : LeanDev.LLBC.Lit) :
    decompileLit (compileLit l) = l := by
  cases l <;> rfl

@[simp]
theorem compileLit_decompileLit (l : LeanDev.LLBCSharp.Lit) :
    compileLit (decompileLit l) = l := by
  cases l <;> rfl

/-- Compile an operand from `LeanDev.LLBC` to `LeanDev.LLBCSharp`. -/
def compileOperand : LeanDev.LLBC.Operand → LeanDev.LLBCSharp.Operand
  | .move p => .move (compilePlace p)
  | .copy p => .copy (compilePlace p)
  | .lit l => .lit (compileLit l)
  | .left o τ₁ => .left (compileOperand o) (compileTy τ₁)
  | .right o τ₀ => .right (compileOperand o) (compileTy τ₀)
  | .pair o₀ o₁ => .pair (compileOperand o₀) (compileOperand o₁)

/-- Decompile an operand from `LeanDev.LLBCSharp` to `LeanDev.LLBC`. -/
def decompileOperand : LeanDev.LLBCSharp.Operand → LeanDev.LLBC.Operand
  | .move p => .move (decompilePlace p)
  | .copy p => .copy (decompilePlace p)
  | .lit l => .lit (decompileLit l)
  | .left o τ₁ => .left (decompileOperand o) (decompileTy τ₁)
  | .right o τ₀ => .right (decompileOperand o) (decompileTy τ₀)
  | .pair o₀ o₁ => .pair (decompileOperand o₀) (decompileOperand o₁)

@[simp]
theorem decompileOperand_compileOperand (o : LeanDev.LLBC.Operand) :
    decompileOperand (compileOperand o) = o := by
  induction o <;> simp [compileOperand, decompileOperand, *]

@[simp]
theorem compileOperand_decompileOperand (o : LeanDev.LLBCSharp.Operand) :
    compileOperand (decompileOperand o) = o := by
  induction o <;> simp [compileOperand, decompileOperand, *]

/-- Compile a unary operator from `LeanDev.LLBC` to `LeanDev.LLBCSharp`. -/
def compileUnOp : LeanDev.LLBC.UnOp → LeanDev.LLBCSharp.UnOp
  | .neg => .neg
  | .not => .not

/-- Decompile a unary operator from `LeanDev.LLBCSharp` to `LeanDev.LLBC`. -/
def decompileUnOp : LeanDev.LLBCSharp.UnOp → LeanDev.LLBC.UnOp
  | .neg => .neg
  | .not => .not

@[simp]
theorem decompileUnOp_compileUnOp (uop : LeanDev.LLBC.UnOp) :
    decompileUnOp (compileUnOp uop) = uop := by
  cases uop <;> rfl

@[simp]
theorem compileUnOp_decompileUnOp (uop : LeanDev.LLBCSharp.UnOp) :
    compileUnOp (decompileUnOp uop) = uop := by
  cases uop <;> rfl

/-- Compile a binary operator from `LeanDev.LLBC` to `LeanDev.LLBCSharp`. -/
def compileBinOp : LeanDev.LLBC.BinOp → LeanDev.LLBCSharp.BinOp
  | .add => .add
  | .sub => .sub
  | .mul => .mul
  | .le => .le
  | .eq => .eq

/-- Decompile a binary operator from `LeanDev.LLBCSharp` to `LeanDev.LLBC`. -/
def decompileBinOp : LeanDev.LLBCSharp.BinOp → LeanDev.LLBC.BinOp
  | .add => .add
  | .sub => .sub
  | .mul => .mul
  | .le => .le
  | .eq => .eq

@[simp]
theorem decompileBinOp_compileBinOp (bop : LeanDev.LLBC.BinOp) :
    decompileBinOp (compileBinOp bop) = bop := by
  cases bop <;> rfl

@[simp]
theorem compileBinOp_decompileBinOp (bop : LeanDev.LLBCSharp.BinOp) :
    compileBinOp (decompileBinOp bop) = bop := by
  cases bop <;> rfl

/-- Compile an assignable rvalue from `LeanDev.LLBC` to `LeanDev.LLBCSharp`. -/
def compileRval : LeanDev.LLBC.Rval → LeanDev.LLBCSharp.Rval
  | .op o => .op (compileOperand o)
  | .unop uop o => .unop (compileUnOp uop) (compileOperand o)
  | .binop bop o₀ o₁ => .binop (compileBinOp bop) (compileOperand o₀) (compileOperand o₁)
  | .mutBorrow p => .mutBorrow (compilePlace p)
  | .sharedBorrow p => .sharedBorrow (compilePlace p)
  | .reservedBorrow p => .reservedBorrow (compilePlace p)
  | .rawPtr p => .rawPtr (compilePlace p)

/-- Decompile an assignable rvalue from `LeanDev.LLBCSharp` to `LeanDev.LLBC`. -/
def decompileRval : LeanDev.LLBCSharp.Rval → LeanDev.LLBC.Rval
  | .op o => .op (decompileOperand o)
  | .unop uop o => .unop (decompileUnOp uop) (decompileOperand o)
  | .binop bop o₀ o₁ => .binop (decompileBinOp bop) (decompileOperand o₀) (decompileOperand o₁)
  | .mutBorrow p => .mutBorrow (decompilePlace p)
  | .sharedBorrow p => .sharedBorrow (decompilePlace p)
  | .reservedBorrow p => .reservedBorrow (decompilePlace p)
  | .rawPtr p => .rawPtr (decompilePlace p)

@[simp]
theorem decompileRval_compileRval (rv : LeanDev.LLBC.Rval) :
    decompileRval (compileRval rv) = rv := by
  cases rv <;> simp [compileRval, decompileRval]

@[simp]
theorem compileRval_decompileRval (rv : LeanDev.LLBCSharp.Rval) :
    compileRval (decompileRval rv) = rv := by
  cases rv <;> simp [compileRval, decompileRval]

/-- Compile a statement from `LeanDev.LLBC` to `LeanDev.LLBCSharp`. -/
def compileStmt : LeanDev.LLBC.Stmt → LeanDev.LLBCSharp.Stmt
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

/-- Decompile a statement from `LeanDev.LLBCSharp` to `LeanDev.LLBC`. -/
def decompileStmt : LeanDev.LLBCSharp.Stmt → LeanDev.LLBC.Stmt
  | .skip => .skip
  | .seq s₀ s₁ => .seq (decompileStmt s₀) (decompileStmt s₁)
  | .assign p rv => .assign (decompilePlace p) (decompileRval rv)
  | .ite cond s₀ s₁ => .ite (decompileOperand cond) (decompileStmt s₀) (decompileStmt s₁)
  | .matchSum p s₀ s₁ => .matchSum (decompilePlace p) (decompileStmt s₀) (decompileStmt s₁)
  | .output p => .output (decompilePlace p)
  | .ret => .ret
  | .panic => .panic
  | .loop s => .loop (decompileStmt s)
  | .brk i => .brk i
  | .cont i => .cont i
  | .call dest fnName args =>
    .call (decompilePlace dest) fnName (args.map decompileOperand)

@[simp]
theorem decompileStmt_compileStmt (s : LeanDev.LLBC.Stmt) :
    decompileStmt (compileStmt s) = s := by
  induction s <;> simp [compileStmt, decompileStmt, List.map_map, Function.comp_def, *]

@[simp]
theorem compileStmt_decompileStmt (s : LeanDev.LLBCSharp.Stmt) :
    compileStmt (decompileStmt s) = s := by
  induction s <;> simp [compileStmt, decompileStmt, List.map_map, Function.comp_def, *]

/-- Compile a function declaration from `LeanDev.LLBC` to `LeanDev.LLBCSharp` (for borrow checking). -/
def compileFunDecl (fd : LeanDev.LLBC.FunDecl) : LeanDev.LLBCSharp.FunDecl :=
  { name := fd.name
    regions := fd.regions
    params := fd.params.map compileVarTy
    locals := fd.locals.map compileVarTy
    retVar := fd.retVar
    retTy := compileTy fd.retTy
    body := compileStmt fd.body }

/-- Decompile a function declaration from `LeanDev.LLBCSharp` to `LeanDev.LLBC`. -/
def decompileFunDecl (fd : LeanDev.LLBCSharp.FunDecl) : LeanDev.LLBC.FunDecl :=
  { name := fd.name
    regions := fd.regions
    params := fd.params.map decompileVarTy
    locals := fd.locals.map decompileVarTy
    retVar := fd.retVar
    retTy := decompileTy fd.retTy
    body := decompileStmt fd.body }

@[simp]
theorem decompileFunDecl_compileFunDecl (fd : LeanDev.LLBC.FunDecl) :
    decompileFunDecl (compileFunDecl fd) = fd := by
  cases fd
  simp [compileFunDecl, decompileFunDecl, List.map_map, Function.comp_def]

@[simp]
theorem compileFunDecl_decompileFunDecl (fd : LeanDev.LLBCSharp.FunDecl) :
    compileFunDecl (decompileFunDecl fd) = fd := by
  cases fd
  simp [compileFunDecl, decompileFunDecl, List.map_map, Function.comp_def]

@[simp]
theorem compilePlace_renameVars (ren : Var → Var) (p : LeanDev.LLBC.Place) :
    compilePlace (p.renameVars ren) = (compilePlace p).renameVars ren := by
  induction p <;> simp [LeanDev.LLBC.Place.renameVars, Place.renameVars, compilePlace, *]

@[simp]
theorem decompilePlace_renameVars (ren : Var → Var) (p : LeanDev.LLBCSharp.Place) :
    decompilePlace (p.renameVars ren) = (decompilePlace p).renameVars ren := by
  induction p <;> simp [LeanDev.LLBC.Place.renameVars, Place.renameVars, decompilePlace, *]

@[simp]
theorem compileOperand_renameVars (ren : Var → Var) (op : LeanDev.LLBC.Operand) :
    compileOperand (op.renameVars ren) = (compileOperand op).renameVars ren := by
  induction op <;> simp [LeanDev.LLBC.Operand.renameVars, Operand.renameVars, compileOperand, *]

@[simp]
theorem decompileOperand_renameVars (ren : Var → Var) (op : LeanDev.LLBCSharp.Operand) :
    decompileOperand (op.renameVars ren) = (decompileOperand op).renameVars ren := by
  induction op <;> simp [LeanDev.LLBC.Operand.renameVars, Operand.renameVars, decompileOperand, *]

@[simp]
theorem compileRval_renameVars (ren : Var → Var) (rv : LeanDev.LLBC.Rval) :
    compileRval (rv.renameVars ren) = (compileRval rv).renameVars ren := by
  cases rv <;> simp [LeanDev.LLBC.Rval.renameVars, Rval.renameVars, compileRval]

@[simp]
theorem decompileRval_renameVars (ren : Var → Var) (rv : LeanDev.LLBCSharp.Rval) :
    decompileRval (rv.renameVars ren) = (decompileRval rv).renameVars ren := by
  cases rv <;> simp [LeanDev.LLBC.Rval.renameVars, Rval.renameVars, decompileRval]

@[simp]
theorem compileStmt_renameVars (ren : Var → Var) (s : LeanDev.LLBC.Stmt) :
    compileStmt (s.renameVars ren) = (compileStmt s).renameVars ren := by
  induction s <;> simp [LeanDev.LLBC.Stmt.renameVars, Stmt.renameVars, compileStmt, Function.comp_def, *]

@[simp]
theorem decompileStmt_renameVars (ren : Var → Var) (s : LeanDev.LLBCSharp.Stmt) :
    decompileStmt (s.renameVars ren) = (decompileStmt s).renameVars ren := by
  induction s <;> simp [LeanDev.LLBC.Stmt.renameVars, Stmt.renameVars, decompileStmt, Function.comp_def, *]

@[simp]
theorem compileFunDecl_renameVars (ren : Var → Var) (fd : LeanDev.LLBC.FunDecl) :
    compileFunDecl (fd.renameVars ren) = (compileFunDecl fd).renameVars ren := by
  cases fd
  simp [compileFunDecl, LeanDev.LLBC.FunDecl.renameVars, FunDecl.renameVars,
    compileVarTy, List.map_map, Function.comp_def]

@[simp]
theorem decompileFunDecl_renameVars (ren : Var → Var) (fd : LeanDev.LLBCSharp.FunDecl) :
    decompileFunDecl (fd.renameVars ren) = (decompileFunDecl fd).renameVars ren := by
  cases fd
  simp [decompileFunDecl, LeanDev.LLBC.FunDecl.renameVars, FunDecl.renameVars,
    decompileVarTy, List.map_map, Function.comp_def]

@[simp]
theorem compileFunDecl_shiftVars (k : Nat) (fd : LeanDev.LLBC.FunDecl) :
    compileFunDecl (fd.shiftVars k) = (compileFunDecl fd).shiftVars k := by
  cases k with
  | zero => rfl
  | succ k => exact compileFunDecl_renameVars (shiftVar (k + 1)) fd

@[simp]
theorem decompileFunDecl_shiftVars (k : Nat) (fd : LeanDev.LLBCSharp.FunDecl) :
    decompileFunDecl (fd.shiftVars k) = (decompileFunDecl fd).shiftVars k := by
  cases k with
  | zero => rfl
  | succ k => exact decompileFunDecl_renameVars (shiftVar (k + 1)) fd

@[simp]
theorem decompileFunDecl_shiftVars_params (k : Nat) (fd : FunDecl) :
    (fd.shiftVars k).params.map decompileVarTy = ((decompileFunDecl fd).shiftVars k).params := by
  rw [← decompileFunDecl_shiftVars]; rfl

@[simp]
theorem decompileFunDecl_shiftVars_locals (k : Nat) (fd : FunDecl) :
    (fd.shiftVars k).locals.map decompileVarTy = ((decompileFunDecl fd).shiftVars k).locals := by
  rw [← decompileFunDecl_shiftVars]; rfl

@[simp]
theorem decompileFunDecl_shiftVars_retVar (k : Nat) (fd : FunDecl) :
    (fd.shiftVars k).retVar = ((decompileFunDecl fd).shiftVars k).retVar := by
  rw [← decompileFunDecl_shiftVars]; rfl

@[simp]
theorem decompileFunDecl_shiftVars_retTy (k : Nat) (fd : FunDecl) :
    decompileTy (fd.shiftVars k).retTy = ((decompileFunDecl fd).shiftVars k).retTy := by
  rw [← decompileFunDecl_shiftVars]; rfl

@[simp]
theorem decompileFunDecl_shiftVars_body (k : Nat) (fd : FunDecl) :
    decompileStmt (fd.shiftVars k).body = ((decompileFunDecl fd).shiftVars k).body := by
  rw [← decompileFunDecl_shiftVars]; rfl

@[simp]
theorem compileFunDecl_shiftVars_params (k : Nat) (fd : LeanDev.LLBC.FunDecl) :
    (fd.shiftVars k).params.map compileVarTy = ((compileFunDecl fd).shiftVars k).params := by
  rw [← compileFunDecl_shiftVars]; rfl

@[simp]
theorem compileFunDecl_shiftVars_locals (k : Nat) (fd : LeanDev.LLBC.FunDecl) :
    (fd.shiftVars k).locals.map compileVarTy = ((compileFunDecl fd).shiftVars k).locals := by
  rw [← compileFunDecl_shiftVars]; rfl

@[simp]
theorem compileFunDecl_shiftVars_retVar (k : Nat) (fd : LeanDev.LLBC.FunDecl) :
    (fd.shiftVars k).retVar = ((compileFunDecl fd).shiftVars k).retVar := by
  rw [← compileFunDecl_shiftVars]; rfl

@[simp]
theorem compileFunDecl_shiftVars_retTy (k : Nat) (fd : LeanDev.LLBC.FunDecl) :
    compileTy (fd.shiftVars k).retTy = ((compileFunDecl fd).shiftVars k).retTy := by
  rw [← compileFunDecl_shiftVars]; rfl

@[simp]
theorem compileFunDecl_shiftVars_body (k : Nat) (fd : LeanDev.LLBC.FunDecl) :
    compileStmt (fd.shiftVars k).body = ((compileFunDecl fd).shiftVars k).body := by
  rw [← compileFunDecl_shiftVars]; rfl

/-- Compile an `LLBC` program (`List FunDecl`) to an `LLBC#` program (for borrow checking). -/
def compileProg (prog : LeanDev.LLBC.Prog) : LeanDev.LLBCSharp.Prog :=
  prog.map compileFunDecl

/-- Decompile an `LLBC#` program to an `LLBC` program. -/
def decompileProg (prog : LeanDev.LLBCSharp.Prog) : LeanDev.LLBC.Prog :=
  prog.map decompileFunDecl

@[simp]
theorem decompileProg_compileProg (prog : LeanDev.LLBC.Prog) :
    decompileProg (compileProg prog) = prog := by
  simp [compileProg, decompileProg, List.map_map, Function.comp_def]

@[simp]
theorem compileProg_decompileProg (prog : LeanDev.LLBCSharp.Prog) :
    compileProg (decompileProg prog) = prog := by
  simp [compileProg, decompileProg, List.map_map, Function.comp_def]

@[simp]
theorem compileProg_findFun? (prog : LeanDev.LLBC.Prog) (f : FunName) :
    (compileProg prog).findFun? f = (prog.findFun? f).map compileFunDecl := by
  simp [compileProg, Prog.findFun?, LeanDev.LLBC.Prog.findFun?, List.find?_map, Function.comp_def, compileFunDecl]

@[simp]
theorem decompileProg_findFun? (prog : LeanDev.LLBCSharp.Prog) (f : FunName) :
    (decompileProg prog).findFun? f = (prog.findFun? f).map decompileFunDecl := by
  simp [decompileProg, Prog.findFun?, LeanDev.LLBC.Prog.findFun?, List.find?_map, Function.comp_def, decompileFunDecl]

/-- Compile a control-flow outcome from `LeanDev.LLBC` to `LeanDev.LLBCSharp`. -/
def compileOutcome : LeanDev.LLBC.Outcome → LeanDev.LLBCSharp.Outcome
  | .unit => .unit
  | .ret => .ret
  | .panic => .panic
  | .brk i => .brk i
  | .cont i => .cont i

/-- Decompile a control-flow outcome from `LeanDev.LLBCSharp` to `LeanDev.LLBC`. -/
def decompileOutcome : LeanDev.LLBCSharp.Outcome → LeanDev.LLBC.Outcome
  | .unit => .unit
  | .ret => .ret
  | .panic => .panic
  | .brk i => .brk i
  | .cont i => .cont i

@[simp]
theorem decompileOutcome_compileOutcome (r : LeanDev.LLBC.Outcome) :
    decompileOutcome (compileOutcome r) = r := by
  cases r <;> rfl

@[simp]
theorem compileOutcome_decompileOutcome (r : LeanDev.LLBCSharp.Outcome) :
    compileOutcome (decompileOutcome r) = r := by
  cases r <;> rfl

/-- Compile an access capability from `LeanDev.LLBC` to `LeanDev.LLBCSharp`. -/
def compileCap : LeanDev.LLBC.Cap → LeanDev.LLBCSharp.Cap
  | .imm => .imm
  | .mut => .mut
  | .mov => .mov

/-- Decompile an access capability from `LeanDev.LLBCSharp` to `LeanDev.LLBC`. -/
def decompileCap : LeanDev.LLBCSharp.Cap → LeanDev.LLBC.Cap
  | .imm => .imm
  | .mut => .mut
  | .mov => .mov

@[simp]
theorem decompileCap_compileCap (k : LeanDev.LLBC.Cap) :
    decompileCap (compileCap k) = k := by
  cases k <;> rfl

@[simp]
theorem compileCap_decompileCap (k : LeanDev.LLBCSharp.Cap) :
    compileCap (decompileCap k) = k := by
  cases k <;> rfl

/-! ## 2. Value, Hole, and State Translations -/

/-- Partial translation of a pure `LLBC` value from `LeanDev.LLBC.Val` to `LeanDev.LLBCSharp.Val`
    (returns `none` on `HLPL`-only `.loc` and `.ptr` constructs). -/
def translateVal : LeanDev.LLBC.Val → Option LeanDev.LLBCSharp.Val
  | .lit l => some (.lit (compileLit l))
  | .left v τ₁ => (translateVal v).map (fun w => .left w (compileTy τ₁))
  | .right v τ₀ => (translateVal v).map (fun w => .right w (compileTy τ₀))
  | .pair v₀ v₁ =>
    match translateVal v₀, translateVal v₁ with
    | some w₀, some w₁ => some (.pair w₀ w₁)
    | _, _ => none
  | .bot τ => some (.bot (compileTy τ))
  | .loanMut ℓ τ => some (.loanMut ℓ (compileTy τ))
  | .borrowMut ℓ v => (translateVal v).map (.borrowMut ℓ)
  | .loanShr ℓ v => (translateVal v).map (.loanShr ℓ)
  | .borrowShr ℓ => some (.borrowShr ℓ)
  | .borrowRes ℓ => some (.borrowRes ℓ)
  | .loc _ _ | .ptr _ => none

/-- Partial reverse translation of a concrete value from `LeanDev.LLBCSharp.Val` to `LeanDev.LLBC.Val`
    (returns `none` on symbolic `.sym` and `.ignored` constructs). -/
def untranslateVal : LeanDev.LLBCSharp.Val → Option LeanDev.LLBC.Val
  | .lit l => some (.lit (decompileLit l))
  | .left v τ₁ => (untranslateVal v).map (fun w => .left w (decompileTy τ₁))
  | .right v τ₀ => (untranslateVal v).map (fun w => .right w (decompileTy τ₀))
  | .pair v₀ v₁ =>
    match untranslateVal v₀, untranslateVal v₁ with
    | some w₀, some w₁ => some (.pair w₀ w₁)
    | _, _ => none
  | .bot τ => some (.bot (decompileTy τ))
  | .loanMut ℓ τ => some (.loanMut ℓ (decompileTy τ))
  | .borrowMut ℓ v => (untranslateVal v).map (.borrowMut ℓ)
  | .loanShr ℓ v => (untranslateVal v).map (.loanShr ℓ)
  | .borrowShr ℓ => some (.borrowShr ℓ)
  | .borrowRes ℓ => some (.borrowRes ℓ)
  | .sym _ _ | .ignored _ => none

/-- Total compilation of an `LLBC` value to `LLBCSharp.Val` (coincides with `translateVal` on `isLLBC` values). -/
def compileVal : LeanDev.LLBC.Val → LeanDev.LLBCSharp.Val
  | .lit l => .lit (compileLit l)
  | .left v τ₁ => .left (compileVal v) (compileTy τ₁)
  | .right v τ₀ => .right (compileVal v) (compileTy τ₀)
  | .pair v₀ v₁ => .pair (compileVal v₀) (compileVal v₁)
  | .bot τ => .bot (compileTy τ)
  | .loanMut ℓ τ => .loanMut ℓ (compileTy τ)
  | .borrowMut ℓ v => .borrowMut ℓ (compileVal v)
  | .loanShr ℓ v => .loanShr ℓ (compileVal v)
  | .borrowShr ℓ => .borrowShr ℓ
  | .borrowRes ℓ => .borrowRes ℓ
  | .loc _ _ | .ptr _ => .bot

/-- Total decompilation of a concrete `LLBCSharp` value to `LLBC.Val` (coincides with `untranslateVal` on `isConcrete` values). -/
def decompileVal : LeanDev.LLBCSharp.Val → LeanDev.LLBC.Val
  | .lit l => .lit (decompileLit l)
  | .left v τ₁ => .left (decompileVal v) (decompileTy τ₁)
  | .right v τ₀ => .right (decompileVal v) (decompileTy τ₀)
  | .pair v₀ v₁ => .pair (decompileVal v₀) (decompileVal v₁)
  | .bot τ => .bot (decompileTy τ)
  | .loanMut ℓ τ => .loanMut ℓ (decompileTy τ)
  | .borrowMut ℓ v => .borrowMut ℓ (decompileVal v)
  | .loanShr ℓ v => .loanShr ℓ (decompileVal v)
  | .borrowShr ℓ => .borrowShr ℓ
  | .borrowRes ℓ => .borrowRes ℓ
  | .sym _ τ => .bot (decompileTy τ)
  | .ignored τ => .bot (decompileTy τ)

@[simp]
theorem decompileVal_sizeof (v : LeanDev.LLBCSharp.Val) :
    (decompileVal v).sizeof = v.sizeof := by
  induction v <;> simp [decompileVal, Val.sizeof, LeanDev.LLBC.Val.sizeof, *]

theorem compileVal_sizeof_of_isLLBC {v : LeanDev.LLBC.Val} (hv : v.isLLBC = Bool.true) :
    (compileVal v).sizeof = v.sizeof := by
  induction v <;> simp_all [compileVal, Val.sizeof, LeanDev.LLBC.Val.sizeof, LeanDev.LLBC.Val.isLLBC]

theorem compileVal_isConcrete (v : LeanDev.LLBC.Val) :
    (compileVal v).isConcrete = Bool.true := by
  induction v <;> simp [compileVal, Val.isConcrete, *]

theorem decompileVal_isLLBC (v : LeanDev.LLBCSharp.Val) :
    (decompileVal v).isLLBC = Bool.true := by
  induction v <;> simp [decompileVal, LeanDev.LLBC.Val.isLLBC, *]

theorem decompileVal_compileVal_of_isLLBC {v : LeanDev.LLBC.Val} (hv : v.isLLBC = Bool.true) :
    decompileVal (compileVal v) = v := by
  induction v <;> simp_all [compileVal, decompileVal, LeanDev.LLBC.Val.isLLBC]

theorem compileVal_decompileVal_of_isConcrete {v : LeanDev.LLBCSharp.Val} (hv : v.isConcrete = Bool.true) :
    compileVal (decompileVal v) = v := by
  induction v <;> simp_all [compileVal, decompileVal, Val.isConcrete]

theorem translateVal_eq_some_of_isLLBC {v : LeanDev.LLBC.Val} (hv : v.isLLBC = Bool.true) :
    translateVal v = some (compileVal v) := by
  induction v <;> simp_all [translateVal, compileVal, LeanDev.LLBC.Val.isLLBC]

theorem untranslateVal_eq_some_of_isConcrete {v : LeanDev.LLBCSharp.Val} (hv : v.isConcrete = Bool.true) :
    untranslateVal v = some (decompileVal v) := by
  induction v <;> simp_all [untranslateVal, decompileVal, Val.isConcrete]

theorem untranslateVal_translateVal {v : LeanDev.LLBC.Val} {w : LeanDev.LLBCSharp.Val}
    (h : translateVal v = some w) : untranslateVal w = some v := by
  induction v generalizing w with
  | lit _ | bot _ | loanMut _ _ | borrowShr _ | borrowRes _ | loc _ _ | ptr _ =>
    simp [translateVal] at h; try (subst h; simp [untranslateVal])
  | left _ _ ih | right _ _ ih | borrowMut _ _ ih | loanShr _ _ ih =>
    simp only [translateVal, Option.map_eq_some_iff] at h
    obtain ⟨w₀, hw₀, rfl⟩ := h
    simp [untranslateVal, ih hw₀]
  | pair v₀ v₁ ih₀ ih₁ =>
    simp [translateVal] at h
    split at h <;> try contradiction
    cases h; simp [untranslateVal, ih₀ ‹_›, ih₁ ‹_›]

theorem translateVal_untranslateVal {v : LeanDev.LLBCSharp.Val} {w : LeanDev.LLBC.Val}
    (h : untranslateVal v = some w) : translateVal w = some v := by
  induction v generalizing w with
  | lit _ | bot _ | loanMut _ _ | borrowShr _ | borrowRes _ | sym _ _ | ignored _ =>
    simp [untranslateVal] at h; try (subst h; simp [translateVal])
  | left _ _ ih | right _ _ ih | borrowMut _ _ ih | loanShr _ _ ih =>
    simp only [untranslateVal, Option.map_eq_some_iff] at h
    obtain ⟨w₀, hw₀, rfl⟩ := h
    simp [translateVal, ih hw₀]
  | pair v₀ v₁ ih₀ ih₁ =>
    simp [untranslateVal] at h
    split at h <;> try contradiction
    cases h; simp [translateVal, ih₀ ‹_›, ih₁ ‹_›]

/-! ### Preservation of Value Predicates Across `compileVal` and `decompileVal` -/

theorem compileVal_canTakeMutBor_of_isLLBC {v : LeanDev.LLBC.Val} (hv : v.isLLBC = Bool.true) :
    (compileVal v).canTakeMutBor = v.canTakeMutBor := by
  induction v <;> simp_all [compileVal, Val.canTakeMutBor, LeanDev.LLBC.Val.canTakeMutBor, LeanDev.LLBC.Val.isLLBC]

theorem compileVal_canTakeImmBor_of_isLLBC {v : LeanDev.LLBC.Val} (hv : v.isLLBC = Bool.true) :
    (compileVal v).canTakeImmBor = v.canTakeImmBor := by
  induction v <;> simp_all [compileVal, Val.canTakeImmBor, LeanDev.LLBC.Val.canTakeImmBor, LeanDev.LLBC.Val.isLLBC]

theorem compileVal_canEndMutBor_of_isLLBC {v : LeanDev.LLBC.Val} (hv : v.isLLBC = Bool.true) :
    (compileVal v).canEndMutBor = v.canEndMutBor := by
  induction v <;> simp_all [compileVal, Val.canEndMutBor, LeanDev.LLBC.Val.canEndMutBor, LeanDev.LLBC.Val.isLLBC]

theorem compileVal_hasOuterLoan_of_isLLBC {v : LeanDev.LLBC.Val} (hv : v.isLLBC = Bool.true) :
    (compileVal v).hasOuterLoan = v.hasOuterLoan := by
  induction v <;> simp_all [compileVal, Val.hasOuterLoan, LeanDev.LLBC.Val.hasOuterLoan, LeanDev.LLBC.Val.isLLBC]

theorem compileVal_canOverwriteInAssign_of_isLLBC {v : LeanDev.LLBC.Val} (hv : v.isLLBC = Bool.true) :
    (compileVal v).canOverwriteInAssign = v.canOverwriteInAssign .llbc := by
  simp [Val.canOverwriteInAssign, LeanDev.LLBC.Val.canOverwriteInAssign,
    compileVal_hasOuterLoan_of_isLLBC hv]

theorem compileVal_containsLoan_of_isLLBC {v : LeanDev.LLBC.Val} (hv : v.isLLBC = Bool.true) (ℓ : Loan) :
    (compileVal v).containsLoan ℓ = v.containsLoan ℓ := by
  induction v <;> simp_all [compileVal, Val.containsLoan, LeanDev.LLBC.Val.containsLoan, LeanDev.LLBC.Val.isLLBC]

theorem compileVal_containsBorrowShrRes_of_isLLBC {v : LeanDev.LLBC.Val}
    (hv : v.isLLBC = Bool.true) (ℓ : Loan) :
    (compileVal v).containsBorrowShrRes ℓ = v.containsBorrowShrRes ℓ := by
  induction v <;> simp_all [compileVal, Val.containsBorrowShrRes, LeanDev.LLBC.Val.containsBorrowShrRes, LeanDev.LLBC.Val.isLLBC]

theorem compileVal_stripLoans_of_isLLBC {v : LeanDev.LLBC.Val} (hv : v.isLLBC = Bool.true) :
    (compileVal v).stripLoans = compileVal v.stripLoansAndLocs := by
  induction v <;> simp_all [compileVal, Val.stripLoans, LeanDev.LLBC.Val.stripLoansAndLocs, LeanDev.LLBC.Val.isLLBC]

/-! ### Hole Translations -/

/-- Translate a `ValStep` from `LeanDev.LLBC` to `LeanDev.LLBCSharp` (returns `none` on `.loc`). -/
def translateValStep : LeanDev.LLBC.ValStep → Option LeanDev.LLBCSharp.ValStep
  | .fst => some .fst
  | .snd => some .snd
  | .left => some .left
  | .right => some .right
  | .borrowMut => some .borrowMut
  | .loanShr => some .loanShr
  | .loc => none

/-- Decompile a `ValStep` from `LeanDev.LLBCSharp` to `LeanDev.LLBC`. -/
def decompileValStep : LeanDev.LLBCSharp.ValStep → LeanDev.LLBC.ValStep
  | .fst => .fst
  | .snd => .snd
  | .left => .left
  | .right => .right
  | .borrowMut => .borrowMut
  | .loanShr => .loanShr

@[simp]
theorem translateValStep_decompileValStep (δ : LeanDev.LLBCSharp.ValStep) :
    translateValStep (decompileValStep δ) = some δ := by
  cases δ <;> rfl

@[simp]
theorem decompileValStep_isBorrowed (δ : LeanDev.LLBCSharp.ValStep) :
    (decompileValStep δ).isBorrowed = δ.isBorrowed := by
  cases δ <;> rfl

@[simp]
theorem decompileValStep_isShared (δ : LeanDev.LLBCSharp.ValStep) :
    (decompileValStep δ).isShared = δ.isShared := by
  cases δ <;> rfl

/-- Translate a `Hole` from `LeanDev.LLBC` to `LeanDev.LLBCSharp`. -/
def translateHole : LeanDev.LLBC.Hole → Option LeanDev.LLBCSharp.Hole
  | .id i => some (.id (compileIdent i))
  | .step h δ =>
    match translateHole h, translateValStep δ with
    | some h', some δ' => some (.step h' δ')
    | _, _ => none

/-- Decompile an environment hole (`h.insideAbs = false`) from `LeanDev.LLBCSharp` to `LeanDev.LLBC`. -/
def decompileHole : LeanDev.LLBCSharp.Hole → LeanDev.LLBC.Hole
  | .id i => .id (decompileIdent i)
  | .abs absId _ => .id (.unnamed absId)
  | .step h δ => .step (decompileHole h) (decompileValStep δ)

theorem translateHole_decompileHole_of_not_insideAbs {h : LeanDev.LLBCSharp.Hole}
    (hnotAbs : h.insideAbs = Bool.false) :
    translateHole (decompileHole h) = some h := by
  induction h <;> simp_all [Hole.insideAbs, decompileHole, translateHole]

theorem decompileHole_insideBorrowedValue_of_not_insideAbs {h : LeanDev.LLBCSharp.Hole}
    (hnotAbs : h.insideAbs = Bool.false) :
    (decompileHole h).insideBorrowedValue = h.insideBorrowedValue := by
  induction h <;> simp_all [Hole.insideAbs, decompileHole, Hole.insideBorrowedValue, LeanDev.LLBC.Hole.insideBorrowedValue]

theorem decompileHole_insideSharedValue_of_not_insideAbs {h : LeanDev.LLBCSharp.Hole}
    (hnotAbs : h.insideAbs = Bool.false) :
    (decompileHole h).insideSharedValue = h.insideSharedValue := by
  induction h <;> simp_all [Hole.insideAbs, decompileHole, Hole.insideSharedValue, LeanDev.LLBC.Hole.insideSharedValue]

/-! ### State Compilation, Decompilation, and Pointwise Lookup Lemmas -/

/-- Compile an `LLBC` state (`LeanDev.LLBC.State`) to an `LLBCSharp` state (`LeanDev.LLBCSharp.State`). -/
def compileState (Ω : LeanDev.LLBC.State) : LeanDev.LLBCSharp.State :=
  { env := Iris.Std.PartialMap.map (M := LeanDev.LLBCSharp.StateF) compileVal
      (Iris.Std.FiniteMap.kmap (M := LeanDev.LLBC.StateF) (M' := LeanDev.LLBCSharp.StateF) compileIdent Ω)
    abs := [] }

/-- Decompile an `LLBCSharp` state (`LeanDev.LLBCSharp.State`) to an `LLBC` state (`LeanDev.LLBC.State`). -/
def decompileState (Ω : LeanDev.LLBCSharp.State) : LeanDev.LLBC.State :=
  Iris.Std.PartialMap.map (M := LeanDev.LLBC.StateF) decompileVal
    (Iris.Std.FiniteMap.kmap (M := LeanDev.LLBCSharp.StateF) (M' := LeanDev.LLBC.StateF) decompileIdent Ω.env)

/-- Partial state translation returning `some (compileState Ω)` iff all bindings in `Ω` are pure `LLBC`. -/
def translateState (Ω : LeanDev.LLBC.State) : Option LeanDev.LLBCSharp.State :=
  if (Iris.Std.FiniteMap.toList (M := LeanDev.LLBC.StateF) Ω).all (fun kv => kv.2.isLLBC) then
    some (compileState Ω)
  else
    none

/-- Partial reverse state translation returning `some (decompileState Ω)` iff `Ω` is concrete (`abs = []` and all values concrete). -/
def untranslateState (Ω : LeanDev.LLBCSharp.State) : Option LeanDev.LLBC.State :=
  if Ω.abs.isEmpty && (Iris.Std.FiniteMap.toList (M := LeanDev.LLBCSharp.StateF) Ω.env).all (fun kv => kv.2.isConcrete) then
    some (decompileState Ω)
  else
    none

theorem get?_kmap_compileIdent (Ω : LeanDev.LLBC.State) (id : LeanDev.LLBCSharp.Ident) :
    Iris.Std.PartialMap.get? (M := LeanDev.LLBCSharp.StateF)
      (Iris.Std.FiniteMap.kmap (M := LeanDev.LLBC.StateF) (M' := LeanDev.LLBCSharp.StateF) compileIdent Ω) id =
      Ω (decompileIdent id) := by
  have hnodup := Iris.Std.LawfulFiniteMap.noDupKeys_map_key compileIdent_injective
    (Iris.Std.LawfulFiniteMap.toList_noDupKeys (M := LeanDev.LLBC.StateF) (m := Ω))
  cases hget : Ω (decompileIdent id) with
  | some v =>
    refine Iris.Std.LawfulPartialMap.get?_ofList_some ?_ hnodup
    exact List.mem_map.mpr ⟨(decompileIdent id, v), Iris.Std.LawfulFiniteMap.toList_get.mpr hget, by simp⟩
  | none =>
    refine Iris.Std.LawfulPartialMap.get?_ofList_none ?_ hnodup
    rintro ⟨v, hv⟩
    obtain ⟨⟨k, v'⟩, hk, heq⟩ := List.mem_map.mp hv
    cases heq
    have hget' : Ω k = some v' := Iris.Std.LawfulFiniteMap.toList_get.mp hk
    simp [hget'] at hget

theorem get?_kmap_decompileIdent (env : LeanDev.LLBCSharp.Env) (id : LeanDev.LLBC.Ident) :
    Iris.Std.PartialMap.get? (M := LeanDev.LLBC.StateF)
      (Iris.Std.FiniteMap.kmap (M := LeanDev.LLBCSharp.StateF) (M' := LeanDev.LLBC.StateF) decompileIdent env) id =
      Iris.Std.PartialMap.get? (M := LeanDev.LLBCSharp.StateF) env (compileIdent id) := by
  have hnodup := Iris.Std.LawfulFiniteMap.noDupKeys_map_key decompileIdent_injective
    (Iris.Std.LawfulFiniteMap.toList_noDupKeys (M := LeanDev.LLBCSharp.StateF) (m := env))
  cases hget : Iris.Std.PartialMap.get? (M := LeanDev.LLBCSharp.StateF) env (compileIdent id) with
  | some v =>
    refine Iris.Std.LawfulPartialMap.get?_ofList_some ?_ hnodup
    exact List.mem_map.mpr ⟨(compileIdent id, v), Iris.Std.LawfulFiniteMap.toList_get.mpr hget, by simp⟩
  | none =>
    refine Iris.Std.LawfulPartialMap.get?_ofList_none ?_ hnodup
    rintro ⟨v, hv⟩
    obtain ⟨⟨k, v'⟩, hk, heq⟩ := List.mem_map.mp hv
    cases heq
    have hget' : Iris.Std.PartialMap.get? (M := LeanDev.LLBCSharp.StateF) env k = some v' :=
      Iris.Std.LawfulFiniteMap.toList_get.mp hk
    simp [hget'] at hget

@[simp]
theorem compileState_abs (Ω : LeanDev.LLBC.State) :
    (compileState Ω).abs = [] := rfl

@[simp]
theorem compileState_apply (Ω : LeanDev.LLBC.State) (id : LeanDev.LLBCSharp.Ident) :
    (compileState Ω) id = (Ω (decompileIdent id)).map compileVal := by
  change Iris.Std.PartialMap.get? (M := LeanDev.LLBCSharp.StateF) (compileState Ω).env id = _
  simp only [compileState, Iris.Std.LawfulPartialMap.get?_map, get?_kmap_compileIdent]

@[simp]
theorem decompileState_apply (Ω : LeanDev.LLBCSharp.State) (id : LeanDev.LLBC.Ident) :
    (decompileState Ω) id = (Ω (compileIdent id)).map decompileVal := by
  change Iris.Std.PartialMap.get? (M := LeanDev.LLBC.StateF) (decompileState Ω) id = _
  simp only [decompileState, Iris.Std.LawfulPartialMap.get?_map, get?_kmap_decompileIdent]
  rfl

theorem compileState_isConcrete (Ω : LeanDev.LLBC.State) :
    (compileState Ω).isConcrete := by
  refine ⟨rfl, ?_⟩
  intro id v h
  simp only [compileState_apply, Option.map_eq_some_iff] at h
  obtain ⟨v₀, _, rfl⟩ := h
  exact compileVal_isConcrete v₀

theorem decompileState_isLLBC (Ω : LeanDev.LLBCSharp.State) :
    (decompileState Ω).isLLBC := by
  intro id v h
  simp only [decompileState_apply, Option.map_eq_some_iff] at h
  obtain ⟨v₀, _, rfl⟩ := h
  exact decompileVal_isLLBC v₀

theorem decompileState_compileState_of_isLLBC {Ω : LeanDev.LLBC.State} (hΩ : Ω.isLLBC) :
    decompileState (compileState Ω) = Ω := by
  ext id
  simp only [decompileState_apply, compileState_apply, decompileIdent_compileIdent]
  cases h : Ω id with
  | none => rfl
  | some v =>
    simp [decompileVal_compileVal_of_isLLBC (hΩ id v h)]

theorem compileState_decompileState_of_isConcrete {Ω : LeanDev.LLBCSharp.State} (hΩ : Ω.isConcrete) :
    compileState (decompileState Ω) = Ω := by
  apply State.ext
  · intro id
    simp only [compileState_apply, decompileState_apply, compileIdent_decompileIdent]
    cases h : Ω id with
    | none => rfl
    | some v =>
      simp [compileVal_decompileVal_of_isConcrete (hΩ.2 id v h)]
  · exact hΩ.1.symm

private theorem beq_compileIdent (id' : Ident) (id : LeanDev.LLBC.Ident) :
    (id' == compileIdent id) = (decompileIdent id' == id) := by
  rw [Bool.eq_iff_iff, beq_iff_eq, beq_iff_eq]
  exact ⟨fun h => by simpa using congrArg decompileIdent h, fun h => by simpa using congrArg compileIdent h⟩

private theorem beq_decompileIdent (id' : LeanDev.LLBC.Ident) (id : Ident) :
    (id' == decompileIdent id) = (compileIdent id' == id) := by
  simpa using (beq_compileIdent (compileIdent id') (decompileIdent id)).symm

@[simp]
theorem compileState_set (Ω : LeanDev.LLBC.State) (id : LeanDev.LLBC.Ident) (w : LeanDev.LLBC.Val) :
    compileState (Ω.set id w) = (compileState Ω).set (compileIdent id) (compileVal w) := by
  refine State.ext (fun id' => ?_) rfl
  simp only [compileState_apply, State.set_apply, LeanDev.LLBC.State.set_apply, beq_compileIdent]
  split <;> rfl

@[simp]
theorem decompileState_set (Ω : LeanDev.LLBCSharp.State) (id : LeanDev.LLBCSharp.Ident) (w : LeanDev.LLBCSharp.Val) :
    decompileState (Ω.set id w) = (decompileState Ω).set (decompileIdent id) (decompileVal w) := by
  ext id'
  simp only [decompileState_apply, State.set_apply, LeanDev.LLBC.State.set_apply, beq_decompileIdent]
  split <;> rfl

@[simp]
theorem compileState_erase (Ω : LeanDev.LLBC.State) (id : LeanDev.LLBC.Ident) :
    compileState (Ω.erase id) = (compileState Ω).erase (compileIdent id) := by
  refine State.ext (fun id' => ?_) rfl
  simp only [compileState_apply, State.erase_apply, LeanDev.LLBC.State.erase_apply, beq_compileIdent]
  split <;> rfl

@[simp]
theorem decompileState_erase (Ω : LeanDev.LLBCSharp.State) (id : LeanDev.LLBCSharp.Ident) :
    decompileState (Ω.erase id) = (decompileState Ω).erase (decompileIdent id) := by
  ext id'
  simp only [decompileState_apply, State.erase_apply, LeanDev.LLBC.State.erase_apply, beq_decompileIdent]
  split <;> rfl

@[simp]
theorem compileState_inDom (Ω : LeanDev.LLBC.State) (x : Var) :
    (compileState Ω).inDom x ↔ Ω.inDom x := by
  simp [State.inDom, LeanDev.LLBC.State.inDom, decompileIdent]

@[simp]
theorem compileState_freshVarShift (Ω : LeanDev.LLBC.State) :
    (compileState Ω).freshVarShift = Ω.freshVarShift := by
  apply Nat.le_antisymm
  · rw [State.freshVarShift_le_iff]
    intro x hx
    simp only [compileState_apply, decompileIdent, Option.isSome_map] at hx
    exact (LeanDev.LLBC.State.freshVarShift_le_iff Ω Ω.freshVarShift).mp (Nat.le_refl _) x hx
  · rw [LeanDev.LLBC.State.freshVarShift_le_iff]
    intro x hx
    apply (State.freshVarShift_le_iff (compileState Ω) (compileState Ω).freshVarShift).mp (Nat.le_refl _) x
    simpa [compileState_apply, decompileIdent] using hx

@[simp]
theorem decompileState_freshVarShift (Ω : LeanDev.LLBCSharp.State) :
    (decompileState Ω).freshVarShift = Ω.freshVarShift := by
  apply Nat.le_antisymm
  · rw [LeanDev.LLBC.State.freshVarShift_le_iff]
    intro x hx
    simp only [decompileState_apply, compileIdent, Option.isSome_map] at hx
    exact (State.freshVarShift_le_iff Ω Ω.freshVarShift).mp (Nat.le_refl _) x hx
  · rw [State.freshVarShift_le_iff]
    intro x hx
    apply (LeanDev.LLBC.State.freshVarShift_le_iff (decompileState Ω) (decompileState Ω).freshVarShift).mp (Nat.le_refl _) x
    simpa [decompileState_apply, compileIdent] using hx

theorem compileState_containsLoan_iff_of_isLLBC {Ω : LeanDev.LLBC.State} (hΩ : Ω.isLLBC) (ℓ : Loan) :
    (compileState Ω).containsLoan ℓ ↔ Ω.containsLoan ℓ := by
  simp only [State.containsLoan, LeanDev.LLBC.State.containsLoan, compileState_abs,
    List.not_mem_nil, false_and, exists_false, or_false, compileState_apply, Option.map_eq_some_iff]
  refine ⟨?_, ?_⟩
  · rintro ⟨id, _, ⟨v₀, hv₀, rfl⟩, hloan⟩
    exact ⟨decompileIdent id, v₀, hv₀, by rwa [compileVal_containsLoan_of_isLLBC (hΩ _ _ hv₀)] at hloan⟩
  · rintro ⟨id, v₀, hv₀, hloan⟩
    exact ⟨compileIdent id, _, ⟨v₀, by simp [hv₀], rfl⟩, by rwa [compileVal_containsLoan_of_isLLBC (hΩ _ _ hv₀)]⟩

theorem compileState_freshLoan_iff_of_isLLBC {Ω : LeanDev.LLBC.State} (hΩ : Ω.isLLBC) (ℓ : Loan) :
    (compileState Ω).FreshLoan ℓ ↔ Ω.FreshLoan ℓ :=
  not_congr (compileState_containsLoan_iff_of_isLLBC hΩ ℓ)

theorem compileState_containsBorrowShrRes_iff_of_isLLBC {Ω : LeanDev.LLBC.State} (hΩ : Ω.isLLBC) (ℓ : Loan) :
    (compileState Ω).containsBorrowShrRes ℓ ↔ Ω.containsBorrowShrRes ℓ := by
  simp only [State.containsBorrowShrRes, LeanDev.LLBC.State.containsBorrowShrRes, compileState_abs,
    List.not_mem_nil, false_and, exists_false, or_false, compileState_apply, Option.map_eq_some_iff]
  refine ⟨?_, ?_⟩
  · rintro ⟨id, _, ⟨v₀, hv₀, rfl⟩, hbor⟩
    exact ⟨decompileIdent id, v₀, hv₀, by rwa [compileVal_containsBorrowShrRes_of_isLLBC (hΩ _ _ hv₀)] at hbor⟩
  · rintro ⟨id, v₀, hv₀, hbor⟩
    exact ⟨compileIdent id, _, ⟨v₀, by simp [hv₀], rfl⟩, by rwa [compileVal_containsBorrowShrRes_of_isLLBC (hΩ _ _ hv₀)]⟩

/-! ### Lookup and Update Coincidence on Holes -/

theorem compileState_lookup_decompileHole {Ω : LeanDev.LLBC.State} {h : LeanDev.LLBCSharp.Hole}
    (hnotAbs : h.insideAbs = Bool.false) :
    (compileState Ω).lookup h = (Ω.lookup (decompileHole h)).map compileVal := by
  induction h with
  | id i => simp [State.lookup, LeanDev.LLBC.State.lookup, decompileHole]
  | abs _ _ => simp [Hole.insideAbs] at hnotAbs
  | step h δ ih =>
    simp [Hole.insideAbs] at hnotAbs
    cases δ <;> simp only [State.lookup, LeanDev.LLBC.State.lookup, decompileHole, decompileValStep, ih hnotAbs] <;>
      cases Ω.lookup (decompileHole h) <;> try rfl
    all_goals rename_i v; cases v <;> rfl

theorem set_isLLBC_aux {Ω : LeanDev.LLBC.State} (hΩ : Ω.isLLBC) (id : LeanDev.LLBC.Ident)
    {w : LeanDev.LLBC.Val} (hw : w.isLLBC = Bool.true) :
    (Ω.set id w).isLLBC := by
  intro id' v h
  simp only [LeanDev.LLBC.State.set_apply] at h
  split at h
  · cases h; exact hw
  · exact hΩ id' v h

theorem erase_isLLBC_aux {Ω : LeanDev.LLBC.State} (hΩ : Ω.isLLBC) (id : LeanDev.LLBC.Ident) :
    (Ω.erase id).isLLBC := by
  intro id' v h
  simp only [LeanDev.LLBC.State.erase_apply] at h
  split at h
  · contradiction
  · exact hΩ id' v h

theorem lookup_isLLBC_aux {Ω : LeanDev.LLBC.State} (hΩ : Ω.isLLBC)
    {h : LeanDev.LLBC.Hole} {v : LeanDev.LLBC.Val}
    (hlook : Ω.lookup h = some v) : v.isLLBC = Bool.true := by
  induction h generalizing v with
  | id i => exact hΩ i v hlook
  | step h δ ih =>
    cases δ <;> simp only [LeanDev.LLBC.State.lookup] at hlook <;>
      (split at hlook <;> try contradiction) <;>
      (cases hlook; have := ih ‹_›; simp_all [LeanDev.LLBC.Val.isLLBC])

theorem lookup_translateHole_of_isLLBC {Ω : LeanDev.LLBC.State} (hΩ : Ω.isLLBC)
    {h : LeanDev.LLBC.Hole} {v : LeanDev.LLBC.Val}
    (hlook : Ω.lookup h = some v) :
    ∃ h', h'.insideAbs = Bool.false ∧ decompileHole h' = h ∧
      (compileState Ω).lookup h' = some (compileVal v) := by
  suffices ∃ h', h'.insideAbs = Bool.false ∧ decompileHole h' = h by
    obtain ⟨h', hnotAbs, hdec⟩ := this
    exact ⟨h', hnotAbs, hdec, by rw [compileState_lookup_decompileHole hnotAbs, hdec, hlook]; rfl⟩
  induction h generalizing v with
  | id i => exact ⟨.id (compileIdent i), rfl, by simp [decompileHole]⟩
  | step h δ ih =>
    cases δ <;> simp only [LeanDev.LLBC.State.lookup] at hlook <;>
      (split at hlook <;> try contradiction)
    · obtain ⟨h', hnotAbs, hdec⟩ := ih ‹_›; exact ⟨.step h' .fst, hnotAbs, by simp [decompileHole, decompileValStep, hdec]⟩
    · obtain ⟨h', hnotAbs, hdec⟩ := ih ‹_›; exact ⟨.step h' .snd, hnotAbs, by simp [decompileHole, decompileValStep, hdec]⟩
    · obtain ⟨h', hnotAbs, hdec⟩ := ih ‹_›; exact ⟨.step h' .left, hnotAbs, by simp [decompileHole, decompileValStep, hdec]⟩
    · obtain ⟨h', hnotAbs, hdec⟩ := ih ‹_›; exact ⟨.step h' .right, hnotAbs, by simp [decompileHole, decompileValStep, hdec]⟩
    · obtain ⟨h', hnotAbs, hdec⟩ := ih ‹_›; exact ⟨.step h' .borrowMut, hnotAbs, by simp [decompileHole, decompileValStep, hdec]⟩
    · obtain ⟨h', hnotAbs, hdec⟩ := ih ‹_›; exact ⟨.step h' .loanShr, hnotAbs, by simp [decompileHole, decompileValStep, hdec]⟩
    · have hv := lookup_isLLBC_aux hΩ ‹_›; simp [LeanDev.LLBC.Val.isLLBC] at hv

theorem compileState_update_decompileHole {Ω : LeanDev.LLBC.State} {h : LeanDev.LLBCSharp.Hole}
    (hnotAbs : h.insideAbs = Bool.false) (w : LeanDev.LLBC.Val) :
    (compileState Ω).update h (compileVal w) =
      (Ω.update (decompileHole h) w).map compileState := by
  induction h generalizing w with
  | id i => simp [State.update, LeanDev.LLBC.State.update, decompileHole]
  | abs _ _ => simp [Hole.insideAbs] at hnotAbs
  | step h δ ih =>
    simp [Hole.insideAbs] at hnotAbs
    cases δ <;> simp only [State.update, LeanDev.LLBC.State.update, decompileHole, decompileValStep,
      compileState_lookup_decompileHole hnotAbs] <;>
      cases Ω.lookup (decompileHole h) <;> try rfl
    all_goals rename_i v; cases v <;> try rfl
    · exact ih hnotAbs (.pair w _)
    · exact ih hnotAbs (.pair _ w)
    · exact ih hnotAbs (.left w _)
    · exact ih hnotAbs (.right w _)
    · exact ih hnotAbs (.borrowMut _ w)
    · exact ih hnotAbs (.loanShr _ w)

/-! ## 3. Semantic Coincidence Theorems Between `LeanDev.LLBC` and `LeanDev.LLBCSharp` -/

/-- Helper: updating a hole in a pure `LLBC` state with a pure `LLBC` value yields a pure `LLBC` state. -/
theorem update_isLLBC_aux {Ω Ω' : LeanDev.LLBC.State} (hΩ : Ω.isLLBC)
    {h : LeanDev.LLBC.Hole} {w : LeanDev.LLBC.Val}
    (hw : w.isLLBC = Bool.true) (hupd : Ω.update h w = some Ω') : Ω'.isLLBC := by
  induction h generalizing w Ω' with
  | id i =>
    simp [LeanDev.LLBC.State.update] at hupd; subst hupd
    exact set_isLLBC_aux hΩ i hw
  | step h δ ih =>
    cases δ <;> simp only [LeanDev.LLBC.State.update] at hupd <;>
      (split at hupd <;> try contradiction) <;>
      (have := lookup_isLLBC_aux hΩ ‹_›; first | exact ih (by simp_all [LeanDev.LLBC.Val.isLLBC]) hupd | simp [LeanDev.LLBC.Val.isLLBC] at this)

private theorem lookup_inv {Ω : LeanDev.LLBC.State} (hΩ : Ω.isLLBC)
    {h : Hole} {w : Val} (hlook : (compileState Ω).lookup h = some w) :
    h.insideAbs = Bool.false ∧
      ∃ v, v.isLLBC = Bool.true ∧ Ω.lookup (decompileHole h) = some v ∧ w = compileVal v := by
  have hnotAbs := State.lookup_insideAbs_false_of_abs_nil rfl hlook
  rw [compileState_lookup_decompileHole hnotAbs, Option.map_eq_some_iff] at hlook
  obtain ⟨v, hv, rfl⟩ := hlook
  exact ⟨hnotAbs, v, lookup_isLLBC_aux hΩ hv, hv, rfl⟩

private theorem lookup_decompile {Ω : LeanDev.LLBC.State} (hΩ : Ω.isLLBC)
    {h : Hole} {w : Val} (hlook : (compileState Ω).lookup h = some w) :
    h.insideAbs = Bool.false ∧ w.isConcrete = Bool.true ∧
      compileVal (decompileVal w) = w ∧ Ω.lookup (decompileHole h) = some (decompileVal w) := by
  obtain ⟨hnotAbs, v, hv, hlook_v, rfl⟩ := lookup_inv hΩ hlook
  rw [decompileVal_compileVal_of_isLLBC hv]
  exact ⟨hnotAbs, compileVal_isConcrete v, rfl, hlook_v⟩

private theorem lookup_compile {Ω : LeanDev.LLBC.State}
    {h' : Hole} (hnotAbs : h'.insideAbs = Bool.false) {v : LeanDev.LLBC.Val}
    (hlook : Ω.lookup (decompileHole h') = some v) :
    (compileState Ω).lookup h' = some (compileVal v) := by
  rw [compileState_lookup_decompileHole hnotAbs, hlook]; rfl

private theorem update_inv {Ω : LeanDev.LLBC.State} (hΩ : Ω.isLLBC)
    {h : Hole} (hnotAbs : h.insideAbs = Bool.false) {w : LeanDev.LLBC.Val} (hw : w.isLLBC = Bool.true)
    {S' : State} (hupd : (compileState Ω).update h (compileVal w) = some S') :
    ∃ Ω', Ω'.isLLBC ∧ S' = compileState Ω' ∧ Ω.update (decompileHole h) w = some Ω' := by
  rw [compileState_update_decompileHole hnotAbs, Option.map_eq_some_iff] at hupd
  obtain ⟨Ω', hupd', rfl⟩ := hupd
  exact ⟨Ω', update_isLLBC_aux hΩ hw hupd', rfl, hupd'⟩

private theorem update_decompile {Ω : LeanDev.LLBC.State} (hΩ : Ω.isLLBC)
    {h : Hole} (hnotAbs : h.insideAbs = Bool.false) {w_s : Val} (hw_s : w_s.isConcrete = Bool.true)
    {S' : State} (hupd : (compileState Ω).update h w_s = some S') :
    ∃ Ω', Ω'.isLLBC ∧ S' = compileState Ω' ∧ Ω.update (decompileHole h) (decompileVal w_s) = some Ω' := by
  rw [← compileVal_decompileVal_of_isConcrete hw_s] at hupd
  exact update_inv hΩ hnotAbs (decompileVal_isLLBC w_s) hupd

private theorem update_compile {Ω Ω' : LeanDev.LLBC.State} (hΩ : Ω.isLLBC)
    {h' : Hole} (hnotAbs : h'.insideAbs = Bool.false) {w : LeanDev.LLBC.Val} (hw : w.isLLBC = Bool.true)
    (hupd : Ω.update (decompileHole h') w = some Ω') :
    Ω'.isLLBC ∧ (compileState Ω).update h' (compileVal w) = some (compileState Ω') := by
  refine ⟨update_isLLBC_aux hΩ hw hupd, ?_⟩
  rw [compileState_update_decompileHole hnotAbs, hupd]; rfl

/-! ### 3.1 `ResolvePlace` and `ReadPlace` Coincidence -/

theorem ResolvePlace.to_llbc {Ω : LeanDev.LLBC.State} (hΩ : Ω.isLLBC) {k : Cap} {p : Place} {h : Hole}
    (hres : ResolvePlace (compileState Ω) k p h) :
    h.insideAbs = Bool.false ∧
      LeanDev.LLBC.ResolvePlace .llbc Ω (decompileCap k) (decompilePlace p) (decompileHole h) := by
  refine @ResolvePlace.rec (compileState Ω)
    (fun k p h _ => h.insideAbs = Bool.false ∧
      LeanDev.LLBC.ResolvePlace .llbc Ω (decompileCap k) (decompilePlace p) (decompileHole h))
    (fun k p h _ => h.insideAbs = Bool.false ∧
      LeanDev.LLBC.ResolvePlaceIn .llbc Ω (decompileCap k) (decompilePlace p) (decompileHole h))
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ k p h hres
  · intro k x τ hdom; exact ⟨rfl, .base ((compileState_inDom Ω x).mp hdom)⟩
  · intro _ _ _ _ _ _ hlook ⟨hnotAbs, ih⟩
    exact ⟨hnotAbs, .projPairFst ih (lookup_decompile hΩ hlook).2.2.2⟩
  · intro _ _ _ _ _ _ hlook hfst ⟨hnotAbs, ih⟩
    exact ⟨hnotAbs, .projPairSnd ih (lookup_decompile hΩ hlook).2.2.2 (by simpa using hfst)⟩
  · intro _ _ _ _ _ _ hlook ⟨hnotAbs, ih⟩
    exact ⟨hnotAbs, .projSumLeft ih (lookup_decompile hΩ hlook).2.2.2⟩
  · intro _ _ _ _ _ _ hlook ⟨hnotAbs, ih⟩
    exact ⟨hnotAbs, .projSumRight ih (lookup_decompile hΩ hlook).2.2.2⟩
  · intro k _ _ _ _ hk _ hlook ⟨hnotAbs, ih⟩
    exact ⟨hnotAbs, .derefMutBorrow (Or.inl rfl) (by rcases hk with rfl | rfl <;> simp [decompileCap]) ih (lookup_decompile hΩ hlook).2.2.2⟩
  · intro _ _ _ _ _ _ hlook hloan ⟨_, ih⟩
    obtain ⟨hnotAbs_loan, _, _, hloan_llbc⟩ := lookup_decompile hΩ hloan
    exact ⟨hnotAbs_loan, .derefSharedBorrow (Or.inl rfl) ih (lookup_decompile hΩ hlook).2.2.2 hloan_llbc⟩
  · intro _ _ _ _ ⟨hnotAbs, ih⟩; exact ⟨hnotAbs, .sub ih⟩
  · intro _ _ _ _ _ hlook ⟨hnotAbs, ih⟩
    exact ⟨hnotAbs, .sharedLoan (Or.inl rfl) ih (lookup_decompile hΩ hlook).2.2.2⟩

theorem ResolvePlace.of_llbc {Ω : LeanDev.LLBC.State} (hΩ : Ω.isLLBC)
    {k : LeanDev.LLBC.Cap} {p : LeanDev.LLBC.Place} {h : LeanDev.LLBC.Hole}
    (hres : LeanDev.LLBC.ResolvePlace .llbc Ω k p h) :
    ∃ h', h'.insideAbs = Bool.false ∧ decompileHole h' = h ∧
      ResolvePlace (compileState Ω) (compileCap k) (compilePlace p) h' := by
  refine @LeanDev.LLBC.ResolvePlace.rec .llbc Ω
    (fun k p h _ => ∃ h', h'.insideAbs = Bool.false ∧ decompileHole h' = h ∧
      ResolvePlace (compileState Ω) (compileCap k) (compilePlace p) h')
    (fun k p h _ => ∃ h', h'.insideAbs = Bool.false ∧ decompileHole h' = h ∧
      ResolvePlaceIn (compileState Ω) (compileCap k) (compilePlace p) h')
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ k p h hres
  · intro k x τ hdom; exact ⟨.id (.var x), rfl, rfl, .base ((compileState_inDom Ω x).mpr hdom)⟩
  · intro _ _ _ _ _ _ hlook ⟨h', hnotAbs, hdec, ih⟩; subst hdec
    exact ⟨.step h' .fst, hnotAbs, rfl, .projPairFst ih (lookup_compile hnotAbs hlook)⟩
  · intro _ p _ _ _ _ hlook hfst ⟨h', hnotAbs, hdec, ih⟩; subst hdec
    have hp := lookup_isLLBC_aux hΩ hlook; simp [LeanDev.LLBC.Val.isLLBC] at hp
    exact ⟨.step h' .snd, hnotAbs, rfl, .projPairSnd ih (lookup_compile hnotAbs hlook)
      (by simpa [compileVal_sizeof_of_isLLBC hp.1] using hfst)⟩
  · intro _ _ _ _ _ _ hlook ⟨h', hnotAbs, hdec, ih⟩; subst hdec
    exact ⟨.step h' .left, hnotAbs, rfl, .projSumLeft ih (lookup_compile hnotAbs hlook)⟩
  · intro _ _ _ _ _ _ hlook ⟨h', hnotAbs, hdec, ih⟩; subst hdec
    exact ⟨.step h' .right, hnotAbs, rfl, .projSumRight ih (lookup_compile hnotAbs hlook)⟩
  · intro k _ _ _ _ _ hk _ hlook ⟨h', hnotAbs, hdec, ih⟩; subst hdec
    exact ⟨.step h' .borrowMut, hnotAbs, rfl, .derefMutBorrow
      (by rcases hk with rfl | rfl <;> simp [compileCap]) ih (lookup_compile hnotAbs hlook)⟩
  · intro _ _ _ _ _ _ _ hlook hloan ⟨h', hnotAbs, hdec, ih⟩; subst hdec
    obtain ⟨h_loan', hnotAbs_loan, hdec_loan, hloan'⟩ := lookup_translateHole_of_isLLBC hΩ hloan
    exact ⟨h_loan', hnotAbs_loan, hdec_loan, .derefSharedBorrow ih (lookup_compile hnotAbs hlook) hloan'⟩
  · intro _ _ _ _ _ _ hm; simp at hm
  · intro _ _ _ _ _ _ hm; simp at hm
  · intro _ _ _ _ _ hm; simp at hm
  · intro _ _ _ _ ⟨h', hnotAbs, hdec, ih⟩; exact ⟨h', hnotAbs, hdec, .sub ih⟩
  · intro _ _ _ _ _ _ hlook ⟨h', hnotAbs, hdec, ih⟩; subst hdec
    exact ⟨.step h' .loanShr, hnotAbs, rfl, .sharedLoan ih (lookup_compile hnotAbs hlook)⟩
  · intro _ _ _ _ hm; simp at hm

theorem ReadPlace.to_llbc {Ω : LeanDev.LLBC.State} (hΩ : Ω.isLLBC)
    {k : Cap} {p : Place} {v : Val}
    (hread : ReadPlace (compileState Ω) k p v) :
    ∃ v₀, v₀.isLLBC = Bool.true ∧ v = compileVal v₀ ∧
      LeanDev.LLBC.ReadPlace .llbc Ω (decompileCap k) (decompilePlace p) v₀ := by
  rcases hread with ⟨hres, hlook, hsize⟩
  obtain ⟨_, v₀, hv₀, hlook₀, rfl⟩ := lookup_inv hΩ hlook
  exact ⟨v₀, hv₀, rfl, (hres.to_llbc hΩ).2, hlook₀, by simpa [compileVal_sizeof_of_isLLBC hv₀] using hsize⟩

theorem ReadPlace.of_llbc {Ω : LeanDev.LLBC.State} (hΩ : Ω.isLLBC)
    {k : LeanDev.LLBC.Cap} {p : LeanDev.LLBC.Place} {v : LeanDev.LLBC.Val}
    (hread : LeanDev.LLBC.ReadPlace .llbc Ω k p v) :
    v.isLLBC = Bool.true ∧
      ReadPlace (compileState Ω) (compileCap k) (compilePlace p) (compileVal v) := by
  rcases hread with ⟨hres, hlook, hsize⟩
  obtain ⟨h', hnotAbs, rfl, hres'⟩ := ResolvePlace.of_llbc hΩ hres
  have hv := lookup_isLLBC_aux hΩ hlook
  exact ⟨hv, hres', lookup_compile hnotAbs hlook, by simpa [compileVal_sizeof_of_isLLBC hv] using hsize⟩

theorem ReadPlace.iff_llbc {Ω : LeanDev.LLBC.State} (hΩ : Ω.isLLBC)
    {k : LeanDev.LLBC.Cap} {p : LeanDev.LLBC.Place} {v : LeanDev.LLBC.Val}
    (hv : v.isLLBC = Bool.true) :
    ReadPlace (compileState Ω) (compileCap k) (compilePlace p) (compileVal v) ↔
      LeanDev.LLBC.ReadPlace .llbc Ω k p v := by
  constructor
  · intro h
    obtain ⟨v₀, hv₀, heq, hread₀⟩ := h.to_llbc hΩ
    have hv_eq : v = v₀ := by
      simpa [decompileVal_compileVal_of_isLLBC hv, decompileVal_compileVal_of_isLLBC hv₀] using congrArg decompileVal heq
    simpa [hv_eq] using hread₀
  · exact fun h => (ReadPlace.of_llbc hΩ h).2

/-! ### 3.2 `CopyVal`, `EvalOp`, and `EvalRval` Coincidence -/

theorem CopyVal.to_llbc {Ω : State} {v v' : Val}
    (hcopy : CopyVal .llbc Ω v v') :
    v.isConcrete = Bool.true ∧ v'.isConcrete = Bool.true ∧
      LeanDev.LLBC.CopyVal (decompileVal v) (decompileVal v') := by
  induction hcopy with
  | scalar l => exact ⟨rfl, rfl, .scalar (decompileLit l)⟩
  | sharedBorrow ℓ => exact ⟨rfl, rfl, .sharedBorrow ℓ⟩
  | sharedLoan _ ih => exact ⟨ih.1, ih.2.1, .sharedLoan ih.2.2⟩
  | sumLeft _ ih => exact ⟨ih.1, ih.2.1, .sumLeft ih.2.2⟩
  | sumRight _ ih => exact ⟨ih.1, ih.2.1, .sumRight ih.2.2⟩
  | pair _ _ ih₀ ih₁ =>
    exact ⟨by simp [Val.isConcrete, ih₀.1, ih₁.1], by simp [Val.isConcrete, ih₀.2.1, ih₁.2.1],
      .pair ih₀.2.2 ih₁.2.2⟩
  | sym hm => simp at hm

theorem CopyVal.of_llbc {Ω : State} {v v' : LeanDev.LLBC.Val}
    (hv : v.isLLBC = Bool.true) (hcopy : LeanDev.LLBC.CopyVal v v') :
    v'.isLLBC = Bool.true ∧ CopyVal .llbc Ω (compileVal v) (compileVal v') := by
  induction hcopy with
  | scalar l => exact ⟨rfl, .scalar (compileLit l)⟩
  | sharedBorrow ℓ => exact ⟨rfl, .sharedBorrow ℓ⟩
  | ptr _ | loc _ _ => simp [LeanDev.LLBC.Val.isLLBC] at hv
  | sharedLoan _ ih => exact ⟨(ih hv).1, .sharedLoan (ih hv).2⟩
  | sumLeft _ ih => exact ⟨(ih hv).1, .sumLeft (ih hv).2⟩
  | sumRight _ ih => exact ⟨(ih hv).1, .sumRight (ih hv).2⟩
  | pair _ _ ih₀ ih₁ =>
    simp [LeanDev.LLBC.Val.isLLBC] at hv
    exact ⟨by simp [LeanDev.LLBC.Val.isLLBC, (ih₀ hv.1).1, (ih₁ hv.2).1], .pair (ih₀ hv.1).2 (ih₁ hv.2).2⟩

theorem CopyVal.iff_llbc {Ω : State} {v v' : LeanDev.LLBC.Val}
    (hv : v.isLLBC = Bool.true) (hv' : v'.isLLBC = Bool.true) :
    CopyVal .llbc Ω (compileVal v) (compileVal v') ↔ LeanDev.LLBC.CopyVal v v' := by
  refine ⟨fun h => ?_, fun h => (CopyVal.of_llbc hv h).2⟩
  simpa [decompileVal_compileVal_of_isLLBC hv, decompileVal_compileVal_of_isLLBC hv'] using h.to_llbc.2.2

private theorem EvalOp.to_llbc_decompile {Ω : LeanDev.LLBC.State} {Ω_s' : State} {op : Operand} {v_s : Val}
    (hΩ : Ω.isLLBC) (heval : EvalOp .llbc (compileState Ω) op v_s Ω_s') :
    v_s.isConcrete = Bool.true ∧ ∃ Ω', Ω'.isLLBC ∧ Ω_s' = compileState Ω' ∧
      LeanDev.LLBC.EvalOp .llbc Ω (decompileOperand op) (decompileVal v_s) Ω' := by
  generalize hS : compileState Ω = S at heval
  induction heval generalizing Ω with
  | @move _ _ p h v₀ hres hlook hvalid hupd hsize =>
    subst hS
    obtain ⟨hnotAbs, v_llbc, hv_isLLBC, hlook_llbc, rfl⟩ := lookup_inv hΩ hlook
    obtain ⟨Ω', hΩ', rfl, hupd_llbc⟩ := update_decompile hΩ hnotAbs rfl hupd
    rw [decompileVal_compileVal_of_isLLBC hv_isLLBC]
    refine ⟨compileVal_isConcrete v_llbc, Ω', hΩ', rfl,
      .move (hres.to_llbc hΩ).2 hlook_llbc ?_ (by simpa [decompileVal] using hupd_llbc)
        (by simpa [compileVal_sizeof_of_isLLBC hv_isLLBC] using hsize)⟩
    simpa [Val.canMove, LeanDev.LLBC.Val.canMove, compileVal_canTakeMutBor_of_isLLBC hv_isLLBC] using hvalid
  | @copy _ _ _ v' hread hcopy =>
    subst hS
    obtain ⟨v₀, hv₀, rfl, hread_llbc⟩ := hread.to_llbc hΩ
    obtain ⟨_, hv'_conc, hcopy_llbc⟩ := hcopy.to_llbc
    rw [decompileVal_compileVal_of_isLLBC hv₀] at hcopy_llbc
    exact ⟨hv'_conc, Ω, hΩ, rfl, .copy hread_llbc hcopy_llbc⟩
  | const l =>
    subst hS; exact ⟨rfl, Ω, hΩ, rfl, .const (decompileLit l)⟩
  | sumLeft _ ih =>
    subst hS
    obtain ⟨hconc, Ω', hΩ', rfl, heval'⟩ := ih hΩ rfl
    exact ⟨hconc, Ω', hΩ', rfl, .sumLeft heval'⟩
  | sumRight _ ih =>
    subst hS
    obtain ⟨hconc, Ω', hΩ', rfl, heval'⟩ := ih hΩ rfl
    exact ⟨hconc, Ω', hΩ', rfl, .sumRight heval'⟩
  | pair _ _ ih₀ ih₁ =>
    subst hS
    obtain ⟨hconc₀, Ω₁, hΩ₁, rfl, heval₀⟩ := ih₀ hΩ rfl
    obtain ⟨hconc₁, Ω₂, hΩ₂, rfl, heval₁⟩ := ih₁ hΩ₁ rfl
    exact ⟨by simp [Val.isConcrete, hconc₀, hconc₁], Ω₂, hΩ₂, rfl, .pair heval₀ heval₁⟩

theorem EvalOp.to_llbc {Ω : LeanDev.LLBC.State} {Ω_s' : State} {op : Operand} {v_s : Val}
    (hΩ : Ω.isLLBC) (heval : EvalOp .llbc (compileState Ω) op v_s Ω_s') :
    ∃ v Ω', v.isLLBC = Bool.true ∧ Ω'.isLLBC ∧
      v_s = compileVal v ∧ Ω_s' = compileState Ω' ∧
      LeanDev.LLBC.EvalOp .llbc Ω (decompileOperand op) v Ω' := by
  obtain ⟨hconc, Ω', hΩ', rfl, heval'⟩ := EvalOp.to_llbc_decompile hΩ heval
  exact ⟨decompileVal v_s, Ω', decompileVal_isLLBC v_s, hΩ',
    (compileVal_decompileVal_of_isConcrete hconc).symm, rfl, heval'⟩

theorem EvalOp.of_llbc {Ω Ω' : LeanDev.LLBC.State} {op : LeanDev.LLBC.Operand} {v : LeanDev.LLBC.Val}
    (hΩ : Ω.isLLBC) (heval : LeanDev.LLBC.EvalOp .llbc Ω op v Ω') :
    v.isLLBC = Bool.true ∧ Ω'.isLLBC ∧
      EvalOp .llbc (compileState Ω) (compileOperand op) (compileVal v) (compileState Ω') := by
  induction heval with
  | @move Ω₀ Ω₁ p h v₀ hres hlook hvalid hupd hsize =>
    have hv₀ := lookup_isLLBC_aux hΩ hlook
    obtain ⟨h', hnotAbs, rfl, hres'⟩ := ResolvePlace.of_llbc hΩ hres
    obtain ⟨hΩ', hupd'⟩ := update_compile hΩ hnotAbs rfl hupd
    refine ⟨hv₀, hΩ', .move hres' (lookup_compile hnotAbs hlook) ?_ (by simpa [compileVal] using hupd')
      (by simpa [compileVal_sizeof_of_isLLBC hv₀] using hsize)⟩
    simpa [Val.canMove, LeanDev.LLBC.Val.canMove, compileVal_canTakeMutBor_of_isLLBC hv₀] using hvalid
  | copy hread hcopy =>
    obtain ⟨hv₀, hread'⟩ := ReadPlace.of_llbc hΩ hread
    obtain ⟨hv', hcopy'⟩ := CopyVal.of_llbc hv₀ hcopy
    exact ⟨hv', hΩ, .copy hread' hcopy'⟩
  | const l => exact ⟨rfl, hΩ, .const (compileLit l)⟩
  | sumLeft _ ih => obtain ⟨hv, hΩ', heval'⟩ := ih hΩ; exact ⟨hv, hΩ', .sumLeft heval'⟩
  | sumRight _ ih => obtain ⟨hv, hΩ', heval'⟩ := ih hΩ; exact ⟨hv, hΩ', .sumRight heval'⟩
  | pair _ _ ih₀ ih₁ =>
    obtain ⟨hv₀, hΩ₁, heval₀⟩ := ih₀ hΩ
    obtain ⟨hv₁, hΩ₂, heval₁⟩ := ih₁ hΩ₁
    exact ⟨by simp [LeanDev.LLBC.Val.isLLBC, hv₀, hv₁], hΩ₂, .pair heval₀ heval₁⟩

theorem sharedLoanStep_compile_iff {Ω : LeanDev.LLBC.State} (hΩ : Ω.isLLBC)
    {v : LeanDev.LLBC.Val} (hv : v.isLLBC = Bool.true) {v_s' : Val} {ℓ : Loan} :
    SharedLoanStep (compileState Ω) (compileVal v) v_s' ℓ ↔
      ∃ v', v'.isLLBC = Bool.true ∧ v_s' = compileVal v' ∧
        LeanDev.LLBC.SharedLoanStep Ω v v' ℓ := by
  constructor
  · rintro (⟨v'', hloan, rfl⟩ | ⟨hne, hfresh, rfl⟩)
    · cases v <;> simp [compileVal] at hloan
      rcases hloan with ⟨rfl, rfl⟩
      exact ⟨_, hv, rfl, Or.inl ⟨_, rfl, rfl⟩⟩
    · refine ⟨.loanShr ℓ v, hv, rfl, Or.inr ⟨fun ℓ₀ v'' hEq => ?_, (compileState_freshLoan_iff_of_isLLBC hΩ ℓ).mp hfresh, rfl⟩⟩
      subst hEq; exact hne ℓ₀ (compileVal v'') rfl
  · rintro ⟨v', _, rfl, (⟨v'', rfl, rfl⟩ | ⟨hne, hfresh, rfl⟩)⟩
    · exact Or.inl ⟨compileVal v'', rfl, rfl⟩
    · refine Or.inr ⟨fun ℓ₀ v'' hEq => ?_, (compileState_freshLoan_iff_of_isLLBC hΩ ℓ).mpr hfresh, rfl⟩
      cases v <;> simp [compileVal] at hEq
      rcases hEq with ⟨rfl, rfl⟩; exact hne _ _ rfl

theorem EvalRval.to_llbc {Ω : LeanDev.LLBC.State} {Ω_s' : State} {rv : Rval} {v_s : Val}
    (hΩ : Ω.isLLBC) (heval : EvalRval .llbc (compileState Ω) rv v_s Ω_s') :
    ∃ v Ω', v.isLLBC = Bool.true ∧ Ω'.isLLBC ∧
      v_s = compileVal v ∧ Ω_s' = compileState Ω' ∧
      LeanDev.LLBC.EvalRval .llbc Ω (decompileRval rv) v Ω' := by
  cases heval with
  | op hop =>
    obtain ⟨v, Ω', hv, hΩ', rfl, rfl, hop_llbc⟩ := hop.to_llbc hΩ
    exact ⟨v, Ω', hv, hΩ', rfl, rfl, .op hop_llbc⟩
  | @mutBorrow _ p h v₀ ℓ τ hres hlook hvalid hfresh hupd hsize =>
    obtain ⟨hnotAbs, v_llbc, hv_isLLBC, hlook_llbc, rfl⟩ := lookup_inv hΩ hlook
    obtain ⟨Ω', hΩ', rfl, hupd_llbc⟩ := update_decompile hΩ hnotAbs rfl hupd
    exact ⟨.borrowMut ℓ v_llbc, Ω', hv_isLLBC, hΩ', rfl, rfl,
      .mutBorrow rfl (hres.to_llbc hΩ).2 hlook_llbc
        (by simpa [compileVal_canTakeMutBor_of_isLLBC hv_isLLBC] using hvalid)
        ((compileState_freshLoan_iff_of_isLLBC hΩ ℓ).mp hfresh) hupd_llbc
        (by simpa [compileVal_sizeof_of_isLLBC hv_isLLBC] using hsize)⟩
  | @sharedBorrow _ p h v₀ v' ℓ hres hlook hvalid hloan hupd =>
    obtain ⟨hnotAbs, v_llbc, hv_isLLBC, hlook_llbc, rfl⟩ := lookup_inv hΩ hlook
    obtain ⟨v'_llbc, hv'_isLLBC, rfl, hloan_llbc⟩ := (sharedLoanStep_compile_iff hΩ hv_isLLBC).mp hloan
    obtain ⟨Ω', hΩ', rfl, hupd_llbc⟩ := update_inv hΩ hnotAbs hv'_isLLBC hupd
    exact ⟨.borrowShr ℓ, Ω', rfl, hΩ', rfl, rfl,
      .sharedBorrow rfl (hres.to_llbc hΩ).2 hlook_llbc
        (by simpa [compileVal_canTakeImmBor_of_isLLBC hv_isLLBC] using hvalid) hloan_llbc hupd_llbc⟩
  | @reservedBorrow _ p h v₀ v' ℓ hres hlook hvalid hloan hupd =>
    obtain ⟨hnotAbs, v_llbc, hv_isLLBC, hlook_llbc, rfl⟩ := lookup_inv hΩ hlook
    obtain ⟨v'_llbc, hv'_isLLBC, rfl, hloan_llbc⟩ := (sharedLoanStep_compile_iff hΩ hv_isLLBC).mp hloan
    obtain ⟨Ω', hΩ', rfl, hupd_llbc⟩ := update_inv hΩ hnotAbs hv'_isLLBC hupd
    exact ⟨.borrowRes ℓ, Ω', rfl, hΩ', rfl, rfl,
      .reservedBorrow rfl (hres.to_llbc hΩ).2 hlook_llbc
        (by simpa [compileVal_canTakeImmBor_of_isLLBC hv_isLLBC] using hvalid) hloan_llbc hupd_llbc⟩
  | unOpNeg hop =>
    obtain ⟨_, Ω', hΩ', rfl, hop'⟩ := EvalOp.to_llbc_decompile hΩ hop
    exact ⟨.int (-_), Ω', rfl, hΩ', rfl, rfl, .unOpNeg hop'⟩
  | unOpNot hop =>
    obtain ⟨_, Ω', hΩ', rfl, hop'⟩ := EvalOp.to_llbc_decompile hΩ hop
    exact ⟨.lit (.bool (!_)), Ω', rfl, hΩ', rfl, rfl, .unOpNot hop'⟩
  | binOpAdd hop₀ hop₁ =>
    obtain ⟨_, Ω₁, hΩ₁, rfl, hop₀'⟩ := EvalOp.to_llbc_decompile hΩ hop₀
    obtain ⟨_, Ω₂, hΩ₂, rfl, hop₁'⟩ := EvalOp.to_llbc_decompile hΩ₁ hop₁
    exact ⟨.int (_ + _), Ω₂, rfl, hΩ₂, rfl, rfl, .binOpAdd hop₀' hop₁'⟩
  | binOpSub hop₀ hop₁ =>
    obtain ⟨_, Ω₁, hΩ₁, rfl, hop₀'⟩ := EvalOp.to_llbc_decompile hΩ hop₀
    obtain ⟨_, Ω₂, hΩ₂, rfl, hop₁'⟩ := EvalOp.to_llbc_decompile hΩ₁ hop₁
    exact ⟨.int (_ - _), Ω₂, rfl, hΩ₂, rfl, rfl, .binOpSub hop₀' hop₁'⟩
  | binOpMul hop₀ hop₁ =>
    obtain ⟨_, Ω₁, hΩ₁, rfl, hop₀'⟩ := EvalOp.to_llbc_decompile hΩ hop₀
    obtain ⟨_, Ω₂, hΩ₂, rfl, hop₁'⟩ := EvalOp.to_llbc_decompile hΩ₁ hop₁
    exact ⟨.int (_ * _), Ω₂, rfl, hΩ₂, rfl, rfl, .binOpMul hop₀' hop₁'⟩
  | binOpLe hop₀ hop₁ =>
    obtain ⟨_, Ω₁, hΩ₁, rfl, hop₀'⟩ := EvalOp.to_llbc_decompile hΩ hop₀
    obtain ⟨_, Ω₂, hΩ₂, rfl, hop₁'⟩ := EvalOp.to_llbc_decompile hΩ₁ hop₁
    exact ⟨.lit (.bool (decide (_ ≤ _))), Ω₂, rfl, hΩ₂, rfl, rfl, .binOpLe hop₀' hop₁'⟩
  | binOpEq hop₀ hop₁ =>
    obtain ⟨_, Ω₁, hΩ₁, rfl, hop₀'⟩ := EvalOp.to_llbc_decompile hΩ hop₀
    obtain ⟨_, Ω₂, hΩ₂, rfl, hop₁'⟩ := EvalOp.to_llbc_decompile hΩ₁ hop₁
    exact ⟨.lit (.bool (decide (_ = _))), Ω₂, rfl, hΩ₂, rfl, rfl, .binOpEq hop₀' hop₁'⟩
  | unOpNegSym hm | unOpNotSym hm | binOpArithSym hm | binOpCmpSym hm => simp at hm

theorem EvalRval.of_llbc {Ω Ω' : LeanDev.LLBC.State} {rv : LeanDev.LLBC.Rval} {v : LeanDev.LLBC.Val}
    (hΩ : Ω.isLLBC) (heval : LeanDev.LLBC.EvalRval .llbc Ω rv v Ω') :
    v.isLLBC = Bool.true ∧ Ω'.isLLBC ∧
      EvalRval .llbc (compileState Ω) (compileRval rv) (compileVal v) (compileState Ω') := by
  cases heval with
  | op hop =>
    obtain ⟨hv, hΩ', hop'⟩ := EvalOp.of_llbc hΩ hop; exact ⟨hv, hΩ', .op hop'⟩
  | mutBorrow _ hres hlook hvalid hfresh hupd hsize =>
    have hv₀ := lookup_isLLBC_aux hΩ hlook
    obtain ⟨h', hnotAbs, rfl, hres'⟩ := ResolvePlace.of_llbc hΩ hres
    obtain ⟨hΩ', hupd'⟩ := update_compile hΩ hnotAbs rfl hupd
    exact ⟨hv₀, hΩ', .mutBorrow hres' (lookup_compile hnotAbs hlook)
      (by simpa [compileVal_canTakeMutBor_of_isLLBC hv₀] using hvalid)
      ((compileState_freshLoan_iff_of_isLLBC hΩ _).mpr hfresh) hupd'
      (by simpa [compileVal_sizeof_of_isLLBC hv₀] using hsize)⟩
  | sharedBorrow _ hres hlook hvalid hloan hupd =>
    have hv₀ := lookup_isLLBC_aux hΩ hlook
    have hv' : ‹LeanDev.LLBC.Val›.isLLBC = Bool.true := by rcases hloan with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ <;> exact hv₀
    obtain ⟨h', hnotAbs, rfl, hres'⟩ := ResolvePlace.of_llbc hΩ hres
    obtain ⟨hΩ', hupd'⟩ := update_compile hΩ hnotAbs hv' hupd
    exact ⟨rfl, hΩ', .sharedBorrow hres' (lookup_compile hnotAbs hlook)
      (by simpa [compileVal_canTakeImmBor_of_isLLBC hv₀] using hvalid)
      ((sharedLoanStep_compile_iff hΩ hv₀).mpr ⟨_, hv', rfl, hloan⟩) hupd'⟩
  | reservedBorrow _ hres hlook hvalid hloan hupd =>
    have hv₀ := lookup_isLLBC_aux hΩ hlook
    have hv' : ‹LeanDev.LLBC.Val›.isLLBC = Bool.true := by rcases hloan with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ <;> exact hv₀
    obtain ⟨h', hnotAbs, rfl, hres'⟩ := ResolvePlace.of_llbc hΩ hres
    obtain ⟨hΩ', hupd'⟩ := update_compile hΩ hnotAbs hv' hupd
    exact ⟨rfl, hΩ', .reservedBorrow hres' (lookup_compile hnotAbs hlook)
      (by simpa [compileVal_canTakeImmBor_of_isLLBC hv₀] using hvalid)
      ((sharedLoanStep_compile_iff hΩ hv₀).mpr ⟨_, hv', rfl, hloan⟩) hupd'⟩
  | pointer hm => simp at hm
  | unOpNeg hop => obtain ⟨_, hΩ', hop'⟩ := EvalOp.of_llbc hΩ hop; exact ⟨rfl, hΩ', .unOpNeg hop'⟩
  | unOpNot hop => obtain ⟨_, hΩ', hop'⟩ := EvalOp.of_llbc hΩ hop; exact ⟨rfl, hΩ', .unOpNot hop'⟩
  | binOpAdd hop₀ hop₁ =>
    obtain ⟨_, hΩ₁, hop₀'⟩ := EvalOp.of_llbc hΩ hop₀
    obtain ⟨_, hΩ₂, hop₁'⟩ := EvalOp.of_llbc hΩ₁ hop₁
    exact ⟨rfl, hΩ₂, .binOpAdd hop₀' hop₁'⟩
  | binOpSub hop₀ hop₁ =>
    obtain ⟨_, hΩ₁, hop₀'⟩ := EvalOp.of_llbc hΩ hop₀
    obtain ⟨_, hΩ₂, hop₁'⟩ := EvalOp.of_llbc hΩ₁ hop₁
    exact ⟨rfl, hΩ₂, .binOpSub hop₀' hop₁'⟩
  | binOpMul hop₀ hop₁ =>
    obtain ⟨_, hΩ₁, hop₀'⟩ := EvalOp.of_llbc hΩ hop₀
    obtain ⟨_, hΩ₂, hop₁'⟩ := EvalOp.of_llbc hΩ₁ hop₁
    exact ⟨rfl, hΩ₂, .binOpMul hop₀' hop₁'⟩
  | binOpLe hop₀ hop₁ =>
    obtain ⟨_, hΩ₁, hop₀'⟩ := EvalOp.of_llbc hΩ hop₀
    obtain ⟨_, hΩ₂, hop₁'⟩ := EvalOp.of_llbc hΩ₁ hop₁
    exact ⟨rfl, hΩ₂, .binOpLe hop₀' hop₁'⟩
  | binOpEq hop₀ hop₁ =>
    obtain ⟨_, hΩ₁, hop₀'⟩ := EvalOp.of_llbc hΩ hop₀
    obtain ⟨_, hΩ₂, hop₁'⟩ := EvalOp.of_llbc hΩ₁ hop₁
    exact ⟨rfl, hΩ₂, .binOpEq hop₀' hop₁'⟩

/-! ### 3.3 `Reorg` Coincidence -/

private theorem decompileVal_canEndMutBor_of_isConcrete {v : Val} (hv : v.isConcrete = Bool.true) :
    (decompileVal v).canEndMutBor = v.canEndMutBor := by
  rw [← compileVal_canEndMutBor_of_isLLBC (decompileVal_isLLBC v), compileVal_decompileVal_of_isConcrete hv]

theorem Reorg.to_llbc {Ω : LeanDev.LLBC.State} {Ω_s' : State}
    (hΩ : Ω.isLLBC) (hreorg : Reorg .llbc (compileState Ω) Ω_s') :
    ∃ Ω', Ω'.isLLBC ∧ Ω_s' = compileState Ω' ∧ LeanDev.LLBC.Reorg .llbc Ω Ω' := by
  generalize hS : compileState Ω = S at hreorg
  induction hreorg generalizing Ω with
  | @endMutBorrow _ S₁ S' h_loan h_bor ℓ τ v hloan hbor hnotInBor hnotInAbs hvalid hupd₁ hupd₂ hsize _ =>
    subst hS
    obtain ⟨hloanNotAbs, _, _, hloan_llbc⟩ := lookup_decompile hΩ hloan
    obtain ⟨_, hconc : v.isConcrete = Bool.true, _, hbor_llbc⟩ := lookup_decompile hΩ hbor
    obtain ⟨Ω₁, hΩ₁, rfl, hupd₁_llbc⟩ := update_decompile hΩ hnotInAbs rfl hupd₁
    obtain ⟨Ω', hΩ', rfl, hupd₂_llbc⟩ := update_decompile hΩ₁ hloanNotAbs hconc hupd₂
    exact ⟨Ω', hΩ', rfl, .endMutBorrow (Or.inl rfl) hloan_llbc hbor_llbc
      (by rwa [decompileHole_insideBorrowedValue_of_not_insideAbs hnotInAbs])
      (by simpa [decompileVal_canEndMutBor_of_isConcrete hconc] using hvalid)
      hupd₁_llbc hupd₂_llbc (by simpa using hsize)⟩
  | @endSharedReservedBorrow _ S' h h_loan ℓ v v' hlook hv hnotInBor hnotInAbs hloan hupd =>
    subst hS
    obtain ⟨_, _, _, hlook_llbc⟩ := lookup_decompile hΩ hlook
    obtain ⟨_, _, _, hloan_llbc⟩ := lookup_decompile hΩ hloan
    obtain ⟨Ω', hΩ', rfl, hupd_llbc⟩ := update_decompile hΩ hnotInAbs rfl hupd
    exact ⟨Ω', hΩ', rfl, .endSharedReservedBorrow (Or.inl rfl) hlook_llbc
      (by rcases hv with rfl | rfl <;> simp [decompileVal])
      (by rwa [decompileHole_insideBorrowedValue_of_not_insideAbs hnotInAbs]) hloan_llbc hupd_llbc⟩
  | @endSharedLoan _ S' h ℓ v hlook hnoBor hupd =>
    subst hS
    obtain ⟨hnotInAbs, hconc : v.isConcrete = Bool.true, _, hlook_llbc⟩ := lookup_decompile hΩ hlook
    obtain ⟨Ω', hΩ', rfl, hupd_llbc⟩ := update_decompile hΩ hnotInAbs hconc hupd
    exact ⟨Ω', hΩ', rfl, .endSharedLoan (Or.inl rfl) hlook_llbc
      (mt (compileState_containsBorrowShrRes_iff_of_isLLBC hΩ _).mpr hnoBor) (by simp) hupd_llbc⟩
  | @activateReserved _ S₁ S₂ S₃ S' h_loan h_bor ℓ τ v hloan hbor hloanNotAbs hborNotAbs hvalid hnotInShr hclear₁ hclear₂ hnoLoan hupd₁ hupd₂ hsize =>
    subst hS
    obtain ⟨_, hconc : v.isConcrete = Bool.true, _, hloan_llbc⟩ := lookup_decompile hΩ hloan
    obtain ⟨_, _, _, hbor_llbc⟩ := lookup_decompile hΩ hbor
    obtain ⟨Ω₁, hΩ₁, rfl, hclear₁_llbc⟩ := update_decompile hΩ hborNotAbs rfl hclear₁
    obtain ⟨Ω₂, hΩ₂, rfl, hclear₂_llbc⟩ := update_decompile hΩ₁ hloanNotAbs hconc hclear₂
    obtain ⟨Ω₃, hΩ₃, rfl, hupd₁_llbc⟩ := update_decompile hΩ hborNotAbs (w_s := .borrowMut ℓ v) hconc hupd₁
    obtain ⟨Ω', hΩ', rfl, hupd₂_llbc⟩ := update_decompile hΩ₃ hloanNotAbs rfl hupd₂
    exact ⟨Ω', hΩ', rfl, .activateReserved (Or.inl rfl) hloan_llbc hbor_llbc
      (by simpa [decompileVal_canEndMutBor_of_isConcrete hconc] using hvalid)
      (by rwa [decompileHole_insideSharedValue_of_not_insideAbs hloanNotAbs])
      hclear₁_llbc hclear₂_llbc ((compileState_freshLoan_iff_of_isLLBC hΩ₂ ℓ).mp hnoLoan)
      hupd₁_llbc hupd₂_llbc (by simpa using hsize)⟩
  | expandPair hm | endAbstraction hm => simp at hm
  | seq _ _ ih₁ ih₂ =>
    subst hS
    obtain ⟨Ω₁, hΩ₁, rfl, hr₁⟩ := ih₁ hΩ rfl
    obtain ⟨Ω₂, hΩ₂, rfl, hr₂⟩ := ih₂ hΩ₁ rfl
    exact ⟨Ω₂, hΩ₂, rfl, .seq hr₁ hr₂⟩
  | none _ => subst hS; exact ⟨Ω, hΩ, rfl, .none Ω⟩

theorem Reorg.of_llbc {Ω Ω' : LeanDev.LLBC.State}
    (hΩ : Ω.isLLBC) (hreorg : LeanDev.LLBC.Reorg .llbc Ω Ω') :
    Ω'.isLLBC ∧ Reorg .llbc (compileState Ω) (compileState Ω') := by
  induction hreorg with
  | @endMutBorrow Ω₀ Ω₁ Ω' h_loan h_bor ℓ τ v _ hloan hbor hnotInBor hvalid hupd₁ hupd₂ hsize =>
    obtain ⟨h_loan', hloanNotAbs, hdec_loan, hloan'⟩ := lookup_translateHole_of_isLLBC hΩ hloan; subst hdec_loan
    obtain ⟨h_bor', hborNotAbs, hdec_bor, hbor'⟩ := lookup_translateHole_of_isLLBC hΩ hbor; subst hdec_bor
    have hv := lookup_isLLBC_aux hΩ hbor; change v.isLLBC = Bool.true at hv
    obtain ⟨hΩ₁, hupd₁'⟩ := update_compile hΩ hborNotAbs rfl hupd₁
    obtain ⟨hΩ', hupd₂'⟩ := update_compile hΩ₁ hloanNotAbs hv hupd₂
    exact ⟨hΩ', .endMutBorrow hloan' hbor'
      (by rwa [← decompileHole_insideBorrowedValue_of_not_insideAbs hborNotAbs]) hborNotAbs
      (by simpa [compileVal_canEndMutBor_of_isLLBC hv] using hvalid) hupd₁' hupd₂'
      (by simpa [compileVal_sizeof_of_isLLBC hv] using hsize) (by simp [hloanNotAbs])⟩
  | @endSharedReservedBorrow Ω₀ Ω' h h_loan ℓ v v' _ hlook hv hnotInBor hloan hupd =>
    obtain ⟨h', hnotInAbs, hdec, hlook'⟩ := lookup_translateHole_of_isLLBC hΩ hlook; subst hdec
    obtain ⟨h_loan', _, _, hloan'⟩ := lookup_translateHole_of_isLLBC hΩ hloan
    obtain ⟨hΩ', hupd'⟩ := update_compile hΩ hnotInAbs rfl hupd
    exact ⟨hΩ', .endSharedReservedBorrow hlook' (by rcases hv with rfl | rfl <;> simp [compileVal])
      (by rwa [← decompileHole_insideBorrowedValue_of_not_insideAbs hnotInAbs]) hnotInAbs hloan' hupd'⟩
  | @endSharedLoan Ω₀ Ω' h ℓ v _ hlook hnoBor _ hupd =>
    obtain ⟨h', hnotInAbs, hdec, hlook'⟩ := lookup_translateHole_of_isLLBC hΩ hlook; subst hdec
    have hv := lookup_isLLBC_aux hΩ hlook; change v.isLLBC = Bool.true at hv
    obtain ⟨hΩ', hupd'⟩ := update_compile hΩ hnotInAbs hv hupd
    exact ⟨hΩ', .endSharedLoan hlook' (mt (compileState_containsBorrowShrRes_iff_of_isLLBC hΩ ℓ).mp hnoBor) hupd'⟩
  | @activateReserved Ω₀ Ω₁ Ω₂ Ω₃ Ω' h_loan h_bor ℓ τ v _ hloan hbor hvalid hnotInShr hclear₁ hclear₂ hnoLoan hupd₁ hupd₂ hsize =>
    obtain ⟨h_loan', hloanNotAbs, hdec_loan, hloan'⟩ := lookup_translateHole_of_isLLBC hΩ hloan; subst hdec_loan
    obtain ⟨h_bor', hborNotAbs, hdec_bor, hbor'⟩ := lookup_translateHole_of_isLLBC hΩ hbor; subst hdec_bor
    have hv := lookup_isLLBC_aux hΩ hloan; change v.isLLBC = Bool.true at hv
    obtain ⟨hΩ₁, hclear₁'⟩ := update_compile hΩ hborNotAbs rfl hclear₁
    obtain ⟨hΩ₂, hclear₂'⟩ := update_compile hΩ₁ hloanNotAbs hv hclear₂
    obtain ⟨hΩ₃, hupd₁'⟩ := update_compile hΩ hborNotAbs (w := .borrowMut ℓ v) hv hupd₁
    obtain ⟨hΩ', hupd₂'⟩ := update_compile hΩ₃ hloanNotAbs rfl hupd₂
    exact ⟨hΩ', .activateReserved hloan' hbor' hloanNotAbs hborNotAbs
      (by simpa [compileVal_canEndMutBor_of_isLLBC hv] using hvalid)
      (by rwa [← decompileHole_insideSharedValue_of_not_insideAbs hloanNotAbs])
      hclear₁' hclear₂' ((compileState_freshLoan_iff_of_isLLBC hΩ₂ ℓ).mpr hnoLoan)
      hupd₁' hupd₂' (by simpa [compileVal_sizeof_of_isLLBC hv] using hsize)⟩
  | endPointer hm | endLoc hm | sharedLoanToLoc hm => simp at hm
  | seq _ _ ih₁ ih₂ =>
    obtain ⟨hΩ₁, hr₁⟩ := ih₁ hΩ; obtain ⟨hΩ₂, hr₂⟩ := ih₂ hΩ₁
    exact ⟨hΩ₂, .seq hr₁ hr₂⟩
  | none _ => exact ⟨hΩ, .none _⟩

/-! ### 3.4 `StepEvalStmt` and `Diverges` Coincidence -/

/-- Compile a `StepResult` from `LeanDev.LLBC` to `LeanDev.LLBCSharp`. -/
def compileStepResult : LeanDev.LLBC.StepResult → LeanDev.LLBCSharp.StepResult
  | .done r Ω => .done (compileOutcome r) (compileState Ω)
  | .div => .div

/-- Decompile a `StepResult` from `LeanDev.LLBCSharp` to `LeanDev.LLBC`. -/
def decompileStepResult : LeanDev.LLBCSharp.StepResult → LeanDev.LLBC.StepResult
  | .done r Ω => .done (decompileOutcome r) (decompileState Ω)
  | .div => .div

theorem InitVars.to_llbc {Ω : LeanDev.LLBC.State} {Ω_s' : State} {xs : List (Var × Ty)}
    (hΩ : Ω.isLLBC) (hinit : InitVars (compileState Ω) xs Ω_s') :
    ∃ Ω', Ω'.isLLBC ∧ Ω_s' = compileState Ω' ∧ LeanDev.LLBC.InitVars Ω (xs.map decompileVarTy) Ω' := by
  generalize hS : compileState Ω = S at hinit
  induction hinit generalizing Ω with
  | nil _ => subst hS; exact ⟨Ω, hΩ, rfl, .nil Ω⟩
  | @cons _ _ x τ xs hfresh _ ih =>
    subst hS
    obtain ⟨Ω', hΩ', rfl, hrest_llbc⟩ :=
      ih (set_isLLBC_aux (w := .bot (decompileTy τ)) hΩ (.var x) rfl) (by simp [compileIdent, compileVal])
    exact ⟨Ω', hΩ', rfl, .cons (by simpa [compileState_apply, decompileIdent] using hfresh) hrest_llbc⟩

theorem InitVars.of_llbc {Ω Ω' : LeanDev.LLBC.State} {xs : List (Var × LeanDev.LLBC.Ty)}
    (hΩ : Ω.isLLBC) (hinit : LeanDev.LLBC.InitVars Ω xs Ω') :
    Ω'.isLLBC ∧ InitVars (compileState Ω) (xs.map compileVarTy) (compileState Ω') := by
  induction hinit with
  | nil _ => exact ⟨hΩ, .nil _⟩
  | @cons Ω₀ _ x τ xs hfresh _ ih =>
    obtain ⟨hΩ', hrest'⟩ := ih (set_isLLBC_aux hΩ (.var x) rfl)
    simp only [compileState_set, compileIdent, compileVal] at hrest'
    exact ⟨hΩ', .cons (by simp [compileState_apply, decompileIdent, hfresh]) hrest'⟩

theorem PassArgs.to_llbc {Ω : LeanDev.LLBC.State} {Ω_s' : State} {xs : List (Var × Ty)} {ops : List Operand}
    (hΩ : Ω.isLLBC) (hargs : PassArgs .llbc (compileState Ω) xs ops Ω_s') :
    ∃ Ω', Ω'.isLLBC ∧ Ω_s' = compileState Ω' ∧
      LeanDev.LLBC.PassArgs .llbc Ω (xs.map decompileVarTy) (ops.map decompileOperand) Ω' := by
  generalize hS : compileState Ω = S at hargs
  induction hargs generalizing Ω with
  | nil _ => subst hS; exact ⟨Ω, hΩ, rfl, .nil Ω⟩
  | @cons _ S₁ S₂ x τ xs op ops v hop hfresh _ hsize ih =>
    subst hS
    obtain ⟨v_llbc, Ω₁, hv_isLLBC, hΩ₁, rfl, rfl, hop_llbc⟩ := hop.to_llbc hΩ
    obtain ⟨Ω₂, hΩ₂, rfl, hrest_llbc⟩ := ih (set_isLLBC_aux hΩ₁ (.var x) hv_isLLBC) (by simp [compileIdent])
    exact ⟨Ω₂, hΩ₂, rfl, .cons hop_llbc (by simpa [compileState_apply, decompileIdent] using hfresh)
      hrest_llbc (by simpa [compileVal_sizeof_of_isLLBC hv_isLLBC] using hsize)⟩

theorem PassArgs.of_llbc {Ω Ω' : LeanDev.LLBC.State} {xs : List (Var × LeanDev.LLBC.Ty)} {ops : List LeanDev.LLBC.Operand}
    (hΩ : Ω.isLLBC) (hargs : LeanDev.LLBC.PassArgs .llbc Ω xs ops Ω') :
    Ω'.isLLBC ∧ PassArgs .llbc (compileState Ω) (xs.map compileVarTy) (ops.map compileOperand) (compileState Ω') := by
  induction hargs with
  | nil _ => exact ⟨hΩ, .nil _⟩
  | @cons Ω₀ Ω₁ Ω₂ x τ xs op ops v hop hfresh _ hsize ih =>
    obtain ⟨hv, hΩ₁, hop'⟩ := EvalOp.of_llbc hΩ hop
    obtain ⟨hΩ₂, hrest'⟩ := ih (set_isLLBC_aux hΩ₁ (.var x) hv)
    simp only [compileState_set, compileIdent] at hrest'
    exact ⟨hΩ₂, .cons hop' (by simp [compileState_apply, decompileIdent, hfresh]) hrest'
      (by simpa [compileVal_sizeof_of_isLLBC hv] using hsize)⟩

theorem DropVars.to_llbc {Ω : LeanDev.LLBC.State} {Ω_s' : State} {xs : List (Var × Ty)}
    (hΩ : Ω.isLLBC) (hdrop : DropVars .llbc (compileState Ω) xs Ω_s') :
    ∃ Ω', Ω'.isLLBC ∧ Ω_s' = compileState Ω' ∧ LeanDev.LLBC.DropVars .llbc Ω (xs.map decompileVarTy) Ω' := by
  generalize hS : compileState Ω = S at hdrop
  induction hdrop generalizing Ω with
  | nil _ => subst hS; exact ⟨Ω, hΩ, rfl, .nil Ω⟩
  | @cons _ S₁ S₂ x τ xs h v_p u hres hlook hoverwrite hupd hfresh _ hsize_p ih =>
    subst hS
    obtain ⟨hnotAbs, vp_llbc, hvp, hlook_llbc, rfl⟩ := lookup_inv hΩ hlook
    obtain ⟨Ω₁, hΩ₁, rfl, hupd_llbc⟩ := update_decompile hΩ hnotAbs rfl hupd
    have hΩ₁_erase := erase_isLLBC_aux (set_isLLBC_aux hΩ₁ (.unnamed u) hvp) (.var x)
    obtain ⟨Ω₂, hΩ₂, rfl, hrest_llbc⟩ := ih hΩ₁_erase (by simp [compileIdent])
    exact ⟨Ω₂, hΩ₂, rfl, .cons (hres.to_llbc hΩ).2 hlook_llbc
      (by simpa [compileVal_canOverwriteInAssign_of_isLLBC hvp] using hoverwrite) hupd_llbc
      (by simpa [compileState_apply, decompileIdent] using hfresh) hrest_llbc
      (by simpa [compileVal_sizeof_of_isLLBC hvp] using hsize_p)⟩

theorem DropVars.of_llbc {Ω Ω' : LeanDev.LLBC.State} {xs : List (Var × LeanDev.LLBC.Ty)}
    (hΩ : Ω.isLLBC) (hdrop : LeanDev.LLBC.DropVars .llbc Ω xs Ω') :
    Ω'.isLLBC ∧ DropVars .llbc (compileState Ω) (xs.map compileVarTy) (compileState Ω') := by
  induction hdrop with
  | nil _ => exact ⟨hΩ, .nil _⟩
  | @cons Ω₀ Ω₁ Ω₂ x τ xs h v_p u hres hlook hoverwrite hupd hfresh _ hsize_p ih =>
    obtain ⟨h', hnotAbs, hdec, hres'⟩ := ResolvePlace.of_llbc hΩ hres; subst hdec
    have hvp := lookup_isLLBC_aux hΩ hlook
    obtain ⟨hΩ₁, hupd'⟩ := update_compile hΩ hnotAbs rfl hupd
    obtain ⟨hΩ₂, hrest'⟩ := ih (erase_isLLBC_aux (set_isLLBC_aux hΩ₁ (.unnamed u) hvp) (.var x))
    simp only [compileState_erase, compileState_set, compileIdent] at hrest'
    exact ⟨hΩ₂, .cons hres' (lookup_compile hnotAbs hlook)
      (by simpa [compileVal_canOverwriteInAssign_of_isLLBC hvp] using hoverwrite) hupd'
      (by simp [compileState_apply, decompileIdent, hfresh]) hrest'
      (by simpa [compileVal_sizeof_of_isLLBC hvp] using hsize_p)⟩

theorem PopReturn.to_llbc {Ω : LeanDev.LLBC.State} {Ω_s' : State} {retVar : Var} {retTy : Ty} {dest : Place}
    (hΩ : Ω.isLLBC) (hpop : PopReturn .llbc (compileState Ω) retVar retTy dest Ω_s') :
    ∃ Ω', Ω'.isLLBC ∧ Ω_s' = compileState Ω' ∧
      LeanDev.LLBC.PopReturn .llbc Ω retVar (decompileTy retTy) (decompilePlace dest) Ω' := by
  rcases hpop with ⟨hmove, hres, hlook, hoverwrite, hupd, hfresh, hsize_p, hsize_v⟩
  obtain ⟨v_ret, Ω₁, hv_ret, hΩ₁, rfl, rfl, hmove_llbc⟩ := hmove.to_llbc hΩ
  have herase_eq : (compileState Ω₁).erase (.var retVar) = compileState (Ω₁.erase (.var retVar)) := by
    simp [compileIdent]
  rw [herase_eq] at hres hlook hupd
  have hΩ₁_erase := erase_isLLBC_aux hΩ₁ (.var retVar)
  obtain ⟨hnotAbs, vp_llbc, hvp, hlook_llbc, rfl⟩ := lookup_inv hΩ₁_erase hlook
  obtain ⟨Ω₂, hΩ₂, rfl, hupd_llbc⟩ := update_inv hΩ₁_erase hnotAbs hv_ret hupd
  exact ⟨_, set_isLLBC_aux hΩ₂ (.unnamed _) hvp, by simp only [compileState_set, compileIdent]; rfl,
    hmove_llbc, (hres.to_llbc hΩ₁_erase).2, hlook_llbc,
    by simpa [compileVal_canOverwriteInAssign_of_isLLBC hvp] using hoverwrite,
    hupd_llbc, by simpa [compileState_apply, decompileIdent] using hfresh,
    by simpa [compileVal_sizeof_of_isLLBC hvp] using hsize_p,
    by simpa [compileVal_sizeof_of_isLLBC hv_ret] using hsize_v⟩

theorem PopReturn.of_llbc {Ω Ω' : LeanDev.LLBC.State} {retVar : Var} {retTy : LeanDev.LLBC.Ty} {dest : LeanDev.LLBC.Place}
    (hΩ : Ω.isLLBC) (hpop : LeanDev.LLBC.PopReturn .llbc Ω retVar retTy dest Ω') :
    Ω'.isLLBC ∧ PopReturn .llbc (compileState Ω) retVar (compileTy retTy) (compilePlace dest) (compileState Ω') := by
  rcases hpop with ⟨hmove, hres, hlook, hoverwrite, hupd, hfresh, hsize_p, hsize_v⟩
  obtain ⟨hv_ret, hΩ₁, hmove'⟩ := EvalOp.of_llbc hΩ hmove
  have hΩ₁_erase := erase_isLLBC_aux hΩ₁ (.var retVar)
  obtain ⟨h', hnotAbs, hdec, hres'⟩ := ResolvePlace.of_llbc hΩ₁_erase hres; subst hdec
  have hvp := lookup_isLLBC_aux hΩ₁_erase hlook
  have hlook' := lookup_compile hnotAbs hlook
  obtain ⟨hΩ₂, hupd'⟩ := update_compile hΩ₁_erase hnotAbs hv_ret hupd
  simp only [compileState_erase, compileIdent] at hres' hlook' hupd'
  refine ⟨set_isLLBC_aux hΩ₂ _ hvp, ?_⟩
  simpa [compileState_set, compileIdent] using PopReturn.mk hmove' hres' hlook'
    (by simpa [compileVal_canOverwriteInAssign_of_isLLBC hvp] using hoverwrite) hupd'
    (by simp [compileState_apply, decompileIdent, hfresh])
    (by simpa [compileVal_sizeof_of_isLLBC hvp] using hsize_p)
    (by simpa [compileVal_sizeof_of_isLLBC hv_ret] using hsize_v)

private theorem done_isLLBC {r₀ : LeanDev.LLBC.Outcome} {Ω₀ : LeanDev.LLBC.State} (hΩ₀ : Ω₀.isLLBC) :
    ∀ r Ω', LeanDev.LLBC.StepResult.done r₀ Ω₀ = .done r Ω' → Ω'.isLLBC := by
  rintro _ _ ⟨⟩; exact hΩ₀

private theorem div_isLLBC :
    ∀ r Ω', LeanDev.LLBC.StepResult.div = .done r Ω' → Ω'.isLLBC := by
  rintro _ _ ⟨⟩

private theorem eq_compileStepResult_done {r_s : Outcome} {Ω_s : State} {res : LeanDev.LLBC.StepResult}
    (hdone : ∀ r Ω', res = .done r Ω' → Ω'.isLLBC)
    (h : .done r_s Ω_s = compileStepResult res) :
    ∃ Ω', Ω'.isLLBC ∧ Ω_s = compileState Ω' ∧ res = .done (decompileOutcome r_s) Ω' := by
  cases res with
  | div => simp [compileStepResult] at h
  | done r₀ Ω₀ =>
    simp [compileStepResult] at h
    rcases h with ⟨rfl, rfl⟩
    exact ⟨Ω₀, hdone r₀ Ω₀ rfl, rfl, by rw [decompileOutcome_compileOutcome]⟩

private theorem eq_compileStepResult_div {res : LeanDev.LLBC.StepResult}
    (h : .div = compileStepResult res) : res = .div := by
  cases res <;> simp [compileStepResult] at h; rfl

theorem StepEvalStmt.to_llbc {prog : Prog} {n : Nat} {Ω : LeanDev.LLBC.State} {s : Stmt} {res_s : StepResult}
    (hΩ : Ω.isLLBC) (heval : StepEvalStmt .llbc prog n (compileState Ω) s res_s) :
    ∃ res, (∀ r Ω', res = .done r Ω' → Ω'.isLLBC) ∧
      res_s = compileStepResult res ∧
      LeanDev.LLBC.StepEvalStmt .llbc (decompileProg prog) n Ω (decompileStmt s) res := by
  generalize hS : compileState Ω = S at heval
  induction heval generalizing Ω with
  | zero _ s₀ => subst hS; exact ⟨.div, div_isLLBC, rfl, .zero Ω (decompileStmt s₀)⟩
  | reorg hreorg _ ih =>
    subst hS
    obtain ⟨Ω₁, hΩ₁, rfl, hreorg_llbc⟩ := hreorg.to_llbc hΩ
    obtain ⟨res, hdone, rfl, heval_llbc⟩ := ih hΩ₁ rfl
    exact ⟨res, hdone, rfl, .reorg hreorg_llbc heval_llbc⟩
  | skip k _ => subst hS; exact ⟨.done .unit Ω, done_isLLBC hΩ, rfl, .skip k Ω⟩
  | seqUnit _ _ ih₀ ih₁ =>
    subst hS
    obtain ⟨_, hdone₀, hres₀_eq, heval₀_llbc⟩ := ih₀ hΩ rfl
    obtain ⟨Ω₁, hΩ₁, rfl, rfl⟩ := eq_compileStepResult_done hdone₀ hres₀_eq
    obtain ⟨res₁, hdone₁, rfl, heval₁_llbc⟩ := ih₁ hΩ₁ rfl
    exact ⟨res₁, hdone₁, rfl, .seqUnit heval₀_llbc heval₁_llbc⟩
  | seqPropagate hr _ ih₀ =>
    subst hS
    obtain ⟨_, hdone₀, hres₀_eq, heval₀_llbc⟩ := ih₀ hΩ rfl
    obtain ⟨Ω₁, hΩ₁, rfl, rfl⟩ := eq_compileStepResult_done hdone₀ hres₀_eq
    exact ⟨_, done_isLLBC hΩ₁, by simp [compileStepResult],
      .seqPropagate (fun h => hr ((compileOutcome_decompileOutcome _).symm.trans (congrArg compileOutcome h))) heval₀_llbc⟩
  | seqDiv _ ih₀ =>
    subst hS
    obtain ⟨_, _, hres₀_eq, heval₀_llbc⟩ := ih₀ hΩ rfl
    cases eq_compileStepResult_div hres₀_eq
    exact ⟨.div, div_isLLBC, rfl, .seqDiv heval₀_llbc⟩
  | ifTrue hcond _ ih =>
    subst hS
    obtain ⟨_, Ω', hΩ', rfl, hcond_llbc⟩ := EvalOp.to_llbc_decompile hΩ hcond
    obtain ⟨res, hdone, rfl, heval_llbc⟩ := ih hΩ' rfl
    exact ⟨res, hdone, rfl, .ifTrue hcond_llbc heval_llbc⟩
  | ifFalse hcond _ ih =>
    subst hS
    obtain ⟨_, Ω', hΩ', rfl, hcond_llbc⟩ := EvalOp.to_llbc_decompile hΩ hcond
    obtain ⟨res, hdone, rfl, heval_llbc⟩ := ih hΩ' rfl
    exact ⟨res, hdone, rfl, .ifFalse hcond_llbc heval_llbc⟩
  | matchSum hread hbranch _ ih =>
    subst hS
    obtain ⟨v₀, hv₀, rfl, hread_llbc⟩ := hread.to_llbc hΩ
    obtain ⟨res, hdone, rfl, heval_llbc⟩ := ih hΩ rfl
    rcases hbranch with ⟨v', τ₁, hstrip, rfl⟩ | ⟨v', τ₀, hstrip, rfl⟩ <;>
      rw [compileVal_stripLoans_of_isLLBC hv₀] at hstrip <;>
      cases hstrip_eq : v₀.stripLoansAndLocs <;> rw [hstrip_eq] at hstrip <;> simp [compileVal] at hstrip
    · exact ⟨res, hdone, rfl, .matchSum hread_llbc (Or.inl ⟨_, _, hstrip_eq, rfl⟩) heval_llbc⟩
    · exact ⟨res, hdone, rfl, .matchSum hread_llbc (Or.inr ⟨_, _, hstrip_eq, rfl⟩) heval_llbc⟩
  | output hread hcopy =>
    subst hS
    obtain ⟨v₀, hv₀, rfl, hread_llbc⟩ := hread.to_llbc hΩ
    obtain ⟨_, _, hcopy_llbc⟩ := hcopy.to_llbc
    rw [decompileVal_compileVal_of_isLLBC hv₀] at hcopy_llbc
    exact ⟨.done .unit Ω, done_isLLBC hΩ, rfl, .output hread_llbc hcopy_llbc⟩
  | @assign _ _ S' S'' p rv h v v_p u hrv hres hlook hoverwrite hupd hfresh hsize_p hsize_v =>
    subst hS
    obtain ⟨v_llbc, Ω', hv_isLLBC, hΩ', rfl, rfl, hrv_llbc⟩ := hrv.to_llbc hΩ
    obtain ⟨hnotAbs, vp_llbc, hvp, hlook_llbc, rfl⟩ := lookup_inv hΩ' hlook
    obtain ⟨Ω'', hΩ'', rfl, hupd_llbc⟩ := update_inv hΩ' hnotAbs hv_isLLBC hupd
    refine ⟨.done .unit (Ω''.set (.unnamed u) vp_llbc), done_isLLBC (set_isLLBC_aux hΩ'' _ hvp),
      by simp [compileStepResult, compileOutcome, compileIdent], ?_⟩
    exact .assign hrv_llbc (hres.to_llbc hΩ').2 hlook_llbc
      (by simpa [compileVal_canOverwriteInAssign_of_isLLBC hvp] using hoverwrite) hupd_llbc
      (by simpa [compileState_apply, decompileIdent] using hfresh)
      (by simpa [compileVal_sizeof_of_isLLBC hvp] using hsize_p)
      (by simpa [compileVal_sizeof_of_isLLBC hv_isLLBC] using hsize_v)
  | ret k _ => subst hS; exact ⟨.done .ret Ω, done_isLLBC hΩ, rfl, .ret k Ω⟩
  | panic k _ => subst hS; exact ⟨.done .panic Ω, done_isLLBC hΩ, rfl, .panic k Ω⟩
  | brk k _ i => subst hS; exact ⟨.done (.brk i) Ω, done_isLLBC hΩ, rfl, .brk k Ω i⟩
  | cont k _ i => subst hS; exact ⟨.done (.cont i) Ω, done_isLLBC hΩ, rfl, .cont k Ω i⟩
  | loopBreakInner _ ih =>
    subst hS
    obtain ⟨_, hdone, hres_eq, heval_llbc⟩ := ih hΩ rfl
    obtain ⟨Ω', hΩ', rfl, rfl⟩ := eq_compileStepResult_done hdone hres_eq
    exact ⟨.done .unit Ω', done_isLLBC hΩ', rfl, .loopBreakInner heval_llbc⟩
  | loopBreakOuter _ ih =>
    subst hS
    obtain ⟨_, hdone, hres_eq, heval_llbc⟩ := ih hΩ rfl
    obtain ⟨Ω', hΩ', rfl, rfl⟩ := eq_compileStepResult_done hdone hres_eq
    exact ⟨.done (.brk _) Ω', done_isLLBC hΩ', rfl, .loopBreakOuter heval_llbc⟩
  | loopContinueInner _ _ ih₁ ih₂ =>
    subst hS
    obtain ⟨_, hdone₁, hres₁_eq, heval₁_llbc⟩ := ih₁ hΩ rfl
    obtain ⟨Ω', hΩ', rfl, rfl⟩ := eq_compileStepResult_done hdone₁ hres₁_eq
    obtain ⟨res₂, hdone₂, rfl, heval₂_llbc⟩ := ih₂ hΩ' rfl
    exact ⟨res₂, hdone₂, rfl, .loopContinueInner heval₁_llbc heval₂_llbc⟩
  | loopContinueOuter _ ih =>
    subst hS
    obtain ⟨_, hdone, hres_eq, heval_llbc⟩ := ih hΩ rfl
    obtain ⟨Ω', hΩ', rfl, rfl⟩ := eq_compileStepResult_done hdone hres_eq
    exact ⟨.done (.cont _) Ω', done_isLLBC hΩ', rfl, .loopContinueOuter heval_llbc⟩
  | loopPanic _ ih =>
    subst hS
    obtain ⟨_, hdone, hres_eq, heval_llbc⟩ := ih hΩ rfl
    obtain ⟨Ω', hΩ', rfl, rfl⟩ := eq_compileStepResult_done hdone hres_eq
    exact ⟨.done .panic Ω', done_isLLBC hΩ', rfl, .loopPanic heval_llbc⟩
  | loopReturn _ ih =>
    subst hS
    obtain ⟨_, hdone, hres_eq, heval_llbc⟩ := ih hΩ rfl
    obtain ⟨Ω', hΩ', rfl, rfl⟩ := eq_compileStepResult_done hdone hres_eq
    exact ⟨.done .ret Ω', done_isLLBC hΩ', rfl, .loopReturn heval_llbc⟩
  | loopDiv _ ih =>
    subst hS
    obtain ⟨_, _, hres_eq, heval_llbc⟩ := ih hΩ rfl
    cases eq_compileStepResult_div hres_eq
    exact ⟨.div, div_isLLBC, rfl, .loopDiv heval_llbc⟩
  | callRet hfd hargs hinit _ hdrop hpop ih =>
    subst hS
    have hfd_llbc := (decompileProg_findFun? prog _).trans (congrArg (Option.map decompileFunDecl) hfd)
    obtain ⟨Ω₁, hΩ₁, rfl, hargs_llbc⟩ := hargs.to_llbc hΩ
    obtain ⟨Ω₂, hΩ₂, rfl, hinit_llbc⟩ := hinit.to_llbc hΩ₁
    obtain ⟨_, hdone_body, hres_eq, hbody_llbc⟩ := ih hΩ₂ rfl
    obtain ⟨Ω₃, hΩ₃, rfl, rfl⟩ := eq_compileStepResult_done hdone_body hres_eq
    obtain ⟨Ω₄, hΩ₄, rfl, hdrop_llbc⟩ := hdrop.to_llbc hΩ₃
    obtain ⟨Ω₅, hΩ₅, rfl, hpop_llbc⟩ := hpop.to_llbc hΩ₄
    simp only [compileState_freshVarShift, List.map_append, List.map_cons,
      decompileVarTy, decompileFunDecl_shiftVars_params, decompileFunDecl_shiftVars_locals,
      decompileFunDecl_shiftVars_retVar, decompileFunDecl_shiftVars_retTy,
      decompileFunDecl_shiftVars_body] at hargs_llbc hinit_llbc hbody_llbc hdrop_llbc hpop_llbc
    exact ⟨.done .unit Ω₅, done_isLLBC hΩ₅, rfl,
      .callRet hfd_llbc hargs_llbc hinit_llbc hbody_llbc hdrop_llbc hpop_llbc⟩
  | callPanic hfd hargs hinit _ ih =>
    subst hS
    have hfd_llbc := (decompileProg_findFun? prog _).trans (congrArg (Option.map decompileFunDecl) hfd)
    obtain ⟨Ω₁, hΩ₁, rfl, hargs_llbc⟩ := hargs.to_llbc hΩ
    obtain ⟨Ω₂, hΩ₂, rfl, hinit_llbc⟩ := hinit.to_llbc hΩ₁
    obtain ⟨_, hdone_body, hres_eq, hbody_llbc⟩ := ih hΩ₂ rfl
    obtain ⟨Ω₃, hΩ₃, rfl, rfl⟩ := eq_compileStepResult_done hdone_body hres_eq
    simp only [compileState_freshVarShift, List.map_cons,
      decompileVarTy, decompileFunDecl_shiftVars_params, decompileFunDecl_shiftVars_locals,
      decompileFunDecl_shiftVars_retVar, decompileFunDecl_shiftVars_retTy,
      decompileFunDecl_shiftVars_body] at hargs_llbc hinit_llbc hbody_llbc
    exact ⟨.done .panic Ω₃, done_isLLBC hΩ₃, rfl,
      .callPanic hfd_llbc hargs_llbc hinit_llbc hbody_llbc⟩
  | callDiv hfd hargs hinit _ ih =>
    subst hS
    have hfd_llbc := (decompileProg_findFun? prog _).trans (congrArg (Option.map decompileFunDecl) hfd)
    obtain ⟨Ω₁, hΩ₁, rfl, hargs_llbc⟩ := hargs.to_llbc hΩ
    obtain ⟨Ω₂, hΩ₂, rfl, hinit_llbc⟩ := hinit.to_llbc hΩ₁
    obtain ⟨_, _, hres_eq, hbody_llbc⟩ := ih hΩ₂ rfl
    cases eq_compileStepResult_div hres_eq
    simp only [compileState_freshVarShift, List.map_cons,
      decompileVarTy, decompileFunDecl_shiftVars_params, decompileFunDecl_shiftVars_locals,
      decompileFunDecl_shiftVars_retVar, decompileFunDecl_shiftVars_retTy,
      decompileFunDecl_shiftVars_body] at hargs_llbc hinit_llbc hbody_llbc
    exact ⟨.div, div_isLLBC, rfl, .callDiv hfd_llbc hargs_llbc hinit_llbc hbody_llbc⟩

theorem StepEvalStmt.of_llbc {prog : LeanDev.LLBC.Prog} {n : Nat} {Ω : LeanDev.LLBC.State} {s : LeanDev.LLBC.Stmt}
    {res : LeanDev.LLBC.StepResult}
    (hΩ : Ω.isLLBC) (heval : LeanDev.LLBC.StepEvalStmt .llbc prog n Ω s res) :
    (∀ r Ω', res = .done r Ω' → Ω'.isLLBC) ∧
      StepEvalStmt .llbc (compileProg prog) n (compileState Ω) (compileStmt s) (compileStepResult res) := by
  induction heval with
  | zero Ω₀ s₀ => exact ⟨div_isLLBC, .zero (compileState Ω₀) (compileStmt s₀)⟩
  | reorg hreorg _ ih =>
    obtain ⟨hΩ₁, hreorg'⟩ := Reorg.of_llbc hΩ hreorg
    obtain ⟨hdone, heval'⟩ := ih hΩ₁
    exact ⟨hdone, .reorg hreorg' heval'⟩
  | skip k Ω₀ => exact ⟨done_isLLBC hΩ, .skip k (compileState Ω₀)⟩
  | seqUnit _ _ ih₀ ih₁ =>
    obtain ⟨hdone₀, heval₀'⟩ := ih₀ hΩ
    obtain ⟨hdone₁, heval₁'⟩ := ih₁ (hdone₀ .unit _ rfl)
    exact ⟨hdone₁, .seqUnit heval₀' heval₁'⟩
  | @seqPropagate k Ω₀ Ω₁ s₀ s₁ r hr _ ih₀ =>
    obtain ⟨hdone₀, heval₀'⟩ := ih₀ hΩ
    exact ⟨hdone₀, .seqPropagate (by intro h; exact hr (by cases r <;> simp [compileOutcome] at h <;> rfl)) heval₀'⟩
  | seqDiv _ ih₀ => exact ⟨div_isLLBC, .seqDiv (ih₀ hΩ).2⟩
  | ifTrue hcond _ ih =>
    obtain ⟨_, hΩ', hcond'⟩ := EvalOp.of_llbc hΩ hcond
    obtain ⟨hdone, heval'⟩ := ih hΩ'
    exact ⟨hdone, .ifTrue hcond' heval'⟩
  | ifFalse hcond _ ih =>
    obtain ⟨_, hΩ', hcond'⟩ := EvalOp.of_llbc hΩ hcond
    obtain ⟨hdone, heval'⟩ := ih hΩ'
    exact ⟨hdone, .ifFalse hcond' heval'⟩
  | matchSum hread hbranch _ ih =>
    obtain ⟨hv, hread'⟩ := ReadPlace.of_llbc hΩ hread
    obtain ⟨hdone, heval'⟩ := ih hΩ
    rcases hbranch with ⟨v', τ₁, hstrip, rfl⟩ | ⟨v', τ₀, hstrip, rfl⟩
    · exact ⟨hdone, .matchSum hread' (Or.inl ⟨_, _, by rw [compileVal_stripLoans_of_isLLBC hv, hstrip]; rfl, rfl⟩) heval'⟩
    · exact ⟨hdone, .matchSum hread' (Or.inr ⟨_, _, by rw [compileVal_stripLoans_of_isLLBC hv, hstrip]; rfl, rfl⟩) heval'⟩
  | output hread hcopy =>
    obtain ⟨hv, hread'⟩ := ReadPlace.of_llbc hΩ hread
    exact ⟨done_isLLBC hΩ, .output hread' (CopyVal.of_llbc hv hcopy).2⟩
  | @assign _ Ω₀ Ω' Ω'' p rv h v v_p u hrv hres hlook hoverwrite hupd hfresh hsize_p hsize_v =>
    obtain ⟨hv, hΩ', hrv'⟩ := EvalRval.of_llbc hΩ hrv
    obtain ⟨h', hnotAbs, hdec, hres'⟩ := ResolvePlace.of_llbc hΩ' hres; subst hdec
    have hvp := lookup_isLLBC_aux hΩ' hlook
    obtain ⟨hΩ'', hupd'⟩ := update_compile hΩ' hnotAbs hv hupd
    refine ⟨done_isLLBC (set_isLLBC_aux hΩ'' (.unnamed u) hvp), ?_⟩
    simpa [compileStepResult, compileOutcome, compileStmt, compileState_set, compileIdent] using
      StepEvalStmt.assign hrv' hres' (lookup_compile hnotAbs hlook)
        (by simpa [compileVal_canOverwriteInAssign_of_isLLBC hvp] using hoverwrite) hupd'
        (by simp [compileState_apply, decompileIdent, hfresh])
        (by simpa [compileVal_sizeof_of_isLLBC hvp] using hsize_p)
        (by simpa [compileVal_sizeof_of_isLLBC hv] using hsize_v)
  | ret k Ω₀ => exact ⟨done_isLLBC hΩ, .ret k (compileState Ω₀)⟩
  | panic k Ω₀ => exact ⟨done_isLLBC hΩ, .panic k (compileState Ω₀)⟩
  | brk k Ω₀ i => exact ⟨done_isLLBC hΩ, .brk k (compileState Ω₀) i⟩
  | cont k Ω₀ i => exact ⟨done_isLLBC hΩ, .cont k (compileState Ω₀) i⟩
  | loopBreakInner _ ih =>
    obtain ⟨hdone, heval'⟩ := ih hΩ
    exact ⟨done_isLLBC (hdone (.brk 0) _ rfl), .loopBreakInner heval'⟩
  | loopBreakOuter _ ih =>
    obtain ⟨hdone, heval'⟩ := ih hΩ
    exact ⟨done_isLLBC (hdone (.brk _) _ rfl), .loopBreakOuter heval'⟩
  | loopContinueInner _ _ ih₁ ih₂ =>
    obtain ⟨hdone₁, heval₁'⟩ := ih₁ hΩ
    obtain ⟨hdone₂, heval₂'⟩ := ih₂ (hdone₁ (.cont 0) _ rfl)
    exact ⟨hdone₂, .loopContinueInner heval₁' heval₂'⟩
  | loopContinueOuter _ ih =>
    obtain ⟨hdone, heval'⟩ := ih hΩ
    exact ⟨done_isLLBC (hdone (.cont _) _ rfl), .loopContinueOuter heval'⟩
  | loopPanic _ ih =>
    obtain ⟨hdone, heval'⟩ := ih hΩ
    exact ⟨done_isLLBC (hdone .panic _ rfl), .loopPanic heval'⟩
  | loopReturn _ ih =>
    obtain ⟨hdone, heval'⟩ := ih hΩ
    exact ⟨done_isLLBC (hdone .ret _ rfl), .loopReturn heval'⟩
  | loopDiv _ ih => exact ⟨div_isLLBC, .loopDiv (ih hΩ).2⟩
  | callRet hfd hargs hinit _ hdrop hpop ih =>
    have hfd' := (compileProg_findFun? prog _).trans (congrArg (Option.map compileFunDecl) hfd)
    obtain ⟨hΩ₁, hargs'⟩ := PassArgs.of_llbc hΩ hargs
    obtain ⟨hΩ₂, hinit'⟩ := InitVars.of_llbc hΩ₁ hinit
    obtain ⟨hdone_body, hbody'⟩ := ih hΩ₂
    obtain ⟨hΩ₄, hdrop'⟩ := DropVars.of_llbc (hdone_body .ret _ rfl) hdrop
    obtain ⟨hΩ₅, hpop'⟩ := PopReturn.of_llbc hΩ₄ hpop
    simp only [← compileState_freshVarShift, List.map_append, List.map_cons,
      compileVarTy, compileFunDecl_shiftVars_params, compileFunDecl_shiftVars_locals,
      compileFunDecl_shiftVars_retVar, compileFunDecl_shiftVars_retTy,
      compileFunDecl_shiftVars_body] at hargs' hinit' hbody' hdrop' hpop'
    exact ⟨done_isLLBC hΩ₅, .callRet hfd' hargs' hinit' hbody' hdrop' hpop'⟩
  | callPanic hfd hargs hinit _ ih =>
    have hfd' := (compileProg_findFun? prog _).trans (congrArg (Option.map compileFunDecl) hfd)
    obtain ⟨hΩ₁, hargs'⟩ := PassArgs.of_llbc hΩ hargs
    obtain ⟨hΩ₂, hinit'⟩ := InitVars.of_llbc hΩ₁ hinit
    obtain ⟨hdone_body, hbody'⟩ := ih hΩ₂
    simp only [← compileState_freshVarShift, List.map_cons,
      compileVarTy, compileFunDecl_shiftVars_params, compileFunDecl_shiftVars_locals,
      compileFunDecl_shiftVars_retVar, compileFunDecl_shiftVars_retTy,
      compileFunDecl_shiftVars_body] at hargs' hinit' hbody'
    exact ⟨done_isLLBC (hdone_body .panic _ rfl), .callPanic hfd' hargs' hinit' hbody'⟩
  | callDiv hfd hargs hinit _ ih =>
    have hfd' := (compileProg_findFun? prog _).trans (congrArg (Option.map compileFunDecl) hfd)
    obtain ⟨hΩ₁, hargs'⟩ := PassArgs.of_llbc hΩ hargs
    obtain ⟨hΩ₂, hinit'⟩ := InitVars.of_llbc hΩ₁ hinit
    obtain ⟨_, hbody'⟩ := ih hΩ₂
    simp only [← compileState_freshVarShift, List.map_cons,
      compileVarTy, compileFunDecl_shiftVars_params, compileFunDecl_shiftVars_locals,
      compileFunDecl_shiftVars_retVar, compileFunDecl_shiftVars_retTy,
      compileFunDecl_shiftVars_body] at hargs' hinit' hbody'
    exact ⟨div_isLLBC, .callDiv hfd' hargs' hinit' hbody'⟩

/-- Full equivalence of terminating step-indexed evaluations between `LeanDev.LLBC` and `LeanDev.LLBCSharp`. -/
theorem stepEvalStmt_done_compile_iff {prog : LeanDev.LLBC.Prog} {n : Nat} {Ω Ω' : LeanDev.LLBC.State}
    {s : LeanDev.LLBC.Stmt} {r : LeanDev.LLBC.Outcome}
    (hΩ : Ω.isLLBC) (hΩ' : Ω'.isLLBC) :
    StepEvalStmt .llbc (compileProg prog) n (compileState Ω) (compileStmt s)
        (.done (compileOutcome r) (compileState Ω')) ↔
      LeanDev.LLBC.StepEvalStmt .llbc prog n Ω s (.done r Ω') := by
  refine ⟨fun h => ?_, fun h => (StepEvalStmt.of_llbc hΩ h).2⟩
  obtain ⟨res, hdone, hres_eq, heval⟩ := h.to_llbc hΩ
  obtain ⟨Ω₀', hΩ₀', hS_eq, rfl⟩ := eq_compileStepResult_done hdone hres_eq
  have hΩ_eq : Ω' = Ω₀' := by
    simpa [decompileState_compileState_of_isLLBC hΩ', decompileState_compileState_of_isLLBC hΩ₀'] using
      congrArg decompileState hS_eq
  simpa [hΩ_eq] using heval

/-- Full equivalence of divergence (`Diverges`) between `LeanDev.LLBC` and `LeanDev.LLBCSharp`. -/
theorem diverges_compile_iff {prog : LeanDev.LLBC.Prog} {Ω : LeanDev.LLBC.State} {s : LeanDev.LLBC.Stmt}
    (hΩ : Ω.isLLBC) :
    Diverges .llbc (compileProg prog) (compileState Ω) (compileStmt s) ↔
      LeanDev.LLBC.Diverges .llbc prog Ω s := by
  refine ⟨fun h n => ?_, fun h n => (StepEvalStmt.of_llbc hΩ (h n)).2⟩
  obtain ⟨res, _, hres_eq, heval⟩ := (h n).to_llbc hΩ
  cases eq_compileStepResult_div hres_eq
  simpa using heval

/-- Full equivalence of terminating step-indexed evaluations between `LeanDev.LLBC` (`.llbc`)
    and `LeanDev.LLBCSharp` (`.llbcPlus`). -/
theorem stepEvalStmt_llbcPlus_done_compile_iff {prog : LeanDev.LLBC.Prog} {n : Nat} {Ω Ω' : LeanDev.LLBC.State}
    {s : LeanDev.LLBC.Stmt} {r : LeanDev.LLBC.Outcome}
    (hΩ : Ω.isLLBC) (hΩ' : Ω'.isLLBC) :
    StepEvalStmt .llbcPlus (compileProg prog) n (compileState Ω) (compileStmt s)
        (.done (compileOutcome r) (compileState Ω')) ↔
      LeanDev.LLBC.StepEvalStmt .llbc prog n Ω s (.done r Ω') := by
  rw [stepEvalStmt_llbcPlus_iff_llbc (compileState_isConcrete Ω),
      stepEvalStmt_done_compile_iff hΩ hΩ']

/-- Full equivalence of divergence (`Diverges`) between `LeanDev.LLBC` (`.llbc`)
    and `LeanDev.LLBCSharp` (`.llbcPlus`). -/
theorem diverges_llbcPlus_compile_iff {prog : LeanDev.LLBC.Prog} {Ω : LeanDev.LLBC.State} {s : LeanDev.LLBC.Stmt}
    (hΩ : Ω.isLLBC) :
    Diverges .llbcPlus (compileProg prog) (compileState Ω) (compileStmt s) ↔
      LeanDev.LLBC.Diverges .llbc prog Ω s := by
  rw [diverges_llbcPlus_iff_llbc (compileState_isConcrete Ω),
      diverges_compile_iff hΩ]

/-- Every compiled `LeanDev.LLBC` state refines itself in `LLBC+` via `StateRel.refl`. -/
theorem compileState_stateRel_refl (Ω : LeanDev.LLBC.State) :
    StateRel (compileState Ω) (compileState Ω) :=
  StateRel.refl (compileState Ω)

end LeanDev.LLBCSharp
