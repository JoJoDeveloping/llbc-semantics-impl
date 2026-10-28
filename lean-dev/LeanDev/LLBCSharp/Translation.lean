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
import LeanDev.LLBCSharp.Semantics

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
  intro a b h
  have := congrArg decompileIdent h
  simpa using this

theorem decompileIdent_injective : Function.Injective decompileIdent := by
  intro a b h
  have := congrArg compileIdent h
  simpa using this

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
  induction τ with
  | bool | int | unit => rfl
  | pair _ _ ih₀ ih₁ | sum _ _ ih₀ ih₁ => simp [compileTy, decompileTy, ih₀, ih₁]
  | ref _ _ ih | refMut _ _ ih => simp [compileTy, decompileTy, ih]

@[simp]
theorem compileTy_decompileTy (τ : LeanDev.LLBCSharp.Ty) :
    compileTy (decompileTy τ) = τ := by
  induction τ with
  | bool | int | unit => rfl
  | pair _ _ ih₀ ih₁ | sum _ _ ih₀ ih₁ => simp [compileTy, decompileTy, ih₀, ih₁]
  | ref _ _ ih | refMut _ _ ih => simp [compileTy, decompileTy, ih]

@[simp]
theorem compileTy_sizeof (τ : LeanDev.LLBC.Ty) :
    (compileTy τ).sizeof = τ.sizeof := by
  induction τ with
  | bool | int | unit | ref _ _ | refMut _ _ => rfl
  | pair _ _ ih₀ ih₁ | sum _ _ ih₀ ih₁ =>
    simp [compileTy, Ty.sizeof, LeanDev.LLBC.Ty.sizeof, ih₀, ih₁]

@[simp]
theorem decompileTy_sizeof (τ : LeanDev.LLBCSharp.Ty) :
    (decompileTy τ).sizeof = τ.sizeof := by
  induction τ with
  | bool | int | unit | ref _ _ | refMut _ _ => rfl
  | pair _ _ ih₀ ih₁ | sum _ _ ih₀ ih₁ =>
    simp [decompileTy, Ty.sizeof, LeanDev.LLBC.Ty.sizeof, ih₀, ih₁]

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
  induction p with
  | var _ _ => simp [compilePlace, decompilePlace]
  | deref _ ih => simp [compilePlace, decompilePlace, ih]
  | proj _ _ ih => simp [compilePlace, decompilePlace, ih]

@[simp]
theorem compilePlace_decompilePlace (p : LeanDev.LLBCSharp.Place) :
    compilePlace (decompilePlace p) = p := by
  induction p with
  | var _ _ => simp [compilePlace, decompilePlace]
  | deref _ ih => simp [compilePlace, decompilePlace, ih]
  | proj _ _ ih => simp [compilePlace, decompilePlace, ih]

@[simp]
theorem compilePlace_ty (p : LeanDev.LLBC.Place) :
    (compilePlace p).ty = compileTy p.ty := by
  induction p with
  | var _ _ => rfl
  | deref _ ih => simp [compilePlace, LeanDev.LLBC.Place.ty, ih]
  | proj _ _ ih => simp [compilePlace, LeanDev.LLBC.Place.ty, ih]

@[simp]
theorem decompilePlace_ty (p : LeanDev.LLBCSharp.Place) :
    (decompilePlace p).ty = decompileTy p.ty := by
  induction p with
  | var _ _ => rfl
  | deref _ ih => simp [decompilePlace, Place.ty, ih]
  | proj _ _ ih => simp [decompilePlace, Place.ty, ih]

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
  induction o with
  | move _ | copy _ | lit _ => simp [compileOperand, decompileOperand]
  | left _ _ ih | right _ _ ih => simp [compileOperand, decompileOperand, ih]
  | pair _ _ ih₀ ih₁ => simp [compileOperand, decompileOperand, ih₀, ih₁]

@[simp]
theorem compileOperand_decompileOperand (o : LeanDev.LLBCSharp.Operand) :
    compileOperand (decompileOperand o) = o := by
  induction o with
  | move _ | copy _ | lit _ => simp [compileOperand, decompileOperand]
  | left _ _ ih | right _ _ ih => simp [compileOperand, decompileOperand, ih]
  | pair _ _ ih₀ ih₁ => simp [compileOperand, decompileOperand, ih₀, ih₁]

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
  induction s with
  | skip | ret | panic | brk _ | cont _ => rfl
  | assign _ _ | output _ => simp [compileStmt, decompileStmt]
  | seq _ _ ih₀ ih₁ | ite _ _ _ ih₀ ih₁ | matchSum _ _ _ ih₀ ih₁ =>
    simp [compileStmt, decompileStmt, ih₀, ih₁]
  | loop _ ih => simp [compileStmt, decompileStmt, ih]
  | call _ _ args =>
    simp [compileStmt, decompileStmt, List.map_map, Function.comp_def]

@[simp]
theorem compileStmt_decompileStmt (s : LeanDev.LLBCSharp.Stmt) :
    compileStmt (decompileStmt s) = s := by
  induction s with
  | skip | ret | panic | brk _ | cont _ => rfl
  | assign _ _ | output _ => simp [compileStmt, decompileStmt]
  | seq _ _ ih₀ ih₁ | ite _ _ _ ih₀ ih₁ | matchSum _ _ _ ih₀ ih₁ =>
    simp [compileStmt, decompileStmt, ih₀, ih₁]
  | loop _ ih => simp [compileStmt, decompileStmt, ih]
  | call _ _ args =>
    simp [compileStmt, decompileStmt, List.map_map, Function.comp_def]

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
  induction p with
  | var _ _ => rfl
  | deref _ ih => simp [LeanDev.LLBC.Place.renameVars, Place.renameVars, compilePlace, ih]
  | proj _ _ ih => simp [LeanDev.LLBC.Place.renameVars, Place.renameVars, compilePlace, ih]

@[simp]
theorem decompilePlace_renameVars (ren : Var → Var) (p : LeanDev.LLBCSharp.Place) :
    decompilePlace (p.renameVars ren) = (decompilePlace p).renameVars ren := by
  induction p with
  | var _ _ => rfl
  | deref _ ih => simp [LeanDev.LLBC.Place.renameVars, Place.renameVars, decompilePlace, ih]
  | proj _ _ ih => simp [LeanDev.LLBC.Place.renameVars, Place.renameVars, decompilePlace, ih]

@[simp]
theorem compileOperand_renameVars (ren : Var → Var) (op : LeanDev.LLBC.Operand) :
    compileOperand (op.renameVars ren) = (compileOperand op).renameVars ren := by
  induction op with
  | move _ | copy _ | lit _ =>
    simp [LeanDev.LLBC.Operand.renameVars, Operand.renameVars, compileOperand]
  | left _ _ ih | right _ _ ih =>
    simp [LeanDev.LLBC.Operand.renameVars, Operand.renameVars, compileOperand, ih]
  | pair _ _ ih₀ ih₁ =>
    simp [LeanDev.LLBC.Operand.renameVars, Operand.renameVars, compileOperand, ih₀, ih₁]

@[simp]
theorem decompileOperand_renameVars (ren : Var → Var) (op : LeanDev.LLBCSharp.Operand) :
    decompileOperand (op.renameVars ren) = (decompileOperand op).renameVars ren := by
  induction op with
  | move _ | copy _ | lit _ =>
    simp [LeanDev.LLBC.Operand.renameVars, Operand.renameVars, decompileOperand]
  | left _ _ ih | right _ _ ih =>
    simp [LeanDev.LLBC.Operand.renameVars, Operand.renameVars, decompileOperand, ih]
  | pair _ _ ih₀ ih₁ =>
    simp [LeanDev.LLBC.Operand.renameVars, Operand.renameVars, decompileOperand, ih₀, ih₁]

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
  induction s with
  | skip | ret | panic | brk _ | cont _ => rfl
  | assign _ _ | output _ =>
    simp [LeanDev.LLBC.Stmt.renameVars, Stmt.renameVars, compileStmt]
  | seq _ _ ih₀ ih₁ | ite _ _ _ ih₀ ih₁ | matchSum _ _ _ ih₀ ih₁ =>
    simp [LeanDev.LLBC.Stmt.renameVars, Stmt.renameVars, compileStmt, ih₀, ih₁]
  | loop _ ih =>
    simp [LeanDev.LLBC.Stmt.renameVars, Stmt.renameVars, compileStmt, ih]
  | call _ _ args =>
    simp only [LeanDev.LLBC.Stmt.renameVars, Stmt.renameVars, compileStmt,
      compilePlace_renameVars, List.map_map, Stmt.call.injEq, true_and]
    congr 1
    funext op
    exact compileOperand_renameVars ren op

@[simp]
theorem decompileStmt_renameVars (ren : Var → Var) (s : LeanDev.LLBCSharp.Stmt) :
    decompileStmt (s.renameVars ren) = (decompileStmt s).renameVars ren := by
  induction s with
  | skip | ret | panic | brk _ | cont _ => rfl
  | assign _ _ | output _ =>
    simp [LeanDev.LLBC.Stmt.renameVars, Stmt.renameVars, decompileStmt]
  | seq _ _ ih₀ ih₁ | ite _ _ _ ih₀ ih₁ | matchSum _ _ _ ih₀ ih₁ =>
    simp [LeanDev.LLBC.Stmt.renameVars, Stmt.renameVars, decompileStmt, ih₀, ih₁]
  | loop _ ih =>
    simp [LeanDev.LLBC.Stmt.renameVars, Stmt.renameVars, decompileStmt, ih]
  | call _ _ args =>
    simp only [LeanDev.LLBC.Stmt.renameVars, Stmt.renameVars, decompileStmt,
      decompilePlace_renameVars, List.map_map, LeanDev.LLBC.Stmt.call.injEq, true_and]
    congr 1
    funext op
    exact decompileOperand_renameVars ren op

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
  induction prog with
  | nil => rfl
  | cons fd rest ih =>
    simp only [compileProg, List.map_cons, Prog.findFun?, LeanDev.LLBC.Prog.findFun?, List.find?_cons]
    have hname : (compileFunDecl fd).name = fd.name := rfl
    rw [hname]
    cases fd.name == f
    · exact ih
    · rfl

@[simp]
theorem decompileProg_findFun? (prog : LeanDev.LLBCSharp.Prog) (f : FunName) :
    (decompileProg prog).findFun? f = (prog.findFun? f).map decompileFunDecl := by
  induction prog with
  | nil => rfl
  | cons fd rest ih =>
    simp only [decompileProg, List.map_cons, Prog.findFun?, LeanDev.LLBC.Prog.findFun?, List.find?_cons]
    have hname : (decompileFunDecl fd).name = fd.name := rfl
    rw [hname]
    cases fd.name == f
    · exact ih
    · rfl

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
  induction v with
  | lit _ | borrowMut _ _ | borrowShr _ | borrowRes _ => rfl
  | bot _ | loanMut _ _ | sym _ _ | ignored _ => simp [decompileVal, Val.sizeof, LeanDev.LLBC.Val.sizeof]
  | left _ _ ih | right _ _ ih => simp [decompileVal, Val.sizeof, LeanDev.LLBC.Val.sizeof, ih]
  | pair _ _ ih₀ ih₁ => simp [decompileVal, Val.sizeof, LeanDev.LLBC.Val.sizeof, ih₀, ih₁]
  | loanShr _ _ ih => simpa [decompileVal, Val.sizeof, LeanDev.LLBC.Val.sizeof] using ih

theorem compileVal_sizeof_of_isLLBC {v : LeanDev.LLBC.Val} (hv : v.isLLBC = Bool.true) :
    (compileVal v).sizeof = v.sizeof := by
  induction v with
  | lit _ | borrowMut _ _ | borrowShr _ | borrowRes _ => rfl
  | bot _ | loanMut _ _ => simp [compileVal, Val.sizeof, LeanDev.LLBC.Val.sizeof]
  | left v _ ih | right v _ ih =>
    simp [LeanDev.LLBC.Val.isLLBC] at hv
    simp [compileVal, Val.sizeof, LeanDev.LLBC.Val.sizeof, ih hv]
  | pair v₀ v₁ ih₀ ih₁ =>
    simp [LeanDev.LLBC.Val.isLLBC] at hv
    simp [compileVal, Val.sizeof, LeanDev.LLBC.Val.sizeof, ih₀ hv.1, ih₁ hv.2]
  | loanShr _ v ih =>
    simp [LeanDev.LLBC.Val.isLLBC] at hv
    simpa [compileVal, Val.sizeof, LeanDev.LLBC.Val.sizeof] using ih hv
  | loc _ _ | ptr _ =>
    simp [LeanDev.LLBC.Val.isLLBC] at hv

theorem compileVal_isConcrete (v : LeanDev.LLBC.Val) :
    (compileVal v).isConcrete = Bool.true := by
  induction v with
  | lit _ | bot _ | loanMut _ _ | borrowShr _ | borrowRes _ | loc _ _ | ptr _ => rfl
  | left _ _ ih | right _ _ ih | borrowMut _ _ ih | loanShr _ _ ih =>
    simpa [compileVal, Val.isConcrete] using ih
  | pair _ _ ih₀ ih₁ =>
    simp [compileVal, Val.isConcrete, ih₀, ih₁]

theorem decompileVal_isLLBC (v : LeanDev.LLBCSharp.Val) :
    (decompileVal v).isLLBC = Bool.true := by
  induction v with
  | lit _ | bot _ | loanMut _ _ | borrowShr _ | borrowRes _ | sym _ _ | ignored _ => rfl
  | left _ _ ih | right _ _ ih | borrowMut _ _ ih | loanShr _ _ ih =>
    simpa [decompileVal, LeanDev.LLBC.Val.isLLBC] using ih
  | pair _ _ ih₀ ih₁ =>
    simp [decompileVal, LeanDev.LLBC.Val.isLLBC, ih₀, ih₁]

theorem decompileVal_compileVal_of_isLLBC {v : LeanDev.LLBC.Val} (hv : v.isLLBC = Bool.true) :
    decompileVal (compileVal v) = v := by
  induction v with
  | lit _ | bot _ | loanMut _ _ | borrowShr _ | borrowRes _ =>
    simp [compileVal, decompileVal]
  | left v _ ih | right v _ ih | borrowMut _ v ih | loanShr _ v ih =>
    simp [LeanDev.LLBC.Val.isLLBC] at hv
    simp [compileVal, decompileVal, ih hv]
  | pair v₀ v₁ ih₀ ih₁ =>
    simp [LeanDev.LLBC.Val.isLLBC] at hv
    simp [compileVal, decompileVal, ih₀ hv.1, ih₁ hv.2]
  | loc _ _ | ptr _ =>
    simp [LeanDev.LLBC.Val.isLLBC] at hv

theorem compileVal_decompileVal_of_isConcrete {v : LeanDev.LLBCSharp.Val} (hv : v.isConcrete = Bool.true) :
    compileVal (decompileVal v) = v := by
  induction v with
  | lit _ | bot _ | loanMut _ _ | borrowShr _ | borrowRes _ =>
    simp [compileVal, decompileVal]
  | left v _ ih | right v _ ih | borrowMut _ v ih | loanShr _ v ih =>
    simp [Val.isConcrete] at hv
    simp [compileVal, decompileVal, ih hv]
  | pair v₀ v₁ ih₀ ih₁ =>
    simp [Val.isConcrete] at hv
    simp [compileVal, decompileVal, ih₀ hv.1, ih₁ hv.2]
  | sym _ _ | ignored _ =>
    simp [Val.isConcrete] at hv

theorem translateVal_eq_some_of_isLLBC {v : LeanDev.LLBC.Val} (hv : v.isLLBC = Bool.true) :
    translateVal v = some (compileVal v) := by
  induction v with
  | lit _ | bot _ | loanMut _ _ | borrowShr _ | borrowRes _ => rfl
  | left v _ ih | right v _ ih | borrowMut _ v ih | loanShr _ v ih =>
    simp [LeanDev.LLBC.Val.isLLBC] at hv
    simp [translateVal, compileVal, ih hv]
  | pair v₀ v₁ ih₀ ih₁ =>
    simp [LeanDev.LLBC.Val.isLLBC] at hv
    simp [translateVal, compileVal, ih₀ hv.1, ih₁ hv.2]
  | loc _ _ | ptr _ =>
    simp [LeanDev.LLBC.Val.isLLBC] at hv

theorem untranslateVal_eq_some_of_isConcrete {v : LeanDev.LLBCSharp.Val} (hv : v.isConcrete = Bool.true) :
    untranslateVal v = some (decompileVal v) := by
  induction v with
  | lit _ | bot _ | loanMut _ _ | borrowShr _ | borrowRes _ => rfl
  | left v _ ih | right v _ ih | borrowMut _ v ih | loanShr _ v ih =>
    simp [Val.isConcrete] at hv
    simp [untranslateVal, decompileVal, ih hv]
  | pair v₀ v₁ ih₀ ih₁ =>
    simp [Val.isConcrete] at hv
    simp [untranslateVal, decompileVal, ih₀ hv.1, ih₁ hv.2]
  | sym _ _ | ignored _ =>
    simp [Val.isConcrete] at hv

theorem untranslateVal_translateVal {v : LeanDev.LLBC.Val} {w : LeanDev.LLBCSharp.Val}
    (h : translateVal v = some w) : untranslateVal w = some v := by
  induction v generalizing w with
  | lit l =>
    simp [translateVal] at h; subst h; simp [untranslateVal]
  | bot _ | loanMut _ _ | borrowShr _ | borrowRes _ =>
    simp [translateVal] at h; subst h; simp [untranslateVal]
  | left v _ ih | right v _ ih | borrowMut _ v ih | loanShr _ v ih =>
    simp [translateVal] at h
    obtain ⟨w₀, hw₀, rfl⟩ := h
    simp [untranslateVal, ih hw₀]
  | pair v₀ v₁ ih₀ ih₁ =>
    simp [translateVal] at h
    split at h <;> try contradiction
    rename_i w₀ w₁ hw₀ hw₁
    cases h
    simp [untranslateVal, ih₀ hw₀, ih₁ hw₁]
  | loc _ _ | ptr _ =>
    simp [translateVal] at h

theorem translateVal_untranslateVal {v : LeanDev.LLBCSharp.Val} {w : LeanDev.LLBC.Val}
    (h : untranslateVal v = some w) : translateVal w = some v := by
  induction v generalizing w with
  | lit l =>
    simp [untranslateVal] at h; subst h; simp [translateVal]
  | bot _ | loanMut _ _ | borrowShr _ | borrowRes _ =>
    simp [untranslateVal] at h; subst h; simp [translateVal]
  | left v _ ih | right v _ ih | borrowMut _ v ih | loanShr _ v ih =>
    simp [untranslateVal] at h
    obtain ⟨w₀, hw₀, rfl⟩ := h
    simp [translateVal, ih hw₀]
  | pair v₀ v₁ ih₀ ih₁ =>
    simp [untranslateVal] at h
    split at h <;> try contradiction
    rename_i w₀ w₁ hw₀ hw₁
    cases h
    simp [translateVal, ih₀ hw₀, ih₁ hw₁]
  | sym _ _ | ignored _ =>
    simp [untranslateVal] at h

/-! ### Preservation of Value Predicates Across `compileVal` and `decompileVal` -/

theorem compileVal_canTakeMutBor_of_isLLBC {v : LeanDev.LLBC.Val} (hv : v.isLLBC = Bool.true) :
    (compileVal v).canTakeMutBor = v.canTakeMutBor := by
  induction v with
  | lit _ | bot _ | loanMut _ _ | loanShr _ _ | borrowShr _ | borrowRes _ => rfl
  | left v _ ih | right v _ ih | borrowMut _ v ih =>
    simp [LeanDev.LLBC.Val.isLLBC] at hv
    simpa [compileVal, Val.canTakeMutBor, LeanDev.LLBC.Val.canTakeMutBor] using ih hv
  | pair v₀ v₁ ih₀ ih₁ =>
    simp [LeanDev.LLBC.Val.isLLBC] at hv
    simp [compileVal, Val.canTakeMutBor, LeanDev.LLBC.Val.canTakeMutBor, ih₀ hv.1, ih₁ hv.2]
  | loc _ _ | ptr _ =>
    simp [LeanDev.LLBC.Val.isLLBC] at hv

theorem compileVal_canTakeImmBor_of_isLLBC {v : LeanDev.LLBC.Val} (hv : v.isLLBC = Bool.true) :
    (compileVal v).canTakeImmBor = v.canTakeImmBor := by
  induction v with
  | lit _ | bot _ | loanMut _ _ | borrowShr _ | borrowRes _ => rfl
  | left v _ ih | right v _ ih | borrowMut _ v ih | loanShr _ v ih =>
    simp [LeanDev.LLBC.Val.isLLBC] at hv
    simpa [compileVal, Val.canTakeImmBor, LeanDev.LLBC.Val.canTakeImmBor] using ih hv
  | pair v₀ v₁ ih₀ ih₁ =>
    simp [LeanDev.LLBC.Val.isLLBC] at hv
    simp [compileVal, Val.canTakeImmBor, LeanDev.LLBC.Val.canTakeImmBor, ih₀ hv.1, ih₁ hv.2]
  | loc _ _ | ptr _ =>
    simp [LeanDev.LLBC.Val.isLLBC] at hv

theorem compileVal_canEndMutBor_of_isLLBC {v : LeanDev.LLBC.Val} (hv : v.isLLBC = Bool.true) :
    (compileVal v).canEndMutBor = v.canEndMutBor := by
  induction v with
  | lit _ | bot _ | loanMut _ _ | loanShr _ _ | borrowShr _ | borrowRes _ => rfl
  | left v _ ih | right v _ ih | borrowMut _ v ih =>
    simp [LeanDev.LLBC.Val.isLLBC] at hv
    simpa [compileVal, Val.canEndMutBor, LeanDev.LLBC.Val.canEndMutBor] using ih hv
  | pair v₀ v₁ ih₀ ih₁ =>
    simp [LeanDev.LLBC.Val.isLLBC] at hv
    simp [compileVal, Val.canEndMutBor, LeanDev.LLBC.Val.canEndMutBor, ih₀ hv.1, ih₁ hv.2]
  | loc _ _ | ptr _ =>
    simp [LeanDev.LLBC.Val.isLLBC] at hv

theorem compileVal_hasOuterLoan_of_isLLBC {v : LeanDev.LLBC.Val} (hv : v.isLLBC = Bool.true) :
    (compileVal v).hasOuterLoan = v.hasOuterLoan := by
  induction v with
  | lit _ | bot _ | loanMut _ _ | borrowMut _ _ | loanShr _ _ | borrowShr _ | borrowRes _ => rfl
  | left v _ ih | right v _ ih =>
    simp [LeanDev.LLBC.Val.isLLBC] at hv
    simpa [compileVal, Val.hasOuterLoan, LeanDev.LLBC.Val.hasOuterLoan] using ih hv
  | pair v₀ v₁ ih₀ ih₁ =>
    simp [LeanDev.LLBC.Val.isLLBC] at hv
    simp [compileVal, Val.hasOuterLoan, LeanDev.LLBC.Val.hasOuterLoan, ih₀ hv.1, ih₁ hv.2]
  | loc _ _ | ptr _ =>
    simp [LeanDev.LLBC.Val.isLLBC] at hv

theorem compileVal_canOverwriteInAssign_of_isLLBC {v : LeanDev.LLBC.Val} (hv : v.isLLBC = Bool.true) :
    (compileVal v).canOverwriteInAssign = v.canOverwriteInAssign .llbc := by
  simp [Val.canOverwriteInAssign, LeanDev.LLBC.Val.canOverwriteInAssign,
    compileVal_hasOuterLoan_of_isLLBC hv]

theorem compileVal_containsLoan_of_isLLBC {v : LeanDev.LLBC.Val} (hv : v.isLLBC = Bool.true) (ℓ : Loan) :
    (compileVal v).containsLoan ℓ = v.containsLoan ℓ := by
  induction v with
  | lit _ | bot _ | loanMut _ _ | borrowShr _ | borrowRes _ => rfl
  | left v _ ih | right v _ ih | borrowMut _ v ih | loanShr _ v ih =>
    simp [LeanDev.LLBC.Val.isLLBC] at hv
    simp [compileVal, Val.containsLoan, LeanDev.LLBC.Val.containsLoan, ih hv]
  | pair v₀ v₁ ih₀ ih₁ =>
    simp [LeanDev.LLBC.Val.isLLBC] at hv
    simp [compileVal, Val.containsLoan, LeanDev.LLBC.Val.containsLoan, ih₀ hv.1, ih₁ hv.2]
  | loc _ _ | ptr _ =>
    simp [LeanDev.LLBC.Val.isLLBC] at hv

theorem compileVal_containsBorrowShrRes_of_isLLBC {v : LeanDev.LLBC.Val}
    (hv : v.isLLBC = Bool.true) (ℓ : Loan) :
    (compileVal v).containsBorrowShrRes ℓ = v.containsBorrowShrRes ℓ := by
  induction v with
  | lit _ | bot _ | loanMut _ _ | borrowShr _ | borrowRes _ => rfl
  | left v _ ih | right v _ ih | borrowMut _ v ih | loanShr _ v ih =>
    simp [LeanDev.LLBC.Val.isLLBC] at hv
    simpa [compileVal, Val.containsBorrowShrRes, LeanDev.LLBC.Val.containsBorrowShrRes] using ih hv
  | pair v₀ v₁ ih₀ ih₁ =>
    simp [LeanDev.LLBC.Val.isLLBC] at hv
    simp [compileVal, Val.containsBorrowShrRes, LeanDev.LLBC.Val.containsBorrowShrRes, ih₀ hv.1, ih₁ hv.2]
  | loc _ _ | ptr _ =>
    simp [LeanDev.LLBC.Val.isLLBC] at hv

theorem compileVal_stripLoans_of_isLLBC {v : LeanDev.LLBC.Val} (hv : v.isLLBC = Bool.true) :
    (compileVal v).stripLoans = compileVal v.stripLoansAndLocs := by
  induction v with
  | lit _ | bot _ | loanMut _ _ | borrowMut _ _ | borrowShr _ | borrowRes _ | left _ _ | right _ _ | pair _ _ =>
    rfl
  | loanShr _ v ih =>
    simp [LeanDev.LLBC.Val.isLLBC] at hv
    simpa [compileVal, Val.stripLoans, LeanDev.LLBC.Val.stripLoansAndLocs] using ih hv
  | loc _ _ | ptr _ =>
    simp [LeanDev.LLBC.Val.isLLBC] at hv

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
  induction h with
  | id i => simp [decompileHole, translateHole]
  | abs _ _ => simp [Hole.insideAbs] at hnotAbs
  | step h δ ih =>
    simp [Hole.insideAbs] at hnotAbs
    simp [decompileHole, translateHole, ih hnotAbs]

theorem decompileHole_insideBorrowedValue_of_not_insideAbs {h : LeanDev.LLBCSharp.Hole}
    (hnotAbs : h.insideAbs = Bool.false) :
    (decompileHole h).insideBorrowedValue = h.insideBorrowedValue := by
  induction h with
  | id _ => rfl
  | abs _ _ => simp [Hole.insideAbs] at hnotAbs
  | step h δ ih =>
    simp [Hole.insideAbs] at hnotAbs
    simp [decompileHole, Hole.insideBorrowedValue, LeanDev.LLBC.Hole.insideBorrowedValue, ih hnotAbs]

theorem decompileHole_insideSharedValue_of_not_insideAbs {h : LeanDev.LLBCSharp.Hole}
    (hnotAbs : h.insideAbs = Bool.false) :
    (decompileHole h).insideSharedValue = h.insideSharedValue := by
  induction h with
  | id _ => rfl
  | abs _ _ => simp [Hole.insideAbs] at hnotAbs
  | step h δ ih =>
    simp [Hole.insideAbs] at hnotAbs
    simp [decompileHole, Hole.insideSharedValue, LeanDev.LLBC.Hole.insideSharedValue, ih hnotAbs]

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
  have hnodup : Iris.Std.NoDupKeys
      ((Iris.Std.FiniteMap.toList (M := LeanDev.LLBC.StateF) Ω).map fun kv => (compileIdent kv.1, kv.2)) :=
    Iris.Std.LawfulFiniteMap.noDupKeys_map_key compileIdent_injective
      (Iris.Std.LawfulFiniteMap.toList_noDupKeys (M := LeanDev.LLBC.StateF) (m := Ω))
  cases hget : Ω (decompileIdent id) with
  | some v =>
    have hmem : (decompileIdent id, v) ∈ Iris.Std.FiniteMap.toList (M := LeanDev.LLBC.StateF) Ω :=
      Iris.Std.LawfulFiniteMap.toList_get.mpr hget
    have hmem' : (id, v) ∈ (Iris.Std.FiniteMap.toList (M := LeanDev.LLBC.StateF) Ω).map
        (fun kv => (compileIdent kv.1, kv.2)) := by
      rw [List.mem_map]
      exact ⟨(decompileIdent id, v), hmem, by simp⟩
    exact Iris.Std.LawfulPartialMap.get?_ofList_some hmem' hnodup
  | none =>
    refine Iris.Std.LawfulPartialMap.get?_ofList_none ?_ hnodup
    rintro ⟨v, hv⟩
    rw [List.mem_map] at hv
    obtain ⟨⟨k, v'⟩, hk, heq⟩ := hv
    simp only [Prod.mk.injEq] at heq
    rcases heq with ⟨hk_id, rfl⟩
    have hk_eq : k = decompileIdent id := by
      rw [← hk_id, decompileIdent_compileIdent]
    subst hk_eq
    have hget' : Ω (decompileIdent id) = some v' :=
      Iris.Std.LawfulFiniteMap.toList_get.mp hk
    rw [hget] at hget'
    contradiction

theorem get?_kmap_decompileIdent (env : LeanDev.LLBCSharp.Env) (id : LeanDev.LLBC.Ident) :
    Iris.Std.PartialMap.get? (M := LeanDev.LLBC.StateF)
      (Iris.Std.FiniteMap.kmap (M := LeanDev.LLBCSharp.StateF) (M' := LeanDev.LLBC.StateF) decompileIdent env) id =
      Iris.Std.PartialMap.get? (M := LeanDev.LLBCSharp.StateF) env (compileIdent id) := by
  have hnodup : Iris.Std.NoDupKeys
      ((Iris.Std.FiniteMap.toList (M := LeanDev.LLBCSharp.StateF) env).map fun kv => (decompileIdent kv.1, kv.2)) :=
    Iris.Std.LawfulFiniteMap.noDupKeys_map_key decompileIdent_injective
      (Iris.Std.LawfulFiniteMap.toList_noDupKeys (M := LeanDev.LLBCSharp.StateF) (m := env))
  cases hget : Iris.Std.PartialMap.get? (M := LeanDev.LLBCSharp.StateF) env (compileIdent id) with
  | some v =>
    have hmem : (compileIdent id, v) ∈ Iris.Std.FiniteMap.toList (M := LeanDev.LLBCSharp.StateF) env :=
      Iris.Std.LawfulFiniteMap.toList_get.mpr hget
    have hmem' : (id, v) ∈ (Iris.Std.FiniteMap.toList (M := LeanDev.LLBCSharp.StateF) env).map
        (fun kv => (decompileIdent kv.1, kv.2)) := by
      rw [List.mem_map]
      exact ⟨(compileIdent id, v), hmem, by simp⟩
    exact Iris.Std.LawfulPartialMap.get?_ofList_some hmem' hnodup
  | none =>
    refine Iris.Std.LawfulPartialMap.get?_ofList_none ?_ hnodup
    rintro ⟨v, hv⟩
    rw [List.mem_map] at hv
    obtain ⟨⟨k, v'⟩, hk, heq⟩ := hv
    simp only [Prod.mk.injEq] at heq
    rcases heq with ⟨hk_id, rfl⟩
    have hk_eq : k = compileIdent id := by
      rw [← hk_id, compileIdent_decompileIdent]
    subst hk_eq
    have hget' : Iris.Std.PartialMap.get? (M := LeanDev.LLBCSharp.StateF) env (compileIdent id) = some v' :=
      Iris.Std.LawfulFiniteMap.toList_get.mp hk
    rw [hget] at hget'
    contradiction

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

@[simp]
theorem compileState_set (Ω : LeanDev.LLBC.State) (id : LeanDev.LLBC.Ident) (w : LeanDev.LLBC.Val) :
    compileState (Ω.set id w) = (compileState Ω).set (compileIdent id) (compileVal w) := by
  apply State.ext
  · intro id'
    simp only [compileState_apply, State.set_apply, LeanDev.LLBC.State.set_apply]
    by_cases h : id' == compileIdent id
    · have hEq : id' = compileIdent id := eq_of_beq h
      subst hEq
      simp
    · have h' : (decompileIdent id' == id) = Bool.false := by
        apply beq_false_of_ne
        intro hEq
        apply Bool.eq_false_iff.mp (Bool.not_eq_true _ ▸ h)
        rw [← hEq, compileIdent_decompileIdent]
        exact beq_self_eq_true id'
      simp [h, h']
  · rfl

@[simp]
theorem decompileState_set (Ω : LeanDev.LLBCSharp.State) (id : LeanDev.LLBCSharp.Ident) (w : LeanDev.LLBCSharp.Val) :
    decompileState (Ω.set id w) = (decompileState Ω).set (decompileIdent id) (decompileVal w) := by
  ext id'
  simp only [decompileState_apply, State.set_apply, LeanDev.LLBC.State.set_apply]
  by_cases h : id' == decompileIdent id
  · have hEq : id' = decompileIdent id := eq_of_beq h
    subst hEq
    simp
  · have h' : (compileIdent id' == id) = Bool.false := by
      apply beq_false_of_ne
      intro hEq
      apply Bool.eq_false_iff.mp (Bool.not_eq_true _ ▸ h)
      rw [← hEq, decompileIdent_compileIdent]
      exact beq_self_eq_true id'
    simp [h, h']

@[simp]
theorem compileState_erase (Ω : LeanDev.LLBC.State) (id : LeanDev.LLBC.Ident) :
    compileState (Ω.erase id) = (compileState Ω).erase (compileIdent id) := by
  apply State.ext
  · intro id'
    simp only [compileState_apply, State.erase_apply, LeanDev.LLBC.State.erase_apply]
    by_cases h : id' == compileIdent id
    · have hEq : id' = compileIdent id := eq_of_beq h
      subst hEq
      simp
    · have h' : (decompileIdent id' == id) = Bool.false := by
        apply beq_false_of_ne
        intro hEq
        apply Bool.eq_false_iff.mp (Bool.not_eq_true _ ▸ h)
        rw [← hEq, compileIdent_decompileIdent]
        exact beq_self_eq_true id'
      simp [h, h']
  · rfl

@[simp]
theorem decompileState_erase (Ω : LeanDev.LLBCSharp.State) (id : LeanDev.LLBCSharp.Ident) :
    decompileState (Ω.erase id) = (decompileState Ω).erase (decompileIdent id) := by
  ext id'
  simp only [decompileState_apply, State.erase_apply, LeanDev.LLBC.State.erase_apply]
  by_cases h : id' == decompileIdent id
  · have hEq : id' = decompileIdent id := eq_of_beq h
    subst hEq
    simp
  · have h' : (compileIdent id' == id) = Bool.false := by
      apply beq_false_of_ne
      intro hEq
      apply Bool.eq_false_iff.mp (Bool.not_eq_true _ ▸ h)
      rw [← hEq, decompileIdent_compileIdent]
      exact beq_self_eq_true id'
    simp [h, h']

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
    List.not_mem_nil, false_and, exists_false, or_false]
  constructor
  · rintro ⟨id, v, hlook, hloan⟩
    simp only [compileState_apply, Option.map_eq_some_iff] at hlook
    obtain ⟨v₀, hv₀, rfl⟩ := hlook
    rw [compileVal_containsLoan_of_isLLBC (hΩ _ _ hv₀)] at hloan
    exact ⟨decompileIdent id, v₀, hv₀, hloan⟩
  · rintro ⟨id, v₀, hv₀, hloan⟩
    refine ⟨compileIdent id, compileVal v₀, ?_, ?_⟩
    · simp [hv₀]
    · rwa [compileVal_containsLoan_of_isLLBC (hΩ _ _ hv₀)]

theorem compileState_freshLoan_iff_of_isLLBC {Ω : LeanDev.LLBC.State} (hΩ : Ω.isLLBC) (ℓ : Loan) :
    (compileState Ω).FreshLoan ℓ ↔ Ω.FreshLoan ℓ :=
  not_congr (compileState_containsLoan_iff_of_isLLBC hΩ ℓ)

theorem compileState_containsBorrowShrRes_iff_of_isLLBC {Ω : LeanDev.LLBC.State} (hΩ : Ω.isLLBC) (ℓ : Loan) :
    (compileState Ω).containsBorrowShrRes ℓ ↔ Ω.containsBorrowShrRes ℓ := by
  simp only [State.containsBorrowShrRes, LeanDev.LLBC.State.containsBorrowShrRes, compileState_abs,
    List.not_mem_nil, false_and, exists_false, or_false]
  constructor
  · rintro ⟨id, v, hlook, hbor⟩
    simp only [compileState_apply, Option.map_eq_some_iff] at hlook
    obtain ⟨v₀, hv₀, rfl⟩ := hlook
    rw [compileVal_containsBorrowShrRes_of_isLLBC (hΩ _ _ hv₀)] at hbor
    exact ⟨decompileIdent id, v₀, hv₀, hbor⟩
  · rintro ⟨id, v₀, hv₀, hbor⟩
    refine ⟨compileIdent id, compileVal v₀, ?_, ?_⟩
    · simp [hv₀]
    · rwa [compileVal_containsBorrowShrRes_of_isLLBC (hΩ _ _ hv₀)]

/-! ### Lookup and Update Coincidence on Holes -/

theorem compileState_lookup_decompileHole {Ω : LeanDev.LLBC.State} {h : LeanDev.LLBCSharp.Hole}
    (hnotAbs : h.insideAbs = Bool.false) :
    (compileState Ω).lookup h = (Ω.lookup (decompileHole h)).map compileVal := by
  induction h with
  | id i =>
    simp [State.lookup, LeanDev.LLBC.State.lookup, decompileHole]
  | abs _ _ =>
    simp [Hole.insideAbs] at hnotAbs
  | step h δ ih =>
    simp [Hole.insideAbs] at hnotAbs
    have ih' := ih hnotAbs
    cases δ <;> simp only [State.lookup, LeanDev.LLBC.State.lookup, decompileHole, decompileValStep, ih']
    · cases hlook : Ω.lookup (decompileHole h) with
      | none => rfl
      | some v => cases v <;> rfl
    · cases hlook : Ω.lookup (decompileHole h) with
      | none => rfl
      | some v => cases v <;> rfl
    · cases hlook : Ω.lookup (decompileHole h) with
      | none => rfl
      | some v => cases v <;> rfl
    · cases hlook : Ω.lookup (decompileHole h) with
      | none => rfl
      | some v => cases v <;> rfl
    · cases hlook : Ω.lookup (decompileHole h) with
      | none => rfl
      | some v => cases v <;> rfl
    · cases hlook : Ω.lookup (decompileHole h) with
      | none => rfl
      | some v => cases v <;> rfl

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
    cases δ <;> simp only [LeanDev.LLBC.State.lookup] at hlook
    · split at hlook <;> try contradiction
      rename_i v₀ v₁ hpair; cases hlook
      have hp := ih hpair
      simp [LeanDev.LLBC.Val.isLLBC] at hp
      exact hp.1
    · split at hlook <;> try contradiction
      rename_i v₀ v₁ hpair; cases hlook
      have hp := ih hpair
      simp [LeanDev.LLBC.Val.isLLBC] at hp
      exact hp.2
    · split at hlook <;> try contradiction
      rename_i v₀ _ hleft; cases hlook
      have hl := ih hleft
      simpa [LeanDev.LLBC.Val.isLLBC] using hl
    · split at hlook <;> try contradiction
      rename_i v₀ _ hright; cases hlook
      have hr := ih hright
      simpa [LeanDev.LLBC.Val.isLLBC] using hr
    · split at hlook <;> try contradiction
      rename_i ℓ v₀ hbor; cases hlook
      have hb := ih hbor
      simpa [LeanDev.LLBC.Val.isLLBC] using hb
    · split at hlook <;> try contradiction
      rename_i ℓ v₀ hloan; cases hlook
      have hl := ih hloan
      simpa [LeanDev.LLBC.Val.isLLBC] using hl
    · split at hlook <;> try contradiction
      rename_i ℓ v₀ hloc
      have hl := ih hloc
      simp [LeanDev.LLBC.Val.isLLBC] at hl

theorem lookup_translateHole_of_isLLBC {Ω : LeanDev.LLBC.State} (hΩ : Ω.isLLBC)
    {h : LeanDev.LLBC.Hole} {v : LeanDev.LLBC.Val}
    (hlook : Ω.lookup h = some v) :
    ∃ h', h'.insideAbs = Bool.false ∧ decompileHole h' = h ∧
      (compileState Ω).lookup h' = some (compileVal v) := by
  induction h generalizing v with
  | id i =>
    refine ⟨.id (compileIdent i), rfl, by simp [decompileHole], ?_⟩
    simp [State.lookup, LeanDev.LLBC.State.lookup] at hlook ⊢
    simp [hlook]
  | step h δ ih =>
    cases δ <;> simp only [LeanDev.LLBC.State.lookup] at hlook
    · split at hlook <;> try contradiction
      rename_i v₀ v₁ hpair; cases hlook
      obtain ⟨h', hnotAbs, hdec, hlook'⟩ := ih hpair
      exact ⟨.step h' .fst, hnotAbs, by simp [decompileHole, decompileValStep, hdec],
        by simp [State.lookup, hlook', compileVal]⟩
    · split at hlook <;> try contradiction
      rename_i v₀ v₁ hpair; cases hlook
      obtain ⟨h', hnotAbs, hdec, hlook'⟩ := ih hpair
      exact ⟨.step h' .snd, hnotAbs, by simp [decompileHole, decompileValStep, hdec],
        by simp [State.lookup, hlook', compileVal]⟩
    · split at hlook <;> try contradiction
      rename_i v₀ _ hleft; cases hlook
      obtain ⟨h', hnotAbs, hdec, hlook'⟩ := ih hleft
      exact ⟨.step h' .left, hnotAbs, by simp [decompileHole, decompileValStep, hdec],
        by simp [State.lookup, hlook', compileVal]⟩
    · split at hlook <;> try contradiction
      rename_i v₀ _ hright; cases hlook
      obtain ⟨h', hnotAbs, hdec, hlook'⟩ := ih hright
      exact ⟨.step h' .right, hnotAbs, by simp [decompileHole, decompileValStep, hdec],
        by simp [State.lookup, hlook', compileVal]⟩
    · split at hlook <;> try contradiction
      rename_i ℓ v₀ hbor; cases hlook
      obtain ⟨h', hnotAbs, hdec, hlook'⟩ := ih hbor
      exact ⟨.step h' .borrowMut, hnotAbs, by simp [decompileHole, decompileValStep, hdec],
        by simp [State.lookup, hlook', compileVal]⟩
    · split at hlook <;> try contradiction
      rename_i ℓ v₀ hloan; cases hlook
      obtain ⟨h', hnotAbs, hdec, hlook'⟩ := ih hloan
      exact ⟨.step h' .loanShr, hnotAbs, by simp [decompileHole, decompileValStep, hdec],
        by simp [State.lookup, hlook', compileVal]⟩
    · split at hlook <;> try contradiction
      rename_i ℓ v₀ hloc
      have hv := lookup_isLLBC_aux hΩ hloc
      simp [LeanDev.LLBC.Val.isLLBC] at hv

theorem compileState_update_decompileHole {Ω : LeanDev.LLBC.State} {h : LeanDev.LLBCSharp.Hole}
    (hnotAbs : h.insideAbs = Bool.false) (w : LeanDev.LLBC.Val) :
    (compileState Ω).update h (compileVal w) =
      (Ω.update (decompileHole h) w).map compileState := by
  induction h generalizing w with
  | id i =>
    simp [State.update, LeanDev.LLBC.State.update, decompileHole]
  | abs _ _ =>
    simp [Hole.insideAbs] at hnotAbs
  | step h δ ih =>
    simp [Hole.insideAbs] at hnotAbs
    have hlook := compileState_lookup_decompileHole (Ω := Ω) hnotAbs
    cases δ <;> simp only [State.update, LeanDev.LLBC.State.update, decompileHole, decompileValStep, hlook]
    · cases hget : Ω.lookup (decompileHole h) with
      | none => rfl
      | some v =>
        cases v <;> try rfl
        rename_i v₀ v₁
        simpa [compileVal] using ih hnotAbs (.pair w v₁)
    · cases hget : Ω.lookup (decompileHole h) with
      | none => rfl
      | some v =>
        cases v <;> try rfl
        rename_i v₀ v₁
        simpa [compileVal] using ih hnotAbs (.pair v₀ w)
    · cases hget : Ω.lookup (decompileHole h) with
      | none => rfl
      | some v =>
        cases v <;> try rfl
        rename_i v₀ τ₁
        simpa [compileVal] using ih hnotAbs (.left w τ₁)
    · cases hget : Ω.lookup (decompileHole h) with
      | none => rfl
      | some v =>
        cases v <;> try rfl
        rename_i v₀ τ₀
        simpa [compileVal] using ih hnotAbs (.right w τ₀)
    · cases hget : Ω.lookup (decompileHole h) with
      | none => rfl
      | some v =>
        cases v <;> try rfl
        rename_i ℓ v₀
        simpa [compileVal] using ih hnotAbs (.borrowMut ℓ w)
    · cases hget : Ω.lookup (decompileHole h) with
      | none => rfl
      | some v =>
        cases v <;> try rfl
        rename_i ℓ v₀
        simpa [compileVal] using ih hnotAbs (.loanShr ℓ w)

/-! ## 3. Semantic Coincidence Theorems Between `LeanDev.LLBC` and `LeanDev.LLBCSharp` -/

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
  · intro k x τ hdom
    refine ⟨rfl, ?_⟩
    simp only [decompilePlace, decompileHole, decompileIdent]
    exact .base ((compileState_inDom Ω x).mp hdom)
  · intro k p h v₀ v₁ _ hlook ⟨hnotAbs, ih⟩
    rw [compileState_lookup_decompileHole hnotAbs, Option.map_eq_some_iff] at hlook
    obtain ⟨v_pair, hlook_pair, hv_pair⟩ := hlook
    cases v_pair <;> simp [compileVal] at hv_pair
    exact ⟨hnotAbs, .projPairFst ih hlook_pair⟩
  · intro k p h v₀ v₁ _ hlook hfst ⟨hnotAbs, ih⟩
    rw [compileState_lookup_decompileHole hnotAbs, Option.map_eq_some_iff] at hlook
    obtain ⟨v_pair, hlook_pair, hv_pair⟩ := hlook
    have hp_isLLBC := lookup_isLLBC_aux hΩ hlook_pair
    cases v_pair <;> simp [compileVal] at hv_pair
    rcases hv_pair with ⟨rfl, rfl⟩
    rename_i v₀_llbc v₁_llbc
    simp [LeanDev.LLBC.Val.isLLBC] at hp_isLLBC
    have hfst_llbc : v₀_llbc.sizeof = (decompilePlace p).ty.fstSize := by
      simpa [compileVal_sizeof_of_isLLBC hp_isLLBC.1] using hfst
    exact ⟨hnotAbs, .projPairSnd ih hlook_pair hfst_llbc⟩
  · intro k p h v τ₁ _ hlook ⟨hnotAbs, ih⟩
    rw [compileState_lookup_decompileHole hnotAbs, Option.map_eq_some_iff] at hlook
    obtain ⟨v_left, hlook_left, hv_left⟩ := hlook
    cases v_left <;> simp [compileVal] at hv_left
    exact ⟨hnotAbs, .projSumLeft ih hlook_left⟩
  · intro k p h v τ₀ _ hlook ⟨hnotAbs, ih⟩
    rw [compileState_lookup_decompileHole hnotAbs, Option.map_eq_some_iff] at hlook
    obtain ⟨v_right, hlook_right, hv_right⟩ := hlook
    cases v_right <;> simp [compileVal] at hv_right
    exact ⟨hnotAbs, .projSumRight ih hlook_right⟩
  · intro k p h ℓ v hk _ hlook ⟨hnotAbs, ih⟩
    rw [compileState_lookup_decompileHole hnotAbs, Option.map_eq_some_iff] at hlook
    obtain ⟨v_bor, hlook_bor, hv_bor⟩ := hlook
    cases v_bor <;> simp [compileVal] at hv_bor
    rcases hv_bor with ⟨rfl, rfl⟩
    have hk' : decompileCap k = .imm ∨ decompileCap k = .mut := by
      rcases hk with rfl | rfl <;> simp [decompileCap]
    exact ⟨hnotAbs, .derefMutBorrow (Or.inl rfl) hk' ih hlook_bor⟩
  · intro p h h_loan ℓ v _ hlook hloan ⟨hnotAbs, ih⟩
    have hnotAbs_loan : h_loan.insideAbs = Bool.false :=
      State.lookup_insideAbs_false_of_abs_nil rfl hloan
    rw [compileState_lookup_decompileHole hnotAbs, Option.map_eq_some_iff] at hlook
    obtain ⟨v_bor, hlook_bor, hv_bor⟩ := hlook
    cases v_bor <;> simp [compileVal] at hv_bor
    subst hv_bor
    rw [compileState_lookup_decompileHole hnotAbs_loan, Option.map_eq_some_iff] at hloan
    obtain ⟨v_loan, hlook_loan, hv_loan⟩ := hloan
    cases v_loan <;> simp [compileVal] at hv_loan
    rcases hv_loan with ⟨rfl, rfl⟩
    exact ⟨hnotAbs_loan, .derefSharedBorrow (Or.inl rfl) ih hlook_bor hlook_loan⟩
  · intro k p h _ ⟨hnotAbs, ih⟩
    exact ⟨hnotAbs, .sub ih⟩
  · intro p h ℓ v _ hlook ⟨hnotAbs, ih⟩
    rw [compileState_lookup_decompileHole hnotAbs, Option.map_eq_some_iff] at hlook
    obtain ⟨v_loan, hlook_loan, hv_loan⟩ := hlook
    cases v_loan <;> simp [compileVal] at hv_loan
    rcases hv_loan with ⟨rfl, rfl⟩
    exact ⟨hnotAbs, .sharedLoan (Or.inl rfl) ih hlook_loan⟩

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
  · intro k x τ hdom
    refine ⟨.id (.var x), rfl, rfl, ?_⟩
    exact .base ((compileState_inDom Ω x).mpr hdom)
  · intro k p h v₀ v₁ _ hlook ⟨h', hnotAbs, hdec, ih⟩
    subst hdec
    have hlook' : (compileState Ω).lookup h' = some (.pair (compileVal v₀) (compileVal v₁)) := by
      rw [compileState_lookup_decompileHole hnotAbs, hlook]; rfl
    exact ⟨.step h' .fst, hnotAbs, rfl, .projPairFst ih hlook'⟩
  · intro k p h v₀ v₁ _ hlook hfst ⟨h', hnotAbs, hdec, ih⟩
    subst hdec
    have hp_isLLBC := lookup_isLLBC_aux hΩ hlook
    simp [LeanDev.LLBC.Val.isLLBC] at hp_isLLBC
    have hlook' : (compileState Ω).lookup h' = some (.pair (compileVal v₀) (compileVal v₁)) := by
      rw [compileState_lookup_decompileHole hnotAbs, hlook]; rfl
    have hfst' : (compileVal v₀).sizeof = (compilePlace p).ty.fstSize := by
      simpa [compileVal_sizeof_of_isLLBC hp_isLLBC.1] using hfst
    exact ⟨.step h' .snd, hnotAbs, rfl, .projPairSnd ih hlook' hfst'⟩
  · intro k p h v τ₁ _ hlook ⟨h', hnotAbs, hdec, ih⟩
    subst hdec
    have hlook' : (compileState Ω).lookup h' = some (.left (compileVal v) (compileTy τ₁)) := by
      rw [compileState_lookup_decompileHole hnotAbs, hlook]; rfl
    exact ⟨.step h' .left, hnotAbs, rfl, .projSumLeft ih hlook'⟩
  · intro k p h v τ₀ _ hlook ⟨h', hnotAbs, hdec, ih⟩
    subst hdec
    have hlook' : (compileState Ω).lookup h' = some (.right (compileVal v) (compileTy τ₀)) := by
      rw [compileState_lookup_decompileHole hnotAbs, hlook]; rfl
    exact ⟨.step h' .right, hnotAbs, rfl, .projSumRight ih hlook'⟩
  · intro k p h ℓ v _ hk _ hlook ⟨h', hnotAbs, hdec, ih⟩
    subst hdec
    have hlook' : (compileState Ω).lookup h' = some (.borrowMut ℓ (compileVal v)) := by
      rw [compileState_lookup_decompileHole hnotAbs, hlook]; rfl
    have hk' : compileCap k = .imm ∨ compileCap k = .mut := by
      rcases hk with rfl | rfl <;> simp [compileCap]
    exact ⟨.step h' .borrowMut, hnotAbs, rfl, .derefMutBorrow hk' ih hlook'⟩
  · intro p h h_loan ℓ v _ _ hlook hloan ⟨h', hnotAbs, hdec, ih⟩
    subst hdec
    have hlook' : (compileState Ω).lookup h' = some (.borrowShr ℓ) := by
      rw [compileState_lookup_decompileHole hnotAbs, hlook]; rfl
    obtain ⟨h_loan', hnotAbs_loan, hdec_loan, hloan'⟩ := lookup_translateHole_of_isLLBC hΩ hloan
    exact ⟨h_loan', hnotAbs_loan, hdec_loan, .derefSharedBorrow ih hlook' hloan'⟩
  · intro _ _ _ _ _ _ hm; simp at hm
  · intro _ _ _ _ _ _ hm; simp at hm
  · intro _ _ _ _ _ hm; simp at hm
  · intro k p h _ ⟨h', hnotAbs, hdec, ih⟩
    exact ⟨h', hnotAbs, hdec, .sub ih⟩
  · intro p h ℓ v _ _ hlook ⟨h', hnotAbs, hdec, ih⟩
    subst hdec
    have hlook' : (compileState Ω).lookup h' = some (.loanShr ℓ (compileVal v)) := by
      rw [compileState_lookup_decompileHole hnotAbs, hlook]; rfl
    exact ⟨.step h' .loanShr, hnotAbs, rfl, .sharedLoan ih hlook'⟩
  · intro _ _ _ _ hm; simp at hm

theorem ReadPlace.to_llbc {Ω : LeanDev.LLBC.State} (hΩ : Ω.isLLBC)
    {k : Cap} {p : Place} {v : Val}
    (hread : ReadPlace (compileState Ω) k p v) :
    ∃ v₀, v₀.isLLBC = Bool.true ∧ v = compileVal v₀ ∧
      LeanDev.LLBC.ReadPlace .llbc Ω (decompileCap k) (decompilePlace p) v₀ := by
  rcases hread with ⟨hres, hlook, hsize⟩
  obtain ⟨hnotAbs, hres_llbc⟩ := hres.to_llbc hΩ
  rw [compileState_lookup_decompileHole hnotAbs, Option.map_eq_some_iff] at hlook
  obtain ⟨v₀, hlook₀, rfl⟩ := hlook
  have hv₀ := lookup_isLLBC_aux hΩ hlook₀
  have hsize₀ : v₀.sizeof = (decompilePlace p).ty.sizeof := by
    simpa [compileVal_sizeof_of_isLLBC hv₀] using hsize
  exact ⟨v₀, hv₀, rfl, ⟨hres_llbc, hlook₀, hsize₀⟩⟩

theorem ReadPlace.of_llbc {Ω : LeanDev.LLBC.State} (hΩ : Ω.isLLBC)
    {k : LeanDev.LLBC.Cap} {p : LeanDev.LLBC.Place} {v : LeanDev.LLBC.Val}
    (hread : LeanDev.LLBC.ReadPlace .llbc Ω k p v) :
    v.isLLBC = Bool.true ∧
      ReadPlace (compileState Ω) (compileCap k) (compilePlace p) (compileVal v) := by
  rcases hread with ⟨hres, hlook, hsize⟩
  obtain ⟨h', hnotAbs, hdec, hres'⟩ := ResolvePlace.of_llbc hΩ hres
  subst hdec
  have hv := lookup_isLLBC_aux hΩ hlook
  have hlook' : (compileState Ω).lookup h' = some (compileVal v) := by
    rw [compileState_lookup_decompileHole hnotAbs, hlook]; rfl
  have hsize' : (compileVal v).sizeof = (compilePlace p).ty.sizeof := by
    simpa [compileVal_sizeof_of_isLLBC hv] using hsize
  exact ⟨hv, ⟨hres', hlook', hsize'⟩⟩

theorem ReadPlace.iff_llbc {Ω : LeanDev.LLBC.State} (hΩ : Ω.isLLBC)
    {k : LeanDev.LLBC.Cap} {p : LeanDev.LLBC.Place} {v : LeanDev.LLBC.Val}
    (hv : v.isLLBC = Bool.true) :
    ReadPlace (compileState Ω) (compileCap k) (compilePlace p) (compileVal v) ↔
      LeanDev.LLBC.ReadPlace .llbc Ω k p v := by
  constructor
  · intro h
    obtain ⟨v₀, hv₀, heq, hread₀⟩ := h.to_llbc hΩ
    simp only [decompileCap_compileCap, decompilePlace_compilePlace] at hread₀
    have hv_eq : v = v₀ := by
      have := congrArg decompileVal heq
      rwa [decompileVal_compileVal_of_isLLBC hv, decompileVal_compileVal_of_isLLBC hv₀] at this
    subst hv_eq
    exact hread₀
  · intro h
    exact (ReadPlace.of_llbc hΩ h).2

/-! ### 3.2 `CopyVal`, `EvalOp`, and `EvalRval` Coincidence -/

theorem CopyVal.to_llbc {Ω : State} {v v' : Val}
    (hcopy : CopyVal .llbc Ω v v') :
    v.isConcrete = Bool.true ∧ v'.isConcrete = Bool.true ∧
      LeanDev.LLBC.CopyVal (decompileVal v) (decompileVal v') := by
  induction hcopy with
  | scalar l =>
    exact ⟨rfl, rfl, .scalar (decompileLit l)⟩
  | sharedBorrow ℓ =>
    exact ⟨rfl, rfl, .sharedBorrow ℓ⟩
  | sharedLoan _ ih =>
    obtain ⟨hv, hv', hcopy'⟩ := ih
    exact ⟨hv, hv', .sharedLoan hcopy'⟩
  | sumLeft _ ih =>
    obtain ⟨hv, hv', hcopy'⟩ := ih
    exact ⟨hv, hv', .sumLeft hcopy'⟩
  | sumRight _ ih =>
    obtain ⟨hv, hv', hcopy'⟩ := ih
    exact ⟨hv, hv', .sumRight hcopy'⟩
  | pair _ _ ih₀ ih₁ =>
    obtain ⟨hv₀, hv'₀, hcopy₀⟩ := ih₀
    obtain ⟨hv₁, hv'₁, hcopy₁⟩ := ih₁
    exact ⟨by simp [Val.isConcrete, hv₀, hv₁], by simp [Val.isConcrete, hv'₀, hv'₁],
      .pair hcopy₀ hcopy₁⟩
  | sym hm => simp at hm

theorem CopyVal.of_llbc {Ω : State} {v v' : LeanDev.LLBC.Val}
    (hv : v.isLLBC = Bool.true) (hcopy : LeanDev.LLBC.CopyVal v v') :
    v'.isLLBC = Bool.true ∧ CopyVal .llbc Ω (compileVal v) (compileVal v') := by
  induction hcopy with
  | scalar l =>
    exact ⟨rfl, .scalar (compileLit l)⟩
  | sharedBorrow ℓ =>
    exact ⟨rfl, .sharedBorrow ℓ⟩
  | ptr _ | loc _ _ =>
    simp [LeanDev.LLBC.Val.isLLBC] at hv
  | sharedLoan _ ih =>
    simp [LeanDev.LLBC.Val.isLLBC] at hv
    obtain ⟨hv', hcopy'⟩ := ih hv
    exact ⟨hv', .sharedLoan hcopy'⟩
  | sumLeft _ ih =>
    simp [LeanDev.LLBC.Val.isLLBC] at hv
    obtain ⟨hv', hcopy'⟩ := ih hv
    exact ⟨hv', .sumLeft hcopy'⟩
  | sumRight _ ih =>
    simp [LeanDev.LLBC.Val.isLLBC] at hv
    obtain ⟨hv', hcopy'⟩ := ih hv
    exact ⟨hv', .sumRight hcopy'⟩
  | pair _ _ ih₀ ih₁ =>
    simp [LeanDev.LLBC.Val.isLLBC] at hv
    obtain ⟨hv'₀, hcopy₀⟩ := ih₀ hv.1
    obtain ⟨hv'₁, hcopy₁⟩ := ih₁ hv.2
    exact ⟨by simp [LeanDev.LLBC.Val.isLLBC, hv'₀, hv'₁], .pair hcopy₀ hcopy₁⟩

theorem CopyVal.iff_llbc {Ω : State} {v v' : LeanDev.LLBC.Val}
    (hv : v.isLLBC = Bool.true) (hv' : v'.isLLBC = Bool.true) :
    CopyVal .llbc Ω (compileVal v) (compileVal v') ↔ LeanDev.LLBC.CopyVal v v' := by
  constructor
  · intro h
    obtain ⟨_, _, hcopy⟩ := h.to_llbc
    rwa [decompileVal_compileVal_of_isLLBC hv, decompileVal_compileVal_of_isLLBC hv'] at hcopy
  · intro h
    exact (CopyVal.of_llbc hv h).2

/-- Helper: updating a hole in a pure `LLBC` state with a pure `LLBC` value yields a pure `LLBC` state. -/
theorem update_isLLBC_aux {Ω Ω' : LeanDev.LLBC.State} (hΩ : Ω.isLLBC)
    {h : LeanDev.LLBC.Hole} {w : LeanDev.LLBC.Val}
    (hw : w.isLLBC = Bool.true) (hupd : Ω.update h w = some Ω') : Ω'.isLLBC := by
  induction h generalizing w Ω' with
  | id i =>
    simp [LeanDev.LLBC.State.update] at hupd
    subst hupd
    intro id' v hget
    simp only [LeanDev.LLBC.State.set_apply] at hget
    split at hget
    · cases hget; exact hw
    · exact hΩ id' v hget
  | step h δ ih =>
    cases δ <;> simp only [LeanDev.LLBC.State.update] at hupd
    · split at hupd <;> try contradiction
      rename_i v₀ v₁ hpair
      have hp := lookup_isLLBC_aux hΩ hpair
      simp [LeanDev.LLBC.Val.isLLBC] at hp
      exact ih (by simp [LeanDev.LLBC.Val.isLLBC, hw, hp.2]) hupd
    · split at hupd <;> try contradiction
      rename_i v₀ v₁ hpair
      have hp := lookup_isLLBC_aux hΩ hpair
      simp [LeanDev.LLBC.Val.isLLBC] at hp
      exact ih (by simp [LeanDev.LLBC.Val.isLLBC, hp.1, hw]) hupd
    · split at hupd <;> try contradiction
      exact ih (by simp [LeanDev.LLBC.Val.isLLBC, hw]) hupd
    · split at hupd <;> try contradiction
      exact ih (by simp [LeanDev.LLBC.Val.isLLBC, hw]) hupd
    · split at hupd <;> try contradiction
      exact ih (by simp [LeanDev.LLBC.Val.isLLBC, hw]) hupd
    · split at hupd <;> try contradiction
      exact ih (by simp [LeanDev.LLBC.Val.isLLBC, hw]) hupd
    · split at hupd <;> try contradiction
      rename_i ℓ v₀ hloc
      have hl := lookup_isLLBC_aux hΩ hloc
      simp [LeanDev.LLBC.Val.isLLBC] at hl

theorem EvalOp.to_llbc {Ω : LeanDev.LLBC.State} {Ω_s' : State} {op : Operand} {v_s : Val}
    (hΩ : Ω.isLLBC) (heval : EvalOp .llbc (compileState Ω) op v_s Ω_s') :
    ∃ v Ω', v.isLLBC = Bool.true ∧ Ω'.isLLBC ∧
      v_s = compileVal v ∧ Ω_s' = compileState Ω' ∧
      LeanDev.LLBC.EvalOp .llbc Ω (decompileOperand op) v Ω' := by
  generalize hS : compileState Ω = S at heval
  induction heval generalizing Ω with
  | @move _ _ p h v₀ hres hlook hvalid hupd hsize =>
    subst hS
    obtain ⟨hnotAbs, hres_llbc⟩ := hres.to_llbc hΩ
    rw [compileState_lookup_decompileHole hnotAbs, Option.map_eq_some_iff] at hlook
    obtain ⟨v_llbc, hlook_llbc, rfl⟩ := hlook
    have hv_isLLBC := lookup_isLLBC_aux hΩ hlook_llbc
    have hvalid_llbc : v_llbc.canMove .llbc = Bool.true := by
      simpa [Val.canMove, LeanDev.LLBC.Val.canMove, compileVal_canTakeMutBor_of_isLLBC hv_isLLBC] using hvalid
    have hupd_eq := compileState_update_decompileHole (Ω := Ω) hnotAbs (.bot (decompilePlace p).ty)
    rw [compileVal, decompilePlace_ty, compileTy_decompileTy, hupd] at hupd_eq
    obtain ⟨Ω', hupd_llbc, hS'⟩ := Option.map_eq_some_iff.mp hupd_eq.symm
    rw [← decompilePlace_ty] at hupd_llbc
    have hΩ' := update_isLLBC_aux hΩ rfl hupd_llbc
    have hsize_llbc : v_llbc.sizeof = (decompilePlace p).ty.sizeof := by
      simpa [compileVal_sizeof_of_isLLBC hv_isLLBC] using hsize
    exact ⟨v_llbc, Ω', hv_isLLBC, hΩ', rfl, hS'.symm,
      .move hres_llbc hlook_llbc hvalid_llbc hupd_llbc hsize_llbc⟩
  | @copy _ _ _ v' hread hcopy =>
    subst hS
    obtain ⟨v₀, hv₀_isLLBC, rfl, hread_llbc⟩ := hread.to_llbc hΩ
    obtain ⟨_, hv'_conc, hcopy_llbc⟩ := hcopy.to_llbc
    rw [decompileVal_compileVal_of_isLLBC hv₀_isLLBC] at hcopy_llbc
    have hv'_isLLBC := decompileVal_isLLBC v'
    refine ⟨_, Ω, hv'_isLLBC, hΩ, (compileVal_decompileVal_of_isConcrete hv'_conc).symm, rfl, ?_⟩
    exact .copy hread_llbc hcopy_llbc
  | const l =>
    subst hS
    exact ⟨.lit (decompileLit l), Ω, rfl, hΩ, by simp [compileVal], rfl, .const (decompileLit l)⟩
  | @sumLeft _ _ op τ₁ _ _ ih =>
    subst hS
    obtain ⟨v, Ω', hv, hΩ', rfl, rfl, heval'⟩ := ih hΩ rfl
    exact ⟨.left v (decompileTy τ₁), Ω', hv, hΩ', by simp [compileVal], rfl, .sumLeft heval'⟩
  | @sumRight _ _ op τ₀ _ _ ih =>
    subst hS
    obtain ⟨v, Ω', hv, hΩ', rfl, rfl, heval'⟩ := ih hΩ rfl
    exact ⟨.right v (decompileTy τ₀), Ω', hv, hΩ', by simp [compileVal], rfl, .sumRight heval'⟩
  | pair _ _ ih₀ ih₁ =>
    subst hS
    obtain ⟨v₀, Ω₁, hv₀, hΩ₁, rfl, rfl, heval₀⟩ := ih₀ hΩ rfl
    obtain ⟨v₁, Ω₂, hv₁, hΩ₂, rfl, rfl, heval₁⟩ := ih₁ hΩ₁ rfl
    exact ⟨.pair v₀ v₁, Ω₂, by simp [LeanDev.LLBC.Val.isLLBC, hv₀, hv₁], hΩ₂, rfl, rfl,
      .pair heval₀ heval₁⟩

theorem EvalOp.of_llbc {Ω Ω' : LeanDev.LLBC.State} {op : LeanDev.LLBC.Operand} {v : LeanDev.LLBC.Val}
    (hΩ : Ω.isLLBC) (heval : LeanDev.LLBC.EvalOp .llbc Ω op v Ω') :
    v.isLLBC = Bool.true ∧ Ω'.isLLBC ∧
      EvalOp .llbc (compileState Ω) (compileOperand op) (compileVal v) (compileState Ω') := by
  induction heval with
  | @move Ω₀ Ω₁ p h v₀ hres hlook hvalid hupd hsize =>
    have hv₀ := lookup_isLLBC_aux hΩ hlook
    have hΩ' := update_isLLBC_aux hΩ rfl hupd
    obtain ⟨h', hnotAbs, hdec, hres'⟩ := ResolvePlace.of_llbc hΩ hres
    subst hdec
    have hlook' : (compileState Ω₀).lookup h' = some (compileVal v₀) := by
      rw [compileState_lookup_decompileHole hnotAbs, hlook]; rfl
    have hvalid' : (compileVal v₀).canMove = Bool.true := by
      simpa [Val.canMove, LeanDev.LLBC.Val.canMove, compileVal_canTakeMutBor_of_isLLBC hv₀] using hvalid
    have hupd' : (compileState Ω₀).update h' (.bot (compilePlace p).ty) = some (compileState Ω₁) := by
      have := compileState_update_decompileHole (Ω := Ω₀) hnotAbs (.bot p.ty)
      simpa [compileVal, hupd] using this
    have hsize' : (compileVal v₀).sizeof = (compilePlace p).ty.sizeof := by
      simpa [compileVal_sizeof_of_isLLBC hv₀] using hsize
    exact ⟨hv₀, hΩ', .move hres' hlook' hvalid' hupd' hsize'⟩
  | copy hread hcopy =>
    obtain ⟨hv₀, hread'⟩ := ReadPlace.of_llbc hΩ hread
    obtain ⟨hv', hcopy'⟩ := CopyVal.of_llbc hv₀ hcopy
    exact ⟨hv', hΩ, .copy hread' hcopy'⟩
  | const l =>
    exact ⟨rfl, hΩ, .const (compileLit l)⟩
  | sumLeft _ ih =>
    obtain ⟨hv, hΩ', heval'⟩ := ih hΩ
    exact ⟨hv, hΩ', .sumLeft heval'⟩
  | sumRight _ ih =>
    obtain ⟨hv, hΩ', heval'⟩ := ih hΩ
    exact ⟨hv, hΩ', .sumRight heval'⟩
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
    · refine ⟨.loanShr ℓ v, hv, rfl, Or.inr ⟨?_, (compileState_freshLoan_iff_of_isLLBC hΩ ℓ).mp hfresh, rfl⟩⟩
      intro ℓ₀ v'' hEq
      subst hEq
      exact hne ℓ₀ (compileVal v'') rfl
  · rintro ⟨v', _, rfl, (⟨v'', rfl, rfl⟩ | ⟨hne, hfresh, rfl⟩)⟩
    · exact Or.inl ⟨compileVal v'', rfl, rfl⟩
    · refine Or.inr ⟨?_, (compileState_freshLoan_iff_of_isLLBC hΩ ℓ).mpr hfresh, rfl⟩
      intro ℓ₀ v'' hEq
      cases v <;> simp [compileVal] at hEq
      rcases hEq with ⟨rfl, rfl⟩
      exact hne _ _ rfl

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
    obtain ⟨hnotAbs, hres_llbc⟩ := hres.to_llbc hΩ
    rw [compileState_lookup_decompileHole hnotAbs, Option.map_eq_some_iff] at hlook
    obtain ⟨v_llbc, hlook_llbc, rfl⟩ := hlook
    have hv_isLLBC := lookup_isLLBC_aux hΩ hlook_llbc
    have hvalid_llbc : v_llbc.canTakeMutBor = Bool.true := by
      simpa [compileVal_canTakeMutBor_of_isLLBC hv_isLLBC] using hvalid
    have hfresh_llbc := (compileState_freshLoan_iff_of_isLLBC hΩ ℓ).mp hfresh
    have hupd_eq := compileState_update_decompileHole (Ω := Ω) hnotAbs (.loanMut ℓ (decompileTy τ))
    simp only [compileVal, compileTy_decompileTy] at hupd_eq
    rw [hupd] at hupd_eq
    obtain ⟨Ω', hupd_llbc, hS'⟩ := Option.map_eq_some_iff.mp hupd_eq.symm
    have hΩ' := update_isLLBC_aux hΩ rfl hupd_llbc
    have hsize_llbc : v_llbc.sizeof = (decompileTy τ).sizeof := by
      simpa [compileVal_sizeof_of_isLLBC hv_isLLBC] using hsize
    exact ⟨.borrowMut ℓ v_llbc, Ω', hv_isLLBC, hΩ', rfl, hS'.symm,
      .mutBorrow rfl hres_llbc hlook_llbc hvalid_llbc hfresh_llbc hupd_llbc hsize_llbc⟩
  | @sharedBorrow _ p h v₀ v' ℓ hres hlook hvalid hloan hupd =>
    obtain ⟨hnotAbs, hres_llbc⟩ := hres.to_llbc hΩ
    rw [compileState_lookup_decompileHole hnotAbs, Option.map_eq_some_iff] at hlook
    obtain ⟨v_llbc, hlook_llbc, rfl⟩ := hlook
    have hv_isLLBC := lookup_isLLBC_aux hΩ hlook_llbc
    have hvalid_llbc : v_llbc.canTakeImmBor = Bool.true := by
      simpa [compileVal_canTakeImmBor_of_isLLBC hv_isLLBC] using hvalid
    obtain ⟨v'_llbc, hv'_isLLBC, rfl, hloan_llbc⟩ :=
      (sharedLoanStep_compile_iff hΩ hv_isLLBC).mp hloan
    have hupd_eq := compileState_update_decompileHole (Ω := Ω) hnotAbs v'_llbc
    rw [hupd] at hupd_eq
    obtain ⟨Ω', hupd_llbc, hS'⟩ := Option.map_eq_some_iff.mp hupd_eq.symm
    have hΩ' := update_isLLBC_aux hΩ hv'_isLLBC hupd_llbc
    exact ⟨.borrowShr ℓ, Ω', rfl, hΩ', rfl, hS'.symm,
      .sharedBorrow rfl hres_llbc hlook_llbc hvalid_llbc hloan_llbc hupd_llbc⟩
  | @reservedBorrow _ p h v₀ v' ℓ hres hlook hvalid hloan hupd =>
    obtain ⟨hnotAbs, hres_llbc⟩ := hres.to_llbc hΩ
    rw [compileState_lookup_decompileHole hnotAbs, Option.map_eq_some_iff] at hlook
    obtain ⟨v_llbc, hlook_llbc, rfl⟩ := hlook
    have hv_isLLBC := lookup_isLLBC_aux hΩ hlook_llbc
    have hvalid_llbc : v_llbc.canTakeImmBor = Bool.true := by
      simpa [compileVal_canTakeImmBor_of_isLLBC hv_isLLBC] using hvalid
    obtain ⟨v'_llbc, hv'_isLLBC, rfl, hloan_llbc⟩ :=
      (sharedLoanStep_compile_iff hΩ hv_isLLBC).mp hloan
    have hupd_eq := compileState_update_decompileHole (Ω := Ω) hnotAbs v'_llbc
    rw [hupd] at hupd_eq
    obtain ⟨Ω', hupd_llbc, hS'⟩ := Option.map_eq_some_iff.mp hupd_eq.symm
    have hΩ' := update_isLLBC_aux hΩ hv'_isLLBC hupd_llbc
    exact ⟨.borrowRes ℓ, Ω', rfl, hΩ', rfl, hS'.symm,
      .reservedBorrow rfl hres_llbc hlook_llbc hvalid_llbc hloan_llbc hupd_llbc⟩
  | unOpNeg hop =>
    obtain ⟨v, Ω', hv, hΩ', hv_eq, rfl, hop_llbc⟩ := hop.to_llbc hΩ
    cases v <;> simp [compileVal] at hv_eq
    rename_i l; cases l <;> simp [compileLit] at hv_eq
    subst hv_eq
    exact ⟨.int (-_), Ω', rfl, hΩ', rfl, rfl, .unOpNeg hop_llbc⟩
  | unOpNot hop =>
    obtain ⟨v, Ω', hv, hΩ', hv_eq, rfl, hop_llbc⟩ := hop.to_llbc hΩ
    cases v <;> simp [compileVal] at hv_eq
    rename_i l; cases l <;> simp [compileLit] at hv_eq
    subst hv_eq
    exact ⟨.lit (.bool (!_)), Ω', rfl, hΩ', rfl, rfl, .unOpNot hop_llbc⟩
  | binOpAdd hop₀ hop₁ =>
    obtain ⟨v₀, Ω₁, hv₀, hΩ₁, hv₀_eq, rfl, hop₀_llbc⟩ := hop₀.to_llbc hΩ
    obtain ⟨v₁, Ω₂, hv₁, hΩ₂, hv₁_eq, rfl, hop₁_llbc⟩ := hop₁.to_llbc hΩ₁
    cases v₀ <;> simp [compileVal] at hv₀_eq
    rename_i l₀; cases l₀ <;> simp [compileLit] at hv₀_eq
    cases v₁ <;> simp [compileVal] at hv₁_eq
    rename_i l₁; cases l₁ <;> simp [compileLit] at hv₁_eq
    subst hv₀_eq; subst hv₁_eq
    exact ⟨.int (_ + _), Ω₂, rfl, hΩ₂, rfl, rfl, .binOpAdd hop₀_llbc hop₁_llbc⟩
  | binOpSub hop₀ hop₁ =>
    obtain ⟨v₀, Ω₁, hv₀, hΩ₁, hv₀_eq, rfl, hop₀_llbc⟩ := hop₀.to_llbc hΩ
    obtain ⟨v₁, Ω₂, hv₁, hΩ₂, hv₁_eq, rfl, hop₁_llbc⟩ := hop₁.to_llbc hΩ₁
    cases v₀ <;> simp [compileVal] at hv₀_eq
    rename_i l₀; cases l₀ <;> simp [compileLit] at hv₀_eq
    cases v₁ <;> simp [compileVal] at hv₁_eq
    rename_i l₁; cases l₁ <;> simp [compileLit] at hv₁_eq
    subst hv₀_eq; subst hv₁_eq
    exact ⟨.int (_ - _), Ω₂, rfl, hΩ₂, rfl, rfl, .binOpSub hop₀_llbc hop₁_llbc⟩
  | binOpMul hop₀ hop₁ =>
    obtain ⟨v₀, Ω₁, hv₀, hΩ₁, hv₀_eq, rfl, hop₀_llbc⟩ := hop₀.to_llbc hΩ
    obtain ⟨v₁, Ω₂, hv₁, hΩ₂, hv₁_eq, rfl, hop₁_llbc⟩ := hop₁.to_llbc hΩ₁
    cases v₀ <;> simp [compileVal] at hv₀_eq
    rename_i l₀; cases l₀ <;> simp [compileLit] at hv₀_eq
    cases v₁ <;> simp [compileVal] at hv₁_eq
    rename_i l₁; cases l₁ <;> simp [compileLit] at hv₁_eq
    subst hv₀_eq; subst hv₁_eq
    exact ⟨.int (_ * _), Ω₂, rfl, hΩ₂, rfl, rfl, .binOpMul hop₀_llbc hop₁_llbc⟩
  | binOpLe hop₀ hop₁ =>
    obtain ⟨v₀, Ω₁, hv₀, hΩ₁, hv₀_eq, rfl, hop₀_llbc⟩ := hop₀.to_llbc hΩ
    obtain ⟨v₁, Ω₂, hv₁, hΩ₂, hv₁_eq, rfl, hop₁_llbc⟩ := hop₁.to_llbc hΩ₁
    cases v₀ <;> simp [compileVal] at hv₀_eq
    rename_i l₀; cases l₀ <;> simp [compileLit] at hv₀_eq
    cases v₁ <;> simp [compileVal] at hv₁_eq
    rename_i l₁; cases l₁ <;> simp [compileLit] at hv₁_eq
    subst hv₀_eq; subst hv₁_eq
    exact ⟨.lit (.bool (decide (_ ≤ _))), Ω₂, rfl, hΩ₂, rfl, rfl, .binOpLe hop₀_llbc hop₁_llbc⟩
  | binOpEq hop₀ hop₁ =>
    obtain ⟨v₀, Ω₁, hv₀, hΩ₁, hv₀_eq, rfl, hop₀_llbc⟩ := hop₀.to_llbc hΩ
    obtain ⟨v₁, Ω₂, hv₁, hΩ₂, hv₁_eq, rfl, hop₁_llbc⟩ := hop₁.to_llbc hΩ₁
    cases v₀ <;> simp [compileVal] at hv₀_eq
    rename_i l₀; cases l₀ <;> simp [compileLit] at hv₀_eq
    cases v₁ <;> simp [compileVal] at hv₁_eq
    rename_i l₁; cases l₁ <;> simp [compileLit] at hv₁_eq
    subst hv₀_eq; subst hv₁_eq
    exact ⟨.lit (.bool (decide (_ = _))), Ω₂, rfl, hΩ₂, rfl, rfl, .binOpEq hop₀_llbc hop₁_llbc⟩
  | unOpNegSym hm | unOpNotSym hm | binOpArithSym hm | binOpCmpSym hm =>
    simp at hm

theorem EvalRval.of_llbc {Ω Ω' : LeanDev.LLBC.State} {rv : LeanDev.LLBC.Rval} {v : LeanDev.LLBC.Val}
    (hΩ : Ω.isLLBC) (heval : LeanDev.LLBC.EvalRval .llbc Ω rv v Ω') :
    v.isLLBC = Bool.true ∧ Ω'.isLLBC ∧
      EvalRval .llbc (compileState Ω) (compileRval rv) (compileVal v) (compileState Ω') := by
  cases heval with
  | op hop =>
    obtain ⟨hv, hΩ', hop'⟩ := EvalOp.of_llbc hΩ hop
    exact ⟨hv, hΩ', .op hop'⟩
  | mutBorrow _ hres hlook hvalid hfresh hupd hsize =>
    rename_i p h v₀ ℓ τ _
    have hv₀ := lookup_isLLBC_aux hΩ hlook
    have hΩ' := update_isLLBC_aux hΩ rfl hupd
    obtain ⟨h', hnotAbs, hdec, hres'⟩ := ResolvePlace.of_llbc hΩ hres
    subst hdec
    have hlook' : (compileState Ω).lookup h' = some (compileVal v₀) := by
      rw [compileState_lookup_decompileHole hnotAbs, hlook]; rfl
    have hvalid' : (compileVal v₀).canTakeMutBor = Bool.true := by
      simpa [compileVal_canTakeMutBor_of_isLLBC hv₀] using hvalid
    have hfresh' := (compileState_freshLoan_iff_of_isLLBC hΩ ℓ).mpr hfresh
    have hupd' : (compileState Ω).update h' (.loanMut ℓ (compileTy τ)) = some (compileState Ω') := by
      have := compileState_update_decompileHole (Ω := Ω) hnotAbs (.loanMut ℓ τ)
      simpa [compileVal, hupd] using this
    have hsize' : (compileVal v₀).sizeof = (compileTy τ).sizeof := by
      simpa [compileVal_sizeof_of_isLLBC hv₀] using hsize
    exact ⟨hv₀, hΩ', .mutBorrow hres' hlook' hvalid' hfresh' hupd' hsize'⟩
  | sharedBorrow _ hres hlook hvalid hloan hupd =>
    rename_i p h v₀ v' ℓ _
    have hv₀ := lookup_isLLBC_aux hΩ hlook
    have hv' : v'.isLLBC = Bool.true := by
      rcases hloan with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩
      · exact hv₀
      · exact hv₀
    have hΩ' := update_isLLBC_aux hΩ hv' hupd
    obtain ⟨h', hnotAbs, hdec, hres'⟩ := ResolvePlace.of_llbc hΩ hres
    subst hdec
    have hlook' : (compileState Ω).lookup h' = some (compileVal v₀) := by
      rw [compileState_lookup_decompileHole hnotAbs, hlook]; rfl
    have hvalid' : (compileVal v₀).canTakeImmBor = Bool.true := by
      simpa [compileVal_canTakeImmBor_of_isLLBC hv₀] using hvalid
    have hloan' := (sharedLoanStep_compile_iff hΩ hv₀).mpr ⟨v', hv', rfl, hloan⟩
    have hupd' : (compileState Ω).update h' (compileVal v') = some (compileState Ω') := by
      have := compileState_update_decompileHole (Ω := Ω) hnotAbs v'
      simpa [hupd] using this
    exact ⟨rfl, hΩ', .sharedBorrow hres' hlook' hvalid' hloan' hupd'⟩
  | reservedBorrow _ hres hlook hvalid hloan hupd =>
    rename_i p h v₀ v' ℓ _
    have hv₀ := lookup_isLLBC_aux hΩ hlook
    have hv' : v'.isLLBC = Bool.true := by
      rcases hloan with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩
      · exact hv₀
      · exact hv₀
    have hΩ' := update_isLLBC_aux hΩ hv' hupd
    obtain ⟨h', hnotAbs, hdec, hres'⟩ := ResolvePlace.of_llbc hΩ hres
    subst hdec
    have hlook' : (compileState Ω).lookup h' = some (compileVal v₀) := by
      rw [compileState_lookup_decompileHole hnotAbs, hlook]; rfl
    have hvalid' : (compileVal v₀).canTakeImmBor = Bool.true := by
      simpa [compileVal_canTakeImmBor_of_isLLBC hv₀] using hvalid
    have hloan' := (sharedLoanStep_compile_iff hΩ hv₀).mpr ⟨v', hv', rfl, hloan⟩
    have hupd' : (compileState Ω).update h' (compileVal v') = some (compileState Ω') := by
      have := compileState_update_decompileHole (Ω := Ω) hnotAbs v'
      simpa [hupd] using this
    exact ⟨rfl, hΩ', .reservedBorrow hres' hlook' hvalid' hloan' hupd'⟩
  | pointer hm => simp at hm
  | unOpNeg hop =>
    obtain ⟨_, hΩ', hop'⟩ := EvalOp.of_llbc hΩ hop
    exact ⟨rfl, hΩ', .unOpNeg hop'⟩
  | unOpNot hop =>
    obtain ⟨_, hΩ', hop'⟩ := EvalOp.of_llbc hΩ hop
    exact ⟨rfl, hΩ', .unOpNot hop'⟩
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

theorem Reorg.to_llbc {Ω : LeanDev.LLBC.State} {Ω_s' : State}
    (hΩ : Ω.isLLBC) (hreorg : Reorg .llbc (compileState Ω) Ω_s') :
    ∃ Ω', Ω'.isLLBC ∧ Ω_s' = compileState Ω' ∧ LeanDev.LLBC.Reorg .llbc Ω Ω' := by
  generalize hS : compileState Ω = S at hreorg
  induction hreorg generalizing Ω with
  | @endMutBorrow _ S₁ S' h_loan h_bor ℓ τ v hloan hbor hnotInBor hnotInAbs hvalid hupd₁ hupd₂ hsize hplain_abs =>
    subst hS
    have hloanNotAbs : h_loan.insideAbs = Bool.false :=
      State.lookup_insideAbs_false_of_abs_nil rfl hloan
    rw [compileState_lookup_decompileHole hloanNotAbs, Option.map_eq_some_iff] at hloan
    obtain ⟨v_loan, hloan_llbc, hv_loan⟩ := hloan
    cases v_loan <;> simp [compileVal] at hv_loan
    rcases hv_loan with ⟨rfl, rfl⟩
    rename_i τ_llbc
    rw [compileState_lookup_decompileHole hnotInAbs, Option.map_eq_some_iff] at hbor
    obtain ⟨v_bor, hbor_llbc, hv_bor⟩ := hbor
    cases v_bor <;> simp [compileVal] at hv_bor
    rcases hv_bor with ⟨rfl, rfl⟩
    rename_i v_llbc
    have hv_isLLBC : v_llbc.isLLBC = Bool.true := by
      have := lookup_isLLBC_aux hΩ hbor_llbc
      simpa [LeanDev.LLBC.Val.isLLBC] using this
    have hnotInBor_llbc : (decompileHole h_bor).insideBorrowedValue = Bool.false := by
      rwa [decompileHole_insideBorrowedValue_of_not_insideAbs hnotInAbs]
    have hvalid_llbc : v_llbc.canEndMutBor = Bool.true := by
      simpa [compileVal_canEndMutBor_of_isLLBC hv_isLLBC] using hvalid
    have hupd₁_eq := compileState_update_decompileHole (Ω := Ω) hnotInAbs .bot
    simp only [compileVal, compileTy] at hupd₁_eq
    rw [hupd₁] at hupd₁_eq
    obtain ⟨Ω₁, hupd₁_llbc, rfl⟩ := Option.map_eq_some_iff.mp hupd₁_eq.symm
    have hΩ₁ := update_isLLBC_aux hΩ rfl hupd₁_llbc
    have hupd₂_eq := compileState_update_decompileHole (Ω := Ω₁) hloanNotAbs v_llbc
    rw [hupd₂] at hupd₂_eq
    obtain ⟨Ω', hupd₂_llbc, rfl⟩ := Option.map_eq_some_iff.mp hupd₂_eq.symm
    have hΩ' := update_isLLBC_aux hΩ₁ hv_isLLBC hupd₂_llbc
    have hsize_llbc : v_llbc.sizeof = τ_llbc.sizeof := by
      simpa [compileVal_sizeof_of_isLLBC hv_isLLBC] using hsize
    exact ⟨Ω', hΩ', rfl,
      .endMutBorrow (Or.inl rfl) hloan_llbc hbor_llbc hnotInBor_llbc hvalid_llbc hupd₁_llbc hupd₂_llbc hsize_llbc⟩
  | @endSharedReservedBorrow _ S' h h_loan ℓ v v' hlook hv hnotInBor hnotInAbs hloan hupd =>
    subst hS
    have hloanNotAbs : h_loan.insideAbs = Bool.false :=
      State.lookup_insideAbs_false_of_abs_nil rfl hloan
    rw [compileState_lookup_decompileHole hnotInAbs, Option.map_eq_some_iff] at hlook
    obtain ⟨v_llbc, hlook_llbc, rfl⟩ := hlook
    have hv_llbc : v_llbc = .borrowShr ℓ ∨ v_llbc = .borrowRes ℓ := by
      rcases hv with h | h <;> (cases v_llbc <;> simp [compileVal] at h; subst h; simp)
    rw [compileState_lookup_decompileHole hloanNotAbs, Option.map_eq_some_iff] at hloan
    obtain ⟨v_loan, hloan_llbc, hv_loan⟩ := hloan
    cases v_loan <;> simp [compileVal] at hv_loan
    rcases hv_loan with ⟨rfl, rfl⟩
    have hnotInBor_llbc : (decompileHole h).insideBorrowedValue = Bool.false := by
      rwa [decompileHole_insideBorrowedValue_of_not_insideAbs hnotInAbs]
    have hupd_eq := compileState_update_decompileHole (Ω := Ω) hnotInAbs .bot
    simp only [compileVal, compileTy] at hupd_eq
    rw [hupd] at hupd_eq
    obtain ⟨Ω', hupd_llbc, rfl⟩ := Option.map_eq_some_iff.mp hupd_eq.symm
    have hΩ' := update_isLLBC_aux hΩ rfl hupd_llbc
    exact ⟨Ω', hΩ', rfl,
      .endSharedReservedBorrow (Or.inl rfl) hlook_llbc hv_llbc hnotInBor_llbc hloan_llbc hupd_llbc⟩
  | @endSharedLoan _ S' h ℓ v hlook hnoBor hupd =>
    subst hS
    have hnotInAbs : h.insideAbs = Bool.false :=
      State.lookup_insideAbs_false_of_abs_nil rfl hlook
    rw [compileState_lookup_decompileHole hnotInAbs, Option.map_eq_some_iff] at hlook
    obtain ⟨v_loan, hlook_llbc, hv_loan⟩ := hlook
    cases v_loan <;> simp [compileVal] at hv_loan
    rcases hv_loan with ⟨rfl, rfl⟩
    rename_i v_llbc
    have hv_isLLBC : v_llbc.isLLBC = Bool.true := by
      have := lookup_isLLBC_aux hΩ hlook_llbc
      simpa [LeanDev.LLBC.Val.isLLBC] using this
    have hnoBor_llbc := mt (compileState_containsBorrowShrRes_iff_of_isLLBC hΩ _).mpr hnoBor
    have hupd_eq := compileState_update_decompileHole (Ω := Ω) hnotInAbs v_llbc
    rw [hupd] at hupd_eq
    obtain ⟨Ω', hupd_llbc, rfl⟩ := Option.map_eq_some_iff.mp hupd_eq.symm
    have hΩ' := update_isLLBC_aux hΩ hv_isLLBC hupd_llbc
    exact ⟨Ω', hΩ', rfl,
      .endSharedLoan (Or.inl rfl) hlook_llbc hnoBor_llbc (by intro h; simp at h) hupd_llbc⟩
  | @activateReserved _ S₁ S₂ S₃ S' h_loan h_bor ℓ τ v hloan hbor hloanNotAbs hborNotAbs hvalid hnotInShr hclear₁ hclear₂ hnoLoan hupd₁ hupd₂ hsize =>
    subst hS
    rw [compileState_lookup_decompileHole hloanNotAbs, Option.map_eq_some_iff] at hloan
    obtain ⟨v_loan, hloan_llbc, hv_loan⟩ := hloan
    cases v_loan <;> simp [compileVal] at hv_loan
    rename_i ℓ_loan v_llbc
    rcases hv_loan with ⟨hℓ_loan, rfl⟩
    rw [hℓ_loan] at hloan_llbc
    have hv_isLLBC : v_llbc.isLLBC = Bool.true := by
      have := lookup_isLLBC_aux hΩ hloan_llbc
      simpa [LeanDev.LLBC.Val.isLLBC] using this
    rw [compileState_lookup_decompileHole hborNotAbs, Option.map_eq_some_iff] at hbor
    obtain ⟨v_bor, hbor_llbc, hv_bor⟩ := hbor
    cases v_bor <;> simp [compileVal] at hv_bor
    rw [hv_bor] at hbor_llbc
    have hvalid_llbc : v_llbc.canEndMutBor = Bool.true := by
      simpa [compileVal_canEndMutBor_of_isLLBC hv_isLLBC] using hvalid
    have hnotInShr_llbc : (decompileHole h_loan).insideSharedValue = Bool.false := by
      rwa [decompileHole_insideSharedValue_of_not_insideAbs hloanNotAbs]
    have hclear₁_eq := compileState_update_decompileHole (Ω := Ω) hborNotAbs .bot
    simp only [compileVal, compileTy] at hclear₁_eq
    rw [hclear₁] at hclear₁_eq
    obtain ⟨Ω₁, hclear₁_llbc, rfl⟩ := Option.map_eq_some_iff.mp hclear₁_eq.symm
    have hΩ₁ := update_isLLBC_aux hΩ rfl hclear₁_llbc
    have hclear₂_eq := compileState_update_decompileHole (Ω := Ω₁) hloanNotAbs v_llbc
    rw [hclear₂] at hclear₂_eq
    obtain ⟨Ω₂, hclear₂_llbc, rfl⟩ := Option.map_eq_some_iff.mp hclear₂_eq.symm
    have hΩ₂ := update_isLLBC_aux hΩ₁ hv_isLLBC hclear₂_llbc
    have hnoLoan_llbc := (compileState_freshLoan_iff_of_isLLBC hΩ₂ ℓ).mp hnoLoan
    have hupd₁_eq := compileState_update_decompileHole (Ω := Ω) hborNotAbs (.borrowMut ℓ v_llbc)
    simp only [compileVal] at hupd₁_eq
    rw [hupd₁] at hupd₁_eq
    obtain ⟨Ω₃, hupd₁_llbc, rfl⟩ := Option.map_eq_some_iff.mp hupd₁_eq.symm
    have hΩ₃ := update_isLLBC_aux hΩ (by simp [LeanDev.LLBC.Val.isLLBC, hv_isLLBC]) hupd₁_llbc
    have hupd₂_eq := compileState_update_decompileHole (Ω := Ω₃) hloanNotAbs (.loanMut ℓ (decompileTy τ))
    simp only [compileVal, compileTy_decompileTy] at hupd₂_eq
    rw [hupd₂] at hupd₂_eq
    obtain ⟨Ω', hupd₂_llbc, rfl⟩ := Option.map_eq_some_iff.mp hupd₂_eq.symm
    have hΩ' := update_isLLBC_aux hΩ₃ rfl hupd₂_llbc
    have hsize_llbc : v_llbc.sizeof = (decompileTy τ).sizeof := by
      simpa [compileVal_sizeof_of_isLLBC hv_isLLBC] using hsize
    exact ⟨Ω', hΩ', rfl,
      .activateReserved (Or.inl rfl) hloan_llbc hbor_llbc hvalid_llbc hnotInShr_llbc
        hclear₁_llbc hclear₂_llbc hnoLoan_llbc hupd₁_llbc hupd₂_llbc hsize_llbc⟩
  | expandPair hm | endAbstraction hm =>
    simp at hm
  | seq _ _ ih₁ ih₂ =>
    subst hS
    obtain ⟨Ω₁, hΩ₁, rfl, hr₁⟩ := ih₁ hΩ rfl
    obtain ⟨Ω₂, hΩ₂, rfl, hr₂⟩ := ih₂ hΩ₁ rfl
    exact ⟨Ω₂, hΩ₂, rfl, .seq hr₁ hr₂⟩
  | none _ =>
    subst hS
    exact ⟨Ω, hΩ, rfl, .none Ω⟩

theorem Reorg.of_llbc {Ω Ω' : LeanDev.LLBC.State}
    (hΩ : Ω.isLLBC) (hreorg : LeanDev.LLBC.Reorg .llbc Ω Ω') :
    Ω'.isLLBC ∧ Reorg .llbc (compileState Ω) (compileState Ω') := by
  induction hreorg with
  | @endMutBorrow Ω₀ Ω₁ Ω' h_loan h_bor ℓ τ v _ hloan hbor hnotInBor hvalid hupd₁ hupd₂ hsize =>
    obtain ⟨h_loan', hloanNotAbs, hdec_loan, hloan'⟩ := lookup_translateHole_of_isLLBC hΩ hloan
    obtain ⟨h_bor', hborNotAbs, hdec_bor, hbor'⟩ := lookup_translateHole_of_isLLBC hΩ hbor
    have hv_isLLBC : v.isLLBC = Bool.true := by
      have := lookup_isLLBC_aux hΩ hbor
      simpa [LeanDev.LLBC.Val.isLLBC] using this
    have hnotInBor' : h_bor'.insideBorrowedValue = Bool.false := by
      rw [← decompileHole_insideBorrowedValue_of_not_insideAbs hborNotAbs, hdec_bor, hnotInBor]
    have hvalid' : (compileVal v).canEndMutBor = Bool.true := by
      simpa [compileVal_canEndMutBor_of_isLLBC hv_isLLBC] using hvalid
    have hupd₁' : (compileState Ω₀).update h_bor' .bot = some (compileState Ω₁) := by
      have := compileState_update_decompileHole (Ω := Ω₀) hborNotAbs .bot
      simpa [hdec_bor, compileVal, compileTy, hupd₁] using this
    have hΩ₁ := update_isLLBC_aux hΩ rfl hupd₁
    have hupd₂' : (compileState Ω₁).update h_loan' (compileVal v) = some (compileState Ω') := by
      have := compileState_update_decompileHole (Ω := Ω₁) hloanNotAbs v
      simpa [hdec_loan, hupd₂] using this
    have hΩ' := update_isLLBC_aux hΩ₁ hv_isLLBC hupd₂
    have hsize' : (compileVal v).sizeof = (compileTy τ).sizeof := by
      simpa [compileVal_sizeof_of_isLLBC hv_isLLBC] using hsize
    exact ⟨hΩ', .endMutBorrow hloan' hbor' hnotInBor' hborNotAbs hvalid' hupd₁' hupd₂' hsize'
      (by rw [hloanNotAbs]; intro h; contradiction)⟩
  | @endSharedReservedBorrow Ω₀ Ω' h h_loan ℓ v v' _ hlook hv hnotInBor hloan hupd =>
    obtain ⟨h', hnotInAbs, hdec, hlook'⟩ := lookup_translateHole_of_isLLBC hΩ hlook
    obtain ⟨h_loan', _, _, hloan'⟩ := lookup_translateHole_of_isLLBC hΩ hloan
    have hv' : compileVal v = .borrowShr ℓ ∨ compileVal v = .borrowRes ℓ := by
      rcases hv with rfl | rfl <;> simp [compileVal]
    have hnotInBor' : h'.insideBorrowedValue = Bool.false := by
      rw [← decompileHole_insideBorrowedValue_of_not_insideAbs hnotInAbs, hdec, hnotInBor]
    have hupd' : (compileState Ω₀).update h' .bot = some (compileState Ω') := by
      have := compileState_update_decompileHole (Ω := Ω₀) hnotInAbs .bot
      simpa [hdec, compileVal, compileTy, hupd] using this
    have hΩ' := update_isLLBC_aux hΩ rfl hupd
    exact ⟨hΩ', .endSharedReservedBorrow hlook' hv' hnotInBor' hnotInAbs hloan' hupd'⟩
  | @endSharedLoan Ω₀ Ω' h ℓ v _ hlook hnoBor _ hupd =>
    obtain ⟨h', hnotInAbs, hdec, hlook'⟩ := lookup_translateHole_of_isLLBC hΩ hlook
    have hv_isLLBC : v.isLLBC = Bool.true := by
      have := lookup_isLLBC_aux hΩ hlook
      simpa [LeanDev.LLBC.Val.isLLBC] using this
    have hnoBor' := mt (compileState_containsBorrowShrRes_iff_of_isLLBC hΩ ℓ).mp hnoBor
    have hupd' : (compileState Ω₀).update h' (compileVal v) = some (compileState Ω') := by
      have := compileState_update_decompileHole (Ω := Ω₀) hnotInAbs v
      simpa [hdec, hupd] using this
    have hΩ' := update_isLLBC_aux hΩ hv_isLLBC hupd
    exact ⟨hΩ', .endSharedLoan hlook' hnoBor' hupd'⟩
  | @activateReserved Ω₀ Ω₁ Ω₂ Ω₃ Ω' h_loan h_bor ℓ τ v _ hloan hbor hvalid hnotInShr hclear₁ hclear₂ hnoLoan hupd₁ hupd₂ hsize =>
    obtain ⟨h_loan', hloanNotAbs, hdec_loan, hloan'⟩ := lookup_translateHole_of_isLLBC hΩ hloan
    obtain ⟨h_bor', hborNotAbs, hdec_bor, hbor'⟩ := lookup_translateHole_of_isLLBC hΩ hbor
    have hv_isLLBC : v.isLLBC = Bool.true := by
      have := lookup_isLLBC_aux hΩ hloan
      simpa [LeanDev.LLBC.Val.isLLBC] using this
    have hvalid' : (compileVal v).canEndMutBor = Bool.true := by
      simpa [compileVal_canEndMutBor_of_isLLBC hv_isLLBC] using hvalid
    have hnotInShr' : h_loan'.insideSharedValue = Bool.false := by
      rw [← decompileHole_insideSharedValue_of_not_insideAbs hloanNotAbs, hdec_loan, hnotInShr]
    have hclear₁' : (compileState Ω₀).update h_bor' .bot = some (compileState Ω₁) := by
      have := compileState_update_decompileHole (Ω := Ω₀) hborNotAbs .bot
      simpa [hdec_bor, compileVal, compileTy, hclear₁] using this
    have hΩ₁ := update_isLLBC_aux hΩ rfl hclear₁
    have hclear₂' : (compileState Ω₁).update h_loan' (compileVal v) = some (compileState Ω₂) := by
      have := compileState_update_decompileHole (Ω := Ω₁) hloanNotAbs v
      simpa [hdec_loan, hclear₂] using this
    have hΩ₂ := update_isLLBC_aux hΩ₁ hv_isLLBC hclear₂
    have hnoLoan' := (compileState_freshLoan_iff_of_isLLBC hΩ₂ ℓ).mpr hnoLoan
    have hupd₁' : (compileState Ω₀).update h_bor' (.borrowMut ℓ (compileVal v)) = some (compileState Ω₃) := by
      have := compileState_update_decompileHole (Ω := Ω₀) hborNotAbs (.borrowMut ℓ v)
      simpa [hdec_bor, compileVal, hupd₁] using this
    have hΩ₃ := update_isLLBC_aux hΩ (by simp [LeanDev.LLBC.Val.isLLBC, hv_isLLBC]) hupd₁
    have hupd₂' : (compileState Ω₃).update h_loan' (.loanMut ℓ (compileTy τ)) = some (compileState Ω') := by
      have := compileState_update_decompileHole (Ω := Ω₃) hloanNotAbs (.loanMut ℓ τ)
      simpa [hdec_loan, compileVal, hupd₂] using this
    have hΩ' := update_isLLBC_aux hΩ₃ rfl hupd₂
    have hsize' : (compileVal v).sizeof = (compileTy τ).sizeof := by
      simpa [compileVal_sizeof_of_isLLBC hv_isLLBC] using hsize
    exact ⟨hΩ', .activateReserved hloan' hbor' hloanNotAbs hborNotAbs hvalid' hnotInShr'
      hclear₁' hclear₂' hnoLoan' hupd₁' hupd₂' hsize'⟩
  | endPointer hm | endLoc hm | sharedLoanToLoc hm => simp at hm
  | seq _ _ ih₁ ih₂ =>
    obtain ⟨hΩ₁, hr₁⟩ := ih₁ hΩ
    obtain ⟨hΩ₂, hr₂⟩ := ih₂ hΩ₁
    exact ⟨hΩ₂, .seq hr₁ hr₂⟩
  | none _ =>
    exact ⟨hΩ, .none _⟩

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
  | nil _ =>
    subst hS
    exact ⟨Ω, hΩ, rfl, .nil Ω⟩
  | @cons _ _ x τ xs hfresh hrest ih =>
    subst hS
    have hfresh_llbc : Ω (.var x) = none := by
      simpa [compileState_apply, decompileIdent] using hfresh
    have hset : (compileState Ω).set (.var x) (.bot τ) = compileState (Ω.set (.var x) (.bot (decompileTy τ))) := by
      simp [compileIdent, compileVal]
    have hΩ₁ : (Ω.set (.var x) (.bot (decompileTy τ))).isLLBC :=
      set_isLLBC_aux hΩ (.var x) rfl
    obtain ⟨Ω', hΩ', rfl, hrest_llbc⟩ := ih hΩ₁ hset.symm
    exact ⟨Ω', hΩ', rfl, .cons hfresh_llbc hrest_llbc⟩

theorem InitVars.of_llbc {Ω Ω' : LeanDev.LLBC.State} {xs : List (Var × LeanDev.LLBC.Ty)}
    (hΩ : Ω.isLLBC) (hinit : LeanDev.LLBC.InitVars Ω xs Ω') :
    Ω'.isLLBC ∧ InitVars (compileState Ω) (xs.map compileVarTy) (compileState Ω') := by
  induction hinit with
  | nil _ =>
    exact ⟨hΩ, .nil _⟩
  | @cons Ω₀ _ x τ xs hfresh _ ih =>
    have hfresh' : (compileState Ω₀) (.var x) = none := by
      simp [compileState_apply, decompileIdent, hfresh]
    have hΩ₁ : (Ω₀.set (.var x) (.bot τ)).isLLBC :=
      set_isLLBC_aux hΩ (.var x) rfl
    obtain ⟨hΩ', hrest'⟩ := ih hΩ₁
    simp only [compileState_set, compileIdent, compileVal] at hrest'
    exact ⟨hΩ', .cons hfresh' hrest'⟩

theorem PassArgs.to_llbc {Ω : LeanDev.LLBC.State} {Ω_s' : State} {xs : List (Var × Ty)} {ops : List Operand}
    (hΩ : Ω.isLLBC) (hargs : PassArgs .llbc (compileState Ω) xs ops Ω_s') :
    ∃ Ω', Ω'.isLLBC ∧ Ω_s' = compileState Ω' ∧
      LeanDev.LLBC.PassArgs .llbc Ω (xs.map decompileVarTy) (ops.map decompileOperand) Ω' := by
  generalize hS : compileState Ω = S at hargs
  induction hargs generalizing Ω with
  | nil _ =>
    subst hS
    exact ⟨Ω, hΩ, rfl, .nil Ω⟩
  | @cons _ S₁ S₂ x τ xs op ops v hop hfresh _ hsize ih =>
    subst hS
    obtain ⟨v_llbc, Ω₁, hv_isLLBC, hΩ₁, rfl, rfl, hop_llbc⟩ := hop.to_llbc hΩ
    have hfresh_llbc : Ω₁ (.var x) = none := by
      simpa [compileState_apply, decompileIdent] using hfresh
    have hΩ₁_set : (Ω₁.set (.var x) v_llbc).isLLBC :=
      set_isLLBC_aux hΩ₁ (.var x) hv_isLLBC
    have hset_eq : (compileState Ω₁).set (.var x) (compileVal v_llbc) =
        compileState (Ω₁.set (.var x) v_llbc) := by
      simp [compileIdent]
    obtain ⟨Ω₂, hΩ₂, rfl, hrest_llbc⟩ := ih hΩ₁_set hset_eq.symm
    have hsize_llbc : v_llbc.sizeof = (decompileTy τ).sizeof := by
      simpa [compileVal_sizeof_of_isLLBC hv_isLLBC] using hsize
    exact ⟨Ω₂, hΩ₂, rfl, .cons hop_llbc hfresh_llbc hrest_llbc hsize_llbc⟩

theorem PassArgs.of_llbc {Ω Ω' : LeanDev.LLBC.State} {xs : List (Var × LeanDev.LLBC.Ty)} {ops : List LeanDev.LLBC.Operand}
    (hΩ : Ω.isLLBC) (hargs : LeanDev.LLBC.PassArgs .llbc Ω xs ops Ω') :
    Ω'.isLLBC ∧ PassArgs .llbc (compileState Ω) (xs.map compileVarTy) (ops.map compileOperand) (compileState Ω') := by
  induction hargs with
  | nil _ =>
    exact ⟨hΩ, .nil _⟩
  | @cons Ω₀ Ω₁ Ω₂ x τ xs op ops v hop hfresh _ hsize ih =>
    obtain ⟨hv, hΩ₁, hop'⟩ := EvalOp.of_llbc hΩ hop
    have hfresh' : (compileState Ω₁) (.var x) = none := by
      simp [compileState_apply, decompileIdent, hfresh]
    have hΩ₁_set : (Ω₁.set (.var x) v).isLLBC :=
      set_isLLBC_aux hΩ₁ (.var x) hv
    obtain ⟨hΩ₂, hrest'⟩ := ih hΩ₁_set
    simp only [compileState_set, compileIdent] at hrest'
    have hsize' : (compileVal v).sizeof = (compileTy τ).sizeof := by
      simpa [compileVal_sizeof_of_isLLBC hv] using hsize
    exact ⟨hΩ₂, .cons hop' hfresh' hrest' hsize'⟩

theorem DropVars.to_llbc {Ω : LeanDev.LLBC.State} {Ω_s' : State} {xs : List (Var × Ty)}
    (hΩ : Ω.isLLBC) (hdrop : DropVars .llbc (compileState Ω) xs Ω_s') :
    ∃ Ω', Ω'.isLLBC ∧ Ω_s' = compileState Ω' ∧ LeanDev.LLBC.DropVars .llbc Ω (xs.map decompileVarTy) Ω' := by
  generalize hS : compileState Ω = S at hdrop
  induction hdrop generalizing Ω with
  | nil _ =>
    subst hS
    exact ⟨Ω, hΩ, rfl, .nil Ω⟩
  | @cons _ S₁ S₂ x τ xs h v_p u hres hlook hoverwrite hupd hfresh _ hsize_p ih =>
    subst hS
    obtain ⟨hnotAbs, hres_llbc⟩ := hres.to_llbc hΩ
    rw [compileState_lookup_decompileHole hnotAbs, Option.map_eq_some_iff] at hlook
    obtain ⟨vp_llbc, hlook_llbc, rfl⟩ := hlook
    have hvp_isLLBC := lookup_isLLBC_aux hΩ hlook_llbc
    have hoverwrite_llbc : vp_llbc.canOverwriteInAssign .llbc = Bool.true := by
      simpa [compileVal_canOverwriteInAssign_of_isLLBC hvp_isLLBC] using hoverwrite
    have hupd_eq := compileState_update_decompileHole (Ω := Ω) hnotAbs (.bot (decompileTy τ))
    simp only [compileVal, compileTy_decompileTy] at hupd_eq
    rw [hupd] at hupd_eq
    obtain ⟨Ω₁, hupd_llbc, rfl⟩ := Option.map_eq_some_iff.mp hupd_eq.symm
    have hΩ₁ := update_isLLBC_aux hΩ rfl hupd_llbc
    have hfresh_llbc : Ω₁ (.unnamed u) = none := by
      simpa [compileState_apply, decompileIdent] using hfresh
    have hΩ₁_erase : ((Ω₁.set (.unnamed u) vp_llbc).erase (.var x)).isLLBC :=
      erase_isLLBC_aux (set_isLLBC_aux hΩ₁ (.unnamed u) hvp_isLLBC) (.var x)
    have herase_eq : ((compileState Ω₁).set (.unnamed u) (compileVal vp_llbc)).erase (.var x) =
        compileState ((Ω₁.set (.unnamed u) vp_llbc).erase (.var x)) := by
      simp [compileIdent]
    obtain ⟨Ω₂, hΩ₂, rfl, hrest_llbc⟩ := ih hΩ₁_erase herase_eq.symm
    have hsize_p_llbc : vp_llbc.sizeof = (decompileTy τ).sizeof := by
      simpa [compileVal_sizeof_of_isLLBC hvp_isLLBC] using hsize_p
    exact ⟨Ω₂, hΩ₂, rfl,
      .cons hres_llbc hlook_llbc hoverwrite_llbc hupd_llbc hfresh_llbc hrest_llbc hsize_p_llbc⟩

theorem DropVars.of_llbc {Ω Ω' : LeanDev.LLBC.State} {xs : List (Var × LeanDev.LLBC.Ty)}
    (hΩ : Ω.isLLBC) (hdrop : LeanDev.LLBC.DropVars .llbc Ω xs Ω') :
    Ω'.isLLBC ∧ DropVars .llbc (compileState Ω) (xs.map compileVarTy) (compileState Ω') := by
  induction hdrop with
  | nil _ =>
    exact ⟨hΩ, .nil _⟩
  | @cons Ω₀ Ω₁ Ω₂ x τ xs h v_p u hres hlook hoverwrite hupd hfresh _ hsize_p ih =>
    obtain ⟨h', hnotAbs, hdec, hres'⟩ := ResolvePlace.of_llbc hΩ hres
    subst hdec
    have hlook' : (compileState Ω₀).lookup h' = some (compileVal v_p) := by
      rw [compileState_lookup_decompileHole hnotAbs, hlook]; rfl
    have hvp := lookup_isLLBC_aux hΩ hlook
    have hoverwrite' : (compileVal v_p).canOverwriteInAssign = Bool.true := by
      simpa [compileVal_canOverwriteInAssign_of_isLLBC hvp] using hoverwrite
    have hupd' : (compileState Ω₀).update h' (.bot (compileTy τ)) = some (compileState Ω₁) := by
      have := compileState_update_decompileHole (Ω := Ω₀) hnotAbs (.bot τ)
      simpa [compileVal, hupd] using this
    have hΩ₁ := update_isLLBC_aux hΩ rfl hupd
    have hfresh' : (compileState Ω₁) (.unnamed u) = none := by
      simp [compileState_apply, decompileIdent, hfresh]
    have hΩ₁_erase : ((Ω₁.set (.unnamed u) v_p).erase (.var x)).isLLBC :=
      erase_isLLBC_aux (set_isLLBC_aux hΩ₁ (.unnamed u) hvp) (.var x)
    obtain ⟨hΩ₂, hrest'⟩ := ih hΩ₁_erase
    simp only [compileState_erase, compileState_set, compileIdent] at hrest'
    have hsize_p' : (compileVal v_p).sizeof = (compileTy τ).sizeof := by
      simpa [compileVal_sizeof_of_isLLBC hvp] using hsize_p
    exact ⟨hΩ₂, .cons hres' hlook' hoverwrite' hupd' hfresh' hrest' hsize_p'⟩

theorem PopReturn.to_llbc {Ω : LeanDev.LLBC.State} {Ω_s' : State} {retVar : Var} {retTy : Ty} {dest : Place}
    (hΩ : Ω.isLLBC) (hpop : PopReturn .llbc (compileState Ω) retVar retTy dest Ω_s') :
    ∃ Ω', Ω'.isLLBC ∧ Ω_s' = compileState Ω' ∧
      LeanDev.LLBC.PopReturn .llbc Ω retVar (decompileTy retTy) (decompilePlace dest) Ω' := by
  cases hpop with
  | mk hmove hres hlook hoverwrite hupd hfresh hsize_p hsize_v =>
    rename_i S₁ S₂ h v_ret_s v_p_s u
    obtain ⟨v_ret, Ω₁, hv_ret, hΩ₁, rfl, rfl, hmove_llbc⟩ := hmove.to_llbc hΩ
    have herase_eq : (compileState Ω₁).erase (.var retVar) = compileState (Ω₁.erase (.var retVar)) := by
      simp [compileIdent]
    rw [herase_eq] at hres hlook hupd
    have hΩ₁_erase : (Ω₁.erase (.var retVar)).isLLBC := erase_isLLBC_aux hΩ₁ (.var retVar)
    obtain ⟨hnotAbs, hres_llbc⟩ := hres.to_llbc hΩ₁_erase
    rw [compileState_lookup_decompileHole hnotAbs, Option.map_eq_some_iff] at hlook
    obtain ⟨vp_llbc, hlook_llbc, rfl⟩ := hlook
    have hvp_isLLBC := lookup_isLLBC_aux hΩ₁_erase hlook_llbc
    have hoverwrite_llbc : vp_llbc.canOverwriteInAssign .llbc = Bool.true := by
      simpa [compileVal_canOverwriteInAssign_of_isLLBC hvp_isLLBC] using hoverwrite
    have hupd_eq := compileState_update_decompileHole (Ω := Ω₁.erase (.var retVar)) hnotAbs v_ret
    rw [hupd] at hupd_eq
    obtain ⟨Ω₂, hupd_llbc, rfl⟩ := Option.map_eq_some_iff.mp hupd_eq.symm
    have hΩ₂ := update_isLLBC_aux hΩ₁_erase hv_ret hupd_llbc
    have hfresh_llbc : Ω₂ (.unnamed u) = none := by
      simpa [compileState_apply, decompileIdent] using hfresh
    have hΩ₂_set : (Ω₂.set (.unnamed u) vp_llbc).isLLBC :=
      set_isLLBC_aux hΩ₂ (.unnamed u) hvp_isLLBC
    have hsize_p_llbc : vp_llbc.sizeof = (decompilePlace dest).ty.sizeof := by
      simpa [compileVal_sizeof_of_isLLBC hvp_isLLBC] using hsize_p
    have hsize_v_llbc : v_ret.sizeof = (decompilePlace dest).ty.sizeof := by
      simpa [compileVal_sizeof_of_isLLBC hv_ret] using hsize_v
    refine ⟨Ω₂.set (.unnamed u) vp_llbc, hΩ₂_set, by simp [compileIdent], ?_⟩
    exact ⟨hmove_llbc, hres_llbc, hlook_llbc, hoverwrite_llbc, hupd_llbc, hfresh_llbc, hsize_p_llbc, hsize_v_llbc⟩

theorem PopReturn.of_llbc {Ω Ω' : LeanDev.LLBC.State} {retVar : Var} {retTy : LeanDev.LLBC.Ty} {dest : LeanDev.LLBC.Place}
    (hΩ : Ω.isLLBC) (hpop : LeanDev.LLBC.PopReturn .llbc Ω retVar retTy dest Ω') :
    Ω'.isLLBC ∧ PopReturn .llbc (compileState Ω) retVar (compileTy retTy) (compilePlace dest) (compileState Ω') := by
  cases hpop with
  | mk hmove hres hlook hoverwrite hupd hfresh hsize_p hsize_v =>
    rename_i Ω₁ Ω₂ h v_ret v_p u
    obtain ⟨hv_ret, hΩ₁, hmove'⟩ := EvalOp.of_llbc hΩ hmove
    have hΩ₁_erase : (Ω₁.erase (.var retVar)).isLLBC := erase_isLLBC_aux hΩ₁ (.var retVar)
    obtain ⟨h', hnotAbs, hdec, hres'⟩ := ResolvePlace.of_llbc hΩ₁_erase hres
    subst hdec
    have hlook' : (compileState (Ω₁.erase (.var retVar))).lookup h' = some (compileVal v_p) := by
      rw [compileState_lookup_decompileHole hnotAbs, hlook]; rfl
    have hvp := lookup_isLLBC_aux hΩ₁_erase hlook
    have hoverwrite' : (compileVal v_p).canOverwriteInAssign = Bool.true := by
      simpa [compileVal_canOverwriteInAssign_of_isLLBC hvp] using hoverwrite
    have hupd' : (compileState (Ω₁.erase (.var retVar))).update h' (compileVal v_ret) = some (compileState Ω₂) := by
      have := compileState_update_decompileHole (Ω := Ω₁.erase (.var retVar)) hnotAbs v_ret
      simpa [hupd] using this
    have hΩ₂ := update_isLLBC_aux hΩ₁_erase hv_ret hupd
    have hfresh' : (compileState Ω₂) (.unnamed u) = none := by
      simp [compileState_apply, decompileIdent, hfresh]
    have hΩ₂_set := set_isLLBC_aux hΩ₂ (.unnamed u) hvp
    have hsize_p' : (compileVal v_p).sizeof = (compilePlace dest).ty.sizeof := by
      simpa [compileVal_sizeof_of_isLLBC hvp] using hsize_p
    have hsize_v' : (compileVal v_ret).sizeof = (compilePlace dest).ty.sizeof := by
      simpa [compileVal_sizeof_of_isLLBC hv_ret] using hsize_v
    simp only [compileState_erase, compileIdent] at hres' hlook' hupd'
    refine ⟨hΩ₂_set, ?_⟩
    simpa [compileState_set, compileIdent] using
      PopReturn.mk hmove' hres' hlook' hoverwrite' hupd' hfresh' hsize_p' hsize_v'

theorem StepEvalStmt.to_llbc {prog : Prog} {n : Nat} {Ω : LeanDev.LLBC.State} {s : Stmt} {res_s : StepResult}
    (hΩ : Ω.isLLBC) (heval : StepEvalStmt .llbc prog n (compileState Ω) s res_s) :
    ∃ res, (∀ r Ω', res = .done r Ω' → Ω'.isLLBC) ∧
      res_s = compileStepResult res ∧
      LeanDev.LLBC.StepEvalStmt .llbc (decompileProg prog) n Ω (decompileStmt s) res := by
  generalize hS : compileState Ω = S at heval
  induction heval generalizing Ω with
  | zero _ s₀ =>
    subst hS
    exact ⟨.div, (by intro _ _ h; cases h), rfl, .zero Ω (decompileStmt s₀)⟩
  | reorg hreorg _ ih =>
    subst hS
    obtain ⟨Ω₁, hΩ₁, rfl, hreorg_llbc⟩ := hreorg.to_llbc hΩ
    obtain ⟨res, hdone, rfl, heval_llbc⟩ := ih hΩ₁ rfl
    exact ⟨res, hdone, rfl, .reorg hreorg_llbc heval_llbc⟩
  | skip k _ =>
    subst hS
    exact ⟨.done .unit Ω, (by intro _ _ h; cases h; exact hΩ), rfl, .skip k Ω⟩
  | seqUnit _ _ ih₀ ih₁ =>
    subst hS
    obtain ⟨res₀, hdone₀, hres₀_eq, heval₀_llbc⟩ := ih₀ hΩ rfl
    cases res₀ with
    | div => simp [compileStepResult] at hres₀_eq
    | done r₀ Ω₁ =>
      simp [compileStepResult] at hres₀_eq
      rcases hres₀_eq with ⟨hr₀, rfl⟩
      cases r₀ <;> simp [compileOutcome] at hr₀
      have hΩ₁ := hdone₀ .unit Ω₁ rfl
      obtain ⟨res₁, hdone₁, rfl, heval₁_llbc⟩ := ih₁ hΩ₁ rfl
      exact ⟨res₁, hdone₁, rfl, .seqUnit heval₀_llbc heval₁_llbc⟩
  | seqPropagate hr _ ih₀ =>
    subst hS
    obtain ⟨res₀, hdone₀, hres₀_eq, heval₀_llbc⟩ := ih₀ hΩ rfl
    cases res₀ with
    | div => simp [compileStepResult] at hres₀_eq
    | done r₀ Ω₁ =>
      simp [compileStepResult] at hres₀_eq
      rcases hres₀_eq with ⟨rfl, rfl⟩
      have hr₀ : r₀ ≠ .unit := by
        intro hEq; subst hEq; exact hr rfl
      exact ⟨.done r₀ Ω₁, hdone₀, rfl, .seqPropagate hr₀ heval₀_llbc⟩
  | seqDiv _ ih₀ =>
    subst hS
    obtain ⟨res₀, _, hres₀_eq, heval₀_llbc⟩ := ih₀ hΩ rfl
    cases res₀ <;> simp [compileStepResult] at hres₀_eq
    exact ⟨.div, (by intro _ _ h; cases h), rfl, .seqDiv heval₀_llbc⟩
  | ifTrue hcond _ ih =>
    subst hS
    obtain ⟨v, Ω', hv, hΩ', hv_eq, rfl, hcond_llbc⟩ := hcond.to_llbc hΩ
    cases v <;> simp [compileVal] at hv_eq
    rename_i l; cases l <;> simp [compileLit] at hv_eq
    subst hv_eq
    obtain ⟨res, hdone, rfl, heval_llbc⟩ := ih hΩ' rfl
    exact ⟨res, hdone, rfl, .ifTrue hcond_llbc heval_llbc⟩
  | ifFalse hcond _ ih =>
    subst hS
    obtain ⟨v, Ω', hv, hΩ', hv_eq, rfl, hcond_llbc⟩ := hcond.to_llbc hΩ
    cases v <;> simp [compileVal] at hv_eq
    rename_i l; cases l <;> simp [compileLit] at hv_eq
    subst hv_eq
    obtain ⟨res, hdone, rfl, heval_llbc⟩ := ih hΩ' rfl
    exact ⟨res, hdone, rfl, .ifFalse hcond_llbc heval_llbc⟩
  | matchSum hread hbranch _ ih =>
    subst hS
    obtain ⟨v₀, hv₀, rfl, hread_llbc⟩ := hread.to_llbc hΩ
    obtain ⟨res, hdone, rfl, heval_llbc⟩ := ih hΩ rfl
    rcases hbranch with ⟨v', τ₁, hstrip, rfl⟩ | ⟨v', τ₀, hstrip, rfl⟩
    · rw [compileVal_stripLoans_of_isLLBC hv₀] at hstrip
      cases hstrip_eq : v₀.stripLoansAndLocs <;> rw [hstrip_eq] at hstrip <;> simp [compileVal] at hstrip
      exact ⟨res, hdone, rfl, .matchSum hread_llbc (Or.inl ⟨_, _, hstrip_eq, rfl⟩) heval_llbc⟩
    · rw [compileVal_stripLoans_of_isLLBC hv₀] at hstrip
      cases hstrip_eq : v₀.stripLoansAndLocs <;> rw [hstrip_eq] at hstrip <;> simp [compileVal] at hstrip
      exact ⟨res, hdone, rfl, .matchSum hread_llbc (Or.inr ⟨_, _, hstrip_eq, rfl⟩) heval_llbc⟩
  | output hread hcopy =>
    subst hS
    obtain ⟨v₀, hv₀, rfl, hread_llbc⟩ := hread.to_llbc hΩ
    obtain ⟨_, _, hcopy_llbc⟩ := hcopy.to_llbc
    rw [decompileVal_compileVal_of_isLLBC hv₀] at hcopy_llbc
    exact ⟨.done .unit Ω, (by intro _ _ h; cases h; exact hΩ), rfl, .output hread_llbc hcopy_llbc⟩
  | @assign _ _ S' S'' p rv h v v_p u hrv hres hlook hoverwrite hupd hfresh hsize_p hsize_v =>
    subst hS
    obtain ⟨v_llbc, Ω', hv_isLLBC, hΩ', rfl, rfl, hrv_llbc⟩ := hrv.to_llbc hΩ
    obtain ⟨hnotAbs, hres_llbc⟩ := hres.to_llbc hΩ'
    rw [compileState_lookup_decompileHole hnotAbs, Option.map_eq_some_iff] at hlook
    obtain ⟨vp_llbc, hlook_llbc, rfl⟩ := hlook
    have hvp_isLLBC := lookup_isLLBC_aux hΩ' hlook_llbc
    have hoverwrite_llbc : vp_llbc.canOverwriteInAssign .llbc = Bool.true := by
      simpa [compileVal_canOverwriteInAssign_of_isLLBC hvp_isLLBC] using hoverwrite
    have hupd_eq := compileState_update_decompileHole (Ω := Ω') hnotAbs v_llbc
    rw [hupd] at hupd_eq
    obtain ⟨Ω'', hupd_llbc, rfl⟩ := Option.map_eq_some_iff.mp hupd_eq.symm
    have hΩ'' := update_isLLBC_aux hΩ' hv_isLLBC hupd_llbc
    have hfresh_llbc : Ω'' (.unnamed u) = none := by
      simpa [compileState_apply, decompileIdent] using hfresh
    have hΩ''_set := set_isLLBC_aux hΩ'' (.unnamed u) hvp_isLLBC
    have hsize_p_llbc : vp_llbc.sizeof = (decompilePlace p).ty.sizeof := by
      simpa [compileVal_sizeof_of_isLLBC hvp_isLLBC] using hsize_p
    have hsize_v_llbc : v_llbc.sizeof = (decompilePlace p).ty.sizeof := by
      simpa [compileVal_sizeof_of_isLLBC hv_isLLBC] using hsize_v
    refine ⟨.done .unit (Ω''.set (.unnamed u) vp_llbc), (by intro _ _ h; cases h; exact hΩ''_set),
      by simp [compileStepResult, compileOutcome, compileIdent], ?_⟩
    exact .assign hrv_llbc hres_llbc hlook_llbc hoverwrite_llbc hupd_llbc hfresh_llbc hsize_p_llbc hsize_v_llbc
  | ret k _ =>
    subst hS
    exact ⟨.done .ret Ω, (by intro _ _ h; cases h; exact hΩ), rfl, .ret k Ω⟩
  | panic k _ =>
    subst hS
    exact ⟨.done .panic Ω, (by intro _ _ h; cases h; exact hΩ), rfl, .panic k Ω⟩
  | brk k _ i =>
    subst hS
    exact ⟨.done (.brk i) Ω, (by intro _ _ h; cases h; exact hΩ), rfl, .brk k Ω i⟩
  | cont k _ i =>
    subst hS
    exact ⟨.done (.cont i) Ω, (by intro _ _ h; cases h; exact hΩ), rfl, .cont k Ω i⟩
  | loopBreakInner _ ih =>
    subst hS
    obtain ⟨res, hdone, hres_eq, heval_llbc⟩ := ih hΩ rfl
    cases res with
    | div => simp [compileStepResult] at hres_eq
    | done r₀ Ω' =>
      simp [compileStepResult] at hres_eq
      rcases hres_eq with ⟨hr, rfl⟩
      cases r₀ <;> simp [compileOutcome] at hr
      subst hr
      exact ⟨.done .unit Ω', (by intro _ _ h; cases h; exact hdone (.brk 0) Ω' rfl), rfl,
        .loopBreakInner heval_llbc⟩
  | loopBreakOuter _ ih =>
    subst hS
    obtain ⟨res, hdone, hres_eq, heval_llbc⟩ := ih hΩ rfl
    cases res with
    | div => simp [compileStepResult] at hres_eq
    | done r₀ Ω' =>
      simp [compileStepResult] at hres_eq
      rcases hres_eq with ⟨hr, rfl⟩
      cases r₀ <;> simp [compileOutcome] at hr
      subst hr
      exact ⟨.done (.brk _) Ω', (by intro _ _ h; cases h; exact hdone (.brk _) Ω' rfl), rfl,
        .loopBreakOuter heval_llbc⟩
  | loopContinueInner _ _ ih₁ ih₂ =>
    subst hS
    obtain ⟨res₁, hdone₁, hres₁_eq, heval₁_llbc⟩ := ih₁ hΩ rfl
    cases res₁ with
    | div => simp [compileStepResult] at hres₁_eq
    | done r₀ Ω' =>
      simp [compileStepResult] at hres₁_eq
      rcases hres₁_eq with ⟨hr, rfl⟩
      cases r₀ <;> simp [compileOutcome] at hr
      subst hr
      have hΩ' := hdone₁ (.cont 0) Ω' rfl
      obtain ⟨res₂, hdone₂, rfl, heval₂_llbc⟩ := ih₂ hΩ' rfl
      exact ⟨res₂, hdone₂, rfl, .loopContinueInner heval₁_llbc heval₂_llbc⟩
  | loopContinueOuter _ ih =>
    subst hS
    obtain ⟨res, hdone, hres_eq, heval_llbc⟩ := ih hΩ rfl
    cases res with
    | div => simp [compileStepResult] at hres_eq
    | done r₀ Ω' =>
      simp [compileStepResult] at hres_eq
      rcases hres_eq with ⟨hr, rfl⟩
      cases r₀ <;> simp [compileOutcome] at hr
      subst hr
      exact ⟨.done (.cont _) Ω', (by intro _ _ h; cases h; exact hdone (.cont _) Ω' rfl), rfl,
        .loopContinueOuter heval_llbc⟩
  | loopPanic _ ih =>
    subst hS
    obtain ⟨res, hdone, hres_eq, heval_llbc⟩ := ih hΩ rfl
    cases res with
    | div => simp [compileStepResult] at hres_eq
    | done r₀ Ω' =>
      simp [compileStepResult] at hres_eq
      rcases hres_eq with ⟨hr, rfl⟩
      cases r₀ <;> simp [compileOutcome] at hr
      exact ⟨.done .panic Ω', (by intro _ _ h; cases h; exact hdone .panic Ω' rfl), rfl,
        .loopPanic heval_llbc⟩
  | loopReturn _ ih =>
    subst hS
    obtain ⟨res, hdone, hres_eq, heval_llbc⟩ := ih hΩ rfl
    cases res with
    | div => simp [compileStepResult] at hres_eq
    | done r₀ Ω' =>
      simp [compileStepResult] at hres_eq
      rcases hres_eq with ⟨hr, rfl⟩
      cases r₀ <;> simp [compileOutcome] at hr
      exact ⟨.done .ret Ω', (by intro _ _ h; cases h; exact hdone .ret Ω' rfl), rfl,
        .loopReturn heval_llbc⟩
  | loopDiv _ ih =>
    subst hS
    obtain ⟨res, _, hres_eq, heval_llbc⟩ := ih hΩ rfl
    cases res <;> simp [compileStepResult] at hres_eq
    exact ⟨.div, (by intro _ _ h; cases h), rfl, .loopDiv heval_llbc⟩
  | callRet hfd hargs hinit _ hdrop hpop ih =>
    subst hS
    have hfd_llbc := (decompileProg_findFun? prog _).trans (congrArg (Option.map decompileFunDecl) hfd)
    obtain ⟨Ω₁, hΩ₁, rfl, hargs_llbc⟩ := hargs.to_llbc hΩ
    obtain ⟨Ω₂, hΩ₂, rfl, hinit_llbc⟩ := hinit.to_llbc hΩ₁
    obtain ⟨res_body, hdone_body, hres_eq, hbody_llbc⟩ := ih hΩ₂ rfl
    cases res_body with
    | div => simp [compileStepResult] at hres_eq
    | done r₀ Ω₃ =>
      simp [compileStepResult] at hres_eq
      rcases hres_eq with ⟨hr, rfl⟩
      cases r₀ <;> simp [compileOutcome] at hr
      have hΩ₃ := hdone_body .ret Ω₃ rfl
      obtain ⟨Ω₄, hΩ₄, rfl, hdrop_llbc⟩ := hdrop.to_llbc hΩ₃
      obtain ⟨Ω₅, hΩ₅, rfl, hpop_llbc⟩ := hpop.to_llbc hΩ₄
      simp only [compileState_freshVarShift, List.map_append, List.map_cons,
        decompileVarTy, decompileFunDecl_shiftVars_params, decompileFunDecl_shiftVars_locals,
        decompileFunDecl_shiftVars_retVar, decompileFunDecl_shiftVars_retTy,
        decompileFunDecl_shiftVars_body] at hargs_llbc hinit_llbc hbody_llbc hdrop_llbc hpop_llbc
      exact ⟨.done .unit Ω₅, (by intro _ _ h; cases h; exact hΩ₅), rfl,
        .callRet hfd_llbc hargs_llbc hinit_llbc hbody_llbc hdrop_llbc hpop_llbc⟩
  | callPanic hfd hargs hinit _ ih =>
    subst hS
    have hfd_llbc := (decompileProg_findFun? prog _).trans (congrArg (Option.map decompileFunDecl) hfd)
    obtain ⟨Ω₁, hΩ₁, rfl, hargs_llbc⟩ := hargs.to_llbc hΩ
    obtain ⟨Ω₂, hΩ₂, rfl, hinit_llbc⟩ := hinit.to_llbc hΩ₁
    obtain ⟨res_body, hdone_body, hres_eq, hbody_llbc⟩ := ih hΩ₂ rfl
    cases res_body with
    | div => simp [compileStepResult] at hres_eq
    | done r₀ Ω₃ =>
      simp [compileStepResult] at hres_eq
      rcases hres_eq with ⟨hr, rfl⟩
      cases r₀ <;> simp [compileOutcome] at hr
      have hΩ₃ := hdone_body .panic Ω₃ rfl
      simp only [compileState_freshVarShift, List.map_cons,
        decompileVarTy, decompileFunDecl_shiftVars_params, decompileFunDecl_shiftVars_locals,
        decompileFunDecl_shiftVars_retVar, decompileFunDecl_shiftVars_retTy,
        decompileFunDecl_shiftVars_body] at hargs_llbc hinit_llbc hbody_llbc
      exact ⟨.done .panic Ω₃, (by intro _ _ h; cases h; exact hΩ₃), rfl,
        .callPanic hfd_llbc hargs_llbc hinit_llbc hbody_llbc⟩
  | callDiv hfd hargs hinit _ ih =>
    subst hS
    have hfd_llbc := (decompileProg_findFun? prog _).trans (congrArg (Option.map decompileFunDecl) hfd)
    obtain ⟨Ω₁, hΩ₁, rfl, hargs_llbc⟩ := hargs.to_llbc hΩ
    obtain ⟨Ω₂, hΩ₂, rfl, hinit_llbc⟩ := hinit.to_llbc hΩ₁
    obtain ⟨res_body, _, hres_eq, hbody_llbc⟩ := ih hΩ₂ rfl
    cases res_body <;> simp [compileStepResult] at hres_eq
    simp only [compileState_freshVarShift, List.map_cons,
      decompileVarTy, decompileFunDecl_shiftVars_params, decompileFunDecl_shiftVars_locals,
      decompileFunDecl_shiftVars_retVar, decompileFunDecl_shiftVars_retTy,
      decompileFunDecl_shiftVars_body] at hargs_llbc hinit_llbc hbody_llbc
    exact ⟨.div, (by intro _ _ h; cases h), rfl,
      .callDiv hfd_llbc hargs_llbc hinit_llbc hbody_llbc⟩

theorem StepEvalStmt.of_llbc {prog : LeanDev.LLBC.Prog} {n : Nat} {Ω : LeanDev.LLBC.State} {s : LeanDev.LLBC.Stmt}
    {res : LeanDev.LLBC.StepResult}
    (hΩ : Ω.isLLBC) (heval : LeanDev.LLBC.StepEvalStmt .llbc prog n Ω s res) :
    (∀ r Ω', res = .done r Ω' → Ω'.isLLBC) ∧
      StepEvalStmt .llbc (compileProg prog) n (compileState Ω) (compileStmt s) (compileStepResult res) := by
  induction heval with
  | zero Ω₀ s₀ =>
    exact ⟨(by intro _ _ h; cases h), .zero (compileState Ω₀) (compileStmt s₀)⟩
  | reorg hreorg _ ih =>
    obtain ⟨hΩ₁, hreorg'⟩ := Reorg.of_llbc hΩ hreorg
    obtain ⟨hdone, heval'⟩ := ih hΩ₁
    exact ⟨hdone, .reorg hreorg' heval'⟩
  | skip k Ω₀ =>
    exact ⟨(by intro _ _ h; cases h; exact hΩ), .skip k (compileState Ω₀)⟩
  | seqUnit _ _ ih₀ ih₁ =>
    obtain ⟨hdone₀, heval₀'⟩ := ih₀ hΩ
    have hΩ₁ := hdone₀ .unit _ rfl
    obtain ⟨hdone₁, heval₁'⟩ := ih₁ hΩ₁
    exact ⟨hdone₁, .seqUnit heval₀' heval₁'⟩
  | @seqPropagate k Ω₀ Ω₁ s₀ s₁ r hr _ ih₀ =>
    obtain ⟨hdone₀, heval₀'⟩ := ih₀ hΩ
    have hr' : compileOutcome r ≠ .unit := by
      intro hEq
      apply hr
      cases r <;> simp [compileOutcome] at hEq <;> rfl
    exact ⟨hdone₀, .seqPropagate hr' heval₀'⟩
  | seqDiv _ ih₀ =>
    obtain ⟨_, heval₀'⟩ := ih₀ hΩ
    exact ⟨(by intro _ _ h; cases h), .seqDiv heval₀'⟩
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
    · refine ⟨hdone, .matchSum hread' (Or.inl ⟨compileVal v', compileTy τ₁, ?_, rfl⟩) heval'⟩
      rw [compileVal_stripLoans_of_isLLBC hv, hstrip]; rfl
    · refine ⟨hdone, .matchSum hread' (Or.inr ⟨compileVal v', compileTy τ₀, ?_, rfl⟩) heval'⟩
      rw [compileVal_stripLoans_of_isLLBC hv, hstrip]; rfl
  | output hread hcopy =>
    obtain ⟨hv, hread'⟩ := ReadPlace.of_llbc hΩ hread
    obtain ⟨_, hcopy'⟩ := CopyVal.of_llbc hv hcopy
    exact ⟨(by intro _ _ h; cases h; exact hΩ), .output hread' hcopy'⟩
  | @assign _ Ω₀ Ω' Ω'' p rv h v v_p u hrv hres hlook hoverwrite hupd hfresh hsize_p hsize_v =>
    obtain ⟨hv, hΩ', hrv'⟩ := EvalRval.of_llbc hΩ hrv
    obtain ⟨h', hnotAbs, hdec, hres'⟩ := ResolvePlace.of_llbc hΩ' hres
    subst hdec
    have hlook' : (compileState Ω').lookup h' = some (compileVal v_p) := by
      rw [compileState_lookup_decompileHole hnotAbs, hlook]; rfl
    have hvp := lookup_isLLBC_aux hΩ' hlook
    have hoverwrite' : (compileVal v_p).canOverwriteInAssign = Bool.true := by
      simpa [compileVal_canOverwriteInAssign_of_isLLBC hvp] using hoverwrite
    have hupd' : (compileState Ω').update h' (compileVal v) = some (compileState Ω'') := by
      have := compileState_update_decompileHole (Ω := Ω') hnotAbs v
      simpa [hupd] using this
    have hΩ'' := update_isLLBC_aux hΩ' hv hupd
    have hfresh' : (compileState Ω'') (.unnamed u) = none := by
      simp [compileState_apply, decompileIdent, hfresh]
    have hΩ''_set := set_isLLBC_aux hΩ'' (.unnamed u) hvp
    have hsize_p' : (compileVal v_p).sizeof = (compilePlace p).ty.sizeof := by
      simpa [compileVal_sizeof_of_isLLBC hvp] using hsize_p
    have hsize_v' : (compileVal v).sizeof = (compilePlace p).ty.sizeof := by
      simpa [compileVal_sizeof_of_isLLBC hv] using hsize_v
    refine ⟨(by intro _ _ h; cases h; exact hΩ''_set), ?_⟩
    simpa [compileStepResult, compileOutcome, compileStmt, compileState_set, compileIdent] using
      StepEvalStmt.assign hrv' hres' hlook' hoverwrite' hupd' hfresh' hsize_p' hsize_v'
  | ret k Ω₀ =>
    exact ⟨(by intro _ _ h; cases h; exact hΩ), .ret k (compileState Ω₀)⟩
  | panic k Ω₀ =>
    exact ⟨(by intro _ _ h; cases h; exact hΩ), .panic k (compileState Ω₀)⟩
  | brk k Ω₀ i =>
    exact ⟨(by intro _ _ h; cases h; exact hΩ), .brk k (compileState Ω₀) i⟩
  | cont k Ω₀ i =>
    exact ⟨(by intro _ _ h; cases h; exact hΩ), .cont k (compileState Ω₀) i⟩
  | loopBreakInner _ ih =>
    obtain ⟨hdone, heval'⟩ := ih hΩ
    exact ⟨(by intro _ _ h; cases h; exact hdone (.brk 0) _ rfl), .loopBreakInner heval'⟩
  | loopBreakOuter _ ih =>
    obtain ⟨hdone, heval'⟩ := ih hΩ
    exact ⟨(by intro _ _ h; cases h; exact hdone (.brk _) _ rfl), .loopBreakOuter heval'⟩
  | loopContinueInner _ _ ih₁ ih₂ =>
    obtain ⟨hdone₁, heval₁'⟩ := ih₁ hΩ
    have hΩ' := hdone₁ (.cont 0) _ rfl
    obtain ⟨hdone₂, heval₂'⟩ := ih₂ hΩ'
    exact ⟨hdone₂, .loopContinueInner heval₁' heval₂'⟩
  | loopContinueOuter _ ih =>
    obtain ⟨hdone, heval'⟩ := ih hΩ
    exact ⟨(by intro _ _ h; cases h; exact hdone (.cont _) _ rfl), .loopContinueOuter heval'⟩
  | loopPanic _ ih =>
    obtain ⟨hdone, heval'⟩ := ih hΩ
    exact ⟨(by intro _ _ h; cases h; exact hdone .panic _ rfl), .loopPanic heval'⟩
  | loopReturn _ ih =>
    obtain ⟨hdone, heval'⟩ := ih hΩ
    exact ⟨(by intro _ _ h; cases h; exact hdone .ret _ rfl), .loopReturn heval'⟩
  | loopDiv _ ih =>
    obtain ⟨_, heval'⟩ := ih hΩ
    exact ⟨(by intro _ _ h; cases h), .loopDiv heval'⟩
  | callRet hfd hargs hinit _ hdrop hpop ih =>
    have hfd' := (compileProg_findFun? prog _).trans (congrArg (Option.map compileFunDecl) hfd)
    obtain ⟨hΩ₁, hargs'⟩ := PassArgs.of_llbc hΩ hargs
    obtain ⟨hΩ₂, hinit'⟩ := InitVars.of_llbc hΩ₁ hinit
    obtain ⟨hdone_body, hbody'⟩ := ih hΩ₂
    have hΩ₃ := hdone_body .ret _ rfl
    obtain ⟨hΩ₄, hdrop'⟩ := DropVars.of_llbc hΩ₃ hdrop
    obtain ⟨hΩ₅, hpop'⟩ := PopReturn.of_llbc hΩ₄ hpop
    simp only [← compileState_freshVarShift, List.map_append, List.map_cons,
      compileVarTy, compileFunDecl_shiftVars_params, compileFunDecl_shiftVars_locals,
      compileFunDecl_shiftVars_retVar, compileFunDecl_shiftVars_retTy,
      compileFunDecl_shiftVars_body] at hargs' hinit' hbody' hdrop' hpop'
    exact ⟨(by intro _ _ h; cases h; exact hΩ₅), .callRet hfd' hargs' hinit' hbody' hdrop' hpop'⟩
  | callPanic hfd hargs hinit _ ih =>
    have hfd' := (compileProg_findFun? prog _).trans (congrArg (Option.map compileFunDecl) hfd)
    obtain ⟨hΩ₁, hargs'⟩ := PassArgs.of_llbc hΩ hargs
    obtain ⟨hΩ₂, hinit'⟩ := InitVars.of_llbc hΩ₁ hinit
    obtain ⟨hdone_body, hbody'⟩ := ih hΩ₂
    have hΩ₃ := hdone_body .panic _ rfl
    simp only [← compileState_freshVarShift, List.map_cons,
      compileVarTy, compileFunDecl_shiftVars_params, compileFunDecl_shiftVars_locals,
      compileFunDecl_shiftVars_retVar, compileFunDecl_shiftVars_retTy,
      compileFunDecl_shiftVars_body] at hargs' hinit' hbody'
    exact ⟨(by intro _ _ h; cases h; exact hΩ₃), .callPanic hfd' hargs' hinit' hbody'⟩
  | callDiv hfd hargs hinit _ ih =>
    have hfd' := (compileProg_findFun? prog _).trans (congrArg (Option.map compileFunDecl) hfd)
    obtain ⟨hΩ₁, hargs'⟩ := PassArgs.of_llbc hΩ hargs
    obtain ⟨hΩ₂, hinit'⟩ := InitVars.of_llbc hΩ₁ hinit
    obtain ⟨_, hbody'⟩ := ih hΩ₂
    simp only [← compileState_freshVarShift, List.map_cons,
      compileVarTy, compileFunDecl_shiftVars_params, compileFunDecl_shiftVars_locals,
      compileFunDecl_shiftVars_retVar, compileFunDecl_shiftVars_retTy,
      compileFunDecl_shiftVars_body] at hargs' hinit' hbody'
    exact ⟨(by intro _ _ h; cases h), .callDiv hfd' hargs' hinit' hbody'⟩

/-- Full equivalence of terminating step-indexed evaluations between `LeanDev.LLBC` and `LeanDev.LLBCSharp`. -/
theorem stepEvalStmt_done_compile_iff {prog : LeanDev.LLBC.Prog} {n : Nat} {Ω Ω' : LeanDev.LLBC.State}
    {s : LeanDev.LLBC.Stmt} {r : LeanDev.LLBC.Outcome}
    (hΩ : Ω.isLLBC) (hΩ' : Ω'.isLLBC) :
    StepEvalStmt .llbc (compileProg prog) n (compileState Ω) (compileStmt s)
        (.done (compileOutcome r) (compileState Ω')) ↔
      LeanDev.LLBC.StepEvalStmt .llbc prog n Ω s (.done r Ω') := by
  constructor
  · intro h
    obtain ⟨res, hdone, hres_eq, heval⟩ := h.to_llbc hΩ
    simp only [decompileProg_compileProg, decompileStmt_compileStmt] at heval
    cases res with
    | div => simp [compileStepResult] at hres_eq
    | done r₀ Ω₀' =>
      simp [compileStepResult] at hres_eq
      rcases hres_eq with ⟨hr_eq, hS_eq⟩
      have hr : r = r₀ := by
        have := congrArg decompileOutcome hr_eq
        simpa using this
      have hΩ₀' : Ω₀'.isLLBC := hdone r₀ Ω₀' rfl
      have hΩ_eq : Ω' = Ω₀' := by
        have := congrArg decompileState hS_eq
        rwa [decompileState_compileState_of_isLLBC hΩ', decompileState_compileState_of_isLLBC hΩ₀'] at this
      subst hr; subst hΩ_eq
      exact heval
  · intro h
    exact (StepEvalStmt.of_llbc hΩ h).2

/-- Full equivalence of divergence (`Diverges`) between `LeanDev.LLBC` and `LeanDev.LLBCSharp`. -/
theorem diverges_compile_iff {prog : LeanDev.LLBC.Prog} {Ω : LeanDev.LLBC.State} {s : LeanDev.LLBC.Stmt}
    (hΩ : Ω.isLLBC) :
    Diverges .llbc (compileProg prog) (compileState Ω) (compileStmt s) ↔
      LeanDev.LLBC.Diverges .llbc prog Ω s := by
  constructor
  · intro h n
    obtain ⟨res, _, hres_eq, heval⟩ := (h n).to_llbc hΩ
    simp only [decompileProg_compileProg, decompileStmt_compileStmt] at heval
    cases res <;> simp [compileStepResult] at hres_eq
    exact heval
  · intro h n
    exact (StepEvalStmt.of_llbc hΩ (h n)).2

end LeanDev.LLBCSharp
