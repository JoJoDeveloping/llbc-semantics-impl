/-
  Conversion to symbolic, Conversion to concrete, and Semantic Equivalence Between
  `LeanDev.LLBC` (mode `.llbc`) and `LeanDev.LLBCSharp` (mode `.llbc`).

  This module provides:
  1. Syntax conversion to symbolic functions (`toSymbolicTy`, `toSymbolicField`, `toSymbolicPlace`,
     `toSymbolicOperand`, `toSymbolicRval`, `toSymbolicStmt`, `toSymbolicFunDecl`, `toSymbolicProg`)
     and their exact inverses (`ofSymbolic*`), with round-trip identity theorems.
  2. Value, hole, and state translations (`toSymbolicVal`, `ofSymbolicVal`, `toSymbolicVal?`,
     `ofSymbolicVal?`, `toSymbolicState`, `ofSymbolicState`, `toSymbolicState?`, `ofSymbolicState?`)
     between pure `LLBC` states in `LeanDev.LLBC` and concrete states in `LeanDev.LLBCSharp`.
  3. Full semantic coincidence theorems between `LeanDev.LLBC` (in `.llbc` mode) and
     `LeanDev.LLBCSharp` (in `.llbc` mode) for `ResolvePlace`, `ReadPlace`, `CopyVal`,
     `EvalOp`, `EvalRval`, `Reorg`, `StepEvalStmt`, and `Diverges`.
-/
import LeanDev.LLBC.Semantics
import LeanDev.LLBCSharp.Simulation

namespace LeanDev.LLBCSharp

/-! ## 1. Syntax Conversion to symbolic and Conversion to concrete Functions -/

/-- ToSymbolic an environment identifier from `LeanDev.LLBC` to `LeanDev.LLBCSharp`. -/
def toSymbolicIdent : LeanDev.LLBC.Ident → LeanDev.LLBCSharp.Ident
  | .var x => .var x
  | .unnamed i => .unnamed i

/-- OfSymbolic an environment identifier from `LeanDev.LLBCSharp` to `LeanDev.LLBC`. -/
def ofSymbolicIdent : LeanDev.LLBCSharp.Ident → LeanDev.LLBC.Ident
  | .var x => .var x
  | .unnamed i => .unnamed i

@[simp]
theorem ofSymbolicIdent_toSymbolicIdent (id : LeanDev.LLBC.Ident) :
    ofSymbolicIdent (toSymbolicIdent id) = id := by
  cases id <;> rfl

@[simp]
theorem toSymbolicIdent_ofSymbolicIdent (id : LeanDev.LLBCSharp.Ident) :
    toSymbolicIdent (ofSymbolicIdent id) = id := by
  cases id <;> rfl

theorem toSymbolicIdent_injective : Function.Injective toSymbolicIdent := by
  intro a b h; simpa using congrArg ofSymbolicIdent h

theorem ofSymbolicIdent_injective : Function.Injective ofSymbolicIdent := by
  intro a b h; simpa using congrArg toSymbolicIdent h

/-- ToSymbolic a projection field from `LeanDev.LLBC` to `LeanDev.LLBCSharp`. -/
def toSymbolicField : LeanDev.LLBC.Field → LeanDev.LLBCSharp.Field
  | .fst => .fst
  | .snd => .snd
  | .left => .left
  | .right => .right

/-- OfSymbolic a projection field from `LeanDev.LLBCSharp` to `LeanDev.LLBC`. -/
def ofSymbolicField : LeanDev.LLBCSharp.Field → LeanDev.LLBC.Field
  | .fst => .fst
  | .snd => .snd
  | .left => .left
  | .right => .right

@[simp]
theorem ofSymbolicField_toSymbolicField (f : LeanDev.LLBC.Field) :
    ofSymbolicField (toSymbolicField f) = f := by
  cases f <;> rfl

@[simp]
theorem toSymbolicField_ofSymbolicField (f : LeanDev.LLBCSharp.Field) :
    toSymbolicField (ofSymbolicField f) = f := by
  cases f <;> rfl

/-- ToSymbolic a type from `LeanDev.LLBC` to `LeanDev.LLBCSharp`. -/
def toSymbolicTy : LeanDev.LLBC.Ty → LeanDev.LLBCSharp.Ty
  | .bool => .bool
  | .int => .int
  | .unit => .unit
  | .pair τ₀ τ₁ => .pair (toSymbolicTy τ₀) (toSymbolicTy τ₁)
  | .sum τ₀ τ₁ => .sum (toSymbolicTy τ₀) (toSymbolicTy τ₁)
  | .ref ρ τ => .ref ρ (toSymbolicTy τ)
  | .refMut ρ τ => .refMut ρ (toSymbolicTy τ)

/-- OfSymbolic a type from `LeanDev.LLBCSharp` to `LeanDev.LLBC`. -/
def ofSymbolicTy : LeanDev.LLBCSharp.Ty → LeanDev.LLBC.Ty
  | .bool => .bool
  | .int => .int
  | .unit => .unit
  | .pair τ₀ τ₁ => .pair (ofSymbolicTy τ₀) (ofSymbolicTy τ₁)
  | .sum τ₀ τ₁ => .sum (ofSymbolicTy τ₀) (ofSymbolicTy τ₁)
  | .ref ρ τ => .ref ρ (ofSymbolicTy τ)
  | .refMut ρ τ => .refMut ρ (ofSymbolicTy τ)

@[simp]
theorem ofSymbolicTy_toSymbolicTy (τ : LeanDev.LLBC.Ty) :
    ofSymbolicTy (toSymbolicTy τ) = τ := by
  induction τ <;> simp [toSymbolicTy, ofSymbolicTy, *]

@[simp]
theorem toSymbolicTy_ofSymbolicTy (τ : LeanDev.LLBCSharp.Ty) :
    toSymbolicTy (ofSymbolicTy τ) = τ := by
  induction τ <;> simp [toSymbolicTy, ofSymbolicTy, *]

@[simp]
theorem toSymbolicTy_sizeof (τ : LeanDev.LLBC.Ty) :
    (toSymbolicTy τ).sizeof = τ.sizeof := by
  induction τ <;> simp [toSymbolicTy, Ty.sizeof, LeanDev.LLBC.Ty.sizeof, *]

@[simp]
theorem ofSymbolicTy_sizeof (τ : LeanDev.LLBCSharp.Ty) :
    (ofSymbolicTy τ).sizeof = τ.sizeof := by
  induction τ <;> simp [ofSymbolicTy, Ty.sizeof, LeanDev.LLBC.Ty.sizeof, *]

@[simp]
theorem toSymbolicTy_fstSize (τ : LeanDev.LLBC.Ty) :
    (toSymbolicTy τ).fstSize = τ.fstSize := by
  cases τ <;> simp [toSymbolicTy, Ty.fstSize, LeanDev.LLBC.Ty.fstSize]

@[simp]
theorem ofSymbolicTy_fstSize (τ : LeanDev.LLBCSharp.Ty) :
    (ofSymbolicTy τ).fstSize = τ.fstSize := by
  cases τ <;> simp [ofSymbolicTy, Ty.fstSize, LeanDev.LLBC.Ty.fstSize]

@[simp]
theorem toSymbolicTy_derefTy (τ : LeanDev.LLBC.Ty) :
    (toSymbolicTy τ).derefTy = toSymbolicTy τ.derefTy := by
  cases τ <;> rfl

@[simp]
theorem ofSymbolicTy_derefTy (τ : LeanDev.LLBCSharp.Ty) :
    (ofSymbolicTy τ).derefTy = ofSymbolicTy τ.derefTy := by
  cases τ <;> rfl

@[simp]
theorem toSymbolicTy_projTy (τ : LeanDev.LLBC.Ty) (f : LeanDev.LLBC.Field) :
    (toSymbolicTy τ).projTy (toSymbolicField f) = toSymbolicTy (τ.projTy f) := by
  cases τ <;> cases f <;> rfl

@[simp]
theorem ofSymbolicTy_projTy (τ : LeanDev.LLBCSharp.Ty) (f : LeanDev.LLBCSharp.Field) :
    (ofSymbolicTy τ).projTy (ofSymbolicField f) = ofSymbolicTy (τ.projTy f) := by
  cases τ <;> cases f <;> rfl

/-- ToSymbolic a `(Var × Ty)` pair from `LeanDev.LLBC` to `LeanDev.LLBCSharp`. -/
def toSymbolicVarTy (xt : Var × LeanDev.LLBC.Ty) : Var × LeanDev.LLBCSharp.Ty :=
  (xt.1, toSymbolicTy xt.2)

/-- OfSymbolic a `(Var × Ty)` pair from `LeanDev.LLBCSharp` to `LeanDev.LLBC`. -/
def ofSymbolicVarTy (xt : Var × LeanDev.LLBCSharp.Ty) : Var × LeanDev.LLBC.Ty :=
  (xt.1, ofSymbolicTy xt.2)

@[simp]
theorem ofSymbolicVarTy_toSymbolicVarTy (xt : Var × LeanDev.LLBC.Ty) :
    ofSymbolicVarTy (toSymbolicVarTy xt) = xt := by
  cases xt; simp [toSymbolicVarTy, ofSymbolicVarTy]

@[simp]
theorem toSymbolicVarTy_ofSymbolicVarTy (xt : Var × LeanDev.LLBCSharp.Ty) :
    toSymbolicVarTy (ofSymbolicVarTy xt) = xt := by
  cases xt; simp [toSymbolicVarTy, ofSymbolicVarTy]

/-- ToSymbolic a place from `LeanDev.LLBC` to `LeanDev.LLBCSharp`. -/
def toSymbolicPlace : LeanDev.LLBC.Place → LeanDev.LLBCSharp.Place
  | .var x τ => .var x (toSymbolicTy τ)
  | .deref p => .deref (toSymbolicPlace p)
  | .proj p f => .proj (toSymbolicPlace p) (toSymbolicField f)

/-- OfSymbolic a place from `LeanDev.LLBCSharp` to `LeanDev.LLBC`. -/
def ofSymbolicPlace : LeanDev.LLBCSharp.Place → LeanDev.LLBC.Place
  | .var x τ => .var x (ofSymbolicTy τ)
  | .deref p => .deref (ofSymbolicPlace p)
  | .proj p f => .proj (ofSymbolicPlace p) (ofSymbolicField f)

@[simp]
theorem ofSymbolicPlace_toSymbolicPlace (p : LeanDev.LLBC.Place) :
    ofSymbolicPlace (toSymbolicPlace p) = p := by
  induction p <;> simp [toSymbolicPlace, ofSymbolicPlace, *]

@[simp]
theorem toSymbolicPlace_ofSymbolicPlace (p : LeanDev.LLBCSharp.Place) :
    toSymbolicPlace (ofSymbolicPlace p) = p := by
  induction p <;> simp [toSymbolicPlace, ofSymbolicPlace, *]

@[simp]
theorem toSymbolicPlace_ty (p : LeanDev.LLBC.Place) :
    (toSymbolicPlace p).ty = toSymbolicTy p.ty := by
  induction p <;> simp [toSymbolicPlace, LeanDev.LLBC.Place.ty, *]

@[simp]
theorem ofSymbolicPlace_ty (p : LeanDev.LLBCSharp.Place) :
    (ofSymbolicPlace p).ty = ofSymbolicTy p.ty := by
  induction p <;> simp [ofSymbolicPlace, Place.ty, *]

/-- ToSymbolic a literal from `LeanDev.LLBC` to `LeanDev.LLBCSharp`. -/
def toSymbolicLit : LeanDev.LLBC.Lit → LeanDev.LLBCSharp.Lit
  | .bool b => .bool b
  | .int n => .int n
  | .unit => .unit

/-- OfSymbolic a literal from `LeanDev.LLBCSharp` to `LeanDev.LLBC`. -/
def ofSymbolicLit : LeanDev.LLBCSharp.Lit → LeanDev.LLBC.Lit
  | .bool b => .bool b
  | .int n => .int n
  | .unit => .unit

@[simp]
theorem ofSymbolicLit_toSymbolicLit (l : LeanDev.LLBC.Lit) :
    ofSymbolicLit (toSymbolicLit l) = l := by
  cases l <;> rfl

@[simp]
theorem toSymbolicLit_ofSymbolicLit (l : LeanDev.LLBCSharp.Lit) :
    toSymbolicLit (ofSymbolicLit l) = l := by
  cases l <;> rfl

/-- ToSymbolic an operand from `LeanDev.LLBC` to `LeanDev.LLBCSharp`. -/
def toSymbolicOperand : LeanDev.LLBC.Operand → LeanDev.LLBCSharp.Operand
  | .move p => .move (toSymbolicPlace p)
  | .copy p => .copy (toSymbolicPlace p)
  | .lit l => .lit (toSymbolicLit l)
  | .left o τ₁ => .left (toSymbolicOperand o) (toSymbolicTy τ₁)
  | .right o τ₀ => .right (toSymbolicOperand o) (toSymbolicTy τ₀)
  | .pair o₀ o₁ => .pair (toSymbolicOperand o₀) (toSymbolicOperand o₁)

/-- OfSymbolic an operand from `LeanDev.LLBCSharp` to `LeanDev.LLBC`. -/
def ofSymbolicOperand : LeanDev.LLBCSharp.Operand → LeanDev.LLBC.Operand
  | .move p => .move (ofSymbolicPlace p)
  | .copy p => .copy (ofSymbolicPlace p)
  | .lit l => .lit (ofSymbolicLit l)
  | .left o τ₁ => .left (ofSymbolicOperand o) (ofSymbolicTy τ₁)
  | .right o τ₀ => .right (ofSymbolicOperand o) (ofSymbolicTy τ₀)
  | .pair o₀ o₁ => .pair (ofSymbolicOperand o₀) (ofSymbolicOperand o₁)

@[simp]
theorem ofSymbolicOperand_toSymbolicOperand (o : LeanDev.LLBC.Operand) :
    ofSymbolicOperand (toSymbolicOperand o) = o := by
  induction o <;> simp [toSymbolicOperand, ofSymbolicOperand, *]

@[simp]
theorem toSymbolicOperand_ofSymbolicOperand (o : LeanDev.LLBCSharp.Operand) :
    toSymbolicOperand (ofSymbolicOperand o) = o := by
  induction o <;> simp [toSymbolicOperand, ofSymbolicOperand, *]

/-- ToSymbolic a unary operator from `LeanDev.LLBC` to `LeanDev.LLBCSharp`. -/
def toSymbolicUnOp : LeanDev.LLBC.UnOp → LeanDev.LLBCSharp.UnOp
  | .neg => .neg
  | .not => .not

/-- OfSymbolic a unary operator from `LeanDev.LLBCSharp` to `LeanDev.LLBC`. -/
def ofSymbolicUnOp : LeanDev.LLBCSharp.UnOp → LeanDev.LLBC.UnOp
  | .neg => .neg
  | .not => .not

@[simp]
theorem ofSymbolicUnOp_toSymbolicUnOp (uop : LeanDev.LLBC.UnOp) :
    ofSymbolicUnOp (toSymbolicUnOp uop) = uop := by
  cases uop <;> rfl

@[simp]
theorem toSymbolicUnOp_ofSymbolicUnOp (uop : LeanDev.LLBCSharp.UnOp) :
    toSymbolicUnOp (ofSymbolicUnOp uop) = uop := by
  cases uop <;> rfl

/-- ToSymbolic a binary operator from `LeanDev.LLBC` to `LeanDev.LLBCSharp`. -/
def toSymbolicBinOp : LeanDev.LLBC.BinOp → LeanDev.LLBCSharp.BinOp
  | .add => .add
  | .sub => .sub
  | .mul => .mul
  | .le => .le
  | .eq => .eq

/-- OfSymbolic a binary operator from `LeanDev.LLBCSharp` to `LeanDev.LLBC`. -/
def ofSymbolicBinOp : LeanDev.LLBCSharp.BinOp → LeanDev.LLBC.BinOp
  | .add => .add
  | .sub => .sub
  | .mul => .mul
  | .le => .le
  | .eq => .eq

@[simp]
theorem ofSymbolicBinOp_toSymbolicBinOp (bop : LeanDev.LLBC.BinOp) :
    ofSymbolicBinOp (toSymbolicBinOp bop) = bop := by
  cases bop <;> rfl

@[simp]
theorem toSymbolicBinOp_ofSymbolicBinOp (bop : LeanDev.LLBCSharp.BinOp) :
    toSymbolicBinOp (ofSymbolicBinOp bop) = bop := by
  cases bop <;> rfl

/-- ToSymbolic an assignable rvalue from `LeanDev.LLBC` to `LeanDev.LLBCSharp`. -/
def toSymbolicRval : LeanDev.LLBC.Rval → LeanDev.LLBCSharp.Rval
  | .op o => .op (toSymbolicOperand o)
  | .unop uop o => .unop (toSymbolicUnOp uop) (toSymbolicOperand o)
  | .binop bop o₀ o₁ => .binop (toSymbolicBinOp bop) (toSymbolicOperand o₀) (toSymbolicOperand o₁)
  | .mutBorrow p => .mutBorrow (toSymbolicPlace p)
  | .sharedBorrow p => .sharedBorrow (toSymbolicPlace p)
  | .reservedBorrow p => .reservedBorrow (toSymbolicPlace p)
  | .rawPtr p => .rawPtr (toSymbolicPlace p)

/-- OfSymbolic an assignable rvalue from `LeanDev.LLBCSharp` to `LeanDev.LLBC`. -/
def ofSymbolicRval : LeanDev.LLBCSharp.Rval → LeanDev.LLBC.Rval
  | .op o => .op (ofSymbolicOperand o)
  | .unop uop o => .unop (ofSymbolicUnOp uop) (ofSymbolicOperand o)
  | .binop bop o₀ o₁ => .binop (ofSymbolicBinOp bop) (ofSymbolicOperand o₀) (ofSymbolicOperand o₁)
  | .mutBorrow p => .mutBorrow (ofSymbolicPlace p)
  | .sharedBorrow p => .sharedBorrow (ofSymbolicPlace p)
  | .reservedBorrow p => .reservedBorrow (ofSymbolicPlace p)
  | .rawPtr p => .rawPtr (ofSymbolicPlace p)

@[simp]
theorem ofSymbolicRval_toSymbolicRval (rv : LeanDev.LLBC.Rval) :
    ofSymbolicRval (toSymbolicRval rv) = rv := by
  cases rv <;> simp [toSymbolicRval, ofSymbolicRval]

@[simp]
theorem toSymbolicRval_ofSymbolicRval (rv : LeanDev.LLBCSharp.Rval) :
    toSymbolicRval (ofSymbolicRval rv) = rv := by
  cases rv <;> simp [toSymbolicRval, ofSymbolicRval]

/-- ToSymbolic a statement from `LeanDev.LLBC` to `LeanDev.LLBCSharp`. -/
def toSymbolicStmt : LeanDev.LLBC.Stmt → LeanDev.LLBCSharp.Stmt
  | .skip => .skip
  | .seq s₀ s₁ => .seq (toSymbolicStmt s₀) (toSymbolicStmt s₁)
  | .assign p rv => .assign (toSymbolicPlace p) (toSymbolicRval rv)
  | .ite cond s₀ s₁ => .ite (toSymbolicOperand cond) (toSymbolicStmt s₀) (toSymbolicStmt s₁)
  | .matchSum p s₀ s₁ => .matchSum (toSymbolicPlace p) (toSymbolicStmt s₀) (toSymbolicStmt s₁)
  | .output p => .output (toSymbolicPlace p)
  | .ret => .ret
  | .panic => .panic
  | .loop s => .loop (toSymbolicStmt s)
  | .brk i => .brk i
  | .cont i => .cont i
  | .call dest fnName args =>
    .call (toSymbolicPlace dest) fnName (args.map toSymbolicOperand)

/-- OfSymbolic a statement from `LeanDev.LLBCSharp` to `LeanDev.LLBC`. -/
def ofSymbolicStmt : LeanDev.LLBCSharp.Stmt → LeanDev.LLBC.Stmt
  | .skip => .skip
  | .seq s₀ s₁ => .seq (ofSymbolicStmt s₀) (ofSymbolicStmt s₁)
  | .assign p rv => .assign (ofSymbolicPlace p) (ofSymbolicRval rv)
  | .ite cond s₀ s₁ => .ite (ofSymbolicOperand cond) (ofSymbolicStmt s₀) (ofSymbolicStmt s₁)
  | .matchSum p s₀ s₁ => .matchSum (ofSymbolicPlace p) (ofSymbolicStmt s₀) (ofSymbolicStmt s₁)
  | .output p => .output (ofSymbolicPlace p)
  | .ret => .ret
  | .panic => .panic
  | .loop s => .loop (ofSymbolicStmt s)
  | .brk i => .brk i
  | .cont i => .cont i
  | .call dest fnName args =>
    .call (ofSymbolicPlace dest) fnName (args.map ofSymbolicOperand)

@[simp]
theorem ofSymbolicStmt_toSymbolicStmt (s : LeanDev.LLBC.Stmt) :
    ofSymbolicStmt (toSymbolicStmt s) = s := by
  induction s <;> simp [toSymbolicStmt, ofSymbolicStmt, List.map_map, Function.comp_def, *]

@[simp]
theorem toSymbolicStmt_ofSymbolicStmt (s : LeanDev.LLBCSharp.Stmt) :
    toSymbolicStmt (ofSymbolicStmt s) = s := by
  induction s <;> simp [toSymbolicStmt, ofSymbolicStmt, List.map_map, Function.comp_def, *]

/-- ToSymbolic a function declaration from `LeanDev.LLBC` to `LeanDev.LLBCSharp` (for borrow checking). -/
def toSymbolicFunDecl (fd : LeanDev.LLBC.FunDecl) : LeanDev.LLBCSharp.FunDecl :=
  { name := fd.name
    regions := fd.regions
    params := fd.params.map toSymbolicVarTy
    locals := fd.locals.map toSymbolicVarTy
    retVar := fd.retVar
    retTy := toSymbolicTy fd.retTy
    body := toSymbolicStmt fd.body }

/-- OfSymbolic a function declaration from `LeanDev.LLBCSharp` to `LeanDev.LLBC`. -/
def ofSymbolicFunDecl (fd : LeanDev.LLBCSharp.FunDecl) : LeanDev.LLBC.FunDecl :=
  { name := fd.name
    regions := fd.regions
    params := fd.params.map ofSymbolicVarTy
    locals := fd.locals.map ofSymbolicVarTy
    retVar := fd.retVar
    retTy := ofSymbolicTy fd.retTy
    body := ofSymbolicStmt fd.body }

@[simp]
theorem ofSymbolicFunDecl_toSymbolicFunDecl (fd : LeanDev.LLBC.FunDecl) :
    ofSymbolicFunDecl (toSymbolicFunDecl fd) = fd := by
  cases fd
  simp [toSymbolicFunDecl, ofSymbolicFunDecl, List.map_map, Function.comp_def]

@[simp]
theorem toSymbolicFunDecl_ofSymbolicFunDecl (fd : LeanDev.LLBCSharp.FunDecl) :
    toSymbolicFunDecl (ofSymbolicFunDecl fd) = fd := by
  cases fd
  simp [toSymbolicFunDecl, ofSymbolicFunDecl, List.map_map, Function.comp_def]

@[simp]
theorem toSymbolicPlace_renameVars (ren : Var → Var) (p : LeanDev.LLBC.Place) :
    toSymbolicPlace (p.renameVars ren) = (toSymbolicPlace p).renameVars ren := by
  induction p <;> simp [LeanDev.LLBC.Place.renameVars, Place.renameVars, toSymbolicPlace, *]

@[simp]
theorem ofSymbolicPlace_renameVars (ren : Var → Var) (p : LeanDev.LLBCSharp.Place) :
    ofSymbolicPlace (p.renameVars ren) = (ofSymbolicPlace p).renameVars ren := by
  induction p <;> simp [LeanDev.LLBC.Place.renameVars, Place.renameVars, ofSymbolicPlace, *]

@[simp]
theorem toSymbolicOperand_renameVars (ren : Var → Var) (op : LeanDev.LLBC.Operand) :
    toSymbolicOperand (op.renameVars ren) = (toSymbolicOperand op).renameVars ren := by
  induction op <;> simp [LeanDev.LLBC.Operand.renameVars, Operand.renameVars, toSymbolicOperand, *]

@[simp]
theorem ofSymbolicOperand_renameVars (ren : Var → Var) (op : LeanDev.LLBCSharp.Operand) :
    ofSymbolicOperand (op.renameVars ren) = (ofSymbolicOperand op).renameVars ren := by
  induction op <;> simp [LeanDev.LLBC.Operand.renameVars, Operand.renameVars, ofSymbolicOperand, *]

@[simp]
theorem toSymbolicRval_renameVars (ren : Var → Var) (rv : LeanDev.LLBC.Rval) :
    toSymbolicRval (rv.renameVars ren) = (toSymbolicRval rv).renameVars ren := by
  cases rv <;> simp [LeanDev.LLBC.Rval.renameVars, Rval.renameVars, toSymbolicRval]

@[simp]
theorem ofSymbolicRval_renameVars (ren : Var → Var) (rv : LeanDev.LLBCSharp.Rval) :
    ofSymbolicRval (rv.renameVars ren) = (ofSymbolicRval rv).renameVars ren := by
  cases rv <;> simp [LeanDev.LLBC.Rval.renameVars, Rval.renameVars, ofSymbolicRval]

@[simp]
theorem toSymbolicStmt_renameVars (ren : Var → Var) (s : LeanDev.LLBC.Stmt) :
    toSymbolicStmt (s.renameVars ren) = (toSymbolicStmt s).renameVars ren := by
  induction s <;> simp [LeanDev.LLBC.Stmt.renameVars, Stmt.renameVars, toSymbolicStmt, Function.comp_def, *]

@[simp]
theorem ofSymbolicStmt_renameVars (ren : Var → Var) (s : LeanDev.LLBCSharp.Stmt) :
    ofSymbolicStmt (s.renameVars ren) = (ofSymbolicStmt s).renameVars ren := by
  induction s <;> simp [LeanDev.LLBC.Stmt.renameVars, Stmt.renameVars, ofSymbolicStmt, Function.comp_def, *]

@[simp]
theorem toSymbolicFunDecl_renameVars (ren : Var → Var) (fd : LeanDev.LLBC.FunDecl) :
    toSymbolicFunDecl (fd.renameVars ren) = (toSymbolicFunDecl fd).renameVars ren := by
  cases fd
  simp [toSymbolicFunDecl, LeanDev.LLBC.FunDecl.renameVars, FunDecl.renameVars,
    toSymbolicVarTy, List.map_map, Function.comp_def]

@[simp]
theorem ofSymbolicFunDecl_renameVars (ren : Var → Var) (fd : LeanDev.LLBCSharp.FunDecl) :
    ofSymbolicFunDecl (fd.renameVars ren) = (ofSymbolicFunDecl fd).renameVars ren := by
  cases fd
  simp [ofSymbolicFunDecl, LeanDev.LLBC.FunDecl.renameVars, FunDecl.renameVars,
    ofSymbolicVarTy, List.map_map, Function.comp_def]

@[simp]
theorem toSymbolicFunDecl_shiftVars (k : Nat) (fd : LeanDev.LLBC.FunDecl) :
    toSymbolicFunDecl (fd.shiftVars k) = (toSymbolicFunDecl fd).shiftVars k := by
  cases k with
  | zero => rfl
  | succ k => exact toSymbolicFunDecl_renameVars (shiftVar (k + 1)) fd

@[simp]
theorem ofSymbolicFunDecl_shiftVars (k : Nat) (fd : LeanDev.LLBCSharp.FunDecl) :
    ofSymbolicFunDecl (fd.shiftVars k) = (ofSymbolicFunDecl fd).shiftVars k := by
  cases k with
  | zero => rfl
  | succ k => exact ofSymbolicFunDecl_renameVars (shiftVar (k + 1)) fd

@[simp]
theorem ofSymbolicFunDecl_shiftVars_params (k : Nat) (fd : FunDecl) :
    (fd.shiftVars k).params.map ofSymbolicVarTy = ((ofSymbolicFunDecl fd).shiftVars k).params := by
  rw [← ofSymbolicFunDecl_shiftVars]; rfl

@[simp]
theorem ofSymbolicFunDecl_shiftVars_locals (k : Nat) (fd : FunDecl) :
    (fd.shiftVars k).locals.map ofSymbolicVarTy = ((ofSymbolicFunDecl fd).shiftVars k).locals := by
  rw [← ofSymbolicFunDecl_shiftVars]; rfl

@[simp]
theorem ofSymbolicFunDecl_shiftVars_retVar (k : Nat) (fd : FunDecl) :
    (fd.shiftVars k).retVar = ((ofSymbolicFunDecl fd).shiftVars k).retVar := by
  rw [← ofSymbolicFunDecl_shiftVars]; rfl

@[simp]
theorem ofSymbolicFunDecl_shiftVars_retTy (k : Nat) (fd : FunDecl) :
    ofSymbolicTy (fd.shiftVars k).retTy = ((ofSymbolicFunDecl fd).shiftVars k).retTy := by
  rw [← ofSymbolicFunDecl_shiftVars]; rfl

@[simp]
theorem ofSymbolicFunDecl_shiftVars_body (k : Nat) (fd : FunDecl) :
    ofSymbolicStmt (fd.shiftVars k).body = ((ofSymbolicFunDecl fd).shiftVars k).body := by
  rw [← ofSymbolicFunDecl_shiftVars]; rfl

@[simp]
theorem toSymbolicFunDecl_shiftVars_params (k : Nat) (fd : LeanDev.LLBC.FunDecl) :
    (fd.shiftVars k).params.map toSymbolicVarTy = ((toSymbolicFunDecl fd).shiftVars k).params := by
  rw [← toSymbolicFunDecl_shiftVars]; rfl

@[simp]
theorem toSymbolicFunDecl_shiftVars_locals (k : Nat) (fd : LeanDev.LLBC.FunDecl) :
    (fd.shiftVars k).locals.map toSymbolicVarTy = ((toSymbolicFunDecl fd).shiftVars k).locals := by
  rw [← toSymbolicFunDecl_shiftVars]; rfl

@[simp]
theorem toSymbolicFunDecl_shiftVars_retVar (k : Nat) (fd : LeanDev.LLBC.FunDecl) :
    (fd.shiftVars k).retVar = ((toSymbolicFunDecl fd).shiftVars k).retVar := by
  rw [← toSymbolicFunDecl_shiftVars]; rfl

@[simp]
theorem toSymbolicFunDecl_shiftVars_retTy (k : Nat) (fd : LeanDev.LLBC.FunDecl) :
    toSymbolicTy (fd.shiftVars k).retTy = ((toSymbolicFunDecl fd).shiftVars k).retTy := by
  rw [← toSymbolicFunDecl_shiftVars]; rfl

@[simp]
theorem toSymbolicFunDecl_shiftVars_body (k : Nat) (fd : LeanDev.LLBC.FunDecl) :
    toSymbolicStmt (fd.shiftVars k).body = ((toSymbolicFunDecl fd).shiftVars k).body := by
  rw [← toSymbolicFunDecl_shiftVars]; rfl

/-- ToSymbolic an `LLBC` program (`List FunDecl`) to an `LLBC#` program (for borrow checking). -/
def toSymbolicProg (prog : LeanDev.LLBC.Prog) : LeanDev.LLBCSharp.Prog :=
  prog.map toSymbolicFunDecl

/-- OfSymbolic an `LLBC#` program to an `LLBC` program. -/
def ofSymbolicProg (prog : LeanDev.LLBCSharp.Prog) : LeanDev.LLBC.Prog :=
  prog.map ofSymbolicFunDecl

@[simp]
theorem ofSymbolicProg_toSymbolicProg (prog : LeanDev.LLBC.Prog) :
    ofSymbolicProg (toSymbolicProg prog) = prog := by
  simp [toSymbolicProg, ofSymbolicProg, List.map_map, Function.comp_def]

@[simp]
theorem toSymbolicProg_ofSymbolicProg (prog : LeanDev.LLBCSharp.Prog) :
    toSymbolicProg (ofSymbolicProg prog) = prog := by
  simp [toSymbolicProg, ofSymbolicProg, List.map_map, Function.comp_def]

@[simp]
theorem toSymbolicProg_findFun? (prog : LeanDev.LLBC.Prog) (f : FunName) :
    (toSymbolicProg prog).findFun? f = (prog.findFun? f).map toSymbolicFunDecl := by
  simp [toSymbolicProg, Prog.findFun?, LeanDev.LLBC.Prog.findFun?, List.find?_map, Function.comp_def, toSymbolicFunDecl]

@[simp]
theorem ofSymbolicProg_findFun? (prog : LeanDev.LLBCSharp.Prog) (f : FunName) :
    (ofSymbolicProg prog).findFun? f = (prog.findFun? f).map ofSymbolicFunDecl := by
  simp [ofSymbolicProg, Prog.findFun?, LeanDev.LLBC.Prog.findFun?, List.find?_map, Function.comp_def, ofSymbolicFunDecl]

/-- ToSymbolic a control-flow outcome from `LeanDev.LLBC` to `LeanDev.LLBCSharp`. -/
def toSymbolicOutcome : LeanDev.LLBC.Outcome → LeanDev.LLBCSharp.Outcome
  | .unit => .unit
  | .ret => .ret
  | .panic => .panic
  | .brk i => .brk i
  | .cont i => .cont i

/-- OfSymbolic a control-flow outcome from `LeanDev.LLBCSharp` to `LeanDev.LLBC`. -/
def ofSymbolicOutcome : LeanDev.LLBCSharp.Outcome → LeanDev.LLBC.Outcome
  | .unit => .unit
  | .ret => .ret
  | .panic => .panic
  | .brk i => .brk i
  | .cont i => .cont i

@[simp]
theorem ofSymbolicOutcome_toSymbolicOutcome (r : LeanDev.LLBC.Outcome) :
    ofSymbolicOutcome (toSymbolicOutcome r) = r := by
  cases r <;> rfl

@[simp]
theorem toSymbolicOutcome_ofSymbolicOutcome (r : LeanDev.LLBCSharp.Outcome) :
    toSymbolicOutcome (ofSymbolicOutcome r) = r := by
  cases r <;> rfl

/-- ToSymbolic an access capability from `LeanDev.LLBC` to `LeanDev.LLBCSharp`. -/
def toSymbolicCap : LeanDev.LLBC.Cap → LeanDev.LLBCSharp.Cap
  | .imm => .imm
  | .mut => .mut
  | .mov => .mov

/-- OfSymbolic an access capability from `LeanDev.LLBCSharp` to `LeanDev.LLBC`. -/
def ofSymbolicCap : LeanDev.LLBCSharp.Cap → LeanDev.LLBC.Cap
  | .imm => .imm
  | .mut => .mut
  | .mov => .mov

@[simp]
theorem ofSymbolicCap_toSymbolicCap (k : LeanDev.LLBC.Cap) :
    ofSymbolicCap (toSymbolicCap k) = k := by
  cases k <;> rfl

@[simp]
theorem toSymbolicCap_ofSymbolicCap (k : LeanDev.LLBCSharp.Cap) :
    toSymbolicCap (ofSymbolicCap k) = k := by
  cases k <;> rfl

/-! ## 2. Value, Hole, and State Translations -/

/-- Partial translation of a pure `LLBC` value from `LeanDev.LLBC.Val` to `LeanDev.LLBCSharp.Val`
    (returns `none` on `HLPL`-only `.loc` and `.ptr` constructs). -/
def toSymbolicVal? : LeanDev.LLBC.Val → Option LeanDev.LLBCSharp.Val
  | .lit l => some (.lit (toSymbolicLit l))
  | .left v τ₁ => (toSymbolicVal? v).map (fun w => .left w (toSymbolicTy τ₁))
  | .right v τ₀ => (toSymbolicVal? v).map (fun w => .right w (toSymbolicTy τ₀))
  | .pair v₀ v₁ =>
    match toSymbolicVal? v₀, toSymbolicVal? v₁ with
    | some w₀, some w₁ => some (.pair w₀ w₁)
    | _, _ => none
  | .bot τ => some (.bot (toSymbolicTy τ))
  | .loanMut ℓ τ => some (.loanMut ℓ (toSymbolicTy τ))
  | .borrowMut ℓ v => (toSymbolicVal? v).map (.borrowMut ℓ)
  | .loanShr ℓ v => (toSymbolicVal? v).map (.loanShr ℓ)
  | .borrowShr ℓ => some (.borrowShr ℓ)
  | .borrowRes ℓ => some (.borrowRes ℓ)
  | .loc _ _ | .ptr _ => none

/-- Partial reverse translation of a concrete value from `LeanDev.LLBCSharp.Val` to `LeanDev.LLBC.Val`
    (returns `none` on symbolic `.sym` and `.ignored` constructs). -/
def ofSymbolicVal? : LeanDev.LLBCSharp.Val → Option LeanDev.LLBC.Val
  | .lit l => some (.lit (ofSymbolicLit l))
  | .left v τ₁ => (ofSymbolicVal? v).map (fun w => .left w (ofSymbolicTy τ₁))
  | .right v τ₀ => (ofSymbolicVal? v).map (fun w => .right w (ofSymbolicTy τ₀))
  | .pair v₀ v₁ =>
    match ofSymbolicVal? v₀, ofSymbolicVal? v₁ with
    | some w₀, some w₁ => some (.pair w₀ w₁)
    | _, _ => none
  | .bot τ => some (.bot (ofSymbolicTy τ))
  | .loanMut ℓ τ => some (.loanMut ℓ (ofSymbolicTy τ))
  | .borrowMut ℓ v => (ofSymbolicVal? v).map (.borrowMut ℓ)
  | .loanShr ℓ v => (ofSymbolicVal? v).map (.loanShr ℓ)
  | .borrowShr ℓ => some (.borrowShr ℓ)
  | .borrowRes ℓ => some (.borrowRes ℓ)
  | .sym _ _ | .ignored _ => none

/-- Total conversion to symbolic of an `LLBC` value to `LLBCSharp.Val` (coincides with `toSymbolicVal?` on `isLLBC` values). -/
def toSymbolicVal : LeanDev.LLBC.Val → LeanDev.LLBCSharp.Val
  | .lit l => .lit (toSymbolicLit l)
  | .left v τ₁ => .left (toSymbolicVal v) (toSymbolicTy τ₁)
  | .right v τ₀ => .right (toSymbolicVal v) (toSymbolicTy τ₀)
  | .pair v₀ v₁ => .pair (toSymbolicVal v₀) (toSymbolicVal v₁)
  | .bot τ => .bot (toSymbolicTy τ)
  | .loanMut ℓ τ => .loanMut ℓ (toSymbolicTy τ)
  | .borrowMut ℓ v => .borrowMut ℓ (toSymbolicVal v)
  | .loanShr ℓ v => .loanShr ℓ (toSymbolicVal v)
  | .borrowShr ℓ => .borrowShr ℓ
  | .borrowRes ℓ => .borrowRes ℓ
  | .loc _ _ | .ptr _ => .bot

/-- Total conversion to concrete of a concrete `LLBCSharp` value to `LLBC.Val` (coincides with `ofSymbolicVal?` on `isConcrete` values). -/
def ofSymbolicVal : LeanDev.LLBCSharp.Val → LeanDev.LLBC.Val
  | .lit l => .lit (ofSymbolicLit l)
  | .left v τ₁ => .left (ofSymbolicVal v) (ofSymbolicTy τ₁)
  | .right v τ₀ => .right (ofSymbolicVal v) (ofSymbolicTy τ₀)
  | .pair v₀ v₁ => .pair (ofSymbolicVal v₀) (ofSymbolicVal v₁)
  | .bot τ => .bot (ofSymbolicTy τ)
  | .loanMut ℓ τ => .loanMut ℓ (ofSymbolicTy τ)
  | .borrowMut ℓ v => .borrowMut ℓ (ofSymbolicVal v)
  | .loanShr ℓ v => .loanShr ℓ (ofSymbolicVal v)
  | .borrowShr ℓ => .borrowShr ℓ
  | .borrowRes ℓ => .borrowRes ℓ
  | .sym _ τ => .bot (ofSymbolicTy τ)
  | .ignored τ => .bot (ofSymbolicTy τ)

@[simp]
theorem ofSymbolicVal_sizeof (v : LeanDev.LLBCSharp.Val) :
    (ofSymbolicVal v).sizeof = v.sizeof := by
  induction v <;> simp [ofSymbolicVal, Val.sizeof, LeanDev.LLBC.Val.sizeof, *]

theorem toSymbolicVal_sizeof_of_isLLBC {v : LeanDev.LLBC.Val} (hv : v.isLLBC = Bool.true) :
    (toSymbolicVal v).sizeof = v.sizeof := by
  induction v <;> simp_all [toSymbolicVal, Val.sizeof, LeanDev.LLBC.Val.sizeof, LeanDev.LLBC.Val.isLLBC]

theorem toSymbolicVal_isConcrete (v : LeanDev.LLBC.Val) :
    (toSymbolicVal v).isConcrete = Bool.true := by
  induction v <;> simp [toSymbolicVal, Val.isConcrete, *]

theorem ofSymbolicVal_isLLBC (v : LeanDev.LLBCSharp.Val) :
    (ofSymbolicVal v).isLLBC = Bool.true := by
  induction v <;> simp [ofSymbolicVal, LeanDev.LLBC.Val.isLLBC, *]

theorem ofSymbolicVal_toSymbolicVal_of_isLLBC {v : LeanDev.LLBC.Val} (hv : v.isLLBC = Bool.true) :
    ofSymbolicVal (toSymbolicVal v) = v := by
  induction v <;> simp_all [toSymbolicVal, ofSymbolicVal, LeanDev.LLBC.Val.isLLBC]

theorem toSymbolicVal_ofSymbolicVal_of_isConcrete {v : LeanDev.LLBCSharp.Val} (hv : v.isConcrete = Bool.true) :
    toSymbolicVal (ofSymbolicVal v) = v := by
  induction v <;> simp_all [toSymbolicVal, ofSymbolicVal, Val.isConcrete]

theorem toSymbolicVal?_eq_some_of_isLLBC {v : LeanDev.LLBC.Val} (hv : v.isLLBC = Bool.true) :
    toSymbolicVal? v = some (toSymbolicVal v) := by
  induction v <;> simp_all [toSymbolicVal?, toSymbolicVal, LeanDev.LLBC.Val.isLLBC]

theorem ofSymbolicVal?_eq_some_of_isConcrete {v : LeanDev.LLBCSharp.Val} (hv : v.isConcrete = Bool.true) :
    ofSymbolicVal? v = some (ofSymbolicVal v) := by
  induction v <;> simp_all [ofSymbolicVal?, ofSymbolicVal, Val.isConcrete]

theorem ofSymbolicVal?_toSymbolicVal? {v : LeanDev.LLBC.Val} {w : LeanDev.LLBCSharp.Val}
    (h : toSymbolicVal? v = some w) : ofSymbolicVal? w = some v := by
  induction v generalizing w with
  | lit _ | bot _ | loanMut _ _ | borrowShr _ | borrowRes _ | loc _ _ | ptr _ =>
    simp [toSymbolicVal?] at h; try (subst h; simp [ofSymbolicVal?])
  | left _ _ ih | right _ _ ih | borrowMut _ _ ih | loanShr _ _ ih =>
    simp only [toSymbolicVal?, Option.map_eq_some_iff] at h
    obtain ⟨w₀, hw₀, rfl⟩ := h
    simp [ofSymbolicVal?, ih hw₀]
  | pair v₀ v₁ ih₀ ih₁ =>
    simp [toSymbolicVal?] at h
    split at h <;> try contradiction
    cases h; simp [ofSymbolicVal?, ih₀ ‹_›, ih₁ ‹_›]

theorem toSymbolicVal?_ofSymbolicVal? {v : LeanDev.LLBCSharp.Val} {w : LeanDev.LLBC.Val}
    (h : ofSymbolicVal? v = some w) : toSymbolicVal? w = some v := by
  induction v generalizing w with
  | lit _ | bot _ | loanMut _ _ | borrowShr _ | borrowRes _ | sym _ _ | ignored _ =>
    simp [ofSymbolicVal?] at h; try (subst h; simp [toSymbolicVal?])
  | left _ _ ih | right _ _ ih | borrowMut _ _ ih | loanShr _ _ ih =>
    simp only [ofSymbolicVal?, Option.map_eq_some_iff] at h
    obtain ⟨w₀, hw₀, rfl⟩ := h
    simp [toSymbolicVal?, ih hw₀]
  | pair v₀ v₁ ih₀ ih₁ =>
    simp [ofSymbolicVal?] at h
    split at h <;> try contradiction
    cases h; simp [toSymbolicVal?, ih₀ ‹_›, ih₁ ‹_›]

/-! ### Preservation of Value Predicates Across `toSymbolicVal` and `ofSymbolicVal` -/

theorem toSymbolicVal_canTakeMutBor_of_isLLBC {v : LeanDev.LLBC.Val} (hv : v.isLLBC = Bool.true) :
    (toSymbolicVal v).canTakeMutBor = v.canTakeMutBor := by
  induction v <;> simp_all [toSymbolicVal, Val.canTakeMutBor, LeanDev.LLBC.Val.canTakeMutBor, LeanDev.LLBC.Val.isLLBC]

theorem toSymbolicVal_canTakeImmBor_of_isLLBC {v : LeanDev.LLBC.Val} (hv : v.isLLBC = Bool.true) :
    (toSymbolicVal v).canTakeImmBor = v.canTakeImmBor := by
  induction v <;> simp_all [toSymbolicVal, Val.canTakeImmBor, LeanDev.LLBC.Val.canTakeImmBor, LeanDev.LLBC.Val.isLLBC]

theorem toSymbolicVal_canEndMutBor_of_isLLBC {v : LeanDev.LLBC.Val} (hv : v.isLLBC = Bool.true) :
    (toSymbolicVal v).canEndMutBor = v.canEndMutBor := by
  induction v <;> simp_all [toSymbolicVal, Val.canEndMutBor, LeanDev.LLBC.Val.canEndMutBor, LeanDev.LLBC.Val.isLLBC]

theorem toSymbolicVal_hasOuterLoan_of_isLLBC {v : LeanDev.LLBC.Val} (hv : v.isLLBC = Bool.true) :
    (toSymbolicVal v).hasOuterLoan = v.hasOuterLoan := by
  induction v <;> simp_all [toSymbolicVal, Val.hasOuterLoan, LeanDev.LLBC.Val.hasOuterLoan, LeanDev.LLBC.Val.isLLBC]

theorem toSymbolicVal_canOverwriteInAssign_of_isLLBC {v : LeanDev.LLBC.Val} (hv : v.isLLBC = Bool.true) :
    (toSymbolicVal v).canOverwriteInAssign = v.canOverwriteInAssign .llbc := by
  simp [Val.canOverwriteInAssign, LeanDev.LLBC.Val.canOverwriteInAssign,
    toSymbolicVal_hasOuterLoan_of_isLLBC hv]

theorem toSymbolicVal_containsLoan_of_isLLBC {v : LeanDev.LLBC.Val} (hv : v.isLLBC = Bool.true) (ℓ : Loan) :
    (toSymbolicVal v).containsLoan ℓ = v.containsLoan ℓ := by
  induction v <;> simp_all [toSymbolicVal, Val.containsLoan, LeanDev.LLBC.Val.containsLoan, LeanDev.LLBC.Val.isLLBC]

theorem toSymbolicVal_containsBorrowShrRes_of_isLLBC {v : LeanDev.LLBC.Val}
    (hv : v.isLLBC = Bool.true) (ℓ : Loan) :
    (toSymbolicVal v).containsBorrowShrRes ℓ = v.containsBorrowShrRes ℓ := by
  induction v <;> simp_all [toSymbolicVal, Val.containsBorrowShrRes, LeanDev.LLBC.Val.containsBorrowShrRes, LeanDev.LLBC.Val.isLLBC]

theorem toSymbolicVal_stripLoans_of_isLLBC {v : LeanDev.LLBC.Val} (hv : v.isLLBC = Bool.true) :
    (toSymbolicVal v).stripLoans = toSymbolicVal v.stripLoansAndLocs := by
  induction v <;> simp_all [toSymbolicVal, Val.stripLoans, LeanDev.LLBC.Val.stripLoansAndLocs, LeanDev.LLBC.Val.isLLBC]

/-! ### Hole Translations -/

/-- Translate a `ValStep` from `LeanDev.LLBC` to `LeanDev.LLBCSharp` (returns `none` on `.loc`). -/
def toSymbolicValStep? : LeanDev.LLBC.ValStep → Option LeanDev.LLBCSharp.ValStep
  | .fst => some .fst
  | .snd => some .snd
  | .left => some .left
  | .right => some .right
  | .borrowMut => some .borrowMut
  | .loanShr => some .loanShr
  | .loc => none

/-- OfSymbolic a `ValStep` from `LeanDev.LLBCSharp` to `LeanDev.LLBC`. -/
def ofSymbolicValStep : LeanDev.LLBCSharp.ValStep → LeanDev.LLBC.ValStep
  | .fst => .fst
  | .snd => .snd
  | .left => .left
  | .right => .right
  | .borrowMut => .borrowMut
  | .loanShr => .loanShr

@[simp]
theorem toSymbolicValStep?_ofSymbolicValStep (δ : LeanDev.LLBCSharp.ValStep) :
    toSymbolicValStep? (ofSymbolicValStep δ) = some δ := by
  cases δ <;> rfl

@[simp]
theorem ofSymbolicValStep_isBorrowed (δ : LeanDev.LLBCSharp.ValStep) :
    (ofSymbolicValStep δ).isBorrowed = δ.isBorrowed := by
  cases δ <;> rfl

@[simp]
theorem ofSymbolicValStep_isShared (δ : LeanDev.LLBCSharp.ValStep) :
    (ofSymbolicValStep δ).isShared = δ.isShared := by
  cases δ <;> rfl

/-- Translate a `Hole` from `LeanDev.LLBC` to `LeanDev.LLBCSharp`. -/
def toSymbolicHole? : LeanDev.LLBC.Hole → Option LeanDev.LLBCSharp.Hole
  | .id i => some (.id (toSymbolicIdent i))
  | .step h δ =>
    match toSymbolicHole? h, toSymbolicValStep? δ with
    | some h', some δ' => some (.step h' δ')
    | _, _ => none

/-- OfSymbolic an environment hole (`h.insideAbs = false`) from `LeanDev.LLBCSharp` to `LeanDev.LLBC`. -/
def ofSymbolicHole : LeanDev.LLBCSharp.Hole → LeanDev.LLBC.Hole
  | .id i => .id (ofSymbolicIdent i)
  | .abs absId _ => .id (.unnamed absId)
  | .step h δ => .step (ofSymbolicHole h) (ofSymbolicValStep δ)

theorem toSymbolicHole?_ofSymbolicHole_of_not_insideAbs {h : LeanDev.LLBCSharp.Hole}
    (hnotAbs : h.insideAbs = Bool.false) :
    toSymbolicHole? (ofSymbolicHole h) = some h := by
  induction h <;> simp_all [Hole.insideAbs, ofSymbolicHole, toSymbolicHole?]

theorem ofSymbolicHole_insideBorrowedValue_of_not_insideAbs {h : LeanDev.LLBCSharp.Hole}
    (hnotAbs : h.insideAbs = Bool.false) :
    (ofSymbolicHole h).insideBorrowedValue = h.insideBorrowedValue := by
  induction h <;> simp_all [Hole.insideAbs, ofSymbolicHole, Hole.insideBorrowedValue, LeanDev.LLBC.Hole.insideBorrowedValue]

theorem ofSymbolicHole_insideSharedValue_of_not_insideAbs {h : LeanDev.LLBCSharp.Hole}
    (hnotAbs : h.insideAbs = Bool.false) :
    (ofSymbolicHole h).insideSharedValue = h.insideSharedValue := by
  induction h <;> simp_all [Hole.insideAbs, ofSymbolicHole, Hole.insideSharedValue, LeanDev.LLBC.Hole.insideSharedValue]

/-! ### State Conversion to symbolic, Conversion to concrete, and Pointwise Lookup Lemmas -/

/-- ToSymbolic an `LLBC` state (`LeanDev.LLBC.State`) to an `LLBCSharp` state (`LeanDev.LLBCSharp.State`). -/
def toSymbolicState (Ω : LeanDev.LLBC.State) : LeanDev.LLBCSharp.State :=
  { env := Iris.Std.PartialMap.map (M := LeanDev.LLBCSharp.StateF) toSymbolicVal
      (Iris.Std.FiniteMap.kmap (M := LeanDev.LLBC.StateF) (M' := LeanDev.LLBCSharp.StateF) toSymbolicIdent Ω)
    abs := [] }

/-- OfSymbolic an `LLBCSharp` state (`LeanDev.LLBCSharp.State`) to an `LLBC` state (`LeanDev.LLBC.State`). -/
def ofSymbolicState (Ω : LeanDev.LLBCSharp.State) : LeanDev.LLBC.State :=
  Iris.Std.PartialMap.map (M := LeanDev.LLBC.StateF) ofSymbolicVal
    (Iris.Std.FiniteMap.kmap (M := LeanDev.LLBCSharp.StateF) (M' := LeanDev.LLBC.StateF) ofSymbolicIdent Ω.env)

/-- Partial state translation returning `some (toSymbolicState Ω)` iff all bindings in `Ω` are pure `LLBC`. -/
def toSymbolicState? (Ω : LeanDev.LLBC.State) : Option LeanDev.LLBCSharp.State :=
  if (Iris.Std.FiniteMap.toList (M := LeanDev.LLBC.StateF) Ω).all (fun kv => kv.2.isLLBC) then
    some (toSymbolicState Ω)
  else
    none

/-- Partial reverse state translation returning `some (ofSymbolicState Ω)` iff `Ω` is concrete (`abs = []` and all values concrete). -/
def ofSymbolicState? (Ω : LeanDev.LLBCSharp.State) : Option LeanDev.LLBC.State :=
  if Ω.abs.isEmpty && (Iris.Std.FiniteMap.toList (M := LeanDev.LLBCSharp.StateF) Ω.env).all (fun kv => kv.2.isConcrete) then
    some (ofSymbolicState Ω)
  else
    none

theorem get?_kmap_toSymbolicIdent (Ω : LeanDev.LLBC.State) (id : LeanDev.LLBCSharp.Ident) :
    Iris.Std.PartialMap.get? (M := LeanDev.LLBCSharp.StateF)
      (Iris.Std.FiniteMap.kmap (M := LeanDev.LLBC.StateF) (M' := LeanDev.LLBCSharp.StateF) toSymbolicIdent Ω) id =
      Ω (ofSymbolicIdent id) := by
  have hnodup := Iris.Std.LawfulFiniteMap.noDupKeys_map_key toSymbolicIdent_injective
    (Iris.Std.LawfulFiniteMap.toList_noDupKeys (M := LeanDev.LLBC.StateF) (m := Ω))
  cases hget : Ω (ofSymbolicIdent id) with
  | some v =>
    refine Iris.Std.LawfulPartialMap.get?_ofList_some ?_ hnodup
    exact List.mem_map.mpr ⟨(ofSymbolicIdent id, v), Iris.Std.LawfulFiniteMap.toList_get.mpr hget, by simp⟩
  | none =>
    refine Iris.Std.LawfulPartialMap.get?_ofList_none ?_ hnodup
    rintro ⟨v, hv⟩
    obtain ⟨⟨k, v'⟩, hk, heq⟩ := List.mem_map.mp hv
    cases heq
    have hget' : Ω k = some v' := Iris.Std.LawfulFiniteMap.toList_get.mp hk
    simp [hget'] at hget

theorem get?_kmap_ofSymbolicIdent (env : LeanDev.LLBCSharp.Env) (id : LeanDev.LLBC.Ident) :
    Iris.Std.PartialMap.get? (M := LeanDev.LLBC.StateF)
      (Iris.Std.FiniteMap.kmap (M := LeanDev.LLBCSharp.StateF) (M' := LeanDev.LLBC.StateF) ofSymbolicIdent env) id =
      Iris.Std.PartialMap.get? (M := LeanDev.LLBCSharp.StateF) env (toSymbolicIdent id) := by
  have hnodup := Iris.Std.LawfulFiniteMap.noDupKeys_map_key ofSymbolicIdent_injective
    (Iris.Std.LawfulFiniteMap.toList_noDupKeys (M := LeanDev.LLBCSharp.StateF) (m := env))
  cases hget : Iris.Std.PartialMap.get? (M := LeanDev.LLBCSharp.StateF) env (toSymbolicIdent id) with
  | some v =>
    refine Iris.Std.LawfulPartialMap.get?_ofList_some ?_ hnodup
    exact List.mem_map.mpr ⟨(toSymbolicIdent id, v), Iris.Std.LawfulFiniteMap.toList_get.mpr hget, by simp⟩
  | none =>
    refine Iris.Std.LawfulPartialMap.get?_ofList_none ?_ hnodup
    rintro ⟨v, hv⟩
    obtain ⟨⟨k, v'⟩, hk, heq⟩ := List.mem_map.mp hv
    cases heq
    have hget' : Iris.Std.PartialMap.get? (M := LeanDev.LLBCSharp.StateF) env k = some v' :=
      Iris.Std.LawfulFiniteMap.toList_get.mp hk
    simp [hget'] at hget

@[simp]
theorem toSymbolicState_abs (Ω : LeanDev.LLBC.State) :
    (toSymbolicState Ω).abs = [] := rfl

@[simp]
theorem toSymbolicState_apply (Ω : LeanDev.LLBC.State) (id : LeanDev.LLBCSharp.Ident) :
    (toSymbolicState Ω) id = (Ω (ofSymbolicIdent id)).map toSymbolicVal := by
  change Iris.Std.PartialMap.get? (M := LeanDev.LLBCSharp.StateF) (toSymbolicState Ω).env id = _
  simp only [toSymbolicState, Iris.Std.LawfulPartialMap.get?_map, get?_kmap_toSymbolicIdent]

@[simp]
theorem ofSymbolicState_apply (Ω : LeanDev.LLBCSharp.State) (id : LeanDev.LLBC.Ident) :
    (ofSymbolicState Ω) id = (Ω (toSymbolicIdent id)).map ofSymbolicVal := by
  change Iris.Std.PartialMap.get? (M := LeanDev.LLBC.StateF) (ofSymbolicState Ω) id = _
  simp only [ofSymbolicState, Iris.Std.LawfulPartialMap.get?_map, get?_kmap_ofSymbolicIdent]
  rfl

theorem toSymbolicState_isConcrete (Ω : LeanDev.LLBC.State) :
    (toSymbolicState Ω).isConcrete := by
  refine ⟨rfl, ?_⟩
  intro id v h
  simp only [toSymbolicState_apply, Option.map_eq_some_iff] at h
  obtain ⟨v₀, _, rfl⟩ := h
  exact toSymbolicVal_isConcrete v₀

theorem ofSymbolicState_isLLBC (Ω : LeanDev.LLBCSharp.State) :
    (ofSymbolicState Ω).isLLBC := by
  intro id v h
  simp only [ofSymbolicState_apply, Option.map_eq_some_iff] at h
  obtain ⟨v₀, _, rfl⟩ := h
  exact ofSymbolicVal_isLLBC v₀

theorem ofSymbolicState_toSymbolicState_of_isLLBC {Ω : LeanDev.LLBC.State} (hΩ : Ω.isLLBC) :
    ofSymbolicState (toSymbolicState Ω) = Ω := by
  ext id
  simp only [ofSymbolicState_apply, toSymbolicState_apply, ofSymbolicIdent_toSymbolicIdent]
  cases h : Ω id with
  | none => rfl
  | some v =>
    simp [ofSymbolicVal_toSymbolicVal_of_isLLBC (hΩ id v h)]

theorem toSymbolicState_ofSymbolicState_of_isConcrete {Ω : LeanDev.LLBCSharp.State} (hΩ : Ω.isConcrete) :
    toSymbolicState (ofSymbolicState Ω) = Ω := by
  apply State.ext
  · intro id
    simp only [toSymbolicState_apply, ofSymbolicState_apply, toSymbolicIdent_ofSymbolicIdent]
    cases h : Ω id with
    | none => rfl
    | some v =>
      simp [toSymbolicVal_ofSymbolicVal_of_isConcrete (hΩ.2 id v h)]
  · exact hΩ.1.symm

private theorem beq_toSymbolicIdent (id' : Ident) (id : LeanDev.LLBC.Ident) :
    (id' == toSymbolicIdent id) = (ofSymbolicIdent id' == id) := by
  rw [Bool.eq_iff_iff, beq_iff_eq, beq_iff_eq]
  exact ⟨fun h => by simpa using congrArg ofSymbolicIdent h, fun h => by simpa using congrArg toSymbolicIdent h⟩

private theorem beq_ofSymbolicIdent (id' : LeanDev.LLBC.Ident) (id : Ident) :
    (id' == ofSymbolicIdent id) = (toSymbolicIdent id' == id) := by
  simpa using (beq_toSymbolicIdent (toSymbolicIdent id') (ofSymbolicIdent id)).symm

@[simp]
theorem toSymbolicState_set (Ω : LeanDev.LLBC.State) (id : LeanDev.LLBC.Ident) (w : LeanDev.LLBC.Val) :
    toSymbolicState (Ω.set id w) = (toSymbolicState Ω).set (toSymbolicIdent id) (toSymbolicVal w) := by
  refine State.ext (fun id' => ?_) rfl
  simp only [toSymbolicState_apply, State.set_apply, LeanDev.LLBC.State.set_apply, beq_toSymbolicIdent]
  split <;> rfl

@[simp]
theorem ofSymbolicState_set (Ω : LeanDev.LLBCSharp.State) (id : LeanDev.LLBCSharp.Ident) (w : LeanDev.LLBCSharp.Val) :
    ofSymbolicState (Ω.set id w) = (ofSymbolicState Ω).set (ofSymbolicIdent id) (ofSymbolicVal w) := by
  ext id'
  simp only [ofSymbolicState_apply, State.set_apply, LeanDev.LLBC.State.set_apply, beq_ofSymbolicIdent]
  split <;> rfl

@[simp]
theorem toSymbolicState_erase (Ω : LeanDev.LLBC.State) (id : LeanDev.LLBC.Ident) :
    toSymbolicState (Ω.erase id) = (toSymbolicState Ω).erase (toSymbolicIdent id) := by
  refine State.ext (fun id' => ?_) rfl
  simp only [toSymbolicState_apply, State.erase_apply, LeanDev.LLBC.State.erase_apply, beq_toSymbolicIdent]
  split <;> rfl

@[simp]
theorem ofSymbolicState_erase (Ω : LeanDev.LLBCSharp.State) (id : LeanDev.LLBCSharp.Ident) :
    ofSymbolicState (Ω.erase id) = (ofSymbolicState Ω).erase (ofSymbolicIdent id) := by
  ext id'
  simp only [ofSymbolicState_apply, State.erase_apply, LeanDev.LLBC.State.erase_apply, beq_ofSymbolicIdent]
  split <;> rfl

@[simp]
theorem toSymbolicState_inDom (Ω : LeanDev.LLBC.State) (x : Var) :
    (toSymbolicState Ω).inDom x ↔ Ω.inDom x := by
  simp [State.inDom, LeanDev.LLBC.State.inDom, ofSymbolicIdent]

@[simp]
theorem toSymbolicState_freshVarShift (Ω : LeanDev.LLBC.State) :
    (toSymbolicState Ω).freshVarShift = Ω.freshVarShift := by
  apply Nat.le_antisymm
  · rw [State.freshVarShift_le_iff]
    intro x hx
    simp only [toSymbolicState_apply, ofSymbolicIdent, Option.isSome_map] at hx
    exact (LeanDev.LLBC.State.freshVarShift_le_iff Ω Ω.freshVarShift).mp (Nat.le_refl _) x hx
  · rw [LeanDev.LLBC.State.freshVarShift_le_iff]
    intro x hx
    apply (State.freshVarShift_le_iff (toSymbolicState Ω) (toSymbolicState Ω).freshVarShift).mp (Nat.le_refl _) x
    simpa [toSymbolicState_apply, ofSymbolicIdent] using hx

@[simp]
theorem ofSymbolicState_freshVarShift (Ω : LeanDev.LLBCSharp.State) :
    (ofSymbolicState Ω).freshVarShift = Ω.freshVarShift := by
  apply Nat.le_antisymm
  · rw [LeanDev.LLBC.State.freshVarShift_le_iff]
    intro x hx
    simp only [ofSymbolicState_apply, toSymbolicIdent, Option.isSome_map] at hx
    exact (State.freshVarShift_le_iff Ω Ω.freshVarShift).mp (Nat.le_refl _) x hx
  · rw [State.freshVarShift_le_iff]
    intro x hx
    apply (LeanDev.LLBC.State.freshVarShift_le_iff (ofSymbolicState Ω) (ofSymbolicState Ω).freshVarShift).mp (Nat.le_refl _) x
    simpa [ofSymbolicState_apply, toSymbolicIdent] using hx

theorem toSymbolicState_containsLoan_iff_of_isLLBC {Ω : LeanDev.LLBC.State} (hΩ : Ω.isLLBC) (ℓ : Loan) :
    (toSymbolicState Ω).containsLoan ℓ ↔ Ω.containsLoan ℓ := by
  simp only [State.containsLoan, LeanDev.LLBC.State.containsLoan, toSymbolicState_abs,
    List.not_mem_nil, false_and, exists_false, or_false, toSymbolicState_apply, Option.map_eq_some_iff]
  refine ⟨?_, ?_⟩
  · rintro ⟨id, _, ⟨v₀, hv₀, rfl⟩, hloan⟩
    exact ⟨ofSymbolicIdent id, v₀, hv₀, by rwa [toSymbolicVal_containsLoan_of_isLLBC (hΩ _ _ hv₀)] at hloan⟩
  · rintro ⟨id, v₀, hv₀, hloan⟩
    exact ⟨toSymbolicIdent id, _, ⟨v₀, by simp [hv₀], rfl⟩, by rwa [toSymbolicVal_containsLoan_of_isLLBC (hΩ _ _ hv₀)]⟩

theorem toSymbolicState_freshLoan_iff_of_isLLBC {Ω : LeanDev.LLBC.State} (hΩ : Ω.isLLBC) (ℓ : Loan) :
    (toSymbolicState Ω).FreshLoan ℓ ↔ Ω.FreshLoan ℓ :=
  not_congr (toSymbolicState_containsLoan_iff_of_isLLBC hΩ ℓ)

theorem toSymbolicState_containsBorrowShrRes_iff_of_isLLBC {Ω : LeanDev.LLBC.State} (hΩ : Ω.isLLBC) (ℓ : Loan) :
    (toSymbolicState Ω).containsBorrowShrRes ℓ ↔ Ω.containsBorrowShrRes ℓ := by
  simp only [State.containsBorrowShrRes, LeanDev.LLBC.State.containsBorrowShrRes, toSymbolicState_abs,
    List.not_mem_nil, false_and, exists_false, or_false, toSymbolicState_apply, Option.map_eq_some_iff]
  refine ⟨?_, ?_⟩
  · rintro ⟨id, _, ⟨v₀, hv₀, rfl⟩, hbor⟩
    exact ⟨ofSymbolicIdent id, v₀, hv₀, by rwa [toSymbolicVal_containsBorrowShrRes_of_isLLBC (hΩ _ _ hv₀)] at hbor⟩
  · rintro ⟨id, v₀, hv₀, hbor⟩
    exact ⟨toSymbolicIdent id, _, ⟨v₀, by simp [hv₀], rfl⟩, by rwa [toSymbolicVal_containsBorrowShrRes_of_isLLBC (hΩ _ _ hv₀)]⟩

/-! ### Lookup and Update Coincidence on Holes -/

theorem toSymbolicState_lookup_ofSymbolicHole {Ω : LeanDev.LLBC.State} {h : LeanDev.LLBCSharp.Hole}
    (hnotAbs : h.insideAbs = Bool.false) :
    (toSymbolicState Ω).lookup h = (Ω.lookup (ofSymbolicHole h)).map toSymbolicVal := by
  induction h with
  | id i => simp [State.lookup, LeanDev.LLBC.State.lookup, ofSymbolicHole]
  | abs _ _ => simp [Hole.insideAbs] at hnotAbs
  | step h δ ih =>
    simp [Hole.insideAbs] at hnotAbs
    cases δ <;> simp only [State.lookup, LeanDev.LLBC.State.lookup, ofSymbolicHole, ofSymbolicValStep, ih hnotAbs] <;>
      cases Ω.lookup (ofSymbolicHole h) <;> try rfl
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

theorem lookup_toSymbolicHole?_of_isLLBC {Ω : LeanDev.LLBC.State} (hΩ : Ω.isLLBC)
    {h : LeanDev.LLBC.Hole} {v : LeanDev.LLBC.Val}
    (hlook : Ω.lookup h = some v) :
    ∃ h', h'.insideAbs = Bool.false ∧ ofSymbolicHole h' = h ∧
      (toSymbolicState Ω).lookup h' = some (toSymbolicVal v) := by
  suffices ∃ h', h'.insideAbs = Bool.false ∧ ofSymbolicHole h' = h by
    obtain ⟨h', hnotAbs, hdec⟩ := this
    exact ⟨h', hnotAbs, hdec, by rw [toSymbolicState_lookup_ofSymbolicHole hnotAbs, hdec, hlook]; rfl⟩
  induction h generalizing v with
  | id i => exact ⟨.id (toSymbolicIdent i), rfl, by simp [ofSymbolicHole]⟩
  | step h δ ih =>
    cases δ <;> simp only [LeanDev.LLBC.State.lookup] at hlook <;>
      (split at hlook <;> try contradiction)
    · obtain ⟨h', hnotAbs, hdec⟩ := ih ‹_›; exact ⟨.step h' .fst, hnotAbs, by simp [ofSymbolicHole, ofSymbolicValStep, hdec]⟩
    · obtain ⟨h', hnotAbs, hdec⟩ := ih ‹_›; exact ⟨.step h' .snd, hnotAbs, by simp [ofSymbolicHole, ofSymbolicValStep, hdec]⟩
    · obtain ⟨h', hnotAbs, hdec⟩ := ih ‹_›; exact ⟨.step h' .left, hnotAbs, by simp [ofSymbolicHole, ofSymbolicValStep, hdec]⟩
    · obtain ⟨h', hnotAbs, hdec⟩ := ih ‹_›; exact ⟨.step h' .right, hnotAbs, by simp [ofSymbolicHole, ofSymbolicValStep, hdec]⟩
    · obtain ⟨h', hnotAbs, hdec⟩ := ih ‹_›; exact ⟨.step h' .borrowMut, hnotAbs, by simp [ofSymbolicHole, ofSymbolicValStep, hdec]⟩
    · obtain ⟨h', hnotAbs, hdec⟩ := ih ‹_›; exact ⟨.step h' .loanShr, hnotAbs, by simp [ofSymbolicHole, ofSymbolicValStep, hdec]⟩
    · have hv := lookup_isLLBC_aux hΩ ‹_›; simp [LeanDev.LLBC.Val.isLLBC] at hv

theorem toSymbolicState_update_ofSymbolicHole {Ω : LeanDev.LLBC.State} {h : LeanDev.LLBCSharp.Hole}
    (hnotAbs : h.insideAbs = Bool.false) (w : LeanDev.LLBC.Val) :
    (toSymbolicState Ω).update h (toSymbolicVal w) =
      (Ω.update (ofSymbolicHole h) w).map toSymbolicState := by
  induction h generalizing w with
  | id i => simp [State.update, LeanDev.LLBC.State.update, ofSymbolicHole]
  | abs _ _ => simp [Hole.insideAbs] at hnotAbs
  | step h δ ih =>
    simp [Hole.insideAbs] at hnotAbs
    cases δ <;> simp only [State.update, LeanDev.LLBC.State.update, ofSymbolicHole, ofSymbolicValStep,
      toSymbolicState_lookup_ofSymbolicHole hnotAbs] <;>
      cases Ω.lookup (ofSymbolicHole h) <;> try rfl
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
    {h : Hole} {w : Val} (hlook : (toSymbolicState Ω).lookup h = some w) :
    h.insideAbs = Bool.false ∧
      ∃ v, v.isLLBC = Bool.true ∧ Ω.lookup (ofSymbolicHole h) = some v ∧ w = toSymbolicVal v := by
  have hnotAbs := State.lookup_insideAbs_false_of_abs_nil rfl hlook
  rw [toSymbolicState_lookup_ofSymbolicHole hnotAbs, Option.map_eq_some_iff] at hlook
  obtain ⟨v, hv, rfl⟩ := hlook
  exact ⟨hnotAbs, v, lookup_isLLBC_aux hΩ hv, hv, rfl⟩

private theorem lookup_ofSymbolic {Ω : LeanDev.LLBC.State} (hΩ : Ω.isLLBC)
    {h : Hole} {w : Val} (hlook : (toSymbolicState Ω).lookup h = some w) :
    h.insideAbs = Bool.false ∧ w.isConcrete = Bool.true ∧
      toSymbolicVal (ofSymbolicVal w) = w ∧ Ω.lookup (ofSymbolicHole h) = some (ofSymbolicVal w) := by
  obtain ⟨hnotAbs, v, hv, hlook_v, rfl⟩ := lookup_inv hΩ hlook
  rw [ofSymbolicVal_toSymbolicVal_of_isLLBC hv]
  exact ⟨hnotAbs, toSymbolicVal_isConcrete v, rfl, hlook_v⟩

private theorem lookup_toSymbolic {Ω : LeanDev.LLBC.State}
    {h' : Hole} (hnotAbs : h'.insideAbs = Bool.false) {v : LeanDev.LLBC.Val}
    (hlook : Ω.lookup (ofSymbolicHole h') = some v) :
    (toSymbolicState Ω).lookup h' = some (toSymbolicVal v) := by
  rw [toSymbolicState_lookup_ofSymbolicHole hnotAbs, hlook]; rfl

private theorem update_inv {Ω : LeanDev.LLBC.State} (hΩ : Ω.isLLBC)
    {h : Hole} (hnotAbs : h.insideAbs = Bool.false) {w : LeanDev.LLBC.Val} (hw : w.isLLBC = Bool.true)
    {S' : State} (hupd : (toSymbolicState Ω).update h (toSymbolicVal w) = some S') :
    ∃ Ω', Ω'.isLLBC ∧ S' = toSymbolicState Ω' ∧ Ω.update (ofSymbolicHole h) w = some Ω' := by
  rw [toSymbolicState_update_ofSymbolicHole hnotAbs, Option.map_eq_some_iff] at hupd
  obtain ⟨Ω', hupd', rfl⟩ := hupd
  exact ⟨Ω', update_isLLBC_aux hΩ hw hupd', rfl, hupd'⟩

private theorem update_ofSymbolic {Ω : LeanDev.LLBC.State} (hΩ : Ω.isLLBC)
    {h : Hole} (hnotAbs : h.insideAbs = Bool.false) {w_s : Val} (hw_s : w_s.isConcrete = Bool.true)
    {S' : State} (hupd : (toSymbolicState Ω).update h w_s = some S') :
    ∃ Ω', Ω'.isLLBC ∧ S' = toSymbolicState Ω' ∧ Ω.update (ofSymbolicHole h) (ofSymbolicVal w_s) = some Ω' := by
  rw [← toSymbolicVal_ofSymbolicVal_of_isConcrete hw_s] at hupd
  exact update_inv hΩ hnotAbs (ofSymbolicVal_isLLBC w_s) hupd

private theorem update_toSymbolic {Ω Ω' : LeanDev.LLBC.State} (hΩ : Ω.isLLBC)
    {h' : Hole} (hnotAbs : h'.insideAbs = Bool.false) {w : LeanDev.LLBC.Val} (hw : w.isLLBC = Bool.true)
    (hupd : Ω.update (ofSymbolicHole h') w = some Ω') :
    Ω'.isLLBC ∧ (toSymbolicState Ω).update h' (toSymbolicVal w) = some (toSymbolicState Ω') := by
  refine ⟨update_isLLBC_aux hΩ hw hupd, ?_⟩
  rw [toSymbolicState_update_ofSymbolicHole hnotAbs, hupd]; rfl

/-! ### 3.1 `ResolvePlace` and `ReadPlace` Coincidence -/

theorem ResolvePlace.to_llbc {Ω : LeanDev.LLBC.State} (hΩ : Ω.isLLBC) {k : Cap} {p : Place} {h : Hole}
    (hres : ResolvePlace (toSymbolicState Ω) k p h) :
    h.insideAbs = Bool.false ∧
      LeanDev.LLBC.ResolvePlace .llbc Ω (ofSymbolicCap k) (ofSymbolicPlace p) (ofSymbolicHole h) := by
  refine @ResolvePlace.rec (toSymbolicState Ω)
    (fun k p h _ => h.insideAbs = Bool.false ∧
      LeanDev.LLBC.ResolvePlace .llbc Ω (ofSymbolicCap k) (ofSymbolicPlace p) (ofSymbolicHole h))
    (fun k p h _ => h.insideAbs = Bool.false ∧
      LeanDev.LLBC.ResolvePlaceIn .llbc Ω (ofSymbolicCap k) (ofSymbolicPlace p) (ofSymbolicHole h))
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ k p h hres
  · intro k x τ hdom; exact ⟨rfl, .base ((toSymbolicState_inDom Ω x).mp hdom)⟩
  · intro _ _ _ _ _ _ hlook ⟨hnotAbs, ih⟩
    exact ⟨hnotAbs, .projPairFst ih (lookup_ofSymbolic hΩ hlook).2.2.2⟩
  · intro _ _ _ _ _ _ hlook hfst ⟨hnotAbs, ih⟩
    exact ⟨hnotAbs, .projPairSnd ih (lookup_ofSymbolic hΩ hlook).2.2.2 (by simpa using hfst)⟩
  · intro _ _ _ _ _ _ hlook ⟨hnotAbs, ih⟩
    exact ⟨hnotAbs, .projSumLeft ih (lookup_ofSymbolic hΩ hlook).2.2.2⟩
  · intro _ _ _ _ _ _ hlook ⟨hnotAbs, ih⟩
    exact ⟨hnotAbs, .projSumRight ih (lookup_ofSymbolic hΩ hlook).2.2.2⟩
  · intro k _ _ _ _ hk _ hlook ⟨hnotAbs, ih⟩
    exact ⟨hnotAbs, .derefMutBorrow (Or.inl rfl) (by rcases hk with rfl | rfl <;> simp [ofSymbolicCap]) ih (lookup_ofSymbolic hΩ hlook).2.2.2⟩
  · intro _ _ _ _ _ _ hlook hloan ⟨_, ih⟩
    obtain ⟨hnotAbs_loan, _, _, hloan_llbc⟩ := lookup_ofSymbolic hΩ hloan
    exact ⟨hnotAbs_loan, .derefSharedBorrow (Or.inl rfl) ih (lookup_ofSymbolic hΩ hlook).2.2.2 hloan_llbc⟩
  · intro _ _ _ _ ⟨hnotAbs, ih⟩; exact ⟨hnotAbs, .sub ih⟩
  · intro _ _ _ _ _ hlook ⟨hnotAbs, ih⟩
    exact ⟨hnotAbs, .sharedLoan (Or.inl rfl) ih (lookup_ofSymbolic hΩ hlook).2.2.2⟩

theorem ResolvePlace.of_llbc {Ω : LeanDev.LLBC.State} (hΩ : Ω.isLLBC)
    {k : LeanDev.LLBC.Cap} {p : LeanDev.LLBC.Place} {h : LeanDev.LLBC.Hole}
    (hres : LeanDev.LLBC.ResolvePlace .llbc Ω k p h) :
    ∃ h', h'.insideAbs = Bool.false ∧ ofSymbolicHole h' = h ∧
      ResolvePlace (toSymbolicState Ω) (toSymbolicCap k) (toSymbolicPlace p) h' := by
  refine @LeanDev.LLBC.ResolvePlace.rec .llbc Ω
    (fun k p h _ => ∃ h', h'.insideAbs = Bool.false ∧ ofSymbolicHole h' = h ∧
      ResolvePlace (toSymbolicState Ω) (toSymbolicCap k) (toSymbolicPlace p) h')
    (fun k p h _ => ∃ h', h'.insideAbs = Bool.false ∧ ofSymbolicHole h' = h ∧
      ResolvePlaceIn (toSymbolicState Ω) (toSymbolicCap k) (toSymbolicPlace p) h')
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ k p h hres
  · intro k x τ hdom; exact ⟨.id (.var x), rfl, rfl, .base ((toSymbolicState_inDom Ω x).mpr hdom)⟩
  · intro _ _ _ _ _ _ hlook ⟨h', hnotAbs, hdec, ih⟩; subst hdec
    exact ⟨.step h' .fst, hnotAbs, rfl, .projPairFst ih (lookup_toSymbolic hnotAbs hlook)⟩
  · intro _ p _ _ _ _ hlook hfst ⟨h', hnotAbs, hdec, ih⟩; subst hdec
    have hp := lookup_isLLBC_aux hΩ hlook; simp [LeanDev.LLBC.Val.isLLBC] at hp
    exact ⟨.step h' .snd, hnotAbs, rfl, .projPairSnd ih (lookup_toSymbolic hnotAbs hlook)
      (by simpa [toSymbolicVal_sizeof_of_isLLBC hp.1] using hfst)⟩
  · intro _ _ _ _ _ _ hlook ⟨h', hnotAbs, hdec, ih⟩; subst hdec
    exact ⟨.step h' .left, hnotAbs, rfl, .projSumLeft ih (lookup_toSymbolic hnotAbs hlook)⟩
  · intro _ _ _ _ _ _ hlook ⟨h', hnotAbs, hdec, ih⟩; subst hdec
    exact ⟨.step h' .right, hnotAbs, rfl, .projSumRight ih (lookup_toSymbolic hnotAbs hlook)⟩
  · intro k _ _ _ _ _ hk _ hlook ⟨h', hnotAbs, hdec, ih⟩; subst hdec
    exact ⟨.step h' .borrowMut, hnotAbs, rfl, .derefMutBorrow
      (by rcases hk with rfl | rfl <;> simp [toSymbolicCap]) ih (lookup_toSymbolic hnotAbs hlook)⟩
  · intro _ _ _ _ _ _ _ hlook hloan ⟨h', hnotAbs, hdec, ih⟩; subst hdec
    obtain ⟨h_loan', hnotAbs_loan, hdec_loan, hloan'⟩ := lookup_toSymbolicHole?_of_isLLBC hΩ hloan
    exact ⟨h_loan', hnotAbs_loan, hdec_loan, .derefSharedBorrow ih (lookup_toSymbolic hnotAbs hlook) hloan'⟩
  · intro _ _ _ _ _ _ hm; simp at hm
  · intro _ _ _ _ _ _ hm; simp at hm
  · intro _ _ _ _ _ hm; simp at hm
  · intro _ _ _ _ ⟨h', hnotAbs, hdec, ih⟩; exact ⟨h', hnotAbs, hdec, .sub ih⟩
  · intro _ _ _ _ _ _ hlook ⟨h', hnotAbs, hdec, ih⟩; subst hdec
    exact ⟨.step h' .loanShr, hnotAbs, rfl, .sharedLoan ih (lookup_toSymbolic hnotAbs hlook)⟩
  · intro _ _ _ _ hm; simp at hm

theorem ReadPlace.to_llbc {Ω : LeanDev.LLBC.State} (hΩ : Ω.isLLBC)
    {k : Cap} {p : Place} {v : Val}
    (hread : ReadPlace (toSymbolicState Ω) k p v) :
    ∃ v₀, v₀.isLLBC = Bool.true ∧ v = toSymbolicVal v₀ ∧
      LeanDev.LLBC.ReadPlace .llbc Ω (ofSymbolicCap k) (ofSymbolicPlace p) v₀ := by
  rcases hread with ⟨hres, hlook, hsize⟩
  obtain ⟨_, v₀, hv₀, hlook₀, rfl⟩ := lookup_inv hΩ hlook
  exact ⟨v₀, hv₀, rfl, (hres.to_llbc hΩ).2, hlook₀, by simpa [toSymbolicVal_sizeof_of_isLLBC hv₀] using hsize⟩

theorem ReadPlace.of_llbc {Ω : LeanDev.LLBC.State} (hΩ : Ω.isLLBC)
    {k : LeanDev.LLBC.Cap} {p : LeanDev.LLBC.Place} {v : LeanDev.LLBC.Val}
    (hread : LeanDev.LLBC.ReadPlace .llbc Ω k p v) :
    v.isLLBC = Bool.true ∧
      ReadPlace (toSymbolicState Ω) (toSymbolicCap k) (toSymbolicPlace p) (toSymbolicVal v) := by
  rcases hread with ⟨hres, hlook, hsize⟩
  obtain ⟨h', hnotAbs, rfl, hres'⟩ := ResolvePlace.of_llbc hΩ hres
  have hv := lookup_isLLBC_aux hΩ hlook
  exact ⟨hv, hres', lookup_toSymbolic hnotAbs hlook, by simpa [toSymbolicVal_sizeof_of_isLLBC hv] using hsize⟩

theorem ReadPlace.iff_llbc {Ω : LeanDev.LLBC.State} (hΩ : Ω.isLLBC)
    {k : LeanDev.LLBC.Cap} {p : LeanDev.LLBC.Place} {v : LeanDev.LLBC.Val}
    (hv : v.isLLBC = Bool.true) :
    ReadPlace (toSymbolicState Ω) (toSymbolicCap k) (toSymbolicPlace p) (toSymbolicVal v) ↔
      LeanDev.LLBC.ReadPlace .llbc Ω k p v := by
  constructor
  · intro h
    obtain ⟨v₀, hv₀, heq, hread₀⟩ := h.to_llbc hΩ
    have hv_eq : v = v₀ := by
      simpa [ofSymbolicVal_toSymbolicVal_of_isLLBC hv, ofSymbolicVal_toSymbolicVal_of_isLLBC hv₀] using congrArg ofSymbolicVal heq
    simpa [hv_eq] using hread₀
  · exact fun h => (ReadPlace.of_llbc hΩ h).2

/-! ### 3.2 `CopyVal`, `EvalOp`, and `EvalRval` Coincidence -/

theorem CopyVal.to_llbc {Ω : State} {v v' : Val}
    (hcopy : CopyVal .llbc Ω v v') :
    v.isConcrete = Bool.true ∧ v'.isConcrete = Bool.true ∧
      LeanDev.LLBC.CopyVal (ofSymbolicVal v) (ofSymbolicVal v') := by
  induction hcopy with
  | scalar l => exact ⟨rfl, rfl, .scalar (ofSymbolicLit l)⟩
  | sharedBorrow ℓ => exact ⟨rfl, rfl, .sharedBorrow ℓ⟩
  | sharedLoan _ ih => exact ⟨ih.1, ih.2.1, .sharedLoan ih.2.2⟩
  | sumLeft _ ih => exact ⟨ih.1, ih.2.1, .sumLeft ih.2.2⟩
  | sumRight _ ih => exact ⟨ih.1, ih.2.1, .sumRight ih.2.2⟩
  | pair _ _ _ ih₀ ih₁ =>
    exact ⟨by simp [Val.isConcrete, ih₀.1, ih₁.1], by simp [Val.isConcrete, ih₀.2.1, ih₁.2.1],
      .pair ih₀.2.2 ih₁.2.2⟩
  | sym hm => simp at hm

theorem CopyVal.of_llbc {Ω : State} {v v' : LeanDev.LLBC.Val}
    (hv : v.isLLBC = Bool.true) (hcopy : LeanDev.LLBC.CopyVal v v') :
    v'.isLLBC = Bool.true ∧ CopyVal .llbc Ω (toSymbolicVal v) (toSymbolicVal v') := by
  induction hcopy with
  | scalar l => exact ⟨rfl, .scalar (toSymbolicLit l)⟩
  | sharedBorrow ℓ => exact ⟨rfl, .sharedBorrow ℓ⟩
  | ptr _ | loc _ _ => simp [LeanDev.LLBC.Val.isLLBC] at hv
  | sharedLoan _ ih => exact ⟨(ih hv).1, .sharedLoan (ih hv).2⟩
  | sumLeft _ ih => exact ⟨(ih hv).1, .sumLeft (ih hv).2⟩
  | sumRight _ ih => exact ⟨(ih hv).1, .sumRight (ih hv).2⟩
  | pair _ _ ih₀ ih₁ =>
    rename_i v₀ v'₀ v₁ v'₁ _ _
    simp [LeanDev.LLBC.Val.isLLBC] at hv
    refine ⟨by simp [LeanDev.LLBC.Val.isLLBC, (ih₀ hv.1).1, (ih₁ hv.2).1],
      .pair (ih₀ hv.1).2 (ih₁ hv.2).2 ?_⟩
    intro σ hcon
    rw [Val.containsSym_eq_false_of_isConcrete (toSymbolicVal_isConcrete v'₀) σ] at hcon
    contradiction

theorem CopyVal.iff_llbc {Ω : State} {v v' : LeanDev.LLBC.Val}
    (hv : v.isLLBC = Bool.true) (hv' : v'.isLLBC = Bool.true) :
    CopyVal .llbc Ω (toSymbolicVal v) (toSymbolicVal v') ↔ LeanDev.LLBC.CopyVal v v' := by
  refine ⟨fun h => ?_, fun h => (CopyVal.of_llbc hv h).2⟩
  simpa [ofSymbolicVal_toSymbolicVal_of_isLLBC hv, ofSymbolicVal_toSymbolicVal_of_isLLBC hv'] using h.to_llbc.2.2

private theorem EvalOp.to_llbc_ofSymbolic {Ω : LeanDev.LLBC.State} {Ω_s' : State} {op : Operand} {v_s : Val}
    (hΩ : Ω.isLLBC) (heval : EvalOp .llbc (toSymbolicState Ω) op v_s Ω_s') :
    v_s.isConcrete = Bool.true ∧ ∃ Ω', Ω'.isLLBC ∧ Ω_s' = toSymbolicState Ω' ∧
      LeanDev.LLBC.EvalOp .llbc Ω (ofSymbolicOperand op) (ofSymbolicVal v_s) Ω' := by
  generalize hS : toSymbolicState Ω = S at heval
  induction heval generalizing Ω with
  | @move _ _ p h v₀ hres hlook hvalid hupd hsize =>
    subst hS
    obtain ⟨hnotAbs, v_llbc, hv_isLLBC, hlook_llbc, rfl⟩ := lookup_inv hΩ hlook
    obtain ⟨Ω', hΩ', rfl, hupd_llbc⟩ := update_ofSymbolic hΩ hnotAbs rfl hupd
    rw [ofSymbolicVal_toSymbolicVal_of_isLLBC hv_isLLBC]
    refine ⟨toSymbolicVal_isConcrete v_llbc, Ω', hΩ', rfl,
      .move (hres.to_llbc hΩ).2 hlook_llbc ?_ (by simpa [ofSymbolicVal] using hupd_llbc)
        (by simpa [toSymbolicVal_sizeof_of_isLLBC hv_isLLBC] using hsize)⟩
    simpa [Val.canMove, LeanDev.LLBC.Val.canMove, toSymbolicVal_canTakeMutBor_of_isLLBC hv_isLLBC] using hvalid
  | @copy _ _ _ v' hread hcopy =>
    subst hS
    obtain ⟨v₀, hv₀, rfl, hread_llbc⟩ := hread.to_llbc hΩ
    obtain ⟨_, hv'_conc, hcopy_llbc⟩ := hcopy.to_llbc
    rw [ofSymbolicVal_toSymbolicVal_of_isLLBC hv₀] at hcopy_llbc
    exact ⟨hv'_conc, Ω, hΩ, rfl, .copy hread_llbc hcopy_llbc⟩
  | const l =>
    subst hS; exact ⟨rfl, Ω, hΩ, rfl, .const (ofSymbolicLit l)⟩
  | sumLeft _ ih =>
    subst hS
    obtain ⟨hconc, Ω', hΩ', rfl, heval'⟩ := ih hΩ rfl
    exact ⟨hconc, Ω', hΩ', rfl, .sumLeft heval'⟩
  | sumRight _ ih =>
    subst hS
    obtain ⟨hconc, Ω', hΩ', rfl, heval'⟩ := ih hΩ rfl
    exact ⟨hconc, Ω', hΩ', rfl, .sumRight heval'⟩
  | pair _ _ _ ih₀ ih₁ =>
    subst hS
    obtain ⟨hconc₀, Ω₁, hΩ₁, rfl, heval₀⟩ := ih₀ hΩ rfl
    obtain ⟨hconc₁, Ω₂, hΩ₂, rfl, heval₁⟩ := ih₁ hΩ₁ rfl
    exact ⟨by simp [Val.isConcrete, hconc₀, hconc₁], Ω₂, hΩ₂, rfl, .pair heval₀ heval₁⟩

theorem EvalOp.to_llbc {Ω : LeanDev.LLBC.State} {Ω_s' : State} {op : Operand} {v_s : Val}
    (hΩ : Ω.isLLBC) (heval : EvalOp .llbc (toSymbolicState Ω) op v_s Ω_s') :
    ∃ v Ω', v.isLLBC = Bool.true ∧ Ω'.isLLBC ∧
      v_s = toSymbolicVal v ∧ Ω_s' = toSymbolicState Ω' ∧
      LeanDev.LLBC.EvalOp .llbc Ω (ofSymbolicOperand op) v Ω' := by
  obtain ⟨hconc, Ω', hΩ', rfl, heval'⟩ := EvalOp.to_llbc_ofSymbolic hΩ heval
  exact ⟨ofSymbolicVal v_s, Ω', ofSymbolicVal_isLLBC v_s, hΩ',
    (toSymbolicVal_ofSymbolicVal_of_isConcrete hconc).symm, rfl, heval'⟩

theorem EvalOp.of_llbc {Ω Ω' : LeanDev.LLBC.State} {op : LeanDev.LLBC.Operand} {v : LeanDev.LLBC.Val}
    (hΩ : Ω.isLLBC) (heval : LeanDev.LLBC.EvalOp .llbc Ω op v Ω') :
    v.isLLBC = Bool.true ∧ Ω'.isLLBC ∧
      EvalOp .llbc (toSymbolicState Ω) (toSymbolicOperand op) (toSymbolicVal v) (toSymbolicState Ω') := by
  induction heval with
  | @move Ω₀ Ω₁ p h v₀ hres hlook hvalid hupd hsize =>
    have hv₀ := lookup_isLLBC_aux hΩ hlook
    obtain ⟨h', hnotAbs, rfl, hres'⟩ := ResolvePlace.of_llbc hΩ hres
    obtain ⟨hΩ', hupd'⟩ := update_toSymbolic hΩ hnotAbs rfl hupd
    refine ⟨hv₀, hΩ', .move hres' (lookup_toSymbolic hnotAbs hlook) ?_ (by simpa [toSymbolicVal] using hupd')
      (by simpa [toSymbolicVal_sizeof_of_isLLBC hv₀] using hsize)⟩
    simpa [Val.canMove, LeanDev.LLBC.Val.canMove, toSymbolicVal_canTakeMutBor_of_isLLBC hv₀] using hvalid
  | copy hread hcopy =>
    obtain ⟨hv₀, hread'⟩ := ReadPlace.of_llbc hΩ hread
    obtain ⟨hv', hcopy'⟩ := CopyVal.of_llbc hv₀ hcopy
    exact ⟨hv', hΩ, .copy hread' hcopy'⟩
  | const l => exact ⟨rfl, hΩ, .const (toSymbolicLit l)⟩
  | sumLeft _ ih => obtain ⟨hv, hΩ', heval'⟩ := ih hΩ; exact ⟨hv, hΩ', .sumLeft heval'⟩
  | sumRight _ ih => obtain ⟨hv, hΩ', heval'⟩ := ih hΩ; exact ⟨hv, hΩ', .sumRight heval'⟩
  | pair _ _ ih₀ ih₁ =>
    rename_i v₀ v₁ _ _
    obtain ⟨hv₀, hΩ₁, heval₀⟩ := ih₀ hΩ
    obtain ⟨hv₁, hΩ₂, heval₁⟩ := ih₁ hΩ₁
    refine ⟨by simp [LeanDev.LLBC.Val.isLLBC, hv₀, hv₁], hΩ₂, .pair heval₀ heval₁ ?_⟩
    intro σ hcon _
    rw [Val.containsSym_eq_false_of_isConcrete (toSymbolicVal_isConcrete v₀) σ] at hcon
    contradiction

theorem sharedLoanStep_toSymbolic_iff {Ω : LeanDev.LLBC.State} (hΩ : Ω.isLLBC)
    {v : LeanDev.LLBC.Val} (hv : v.isLLBC = Bool.true) {v_s' : Val} {ℓ : Loan} :
    SharedLoanStep (toSymbolicState Ω) (toSymbolicVal v) v_s' ℓ ↔
      ∃ v', v'.isLLBC = Bool.true ∧ v_s' = toSymbolicVal v' ∧
        LeanDev.LLBC.SharedLoanStep Ω v v' ℓ := by
  constructor
  · rintro (⟨v'', hloan, rfl⟩ | ⟨hne, hfresh, rfl⟩)
    · cases v <;> simp [toSymbolicVal] at hloan
      rcases hloan with ⟨rfl, rfl⟩
      exact ⟨_, hv, rfl, Or.inl ⟨_, rfl, rfl⟩⟩
    · refine ⟨.loanShr ℓ v, hv, rfl, Or.inr ⟨fun ℓ₀ v'' hEq => ?_, (toSymbolicState_freshLoan_iff_of_isLLBC hΩ ℓ).mp hfresh, rfl⟩⟩
      subst hEq; exact hne ℓ₀ (toSymbolicVal v'') rfl
  · rintro ⟨v', _, rfl, (⟨v'', rfl, rfl⟩ | ⟨hne, hfresh, rfl⟩)⟩
    · exact Or.inl ⟨toSymbolicVal v'', rfl, rfl⟩
    · refine Or.inr ⟨fun ℓ₀ v'' hEq => ?_, (toSymbolicState_freshLoan_iff_of_isLLBC hΩ ℓ).mpr hfresh, rfl⟩
      cases v <;> simp [toSymbolicVal] at hEq
      rcases hEq with ⟨rfl, rfl⟩; exact hne _ _ rfl

theorem EvalRval.to_llbc {Ω : LeanDev.LLBC.State} {Ω_s' : State} {rv : Rval} {v_s : Val}
    (hΩ : Ω.isLLBC) (heval : EvalRval .llbc (toSymbolicState Ω) rv v_s Ω_s') :
    ∃ v Ω', v.isLLBC = Bool.true ∧ Ω'.isLLBC ∧
      v_s = toSymbolicVal v ∧ Ω_s' = toSymbolicState Ω' ∧
      LeanDev.LLBC.EvalRval .llbc Ω (ofSymbolicRval rv) v Ω' := by
  cases heval with
  | op hop =>
    obtain ⟨v, Ω', hv, hΩ', rfl, rfl, hop_llbc⟩ := hop.to_llbc hΩ
    exact ⟨v, Ω', hv, hΩ', rfl, rfl, .op hop_llbc⟩
  | @mutBorrow _ p h v₀ ℓ τ hres hlook hvalid hfresh hupd hsize =>
    obtain ⟨hnotAbs, v_llbc, hv_isLLBC, hlook_llbc, rfl⟩ := lookup_inv hΩ hlook
    obtain ⟨Ω', hΩ', rfl, hupd_llbc⟩ := update_ofSymbolic hΩ hnotAbs rfl hupd
    exact ⟨.borrowMut ℓ v_llbc, Ω', hv_isLLBC, hΩ', rfl, rfl,
      .mutBorrow rfl (hres.to_llbc hΩ).2 hlook_llbc
        (by simpa [toSymbolicVal_canTakeMutBor_of_isLLBC hv_isLLBC] using hvalid)
        ((toSymbolicState_freshLoan_iff_of_isLLBC hΩ ℓ).mp hfresh) hupd_llbc
        (by simpa [toSymbolicVal_sizeof_of_isLLBC hv_isLLBC] using hsize)⟩
  | @sharedBorrow _ p h v₀ v' ℓ hres hlook hvalid hloan hupd =>
    obtain ⟨hnotAbs, v_llbc, hv_isLLBC, hlook_llbc, rfl⟩ := lookup_inv hΩ hlook
    obtain ⟨v'_llbc, hv'_isLLBC, rfl, hloan_llbc⟩ := (sharedLoanStep_toSymbolic_iff hΩ hv_isLLBC).mp hloan
    obtain ⟨Ω', hΩ', rfl, hupd_llbc⟩ := update_inv hΩ hnotAbs hv'_isLLBC hupd
    exact ⟨.borrowShr ℓ, Ω', rfl, hΩ', rfl, rfl,
      .sharedBorrow rfl (hres.to_llbc hΩ).2 hlook_llbc
        (by simpa [toSymbolicVal_canTakeImmBor_of_isLLBC hv_isLLBC] using hvalid) hloan_llbc hupd_llbc⟩
  | @reservedBorrow _ p h v₀ v' ℓ hres hlook hvalid hloan hupd =>
    obtain ⟨hnotAbs, v_llbc, hv_isLLBC, hlook_llbc, rfl⟩ := lookup_inv hΩ hlook
    obtain ⟨v'_llbc, hv'_isLLBC, rfl, hloan_llbc⟩ := (sharedLoanStep_toSymbolic_iff hΩ hv_isLLBC).mp hloan
    obtain ⟨Ω', hΩ', rfl, hupd_llbc⟩ := update_inv hΩ hnotAbs hv'_isLLBC hupd
    exact ⟨.borrowRes ℓ, Ω', rfl, hΩ', rfl, rfl,
      .reservedBorrow rfl (hres.to_llbc hΩ).2 hlook_llbc
        (by simpa [toSymbolicVal_canTakeImmBor_of_isLLBC hv_isLLBC] using hvalid) hloan_llbc hupd_llbc⟩
  | unOpNeg hop =>
    obtain ⟨_, Ω', hΩ', rfl, hop'⟩ := EvalOp.to_llbc_ofSymbolic hΩ hop
    exact ⟨.int (-_), Ω', rfl, hΩ', rfl, rfl, .unOpNeg hop'⟩
  | unOpNot hop =>
    obtain ⟨_, Ω', hΩ', rfl, hop'⟩ := EvalOp.to_llbc_ofSymbolic hΩ hop
    exact ⟨.lit (.bool (!_)), Ω', rfl, hΩ', rfl, rfl, .unOpNot hop'⟩
  | binOpAdd hop₀ hop₁ =>
    obtain ⟨_, Ω₁, hΩ₁, rfl, hop₀'⟩ := EvalOp.to_llbc_ofSymbolic hΩ hop₀
    obtain ⟨_, Ω₂, hΩ₂, rfl, hop₁'⟩ := EvalOp.to_llbc_ofSymbolic hΩ₁ hop₁
    exact ⟨.int (_ + _), Ω₂, rfl, hΩ₂, rfl, rfl, .binOpAdd hop₀' hop₁'⟩
  | binOpSub hop₀ hop₁ =>
    obtain ⟨_, Ω₁, hΩ₁, rfl, hop₀'⟩ := EvalOp.to_llbc_ofSymbolic hΩ hop₀
    obtain ⟨_, Ω₂, hΩ₂, rfl, hop₁'⟩ := EvalOp.to_llbc_ofSymbolic hΩ₁ hop₁
    exact ⟨.int (_ - _), Ω₂, rfl, hΩ₂, rfl, rfl, .binOpSub hop₀' hop₁'⟩
  | binOpMul hop₀ hop₁ =>
    obtain ⟨_, Ω₁, hΩ₁, rfl, hop₀'⟩ := EvalOp.to_llbc_ofSymbolic hΩ hop₀
    obtain ⟨_, Ω₂, hΩ₂, rfl, hop₁'⟩ := EvalOp.to_llbc_ofSymbolic hΩ₁ hop₁
    exact ⟨.int (_ * _), Ω₂, rfl, hΩ₂, rfl, rfl, .binOpMul hop₀' hop₁'⟩
  | binOpLe hop₀ hop₁ =>
    obtain ⟨_, Ω₁, hΩ₁, rfl, hop₀'⟩ := EvalOp.to_llbc_ofSymbolic hΩ hop₀
    obtain ⟨_, Ω₂, hΩ₂, rfl, hop₁'⟩ := EvalOp.to_llbc_ofSymbolic hΩ₁ hop₁
    exact ⟨.lit (.bool (decide (_ ≤ _))), Ω₂, rfl, hΩ₂, rfl, rfl, .binOpLe hop₀' hop₁'⟩
  | binOpEq hop₀ hop₁ =>
    obtain ⟨_, Ω₁, hΩ₁, rfl, hop₀'⟩ := EvalOp.to_llbc_ofSymbolic hΩ hop₀
    obtain ⟨_, Ω₂, hΩ₂, rfl, hop₁'⟩ := EvalOp.to_llbc_ofSymbolic hΩ₁ hop₁
    exact ⟨.lit (.bool (decide (_ = _))), Ω₂, rfl, hΩ₂, rfl, rfl, .binOpEq hop₀' hop₁'⟩
  | unOpNegSym hm | unOpNotSym hm | binOpArithSym hm | binOpCmpSym hm => simp at hm

theorem EvalRval.of_llbc {Ω Ω' : LeanDev.LLBC.State} {rv : LeanDev.LLBC.Rval} {v : LeanDev.LLBC.Val}
    (hΩ : Ω.isLLBC) (heval : LeanDev.LLBC.EvalRval .llbc Ω rv v Ω') :
    v.isLLBC = Bool.true ∧ Ω'.isLLBC ∧
      EvalRval .llbc (toSymbolicState Ω) (toSymbolicRval rv) (toSymbolicVal v) (toSymbolicState Ω') := by
  cases heval with
  | op hop =>
    obtain ⟨hv, hΩ', hop'⟩ := EvalOp.of_llbc hΩ hop; exact ⟨hv, hΩ', .op hop'⟩
  | mutBorrow _ hres hlook hvalid hfresh hupd hsize =>
    have hv₀ := lookup_isLLBC_aux hΩ hlook
    obtain ⟨h', hnotAbs, rfl, hres'⟩ := ResolvePlace.of_llbc hΩ hres
    obtain ⟨hΩ', hupd'⟩ := update_toSymbolic hΩ hnotAbs rfl hupd
    exact ⟨hv₀, hΩ', .mutBorrow hres' (lookup_toSymbolic hnotAbs hlook)
      (by simpa [toSymbolicVal_canTakeMutBor_of_isLLBC hv₀] using hvalid)
      ((toSymbolicState_freshLoan_iff_of_isLLBC hΩ _).mpr hfresh) hupd'
      (by simpa [toSymbolicVal_sizeof_of_isLLBC hv₀] using hsize)⟩
  | sharedBorrow _ hres hlook hvalid hloan hupd =>
    have hv₀ := lookup_isLLBC_aux hΩ hlook
    have hv' : ‹LeanDev.LLBC.Val›.isLLBC = Bool.true := by rcases hloan with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ <;> exact hv₀
    obtain ⟨h', hnotAbs, rfl, hres'⟩ := ResolvePlace.of_llbc hΩ hres
    obtain ⟨hΩ', hupd'⟩ := update_toSymbolic hΩ hnotAbs hv' hupd
    exact ⟨rfl, hΩ', .sharedBorrow hres' (lookup_toSymbolic hnotAbs hlook)
      (by simpa [toSymbolicVal_canTakeImmBor_of_isLLBC hv₀] using hvalid)
      ((sharedLoanStep_toSymbolic_iff hΩ hv₀).mpr ⟨_, hv', rfl, hloan⟩) hupd'
      (Hole.uniqueAbsIn_of_insideAbs_false hnotAbs)⟩
  | reservedBorrow _ hres hlook hvalid hloan hupd =>
    have hv₀ := lookup_isLLBC_aux hΩ hlook
    have hv' : ‹LeanDev.LLBC.Val›.isLLBC = Bool.true := by rcases hloan with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ <;> exact hv₀
    obtain ⟨h', hnotAbs, rfl, hres'⟩ := ResolvePlace.of_llbc hΩ hres
    obtain ⟨hΩ', hupd'⟩ := update_toSymbolic hΩ hnotAbs hv' hupd
    exact ⟨rfl, hΩ', .reservedBorrow hres' (lookup_toSymbolic hnotAbs hlook)
      (by simpa [toSymbolicVal_canTakeImmBor_of_isLLBC hv₀] using hvalid)
      ((sharedLoanStep_toSymbolic_iff hΩ hv₀).mpr ⟨_, hv', rfl, hloan⟩) hupd'⟩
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

private theorem ofSymbolicVal_canEndMutBor_of_isConcrete {v : Val} (hv : v.isConcrete = Bool.true) :
    (ofSymbolicVal v).canEndMutBor = v.canEndMutBor := by
  rw [← toSymbolicVal_canEndMutBor_of_isLLBC (ofSymbolicVal_isLLBC v), toSymbolicVal_ofSymbolicVal_of_isConcrete hv]

theorem Reorg.to_llbc {Ω : LeanDev.LLBC.State} {Ω_s' : State}
    (hΩ : Ω.isLLBC) (hreorg : Reorg .llbc (toSymbolicState Ω) Ω_s') :
    ∃ Ω', Ω'.isLLBC ∧ Ω_s' = toSymbolicState Ω' ∧ LeanDev.LLBC.Reorg .llbc Ω Ω' := by
  generalize hS : toSymbolicState Ω = S at hreorg
  induction hreorg generalizing Ω with
  | @endMutBorrow _ S₁ S' h_loan h_bor ℓ τ v hloan hbor hnotInBor hnotInAbs hvalid hupd₁ hupd₂ hsize _ =>
    subst hS
    obtain ⟨hloanNotAbs, _, _, hloan_llbc⟩ := lookup_ofSymbolic hΩ hloan
    obtain ⟨_, hconc : v.isConcrete = Bool.true, _, hbor_llbc⟩ := lookup_ofSymbolic hΩ hbor
    obtain ⟨Ω₁, hΩ₁, rfl, hupd₁_llbc⟩ := update_ofSymbolic hΩ hnotInAbs rfl hupd₁
    obtain ⟨Ω', hΩ', rfl, hupd₂_llbc⟩ := update_ofSymbolic hΩ₁ hloanNotAbs hconc hupd₂
    exact ⟨Ω', hΩ', rfl, .endMutBorrow (Or.inl rfl) hloan_llbc hbor_llbc
      (by rwa [ofSymbolicHole_insideBorrowedValue_of_not_insideAbs hnotInAbs])
      (by simpa [ofSymbolicVal_canEndMutBor_of_isConcrete hconc] using hvalid)
      hupd₁_llbc hupd₂_llbc (by simpa using hsize)⟩
  | @endSharedReservedBorrow _ S' h h_loan ℓ v v' hlook hv hnotInBor hnotInAbs hloan hupd =>
    subst hS
    obtain ⟨_, _, _, hlook_llbc⟩ := lookup_ofSymbolic hΩ hlook
    obtain ⟨_, _, _, hloan_llbc⟩ := lookup_ofSymbolic hΩ hloan
    obtain ⟨Ω', hΩ', rfl, hupd_llbc⟩ := update_ofSymbolic hΩ hnotInAbs rfl hupd
    exact ⟨Ω', hΩ', rfl, .endSharedReservedBorrow (Or.inl rfl) hlook_llbc
      (by rcases hv with rfl | rfl <;> simp [ofSymbolicVal])
      (by rwa [ofSymbolicHole_insideBorrowedValue_of_not_insideAbs hnotInAbs]) hloan_llbc hupd_llbc⟩
  | @endSharedLoan _ S' h ℓ v hlook hnoBor hupd =>
    subst hS
    obtain ⟨hnotInAbs, hconc : v.isConcrete = Bool.true, _, hlook_llbc⟩ := lookup_ofSymbolic hΩ hlook
    obtain ⟨Ω', hΩ', rfl, hupd_llbc⟩ := update_ofSymbolic hΩ hnotInAbs hconc hupd
    exact ⟨Ω', hΩ', rfl, .endSharedLoan (Or.inl rfl) hlook_llbc
      (mt (toSymbolicState_containsBorrowShrRes_iff_of_isLLBC hΩ _).mpr hnoBor) (by simp) hupd_llbc⟩
  | @activateReserved _ S₁ S₂ S₃ S' h_loan h_bor ℓ τ v hloan hbor hloanNotAbs hborNotAbs hvalid hnotInShr hclear₁ hclear₂ hnoLoan hupd₁ hupd₂ hsize =>
    subst hS
    obtain ⟨_, hconc : v.isConcrete = Bool.true, _, hloan_llbc⟩ := lookup_ofSymbolic hΩ hloan
    obtain ⟨_, _, _, hbor_llbc⟩ := lookup_ofSymbolic hΩ hbor
    obtain ⟨Ω₁, hΩ₁, rfl, hclear₁_llbc⟩ := update_ofSymbolic hΩ hborNotAbs rfl hclear₁
    obtain ⟨Ω₂, hΩ₂, rfl, hclear₂_llbc⟩ := update_ofSymbolic hΩ₁ hloanNotAbs hconc hclear₂
    obtain ⟨Ω₃, hΩ₃, rfl, hupd₁_llbc⟩ := update_ofSymbolic hΩ hborNotAbs (w_s := .borrowMut ℓ v) hconc hupd₁
    obtain ⟨Ω', hΩ', rfl, hupd₂_llbc⟩ := update_ofSymbolic hΩ₃ hloanNotAbs rfl hupd₂
    exact ⟨Ω', hΩ', rfl, .activateReserved (Or.inl rfl) hloan_llbc hbor_llbc
      (by simpa [ofSymbolicVal_canEndMutBor_of_isConcrete hconc] using hvalid)
      (by rwa [ofSymbolicHole_insideSharedValue_of_not_insideAbs hloanNotAbs])
      hclear₁_llbc hclear₂_llbc ((toSymbolicState_freshLoan_iff_of_isLLBC hΩ₂ ℓ).mp hnoLoan)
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
    Ω'.isLLBC ∧ Reorg .llbc (toSymbolicState Ω) (toSymbolicState Ω') := by
  induction hreorg with
  | @endMutBorrow Ω₀ Ω₁ Ω' h_loan h_bor ℓ τ v _ hloan hbor hnotInBor hvalid hupd₁ hupd₂ hsize =>
    obtain ⟨h_loan', hloanNotAbs, hdec_loan, hloan'⟩ := lookup_toSymbolicHole?_of_isLLBC hΩ hloan; subst hdec_loan
    obtain ⟨h_bor', hborNotAbs, hdec_bor, hbor'⟩ := lookup_toSymbolicHole?_of_isLLBC hΩ hbor; subst hdec_bor
    have hv := lookup_isLLBC_aux hΩ hbor; change v.isLLBC = Bool.true at hv
    obtain ⟨hΩ₁, hupd₁'⟩ := update_toSymbolic hΩ hborNotAbs rfl hupd₁
    obtain ⟨hΩ', hupd₂'⟩ := update_toSymbolic hΩ₁ hloanNotAbs hv hupd₂
    exact ⟨hΩ', .endMutBorrow hloan' hbor'
      (by rwa [← ofSymbolicHole_insideBorrowedValue_of_not_insideAbs hborNotAbs]) hborNotAbs
      (by simpa [toSymbolicVal_canEndMutBor_of_isLLBC hv] using hvalid) hupd₁' hupd₂'
      (by simpa [toSymbolicVal_sizeof_of_isLLBC hv] using hsize) (by simp [hloanNotAbs])
      (Hole.uniqueAbsIn_of_insideAbs_false hloanNotAbs)⟩
  | @endSharedReservedBorrow Ω₀ Ω' h h_loan ℓ v v' _ hlook hv hnotInBor hloan hupd =>
    obtain ⟨h', hnotInAbs, hdec, hlook'⟩ := lookup_toSymbolicHole?_of_isLLBC hΩ hlook; subst hdec
    obtain ⟨h_loan', _, _, hloan'⟩ := lookup_toSymbolicHole?_of_isLLBC hΩ hloan
    obtain ⟨hΩ', hupd'⟩ := update_toSymbolic hΩ hnotInAbs rfl hupd
    exact ⟨hΩ', .endSharedReservedBorrow hlook' (by rcases hv with rfl | rfl <;> simp [toSymbolicVal])
      (by rwa [← ofSymbolicHole_insideBorrowedValue_of_not_insideAbs hnotInAbs]) hnotInAbs hloan' hupd'⟩
  | @endSharedLoan Ω₀ Ω' h ℓ v _ hlook hnoBor _ hupd =>
    obtain ⟨h', hnotInAbs, hdec, hlook'⟩ := lookup_toSymbolicHole?_of_isLLBC hΩ hlook; subst hdec
    have hv := lookup_isLLBC_aux hΩ hlook; change v.isLLBC = Bool.true at hv
    obtain ⟨hΩ', hupd'⟩ := update_toSymbolic hΩ hnotInAbs hv hupd
    exact ⟨hΩ', .endSharedLoan hlook' (mt (toSymbolicState_containsBorrowShrRes_iff_of_isLLBC hΩ ℓ).mp hnoBor) hupd'
      (by simp [hnotInAbs]) (Hole.uniqueAbsIn_of_insideAbs_false hnotInAbs)⟩
  | @activateReserved Ω₀ Ω₁ Ω₂ Ω₃ Ω' h_loan h_bor ℓ τ v _ hloan hbor hvalid hnotInShr hclear₁ hclear₂ hnoLoan hupd₁ hupd₂ hsize =>
    obtain ⟨h_loan', hloanNotAbs, hdec_loan, hloan'⟩ := lookup_toSymbolicHole?_of_isLLBC hΩ hloan; subst hdec_loan
    obtain ⟨h_bor', hborNotAbs, hdec_bor, hbor'⟩ := lookup_toSymbolicHole?_of_isLLBC hΩ hbor; subst hdec_bor
    have hv := lookup_isLLBC_aux hΩ hloan; change v.isLLBC = Bool.true at hv
    obtain ⟨hΩ₁, hclear₁'⟩ := update_toSymbolic hΩ hborNotAbs rfl hclear₁
    obtain ⟨hΩ₂, hclear₂'⟩ := update_toSymbolic hΩ₁ hloanNotAbs hv hclear₂
    obtain ⟨hΩ₃, hupd₁'⟩ := update_toSymbolic hΩ hborNotAbs (w := .borrowMut ℓ v) hv hupd₁
    obtain ⟨hΩ', hupd₂'⟩ := update_toSymbolic hΩ₃ hloanNotAbs rfl hupd₂
    exact ⟨hΩ', .activateReserved hloan' hbor' hloanNotAbs hborNotAbs
      (by simpa [toSymbolicVal_canEndMutBor_of_isLLBC hv] using hvalid)
      (by rwa [← ofSymbolicHole_insideSharedValue_of_not_insideAbs hloanNotAbs])
      hclear₁' hclear₂' ((toSymbolicState_freshLoan_iff_of_isLLBC hΩ₂ ℓ).mpr hnoLoan)
      hupd₁' hupd₂' (by simpa [toSymbolicVal_sizeof_of_isLLBC hv] using hsize)⟩
  | endPointer hm | endLoc hm | sharedLoanToLoc hm => simp at hm
  | seq _ _ ih₁ ih₂ =>
    obtain ⟨hΩ₁, hr₁⟩ := ih₁ hΩ; obtain ⟨hΩ₂, hr₂⟩ := ih₂ hΩ₁
    exact ⟨hΩ₂, .seq hr₁ hr₂⟩
  | none _ => exact ⟨hΩ, .none _⟩

/-! ### 3.4 `StepEvalStmt` and `Diverges` Coincidence -/

/-- ToSymbolic a `StepResult` from `LeanDev.LLBC` to `LeanDev.LLBCSharp`. -/
def toSymbolicStepResult : LeanDev.LLBC.StepResult → LeanDev.LLBCSharp.StepResult
  | .done r Ω => .done (toSymbolicOutcome r) (toSymbolicState Ω)
  | .div => .div

/-- OfSymbolic a `StepResult` from `LeanDev.LLBCSharp` to `LeanDev.LLBC`. -/
def ofSymbolicStepResult : LeanDev.LLBCSharp.StepResult → LeanDev.LLBC.StepResult
  | .done r Ω => .done (ofSymbolicOutcome r) (ofSymbolicState Ω)
  | .div => .div

theorem InitVars.to_llbc {Ω : LeanDev.LLBC.State} {Ω_s' : State} {xs : List (Var × Ty)}
    (hΩ : Ω.isLLBC) (hinit : InitVars (toSymbolicState Ω) xs Ω_s') :
    ∃ Ω', Ω'.isLLBC ∧ Ω_s' = toSymbolicState Ω' ∧ LeanDev.LLBC.InitVars Ω (xs.map ofSymbolicVarTy) Ω' := by
  generalize hS : toSymbolicState Ω = S at hinit
  induction hinit generalizing Ω with
  | nil _ => subst hS; exact ⟨Ω, hΩ, rfl, .nil Ω⟩
  | @cons _ _ x τ xs hfresh _ ih =>
    subst hS
    obtain ⟨Ω', hΩ', rfl, hrest_llbc⟩ :=
      ih (set_isLLBC_aux (w := .bot (ofSymbolicTy τ)) hΩ (.var x) rfl) (by simp [toSymbolicIdent, toSymbolicVal])
    exact ⟨Ω', hΩ', rfl, .cons (by simpa [toSymbolicState_apply, ofSymbolicIdent] using hfresh) hrest_llbc⟩

theorem InitVars.of_llbc {Ω Ω' : LeanDev.LLBC.State} {xs : List (Var × LeanDev.LLBC.Ty)}
    (hΩ : Ω.isLLBC) (hinit : LeanDev.LLBC.InitVars Ω xs Ω') :
    Ω'.isLLBC ∧ InitVars (toSymbolicState Ω) (xs.map toSymbolicVarTy) (toSymbolicState Ω') := by
  induction hinit with
  | nil _ => exact ⟨hΩ, .nil _⟩
  | @cons Ω₀ _ x τ xs hfresh _ ih =>
    obtain ⟨hΩ', hrest'⟩ := ih (set_isLLBC_aux hΩ (.var x) rfl)
    simp only [toSymbolicState_set, toSymbolicIdent, toSymbolicVal] at hrest'
    exact ⟨hΩ', .cons (by simp [toSymbolicState_apply, ofSymbolicIdent, hfresh]) hrest'⟩

theorem PassArgs.to_llbc {Ω : LeanDev.LLBC.State} {Ω_s' : State} {xs : List (Var × Ty)} {ops : List Operand}
    (hΩ : Ω.isLLBC) (hargs : PassArgs .llbc (toSymbolicState Ω) xs ops Ω_s') :
    ∃ Ω', Ω'.isLLBC ∧ Ω_s' = toSymbolicState Ω' ∧
      LeanDev.LLBC.PassArgs .llbc Ω (xs.map ofSymbolicVarTy) (ops.map ofSymbolicOperand) Ω' := by
  generalize hS : toSymbolicState Ω = S at hargs
  induction hargs generalizing Ω with
  | nil _ => subst hS; exact ⟨Ω, hΩ, rfl, .nil Ω⟩
  | @cons _ S₁ S₂ x τ xs op ops v hop hfresh _ hsize ih =>
    subst hS
    obtain ⟨v_llbc, Ω₁, hv_isLLBC, hΩ₁, rfl, rfl, hop_llbc⟩ := hop.to_llbc hΩ
    obtain ⟨Ω₂, hΩ₂, rfl, hrest_llbc⟩ := ih (set_isLLBC_aux hΩ₁ (.var x) hv_isLLBC) (by simp [toSymbolicIdent])
    exact ⟨Ω₂, hΩ₂, rfl, .cons hop_llbc (by simpa [toSymbolicState_apply, ofSymbolicIdent] using hfresh)
      hrest_llbc (by simpa [toSymbolicVal_sizeof_of_isLLBC hv_isLLBC] using hsize)⟩

theorem PassArgs.of_llbc {Ω Ω' : LeanDev.LLBC.State} {xs : List (Var × LeanDev.LLBC.Ty)} {ops : List LeanDev.LLBC.Operand}
    (hΩ : Ω.isLLBC) (hargs : LeanDev.LLBC.PassArgs .llbc Ω xs ops Ω') :
    Ω'.isLLBC ∧ PassArgs .llbc (toSymbolicState Ω) (xs.map toSymbolicVarTy) (ops.map toSymbolicOperand) (toSymbolicState Ω') := by
  induction hargs with
  | nil _ => exact ⟨hΩ, .nil _⟩
  | @cons Ω₀ Ω₁ Ω₂ x τ xs op ops v hop hfresh _ hsize ih =>
    obtain ⟨hv, hΩ₁, hop'⟩ := EvalOp.of_llbc hΩ hop
    obtain ⟨hΩ₂, hrest'⟩ := ih (set_isLLBC_aux hΩ₁ (.var x) hv)
    simp only [toSymbolicState_set, toSymbolicIdent] at hrest'
    exact ⟨hΩ₂, .cons hop' (by simp [toSymbolicState_apply, ofSymbolicIdent, hfresh]) hrest'
      (by simpa [toSymbolicVal_sizeof_of_isLLBC hv] using hsize)⟩

theorem DropVars.to_llbc {Ω : LeanDev.LLBC.State} {Ω_s' : State} {xs : List (Var × Ty)}
    (hΩ : Ω.isLLBC) (hdrop : DropVars .llbc (toSymbolicState Ω) xs Ω_s') :
    ∃ Ω', Ω'.isLLBC ∧ Ω_s' = toSymbolicState Ω' ∧ LeanDev.LLBC.DropVars .llbc Ω (xs.map ofSymbolicVarTy) Ω' := by
  generalize hS : toSymbolicState Ω = S at hdrop
  induction hdrop generalizing Ω with
  | nil _ => subst hS; exact ⟨Ω, hΩ, rfl, .nil Ω⟩
  | @cons _ S₁ S₂ x τ xs h v_p u hres hlook hoverwrite hupd hfresh _ hsize_p ih =>
    subst hS
    obtain ⟨hnotAbs, vp_llbc, hvp, hlook_llbc, rfl⟩ := lookup_inv hΩ hlook
    obtain ⟨Ω₁, hΩ₁, rfl, hupd_llbc⟩ := update_ofSymbolic hΩ hnotAbs rfl hupd
    have hΩ₁_erase := erase_isLLBC_aux (set_isLLBC_aux hΩ₁ (.unnamed u) hvp) (.var x)
    obtain ⟨Ω₂, hΩ₂, rfl, hrest_llbc⟩ := ih hΩ₁_erase (by simp [toSymbolicIdent])
    exact ⟨Ω₂, hΩ₂, rfl, .cons (hres.to_llbc hΩ).2 hlook_llbc
      (by simpa [toSymbolicVal_canOverwriteInAssign_of_isLLBC hvp] using hoverwrite) hupd_llbc
      (by simpa [toSymbolicState_apply, ofSymbolicIdent] using hfresh) hrest_llbc
      (by simpa [toSymbolicVal_sizeof_of_isLLBC hvp] using hsize_p)⟩

theorem DropVars.of_llbc {Ω Ω' : LeanDev.LLBC.State} {xs : List (Var × LeanDev.LLBC.Ty)}
    (hΩ : Ω.isLLBC) (hdrop : LeanDev.LLBC.DropVars .llbc Ω xs Ω') :
    Ω'.isLLBC ∧ DropVars .llbc (toSymbolicState Ω) (xs.map toSymbolicVarTy) (toSymbolicState Ω') := by
  induction hdrop with
  | nil _ => exact ⟨hΩ, .nil _⟩
  | @cons Ω₀ Ω₁ Ω₂ x τ xs h v_p u hres hlook hoverwrite hupd hfresh _ hsize_p ih =>
    obtain ⟨h', hnotAbs, hdec, hres'⟩ := ResolvePlace.of_llbc hΩ hres; subst hdec
    have hvp := lookup_isLLBC_aux hΩ hlook
    obtain ⟨hΩ₁, hupd'⟩ := update_toSymbolic hΩ hnotAbs rfl hupd
    obtain ⟨hΩ₂, hrest'⟩ := ih (erase_isLLBC_aux (set_isLLBC_aux hΩ₁ (.unnamed u) hvp) (.var x))
    simp only [toSymbolicState_erase, toSymbolicState_set, toSymbolicIdent] at hrest'
    exact ⟨hΩ₂, .cons hres' (lookup_toSymbolic hnotAbs hlook)
      (by simpa [toSymbolicVal_canOverwriteInAssign_of_isLLBC hvp] using hoverwrite) hupd'
      (by simp [toSymbolicState_apply, ofSymbolicIdent, hfresh]) hrest'
      (by simpa [toSymbolicVal_sizeof_of_isLLBC hvp] using hsize_p)⟩

theorem PopReturn.to_llbc {Ω : LeanDev.LLBC.State} {Ω_s' : State} {retVar : Var} {retTy : Ty} {dest : Place}
    (hΩ : Ω.isLLBC) (hpop : PopReturn .llbc (toSymbolicState Ω) retVar retTy dest Ω_s') :
    ∃ Ω', Ω'.isLLBC ∧ Ω_s' = toSymbolicState Ω' ∧
      LeanDev.LLBC.PopReturn .llbc Ω retVar (ofSymbolicTy retTy) (ofSymbolicPlace dest) Ω' := by
  rcases hpop with ⟨hmove, hres, hlook, hoverwrite, hupd, hfresh, hsize_p, hsize_v⟩
  obtain ⟨v_ret, Ω₁, hv_ret, hΩ₁, rfl, rfl, hmove_llbc⟩ := hmove.to_llbc hΩ
  have herase_eq : (toSymbolicState Ω₁).erase (.var retVar) = toSymbolicState (Ω₁.erase (.var retVar)) := by
    simp [toSymbolicIdent]
  rw [herase_eq] at hres hlook hupd
  have hΩ₁_erase := erase_isLLBC_aux hΩ₁ (.var retVar)
  obtain ⟨hnotAbs, vp_llbc, hvp, hlook_llbc, rfl⟩ := lookup_inv hΩ₁_erase hlook
  obtain ⟨Ω₂, hΩ₂, rfl, hupd_llbc⟩ := update_inv hΩ₁_erase hnotAbs hv_ret hupd
  exact ⟨_, set_isLLBC_aux hΩ₂ (.unnamed _) hvp, by simp only [toSymbolicState_set, toSymbolicIdent]; rfl,
    hmove_llbc, (hres.to_llbc hΩ₁_erase).2, hlook_llbc,
    by simpa [toSymbolicVal_canOverwriteInAssign_of_isLLBC hvp] using hoverwrite,
    hupd_llbc, by simpa [toSymbolicState_apply, ofSymbolicIdent] using hfresh,
    by simpa [toSymbolicVal_sizeof_of_isLLBC hvp] using hsize_p,
    by simpa [toSymbolicVal_sizeof_of_isLLBC hv_ret] using hsize_v⟩

theorem PopReturn.of_llbc {Ω Ω' : LeanDev.LLBC.State} {retVar : Var} {retTy : LeanDev.LLBC.Ty} {dest : LeanDev.LLBC.Place}
    (hΩ : Ω.isLLBC) (hpop : LeanDev.LLBC.PopReturn .llbc Ω retVar retTy dest Ω') :
    Ω'.isLLBC ∧ PopReturn .llbc (toSymbolicState Ω) retVar (toSymbolicTy retTy) (toSymbolicPlace dest) (toSymbolicState Ω') := by
  rcases hpop with ⟨hmove, hres, hlook, hoverwrite, hupd, hfresh, hsize_p, hsize_v⟩
  obtain ⟨hv_ret, hΩ₁, hmove'⟩ := EvalOp.of_llbc hΩ hmove
  have hΩ₁_erase := erase_isLLBC_aux hΩ₁ (.var retVar)
  obtain ⟨h', hnotAbs, hdec, hres'⟩ := ResolvePlace.of_llbc hΩ₁_erase hres; subst hdec
  have hvp := lookup_isLLBC_aux hΩ₁_erase hlook
  have hlook' := lookup_toSymbolic hnotAbs hlook
  obtain ⟨hΩ₂, hupd'⟩ := update_toSymbolic hΩ₁_erase hnotAbs hv_ret hupd
  simp only [toSymbolicState_erase, toSymbolicIdent] at hres' hlook' hupd'
  refine ⟨set_isLLBC_aux hΩ₂ _ hvp, ?_⟩
  simpa [toSymbolicState_set, toSymbolicIdent] using PopReturn.mk hmove' hres' hlook'
    (by simpa [toSymbolicVal_canOverwriteInAssign_of_isLLBC hvp] using hoverwrite) hupd'
    (by simp [toSymbolicState_apply, ofSymbolicIdent, hfresh])
    (by simpa [toSymbolicVal_sizeof_of_isLLBC hvp] using hsize_p)
    (by simpa [toSymbolicVal_sizeof_of_isLLBC hv_ret] using hsize_v)

private theorem done_isLLBC {r₀ : LeanDev.LLBC.Outcome} {Ω₀ : LeanDev.LLBC.State} (hΩ₀ : Ω₀.isLLBC) :
    ∀ r Ω', LeanDev.LLBC.StepResult.done r₀ Ω₀ = .done r Ω' → Ω'.isLLBC := by
  rintro _ _ ⟨⟩; exact hΩ₀

private theorem div_isLLBC :
    ∀ r Ω', LeanDev.LLBC.StepResult.div = .done r Ω' → Ω'.isLLBC := by
  rintro _ _ ⟨⟩

private theorem eq_toSymbolicStepResult_done {r_s : Outcome} {Ω_s : State} {res : LeanDev.LLBC.StepResult}
    (hdone : ∀ r Ω', res = .done r Ω' → Ω'.isLLBC)
    (h : .done r_s Ω_s = toSymbolicStepResult res) :
    ∃ Ω', Ω'.isLLBC ∧ Ω_s = toSymbolicState Ω' ∧ res = .done (ofSymbolicOutcome r_s) Ω' := by
  cases res with
  | div => simp [toSymbolicStepResult] at h
  | done r₀ Ω₀ =>
    simp [toSymbolicStepResult] at h
    rcases h with ⟨rfl, rfl⟩
    exact ⟨Ω₀, hdone r₀ Ω₀ rfl, rfl, by rw [ofSymbolicOutcome_toSymbolicOutcome]⟩

private theorem eq_toSymbolicStepResult_div {res : LeanDev.LLBC.StepResult}
    (h : .div = toSymbolicStepResult res) : res = .div := by
  cases res <;> simp [toSymbolicStepResult] at h; rfl

theorem StepEvalStmt.to_llbc {prog : Prog} {n : Nat} {Ω : LeanDev.LLBC.State} {s : Stmt} {res_s : StepResult}
    (hΩ : Ω.isLLBC) (heval : StepEvalStmt .llbc prog n (toSymbolicState Ω) s res_s) :
    ∃ res, (∀ r Ω', res = .done r Ω' → Ω'.isLLBC) ∧
      res_s = toSymbolicStepResult res ∧
      LeanDev.LLBC.StepEvalStmt .llbc (ofSymbolicProg prog) n Ω (ofSymbolicStmt s) res := by
  generalize hS : toSymbolicState Ω = S at heval
  induction heval generalizing Ω with
  | zero _ s₀ => subst hS; exact ⟨.div, div_isLLBC, rfl, .zero Ω (ofSymbolicStmt s₀)⟩
  | reorg hreorg _ ih =>
    subst hS
    obtain ⟨Ω₁, hΩ₁, rfl, hreorg_llbc⟩ := hreorg.to_llbc hΩ
    obtain ⟨res, hdone, rfl, heval_llbc⟩ := ih hΩ₁ rfl
    exact ⟨res, hdone, rfl, .reorg hreorg_llbc heval_llbc⟩
  | skip k _ => subst hS; exact ⟨.done .unit Ω, done_isLLBC hΩ, rfl, .skip k Ω⟩
  | seqUnit _ _ ih₀ ih₁ =>
    subst hS
    obtain ⟨_, hdone₀, hres₀_eq, heval₀_llbc⟩ := ih₀ hΩ rfl
    obtain ⟨Ω₁, hΩ₁, rfl, rfl⟩ := eq_toSymbolicStepResult_done hdone₀ hres₀_eq
    obtain ⟨res₁, hdone₁, rfl, heval₁_llbc⟩ := ih₁ hΩ₁ rfl
    exact ⟨res₁, hdone₁, rfl, .seqUnit heval₀_llbc heval₁_llbc⟩
  | seqPropagate hr _ ih₀ =>
    subst hS
    obtain ⟨_, hdone₀, hres₀_eq, heval₀_llbc⟩ := ih₀ hΩ rfl
    obtain ⟨Ω₁, hΩ₁, rfl, rfl⟩ := eq_toSymbolicStepResult_done hdone₀ hres₀_eq
    exact ⟨_, done_isLLBC hΩ₁, by simp [toSymbolicStepResult],
      .seqPropagate (fun h => hr ((toSymbolicOutcome_ofSymbolicOutcome _).symm.trans (congrArg toSymbolicOutcome h))) heval₀_llbc⟩
  | seqDiv _ ih₀ =>
    subst hS
    obtain ⟨_, _, hres₀_eq, heval₀_llbc⟩ := ih₀ hΩ rfl
    cases eq_toSymbolicStepResult_div hres₀_eq
    exact ⟨.div, div_isLLBC, rfl, .seqDiv heval₀_llbc⟩
  | ifTrue hcond _ ih =>
    subst hS
    obtain ⟨_, Ω', hΩ', rfl, hcond_llbc⟩ := EvalOp.to_llbc_ofSymbolic hΩ hcond
    obtain ⟨res, hdone, rfl, heval_llbc⟩ := ih hΩ' rfl
    exact ⟨res, hdone, rfl, .ifTrue hcond_llbc heval_llbc⟩
  | ifFalse hcond _ ih =>
    subst hS
    obtain ⟨_, Ω', hΩ', rfl, hcond_llbc⟩ := EvalOp.to_llbc_ofSymbolic hΩ hcond
    obtain ⟨res, hdone, rfl, heval_llbc⟩ := ih hΩ' rfl
    exact ⟨res, hdone, rfl, .ifFalse hcond_llbc heval_llbc⟩
  | matchSum hread hbranch _ ih =>
    subst hS
    obtain ⟨v₀, hv₀, rfl, hread_llbc⟩ := hread.to_llbc hΩ
    obtain ⟨res, hdone, rfl, heval_llbc⟩ := ih hΩ rfl
    rcases hbranch with ⟨v', τ₁, hstrip, rfl⟩ | ⟨v', τ₀, hstrip, rfl⟩ <;>
      rw [toSymbolicVal_stripLoans_of_isLLBC hv₀] at hstrip <;>
      cases hstrip_eq : v₀.stripLoansAndLocs <;> rw [hstrip_eq] at hstrip <;> simp [toSymbolicVal] at hstrip
    · exact ⟨res, hdone, rfl, .matchSum hread_llbc (Or.inl ⟨_, _, hstrip_eq, rfl⟩) heval_llbc⟩
    · exact ⟨res, hdone, rfl, .matchSum hread_llbc (Or.inr ⟨_, _, hstrip_eq, rfl⟩) heval_llbc⟩
  | output hread hcopy =>
    subst hS
    obtain ⟨v₀, hv₀, rfl, hread_llbc⟩ := hread.to_llbc hΩ
    obtain ⟨_, _, hcopy_llbc⟩ := hcopy.to_llbc
    rw [ofSymbolicVal_toSymbolicVal_of_isLLBC hv₀] at hcopy_llbc
    exact ⟨.done .unit Ω, done_isLLBC hΩ, rfl, .output hread_llbc hcopy_llbc⟩
  | @assign _ _ S' S'' p rv h v v_p u hrv hres hlook hoverwrite hupd hfresh hsize_p hsize_v =>
    subst hS
    obtain ⟨v_llbc, Ω', hv_isLLBC, hΩ', rfl, rfl, hrv_llbc⟩ := hrv.to_llbc hΩ
    obtain ⟨hnotAbs, vp_llbc, hvp, hlook_llbc, rfl⟩ := lookup_inv hΩ' hlook
    obtain ⟨Ω'', hΩ'', rfl, hupd_llbc⟩ := update_inv hΩ' hnotAbs hv_isLLBC hupd
    refine ⟨.done .unit (Ω''.set (.unnamed u) vp_llbc), done_isLLBC (set_isLLBC_aux hΩ'' _ hvp),
      by simp [toSymbolicStepResult, toSymbolicOutcome, toSymbolicIdent], ?_⟩
    exact .assign hrv_llbc (hres.to_llbc hΩ').2 hlook_llbc
      (by simpa [toSymbolicVal_canOverwriteInAssign_of_isLLBC hvp] using hoverwrite) hupd_llbc
      (by simpa [toSymbolicState_apply, ofSymbolicIdent] using hfresh)
      (by simpa [toSymbolicVal_sizeof_of_isLLBC hvp] using hsize_p)
      (by simpa [toSymbolicVal_sizeof_of_isLLBC hv_isLLBC] using hsize_v)
  | ret k _ => subst hS; exact ⟨.done .ret Ω, done_isLLBC hΩ, rfl, .ret k Ω⟩
  | panic k _ => subst hS; exact ⟨.done .panic Ω, done_isLLBC hΩ, rfl, .panic k Ω⟩
  | brk k _ i => subst hS; exact ⟨.done (.brk i) Ω, done_isLLBC hΩ, rfl, .brk k Ω i⟩
  | cont k _ i => subst hS; exact ⟨.done (.cont i) Ω, done_isLLBC hΩ, rfl, .cont k Ω i⟩
  | loopBreakInner _ ih =>
    subst hS
    obtain ⟨_, hdone, hres_eq, heval_llbc⟩ := ih hΩ rfl
    obtain ⟨Ω', hΩ', rfl, rfl⟩ := eq_toSymbolicStepResult_done hdone hres_eq
    exact ⟨.done .unit Ω', done_isLLBC hΩ', rfl, .loopBreakInner heval_llbc⟩
  | loopBreakOuter _ ih =>
    subst hS
    obtain ⟨_, hdone, hres_eq, heval_llbc⟩ := ih hΩ rfl
    obtain ⟨Ω', hΩ', rfl, rfl⟩ := eq_toSymbolicStepResult_done hdone hres_eq
    exact ⟨.done (.brk _) Ω', done_isLLBC hΩ', rfl, .loopBreakOuter heval_llbc⟩
  | loopContinueInner _ _ ih₁ ih₂ =>
    subst hS
    obtain ⟨_, hdone₁, hres₁_eq, heval₁_llbc⟩ := ih₁ hΩ rfl
    obtain ⟨Ω', hΩ', rfl, rfl⟩ := eq_toSymbolicStepResult_done hdone₁ hres₁_eq
    obtain ⟨res₂, hdone₂, rfl, heval₂_llbc⟩ := ih₂ hΩ' rfl
    exact ⟨res₂, hdone₂, rfl, .loopContinueInner heval₁_llbc heval₂_llbc⟩
  | loopContinueOuter _ ih =>
    subst hS
    obtain ⟨_, hdone, hres_eq, heval_llbc⟩ := ih hΩ rfl
    obtain ⟨Ω', hΩ', rfl, rfl⟩ := eq_toSymbolicStepResult_done hdone hres_eq
    exact ⟨.done (.cont _) Ω', done_isLLBC hΩ', rfl, .loopContinueOuter heval_llbc⟩
  | loopPanic _ ih =>
    subst hS
    obtain ⟨_, hdone, hres_eq, heval_llbc⟩ := ih hΩ rfl
    obtain ⟨Ω', hΩ', rfl, rfl⟩ := eq_toSymbolicStepResult_done hdone hres_eq
    exact ⟨.done .panic Ω', done_isLLBC hΩ', rfl, .loopPanic heval_llbc⟩
  | loopReturn _ ih =>
    subst hS
    obtain ⟨_, hdone, hres_eq, heval_llbc⟩ := ih hΩ rfl
    obtain ⟨Ω', hΩ', rfl, rfl⟩ := eq_toSymbolicStepResult_done hdone hres_eq
    exact ⟨.done .ret Ω', done_isLLBC hΩ', rfl, .loopReturn heval_llbc⟩
  | loopDiv _ ih =>
    subst hS
    obtain ⟨_, _, hres_eq, heval_llbc⟩ := ih hΩ rfl
    cases eq_toSymbolicStepResult_div hres_eq
    exact ⟨.div, div_isLLBC, rfl, .loopDiv heval_llbc⟩
  | callRet hfd hargs hinit _ hdrop hpop ih =>
    subst hS
    have hfd_llbc := (ofSymbolicProg_findFun? prog _).trans (congrArg (Option.map ofSymbolicFunDecl) hfd)
    obtain ⟨Ω₁, hΩ₁, rfl, hargs_llbc⟩ := hargs.to_llbc hΩ
    obtain ⟨Ω₂, hΩ₂, rfl, hinit_llbc⟩ := hinit.to_llbc hΩ₁
    obtain ⟨_, hdone_body, hres_eq, hbody_llbc⟩ := ih hΩ₂ rfl
    obtain ⟨Ω₃, hΩ₃, rfl, rfl⟩ := eq_toSymbolicStepResult_done hdone_body hres_eq
    obtain ⟨Ω₄, hΩ₄, rfl, hdrop_llbc⟩ := hdrop.to_llbc hΩ₃
    obtain ⟨Ω₅, hΩ₅, rfl, hpop_llbc⟩ := hpop.to_llbc hΩ₄
    simp only [toSymbolicState_freshVarShift, List.map_append, List.map_cons,
      ofSymbolicVarTy, ofSymbolicFunDecl_shiftVars_params, ofSymbolicFunDecl_shiftVars_locals,
      ofSymbolicFunDecl_shiftVars_retVar, ofSymbolicFunDecl_shiftVars_retTy,
      ofSymbolicFunDecl_shiftVars_body] at hargs_llbc hinit_llbc hbody_llbc hdrop_llbc hpop_llbc
    exact ⟨.done .unit Ω₅, done_isLLBC hΩ₅, rfl,
      .callRet hfd_llbc hargs_llbc hinit_llbc hbody_llbc hdrop_llbc hpop_llbc⟩
  | callPanic hfd hargs hinit _ ih =>
    subst hS
    have hfd_llbc := (ofSymbolicProg_findFun? prog _).trans (congrArg (Option.map ofSymbolicFunDecl) hfd)
    obtain ⟨Ω₁, hΩ₁, rfl, hargs_llbc⟩ := hargs.to_llbc hΩ
    obtain ⟨Ω₂, hΩ₂, rfl, hinit_llbc⟩ := hinit.to_llbc hΩ₁
    obtain ⟨_, hdone_body, hres_eq, hbody_llbc⟩ := ih hΩ₂ rfl
    obtain ⟨Ω₃, hΩ₃, rfl, rfl⟩ := eq_toSymbolicStepResult_done hdone_body hres_eq
    simp only [toSymbolicState_freshVarShift, List.map_cons,
      ofSymbolicVarTy, ofSymbolicFunDecl_shiftVars_params, ofSymbolicFunDecl_shiftVars_locals,
      ofSymbolicFunDecl_shiftVars_retVar, ofSymbolicFunDecl_shiftVars_retTy,
      ofSymbolicFunDecl_shiftVars_body] at hargs_llbc hinit_llbc hbody_llbc
    exact ⟨.done .panic Ω₃, done_isLLBC hΩ₃, rfl,
      .callPanic hfd_llbc hargs_llbc hinit_llbc hbody_llbc⟩
  | callDiv hfd hargs hinit _ ih =>
    subst hS
    have hfd_llbc := (ofSymbolicProg_findFun? prog _).trans (congrArg (Option.map ofSymbolicFunDecl) hfd)
    obtain ⟨Ω₁, hΩ₁, rfl, hargs_llbc⟩ := hargs.to_llbc hΩ
    obtain ⟨Ω₂, hΩ₂, rfl, hinit_llbc⟩ := hinit.to_llbc hΩ₁
    obtain ⟨_, _, hres_eq, hbody_llbc⟩ := ih hΩ₂ rfl
    cases eq_toSymbolicStepResult_div hres_eq
    simp only [toSymbolicState_freshVarShift, List.map_cons,
      ofSymbolicVarTy, ofSymbolicFunDecl_shiftVars_params, ofSymbolicFunDecl_shiftVars_locals,
      ofSymbolicFunDecl_shiftVars_retVar, ofSymbolicFunDecl_shiftVars_retTy,
      ofSymbolicFunDecl_shiftVars_body] at hargs_llbc hinit_llbc hbody_llbc
    exact ⟨.div, div_isLLBC, rfl, .callDiv hfd_llbc hargs_llbc hinit_llbc hbody_llbc⟩

theorem StepEvalStmt.of_llbc {prog : LeanDev.LLBC.Prog} {n : Nat} {Ω : LeanDev.LLBC.State} {s : LeanDev.LLBC.Stmt}
    {res : LeanDev.LLBC.StepResult}
    (hΩ : Ω.isLLBC) (heval : LeanDev.LLBC.StepEvalStmt .llbc prog n Ω s res) :
    (∀ r Ω', res = .done r Ω' → Ω'.isLLBC) ∧
      StepEvalStmt .llbc (toSymbolicProg prog) n (toSymbolicState Ω) (toSymbolicStmt s) (toSymbolicStepResult res) := by
  induction heval with
  | zero Ω₀ s₀ => exact ⟨div_isLLBC, .zero (toSymbolicState Ω₀) (toSymbolicStmt s₀)⟩
  | reorg hreorg _ ih =>
    obtain ⟨hΩ₁, hreorg'⟩ := Reorg.of_llbc hΩ hreorg
    obtain ⟨hdone, heval'⟩ := ih hΩ₁
    exact ⟨hdone, .reorg hreorg' heval'⟩
  | skip k Ω₀ => exact ⟨done_isLLBC hΩ, .skip k (toSymbolicState Ω₀)⟩
  | seqUnit _ _ ih₀ ih₁ =>
    obtain ⟨hdone₀, heval₀'⟩ := ih₀ hΩ
    obtain ⟨hdone₁, heval₁'⟩ := ih₁ (hdone₀ .unit _ rfl)
    exact ⟨hdone₁, .seqUnit heval₀' heval₁'⟩
  | @seqPropagate k Ω₀ Ω₁ s₀ s₁ r hr _ ih₀ =>
    obtain ⟨hdone₀, heval₀'⟩ := ih₀ hΩ
    exact ⟨hdone₀, .seqPropagate (by intro h; exact hr (by cases r <;> simp [toSymbolicOutcome] at h <;> rfl)) heval₀'⟩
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
    · exact ⟨hdone, .matchSum hread' (Or.inl ⟨_, _, by rw [toSymbolicVal_stripLoans_of_isLLBC hv, hstrip]; rfl, rfl⟩) heval'⟩
    · exact ⟨hdone, .matchSum hread' (Or.inr ⟨_, _, by rw [toSymbolicVal_stripLoans_of_isLLBC hv, hstrip]; rfl, rfl⟩) heval'⟩
  | output hread hcopy =>
    obtain ⟨hv, hread'⟩ := ReadPlace.of_llbc hΩ hread
    exact ⟨done_isLLBC hΩ, .output hread' (CopyVal.of_llbc hv hcopy).2⟩
  | @assign _ Ω₀ Ω' Ω'' p rv h v v_p u hrv hres hlook hoverwrite hupd hfresh hsize_p hsize_v =>
    obtain ⟨hv, hΩ', hrv'⟩ := EvalRval.of_llbc hΩ hrv
    obtain ⟨h', hnotAbs, hdec, hres'⟩ := ResolvePlace.of_llbc hΩ' hres; subst hdec
    have hvp := lookup_isLLBC_aux hΩ' hlook
    obtain ⟨hΩ'', hupd'⟩ := update_toSymbolic hΩ' hnotAbs hv hupd
    refine ⟨done_isLLBC (set_isLLBC_aux hΩ'' (.unnamed u) hvp), ?_⟩
    simpa [toSymbolicStepResult, toSymbolicOutcome, toSymbolicStmt, toSymbolicState_set, toSymbolicIdent] using
      StepEvalStmt.assign hrv' hres' (lookup_toSymbolic hnotAbs hlook)
        (by simpa [toSymbolicVal_canOverwriteInAssign_of_isLLBC hvp] using hoverwrite) hupd'
        (by simp [toSymbolicState_apply, ofSymbolicIdent, hfresh])
        (by simpa [toSymbolicVal_sizeof_of_isLLBC hvp] using hsize_p)
        (by simpa [toSymbolicVal_sizeof_of_isLLBC hv] using hsize_v)
  | ret k Ω₀ => exact ⟨done_isLLBC hΩ, .ret k (toSymbolicState Ω₀)⟩
  | panic k Ω₀ => exact ⟨done_isLLBC hΩ, .panic k (toSymbolicState Ω₀)⟩
  | brk k Ω₀ i => exact ⟨done_isLLBC hΩ, .brk k (toSymbolicState Ω₀) i⟩
  | cont k Ω₀ i => exact ⟨done_isLLBC hΩ, .cont k (toSymbolicState Ω₀) i⟩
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
    have hfd' := (toSymbolicProg_findFun? prog _).trans (congrArg (Option.map toSymbolicFunDecl) hfd)
    obtain ⟨hΩ₁, hargs'⟩ := PassArgs.of_llbc hΩ hargs
    obtain ⟨hΩ₂, hinit'⟩ := InitVars.of_llbc hΩ₁ hinit
    obtain ⟨hdone_body, hbody'⟩ := ih hΩ₂
    obtain ⟨hΩ₄, hdrop'⟩ := DropVars.of_llbc (hdone_body .ret _ rfl) hdrop
    obtain ⟨hΩ₅, hpop'⟩ := PopReturn.of_llbc hΩ₄ hpop
    simp only [← toSymbolicState_freshVarShift, List.map_append, List.map_cons,
      toSymbolicVarTy, toSymbolicFunDecl_shiftVars_params, toSymbolicFunDecl_shiftVars_locals,
      toSymbolicFunDecl_shiftVars_retVar, toSymbolicFunDecl_shiftVars_retTy,
      toSymbolicFunDecl_shiftVars_body] at hargs' hinit' hbody' hdrop' hpop'
    exact ⟨done_isLLBC hΩ₅, .callRet hfd' hargs' hinit' hbody' hdrop' hpop'⟩
  | callPanic hfd hargs hinit _ ih =>
    have hfd' := (toSymbolicProg_findFun? prog _).trans (congrArg (Option.map toSymbolicFunDecl) hfd)
    obtain ⟨hΩ₁, hargs'⟩ := PassArgs.of_llbc hΩ hargs
    obtain ⟨hΩ₂, hinit'⟩ := InitVars.of_llbc hΩ₁ hinit
    obtain ⟨hdone_body, hbody'⟩ := ih hΩ₂
    simp only [← toSymbolicState_freshVarShift, List.map_cons,
      toSymbolicVarTy, toSymbolicFunDecl_shiftVars_params, toSymbolicFunDecl_shiftVars_locals,
      toSymbolicFunDecl_shiftVars_retVar, toSymbolicFunDecl_shiftVars_retTy,
      toSymbolicFunDecl_shiftVars_body] at hargs' hinit' hbody'
    exact ⟨done_isLLBC (hdone_body .panic _ rfl), .callPanic hfd' hargs' hinit' hbody'⟩
  | callDiv hfd hargs hinit _ ih =>
    have hfd' := (toSymbolicProg_findFun? prog _).trans (congrArg (Option.map toSymbolicFunDecl) hfd)
    obtain ⟨hΩ₁, hargs'⟩ := PassArgs.of_llbc hΩ hargs
    obtain ⟨hΩ₂, hinit'⟩ := InitVars.of_llbc hΩ₁ hinit
    obtain ⟨_, hbody'⟩ := ih hΩ₂
    simp only [← toSymbolicState_freshVarShift, List.map_cons,
      toSymbolicVarTy, toSymbolicFunDecl_shiftVars_params, toSymbolicFunDecl_shiftVars_locals,
      toSymbolicFunDecl_shiftVars_retVar, toSymbolicFunDecl_shiftVars_retTy,
      toSymbolicFunDecl_shiftVars_body] at hargs' hinit' hbody'
    exact ⟨div_isLLBC, .callDiv hfd' hargs' hinit' hbody'⟩

/-- Full equivalence of terminating step-indexed evaluations between `LeanDev.LLBC` and `LeanDev.LLBCSharp`. -/
theorem stepEvalStmt_done_toSymbolic_iff {prog : LeanDev.LLBC.Prog} {n : Nat} {Ω Ω' : LeanDev.LLBC.State}
    {s : LeanDev.LLBC.Stmt} {r : LeanDev.LLBC.Outcome}
    (hΩ : Ω.isLLBC) (hΩ' : Ω'.isLLBC) :
    StepEvalStmt .llbc (toSymbolicProg prog) n (toSymbolicState Ω) (toSymbolicStmt s)
        (.done (toSymbolicOutcome r) (toSymbolicState Ω')) ↔
      LeanDev.LLBC.StepEvalStmt .llbc prog n Ω s (.done r Ω') := by
  refine ⟨fun h => ?_, fun h => (StepEvalStmt.of_llbc hΩ h).2⟩
  obtain ⟨res, hdone, hres_eq, heval⟩ := h.to_llbc hΩ
  obtain ⟨Ω₀', hΩ₀', hS_eq, rfl⟩ := eq_toSymbolicStepResult_done hdone hres_eq
  have hΩ_eq : Ω' = Ω₀' := by
    simpa [ofSymbolicState_toSymbolicState_of_isLLBC hΩ', ofSymbolicState_toSymbolicState_of_isLLBC hΩ₀'] using
      congrArg ofSymbolicState hS_eq
  simpa [hΩ_eq] using heval

/-- Full equivalence of divergence (`Diverges`) between `LeanDev.LLBC` and `LeanDev.LLBCSharp`. -/
theorem diverges_toSymbolic_iff {prog : LeanDev.LLBC.Prog} {Ω : LeanDev.LLBC.State} {s : LeanDev.LLBC.Stmt}
    (hΩ : Ω.isLLBC) :
    Diverges .llbc (toSymbolicProg prog) (toSymbolicState Ω) (toSymbolicStmt s) ↔
      LeanDev.LLBC.Diverges .llbc prog Ω s := by
  refine ⟨fun h n => ?_, fun h n => (StepEvalStmt.of_llbc hΩ (h n)).2⟩
  obtain ⟨res, _, hres_eq, heval⟩ := (h n).to_llbc hΩ
  cases eq_toSymbolicStepResult_div hres_eq
  simpa using heval

/-- Full equivalence of terminating step-indexed evaluations between `LeanDev.LLBC` (`.llbc`)
    and `LeanDev.LLBCSharp` (`.llbcPlus`). -/
theorem stepEvalStmt_llbcPlus_done_toSymbolic_iff {prog : LeanDev.LLBC.Prog} {n : Nat} {Ω Ω' : LeanDev.LLBC.State}
    {s : LeanDev.LLBC.Stmt} {r : LeanDev.LLBC.Outcome}
    (hΩ : Ω.isLLBC) (hΩ' : Ω'.isLLBC) :
    StepEvalStmt .llbcPlus (toSymbolicProg prog) n (toSymbolicState Ω) (toSymbolicStmt s)
        (.done (toSymbolicOutcome r) (toSymbolicState Ω')) ↔
      LeanDev.LLBC.StepEvalStmt .llbc prog n Ω s (.done r Ω') := by
  rw [stepEvalStmt_llbcPlus_iff_llbc (toSymbolicState_isConcrete Ω),
      stepEvalStmt_done_toSymbolic_iff hΩ hΩ']

/-- Full equivalence of divergence (`Diverges`) between `LeanDev.LLBC` (`.llbc`)
    and `LeanDev.LLBCSharp` (`.llbcPlus`). -/
theorem diverges_llbcPlus_toSymbolic_iff {prog : LeanDev.LLBC.Prog} {Ω : LeanDev.LLBC.State} {s : LeanDev.LLBC.Stmt}
    (hΩ : Ω.isLLBC) :
    Diverges .llbcPlus (toSymbolicProg prog) (toSymbolicState Ω) (toSymbolicStmt s) ↔
      LeanDev.LLBC.Diverges .llbc prog Ω s := by
  rw [diverges_llbcPlus_iff_llbc (toSymbolicState_isConcrete Ω),
      diverges_toSymbolic_iff hΩ]

/-- Every symbolic `LeanDev.LLBC` state refines itself in `LLBC+` via `StateRel.refl`. -/
theorem toSymbolicState_stateRel_refl (Ω : LeanDev.LLBC.State) :
    StateRel (toSymbolicState Ω) (toSymbolicState Ω) :=
  StateRel.refl (toSymbolicState Ω)


/-! ## Typeclasses for Overloaded `toSymbolic` and `ofSymbolic` Conversions -/

/-- Typeclass for converting `LeanDev.LLBC` entities to their symbolic `LeanDev.LLBCSharp` counterpart.
    `toSymbolic` provides an ergonomic overloaded alias across all syntax and state types, specializing
    to `toSymbolicProg` for `LLBC.Prog`, `toSymbolicFunDecl` for `LLBC.FunDecl`, `toSymbolicStmt` for
    `LLBC.Stmt`, and `toSymbolicState` for `LLBC.State`. -/
class ToSymbolic (α : Type) (β : outParam Type) where
  toSymbolic : α → β

/-- Typeclass for converting concrete `LeanDev.LLBCSharp` entities back to `LeanDev.LLBC`. -/
class OfSymbolic (α : Type) (β : outParam Type) where
  ofSymbolic : α → β

export ToSymbolic (toSymbolic)
export OfSymbolic (ofSymbolic)

@[reducible] instance : ToSymbolic LeanDev.LLBC.Ident LeanDev.LLBCSharp.Ident := ⟨toSymbolicIdent⟩
@[reducible] instance : OfSymbolic LeanDev.LLBCSharp.Ident LeanDev.LLBC.Ident := ⟨ofSymbolicIdent⟩

@[reducible] instance : ToSymbolic LeanDev.LLBC.Field LeanDev.LLBCSharp.Field := ⟨toSymbolicField⟩
@[reducible] instance : OfSymbolic LeanDev.LLBCSharp.Field LeanDev.LLBC.Field := ⟨ofSymbolicField⟩

@[reducible] instance : ToSymbolic LeanDev.LLBC.Ty LeanDev.LLBCSharp.Ty := ⟨toSymbolicTy⟩
@[reducible] instance : OfSymbolic LeanDev.LLBCSharp.Ty LeanDev.LLBC.Ty := ⟨ofSymbolicTy⟩

@[reducible] instance : ToSymbolic (Var × LeanDev.LLBC.Ty) (Var × LeanDev.LLBCSharp.Ty) := ⟨toSymbolicVarTy⟩
@[reducible] instance : OfSymbolic (Var × LeanDev.LLBCSharp.Ty) (Var × LeanDev.LLBC.Ty) := ⟨ofSymbolicVarTy⟩

@[reducible] instance : ToSymbolic LeanDev.LLBC.Place LeanDev.LLBCSharp.Place := ⟨toSymbolicPlace⟩
@[reducible] instance : OfSymbolic LeanDev.LLBCSharp.Place LeanDev.LLBC.Place := ⟨ofSymbolicPlace⟩

@[reducible] instance : ToSymbolic LeanDev.LLBC.Lit LeanDev.LLBCSharp.Lit := ⟨toSymbolicLit⟩
@[reducible] instance : OfSymbolic LeanDev.LLBCSharp.Lit LeanDev.LLBC.Lit := ⟨ofSymbolicLit⟩

@[reducible] instance : ToSymbolic LeanDev.LLBC.Operand LeanDev.LLBCSharp.Operand := ⟨toSymbolicOperand⟩
@[reducible] instance : OfSymbolic LeanDev.LLBCSharp.Operand LeanDev.LLBC.Operand := ⟨ofSymbolicOperand⟩

@[reducible] instance : ToSymbolic LeanDev.LLBC.UnOp LeanDev.LLBCSharp.UnOp := ⟨toSymbolicUnOp⟩
@[reducible] instance : OfSymbolic LeanDev.LLBCSharp.UnOp LeanDev.LLBC.UnOp := ⟨ofSymbolicUnOp⟩

@[reducible] instance : ToSymbolic LeanDev.LLBC.BinOp LeanDev.LLBCSharp.BinOp := ⟨toSymbolicBinOp⟩
@[reducible] instance : OfSymbolic LeanDev.LLBCSharp.BinOp LeanDev.LLBC.BinOp := ⟨ofSymbolicBinOp⟩

@[reducible] instance : ToSymbolic LeanDev.LLBC.Rval LeanDev.LLBCSharp.Rval := ⟨toSymbolicRval⟩
@[reducible] instance : OfSymbolic LeanDev.LLBCSharp.Rval LeanDev.LLBC.Rval := ⟨ofSymbolicRval⟩

@[reducible] instance : ToSymbolic LeanDev.LLBC.Stmt LeanDev.LLBCSharp.Stmt := ⟨toSymbolicStmt⟩
@[reducible] instance : OfSymbolic LeanDev.LLBCSharp.Stmt LeanDev.LLBC.Stmt := ⟨ofSymbolicStmt⟩

@[reducible] instance : ToSymbolic LeanDev.LLBC.FunDecl LeanDev.LLBCSharp.FunDecl := ⟨toSymbolicFunDecl⟩
@[reducible] instance : OfSymbolic LeanDev.LLBCSharp.FunDecl LeanDev.LLBC.FunDecl := ⟨ofSymbolicFunDecl⟩

@[reducible] instance : ToSymbolic LeanDev.LLBC.Prog LeanDev.LLBCSharp.Prog := ⟨toSymbolicProg⟩
@[reducible] instance : OfSymbolic LeanDev.LLBCSharp.Prog LeanDev.LLBC.Prog := ⟨ofSymbolicProg⟩

@[reducible] instance : ToSymbolic LeanDev.LLBC.Outcome LeanDev.LLBCSharp.Outcome := ⟨toSymbolicOutcome⟩
@[reducible] instance : OfSymbolic LeanDev.LLBCSharp.Outcome LeanDev.LLBC.Outcome := ⟨ofSymbolicOutcome⟩

@[reducible] instance : ToSymbolic LeanDev.LLBC.Cap LeanDev.LLBCSharp.Cap := ⟨toSymbolicCap⟩
@[reducible] instance : OfSymbolic LeanDev.LLBCSharp.Cap LeanDev.LLBC.Cap := ⟨ofSymbolicCap⟩

@[reducible] instance : ToSymbolic LeanDev.LLBC.Val LeanDev.LLBCSharp.Val := ⟨toSymbolicVal⟩
@[reducible] instance : OfSymbolic LeanDev.LLBCSharp.Val LeanDev.LLBC.Val := ⟨ofSymbolicVal⟩

@[reducible] instance : ToSymbolic LeanDev.LLBC.State LeanDev.LLBCSharp.State := ⟨toSymbolicState⟩
@[reducible] instance : OfSymbolic LeanDev.LLBCSharp.State LeanDev.LLBC.State := ⟨ofSymbolicState⟩

@[reducible] instance : ToSymbolic LeanDev.LLBC.StepResult LeanDev.LLBCSharp.StepResult := ⟨toSymbolicStepResult⟩
@[reducible] instance : OfSymbolic LeanDev.LLBCSharp.StepResult LeanDev.LLBC.StepResult := ⟨ofSymbolicStepResult⟩

@[simp] theorem toSymbolic_prog_eq (prog : LeanDev.LLBC.Prog) : toSymbolic prog = toSymbolicProg prog := rfl
@[simp] theorem ofSymbolic_prog_eq (prog : LeanDev.LLBCSharp.Prog) : ofSymbolic prog = ofSymbolicProg prog := rfl
@[simp] theorem toSymbolic_funDecl_eq (fd : LeanDev.LLBC.FunDecl) : toSymbolic fd = toSymbolicFunDecl fd := rfl
@[simp] theorem ofSymbolic_funDecl_eq (fd : LeanDev.LLBCSharp.FunDecl) : ofSymbolic fd = ofSymbolicFunDecl fd := rfl
@[simp] theorem toSymbolic_stmt_eq (s : LeanDev.LLBC.Stmt) : toSymbolic s = toSymbolicStmt s := rfl
@[simp] theorem ofSymbolic_stmt_eq (s : LeanDev.LLBCSharp.Stmt) : ofSymbolic s = ofSymbolicStmt s := rfl
@[simp] theorem toSymbolic_state_eq (Ω : LeanDev.LLBC.State) : toSymbolic Ω = toSymbolicState Ω := rfl
@[simp] theorem ofSymbolic_state_eq (Ω : LeanDev.LLBCSharp.State) : ofSymbolic Ω = ofSymbolicState Ω := rfl

/-! ## Dot-Notation Aliases on Concrete Types -/

abbrev _root_.LeanDev.LLBC.Ident.toSymbolic := toSymbolicIdent
abbrev _root_.LeanDev.LLBCSharp.Ident.ofSymbolic := ofSymbolicIdent
abbrev _root_.LeanDev.LLBC.Field.toSymbolic := toSymbolicField
abbrev _root_.LeanDev.LLBCSharp.Field.ofSymbolic := ofSymbolicField
abbrev _root_.LeanDev.LLBC.Ty.toSymbolic := toSymbolicTy
abbrev _root_.LeanDev.LLBCSharp.Ty.ofSymbolic := ofSymbolicTy
abbrev _root_.LeanDev.LLBC.Place.toSymbolic := toSymbolicPlace
abbrev _root_.LeanDev.LLBCSharp.Place.ofSymbolic := ofSymbolicPlace
abbrev _root_.LeanDev.LLBC.Lit.toSymbolic := toSymbolicLit
abbrev _root_.LeanDev.LLBCSharp.Lit.ofSymbolic := ofSymbolicLit
abbrev _root_.LeanDev.LLBC.Operand.toSymbolic := toSymbolicOperand
abbrev _root_.LeanDev.LLBCSharp.Operand.ofSymbolic := ofSymbolicOperand
abbrev _root_.LeanDev.LLBC.UnOp.toSymbolic := toSymbolicUnOp
abbrev _root_.LeanDev.LLBCSharp.UnOp.ofSymbolic := ofSymbolicUnOp
abbrev _root_.LeanDev.LLBC.BinOp.toSymbolic := toSymbolicBinOp
abbrev _root_.LeanDev.LLBCSharp.BinOp.ofSymbolic := ofSymbolicBinOp
abbrev _root_.LeanDev.LLBC.Rval.toSymbolic := toSymbolicRval
abbrev _root_.LeanDev.LLBCSharp.Rval.ofSymbolic := ofSymbolicRval
abbrev _root_.LeanDev.LLBC.Stmt.toSymbolic := toSymbolicStmt
abbrev _root_.LeanDev.LLBCSharp.Stmt.ofSymbolic := ofSymbolicStmt
abbrev _root_.LeanDev.LLBC.FunDecl.toSymbolic := toSymbolicFunDecl
abbrev _root_.LeanDev.LLBCSharp.FunDecl.ofSymbolic := ofSymbolicFunDecl
abbrev _root_.LeanDev.LLBC.Prog.toSymbolic := toSymbolicProg
abbrev _root_.LeanDev.LLBCSharp.Prog.ofSymbolic := ofSymbolicProg
abbrev _root_.LeanDev.LLBC.Outcome.toSymbolic := toSymbolicOutcome
abbrev _root_.LeanDev.LLBCSharp.Outcome.ofSymbolic := ofSymbolicOutcome
abbrev _root_.LeanDev.LLBC.Cap.toSymbolic := toSymbolicCap
abbrev _root_.LeanDev.LLBCSharp.Cap.ofSymbolic := ofSymbolicCap
abbrev _root_.LeanDev.LLBC.Val.toSymbolic := toSymbolicVal
abbrev _root_.LeanDev.LLBCSharp.Val.ofSymbolic := ofSymbolicVal
abbrev _root_.LeanDev.LLBC.State.toSymbolic := toSymbolicState
abbrev _root_.LeanDev.LLBCSharp.State.ofSymbolic := ofSymbolicState
abbrev _root_.LeanDev.LLBC.StepResult.toSymbolic := toSymbolicStepResult
abbrev _root_.LeanDev.LLBCSharp.StepResult.ofSymbolic := ofSymbolicStepResult

end LeanDev.LLBCSharp
