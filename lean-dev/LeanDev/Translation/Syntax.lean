/-
  Conversion to symbolic, Conversion to concrete, and Semantic Equivalence Between
  `LeanDev.LLBC` (mode `.llbc`) and `LeanDev.LLBCSharp` (mode `.llbc`).

  This module provides:
  1. Syntax conversion to symbolic functions (`toSymbolicTy`, `toSymbolicField`, `toSymbolicPlace`,
     `toSymbolicOperand`, `toSymbolicRval`, `toSymbolicStmt`, `toSymbolicFunDecl`, `toSymbolicProg`)
     and their exact inverses (`ofSymbolic*`), with round-trip identity theorems.
  2. Value, hole, and state translations (`toSymbolicVal`, `ofSymbolicVal`, `toSymbolicVal?`,
     `ofSymbolicVal?`, `toSymbolicState`, `ofSymbolicState`, `toSymbolicEnvState`,
     `ofSymbolicEnvState`, `toSymbolicState?`, `ofSymbolicState?`) between pure `LLBC` states
     in `LeanDev.LLBC` and concrete states / bundled `EnvState`s in `LeanDev.LLBCSharp`.
  3. Full semantic coincidence theorems between `LeanDev.LLBC` (in `.llbc` mode) and
     `LeanDev.LLBCSharp` (in `.llbc` mode) for `ResolvePlace`, `ReadPlace`, `CopyValEnv`,
     `EvalOpEnv`, `EvalRvalEnv`, `ReorgEnv`, `StepEvalStmtEnv`, and `DivergesEnv`.
-/
import LeanDev.LLBC.Holes
import LeanDev.LLBCSharp.Basic.Holes

namespace LeanDev.LLBCSharp

/-! ## 1. Syntax Conversion to symbolic and Conversion to concrete Functions -/

/-- Total conversion from `LeanDev.LLBC.Ident` to `LeanDev.LLBCSharp.Ident` (projects all frames to `.var`). -/
def toSymbolicIdent : LeanDev.LLBC.Ident → LeanDev.LLBCSharp.Ident
  | .scoped ⟨_, x⟩ => .var x
  | .unnamed i => .unnamed i

/-- Partial conversion from `LeanDev.LLBC.Ident` to `LeanDev.LLBCSharp.Ident` (retains only active frame 0). -/
def toSymbolicIdent? : LeanDev.LLBC.Ident → Option LeanDev.LLBCSharp.Ident
  | .scoped ⟨0, x⟩ => some (.var x)
  | .scoped ⟨_, _⟩ => none
  | .unnamed i => some (.unnamed i)

/-- OfSymbolic an environment identifier from `LeanDev.LLBCSharp` to active frame `0` in `LeanDev.LLBC`. -/
def ofSymbolicIdent : LeanDev.LLBCSharp.Ident → LeanDev.LLBC.Ident
  | .var x => .var x
  | .unnamed i => .unnamed i

@[simp]
theorem toSymbolicIdent_ofSymbolicIdent (id : LeanDev.LLBCSharp.Ident) :
    toSymbolicIdent (ofSymbolicIdent id) = id := by
  cases id <;> rfl

@[simp]
theorem toSymbolicIdent?_ofSymbolicIdent (id : LeanDev.LLBCSharp.Ident) :
    toSymbolicIdent? (ofSymbolicIdent id) = some id := by
  cases id <;> rfl

theorem ofSymbolicIdent_injective : Function.Injective ofSymbolicIdent := by
  intro a b h; simpa using congrArg toSymbolicIdent h

theorem ofSymbolicIdent_eq_of_toSymbolicIdent? {id : LeanDev.LLBC.Ident} {id' : LeanDev.LLBCSharp.Ident}
    (h : toSymbolicIdent? id = some id') : ofSymbolicIdent id' = id := by
  match id with
  | .scoped ⟨f, x⟩ =>
    cases f with
    | ofNat n =>
      cases n with
      | zero =>
        simp only [toSymbolicIdent?] at h
        cases h; rfl
      | succ n =>
        simp only [toSymbolicIdent?] at h; contradiction
    | negSucc n =>
      simp only [toSymbolicIdent?] at h; contradiction
  | .unnamed i =>
    simp only [toSymbolicIdent?] at h
    cases h; rfl

theorem toSymbolicIdent?_injective {id₁ id₂ : LeanDev.LLBC.Ident} {id' : LeanDev.LLBCSharp.Ident}
    (h₁ : toSymbolicIdent? id₁ = some id') (h₂ : toSymbolicIdent? id₂ = some id') : id₁ = id₂ := by
  rw [← ofSymbolicIdent_eq_of_toSymbolicIdent? h₁, ← ofSymbolicIdent_eq_of_toSymbolicIdent? h₂]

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

class ToSymbolic (α : Type) (β : outParam Type) where
  toSymbolic : α → β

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

@[simp] theorem toSymbolic_prog_eq (prog : LeanDev.LLBC.Prog) : toSymbolic prog = toSymbolicProg prog := rfl
@[simp] theorem ofSymbolic_prog_eq (prog : LeanDev.LLBCSharp.Prog) : ofSymbolic prog = ofSymbolicProg prog := rfl
@[simp] theorem toSymbolic_funDecl_eq (fd : LeanDev.LLBC.FunDecl) : toSymbolic fd = toSymbolicFunDecl fd := rfl
@[simp] theorem ofSymbolic_funDecl_eq (fd : LeanDev.LLBCSharp.FunDecl) : ofSymbolic fd = ofSymbolicFunDecl fd := rfl
@[simp] theorem toSymbolic_stmt_eq (s : LeanDev.LLBC.Stmt) : toSymbolic s = toSymbolicStmt s := rfl
@[simp] theorem ofSymbolic_stmt_eq (s : LeanDev.LLBCSharp.Stmt) : ofSymbolic s = ofSymbolicStmt s := rfl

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

end LeanDev.LLBCSharp
