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
import LeanDev.LLBCSharp.CallFraming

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

/-- ToSymbolic an `LLBC` state (`LeanDev.LLBC.State`) to an `LLBCSharp` state (`LeanDev.LLBCSharp.State`),
    filtering to active-frame (`frame = 0`) program variables and unnamed ghost variables. -/
def toSymbolicState (Ω : LeanDev.LLBC.State) : LeanDev.LLBCSharp.State :=
  { env := Iris.Std.PartialMap.ofList (M := LeanDev.LLBCSharp.StateF)
      ((Iris.Std.FiniteMap.toList (M := LeanDev.LLBC.StateF) Ω).filterMap fun (id, v) =>
        (toSymbolicIdent? id).map (fun id' => (id', toSymbolicVal v)))
    abs := [] }

/-- OfSymbolic an `LLBCSharp` state (`LeanDev.LLBCSharp.State`) to an `LLBC` state (`LeanDev.LLBC.State`). -/
def ofSymbolicState (Ω : LeanDev.LLBCSharp.State) : LeanDev.LLBC.State :=
  Iris.Std.PartialMap.map (M := LeanDev.LLBC.StateF) ofSymbolicVal
    (Iris.Std.FiniteMap.kmap (M := LeanDev.LLBCSharp.StateF) (M' := LeanDev.LLBC.StateF) ofSymbolicIdent Ω.env)

private theorem filterMap_map_fst (L : List (LeanDev.LLBC.Ident × LeanDev.LLBC.Val)) :
    (L.filterMap fun (id, v) => (toSymbolicIdent? id).map (fun id' => (id', toSymbolicVal v))).map Prod.fst =
    (L.map Prod.fst).filterMap toSymbolicIdent? := by
  induction L with
  | nil => rfl
  | cons hd tl ih =>
    rcases hd with ⟨id, v⟩
    simp only [List.filterMap_cons, List.map_cons]
    cases toSymbolicIdent? id with
    | none => simp [ih]
    | some id' => simp [ih]

private theorem noDupKeys_toSymbolicState_list (Ω : LeanDev.LLBC.State) :
    Iris.Std.NoDupKeys ((Iris.Std.FiniteMap.toList (M := LeanDev.LLBC.StateF) Ω).filterMap fun (id, v) =>
      (toSymbolicIdent? id).map (fun id' => (id', toSymbolicVal v))) := by
  change List.Nodup _
  rw [filterMap_map_fst]
  refine FromMathlib.Nodup.filterMap (fun a a' b hb hb' => ?_)
    (Iris.Std.LawfulFiniteMap.toList_noDupKeys (M := LeanDev.LLBC.StateF) (m := Ω))
  simp only [Option.mem_def] at hb hb'
  exact toSymbolicIdent?_injective hb hb'

@[simp]
theorem toSymbolicState_abs (Ω : LeanDev.LLBC.State) :
    (toSymbolicState Ω).abs = [] := rfl

@[simp]
theorem toSymbolicState_apply (Ω : LeanDev.LLBC.State) (id : LeanDev.LLBCSharp.Ident) :
    (toSymbolicState Ω) id = (Ω (ofSymbolicIdent id)).map toSymbolicVal := by
  change Iris.Std.PartialMap.get? (M := LeanDev.LLBCSharp.StateF) (toSymbolicState Ω).env id = _
  dsimp [toSymbolicState]
  have hdup := noDupKeys_toSymbolicState_list Ω
  cases hget : Ω (ofSymbolicIdent id) with
  | some v =>
    have hmem : (ofSymbolicIdent id, v) ∈ Iris.Std.FiniteMap.toList (M := LeanDev.LLBC.StateF) Ω :=
      Iris.Std.LawfulFiniteMap.toList_get.mpr hget
    have hfilter : (id, toSymbolicVal v) ∈
        ((Iris.Std.FiniteMap.toList (M := LeanDev.LLBC.StateF) Ω).filterMap fun (id', v') =>
          (toSymbolicIdent? id').map (fun id'' => (id'', toSymbolicVal v'))) := by
      refine List.mem_filterMap.mpr ⟨(ofSymbolicIdent id, v), hmem, ?_⟩
      simp only [toSymbolicIdent?_ofSymbolicIdent, Option.map_some]
    exact Iris.Std.LawfulPartialMap.get?_ofList_some hfilter hdup
  | none =>
    refine Iris.Std.LawfulPartialMap.get?_ofList_none ?_ hdup
    rintro ⟨w, hw⟩
    obtain ⟨⟨k, v'⟩, hk, heq⟩ := List.mem_filterMap.mp hw
    simp only [Option.map_eq_some_iff] at heq
    obtain ⟨id'', hid'', heq'⟩ := heq
    have hk_eq : k = ofSymbolicIdent id := (ofSymbolicIdent_eq_of_toSymbolicIdent? (by
      have heq_fst := (Prod.mk.injEq _ _ _ _).mp heq'
      rwa [heq_fst.1] at hid'')).symm
    subst hk_eq
    have hget' : Ω (ofSymbolicIdent id) = some v' :=
      Iris.Std.LawfulFiniteMap.toList_get.mp hk
    simp [hget'] at hget

theorem get?_kmap_ofSymbolicIdent (env : LeanDev.LLBCSharp.Env) (id : LeanDev.LLBCSharp.Ident) :
    Iris.Std.PartialMap.get? (M := LeanDev.LLBC.StateF)
      (Iris.Std.FiniteMap.kmap (M := LeanDev.LLBCSharp.StateF) (M' := LeanDev.LLBC.StateF) ofSymbolicIdent env) (ofSymbolicIdent id) =
      Iris.Std.PartialMap.get? (M := LeanDev.LLBCSharp.StateF) env id := by
  have hnodup := Iris.Std.LawfulFiniteMap.noDupKeys_map_key ofSymbolicIdent_injective
    (Iris.Std.LawfulFiniteMap.toList_noDupKeys (M := LeanDev.LLBCSharp.StateF) (m := env))
  cases hget : Iris.Std.PartialMap.get? env id with
  | some v =>
    refine Iris.Std.LawfulPartialMap.get?_ofList_some ?_ hnodup
    exact List.mem_map.mpr ⟨(id, v), Iris.Std.LawfulFiniteMap.toList_get.mpr hget, rfl⟩
  | none =>
    refine Iris.Std.LawfulPartialMap.get?_ofList_none ?_ hnodup
    rintro ⟨v, hv⟩
    obtain ⟨⟨k, v'⟩, hk, heq⟩ := List.mem_map.mp hv
    have hk_eq : k = id := ofSymbolicIdent_injective (Prod.ext_iff.mp heq).1
    subst hk_eq
    have hget' := (Iris.Std.LawfulFiniteMap.toList_get (M := LeanDev.LLBCSharp.StateF)).mp hk
    simp [hget'] at hget

@[simp]
theorem ofSymbolicState_apply (Ω : LeanDev.LLBCSharp.State) (id : LeanDev.LLBCSharp.Ident) :
    (ofSymbolicState Ω) (ofSymbolicIdent id) = (Ω id).map ofSymbolicVal := by
  change Iris.Std.PartialMap.get? (M := LeanDev.LLBC.StateF) (ofSymbolicState Ω) (ofSymbolicIdent id) = _
  dsimp [ofSymbolicState]
  rw [Iris.Std.LawfulPartialMap.get?_map (M := LeanDev.LLBC.StateF), get?_kmap_ofSymbolicIdent]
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
  change Iris.Std.PartialMap.get? (M := LeanDev.LLBC.StateF) (ofSymbolicState Ω) id = some v at h
  dsimp [ofSymbolicState] at h
  rw [Iris.Std.LawfulPartialMap.get?_map (M := LeanDev.LLBC.StateF)] at h
  cases hget : Iris.Std.PartialMap.get? (M := LeanDev.LLBC.StateF)
    (Iris.Std.FiniteMap.kmap (M := LeanDev.LLBCSharp.StateF) (M' := LeanDev.LLBC.StateF) ofSymbolicIdent Ω.env) id with
  | none => simp [hget] at h
  | some v₀ =>
    simp [hget] at h; subst h
    exact ofSymbolicVal_isLLBC v₀

theorem ofSymbolicState_isSingleFrame (S : State) : (ofSymbolicState S).isSingleFrame := by
  intro f x hf
  change Iris.Std.PartialMap.get? (M := LeanDev.LLBC.StateF) (ofSymbolicState S) (.scoped ⟨f, x⟩) = none
  dsimp [ofSymbolicState]
  rw [Iris.Std.LawfulPartialMap.get?_map (M := LeanDev.LLBC.StateF)]
  cases hget : Iris.Std.PartialMap.get? (M := LeanDev.LLBC.StateF)
    (Iris.Std.FiniteMap.kmap (M := LeanDev.LLBCSharp.StateF) (M' := LeanDev.LLBC.StateF) ofSymbolicIdent S.env) (.scoped ⟨f, x⟩) with
  | none => rfl
  | some v =>
    exfalso
    have hmem := (Iris.Std.LawfulFiniteMap.toList_get (M := LeanDev.LLBC.StateF)).mpr hget
    have hperm := Iris.Std.LawfulFiniteMap.toList_kmap (M := LeanDev.LLBCSharp.StateF) (M' := LeanDev.LLBC.StateF)
      (f := ofSymbolicIdent) ofSymbolicIdent_injective (m := S.env)
    rw [hperm.mem_iff, List.mem_map] at hmem
    obtain ⟨⟨id', v'⟩, _, heq⟩ := hmem
    simp only [Prod.mk.injEq] at heq
    obtain ⟨heq_id, _⟩ := heq
    cases id' with
    | var y =>
      simp only [ofSymbolicIdent, LeanDev.LLBC.Ident.var] at heq_id
      injection heq_id with heq_sv
      injection heq_sv with hf_eq _
      exact hf hf_eq.symm
    | unnamed u =>
      simp only [ofSymbolicIdent] at heq_id
      nomatch heq_id

@[simp]
theorem toSymbolicState_ofSymbolicState (S : State) (hconc : S.isConcrete) :
    toSymbolicState (ofSymbolicState S) = S := by
  refine State.ext (fun id => ?_) (by simp [hconc.1])
  simp only [toSymbolicState_apply]
  cases id with
  | var x =>
    change (Iris.Std.PartialMap.get? (M := LeanDev.LLBC.StateF) (ofSymbolicState S) (LeanDev.LLBC.Ident.var x)).map toSymbolicVal = S (.var x)
    dsimp [ofSymbolicState]
    rw [Iris.Std.LawfulPartialMap.get?_map (M := LeanDev.LLBC.StateF)]
    have hget := get?_kmap_ofSymbolicIdent S.env (.var x)
    simp only [ofSymbolicIdent, LeanDev.LLBC.Ident.var] at hget
    rw [hget]
    change Option.map toSymbolicVal (Option.map ofSymbolicVal (S (.var x))) = S (.var x)
    cases h : S (.var x) with
    | none => rfl
    | some v =>
      simp only [Option.map_some]
      rw [toSymbolicVal_ofSymbolicVal_of_isConcrete (hconc.2 (.var x) v h)]
  | unnamed u =>
    change (Iris.Std.PartialMap.get? (M := LeanDev.LLBC.StateF) (ofSymbolicState S) (.unnamed u)).map toSymbolicVal = S (.unnamed u)
    dsimp [ofSymbolicState]
    rw [Iris.Std.LawfulPartialMap.get?_map (M := LeanDev.LLBC.StateF)]
    have hget := get?_kmap_ofSymbolicIdent S.env (.unnamed u)
    simp only [ofSymbolicIdent] at hget
    rw [hget]
    change Option.map toSymbolicVal (Option.map ofSymbolicVal (S (.unnamed u))) = S (.unnamed u)
    cases h : S (.unnamed u) with
    | none => rfl
    | some v =>
      simp only [Option.map_some]
      rw [toSymbolicVal_ofSymbolicVal_of_isConcrete (hconc.2 (.unnamed u) v h)]

private theorem beq_ofSymbolicIdent_var (id : LeanDev.LLBCSharp.Ident) (x : Var) :
    (ofSymbolicIdent id == LeanDev.LLBC.Ident.var x) = (id == .var x) := by
  rw [Bool.eq_iff_iff, beq_iff_eq, beq_iff_eq]
  constructor
  · intro h
    cases id with
    | var y =>
      simp only [ofSymbolicIdent, LeanDev.LLBC.Ident.var] at h
      cases h; rfl
    | unnamed i =>
      simp only [ofSymbolicIdent, LeanDev.LLBC.Ident.var] at h
      nomatch h
  · intro h; subst h; rfl

private theorem beq_ofSymbolicIdent_unnamed (id : LeanDev.LLBCSharp.Ident) (u : Nat) :
    (ofSymbolicIdent id == LeanDev.LLBC.Ident.unnamed u) = (id == .unnamed u) := by
  rw [Bool.eq_iff_iff, beq_iff_eq, beq_iff_eq]
  constructor
  · intro h
    cases id with
    | var y =>
      simp only [ofSymbolicIdent] at h
      nomatch h
    | unnamed i =>
      simp only [ofSymbolicIdent] at h
      cases h; rfl
  · intro h; subst h; rfl

@[simp]
theorem toSymbolicState_set_var (Ω : LeanDev.LLBC.State) (x : Var) (v : LeanDev.LLBC.Val) :
    toSymbolicState (Ω.set (.var x) v) = (toSymbolicState Ω).set (.var x) (toSymbolicVal v) := by
  refine State.ext (fun id' => ?_) rfl
  simp only [toSymbolicState_apply, State.set_apply, LeanDev.LLBC.State.set_apply, beq_ofSymbolicIdent_var]
  split <;> rfl

@[simp]
theorem toSymbolicState_set (Ω : LeanDev.LLBC.State) (x : Var) (v : LeanDev.LLBC.Val) :
    toSymbolicState (Ω.set (.var x) v) = (toSymbolicState Ω).set (.var x) (toSymbolicVal v) :=
  toSymbolicState_set_var Ω x v

@[simp]
theorem toSymbolicState_set_unnamed (Ω : LeanDev.LLBC.State) (u : Nat) (v : LeanDev.LLBC.Val) :
    toSymbolicState (Ω.set (.unnamed u) v) = (toSymbolicState Ω).set (.unnamed u) (toSymbolicVal v) := by
  refine State.ext (fun id' => ?_) rfl
  simp only [toSymbolicState_apply, State.set_apply, LeanDev.LLBC.State.set_apply, beq_ofSymbolicIdent_unnamed]
  split <;> rfl

@[simp]
theorem toSymbolicState_erase_var (Ω : LeanDev.LLBC.State) (x : Var) :
    toSymbolicState (Ω.erase (.var x)) = (toSymbolicState Ω).erase (.var x) := by
  refine State.ext (fun id' => ?_) rfl
  simp only [toSymbolicState_apply, State.erase_apply, LeanDev.LLBC.State.erase_apply, beq_ofSymbolicIdent_var]
  split <;> rfl

@[simp]
theorem toSymbolicState_empty :
    toSymbolicState LeanDev.LLBC.State.empty = LeanDev.LLBCSharp.State.empty := by
  refine State.ext (fun id' => ?_) rfl
  simp only [toSymbolicState_apply, LeanDev.LLBC.State.empty_apply, State.empty_apply]
  rfl

@[simp]
theorem toSymbolicState_erase (Ω : LeanDev.LLBC.State) (x : Var) :
    toSymbolicState (Ω.erase (.var x)) = (toSymbolicState Ω).erase (.var x) :=
  toSymbolicState_erase_var Ω x

@[simp]
theorem toSymbolicState_inDom (Ω : LeanDev.LLBC.State) (x : Var) :
    (toSymbolicState Ω).inDom x ↔ Ω.inDom x := by
  simp [State.inDom, LeanDev.LLBC.State.inDom, ofSymbolicIdent]

theorem ofSymbolicIdent_toSymbolicIdent_of_isSingleFrame {Ω : LeanDev.LLBC.State} (hsingle : Ω.isSingleFrame)
    {id : LeanDev.LLBC.Ident} {v : LeanDev.LLBC.Val} (hv : Ω id = some v) :
    ofSymbolicIdent (toSymbolicIdent id) = id := by
  cases id with
  | «scoped» sv =>
    obtain ⟨f, x⟩ := sv
    by_cases hf : f = 0
    · subst hf; rfl
    · exfalso; have := hsingle f x hf; rw [this] at hv; cases hv
  | unnamed u => rfl

theorem toSymbolicState_containsLoan_iff_of_isLLBC {Ω : LeanDev.LLBC.State} (hΩ : Ω.isLLBC)
    (hsingle : Ω.isSingleFrame) (ℓ : Loan) :
    (toSymbolicState Ω).containsLoan ℓ ↔ Ω.containsLoan ℓ := by
  simp only [State.containsLoan, LeanDev.LLBC.State.containsLoan, toSymbolicState_abs,
    List.not_mem_nil, false_and, exists_false, or_false, toSymbolicState_apply, Option.map_eq_some_iff]
  refine ⟨?_, ?_⟩
  · rintro ⟨id, _, ⟨v₀, hv₀, rfl⟩, hloan⟩
    exact ⟨ofSymbolicIdent id, v₀, hv₀, by rwa [toSymbolicVal_containsLoan_of_isLLBC (hΩ _ _ hv₀)] at hloan⟩
  · rintro ⟨id, v₀, hv₀, hloan⟩
    have heq := ofSymbolicIdent_toSymbolicIdent_of_isSingleFrame hsingle hv₀
    refine ⟨toSymbolicIdent id, _, ⟨v₀, ?_, rfl⟩, by rwa [toSymbolicVal_containsLoan_of_isLLBC (hΩ _ _ hv₀)]⟩
    rw [heq, hv₀]

theorem toSymbolicState_freshLoan_iff_of_isLLBC {Ω : LeanDev.LLBC.State} (hΩ : Ω.isLLBC)
    (hsingle : Ω.isSingleFrame) (ℓ : Loan) :
    (toSymbolicState Ω).FreshLoan ℓ ↔ Ω.FreshLoan ℓ :=
  not_congr (toSymbolicState_containsLoan_iff_of_isLLBC hΩ hsingle ℓ)

theorem toSymbolicState_containsBorrowShrRes_iff_of_isLLBC {Ω : LeanDev.LLBC.State} (hΩ : Ω.isLLBC)
    (hsingle : Ω.isSingleFrame) (ℓ : Loan) :
    (toSymbolicState Ω).containsBorrowShrRes ℓ ↔ Ω.containsBorrowShrRes ℓ := by
  simp only [State.containsBorrowShrRes, LeanDev.LLBC.State.containsBorrowShrRes, toSymbolicState_abs,
    List.not_mem_nil, false_and, exists_false, or_false, toSymbolicState_apply, Option.map_eq_some_iff]
  refine ⟨?_, ?_⟩
  · rintro ⟨id, _, ⟨v₀, hv₀, rfl⟩, hbor⟩
    exact ⟨ofSymbolicIdent id, v₀, hv₀, by rwa [toSymbolicVal_containsBorrowShrRes_of_isLLBC (hΩ _ _ hv₀)] at hbor⟩
  · rintro ⟨id, v₀, hv₀, hbor⟩
    have heq := ofSymbolicIdent_toSymbolicIdent_of_isSingleFrame hsingle hv₀
    refine ⟨toSymbolicIdent id, _, ⟨v₀, ?_, rfl⟩, by rwa [toSymbolicVal_containsBorrowShrRes_of_isLLBC (hΩ _ _ hv₀)]⟩
    rw [heq, hv₀]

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

theorem toSymbolicState_update_ofSymbolicHole {Ω : LeanDev.LLBC.State} {h : LeanDev.LLBCSharp.Hole}
    (hnotAbs : h.insideAbs = Bool.false) (w : LeanDev.LLBC.Val) :
    (toSymbolicState Ω).update h (toSymbolicVal w) =
      (Ω.update (ofSymbolicHole h) w).map toSymbolicState := by
  induction h generalizing w with
  | id i =>
    cases i with
    | var x => exact congrArg some (toSymbolicState_set_var Ω x w).symm
    | unnamed u => exact congrArg some (toSymbolicState_set_unnamed Ω u w).symm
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

theorem ofSymbolicHole_update_scoped_ne_zero {Ω Ω' : LeanDev.LLBC.State} {h : Hole}
    (hnotAbs : h.insideAbs = Bool.false) {w : LeanDev.LLBC.Val}
    (hupd : Ω.update (ofSymbolicHole h) w = some Ω')
    {f : Int} (hf : f ≠ 0) (x : Var) :
    Ω' (.scoped ⟨f, x⟩) = Ω (.scoped ⟨f, x⟩) := by
  induction h generalizing w Ω Ω' with
  | id i =>
    cases i with
    | var y =>
      simp only [ofSymbolicHole, ofSymbolicIdent, LeanDev.LLBC.State.update, Option.some.injEq] at hupd
      subst hupd
      have hne : LeanDev.LLBC.Ident.scoped ⟨f, x⟩ ≠ LeanDev.LLBC.Ident.var y := by
        intro heq; injection heq with heq'; injection heq' with hf_eq; exact hf hf_eq
      simp [LeanDev.LLBC.State.set_apply, hne]
    | unnamed u =>
      simp only [ofSymbolicHole, ofSymbolicIdent, LeanDev.LLBC.State.update, Option.some.injEq] at hupd
      subst hupd
      have hne : LeanDev.LLBC.Ident.scoped ⟨f, x⟩ ≠ LeanDev.LLBC.Ident.unnamed u := by
        intro heq; cases heq
      simp [LeanDev.LLBC.State.set_apply, hne]
  | abs _ _ => simp [Hole.insideAbs] at hnotAbs
  | step h δ ih =>
    simp only [Hole.insideAbs] at hnotAbs
    cases δ <;> simp only [ofSymbolicHole, ofSymbolicValStep, LeanDev.LLBC.State.update] at hupd <;>
      split at hupd <;> try contradiction
    all_goals exact ih hnotAbs hupd

theorem ofSymbolicHole_update_isSingleFrame {Ω Ω' : LeanDev.LLBC.State} {h : Hole}
    (hnotAbs : h.insideAbs = Bool.false) {w : LeanDev.LLBC.Val}
    (hsingle : Ω.isSingleFrame) (hupd : Ω.update (ofSymbolicHole h) w = some Ω') :
    Ω'.isSingleFrame := by
  intro f x hf
  rw [ofSymbolicHole_update_scoped_ne_zero hnotAbs hupd hf x]
  exact hsingle f x hf

theorem isSingleFrame.set_unnamed {Ω : LeanDev.LLBC.State} (hsingle : Ω.isSingleFrame) (u : Nat) (v : LeanDev.LLBC.Val) :
    (Ω.set (.unnamed u) v).isSingleFrame := by
  intro f x hf
  have hne : LeanDev.LLBC.Ident.scoped ⟨f, x⟩ ≠ LeanDev.LLBC.Ident.unnamed u := by
    intro heq; cases heq
  simp [LeanDev.LLBC.State.set_apply, hne, hsingle f x hf]

theorem isSingleFrame.set_var {Ω : LeanDev.LLBC.State} (hsingle : Ω.isSingleFrame) (x : Var) (v : LeanDev.LLBC.Val) :
    (Ω.set (.var x) v).isSingleFrame := by
  intro f y hf
  have hne : LeanDev.LLBC.Ident.scoped ⟨f, y⟩ ≠ LeanDev.LLBC.Ident.var x := by
    intro heq; injection heq with heq'; injection heq' with hf_eq; exact hf hf_eq
  simp [LeanDev.LLBC.State.set_apply, hne, hsingle f y hf]

theorem isSingleFrame.erase_var {Ω : LeanDev.LLBC.State} (hsingle : Ω.isSingleFrame) (x : Var) :
    (Ω.erase (.var x)).isSingleFrame := by
  intro f y hf
  have hne : LeanDev.LLBC.Ident.scoped ⟨f, y⟩ ≠ LeanDev.LLBC.Ident.var x := by
    intro heq; injection heq with heq'; injection heq' with hf_eq; exact hf hf_eq
  simp [LeanDev.LLBC.State.erase_apply, hne, hsingle f y hf]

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

theorem ReadPlace.to_llbc {Ω : LeanDev.LLBC.State} (hΩ : Ω.isLLBC)
    {k : Cap} {p : Place} {v : Val}
    (hread : ReadPlace (toSymbolicState Ω) k p v) :
    ∃ v₀, v₀.isLLBC = Bool.true ∧ v = toSymbolicVal v₀ ∧
      LeanDev.LLBC.ReadPlace .llbc Ω (ofSymbolicCap k) (ofSymbolicPlace p) v₀ := by
  rcases hread with ⟨hres, hlook, hsize⟩
  obtain ⟨_, v₀, hv₀, hlook₀, rfl⟩ := lookup_inv hΩ hlook
  exact ⟨v₀, hv₀, rfl, (hres.to_llbc hΩ).2, hlook₀, by simpa [toSymbolicVal_sizeof_of_isLLBC hv₀] using hsize⟩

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
    (hΩ : Ω.isLLBC) (hsingle : Ω.isSingleFrame) (heval : EvalOp .llbc (toSymbolicState Ω) op v_s Ω_s') :
    v_s.isConcrete = Bool.true ∧ ∃ Ω', Ω'.isLLBC ∧ Ω'.isSingleFrame ∧ Ω_s' = toSymbolicState Ω' ∧
      LeanDev.LLBC.EvalOp .llbc Ω (ofSymbolicOperand op) (ofSymbolicVal v_s) Ω' := by
  generalize hS : toSymbolicState Ω = S at heval
  induction heval generalizing Ω with
  | @move _ _ p h v₀ hres hlook hvalid hupd hsize =>
    subst hS
    obtain ⟨hnotAbs, v_llbc, hv_isLLBC, hlook_llbc, rfl⟩ := lookup_inv hΩ hlook
    obtain ⟨Ω', hΩ', rfl, hupd_llbc⟩ := update_ofSymbolic hΩ hnotAbs rfl hupd
    rw [ofSymbolicVal_toSymbolicVal_of_isLLBC hv_isLLBC]
    refine ⟨toSymbolicVal_isConcrete v_llbc, Ω', hΩ', ofSymbolicHole_update_isSingleFrame hnotAbs hsingle hupd_llbc, rfl,
      .move (hres.to_llbc hΩ).2 hlook_llbc ?_ (by simpa [ofSymbolicVal] using hupd_llbc)
        (by simpa [toSymbolicVal_sizeof_of_isLLBC hv_isLLBC] using hsize)⟩
    simpa [Val.canMove, LeanDev.LLBC.Val.canMove, toSymbolicVal_canTakeMutBor_of_isLLBC hv_isLLBC] using hvalid
  | @copy _ _ _ v' hread hcopy =>
    subst hS
    obtain ⟨v₀, hv₀, rfl, hread_llbc⟩ := hread.to_llbc hΩ
    obtain ⟨_, hv'_conc, hcopy_llbc⟩ := hcopy.to_llbc
    rw [ofSymbolicVal_toSymbolicVal_of_isLLBC hv₀] at hcopy_llbc
    exact ⟨hv'_conc, Ω, hΩ, hsingle, rfl, .copy hread_llbc hcopy_llbc⟩
  | const l =>
    subst hS; exact ⟨rfl, Ω, hΩ, hsingle, rfl, .const (ofSymbolicLit l)⟩
  | sumLeft _ ih =>
    subst hS
    obtain ⟨hconc, Ω', hΩ', hsingle', rfl, heval'⟩ := ih hΩ hsingle rfl
    exact ⟨hconc, Ω', hΩ', hsingle', rfl, .sumLeft heval'⟩
  | sumRight _ ih =>
    subst hS
    obtain ⟨hconc, Ω', hΩ', hsingle', rfl, heval'⟩ := ih hΩ hsingle rfl
    exact ⟨hconc, Ω', hΩ', hsingle', rfl, .sumRight heval'⟩
  | pair _ _ _ ih₀ ih₁ =>
    subst hS
    obtain ⟨hconc₀, Ω₁, hΩ₁, hsingle₁, rfl, heval₀⟩ := ih₀ hΩ hsingle rfl
    obtain ⟨hconc₁, Ω₂, hΩ₂, hsingle₂, rfl, heval₁⟩ := ih₁ hΩ₁ hsingle₁ rfl
    exact ⟨by simp [Val.isConcrete, hconc₀, hconc₁], Ω₂, hΩ₂, hsingle₂, rfl, .pair heval₀ heval₁⟩

theorem EvalOp.to_llbc {Ω : LeanDev.LLBC.State} {Ω_s' : State} {op : Operand} {v_s : Val}
    (hΩ : Ω.isLLBC) (hsingle : Ω.isSingleFrame) (heval : EvalOp .llbc (toSymbolicState Ω) op v_s Ω_s') :
    ∃ v Ω', v.isLLBC = Bool.true ∧ Ω'.isLLBC ∧ Ω'.isSingleFrame ∧
      v_s = toSymbolicVal v ∧ Ω_s' = toSymbolicState Ω' ∧
      LeanDev.LLBC.EvalOp .llbc Ω (ofSymbolicOperand op) v Ω' := by
  obtain ⟨hconc, Ω', hΩ', hsingle', rfl, heval'⟩ := EvalOp.to_llbc_ofSymbolic hΩ hsingle heval
  exact ⟨ofSymbolicVal v_s, Ω', ofSymbolicVal_isLLBC v_s, hΩ', hsingle',
    (toSymbolicVal_ofSymbolicVal_of_isConcrete hconc).symm, rfl, heval'⟩


theorem sharedLoanStep_toSymbolic_iff {Ω : LeanDev.LLBC.State} (hΩ : Ω.isLLBC) (hsingle : Ω.isSingleFrame)
    {v : LeanDev.LLBC.Val} (hv : v.isLLBC = Bool.true) {v_s' : Val} {ℓ : Loan} :
    SharedLoanStep (toSymbolicState Ω) (toSymbolicVal v) v_s' ℓ ↔
      ∃ v', v'.isLLBC = Bool.true ∧ v_s' = toSymbolicVal v' ∧
        LeanDev.LLBC.SharedLoanStep Ω v v' ℓ := by
  constructor
  · rintro (⟨v'', hloan, rfl⟩ | ⟨hne, hfresh, rfl⟩)
    · cases v <;> simp [toSymbolicVal] at hloan
      rcases hloan with ⟨rfl, rfl⟩
      exact ⟨_, hv, rfl, Or.inl ⟨_, rfl, rfl⟩⟩
    · refine ⟨.loanShr ℓ v, hv, rfl, Or.inr ⟨fun ℓ₀ v'' hEq => ?_, (toSymbolicState_freshLoan_iff_of_isLLBC hΩ hsingle ℓ).mp hfresh, rfl⟩⟩
      subst hEq; exact hne ℓ₀ (toSymbolicVal v'') rfl
  · rintro ⟨v', _, rfl, (⟨v'', rfl, rfl⟩ | ⟨hne, hfresh, rfl⟩)⟩
    · exact Or.inl ⟨toSymbolicVal v'', rfl, rfl⟩
    · refine Or.inr ⟨fun ℓ₀ v'' hEq => ?_, (toSymbolicState_freshLoan_iff_of_isLLBC hΩ hsingle ℓ).mpr hfresh, rfl⟩
      cases v <;> simp [toSymbolicVal] at hEq
      rcases hEq with ⟨rfl, rfl⟩; exact hne _ _ rfl

theorem EvalRval.to_llbc {Ω : LeanDev.LLBC.State} {Ω_s' : State} {rv : Rval} {v_s : Val}
    (hΩ : Ω.isLLBC) (hsingle : Ω.isSingleFrame) (heval : EvalRval .llbc (toSymbolicState Ω) rv v_s Ω_s') :
    ∃ v Ω', v.isLLBC = Bool.true ∧ Ω'.isLLBC ∧ Ω'.isSingleFrame ∧
      v_s = toSymbolicVal v ∧ Ω_s' = toSymbolicState Ω' ∧
      LeanDev.LLBC.EvalRval .llbc Ω (ofSymbolicRval rv) v Ω' := by
  cases heval with
  | op hop =>
    obtain ⟨v, Ω', hv, hΩ', hsingle', rfl, rfl, hop_llbc⟩ := hop.to_llbc hΩ hsingle
    exact ⟨v, Ω', hv, hΩ', hsingle', rfl, rfl, .op hop_llbc⟩
  | @mutBorrow _ p h v₀ ℓ τ hres hlook hvalid hfresh hupd hsize =>
    obtain ⟨hnotAbs, v_llbc, hv_isLLBC, hlook_llbc, rfl⟩ := lookup_inv hΩ hlook
    obtain ⟨Ω', hΩ', rfl, hupd_llbc⟩ := update_ofSymbolic hΩ hnotAbs rfl hupd
    exact ⟨.borrowMut ℓ v_llbc, Ω', hv_isLLBC, hΩ',
      ofSymbolicHole_update_isSingleFrame hnotAbs hsingle hupd_llbc, rfl, rfl,
      .mutBorrow rfl (hres.to_llbc hΩ).2 hlook_llbc
        (by simpa [toSymbolicVal_canTakeMutBor_of_isLLBC hv_isLLBC] using hvalid)
        ((toSymbolicState_freshLoan_iff_of_isLLBC hΩ hsingle ℓ).mp hfresh) hupd_llbc
        (by simpa [toSymbolicVal_sizeof_of_isLLBC hv_isLLBC] using hsize)⟩
  | @sharedBorrow _ p h v₀ v' ℓ hres hlook hvalid hloan hupd =>
    obtain ⟨hnotAbs, v_llbc, hv_isLLBC, hlook_llbc, rfl⟩ := lookup_inv hΩ hlook
    obtain ⟨v'_llbc, hv'_isLLBC, rfl, hloan_llbc⟩ := (sharedLoanStep_toSymbolic_iff hΩ hsingle hv_isLLBC).mp hloan
    obtain ⟨Ω', hΩ', rfl, hupd_llbc⟩ := update_inv hΩ hnotAbs hv'_isLLBC hupd
    exact ⟨.borrowShr ℓ, Ω', rfl, hΩ',
      ofSymbolicHole_update_isSingleFrame hnotAbs hsingle hupd_llbc, rfl, rfl,
      .sharedBorrow rfl (hres.to_llbc hΩ).2 hlook_llbc
        (by simpa [toSymbolicVal_canTakeImmBor_of_isLLBC hv_isLLBC] using hvalid) hloan_llbc hupd_llbc⟩
  | @reservedBorrow _ p h v₀ v' ℓ hres hlook hvalid hloan hupd =>
    obtain ⟨hnotAbs, v_llbc, hv_isLLBC, hlook_llbc, rfl⟩ := lookup_inv hΩ hlook
    obtain ⟨v'_llbc, hv'_isLLBC, rfl, hloan_llbc⟩ := (sharedLoanStep_toSymbolic_iff hΩ hsingle hv_isLLBC).mp hloan
    obtain ⟨Ω', hΩ', rfl, hupd_llbc⟩ := update_inv hΩ hnotAbs hv'_isLLBC hupd
    exact ⟨.borrowRes ℓ, Ω', rfl, hΩ',
      ofSymbolicHole_update_isSingleFrame hnotAbs hsingle hupd_llbc, rfl, rfl,
      .reservedBorrow rfl (hres.to_llbc hΩ).2 hlook_llbc
        (by simpa [toSymbolicVal_canTakeImmBor_of_isLLBC hv_isLLBC] using hvalid) hloan_llbc hupd_llbc⟩
  | unOpNeg hop =>
    obtain ⟨_, Ω', hΩ', hsingle', rfl, hop'⟩ := EvalOp.to_llbc_ofSymbolic hΩ hsingle hop
    exact ⟨.int (-_), Ω', rfl, hΩ', hsingle', rfl, rfl, .unOpNeg hop'⟩
  | unOpNot hop =>
    obtain ⟨_, Ω', hΩ', hsingle', rfl, hop'⟩ := EvalOp.to_llbc_ofSymbolic hΩ hsingle hop
    exact ⟨.lit (.bool (!_)), Ω', rfl, hΩ', hsingle', rfl, rfl, .unOpNot hop'⟩
  | binOpAdd hop₀ hop₁ =>
    obtain ⟨_, Ω₁, hΩ₁, hsingle₁, rfl, hop₀'⟩ := EvalOp.to_llbc_ofSymbolic hΩ hsingle hop₀
    obtain ⟨_, Ω₂, hΩ₂, hsingle₂, rfl, hop₁'⟩ := EvalOp.to_llbc_ofSymbolic hΩ₁ hsingle₁ hop₁
    exact ⟨.int (_ + _), Ω₂, rfl, hΩ₂, hsingle₂, rfl, rfl, .binOpAdd hop₀' hop₁'⟩
  | binOpSub hop₀ hop₁ =>
    obtain ⟨_, Ω₁, hΩ₁, hsingle₁, rfl, hop₀'⟩ := EvalOp.to_llbc_ofSymbolic hΩ hsingle hop₀
    obtain ⟨_, Ω₂, hΩ₂, hsingle₂, rfl, hop₁'⟩ := EvalOp.to_llbc_ofSymbolic hΩ₁ hsingle₁ hop₁
    exact ⟨.int (_ - _), Ω₂, rfl, hΩ₂, hsingle₂, rfl, rfl, .binOpSub hop₀' hop₁'⟩
  | binOpMul hop₀ hop₁ =>
    obtain ⟨_, Ω₁, hΩ₁, hsingle₁, rfl, hop₀'⟩ := EvalOp.to_llbc_ofSymbolic hΩ hsingle hop₀
    obtain ⟨_, Ω₂, hΩ₂, hsingle₂, rfl, hop₁'⟩ := EvalOp.to_llbc_ofSymbolic hΩ₁ hsingle₁ hop₁
    exact ⟨.int (_ * _), Ω₂, rfl, hΩ₂, hsingle₂, rfl, rfl, .binOpMul hop₀' hop₁'⟩
  | binOpLe hop₀ hop₁ =>
    obtain ⟨_, Ω₁, hΩ₁, hsingle₁, rfl, hop₀'⟩ := EvalOp.to_llbc_ofSymbolic hΩ hsingle hop₀
    obtain ⟨_, Ω₂, hΩ₂, hsingle₂, rfl, hop₁'⟩ := EvalOp.to_llbc_ofSymbolic hΩ₁ hsingle₁ hop₁
    exact ⟨.lit (.bool (decide (_ ≤ _))), Ω₂, rfl, hΩ₂, hsingle₂, rfl, rfl, .binOpLe hop₀' hop₁'⟩
  | binOpEq hop₀ hop₁ =>
    obtain ⟨_, Ω₁, hΩ₁, hsingle₁, rfl, hop₀'⟩ := EvalOp.to_llbc_ofSymbolic hΩ hsingle hop₀
    obtain ⟨_, Ω₂, hΩ₂, hsingle₂, rfl, hop₁'⟩ := EvalOp.to_llbc_ofSymbolic hΩ₁ hsingle₁ hop₁
    exact ⟨.lit (.bool (decide (_ = _))), Ω₂, rfl, hΩ₂, hsingle₂, rfl, rfl, .binOpEq hop₀' hop₁'⟩
  | unOpNegSym hm | unOpNotSym hm | binOpArithSym hm | binOpCmpSym hm => simp at hm


/-! ### 3.3 `Reorg` Coincidence -/

private theorem ofSymbolicVal_canEndMutBor_of_isConcrete {v : Val} (hv : v.isConcrete = Bool.true) :
    (ofSymbolicVal v).canEndMutBor = v.canEndMutBor := by
  rw [← toSymbolicVal_canEndMutBor_of_isLLBC (ofSymbolicVal_isLLBC v), toSymbolicVal_ofSymbolicVal_of_isConcrete hv]

theorem Reorg.to_llbc {Ω : LeanDev.LLBC.State} {Ω_s' : State}
    (hΩ : Ω.isLLBC) (hsingle : Ω.isSingleFrame) (hreorg : Reorg .llbc (toSymbolicState Ω) Ω_s') :
    ∃ Ω', Ω'.isLLBC ∧ Ω'.isSingleFrame ∧ Ω_s' = toSymbolicState Ω' ∧ LeanDev.LLBC.Reorg .llbc Ω Ω' := by
  generalize hS : toSymbolicState Ω = S at hreorg
  induction hreorg generalizing Ω with
  | @endMutBorrow _ S₁ S' h_loan h_bor ℓ τ v hloan hbor hnotInBor hnotInAbs hvalid hupd₁ hupd₂ hsize _ =>
    subst hS
    obtain ⟨hloanNotAbs, _, _, hloan_llbc⟩ := lookup_ofSymbolic hΩ hloan
    obtain ⟨_, hconc : v.isConcrete = Bool.true, _, hbor_llbc⟩ := lookup_ofSymbolic hΩ hbor
    obtain ⟨Ω₁, hΩ₁, rfl, hupd₁_llbc⟩ := update_ofSymbolic hΩ hnotInAbs rfl hupd₁
    have hsingle₁ := ofSymbolicHole_update_isSingleFrame hnotInAbs hsingle hupd₁_llbc
    obtain ⟨Ω', hΩ', rfl, hupd₂_llbc⟩ := update_ofSymbolic hΩ₁ hloanNotAbs hconc hupd₂
    have hsingle' := ofSymbolicHole_update_isSingleFrame hloanNotAbs hsingle₁ hupd₂_llbc
    exact ⟨Ω', hΩ', hsingle', rfl, .endMutBorrow (Or.inl rfl) hloan_llbc hbor_llbc
      (by rwa [ofSymbolicHole_insideBorrowedValue_of_not_insideAbs hnotInAbs])
      (by simpa [ofSymbolicVal_canEndMutBor_of_isConcrete hconc] using hvalid)
      hupd₁_llbc hupd₂_llbc (by simpa using hsize)⟩
  | @endSharedReservedBorrow _ S' h h_loan ℓ v v' hlook hv hnotInBor hnotInAbs hloan hupd =>
    subst hS
    obtain ⟨_, _, _, hlook_llbc⟩ := lookup_ofSymbolic hΩ hlook
    obtain ⟨_, _, _, hloan_llbc⟩ := lookup_ofSymbolic hΩ hloan
    obtain ⟨Ω', hΩ', rfl, hupd_llbc⟩ := update_ofSymbolic hΩ hnotInAbs rfl hupd
    have hsingle' := ofSymbolicHole_update_isSingleFrame hnotInAbs hsingle hupd_llbc
    exact ⟨Ω', hΩ', hsingle', rfl, .endSharedReservedBorrow (Or.inl rfl) hlook_llbc
      (by rcases hv with rfl | rfl <;> simp [ofSymbolicVal])
      (by rwa [ofSymbolicHole_insideBorrowedValue_of_not_insideAbs hnotInAbs]) hloan_llbc hupd_llbc⟩
  | @endSharedLoan _ S' h ℓ v hlook hnoBor hupd =>
    subst hS
    obtain ⟨hnotInAbs, hconc : v.isConcrete = Bool.true, _, hlook_llbc⟩ := lookup_ofSymbolic hΩ hlook
    obtain ⟨Ω', hΩ', rfl, hupd_llbc⟩ := update_ofSymbolic hΩ hnotInAbs hconc hupd
    have hsingle' := ofSymbolicHole_update_isSingleFrame hnotInAbs hsingle hupd_llbc
    exact ⟨Ω', hΩ', hsingle', rfl, .endSharedLoan (Or.inl rfl) hlook_llbc
      (mt (toSymbolicState_containsBorrowShrRes_iff_of_isLLBC hΩ hsingle _).mpr hnoBor) (by simp) hupd_llbc⟩
  | @activateReserved _ S₁ S₂ S₃ S' h_loan h_bor ℓ τ v hloan hbor hloanNotAbs hborNotAbs hvalid hnotInShr hclear₁ hclear₂ hnoLoan hupd₁ hupd₂ hsize =>
    subst hS
    obtain ⟨_, hconc : v.isConcrete = Bool.true, _, hloan_llbc⟩ := lookup_ofSymbolic hΩ hloan
    obtain ⟨_, _, _, hbor_llbc⟩ := lookup_ofSymbolic hΩ hbor
    obtain ⟨Ω₁, hΩ₁, rfl, hclear₁_llbc⟩ := update_ofSymbolic hΩ hborNotAbs rfl hclear₁
    have hsingle₁ := ofSymbolicHole_update_isSingleFrame hborNotAbs hsingle hclear₁_llbc
    obtain ⟨Ω₂, hΩ₂, rfl, hclear₂_llbc⟩ := update_ofSymbolic hΩ₁ hloanNotAbs hconc hclear₂
    have hsingle₂ := ofSymbolicHole_update_isSingleFrame hloanNotAbs hsingle₁ hclear₂_llbc
    obtain ⟨Ω₃, hΩ₃, rfl, hupd₁_llbc⟩ := update_ofSymbolic hΩ hborNotAbs (w_s := .borrowMut ℓ v) hconc hupd₁
    obtain ⟨Ω', hΩ', rfl, hupd₂_llbc⟩ := update_ofSymbolic hΩ₃ hloanNotAbs rfl hupd₂
    have hsingle' := ofSymbolicHole_update_isSingleFrame hloanNotAbs
      (ofSymbolicHole_update_isSingleFrame hborNotAbs hsingle hupd₁_llbc) hupd₂_llbc
    exact ⟨Ω', hΩ', hsingle', rfl, .activateReserved (Or.inl rfl) hloan_llbc hbor_llbc
      (by simpa [ofSymbolicVal_canEndMutBor_of_isConcrete hconc] using hvalid)
      (by rwa [ofSymbolicHole_insideSharedValue_of_not_insideAbs hloanNotAbs])
      hclear₁_llbc hclear₂_llbc ((toSymbolicState_freshLoan_iff_of_isLLBC hΩ₂ hsingle₂ ℓ).mp hnoLoan)
      hupd₁_llbc hupd₂_llbc (by simpa using hsize)⟩
  | expandPair hm | endAbstraction hm => simp at hm
  | seq _ _ ih₁ ih₂ =>
    subst hS
    obtain ⟨Ω₁, hΩ₁, hsingle₁, rfl, hr₁⟩ := ih₁ hΩ hsingle rfl
    obtain ⟨Ω₂, hΩ₂, hsingle₂, rfl, hr₂⟩ := ih₂ hΩ₁ hsingle₁ rfl
    exact ⟨Ω₂, hΩ₂, hsingle₂, rfl, .seq hr₁ hr₂⟩
  | none _ => subst hS; exact ⟨Ω, hΩ, hsingle, rfl, .none Ω⟩

/-! ### 3.4 `StepEvalStmt` and `Diverges` Coincidence -/

/-- ToSymbolic a `StepResult` from `LeanDev.LLBC` to `LeanDev.LLBCSharp`. -/
def toSymbolicStepResult : LeanDev.LLBC.StepResult → LeanDev.LLBCSharp.StepResult
  | .done r Ω => .done (toSymbolicOutcome r) (toSymbolicState Ω)
  | .div => .div

/-- OfSymbolic a `StepResult` from `LeanDev.LLBCSharp` to `LeanDev.LLBC`. -/
def ofSymbolicStepResult : LeanDev.LLBCSharp.StepResult → LeanDev.LLBC.StepResult
  | .done r Ω => .done (ofSymbolicOutcome r) (ofSymbolicState Ω)
  | .div => .div

/-- Map from frame 0 scoped variables to themselves at top level. -/
def φ_top : LeanDev.LLBC.ScopedVar → Option Var
  | ⟨0, x⟩ => some x
  | ⟨_, _⟩ => none

theorem φ_top_of_frame_ne_zero (sv : LeanDev.LLBC.ScopedVar) (h : sv.frame ≠ 0) : φ_top sv = none := by
  cases sv with
  | mk f x =>
    cases f with
    | ofNat n =>
      cases n with
      | zero => contradiction
      | succ n => rfl
    | negSucc n => rfl

theorem φ_top_eq_some {sv : LeanDev.LLBC.ScopedVar} {y : Var} (h : φ_top sv = some y) :
    sv = ⟨0, y⟩ := by
  cases sv with
  | mk f x =>
    cases f with
    | ofNat n =>
      cases n with
      | zero =>
        simp only [φ_top] at h
        cases h; rfl
      | succ n => simp only [φ_top] at h; cases h
    | negSucc n => simp only [φ_top] at h; cases h

/-- Stack relation between a call-stack `LLBC` state `Ω` and a shifted-flat `LLBC#` state `S`.
    - `k` is the variable shift of the active frame (frame 0).
    - `φ : LeanDev.LLBC.ScopedVar → Option Var` maps scoped variables in `Ω` to their variable names in `S`. -/
structure StackRel (k : Nat) (φ : LeanDev.LLBC.ScopedVar → Option Var) (Ω : LeanDev.LLBC.State) (S : LeanDev.LLBCSharp.State) : Prop where
  abs_empty : S.abs = []
  is_llbc : Ω.isLLBC
  active_frame : ∀ x, Ω (.scoped ⟨0, x⟩) ≠ none → φ ⟨0, x⟩ = some (shiftVar k x)
  active_map : ∀ x y, φ ⟨0, x⟩ = some y → y = shiftVar k x
  caller_fresh : ∀ sv x, sv.frame > 0 → φ sv ≠ some (shiftVar k x)
  callee_none : ∀ sv, sv.frame < 0 → φ sv = none → Ω (.scoped sv) = none
  stage_none : ∀ sv, sv.frame < -1 → φ sv = none
  caller_none : ∀ sv, sv.frame ≥ 0 → φ sv = none → Ω (.scoped sv) = none
  injective : ∀ sv₁ sv₂ y, φ sv₁ = some y → φ sv₂ = some y → sv₁ = sv₂
  unnamed_eq : ∀ u, S (.unnamed u) = (Ω (.unnamed u)).map toSymbolicVal
  var_eq : ∀ sv y, φ sv = some y → S (.var y) = (Ω (.scoped sv)).map toSymbolicVal
  var_none : ∀ y, (∀ sv, φ sv ≠ some y) → S (.var y) = none

theorem StackRel.top (Ω : LeanDev.LLBC.State) (hΩ : Ω.isLLBC) (hsingle : Ω.isSingleFrame) :
    StackRel 0 φ_top Ω (toSymbolicState Ω) := by
  refine ⟨rfl, hΩ, fun x _ => by simp [φ_top, shiftVar_zero],
          fun x y h => by have := φ_top_eq_some h; cases this; simp [shiftVar_zero],
          fun sv x hgt h => by have := φ_top_of_frame_ne_zero sv (by omega); rw [this] at h; contradiction,
          fun sv hlt hnone => ?_, fun sv hlt => ?_, fun sv hge hnone => ?_,
          fun sv₁ sv₂ y h₁ h₂ => ?_, fun u => ?_, fun sv y h => ?_, fun y hy => ?_⟩
  · exact hsingle sv.frame sv.name (by omega)
  · exact φ_top_of_frame_ne_zero sv (by omega)
  · rcases sv with ⟨f, x⟩
    cases f with
    | ofNat n =>
      cases n with
      | zero => change φ_top ⟨0, x⟩ = none at hnone; cases hnone
      | succ n => exact hsingle (Int.ofNat (n + 1)) x (by intro h; cases h)
    | negSucc n => exfalso; have hge' : (⟨Int.negSucc n, x⟩ : LeanDev.LLBC.ScopedVar).frame ≥ 0 := hge; change (Int.negSucc n : Int) ≥ 0 at hge'; contradiction
  · rw [φ_top_eq_some h₁, φ_top_eq_some h₂]
  · simp [toSymbolicState_apply, ofSymbolicIdent]
  · have := φ_top_eq_some h; subst this
    simp [toSymbolicState_apply, ofSymbolicIdent, LeanDev.LLBC.Ident.var]
  · exfalso
    exact hy ⟨0, y⟩ rfl

theorem StackRel.toSymbolicState_eq {Ω : LeanDev.LLBC.State} {S : State}
    (hrel : StackRel 0 φ_top Ω S) :
    S = toSymbolicState Ω ∧ Ω.isSingleFrame := by
  have hsingle : Ω.isSingleFrame := by
    intro f x hf
    cases f with
    | ofNat n =>
      cases n with
      | zero => contradiction
      | succ n =>
        have hnone : φ_top ⟨Int.ofNat (n + 1), x⟩ = none := rfl
        exact hrel.caller_none ⟨Int.ofNat (n + 1), x⟩ (by change (n + 1 : Int) ≥ 0; omega) hnone
    | negSucc n =>
      have hlt : (Int.negSucc n : Int) < 0 := by simp
      have hnone : φ_top ⟨Int.negSucc n, x⟩ = none := rfl
      exact hrel.callee_none ⟨Int.negSucc n, x⟩ hlt hnone
  have hS_eq : S = toSymbolicState Ω := by
    apply State.ext
    · intro id
      cases id with
      | var y =>
        have hphi : φ_top ⟨0, y⟩ = some y := rfl
        rw [hrel.var_eq ⟨0, y⟩ y hphi]
        simp [toSymbolicState_apply, ofSymbolicIdent, LeanDev.LLBC.Ident.var]
      | unnamed u =>
        rw [hrel.unnamed_eq u]
        simp [toSymbolicState_apply, ofSymbolicIdent]
    · rw [hrel.abs_empty, toSymbolicState_abs]
  exact ⟨hS_eq, hsingle⟩

/-- Push-frame variable map: callee variables (frame 0) map to `shiftVar k' x`,
    caller variables (frame n + 1) map to `φ ⟨n, x⟩`. -/
def pushFrameMap (k' : Nat) (φ : LeanDev.LLBC.ScopedVar → Option Var) : LeanDev.LLBC.ScopedVar → Option Var
  | ⟨Int.ofNat 0, x⟩ => some (shiftVar k' x)
  | ⟨Int.ofNat (n + 1), x⟩ => φ ⟨Int.ofNat n, x⟩
  | ⟨Int.negSucc _, _⟩ => none

theorem pushFrameMap_callee_none (k' : Nat) (φ : LeanDev.LLBC.ScopedVar → Option Var) :
    ∀ sv, sv.frame < 0 → pushFrameMap k' φ sv = none := by
  rintro ⟨f, z⟩ hf
  cases f with
  | ofNat n => contradiction
  | negSucc n => rfl

/-- Shift variables in a statement by `k`. -/
def Stmt.shiftVars (k : Nat) (s : Stmt) : Stmt :=
  s.renameVars (shiftVar k)

@[simp] theorem Stmt.shiftVars_zero (s : Stmt) : s.shiftVars 0 = s := by
  change s.renameVars (shiftVar 0) = s
  have h : (shiftVar 0) = (fun x => x) := by funext x; exact shiftVar_zero x
  rw [h, Stmt.renameVars_id]

@[simp] theorem FunDecl.shiftVars_body_eq (k : Nat) (fd : FunDecl) :
    (fd.shiftVars k).body = fd.body.shiftVars k := by
  rw [FunDecl.shiftVars_body]; rfl

/-- Simulation result between symbolic step evaluation and LLBC step evaluation. -/
inductive SimResult (k : Nat) (φ : LeanDev.LLBC.ScopedVar → Option Var) : StepResult → LeanDev.LLBC.StepResult → Prop where
  | div : SimResult k φ .div .div
  | panic {S' : State} {Ω' : LeanDev.LLBC.State} (hΩ' : Ω'.isLLBC) :
      SimResult k φ (.done .panic S') (.done .panic Ω')
  | done {r_s : Outcome} {S' : State} {Ω' : LeanDev.LLBC.State}
      (hr : r_s ≠ .panic) (hrel : StackRel k φ Ω' S') :
      SimResult k φ (.done r_s S') (.done (ofSymbolicOutcome r_s) Ω')

theorem SimResult.to_llbc {res_s : StepResult} {res : LeanDev.LLBC.StepResult}
    (hsim : SimResult 0 φ_top res_s res) :
    (∀ r Ω', res = .done r Ω' → Ω'.isLLBC) ∧
    (∀ r Ω', r ≠ .panic → res = .done r Ω' → Ω'.isSingleFrame) ∧
    (res_s = .div ↔ res = .div) ∧
    (∀ S', res_s = .done .panic S' → ∃ Ω', res = .done .panic Ω') ∧
    (∀ r_s S', r_s ≠ .panic → res_s = .done r_s S' → res_s = toSymbolicStepResult res) := by
  cases hsim with
  | div =>
    refine ⟨by rintro _ _ ⟨⟩, by rintro _ _ _ ⟨⟩, ⟨fun _ => rfl, fun _ => rfl⟩,
      by rintro _ ⟨⟩, by rintro _ _ _ ⟨⟩⟩
  | panic hΩ' =>
    refine ⟨by rintro _ _ ⟨rfl, rfl⟩; exact hΩ',
      by rintro _ _ hr ⟨rfl, _⟩; contradiction,
      ⟨by rintro ⟨⟩, by rintro ⟨⟩⟩,
      by rintro _ _; exact ⟨_, rfl⟩,
      by rintro _ _ hr ⟨⟩; contradiction⟩
  | done hr hrel =>
    obtain ⟨hS', hsingle⟩ := StackRel.toSymbolicState_eq hrel
    refine ⟨by rintro _ _ ⟨rfl, rfl⟩; exact hrel.is_llbc,
      by rintro _ _ _ ⟨rfl, rfl⟩; exact hsingle,
      ⟨by rintro ⟨⟩, by rintro ⟨⟩⟩,
      by rintro _ ⟨⟩; contradiction,
      by rintro _ _ _ ⟨rfl, rfl⟩; subst hS'; simp [toSymbolicStepResult, toSymbolicOutcome_ofSymbolicOutcome]⟩

/-- Hole relation between LLBC holes and LLBCSharp holes under variable mapping `φ`. -/
inductive HoleRel (φ : LeanDev.LLBC.ScopedVar → Option Var) : LeanDev.LLBC.Hole → Hole → Prop where
  | id_scoped {sv y} (h : φ sv = some y) : HoleRel φ (.id (.scoped sv)) (.id (.var y))
  | id_unnamed (u : Nat) : HoleRel φ (.id (.unnamed u)) (.id (.unnamed u))
  | step {h_l h_s δ} (h : HoleRel φ h_l h_s) : HoleRel φ (.step h_l (ofSymbolicValStep δ)) (.step h_s δ)

theorem HoleRel.insideAbs_false {φ : LeanDev.LLBC.ScopedVar → Option Var} {h_l : LeanDev.LLBC.Hole} {h_s : Hole}
    (h : HoleRel φ h_l h_s) : h_s.insideAbs = false := by
  induction h with
  | id_scoped => rfl
  | id_unnamed => rfl
  | step _ ih => exact ih

theorem HoleRel.insideBorrowedValue {φ : LeanDev.LLBC.ScopedVar → Option Var} {h_l : LeanDev.LLBC.Hole} {h_s : Hole}
    (h : HoleRel φ h_l h_s) : h_l.insideBorrowedValue = h_s.insideBorrowedValue := by
  induction h with
  | id_scoped => rfl
  | id_unnamed => rfl
  | @step h_l h_s δ h ih =>
    cases δ <;> simp [LeanDev.LLBC.Hole.insideBorrowedValue, Hole.insideBorrowedValue, ofSymbolicValStep, ih,
      LeanDev.LLBC.ValStep.isBorrowed, ValStep.isBorrowed]

theorem HoleRel.insideSharedValue {φ : LeanDev.LLBC.ScopedVar → Option Var} {h_l : LeanDev.LLBC.Hole} {h_s : Hole}
    (h : HoleRel φ h_l h_s) : h_l.insideSharedValue = h_s.insideSharedValue := by
  induction h with
  | id_scoped => rfl
  | id_unnamed => rfl
  | @step h_l h_s δ h ih =>
    cases δ <;> simp [LeanDev.LLBC.Hole.insideSharedValue, Hole.insideSharedValue, ofSymbolicValStep, ih,
      LeanDev.LLBC.ValStep.isShared, ValStep.isShared]

theorem HoleRel.lookup {k : Nat} {φ : LeanDev.LLBC.ScopedVar → Option Var} {Ω : LeanDev.LLBC.State} {S : State}
    (hrel : StackRel k φ Ω S) {h_l : LeanDev.LLBC.Hole} {h_s : Hole} (h : HoleRel φ h_l h_s) :
    S.lookup h_s = (Ω.lookup h_l).map toSymbolicVal := by
  induction h with
  | id_scoped hphi => exact hrel.var_eq _ _ hphi
  | id_unnamed u => exact hrel.unnamed_eq u
  | @step h_l h_s δ h ih =>
    cases δ <;> simp only [State.lookup, LeanDev.LLBC.State.lookup, ofSymbolicValStep, ih] <;>
      cases Ω.lookup _ <;> try rfl
    all_goals rename_i v; cases v <;> rfl

theorem HoleRel.lookup_inv {k : Nat} {φ : LeanDev.LLBC.ScopedVar → Option Var} {Ω : LeanDev.LLBC.State} {S : State}
    (hrel : StackRel k φ Ω S) {h_l : LeanDev.LLBC.Hole} {h_s : Hole} (h : HoleRel φ h_l h_s)
    {w : Val} (hlook : S.lookup h_s = some w) :
    ∃ v, v.isLLBC = Bool.true ∧ Ω.lookup h_l = some v ∧ w = toSymbolicVal v := by
  have hlook_eq := HoleRel.lookup hrel h
  rw [hlook, eq_comm, Option.map_eq_some_iff] at hlook_eq
  obtain ⟨v, hv, rfl⟩ := hlook_eq
  exact ⟨v, lookup_isLLBC_aux hrel.is_llbc hv, hv, rfl⟩

theorem StackRel.set_scoped {k : Nat} {φ : LeanDev.LLBC.ScopedVar → Option Var} {Ω : LeanDev.LLBC.State} {S : State}
    (hrel : StackRel k φ Ω S) {sv : LeanDev.LLBC.ScopedVar} {y : Var} (hphi : φ sv = some y)
    {w : LeanDev.LLBC.Val} (hw : w.isLLBC) :
    StackRel k φ (Ω.set (.scoped sv) w) (S.set (.var y) (toSymbolicVal w)) := by
  refine ⟨by simp [hrel.abs_empty],
    set_isLLBC_aux hrel.is_llbc (.scoped sv) hw,
    fun x hx => ?_,
    hrel.active_map,
    hrel.caller_fresh,
    fun sv' hlt hnone => ?_,
    hrel.stage_none,
    fun sv' hge hnone => ?_,
    hrel.injective,
    fun u => ?_,
    fun sv' y' hphi' => ?_,
    fun y' hnone => ?_⟩
  · by_cases heq : sv = ⟨0, x⟩
    · subst heq
      have hy := hrel.active_map x y hphi
      subst hy; exact hphi
    · have hne : (LeanDev.LLBC.Ident.scoped sv : LeanDev.LLBC.Ident) ≠ .scoped ⟨0, x⟩ := by
        intro h; cases h; exact heq rfl
      have hne_b : ((LeanDev.LLBC.Ident.scoped ⟨0, x⟩ == LeanDev.LLBC.Ident.scoped sv) = false) := by
        simp [hne.symm]
      have hx' : Ω (.scoped ⟨0, x⟩) ≠ none := by
        rw [LeanDev.LLBC.State.set_apply, hne_b] at hx
        exact hx
      exact hrel.active_frame x hx'
  · by_cases heq : sv' = sv
    · subst heq; rw [hphi] at hnone; cases hnone
    · have hne : (LeanDev.LLBC.Ident.scoped sv' : LeanDev.LLBC.Ident) ≠ .scoped sv := by
        intro h; cases h; exact heq rfl
      have hne_b : ((LeanDev.LLBC.Ident.scoped sv' == LeanDev.LLBC.Ident.scoped sv) = false) := by
        simp [hne]
      rw [LeanDev.LLBC.State.set_apply, hne_b]
      exact hrel.callee_none sv' hlt hnone
  · by_cases heq : sv' = sv
    · subst heq; rw [hphi] at hnone; cases hnone
    · have hne : (LeanDev.LLBC.Ident.scoped sv' : LeanDev.LLBC.Ident) ≠ .scoped sv := by
        intro h; cases h; exact heq rfl
      have hne_b : ((LeanDev.LLBC.Ident.scoped sv' == LeanDev.LLBC.Ident.scoped sv) = false) := by
        simp [hne]
      rw [LeanDev.LLBC.State.set_apply, hne_b]
      exact hrel.caller_none sv' hge hnone
  · simp [LeanDev.LLBC.State.set_apply, State.set_apply, hrel.unnamed_eq u]
  · by_cases heq : sv' = sv
    · subst heq
      rw [hphi] at hphi'
      cases hphi'
      simp [LeanDev.LLBC.State.set_apply, State.set_apply]
    · have hne_sv : (LeanDev.LLBC.Ident.scoped sv' : LeanDev.LLBC.Ident) ≠ .scoped sv := by
        intro h; cases h; exact heq rfl
      have hne_y : (Ident.var y' : Ident) ≠ .var y := by
        intro h; cases h
        have := hrel.injective sv' sv y hphi' hphi
        exact heq this
      simp [LeanDev.LLBC.State.set_apply, State.set_apply, hne_sv, hne_y, hrel.var_eq sv' y' hphi']
  · have hne_y : (Ident.var y' : Ident) ≠ .var y := by
      intro h; cases h; exact hnone sv hphi
    simp [State.set_apply, hne_y, hrel.var_none y' hnone]

theorem StackRel.set_unnamed {k : Nat} {φ : LeanDev.LLBC.ScopedVar → Option Var} {Ω : LeanDev.LLBC.State} {S : State}
    (hrel : StackRel k φ Ω S) (u : Nat) {w : LeanDev.LLBC.Val} (hw : w.isLLBC) :
    StackRel k φ (Ω.set (.unnamed u) w) (S.set (.unnamed u) (toSymbolicVal w)) := by
  refine ⟨by simp [hrel.abs_empty],
    set_isLLBC_aux hrel.is_llbc (.unnamed u) hw,
    fun x hx => hrel.active_frame x (by
      have hne_b : ((LeanDev.LLBC.Ident.scoped ⟨0, x⟩ == LeanDev.LLBC.Ident.unnamed u) = false) := rfl
      rw [LeanDev.LLBC.State.set_apply, hne_b] at hx
      exact hx),
    hrel.active_map,
    hrel.caller_fresh,
    fun sv hlt hnone => by simp [LeanDev.LLBC.State.set_apply, hrel.callee_none sv hlt hnone],
    hrel.stage_none,
    fun sv hge hnone => by simp [LeanDev.LLBC.State.set_apply, hrel.caller_none sv hge hnone],
    hrel.injective,
    fun u' => ?_,
    fun sv y hphi => by simp [LeanDev.LLBC.State.set_apply, State.set_apply, hrel.var_eq sv y hphi],
    fun y hnone => by simp [State.set_apply, hrel.var_none y hnone]⟩
  · by_cases heq : u' = u
    · subst heq; simp [LeanDev.LLBC.State.set_apply, State.set_apply]
    · have hne_l : (LeanDev.LLBC.Ident.unnamed u' : LeanDev.LLBC.Ident) ≠ .unnamed u := by intro h; cases h; exact heq rfl
      have hne_s : (Ident.unnamed u' : Ident) ≠ .unnamed u := by intro h; cases h; exact heq rfl
      simp [LeanDev.LLBC.State.set_apply, State.set_apply, hne_l, hne_s, hrel.unnamed_eq u']

theorem StackRel.erase_active_var {k : Nat} {φ : LeanDev.LLBC.ScopedVar → Option Var} {Ω : LeanDev.LLBC.State} {S : State}
    (hrel : StackRel k φ Ω S) (x : Var) (hphi : φ ⟨0, x⟩ = some (shiftVar k x) := by rfl) :
    StackRel k φ (Ω.erase (.var x)) (S.erase (.var (shiftVar k x))) := by
  refine ⟨by simp [hrel.abs_empty],
    erase_isLLBC_aux hrel.is_llbc (.scoped ⟨0, x⟩),
    fun x' hx' => hrel.active_frame x' (by
      rw [LeanDev.LLBC.State.erase_apply] at hx'
      split at hx'
      · contradiction
      · exact hx'),
    hrel.active_map,
    hrel.caller_fresh,
    fun sv' hlt hnone => ?_,
    hrel.stage_none,
    fun sv' hge hnone => ?_,
    hrel.injective,
    fun u => ?_,
    fun sv' y' hphi' => ?_,
    fun y' hnone => ?_⟩
  · have hne : (LeanDev.LLBC.Ident.scoped sv' : LeanDev.LLBC.Ident) ≠ .scoped ⟨0, x⟩ := by
      rintro ⟨⟩; have : (0 : Int) < 0 := hlt; contradiction
    have hne_b : ((LeanDev.LLBC.Ident.scoped sv' == LeanDev.LLBC.Ident.scoped ⟨0, x⟩) = false) := by
      simp [hne]
    rw [LeanDev.LLBC.State.erase_apply, hne_b]
    exact hrel.callee_none sv' hlt hnone
  · by_cases heq : sv' = ⟨0, x⟩
    · subst heq; rw [hphi] at hnone; cases hnone
    · have hne : (LeanDev.LLBC.Ident.scoped sv' : LeanDev.LLBC.Ident) ≠ .scoped ⟨0, x⟩ := by
        intro h; cases h; exact heq rfl
      have hne_b : ((LeanDev.LLBC.Ident.scoped sv' == LeanDev.LLBC.Ident.scoped ⟨0, x⟩) = false) := by
        simp [hne]
      rw [LeanDev.LLBC.State.erase_apply, hne_b]
      exact hrel.caller_none sv' hge hnone
  · have hne_l : ((LeanDev.LLBC.Ident.unnamed u == LeanDev.LLBC.Ident.scoped ⟨0, x⟩) = false) := by simp
    have hne_s : ((Ident.unnamed u == Ident.var (shiftVar k x)) = false) := by simp
    rw [LeanDev.LLBC.State.erase_apply, hne_l, State.erase_apply, hne_s]
    simp [hrel.unnamed_eq u]
  · by_cases heq : sv' = ⟨0, x⟩
    · have heq_y : y' = shiftVar k x := by rw [heq, hphi] at hphi'; cases hphi'; rfl
      have heq_l : ((LeanDev.LLBC.Ident.scoped sv' == LeanDev.LLBC.Ident.scoped ⟨0, x⟩) = true) := by simp [heq]
      have heq_s : ((Ident.var y' == Ident.var (shiftVar k x)) = true) := by simp [heq_y]
      rw [LeanDev.LLBC.State.erase_apply, heq_l, State.erase_apply, heq_s]
      simp only [↓reduceIte, Option.map_none]
    · have hne_sv : (LeanDev.LLBC.Ident.scoped sv' : LeanDev.LLBC.Ident) ≠ .scoped ⟨0, x⟩ := by
        intro h; cases h; exact heq rfl
      have hne_y : (Ident.var y' : Ident) ≠ .var (shiftVar k x) := by
        intro h; cases h
        have := hrel.injective sv' ⟨0, x⟩ (shiftVar k x) hphi' hphi
        exact heq this
      have hne_l : ((LeanDev.LLBC.Ident.scoped sv' == LeanDev.LLBC.Ident.scoped ⟨0, x⟩) = false) := by simp [hne_sv]
      have hne_s : ((Ident.var y' == Ident.var (shiftVar k x)) = false) := by simp [hne_y]
      rw [LeanDev.LLBC.State.erase_apply, hne_l, State.erase_apply, hne_s]
      simp [hrel.var_eq sv' y' hphi']
  · by_cases heq : y' = shiftVar k x
    · have heq_s : ((Ident.var y' == Ident.var (shiftVar k x)) = true) := by simp [heq]
      rw [State.erase_apply, heq_s]
      simp only [↓reduceIte]
    · have hne_s : ((Ident.var y' == Ident.var (shiftVar k x)) = false) := by
        apply beq_false_of_ne; intro h; cases h; exact heq rfl
      rw [State.erase_apply, hne_s]
      exact hrel.var_none y' hnone

theorem StackRel.popFrame {k k' : Nat} {φ : LeanDev.LLBC.ScopedVar → Option Var}
    (hactive_map : ∀ x y, φ ⟨0, x⟩ = some y → y = shiftVar k x)
    (hcaller_fresh : ∀ sv x, sv.frame > 0 → φ sv ≠ some (shiftVar k x))
    (hcaller_callee : ∀ sv, sv.frame < 0 → φ sv = none)
    (hcaller_inj : ∀ sv₁ sv₂ y, φ sv₁ = some y → φ sv₂ = some y → sv₁ = sv₂)
    {Ω : LeanDev.LLBC.State} {S : State}
    (hcallee_erased : ∀ x, Ω (.scoped ⟨0, x⟩) = none)
    (hrel : StackRel k' (pushFrameMap k' φ) Ω S) :
    StackRel k φ Ω.popFrame S := by
  have hpop_scoped : ∀ f x, Ω.popFrame (.scoped ⟨f, x⟩) = Ω (.scoped ⟨f + 1, x⟩) := by
    intro f x; change (Ω.shiftFrame (-1)) (.scoped ⟨f, x⟩) = _; rw [LeanDev.LLBC.State.shiftFrame_apply]; rfl
  have hpop_unnamed : ∀ u, Ω.popFrame (.unnamed u) = Ω (.unnamed u) := by
    intro u; change (Ω.shiftFrame (-1)) (.unnamed u) = _; rw [LeanDev.LLBC.State.shiftFrame_apply]; rfl
  refine ⟨hrel.abs_empty,
    hrel.is_llbc.shiftFrame (-1),
    fun x hne => by
      have h1 : Ω (.scoped ⟨1, x⟩) ≠ none := by
        change (Ω.shiftFrame (-1)) (.scoped ⟨0, x⟩) ≠ none at hne
        rw [LeanDev.LLBC.State.shiftFrame_apply] at hne
        exact hne
      have hphi_ne : pushFrameMap k' φ ⟨1, x⟩ ≠ none := by
        intro hnone
        have hge : (⟨1, x⟩ : LeanDev.LLBC.ScopedVar).frame ≥ 0 := by change (1 : Int) ≥ 0; omega
        exact h1 (hrel.caller_none ⟨1, x⟩ hge hnone)
      have : pushFrameMap k' φ ⟨1, x⟩ = φ ⟨0, x⟩ := rfl
      rw [this] at hphi_ne
      obtain ⟨y, hy⟩ := Option.ne_none_iff_exists'.mp hphi_ne
      have := hactive_map x y hy
      subst this; exact hy,
    hactive_map,
    hcaller_fresh,
    fun sv hlt hnone => by
      rcases sv with ⟨f, x⟩
      rw [hpop_scoped]
      by_cases hf : f + 1 = 0
      · rw [hf]; exact hcallee_erased x
      · have hlt' : f + 1 < 0 := by change f < 0 at hlt; omega
        have hnone' : pushFrameMap k' φ ⟨f + 1, x⟩ = none := by
          cases f with
          | ofNat n => exfalso; change (n : Int) + 1 < 0 at hlt'; contradiction
          | negSucc n =>
            cases n with
            | zero => exfalso; omega
            | succ n => rfl
        exact hrel.callee_none ⟨f + 1, x⟩ hlt' hnone',
    fun sv hlt => hcaller_callee sv (by omega),
    fun sv hge hnone => by
      rcases sv with ⟨f, x⟩
      rw [hpop_scoped]
      have hgt' : f + 1 ≥ 0 := by change f ≥ 0 at hge; omega
      have h_push : pushFrameMap k' φ ⟨f + 1, x⟩ = φ ⟨f, x⟩ := by
        cases f with
        | ofNat n => rfl
        | negSucc n => exfalso; change (Int.negSucc n : Int) ≥ 0 at hge; contradiction
      rw [hnone] at h_push
      exact hrel.caller_none ⟨f + 1, x⟩ hgt' h_push,
    hcaller_inj,
    fun u => by rw [hpop_unnamed, hrel.unnamed_eq u],
    fun sv y hphi => by
      rcases sv with ⟨f, x⟩
      rw [hpop_scoped]
      cases f with
      | ofNat n =>
        have h_push : pushFrameMap k' φ ⟨Int.ofNat (n + 1), x⟩ = φ ⟨Int.ofNat n, x⟩ := rfl
        rw [hphi] at h_push
        have h_eq : (Int.ofNat n + 1 : Int) = Int.ofNat (n + 1) := rfl
        rw [h_eq]
        exact hrel.var_eq ⟨Int.ofNat (n + 1), x⟩ y h_push
      | negSucc n =>
        have := hcaller_callee ⟨Int.negSucc n, x⟩ (by simp)
        rw [hphi] at this; contradiction,
    fun y hnone => ?_⟩
  · by_cases hcallee : ∃ x, y = shiftVar k' x
    · obtain ⟨x, rfl⟩ := hcallee
      have hvar := hrel.var_eq ⟨0, x⟩ (shiftVar k' x) rfl
      rw [hcallee_erased x] at hvar
      exact hvar
    · apply hrel.var_none y
      intro sv'
      rcases sv' with ⟨f, x⟩
      cases f with
      | ofNat n =>
        cases n with
        | zero =>
          intro h_eq
          change some (shiftVar k' x) = some y at h_eq
          cases h_eq
          exact hcallee ⟨x, rfl⟩
        | succ n =>
          intro h_eq
          change φ ⟨Int.ofNat n, x⟩ = some y at h_eq
          exact hnone ⟨Int.ofNat n, x⟩ h_eq
      | negSucc n =>
        intro h_eq
        change (none : Option Var) = some y at h_eq
        contradiction

theorem StackRel.pushFrame_empty {k k' : Nat} {φ : LeanDev.LLBC.ScopedVar → Option Var}
    {Ω : LeanDev.LLBC.State} {S : State}
    (hrel : StackRel k φ Ω S)
    (hcallee_none : ∀ x, S (.var (shiftVar k' x)) = none)
    (hcaller_callee : ∀ sv, sv.frame < 0 → φ sv = none)
    (hfresh_k' : ∀ sv y, φ sv = some y → (∀ x, y ≠ shiftVar k' x)) :
    StackRel k' (pushFrameMap k' φ) Ω.pushFrame S := by
  have hpop_scoped : ∀ f x, Ω.pushFrame (.scoped ⟨f, x⟩) = Ω (.scoped ⟨f - 1, x⟩) := by
    intro f x; change (Ω.shiftFrame 1) (.scoped ⟨f, x⟩) = _; rw [LeanDev.LLBC.State.shiftFrame_apply]; rfl
  have hpop_unnamed : ∀ u, Ω.pushFrame (.unnamed u) = Ω (.unnamed u) := by
    intro u; change (Ω.shiftFrame 1) (.unnamed u) = _; rw [LeanDev.LLBC.State.shiftFrame_apply]; rfl
  refine ⟨hrel.abs_empty,
    hrel.is_llbc.shiftFrame 1,
    fun x _ => rfl,
    fun x y h => by cases h; rfl,
    fun sv x hgt hphi => ?_,
    fun sv hlt hnone => ?_,
    fun sv hlt => ?_,
    fun sv hgt hnone => ?_,
    fun sv₁ sv₂ y h₁ h₂ => ?_,
    fun u => ?_,
    fun sv y hphi => ?_,
    fun y hnone => ?_⟩
  · rcases sv with ⟨f, z⟩
    cases f with
    | ofNat n =>
      cases n with
      | zero => exfalso; change (0 : Int) > 0 at hgt; contradiction
      | succ n =>
        have : pushFrameMap k' φ ⟨Int.ofNat (n + 1), z⟩ = φ ⟨Int.ofNat n, z⟩ := rfl
        rw [this] at hphi
        exact hfresh_k' ⟨Int.ofNat n, z⟩ (shiftVar k' x) hphi x rfl
    | negSucc n => exfalso; change (Int.negSucc n : Int) > 0 at hgt; contradiction
  · rcases sv with ⟨f, x⟩
    cases f with
    | ofNat n => contradiction
    | negSucc n =>
      rw [hpop_scoped]
      have hlt' : (Int.negSucc n : Int) - 1 < 0 := by simp
      have hnone' : φ ⟨Int.negSucc n - 1, x⟩ = none := hcaller_callee ⟨Int.negSucc n - 1, x⟩ hlt'
      exact hrel.callee_none ⟨Int.negSucc n - 1, x⟩ hlt' hnone'
  · rcases sv with ⟨f, x⟩
    cases f with
    | ofNat n => exfalso; have := hlt; simp at this; omega
    | negSucc n => rfl
  · rcases sv with ⟨f, x⟩
    rw [hpop_scoped]
    cases f with
    | ofNat n =>
      cases n with
      | zero => contradiction
      | succ n =>
        have h_push : pushFrameMap k' φ ⟨Int.ofNat (n + 1), x⟩ = φ ⟨Int.ofNat n, x⟩ := rfl
        rw [h_push] at hnone
        cases n with
        | zero =>
          have h_eq : (Int.ofNat (0 + 1) - 1 : Int) = 0 := rfl
          rw [h_eq]
          by_cases h0 : Ω (.scoped ⟨0, x⟩) = none
          · exact h0
          · have := hrel.active_frame x h0
            change φ ⟨0, x⟩ = none at hnone
            rw [this] at hnone; cases hnone
        | succ n =>
          have hgt' : (n + 1 : Int) > 0 := by omega
          have h_eq : (Int.ofNat (n + 1 + 1) - 1 : Int) = Int.ofNat (n + 1) := by
            change (n + 1 + 1 : Int) - 1 = (n + 1 : Int); omega
          rw [h_eq]
          exact hrel.caller_none ⟨Int.ofNat (n + 1), x⟩ (by change (n + 1 : Int) ≥ 0; omega) hnone
    | negSucc n => contradiction
  · rcases sv₁ with ⟨f₁, x₁⟩
    rcases sv₂ with ⟨f₂, x₂⟩
    cases f₁ with
    | ofNat n₁ =>
      cases n₁ with
      | zero =>
        change some (shiftVar k' x₁) = some y at h₁
        cases h₁
        cases f₂ with
        | ofNat n₂ =>
          cases n₂ with
          | zero =>
            have h_inj : shiftVar k' x₂ = shiftVar k' x₁ := Option.some.inj h₂
            have h_x : x₂ = x₁ := (shiftVar_inj k').mp h_inj
            subst h_x; rfl
          | succ n₂ =>
            change φ ⟨Int.ofNat n₂, x₂⟩ = some (shiftVar k' x₁) at h₂
            exfalso; exact hfresh_k' ⟨Int.ofNat n₂, x₂⟩ (shiftVar k' x₁) h₂ x₁ rfl
        | negSucc n₂ => cases h₂
      | succ n₁ =>
        change φ ⟨Int.ofNat n₁, x₁⟩ = some y at h₁
        cases f₂ with
        | ofNat n₂ =>
          cases n₂ with
          | zero =>
            change some (shiftVar k' x₂) = some y at h₂
            cases h₂
            exfalso; exact hfresh_k' ⟨Int.ofNat n₁, x₁⟩ (shiftVar k' x₂) h₁ x₂ rfl
          | succ n₂ =>
            change φ ⟨Int.ofNat n₂, x₂⟩ = some y at h₂
            have := hrel.injective ⟨Int.ofNat n₁, x₁⟩ ⟨Int.ofNat n₂, x₂⟩ y h₁ h₂
            cases this; rfl
        | negSucc n₂ => cases h₂
    | negSucc n₁ => cases h₁
  · rw [hpop_unnamed, hrel.unnamed_eq u]
  · rcases sv with ⟨f, x⟩
    rw [hpop_scoped]
    cases f with
    | ofNat n =>
      cases n with
      | zero =>
        change some (shiftVar k' x) = some y at hphi
        cases hphi
        rw [hcallee_none x]
        have h_eq : (Int.ofNat 0 - 1 : Int) = -1 := rfl
        rw [h_eq]
        have hlt' : (-1 : Int) < 0 := by omega
        rw [hrel.callee_none ⟨-1, x⟩ hlt' (hcaller_callee ⟨-1, x⟩ hlt')]
        rfl
      | succ n =>
        change φ ⟨Int.ofNat n, x⟩ = some y at hphi
        have h_eq : (Int.ofNat (n + 1) - 1 : Int) = Int.ofNat n := by
          change (n + 1 : Int) - 1 = (n : Int); omega
        rw [h_eq]
        exact hrel.var_eq ⟨Int.ofNat n, x⟩ y hphi
    | negSucc n => cases hphi
  · by_cases hcallee : ∃ x, y = shiftVar k' x
    · obtain ⟨x, rfl⟩ := hcallee
      have hsome : pushFrameMap k' φ ⟨0, x⟩ = some (shiftVar k' x) := rfl
      exact False.elim (hnone ⟨0, x⟩ hsome)
    · apply hrel.var_none y
      intro sv'
      rcases sv' with ⟨f, x⟩
      cases f with
      | ofNat n =>
        have h_push : pushFrameMap k' φ ⟨Int.ofNat (n + 1), x⟩ = φ ⟨Int.ofNat n, x⟩ := rfl
        intro h_eq
        rw [h_eq] at h_push
        exact hnone ⟨Int.ofNat (n + 1), x⟩ h_push
      | negSucc n =>
        intro h_eq
        have := hcaller_callee ⟨Int.negSucc n, x⟩ (by simp)
        rw [this] at h_eq; cases h_eq

theorem HoleRel.update {k : Nat} {φ : LeanDev.LLBC.ScopedVar → Option Var} {Ω : LeanDev.LLBC.State} {S : State}
    (hrel : StackRel k φ Ω S) {h_l : LeanDev.LLBC.Hole} {h_s : Hole} (h : HoleRel φ h_l h_s)
    {w : LeanDev.LLBC.Val} (hw : w.isLLBC) {S' : State}
    (hupd : S.update h_s (toSymbolicVal w) = some S') :
    ∃ Ω', Ω.update h_l w = some Ω' ∧ StackRel k φ Ω' S' := by
  induction h generalizing Ω S w with
  | id_scoped hphi =>
    simp only [State.update, Option.some.injEq] at hupd
    subst hupd
    exact ⟨_, rfl, StackRel.set_scoped hrel hphi hw⟩
  | id_unnamed u =>
    simp only [State.update, Option.some.injEq] at hupd
    subst hupd
    exact ⟨_, rfl, StackRel.set_unnamed hrel u hw⟩
  | @step h_l h_s δ h ih =>
    have hlook := HoleRel.lookup hrel h
    have ⟨v_cur, hlookup_l⟩ : ∃ v, Ω.lookup h_l = some v := by
      cases h_opt : Ω.lookup h_l with
      | none =>
        rw [h_opt] at hlook
        cases δ <;> simp [State.update, hlook] at hupd
      | some v => exact ⟨v, rfl⟩
    have h_cur_isLLBC := lookup_isLLBC_aux hrel.is_llbc hlookup_l
    cases δ <;> cases v_cur <;>
      simp only [State.update, LeanDev.LLBC.State.update, ofSymbolicValStep, hlook, hlookup_l,
        Option.map_some, toSymbolicVal] at hupd ⊢ <;> try contradiction
    · rename_i v₀ v₁
      simp only [LeanDev.LLBC.Val.isLLBC, Bool.and_eq_true] at h_cur_isLLBC
      have h_isLLBC : (LeanDev.LLBC.Val.pair w v₁).isLLBC = Bool.true := by
        simp [LeanDev.LLBC.Val.isLLBC, hw, h_cur_isLLBC.2]
      exact ih hrel h_isLLBC hupd
    · rename_i v₀ v₁
      simp only [LeanDev.LLBC.Val.isLLBC, Bool.and_eq_true] at h_cur_isLLBC
      have h_isLLBC : (LeanDev.LLBC.Val.pair v₀ w).isLLBC = Bool.true := by
        simp [LeanDev.LLBC.Val.isLLBC, hw, h_cur_isLLBC.1]
      exact ih hrel h_isLLBC hupd
    · rename_i v₀ τ
      have h_isLLBC : (LeanDev.LLBC.Val.left w τ).isLLBC = Bool.true := by
        simp [LeanDev.LLBC.Val.isLLBC, hw]
      exact ih hrel h_isLLBC hupd
    · rename_i v₀ τ
      have h_isLLBC : (LeanDev.LLBC.Val.right w τ).isLLBC = Bool.true := by
        simp [LeanDev.LLBC.Val.isLLBC, hw]
      exact ih hrel h_isLLBC hupd
    · rename_i ℓ v₀
      have h_isLLBC : (LeanDev.LLBC.Val.borrowMut ℓ w).isLLBC = Bool.true := by
        simp [LeanDev.LLBC.Val.isLLBC, hw]
      exact ih hrel h_isLLBC hupd
    · rename_i ℓ v₀
      have h_isLLBC : (LeanDev.LLBC.Val.loanShr ℓ w).isLLBC = Bool.true := by
        simp [LeanDev.LLBC.Val.isLLBC, hw]
      exact ih hrel h_isLLBC hupd

theorem StackRel.exists_phi_of_some {k : Nat} {φ : LeanDev.LLBC.ScopedVar → Option Var} {Ω : LeanDev.LLBC.State} {S : State}
    (hrel : StackRel k φ Ω S) {sv : LeanDev.LLBC.ScopedVar} {v : LeanDev.LLBC.Val}
    (hlook : Ω (.scoped sv) = some v) : ∃ y, φ sv = some y := by
  rcases sv with ⟨f, x⟩
  cases f with
  | ofNat n =>
    cases n with
    | zero => exact ⟨shiftVar k x, hrel.active_frame x (by intro h; have h_eq : (0 : Int) = Int.ofNat 0 := rfl; rw [h_eq] at h; rw [hlook] at h; cases h)⟩
    | succ n =>
      have hgt : (0 : Int) < Int.ofNat (n + 1) := by
        change (0 : Int) < (n + 1 : Int)
        omega
      have hne : Ω (.scoped ⟨Int.ofNat (n + 1), x⟩) ≠ none := by
        rw [hlook]; intro h; cases h
      cases h_phi : φ ⟨Int.ofNat (n + 1), x⟩ with
      | none =>
        have := hrel.caller_none ⟨Int.ofNat (n + 1), x⟩ (by change (n + 1 : Int) ≥ 0; omega) h_phi
        contradiction
      | some y => exact ⟨y, rfl⟩
  | negSucc n =>
    have hlt : (Int.negSucc n : Int) < 0 := by simp
    have hne : Ω (.scoped ⟨Int.negSucc n, x⟩) ≠ none := by
      rw [hlook]; intro h; cases h
    cases h_phi : φ ⟨Int.negSucc n, x⟩ with
    | none =>
      have := hrel.callee_none ⟨Int.negSucc n, x⟩ hlt h_phi
      contradiction
    | some y => exact ⟨y, rfl⟩

theorem StackRel.exists_sv_of_var_some {k : Nat} {φ : LeanDev.LLBC.ScopedVar → Option Var} {Ω : LeanDev.LLBC.State} {S : State}
    (hrel : StackRel k φ Ω S) {y : Var} {w : Val}
    (hlook : S (.var y) = some w) : ∃ sv, φ sv = some y := by
  by_cases h : ∃ sv, φ sv = some y
  · exact h
  · exfalso
    have := hrel.var_none y (fun sv hsome => h ⟨sv, hsome⟩)
    rw [hlook] at this; cases this

theorem HoleRel.of_lookup {k : Nat} {φ : LeanDev.LLBC.ScopedVar → Option Var} {Ω : LeanDev.LLBC.State} {S : State}
    (hrel : StackRel k φ Ω S) {h_s : Hole} {w_s : Val}
    (hlook : S.lookup h_s = some w_s) :
    ∃ h_l v_l, HoleRel φ h_l h_s ∧ v_l.isLLBC = Bool.true ∧ Ω.lookup h_l = some v_l ∧ w_s = toSymbolicVal v_l := by
  induction h_s generalizing w_s with
  | id i =>
    cases i with
    | var y =>
      change S (.var y) = some w_s at hlook
      obtain ⟨sv, hphi⟩ := hrel.exists_sv_of_var_some hlook
      have hvar := hrel.var_eq sv y hphi
      rw [hlook] at hvar
      cases h_opt : Ω (.scoped sv) with
      | none => rw [h_opt] at hvar; cases hvar
      | some v_l =>
        rw [h_opt] at hvar; cases hvar
        exact ⟨.id (.scoped sv), v_l, .id_scoped hphi, hrel.is_llbc (.scoped sv) v_l h_opt, h_opt, rfl⟩
    | unnamed u =>
      change S (.unnamed u) = some w_s at hlook
      have hunn := hrel.unnamed_eq u
      rw [hlook] at hunn
      cases h_opt : Ω (.unnamed u) with
      | none => rw [h_opt] at hunn; cases hunn
      | some v_l =>
        rw [h_opt] at hunn; cases hunn
        exact ⟨.id (.unnamed u), v_l, .id_unnamed u, hrel.is_llbc (.unnamed u) v_l h_opt, h_opt, rfl⟩
  | abs absId h_inner =>
    simp [State.lookup, State.findAbs?, hrel.abs_empty] at hlook
  | @step h_inner δ ih =>
    cases hparent : S.lookup h_inner with
    | none =>
      cases δ <;> simp [State.lookup, hparent] at hlook
    | some cur =>
      obtain ⟨h_l', v_l, hhole', hv_isLLBC, hlookup_l', rfl⟩ := ih hparent
      cases δ <;> cases v_l <;>
        simp only [State.lookup, toSymbolicVal, hparent, Option.some.injEq] at hlook ⊢ <;> try contradiction
      all_goals
        subst hlook
        refine ⟨_, _, .step hhole', ?_, by simp [LeanDev.LLBC.State.lookup, ofSymbolicValStep, hlookup_l'], rfl⟩
      · simp only [LeanDev.LLBC.Val.isLLBC, Bool.and_eq_true] at hv_isLLBC; exact hv_isLLBC.1
      · simp only [LeanDev.LLBC.Val.isLLBC, Bool.and_eq_true] at hv_isLLBC; exact hv_isLLBC.2
      · simp only [LeanDev.LLBC.Val.isLLBC] at hv_isLLBC; exact hv_isLLBC
      · simp only [LeanDev.LLBC.Val.isLLBC] at hv_isLLBC; exact hv_isLLBC
      · simp only [LeanDev.LLBC.Val.isLLBC] at hv_isLLBC; exact hv_isLLBC
      · simp only [LeanDev.LLBC.Val.isLLBC] at hv_isLLBC; exact hv_isLLBC

theorem StackRel.containsLoan_iff {k : Nat} {φ : LeanDev.LLBC.ScopedVar → Option Var} {Ω : LeanDev.LLBC.State} {S : State}
    (hrel : StackRel k φ Ω S) (ℓ : Loan) :
    S.containsLoan ℓ ↔ Ω.containsLoan ℓ := by
  simp only [State.containsLoan, LeanDev.LLBC.State.containsLoan, hrel.abs_empty,
    List.not_mem_nil, false_and, exists_false, or_false]
  refine ⟨?_, ?_⟩
  · rintro ⟨id, w, hlook, hloan⟩
    cases id with
    | var y =>
      obtain ⟨sv, hphi⟩ := hrel.exists_sv_of_var_some hlook
      have hvar := hrel.var_eq sv y hphi
      rw [hlook] at hvar
      cases h_opt : Ω (.scoped sv) with
      | none => rw [h_opt] at hvar; cases hvar
      | some v =>
        rw [h_opt] at hvar; cases hvar
        have h_isLLBC := hrel.is_llbc (.scoped sv) v h_opt
        exact ⟨.scoped sv, v, h_opt, by rwa [toSymbolicVal_containsLoan_of_isLLBC h_isLLBC] at hloan⟩
    | unnamed u =>
      have hunn := hrel.unnamed_eq u
      rw [hlook] at hunn
      cases h_opt : Ω (.unnamed u) with
      | none => rw [h_opt] at hunn; cases hunn
      | some v =>
        rw [h_opt] at hunn; cases hunn
        have h_isLLBC := hrel.is_llbc (.unnamed u) v h_opt
        exact ⟨.unnamed u, v, h_opt, by rwa [toSymbolicVal_containsLoan_of_isLLBC h_isLLBC] at hloan⟩
  · rintro ⟨id, v, hlook, hloan⟩
    have h_isLLBC := hrel.is_llbc id v hlook
    cases id with
    | «scoped» sv =>
      obtain ⟨y, hphi⟩ := hrel.exists_phi_of_some hlook
      have hvar := hrel.var_eq sv y hphi
      rw [hlook] at hvar
      refine ⟨.var y, toSymbolicVal v, hvar, ?_⟩
      rwa [toSymbolicVal_containsLoan_of_isLLBC h_isLLBC]
    | «unnamed» u =>
      have hunn := hrel.unnamed_eq u
      rw [hlook] at hunn
      refine ⟨.unnamed u, toSymbolicVal v, hunn, ?_⟩
      rwa [toSymbolicVal_containsLoan_of_isLLBC h_isLLBC]

theorem StackRel.freshLoan_iff {k : Nat} {φ : LeanDev.LLBC.ScopedVar → Option Var} {Ω : LeanDev.LLBC.State} {S : State}
    (hrel : StackRel k φ Ω S) (ℓ : Loan) :
    S.FreshLoan ℓ ↔ Ω.FreshLoan ℓ :=
  not_congr (hrel.containsLoan_iff ℓ)

theorem StackRel.containsBorrowShrRes_iff {k : Nat} {φ : LeanDev.LLBC.ScopedVar → Option Var} {Ω : LeanDev.LLBC.State} {S : State}
    (hrel : StackRel k φ Ω S) (ℓ : Loan) :
    S.containsBorrowShrRes ℓ ↔ Ω.containsBorrowShrRes ℓ := by
  simp only [State.containsBorrowShrRes, LeanDev.LLBC.State.containsBorrowShrRes, hrel.abs_empty,
    List.not_mem_nil, false_and, exists_false, or_false]
  refine ⟨?_, ?_⟩
  · rintro ⟨id, w, hlook, hbor⟩
    cases id with
    | var y =>
      obtain ⟨sv, hphi⟩ := hrel.exists_sv_of_var_some hlook
      have hvar := hrel.var_eq sv y hphi
      rw [hlook] at hvar
      cases h_opt : Ω (.scoped sv) with
      | none => rw [h_opt] at hvar; cases hvar
      | some v =>
        rw [h_opt] at hvar; cases hvar
        have h_isLLBC := hrel.is_llbc (.scoped sv) v h_opt
        exact ⟨.scoped sv, v, h_opt, by rwa [toSymbolicVal_containsBorrowShrRes_of_isLLBC h_isLLBC] at hbor⟩
    | unnamed u =>
      have hunn := hrel.unnamed_eq u
      rw [hlook] at hunn
      cases h_opt : Ω (.unnamed u) with
      | none => rw [h_opt] at hunn; cases hunn
      | some v =>
        rw [h_opt] at hunn; cases hunn
        have h_isLLBC := hrel.is_llbc (.unnamed u) v h_opt
        exact ⟨.unnamed u, v, h_opt, by rwa [toSymbolicVal_containsBorrowShrRes_of_isLLBC h_isLLBC] at hbor⟩
  · rintro ⟨id, v, hlook, hbor⟩
    have h_isLLBC := hrel.is_llbc id v hlook
    cases id with
    | «scoped» sv =>
      obtain ⟨y, hphi⟩ := hrel.exists_phi_of_some hlook
      have hvar := hrel.var_eq sv y hphi
      rw [hlook] at hvar
      refine ⟨.var y, toSymbolicVal v, hvar, ?_⟩
      rwa [toSymbolicVal_containsBorrowShrRes_of_isLLBC h_isLLBC]
    | «unnamed» u =>
      have hunn := hrel.unnamed_eq u
      rw [hlook] at hunn
      refine ⟨.unnamed u, toSymbolicVal v, hunn, ?_⟩
      rwa [toSymbolicVal_containsBorrowShrRes_of_isLLBC h_isLLBC]

theorem StackRel.inDom_iff {k : Nat} {φ : LeanDev.LLBC.ScopedVar → Option Var} {Ω : LeanDev.LLBC.State} {S : State}
    (hrel : StackRel k φ Ω S) (x : Var)
    (hstage : ∀ z, Ω (.scoped ⟨-1, z⟩) ≠ none → φ ⟨-1, z⟩ ≠ some (shiftVar k x)) :
    S.inDom (shiftVar k x) ↔ Ω.inDom x := by
  constructor
  · intro hdom
    have hsome : (S (.var (shiftVar k x))).isSome := hdom
    obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp hsome
    obtain ⟨sv, hphi⟩ := hrel.exists_sv_of_var_some hv
    have hvar := hrel.var_eq sv (shiftVar k x) hphi
    rw [hv] at hvar
    have h_isSome : (Ω (.scoped sv)).isSome := by
      cases h : Ω (.scoped sv) with
      | none => rw [h] at hvar; cases hvar
      | some _ => rfl
    rcases sv with ⟨f, z⟩
    by_cases hf : f = 0
    · subst hf
      have hy := hrel.active_map z (shiftVar k x) hphi
      have : z = x := (shiftVar_inj k).mp hy.symm
      subst this
      exact h_isSome
    · exfalso
      by_cases hgt : f > 0
      · exact hrel.caller_fresh ⟨f, z⟩ x hgt hphi
      · have hlt : f < 0 := by omega
        by_cases hneg1 : f = -1
        · subst hneg1
          exact hstage z (Option.isSome_iff_ne_none.mp h_isSome) hphi
        · have hlt' : f < -1 := by omega
          have := hrel.stage_none ⟨f, z⟩ hlt'
          rw [this] at hphi; cases hphi
  · intro hdom
    have hsome : (Ω (.scoped ⟨0, x⟩)).isSome := hdom
    have hne : Ω (.scoped ⟨0, x⟩) ≠ none := Option.isSome_iff_ne_none.mp hsome
    have hphi := hrel.active_frame x hne
    have hvar := hrel.var_eq ⟨0, x⟩ (shiftVar k x) hphi
    simp only [State.inDom, hvar, Option.isSome_map]
    exact hsome

theorem ResolvePlace.to_llbc_stack {k : Nat} {φ : LeanDev.LLBC.ScopedVar → Option Var} {Ω : LeanDev.LLBC.State} {S : State}
    (hrel : StackRel k φ Ω S) {cap : Cap} {p : Place} {h_s : Hole}
    (hres : ResolvePlace S cap p h_s)
    {p₀ : Place} (hp : p₀.renameVars (shiftVar k) = p)
    (hstage : ∀ z, Ω (.scoped ⟨-1, z⟩) ≠ none → φ ⟨-1, z⟩ ≠ some p.rootVar) :
    ∃ h_l, HoleRel φ h_l h_s ∧
      LeanDev.LLBC.ResolvePlace .llbc Ω (ofSymbolicCap cap) (ofSymbolicPlace p₀) h_l := by
  have this_rec := @ResolvePlace.rec S
    (fun cap p h_s _ => ∀ {p₀ : Place}, p₀.renameVars (shiftVar k) = p →
      (∀ z, Ω (.scoped ⟨-1, z⟩) ≠ none → φ ⟨-1, z⟩ ≠ some p.rootVar) →
      ∃ h_l, HoleRel φ h_l h_s ∧
        LeanDev.LLBC.ResolvePlace .llbc Ω (ofSymbolicCap cap) (ofSymbolicPlace p₀) h_l)
    (fun cap p h_s _ => ∀ {p₀ : Place}, p₀.renameVars (shiftVar k) = p →
      (∀ z, Ω (.scoped ⟨-1, z⟩) ≠ none → φ ⟨-1, z⟩ ≠ some p.rootVar) →
      ∃ h_l, HoleRel φ h_l h_s ∧
        LeanDev.LLBC.ResolvePlaceIn .llbc Ω (ofSymbolicCap cap) (ofSymbolicPlace p₀) h_l)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ cap p h_s hres
  exact this_rec hp hstage
  · intro cap y τ hdom p₀ hp hst
    cases p₀ <;> simp [Place.renameVars] at hp
    obtain ⟨rfl, rfl⟩ := hp
    have hdom_l := (hrel.inDom_iff _ hst).mp hdom
    have hne_l : Ω (.scoped ⟨0, _⟩) ≠ none := Option.isSome_iff_ne_none.mp hdom_l
    refine ⟨.id (.scoped ⟨0, _⟩), .id_scoped (hrel.active_frame _ hne_l), .base hdom_l⟩
  · intro cap p h_s v₀ v₁ _ hlook ih p₀ hp hst
    cases p₀ with
    | proj p₀' f =>
      simp only [Place.renameVars, Place.proj.injEq] at hp
      obtain ⟨hp', rfl⟩ := hp
      obtain ⟨h_l', hhole', ih'⟩ := ih hp' hst
      obtain ⟨v, hv, hlook_l, heq⟩ := HoleRel.lookup_inv hrel hhole' hlook
      cases v <;> simp [toSymbolicVal] at heq
      obtain ⟨rfl, rfl⟩ := heq
      exact ⟨.step h_l' .fst, .step (δ := .fst) hhole', .projPairFst ih' hlook_l⟩
    | _ => simp [Place.renameVars] at hp
  · intro cap p h_s v₀ v₁ _ hlook hfst ih p₀ hp hst
    cases p₀ with
    | proj p₀' f =>
      simp only [Place.renameVars, Place.proj.injEq] at hp
      obtain ⟨hp', rfl⟩ := hp
      obtain ⟨h_l', hhole', ih'⟩ := ih hp' hst
      obtain ⟨v, hv, hlook_l, heq⟩ := HoleRel.lookup_inv hrel hhole' hlook
      cases v <;> simp [toSymbolicVal] at heq
      obtain ⟨rfl, rfl⟩ := heq
      simp only [LeanDev.LLBC.Val.isLLBC, Bool.and_eq_true] at hv
      exact ⟨.step h_l' .snd, .step (δ := .snd) hhole',
        .projPairSnd ih' hlook_l (by simpa [toSymbolicVal_sizeof_of_isLLBC hv.1, ← hp', Place.ty_renameVars] using hfst)⟩
    | _ => simp [Place.renameVars] at hp
  · intro cap p h_s v₀ τ₁ _ hlook ih p₀ hp hst
    cases p₀ with
    | proj p₀' f =>
      simp only [Place.renameVars, Place.proj.injEq] at hp
      obtain ⟨hp', rfl⟩ := hp
      obtain ⟨h_l', hhole', ih'⟩ := ih hp' hst
      obtain ⟨v, hv, hlook_l, heq⟩ := HoleRel.lookup_inv hrel hhole' hlook
      cases v <;> simp [toSymbolicVal] at heq
      obtain ⟨rfl, rfl⟩ := heq
      exact ⟨.step h_l' .left, .step (δ := .left) hhole', .projSumLeft ih' hlook_l⟩
    | _ => simp [Place.renameVars] at hp
  · intro cap p h_s v₀ τ₀ _ hlook ih p₀ hp hst
    cases p₀ with
    | proj p₀' f =>
      simp only [Place.renameVars, Place.proj.injEq] at hp
      obtain ⟨hp', rfl⟩ := hp
      obtain ⟨h_l', hhole', ih'⟩ := ih hp' hst
      obtain ⟨v, hv, hlook_l, heq⟩ := HoleRel.lookup_inv hrel hhole' hlook
      cases v <;> simp [toSymbolicVal] at heq
      obtain ⟨rfl, rfl⟩ := heq
      exact ⟨.step h_l' .right, .step (δ := .right) hhole', .projSumRight ih' hlook_l⟩
    | _ => simp [Place.renameVars] at hp
  · intro cap p h_s ℓ v₀ hk _ hlook ih p₀ hp hst
    cases p₀ with
    | deref p₀' =>
      simp only [Place.renameVars, Place.deref.injEq] at hp
      obtain ⟨h_l', hhole', ih'⟩ := ih hp hst
      obtain ⟨v, hv, hlook_l, heq⟩ := HoleRel.lookup_inv hrel hhole' hlook
      cases v <;> simp [toSymbolicVal] at heq
      obtain ⟨rfl, rfl⟩ := heq
      refine ⟨.step h_l' .borrowMut, .step (δ := .borrowMut) hhole',
        .derefMutBorrow (Or.inl rfl) (by rcases hk with rfl | rfl <;> simp [ofSymbolicCap]) ih' hlook_l⟩
    | _ => simp [Place.renameVars] at hp
  · intro p h_s h_loan ℓ v _ hlook hloan ih p₀ hp hst
    cases p₀ with
    | deref p₀' =>
      simp only [Place.renameVars, Place.deref.injEq] at hp
      obtain ⟨h_l', hhole', ih'⟩ := ih hp hst
      obtain ⟨v_b, hv_b, hlook_l, heq_b⟩ := HoleRel.lookup_inv hrel hhole' hlook
      cases v_b <;> simp [toSymbolicVal] at heq_b
      obtain ⟨rfl, rfl⟩ := heq_b
      obtain ⟨h_loan_l, v_loan_l, hhole_loan, hv_loan, hlook_loan_l, heq_loan⟩ := HoleRel.of_lookup hrel hloan
      cases v_loan_l <;> simp [toSymbolicVal] at heq_loan
      obtain ⟨rfl, rfl⟩ := heq_loan
      refine ⟨h_loan_l, hhole_loan, .derefSharedBorrow (Or.inl rfl) ih' hlook_l hlook_loan_l⟩
    | _ => simp [Place.renameVars] at hp
  · intro _ _ _ _ ih p₀ hp hst
    obtain ⟨h_l', hhole', ih'⟩ := ih hp hst
    exact ⟨h_l', hhole', .sub ih'⟩
  · intro _ _ _ _ _ hlook ih p₀ hp hst
    obtain ⟨h_l', hhole', ih'⟩ := ih hp hst
    obtain ⟨v, hv, hlook_l, heq⟩ := HoleRel.lookup_inv hrel hhole' hlook
    cases v <;> simp [toSymbolicVal] at heq
    obtain ⟨rfl, rfl⟩ := heq
    exact ⟨.step h_l' .loanShr, .step (δ := .loanShr) hhole', .sharedLoan (Or.inl rfl) ih' hlook_l⟩

theorem ReadPlace.to_llbc_stack {k : Nat} {φ : LeanDev.LLBC.ScopedVar → Option Var} {Ω : LeanDev.LLBC.State} {S : State}
    (hrel : StackRel k φ Ω S) {cap : Cap} {p₀ : Place} {p : Place} {w_s : Val}
    (hp : p₀.renameVars (shiftVar k) = p) (hread : ReadPlace S cap p w_s)
    (hstage : ∀ z, Ω (.scoped ⟨-1, z⟩) ≠ none → φ ⟨-1, z⟩ ≠ some p.rootVar) :
    ∃ v₀, v₀.isLLBC = Bool.true ∧ w_s = toSymbolicVal v₀ ∧
      LeanDev.LLBC.ReadPlace .llbc Ω (ofSymbolicCap cap) (ofSymbolicPlace p₀) v₀ := by
  rcases hread with ⟨hres, hlook, hsize⟩
  obtain ⟨h_l, hhole, hres_l⟩ := ResolvePlace.to_llbc_stack hrel hres hp hstage
  obtain ⟨v₀, hv₀, hlook_l, rfl⟩ := HoleRel.lookup_inv hrel hhole hlook
  refine ⟨v₀, hv₀, rfl, hres_l, hlook_l, ?_⟩
  have hty : p₀.ty = p.ty := by rw [← Place.ty_renameVars (shiftVar k) p₀, hp]
  simpa [toSymbolicVal_sizeof_of_isLLBC hv₀, hty] using hsize

theorem llbc_update_scoped_none {Ω Ω' : LeanDev.LLBC.State} {h : LeanDev.LLBC.Hole}
    {v w : LeanDev.LLBC.Val} {sv : LeanDev.LLBC.ScopedVar}
    (hlook : Ω.lookup h = some v) (hupd : Ω.update h w = some Ω')
    (hnone : Ω (.scoped sv) = none) :
    Ω' (.scoped sv) = none := by
  induction h generalizing Ω Ω' v w with
  | id i =>
    simp only [LeanDev.LLBC.State.lookup] at hlook
    simp only [LeanDev.LLBC.State.update, Option.some.injEq] at hupd
    subst hupd
    rw [LeanDev.LLBC.State.set_apply]
    have hne : i ≠ .scoped sv := by
      rintro rfl
      rw [hlook] at hnone
      contradiction
    have : ((LeanDev.LLBC.Ident.scoped sv == i) = false) := by
      apply beq_false_of_ne; exact hne.symm
    simp [this, hnone]
  | step h δ ih =>
    cases δ <;> (
      simp only [LeanDev.LLBC.State.lookup, LeanDev.LLBC.State.update] at hlook hupd
      split at hlook <;> try contradiction
      split at hupd <;> try contradiction
      rename_i v_prev hv_prev
      exact ih hv_prev hupd hnone
    )

theorem llbc_update_scoped_none_of_lookup {Ω₀ Ω Ω' : LeanDev.LLBC.State} {h : LeanDev.LLBC.Hole}
    {v w : LeanDev.LLBC.Val} {sv : LeanDev.LLBC.ScopedVar}
    (hlook : Ω₀.lookup h = some v) (hupd : Ω.update h w = some Ω')
    (hnone₀ : Ω₀ (.scoped sv) = none) (hnone : Ω (.scoped sv) = none) :
    Ω' (.scoped sv) = none := by
  induction h generalizing Ω' v w with
  | id i =>
    simp only [LeanDev.LLBC.State.lookup] at hlook
    simp only [LeanDev.LLBC.State.update, Option.some.injEq] at hupd
    subst hupd
    rw [LeanDev.LLBC.State.set_apply]
    have hne : i ≠ .scoped sv := by
      rintro rfl
      rw [hlook] at hnone₀
      contradiction
    have : ((LeanDev.LLBC.Ident.scoped sv == i) = false) := by
      apply beq_false_of_ne; exact hne.symm
    simp [this, hnone]
  | step h δ ih =>
    cases δ <;> (
      simp only [LeanDev.LLBC.State.lookup, LeanDev.LLBC.State.update] at hlook hupd
      split at hlook <;> try contradiction
      split at hupd <;> try contradiction
      exact ih ‹Ω₀.lookup h = some _› hupd
    )

theorem llbc_evalOp_scoped_none {m : LeanDev.LLBC.LangMode} {Ω Ω' : LeanDev.LLBC.State}
    {op : LeanDev.LLBC.Operand} {v : LeanDev.LLBC.Val} {sv : LeanDev.LLBC.ScopedVar}
    (heval : LeanDev.LLBC.EvalOp m Ω op v Ω') (hnone : Ω (.scoped sv) = none) :
    Ω' (.scoped sv) = none := by
  induction heval with
  | move _ hlook _ hupd _ => exact llbc_update_scoped_none hlook hupd hnone
  | copy => exact hnone
  | const => exact hnone
  | sumLeft _ ih => exact ih hnone
  | sumRight _ ih => exact ih hnone
  | pair _ _ ih₀ ih₁ => exact ih₁ (ih₀ hnone)

theorem llbc_reorg_scoped_none {m : LeanDev.LLBC.LangMode} {Ω Ω' : LeanDev.LLBC.State}
    {sv : LeanDev.LLBC.ScopedVar}
    (hreorg : LeanDev.LLBC.Reorg m Ω Ω') (hnone : Ω (.scoped sv) = none) :
    Ω' (.scoped sv) = none := by
  induction hreorg with
  | endMutBorrow _ hloan hbor _ _ hupd₁ hupd₂ =>
    have hnone₁ := llbc_update_scoped_none hbor hupd₁ hnone
    exact llbc_update_scoped_none_of_lookup hloan hupd₂ hnone hnone₁
  | endSharedReservedBorrow _ hlook _ _ _ hupd =>
    exact llbc_update_scoped_none hlook hupd hnone
  | endSharedLoan _ hlook _ _ hupd =>
    exact llbc_update_scoped_none hlook hupd hnone
  | activateReserved _ hloan hbor _ _ _ _ _ hupd₁ hupd₂ =>
    have hnone₁ := llbc_update_scoped_none hbor hupd₁ hnone
    exact llbc_update_scoped_none_of_lookup hloan hupd₂ hnone hnone₁
  | endPointer _ hlook hupd =>
    exact llbc_update_scoped_none hlook hupd hnone
  | endLoc _ hlook _ _ hupd =>
    exact llbc_update_scoped_none hlook hupd hnone
  | sharedLoanToLoc _ hlook _ hupd =>
    exact llbc_update_scoped_none hlook hupd hnone
  | seq _ _ ih₁ ih₂ =>
    exact ih₂ (ih₁ hnone)
  | none => exact hnone

theorem llbc_evalRval_scoped_none {m : LeanDev.LLBC.LangMode} {Ω Ω' : LeanDev.LLBC.State}
    {rv : LeanDev.LLBC.Rval} {v : LeanDev.LLBC.Val} {sv : LeanDev.LLBC.ScopedVar}
    (heval : LeanDev.LLBC.EvalRval m Ω rv v Ω') (hnone : Ω (.scoped sv) = none) :
    Ω' (.scoped sv) = none := by
  cases heval with
  | op he => exact llbc_evalOp_scoped_none he hnone
  | mutBorrow _ _ hlook _ _ hupd _ => exact llbc_update_scoped_none hlook hupd hnone
  | sharedBorrow _ _ hlook _ _ hupd => exact llbc_update_scoped_none hlook hupd hnone
  | reservedBorrow _ _ hlook _ _ hupd => exact llbc_update_scoped_none hlook hupd hnone
  | pointer _ _ _ hlook _ hupd => exact llbc_update_scoped_none hlook hupd hnone
  | unOpNeg he => exact llbc_evalOp_scoped_none he hnone
  | unOpNot he => exact llbc_evalOp_scoped_none he hnone
  | binOpAdd he₀ he₁ => exact llbc_evalOp_scoped_none he₁ (llbc_evalOp_scoped_none he₀ hnone)
  | binOpSub he₀ he₁ => exact llbc_evalOp_scoped_none he₁ (llbc_evalOp_scoped_none he₀ hnone)
  | binOpMul he₀ he₁ => exact llbc_evalOp_scoped_none he₁ (llbc_evalOp_scoped_none he₀ hnone)
  | binOpLe he₀ he₁ => exact llbc_evalOp_scoped_none he₁ (llbc_evalOp_scoped_none he₀ hnone)
  | binOpEq he₀ he₁ => exact llbc_evalOp_scoped_none he₁ (llbc_evalOp_scoped_none he₀ hnone)

theorem llbc_dropVars_scoped_none {m : LeanDev.LLBC.LangMode} {Ω Ω' : LeanDev.LLBC.State}
    {xs : List (LeanDev.LLBC.Var × LeanDev.LLBC.Ty)}
    (hdrop : LeanDev.LLBC.DropVars m Ω xs Ω') {sv : LeanDev.LLBC.ScopedVar}
    (hnone : Ω (.scoped sv) = none) :
    Ω' (.scoped sv) = none := by
  induction hdrop with
  | nil => exact hnone
  | @cons Ω₀ Ω₁ Ω₂ x τ xs' h v_p u hres hlook hoverwrite hupd hfresh hrest hsize ih =>
    have hupd_none := llbc_update_scoped_none hlook hupd hnone
    have hset_none : (Ω₁.set (.unnamed u) v_p) (.scoped sv) = none := by
      have hne : (LeanDev.LLBC.Ident.scoped sv == LeanDev.LLBC.Ident.unnamed u) = false := rfl
      rw [LeanDev.LLBC.State.set_apply, hne]
      exact hupd_none
    have herase_none : ((Ω₁.set (.unnamed u) v_p).erase (.var x)) (.scoped sv) = none := by
      rw [LeanDev.LLBC.State.erase_apply]
      split
      · rfl
      · exact hset_none
    exact ih herase_none

theorem state_erase_var_scoped_none (Ω : LeanDev.LLBC.State) (x : LeanDev.LLBC.Var) :
    (Ω.erase (.var x)) (.scoped ⟨0, x⟩) = none := by
  rw [LeanDev.LLBC.State.erase_apply]
  have heq : (LeanDev.LLBC.Ident.scoped ⟨0, x⟩ == LeanDev.LLBC.Ident.var x) = true := by
    simp [LeanDev.LLBC.Ident.var]
  rw [heq]
  rfl

theorem llbc_dropVars_scoped_mem_none {m : LeanDev.LLBC.LangMode} {Ω Ω' : LeanDev.LLBC.State}
    {xs : List (LeanDev.LLBC.Var × LeanDev.LLBC.Ty)}
    (hdrop : LeanDev.LLBC.DropVars m Ω xs Ω') {x_target : LeanDev.LLBC.Var}
    (hx : x_target ∈ xs.map Prod.fst) :
    Ω' (.scoped ⟨0, x_target⟩) = none := by
  induction hdrop with
  | nil => cases hx
  | cons hres hlook hoverwrite hupd hfresh hrest hsize ih =>
    simp only [List.map_cons, List.mem_cons] at hx
    cases hx with
    | inl heq =>
      subst heq
      exact llbc_dropVars_scoped_none hrest (state_erase_var_scoped_none _ _)
    | inr hmem =>
      exact ih hmem

theorem llbc_passArgs_scoped_nonneg_none {m : LeanDev.LLBC.LangMode} {Ω Ω' : LeanDev.LLBC.State}
    {params : List (LeanDev.LLBC.Var × LeanDev.LLBC.Ty)} {ops : List LeanDev.LLBC.Operand}
    (hargs : LeanDev.LLBC.PassArgs m Ω params ops Ω')
    {f : Int} (hf : f ≥ 0) {x : LeanDev.LLBC.Var}
    (hnone : Ω (.scoped ⟨f, x⟩) = none) :
    Ω' (.scoped ⟨f, x⟩) = none := by
  induction hargs with
  | nil => exact hnone
  | cons hop hfresh hrest hsize ih =>
    rename_i Ω₀ Ω₁ Ω₂ x_hd τ xs op' ops' v
    have hop_none := llbc_evalOp_scoped_none hop hnone
    have hne : (LeanDev.LLBC.Ident.scoped ⟨f, x⟩ == LeanDev.LLBC.Ident.calleeVar x_hd) = false := by
      apply beq_false_of_ne
      intro h
      simp [LeanDev.LLBC.Ident.calleeVar] at h
      obtain ⟨hf1, _⟩ := h
      omega
    have hset_none : (Ω₁.set (.calleeVar x_hd) v) (.scoped ⟨f, x⟩) = none := by
      rw [LeanDev.LLBC.State.set_apply, hne]
      exact hop_none
    exact ih hset_none

theorem llbc_passArgs_callee_none {m : LeanDev.LLBC.LangMode} {Ω Ω' : LeanDev.LLBC.State}
    {params : List (LeanDev.LLBC.Var × LeanDev.LLBC.Ty)} {ops : List LeanDev.LLBC.Operand}
    (hargs : LeanDev.LLBC.PassArgs m Ω params ops Ω')
    {z : LeanDev.LLBC.Var} (hz : z ∉ params.map Prod.fst)
    (hnone : Ω (.scoped ⟨-1, z⟩) = none) :
    Ω' (.scoped ⟨-1, z⟩) = none := by
  induction hargs with
  | nil => exact hnone
  | cons hop hfresh hrest hsize ih =>
    rename_i Ω₀ Ω₁ Ω₂ x_hd τ xs op' ops' v
    simp only [List.map_cons, List.mem_cons, not_or] at hz
    obtain ⟨hne_z, hz_rest⟩ := hz
    have hop_none := llbc_evalOp_scoped_none hop hnone
    have hne : (LeanDev.LLBC.Ident.scoped ⟨-1, z⟩ == LeanDev.LLBC.Ident.calleeVar x_hd) = false := by
      apply beq_false_of_ne
      intro h
      simp [LeanDev.LLBC.Ident.calleeVar] at h
      exact hne_z h
    have hset_none : (Ω₁.set (.calleeVar x_hd) v) (.scoped ⟨-1, z⟩) = none := by
      rw [LeanDev.LLBC.State.set_apply, hne]
      exact hop_none
    exact ih hz_rest hset_none

theorem llbc_initVars_scoped_pos_none {Ω Ω' : LeanDev.LLBC.State}
    {xs : List (LeanDev.LLBC.Var × LeanDev.LLBC.Ty)}
    (hinit : LeanDev.LLBC.InitVars Ω xs Ω')
    {f : Int} (hf : f > 0) {x : LeanDev.LLBC.Var}
    (hnone : Ω (.scoped ⟨f, x⟩) = none) :
    Ω' (.scoped ⟨f, x⟩) = none := by
  induction hinit with
  | nil => exact hnone
  | cons hfresh hrest ih =>
    rename_i Ω₀ Ω₁ x_hd τ xs'
    have hne : (LeanDev.LLBC.Ident.scoped ⟨f, x⟩ == LeanDev.LLBC.Ident.var x_hd) = false := by
      apply beq_false_of_ne
      intro h
      simp [LeanDev.LLBC.Ident.var] at h
      obtain ⟨hf0, _⟩ := h
      omega
    have hset_none : (Ω₀.set (.var x_hd) (.bot τ)) (.scoped ⟨f, x⟩) = none := by
      rw [LeanDev.LLBC.State.set_apply, hne]
      exact hnone
    exact ih hset_none

theorem llbc_initVars_active_none {Ω Ω' : LeanDev.LLBC.State}
    {xs : List (LeanDev.LLBC.Var × LeanDev.LLBC.Ty)}
    (hinit : LeanDev.LLBC.InitVars Ω xs Ω')
    {x : LeanDev.LLBC.Var} (hx : x ∉ xs.map Prod.fst)
    (hnone : Ω (.scoped ⟨0, x⟩) = none) :
    Ω' (.scoped ⟨0, x⟩) = none := by
  induction hinit with
  | nil => exact hnone
  | cons hfresh hrest ih =>
    rename_i Ω₀ Ω₁ x_hd τ xs'
    simp only [List.map_cons, List.mem_cons, not_or] at hx
    obtain ⟨hne_x, hx_rest⟩ := hx
    have hne : (LeanDev.LLBC.Ident.scoped ⟨0, x⟩ == LeanDev.LLBC.Ident.var x_hd) = false := by
      apply beq_false_of_ne
      intro h
      simp [LeanDev.LLBC.Ident.var] at h
      exact hne_x h
    have hset_none : (Ω₀.set (.var x_hd) (.bot τ)) (.scoped ⟨0, x⟩) = none := by
      rw [LeanDev.LLBC.State.set_apply, hne]
      exact hnone
    exact ih hx_rest hset_none

theorem llbc_popReturn_scoped_none {m : LeanDev.LLBC.LangMode} {Ω Ω' : LeanDev.LLBC.State}
    {retVar : LeanDev.LLBC.Var} {retTy : LeanDev.LLBC.Ty} {dest : LeanDev.LLBC.Place}
    (hpop : LeanDev.LLBC.PopReturn m Ω retVar retTy dest Ω')
    {f : Int} (hf : f ≥ 0) {x : LeanDev.LLBC.Var}
    (hnone : Ω (.scoped ⟨f + 1, x⟩) = none) :
    Ω' (.scoped ⟨f, x⟩) = none := by
  cases hpop with
  | mk hmove hres hlook hoverwrite hupd hfresh hsize_p hsize_v =>
    have hmove_none := llbc_evalOp_scoped_none hmove hnone
    have herase_none : ∀ (Ω_mid : LeanDev.LLBC.State), Ω_mid (.scoped ⟨f + 1, x⟩) = none →
        (Ω_mid.erase (.var retVar)) (.scoped ⟨f + 1, x⟩) = none := by
      intro Ω_mid hmid
      have hne : (LeanDev.LLBC.Ident.scoped ⟨f + 1, x⟩ == LeanDev.LLBC.Ident.var retVar) = false := by
        apply beq_false_of_ne
        intro h
        simp [LeanDev.LLBC.Ident.var] at h
        obtain ⟨hf1, _⟩ := h
        omega
      rw [LeanDev.LLBC.State.erase_apply, hne]
      exact hmid
    have hpop_none : ∀ (Ω_mid : LeanDev.LLBC.State), Ω_mid (.scoped ⟨f + 1, x⟩) = none →
        (Ω_mid.popFrame) (.scoped ⟨f, x⟩) = none := by
      intro Ω_mid hmid
      have hshift := LeanDev.LLBC.State.shiftFrame_apply (-1) Ω_mid (.scoped ⟨f, x⟩)
      rw [hshift]
      have hsv : (LeanDev.LLBC.Ident.scoped ⟨f, x⟩).shiftFrame (- -1) = LeanDev.LLBC.Ident.scoped ⟨f + 1, x⟩ := by
        simp [LeanDev.LLBC.Ident.shiftFrame_scoped, LeanDev.LLBC.ScopedVar.shiftFrame]
      rw [hsv]
      exact hmid
    have hupd_none := llbc_update_scoped_none hlook hupd (hpop_none _ (herase_none _ hmove_none))
    have hne_u : ∀ u_id : LeanDev.LLBC.Unnamed, (LeanDev.LLBC.Ident.scoped ⟨f, x⟩ == LeanDev.LLBC.Ident.unnamed u_id) = false := fun _ => rfl
    rw [LeanDev.LLBC.State.set_apply, hne_u]
    exact hupd_none

theorem llbc_stepEvalStmt_nonneg_none {prog : LeanDev.LLBC.Prog} {n : Nat}
    {Ω : LeanDev.LLBC.State} {s : LeanDev.LLBC.Stmt} {res : LeanDev.LLBC.StepResult}
    (heval : LeanDev.LLBC.StepEvalStmt .llbc prog n Ω s res) :
    ∀ {r : LeanDev.LLBC.Outcome} {Ω' : LeanDev.LLBC.State},
      res = .done r Ω' → r ≠ .panic →
      ∀ {f : Int} (_hf : f ≥ 0) {x : LeanDev.LLBC.Var},
      Ω (.scoped ⟨f, x⟩) = none → Ω' (.scoped ⟨f, x⟩) = none := by
  induction heval with
  | zero => intro _ _ hres; cases hres
  | reorg hreorg _ ih =>
    intro r Ω' hres hr f hf x hnone
    exact ih hres hr hf (llbc_reorg_scoped_none hreorg hnone)
  | skip =>
    intro r Ω' hres _ f hf x hnone
    cases hres
    exact hnone
  | seqUnit heval₀ heval₁ ih₀ ih₁ =>
    intro r Ω' hres hr f hf x hnone
    have h1 := ih₀ rfl (by decide) hf hnone
    exact ih₁ hres hr hf h1
  | seqPropagate _ _ ih =>
    intro r Ω' hres hr f hf x hnone
    exact ih hres hr hf hnone
  | seqDiv => intro _ _ hres; cases hres
  | ifTrue hcond _ ih =>
    intro r Ω' hres hr f hf x hnone
    exact ih hres hr hf (llbc_evalOp_scoped_none hcond hnone)
  | ifFalse hcond _ ih =>
    intro r Ω' hres hr f hf x hnone
    exact ih hres hr hf (llbc_evalOp_scoped_none hcond hnone)
  | matchSum _ _ _ ih =>
    intro r Ω' hres hr f hf x hnone
    exact ih hres hr hf hnone
  | output =>
    intro r Ω' hres _ f hf x hnone
    cases hres
    exact hnone
  | assign heval_rv _ hlook _ hupd _ _ _ =>
    intro r Ω' hres _ f hf x hnone
    cases hres
    have h1 := llbc_evalRval_scoped_none heval_rv hnone
    have h2 := llbc_update_scoped_none hlook hupd h1
    have hne : ∀ u_id : LeanDev.LLBC.Unnamed, (LeanDev.LLBC.Ident.scoped ⟨f, x⟩ == LeanDev.LLBC.Ident.unnamed u_id) = false := fun _ => rfl
    rw [LeanDev.LLBC.State.set_apply, hne]
    exact h2
  | ret =>
    intro r Ω' hres _ f hf x hnone
    cases hres
    exact hnone
  | panic =>
    intro r Ω' hres hr _ _ _ _
    cases hres
    exact (hr rfl).elim
  | brk =>
    intro r Ω' hres _ f hf x hnone
    cases hres
    exact hnone
  | cont =>
    intro r Ω' hres _ f hf x hnone
    cases hres
    exact hnone
  | loopBreakInner _ ih =>
    intro r Ω' hres _ f hf x hnone
    cases hres
    exact ih rfl (by decide) hf hnone
  | loopBreakOuter _ ih =>
    intro r Ω' hres _ f hf x hnone
    cases hres
    exact ih rfl (fun h => by cases h) hf hnone
  | loopContinueInner heval₀ heval₁ ih₀ ih₁ =>
    intro r Ω' hres hr f hf x hnone
    have h1 := ih₀ rfl (by decide) hf hnone
    exact ih₁ hres hr hf h1
  | loopContinueOuter _ ih =>
    intro r Ω' hres _ f hf x hnone
    cases hres
    exact ih rfl (fun h => by cases h) hf hnone
  | loopPanic =>
    intro r Ω' hres hr _ _ _ _
    cases hres
    exact (hr rfl).elim
  | loopReturn _ ih =>
    intro r Ω' hres hr f hf x hnone
    exact ih hres hr hf hnone
  | loopDiv => intro _ _ hres; cases hres
  | callRet _ hargs hinit hbody hdrop hpop ih =>
    intro r Ω' hres _ f hf x hnone
    cases hres
    have h1 := llbc_passArgs_scoped_nonneg_none hargs hf hnone
    have hpush : ∀ (Ω_mid : LeanDev.LLBC.State), Ω_mid (.scoped ⟨f, x⟩) = none → (Ω_mid.pushFrame) (.scoped ⟨f + 1, x⟩) = none := by
      intro Ω_mid hmid
      have hshift := LeanDev.LLBC.State.shiftFrame_apply 1 Ω_mid (.scoped ⟨f + 1, x⟩)
      rw [hshift]
      have hsv : (LeanDev.LLBC.Ident.scoped ⟨f + 1, x⟩).shiftFrame (-1) = LeanDev.LLBC.Ident.scoped ⟨f, x⟩ := by
        simp [LeanDev.LLBC.Ident.shiftFrame_scoped, LeanDev.LLBC.ScopedVar.shiftFrame]
        omega
      rw [hsv]
      exact hmid
    have h2 := llbc_initVars_scoped_pos_none hinit (by omega) (hpush _ h1)
    have h3 := ih rfl (by decide) (by omega) h2
    have h4 := llbc_dropVars_scoped_none hdrop h3
    exact llbc_popReturn_scoped_none hpop hf h4
  | callPanic =>
    intro r Ω' hres hr _ _ _ _
    cases hres
    exact (hr rfl).elim
  | callDiv => intro _ _ hres; cases hres

theorem llbc_stepEvalStmt_done_nonneg_none {prog : LeanDev.LLBC.Prog} {n : Nat}
    {Ω Ω' : LeanDev.LLBC.State} {s : LeanDev.LLBC.Stmt} {r : LeanDev.LLBC.Outcome}
    (heval : LeanDev.LLBC.StepEvalStmt .llbc prog n Ω s (.done r Ω'))
    (hr : r ≠ .panic)
    {f : Int} (hf : f ≥ 0) {x : LeanDev.LLBC.Var}
    (hnone : Ω (.scoped ⟨f, x⟩) = none) :
    Ω' (.scoped ⟨f, x⟩) = none :=
  llbc_stepEvalStmt_nonneg_none heval rfl hr hf hnone

theorem hstage_of_caller_callee {φ : LeanDev.LLBC.ScopedVar → Option Var}
    (hcc : ∀ sv, sv.frame < 0 → φ sv = none) {Ω : LeanDev.LLBC.State} {y : Var} :
    ∀ z, Ω (.scoped ⟨-1, z⟩) ≠ none → φ ⟨-1, z⟩ ≠ some y := by
  intro z _ hphi
  have := hcc ⟨-1, z⟩ (by decide : (-1 : Int) < 0)
  rw [this] at hphi; cases hphi

theorem hstage_op_of_caller_callee {φ : LeanDev.LLBC.ScopedVar → Option Var}
    (hcc : ∀ sv, sv.frame < 0 → φ sv = none) {Ω : LeanDev.LLBC.State} {op : Operand} :
    ∀ z y, Ω (.scoped ⟨-1, z⟩) ≠ none → op.mentionsVar y = true → φ ⟨-1, z⟩ ≠ some y := by
  intro z y _ _ hphi
  have := hcc ⟨-1, z⟩ (by decide : (-1 : Int) < 0)
  rw [this] at hphi; cases hphi

theorem EvalOp.to_llbc_stack {k : Nat} {φ : LeanDev.LLBC.ScopedVar → Option Var} {Ω : LeanDev.LLBC.State} {S : State}
    (hrel : StackRel k φ Ω S) {op₀ : Operand} {op : Operand} {v_s : Val} {S' : State}
    (hop : op₀.renameVars (shiftVar k) = op)
    (heval : EvalOp .llbc S op v_s S')
    (hstage : ∀ z y, Ω (.scoped ⟨-1, z⟩) ≠ none → op.mentionsVar y = true → φ ⟨-1, z⟩ ≠ some y) :
    ∃ v_l Ω', v_l.isLLBC = Bool.true ∧ StackRel k φ Ω' S' ∧
      v_s = toSymbolicVal v_l ∧
      LeanDev.LLBC.EvalOp .llbc Ω (ofSymbolicOperand op₀) v_l Ω' := by
  generalize hmode : SymMode.llbc = m at heval
  induction heval generalizing k φ Ω op₀ with
  | @move S_cur S_next p_s h_s v_s' hres hlook hvalid hupd hsize =>
    subst hmode
    cases op₀ with
    | move p₀ =>
      simp only [Operand.renameVars, Operand.move.injEq] at hop
      have hstage_p : ∀ z, Ω (.scoped ⟨-1, z⟩) ≠ none → φ ⟨-1, z⟩ ≠ some p_s.rootVar := by
        intro z hnone
        have hment : (Operand.move p_s).mentionsVar p_s.rootVar = true := by simp [Operand.mentionsVar]
        exact hstage z p_s.rootVar hnone hment
      obtain ⟨h_l, hhole, hres_l⟩ := ResolvePlace.to_llbc_stack hrel hres hop hstage_p
      obtain ⟨v_l, hv_l, hlook_l, rfl⟩ := HoleRel.lookup_inv hrel hhole hlook
      have hty := ofSymbolicPlace_ty p₀
      have hty_eq : p₀.ty = p_s.ty := by rw [← Place.ty_renameVars (shiftVar k) p₀, hop]
      have h_isLLBC_bot : (LeanDev.LLBC.Val.bot (ofSymbolicTy p₀.ty)).isLLBC = Bool.true := by
        simp [LeanDev.LLBC.Val.isLLBC]
      have h_toSymb_bot : toSymbolicVal (LeanDev.LLBC.Val.bot (ofSymbolicTy p₀.ty)) = .bot p_s.ty := by
        simp [toSymbolicVal, toSymbolicTy_ofSymbolicTy, hty_eq]
      rw [← h_toSymb_bot] at hupd
      obtain ⟨Ω', hupd_l, hrel'⟩ := HoleRel.update hrel hhole h_isLLBC_bot hupd
      have hupd_l' : Ω.update h_l (.bot (ofSymbolicPlace p₀).ty) = some Ω' := by rw [hty]; exact hupd_l
      have hvalid_l : LeanDev.LLBC.Val.canMove .llbc v_l = Bool.true := by
        simpa [Val.canMove, LeanDev.LLBC.Val.canMove, toSymbolicVal_canTakeMutBor_of_isLLBC hv_l] using hvalid
      have hsize_l : v_l.sizeof = (ofSymbolicPlace p₀).ty.sizeof := by
        simpa [toSymbolicVal_sizeof_of_isLLBC hv_l, hty_eq] using hsize
      exact ⟨v_l, Ω', hv_l, hrel', rfl, .move hres_l hlook_l hvalid_l hupd_l' hsize_l⟩
    | _ => simp [Operand.renameVars] at hop
  | @copy S_cur p_s v_s v_s' hread hcopy =>
    subst hmode
    cases op₀ with
    | copy p₀ =>
      simp only [Operand.renameVars, Operand.copy.injEq] at hop
      have hstage_p : ∀ z, Ω (.scoped ⟨-1, z⟩) ≠ none → φ ⟨-1, z⟩ ≠ some p_s.rootVar := by
        intro z hnone
        have hment : (Operand.copy p_s).mentionsVar p_s.rootVar = true := by simp [Operand.mentionsVar]
        exact hstage z p_s.rootVar hnone hment
      obtain ⟨v₀, hv₀, rfl, hread_l⟩ := ReadPlace.to_llbc_stack hrel hop hread hstage_p
      obtain ⟨-, hv'_conc, hcopy_llbc⟩ := hcopy.to_llbc
      rw [ofSymbolicVal_toSymbolicVal_of_isLLBC hv₀] at hcopy_llbc
      refine ⟨ofSymbolicVal v_s', Ω, ofSymbolicVal_isLLBC v_s', hrel,
        (toSymbolicVal_ofSymbolicVal_of_isConcrete hv'_conc).symm,
        .copy hread_l hcopy_llbc⟩
    | _ => simp [Operand.renameVars] at hop
  | const l =>
    subst hmode
    cases op₀ with
    | lit l₀ =>
      simp only [Operand.renameVars, Operand.lit.injEq] at hop
      subst hop
      exact ⟨.lit (ofSymbolicLit l₀), Ω, rfl, hrel, by simp [toSymbolicVal, toSymbolicLit_ofSymbolicLit], .const (ofSymbolicLit l₀)⟩
    | _ => simp [Operand.renameVars] at hop
  | sumLeft _ ih =>
    subst hmode
    cases op₀ with
    | left op₀' τ₁' =>
      simp only [Operand.renameVars, Operand.left.injEq] at hop
      obtain ⟨hop', rfl⟩ := hop
      obtain ⟨v_l, Ω', hv_l, hrel', rfl, hop_l⟩ := ih hrel hop' hstage
      refine ⟨.left v_l (ofSymbolicTy τ₁'), Ω', by simp [LeanDev.LLBC.Val.isLLBC, hv_l], hrel', ?_, .sumLeft hop_l⟩
      simp [toSymbolicVal, toSymbolicTy_ofSymbolicTy]
    | _ => simp [Operand.renameVars] at hop
  | sumRight _ ih =>
    subst hmode
    cases op₀ with
    | right op₀' τ₀' =>
      simp only [Operand.renameVars, Operand.right.injEq] at hop
      obtain ⟨hop', rfl⟩ := hop
      obtain ⟨v_l, Ω', hv_l, hrel', rfl, hop_l⟩ := ih hrel hop' hstage
      refine ⟨.right v_l (ofSymbolicTy τ₀'), Ω', by simp [LeanDev.LLBC.Val.isLLBC, hv_l], hrel', ?_, .sumRight hop_l⟩
      simp [toSymbolicVal, toSymbolicTy_ofSymbolicTy]
    | _ => simp [Operand.renameVars] at hop
  | pair _ _ _ ih₀ ih₁ =>
    subst hmode
    cases op₀ with
    | pair op₀' op₁' =>
      simp only [Operand.renameVars, Operand.pair.injEq] at hop
      obtain ⟨hop₀', hop₁'⟩ := hop
      obtain ⟨v₀_l, Ω₁, hv₀_l, hrel₁, rfl, hop₀_l⟩ :=
        ih₀ hrel hop₀' (fun z y hnone hment => hstage z y hnone (by dsimp [Operand.mentionsVar]; rw [hment]; rfl))
      obtain ⟨v₁_l, Ω₂, hv₁_l, hrel₂, rfl, hop₁_l⟩ :=
        ih₁ hrel₁ hop₁' (fun z y hnone₁ hment => hstage z y (fun h => hnone₁ (llbc_evalOp_scoped_none hop₀_l h))
          (by dsimp [Operand.mentionsVar]; rw [hment, Bool.or_true]))
      exact ⟨.pair v₀_l v₁_l, Ω₂, by simp [LeanDev.LLBC.Val.isLLBC, hv₀_l, hv₁_l], hrel₂, rfl, .pair hop₀_l hop₁_l⟩
    | _ => simp [Operand.renameVars] at hop

theorem StackRel.sharedLoanStep_iff {k : Nat} {φ : LeanDev.LLBC.ScopedVar → Option Var} {Ω : LeanDev.LLBC.State} {S : State}
    (hrel : StackRel k φ Ω S) {v : LeanDev.LLBC.Val} (hv : v.isLLBC = Bool.true) {v_s' : Val} {ℓ : Loan} :
    SharedLoanStep S (toSymbolicVal v) v_s' ℓ ↔
      ∃ v', v'.isLLBC = Bool.true ∧ v_s' = toSymbolicVal v' ∧
        LeanDev.LLBC.SharedLoanStep Ω v v' ℓ := by
  constructor
  · rintro (⟨v'', hloan, rfl⟩ | ⟨hne, hfresh, rfl⟩)
    · cases v <;> simp [toSymbolicVal] at hloan
      rcases hloan with ⟨rfl, rfl⟩
      exact ⟨_, hv, rfl, Or.inl ⟨_, rfl, rfl⟩⟩
    · refine ⟨.loanShr ℓ v, hv, rfl, Or.inr ⟨fun ℓ₀ v'' hEq => ?_, (hrel.freshLoan_iff ℓ).mp hfresh, rfl⟩⟩
      subst hEq; exact hne ℓ₀ (toSymbolicVal v'') rfl
  · rintro ⟨v', _, rfl, (⟨v'', rfl, rfl⟩ | ⟨hne, hfresh, rfl⟩)⟩
    · exact Or.inl ⟨toSymbolicVal v'', rfl, rfl⟩
    · refine Or.inr ⟨fun ℓ₀ v'' hEq => ?_, (hrel.freshLoan_iff ℓ).mpr hfresh, rfl⟩
      cases v <;> simp [toSymbolicVal] at hEq
      rcases hEq with ⟨rfl, rfl⟩; exact hne _ _ rfl

theorem EvalRval.to_llbc_stack {k : Nat} {φ : LeanDev.LLBC.ScopedVar → Option Var} {Ω : LeanDev.LLBC.State} {S : State}
    (hrel : StackRel k φ Ω S) {rv₀ : Rval} {rv : Rval} {v_s : Val} {S' : State}
    (hrv : rv₀.renameVars (shiftVar k) = rv)
    (heval : EvalRval .llbc S rv v_s S')
    (hcaller_callee : ∀ sv, sv.frame < 0 → φ sv = none) :
    ∃ v_l Ω', v_l.isLLBC = Bool.true ∧ StackRel k φ Ω' S' ∧
      v_s = toSymbolicVal v_l ∧
      LeanDev.LLBC.EvalRval .llbc Ω (ofSymbolicRval rv₀) v_l Ω' := by
  cases heval with
  | op hop =>
    cases rv₀ with
    | op op₀ =>
      simp only [Rval.renameVars, Rval.op.injEq] at hrv
      obtain ⟨v_l, Ω', hv_l, hrel', rfl, hop_l⟩ := EvalOp.to_llbc_stack hrel hrv hop (hstage_op_of_caller_callee hcaller_callee)
      exact ⟨v_l, Ω', hv_l, hrel', rfl, .op hop_l⟩
    | _ => simp [Rval.renameVars] at hrv
  | @mutBorrow _ p_s h_s v_s' ℓ τ hres hlook hvalid hfresh hupd hsize =>
    cases rv₀ with
    | mutBorrow p₀ =>
      simp only [Rval.renameVars, Rval.mutBorrow.injEq] at hrv
      obtain ⟨h_l, hhole, hres_l⟩ := ResolvePlace.to_llbc_stack hrel hres hrv (hstage_of_caller_callee hcaller_callee)
      obtain ⟨v_llbc, hv_llbc, hlook_l, rfl⟩ := HoleRel.lookup_inv hrel hhole hlook
      have hty_eq := toSymbolicTy_ofSymbolicTy τ
      have h_isLLBC_loan : (LeanDev.LLBC.Val.loanMut ℓ (ofSymbolicTy τ)).isLLBC = Bool.true := by simp [LeanDev.LLBC.Val.isLLBC]
      have h_toSymb_loan : toSymbolicVal (LeanDev.LLBC.Val.loanMut ℓ (ofSymbolicTy τ)) = .loanMut ℓ τ := by simp [toSymbolicVal, hty_eq]
      rw [← h_toSymb_loan] at hupd
      obtain ⟨Ω', hupd_l, hrel'⟩ := HoleRel.update hrel hhole h_isLLBC_loan hupd
      have hvalid_l : v_llbc.canTakeMutBor = Bool.true := by simpa [toSymbolicVal_canTakeMutBor_of_isLLBC hv_llbc] using hvalid
      have hfresh_l := (hrel.freshLoan_iff ℓ).mp hfresh
      have hsize_l : v_llbc.sizeof = (ofSymbolicTy τ).sizeof := by simpa [toSymbolicVal_sizeof_of_isLLBC hv_llbc] using hsize
      exact ⟨.borrowMut ℓ v_llbc, Ω', hv_llbc, hrel', rfl, .mutBorrow rfl hres_l hlook_l hvalid_l hfresh_l hupd_l hsize_l⟩
    | _ => simp [Rval.renameVars] at hrv
  | @sharedBorrow _ p_s h_s v_s' v'_s ℓ hres hlook hvalid hloan hupd =>
    cases rv₀ with
    | sharedBorrow p₀ =>
      simp only [Rval.renameVars, Rval.sharedBorrow.injEq] at hrv
      obtain ⟨h_l, hhole, hres_l⟩ := ResolvePlace.to_llbc_stack hrel hres hrv (hstage_of_caller_callee hcaller_callee)
      obtain ⟨v_llbc, hv_llbc, hlook_l, rfl⟩ := HoleRel.lookup_inv hrel hhole hlook
      obtain ⟨v'_llbc, hv'_llbc, rfl, hloan_l⟩ := (hrel.sharedLoanStep_iff hv_llbc).mp hloan
      obtain ⟨Ω', hupd_l, hrel'⟩ := HoleRel.update hrel hhole hv'_llbc hupd
      have hvalid_l : v_llbc.canTakeImmBor = Bool.true := by simpa [toSymbolicVal_canTakeImmBor_of_isLLBC hv_llbc] using hvalid
      exact ⟨.borrowShr ℓ, Ω', rfl, hrel', rfl, .sharedBorrow rfl hres_l hlook_l hvalid_l hloan_l hupd_l⟩
    | _ => simp [Rval.renameVars] at hrv
  | @reservedBorrow _ p_s h_s v_s' v'_s ℓ hres hlook hvalid hloan hupd =>
    cases rv₀ with
    | reservedBorrow p₀ =>
      simp only [Rval.renameVars, Rval.reservedBorrow.injEq] at hrv
      obtain ⟨h_l, hhole, hres_l⟩ := ResolvePlace.to_llbc_stack hrel hres hrv (hstage_of_caller_callee hcaller_callee)
      obtain ⟨v_llbc, hv_llbc, hlook_l, rfl⟩ := HoleRel.lookup_inv hrel hhole hlook
      obtain ⟨v'_llbc, hv'_llbc, rfl, hloan_l⟩ := (hrel.sharedLoanStep_iff hv_llbc).mp hloan
      obtain ⟨Ω', hupd_l, hrel'⟩ := HoleRel.update hrel hhole hv'_llbc hupd
      have hvalid_l : v_llbc.canTakeImmBor = Bool.true := by simpa [toSymbolicVal_canTakeImmBor_of_isLLBC hv_llbc] using hvalid
      exact ⟨.borrowRes ℓ, Ω', rfl, hrel', rfl, .reservedBorrow rfl hres_l hlook_l hvalid_l hloan_l hupd_l⟩
    | _ => simp [Rval.renameVars] at hrv
  | unOpNeg hop =>
    cases rv₀ with
    | unop op₀ o₀ =>
      cases op₀ with
      | neg =>
        simp only [Rval.renameVars, Rval.unop.injEq] at hrv
        obtain ⟨v_l, Ω', hv_l, hrel', heq, hop_l⟩ := EvalOp.to_llbc_stack hrel hrv.2 hop (hstage_op_of_caller_callee hcaller_callee)
        have h_eq : v_l = ofSymbolicVal (toSymbolicVal v_l) := (ofSymbolicVal_toSymbolicVal_of_isLLBC hv_l).symm
        rw [← heq] at h_eq
        subst h_eq
        exact ⟨.int (-_), Ω', rfl, hrel', rfl, .unOpNeg hop_l⟩
      | not => simp [Rval.renameVars] at hrv
    | _ => simp [Rval.renameVars] at hrv
  | unOpNot hop =>
    cases rv₀ with
    | unop op₀ o₀ =>
      cases op₀ with
      | not =>
        simp only [Rval.renameVars, Rval.unop.injEq] at hrv
        obtain ⟨v_l, Ω', hv_l, hrel', heq, hop_l⟩ := EvalOp.to_llbc_stack hrel hrv.2 hop (hstage_op_of_caller_callee hcaller_callee)
        have h_eq : v_l = ofSymbolicVal (toSymbolicVal v_l) := (ofSymbolicVal_toSymbolicVal_of_isLLBC hv_l).symm
        rw [← heq] at h_eq
        subst h_eq
        exact ⟨.lit (.bool (!_)), Ω', rfl, hrel', rfl, .unOpNot hop_l⟩
      | neg => simp [Rval.renameVars] at hrv
    | _ => simp [Rval.renameVars] at hrv
  | binOpAdd hop₀ hop₁ =>
    cases rv₀ with
    | binop op₀ o₀₁ o₀₂ =>
      cases op₀ with
      | add =>
        simp only [Rval.renameVars, Rval.binop.injEq] at hrv
        obtain ⟨-, hrv₁, hrv₂⟩ := hrv
        obtain ⟨v₁_l, Ω₁, hv₁_l, hrel₁, heq₁, hop₁_l⟩ := EvalOp.to_llbc_stack hrel hrv₁ hop₀ (hstage_op_of_caller_callee hcaller_callee)
        obtain ⟨v₂_l, Ω₂, hv₂_l, hrel₂, heq₂, hop₂_l⟩ := EvalOp.to_llbc_stack hrel₁ hrv₂ hop₁ (hstage_op_of_caller_callee hcaller_callee)
        have h_eq₁ : v₁_l = ofSymbolicVal (toSymbolicVal v₁_l) := (ofSymbolicVal_toSymbolicVal_of_isLLBC hv₁_l).symm
        have h_eq₂ : v₂_l = ofSymbolicVal (toSymbolicVal v₂_l) := (ofSymbolicVal_toSymbolicVal_of_isLLBC hv₂_l).symm
        rw [← heq₁] at h_eq₁
        rw [← heq₂] at h_eq₂
        subst h_eq₁; subst h_eq₂
        exact ⟨.int (_ + _), Ω₂, rfl, hrel₂, rfl, .binOpAdd hop₁_l hop₂_l⟩
      | _ => simp [Rval.renameVars] at hrv
    | _ => simp [Rval.renameVars] at hrv
  | binOpSub hop₀ hop₁ =>
    cases rv₀ with
    | binop op₀ o₀₁ o₀₂ =>
      cases op₀ with
      | sub =>
        simp only [Rval.renameVars, Rval.binop.injEq] at hrv
        obtain ⟨-, hrv₁, hrv₂⟩ := hrv
        obtain ⟨v₁_l, Ω₁, hv₁_l, hrel₁, heq₁, hop₁_l⟩ := EvalOp.to_llbc_stack hrel hrv₁ hop₀ (hstage_op_of_caller_callee hcaller_callee)
        obtain ⟨v₂_l, Ω₂, hv₂_l, hrel₂, heq₂, hop₂_l⟩ := EvalOp.to_llbc_stack hrel₁ hrv₂ hop₁ (hstage_op_of_caller_callee hcaller_callee)
        have h_eq₁ : v₁_l = ofSymbolicVal (toSymbolicVal v₁_l) := (ofSymbolicVal_toSymbolicVal_of_isLLBC hv₁_l).symm
        have h_eq₂ : v₂_l = ofSymbolicVal (toSymbolicVal v₂_l) := (ofSymbolicVal_toSymbolicVal_of_isLLBC hv₂_l).symm
        rw [← heq₁] at h_eq₁
        rw [← heq₂] at h_eq₂
        subst h_eq₁; subst h_eq₂
        exact ⟨.int (_ - _), Ω₂, rfl, hrel₂, rfl, .binOpSub hop₁_l hop₂_l⟩
      | _ => simp [Rval.renameVars] at hrv
    | _ => simp [Rval.renameVars] at hrv
  | binOpMul hop₀ hop₁ =>
    cases rv₀ with
    | binop op₀ o₀₁ o₀₂ =>
      cases op₀ with
      | mul =>
        simp only [Rval.renameVars, Rval.binop.injEq] at hrv
        obtain ⟨-, hrv₁, hrv₂⟩ := hrv
        obtain ⟨v₁_l, Ω₁, hv₁_l, hrel₁, heq₁, hop₁_l⟩ := EvalOp.to_llbc_stack hrel hrv₁ hop₀ (hstage_op_of_caller_callee hcaller_callee)
        obtain ⟨v₂_l, Ω₂, hv₂_l, hrel₂, heq₂, hop₂_l⟩ := EvalOp.to_llbc_stack hrel₁ hrv₂ hop₁ (hstage_op_of_caller_callee hcaller_callee)
        have h_eq₁ : v₁_l = ofSymbolicVal (toSymbolicVal v₁_l) := (ofSymbolicVal_toSymbolicVal_of_isLLBC hv₁_l).symm
        have h_eq₂ : v₂_l = ofSymbolicVal (toSymbolicVal v₂_l) := (ofSymbolicVal_toSymbolicVal_of_isLLBC hv₂_l).symm
        rw [← heq₁] at h_eq₁
        rw [← heq₂] at h_eq₂
        subst h_eq₁; subst h_eq₂
        exact ⟨.int (_ * _), Ω₂, rfl, hrel₂, rfl, .binOpMul hop₁_l hop₂_l⟩
      | _ => simp [Rval.renameVars] at hrv
    | _ => simp [Rval.renameVars] at hrv
  | binOpLe hop₀ hop₁ =>
    cases rv₀ with
    | binop op₀ o₀₁ o₀₂ =>
      cases op₀ with
      | le =>
        simp only [Rval.renameVars, Rval.binop.injEq] at hrv
        obtain ⟨-, hrv₁, hrv₂⟩ := hrv
        obtain ⟨v₁_l, Ω₁, hv₁_l, hrel₁, heq₁, hop₁_l⟩ := EvalOp.to_llbc_stack hrel hrv₁ hop₀ (hstage_op_of_caller_callee hcaller_callee)
        obtain ⟨v₂_l, Ω₂, hv₂_l, hrel₂, heq₂, hop₂_l⟩ := EvalOp.to_llbc_stack hrel₁ hrv₂ hop₁ (hstage_op_of_caller_callee hcaller_callee)
        have h_eq₁ : v₁_l = ofSymbolicVal (toSymbolicVal v₁_l) := (ofSymbolicVal_toSymbolicVal_of_isLLBC hv₁_l).symm
        have h_eq₂ : v₂_l = ofSymbolicVal (toSymbolicVal v₂_l) := (ofSymbolicVal_toSymbolicVal_of_isLLBC hv₂_l).symm
        rw [← heq₁] at h_eq₁
        rw [← heq₂] at h_eq₂
        subst h_eq₁; subst h_eq₂
        exact ⟨.lit (.bool (decide (_ ≤ _))), Ω₂, rfl, hrel₂, by simp [toSymbolicVal, toSymbolicLit], .binOpLe hop₁_l hop₂_l⟩
      | _ => simp [Rval.renameVars] at hrv
    | _ => simp [Rval.renameVars] at hrv
  | binOpEq hop₀ hop₁ =>
    cases rv₀ with
    | binop op₀ o₀₁ o₀₂ =>
      cases op₀ with
      | eq =>
        simp only [Rval.renameVars, Rval.binop.injEq] at hrv
        obtain ⟨-, hrv₁, hrv₂⟩ := hrv
        obtain ⟨v₁_l, Ω₁, hv₁_l, hrel₁, heq₁, hop₁_l⟩ := EvalOp.to_llbc_stack hrel hrv₁ hop₀ (hstage_op_of_caller_callee hcaller_callee)
        obtain ⟨v₂_l, Ω₂, hv₂_l, hrel₂, heq₂, hop₂_l⟩ := EvalOp.to_llbc_stack hrel₁ hrv₂ hop₁ (hstage_op_of_caller_callee hcaller_callee)
        have h_eq₁ : v₁_l = ofSymbolicVal (toSymbolicVal v₁_l) := (ofSymbolicVal_toSymbolicVal_of_isLLBC hv₁_l).symm
        have h_eq₂ : v₂_l = ofSymbolicVal (toSymbolicVal v₂_l) := (ofSymbolicVal_toSymbolicVal_of_isLLBC hv₂_l).symm
        rw [← heq₁] at h_eq₁
        rw [← heq₂] at h_eq₂
        subst h_eq₁; subst h_eq₂
        exact ⟨.lit (.bool (decide (_ = _))), Ω₂, rfl, hrel₂, by simp [toSymbolicVal, toSymbolicLit], .binOpEq hop₁_l hop₂_l⟩
      | _ => simp [Rval.renameVars] at hrv
    | _ => simp [Rval.renameVars] at hrv
  | unOpNegSym hm | unOpNotSym hm | binOpArithSym hm | binOpCmpSym hm => simp at hm

theorem Reorg.to_llbc_stack {k : Nat} {φ : LeanDev.LLBC.ScopedVar → Option Var} {Ω : LeanDev.LLBC.State} {S S' : State}
    (hrel : StackRel k φ Ω S) (hreorg : Reorg .llbc S S') :
    ∃ Ω', StackRel k φ Ω' S' ∧ LeanDev.LLBC.Reorg .llbc Ω Ω' := by
  generalize hmode : SymMode.llbc = m at hreorg
  induction hreorg generalizing k φ Ω with
  | endMutBorrow hloan hbor hnotInBor hnotInAbs hvalid hupd₁ hupd₂ hsize =>
    subst hmode
    obtain ⟨h_loan_l, v_loan_l, hhole_loan, hv_loan_llbc, hloan_l, heq_loan⟩ := HoleRel.of_lookup hrel hloan
    cases v_loan_l <;> simp [toSymbolicVal] at heq_loan
    obtain ⟨rfl, rfl⟩ := heq_loan
    obtain ⟨h_bor_l, v_bor_l, hhole_bor, hv_bor_llbc, hbor_l, heq_bor⟩ := HoleRel.of_lookup hrel hbor
    cases v_bor_l <;> simp [toSymbolicVal] at heq_bor
    obtain ⟨rfl, rfl⟩ := heq_bor
    simp only [LeanDev.LLBC.Val.isLLBC] at hv_bor_llbc
    obtain ⟨Ω₁, hupd₁_l, hrel₁⟩ := HoleRel.update hrel hhole_bor (w := .bot) rfl hupd₁
    obtain ⟨Ω', hupd₂_l, hrel'⟩ := HoleRel.update hrel₁ hhole_loan hv_bor_llbc hupd₂
    refine ⟨Ω', hrel', .endMutBorrow (Or.inl rfl) hloan_l hbor_l ?_ ?_ hupd₁_l hupd₂_l ?_⟩
    · rwa [HoleRel.insideBorrowedValue hhole_bor]
    · simpa [toSymbolicVal_canEndMutBor_of_isLLBC hv_bor_llbc] using hvalid
    · simpa [toSymbolicVal_sizeof_of_isLLBC hv_bor_llbc] using hsize
  | endSharedReservedBorrow hlook hv hnotInBor hnotInAbs hloan hupd =>
    subst hmode
    obtain ⟨h_l, v_l, hhole, hv_llbc, hlook_l, rfl⟩ := HoleRel.of_lookup hrel hlook
    obtain ⟨h_loan_l, v_loan_l, hhole_loan, hv_loan_llbc, hloan_l, heq_loan⟩ := HoleRel.of_lookup hrel hloan
    cases v_loan_l <;> simp [toSymbolicVal] at heq_loan
    obtain ⟨rfl, rfl⟩ := heq_loan
    obtain ⟨Ω', hupd_l, hrel'⟩ := HoleRel.update hrel hhole (w := .bot) rfl hupd
    rcases hv with heq | heq
    · cases v_l <;> simp [toSymbolicVal] at heq; subst heq
      exact ⟨Ω', hrel', .endSharedReservedBorrow (Or.inl rfl) hlook_l (Or.inl rfl) (by rwa [HoleRel.insideBorrowedValue hhole]) hloan_l hupd_l⟩
    · cases v_l <;> simp [toSymbolicVal] at heq; subst heq
      exact ⟨Ω', hrel', .endSharedReservedBorrow (Or.inl rfl) hlook_l (Or.inr rfl) (by rwa [HoleRel.insideBorrowedValue hhole]) hloan_l hupd_l⟩
  | endSharedLoan hlook hnoBor hupd =>
    subst hmode
    obtain ⟨h_l, v_l, hhole, hv_llbc, hlook_l, heq_loan⟩ := HoleRel.of_lookup hrel hlook
    cases v_l <;> simp [toSymbolicVal] at heq_loan
    obtain ⟨rfl, rfl⟩ := heq_loan
    simp only [LeanDev.LLBC.Val.isLLBC] at hv_llbc
    obtain ⟨Ω', hupd_l, hrel'⟩ := HoleRel.update hrel hhole hv_llbc hupd
    have hnoBor_l : ¬ Ω.containsBorrowShrRes _ := mt (hrel.containsBorrowShrRes_iff _).mpr hnoBor
    exact ⟨Ω', hrel', .endSharedLoan (Or.inl rfl) hlook_l hnoBor_l (by simp) hupd_l⟩
  | @activateReserved _ _ _ _ _ _ _ ℓ τ v hloan hbor hloanNotAbs hborNotAbs hvalid hnotInShr hclear₁ hclear₂ hnoLoan hupd₁ hupd₂ hsize =>
    subst hmode
    obtain ⟨h_loan_l, v_loan_l, hhole_loan, hv_loan_llbc, hloan_l, heq_loan⟩ := HoleRel.of_lookup hrel hloan
    cases v_loan_l <;> simp [toSymbolicVal] at heq_loan
    obtain ⟨rfl, rfl⟩ := heq_loan
    simp only [LeanDev.LLBC.Val.isLLBC] at hv_loan_llbc
    obtain ⟨h_bor_l, v_bor_l, hhole_bor, hv_bor_llbc, hbor_l, heq_bor⟩ := HoleRel.of_lookup hrel hbor
    cases v_bor_l <;> simp [toSymbolicVal] at heq_bor
    subst heq_bor
    obtain ⟨Ω₁, hclear₁_l, hrel₁⟩ := HoleRel.update hrel hhole_bor (w := .bot) rfl hclear₁
    obtain ⟨Ω₂, hclear₂_l, hrel₂⟩ := HoleRel.update hrel₁ hhole_loan hv_loan_llbc hclear₂
    have hnoLoan_l : Ω₂.FreshLoan ℓ := (hrel₂.freshLoan_iff ℓ).mp hnoLoan
    obtain ⟨Ω₃, hupd₁_l, hrel₃⟩ := HoleRel.update hrel hhole_bor (w := .borrowMut ℓ _) (by simp [LeanDev.LLBC.Val.isLLBC, hv_loan_llbc]) hupd₁
    have hty_eq := toSymbolicTy_ofSymbolicTy τ
    have h_isLLBC_loan : (LeanDev.LLBC.Val.loanMut ℓ (ofSymbolicTy τ)).isLLBC = Bool.true := by simp [LeanDev.LLBC.Val.isLLBC]
    have h_toSymb_loan : toSymbolicVal (LeanDev.LLBC.Val.loanMut ℓ (ofSymbolicTy τ)) = .loanMut ℓ τ := by simp [toSymbolicVal, hty_eq]
    rw [← h_toSymb_loan] at hupd₂
    obtain ⟨Ω', hupd₂_l, hrel'⟩ := HoleRel.update hrel₃ hhole_loan h_isLLBC_loan hupd₂
    refine ⟨Ω', hrel', .activateReserved (Or.inl rfl) hloan_l hbor_l ?_ ?_ hclear₁_l hclear₂_l hnoLoan_l hupd₁_l hupd₂_l ?_⟩
    · simpa [toSymbolicVal_canEndMutBor_of_isLLBC hv_loan_llbc] using hvalid
    · rwa [HoleRel.insideSharedValue hhole_loan]
    · rw [← toSymbolicVal_sizeof_of_isLLBC hv_loan_llbc, ofSymbolicTy_sizeof]; exact hsize
  | expandPair hm | endAbstraction hm => subst hmode; rcases hm with h | h <;> contradiction
  | seq _ _ ih₁ ih₂ =>
    subst hmode
    obtain ⟨Ω₁, hrel₁, hr₁⟩ := ih₁ hrel
    obtain ⟨Ω₂, hrel₂, hr₂⟩ := ih₂ hrel₁
    exact ⟨Ω₂, hrel₂, .seq hr₁ hr₂⟩
  | none _ => subst hmode; exact ⟨Ω, hrel, .none Ω⟩

theorem Stmt.shiftVars_eq_skip {k : Nat} {s : Stmt} (h : s.shiftVars k = .skip) : s = .skip := by
  cases s <;> simp [Stmt.shiftVars, Stmt.renameVars] at h; rfl

theorem Stmt.shiftVars_eq_seq {k : Nat} {s : Stmt} {s₀' s₁' : Stmt} (h : s.shiftVars k = .seq s₀' s₁') :
    ∃ s₀ s₁, s = .seq s₀ s₁ ∧ s₀.shiftVars k = s₀' ∧ s₁.shiftVars k = s₁' := by
  cases s <;> simp [Stmt.shiftVars, Stmt.renameVars] at h
  exact ⟨_, _, rfl, h.1, h.2⟩

theorem Stmt.shiftVars_eq_ite {k : Nat} {s : Stmt} {c' : Operand} {s₀' s₁' : Stmt} (h : s.shiftVars k = .ite c' s₀' s₁') :
    ∃ c s₀ s₁, s = .ite c s₀ s₁ ∧ c.renameVars (shiftVar k) = c' ∧ s₀.shiftVars k = s₀' ∧ s₁.shiftVars k = s₁' := by
  cases s <;> simp [Stmt.shiftVars, Stmt.renameVars] at h
  exact ⟨_, _, _, rfl, h.1, h.2.1, h.2.2⟩

theorem Stmt.shiftVars_eq_matchSum {k : Nat} {s : Stmt} {p' : Place} {s₀' s₁' : Stmt} (h : s.shiftVars k = .matchSum p' s₀' s₁') :
    ∃ p s₀ s₁, s = .matchSum p s₀ s₁ ∧ p.renameVars (shiftVar k) = p' ∧ s₀.shiftVars k = s₀' ∧ s₁.shiftVars k = s₁' := by
  cases s <;> simp [Stmt.shiftVars, Stmt.renameVars] at h
  exact ⟨_, _, _, rfl, h.1, h.2.1, h.2.2⟩

theorem Stmt.shiftVars_eq_output {k : Nat} {s : Stmt} {p' : Place} (h : s.shiftVars k = .output p') :
    ∃ p, s = .output p ∧ p.renameVars (shiftVar k) = p' := by
  cases s <;> simp [Stmt.shiftVars, Stmt.renameVars] at h
  exact ⟨_, rfl, h⟩

theorem Stmt.shiftVars_eq_assign {k : Nat} {s : Stmt} {p' : Place} {rv' : Rval} (h : s.shiftVars k = .assign p' rv') :
    ∃ p rv, s = .assign p rv ∧ p.renameVars (shiftVar k) = p' ∧ rv.renameVars (shiftVar k) = rv' := by
  cases s <;> simp [Stmt.shiftVars, Stmt.renameVars] at h
  exact ⟨_, _, rfl, h.1, h.2⟩

theorem Stmt.shiftVars_eq_ret {k : Nat} {s : Stmt} (h : s.shiftVars k = .ret) : s = .ret := by
  cases s <;> simp [Stmt.shiftVars, Stmt.renameVars] at h; rfl

theorem Stmt.shiftVars_eq_panic {k : Nat} {s : Stmt} (h : s.shiftVars k = .panic) : s = .panic := by
  cases s <;> simp [Stmt.shiftVars, Stmt.renameVars] at h; rfl

theorem Stmt.shiftVars_eq_brk {k : Nat} {s : Stmt} {i : Nat} (h : s.shiftVars k = .brk i) : s = .brk i := by
  cases s <;> simp [Stmt.shiftVars, Stmt.renameVars] at h; subst h; rfl

theorem Stmt.shiftVars_eq_cont {k : Nat} {s : Stmt} {i : Nat} (h : s.shiftVars k = .cont i) : s = .cont i := by
  cases s <;> simp [Stmt.shiftVars, Stmt.renameVars] at h; subst h; rfl

theorem Stmt.shiftVars_eq_loop {k : Nat} {s : Stmt} {s_body' : Stmt} (h : s.shiftVars k = .loop s_body') :
    ∃ s_body, s = .loop s_body ∧ s_body.shiftVars k = s_body' := by
  cases s <;> simp [Stmt.shiftVars, Stmt.renameVars] at h
  exact ⟨_, rfl, h⟩

theorem Stmt.shiftVars_eq_call {k : Nat} {s : Stmt} {dest' : Place} {fn : FunName} {args' : List Operand}
    (h : s.shiftVars k = .call dest' fn args') :
    ∃ dest args, s = .call dest fn args ∧ dest.renameVars (shiftVar k) = dest' ∧
      args.map (Operand.renameVars (shiftVar k)) = args' := by
  cases s <;> simp [Stmt.shiftVars, Stmt.renameVars] at h
  obtain ⟨hdest, rfl, hargs⟩ := h
  exact ⟨_, _, rfl, hdest, hargs⟩

theorem InitVars.to_llbc_stack {k : Nat} {φ : LeanDev.LLBC.ScopedVar → Option Var}
    {Ω : LeanDev.LLBC.State} {S S' : State} {xs : List (Var × Ty)}
    (hrel : StackRel k φ Ω S)
    (hinit : InitVars S (xs.map (fun (x, τ) => (shiftVar k x, τ))) S')
    (hactive : ∀ x, φ ⟨0, x⟩ = some (shiftVar k x) := by intro; rfl) :
    ∃ Ω', LeanDev.LLBC.InitVars Ω (xs.map ofSymbolicVarTy) Ω' ∧ StackRel k φ Ω' S' := by
  induction xs generalizing Ω S with
  | nil =>
    simp only [List.map_nil] at hinit
    cases hinit
    exact ⟨Ω, .nil Ω, hrel⟩
  | cons x_τ xs ih =>
    obtain ⟨x, τ⟩ := x_τ
    simp only [List.map_cons] at hinit
    cases hinit with
    | cons hfresh hrest =>
      have hphi : φ ⟨0, x⟩ = some (shiftVar k x) := hactive x
      have hfresh_l : Ω (.var x) = none := by
        cases h : Ω (.var x) with
        | none => rfl
        | some v =>
          have hvar := hrel.var_eq ⟨0, x⟩ (shiftVar k x) hphi
          rw [h] at hvar
          simp only [Option.map_some] at hvar
          rw [hfresh] at hvar
          contradiction
      have hbot_llbc : (LeanDev.LLBC.Val.bot (ofSymbolicTy τ)).isLLBC = true := by simp [LeanDev.LLBC.Val.isLLBC]
      have hrel_set := StackRel.set_scoped hrel hphi (w := .bot (ofSymbolicTy τ)) hbot_llbc
      have hbot_eq : toSymbolicVal (LeanDev.LLBC.Val.bot (ofSymbolicTy τ)) = .bot τ := by
        simp [toSymbolicVal, toSymbolicTy_ofSymbolicTy]
      rw [hbot_eq] at hrel_set
      obtain ⟨Ω', hinit', hrel'⟩ := ih hrel_set hrest
      exact ⟨Ω', .cons hfresh_l hinit', hrel'⟩

theorem DropVars.to_llbc_stack {k : Nat} {φ : LeanDev.LLBC.ScopedVar → Option Var}
    {Ω : LeanDev.LLBC.State} {S S' : State} {xs : List (Var × Ty)}
    (hrel : StackRel k φ Ω S)
    (hcaller_callee : ∀ sv, sv.frame < 0 → φ sv = none)
    (hdrop : DropVars .llbc S (xs.map (fun (x, τ) => (shiftVar k x, τ))) S') :
    ∃ Ω', LeanDev.LLBC.DropVars .llbc Ω (xs.map ofSymbolicVarTy) Ω' ∧ StackRel k φ Ω' S' := by
  induction xs generalizing Ω S with
  | nil =>
    simp only [List.map_nil] at hdrop
    cases hdrop
    exact ⟨Ω, .nil Ω, hrel⟩
  | cons x_τ xs ih =>
    obtain ⟨x, τ⟩ := x_τ
    simp only [List.map_cons] at hdrop
    cases hdrop with
    | @cons _ _ _ _ _ _ _ _ u hres hlook hoverwrite hupd hfresh hrest hsize_p =>
      obtain ⟨h_l, hhole, hres_l⟩ := ResolvePlace.to_llbc_stack hrel hres (p₀ := .var x τ) rfl (hstage_of_caller_callee hcaller_callee)
      cases hres_l with
      | base hdom =>
        obtain ⟨v_p_l, hvp_llbc, hlook_l, rfl⟩ := HoleRel.lookup_inv hrel hhole hlook
        have hoverwrite_l : v_p_l.canOverwriteInAssign .llbc = true := by
          simpa [toSymbolicVal_canOverwriteInAssign_of_isLLBC hvp_llbc] using hoverwrite
        have hbot_llbc : (LeanDev.LLBC.Val.bot (ofSymbolicTy τ)).isLLBC = true := by simp [LeanDev.LLBC.Val.isLLBC]
        have hbot_sym : toSymbolicVal (.bot (ofSymbolicTy τ)) = .bot τ := by simp [toSymbolicVal, toSymbolicTy_ofSymbolicTy]
        rw [← hbot_sym] at hupd
        obtain ⟨Ω₁, hupd_l, hrel₁⟩ := HoleRel.update hrel hhole hbot_llbc hupd
        have hfresh_l : Ω₁ (.unnamed u) = none := by
          have h_unn := hrel₁.unnamed_eq u
          rw [hfresh] at h_unn
          cases h : Ω₁ (.unnamed u) with
          | none => rfl
          | some _ => rw [h] at h_unn; contradiction
        have hrel_unn := StackRel.set_unnamed hrel₁ u hvp_llbc
        cases hhole with
        | id_scoped hphi =>
          have hy := hrel.active_map x _ hphi
          subst hy
          have hrel_erase := StackRel.erase_active_var hrel_unn x hphi
          obtain ⟨Ω₂, hdrop₂, hrel₂⟩ := ih hrel_erase hrest
          refine ⟨Ω₂, .cons (.base hdom) hlook_l hoverwrite_l hupd_l hfresh_l hdrop₂ ?_, hrel₂⟩
          rw [← toSymbolicVal_sizeof_of_isLLBC hvp_llbc, ofSymbolicTy_sizeof]
          exact hsize_p

theorem PopReturn.to_llbc_stack {k k' : Nat} {φ : LeanDev.LLBC.ScopedVar → Option Var}
    {Ω : LeanDev.LLBC.State} {S S' : State} {ret_x : Var} {retTy : Ty} {dest : Place}
    (hactive_map : ∀ x y, φ ⟨0, x⟩ = some y → y = shiftVar k x)
    (hcaller_fresh : ∀ sv x, sv.frame > 0 → φ sv ≠ some (shiftVar k x))
    (hcaller_callee : ∀ sv, sv.frame < 0 → φ sv = none)
    (hcaller_inj : ∀ sv₁ sv₂ y, φ sv₁ = some y → φ sv₂ = some y → sv₁ = sv₂)
    (hrel : StackRel k' (pushFrameMap k' φ) Ω S)
    (hpop : PopReturn .llbc S (shiftVar k' ret_x) retTy (dest.renameVars (shiftVar k)) S')
    (hcallee_other_none : ∀ x, x ≠ ret_x → Ω (.scoped ⟨0, x⟩) = none) :
    ∃ Ω', LeanDev.LLBC.PopReturn .llbc Ω ret_x (ofSymbolicTy retTy) (ofSymbolicPlace dest) Ω' ∧ StackRel k φ Ω' S' := by
  cases hpop with
  | mk hmove hres hlook hoverwrite hupd hfresh hsize_p hsize_v =>
    rename_i u
    obtain ⟨v_ret_l, Ω₁, hv_isLLBC, hrel₁, rfl, hmove_l⟩ :=
      EvalOp.to_llbc_stack hrel (op₀ := .move (.var ret_x retTy)) rfl hmove
        (hstage_op_of_caller_callee (pushFrameMap_callee_none k' φ))
    have hrel_erased := StackRel.erase_active_var hrel₁ ret_x
    have hcallee_erased_l : ∀ x, (Ω₁.erase (.var ret_x)) (.scoped ⟨0, x⟩) = none := by
      intro x
      by_cases hx : x = ret_x
      · subst hx
        exact state_erase_var_scoped_none Ω₁ x
      · rw [LeanDev.LLBC.State.erase_apply]
        have hne : (LeanDev.LLBC.Ident.scoped ⟨0, x⟩ == LeanDev.LLBC.Ident.var ret_x) = false := by
          apply beq_false_of_ne
          intro h
          simp [LeanDev.LLBC.Ident.var] at h
          exact hx h
        rw [hne]
        exact llbc_evalOp_scoped_none hmove_l (hcallee_other_none x hx)
    have hrel_popped := StackRel.popFrame hactive_map hcaller_fresh hcaller_callee hcaller_inj
      hcallee_erased_l
      hrel_erased
    obtain ⟨h_l, hhole, hres_l⟩ := ResolvePlace.to_llbc_stack hrel_popped hres (p₀ := dest) rfl
      (hstage_of_caller_callee hcaller_callee)
    obtain ⟨v_p_l, hvp_llbc, hlook_l, rfl⟩ := HoleRel.lookup_inv hrel_popped hhole hlook
    have hoverwrite_l : v_p_l.canOverwriteInAssign .llbc = true := by
      simpa [toSymbolicVal_canOverwriteInAssign_of_isLLBC hvp_llbc] using hoverwrite
    obtain ⟨Ω₂, hupd_l, hrel₂⟩ := HoleRel.update hrel_popped hhole hv_isLLBC hupd
    have hfresh_l : Ω₂ (.unnamed u) = none := by
      have h_unn := hrel₂.unnamed_eq u
      rw [hfresh] at h_unn
      cases h : Ω₂ (.unnamed u) with
      | none => rfl
      | some _ => rw [h] at h_unn; contradiction
    have hrel_unn := StackRel.set_unnamed hrel₂ u hvp_llbc
    have hdest_ty : (ofSymbolicPlace dest).ty.sizeof = (dest.renameVars (shiftVar k)).ty.sizeof := by
      simp [ofSymbolicPlace_ty, ofSymbolicTy_sizeof]
    refine ⟨_, .mk hmove_l hres_l hlook_l hoverwrite_l hupd_l hfresh_l ?_ ?_, hrel_unn⟩
    · rw [← toSymbolicVal_sizeof_of_isLLBC hvp_llbc, hdest_ty]; exact hsize_p
    · rw [← toSymbolicVal_sizeof_of_isLLBC hv_isLLBC, hdest_ty]; exact hsize_v

theorem freshVarShift_fresh_var (S : State) {y : Var} (h : S (.var y) ≠ none) (x : Var) :
    y ≠ shiftVar S.freshVarShift x := by
  rintro rfl
  exact h (S.freshVarShift_fresh x)

def stageFrameMap (k' : Nat) (φ : LeanDev.LLBC.ScopedVar → Option Var) : LeanDev.LLBC.ScopedVar → Option Var
  | ⟨Int.negSucc 0, x⟩ => some (shiftVar k' x)
  | sv => φ sv

theorem StackRel.to_stage {k k' : Nat} {φ : LeanDev.LLBC.ScopedVar → Option Var}
    {Ω : LeanDev.LLBC.State} {S : State}
    (hrel : StackRel k φ Ω S)
    (hcallee_none : ∀ x, S (.var (shiftVar k' x)) = none)
    (hcaller_callee : ∀ sv, sv.frame < 0 → φ sv = none)
    (hfresh_k' : ∀ sv y, φ sv = some y → (∀ x, y ≠ shiftVar k' x)) :
    StackRel k (stageFrameMap k' φ) Ω S := by
  refine ⟨hrel.abs_empty,
    hrel.is_llbc,
    fun x => hrel.active_frame x,
    hrel.active_map,
    fun sv x hgt hphi => by
      have : stageFrameMap k' φ sv = φ sv := by
        rcases sv with ⟨f, z⟩
        cases f with
        | ofNat n => rfl
        | negSucc n => exfalso; change (Int.negSucc n : Int) > 0 at hgt; contradiction
      rw [this] at hphi
      exact hrel.caller_fresh sv x hgt hphi,
    fun sv hlt hnone => ?_,
    fun sv hlt => ?_,
    fun sv hgt hnone => ?_,
    fun sv₁ sv₂ y h₁ h₂ => ?_,
    fun u => hrel.unnamed_eq u,
    fun sv y hphi => ?_,
    fun y hnone => ?_⟩
  · rcases sv with ⟨f, x⟩
    cases f with
    | ofNat n => contradiction
    | negSucc n =>
      cases n with
      | zero => change some (shiftVar k' x) = none at hnone; cases hnone
      | succ n =>
        change φ ⟨Int.negSucc (n + 1), x⟩ = none at hnone
        have hlt' : (Int.negSucc (n + 1) : Int) < 0 := by simp
        exact hrel.callee_none ⟨Int.negSucc (n + 1), x⟩ hlt' hnone
  · rcases sv with ⟨f, x⟩
    cases f with
    | ofNat n => exfalso; change (n : Int) < -1 at hlt; contradiction
    | negSucc n =>
      cases n with
      | zero => exfalso; change (-1 : Int) < -1 at hlt; contradiction
      | succ n =>
        change φ ⟨Int.negSucc (n + 1), x⟩ = none
        exact hrel.stage_none ⟨Int.negSucc (n + 1), x⟩ hlt
  · rcases sv with ⟨f, x⟩
    cases f with
    | ofNat n =>
      change φ ⟨Int.ofNat n, x⟩ = none at hnone
      exact hrel.caller_none ⟨Int.ofNat n, x⟩ hgt hnone
    | negSucc n => contradiction
  · rcases sv₁ with ⟨f₁, x₁⟩
    rcases sv₂ with ⟨f₂, x₂⟩
    cases f₁ with
    | ofNat n₁ =>
      change φ ⟨Int.ofNat n₁, x₁⟩ = some y at h₁
      cases f₂ with
      | ofNat n₂ =>
        change φ ⟨Int.ofNat n₂, x₂⟩ = some y at h₂
        exact hrel.injective ⟨Int.ofNat n₁, x₁⟩ ⟨Int.ofNat n₂, x₂⟩ y h₁ h₂
      | negSucc n₂ =>
        cases n₂ with
        | zero =>
          change some (shiftVar k' x₂) = some y at h₂; cases h₂
          exfalso; exact hfresh_k' ⟨Int.ofNat n₁, x₁⟩ (shiftVar k' x₂) h₁ x₂ rfl
        | succ n₂ =>
          change φ ⟨Int.negSucc (n₂ + 1), x₂⟩ = some y at h₂
          have := hcaller_callee ⟨Int.negSucc (n₂ + 1), x₂⟩ (by simp)
          rw [this] at h₂; cases h₂
    | negSucc n₁ =>
      cases n₁ with
      | zero =>
        change some (shiftVar k' x₁) = some y at h₁; cases h₁
        cases f₂ with
        | ofNat n₂ =>
          change φ ⟨Int.ofNat n₂, x₂⟩ = some (shiftVar k' x₁) at h₂
          exfalso; exact hfresh_k' ⟨Int.ofNat n₂, x₂⟩ (shiftVar k' x₁) h₂ x₁ rfl
        | negSucc n₂ =>
          cases n₂ with
          | zero =>
            change some (shiftVar k' x₂) = some (shiftVar k' x₁) at h₂
            have := (shiftVar_inj k').mp (Option.some.inj h₂); subst this; rfl
          | succ n₂ =>
            change φ ⟨Int.negSucc (n₂ + 1), x₂⟩ = some (shiftVar k' x₁) at h₂
            have := hcaller_callee ⟨Int.negSucc (n₂ + 1), x₂⟩ (by simp)
            rw [this] at h₂; cases h₂
      | succ n₁ =>
        change φ ⟨Int.negSucc (n₁ + 1), x₁⟩ = some y at h₁
        have := hcaller_callee ⟨Int.negSucc (n₁ + 1), x₁⟩ (by simp)
        rw [this] at h₁; cases h₁
  · rcases sv with ⟨f, x⟩
    cases f with
    | ofNat n =>
      change φ ⟨Int.ofNat n, x⟩ = some y at hphi
      exact hrel.var_eq ⟨Int.ofNat n, x⟩ y hphi
    | negSucc n =>
      cases n with
      | zero =>
        change some (shiftVar k' x) = some y at hphi; cases hphi
        rw [hcallee_none x]
        have hnone := hcaller_callee ⟨Int.negSucc 0, x⟩ (by simp)
        have h_none_omega := hrel.callee_none ⟨Int.negSucc 0, x⟩ (by simp) hnone
        rw [h_none_omega]
        rfl
      | succ n =>
        change φ ⟨Int.negSucc (n + 1), x⟩ = some y at hphi
        have := hcaller_callee ⟨Int.negSucc (n + 1), x⟩ (by simp)
        rw [this] at hphi; cases hphi
  · by_cases hcallee : ∃ x, y = shiftVar k' x
    · obtain ⟨x, rfl⟩ := hcallee
      have hsome : stageFrameMap k' φ ⟨-1, x⟩ = some (shiftVar k' x) := rfl
      exact False.elim (hnone ⟨-1, x⟩ hsome)
    · apply hrel.var_none y
      intro sv hphi
      apply hnone sv
      rcases sv with ⟨f, x⟩
      cases f with
      | ofNat n => exact hphi
      | negSucc n =>
        cases n with
        | zero =>
          have := hcaller_callee ⟨Int.negSucc 0, x⟩ (by simp)
          rw [this] at hphi; cases hphi
        | succ n =>
          have := hcaller_callee ⟨Int.negSucc (n + 1), x⟩ (by simp)
          rw [this] at hphi; cases hphi

theorem StackRel.pushFrame_stage {k k' : Nat} {φ : LeanDev.LLBC.ScopedVar → Option Var}
    {Ω : LeanDev.LLBC.State} {S : State}
    (hrel : StackRel k (stageFrameMap k' φ) Ω S)
    (_hcaller_callee : ∀ sv, sv.frame < 0 → φ sv = none) :
    StackRel k' (pushFrameMap k' φ) Ω.pushFrame S := by
  have hpop_scoped : ∀ f x, Ω.pushFrame (.scoped ⟨f, x⟩) = Ω (.scoped ⟨f - 1, x⟩) := by
    intro f x; change (Ω.shiftFrame 1) (.scoped ⟨f, x⟩) = _; rw [LeanDev.LLBC.State.shiftFrame_apply]; rfl
  have hpop_unnamed : ∀ u, Ω.pushFrame (.unnamed u) = Ω (.unnamed u) := by
    intro u; change (Ω.shiftFrame 1) (.unnamed u) = _; rw [LeanDev.LLBC.State.shiftFrame_apply]; rfl
  refine ⟨hrel.abs_empty,
    hrel.is_llbc.shiftFrame 1,
    fun x _ => rfl,
    fun x y h => by cases h; rfl,
    fun sv x hgt hphi => ?_,
    fun sv hlt hnone => ?_,
    fun sv hlt => ?_,
    fun sv hgt hnone => ?_,
    fun sv₁ sv₂ y h₁ h₂ => ?_,
    fun u => by rw [hpop_unnamed, hrel.unnamed_eq u],
    fun sv y hphi => ?_,
    fun y hnone => ?_⟩
  · rcases sv with ⟨f, z⟩
    cases f with
    | ofNat n =>
      cases n with
      | zero => exfalso; change (0 : Int) > 0 at hgt; contradiction
      | succ n =>
        have h₁ : stageFrameMap k' φ ⟨Int.ofNat n, z⟩ = some (shiftVar k' x) := hphi
        have h₂ : stageFrameMap k' φ ⟨-1, x⟩ = some (shiftVar k' x) := rfl
        have := hrel.injective ⟨Int.ofNat n, z⟩ ⟨-1, x⟩ (shiftVar k' x) h₁ h₂
        cases this
    | negSucc n => exfalso; change (Int.negSucc n : Int) > 0 at hgt; contradiction
  · rcases sv with ⟨f, x⟩
    cases f with
    | ofNat n => contradiction
    | negSucc n =>
      rw [hpop_scoped]
      have hlt' : (Int.negSucc n : Int) - 1 < 0 := by simp
      have hlt_stage : (Int.negSucc n : Int) - 1 < -1 := by change -(n + 1 : Int) - 1 < -1; omega
      have hnone' : stageFrameMap k' φ ⟨Int.negSucc n - 1, x⟩ = none :=
        hrel.stage_none ⟨Int.negSucc n - 1, x⟩ hlt_stage
      exact hrel.callee_none ⟨Int.negSucc n - 1, x⟩ hlt' hnone'
  · rcases sv with ⟨f, x⟩
    cases f with
    | ofNat n => exfalso; change (n : Int) < -1 at hlt; contradiction
    | negSucc n => rfl
  · rcases sv with ⟨f, x⟩
    rw [hpop_scoped]
    cases f with
    | ofNat n =>
      cases n with
      | zero => contradiction
      | succ n =>
        have h_push : pushFrameMap k' φ ⟨Int.ofNat (n + 1), x⟩ = φ ⟨Int.ofNat n, x⟩ := rfl
        rw [h_push] at hnone
        cases n with
        | zero =>
          have h_eq : (Int.ofNat 1 - 1 : Int) = 0 := rfl
          rw [h_eq]
          by_cases h0 : Ω (.scoped ⟨0, x⟩) = none
          · exact h0
          · have h_active := hrel.active_frame x h0
            change stageFrameMap k' φ ⟨0, x⟩ = some _ at h_active
            change φ ⟨0, x⟩ = none at hnone
            have : stageFrameMap k' φ ⟨0, x⟩ = φ ⟨0, x⟩ := rfl
            rw [this] at h_active
            rw [h_active] at hnone
            cases hnone
        | succ n =>
          have h_eq : (Int.ofNat (n + 1 + 1) - 1 : Int) = Int.ofNat (n + 1) := by
            change (n + 1 + 1 : Int) - 1 = (n + 1 : Int); omega
          rw [h_eq]
          have h_stage : stageFrameMap k' φ ⟨Int.ofNat (n + 1), x⟩ = none := hnone
          exact hrel.caller_none ⟨Int.ofNat (n + 1), x⟩ (by change (n + 1 : Int) ≥ 0; omega) h_stage
    | negSucc n => contradiction
  · rcases sv₁ with ⟨f₁, x₁⟩
    rcases sv₂ with ⟨f₂, x₂⟩
    cases f₁ with
    | ofNat n₁ =>
      cases n₁ with
      | zero =>
        change some (shiftVar k' x₁) = some y at h₁; cases h₁
        cases f₂ with
        | ofNat n₂ =>
          cases n₂ with
          | zero =>
            have h_inj : shiftVar k' x₂ = shiftVar k' x₁ := Option.some.inj h₂
            have h_x : x₂ = x₁ := (shiftVar_inj k').mp h_inj
            subst h_x; rfl
          | succ n₂ =>
            change φ ⟨Int.ofNat n₂, x₂⟩ = some (shiftVar k' x₁) at h₂
            have h₁' : stageFrameMap k' φ ⟨-1, x₁⟩ = some (shiftVar k' x₁) := rfl
            have h₂' : stageFrameMap k' φ ⟨Int.ofNat n₂, x₂⟩ = some (shiftVar k' x₁) := h₂
            have := hrel.injective ⟨-1, x₁⟩ ⟨Int.ofNat n₂, x₂⟩ (shiftVar k' x₁) h₁' h₂'
            cases this
        | negSucc n₂ => cases h₂
      | succ n₁ =>
        change φ ⟨Int.ofNat n₁, x₁⟩ = some y at h₁
        cases f₂ with
        | ofNat n₂ =>
          cases n₂ with
          | zero =>
            change some (shiftVar k' x₂) = some y at h₂; cases h₂
            have h₁' : stageFrameMap k' φ ⟨Int.ofNat n₁, x₁⟩ = some (shiftVar k' x₂) := h₁
            have h₂' : stageFrameMap k' φ ⟨-1, x₂⟩ = some (shiftVar k' x₂) := rfl
            have := hrel.injective ⟨Int.ofNat n₁, x₁⟩ ⟨-1, x₂⟩ (shiftVar k' x₂) h₁' h₂'
            cases this
          | succ n₂ =>
            change φ ⟨Int.ofNat n₂, x₂⟩ = some y at h₂
            have h₁' : stageFrameMap k' φ ⟨Int.ofNat n₁, x₁⟩ = some y := h₁
            have h₂' : stageFrameMap k' φ ⟨Int.ofNat n₂, x₂⟩ = some y := h₂
            have := hrel.injective ⟨Int.ofNat n₁, x₁⟩ ⟨Int.ofNat n₂, x₂⟩ y h₁' h₂'
            cases this; rfl
        | negSucc n₂ => cases h₂
    | negSucc n₁ => cases h₁
  · rcases sv with ⟨f, x⟩
    rw [hpop_scoped]
    cases f with
    | ofNat n =>
      cases n with
      | zero =>
        change some (shiftVar k' x) = some y at hphi; cases hphi
        have h_eq : (Int.ofNat 0 - 1 : Int) = -1 := rfl
        rw [h_eq]
        have hstage : stageFrameMap k' φ ⟨-1, x⟩ = some (shiftVar k' x) := rfl
        exact hrel.var_eq ⟨-1, x⟩ (shiftVar k' x) hstage
      | succ n =>
        change φ ⟨Int.ofNat n, x⟩ = some y at hphi
        have h_eq : (Int.ofNat (n + 1) - 1 : Int) = Int.ofNat n := by
          change (n + 1 : Int) - 1 = (n : Int); omega
        rw [h_eq]
        have hstage : stageFrameMap k' φ ⟨Int.ofNat n, x⟩ = some y := hphi
        exact hrel.var_eq ⟨Int.ofNat n, x⟩ y hstage
    | negSucc n => cases hphi
  · apply hrel.var_none y
    intro sv
    rcases sv with ⟨f, x⟩
    cases f with
    | ofNat n =>
      have h_push : pushFrameMap k' φ ⟨Int.ofNat (n + 1), x⟩ = stageFrameMap k' φ ⟨Int.ofNat n, x⟩ := rfl
      intro h_eq; rw [h_eq] at h_push; exact hnone ⟨Int.ofNat (n + 1), x⟩ h_push
    | negSucc n =>
      cases n with
      | zero =>
        have h_push : pushFrameMap k' φ ⟨0, x⟩ = stageFrameMap k' φ ⟨-1, x⟩ := rfl
        intro h_eq
        change stageFrameMap k' φ ⟨-1, x⟩ = some y at h_eq
        rw [← h_push] at h_eq
        exact hnone ⟨0, x⟩ h_eq
      | succ n =>
        have hlt : (Int.negSucc (n + 1) : Int) < -1 := by change -(n + 1 + 1 : Int) < -1; omega
        have := hrel.stage_none ⟨Int.negSucc (n + 1), x⟩ hlt
        intro h_eq; rw [this] at h_eq; cases h_eq

theorem PassArgs.to_llbc_stack {k k' : Nat} {φ : LeanDev.LLBC.ScopedVar → Option Var}
    {Ω : LeanDev.LLBC.State} {S S' : State} {params : List (Var × Ty)} {ops : List Operand}
    (hrel : StackRel k (stageFrameMap k' φ) Ω S)
    (hstage : ∀ z y, Ω (.scoped ⟨-1, z⟩) ≠ none →
      ∀ op' ∈ ops.map (Operand.renameVars (shiftVar k)), op'.mentionsVar y = true →
        stageFrameMap k' φ ⟨-1, z⟩ ≠ some y)
    (hargs : PassArgs .llbc S (params.map (fun (x, τ) => (shiftVar k' x, τ))) (ops.map (Operand.renameVars (shiftVar k))) S') :
    ∃ Ω', LeanDev.LLBC.PassArgs .llbc Ω (params.map ofSymbolicVarTy) (ops.map ofSymbolicOperand) Ω' ∧
      StackRel k (stageFrameMap k' φ) Ω' S' := by
  induction params generalizing Ω S ops with
  | nil =>
    cases ops with
    | nil =>
      cases hargs
      exact ⟨Ω, .nil Ω, hrel⟩
    | cons op ops =>
      cases hargs
  | cons x_τ xs ih =>
    obtain ⟨x, τ⟩ := x_τ
    simp only [List.map_cons] at hargs
    cases ops with
    | nil => cases hargs
    | cons op ops =>
      simp only [List.map_cons] at hargs
      cases hargs with
      | cons hop hfresh hrest hsize _hdisj =>
        have hstage_op : ∀ z y, Ω (.scoped ⟨-1, z⟩) ≠ none →
            (op.renameVars (shiftVar k)).mentionsVar y = true →
              stageFrameMap k' φ ⟨-1, z⟩ ≠ some y := by
          intro z y hne_z hment
          have hop_mem : op.renameVars (shiftVar k) ∈ (op :: ops).map (Operand.renameVars (shiftVar k)) := by
            simp [List.mem_cons]
          exact hstage z y hne_z (op.renameVars (shiftVar k)) hop_mem hment
        obtain ⟨v_l, Ω₁, hv_llbc, hrel₁, heq_v, hop_l⟩ :=
          EvalOp.to_llbc_stack hrel rfl hop hstage_op
        have hphi_x : stageFrameMap k' φ ⟨-1, x⟩ = some (shiftVar k' x) := rfl
        have hfresh_l : Ω₁ (.calleeVar x) = none := by
          have hvar := hrel₁.var_eq ⟨-1, x⟩ (shiftVar k' x) hphi_x
          rw [hfresh] at hvar
          cases h : Ω₁ (.calleeVar x) with
          | none => rfl
          | some _ => rw [h] at hvar; contradiction
        have hrel_set := StackRel.set_scoped hrel₁ hphi_x (w := v_l) hv_llbc
        rw [← heq_v] at hrel_set
        have hstage_rest : ∀ z y, (Ω₁.set (.calleeVar x) v_l) (.scoped ⟨-1, z⟩) ≠ none →
            ∀ op' ∈ ops.map (Operand.renameVars (shiftVar k)), op'.mentionsVar y = true →
              stageFrameMap k' φ ⟨-1, z⟩ ≠ some y := by
          intro z y hne_z op' hop'_mem hment
          by_cases hzx : z = x
          · rw [hzx]
            intro hphi_eq
            change some (shiftVar k' x) = some y at hphi_eq
            injection hphi_eq with hy
            subst hy
            have hdisj_op := _hdisj op' hop'_mem
            rw [hdisj_op] at hment
            cases hment
          · have hne_id : LeanDev.LLBC.Ident.scoped ⟨-1, z⟩ ≠ LeanDev.LLBC.Ident.calleeVar x := by
              intro h; injection h with h; injection h with _ hz; exact hzx hz
            have hne_beq : (LeanDev.LLBC.Ident.scoped ⟨-1, z⟩ == LeanDev.LLBC.Ident.calleeVar x) = false := by
              simpa using hne_id
            have hne_set : (Ω₁.set (.calleeVar x) v_l) (.scoped ⟨-1, z⟩) = Ω₁ (.scoped ⟨-1, z⟩) := by
              simp [LeanDev.LLBC.State.set_apply, hne_beq]
            rw [hne_set] at hne_z
            have hne_orig : Ω (.scoped ⟨-1, z⟩) ≠ none := by
              intro hnone
              have := llbc_evalOp_scoped_none hop_l hnone
              exact hne_z this
            have hop'_mem_full : op' ∈ (op :: ops).map (Operand.renameVars (shiftVar k)) := by
              simp [List.mem_cons, hop'_mem]
            exact hstage z y hne_orig op' hop'_mem_full hment
        obtain ⟨Ω₂, hpass₂, hrel₂⟩ := ih hrel_set hstage_rest hrest
        refine ⟨Ω₂, .cons hop_l hfresh_l hpass₂ ?_, hrel₂⟩
        rw [← toSymbolicVal_sizeof_of_isLLBC hv_llbc, ← heq_v, ofSymbolicTy_sizeof]
        exact hsize

def restrictCallerMap (Ω : LeanDev.LLBC.State) (φ : LeanDev.LLBC.ScopedVar → Option Var)
    (sv : LeanDev.LLBC.ScopedVar) : Option Var :=
  if (Ω (.scoped sv)).isSome then φ sv else none

theorem restrictCallerMap_fresh_k' {k : Nat} {φ : LeanDev.LLBC.ScopedVar → Option Var}
    {Ω : LeanDev.LLBC.State} {S : State}
    (hrel : StackRel k φ Ω S) (sv : LeanDev.LLBC.ScopedVar) (y : Var)
    (hphi : restrictCallerMap Ω φ sv = some y) (x : Var) :
    y ≠ shiftVar S.freshVarShift x := by
  dsimp [restrictCallerMap] at hphi
  split at hphi
  · rename_i hsome
    obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp hsome
    have hvar := hrel.var_eq sv y hphi
    rw [hv] at hvar
    have hsome_S : S (.var y) ≠ none := by rw [hvar]; intro; contradiction
    exact freshVarShift_fresh_var S hsome_S x
  · contradiction

theorem StackRel.restrict {k : Nat} {φ : LeanDev.LLBC.ScopedVar → Option Var}
    {Ω : LeanDev.LLBC.State} {S : State} (hrel : StackRel k φ Ω S) :
    StackRel k (restrictCallerMap Ω φ) Ω S := by
  refine ⟨hrel.abs_empty, hrel.is_llbc,
    fun x hx => by
      have hsome : (Ω (.scoped ⟨0, x⟩)).isSome := Option.isSome_iff_ne_none.mpr hx
      dsimp [restrictCallerMap]
      rw [hsome]
      exact hrel.active_frame x hx,
    fun x y h => by
      dsimp [restrictCallerMap] at h
      split at h
      · exact hrel.active_map x y h
      · contradiction,
    fun sv x hgt h => by
      dsimp [restrictCallerMap] at h
      split at h
      · exact hrel.caller_fresh sv x hgt h
      · contradiction,
    fun sv hlt hnone => by
      dsimp [restrictCallerMap] at hnone
      split at hnone
      · exact hrel.callee_none sv hlt hnone
      · rename_i h; exact Option.not_isSome_iff_eq_none.mp h,
    fun sv hlt => by
      dsimp [restrictCallerMap]
      have := hrel.stage_none sv hlt
      rw [this]
      split <;> rfl,
    fun sv hge hnone => by
      dsimp [restrictCallerMap] at hnone
      split at hnone
      · exact hrel.caller_none sv hge hnone
      · rename_i h; exact Option.not_isSome_iff_eq_none.mp h,
    fun sv₁ sv₂ y h₁ h₂ => by
      dsimp [restrictCallerMap] at h₁ h₂
      split at h₁ <;> split at h₂ <;> try contradiction
      exact hrel.injective sv₁ sv₂ y h₁ h₂,
    hrel.unnamed_eq,
    fun sv y h => by
      dsimp [restrictCallerMap] at h
      split at h
      · exact hrel.var_eq sv y h
      · contradiction,
    fun y hy => by
      by_cases hnone : S (.var y) = none
      · exact hnone
      · exfalso
        have hsome : (S (.var y)).isSome := Option.isSome_iff_ne_none.mpr hnone
        obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp hsome
        obtain ⟨sv, hphi⟩ := hrel.exists_sv_of_var_some hv
        have hvar := hrel.var_eq sv y hphi
        rw [hv] at hvar
        have h_isSome : (Ω (.scoped sv)).isSome := by
          cases h : Ω (.scoped sv) with
          | none => rw [h] at hvar; cases hvar
          | some _ => rfl
        have hres : restrictCallerMap Ω φ sv = some y := by
          dsimp [restrictCallerMap]; rw [h_isSome]; exact hphi
        exact hy sv hres⟩

theorem StackRel.unrestrict {k : Nat} {φ : LeanDev.LLBC.ScopedVar → Option Var}
    {Ω₀ : LeanDev.LLBC.State} {S₀ : State}
    (hrel₀ : StackRel k φ Ω₀ S₀)
    (hcaller_callee : ∀ sv, sv.frame < 0 → φ sv = none)
    {Ω : LeanDev.LLBC.State} {S : State}
    (hrel : StackRel k (restrictCallerMap Ω₀ φ) Ω S) :
    StackRel k φ Ω S := by
  refine ⟨hrel.abs_empty, hrel.is_llbc,
    fun x hx => by
      have hres := hrel.active_frame x hx
      dsimp [restrictCallerMap] at hres
      split at hres <;> try contradiction
      exact hres,
    hrel₀.active_map,
    hrel₀.caller_fresh,
    fun sv hlt hnone => by
      have hnone_res : restrictCallerMap Ω₀ φ sv = none := by
        dsimp [restrictCallerMap]
        have := hcaller_callee sv hlt
        rw [this]; split <;> rfl
      exact hrel.callee_none sv hlt hnone_res,
    hrel₀.stage_none,
    fun sv hge hnone => by
      have hnone_res : restrictCallerMap Ω₀ φ sv = none := by
        dsimp [restrictCallerMap]
        rw [hnone]; split <;> rfl
      exact hrel.caller_none sv hge hnone_res,
    hrel₀.injective,
    hrel.unnamed_eq,
    fun sv y hphi => by
      by_cases hsome : (Ω₀ (.scoped sv)).isSome
      · have hres : restrictCallerMap Ω₀ φ sv = some y := by
          dsimp [restrictCallerMap]; rw [hsome]; exact hphi
        exact hrel.var_eq sv y hres
      · have hnone_res : restrictCallerMap Ω₀ φ sv = none := by
          dsimp [restrictCallerMap]
          have : (Ω₀ (.scoped sv)).isSome = false := Bool.not_eq_true _ ▸ hsome
          rw [this]; rfl
        by_cases hge : sv.frame ≥ 0
        · have hΩ : Ω (.scoped sv) = none := hrel.caller_none sv hge hnone_res
          have hvar : S (.var y) = none := by
            apply hrel.var_none y
            intro sv' hphi'
            dsimp [restrictCallerMap] at hphi'
            split at hphi'
            · have := hrel₀.injective sv' sv y hphi' hphi; subst this; contradiction
            · contradiction
          rw [hvar, hΩ]; rfl
        · have hlt : sv.frame < 0 := by omega
          have := hcaller_callee sv hlt
          rw [this] at hphi; contradiction,
    fun y hy => by
      apply hrel.var_none y
      intro sv hphi'
      dsimp [restrictCallerMap] at hphi'
      split at hphi'
      · exact hy sv hphi'
      · contradiction⟩

theorem call_setup {k : Nat} {φ : LeanDev.LLBC.ScopedVar → Option Var}
    {Ω₀ : LeanDev.LLBC.State} {S₀ : State}
    (hrel : StackRel k φ Ω₀ S₀)
    (hcaller_callee : ∀ sv, sv.frame < 0 → φ sv = none)
    {fd : FunDecl} {args : List Operand} {S₁ S₂ : State}
    (hargs : PassArgs .llbc S₀ (fd.shiftVars S₀.freshVarShift).params
      (args.map (Operand.renameVars (shiftVar k))) S₁)
    (hinit : InitVars S₁ (((fd.shiftVars S₀.freshVarShift).retVar, (fd.shiftVars S₀.freshVarShift).retTy) ::
      (fd.shiftVars S₀.freshVarShift).locals) S₂) :
    ∃ (Ω₁ Ω₂ : LeanDev.LLBC.State),
      LeanDev.LLBC.PassArgs .llbc Ω₀ (ofSymbolicFunDecl fd).params (args.map ofSymbolicOperand) Ω₁ ∧
      LeanDev.LLBC.InitVars Ω₁.pushFrame (((ofSymbolicFunDecl fd).retVar, (ofSymbolicFunDecl fd).retTy) ::
        (ofSymbolicFunDecl fd).locals) Ω₂ ∧
      StackRel S₀.freshVarShift (pushFrameMap S₀.freshVarShift (restrictCallerMap Ω₀ φ)) Ω₂ S₂ := by
  have hcaller_callee_res : ∀ sv, sv.frame < 0 → restrictCallerMap Ω₀ φ sv = none := by
    intro sv hlt
    dsimp [restrictCallerMap]
    have := hcaller_callee sv hlt
    rw [this]; split <;> rfl
  have hfresh_k' := fun sv y hphi x => restrictCallerMap_fresh_k' hrel sv y hphi x
  have hshift_params : (fd.shiftVars S₀.freshVarShift).params =
      fd.params.map (fun (x, τ) => (shiftVar S₀.freshVarShift x, τ)) := by
    have h := FunDecl.shiftVars_eq_renameVars S₀.freshVarShift fd
    rw [h]; simp [FunDecl.renameVars]
  have hrel_stage := StackRel.to_stage hrel.restrict (fun x => S₀.freshVarShift_fresh x) hcaller_callee_res hfresh_k'
  rw [hshift_params] at hargs
  have hstage_init : ∀ z y, Ω₀ (.scoped ⟨-1, z⟩) ≠ none →
      ∀ op' ∈ (args.map (Operand.renameVars (shiftVar k))), op'.mentionsVar y = true →
        stageFrameMap S₀.freshVarShift (restrictCallerMap Ω₀ φ) ⟨-1, z⟩ ≠ some y := by
    intro z y hne_z op' _ _
    exfalso
    have hnone_z := hrel.callee_none ⟨-1, z⟩ (by decide : (-1 : Int) < 0)
      (hcaller_callee ⟨-1, z⟩ (by decide : (-1 : Int) < 0))
    exact hne_z hnone_z
  obtain ⟨Ω₁, hargs_l, hrel₁_stage⟩ := PassArgs.to_llbc_stack hrel_stage hstage_init hargs
  have hrel₁ := StackRel.pushFrame_stage hrel₁_stage hcaller_callee_res
  have hshift_fd : fd.shiftVars S₀.freshVarShift = fd.renameVars (shiftVar S₀.freshVarShift) :=
    FunDecl.shiftVars_eq_renameVars S₀.freshVarShift fd
  have hlocals : (((fd.shiftVars S₀.freshVarShift).retVar, (fd.shiftVars S₀.freshVarShift).retTy) :: (fd.shiftVars S₀.freshVarShift).locals) =
      (((fd.retVar, fd.retTy) :: fd.locals)).map (fun (x, τ) => (shiftVar S₀.freshVarShift x, τ)) := by
    rw [hshift_fd]
    simp [FunDecl.renameVars]
  rw [hlocals] at hinit
  obtain ⟨Ω₂, hinit_l, hrel₂⟩ := InitVars.to_llbc_stack hrel₁ hinit
  have hlocals_llbc : ((fd.retVar, fd.retTy) :: fd.locals).map ofSymbolicVarTy =
      (((ofSymbolicFunDecl fd).retVar, (ofSymbolicFunDecl fd).retTy) :: (ofSymbolicFunDecl fd).locals) := by
    simp [ofSymbolicFunDecl, ofSymbolicVarTy]
  rw [hlocals_llbc] at hinit_l
  have hparams_llbc : fd.params.map ofSymbolicVarTy = (ofSymbolicFunDecl fd).params := by
    simp [ofSymbolicFunDecl]
  rw [hparams_llbc] at hargs_l
  exact ⟨Ω₁, Ω₂, hargs_l, hinit_l, hrel₂⟩

theorem call_teardown {k : Nat} {φ : LeanDev.LLBC.ScopedVar → Option Var}
    {Ω₀ : LeanDev.LLBC.State} {S₀ : State}
    (hrel : StackRel k φ Ω₀ S₀)
    (hcaller_callee : ∀ sv, sv.frame < 0 → φ sv = none)
    {fd : FunDecl} {dest : Place} {S₃ S₄ S₅ : State} {Ω₃ : LeanDev.LLBC.State}
    (hrel₃ : StackRel (S₀.freshVarShift) (pushFrameMap S₀.freshVarShift (restrictCallerMap Ω₀ φ)) Ω₃ S₃)
    (hdrop : DropVars .llbc S₃ ((fd.shiftVars S₀.freshVarShift).params ++ (fd.shiftVars S₀.freshVarShift).locals) S₄)
    (hpop : PopReturn .llbc S₄ (fd.shiftVars S₀.freshVarShift).retVar (fd.shiftVars S₀.freshVarShift).retTy
      (dest.renameVars (shiftVar k)) S₅)
    (hcallee_other_none : ∀ x, x ≠ (ofSymbolicFunDecl fd).retVar →
      x ∉ ((ofSymbolicFunDecl fd).params ++ (ofSymbolicFunDecl fd).locals).map Prod.fst →
      Ω₃ (.scoped ⟨0, x⟩) = none) :
    ∃ (Ω₄ Ω₅ : LeanDev.LLBC.State),
      LeanDev.LLBC.DropVars .llbc Ω₃ ((ofSymbolicFunDecl fd).params ++ (ofSymbolicFunDecl fd).locals) Ω₄ ∧
      LeanDev.LLBC.PopReturn .llbc Ω₄ (ofSymbolicFunDecl fd).retVar (ofSymbolicFunDecl fd).retTy (ofSymbolicPlace dest) Ω₅ ∧
      StackRel k φ Ω₅ S₅ := by
  have hshift_fd : fd.shiftVars S₀.freshVarShift = fd.renameVars (shiftVar S₀.freshVarShift) :=
    FunDecl.shiftVars_eq_renameVars S₀.freshVarShift fd
  have hparams_locals : ((fd.shiftVars S₀.freshVarShift).params ++ (fd.shiftVars S₀.freshVarShift).locals) =
      (fd.params ++ fd.locals).map (fun (x, τ) => (shiftVar S₀.freshVarShift x, τ)) := by
    rw [hshift_fd]
    simp [FunDecl.renameVars, List.map_append]
  rw [hparams_locals] at hdrop
  obtain ⟨Ω₄, hdrop_l, hrel₄⟩ := DropVars.to_llbc_stack hrel₃
    (pushFrameMap_callee_none S₀.freshVarShift (restrictCallerMap Ω₀ φ)) hdrop
  have hparams_locals_llbc : (fd.params ++ fd.locals).map ofSymbolicVarTy =
      ((ofSymbolicFunDecl fd).params ++ (ofSymbolicFunDecl fd).locals) := by
    simp [ofSymbolicFunDecl, List.map_append]
  rw [hparams_locals_llbc] at hdrop_l
  have hpop' : PopReturn .llbc S₄ (shiftVar S₀.freshVarShift fd.retVar) fd.retTy
      (dest.renameVars (shiftVar k)) S₅ := by
    rw [hshift_fd] at hpop
    exact hpop
  have hcaller_callee_res : ∀ sv, sv.frame < 0 → restrictCallerMap Ω₀ φ sv = none := by
    intro sv hlt
    dsimp [restrictCallerMap]
    have := hcaller_callee sv hlt
    rw [this]; split <;> rfl
  have hrel_res := hrel.restrict
  have hcaller_other_none_4 : ∀ x, x ≠ (ofSymbolicFunDecl fd).retVar → Ω₄ (.scoped ⟨0, x⟩) = none := by
    intro x hx_ret
    by_cases hmem : x ∈ ((ofSymbolicFunDecl fd).params ++ (ofSymbolicFunDecl fd).locals).map Prod.fst
    · exact llbc_dropVars_scoped_mem_none hdrop_l hmem
    · exact llbc_dropVars_scoped_none hdrop_l (hcallee_other_none x hx_ret hmem)
  obtain ⟨Ω₅, hpop_l, hrel₅_res⟩ := PopReturn.to_llbc_stack
    hrel_res.active_map hrel_res.caller_fresh hcaller_callee_res hrel_res.injective
    hrel₄ hpop' hcaller_other_none_4
  have hrel₅ := StackRel.unrestrict hrel hcaller_callee hrel₅_res
  exact ⟨Ω₄, Ω₅, hdrop_l, hpop_l, hrel₅⟩

theorem StepEvalStmt.to_llbc_stack {prog : Prog} {n : Nat} {S : State} {s : Stmt} {res_s : StepResult}
    (heval : StepEvalStmt .llbc prog n S s res_s)
    {k : Nat} {φ : LeanDev.LLBC.ScopedVar → Option Var} {Ω : LeanDev.LLBC.State} {s₀ : Stmt}
    (hrel : StackRel k φ Ω S)
    (hcaller_callee : ∀ sv, sv.frame < 0 → φ sv = none)
    (hs : s = s₀.renameVars (shiftVar k)) :
    ∃ res, SimResult k φ res_s res ∧
      LeanDev.LLBC.StepEvalStmt .llbc (ofSymbolicProg prog) n Ω (ofSymbolicStmt s₀) res := by
  induction heval generalizing k φ Ω s₀ with
  | zero _ _ => exact ⟨.div, .div, .zero Ω (ofSymbolicStmt s₀)⟩
  | reorg hreorg _ ih =>
    obtain ⟨Ω₁, hrel₁, hreorg_l⟩ := Reorg.to_llbc_stack hrel hreorg
    obtain ⟨res, hsim, heval_l⟩ := ih hrel₁ hcaller_callee hs
    exact ⟨res, hsim, .reorg hreorg_l heval_l⟩
  | skip step_n _ =>
    cases s₀ <;> simp [Stmt.renameVars] at hs
    exact ⟨.done .unit Ω, .done (by decide) hrel, .skip step_n Ω⟩
  | seqUnit _ _ ih₀ ih₁ =>
    cases s₀ <;> simp [Stmt.renameVars] at hs
    obtain ⟨res₀, hsim₀, heval₀_l⟩ := ih₀ hrel hcaller_callee hs.1
    cases hsim₀ with
    | done _ hrel₁ =>
      obtain ⟨res₁, hsim₁, heval₁_l⟩ := ih₁ hrel₁ hcaller_callee hs.2
      exact ⟨res₁, hsim₁, .seqUnit heval₀_l heval₁_l⟩
  | seqPropagate hr _ ih₀ =>
    cases s₀ <;> simp [Stmt.renameVars] at hs
    obtain ⟨res₀, hsim₀, heval₀_l⟩ := ih₀ hrel hcaller_callee hs.1
    cases hsim₀ with
    | panic hΩ' =>
      exact ⟨.done .panic _, .panic hΩ', .seqPropagate (by decide) heval₀_l⟩
    | done hr_np hrel₁ =>
      refine ⟨.done _ _, .done hr_np hrel₁, .seqPropagate (fun h => ?_) heval₀_l⟩
      cases ‹Outcome› <;> simp [ofSymbolicOutcome] at h <;> try contradiction
  | seqDiv _ ih₀ =>
    cases s₀ <;> simp [Stmt.renameVars] at hs
    obtain ⟨res₀, hsim₀, heval₀_l⟩ := ih₀ hrel hcaller_callee hs.1
    cases hsim₀
    exact ⟨.div, .div, .seqDiv heval₀_l⟩
  | ifTrue hcond _ ih =>
    cases s₀ <;> simp [Stmt.renameVars] at hs
    obtain ⟨v_l, Ω', hv_l, hrel', hval_eq, hop_l⟩ :=
      EvalOp.to_llbc_stack hrel hs.1.symm hcond (hstage_op_of_caller_callee hcaller_callee)
    have hv_true : v_l = .true := by
      cases v_l with
      | lit l => cases l with | bool b => cases b <;> (try simp [toSymbolicVal, toSymbolicLit] at hval_eq) <;> (try rfl) | _ => simp [toSymbolicVal, toSymbolicLit] at hval_eq
      | _ => simp [toSymbolicVal] at hval_eq
    subst hv_true
    obtain ⟨res, hsim, heval_l⟩ := ih hrel' hcaller_callee hs.2.1
    exact ⟨res, hsim, .ifTrue hop_l heval_l⟩
  | ifFalse hcond _ ih =>
    cases s₀ <;> simp [Stmt.renameVars] at hs
    obtain ⟨v_l, Ω', hv_l, hrel', hval_eq, hop_l⟩ :=
      EvalOp.to_llbc_stack hrel hs.1.symm hcond (hstage_op_of_caller_callee hcaller_callee)
    have hv_false : v_l = .false := by
      cases v_l with
      | lit l => cases l with | bool b => cases b <;> (try simp [toSymbolicVal, toSymbolicLit] at hval_eq) <;> (try rfl) | _ => simp [toSymbolicVal, toSymbolicLit] at hval_eq
      | _ => simp [toSymbolicVal] at hval_eq
    subst hv_false
    obtain ⟨res, hsim, heval_l⟩ := ih hrel' hcaller_callee hs.2.2
    exact ⟨res, hsim, .ifFalse hop_l heval_l⟩
  | matchSum hread hbranch _ ih =>
    cases s₀ <;> simp [Stmt.renameVars] at hs
    obtain ⟨v₀, hv₀, rfl, hread_l⟩ :=
      ReadPlace.to_llbc_stack hrel hs.1.symm hread (hstage_of_caller_callee hcaller_callee)
    rcases hbranch with ⟨v', τ₁, hstrip, rfl⟩ | ⟨v', τ₀, hstrip, rfl⟩
    · obtain ⟨res, hsim, heval_l⟩ := ih hrel hcaller_callee hs.2.1
      rw [toSymbolicVal_stripLoans_of_isLLBC hv₀] at hstrip
      cases hstrip_eq : v₀.stripLoansAndLocs <;> rw [hstrip_eq] at hstrip <;> simp [toSymbolicVal] at hstrip
      exact ⟨res, hsim, .matchSum hread_l (Or.inl ⟨_, _, hstrip_eq, rfl⟩) heval_l⟩
    · obtain ⟨res, hsim, heval_l⟩ := ih hrel hcaller_callee hs.2.2
      rw [toSymbolicVal_stripLoans_of_isLLBC hv₀] at hstrip
      cases hstrip_eq : v₀.stripLoansAndLocs <;> rw [hstrip_eq] at hstrip <;> simp [toSymbolicVal] at hstrip
      exact ⟨res, hsim, .matchSum hread_l (Or.inr ⟨_, _, hstrip_eq, rfl⟩) heval_l⟩
  | output hread hcopy =>
    cases s₀ <;> simp [Stmt.renameVars] at hs
    obtain ⟨v₀, hv₀, rfl, hread_l⟩ :=
      ReadPlace.to_llbc_stack hrel hs.symm hread (hstage_of_caller_callee hcaller_callee)
    obtain ⟨_, _, hcopy_l⟩ := hcopy.to_llbc
    rw [ofSymbolicVal_toSymbolicVal_of_isLLBC hv₀] at hcopy_l
    exact ⟨.done .unit Ω, .done (by decide) hrel, .output hread_l hcopy_l⟩
  | @assign _ _ S' S'' p rv h v v_p u hrv hres hlook hoverwrite hupd hfresh hsize_p hsize_v =>
    cases s₀ with
    | assign p₀ rv₀ =>
      simp [Stmt.renameVars] at hs
      obtain ⟨v_l, Ω', hv_l, hrel', rfl, hrv_l⟩ :=
        EvalRval.to_llbc_stack hrel hs.2.symm hrv hcaller_callee
      obtain ⟨h_l, hhole, hres_l⟩ :=
        ResolvePlace.to_llbc_stack hrel' hres hs.1.symm (hstage_of_caller_callee hcaller_callee)
      obtain ⟨v_p_l, hvp_llbc, hlook_l, rfl⟩ := HoleRel.lookup_inv hrel' hhole hlook
      have hoverwrite_l : v_p_l.canOverwriteInAssign .llbc = true := by
        simpa [toSymbolicVal_canOverwriteInAssign_of_isLLBC hvp_llbc] using hoverwrite
      obtain ⟨Ω'', hupd_l, hrel''⟩ := HoleRel.update hrel' hhole hv_l hupd
      have hfresh_l : Ω'' (.unnamed u) = none := by
        have h_unn := hrel''.unnamed_eq u
        rw [hfresh] at h_unn
        cases h : Ω'' (.unnamed u) with
        | none => rfl
        | some _ => rw [h] at h_unn; contradiction
      have hrel_unn := StackRel.set_unnamed hrel'' u hvp_llbc
      have hp₀_ty : (ofSymbolicPlace p₀).ty.sizeof = p.ty.sizeof := by
        rw [hs.1]
        simp [ofSymbolicPlace_ty, ofSymbolicTy_sizeof, Place.ty_renameVars]
      refine ⟨.done .unit (Ω''.set (.unnamed u) v_p_l), .done (by decide) hrel_unn,
        .assign hrv_l hres_l hlook_l hoverwrite_l hupd_l hfresh_l ?_ ?_⟩
      · rw [← toSymbolicVal_sizeof_of_isLLBC hvp_llbc, hp₀_ty]; exact hsize_p
      · rw [← toSymbolicVal_sizeof_of_isLLBC hv_l, hp₀_ty]; exact hsize_v
    | _ => simp [Stmt.renameVars] at hs
  | ret step_n _ => cases s₀ <;> simp [Stmt.renameVars] at hs; exact ⟨.done .ret Ω, .done (by decide) hrel, .ret step_n Ω⟩
  | panic step_n _ => cases s₀ <;> simp [Stmt.renameVars] at hs; exact ⟨.done .panic Ω, .panic hrel.is_llbc, .panic step_n Ω⟩
  | brk step_n _ i =>
    cases s₀ with
    | brk i₀ =>
      simp [Stmt.renameVars] at hs; subst hs
      exact ⟨.done (.brk i) Ω, .done (by rintro ⟨⟩) hrel, .brk step_n Ω i⟩
    | _ => simp [Stmt.renameVars] at hs
  | cont step_n _ i =>
    cases s₀ with
    | cont i₀ =>
      simp [Stmt.renameVars] at hs; subst hs
      exact ⟨.done (.cont i) Ω, .done (by rintro ⟨⟩) hrel, .cont step_n Ω i⟩
    | _ => simp [Stmt.renameVars] at hs
  | loopBreakInner _ ih =>
    cases s₀ <;> simp [Stmt.renameVars] at hs
    obtain ⟨res, hsim, heval_l⟩ := ih hrel hcaller_callee hs
    cases hsim with
    | done _ hrel' => exact ⟨.done .unit _, .done (by decide) hrel', .loopBreakInner heval_l⟩
  | loopBreakOuter _ ih =>
    rename_i s_inner _ _
    cases s₀ with
    | loop s₀_body =>
      simp [Stmt.renameVars] at hs
      obtain ⟨res, hsim, heval_l⟩ := ih hrel hcaller_callee hs
      cases hsim with
      | done _ hrel' => exact ⟨.done (.brk _) _, .done (by rintro ⟨⟩) hrel', .loopBreakOuter heval_l⟩
    | _ => simp [Stmt.renameVars] at hs
  | loopContinueInner _ _ ih₁ ih₂ =>
    cases s₀ with
    | loop s₀_body =>
      simp only [Stmt.renameVars, Stmt.loop.injEq] at hs
      subst hs
      obtain ⟨res₁, hsim₁, heval₁_l⟩ := ih₁ hrel hcaller_callee rfl
      cases hsim₁ with
      | done _ hrel' =>
        obtain ⟨res₂, hsim₂, heval₂_l⟩ := ih₂ (s₀ := s₀_body.loop) hrel' hcaller_callee rfl
        exact ⟨res₂, hsim₂, .loopContinueInner heval₁_l heval₂_l⟩
    | _ => simp [Stmt.renameVars] at hs
  | loopContinueOuter _ ih =>
    cases s₀ with
    | loop s₀_body =>
      simp [Stmt.renameVars] at hs
      obtain ⟨res, hsim, heval_l⟩ := ih hrel hcaller_callee hs
      cases hsim with
      | done _ hrel' => exact ⟨.done (.cont _) _, .done (by rintro ⟨⟩) hrel', .loopContinueOuter heval_l⟩
    | _ => simp [Stmt.renameVars] at hs
  | loopPanic _ ih =>
    cases s₀ <;> simp [Stmt.renameVars] at hs
    obtain ⟨res, hsim, heval_l⟩ := ih hrel hcaller_callee hs
    cases hsim with
    | panic hΩ' => exact ⟨.done .panic _, .panic hΩ', .loopPanic heval_l⟩
    | done hr _ => exfalso; exact hr rfl
  | loopReturn _ ih =>
    cases s₀ <;> simp [Stmt.renameVars] at hs
    obtain ⟨res, hsim, heval_l⟩ := ih hrel hcaller_callee hs
    cases hsim with
    | done _ hrel' => exact ⟨.done .ret _, .done (by decide) hrel', .loopReturn heval_l⟩
  | loopDiv _ ih =>
    cases s₀ <;> simp [Stmt.renameVars] at hs
    obtain ⟨res, hsim, heval_l⟩ := ih hrel hcaller_callee hs
    cases hsim
    exact ⟨.div, .div, .loopDiv heval_l⟩
  | @callRet n S₀ S₁ S₂ S₃ S₄ S₅ dest fnName args fd hfd hargs hinit hbody hdrop hpop ih =>
    cases s₀ <;> simp [Stmt.renameVars] at hs
    rcases hs with ⟨rfl, rfl, rfl⟩
    obtain ⟨Ω₁, Ω₂, hargs_l, hinit_l, hrel₂⟩ := call_setup hrel hcaller_callee hargs hinit
    have hshift_body : (fd.shiftVars S₀.freshVarShift).body = fd.body.renameVars (shiftVar S₀.freshVarShift) := by
      have h := FunDecl.shiftVars_eq_renameVars S₀.freshVarShift fd
      rw [h]; rfl
    obtain ⟨res_b, hsim_b, hbody_l⟩ := ih (s₀ := fd.body) hrel₂ (fun sv hlt => by rcases sv with ⟨f, x⟩; cases f with | ofNat n => contradiction | negSucc n => rfl) hshift_body
    cases hsim_b with
    | done hr_ret hrel₃ =>
      rename_i Ω₃
      have hcallee_other_none : ∀ x, x ≠ (ofSymbolicFunDecl fd).retVar →
          x ∉ ((ofSymbolicFunDecl fd).params ++ (ofSymbolicFunDecl fd).locals).map Prod.fst →
          Ω₃ (.scoped ⟨0, x⟩) = none := by
        intro x hx_ret hx_pl
        rw [List.map_append, List.mem_append, not_or] at hx_pl
        obtain ⟨hx_params, hx_locals⟩ := hx_pl
        have hlt_neg : (-1 : Int) < 0 := by decide
        have hnone_callee : Ω (.scoped ⟨-1, x⟩) = none :=
          hrel.callee_none ⟨-1, x⟩ hlt_neg (hcaller_callee ⟨-1, x⟩ hlt_neg)
        have hargs_none : Ω₁ (.scoped ⟨-1, x⟩) = none :=
          llbc_passArgs_callee_none hargs_l hx_params hnone_callee
        have hpush_none : (Ω₁.pushFrame) (.scoped ⟨0, x⟩) = none := by
          have hshift := LeanDev.LLBC.State.shiftFrame_apply 1 Ω₁ (.scoped ⟨0, x⟩)
          rw [hshift]
          have hsv : (LeanDev.LLBC.Ident.scoped ⟨0, x⟩).shiftFrame (-1) = LeanDev.LLBC.Ident.scoped ⟨-1, x⟩ := by
            simp [LeanDev.LLBC.Ident.shiftFrame_scoped, LeanDev.LLBC.ScopedVar.shiftFrame]
          rw [hsv]
          exact hargs_none
        have hnot_mem_init : x ∉ (((ofSymbolicFunDecl fd).retVar, (ofSymbolicFunDecl fd).retTy) ::
            (ofSymbolicFunDecl fd).locals).map Prod.fst := by
          simp only [List.map_cons, List.mem_cons, not_or]
          exact ⟨hx_ret, hx_locals⟩
        have hinit_none : Ω₂ (.scoped ⟨0, x⟩) = none :=
          llbc_initVars_active_none hinit_l hnot_mem_init hpush_none
        exact llbc_stepEvalStmt_done_nonneg_none hbody_l (by decide) (by decide : (0 : Int) ≥ 0) hinit_none
      obtain ⟨Ω₄, Ω₅, hdrop_l, hpop_l, hrel₅⟩ := call_teardown hrel hcaller_callee hrel₃ hdrop hpop hcallee_other_none
      have hfd_l : (ofSymbolicProg prog).findFun? fnName = some (ofSymbolicFunDecl fd) := by
        rw [ofSymbolicProg_findFun?, hfd]; rfl
      have heval_l := LeanDev.LLBC.StepEvalStmt.callRet hfd_l hargs_l hinit_l hbody_l hdrop_l hpop_l
      exact ⟨.done .unit Ω₅, .done (by decide) hrel₅, heval_l⟩
  | @callPanic n S₀ S₁ S₂ S₃ dest fnName args fd hfd hargs hinit hbody ih =>
    cases s₀ with
    | call dest₀ fnName₀ args₀ =>
      simp [Stmt.renameVars] at hs
      rcases hs with ⟨rfl, rfl, rfl⟩
      obtain ⟨Ω₁, Ω₂, hargs_l, hinit_l, hrel₂⟩ := call_setup hrel hcaller_callee hargs hinit
      have hshift_body : (fd.shiftVars S₀.freshVarShift).body = fd.body.renameVars (shiftVar S₀.freshVarShift) := by
        have h := FunDecl.shiftVars_eq_renameVars S₀.freshVarShift fd
        rw [h]; rfl
      obtain ⟨res_b, hsim_b, hbody_l⟩ := ih (s₀ := fd.body) hrel₂ (fun sv hlt => by rcases sv with ⟨f, x⟩; cases f with | ofNat n => contradiction | negSucc n => rfl) hshift_body
      cases hsim_b with
      | panic hΩ₃ =>
        have hfd_l : (ofSymbolicProg prog).findFun? fnName = some (ofSymbolicFunDecl fd) := by
          rw [ofSymbolicProg_findFun?, hfd]; rfl
        have heval_l := LeanDev.LLBC.StepEvalStmt.callPanic (dest := ofSymbolicPlace dest₀) hfd_l hargs_l hinit_l hbody_l
        exact ⟨.done .panic _, .panic hΩ₃, heval_l⟩
      | done hr _ => exfalso; exact hr rfl
    | _ => simp [Stmt.renameVars] at hs
  | @callDiv n S₀ S₁ S₂ dest fnName args fd hfd hargs hinit hbody ih =>
    cases s₀ with
    | call dest₀ fnName₀ args₀ =>
      simp [Stmt.renameVars] at hs
      rcases hs with ⟨rfl, rfl, rfl⟩
      obtain ⟨Ω₁, Ω₂, hargs_l, hinit_l, hrel₂⟩ := call_setup hrel hcaller_callee hargs hinit
      have hshift_body : (fd.shiftVars S₀.freshVarShift).body = fd.body.renameVars (shiftVar S₀.freshVarShift) := by
        have h := FunDecl.shiftVars_eq_renameVars S₀.freshVarShift fd
        rw [h]; rfl
      obtain ⟨res_b, hsim_b, hbody_l⟩ := ih (s₀ := fd.body) hrel₂ (fun sv hlt => by rcases sv with ⟨f, x⟩; cases f with | ofNat n => contradiction | negSucc n => rfl) hshift_body
      cases hsim_b
      have hfd_l : (ofSymbolicProg prog).findFun? fnName = some (ofSymbolicFunDecl fd) := by
        rw [ofSymbolicProg_findFun?, hfd]; rfl
      have heval_l := LeanDev.LLBC.StepEvalStmt.callDiv (dest := ofSymbolicPlace dest₀) hfd_l hargs_l hinit_l hbody_l
      exact ⟨.div, .div, heval_l⟩
    | _ => simp [Stmt.renameVars] at hs


theorem StepEvalStmt.to_llbc {prog : Prog} {n : Nat} {Ω : LeanDev.LLBC.State} {s : Stmt} {res_s : StepResult}
    (hΩ : Ω.isLLBC) (hsingle : Ω.isSingleFrame) (heval : StepEvalStmt .llbc prog n (toSymbolicState Ω) s res_s) :
    ∃ res, (∀ r Ω', res = .done r Ω' → Ω'.isLLBC) ∧
      (∀ r Ω', r ≠ .panic → res = .done r Ω' → Ω'.isSingleFrame) ∧
      (res_s = .div ↔ res = .div) ∧
      (∀ S', res_s = .done .panic S' → ∃ Ω', res = .done .panic Ω') ∧
      (∀ r_s S', r_s ≠ .panic → res_s = .done r_s S' → res_s = toSymbolicStepResult res) ∧
      LeanDev.LLBC.StepEvalStmt .llbc (ofSymbolicProg prog) n Ω (ofSymbolicStmt s) res := by
  have hrel := StackRel.top Ω hΩ hsingle
  have hs : s = s.renameVars (shiftVar 0) := by
    have h : shiftVar 0 = fun x => x := by funext x; exact shiftVar_zero x
    rw [h, Stmt.renameVars_id]
  obtain ⟨res, hsim, heval_l⟩ := StepEvalStmt.to_llbc_stack heval hrel
    (fun sv hlt => φ_top_of_frame_ne_zero sv (by omega)) hs
  obtain ⟨hllbc, hsingle_out, hdiv_iff, hpanic_ex, hdone_eq⟩ := SimResult.to_llbc hsim
  exact ⟨res, hllbc, hsingle_out, hdiv_iff, hpanic_ex, hdone_eq, heval_l⟩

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

/-- **Theorem 4.1 on Compiled `LeanDev.LLBC.State` (`forward_simulation_llbcSharp_to_llbc_compiled`)**:
    Given `Ω_llbc.isLLBC`, `StateRel (toSymbolicState Ω_llbc) Ω_sharp`, and
    `SymEvalStmt (toSymbolicProg prog) Ω_sharp (toSymbolicStmt s) S`, for every fuel `n` there exists
    a pure `LeanDev.LLBC` evaluation `LeanDev.LLBC.StepEvalStmt .llbc prog n Ω_llbc s res_llbc`
    that either diverges, panics, or terminates in a state `Ω₁_llbc` refining a branch in `S`. -/
theorem forward_simulation_llbcSharp_to_llbc_compiled
    {prog : LeanDev.LLBC.Prog} {Ω_llbc : LeanDev.LLBC.State} {Ω_sharp : State}
    {s : LeanDev.LLBC.Stmt} {S : List (Outcome × State)}
    (hhyp : SimPreservationHyp (toSymbolicProg prog))
    (hbc : ∀ fd ∈ toSymbolicProg prog, BorrowChecks (toSymbolicProg prog) fd)
    (hLLBC : Ω_llbc.isLLBC)
    (hsingle : Ω_llbc.isSingleFrame)
    (hWF : (toSymbolicState Ω_llbc).WF)
    (hrel : StateRel (toSymbolicState Ω_llbc) Ω_sharp)
    (heval : SymEvalStmt (toSymbolicProg prog) Ω_sharp (toSymbolicStmt s) S)
    (n : Nat) :
    LeanDev.LLBC.StepEvalStmt .llbc prog n Ω_llbc s .div ∨
    (∃ Ω₁_llbc, Ω₁_llbc.isLLBC ∧
      LeanDev.LLBC.StepEvalStmt .llbc prog n Ω_llbc s (.done .panic Ω₁_llbc)) ∨
    (∃ r Ω₁_llbc Ω₁_sharp,
      r ≠ .panic ∧
      Ω₁_llbc.isLLBC ∧
      LeanDev.LLBC.StepEvalStmt .llbc prog n Ω_llbc s (.done r Ω₁_llbc) ∧
      StateRel (toSymbolicState Ω₁_llbc) Ω₁_sharp ∧
      (toSymbolicOutcome r, Ω₁_sharp) ∈ S) := by
  have hconc : (toSymbolicState Ω_llbc).isConcrete := toSymbolicState_isConcrete Ω_llbc
  rcases forward_simulation_llbcSharp_to_llbc hhyp hbc hconc hWF hrel heval n with
    hdiv | ⟨Ω₁, hpanic⟩ | ⟨r_sharp, Ω₁, Ω₁_sharp, hr_np, hdone, hrel₁, hmem⟩
  · obtain ⟨res, _, _, hdiv_iff, _, _, heval_llbc⟩ := hdiv.to_llbc hLLBC hsingle
    have hres_div : res = .div := hdiv_iff.mp rfl
    subst hres_div
    simp only [ofSymbolicProg_toSymbolicProg, ofSymbolicStmt_toSymbolicStmt] at heval_llbc
    exact Or.inl heval_llbc
  · obtain ⟨res, hllbc, _, _, hpanic_ex, _, heval_llbc⟩ := hpanic.to_llbc hLLBC hsingle
    obtain ⟨Ω₁_llbc, hres_panic⟩ := hpanic_ex Ω₁ rfl
    subst hres_panic
    simp only [ofSymbolicProg_toSymbolicProg, ofSymbolicStmt_toSymbolicStmt] at heval_llbc
    exact Or.inr (Or.inl ⟨Ω₁_llbc, hllbc .panic Ω₁_llbc rfl, heval_llbc⟩)
  · obtain ⟨res, hllbc, _, _, _, hdone_eq, heval_llbc⟩ := hdone.to_llbc hLLBC hsingle
    have heq := hdone_eq r_sharp Ω₁ hr_np rfl
    cases res with
    | div => simp [toSymbolicStepResult] at heq
    | done r Ω₁_llbc =>
      simp only [toSymbolicStepResult, StepResult.done.injEq] at heq
      obtain ⟨hr_eq, hS_eq⟩ := heq
      subst hr_eq; subst hS_eq
      have hr_np' : r ≠ .panic := fun h => hr_np (by subst h; rfl)
      simp only [ofSymbolicProg_toSymbolicProg, ofSymbolicStmt_toSymbolicStmt] at heval_llbc
      exact Or.inr (Or.inr ⟨r, Ω₁_llbc, Ω₁_sharp, hr_np', hllbc r Ω₁_llbc rfl, heval_llbc, hrel₁, hmem⟩)

end LeanDev.LLBCSharp
