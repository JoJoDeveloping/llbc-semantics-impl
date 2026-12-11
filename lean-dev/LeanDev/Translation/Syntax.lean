/-
  Conversion to symbolic, Conversion to concrete, and Semantic Equivalence Between
  `LeanDev.LLBC` (mode `.llbc`) and `LeanDev.LLBCSharp` (mode `.llbc`).

  This module provides:
  - Syntax conversion to symbolic functions (`toSymbolicTy`, `toSymbolicField`, `toSymbolicPlace`,
    `toSymbolicOperand`, `toSymbolicRval`, `toSymbolicStmt`, `toSymbolicFunDecl`, `toSymbolicProg`)
    and their exact inverses (`ofSymbolic*`), with round-trip identity theorems.
-/
import LeanDev.LLBC.Holes
import LeanDev.LLBCSharp.Basic.Holes
import LeanDev.LLBCSharp.Basic.SemanticsDagBase

namespace LeanDev.LLBCSharp

/-! ## 1. Syntax Conversion to symbolic and Conversion to concrete Functions -/

/-- Total conversion from `LeanDev.LLBC.Ident` to `LeanDev.LLBCSharp.Ident` (projects all frames to `.var`). -/
def toSymbolicIdent : LeanDev.LLBC.Ident → LeanDev.LLBCSharp.Ident
  | .scoped ⟨_, x⟩ => .var x
  | .unnamed i => .unnamed i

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
  | .rawPtr τ => .rawPtr (toSymbolicTy τ)
  | .unsafeCell τ => .unsafeCell (toSymbolicTy τ)
  | .adt s => .adt s

/-- OfSymbolic a type from `LeanDev.LLBCSharp` to `LeanDev.LLBC`. -/
def ofSymbolicTy : LeanDev.LLBCSharp.Ty → LeanDev.LLBC.Ty
  | .bool => .bool
  | .int => .int
  | .unit => .unit
  | .pair τ₀ τ₁ => .pair (ofSymbolicTy τ₀) (ofSymbolicTy τ₁)
  | .sum τ₀ τ₁ => .sum (ofSymbolicTy τ₀) (ofSymbolicTy τ₁)
  | .ref ρ τ => .ref ρ (ofSymbolicTy τ)
  | .refMut ρ τ => .refMut ρ (ofSymbolicTy τ)
  | .rawPtr τ => .rawPtr (ofSymbolicTy τ)
  | .unsafeCell τ => .unsafeCell (ofSymbolicTy τ)
  | .adt s => .adt s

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

theorem toSymbolicTy_hasBorrows (τ : LeanDev.LLBC.Ty) :
    (toSymbolicTy τ).hasBorrows = τ.hasBorrows := by
  induction τ <;> simp [toSymbolicTy, Ty.hasBorrows, LeanDev.LLBC.Ty.hasBorrows, *]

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
    body := toSymbolicStmt fd.body
    outlives := fd.outlives }

/-- OfSymbolic a function declaration from `LeanDev.LLBCSharp` to `LeanDev.LLBC`. -/
def ofSymbolicFunDecl (fd : LeanDev.LLBCSharp.FunDecl) : LeanDev.LLBC.FunDecl :=
  { name := fd.name
    regions := fd.regions
    params := fd.params.map ofSymbolicVarTy
    locals := fd.locals.map ofSymbolicVarTy
    retVar := fd.retVar
    retTy := ofSymbolicTy fd.retTy
    body := ofSymbolicStmt fd.body
    outlives := fd.outlives }

@[simp]
theorem ofSymbolicFunDecl_toSymbolicFunDecl (fd : LeanDev.LLBC.FunDecl) :
    ofSymbolicFunDecl (toSymbolicFunDecl fd) = fd := by
  cases fd
  simp [toSymbolicFunDecl, ofSymbolicFunDecl, List.map_map, Function.comp_def, ofSymbolicTy_toSymbolicTy]

/-- ToSymbolic an `LLBC` program (`List FunDecl`) to an `LLBC#` program (for borrow checking). -/
def toSymbolicProg (prog : LeanDev.LLBC.Prog) : LeanDev.LLBCSharp.Prog :=
  prog.map toSymbolicFunDecl

@[simp]
theorem toSymbolicProg_findFun? (prog : LeanDev.LLBC.Prog) (f : FunName) :
    (toSymbolicProg prog).findFun? f = (prog.findFun? f).map toSymbolicFunDecl := by
  simp [toSymbolicProg, Prog.findFun?, LeanDev.LLBC.Prog.findFun?, List.find?_map, Function.comp_def, toSymbolicFunDecl]

/-! ## 2. Signature-Only Inference of Residual Slot Types (`remSlotTys` and `remEdgeSlotTys`) -/

/-- Canonical `LLBC.Ty` representative whose erased `DataTy` equals `dt`. -/
def dataTyToDummyLLBCTy : LLBC.DataTy → LLBC.Ty
  | .bool => .bool
  | .int => .int
  | .unit => .unit
  | .pair a b => .pair (dataTyToDummyLLBCTy a) (dataTyToDummyLLBCTy b)
  | .sum a b => .sum (dataTyToDummyLLBCTy a) (dataTyToDummyLLBCTy b)
  | .ptr => .rawPtr .unit
  | .cellId => .unsafeCell .unit
  | .adt nm model =>
    .adt (.mk nm .nil 0 model { isFreeze := true, isSend := true, isSync := true } [] [])

@[simp] theorem eraseTyData_toSymbolicTy_dataTyToDummyLLBCTy (dt : LLBC.DataTy) :
    LLBCSharp.eraseTyData (LLBCSharp.toSymbolicTy (dataTyToDummyLLBCTy dt)) = dt := by
  induction dt <;> simp [dataTyToDummyLLBCTy, toSymbolicTy, *] <;> constructor <;> rfl

private def eraseFirstDataTyOpt (d : DataTy) : List DataTy → Option (List DataTy)
  | [] => none
  | x :: xs => if x == d then some xs else (eraseFirstDataTyOpt d xs).map (x :: ·)

/-- Remove every `d ∈ retSlots` left-to-right from `paramSlots` by exact whole-slot match. -/
def eraseAllExact? (paramSlots : List DataTy) : List DataTy → Option (List DataTy)
  | [] => some paramSlots
  | d :: ds => (eraseFirstDataTyOpt d paramSlots).bind (fun rest => eraseAllExact? rest ds)

/-- Decompose `.pair` nodes into leaf `DataTy`s while keeping `.adt` and `.sum` atomic. -/
def flattenPairDataTy : DataTy → List DataTy
  | .pair a b => flattenPairDataTy a ++ flattenPairDataTy b
  | d => [d]

private def eraseFirstDataTy (d : DataTy) : List DataTy → List DataTy
  | [] => []
  | x :: xs => if x == d then xs else x :: eraseFirstDataTy d xs

/-- Whole-slot-first multiset subtraction `paramSlots \ retSlots`, falling back to `.pair`
    leaf decomposition only when `eraseAllExact? paramSlots retSlots = none`.
    Note: whole-slot-first preservation is required for generic `T = (&'a mut U, &'a mut V)`
    lowering (`SubstInitFinalDag`); concrete field-splitting bodies with `retSlots = []`
    are documented in `Examples/LIMITATIONS.md` §3.2. -/
def subtractSlotDataTys (paramSlots retSlots : List DataTy) : List DataTy :=
  match eraseAllExact? paramSlots retSlots with
  | some rem => rem
  | none =>
    let paramLeaves := paramSlots.flatMap flattenPairDataTy
    let retLeaves := retSlots.flatMap flattenPairDataTy
    retLeaves.foldl (fun acc d => eraseFirstDataTy d acc) paramLeaves

/-- Infer nested inner `pipe_ρ → main_ρ` residual slot types (`remSlotTys`) purely from
    `(regions, paramTys, retTy)`. -/
def inferRemSlotTysSig (regions : List LLBC.RegionVar) (paramTys : List Ty) (retTy : Ty) :
    List (LLBC.RegionVar × List LLBC.Ty) :=
  let nestedInner := nestedInnerRegionsDagOf regions paramTys retTy
  nestedInner.filterMap fun ρ =>
    let paramNest := paramTys.flatMap (Ty.nestedMutInnerDataTysAtDag ρ)
    let retNest := retTy.nestedMutInnerDataTysAtDag ρ
    let rem := subtractSlotDataTys paramNest retNest
    if rem.isEmpty then none else some (ρ, rem.map dataTyToDummyLLBCTy)

/-- Flat/moveable direct mutable borrow pointee `DataTy`s at region `r` (excluding nested
    `&^r mut τ_in` layers and symbolic-projector heads). -/
def Ty.flatDirectMutDataTysAt (r : RegionVar) : Ty → List DataTy
  | .pair τ₀ τ₁ => τ₀.flatDirectMutDataTysAt r ++ τ₁.flatDirectMutDataTysAt r
  | .refMut ρ' τ_in =>
    if ρ' == r && !(τ_in.hasBorrows && τ_in.nestedMutShapeOk) then [eraseTyData τ_in]
    else []
  | _ => []

private def outlReachableBfs (outlChildren : RegionVar → List RegionVar) (r_to : RegionVar) :
    Nat → List RegionVar → List RegionVar → Bool
  | 0, frontier, _ => frontier.contains r_to
  | n + 1, frontier, visited =>
    if frontier.contains r_to then Bool.true
    else
      let visited' := visited ++ frontier
      let next := (frontier.flatMap outlChildren).eraseDups.filter (!visited'.contains ·)
      if next.isEmpty then Bool.false
      else outlReachableBfs outlChildren r_to n next visited'

private def outlReachableAux (outlChildren : RegionVar → List RegionVar) (r_to : RegionVar)
    (fuel : Nat) (r_from : RegionVar) : Bool :=
  outlReachableBfs outlChildren r_to fuel [r_from] []

private def lookupEdgeSlots (acc : List ((RegionVar × RegionVar) × List DataTy))
    (rs rl : RegionVar) : List DataTy :=
  ((acc.find? (fun p => p.1 == (rs, rl))).map Prod.snd).getD []

private def setEdgeSlots (acc : List ((RegionVar × RegionVar) × List DataTy))
    (rs rl : RegionVar) (slots : List DataTy) : List ((RegionVar × RegionVar) × List DataTy) :=
  if slots.isEmpty then acc else ((rs, rl), slots) :: acc

private def peelOutlOne (outlChildren : RegionVar → List RegionVar)
    (reachesLocalMutSink : RegionVar → Bool) (paramTys : List Ty) (retTy : Ty)
    (regs : List RegionVar) (fuel : Nat)
    (acc : List ((RegionVar × RegionVar) × List DataTy)) (r_long : RegionVar) :
    List ((RegionVar × RegionVar) × List DataTy) :=
  let activeShorts := (outlChildren r_long).filter reachesLocalMutSink
  let immediateActiveShorts := activeShorts.filter fun r_t =>
    activeShorts.all fun r_s => outlReachableAux outlChildren r_s fuel r_t
  match immediateActiveShorts with
  | [r_target] =>
    let ownIn := paramTys.flatMap (Ty.flatDirectMutDataTysAt r_long)
    let relayedIn := regs.flatMap fun r_anc =>
      if (outlChildren r_anc).contains r_long then lookupEdgeSlots acc r_long r_anc else []
    let unretLong := subtractSlotDataTys (ownIn ++ relayedIn) (retTy.flatDirectMutDataTysAt r_long)
    setEdgeSlots acc r_target r_long unretLong
  | _ => acc

private def peelOutlEdges (outlChildren : RegionVar → List RegionVar)
    (reachesLocalMutSink : RegionVar → Bool) (paramTys : List Ty) (retTy : Ty)
    (regs : List RegionVar) (reachFuel : Nat) :
    Nat → List RegionVar → List ((RegionVar × RegionVar) × List DataTy) →
    List ((RegionVar × RegionVar) × List DataTy)
  | 0, _, acc => acc
  | n + 1, rem, acc =>
    if rem.isEmpty then acc
    else
      let ready := rem.filter fun u => rem.all fun anc => !(outlChildren anc).contains u
      let blocked := rem.filter fun u => rem.any fun anc => (outlChildren anc).contains u
      if ready.isEmpty then acc
      else
        let acc' := ready.foldl
          (peelOutlOne outlChildren reachesLocalMutSink paramTys retTy regs reachFuel) acc
        peelOutlEdges outlChildren reachesLocalMutSink paramTys retTy regs reachFuel n blocked acc'

/-- Infer sibling `outlives` edge residual slot types (`remEdgeSlotTys`) purely from
    `(regions, paramTys, retTy, outlives)`. Returns `[]` definitionally when `outlives.isEmpty`. -/
def inferRemEdgeSlotTysSig (regions : List LLBC.RegionVar) (paramTys : List Ty) (retTy : Ty)
    (outlives : List (LLBC.RegionVar × LLBC.RegionVar)) :
    List ((LLBC.RegionVar × LLBC.RegionVar) × List LLBC.Ty) :=
  if outlives.isEmpty then []
  else
    let regs := regions.eraseDups
    let fuel := regs.length
    let nestedInner := nestedInnerRegionsDagOf regions paramTys retTy
    let outerOf := outerRegionsOfInnerDagTys paramTys retTy
    let outlChildren := outlivesChildrenFor regions nestedInner outerOf outlives
    let hasLocalMutSink (r : RegionVar) : Bool :=
      !(retTy.flatDirectMutDataTysAt r).isEmpty ||
      !(paramTys.flatMap (Ty.nestedMutInnerDataTysAtDag r)).isEmpty
    let reachesLocalMutSink (r : RegionVar) : Bool :=
      regs.any fun r' => hasLocalMutSink r' && outlReachableAux outlChildren r' fuel r
    let edgeAcc := peelOutlEdges outlChildren reachesLocalMutSink paramTys retTy regs fuel fuel regs []
    let remSlotsOf := inferRemSlotTysSig regions paramTys retTy
    regs.flatMap fun r_long =>
      (outlChildren r_long).filterMap fun r_short =>
        let slots := lookupEdgeSlots edgeAcc r_short r_long
        if !slots.isEmpty || remSlotsOf.any (fun p => p.1 == r_short) then
          some ((r_short, r_long), slots.map dataTyToDummyLLBCTy)
        else
          none

/-- Infer `remSlotTys` from an `LLBC.FunDecl` signature. -/
def inferRemSlotTysDecl (fd : LeanDev.LLBC.FunDecl) : List (LLBC.RegionVar × List LLBC.Ty) :=
  inferRemSlotTysSig fd.regions (fd.params.map (toSymbolicTy ∘ Prod.snd)) (toSymbolicTy fd.retTy)

/-- Infer `remEdgeSlotTys` from an `LLBC.FunDecl` signature. -/
def inferRemEdgeSlotTysDecl (fd : LeanDev.LLBC.FunDecl) :
    List ((LLBC.RegionVar × LLBC.RegionVar) × List LLBC.Ty) :=
  inferRemEdgeSlotTysSig fd.regions (fd.params.map (toSymbolicTy ∘ Prod.snd))
    (toSymbolicTy fd.retTy) fd.outlives

/-- Safe `LLBC` function declaration wrapper (residual borrow slots are inferred purely from
    `decl`'s signature during `toSymbolicFunDecl`, with zero slot fields on `SafeFunDecl`). -/
structure SafeFunDecl where
  decl : LeanDev.LLBC.FunDecl
  deriving DecidableEq, Repr, Inhabited

/-- Wrap a plain `LLBC.FunDecl` as a `SafeFunDecl`. -/
abbrev SafeFunDecl.ofDecl (decl : LeanDev.LLBC.FunDecl) : SafeFunDecl :=
  { decl }

/-- A safe program (`List SafeFunDecl`). -/
abbrev SafeProg := List SafeFunDecl

/-- Convert a `SafeFunDecl` to `LeanDev.LLBCSharp.FunDecl`, populating internal `remSlotTys`
    and `remEdgeSlotTys` purely from `sfd.decl`'s signature. -/
def SafeFunDecl.toSymbolicFunDecl (sfd : SafeFunDecl) : LeanDev.LLBCSharp.FunDecl :=
  { LeanDev.LLBCSharp.toSymbolicFunDecl sfd.decl with
    remSlotTys := (inferRemSlotTysDecl sfd.decl).map (fun (ρ, tys) => (ρ, tys.map toSymbolicTy))
    remEdgeSlotTys := (inferRemEdgeSlotTysDecl sfd.decl).map (fun (e, tys) => (e, tys.map toSymbolicTy)) }

@[simp] theorem SafeFunDecl.toSymbolicFunDecl_name (sfd : SafeFunDecl) :
    sfd.toSymbolicFunDecl.name = sfd.decl.name := rfl
@[simp] theorem SafeFunDecl.toSymbolicFunDecl_regions (sfd : SafeFunDecl) :
    sfd.toSymbolicFunDecl.regions = sfd.decl.regions := rfl
@[simp] theorem SafeFunDecl.toSymbolicFunDecl_params (sfd : SafeFunDecl) :
    sfd.toSymbolicFunDecl.params = sfd.decl.params.map toSymbolicVarTy := rfl
@[simp] theorem SafeFunDecl.toSymbolicFunDecl_locals (sfd : SafeFunDecl) :
    sfd.toSymbolicFunDecl.locals = sfd.decl.locals.map toSymbolicVarTy := rfl
@[simp] theorem SafeFunDecl.toSymbolicFunDecl_retVar (sfd : SafeFunDecl) :
    sfd.toSymbolicFunDecl.retVar = sfd.decl.retVar := rfl
@[simp] theorem SafeFunDecl.toSymbolicFunDecl_retTy (sfd : SafeFunDecl) :
    sfd.toSymbolicFunDecl.retTy = toSymbolicTy sfd.decl.retTy := rfl
@[simp] theorem SafeFunDecl.toSymbolicFunDecl_body (sfd : SafeFunDecl) :
    sfd.toSymbolicFunDecl.body = toSymbolicStmt sfd.decl.body := rfl
@[simp] theorem SafeFunDecl.toSymbolicFunDecl_outlives (sfd : SafeFunDecl) :
    sfd.toSymbolicFunDecl.outlives = sfd.decl.outlives := rfl
@[simp] theorem SafeFunDecl.toSymbolicFunDecl_pureShrOk (sfd : SafeFunDecl) :
    sfd.toSymbolicFunDecl.pureShrOk = Bool.true := rfl

/-- Erase `remSlotTys` annotations from a `SafeProg` to obtain the underlying TCB `LLBC.Prog`. -/
def SafeProg.toLLBCProg (prog : SafeProg) : LeanDev.LLBC.Prog :=
  prog.map SafeFunDecl.decl

/-- Convert a `SafeProg` to `LeanDev.LLBCSharp.Prog` while preserving `remSlotTys`. -/
def SafeProg.toSymbolicProg (prog : SafeProg) : LeanDev.LLBCSharp.Prog :=
  prog.map SafeFunDecl.toSymbolicFunDecl

@[simp]
theorem SafeProg.toSymbolicProg_findFun? (prog : SafeProg) (f : FunName) :
    (SafeProg.toSymbolicProg prog).findFun? f =
      (prog.find? (fun s => s.decl.name == f)).map SafeFunDecl.toSymbolicFunDecl := by
  simp [SafeProg.toSymbolicProg, Prog.findFun?, List.find?_map, Function.comp_def,
    SafeFunDecl.toSymbolicFunDecl_name]

class ToSymbolic (α : Type) (β : outParam Type) where
  toSymbolic : α → β

export ToSymbolic (toSymbolic)

@[reducible] instance : ToSymbolic LeanDev.LLBC.Ident LeanDev.LLBCSharp.Ident := ⟨toSymbolicIdent⟩
@[reducible] instance : ToSymbolic LeanDev.LLBC.Field LeanDev.LLBCSharp.Field := ⟨toSymbolicField⟩
@[reducible] instance : ToSymbolic LeanDev.LLBC.Ty LeanDev.LLBCSharp.Ty := ⟨toSymbolicTy⟩
@[reducible] instance : ToSymbolic (Var × LeanDev.LLBC.Ty) (Var × LeanDev.LLBCSharp.Ty) := ⟨toSymbolicVarTy⟩
@[reducible] instance : ToSymbolic LeanDev.LLBC.Place LeanDev.LLBCSharp.Place := ⟨toSymbolicPlace⟩
@[reducible] instance : ToSymbolic LeanDev.LLBC.Lit LeanDev.LLBCSharp.Lit := ⟨toSymbolicLit⟩
@[reducible] instance : ToSymbolic LeanDev.LLBC.Operand LeanDev.LLBCSharp.Operand := ⟨toSymbolicOperand⟩
@[reducible] instance : ToSymbolic LeanDev.LLBC.UnOp LeanDev.LLBCSharp.UnOp := ⟨toSymbolicUnOp⟩
@[reducible] instance : ToSymbolic LeanDev.LLBC.BinOp LeanDev.LLBCSharp.BinOp := ⟨toSymbolicBinOp⟩
@[reducible] instance : ToSymbolic LeanDev.LLBC.Rval LeanDev.LLBCSharp.Rval := ⟨toSymbolicRval⟩
@[reducible] instance : ToSymbolic LeanDev.LLBC.Stmt LeanDev.LLBCSharp.Stmt := ⟨toSymbolicStmt⟩
@[reducible] instance : ToSymbolic LeanDev.LLBC.FunDecl LeanDev.LLBCSharp.FunDecl := ⟨toSymbolicFunDecl⟩
@[reducible] instance : ToSymbolic LeanDev.LLBC.Prog LeanDev.LLBCSharp.Prog := ⟨toSymbolicProg⟩
@[reducible] instance : ToSymbolic SafeFunDecl LeanDev.LLBCSharp.FunDecl := ⟨SafeFunDecl.toSymbolicFunDecl⟩
@[reducible] instance : ToSymbolic SafeProg LeanDev.LLBCSharp.Prog := ⟨SafeProg.toSymbolicProg⟩

@[simp] theorem toSymbolic_prog_eq (prog : LeanDev.LLBC.Prog) : toSymbolic prog = toSymbolicProg prog := rfl
@[simp] theorem toSymbolic_funDecl_eq (fd : LeanDev.LLBC.FunDecl) : toSymbolic fd = toSymbolicFunDecl fd := rfl
@[simp] theorem toSymbolic_stmt_eq (s : LeanDev.LLBC.Stmt) : toSymbolic s = toSymbolicStmt s := rfl

end LeanDev.LLBCSharp
