/-
  Runtime Expression Syntax, Evaluation Context Items, Runtime State, and
  `toRuntimeExpr` Translation for the Small-Step Semantics of `PL`.
-/
import LeanDev.PL.Syntax
import LeanDev.PL.Semantics
import Iris.ProgramLogic.Language
import Iris.ProgramLogic.EctxiLanguage

namespace LeanDev.PL.Iris

/-! ## Ordering Instances on `Addr` for Finite Maps -/

namespace Addr

instance : Ord Addr where
  compare a b :=
    match compare a.blockId b.blockId with
    | .lt => .lt
    | .gt => .gt
    | .eq => compare a.offset b.offset

theorem compare_def (a b : Addr) :
    compare a b = match compare a.blockId b.blockId with
      | .lt => .lt
      | .gt => .gt
      | .eq => compare a.offset b.offset := rfl

instance instLawfulEqOrdAddr : Std.LawfulEqOrd Addr where
  compare_self {a} := by
    rw [compare_def]
    simp
  eq_of_compare {a b} h := by
    rw [compare_def] at h
    split at h <;> try contradiction
    rename_i hb
    have hb_eq := Nat.instLawfulEqOrd.eq_of_compare hb
    have ho_eq := Nat.instLawfulEqOrd.eq_of_compare h
    cases a; cases b; subst hb_eq; subst ho_eq; rfl

instance instTransOrdAddr : Std.TransOrd Addr where
  eq_swap {a b} := by
    rw [compare_def, compare_def]
    have hb := Nat.instTransOrd.eq_swap (a := a.blockId) (b := b.blockId)
    have ho := Nat.instTransOrd.eq_swap (a := a.offset) (b := b.offset)
    split <;> split <;> try simp_all
  isLE_trans {a b c} hab hbc := by
    rcases a with ⟨ab, ao⟩
    rcases b with ⟨bb, bo⟩
    rcases c with ⟨cb, co⟩
    rw [compare_def] at hab hbc ⊢
    have hb_le := Nat.instTransOrd.isLE_trans (a := ab) (b := bb) (c := cb)
    cases h₁ : compare ab bb <;> simp [h₁] at hab <;>
    cases h₂ : compare bb cb <;> simp [h₂] at hbc
    · have h_trans : (compare ab cb).isLE = true := hb_le (by simp [h₁]) (by simp [h₂])
      cases h₃ : compare ab cb <;> simp [h₃] at h_trans ⊢
      have hb₃ := Nat.instLawfulEqOrd.eq_of_compare h₃
      have h_swap := Nat.instTransOrd.eq_swap (a := cb) (b := bb)
      subst hb₃
      rw [h₁] at h_swap; rw [h₂] at h_swap; contradiction
    · have hb₂ := Nat.instLawfulEqOrd.eq_of_compare h₂
      subst hb₂; rw [h₁]; simp
    · have hb₁ := Nat.instLawfulEqOrd.eq_of_compare h₁
      subst hb₁; rw [h₂]; simp
    · have hb₁ := Nat.instLawfulEqOrd.eq_of_compare h₁
      have hb₂ := Nat.instLawfulEqOrd.eq_of_compare h₂
      subst hb₁; subst hb₂
      rw [Nat.instLawfulEqOrd.compare_self]; simp
      exact Nat.instTransOrd.isLE_trans hab hbc

end Addr

/-- Finite map container from `Addr` to `V`. -/
abbrev AddrMapF := fun V => Std.ExtTreeMap Addr V compare

/-- Finite map container from `FunName` to `V`. -/
abbrev FnEnvF := fun V => Std.ExtTreeMap FunName V compare

/-- Function environment mapping function names to `PL.FunDecl` declarations. -/
abbrev FnEnv := FnEnvF FunDecl

/-- Finite map container from `Var` to `V` (used for callee variable-to-block maps). -/
abbrev VarMapF := fun V => Std.ExtTreeMap Var V compare

/-- Callee variable-to-block finite map. -/
abbrev VarMap := VarMapF BlockId

/-! ## Conversion from `PL.Prog` to `FnEnv` -/

/-- Build a `FnEnv` from a `PL.Prog` (`List FunDecl`), preserving first-match lookup (`Prog.findFun?`). -/
def Prog.toFnEnv : Prog → FnEnv
  | [] => Iris.Std.PartialMap.empty (M := FnEnvF)
  | fd :: rest =>
    Iris.Std.PartialMap.insert (M := FnEnvF) (Prog.toFnEnv rest) fd.name fd

@[simp]
theorem Prog.get?_toFnEnv (prog : Prog) (f : FunName) :
    Iris.Std.PartialMap.get? (M := FnEnvF) (Prog.toFnEnv prog) f = prog.findFun? f := by
  induction prog with
  | nil =>
    exact Iris.Std.LawfulPartialMap.get?_empty (M := FnEnvF) f
  | cons fd rest ih =>
    simp only [Prog.toFnEnv, Prog.findFun?, List.find?_cons]
    by_cases h : fd.name = f
    · subst h
      simp [Iris.Std.LawfulPartialMap.get?_insert_eq (M := FnEnvF)]
    · have hbeq : (fd.name == f) = false := beq_false_of_ne h
      rw [hbeq, Iris.Std.LawfulPartialMap.get?_insert_ne (M := FnEnvF) h, ih]
      rfl

/-! ## Runtime Values (`Effect` and `RtVal`) -/

/-- Control-flow and error effects that behave as values and bubble upwards through
    evaluation contexts until caught by `loop` or `callWrap`. -/
inductive Effect where
  | panic
  | ret
  | brk (i : Nat)
  | cont (i : Nat)
  deriving DecidableEq, Repr, Inhabited

/-- Runtime values in `PL.Iris`: either a normal flat-array value `v : PLVal`
    or an effectful value `eff : Effect`. -/
inductive RtVal where
  | val (v : PLVal)
  | eff (eff : Effect)
  deriving DecidableEq, Repr, Inhabited

namespace RtVal

/-- The unit runtime value `.val [.lit .unit]`. -/
@[match_pattern] abbrev unit : RtVal := .val PLVal.unit

/-- The return effect value `.eff .ret`. -/
@[match_pattern] abbrev ret : RtVal := .eff .ret

/-- The panic effect value `.eff .panic`. -/
@[match_pattern] abbrev panic : RtVal := .eff .panic

/-- The break effect value `.eff (.brk i)`. -/
@[match_pattern] abbrev brk (i : Nat) : RtVal := .eff (.brk i)

/-- The continue effect value `.eff (.cont i)`. -/
@[match_pattern] abbrev cont (i : Nat) : RtVal := .eff (.cont i)

/-- Convert a `PL.Outcome` into the corresponding `RtVal`. -/
def ofOutcome : Outcome → RtVal
  | .unit => .unit
  | .ret => .ret
  | .panic => .panic
  | .brk i => .brk i
  | .cont i => .cont i

@[simp] theorem ofOutcome_unit : ofOutcome .unit = .unit := rfl
@[simp] theorem ofOutcome_ret : ofOutcome .ret = .eff .ret := rfl
@[simp] theorem ofOutcome_panic : ofOutcome .panic = .eff .panic := rfl
@[simp] theorem ofOutcome_brk (i : Nat) : ofOutcome (.brk i) = .eff (.brk i) := rfl
@[simp] theorem ofOutcome_cont (i : Nat) : ofOutcome (.cont i) = .eff (.cont i) := rfl

theorem ofOutcome_inj {r₁ r₂ : Outcome} (h : ofOutcome r₁ = ofOutcome r₂) : r₁ = r₂ := by
  cases r₁ <;> cases r₂ <;> simp [ofOutcome] at h <;> subst_vars <;> rfl

end RtVal

/-! ## Unified Runtime Expression Syntax (`Expr`) -/

/-- Unified runtime expression language for `PL.Iris`.
    Has a single syntactic category `Expr`, no variables (`Var`), and no substitution. -/
inductive Expr where
  /-- Runtime value (normal value `.val v` or effectful value `.eff eff`). -/
  | val (v : RtVal)
  /-- Stuck expression (produced when `toRuntimePlace` encounters an unbound variable). -/
  | stuck
  /-- Place offset projection (`p + off`): shifts pointer `[.ptr addr]` to `[.ptr (addr.shift off)]`. -/
  | proj (e : Expr) (off : Offset)
  /-- Memory slice load (`copy p [sz]` and `*p` when `sz = 1`): reads `sz` cells from `[.ptr addr]`. -/
  | load (e : Expr) (sz : Nat)
  /-- Cell-array concatenation (`splat e₀ e₁`): evaluates `e₀` to `v₀` and `e₁` to `v₁`,
      and merges them into `v₀ ++ v₁` (used for pairs and tagged sum constructors). -/
  | splat (e₀ e₁ : Expr)
  /-- Unary operator (`uop op`). -/
  | unop (op : UnOp) (e : Expr)
  /-- Binary operator (`op₀ bop op₁`). -/
  | binop (op : BinOp) (e₀ e₁ : Expr)
  /-- Memory slice store (`*e_place := e_val`): evaluates `e_val` first, then `e_place` to `[.ptr addr]`,
      writes `v_val` at `addr`, and returns `.val .unit`. Used for both `Stmt.assign` and `Stmt.call`. -/
  | store (e_place e_val : Expr)
  /-- Output statement (`output p`): resolves `e` to `[.ptr addr]`, checks readable slice, returns `.val .unit`. -/
  | output (e : Expr)
  /-- Sequential composition (`e₀; e₁`). -/
  | seq (e₀ e₁ : Expr)
  /-- Conditional branch (`if cond then e₀ else e₁`). -/
  | ite (cond e₀ e₁ : Expr)
  /-- Loop (`loop cur body`): evaluates `cur`; catches `brk` and `cont` (restarting `body` on `cont 0`). -/
  | loop (cur body : Expr)
  /-- Function call (`call fnName args`): evaluates `args` left-to-right, allocates local/param/return
      blocks, translates `fd.body` via `toRuntimeStmt`, and steps to `callWrap`. -/
  | call (fnName : FunName) (args : List Expr)
  /-- Active function frame wrapper (`callWrap localBlocks retBlock retSz e`):
      catches `.eff .ret`, deallocates `localBlocks`, reads `retSz` cells from `⟨retBlock, 0⟩`,
      deallocates `retBlock`, and returns `.val (.val v_ret)`. -/
  | callWrap (localBlocks : List BlockId) (retBlock : BlockId) (retSz : Nat) (e : Expr)
  deriving Inhabited

namespace Expr

/-- Value extraction `toVal : Expr → Option RtVal`. -/
def toVal : Expr → Option RtVal
  | .val v => some v
  | _ => none

/-- Embedding of `RtVal` into `Expr`. -/
def ofVal (v : RtVal) : Expr := .val v

instance : Iris.ProgramLogic.ToVal Expr RtVal where
  ofVal := ofVal
  toVal := toVal
  toVal_coe _ := rfl
  coe_of_toVal_eq_some {e v} h := by cases e <;> simp [toVal] at h; exact congrArg Expr.val h.symm

@[simp] theorem toVal_val (v : RtVal) : Iris.ProgramLogic.toVal (Expr.val v) = some v := rfl
@[simp] theorem ofVal_eq (v : RtVal) : (Iris.ProgramLogic.ToVal.ofVal v : Expr) = Expr.val v := rfl

@[simp] theorem toVal_stuck : (Iris.ProgramLogic.toVal Expr.stuck : Option RtVal) = none := rfl
@[simp] theorem toVal_proj (e : Expr) (off : Offset) :
    (Iris.ProgramLogic.toVal (Expr.proj e off) : Option RtVal) = none := rfl
@[simp] theorem toVal_load (e : Expr) (sz : Nat) :
    (Iris.ProgramLogic.toVal (Expr.load e sz) : Option RtVal) = none := rfl
@[simp] theorem toVal_splat (e₀ e₁ : Expr) :
    (Iris.ProgramLogic.toVal (Expr.splat e₀ e₁) : Option RtVal) = none := rfl
@[simp] theorem toVal_unop (op : UnOp) (e : Expr) :
    (Iris.ProgramLogic.toVal (Expr.unop op e) : Option RtVal) = none := rfl
@[simp] theorem toVal_binop (op : BinOp) (e₀ e₁ : Expr) :
    (Iris.ProgramLogic.toVal (Expr.binop op e₀ e₁) : Option RtVal) = none := rfl
@[simp] theorem toVal_store (e₁ e₂ : Expr) :
    (Iris.ProgramLogic.toVal (Expr.store e₁ e₂) : Option RtVal) = none := rfl
@[simp] theorem toVal_output (e : Expr) :
    (Iris.ProgramLogic.toVal (Expr.output e) : Option RtVal) = none := rfl
@[simp] theorem toVal_seq (e₀ e₁ : Expr) :
    (Iris.ProgramLogic.toVal (Expr.seq e₀ e₁) : Option RtVal) = none := rfl
@[simp] theorem toVal_ite (c e₀ e₁ : Expr) :
    (Iris.ProgramLogic.toVal (Expr.ite c e₀ e₁) : Option RtVal) = none := rfl
@[simp] theorem toVal_loop (cur body : Expr) :
    (Iris.ProgramLogic.toVal (Expr.loop cur body) : Option RtVal) = none := rfl
@[simp] theorem toVal_call (f : FunName) (args : List Expr) :
    (Iris.ProgramLogic.toVal (Expr.call f args) : Option RtVal) = none := rfl
@[simp] theorem toVal_callWrap (lbs : List BlockId) (rb : BlockId) (rsz : Nat) (e : Expr) :
    (Iris.ProgramLogic.toVal (Expr.callWrap lbs rb rsz e) : Option RtVal) = none := rfl

end Expr

/-! ## Evaluation Context Items (`EctxItem`) -/

/-- Evaluation context items for `PL.Iris`.
    Crucially, in multi-argument expressions (`splatR`, `binopR`, `storeL`, `callArg`),
    already-evaluated subexpressions carry `PLVal` (normal values) rather than `RtVal`.
    When an earlier subexpression produces an effect `.val (.eff eff)`, evaluation does not
    move to subsequent arguments; instead the parent takes a head step to bubble the effect,
    preserving `fillItem_no_val_inj` and `base_ctx_step_val`. -/
inductive EctxItem where
  | proj (off : Offset)
  | load (sz : Nat)
  | splatL (e₁ : Expr)
  | splatR (v₀ : PLVal)
  | unop (op : UnOp)
  | binopL (op : BinOp) (e₁ : Expr)
  | binopR (op : BinOp) (v₀ : PLVal)
  /-- Evaluate `e_val` first in `store e_place e_val`. -/
  | storeR (e_place : Expr)
  /-- Evaluate `e_place` second in `store e_place (.val (.val v_val))`. -/
  | storeL (v_val : PLVal)
  | output
  | seq (e₁ : Expr)
  | ite (e₀ e₁ : Expr)
  | loop (body : Expr)
  | callArg (fnName : FunName) (before : List PLVal) (after : List Expr)
  | callWrap (localBlocks : List BlockId) (retBlock : BlockId) (retSz : Nat)
  deriving Inhabited

namespace EctxItem

/-- Embed a list of normal `PLVal`s into `List Expr`. -/
def valExprs (vs : List PLVal) : List Expr :=
  vs.map (fun v => .val (.val v))

@[simp] theorem valExprs_nil : valExprs [] = [] := rfl
@[simp] theorem valExprs_cons (v : PLVal) (vs : List PLVal) :
    valExprs (v :: vs) = .val (.val v) :: valExprs vs := rfl
@[simp] theorem valExprs_append (vs₁ vs₂ : List PLVal) :
    valExprs (vs₁ ++ vs₂) = valExprs vs₁ ++ valExprs vs₂ := List.map_append

theorem valExprs_inj {vs₁ vs₂ : List PLVal} (h : valExprs vs₁ = valExprs vs₂) : vs₁ = vs₂ := by
  induction vs₁ generalizing vs₂ with
  | nil => cases vs₂ <;> simp [valExprs] at h; rfl
  | cons v₁ vs₁ ih =>
    cases vs₂ with
    | nil => simp [valExprs] at h
    | cons v₂ vs₂ =>
      simp only [valExprs_cons, List.cons.injEq, Expr.val.injEq, RtVal.val.injEq] at h
      rw [h.1, ih h.2]

/-- Plug an expression `e` into an evaluation context item `Ki`. -/
def fillItem (Ki : EctxItem) (e : Expr) : Expr :=
  match Ki with
  | .proj off => .proj e off
  | .load sz => .load e sz
  | .splatL e₁ => .splat e e₁
  | .splatR v₀ => .splat (.val (.val v₀)) e
  | .unop op => .unop op e
  | .binopL op e₁ => .binop op e e₁
  | .binopR op v₀ => .binop op (.val (.val v₀)) e
  | .storeR e_place => .store e_place e
  | .storeL v_val => .store e (.val (.val v_val))
  | .output => .output e
  | .seq e₁ => .seq e e₁
  | .ite e₀ e₁ => .ite e e₀ e₁
  | .loop body => .loop e body
  | .callArg fnName before after => .call fnName (valExprs before ++ e :: after)
  | .callWrap localBlocks retBlock retSz => .callWrap localBlocks retBlock retSz e

end EctxItem

/-! ## Translation from `PL` Syntax to Runtime `Expr` (`toRuntimeExpr`) -/

/-- Variable-to-block lookup environment (`x ↦ bi`) used during `toRuntimeExpr`. -/
abbrev VarEnv := Var → Option BlockId

/-- Static cell size of a `PL.Operand`. -/
def _root_.LeanDev.PL.Operand.sizeof : Operand → Nat
  | .copy _ sz => sz
  | .lit _ => 1
  | .left op sz₁ => 1 + max op.sizeof sz₁
  | .right op sz₀ => 1 + max op.sizeof sz₀
  | .pair op₀ op₁ => op₀.sizeof + op₁.sizeof

/-- Static `.bot` padding for a sum branch operand `op` with sibling branch size `otherSz`. -/
def _root_.LeanDev.PL.Operand.sumPad (op : Operand) (otherSz : Nat) : PLVal :=
  List.replicate (max op.sizeof otherSz - op.sizeof) .bot

/-- Translate a `PL.Place` into a runtime `Expr` that evaluates to `[.ptr addr]`
    (where `addr` is the resolved address of the place).
    Variables `Place.var x` are replaced directly by their block pointer `[.ptr ⟨bi, 0⟩]`,
    and `Place.deref p` is unified with a 1-cell `Expr.load` (`sz = 1`). -/
def toRuntimePlace (env : VarEnv) : Place → Expr
  | .var x =>
    match env x with
    | some bi => .val (.val [.ptr ⟨bi, 0⟩])
    | none => .stuck
  | .proj p off => .proj (toRuntimePlace env p) off
  | .deref p => .load (toRuntimePlace env p) 1

/-- Translate a `PL.Operand` into a runtime `Expr`.
    `left`, `right`, and `pair` are all expressed via `Expr.splat`. -/
def toRuntimeOperand (env : VarEnv) : Operand → Expr
  | .copy p sz => .load (toRuntimePlace env p) sz
  | .lit l => .val (.val [.lit l])
  | .left op sz₁ =>
    .splat (.val (.val [.false]))
      (.splat (toRuntimeOperand env op) (.val (.val (op.sumPad sz₁))))
  | .right op sz₀ =>
    .splat (.val (.val [.true]))
      (.splat (toRuntimeOperand env op) (.val (.val (op.sumPad sz₀))))
  | .pair op₀ op₁ => .splat (toRuntimeOperand env op₀) (toRuntimeOperand env op₁)

/-- Translate a `PL.Rval` into a runtime `Expr`.
    `rawPtr p` uses `.proj (toRuntimePlace env p) 0` so that `&raw (*p)` checks that
    the dereferenced cell is indeed a pointer `[.ptr addr]`. -/
def toRuntimeRval (env : VarEnv) : Rval → Expr
  | .op o => toRuntimeOperand env o
  | .unop uop o => .unop uop (toRuntimeOperand env o)
  | .binop bop o₀ o₁ => .binop bop (toRuntimeOperand env o₀) (toRuntimeOperand env o₁)
  | .rawPtr p => .proj (toRuntimePlace env p) 0

/-- Translate a `PL.Stmt` into a runtime `Expr`. -/
def toRuntimeStmt (env : VarEnv) : Stmt → Expr
  | .skip => .val .unit
  | .seq s₀ s₁ => .seq (toRuntimeStmt env s₀) (toRuntimeStmt env s₁)
  | .assign p rv => .store (toRuntimePlace env p) (toRuntimeRval env rv)
  | .ite cond s₀ s₁ => .ite (toRuntimeOperand env cond) (toRuntimeStmt env s₀) (toRuntimeStmt env s₁)
  | .output p => .output (toRuntimePlace env p)
  | .ret => .val (.eff .ret)
  | .panic => .val (.eff .panic)
  | .loop s =>
    let body := toRuntimeStmt env s
    .loop body body
  | .brk i => .val (.eff (.brk i))
  | .cont i => .val (.eff (.cont i))
  | .call dest fnName args =>
    .store (toRuntimePlace env dest) (.call fnName (args.map (toRuntimeOperand env)))

/-- Unified typeclass for translating `PL` syntactic constructs (`Place`, `Operand`, `Rval`, `Stmt`)
    into the single runtime syntactic category `Expr`. -/
class ToRuntimeExpr (α : Type) where
  toRuntimeExpr : VarEnv → α → Expr

export ToRuntimeExpr (toRuntimeExpr)

instance : ToRuntimeExpr Place := ⟨toRuntimePlace⟩
instance : ToRuntimeExpr Operand := ⟨toRuntimeOperand⟩
instance : ToRuntimeExpr Rval := ⟨toRuntimeRval⟩
instance : ToRuntimeExpr Stmt := ⟨toRuntimeStmt⟩

@[simp] theorem toRuntimeExpr_place (env : VarEnv) (p : Place) :
    toRuntimeExpr env p = toRuntimePlace env p := rfl
@[simp] theorem toRuntimeExpr_operand (env : VarEnv) (o : Operand) :
    toRuntimeExpr env o = toRuntimeOperand env o := rfl
@[simp] theorem toRuntimeExpr_rval (env : VarEnv) (rv : Rval) :
    toRuntimeExpr env rv = toRuntimeRval env rv := rfl
@[simp] theorem toRuntimeExpr_stmt (env : VarEnv) (s : Stmt) :
    toRuntimeExpr env s = toRuntimeStmt env s := rfl

/-! ## Runtime State (`RtState`) and Memory Operations -/

/-- Runtime state in `PL.Iris`: a pair `(fns, heap)` where `fns : FnEnv` is the
    immutable function context and `heap : Mem` is the CompCert-style block memory. -/
structure RtState where
  fns : FnEnv
  heap : Mem

namespace Mem

/-- Look up a block in `heap : Mem`. -/
def get? (heap : Mem) (bi : BlockId) : Option PLVal :=
  Iris.Std.PartialMap.get? (M := MemF) heap bi

/-- Insert or update a block in `heap : Mem`. -/
def set (heap : Mem) (bi : BlockId) (v : PLVal) : Mem :=
  Iris.Std.PartialMap.insert (M := MemF) heap bi v

/-- Remove a block from `heap : Mem`. -/
def erase (heap : Mem) (bi : BlockId) : Mem :=
  Iris.Std.PartialMap.delete (M := MemF) heap bi

/-- Read `sz` cells starting at `addr` in `heap : Mem`. -/
def readSlice (heap : Mem) (addr : Addr) (sz : Nat) : Option PLVal :=
  match Mem.get? heap addr.blockId with
  | some cells => PLVal.getSlice cells addr.offset sz
  | none => none

/-- Write `w` starting at `addr` in `heap : Mem`. -/
def writeSlice (heap : Mem) (addr : Addr) (w : PLVal) : Option Mem :=
  match Mem.get? heap addr.blockId with
  | some cells =>
    match PLVal.setSlice cells addr.offset w with
    | some cells' => some (Mem.set heap addr.blockId cells')
    | none => none
  | none => none

/-- Deterministic fresh block identifier for `heap : Mem` (identical to `PL.State.freshBlock`). -/
def freshBlock (heap : Mem) : BlockId :=
  ({ env := Iris.Std.PartialMap.empty (M := EnvF), mem := heap } : PL.State).freshBlock

/-- Allocate a fresh block initialized to `v` in `heap : Mem`, returning `(bi, heap')`. -/
def allocBlock (heap : Mem) (v : PLVal) : BlockId × Mem :=
  let bi := Mem.freshBlock heap
  (bi, Mem.set heap bi v)

/-- Deallocate a single block `bi` from `heap : Mem`, succeeding iff `bi` is currently allocated. -/
def deallocBlock (heap : Mem) (bi : BlockId) : Option Mem :=
  match Mem.get? heap bi with
  | some _ => some (Mem.erase heap bi)
  | none => none

/-- Deallocate a list of blocks left-to-right, succeeding iff each block is allocated at the time of deallocation. -/
def deallocBlocks (heap : Mem) : List BlockId → Option Mem
  | [] => some heap
  | bi :: rest => do
    let heap' ← Mem.deallocBlock heap bi
    Mem.deallocBlocks heap' rest

@[simp]
theorem get?_freshBlock (heap : Mem) :
    Mem.get? heap (Mem.freshBlock heap) = none :=
  PL.State.getMem?_freshBlock { env := Iris.Std.PartialMap.empty (M := EnvF), mem := heap }

@[simp]
theorem get?_set (heap : Mem) (bi bi' : BlockId) (v : PLVal) :
    Mem.get? (Mem.set heap bi v) bi' = if bi' == bi then some v else Mem.get? heap bi' := by
  exact PL.State.getMem?_setMem { env := Iris.Std.PartialMap.empty (M := EnvF), mem := heap } bi bi' v

@[simp]
theorem get?_erase (heap : Mem) (bi bi' : BlockId) :
    Mem.get? (Mem.erase heap bi) bi' = if bi' == bi then none else Mem.get? heap bi' := by
  exact PL.State.getMem?_eraseMem { env := Iris.Std.PartialMap.empty (M := EnvF), mem := heap } bi bi'

@[ext]
theorem ext {h₁ h₂ : Mem} (h : ∀ bi, Mem.get? h₁ bi = Mem.get? h₂ bi) : h₁ = h₂ :=
  (Iris.Std.LawfulPartialMap.equiv_iff_eq (M := MemF)).mp h

/-- Agreement between `Mem.readSlice` and `PL.State.readSlice`. -/
@[simp]
theorem readSlice_eq_state_readSlice (Ω : PL.State) (addr : Addr) (sz : Nat) :
    Mem.readSlice Ω.mem addr sz = Ω.readSlice addr sz := rfl

/-- Agreement between `Mem.writeSlice` and `PL.State.writeSlice`. -/
theorem writeSlice_eq_state_writeSlice (Ω : PL.State) (addr : Addr) (w : PLVal) :
    Mem.writeSlice Ω.mem addr w = (Ω.writeSlice addr w).map PL.State.mem := by
  simp only [Mem.writeSlice, PL.State.writeSlice, Mem.get?, PL.State.getMem?]
  cases h : Iris.Std.PartialMap.get? (M := MemF) Ω.mem addr.blockId with
  | none => rfl
  | some cells =>
    simp only []
    cases PLVal.setSlice cells addr.offset w <;> rfl

@[simp]
theorem freshBlock_eq_state_freshBlock (Ω : PL.State) :
    Mem.freshBlock Ω.mem = Ω.freshBlock := rfl

end Mem

namespace RtState

/-- Construct a runtime state from a `PL.Prog` and a `PL.State`. -/
def ofProgState (prog : Prog) (Ω : PL.State) : RtState where
  fns := Prog.toFnEnv prog
  heap := Ω.mem

/-- Look up a function declaration in `σ.fns`. -/
def findFun? (σ : RtState) (f : FunName) : Option FunDecl :=
  Iris.Std.PartialMap.get? (M := FnEnvF) σ.fns f

@[simp]
theorem findFun?_ofProgState (prog : Prog) (Ω : PL.State) (f : FunName) :
    (ofProgState prog Ω).findFun? f = prog.findFun? f :=
  Prog.get?_toFnEnv prog f

/-- Read a slice of `sz` cells at `addr` in `σ.heap`. -/
def readSlice (σ : RtState) (addr : Addr) (sz : Nat) : Option PLVal :=
  Mem.readSlice σ.heap addr sz

/-- Write cell array `w` at `addr` in `σ.heap`, preserving `σ.fns`. -/
def writeSlice (σ : RtState) (addr : Addr) (w : PLVal) : Option RtState :=
  (Mem.writeSlice σ.heap addr w).map (fun heap' => { σ with heap := heap' })

end RtState

/-! ## Call Frame Allocation Helpers -/

/-- Allocate fresh parameter blocks for `params` initialized with `args` left-to-right,
    recording bindings in `vmap : VarMap` and returning `(vmap', heap', paramBlocks)`.
    Fails (`none`) if `params.length ≠ args.length` or if any parameter name is already bound in `vmap`. -/
def allocParams (vmap : VarMap) (heap : Mem) :
    List Var → List PLVal → Option (VarMap × Mem × List BlockId)
  | [], [] => some (vmap, heap, [])
  | x :: xs, v :: vs =>
    match Iris.Std.PartialMap.get? (M := VarMapF) vmap x with
    | some _ => none
    | none =>
      let (bi, heap₁) := Mem.allocBlock heap v
      let vmap₁ := Iris.Std.PartialMap.insert (M := VarMapF) vmap x bi
      match allocParams vmap₁ heap₁ xs vs with
      | some (vmap₂, heap₂, bis) => some (vmap₂, heap₂, bi :: bis)
      | none => none
  | _, _ => none

/-- Allocate fresh `.bot`-initialized blocks for `locals : List (Var × Nat)` left-to-right,
    recording bindings in `vmap : VarMap` and returning `(vmap', heap', localBlocks)`.
    Fails (`none`) if any variable name is already bound in `vmap`. -/
def allocLocals (vmap : VarMap) (heap : Mem) :
    List (Var × Nat) → Option (VarMap × Mem × List BlockId)
  | [] => some (vmap, heap, [])
  | (x, sz) :: rest =>
    match Iris.Std.PartialMap.get? (M := VarMapF) vmap x with
    | some _ => none
    | none =>
      let (bi, heap₁) := Mem.allocBlock heap (List.replicate sz .bot)
      let vmap₁ := Iris.Std.PartialMap.insert (M := VarMapF) vmap x bi
      match allocLocals vmap₁ heap₁ rest with
      | some (vmap₂, heap₂, bis) => some (vmap₂, heap₂, bi :: bis)
      | none => none

/-- Complete call-frame setup for a function declaration `fd` and evaluated argument values `argVals` on `heap`:
    1. Allocates parameter blocks (`fd.params` with `argVals`),
    2. Allocates the return variable block (`fd.retVar` with size `fd.retSz`),
    3. Allocates local variable blocks (`fd.locals`).
    Returns `(calleeEnv, heap', paramBlocks ++ localBlocks, retBlock)` where
    `paramBlocks ++ localBlocks` is the exact list of blocks deallocated by `DropVars`. -/
def initCallFrame (heap : Mem) (fd : FunDecl) (argVals : List PLVal) :
    Option (VarEnv × Mem × List BlockId × BlockId) := do
  let emptyMap : VarMap := Iris.Std.PartialMap.empty (M := VarMapF)
  let (vmap₁, heap₁, paramBlocks) ← allocParams emptyMap heap fd.params argVals
  let (vmap₂, heap₂, retAndLocalBlocks) ← allocLocals vmap₁ heap₁ ((fd.retVar, fd.retSz) :: fd.locals)
  match retAndLocalBlocks with
  | retBlock :: localBlocks =>
    let calleeEnv : VarEnv := fun x => Iris.Std.PartialMap.get? (M := VarMapF) vmap₂ x
    some (calleeEnv, heap₂, paramBlocks ++ localBlocks, retBlock)
  | [] => none

/-- Pop a call frame upon catching `.eff .ret` in `callWrap localBlocks retBlock retSz`:
    1. Deallocates `localBlocks` (`paramBlocks ++ localBlocks`, matching `DropVars`),
    2. Reads `retSz` cells from `⟨retBlock, 0⟩`,
    3. Deallocates `retBlock` (matching `PopReturn`).
    Returns `(v_ret, heap')`. -/
def popCallFrame (heap : Mem) (localBlocks : List BlockId) (retBlock : BlockId) (retSz : Nat) :
    Option (PLVal × Mem) := do
  let heap₁ ← Mem.deallocBlocks heap localBlocks
  let v_ret ← Mem.readSlice heap₁ ⟨retBlock, 0⟩ retSz
  let heap₂ ← Mem.deallocBlock heap₁ retBlock
  some (v_ret, heap₂)

end LeanDev.PL.Iris
