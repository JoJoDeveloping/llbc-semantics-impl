/-
  Runtime Expression Syntax, Evaluation Context Items, Runtime State, and
  `toRuntimeExpr` Translation for the Small-Step Semantics of `PL`.
-/
import LeanDev.PL.Syntax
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
    evaluation contexts until caught by `loop`, `callWrap`, `onUnwind`, or `threadRoot`. -/
inductive Effect where
  | panic   -- unwinding panic (intercepted by `Expr.onUnwind` and `threadRoot`)
  | abort   -- non-unwinding process/thread abort (never caught)
  | ret
  | brk (i : Nat)
  | cont (i : Nat)
  deriving DecidableEq, Repr, Inhabited

/-- Alias for unwinding panic (`Effect.panic`). -/
@[match_pattern] abbrev Effect.unwind : Effect := .panic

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

/-- Alias for the unwinding panic effect value `.eff .panic`. -/
@[match_pattern] abbrev unwind : RtVal := .eff .panic

/-- The non-unwinding abort effect value `.eff .abort`. -/
@[match_pattern] abbrev abort : RtVal := .eff .abort

/-- The break effect value `.eff (.brk i)`. -/
@[match_pattern] abbrev brk (i : Nat) : RtVal := .eff (.brk i)

/-- The continue effect value `.eff (.cont i)`. -/
@[match_pattern] abbrev cont (i : Nat) : RtVal := .eff (.cont i)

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
  /-- Intermediate non-atomic read completion (`endLoad a sz`): holds `sz` active read locks at `a`
      and completes the 2-step non-atomic read returning `.val (.val vs)`. -/
  | endLoad (a : Addr) (sz : Nat)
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
  /-- Intermediate non-atomic write completion (`endStore a v`): holds exclusive write locks at `[a, a + v.length)`
      and completes the 2-step non-atomic store returning `.val .unit`. -/
  | endStore (a : Addr) (v : PLVal)
  /-- Heap block allocation (`alloc sz`): allocates a fresh `sz`-cell `.bot`-initialized block
      and returns `.val [.ptr ⟨bi, 0⟩]`. Used for `Stmt.alloc`. -/
  | alloc (sz : Nat)
  /-- Dynamic heap block allocation (`allocDyn e`): evaluates `e` to `[.lit (.int n)]` with `0 ≤ n`,
      allocates a fresh `n.toNat`-cell `.bot`-initialized block, and returns `.val [.ptr ⟨bi, 0⟩]`. -/
  | allocDyn (e : Expr)
  /-- Heap block deallocation (`free e`): evaluates `e` to `[.ptr ⟨bi, 0⟩]`,
      deallocates block `bi` from the heap, and returns `.val .unit`. Used for `Stmt.free`. -/
  | free (e : Expr)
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
  /-- 1-step atomic single-cell load (`atomicLoad e_ptr`): evaluates `e_ptr` to `[.ptr addr]`,
      requires `mc.state = .idle` at `addr`, and returns `.val (.val [mc.val])`. -/
  | atomicLoad (e_ptr : Expr)
  /-- 1-step atomic single-cell store (`atomicStore e_ptr e_val`): evaluates `e_ptr` then `e_val`
      left-to-right, requires `mc.state = .idle` at `addr`, writes `{ val := c, state := .idle }`,
      and returns `.val .unit`. -/
  | atomicStore (e_ptr e_val : Expr)
  /-- 1-step atomic single-cell compare-and-swap (`cas e_ptr e_exp e_des`): evaluates sub-expressions
      left-to-right, requires `mc.state = .idle` at `addr`, conditionally writes `c_des`,
      and returns `[Cell.true]` or `[Cell.false]`. -/
  | cas (e_ptr e_exp e_des : Expr)
  /-- Detached thread fork (`forkDetached fnName args`): evaluates `args` left-to-right
      and forks `Expr.call fnName args`, returning `.val .unit`. -/
  | forkDetached (fnName : FunName) (args : List Expr)
  /-- Channel-backed thread fork (`forkChan e_chan fnName args`): evaluates `e_chan` then `args`
      left-to-right and forks `Expr.threadRoot a_chan (Expr.call fnName args)`, returning `.val .unit`. -/
  | forkChan (e_chan : Expr) (fnName : FunName) (args : List Expr)
  /-- Channel-backed child thread root (`threadRoot a_chan e`): catches normal return values
      or `.eff .panic` (non-bubbling!) and writes the outcome + completion flag to `a_chan`. -/
  | threadRoot (a_chan : Addr) (e : Expr)
  /-- Call-unwind handler (`onUnwind e_call e_unwind`): evaluates `e_call`; on `.val (.val v)`
      returns `.val (.val v)`, on `.val (.eff .panic)` steps to `e_unwind`, and on any other
      `.val (.eff eff)` (`eff ≠ .panic`, e.g. `.abort`) bubbles `.val (.eff eff)`. -/
  | onUnwind (e_call e_unwind : Expr)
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
@[simp] theorem toVal_endLoad (a : Addr) (sz : Nat) :
    (Iris.ProgramLogic.toVal (Expr.endLoad a sz) : Option RtVal) = none := rfl
@[simp] theorem toVal_splat (e₀ e₁ : Expr) :
    (Iris.ProgramLogic.toVal (Expr.splat e₀ e₁) : Option RtVal) = none := rfl
@[simp] theorem toVal_unop (op : UnOp) (e : Expr) :
    (Iris.ProgramLogic.toVal (Expr.unop op e) : Option RtVal) = none := rfl
@[simp] theorem toVal_binop (op : BinOp) (e₀ e₁ : Expr) :
    (Iris.ProgramLogic.toVal (Expr.binop op e₀ e₁) : Option RtVal) = none := rfl
@[simp] theorem toVal_store (e₁ e₂ : Expr) :
    (Iris.ProgramLogic.toVal (Expr.store e₁ e₂) : Option RtVal) = none := rfl
@[simp] theorem toVal_endStore (a : Addr) (v : PLVal) :
    (Iris.ProgramLogic.toVal (Expr.endStore a v) : Option RtVal) = none := rfl
@[simp] theorem toVal_alloc (sz : Nat) :
    (Iris.ProgramLogic.toVal (Expr.alloc sz) : Option RtVal) = none := rfl
@[simp] theorem toVal_allocDyn (e : Expr) :
    (Iris.ProgramLogic.toVal (Expr.allocDyn e) : Option RtVal) = none := rfl
@[simp] theorem toVal_free (e : Expr) :
    (Iris.ProgramLogic.toVal (Expr.free e) : Option RtVal) = none := rfl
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
@[simp] theorem toVal_atomicLoad (e_ptr : Expr) :
    (Iris.ProgramLogic.toVal (Expr.atomicLoad e_ptr) : Option RtVal) = none := rfl
@[simp] theorem toVal_atomicStore (e_ptr e_val : Expr) :
    (Iris.ProgramLogic.toVal (Expr.atomicStore e_ptr e_val) : Option RtVal) = none := rfl
@[simp] theorem toVal_cas (e_ptr e_exp e_des : Expr) :
    (Iris.ProgramLogic.toVal (Expr.cas e_ptr e_exp e_des) : Option RtVal) = none := rfl
@[simp] theorem toVal_forkDetached (fnName : FunName) (args : List Expr) :
    (Iris.ProgramLogic.toVal (Expr.forkDetached fnName args) : Option RtVal) = none := rfl
@[simp] theorem toVal_forkChan (e_chan : Expr) (fnName : FunName) (args : List Expr) :
    (Iris.ProgramLogic.toVal (Expr.forkChan e_chan fnName args) : Option RtVal) = none := rfl
@[simp] theorem toVal_threadRoot (a_chan : Addr) (e : Expr) :
    (Iris.ProgramLogic.toVal (Expr.threadRoot a_chan e) : Option RtVal) = none := rfl
@[simp] theorem toVal_onUnwind (e_call e_unwind : Expr) :
    (Iris.ProgramLogic.toVal (Expr.onUnwind e_call e_unwind) : Option RtVal) = none := rfl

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
  | allocDyn
  | free
  | output
  | seq (e₁ : Expr)
  | ite (e₀ e₁ : Expr)
  | loop (body : Expr)
  | callArg (fnName : FunName) (before : List PLVal) (after : List Expr)
  | callWrap (localBlocks : List BlockId) (retBlock : BlockId) (retSz : Nat)
  | atomicLoadCtx
  | atomicStorePtrCtx (e_val : Expr)
  | atomicStoreValCtx (v_ptr : PLVal)
  | casPtrCtx (e_exp e_des : Expr)
  | casExpCtx (v_ptr : PLVal) (e_des : Expr)
  | casDesCtx (v_ptr v_exp : PLVal)
  | forkDetachedCtx (fnName : FunName) (before : List PLVal) (after : List Expr)
  | forkChanChanCtx (fnName : FunName) (args : List Expr)
  | forkChanArgCtx (v_chan : PLVal) (fnName : FunName) (before : List PLVal) (after : List Expr)
  | threadRootCtx (a_chan : Addr)
  | onUnwind (e_unwind : Expr)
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
  | .allocDyn => .allocDyn e
  | .free => .free e
  | .output => .output e
  | .seq e₁ => .seq e e₁
  | .ite e₀ e₁ => .ite e e₀ e₁
  | .loop body => .loop e body
  | .callArg fnName before after => .call fnName (valExprs before ++ e :: after)
  | .callWrap localBlocks retBlock retSz => .callWrap localBlocks retBlock retSz e
  | .atomicLoadCtx => .atomicLoad e
  | .atomicStorePtrCtx e_val => .atomicStore e e_val
  | .atomicStoreValCtx v_ptr => .atomicStore (.val (.val v_ptr)) e
  | .casPtrCtx e_exp e_des => .cas e e_exp e_des
  | .casExpCtx v_ptr e_des => .cas (.val (.val v_ptr)) e e_des
  | .casDesCtx v_ptr v_exp => .cas (.val (.val v_ptr)) (.val (.val v_exp)) e
  | .forkDetachedCtx fnName before after => .forkDetached fnName (valExprs before ++ e :: after)
  | .forkChanChanCtx fnName args => .forkChan e fnName args
  | .forkChanArgCtx v_chan fnName before after =>
    .forkChan (.val (.val v_chan)) fnName (valExprs before ++ e :: after)
  | .threadRootCtx a_chan => .threadRoot a_chan e
  | .onUnwind e_unwind => .onUnwind e e_unwind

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
  | .abort => .val (.eff .abort)
  | .loop s =>
    let body := toRuntimeStmt env s
    .loop body body
  | .brk i => .val (.eff (.brk i))
  | .cont i => .val (.eff (.cont i))
  | .call dest fnName args onUnwind =>
    let e_call := .store (toRuntimePlace env dest) (.call fnName (args.map (toRuntimeOperand env)))
    match onUnwind with
    | .panic => e_call
    | _ => .onUnwind e_call (toRuntimeStmt env onUnwind)
  | .alloc dest sz =>
    .store (toRuntimePlace env dest) (.alloc sz)
  | .allocDyn dest sz =>
    .store (toRuntimePlace env dest) (.allocDyn (toRuntimeOperand env sz))
  | .free ptr =>
    .free (toRuntimeOperand env ptr)
  | .atomicLoad dest ptr =>
    .store (toRuntimePlace env dest) (.atomicLoad (toRuntimeOperand env ptr))
  | .atomicStore ptr val =>
    .atomicStore (toRuntimeOperand env ptr) (toRuntimeOperand env val)
  | .cas dest ptr exp des =>
    .store (toRuntimePlace env dest)
      (.cas (toRuntimeOperand env ptr) (toRuntimeOperand env exp) (toRuntimeOperand env des))
  | .fork fnName args none =>
    .forkDetached fnName (args.map (toRuntimeOperand env))
  | .fork fnName args (some op_c) =>
    .forkChan (toRuntimeOperand env op_c) fnName (args.map (toRuntimeOperand env))

/-! ## Non-Atomic Access States and Runtime Memory (`PosNat`, `AccessState`, `MemCell`, `RtMem`) -/

/-- Strictly positive natural numbers (`n ≥ 1`), used for concurrent non-atomic reader counts. -/
abbrev PosNat := { n : Nat // 0 < n }

/-- Per-cell non-atomic access state for race detection in `PL.Iris`. -/
inductive AccessState where
  /-- 0 active readers, 0 active writers. -/
  | idle
  /-- `n ≥ 1` concurrent non-atomic readers active on this cell. -/
  | reading (n : PosNat)
  /-- 1 exclusive non-atomic writer active on this cell. -/
  | writing
  deriving DecidableEq, Repr, Inhabited

namespace AccessState

/-- Advance `AccessState` on `beginLoadS` (`idle ↦ reading 1`, `reading n ↦ reading (n + 1)`, `writing ↦ none`). -/
def beginRead? : AccessState → Option AccessState
  | .idle => some (.reading ⟨1, Nat.zero_lt_one⟩)
  | .reading n => some (.reading ⟨n.val + 1, Nat.succ_pos _⟩)
  | .writing => none

/-- Advance `AccessState` on `endLoadS` (`reading 1 ↦ idle`, `reading (k + 2) ↦ reading (k + 1)`, else `none`). -/
def endRead? : AccessState → Option AccessState
  | .reading ⟨n, hn⟩ =>
    match n with
    | 0 => False.elim (Nat.lt_irrefl 0 hn)
    | 1 => some .idle
    | k + 2 => some (.reading ⟨k + 1, Nat.succ_pos _⟩)
  | _ => none

/-- Advance `AccessState` on `beginStoreS` (`idle ↦ writing`, else `none`). -/
def beginWrite? : AccessState → Option AccessState
  | .idle => some .writing
  | _ => none

@[simp] theorem beginRead?_idle : beginRead? .idle = some (.reading ⟨1, Nat.zero_lt_one⟩) := rfl
@[simp] theorem beginRead?_reading (n : PosNat) :
    beginRead? (.reading n) = some (.reading ⟨n.val + 1, Nat.succ_pos _⟩) := rfl
@[simp] theorem beginRead?_writing : beginRead? .writing = none := rfl

@[simp] theorem endRead?_idle : endRead? .idle = none := rfl
@[simp] theorem endRead?_writing : endRead? .writing = none := rfl
@[simp] theorem endRead?_reading_one (h : 0 < 1) :
    endRead? (.reading ⟨1, h⟩) = some .idle := rfl
@[simp] theorem endRead?_reading_add_two (k : Nat) (h : 0 < k + 2) :
    endRead? (.reading ⟨k + 2, h⟩) = some (.reading ⟨k + 1, Nat.succ_pos _⟩) := rfl

theorem endRead?_reading (n : PosNat) :
    endRead? (.reading n) = some (if h : n.val = 1 then .idle else .reading ⟨n.val - 1, by
      have := n.property; omega⟩) := by
  rcases n with ⟨_ | _ | k, hn⟩
  · exact absurd hn (Nat.lt_irrefl 0)
  · rfl
  · simp [endRead?]

@[simp] theorem beginWrite?_idle : beginWrite? .idle = some .writing := rfl
@[simp] theorem beginWrite?_reading (n : PosNat) : beginWrite? (.reading n) = none := rfl
@[simp] theorem beginWrite?_writing : beginWrite? .writing = none := rfl

end AccessState

/-- A runtime memory cell pairing a `PL.Cell` value with its `AccessState`. -/
structure MemCell where
  val : Cell
  state : AccessState := .idle
  deriving DecidableEq, Repr, Inhabited

namespace MemCell

/-- Begin a non-atomic read on a single `MemCell`. -/
def beginRead? (mc : MemCell) : Option MemCell :=
  mc.state.beginRead?.map fun s' => { mc with state := s' }

/-- End a non-atomic read on a single `MemCell`, returning `(mc.val, mc')`. -/
def endRead? (mc : MemCell) : Option (Cell × MemCell) :=
  mc.state.endRead?.map fun s' => (mc.val, { mc with state := s' })

/-- Begin a non-atomic write on a single `MemCell` (requiring `.idle`). -/
def beginWrite? (mc : MemCell) : Option MemCell :=
  mc.state.beginWrite?.map fun s' => { mc with state := s' }

/-- End a non-atomic write on a single `MemCell` (requiring `.writing`), writing `c'`. -/
def endWrite? (mc : MemCell) (c' : Cell) : Option MemCell :=
  match mc.state with
  | .writing => some { val := c', state := .idle }
  | _ => none

theorem beginRead?_val (mc mc' : MemCell) (h : mc.beginRead? = some mc') :
    mc'.val = mc.val := by
  simp only [beginRead?, Option.map_eq_some_iff] at h
  rcases h with ⟨s', _, rfl⟩; rfl

theorem endRead?_val (mc mc' : MemCell) (c : Cell) (h : mc.endRead? = some (c, mc')) :
    c = mc.val ∧ mc'.val = mc.val := by
  simp only [endRead?, Option.map_eq_some_iff, Prod.mk.injEq] at h
  rcases h with ⟨s', _, rfl, rfl⟩; exact ⟨rfl, rfl⟩

theorem endWrite?_writing (c₀ c' : Cell) :
    MemCell.endWrite? { val := c₀, state := .writing } c' = some { val := c', state := .idle } := rfl

end MemCell

/-- Runtime block memory in `PL.Iris`, storing `List MemCell` per block. -/
abbrev RtMem := MemF (List MemCell)

instance : EmptyCollection RtMem := inferInstanceAs (EmptyCollection (MemF (List MemCell)))

namespace RtMem

/-- Convert a `PL.Cell` into an idle `MemCell`. -/
def cellOfIdle (c : Cell) : MemCell := { val := c, state := .idle }

/-- Convert a `PLVal` into a list of idle `MemCell`s. -/
def ofPLVal (vs : PLVal) : List MemCell := vs.map cellOfIdle

/-- Erase `AccessState` from a `List MemCell`, recovering a `PLVal`. -/
def toPLVal (mcs : List MemCell) : PLVal := mcs.map MemCell.val

@[simp] theorem toPLVal_ofPLVal (vs : PLVal) : toPLVal (ofPLVal vs) = vs := by
  induction vs with
  | nil => rfl
  | cons c vs ih => simp [toPLVal, ofPLVal, cellOfIdle] at ih ⊢; exact ih

@[simp] theorem length_ofPLVal (vs : PLVal) : (ofPLVal vs).length = vs.length := List.length_map ..
@[simp] theorem length_toPLVal (mcs : List MemCell) : (toPLVal mcs).length = mcs.length := List.length_map ..

/-- Convert a pure `PL.Mem` into an all-idle `RtMem`. -/
def ofMem (m : Mem) : RtMem :=
  Iris.Std.PartialMap.map (M := MemF) ofPLVal m

/-- Erase `AccessState` from every cell in `RtMem`, recovering `PL.Mem`. -/
def eraseAccessState (m : RtMem) : Mem :=
  Iris.Std.PartialMap.map (M := MemF) toPLVal m

/-- Look up a block in `heap : RtMem`. -/
def get? (heap : RtMem) (bi : BlockId) : Option (List MemCell) :=
  Iris.Std.PartialMap.get? (M := MemF) heap bi

/-- Insert or update a block in `heap : RtMem`. -/
def set (heap : RtMem) (bi : BlockId) (mcs : List MemCell) : RtMem :=
  Iris.Std.PartialMap.insert (M := MemF) heap bi mcs

/-- Remove a block from `heap : RtMem`. -/
def erase (heap : RtMem) (bi : BlockId) : RtMem :=
  Iris.Std.PartialMap.delete (M := MemF) heap bi

@[simp] theorem get?_empty (bi : BlockId) : RtMem.get? (∅ : RtMem) bi = none :=
  Iris.Std.LawfulPartialMap.get?_empty (M := MemF) bi

@[simp] theorem get?_ofMem (m : Mem) (bi : BlockId) :
    RtMem.get? (ofMem m) bi = (Iris.Std.PartialMap.get? (M := MemF) m bi).map ofPLVal :=
  Iris.Std.LawfulPartialMap.get?_map (M := MemF)

@[simp] theorem get?_eraseAccessState (m : RtMem) (bi : BlockId) :
    Iris.Std.PartialMap.get? (M := MemF) (eraseAccessState m) bi = (RtMem.get? m bi).map toPLVal :=
  Iris.Std.LawfulPartialMap.get?_map (M := MemF)

@[ext]
theorem ext {h₁ h₂ : RtMem} (h : ∀ bi, RtMem.get? h₁ bi = RtMem.get? h₂ bi) : h₁ = h₂ :=
  (Iris.Std.LawfulPartialMap.equiv_iff_eq (M := MemF)).mp h

@[simp] theorem eraseAccessState_ofMem (m : Mem) : eraseAccessState (ofMem m) = m := by
  apply (Iris.Std.LawfulPartialMap.equiv_iff_eq (M := MemF)).mp
  intro bi
  rw [get?_eraseAccessState, get?_ofMem]
  cases Iris.Std.PartialMap.get? (M := MemF) m bi <;> simp

@[simp] theorem ofMem_empty : ofMem (∅ : Mem) = (∅ : RtMem) := by
  ext bi; simp [Iris.Std.LawfulPartialMap.get?_empty (M := MemF)]

@[simp] theorem eraseAccessState_empty : eraseAccessState (∅ : RtMem) = (∅ : Mem) := by
  apply (Iris.Std.LawfulPartialMap.equiv_iff_eq (M := MemF)).mp
  intro bi
  rw [get?_eraseAccessState, get?_empty]
  simp [Iris.Std.LawfulPartialMap.get?_empty (M := MemF)]

private def listMaxBlock : List (BlockId × List MemCell) → BlockId
  | [] => 0
  | (bi, _) :: xs => max (bi + 1) (listMaxBlock xs)

private theorem block_lt_listMaxBlock {xs : List (BlockId × List MemCell)} {bi : BlockId}
    {mcs : List MemCell} (hmem : (bi, mcs) ∈ xs) :
    bi < listMaxBlock xs := by
  induction xs with
  | nil => nomatch hmem
  | cons hd tl ih =>
    rcases List.mem_cons.mp hmem with rfl | htl
    · exact Nat.lt_of_lt_of_le (Nat.lt_succ_self bi) (Nat.le_max_left _ _)
    · exact Nat.lt_of_lt_of_le (ih htl) (Nat.le_max_right _ _)

/-- Deterministic fresh block identifier for `heap : RtMem`. -/
def freshBlock (heap : RtMem) : BlockId :=
  listMaxBlock (Iris.Std.FiniteMap.toList (M := MemF) heap)

@[simp]
theorem get?_freshBlock (heap : RtMem) :
    RtMem.get? heap (RtMem.freshBlock heap) = none := by
  cases h : RtMem.get? heap (RtMem.freshBlock heap) with
  | none => rfl
  | some mcs =>
    have hmem := (Iris.Std.LawfulFiniteMap.toList_get (M := MemF) (m := heap)
      (k := RtMem.freshBlock heap) (v := mcs)).mpr h
    exact False.elim (Nat.lt_irrefl _ (block_lt_listMaxBlock hmem))

@[simp]
theorem get?_set (heap : RtMem) (bi bi' : BlockId) (mcs : List MemCell) :
    RtMem.get? (RtMem.set heap bi mcs) bi' = if bi' == bi then some mcs else RtMem.get? heap bi' := by
  change Iris.Std.PartialMap.get? (M := MemF) (Iris.Std.PartialMap.insert (M := MemF) heap bi mcs) bi' = _
  rw [Iris.Std.LawfulPartialMap.get?_insert (M := MemF)]
  by_cases h : bi = bi'
  · subst h; simp
  · simp [h, beq_false_of_ne (Ne.symm h), RtMem.get?]

@[simp]
theorem get?_erase (heap : RtMem) (bi bi' : BlockId) :
    RtMem.get? (RtMem.erase heap bi) bi' = if bi' == bi then none else RtMem.get? heap bi' := by
  change Iris.Std.PartialMap.get? (M := MemF) (Iris.Std.PartialMap.delete (M := MemF) heap bi) bi' = _
  rw [Iris.Std.LawfulPartialMap.get?_delete (M := MemF)]
  by_cases h : bi = bi'
  · subst h; simp
  · simp [h, beq_false_of_ne (Ne.symm h), RtMem.get?]

/-- Allocate a fresh all-idle block initialized to `v` in `heap : RtMem`, returning `(bi, heap')`. -/
def allocBlock (heap : RtMem) (v : PLVal) : BlockId × RtMem :=
  let bi := RtMem.freshBlock heap
  (bi, RtMem.set heap bi (ofPLVal v))

/-- Predicate checking that every cell in a block is `.idle`. -/
def allIdle (blk : List MemCell) : Bool :=
  blk.all (fun mc => mc.state == .idle)

theorem allIdle_eq_true_iff {blk : List MemCell} :
    allIdle blk = true ↔ ∀ mc ∈ blk, mc.state = .idle := by
  simp [allIdle, List.all_eq_true, beq_iff_eq]

/-- Deallocate a single block `bi` from `heap : RtMem`, succeeding iff `bi` is allocated
    and every cell in the block has `state = .idle`. -/
def deallocBlock (heap : RtMem) (bi : BlockId) : Option RtMem :=
  match RtMem.get? heap bi with
  | some blk => if allIdle blk then some (RtMem.erase heap bi) else none
  | none => none

/-- Deallocate a list of blocks left-to-right, succeeding iff each block is allocated and all-idle. -/
def deallocBlocks (heap : RtMem) : List BlockId → Option RtMem
  | [] => some heap
  | bi :: rest => do
    let heap' ← RtMem.deallocBlock heap bi
    RtMem.deallocBlocks heap' rest

/-- Begin reading a prefix of `sz` cells in `mcs`. -/
def beginReadPrefix (mcs : List MemCell) (sz : Nat) : Option (List MemCell) :=
  match sz with
  | 0 => some mcs
  | sz + 1 =>
    match mcs with
    | [] => none
    | mc :: rest => do
      let mc' ← mc.beginRead?
      let rest' ← beginReadPrefix rest sz
      some (mc' :: rest')
termination_by structural sz

/-- Begin reading `sz` cells starting at offset `off` in `mcs` (at `sz = 0`, checks `off ≤ mcs.length`). -/
def beginReadSliceList (mcs : List MemCell) (off sz : Nat) : Option (List MemCell) :=
  match off with
  | 0 => beginReadPrefix mcs sz
  | off + 1 =>
    match mcs with
    | [] => none
    | mc :: rest => (beginReadSliceList rest off sz).map (mc :: ·)
termination_by structural off

/-- End reading a prefix of `sz` cells in `mcs`, returning `(vs, mcs')`. -/
def endReadPrefix (mcs : List MemCell) (sz : Nat) : Option (PLVal × List MemCell) :=
  match sz with
  | 0 => some ([], mcs)
  | sz + 1 =>
    match mcs with
    | [] => none
    | mc :: rest => do
      let (c, mc') ← mc.endRead?
      let (vs, rest') ← endReadPrefix rest sz
      some (c :: vs, mc' :: rest')
termination_by structural sz

/-- End reading `sz` cells starting at offset `off` in `mcs`, returning `(vs, mcs')`. -/
def endReadSliceList (mcs : List MemCell) (off sz : Nat) : Option (PLVal × List MemCell) :=
  match off with
  | 0 => endReadPrefix mcs sz
  | off + 1 =>
    match mcs with
    | [] => none
    | mc :: rest => (endReadSliceList rest off sz).map (fun (vs, rest') => (vs, mc :: rest'))
termination_by structural off

/-- Begin writing a prefix of `sz` cells in `mcs` (requiring all `state = .idle`). -/
def beginWritePrefix (mcs : List MemCell) (sz : Nat) : Option (List MemCell) :=
  match sz with
  | 0 => some mcs
  | sz + 1 =>
    match mcs with
    | [] => none
    | mc :: rest => do
      let mc' ← mc.beginWrite?
      let rest' ← beginWritePrefix rest sz
      some (mc' :: rest')
termination_by structural sz

/-- Begin writing `sz` cells starting at offset `off` in `mcs`. -/
def beginWriteSliceList (mcs : List MemCell) (off sz : Nat) : Option (List MemCell) :=
  match off with
  | 0 => beginWritePrefix mcs sz
  | off + 1 =>
    match mcs with
    | [] => none
    | mc :: rest => (beginWriteSliceList rest off sz).map (mc :: ·)
termination_by structural off

/-- End writing `v` into a prefix of `mcs` (requiring all `state = .writing`). -/
def endWritePrefix (mcs : List MemCell) (v : PLVal) : Option (List MemCell) :=
  match v with
  | [] => some mcs
  | c :: rest =>
    match mcs with
    | [] => none
    | mc :: mcs' => do
      let mc' ← mc.endWrite? c
      let rest' ← endWritePrefix mcs' rest
      some (mc' :: rest')
termination_by structural v

/-- End writing `v` starting at offset `off` in `mcs`. -/
def endWriteSliceList (mcs : List MemCell) (off : Nat) (v : PLVal) : Option (List MemCell) :=
  match off with
  | 0 => endWritePrefix mcs v
  | off + 1 =>
    match mcs with
    | [] => none
    | mc :: rest => (endWriteSliceList rest off v).map (mc :: ·)
termination_by structural off

/-- Begin a non-atomic slice read of `sz` cells at `addr` in `heap : RtMem`. -/
def beginReadSlice (heap : RtMem) (addr : Addr) (sz : Nat) : Option RtMem :=
  match RtMem.get? heap addr.blockId with
  | some mcs => (beginReadSliceList mcs addr.offset sz).map (RtMem.set heap addr.blockId)
  | none => none

/-- End a non-atomic slice read of `sz` cells at `addr` in `heap : RtMem`. -/
def endReadSlice (heap : RtMem) (addr : Addr) (sz : Nat) : Option (PLVal × RtMem) :=
  match RtMem.get? heap addr.blockId with
  | some mcs =>
    (endReadSliceList mcs addr.offset sz).map fun (vs, mcs') =>
      (vs, RtMem.set heap addr.blockId mcs')
  | none => none

/-- Begin a non-atomic slice write of `sz` cells at `addr` in `heap : RtMem`. -/
def beginWriteSlice (heap : RtMem) (addr : Addr) (sz : Nat) : Option RtMem :=
  match RtMem.get? heap addr.blockId with
  | some mcs => (beginWriteSliceList mcs addr.offset sz).map (RtMem.set heap addr.blockId)
  | none => none

/-- End a non-atomic slice write of `v` at `addr` in `heap : RtMem`. -/
def endWriteSlice (heap : RtMem) (addr : Addr) (v : PLVal) : Option RtMem :=
  match RtMem.get? heap addr.blockId with
  | some mcs => (endWriteSliceList mcs addr.offset v).map (RtMem.set heap addr.blockId)
  | none => none

end RtMem

/-! ## Runtime State (`RtState`) and Legacy `Mem` Helpers -/

/-- Runtime state in `PL.Iris`: a pair `(fns, heap)` where `fns : FnEnv` is the
    immutable function context and `heap : RtMem` is the race-detecting block memory. -/
structure RtState where
  fns : FnEnv
  heap : RtMem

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

@[simp]
theorem freshBlock_eq_state_freshBlock (Ω : PL.State) :
    Mem.freshBlock Ω.mem = Ω.freshBlock := rfl

end Mem

namespace RtState

/-- Look up a function declaration in `σ.fns`. -/
def findFun? (σ : RtState) (f : FunName) : Option FunDecl :=
  Iris.Std.PartialMap.get? (M := FnEnvF) σ.fns f

/-- Begin a non-atomic slice read of `sz` cells at `addr` in `σ.heap`, preserving `σ.fns`. -/
def beginReadSlice (σ : RtState) (addr : Addr) (sz : Nat) : Option RtState :=
  (RtMem.beginReadSlice σ.heap addr sz).map (fun heap' => { σ with heap := heap' })

/-- End a non-atomic slice read of `sz` cells at `addr` in `σ.heap`, preserving `σ.fns`. -/
def endReadSlice (σ : RtState) (addr : Addr) (sz : Nat) : Option (PLVal × RtState) :=
  (RtMem.endReadSlice σ.heap addr sz).map (fun (vs, heap') => (vs, { σ with heap := heap' }))

/-- Begin a non-atomic slice write of `sz` cells at `addr` in `σ.heap`, preserving `σ.fns`. -/
def beginWriteSlice (σ : RtState) (addr : Addr) (sz : Nat) : Option RtState :=
  (RtMem.beginWriteSlice σ.heap addr sz).map (fun heap' => { σ with heap := heap' })

/-- End a non-atomic slice write of `w` at `addr` in `σ.heap`, preserving `σ.fns`. -/
def endWriteSlice (σ : RtState) (addr : Addr) (w : PLVal) : Option RtState :=
  (RtMem.endWriteSlice σ.heap addr w).map (fun heap' => { σ with heap := heap' })

end RtState

/-! ## Call Frame Allocation Helpers -/

/-- Allocate fresh parameter blocks for `params` initialized with all-idle `args` left-to-right,
    recording bindings in `vmap : VarMap` and returning `(vmap', heap', paramBlocks)`.
    Fails (`none`) if `params.length ≠ args.length` or if any parameter name is already bound in `vmap`. -/
def allocParams (vmap : VarMap) (heap : RtMem) :
    List Var → List PLVal → Option (VarMap × RtMem × List BlockId)
  | [], [] => some (vmap, heap, [])
  | x :: xs, v :: vs =>
    match Iris.Std.PartialMap.get? (M := VarMapF) vmap x with
    | some _ => none
    | none =>
      let (bi, heap₁) := RtMem.allocBlock heap v
      let vmap₁ := Iris.Std.PartialMap.insert (M := VarMapF) vmap x bi
      match allocParams vmap₁ heap₁ xs vs with
      | some (vmap₂, heap₂, bis) => some (vmap₂, heap₂, bi :: bis)
      | none => none
  | _, _ => none

/-- Allocate fresh `.bot` (all-idle) blocks for `locals : List (Var × Nat)` left-to-right,
    recording bindings in `vmap : VarMap` and returning `(vmap', heap', localBlocks)`.
    Fails (`none`) if any variable name is already bound in `vmap`. -/
def allocLocals (vmap : VarMap) (heap : RtMem) :
    List (Var × Nat) → Option (VarMap × RtMem × List BlockId)
  | [] => some (vmap, heap, [])
  | (x, sz) :: rest =>
    match Iris.Std.PartialMap.get? (M := VarMapF) vmap x with
    | some _ => none
    | none =>
      let (bi, heap₁) := RtMem.allocBlock heap (List.replicate sz .bot)
      let vmap₁ := Iris.Std.PartialMap.insert (M := VarMapF) vmap x bi
      match allocLocals vmap₁ heap₁ rest with
      | some (vmap₂, heap₂, bis) => some (vmap₂, heap₂, bi :: bis)
      | none => none

/-- Complete call-frame setup for a function declaration `fd` and evaluated argument values `argVals` on `heap`:
    1. Allocates all-idle parameter blocks (`fd.params` with `argVals`),
    2. Allocates the all-idle return variable block (`fd.retVar` with size `fd.retSz`),
    3. Allocates all-idle local variable blocks (`fd.locals`).
    Returns `(calleeEnv, heap', paramBlocks ++ localBlocks, retBlock)`. -/
def initCallFrame (heap : RtMem) (fd : FunDecl) (argVals : List PLVal) :
    Option (VarEnv × RtMem × List BlockId × BlockId) := do
  let emptyMap : VarMap := Iris.Std.PartialMap.empty (M := VarMapF)
  let (vmap₁, heap₁, paramBlocks) ← allocParams emptyMap heap fd.params argVals
  let (vmap₂, heap₂, retAndLocalBlocks) ← allocLocals vmap₁ heap₁ ((fd.retVar, fd.retSz) :: fd.locals)
  match retAndLocalBlocks with
  | retBlock :: localBlocks =>
    let calleeEnv : VarEnv := fun x => Iris.Std.PartialMap.get? (M := VarMapF) vmap₂ x
    some (calleeEnv, heap₂, paramBlocks ++ localBlocks, retBlock)
  | [] => none

/-- Pop a call frame upon catching `.eff .ret` in `callWrap localBlocks retBlock retSz`:
    1. Deallocates `localBlocks` (requiring all cells in each block to have `state = .idle`),
    2. Reads `retSz` cells from `⟨retBlock, 0⟩` and requires all cells in `retBlock` to have `state = .idle`,
    3. Deallocates `retBlock`.
    Returns `(v_ret, heap')`. -/
def popCallFrame (heap : RtMem) (localBlocks : List BlockId) (retBlock : BlockId) (retSz : Nat) :
    Option (PLVal × RtMem) := do
  let heap₁ ← RtMem.deallocBlocks heap localBlocks
  let blk_ret ← RtMem.get? heap₁ retBlock
  let v_ret ← PLVal.getSlice (RtMem.toPLVal blk_ret) 0 retSz
  let heap₂ ← RtMem.deallocBlock heap₁ retBlock
  some (v_ret, heap₂)

end LeanDev.PL.Iris
