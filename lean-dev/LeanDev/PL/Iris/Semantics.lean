/-
  Small-Step Operational Semantics (`HeadStep` / `BaseStep`) for the
  Pointer Language (`PL.Iris`).
-/
import LeanDev.PL.Iris.Syntax
import Iris.ProgramLogic.EctxLanguage

namespace LeanDev.PL.Iris

/-! ## Pure Operator Evaluation Helpers -/

/-- Evaluate a unary operator `UnOp` on an integer literal `n`. -/
def evalUnOp : UnOp → Int → PLVal
  | .neg, n => .int (-n)
  | .not, n => .int (if n = 0 then 1 else 0)

/-- Evaluate a binary operator `BinOp` on integer literals `n₀` and `n₁`. -/
def evalBinOp : BinOp → Int → Int → PLVal
  | .add, n₀, n₁ => .int (n₀ + n₁)
  | .sub, n₀, n₁ => .int (n₀ - n₁)
  | .mul, n₀, n₁ => .int (n₀ * n₁)
  | .le, n₀, n₁ => .int (if n₀ ≤ n₁ then 1 else 0)
  | .eq, n₀, n₁ => .int (if n₀ = n₁ then 1 else 0)

/-! ## Effect-Bubbling Context Classification -/

namespace EctxItem

/-- An `EctxItem` unconditionally bubbles all effects `eff : Effect` unless it is
    `.loop` (which catches `brk`/`cont`) or `.callWrap` (which catches `ret` and only bubbles `panic`). -/
def isBubbleCtx : EctxItem → Bool
  | .loop _ | .callWrap _ _ _ => false
  | _ => true

@[simp] theorem isBubbleCtx_proj (off : Offset) : (EctxItem.proj off).isBubbleCtx = true := rfl
@[simp] theorem isBubbleCtx_load (sz : Nat) : (EctxItem.load sz).isBubbleCtx = true := rfl
@[simp] theorem isBubbleCtx_splatL (e₁ : Expr) : (EctxItem.splatL e₁).isBubbleCtx = true := rfl
@[simp] theorem isBubbleCtx_splatR (v₀ : PLVal) : (EctxItem.splatR v₀).isBubbleCtx = true := rfl
@[simp] theorem isBubbleCtx_unop (op : UnOp) : (EctxItem.unop op).isBubbleCtx = true := rfl
@[simp] theorem isBubbleCtx_binopL (op : BinOp) (e₁ : Expr) : (EctxItem.binopL op e₁).isBubbleCtx = true := rfl
@[simp] theorem isBubbleCtx_binopR (op : BinOp) (v₀ : PLVal) : (EctxItem.binopR op v₀).isBubbleCtx = true := rfl
@[simp] theorem isBubbleCtx_storeR (e_place : Expr) : (EctxItem.storeR e_place).isBubbleCtx = true := rfl
@[simp] theorem isBubbleCtx_storeL (v_val : PLVal) : (EctxItem.storeL v_val).isBubbleCtx = true := rfl
@[simp] theorem isBubbleCtx_allocDyn : EctxItem.allocDyn.isBubbleCtx = true := rfl
@[simp] theorem isBubbleCtx_free : EctxItem.free.isBubbleCtx = true := rfl
@[simp] theorem isBubbleCtx_output : EctxItem.output.isBubbleCtx = true := rfl
@[simp] theorem isBubbleCtx_seq (e₁ : Expr) : (EctxItem.seq e₁).isBubbleCtx = true := rfl
@[simp] theorem isBubbleCtx_ite (e₀ e₁ : Expr) : (EctxItem.ite e₀ e₁).isBubbleCtx = true := rfl
@[simp] theorem isBubbleCtx_callArg (f : FunName) (b : List PLVal) (a : List Expr) :
    (EctxItem.callArg f b a).isBubbleCtx = true := rfl
@[simp] theorem isBubbleCtx_loop (body : Expr) : (EctxItem.loop body).isBubbleCtx = false := rfl
@[simp] theorem isBubbleCtx_callWrap (lbs : List BlockId) (rb : BlockId) (rsz : Nat) :
    (EctxItem.callWrap lbs rb rsz).isBubbleCtx = false := rfl

end EctxItem

/-! ## Small-Step Head Reduction (`HeadStep` / `BaseStep`) -/

-- TODO: For zero-sized memory accesses (`sz = 0` in `load` / `readSlice` and `v = []` in `store` / `writeSlice`),
-- we currently retain `PL`'s `readSlice` / `writeSlice` check so that equivalence with `PL.StepEvalStmt` holds
-- on the nose. In the future, zero-sized accesses should require nothing (no heap lookup).

/-- Head reduction step `(e, σ) --->ᵇ (e', σ')` for `PL.Iris`.
    Note that observations are always `[] : List Unit` and forked threads are always `[] : List Expr`,
    and the function environment `σ.fns` never changes across a step. -/
inductive HeadStep : Expr → RtState → List Unit → Expr → RtState → List Expr → Prop where
  /-- Place offset projection: `[.ptr addr] + off --->ᵇ [.ptr (addr.shift off)]`. -/
  | projS {addr : Addr} {off : Offset} {σ : RtState} :
      HeadStep (.proj (.val (.val [.ptr addr])) off) σ []
               (.val (.val [.ptr (addr.shift off)])) σ []

  /-- Memory slice copy/load (and 1-cell deref when `sz = 1`):
      `load [.ptr addr] sz --->ᵇ v` when `σ.readSlice addr sz = some v`. -/
  | loadS {addr : Addr} {sz : Nat} {v : PLVal} {σ : RtState}
      (hread : σ.readSlice addr sz = some v) :
      HeadStep (.load (.val (.val [.ptr addr])) sz) σ []
               (.val (.val v)) σ []

  /-- Cell-array splat / concatenation: `splat v₀ v₁ --->ᵇ v₀ ++ v₁`. -/
  | splatS {v₀ v₁ : PLVal} {σ : RtState} :
      HeadStep (.splat (.val (.val v₀)) (.val (.val v₁))) σ []
               (.val (.val (v₀ ++ v₁))) σ []

  /-- Unary operator evaluation on integer literal `n`. -/
  | unopS {op : UnOp} {n : Int} {σ : RtState} :
      HeadStep (.unop op (.val (.val (.int n)))) σ []
               (.val (.val (evalUnOp op n))) σ []

  /-- Binary operator evaluation on integer literals `n₀` and `n₁`. -/
  | binopS {op : BinOp} {n₀ n₁ : Int} {σ : RtState} :
      HeadStep (.binop op (.val (.val (.int n₀))) (.val (.val (.int n₁)))) σ []
               (.val (.val (evalBinOp op n₀ n₁))) σ []

  /-- Pointer-integer addition (`ptr + n` for `0 ≤ n`): shifts `addr` by `n.toNat` cells within the same block. -/
  | ptrAddS {addr : Addr} {n : Int} {σ : RtState}
      (hnonneg : 0 ≤ n) :
      HeadStep (.binop .add (.val (.val [.ptr addr])) (.val (.val (.int n)))) σ []
               (.val (.val [.ptr (addr.shift n.toNat)])) σ []

  /-- Memory slice store: writes `v` at `addr` and returns `.val .unit`. -/
  | storeS {addr : Addr} {v : PLVal} {σ σ' : RtState}
      (hwrite : σ.writeSlice addr v = some σ') :
      HeadStep (.store (.val (.val [.ptr addr])) (.val (.val v))) σ []
               (.val .unit) σ' []

  /-- Heap block allocation: `alloc sz --->ᵇ [.ptr ⟨bi, 0⟩]` where
      `Mem.allocBlock σ.heap (List.replicate sz .bot) = (bi, heap')`. -/
  | allocS {sz : Nat} {bi : BlockId} {heap' : Mem} {σ : RtState}
      (halloc : Mem.allocBlock σ.heap (List.replicate sz .bot) = (bi, heap')) :
      HeadStep (.alloc sz) σ []
               (.val (.val [.ptr ⟨bi, 0⟩])) { σ with heap := heap' } []

  /-- Dynamic heap block allocation: `allocDyn [.lit (.int n)] --->ᵇ [.ptr ⟨bi, 0⟩]` when `0 ≤ n`
      and `Mem.allocBlock σ.heap (List.replicate n.toNat .bot) = (bi, heap')`. -/
  | allocDynS {n : Int} {bi : BlockId} {heap' : Mem} {σ : RtState}
      (hnonneg : 0 ≤ n)
      (halloc : Mem.allocBlock σ.heap (List.replicate n.toNat .bot) = (bi, heap')) :
      HeadStep (.allocDyn (.val (.val (.int n)))) σ []
               (.val (.val [.ptr ⟨bi, 0⟩])) { σ with heap := heap' } []

  /-- Heap block deallocation: `free [.ptr ⟨bi, 0⟩] --->ᵇ ()` when
      `Mem.deallocBlock σ.heap bi = some heap'`. -/
  | freeS {bi : BlockId} {heap' : Mem} {σ : RtState}
      (hdealloc : Mem.deallocBlock σ.heap bi = some heap') :
      HeadStep (.free (.val (.val [.ptr ⟨bi, 0⟩]))) σ []
               (.val .unit) { σ with heap := heap' } []

  /-- Output statement: checks that a slice at `addr` is readable and returns `.val .unit`. -/
  | outputS {addr : Addr} {sz : Nat} {v : PLVal} {σ : RtState}
      (hread : σ.readSlice addr sz = some v) :
      HeadStep (.output (.val (.val [.ptr addr]))) σ []
               (.val .unit) σ []

  /-- Sequential composition: `v; e₁ --->ᵇ e₁` when `v` is a normal value. -/
  | seqS {v : PLVal} {e₁ : Expr} {σ : RtState} :
      HeadStep (.seq (.val (.val v)) e₁) σ []
               e₁ σ []

  /-- Conditional branch (true): `if n then e₀ else e₁ --->ᵇ e₀` when `n ≠ 0`. -/
  | iteTrueS {n : Int} {e₀ e₁ : Expr} {σ : RtState}
      (htrue : n ≠ 0) :
      HeadStep (.ite (.val (.val (.int n))) e₀ e₁) σ []
               e₀ σ []

  /-- Conditional branch (false): `if 0 then e₀ else e₁ --->ᵇ e₁`. -/
  | iteFalseS {e₀ e₁ : Expr} {σ : RtState} :
      HeadStep (.ite (.val (.val (.int 0))) e₀ e₁) σ []
               e₁ σ []

  /-- Loop catches `break 0` and terminates with `.val .unit`. -/
  | loopBrkZeroS {body : Expr} {σ : RtState} :
      HeadStep (.loop (.val (.eff (.brk 0))) body) σ []
               (.val .unit) σ []

  /-- Loop decrements outer `break (i + 1)` to `break i` and propagates it. -/
  | loopBrkSuccS {i : Nat} {body : Expr} {σ : RtState} :
      HeadStep (.loop (.val (.eff (.brk (i + 1)))) body) σ []
               (.val (.eff (.brk i))) σ []

  /-- Loop catches `continue 0` and restarts `body`. -/
  | loopContZeroS {body : Expr} {σ : RtState} :
      HeadStep (.loop (.val (.eff (.cont 0))) body) σ []
               (.loop body body) σ []

  /-- Loop decrements outer `continue (i + 1)` to `continue i` and propagates it. -/
  | loopContSuccS {i : Nat} {body : Expr} {σ : RtState} :
      HeadStep (.loop (.val (.eff (.cont (i + 1)))) body) σ []
               (.val (.eff (.cont i))) σ []

  /-- Loop bubbles `panic`. -/
  | loopPanicS {body : Expr} {σ : RtState} :
      HeadStep (.loop (.val (.eff .panic)) body) σ []
               (.val (.eff .panic)) σ []

  /-- Loop bubbles `return`. -/
  | loopRetS {body : Expr} {σ : RtState} :
      HeadStep (.loop (.val (.eff .ret)) body) σ []
               (.val (.eff .ret)) σ []

  /-- Function call: looks up `fd` in `σ.fns`, allocates fresh heap blocks for parameters,
      return variable, and locals (`initCallFrame`), translates `fd.body` via `toRuntimeStmt`
      with the newly allocated variable-to-block map, and wraps execution in `callWrap`. -/
  | callS {fnName : FunName} {args : List Expr} {argVals : List PLVal} {fd : FunDecl}
      {calleeEnv : VarEnv} {heap' : Mem} {localBlocks : List BlockId} {retBlock : BlockId}
      {σ : RtState}
      (hargs : args = EctxItem.valExprs argVals)
      (hfd : σ.findFun? fnName = some fd)
      (hinit : initCallFrame σ.heap fd argVals = some (calleeEnv, heap', localBlocks, retBlock)) :
      HeadStep (.call fnName args) σ []
               (.callWrap localBlocks retBlock fd.retSz (toRuntimeStmt calleeEnv fd.body))
               { σ with heap := heap' } []

  /-- `callWrap` catches `return` (`.eff .ret`), deallocates `localBlocks`, reads `retSz` cells
      from `⟨retBlock, 0⟩`, deallocates `retBlock` (`popCallFrame`), and returns `.val (.val v_ret)`. -/
  | callWrapRetS {localBlocks : List BlockId} {retBlock : BlockId} {retSz : Nat}
      {v_ret : PLVal} {heap' : Mem} {σ : RtState}
      (hpop : popCallFrame σ.heap localBlocks retBlock retSz = some (v_ret, heap')) :
      HeadStep (.callWrap localBlocks retBlock retSz (.val (.eff .ret))) σ []
               (.val (.val v_ret)) { σ with heap := heap' } []

  /-- `callWrap` bubbles `panic` (`.eff .panic`). -/
  | callWrapPanicS {localBlocks : List BlockId} {retBlock : BlockId} {retSz : Nat} {σ : RtState} :
      HeadStep (.callWrap localBlocks retBlock retSz (.val (.eff .panic))) σ []
               (.val (.eff .panic)) σ []

  /-- Upward bubbling of any effect `eff : Effect` through any bubbling context item `Ki`. -/
  | bubbleEff {Ki : EctxItem} {eff : Effect} {e : Expr} {σ : RtState}
      (hKi : Ki.isBubbleCtx = true)
      (he : e = Ki.fillItem (.val (.eff eff))) :
      HeadStep e σ []
               (.val (.eff eff)) σ []

instance : Iris.ProgramLogic.BaseStep Expr RtState Unit where
  baseStep | (e, σ), obs, (e', σ', efs) => HeadStep e σ obs e' σ' efs

end LeanDev.PL.Iris
