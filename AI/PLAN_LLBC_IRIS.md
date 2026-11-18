# Design Plan: LLBC Program Logic by Compilation to `PL.Iris`

## Step 1: Non-Symbolic `LLBC` Program Logic by Compilation (`LeanDev/LLBC/Iris/`)

### 1.1 Translation Layer from `LLBC` Locals to Pointers (`LeanDev/LLBC/Iris/Syntax.lean`)
Just like `PL.Iris` ([Syntax.lean](file:///usr/local/google/home/jhostert/internship/aeneas/dev/aeneas-unsafe/lean-dev/LeanDev/PL/Iris/Syntax.lean)), `LLBC` syntax (`Place`, `Operand`, `Rval`, `Stmt`) is translated directly to runtime `PL.Iris.Expr` by composing `PL.Compilation` with `PL.Iris.toRuntime*` under a variable-to-block environment `env : PL.Iris.VarEnv` (`Var → Option BlockId`):
```lean
def toRuntimePlace (env : PL.Iris.VarEnv) (p : LLBC.Place) : PL.Iris.Expr :=
  PL.Iris.toRuntimePlace env (PL.compilePlace p)

def toRuntimeOperand (env : PL.Iris.VarEnv) (op : LLBC.Operand) : PL.Iris.Expr :=
  PL.Iris.toRuntimeOperand env (PL.compileOperand op)

def toRuntimeRval (env : PL.Iris.VarEnv) (rv : LLBC.Rval) : PL.Iris.Expr :=
  PL.Iris.toRuntimeRval env (PL.compileRval rv)

def toRuntimeStmt (env : PL.Iris.VarEnv) (s : LLBC.Stmt) : PL.Iris.Expr :=
  PL.Iris.toRuntimeStmt env (PL.compileStmt s)
```
- Local variables `Place.var x τ` are mapped by `env x = some bi` directly to block pointers `.val (.val [.ptr ⟨bi, 0⟩])`, eliminating `ScopedVar`, `shiftFrame`, `pushFrame`, and `popFrame`.
- Runtime `LLBC` locations are either allocated variable blocks or anonymous ghost slots:
  ```lean
  inductive RtLoc where
    | block (bi : PL.BlockId)
    | anon  (u : LLBC.Unnamed)
  ```
  with runtime `LLBC` state `RtStateLLBC := Std.ExtTreeMap RtLoc LLBC.Val` and holes `RtHole := RtLoc × ValHole`.

---

### 1.2 Direct Memory Refinement (`MemRefines`) & The Big Invariant (`LLBCInv`) (`LeanDev/LLBC/Iris/GhostState.lean`)
Instead of going through `HLPL` / `HLPL+`, we relate the physical `PL.Iris` memory `heap : PL.Iris.Mem` and loan address map `addrof : Loan → PL.Addr` directly to `v : LLBC.Val` at physical address `a : PL.Addr` by structural recursion on `v`:
```lean
def MemRefines (heap : PL.Iris.Mem) (addrof : Loan → PL.Addr) (a : PL.Addr) : LLBC.Val → Prop
  | .lit l         => heap.readSlice a 1 = some [.lit (PL.compileLit l)]
  | .bot τ         => ∃ vs, heap.readSlice a τ.sizeof = some vs
  | .pair v₀ v₁    =>
      MemRefines heap addrof a v₀ ∧
      MemRefines heap addrof (a.shift v₀.sizeof) v₁
  | .left v τ₁     =>
      heap.readSlice a 1 = some [.false] ∧
      MemRefines heap addrof (a.shift 1) v ∧
      (∃ pad, heap.readSlice (a.shift (1 + v.sizeof)) (τ₁.sizeof - v.sizeof) = some pad)
  | .right v τ₀    =>
      heap.readSlice a 1 = some [.true] ∧
      MemRefines heap addrof (a.shift 1) v ∧
      (∃ pad, heap.readSlice (a.shift (1 + v.sizeof)) (τ₀.sizeof - v.sizeof) = some pad)
  | .loanMut ℓ τ   => addrof ℓ = a ∧ (∃ vs, heap.readSlice a τ.sizeof = some vs)
  | .loanShr ℓ v   => addrof ℓ = a ∧ MemRefines heap addrof a v
  | .borrowMut ℓ v => heap.readSlice a 1 = some [.ptr (addrof ℓ)] ∧ MemRefines heap addrof (addrof ℓ) v
  | .borrowShr ℓ   => heap.readSlice a 1 = some [.ptr (addrof ℓ)]
  | .borrowRes ℓ   => heap.readSlice a 1 = some [.ptr (addrof ℓ)]
  | .loc _ _ | .ptr _ => False
```
*(And `MemRefinesOpt` for `Option PL.Addr`, where `.anon u` has `none` and `.borrowMut ℓ v` inside `.anon u` still enforces `MemRefines heap addrof (addrof ℓ) v`.)*

Key properties of `MemRefines`:
1. **Mutable borrows carry the refinement of the borrowed memory**:
   - `.loanMut ℓ τ` at `a` only records `addrof ℓ = a` and that `a` is an allocated slice of length `τ.sizeof`.
   - `.borrowMut ℓ v` carries `MemRefines heap addrof (addrof ℓ) v`, so mutating `*px := w` updates `v ↦ w` inside `.borrowMut ℓ v` and writes to `addrof ℓ` in `heap` **while `bi_x ↦var (.loanMut ℓ τ)` stays completely framed out**!
   - When `Reorg.endMutBorrow` later ends `.borrowMut ℓ v` against `.loanMut ℓ τ`, `MemRefines heap addrof (addrof ℓ) v` transfers directly from `.borrowMut ℓ v` back to `h_loan` at `a = addrof ℓ` without touching `heap` or `addrof`!
2. **Zero fractions on shared borrows**:
   - All physical `PL.Iris` blocks `ownHeap heap` live inside `LLBCInvBody` at full permission `DFrac.own 1`.
   - Shared loans `ℓ` are tracked by a `GhostMap LLBC.Loan Nat` (`m_loans`) where `ℓ ↦shr n` records the active count `n = Ω.countBorrowShrRes ℓ` of `.borrowShr ℓ` / `.borrowRes ℓ` borrows in `Ω`.

#### High-Level Points-To & Loan Resources
- **`bi ↦var{dq} v`** (`pointsToVar bi dq v`): `(LLBCGS.locName GF) ↪◯MAP[.block bi]{dq} v`
- **`u ↦anon{dq} v`** (`pointsToAnon u dq v`): `(LLBCGS.locName GF) ↪◯MAP[.anon u]{dq} v`
- **`loc ↦llbc{dq} v`** (`pointsToLoc loc dq v`): `(LLBCGS.locName GF) ↪◯MAP[loc]{dq} v`
- **`ℓ ↦shr{dq} n`** (`shrLoanTok ℓ dq n`): `(LLBCGS.loanName GF) ↪◯MAP[ℓ]{dq} n`
- **`f ↦llbc_fn fd`** (`pointsToLLBCFn f fd`): `PL.Iris.pointsToFn f (PL.compileFunDecl fd)`

#### The Big Invariant (`LLBCInv`)
```lean
def LLBCInvBody : IProp GF :=
  ∃ (Ω : RtStateLLBC) (m_loans : LoanMapF Nat) (addrof : LLBC.Loan → PL.Addr) (heap : PL.Iris.Mem),
    ⌜LLBCStateWF Ω m_loans addrof heap⌝ ∗
    ((LLBCGS.locName GF) ↪●MAP Ω) ∗
    ((LLBCGS.loanName GF) ↪●MAP m_loans) ∗
    ownHeap heap

def LLBCInv : IProp GF :=
  inv llbcN LLBCInvBody
```
Because `LLBCInvBody` is `Timeless` and `LLBCInv` is `Persistent`, opening `LLBCInv` via `inv_acc_timeless` or `inv_open_fupd` introduces no `▷` later modality on `LLBCInvBody`.

---

### 1.3 Reorganizations as Local Ghost Updates (`LeanDev/LLBC/Iris/Reorg.lean`)
Every `LLBC` reorganization preserves `LLBCStateWF Ω m_loans addrof heap` with the **exact same `addrof` and `heap`**, yielding a local fancy update (`={E}=∗` for `↑llbcN ⊆ E`) that frames out all other variables:
1. **`reorg_endMutBorrow`**:
   `LLBCInv ⊢ (loc_loan ↦llbc v_loan) ∗ (loc_bor ↦llbc v_bor) ={E}=∗ (loc_loan ↦llbc v_loan[vh_loan := v]) ∗ (loc_bor ↦llbc v_bor[vh_bor := .bot (.refMut τ)])`
   *(Plus the single-location variant when `loc_loan = loc_bor` at disjoint `ValHole`s `vh_loan.Disjoint vh_bor`.)*
2. **`reorg_endSharedReservedBorrow`**:
   `LLBCInv ⊢ (loc_loan ↦llbc v_loan) ∗ (loc_bor ↦llbc v_bor) ∗ (ℓ ↦shr (n + 1)) ={E}=∗ (loc_loan ↦llbc v_loan) ∗ (loc_bor ↦llbc v_bor[vh_bor := .bot τ_b]) ∗ (ℓ ↦shr n)`
3. **`reorg_endSharedLoan`**:
   `LLBCInv ⊢ (loc_loan ↦llbc v_loan) ∗ (ℓ ↦shr 0) ={E}=∗ (loc_loan ↦llbc v_loan[vh_loan := v])`
   *(Owning `ℓ ↦shr 0` locally proves `Ω.countBorrowShrRes ℓ = 0`, i.e., `¬ Ω.containsBorrowShrRes ℓ`, even when all other variables are framed out!)*
4. **`reorg_activateReserved`**:
   `LLBCInv ⊢ (loc_loan ↦llbc v_loan) ∗ (loc_bor ↦llbc v_bor) ∗ (ℓ ↦shr 1) ={E}=∗ (loc_loan ↦llbc v_loan[vh_loan := .loanMut ℓ τ]) ∗ (loc_bor ↦llbc v_bor[vh_bor := .borrowMut ℓ v])`

---

### 1.4 `WP` / `TWP` Rules for `LLBC` & Adequacy (`LeanDev/LLBC/Iris/WeakestPre.lean`)
Using `wp_atomic` / `twp.atomic` (since `load`, `store`, `output`, `callWrap` already have `Language.Atomic` instances in `LeanDev/PL/Iris/SemanticFacts.lean`):
1. **Place resolution (`wp_resolvePlace`)**: evaluates `toRuntimePlace env p` to `.val (.val [.ptr a])` where `holeAddr? addrof Ω h = some a`, opening `LLBCInv` on each `.deref` (`load 1`) step.
2. **Operand evaluation (`wp_evalOp`)**: `.move p`, `.copy p`, `.lit l`, `.left`, `.right`, `.pair`.
3. **Rvalue evaluation (`wp_evalRval`)**: `.op`, `.unop`, `.binop`, `.mutBorrow p`, `.sharedBorrow p`, `.reservedBorrow p`.
4. **Statements (`wp_stmt`)**: `.skip`, `.seq`, `.assign`, `.ite`, `.matchSum`, `.output`, `.ret`, `.panic`, `.brk`, `.cont`, `.loop`, `.call`.
5. **Adequacy (`llbc_adequacy`)**: allocates `LLBCInv` on the initial empty heap `(fns, ∅)` and connects `LLBC.Iris` `WP` directly to `PL.Iris.pl_adequacy` / `PL.StepEvalStmt`.
