import LeanDev.LLBCSharp.Basic.Refinement
import LeanDev.LLBCSharp.HLLC.Basic.State

/-!
# HLLC-Instrumented State Refinement (`StateRelHLLC`, `StateRelEnv`)

This file builds on `LeanDev.LLBCSharp.Basic.Refinement` and `LeanDev.LLBCSharp.HLLC.Basic.State`
to provide:
1. HLLC hole reading/updating, value translation, and symbolic value binding (`bindValSyms`,
   `holeToExprHLLC`, `holeToExprStateHLLC`, `holeUpdateExprHLLC`, `translateValHLLC`,
   `holeOrValToExprHLLC`).
2. `Prop`-valued HLLC continuation and environment transformers for `ToAbs` and `MergeAbs`
   (`ToAbsHLLC`, `ToAbsEnv`, `MergeAbsHLLC`, `MergeAbsEnv`), carrying their synthesized
   continuation or updated environment as an output index.
3. `StateRelHLLC`: the HLLC continuation-transforming refinement relation (`k_r ↦ k_l`).
4. `StateRelEnv`, `ValStateRelEnv`, and `StateRelMEnv` on bundled `EnvState`s (`S = (Ω, ρ)`),
   updating both `S.Ω` and `S.ρ` in lockstep.
-/

namespace LeanDev.LLBCSharp

/-! ## Symbolic Value Binding in HLLC Expressions (`bindValSyms`) -/

/-- Recursively bind any `.sym σ _` inside a value `v` to projections of HLLC expression `e` around `k`. -/
def bindValSyms : Val → HLLC.Expr → HLLC.Expr → HLLC.Expr
  | .sym σ _, e, k => .letIn (symVar σ) e k
  | .pair v₀ v₁, e, k =>
    bindValSyms v₀ (.fst e) (bindValSyms v₁ (.snd e) k)
  | .left v _, e, k =>
    bindValSyms v (.matchSum e (tmpVar 0) (.var (tmpVar 0)) (tmpVar 0) .panic) k
  | .right v _, e, k =>
    bindValSyms v (.matchSum e (tmpVar 0) .panic (tmpVar 0) (.var (tmpVar 0))) k
  | .borrowMut _ v, e, k => bindValSyms v e k
  | .loanShr _ v, e, k => bindValSyms v e k
  | _, _, k => k

/-! ## HLLC Hole Expressions, Functional Updates, and Value Translation -/

/-- Read the HLLC expression corresponding to a `Hole` (legacy unprefixed variant). -/
def holeToExpr : Hole → Option HLLC.Expr
  | .id (.var x) => some (.var x)
  | .id (.unnamed u) => some (.var s!"_unnamed_{u}")
  | .abs _ _ => none
  | .step h .fst => (holeToExpr h).map .fst
  | .step h .snd => (holeToExpr h).map .snd
  | .step h .borrowMut => holeToExpr h
  | .step h .loanShr => holeToExpr h
  | .step h .left =>
    (holeToExpr h).map (fun e => .matchSum e "_v" (.var "_v") "_v" .panic)
  | .step h .right =>
    (holeToExpr h).map (fun e => .matchSum e "_v" .panic "_v" (.var "_v"))

/-- Functional update of a `Hole` with `rhs` (legacy unprefixed variant). -/
def holeUpdateExpr : Hole → HLLC.Expr → Option (Var × HLLC.Expr)
  | .id (.var x), rhs => some (x, rhs)
  | .id (.unnamed u), rhs => some (s!"_unnamed_{u}", rhs)
  | .abs absId _, rhs => some (s!"_back_arg_{absId}", rhs)
  | .step h .borrowMut, rhs => holeUpdateExpr h rhs
  | .step h .loanShr, rhs => holeUpdateExpr h rhs
  | .step h .left, rhs => holeUpdateExpr h (.inl rhs)
  | .step h .right, rhs => holeUpdateExpr h (.inr rhs)
  | .step h .fst, rhs =>
    match holeToExpr h with
    | some e => holeUpdateExpr h (.pair rhs (.snd e))
    | none => none
  | .step h .snd, rhs =>
    match holeToExpr h with
    | some e => holeUpdateExpr h (.pair (.fst e) rhs)
    | none => none

/-- Read the HLLC expression corresponding to a `Hole` using disambiguated variable
names (`identToHLLC` and `tmpVar`). -/
def holeToExprHLLC : Hole → Option HLLC.Expr
  | .id x => some (.var (identToHLLC x))
  | .abs _ _ => none
  | .step h .fst => (holeToExprHLLC h).map .fst
  | .step h .snd => (holeToExprHLLC h).map .snd
  | .step h .borrowMut => holeToExprHLLC h
  | .step h .loanShr => holeToExprHLLC h
  | .step h .left =>
    (holeToExprHLLC h).map (fun e => .matchSum e (tmpVar 0) (.var (tmpVar 0)) (tmpVar 0) .panic)
  | .step h .right =>
    (holeToExprHLLC h).map (fun e => .matchSum e (tmpVar 0) .panic (tmpVar 0) (.var (tmpVar 0)))

/-- Read a hole `h` in state `Ω` using `symVar σ` when `Ω.lookup h` (after stripping outer shared loans)
resolves to a symbolic value or a mutable borrow of a symbolic value. -/
def holeToExprStateHLLC (Ω : State) (h : Hole) : Option HLLC.Expr :=
  match (Ω.lookup h).map Val.stripLoans with
  | some (.sym σ _) => some (.var (symVar σ))
  | some (.borrowMut _ (.sym σ _)) => some (.var (symVar σ))
  | some (.bot _) | some (.loanMut _ _) | none => none
  | _ => holeToExprHLLC h

/-- Functional update of a `Hole` with `rhs` using disambiguated variable names (`identToHLLC`). -/
def holeUpdateExprHLLC : Hole → HLLC.Expr → Option (Var × HLLC.Expr)
  | .id x, rhs => some (identToHLLC x, rhs)
  | .abs _ _, _ => none
  | .step h .borrowMut, rhs => holeUpdateExprHLLC h rhs
  | .step h .loanShr, rhs => holeUpdateExprHLLC h rhs
  | .step h .left, rhs => holeUpdateExprHLLC h (.inl rhs)
  | .step h .right, rhs => holeUpdateExprHLLC h (.inr rhs)
  | .step h .fst, rhs =>
    match holeToExprHLLC h with
    | some e => holeUpdateExprHLLC h (.pair rhs (.snd e))
    | none => none
  | .step h .snd, rhs =>
    match holeToExprHLLC h with
    | some e => holeUpdateExprHLLC h (.pair (.fst e) rhs)
    | none => none

/-- Fuel-bounded helper for `translateValHLLC`, where fuel is only consumed when chasing `.borrowShr ℓ` / `.borrowRes ℓ` in `Ω`. -/
def translateValAuxHLLC : Nat → State → Val → HLLC.Expr
  | _, _, .lit l => .val (.lit (evalLit l))
  | n, Ω, .pair v₀ v₁ => .pair (translateValAuxHLLC n Ω v₀) (translateValAuxHLLC n Ω v₁)
  | n, Ω, .left v _ => .inl (translateValAuxHLLC n Ω v)
  | n, Ω, .right v _ => .inr (translateValAuxHLLC n Ω v)
  | n, Ω, .borrowMut _ v => translateValAuxHLLC n Ω v
  | n, Ω, .loanShr _ v => translateValAuxHLLC n Ω v
  | _, _, .sym σ _ => .var (symVar σ)
  | n + 1, Ω, .borrowShr ℓ | n + 1, Ω, .borrowRes ℓ =>
    match Ω.findSharedLoanVal? ℓ with
    | some w => translateValAuxHLLC n Ω w
    | none => .val (.lit .unit)
  | 0, _, .borrowShr _ | 0, _, .borrowRes _ => .val (.lit .unit)
  | _, _, .bot τ | _, _, .loanMut _ τ | _, _, .ignored τ => .val (defaultHLLCVal τ)

/-- Translate an LLBC# `Val` in state `Ω` into an HLLC expression, chasing `.borrowShr ℓ` in `Ω`. -/
def translateValHLLC (Ω : State) (v : Val) : HLLC.Expr :=
  translateValAuxHLLC 16 Ω v

/-- Read a hole `h` in state `Ω`, falling back to `translateValHLLC Ω v` when `h` is inside an abstraction. -/
def holeOrValToExprHLLC (Ω : State) (h : Hole) (v : Val) : HLLC.Expr :=
  (holeToExprStateHLLC Ω h).getD (translateValHLLC Ω v)

/-! ## Region Abstraction Closure Synthesis (`ToAbsHLLC`, `ToAbsEnv`, `MergeAbsHLLC`, `MergeAbsEnv`) -/

/-- Reconstruct the borrowed value expression inside `ToAbsHLLC.mutBorrow` by plugging
active `.loanMut` input variables from `table` into the `.loanMut` positions of `v`
and reading `e_u` at loan-free subtrees. -/
def reconstructBorrowedVal : Val → HLLC.Expr → List ((Loan × HLLC.Ty) × Var) → HLLC.Expr
  | .loanMut ℓ τ, _, table => lookupLoanVarExpr table (ℓ, eraseTySharp τ)
  | .pair v₀ v₁, e_u, table =>
    if (v₀.activeLoansMut ++ v₁.activeLoansMut).isEmpty then
      e_u
    else
      let e₀ := reconstructBorrowedVal v₀ (.fst e_u) table
      let e₁ := reconstructBorrowedVal v₁ (.snd e_u) table
      .pair e₀ e₁
  | .left v _, e_u, table =>
    if v.activeLoansMut.isEmpty then
      e_u
    else
      let e_in := HLLC.Expr.matchSum e_u (tmpVar 0) (.var (tmpVar 0)) (tmpVar 0) .panic
      .inl (reconstructBorrowedVal v e_in table)
  | .right v _, e_u, table =>
    if v.activeLoansMut.isEmpty then
      e_u
    else
      let e_in := HLLC.Expr.matchSum e_u (tmpVar 0) .panic (tmpVar 0) (.var (tmpVar 0))
      .inr (reconstructBorrowedVal v e_in table)
  | .borrowMut _ v, e_u, table => reconstructBorrowedVal v e_u table
  | .loanShr _ v, e_u, table => reconstructBorrowedVal v e_u table
  | _, e_u, _ => e_u

/-- Project the `Left` payload of an HLLC expression `e` (simplifying `.val (.inl hv)` directly). -/
def projectSumLeftExpr (e : HLLC.Expr) (idx : Nat) : HLLC.Expr :=
  match e with
  | .val (.inl hv) => .val hv
  | .inl e' => e'
  | _ =>
    let v_match := tmpVar (idx + 1)
    .matchSum e v_match (.var v_match) v_match .panic

/-- Project the `Right` payload of an HLLC expression `e` (simplifying `.val (.inr hv)` directly). -/
def projectSumRightExpr (e : HLLC.Expr) (idx : Nat) : HLLC.Expr :=
  match e with
  | .val (.inr hv) => .val hv
  | .inr e' => e'
  | _ =>
    let v_match := tmpVar (idx + 1)
    .matchSum e v_match .panic v_match (.var v_match)

/-- Project the first component of an HLLC pair expression `e` (simplifying `.val (.pair hv₀ _)` directly). -/
def projectFstExpr : HLLC.Expr → HLLC.Expr
  | .val (.pair hv₀ _) => .val hv₀
  | .pair e₀ _ => e₀
  | e => .fst e

/-- Project the second component of an HLLC pair expression `e` (simplifying `.val (.pair _ hv₁)` directly). -/
def projectSndExpr : HLLC.Expr → HLLC.Expr
  | .val (.pair _ hv₁) => .val hv₁
  | .pair _ e₁ => e₁
  | e => .snd e

/-- Synthesize the HLLC `let`-binding for `ToAbs.mutBorrow`. -/
def synthesizeToAbsMutBorrow (e_u : HLLC.Expr) (v : Val) (As : List RegionAbs)
    (absId : AbsId) (k : HLLC.Expr) (idx : Nat) : HLLC.Expr :=
  let loansTyped := (As.flatMap RegionAbs.vals).flatMap Val.activeLoansMutTyped
  let q := loansTyped.length
  let param := tmpVar idx
  let loanVars := (List.range q).map (fun i => tmpVar (idx + 1 + i))
  let table := loansTyped.zip loanVars
  let outExpr := reconstructBorrowedVal v e_u table
  let body := letTuple loanVars (.var param) outExpr (idx + 1 + q)
  .letIn (backVar absId) (.lam param body) k

/-- Compute the closed HLLC backward closure and update `ρ` for `ToAbs.mutBorrow`. -/
def applyToAbsMutBorrowEnv (e_u : HLLC.Expr) (v : Val) (As : List RegionAbs)
    (absId : AbsId) (ρ : HLLCEnv) (idx : Nat) : HLLCEnv :=
  let loansTyped := (As.flatMap RegionAbs.vals).flatMap Val.activeLoansMutTyped
  let q := loansTyped.length
  let param := tmpVar idx
  let loanVars := (List.range q).map (fun i => tmpVar (idx + 1 + i))
  let table := loansTyped.zip loanVars
  let outExpr := reconstructBorrowedVal v (e_u.substMany ρ) table
  let body := letTuple loanVars (.var param) outExpr (idx + 1 + q)
  let f : HLLC.Val := .lam param body
  ρ.set (backVar absId) f

/-- Source expression for `u` when converting `Ω (.unnamed u) = some v` to region abstractions in `(Ω, ρ)`. -/
def toAbsSourceExpr (Ω : State) (ρ : HLLCEnv) (u : Unnamed) (v : Val) : HLLC.Expr :=
  match ρ.lookup? (anonVar u) <|> evalVal Ω ρ v with
  | some hv => .val hv
  | none => (translateValHLLC Ω v).substMany ρ

/-- Continuation-transforming value-to-abstraction judgment (`: Prop`),
carrying the synthesized HLLC continuation `k_out : HLLC.Expr` as its output index. -/
inductive ToAbsHLLC : HLLC.Expr → Val → List RegionAbs → HLLC.Expr → Nat → HLLC.Expr → Prop where
  | empty {e_u : HLLC.Expr} {v : Val} {k : HLLC.Expr} {idx : Nat}
      (hplain : v.hasNoLoansOrBorrows = Bool.true) :
      ToAbsHLLC e_u v [] k idx k
  | plain {e_u : HLLC.Expr} (absId : AbsId) (regions : List RegionVar) {v : Val}
      {k : HLLC.Expr} {idx : Nat}
      (hplain : v.isPlainVal = Bool.true) :
      ToAbsHLLC e_u v [{ absId := absId, regions := regions, vals := [v] }] k idx
        (.letIn (backVar absId) (.val (.lam (tmpVar idx) (.val (.lit .unit)))) k)
  | sumLeft {e_u : HLLC.Expr} {v' : Val} {τ₁ : Ty} {As : List RegionAbs}
      {k k_out : HLLC.Expr} {idx : Nat}
      (hinner : ToAbsHLLC (.var (tmpVar idx)) v' As k (idx + 2) k_out) :
      ToAbsHLLC e_u (.left v' τ₁) As k idx
        (.letIn (tmpVar idx) (.matchSum e_u (tmpVar (idx + 1)) (.var (tmpVar (idx + 1))) (tmpVar (idx + 1)) .panic) k_out)
  | sumRight {e_u : HLLC.Expr} {v' : Val} {τ₀ : Ty} {As : List RegionAbs}
      {k k_out : HLLC.Expr} {idx : Nat}
      (hinner : ToAbsHLLC (.var (tmpVar idx)) v' As k (idx + 2) k_out) :
      ToAbsHLLC e_u (.right v' τ₀) As k idx
        (.letIn (tmpVar idx) (.matchSum e_u (tmpVar (idx + 1)) .panic (tmpVar (idx + 1)) (.var (tmpVar (idx + 1)))) k_out)
  | pair {e_u : HLLC.Expr} {v_l v_r : Val} {As_l As_r : List RegionAbs}
      {k k_r k_out : HLLC.Expr} {idx : Nat}
      (hl : ToAbsHLLC (.var (tmpVar idx)) v_l As_l k_r (idx + 2) k_out)
      (hr : ToAbsHLLC (.var (tmpVar (idx + 1))) v_r As_r k (idx + 2) k_r)
      (hdisj : ∀ id ∈ As_l.map RegionAbs.absId, id ∉ As_r.map RegionAbs.absId) :
      ToAbsHLLC e_u (.pair v_l v_r) (As_l ++ As_r) k idx
        (.letIn (tmpVar idx) (.fst e_u) (.letIn (tmpVar (idx + 1)) (.snd e_u) k_out))
  | sharedBorrow {e_u : HLLC.Expr} (absId : AbsId) (regions : List RegionVar) (ℓ : Loan)
      {k : HLLC.Expr} {idx : Nat} :
      ToAbsHLLC e_u (.borrowShr ℓ) [{ absId := absId, regions := regions, vals := [.borrowShr ℓ] }] k idx
        (.letIn (backVar absId) (.val (.lam (tmpVar idx) (.val (.lit .unit)))) k)
  | sharedLoan {e_u : HLLC.Expr} (absId : AbsId) (regions : List RegionVar) (ℓ : Loan) (v : Val)
      {k : HLLC.Expr} {idx : Nat} :
      ToAbsHLLC e_u (.loanShr ℓ v) [{ absId := absId, regions := regions, vals := [.loanShr ℓ v] }] k idx
        (.letIn (backVar absId) (.val (.lam (tmpVar idx) (.val (defaultValOfHLLCTy (mkTupleTy (v.activeBorrowsMutTyped.map Prod.snd)))))) k)
  | mutLoan {e_u : HLLC.Expr} (absId : AbsId) (regions : List RegionVar) (ℓ : Loan) (τ : Ty := .int)
      {k : HLLC.Expr} {idx : Nat} :
      ToAbsHLLC e_u (.loanMut ℓ τ) [{ absId := absId, regions := regions, vals := [.loanMut ℓ τ] }] k idx
        (.letIn (backVar absId) (.val (.lam (tmpVar idx) (.val (.lit .unit)))) k)
  | mutBorrow {e_u : HLLC.Expr} {ℓ : Loan} {v : Val} {As : List RegionAbs}
      (absId : AbsId) (regions : List RegionVar) {τ : Ty} {k : HLLC.Expr} {idx : Nat}
      (hnoBorBot : v.hasNoBorrowsOrBot = Bool.true)
      (hinner : ToAbs v As)
      (hnotMem : absId ∉ As.map RegionAbs.absId)
      (hsize : v.sizeof = τ.sizeof := by rfl)
      (hty : v.ty = τ := by first | rfl | assumption) :
      ToAbsHLLC e_u (.borrowMut ℓ v)
        [{ absId := absId
           regions := regions
           vals := .borrowMut ℓ (.ignored τ) :: As.flatMap RegionAbs.vals }]
        k idx (synthesizeToAbsMutBorrow e_u v As absId k idx)

/-- Environment-updating value-to-abstraction judgment (`: Prop`),
carrying the updated runtime environment `ρ_out : HLLCEnv` as its output index. -/
inductive ToAbsEnv : HLLC.Expr → Val → List RegionAbs → HLLCEnv → Nat → HLLCEnv → Prop where
  | empty {e_u : HLLC.Expr} {v : Val} {ρ : HLLCEnv} {idx : Nat}
      (hplain : v.hasNoLoansOrBorrows = Bool.true) :
      ToAbsEnv e_u v [] ρ idx ρ
  | plain {e_u : HLLC.Expr} (absId : AbsId) (regions : List RegionVar) {v : Val}
      {ρ : HLLCEnv} {idx : Nat}
      (hplain : v.isPlainVal = Bool.true) :
      ToAbsEnv e_u v [{ absId := absId, regions := regions, vals := [v] }] ρ idx
        (ρ.set (backVar absId) (.lam (tmpVar idx) (.val (.lit .unit))))
  | sumLeft {e_u : HLLC.Expr} {v' : Val} {τ₁ : Ty} {As : List RegionAbs}
      {ρ ρ_out : HLLCEnv} {idx : Nat}
      (hinner : ToAbsEnv (projectSumLeftExpr e_u idx) v' As ρ (idx + 2) ρ_out) :
      ToAbsEnv e_u (.left v' τ₁) As ρ idx ρ_out
  | sumRight {e_u : HLLC.Expr} {v' : Val} {τ₀ : Ty} {As : List RegionAbs}
      {ρ ρ_out : HLLCEnv} {idx : Nat}
      (hinner : ToAbsEnv (projectSumRightExpr e_u idx) v' As ρ (idx + 2) ρ_out) :
      ToAbsEnv e_u (.right v' τ₀) As ρ idx ρ_out
  | pair {e_u : HLLC.Expr} {v_l v_r : Val} {As_l As_r : List RegionAbs}
      {ρ ρ₁ ρ_out : HLLCEnv} {idx : Nat}
      (hl : ToAbsEnv (projectFstExpr e_u) v_l As_l ρ (idx + 2) ρ₁)
      (hr : ToAbsEnv (projectSndExpr e_u) v_r As_r ρ₁ (idx + 2) ρ_out)
      (hdisj : ∀ id ∈ As_l.map RegionAbs.absId, id ∉ As_r.map RegionAbs.absId) :
      ToAbsEnv e_u (.pair v_l v_r) (As_l ++ As_r) ρ idx ρ_out
  | sharedBorrow {e_u : HLLC.Expr} (absId : AbsId) (regions : List RegionVar) (ℓ : Loan)
      {ρ : HLLCEnv} {idx : Nat} :
      ToAbsEnv e_u (.borrowShr ℓ) [{ absId := absId, regions := regions, vals := [.borrowShr ℓ] }] ρ idx
        (ρ.set (backVar absId) (.lam (tmpVar idx) (.val (.lit .unit))))
  | sharedLoan {e_u : HLLC.Expr} (absId : AbsId) (regions : List RegionVar) (ℓ : Loan) (v : Val)
      {ρ : HLLCEnv} {idx : Nat} :
      ToAbsEnv e_u (.loanShr ℓ v) [{ absId := absId, regions := regions, vals := [.loanShr ℓ v] }] ρ idx
        (ρ.set (backVar absId) (.lam (tmpVar idx) (.val (.lit .unit))))
  | mutLoan {e_u : HLLC.Expr} (absId : AbsId) (regions : List RegionVar) (ℓ : Loan) (τ : Ty := .int)
      {ρ : HLLCEnv} {idx : Nat} :
      ToAbsEnv e_u (.loanMut ℓ τ) [{ absId := absId, regions := regions, vals := [.loanMut ℓ τ] }] ρ idx
        (ρ.set (backVar absId) (.lam (tmpVar idx) (.val (.lit .unit))))
  | mutBorrow {e_u : HLLC.Expr} {ℓ : Loan} {v : Val} {As : List RegionAbs}
      (absId : AbsId) (regions : List RegionVar) {τ : Ty} {ρ : HLLCEnv} {idx : Nat}
      (hnoBorBot : v.hasNoBorrowsOrBot = Bool.true)
      (hinner : ToAbs v As)
      (hnotMem : absId ∉ As.map RegionAbs.absId)
      (hsize : v.sizeof = τ.sizeof := by rfl)
      (hty : v.ty = τ := by first | rfl | assumption) :
      ToAbsEnv e_u (.borrowMut ℓ v)
        [{ absId := absId
           regions := regions
           vals := .borrowMut ℓ (.ignored τ) :: As.flatMap RegionAbs.vals }]
        ρ idx (applyToAbsMutBorrowEnv e_u v As absId ρ idx)

theorem ToAbsHLLC.toToAbs {e_u : HLLC.Expr} {v : Val} {As : List RegionAbs}
    {k k_out : HLLC.Expr} {idx : Nat} (h : ToAbsHLLC e_u v As k idx k_out) : ToAbs v As := by
  induction h with
  | empty hplain => exact .empty hplain
  | plain absId regions hplain => exact .plain absId regions hplain
  | sumLeft _ ih => exact .sumLeft ih
  | sumRight _ ih => exact .sumRight ih
  | pair _ _ hdisj ihl ihr => exact .pair ihl ihr hdisj
  | sharedBorrow absId regions ℓ => exact .sharedBorrow absId regions ℓ
  | sharedLoan absId regions ℓ v => exact .sharedLoan absId regions ℓ v
  | mutLoan absId regions ℓ τ => exact .mutLoan absId regions ℓ τ
  | mutBorrow absId regions hnoBor hinner hnotMem hsize hty =>
    exact .mutBorrow absId regions hnoBor hinner hnotMem hsize hty

theorem ToAbsEnv.toToAbs {e_u : HLLC.Expr} {v : Val} {As : List RegionAbs}
    {ρ ρ_out : HLLCEnv} {idx : Nat} (h : ToAbsEnv e_u v As ρ idx ρ_out) : ToAbs v As := by
  induction h with
  | empty hplain => exact .empty hplain
  | plain absId regions hplain => exact .plain absId regions hplain
  | sumLeft _ ih => exact .sumLeft ih
  | sumRight _ ih => exact .sumRight ih
  | pair _ _ hdisj ihl ihr => exact .pair ihl ihr hdisj
  | sharedBorrow absId regions ℓ => exact .sharedBorrow absId regions ℓ
  | sharedLoan absId regions ℓ v => exact .sharedLoan absId regions ℓ v
  | mutLoan absId regions ℓ τ => exact .mutLoan absId regions ℓ τ
  | mutBorrow absId regions hnoBor hinner hnotMem hsize hty =>
    exact .mutBorrow absId regions hnoBor hinner hnotMem hsize hty

theorem ToAbsHLLC.nodup_absId {e_u : HLLC.Expr} {v : Val} {As : List RegionAbs}
    {k k_out : HLLC.Expr} {idx : Nat} (h : ToAbsHLLC e_u v As k idx k_out) :
    (As.map RegionAbs.absId).Nodup :=
  h.toToAbs.nodup_absId

theorem ToAbsEnv.nodup_absId {e_u : HLLC.Expr} {v : Val} {As : List RegionAbs}
    {ρ ρ_out : HLLCEnv} {idx : Nat} (h : ToAbsEnv e_u v As ρ idx ρ_out) :
    (As.map RegionAbs.absId).Nodup :=
  h.toToAbs.nodup_absId

/-- Synthesize the HLLC closure expression for `MergeAbs A₀ A₁ A` around continuation `k`. -/
def synthesizeMergeAbsCont (A₀ A₁ A : RegionAbs) (k : HLLC.Expr) : HLLC.Expr :=
  let m := A.numLoansMut
  let m₁ := A₁.numLoansMut
  let n₀ := A₀.numBorrowsMut
  let n₁ := A₁.numBorrowsMut
  let inVars := (List.range m).map (fun i => tmpVar (1 + i))
  let outVars₁ := (List.range n₁).map (fun i => tmpVar (1 + m + i))
  let outVars₀ := (List.range n₀).map (fun i => tmpVar (1 + m + n₁ + i))
  let inTable := A.loansMutTyped.zip inVars
  let outTable₁ := A₁.borrowsMutTyped.zip outVars₁
  let outTable₀ := A₀.borrowsMutTyped.zip outVars₀
  let argsFor₁ : List HLLC.Expr := A₁.loansMutTyped.map (lookupLoanVarExpr inTable)
  let argsFor₀ : List HLLC.Expr := A₀.loansMutTyped.map (lookupLoanVarExpr (outTable₁ ++ inTable))
  let mergedOutExprs : List HLLC.Expr := A.borrowsMutTyped.map (lookupLoanVarExpr (outTable₀ ++ outTable₁))
  let call₁ := HLLC.Expr.app (.var (backVar A₁.absId)) (mkTupleExpr argsFor₁)
  let call₀ := HLLC.Expr.app (.var (backVar A₀.absId)) (mkTupleExpr argsFor₀)
  let tmpScratch := 1 + m + m₁ + n₁ + n₀ + 1
  let body :=
    letTuple inVars (.var (tmpVar 0))
      (letTuple outVars₁ call₁
        (letTuple outVars₀ call₀
          (mkTupleExpr mergedOutExprs)
          (tmpScratch + inVars.length + outVars₁.length))
        (tmpScratch + inVars.length))
      tmpScratch
  .letIn (backVar A.absId) (.lam (tmpVar 0) body) k

/-- Compose the closed backward closures of `A₀` and `A₁` into `A` in `ρ` (`StateRel.mergeAbs`). -/
def applyMergeAbsHLLC (A₀ A₁ A : RegionAbs) (ρ : HLLCEnv) : HLLCEnv :=
  let m := A.numLoansMut
  let m₁ := A₁.numLoansMut
  let n₀ := A₀.numBorrowsMut
  let n₁ := A₁.numBorrowsMut
  let inVars := (List.range m).map (fun i => tmpVar (1 + i))
  let outVars₁ := (List.range n₁).map (fun i => tmpVar (1 + m + i))
  let outVars₀ := (List.range n₀).map (fun i => tmpVar (1 + m + n₁ + i))
  let inTable := A.loansMutTyped.zip inVars
  let outTable₁ := A₁.borrowsMutTyped.zip outVars₁
  let outTable₀ := A₀.borrowsMutTyped.zip outVars₀
  let argsFor₁ : List HLLC.Expr := A₁.loansMutTyped.map (lookupLoanVarExpr inTable)
  let argsFor₀ : List HLLC.Expr := A₀.loansMutTyped.map (lookupLoanVarExpr (outTable₁ ++ inTable))
  let mergedOutExprs : List HLLC.Expr := A.borrowsMutTyped.map (lookupLoanVarExpr (outTable₀ ++ outTable₁))
  let call₁ := HLLC.Expr.app (.var (backVar A₁.absId)) (mkTupleExpr argsFor₁)
  let call₀ := HLLC.Expr.app (.var (backVar A₀.absId)) (mkTupleExpr argsFor₀)
  let tmpScratch := 1 + m + m₁ + n₁ + n₀ + 1
  let body :=
    letTuple inVars (.var (tmpVar 0))
      (letTuple outVars₁ call₁
        (letTuple outVars₀ call₀
          (mkTupleExpr mergedOutExprs)
          (tmpScratch + inVars.length + outVars₁.length))
        (tmpScratch + inVars.length))
      tmpScratch
  let f_merged : HLLC.Val := .lam (tmpVar 0) (body.substMany ρ)
  ((ρ.erase (backVar A₀.absId)).erase (backVar A₁.absId)).set (backVar A.absId) f_merged

/-- Continuation-transforming region abstraction merge judgment (`: Prop`),
carrying the synthesized HLLC continuation `k_out : HLLC.Expr` as its output index. -/
inductive MergeAbsHLLC (A₀ A₁ A : RegionAbs) (k : HLLC.Expr) : HLLC.Expr → Prop where
  | mk (hmerge : MergeAbs A₀ A₁ A) :
      MergeAbsHLLC A₀ A₁ A k (synthesizeMergeAbsCont A₀ A₁ A k)

/-- Environment-updating region abstraction merge judgment (`: Prop`),
carrying the updated HLLC environment `ρ_out : HLLCEnv` as its output index. -/
inductive MergeAbsEnv (A₀ A₁ A : RegionAbs) (ρ : HLLCEnv) : HLLCEnv → Prop where
  | mk (hmerge : MergeAbs A₀ A₁ A) :
      MergeAbsEnv A₀ A₁ A ρ (applyMergeAbsHLLC A₀ A₁ A ρ)

theorem MergeAbsHLLC.toMergeAbs {A₀ A₁ A : RegionAbs} {k k_out : HLLC.Expr}
    (h : MergeAbsHLLC A₀ A₁ A k k_out) : MergeAbs A₀ A₁ A := by
  cases h with
  | mk hmerge => exact hmerge

theorem MergeAbsEnv.toMergeAbs {A₀ A₁ A : RegionAbs} {ρ ρ_out : HLLCEnv}
    (h : MergeAbsEnv A₀ A₁ A ρ ρ_out) : MergeAbs A₀ A₁ A := by
  cases h with
  | mk hmerge => exact hmerge

theorem ToAbsEnv.preserves_noTmpVars {e_u : HLLC.Expr} {v : Val} {As : List RegionAbs}
    {ρ ρ_out : HLLCEnv} {idx : Nat}
    (htoAbs : ToAbsEnv e_u v As ρ idx ρ_out) (h : ρ.NoTmpVars) :
    ρ_out.NoTmpVars := by
  induction htoAbs with
  | empty _ => exact h
  | plain absId _ _ => exact HLLCEnv.noTmpVars_set h (backVar_ne_tmpVar absId) _
  | sharedBorrow absId _ _ => exact HLLCEnv.noTmpVars_set h (backVar_ne_tmpVar absId) _
  | sharedLoan absId _ _ _ => exact HLLCEnv.noTmpVars_set h (backVar_ne_tmpVar absId) _
  | mutLoan absId _ _ _ => exact HLLCEnv.noTmpVars_set h (backVar_ne_tmpVar absId) _
  | sumLeft _ ih => exact ih h
  | sumRight _ ih => exact ih h
  | pair _ _ _ ih_l ih_r => exact ih_r (ih_l h)
  | mutBorrow absId _ _ _ _ _ _ => exact HLLCEnv.noTmpVars_set h (backVar_ne_tmpVar absId) _

theorem HLLCEnv.noTmpVars_applyMergeAbsHLLC {A₀ A₁ A : RegionAbs} {ρ : HLLCEnv}
    (h : ρ.NoTmpVars) :
    (applyMergeAbsHLLC A₀ A₁ A ρ).NoTmpVars := by
  unfold applyMergeAbsHLLC
  exact HLLCEnv.noTmpVars_set
    (HLLCEnv.noTmpVars_erase (HLLCEnv.noTmpVars_erase h _) _)
    (backVar_ne_tmpVar A.absId) _

theorem MergeAbsEnv.preserves_noTmpVars {A₀ A₁ A : RegionAbs} {ρ ρ_out : HLLCEnv}
    (hmerge : MergeAbsEnv A₀ A₁ A ρ ρ_out) (h : ρ.NoTmpVars) :
    ρ_out.NoTmpVars := by
  cases hmerge with
  | mk _ => exact HLLCEnv.noTmpVars_applyMergeAbsHLLC h

/-- Synthesize the HLLC closure wrapper for `StateRelHLLC.absPerm` when permuting `A.vals` to `vals'`:
rebinds `backVar A.absId` to permute the `.loanMut` inputs and `.borrowMut` outputs according to `vals'`. -/
def synthesizeAbsPermCont (A : RegionAbs) (vals' : List Val) (k : HLLC.Expr) : HLLC.Expr :=
  let A' : RegionAbs := { A with vals := vals' }
  let m' := A'.loansMutTyped.length
  let n := A.borrowsMutTyped.length
  let inVars' := (List.range m').map (fun i => tmpVar (1 + i))
  let outVars := (List.range n).map (fun i => tmpVar (1 + m' + i))
  let inTable' := A'.loansMutTyped.zip inVars'
  let outTable := A.borrowsMutTyped.zip outVars
  let argsForA : List HLLC.Expr := A.loansMutTyped.map (lookupLoanVarExpr inTable')
  let outExprs' : List HLLC.Expr := A'.borrowsMutTyped.map (lookupLoanVarExpr outTable)
  let callA := HLLC.Expr.app (.var (backVar A.absId)) (mkTupleExpr argsForA)
  let tmpScratch := 1 + m' + n + 1
  let body :=
    letTuple inVars' (.var (tmpVar 0))
      (letTuple outVars callA
        (mkTupleExpr outExprs')
        (tmpScratch + inVars'.length))
      tmpScratch
  .letIn (backVar A.absId) (.lam (tmpVar 0) body) k

/-- Update `ρ` for `StateRelEnv.absPerm` when permuting `A.vals` to `vals'`. -/
def applyAbsPermHLLC (A : RegionAbs) (vals' : List Val) (ρ : HLLCEnv) : HLLCEnv :=
  let A' : RegionAbs := { A with vals := vals' }
  let m' := A'.loansMutTyped.length
  let n := A.borrowsMutTyped.length
  let inVars' := (List.range m').map (fun i => tmpVar (1 + i))
  let outVars := (List.range n).map (fun i => tmpVar (1 + m' + i))
  let inTable' := A'.loansMutTyped.zip inVars'
  let outTable := A.borrowsMutTyped.zip outVars
  let argsForA : List HLLC.Expr := A.loansMutTyped.map (lookupLoanVarExpr inTable')
  let outExprs' : List HLLC.Expr := A'.borrowsMutTyped.map (lookupLoanVarExpr outTable)
  let callA := HLLC.Expr.app (.var (backVar A.absId)) (mkTupleExpr argsForA)
  let tmpScratch := 1 + m' + n + 1
  let body :=
    letTuple inVars' (.var (tmpVar 0))
      (letTuple outVars callA
        (mkTupleExpr outExprs')
        (tmpScratch + inVars'.length))
      tmpScratch
  ρ.set (backVar A.absId) (.lam (tmpVar 0) (body.substMany ρ))

theorem HLLCEnv.noTmpVars_applyAbsPermHLLC {A : RegionAbs} {vals' : List Val} {ρ : HLLCEnv}
    (h : ρ.NoTmpVars) :
    (applyAbsPermHLLC A vals' ρ).NoTmpVars := by
  unfold applyAbsPermHLLC
  exact HLLCEnv.noTmpVars_set h (backVar_ne_tmpVar A.absId) _

/-- Update `S` by permuting `A.vals` to `vals'` and updating `backVar A.absId` in `S.ρ`. -/
def EnvState.permAbsVals (S : EnvState) (A : RegionAbs) (vals' : List Val) : EnvState :=
  S.stepTo (S.Ω.updateAbsVals A.absId vals') (applyAbsPermHLLC A vals' S.ρ)

/-! ## HLLC Continuation-Transforming Refinement (`StateRelHLLC`) -/

/-- Step-by-step HLLC continuation transformer for `StateRel`:
given `Ω_l ≤ Ω_r` and continuation `k_r` for `Ω_r`, synthesizes continuation `k_l` for `Ω_l`. -/
inductive StateRelHLLC : State → State → HLLC.Expr → HLLC.Expr → Prop where
  | refl (Ω : State) (k : HLLC.Expr) :
      StateRelHLLC Ω Ω k k
  | trans {Ω₀ Ω₁ Ω₂ : State} {k₀ k₁ k₂ : HLLC.Expr}
      (h₀₁ : StateRelHLLC Ω₀ Ω₁ k₁ k₀)
      (h₁₂ : StateRelHLLC Ω₁ Ω₂ k₂ k₁) :
      StateRelHLLC Ω₀ Ω₂ k₂ k₀
  | toSymbolic {Ω_l Ω_r : State} {h : Hole} {v : Val} {σ : SymId} {τ : Ty} {k_r : HLLC.Expr}
      (hlook : Ω_l.lookup h = some v)
      (hplain : v.isPlainVal = Bool.true)
      (hfresh : Ω_l.FreshSym σ)
      (hupd : Ω_l.update h (.sym σ τ) = some Ω_r)
      (hsize : v.sizeof = τ.sizeof := by rfl)
      (hty : v.ty = τ := by first | rfl | assumption)
      (huniq : h.UniqueAbsIn Ω_l := by first | trivial | decide) :
      StateRelHLLC Ω_l Ω_r k_r (.letIn (symVar σ) (holeOrValToExprHLLC Ω_l h v) k_r)
  | moveValue {Ω_l Ω₁ : State} {h : Hole} {v : Val} {u : Unnamed} {τ : Ty} {k_r : HLLC.Expr}
      (hlook : Ω_l.lookup h = some v)
      (hnoOuterLoan : v.hasOuterLoan = Bool.false)
      (hnotInBor : h.insideBorrowedValue = Bool.false)
      (hnotInAbs : h.insideAbs = Bool.false)
      (hupd : Ω_l.update h (.bot τ) = some Ω₁)
      (hfresh : Ω₁ (.unnamed u) = none)
      (hsize : v.sizeof = τ.sizeof := by rfl) :
      StateRelHLLC Ω_l (Ω₁.set (.unnamed u) v) k_r (.letIn (anonVar u) (holeOrValToExprHLLC Ω_l h v) k_r)
  | toAbs {Ω_l : State} {u : Unnamed} {v : Val} {As : List RegionAbs} {k_r k_l : HLLC.Expr}
      (hlook : Ω_l (.unnamed u) = some v)
      (htoAbs : ToAbsHLLC (.var (anonVar u)) v As k_r 0 k_l)
      (hnodup : (As.map RegionAbs.absId).Nodup)
      (hfresh : ∀ A ∈ As, Ω_l.FreshAbsId A.absId) :
      StateRelHLLC Ω_l ((Ω_l.erase (.unnamed u)).pushAbsList As) k_r k_l
  | mergeAbs {Ω_l : State} {A₀ A₁ A : RegionAbs} {k_r k_l : HLLC.Expr}
      (hA₀ : Ω_l.findAbs? A₀.absId = some A₀)
      (hA₁ : Ω_l.findAbs? A₁.absId = some A₁)
      (hne : A₀.absId ≠ A₁.absId)
      (hmerge : MergeAbsHLLC A₀ A₁ A k_r k_l)
      (huniq₀ : Ω_l.UniqueAbsAt A₀.absId := by first | trivial | decide)
      (huniq₁ : Ω_l.UniqueAbsAt A₁.absId := by first | trivial | decide)
      (hfreshAbs : ((Ω_l.removeAbs A₀.absId).removeAbs A₁.absId).FreshAbsId A.absId := by decide)
      (hnoDupShr : ∀ ℓ : Loan,
        A₁.containsBorrowShrRes ℓ = Bool.true → A.containsBorrowShrRes ℓ = Bool.false →
          ¬ ((Ω_l.removeAbs A₀.absId).removeAbs A₁.absId).containsLoanShr ℓ :=
        by intro _ h₁ h₂; rw [h₁] at *; cases h₂)
      (hnoDupMut : ∀ ℓ : Loan,
        A₀.containsLoanMut ℓ = Bool.true → A.containsLoanMut ℓ = Bool.false →
          ((Ω_l.removeAbs A₀.absId).removeAbs A₁.absId).FreshLoan ℓ ∧ A.containsLoan ℓ = Bool.false :=
        by intro _ h₁ h₂; rw [h₁] at *; cases h₂) :
      StateRelHLLC Ω_l (((Ω_l.removeAbs A₀.absId).removeAbs A₁.absId).pushAbs A) k_r k_l
  | clearAbs {Ω_l : State} {A : RegionAbs} {k_r : HLLC.Expr}
      (hA : Ω_l.findAbs? A.absId = some A)
      (hempty : A.vals = [])
      (huniq : Ω_l.UniqueAbsAt A.absId := by first | trivial | decide) :
      StateRelHLLC Ω_l (Ω_l.removeAbs A.absId) k_r k_r
  | freshMutLoan {Ω_l Ω₁ : State} {h : Hole} {v : Val} {ℓ : Loan} {τ : Ty} {u : Unnamed} {k_r : HLLC.Expr}
      (hlook : Ω_l.lookup h = some v)
      (hfreshLoan : Ω_l.FreshLoan ℓ)
      (hupd : Ω_l.update h (.loanMut ℓ τ) = some Ω₁)
      (hfreshAnon : Ω₁ (.unnamed u) = none)
      (hsize : v.sizeof = τ.sizeof := by rfl)
      (hnotInShr : h.insideSharedValue = Bool.false := by decide)
      (hnotInAbs : h.insideAbs = Bool.false := by decide) :
      StateRelHLLC Ω_l (Ω₁.set (.unnamed u) (.borrowMut ℓ v)) k_r
        (.letIn (anonVar u) (holeOrValToExprHLLC Ω_l h v) k_r)
  | freshSharedLoan {Ω_l Ω_r : State} {h : Hole} {v : Val} {ℓ : Loan} {k_r : HLLC.Expr}
      (hlook : Ω_l.lookup h = some v)
      (hfreshLoan : Ω_l.FreshLoan ℓ)
      (hupd : Ω_l.update h (.loanShr ℓ v) = some Ω_r)
      (hnotLoanShr : ∀ ℓ₀ w, v ≠ .loanShr ℓ₀ w := by rintro _ _ ⟨⟩)
      (huniq : h.UniqueAbsIn Ω_l := by first | trivial | decide)
      (hnotStepShr : ∀ h', h ≠ .step h' .loanShr := by rintro _ ⟨⟩) :
      StateRelHLLC Ω_l Ω_r k_r k_r
  | reborrowMutBorrow {Ω_l Ω₁ : State} {h : Hole} {ℓ₀ ℓ₁ : Loan} {v : Val} {τ : Ty} {u : Unnamed} {k_r : HLLC.Expr}
      (hlook : Ω_l.lookup h = some (.borrowMut ℓ₀ v))
      (hfreshLoan : Ω_l.FreshLoan ℓ₁)
      (hupd : Ω_l.update h (.borrowMut ℓ₁ v) = some Ω₁)
      (hfreshAnon : Ω₁ (.unnamed u) = none)
      (hsize : v.sizeof = τ.sizeof := by rfl)
      (huniq : h.UniqueAbsIn Ω_l := by first | trivial | decide) :
      StateRelHLLC Ω_l (Ω₁.set (.unnamed u) (.borrowMut ℓ₀ (.loanMut ℓ₁ τ))) k_r
        (.letIn (anonVar u) (holeOrValToExprHLLC Ω_l h v) k_r)
  | freshSharedBorrow {Ω_l : State} {h : Hole} {ℓ : Loan} {v : Val} {u : Unnamed} {k_r : HLLC.Expr}
      (hlook : Ω_l.lookup h = some (.loanShr ℓ v))
      (hfreshAnon : Ω_l (.unnamed u) = none) :
      StateRelHLLC Ω_l (Ω_l.set (.unnamed u) (.borrowShr ℓ)) k_r
        (.letIn (anonVar u) (holeOrValToExprHLLC Ω_l h v) k_r)
  | reborrowSharedLoan {Ω_l Ω₁ Ω₂ Ω₃ : State} {h_loan : Hole} {ℓ₀ ℓ₁ : Loan} {v v_keep v_fresh : Val}
      {splits : List (Loan × Loan)}
      {absId : AbsId} {regions : List RegionVar} {k_r : HLLC.Expr}
      (hlook : Ω_l.lookup h_loan = some (.loanShr ℓ₀ v))
      (hpart : SharedReborrowVal Ω_l v v_keep v_fresh splits)
      (hfreshLoan : Ω_l.FreshLoan ℓ₁)
      (hfreshAbs : Ω_l.FreshAbsId absId)
      (hupd : Ω_l.update h_loan (.loanShr ℓ₁ v_fresh) = some Ω₁)
      (hnoLoanShr : ¬ Ω₁.containsLoanShr ℓ₀)
      (hrew : RewriteBorrowShrRes ℓ₀ ℓ₁ Ω₁ Ω₂)
      (hnoMut : Ω₁ = Ω₂ ∨ (¬ Ω₂.containsBorrowShrRes ℓ₀ → Ω₂.FreshLoan ℓ₀) := by left; rfl)
      (hnodupInner : v.allLoansShr.Nodup := by decide)
      (huniqInner : ∀ Ω_c, Ω_l.update h_loan (.lit .unit) = some Ω_c →
        ∀ ℓ' ∈ v.allLoansShr, ¬ Ω_c.containsLoanShr ℓ' ∧ ¬ Ω_c.containsLoanMut ℓ' ∧ ¬ Ω_c.containsBorrowMut ℓ' :=
        by intro _ _ _ h; cases h)
      (huniq : h_loan.UniqueAbsIn Ω_l := by first | trivial | decide)
      (hfreshSplits : ∀ p ∈ splits, Ω_l.FreshLoan p.2 := by rintro _ ⟨⟩)
      (hneSplits : ∀ p ∈ splits, p.2 ≠ ℓ₁ := by rintro _ ⟨⟩)
      (hnodupSplits : (splits.map Prod.snd).Nodup := by simp)
      (hrewSplits : RewriteBorrowShrList splits Ω₂ Ω₃ := by first | exact .nil _ | assumption) :
      StateRelHLLC Ω_l
        (Ω₃.pushAbs
          { absId := absId, regions := regions, vals := [.borrowShr ℓ₁, .loanShr ℓ₀ v_keep] })
        k_r
        (bindValSyms v_fresh (holeOrValToExprHLLC Ω_l h_loan v)
          (.letIn (backVar absId) (.val (.lam (tmpVar 0) (.val (.lit .unit)))) k_r))
  | absEndSharedLoan {Ω_l Ω_r : State} {h : Hole} {ℓ : Loan} {v : Val} {k_r : HLLC.Expr}
      (hinAbs : h.insideAbs = Bool.true)
      (hlook : Ω_l.lookup h = some (.loanShr ℓ v))
      (hnoBor : ¬ Ω_l.containsBorrowShrRes ℓ)
      (hupd : Ω_l.update h v = some Ω_r)
      (hfreshLoan : Ω_r.FreshLoan ℓ)
      (huniq : h.UniqueAbsIn Ω_l := by first | trivial | decide) :
      StateRelHLLC Ω_l Ω_r k_r k_r
  | absEndDupSharedBorrow {Ω_l : State} {A : RegionAbs} {ℓ : Loan} {pre suf : List Val} {k_r : HLLC.Expr}
      (hA : Ω_l.findAbs? A.absId = some A)
      (hvals : A.vals = pre ++ [.borrowShr ℓ, .borrowShr ℓ] ++ suf)
      (hloan : ∃ h_loan v_loan, Ω_l.lookup h_loan = some (.loanShr ℓ v_loan))
      (huniq : Ω_l.UniqueAbsAt A.absId := by first | trivial | decide) :
      StateRelHLLC Ω_l (Ω_l.updateAbsVals A.absId (pre ++ [.borrowShr ℓ] ++ suf)) k_r k_r
  | reborrowSharedBorrow {Ω_l Ω₁ Ω₂ Ω_r : State} {h_loan : Hole} {ℓ₀ ℓ₁ : Loan} {v v_keep v_fresh : Val}
      {splits : List (Loan × Loan)}
      {absId : AbsId} {regions : List RegionVar} {k_r : HLLC.Expr}
      (hloan : Ω_l.lookup h_loan = some (.loanShr ℓ₀ v))
      (hpart : SharedReborrowVal Ω_l v v_keep v_fresh splits)
      (hfreshLoan : Ω_l.FreshLoan ℓ₁)
      (hfreshAbs : Ω_l.FreshAbsId absId)
      (hupd : Ω_l.update h_loan (.loanShr ℓ₀ v_keep) = some Ω₁)
      (hrew : RewriteBorrowShr ℓ₀ ℓ₁ Ω₁ Ω₂)
      (hnodupInner : v.allLoansShr.Nodup := by decide)
      (huniqInner : ∀ Ω_c, Ω_l.update h_loan (.lit .unit) = some Ω_c →
        ∀ ℓ' ∈ v.allLoansShr, ¬ Ω_c.containsLoanShr ℓ' ∧ ¬ Ω_c.containsLoanMut ℓ' ∧ ¬ Ω_c.containsBorrowMut ℓ' :=
        by intro _ _ _ h; cases h)
      (huniq : h_loan.UniqueAbsIn Ω_l := by first | trivial | decide)
      (hfreshSplits : ∀ p ∈ splits, Ω_l.FreshLoan p.2 := by rintro _ ⟨⟩)
      (hneSplits : ∀ p ∈ splits, p.2 ≠ ℓ₁ := by rintro _ ⟨⟩)
      (hnodupSplits : (splits.map Prod.snd).Nodup := by simp)
      (hrewSplits : RewriteBorrowShrList splits Ω₂ Ω_r := by first | exact .nil _ | assumption) :
      StateRelHLLC Ω_l
        (Ω_r.pushAbs
          { absId := absId, regions := regions, vals := [.borrowShr ℓ₀, .loanShr ℓ₁ v_fresh] })
        k_r
        (bindValSyms v_fresh (holeOrValToExprHLLC Ω_l h_loan v)
          (.letIn (backVar absId) (.val (.lam (tmpVar 0) (.val (.lit .unit)))) k_r))
  | absClearValue {Ω_l : State} {A : RegionAbs} {v : Val} {pre suf : List Val} {k_r : HLLC.Expr}
      (hA : Ω_l.findAbs? A.absId = some A)
      (hplain : v.hasNoLoansOrBorrows = Bool.true)
      (hvals : A.vals = pre ++ [v] ++ suf)
      (huniq : Ω_l.UniqueAbsAt A.absId := by first | trivial | decide) :
      StateRelHLLC Ω_l (Ω_l.updateAbsVals A.absId (pre ++ suf)) k_r k_r
  | absDeconstructPair {Ω_l : State} {A : RegionAbs} {v₀ v₁ : Val} {pre suf : List Val} {k_r : HLLC.Expr}
      (hA : Ω_l.findAbs? A.absId = some A)
      (hvals : A.vals = pre ++ [.pair v₀ v₁] ++ suf)
      (hplain₀ : v₀.hasNoBorrows = Bool.true := by decide)
      (hplain₁ : v₁.hasNoBorrows = Bool.true := by decide)
      (huniq : Ω_l.UniqueAbsAt A.absId := by first | trivial | decide) :
      StateRelHLLC Ω_l (Ω_l.updateAbsVals A.absId (pre ++ [v₀, v₁] ++ suf)) k_r k_r
  | absDeconstructSum {Ω_l : State} {A : RegionAbs} {w v : Val} {τ : Ty} {pre suf : List Val} {k_r : HLLC.Expr}
      (hA : Ω_l.findAbs? A.absId = some A)
      (hw : w = .left v τ ∨ w = .right v τ)
      (hvals : A.vals = pre ++ [w] ++ suf)
      (hplain : v.hasNoBorrows = Bool.true := by decide)
      (huniq : Ω_l.UniqueAbsAt A.absId := by first | trivial | decide) :
      StateRelHLLC Ω_l (Ω_l.updateAbsVals A.absId (pre ++ [v] ++ suf)) k_r k_r
  | anonValue {Ω_l : State} {u : Unnamed} {v : Val} {k_r : HLLC.Expr}
      (hfreshAnon : Ω_l (.unnamed u) = none)
      (hclear : v.isAnonClearable = Bool.true) :
      StateRelHLLC Ω_l (Ω_l.set (.unnamed u) v) k_r (.letIn (anonVar u) (translateValHLLC Ω_l v) k_r)
  | absPerm {Ω_l : State} {A : RegionAbs} {vals' : List Val} {k_r : HLLC.Expr}
      (hA : Ω_l.findAbs? A.absId = some A)
      (hperm : A.vals.Perm vals')
      (huniq : Ω_l.UniqueAbsAt A.absId := by first | trivial | decide) :
      StateRelHLLC Ω_l (Ω_l.updateAbsVals A.absId vals') k_r (synthesizeAbsPermCont A vals' k_r)
  | substLoan {Ω_l : State} {ℓ_new ℓ_old : Loan} {k_r : HLLC.Expr}
      (hfresh : Ω_l.FreshLoan ℓ_new)
      (hvalid : Ω_l.ValidSubstLoan ℓ_old) :
      StateRelHLLC Ω_l (Ω_l.substLoan ℓ_new ℓ_old) k_r k_r

theorem EnvState.RhoWF.updateAbsVals_of_perm {S : EnvState} {A : RegionAbs} {vals' : List Val}
    (hA : S.findAbs? A.absId = some A) (hperm : A.vals.Perm vals')
    (hwf : S.RhoWF) :
    (S.updateAbsVals A.absId vals').RhoWF where
  sym_bound σ hnot := by
    apply hwf.sym_bound σ
    intro hfresh
    apply hnot
    rintro (⟨id, v, hlook, hsym⟩ | ⟨B', hB', hsym⟩)
    · exact hfresh (Or.inl ⟨id, v, hlook, hsym⟩)
    · simp only [EnvState.updateAbsVals, State.updateAbsVals, List.mem_map] at hB'
      obtain ⟨B, hB, hB'_eq⟩ := hB'
      by_cases h : B.absId == A.absId
      · simp only [h, ↓reduceIte] at hB'_eq
        subst hB'_eq
        simp only [RegionAbs.containsSym, List.any_eq_true] at hsym
        obtain ⟨v, hv', hvsym⟩ := hsym
        have hv : v ∈ A.vals := hperm.symm.subset hv'
        have hA_mem : A ∈ S.Ω.abs := List.mem_of_find?_eq_some hA
        exact hfresh (Or.inr ⟨A, hA_mem, List.any_eq_true.mpr ⟨v, hv, hvsym⟩⟩)
      · simp only [h, Bool.false_eq_true, ↓reduceIte] at hB'_eq
        subst hB'_eq
        exact hfresh (Or.inr ⟨B, hB, hsym⟩)
  abs_bound B' hB' := by
    simp only [EnvState.updateAbsVals, State.updateAbsVals, List.mem_map] at hB'
    obtain ⟨B, hB, hB'_eq⟩ := hB'
    have hId : B'.absId = B.absId := by
      by_cases h : B.absId == A.absId <;> simp only [h, Bool.false_eq_true, ↓reduceIte] at hB'_eq <;>
        subst hB'_eq <;> rfl
    rw [EnvState.ρ_updateAbsVals, hId]
    exact hwf.abs_bound B hB
  no_tmp := hwf.no_tmp

/-- State refinement on bundled `EnvState`s (`S₀ ≤ S₁`), tracking both the LLBC# refinement
`StateRel S₀.Ω S₁.Ω` and the induced HLLC environment transition `S₀.ρ ↦ S₁.ρ`. -/
inductive StateRelEnv : EnvState → EnvState → Prop where
  | refl (S : EnvState) :
      StateRelEnv S S
  | trans {S₀ S₁ S₂ : EnvState}
      (h₀₁ : StateRelEnv S₀ S₁)
      (h₁₂ : StateRelEnv S₁ S₂) :
      StateRelEnv S₀ S₂
  | toSymbolic {S_l : EnvState} {Ω_r : State} {h : Hole} {v : Val} {σ : SymId} {τ : Ty}
      (hlook : S_l.lookup h = some v)
      (hplain : v.isPlainVal = Bool.true)
      (hfresh : S_l.FreshSym σ)
      (hupd : S_l.Ω.update h (.sym σ τ) = some Ω_r)
      (hsize : v.sizeof = τ.sizeof := by rfl)
      (hty : v.ty = τ := by first | rfl | assumption)
      (huniq : h.UniqueAbsIn S_l.Ω := by first | trivial | decide) :
      StateRelEnv S_l
        (S_l.stepTo Ω_r
          (match evalVal S_l.Ω S_l.ρ v with
           | some hv => S_l.ρ.set (symVar σ) hv
           | none => S_l.ρ))
  | moveValue {S_l : EnvState} {Ω₁ : State} {h : Hole} {v : Val} {u : Unnamed} {τ : Ty}
      (hlook : S_l.lookup h = some v)
      (hnoOuterLoan : v.hasOuterLoan = Bool.false)
      (hnotInBor : h.insideBorrowedValue = Bool.false)
      (hnotInAbs : h.insideAbs = Bool.false)
      (hupd : S_l.Ω.update h (.bot τ) = some Ω₁)
      (hfresh : Ω₁ (.unnamed u) = none)
      (hsize : v.sizeof = τ.sizeof := by rfl) :
      StateRelEnv S_l
        (S_l.stepTo (Ω₁.set (.unnamed u) v)
          (match evalVal S_l.Ω S_l.ρ v with
           | some hv => S_l.ρ.set (anonVar u) hv
           | none => S_l.ρ))
  | toAbs {S_l : EnvState} {u : Unnamed} {v : Val} {As : List RegionAbs} {ρ_out : HLLCEnv}
      (hlook : S_l (.unnamed u) = some v)
      (htoAbs : ToAbsEnv (toAbsSourceExpr S_l.Ω S_l.ρ u v) v As (S_l.ρ.erase (anonVar u)) 0 ρ_out)
      (hnodup : (As.map RegionAbs.absId).Nodup)
      (hfresh : ∀ A ∈ As, S_l.FreshAbsId A.absId) :
      StateRelEnv S_l
        (S_l.stepTo ((S_l.Ω.erase (.unnamed u)).pushAbsList As) ρ_out)
  | mergeAbs {S_l : EnvState} {A₀ A₁ A : RegionAbs} {ρ_out : HLLCEnv}
      (hA₀ : S_l.findAbs? A₀.absId = some A₀)
      (hA₁ : S_l.findAbs? A₁.absId = some A₁)
      (hne : A₀.absId ≠ A₁.absId)
      (hmerge : MergeAbsEnv A₀ A₁ A S_l.ρ ρ_out)
      (huniq₀ : S_l.UniqueAbsAt A₀.absId := by first | trivial | decide)
      (huniq₁ : S_l.UniqueAbsAt A₁.absId := by first | trivial | decide)
      (hfreshAbs : ((S_l.Ω.removeAbs A₀.absId).removeAbs A₁.absId).FreshAbsId A.absId := by decide)
      (hnoDupShr : ∀ ℓ : Loan,
        A₁.containsBorrowShrRes ℓ = Bool.true → A.containsBorrowShrRes ℓ = Bool.false →
          ¬ ((S_l.Ω.removeAbs A₀.absId).removeAbs A₁.absId).containsLoanShr ℓ :=
        by intro _ h₁ h₂; rw [h₁] at *; cases h₂)
      (hnoDupMut : ∀ ℓ : Loan,
        A₀.containsLoanMut ℓ = Bool.true → A.containsLoanMut ℓ = Bool.false →
          ((S_l.Ω.removeAbs A₀.absId).removeAbs A₁.absId).FreshLoan ℓ ∧ A.containsLoan ℓ = Bool.false :=
        by intro _ h₁ h₂; rw [h₁] at *; cases h₂) :
      StateRelEnv S_l
        (S_l.stepTo (((S_l.Ω.removeAbs A₀.absId).removeAbs A₁.absId).pushAbs A) ρ_out)
  | clearAbs {S_l : EnvState} {A : RegionAbs}
      (hA : S_l.findAbs? A.absId = some A)
      (hempty : A.vals = [])
      (huniq : S_l.UniqueAbsAt A.absId := by first | trivial | decide) :
      StateRelEnv S_l (S_l.stepTo (S_l.Ω.removeAbs A.absId) (S_l.ρ.erase (backVar A.absId)))
  | freshMutLoan {S_l : EnvState} {Ω₁ : State} {h : Hole} {v : Val} {ℓ : Loan} {τ : Ty} {u : Unnamed}
      (hlook : S_l.lookup h = some v)
      (hfreshLoan : S_l.FreshLoan ℓ)
      (hupd : S_l.Ω.update h (.loanMut ℓ τ) = some Ω₁)
      (hfreshAnon : Ω₁ (.unnamed u) = none)
      (hsize : v.sizeof = τ.sizeof := by rfl)
      (hnotInShr : h.insideSharedValue = Bool.false := by decide)
      (hnotInAbs : h.insideAbs = Bool.false := by decide) :
      StateRelEnv S_l
        (S_l.stepTo (Ω₁.set (.unnamed u) (.borrowMut ℓ v))
          (match evalVal S_l.Ω S_l.ρ v with
           | some hv => S_l.ρ.set (anonVar u) hv
           | none => S_l.ρ))
  | freshSharedLoan {S_l : EnvState} {Ω_r : State} {h : Hole} {v : Val} {ℓ : Loan}
      (hlook : S_l.lookup h = some v)
      (hfreshLoan : S_l.FreshLoan ℓ)
      (hupd : S_l.Ω.update h (.loanShr ℓ v) = some Ω_r)
      (hnotLoanShr : ∀ ℓ₀ w, v ≠ .loanShr ℓ₀ w := by rintro _ _ ⟨⟩)
      (huniq : h.UniqueAbsIn S_l.Ω := by first | trivial | decide)
      (hnotStepShr : ∀ h', h ≠ .step h' .loanShr := by rintro _ ⟨⟩) :
      StateRelEnv S_l (S_l.stepTo Ω_r S_l.ρ)
  | reborrowMutBorrow {S_l : EnvState} {Ω₁ : State} {h : Hole} {ℓ₀ ℓ₁ : Loan} {v : Val} {τ : Ty} {u : Unnamed}
      (hlook : S_l.lookup h = some (.borrowMut ℓ₀ v))
      (hfreshLoan : S_l.FreshLoan ℓ₁)
      (hupd : S_l.Ω.update h (.borrowMut ℓ₁ v) = some Ω₁)
      (hfreshAnon : Ω₁ (.unnamed u) = none)
      (hsize : v.sizeof = τ.sizeof := by rfl)
      (huniq : h.UniqueAbsIn S_l.Ω := by first | trivial | decide) :
      StateRelEnv S_l
        (S_l.stepTo (Ω₁.set (.unnamed u) (.borrowMut ℓ₀ (.loanMut ℓ₁ τ)))
          (match evalVal S_l.Ω S_l.ρ v with
           | some hv => S_l.ρ.set (anonVar u) hv
           | none => S_l.ρ))
  | freshSharedBorrow {S_l : EnvState} {h : Hole} {ℓ : Loan} {v : Val} {u : Unnamed}
      (hlook : S_l.lookup h = some (.loanShr ℓ v))
      (hfreshAnon : S_l (.unnamed u) = none) :
      StateRelEnv S_l
        (S_l.stepTo (S_l.Ω.set (.unnamed u) (.borrowShr ℓ))
          (match evalVal S_l.Ω S_l.ρ v with
           | some hv => S_l.ρ.set (anonVar u) hv
           | none => S_l.ρ))
  | reborrowSharedLoan {S_l : EnvState} {Ω₁ Ω₂ Ω₃ : State} {h_loan : Hole} {ℓ₀ ℓ₁ : Loan} {v v_keep v_fresh : Val}
      {splits : List (Loan × Loan)}
      {absId : AbsId} {regions : List RegionVar}
      (hlook : S_l.lookup h_loan = some (.loanShr ℓ₀ v))
      (hpart : SharedReborrowVal S_l.Ω v v_keep v_fresh splits)
      (hfreshLoan : S_l.FreshLoan ℓ₁)
      (hfreshAbs : S_l.FreshAbsId absId)
      (hupd : S_l.Ω.update h_loan (.loanShr ℓ₁ v_fresh) = some Ω₁)
      (hnoLoanShr : ¬ Ω₁.containsLoanShr ℓ₀)
      (hrew : RewriteBorrowShrRes ℓ₀ ℓ₁ Ω₁ Ω₂)
      (hnoMut : Ω₁ = Ω₂ ∨ (¬ Ω₂.containsBorrowShrRes ℓ₀ → Ω₂.FreshLoan ℓ₀) := by left; rfl)
      (hnodupInner : v.allLoansShr.Nodup := by decide)
      (huniqInner : ∀ Ω_c, S_l.Ω.update h_loan (.lit .unit) = some Ω_c →
        ∀ ℓ' ∈ v.allLoansShr, ¬ Ω_c.containsLoanShr ℓ' ∧ ¬ Ω_c.containsLoanMut ℓ' ∧ ¬ Ω_c.containsBorrowMut ℓ' :=
        by intro _ _ _ h; cases h)
      (huniq : h_loan.UniqueAbsIn S_l.Ω := by first | trivial | decide)
      (hfreshSplits : ∀ p ∈ splits, S_l.FreshLoan p.2 := by rintro _ ⟨⟩)
      (hneSplits : ∀ p ∈ splits, p.2 ≠ ℓ₁ := by rintro _ ⟨⟩)
      (hnodupSplits : (splits.map Prod.snd).Nodup := by simp)
      (hrewSplits : RewriteBorrowShrList splits Ω₂ Ω₃ := by first | exact .nil _ | assumption) :
      StateRelEnv S_l
        (S_l.stepTo
          (Ω₃.pushAbs { absId := absId, regions := regions, vals := [.borrowShr ℓ₁, .loanShr ℓ₀ v_keep] })
          ((bindValSymsOptEnv v_fresh (evalVal S_l.Ω S_l.ρ v) S_l.ρ).set
            (backVar absId) (.lam (tmpVar 0) (.val (.lit .unit)))))
  | absEndSharedLoan {S_l : EnvState} {Ω_r : State} {h : Hole} {ℓ : Loan} {v : Val}
      (hinAbs : h.insideAbs = Bool.true)
      (hlook : S_l.lookup h = some (.loanShr ℓ v))
      (hnoBor : ¬ S_l.Ω.containsBorrowShrRes ℓ)
      (hupd : S_l.Ω.update h v = some Ω_r)
      (hfreshLoan : Ω_r.FreshLoan ℓ)
      (huniq : h.UniqueAbsIn S_l.Ω := by first | trivial | decide) :
      StateRelEnv S_l (S_l.stepTo Ω_r S_l.ρ)
  | absEndDupSharedBorrow {S_l : EnvState} {A : RegionAbs} {ℓ : Loan} {pre suf : List Val}
      (hA : S_l.findAbs? A.absId = some A)
      (hvals : A.vals = pre ++ [.borrowShr ℓ, .borrowShr ℓ] ++ suf)
      (hloan : ∃ h_loan v_loan, S_l.lookup h_loan = some (.loanShr ℓ v_loan))
      (huniq : S_l.UniqueAbsAt A.absId := by first | trivial | decide) :
      StateRelEnv S_l (S_l.stepTo (S_l.Ω.updateAbsVals A.absId (pre ++ [.borrowShr ℓ] ++ suf)) S_l.ρ)
  | reborrowSharedBorrow {S_l : EnvState} {Ω₁ Ω₂ Ω_r : State} {h_loan : Hole} {ℓ₀ ℓ₁ : Loan} {v v_keep v_fresh : Val}
      {splits : List (Loan × Loan)}
      {absId : AbsId} {regions : List RegionVar}
      (hloan : S_l.lookup h_loan = some (.loanShr ℓ₀ v))
      (hpart : SharedReborrowVal S_l.Ω v v_keep v_fresh splits)
      (hfreshLoan : S_l.FreshLoan ℓ₁)
      (hfreshAbs : S_l.FreshAbsId absId)
      (hupd : S_l.Ω.update h_loan (.loanShr ℓ₀ v_keep) = some Ω₁)
      (hrew : RewriteBorrowShr ℓ₀ ℓ₁ Ω₁ Ω₂)
      (hnodupInner : v.allLoansShr.Nodup := by decide)
      (huniqInner : ∀ Ω_c, S_l.Ω.update h_loan (.lit .unit) = some Ω_c →
        ∀ ℓ' ∈ v.allLoansShr, ¬ Ω_c.containsLoanShr ℓ' ∧ ¬ Ω_c.containsLoanMut ℓ' ∧ ¬ Ω_c.containsBorrowMut ℓ' :=
        by intro _ _ _ h; cases h)
      (huniq : h_loan.UniqueAbsIn S_l.Ω := by first | trivial | decide)
      (hfreshSplits : ∀ p ∈ splits, S_l.FreshLoan p.2 := by rintro _ ⟨⟩)
      (hneSplits : ∀ p ∈ splits, p.2 ≠ ℓ₁ := by rintro _ ⟨⟩)
      (hnodupSplits : (splits.map Prod.snd).Nodup := by simp)
      (hrewSplits : RewriteBorrowShrList splits Ω₂ Ω_r := by first | exact .nil _ | assumption) :
      StateRelEnv S_l
        (S_l.stepTo
          (Ω_r.pushAbs { absId := absId, regions := regions, vals := [.borrowShr ℓ₀, .loanShr ℓ₁ v_fresh] })
          ((bindValSymsOptEnv v_fresh (evalVal S_l.Ω S_l.ρ v) S_l.ρ).set
            (backVar absId) (.lam (tmpVar 0) (.val (.lit .unit)))))
  | absClearValue {S_l : EnvState} {A : RegionAbs} {v : Val} {pre suf : List Val}
      (hA : S_l.findAbs? A.absId = some A)
      (hplain : v.hasNoLoansOrBorrows = Bool.true)
      (hvals : A.vals = pre ++ [v] ++ suf)
      (huniq : S_l.UniqueAbsAt A.absId := by first | trivial | decide) :
      StateRelEnv S_l (S_l.stepTo (S_l.Ω.updateAbsVals A.absId (pre ++ suf)) S_l.ρ)
  | absDeconstructPair {S_l : EnvState} {A : RegionAbs} {v₀ v₁ : Val} {pre suf : List Val}
      (hA : S_l.findAbs? A.absId = some A)
      (hvals : A.vals = pre ++ [.pair v₀ v₁] ++ suf)
      (hplain₀ : v₀.hasNoBorrows = Bool.true := by decide)
      (hplain₁ : v₁.hasNoBorrows = Bool.true := by decide)
      (huniq : S_l.UniqueAbsAt A.absId := by first | trivial | decide) :
      StateRelEnv S_l (S_l.stepTo (S_l.Ω.updateAbsVals A.absId (pre ++ [v₀, v₁] ++ suf)) S_l.ρ)
  | absDeconstructSum {S_l : EnvState} {A : RegionAbs} {w v : Val} {τ : Ty} {pre suf : List Val}
      (hA : S_l.findAbs? A.absId = some A)
      (hw : w = .left v τ ∨ w = .right v τ)
      (hvals : A.vals = pre ++ [w] ++ suf)
      (hplain : v.hasNoBorrows = Bool.true := by decide)
      (huniq : S_l.UniqueAbsAt A.absId := by first | trivial | decide) :
      StateRelEnv S_l (S_l.stepTo (S_l.Ω.updateAbsVals A.absId (pre ++ [v] ++ suf)) S_l.ρ)
  | anonValue {S_l : EnvState} {u : Unnamed} {v : Val}
      (hfreshAnon : S_l (.unnamed u) = none)
      (hclear : v.isAnonClearable = Bool.true) :
      StateRelEnv S_l
        (S_l.stepTo (S_l.Ω.set (.unnamed u) v)
          (match evalVal S_l.Ω S_l.ρ v with
           | some hv => S_l.ρ.set (anonVar u) hv
           | none => S_l.ρ))
  | absPerm {S_l : EnvState} {A : RegionAbs} {vals' : List Val}
      (hA : S_l.findAbs? A.absId = some A)
      (hperm : A.vals.Perm vals')
      (huniq : S_l.UniqueAbsAt A.absId := by first | trivial | decide) :
      StateRelEnv S_l (S_l.permAbsVals A vals')
  | substLoan {S_l : EnvState} {ℓ_new ℓ_old : Loan}
      (hfresh : S_l.FreshLoan ℓ_new)
      (hvalid : S_l.ValidSubstLoan ℓ_old) :
      StateRelEnv S_l (S_l.stepTo (S_l.Ω.substLoan ℓ_new ℓ_old) S_l.ρ)

theorem StateRelEnv.preserves_rhoWF {S₀ S₁ : EnvState}
    (h : StateRelEnv S₀ S₁) (hwf : S₀.RhoWF) : S₁.RhoWF := by
  induction h with
  | refl _ => exact hwf
  | trans _ _ ih₁ ih₂ => exact ih₂ (ih₁ hwf)
  | @toSymbolic S_l _ _ v σ _ _ _ _ _ _ _ _ =>
    apply EnvState.rhoWF_stepTo
    cases evalVal S_l.Ω S_l.ρ v with
    | none => exact hwf.no_tmp
    | some hv => exact HLLCEnv.noTmpVars_set hwf.no_tmp (symVar_ne_tmpVar σ) hv
  | @moveValue S_l _ _ v u _ _ _ _ _ _ _ _ =>
    apply EnvState.rhoWF_stepTo
    cases evalVal S_l.Ω S_l.ρ v with
    | none => exact hwf.no_tmp
    | some hv => exact HLLCEnv.noTmpVars_set hwf.no_tmp (anonVar_ne_tmpVar u) hv
  | toAbs _ htoAbs _ _ =>
    exact EnvState.rhoWF_stepTo _ _
      (htoAbs.preserves_noTmpVars (HLLCEnv.noTmpVars_erase hwf.no_tmp _))
  | mergeAbs _ _ _ hmerge _ _ _ _ _ =>
    exact EnvState.rhoWF_stepTo _ _ (hmerge.preserves_noTmpVars hwf.no_tmp)
  | clearAbs _ _ _ =>
    exact EnvState.rhoWF_stepTo _ _ (HLLCEnv.noTmpVars_erase hwf.no_tmp _)
  | @freshMutLoan S_l _ _ v _ _ u _ _ _ _ _ _ _ =>
    apply EnvState.rhoWF_stepTo
    cases evalVal S_l.Ω S_l.ρ v with
    | none => exact hwf.no_tmp
    | some hv => exact HLLCEnv.noTmpVars_set hwf.no_tmp (anonVar_ne_tmpVar u) hv
  | freshSharedLoan _ _ _ _ _ _ =>
    exact EnvState.rhoWF_stepTo _ _ hwf.no_tmp
  | @reborrowMutBorrow S_l _ _ _ _ v _ u _ _ _ _ _ _ =>
    apply EnvState.rhoWF_stepTo
    cases evalVal S_l.Ω S_l.ρ v with
    | none => exact hwf.no_tmp
    | some hv => exact HLLCEnv.noTmpVars_set hwf.no_tmp (anonVar_ne_tmpVar u) hv
  | @freshSharedBorrow S_l _ _ v u _ _ =>
    apply EnvState.rhoWF_stepTo
    cases evalVal S_l.Ω S_l.ρ v with
    | none => exact hwf.no_tmp
    | some hv => exact HLLCEnv.noTmpVars_set hwf.no_tmp (anonVar_ne_tmpVar u) hv
  | @reborrowSharedLoan S_l _ _ _ _ _ _ v _ v_fresh _ absId _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ =>
    exact EnvState.rhoWF_stepTo _ _
      (HLLCEnv.noTmpVars_set
        (HLLCEnv.noTmpVars_bindValSymsOptEnv v_fresh (evalVal S_l.Ω S_l.ρ v) hwf.no_tmp)
        (backVar_ne_tmpVar absId) _)
  | absEndSharedLoan _ _ _ _ _ _ =>
    exact EnvState.rhoWF_stepTo _ _ hwf.no_tmp
  | absEndDupSharedBorrow _ _ _ _ =>
    exact EnvState.rhoWF_stepTo _ _ hwf.no_tmp
  | @reborrowSharedBorrow S_l _ _ _ _ _ _ v _ v_fresh _ absId _ _ _ _ _ _ _ _ _ _ _ _ _ _ =>
    exact EnvState.rhoWF_stepTo _ _
      (HLLCEnv.noTmpVars_set
        (HLLCEnv.noTmpVars_bindValSymsOptEnv v_fresh (evalVal S_l.Ω S_l.ρ v) hwf.no_tmp)
        (backVar_ne_tmpVar absId) _)
  | absClearValue _ _ _ _ =>
    exact EnvState.rhoWF_stepTo _ _ hwf.no_tmp
  | absDeconstructPair _ _ _ _ _ =>
    exact EnvState.rhoWF_stepTo _ _ hwf.no_tmp
  | absDeconstructSum _ _ _ _ _ =>
    exact EnvState.rhoWF_stepTo _ _ hwf.no_tmp
  | @anonValue S_l u v _ _ =>
    apply EnvState.rhoWF_stepTo
    cases evalVal S_l.Ω S_l.ρ v with
    | none => exact hwf.no_tmp
    | some hv => exact HLLCEnv.noTmpVars_set hwf.no_tmp (anonVar_ne_tmpVar u) hv
  | absPerm _ _ _ =>
    exact EnvState.rhoWF_stepTo _ _ (HLLCEnv.noTmpVars_applyAbsPermHLLC hwf.no_tmp)
  | substLoan _ _ =>
    exact EnvState.rhoWF_stepTo _ _ hwf.no_tmp

/-- Value-in-state refinement lifted to bundled `EnvState`s. -/
def ValStateRelEnv (v₀ : Val) (S₀ : EnvState) (v₁ : Val) (S₁ : EnvState) : Prop :=
  ∀ x : Var, S₀ (.var x) = none → S₁ (.var x) = none →
    StateRelEnv (S₀.set (.var x) v₀) (S₁.set (.var x) v₁)

/-- Step-indexed state refinement on bundled `EnvState`s (`S₀ ≤_m S₁`), counting
`mergeAbs` steps in `m` and tracking `S₀.ρ ↦ S₁.ρ` in lockstep with `StateRelEnv`. -/
inductive StateRelMEnv : Nat → EnvState → EnvState → Prop where
  | refl (S : EnvState) :
      StateRelMEnv 0 S S
  | trans {m₁ m₂ : Nat} {S₀ S₁ S₂ : EnvState}
      (h₀₁ : StateRelMEnv m₁ S₀ S₁)
      (h₁₂ : StateRelMEnv m₂ S₁ S₂) :
      StateRelMEnv (m₁ + m₂) S₀ S₂
  | toSymbolic {S_l : EnvState} {Ω_r : State} {h : Hole} {v : Val} {σ : SymId} {τ : Ty}
      (hlook : S_l.lookup h = some v)
      (hplain : v.isPlainVal = Bool.true)
      (hfresh : S_l.FreshSym σ)
      (hupd : S_l.Ω.update h (.sym σ τ) = some Ω_r)
      (hsize : v.sizeof = τ.sizeof := by rfl)
      (hty : v.ty = τ := by first | rfl | assumption)
      (huniq : h.UniqueAbsIn S_l.Ω := by first | trivial | decide) :
      StateRelMEnv 0 S_l
        (S_l.stepTo Ω_r
          (match evalVal S_l.Ω S_l.ρ v with
           | some hv => S_l.ρ.set (symVar σ) hv
           | none => S_l.ρ))
  | moveValue {S_l : EnvState} {Ω₁ : State} {h : Hole} {v : Val} {u : Unnamed} {τ : Ty}
      (hlook : S_l.lookup h = some v)
      (hnoOuterLoan : v.hasOuterLoan = Bool.false)
      (hnotInBor : h.insideBorrowedValue = Bool.false)
      (hnotInAbs : h.insideAbs = Bool.false)
      (hupd : S_l.Ω.update h (.bot τ) = some Ω₁)
      (hfresh : Ω₁ (.unnamed u) = none)
      (hsize : v.sizeof = τ.sizeof := by rfl) :
      StateRelMEnv 0 S_l
        (S_l.stepTo (Ω₁.set (.unnamed u) v)
          (match evalVal S_l.Ω S_l.ρ v with
           | some hv => S_l.ρ.set (anonVar u) hv
           | none => S_l.ρ))
  | toAbs {S_l : EnvState} {u : Unnamed} {v : Val} {As : List RegionAbs} {ρ_out : HLLCEnv}
      (hlook : S_l (.unnamed u) = some v)
      (htoAbs : ToAbsEnv (toAbsSourceExpr S_l.Ω S_l.ρ u v) v As (S_l.ρ.erase (anonVar u)) 0 ρ_out)
      (hnodup : (As.map RegionAbs.absId).Nodup)
      (hfresh : ∀ A ∈ As, S_l.FreshAbsId A.absId) :
      StateRelMEnv 0 S_l
        (S_l.stepTo ((S_l.Ω.erase (.unnamed u)).pushAbsList As) ρ_out)
  | mergeAbs {S_l : EnvState} {A₀ A₁ A : RegionAbs} {ρ_out : HLLCEnv}
      (hA₀ : S_l.findAbs? A₀.absId = some A₀)
      (hA₁ : S_l.findAbs? A₁.absId = some A₁)
      (hne : A₀.absId ≠ A₁.absId)
      (hmerge : MergeAbsEnv A₀ A₁ A S_l.ρ ρ_out)
      (huniq₀ : S_l.UniqueAbsAt A₀.absId := by first | trivial | decide)
      (huniq₁ : S_l.UniqueAbsAt A₁.absId := by first | trivial | decide)
      (hfreshAbs : ((S_l.Ω.removeAbs A₀.absId).removeAbs A₁.absId).FreshAbsId A.absId := by decide)
      (hnoDupShr : ∀ ℓ : Loan,
        A₁.containsBorrowShrRes ℓ = Bool.true → A.containsBorrowShrRes ℓ = Bool.false →
          ¬ ((S_l.Ω.removeAbs A₀.absId).removeAbs A₁.absId).containsLoanShr ℓ :=
        by intro _ h₁ h₂; rw [h₁] at *; cases h₂)
      (hnoDupMut : ∀ ℓ : Loan,
        A₀.containsLoanMut ℓ = Bool.true → A.containsLoanMut ℓ = Bool.false →
          ((S_l.Ω.removeAbs A₀.absId).removeAbs A₁.absId).FreshLoan ℓ ∧ A.containsLoan ℓ = Bool.false :=
        by intro _ h₁ h₂; rw [h₁] at *; cases h₂) :
      StateRelMEnv 1 S_l
        (S_l.stepTo (((S_l.Ω.removeAbs A₀.absId).removeAbs A₁.absId).pushAbs A) ρ_out)
  | clearAbs {S_l : EnvState} {A : RegionAbs}
      (hA : S_l.findAbs? A.absId = some A)
      (hempty : A.vals = [])
      (huniq : S_l.UniqueAbsAt A.absId := by first | trivial | decide) :
      StateRelMEnv 0 S_l (S_l.stepTo (S_l.Ω.removeAbs A.absId) (S_l.ρ.erase (backVar A.absId)))
  | freshMutLoan {S_l : EnvState} {Ω₁ : State} {h : Hole} {v : Val} {ℓ : Loan} {τ : Ty} {u : Unnamed}
      (hlook : S_l.lookup h = some v)
      (hfreshLoan : S_l.FreshLoan ℓ)
      (hupd : S_l.Ω.update h (.loanMut ℓ τ) = some Ω₁)
      (hfreshAnon : Ω₁ (.unnamed u) = none)
      (hsize : v.sizeof = τ.sizeof := by rfl)
      (hnotInShr : h.insideSharedValue = Bool.false := by decide)
      (hnotInAbs : h.insideAbs = Bool.false := by decide) :
      StateRelMEnv 0 S_l
        (S_l.stepTo (Ω₁.set (.unnamed u) (.borrowMut ℓ v))
          (match evalVal S_l.Ω S_l.ρ v with
           | some hv => S_l.ρ.set (anonVar u) hv
           | none => S_l.ρ))
  | freshSharedLoan {S_l : EnvState} {Ω_r : State} {h : Hole} {v : Val} {ℓ : Loan}
      (hlook : S_l.lookup h = some v)
      (hfreshLoan : S_l.FreshLoan ℓ)
      (hupd : S_l.Ω.update h (.loanShr ℓ v) = some Ω_r)
      (hnotLoanShr : ∀ ℓ₀ w, v ≠ .loanShr ℓ₀ w := by rintro _ _ ⟨⟩)
      (huniq : h.UniqueAbsIn S_l.Ω := by first | trivial | decide)
      (hnotStepShr : ∀ h', h ≠ .step h' .loanShr := by rintro _ ⟨⟩) :
      StateRelMEnv 0 S_l (S_l.stepTo Ω_r S_l.ρ)
  | reborrowMutBorrow {S_l : EnvState} {Ω₁ : State} {h : Hole} {ℓ₀ ℓ₁ : Loan} {v : Val} {τ : Ty} {u : Unnamed}
      (hlook : S_l.lookup h = some (.borrowMut ℓ₀ v))
      (hfreshLoan : S_l.FreshLoan ℓ₁)
      (hupd : S_l.Ω.update h (.borrowMut ℓ₁ v) = some Ω₁)
      (hfreshAnon : Ω₁ (.unnamed u) = none)
      (hsize : v.sizeof = τ.sizeof := by rfl)
      (huniq : h.UniqueAbsIn S_l.Ω := by first | trivial | decide) :
      StateRelMEnv 0 S_l
        (S_l.stepTo (Ω₁.set (.unnamed u) (.borrowMut ℓ₀ (.loanMut ℓ₁ τ)))
          (match evalVal S_l.Ω S_l.ρ v with
           | some hv => S_l.ρ.set (anonVar u) hv
           | none => S_l.ρ))
  | freshSharedBorrow {S_l : EnvState} {h : Hole} {ℓ : Loan} {v : Val} {u : Unnamed}
      (hlook : S_l.lookup h = some (.loanShr ℓ v))
      (hfreshAnon : S_l (.unnamed u) = none) :
      StateRelMEnv 0 S_l
        (S_l.stepTo (S_l.Ω.set (.unnamed u) (.borrowShr ℓ))
          (match evalVal S_l.Ω S_l.ρ v with
           | some hv => S_l.ρ.set (anonVar u) hv
           | none => S_l.ρ))
  | reborrowSharedLoan {S_l : EnvState} {Ω₁ Ω₂ Ω₃ : State} {h_loan : Hole} {ℓ₀ ℓ₁ : Loan} {v v_keep v_fresh : Val}
      {splits : List (Loan × Loan)}
      {absId : AbsId} {regions : List RegionVar}
      (hlook : S_l.lookup h_loan = some (.loanShr ℓ₀ v))
      (hpart : SharedReborrowVal S_l.Ω v v_keep v_fresh splits)
      (hfreshLoan : S_l.FreshLoan ℓ₁)
      (hfreshAbs : S_l.FreshAbsId absId)
      (hupd : S_l.Ω.update h_loan (.loanShr ℓ₁ v_fresh) = some Ω₁)
      (hnoLoanShr : ¬ Ω₁.containsLoanShr ℓ₀)
      (hrew : RewriteBorrowShrRes ℓ₀ ℓ₁ Ω₁ Ω₂)
      (hnoMut : Ω₁ = Ω₂ ∨ (¬ Ω₂.containsBorrowShrRes ℓ₀ → Ω₂.FreshLoan ℓ₀) := by left; rfl)
      (hnodupInner : v.allLoansShr.Nodup := by decide)
      (huniqInner : ∀ Ω_c, S_l.Ω.update h_loan (.lit .unit) = some Ω_c →
        ∀ ℓ' ∈ v.allLoansShr, ¬ Ω_c.containsLoanShr ℓ' ∧ ¬ Ω_c.containsLoanMut ℓ' ∧ ¬ Ω_c.containsBorrowMut ℓ' :=
        by intro _ _ _ h; cases h)
      (huniq : h_loan.UniqueAbsIn S_l.Ω := by first | trivial | decide)
      (hfreshSplits : ∀ p ∈ splits, S_l.FreshLoan p.2 := by rintro _ ⟨⟩)
      (hneSplits : ∀ p ∈ splits, p.2 ≠ ℓ₁ := by rintro _ ⟨⟩)
      (hnodupSplits : (splits.map Prod.snd).Nodup := by simp)
      (hrewSplits : RewriteBorrowShrList splits Ω₂ Ω₃ := by first | exact .nil _ | assumption) :
      StateRelMEnv 0 S_l
        (S_l.stepTo
          (Ω₃.pushAbs { absId := absId, regions := regions, vals := [.borrowShr ℓ₁, .loanShr ℓ₀ v_keep] })
          ((bindValSymsOptEnv v_fresh (evalVal S_l.Ω S_l.ρ v) S_l.ρ).set
            (backVar absId) (.lam (tmpVar 0) (.val (.lit .unit)))))
  | absEndSharedLoan {S_l : EnvState} {Ω_r : State} {h : Hole} {ℓ : Loan} {v : Val}
      (hinAbs : h.insideAbs = Bool.true)
      (hlook : S_l.lookup h = some (.loanShr ℓ v))
      (hnoBor : ¬ S_l.Ω.containsBorrowShrRes ℓ)
      (hupd : S_l.Ω.update h v = some Ω_r)
      (hfreshLoan : Ω_r.FreshLoan ℓ)
      (huniq : h.UniqueAbsIn S_l.Ω := by first | trivial | decide) :
      StateRelMEnv 0 S_l (S_l.stepTo Ω_r S_l.ρ)
  | absEndDupSharedBorrow {S_l : EnvState} {A : RegionAbs} {ℓ : Loan} {pre suf : List Val}
      (hA : S_l.findAbs? A.absId = some A)
      (hvals : A.vals = pre ++ [.borrowShr ℓ, .borrowShr ℓ] ++ suf)
      (hloan : ∃ h_loan v_loan, S_l.lookup h_loan = some (.loanShr ℓ v_loan))
      (huniq : S_l.UniqueAbsAt A.absId := by first | trivial | decide) :
      StateRelMEnv 0 S_l (S_l.stepTo (S_l.Ω.updateAbsVals A.absId (pre ++ [.borrowShr ℓ] ++ suf)) S_l.ρ)
  | reborrowSharedBorrow {S_l : EnvState} {Ω₁ Ω₂ Ω_r : State} {h_loan : Hole} {ℓ₀ ℓ₁ : Loan} {v v_keep v_fresh : Val}
      {splits : List (Loan × Loan)}
      {absId : AbsId} {regions : List RegionVar}
      (hloan : S_l.lookup h_loan = some (.loanShr ℓ₀ v))
      (hpart : SharedReborrowVal S_l.Ω v v_keep v_fresh splits)
      (hfreshLoan : S_l.FreshLoan ℓ₁)
      (hfreshAbs : S_l.FreshAbsId absId)
      (hupd : S_l.Ω.update h_loan (.loanShr ℓ₀ v_keep) = some Ω₁)
      (hrew : RewriteBorrowShr ℓ₀ ℓ₁ Ω₁ Ω₂)
      (hnodupInner : v.allLoansShr.Nodup := by decide)
      (huniqInner : ∀ Ω_c, S_l.Ω.update h_loan (.lit .unit) = some Ω_c →
        ∀ ℓ' ∈ v.allLoansShr, ¬ Ω_c.containsLoanShr ℓ' ∧ ¬ Ω_c.containsLoanMut ℓ' ∧ ¬ Ω_c.containsBorrowMut ℓ' :=
        by intro _ _ _ h; cases h)
      (huniq : h_loan.UniqueAbsIn S_l.Ω := by first | trivial | decide)
      (hfreshSplits : ∀ p ∈ splits, S_l.FreshLoan p.2 := by rintro _ ⟨⟩)
      (hneSplits : ∀ p ∈ splits, p.2 ≠ ℓ₁ := by rintro _ ⟨⟩)
      (hnodupSplits : (splits.map Prod.snd).Nodup := by simp)
      (hrewSplits : RewriteBorrowShrList splits Ω₂ Ω_r := by first | exact .nil _ | assumption) :
      StateRelMEnv 0 S_l
        (S_l.stepTo
          (Ω_r.pushAbs { absId := absId, regions := regions, vals := [.borrowShr ℓ₀, .loanShr ℓ₁ v_fresh] })
          ((bindValSymsOptEnv v_fresh (evalVal S_l.Ω S_l.ρ v) S_l.ρ).set
            (backVar absId) (.lam (tmpVar 0) (.val (.lit .unit)))))
  | absClearValue {S_l : EnvState} {A : RegionAbs} {v : Val} {pre suf : List Val}
      (hA : S_l.findAbs? A.absId = some A)
      (hplain : v.hasNoLoansOrBorrows = Bool.true)
      (hvals : A.vals = pre ++ [v] ++ suf)
      (huniq : S_l.UniqueAbsAt A.absId := by first | trivial | decide) :
      StateRelMEnv 0 S_l (S_l.stepTo (S_l.Ω.updateAbsVals A.absId (pre ++ suf)) S_l.ρ)
  | absDeconstructPair {S_l : EnvState} {A : RegionAbs} {v₀ v₁ : Val} {pre suf : List Val}
      (hA : S_l.findAbs? A.absId = some A)
      (hvals : A.vals = pre ++ [.pair v₀ v₁] ++ suf)
      (hplain₀ : v₀.hasNoBorrows = Bool.true := by decide)
      (hplain₁ : v₁.hasNoBorrows = Bool.true := by decide)
      (huniq : S_l.UniqueAbsAt A.absId := by first | trivial | decide) :
      StateRelMEnv 0 S_l (S_l.stepTo (S_l.Ω.updateAbsVals A.absId (pre ++ [v₀, v₁] ++ suf)) S_l.ρ)
  | absDeconstructSum {S_l : EnvState} {A : RegionAbs} {w v : Val} {τ : Ty} {pre suf : List Val}
      (hA : S_l.findAbs? A.absId = some A)
      (hw : w = .left v τ ∨ w = .right v τ)
      (hvals : A.vals = pre ++ [w] ++ suf)
      (hplain : v.hasNoBorrows = Bool.true := by decide)
      (huniq : S_l.UniqueAbsAt A.absId := by first | trivial | decide) :
      StateRelMEnv 0 S_l (S_l.stepTo (S_l.Ω.updateAbsVals A.absId (pre ++ [v] ++ suf)) S_l.ρ)
  | anonValue {S_l : EnvState} {u : Unnamed} {v : Val}
      (hfreshAnon : S_l (.unnamed u) = none)
      (hclear : v.isAnonClearable = Bool.true) :
      StateRelMEnv 0 S_l
        (S_l.stepTo (S_l.Ω.set (.unnamed u) v)
          (match evalVal S_l.Ω S_l.ρ v with
           | some hv => S_l.ρ.set (anonVar u) hv
           | none => S_l.ρ))
  | absPerm {S_l : EnvState} {A : RegionAbs} {vals' : List Val}
      (hA : S_l.findAbs? A.absId = some A)
      (hperm : A.vals.Perm vals')
      (huniq : S_l.UniqueAbsAt A.absId := by first | trivial | decide) :
      StateRelMEnv 0 S_l (S_l.permAbsVals A vals')
  | substLoan {S_l : EnvState} {ℓ_new ℓ_old : Loan}
      (hfresh : S_l.FreshLoan ℓ_new)
      (hvalid : S_l.ValidSubstLoan ℓ_old) :
      StateRelMEnv 0 S_l (S_l.stepTo (S_l.Ω.substLoan ℓ_new ℓ_old) S_l.ρ)

theorem StateRelMEnv.to_stateRelEnv {m : Nat} {S₀ S₁ : EnvState}
    (h : StateRelMEnv m S₀ S₁) : StateRelEnv S₀ S₁ := by
  induction h with
  | refl S => exact .refl S
  | trans _ _ ih₁ ih₂ => exact .trans ih₁ ih₂
  | toSymbolic hlook hplain hfresh hupd hsize hty huniq =>
    exact .toSymbolic hlook hplain hfresh hupd hsize hty huniq
  | moveValue hlook hnoOuter hnotInBor hnotInAbs hupd hfresh hsize =>
    exact .moveValue hlook hnoOuter hnotInBor hnotInAbs hupd hfresh hsize
  | toAbs hlook htoAbs hnodup hfresh => exact .toAbs hlook htoAbs hnodup hfresh
  | mergeAbs hA₀ hA₁ hne hmerge huniq₀ huniq₁ hfreshAbs hnoDupShr hnoDupMut =>
    exact .mergeAbs hA₀ hA₁ hne hmerge huniq₀ huniq₁ hfreshAbs hnoDupShr hnoDupMut
  | clearAbs hA hempty huniq => exact .clearAbs hA hempty huniq
  | freshMutLoan hlook hfreshLoan hupd hfreshAnon hsize hnotInShr hnotInAbs =>
    exact .freshMutLoan hlook hfreshLoan hupd hfreshAnon hsize hnotInShr hnotInAbs
  | freshSharedLoan hlook hfreshLoan hupd hnotLoanShr huniq hnotStepShr =>
    exact .freshSharedLoan hlook hfreshLoan hupd hnotLoanShr huniq hnotStepShr
  | reborrowMutBorrow hlook hfreshLoan hupd hfreshAnon hsize huniq =>
    exact .reborrowMutBorrow hlook hfreshLoan hupd hfreshAnon hsize huniq
  | freshSharedBorrow hlook hfreshAnon => exact .freshSharedBorrow hlook hfreshAnon
  | reborrowSharedLoan hlook hpart hfreshLoan hfreshAbs hupd hnoLoanShr hrew hnoMut hnodupInner huniqInner huniq hfreshSplits hneSplits hnodupSplits hrewSplits =>
    exact .reborrowSharedLoan hlook hpart hfreshLoan hfreshAbs hupd hnoLoanShr hrew hnoMut hnodupInner huniqInner huniq hfreshSplits hneSplits hnodupSplits hrewSplits
  | absEndSharedLoan hinAbs hlook hnoBor hupd hfreshLoan huniq =>
    exact .absEndSharedLoan hinAbs hlook hnoBor hupd hfreshLoan huniq
  | absEndDupSharedBorrow hA hvals hloan huniq => exact .absEndDupSharedBorrow hA hvals hloan huniq
  | reborrowSharedBorrow hloan hpart hfreshLoan hfreshAbs hupd hrew hnodupInner huniqInner huniq hfreshSplits hneSplits hnodupSplits hrewSplits =>
    exact .reborrowSharedBorrow hloan hpart hfreshLoan hfreshAbs hupd hrew hnodupInner huniqInner huniq hfreshSplits hneSplits hnodupSplits hrewSplits
  | absClearValue hA hplain hvals huniq => exact .absClearValue hA hplain hvals huniq
  | absDeconstructPair hA hvals hplain₀ hplain₁ huniq =>
    exact .absDeconstructPair hA hvals hplain₀ hplain₁ huniq
  | absDeconstructSum hA hw hvals hplain huniq => exact .absDeconstructSum hA hw hvals hplain huniq
  | anonValue hfreshAnon hclear => exact .anonValue hfreshAnon hclear
  | absPerm hA hperm huniq => exact .absPerm hA hperm huniq
  | substLoan hfresh hvalid => exact .substLoan hfresh hvalid

theorem StateRelEnv.to_stateRelMEnv {S₀ S₁ : EnvState}
    (h : StateRelEnv S₀ S₁) : ∃ m, StateRelMEnv m S₀ S₁ := by
  induction h with
  | refl S => exact ⟨0, .refl S⟩
  | trans _ _ ih₁ ih₂ =>
    obtain ⟨m₁, h₁⟩ := ih₁; obtain ⟨m₂, h₂⟩ := ih₂
    exact ⟨m₁ + m₂, .trans h₁ h₂⟩
  | toSymbolic hlook hplain hfresh hupd hsize hty huniq =>
    exact ⟨0, .toSymbolic hlook hplain hfresh hupd hsize hty huniq⟩
  | moveValue hlook hnoOuter hnotInBor hnotInAbs hupd hfresh hsize =>
    exact ⟨0, .moveValue hlook hnoOuter hnotInBor hnotInAbs hupd hfresh hsize⟩
  | toAbs hlook htoAbs hnodup hfresh => exact ⟨0, .toAbs hlook htoAbs hnodup hfresh⟩
  | mergeAbs hA₀ hA₁ hne hmerge huniq₀ huniq₁ hfreshAbs hnoDupShr hnoDupMut =>
    exact ⟨1, .mergeAbs hA₀ hA₁ hne hmerge huniq₀ huniq₁ hfreshAbs hnoDupShr hnoDupMut⟩
  | clearAbs hA hempty huniq => exact ⟨0, .clearAbs hA hempty huniq⟩
  | freshMutLoan hlook hfreshLoan hupd hfreshAnon hsize hnotInShr hnotInAbs =>
    exact ⟨0, .freshMutLoan hlook hfreshLoan hupd hfreshAnon hsize hnotInShr hnotInAbs⟩
  | freshSharedLoan hlook hfreshLoan hupd hnotLoanShr huniq hnotStepShr =>
    exact ⟨0, .freshSharedLoan hlook hfreshLoan hupd hnotLoanShr huniq hnotStepShr⟩
  | reborrowMutBorrow hlook hfreshLoan hupd hfreshAnon hsize huniq =>
    exact ⟨0, .reborrowMutBorrow hlook hfreshLoan hupd hfreshAnon hsize huniq⟩
  | freshSharedBorrow hlook hfreshAnon => exact ⟨0, .freshSharedBorrow hlook hfreshAnon⟩
  | reborrowSharedLoan hlook hpart hfreshLoan hfreshAbs hupd hnoLoanShr hrew hnoMut hnodupInner huniqInner huniq hfreshSplits hneSplits hnodupSplits hrewSplits =>
    exact ⟨0, .reborrowSharedLoan hlook hpart hfreshLoan hfreshAbs hupd hnoLoanShr hrew hnoMut hnodupInner huniqInner huniq hfreshSplits hneSplits hnodupSplits hrewSplits⟩
  | absEndSharedLoan hinAbs hlook hnoBor hupd hfreshLoan huniq =>
    exact ⟨0, .absEndSharedLoan hinAbs hlook hnoBor hupd hfreshLoan huniq⟩
  | absEndDupSharedBorrow hA hvals hloan huniq => exact ⟨0, .absEndDupSharedBorrow hA hvals hloan huniq⟩
  | reborrowSharedBorrow hloan hpart hfreshLoan hfreshAbs hupd hrew hnodupInner huniqInner huniq hfreshSplits hneSplits hnodupSplits hrewSplits =>
    exact ⟨0, .reborrowSharedBorrow hloan hpart hfreshLoan hfreshAbs hupd hrew hnodupInner huniqInner huniq hfreshSplits hneSplits hnodupSplits hrewSplits⟩
  | absClearValue hA hplain hvals huniq => exact ⟨0, .absClearValue hA hplain hvals huniq⟩
  | absDeconstructPair hA hvals hplain₀ hplain₁ huniq =>
    exact ⟨0, .absDeconstructPair hA hvals hplain₀ hplain₁ huniq⟩
  | absDeconstructSum hA hw hvals hplain huniq => exact ⟨0, .absDeconstructSum hA hw hvals hplain huniq⟩
  | anonValue hfreshAnon hclear => exact ⟨0, .anonValue hfreshAnon hclear⟩
  | absPerm hA hperm huniq => exact ⟨0, .absPerm hA hperm huniq⟩
  | substLoan hfresh hvalid => exact ⟨0, .substLoan hfresh hvalid⟩

namespace StateRelEnv

theorem le_reborrow_mutBorrow_abs {S_l S₁ : EnvState} {h : Hole} {ℓ₀ ℓ₁ : Loan}
    {v : Val} {τ : Ty} {u : Unnamed} {absId : AbsId} {regions : List RegionVar}
    (hlook : S_l.lookup h = some (.borrowMut ℓ₀ v))
    (hfreshLoan : S_l.FreshLoan ℓ₁)
    (hupd : S_l.update h (.borrowMut ℓ₁ v) = some S₁)
    (hfreshAnon : S₁ (.unnamed u) = none)
    (hfreshAbs : S₁.FreshAbsId absId)
    (hsize : v.sizeof = τ.sizeof := by rfl)
    (huniq : h.UniqueAbsIn S_l.Ω := by first | trivial | decide) :
    ∃ ρ',
      StateRelEnv S_l
        { Ω := S₁.Ω.pushAbs { absId := absId, regions := regions, vals := [.borrowMut ℓ₀ (.ignored τ), .loanMut ℓ₁ τ] }
          ρ := ρ' } := by
  let S_mid := S_l.stepTo (S₁.Ω.set (.unnamed u) (.borrowMut ℓ₀ (.loanMut ℓ₁ τ)))
    (match evalVal S_l.Ω S_l.ρ v with | some hv => S_l.ρ.set (anonVar u) hv | none => S_l.ρ)
  have hstep₁ : StateRelEnv S_l S_mid :=
    StateRelEnv.reborrowMutBorrow hlook hfreshLoan (EnvState.update_Ω_eq hupd) hfreshAnon hsize huniq
  have htoAbs : ToAbsEnv (toAbsSourceExpr S_mid.Ω S_mid.ρ u (.borrowMut ℓ₀ (.loanMut ℓ₁ τ)))
      (.borrowMut ℓ₀ (.loanMut ℓ₁ τ))
      [{ absId := absId, regions := regions, vals := [.borrowMut ℓ₀ (.ignored τ), .loanMut ℓ₁ τ] }]
      (S_mid.ρ.erase (anonVar u)) 0 _ :=
    ToAbsEnv.mutBorrow absId regions rfl (ToAbs.mutLoan (absId + 1) regions ℓ₁ τ) (by simp) rfl
  have hstep₂ :=
    StateRelEnv.toAbs (S_l := S_mid)
      (u := u) (State.set_self S₁.Ω (.unnamed u) _) htoAbs htoAbs.nodup_absId
      (by intro A hA; simp at hA; subst hA; exact hfreshAbs.set (.unnamed u) _)
  dsimp only [S_mid, EnvState.stepTo] at hstep₂
  rw [State.erase_set_of_none hfreshAnon] at hstep₂
  exact ⟨_, StateRelEnv.trans hstep₁ hstep₂⟩

theorem le_reborrow_mutLoan_abs {S_l S₁ : EnvState} {h : Hole} {ℓ₀ ℓ₁ : Loan}
    {τ : Ty} {u : Unnamed} {absId : AbsId} {regions : List RegionVar}
    (hlook : S_l.lookup h = some (.loanMut ℓ₀ τ))
    (hfreshLoan : S_l.FreshLoan ℓ₁)
    (hupd : S_l.update h (.loanMut ℓ₁ τ) = some S₁)
    (hfreshAnon : S₁ (.unnamed u) = none)
    (hfreshAbs : S₁.FreshAbsId absId)
    (hnotInShr : h.insideSharedValue = Bool.false := by decide)
    (hnotInAbs : h.insideAbs = Bool.false := by decide) :
    ∃ ρ',
      StateRelEnv S_l
        { Ω := S₁.Ω.pushAbs { absId := absId, regions := regions, vals := [.borrowMut ℓ₁ (.ignored τ), .loanMut ℓ₀ τ] }
          ρ := ρ' } := by
  let S_mid := S_l.stepTo (S₁.Ω.set (.unnamed u) (.borrowMut ℓ₁ (.loanMut ℓ₀ τ)))
    (match evalVal S_l.Ω S_l.ρ (.loanMut ℓ₀ τ) with | some hv => S_l.ρ.set (anonVar u) hv | none => S_l.ρ)
  have hstep₁ : StateRelEnv S_l S_mid :=
    StateRelEnv.freshMutLoan hlook hfreshLoan (EnvState.update_Ω_eq hupd) hfreshAnon rfl hnotInShr hnotInAbs
  have htoAbs : ToAbsEnv (toAbsSourceExpr S_mid.Ω S_mid.ρ u (.borrowMut ℓ₁ (.loanMut ℓ₀ τ)))
      (.borrowMut ℓ₁ (.loanMut ℓ₀ τ))
      [{ absId := absId, regions := regions, vals := [.borrowMut ℓ₁ (.ignored τ), .loanMut ℓ₀ τ] }]
      (S_mid.ρ.erase (anonVar u)) 0 _ :=
    ToAbsEnv.mutBorrow absId regions rfl (ToAbs.mutLoan (absId + 1) regions ℓ₀ τ) (by simp) rfl
  have hstep₂ :=
    StateRelEnv.toAbs (S_l := S_mid)
      (u := u) (State.set_self S₁.Ω (.unnamed u) _) htoAbs htoAbs.nodup_absId
      (by intro A hA; simp at hA; subst hA; exact hfreshAbs.set (.unnamed u) _)
  dsimp only [S_mid, EnvState.stepTo] at hstep₂
  rw [State.erase_set_of_none hfreshAnon] at hstep₂
  exact ⟨_, StateRelEnv.trans hstep₁ hstep₂⟩

theorem le_fresh_mutLoan_abs {S_l S₁ : EnvState} {h : Hole} {v : Val} {ℓ : Loan}
    {τ : Ty} {u : Unnamed} {absId : AbsId} {regions : List RegionVar}
    (hlook : S_l.lookup h = some v)
    (hnoLoansBorrows : v.hasNoLoansOrBorrows = Bool.true)
    (hnoBorBot : v.hasNoBorrowsOrBot = Bool.true)
    (hfreshLoan : S_l.FreshLoan ℓ)
    (hupd : S_l.update h (.loanMut ℓ τ) = some S₁)
    (hfreshAnon : S₁ (.unnamed u) = none)
    (hfreshAbs : S₁.FreshAbsId absId)
    (hsize : v.sizeof = τ.sizeof := by rfl)
    (hty : v.ty = τ := by first | rfl | assumption)
    (hnotInShr : h.insideSharedValue = Bool.false := by decide)
    (hnotInAbs : h.insideAbs = Bool.false := by decide) :
    ∃ ρ',
      StateRelEnv S_l
        { Ω := S₁.Ω.pushAbs { absId := absId, regions := regions, vals := [.borrowMut ℓ (.ignored τ)] }
          ρ := ρ' } := by
  let S_mid := S_l.stepTo (S₁.Ω.set (.unnamed u) (.borrowMut ℓ v))
    (match evalVal S_l.Ω S_l.ρ v with | some hv => S_l.ρ.set (anonVar u) hv | none => S_l.ρ)
  have hstep₁ : StateRelEnv S_l S_mid :=
    StateRelEnv.freshMutLoan hlook hfreshLoan (EnvState.update_Ω_eq hupd) hfreshAnon hsize hnotInShr hnotInAbs
  have htoAbs : ToAbsEnv (toAbsSourceExpr S_mid.Ω S_mid.ρ u (.borrowMut ℓ v))
      (.borrowMut ℓ v)
      [{ absId := absId, regions := regions, vals := [.borrowMut ℓ (.ignored τ)] }]
      (S_mid.ρ.erase (anonVar u)) 0 _ :=
    ToAbsEnv.mutBorrow absId regions hnoBorBot (ToAbs.empty hnoLoansBorrows) (by simp) hsize hty
  have hstep₂ :=
    StateRelEnv.toAbs (S_l := S_mid)
      (u := u) (State.set_self S₁.Ω (.unnamed u) _) htoAbs htoAbs.nodup_absId
      (by intro A hA; simp at hA; subst hA; exact hfreshAbs.set (.unnamed u) _)
  dsimp only [S_mid, EnvState.stepTo] at hstep₂
  rw [State.erase_set_of_none hfreshAnon] at hstep₂
  exact ⟨_, StateRelEnv.trans hstep₁ hstep₂⟩

theorem lookup_update_of_absPerm {S_l : EnvState} {A : RegionAbs} {vals' : List Val}
    (hA : S_l.findAbs? A.absId = some A) (hperm : A.vals.Perm vals')
    {h : Hole} {v : Val} (hlook : S_l.lookup h = some v)
    (huniq : S_l.UniqueAbsAt A.absId := by first | trivial | decide) :
    ∃ h' : Hole,
      h'.absId? = h.absId? ∧
      h'.insideAbs = h.insideAbs ∧
      h'.insideBorrowedValue = h.insideBorrowedValue ∧
      h'.insideSharedValue = h.insideSharedValue ∧
      (h.insideAbs = Bool.false → h' = h) ∧
      (S_l.updateAbsVals A.absId vals').lookup h' = some v ∧
      ∀ (w : Val) (S₁ : EnvState), S_l.update h w = some S₁ →
        ∃ S₁' : EnvState,
          ((S_l.updateAbsVals A.absId vals').update h' w).map EnvState.Ω = some S₁'.Ω ∧
          StateRelEnv S₁ S₁' := by
  obtain ⟨h', habsId, hinsAbs, hinsBor, hinsShr, hnotAbs, hlook', hupd⟩ :=
    State.lookup_update_of_perm_absVals hA hperm hlook
  refine ⟨h', habsId, hinsAbs, hinsBor, hinsShr, hnotAbs, hlook', ?_⟩
  intro w S₁ hupd₁
  have hΩ₁ := EnvState.update_Ω_eq hupd₁
  obtain ⟨A₁, vals₁', hA₁, hperm₁, hupd₁'⟩ := hupd w S₁.Ω hΩ₁
  have hId : A₁.absId = A.absId := by
    simp only [State.findAbs?] at hA₁
    exact eq_of_beq (List.find?_some (p := fun (B : RegionAbs) => B.absId == A.absId) hA₁)
  have huniq₁ : S₁.UniqueAbsAt A₁.absId := hId ▸ (huniq.of_update hΩ₁)
  refine ⟨S₁.permAbsVals A₁ vals₁', ?_, ?_⟩
  · unfold EnvState.update EnvState.updateAbsVals EnvState.permAbsVals EnvState.stepTo at *
    rw [hId, hupd₁']
    rfl
  · exact StateRelEnv.absPerm (hId ▸ hA₁) hperm₁ huniq₁

theorem resolvePlace_of_absPerm {S_l : EnvState} {A : RegionAbs} {vals' : List Val}
    (hA : S_l.findAbs? A.absId = some A) (hperm : A.vals.Perm vals')
    {k : Cap} {p : Place} {h : Hole} (hres : ResolvePlace S_l.Ω k p h)
    (huniq : S_l.UniqueAbsAt A.absId := by first | trivial | decide) :
    ∃ h' : Hole,
      ResolvePlace (S_l.updateAbsVals A.absId vals').Ω k p h' ∧
      h'.absId? = h.absId? ∧
      h'.insideAbs = h.insideAbs ∧
      h'.insideBorrowedValue = h.insideBorrowedValue ∧
      h'.insideSharedValue = h.insideSharedValue ∧
      (h.insideAbs = Bool.false → h' = h) ∧
      ∀ v : Val, S_l.lookup h = some v →
        (S_l.updateAbsVals A.absId vals').lookup h' = some v ∧
        ∀ (w : Val) (S₁ : EnvState), S_l.update h w = some S₁ →
          ∃ S₁' : EnvState,
            ((S_l.updateAbsVals A.absId vals').update h' w).map EnvState.Ω = some S₁'.Ω ∧
            StateRelEnv S₁ S₁' := by
  obtain ⟨h', hres', habsId, hinsAbs, hinsBor, hinsShr, hnotAbs, hprop⟩ :=
    hres.of_perm_absVals hA hperm
  refine ⟨h', hres', habsId, hinsAbs, hinsBor, hinsShr, hnotAbs, ?_⟩
  intro v hlook
  obtain ⟨hlook', hupd⟩ := hprop v hlook
  refine ⟨hlook', ?_⟩
  intro w S₁ hupd₁
  have hΩ₁ := EnvState.update_Ω_eq hupd₁
  obtain ⟨A₁, vals₁', hA₁, hperm₁, hupd₁'⟩ := hupd w S₁.Ω hΩ₁
  have hId : A₁.absId = A.absId := by
    simp only [State.findAbs?] at hA₁
    exact eq_of_beq (List.find?_some (p := fun (B : RegionAbs) => B.absId == A.absId) hA₁)
  have huniq₁ : S₁.UniqueAbsAt A₁.absId := hId ▸ (huniq.of_update hΩ₁)
  refine ⟨S₁.permAbsVals A₁ vals₁', ?_, ?_⟩
  · unfold EnvState.update EnvState.updateAbsVals EnvState.permAbsVals EnvState.stepTo at *
    rw [hId, hupd₁']
    rfl
  · exact StateRelEnv.absPerm (hId ▸ hA₁) hperm₁ huniq₁

theorem readPlace_of_absPerm {S_l : EnvState} {A : RegionAbs} {vals' : List Val}
    (hA : S_l.findAbs? A.absId = some A) (hperm : A.vals.Perm vals')
    {k : Cap} {p : Place} {v : Val} (hread : ReadPlace S_l.Ω k p v) :
    ReadPlace (S_l.updateAbsVals A.absId vals').Ω k p v :=
  hread.of_perm_absVals hA hperm

theorem absPerm_append_comm {S_l : EnvState} {A : RegionAbs} {vs₁ vs₂ : List Val}
    (hA : S_l.findAbs? A.absId = some A)
    (hvals : A.vals = vs₁ ++ vs₂)
    (huniq : S_l.UniqueAbsAt A.absId := by first | trivial | decide) :
    StateRelEnv S_l (S_l.permAbsVals A (vs₂ ++ vs₁)) := by
  refine StateRelEnv.absPerm hA ?_ huniq
  rw [hvals]
  exact List.perm_append_comm

theorem absEndDupSharedBorrow_nonAdj {S_l : EnvState} {A : RegionAbs} {ℓ : Loan}
    {pre mid suf : List Val}
    (hA : S_l.findAbs? A.absId = some A)
    (hvals : A.vals = pre ++ [.borrowShr ℓ] ++ mid ++ [.borrowShr ℓ] ++ suf)
    (hloan : ∃ h_loan v_loan, S_l.lookup h_loan = some (.loanShr ℓ v_loan))
    (huniq : S_l.UniqueAbsAt A.absId := by first | trivial | decide) :
    ∃ ρ',
      StateRelEnv S_l
        { Ω := S_l.Ω.updateAbsVals A.absId (pre ++ [.borrowShr ℓ] ++ mid ++ suf), ρ := ρ' } := by
  let vals_adj := pre ++ [.borrowShr ℓ, .borrowShr ℓ] ++ (mid ++ suf)
  have hperm : A.vals.Perm vals_adj := by
    rw [hvals]
    have hcomm := (List.perm_append_comm (l₁ := mid) (l₂ := [.borrowShr ℓ])).append_right suf
    have hcons := List.Perm.cons (.borrowShr ℓ) hcomm
    have happ := List.Perm.append_left pre hcons
    simpa only [vals_adj, List.append_assoc, List.cons_append, List.nil_append] using happ
  let S_adj := S_l.permAbsVals A vals_adj
  have hstep₁ : StateRelEnv S_l S_adj :=
    StateRelEnv.absPerm hA hperm huniq
  let A_adj : RegionAbs := { A with vals := vals_adj }
  have hA_adj : S_adj.findAbs? A_adj.absId = some A_adj :=
    State.findAbs?_updateAbsVals_self hA vals_adj
  have hloan_adj : ∃ h_loan v_loan, S_adj.lookup h_loan = some (.loanShr ℓ v_loan) := by
    obtain ⟨h_l, v_l, hlook_l⟩ := hloan
    obtain ⟨h_l', _, _, _, _, _, hlook_l', _⟩ := State.lookup_update_of_perm_absVals hA hperm hlook_l
    exact ⟨h_l', v_l, hlook_l'⟩
  have huniq_adj : S_adj.UniqueAbsAt A_adj.absId :=
    (State.uniqueAbsAt_updateAbsVals S_l.Ω A.absId vals_adj A.absId).mpr huniq
  have hstep₂ : StateRelEnv S_adj
      (S_adj.stepTo
        (S_adj.Ω.updateAbsVals A.absId (pre ++ [.borrowShr ℓ] ++ (mid ++ suf)))
        S_adj.ρ) :=
    StateRelEnv.absEndDupSharedBorrow (A := A_adj) hA_adj rfl hloan_adj huniq_adj
  have htarget_eq :
      (S_adj.stepTo
        (S_adj.Ω.updateAbsVals A.absId (pre ++ [.borrowShr ℓ] ++ (mid ++ suf)))
        S_adj.ρ).Ω =
      S_l.Ω.updateAbsVals A.absId (pre ++ [.borrowShr ℓ] ++ mid ++ suf) := by
    simp [S_adj, EnvState.permAbsVals, EnvState.stepTo, State.updateAbsVals_updateAbsVals, ← List.append_assoc]
  have htr := StateRelEnv.trans hstep₁ hstep₂
  cases h : S_adj.stepTo (S_adj.Ω.updateAbsVals A.absId (pre ++ [.borrowShr ℓ] ++ (mid ++ suf))) S_adj.ρ with
  | mk Ω_t ρ_t =>
    rw [h] at htr htarget_eq
    dsimp only at htarget_eq
    subst htarget_eq
    exact ⟨ρ_t, htr⟩

theorem var_eq_none_iff {S₀ S₁ : EnvState} (h : StateRelEnv S₀ S₁) (x : Var) :
    S₀ (.var x) = none ↔ S₁ (.var x) = none := by
  induction h with
  | refl _ => exact Iff.rfl
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  | toSymbolic hlook _ _ hupd _ _ _ =>
    exact (State.update_eq_none_iff hlook hupd (.var x)).symm
  | moveValue hlook _ _ _ hupd _ _ =>
    have h₁ := (State.update_eq_none_iff hlook hupd (.var x)).symm
    simpa using h₁
  | toAbs _ _ _ _ =>
    simp
  | mergeAbs _ _ _ _ _ _ _ _ _ =>
    exact Iff.rfl
  | clearAbs _ _ _ =>
    exact Iff.rfl
  | freshMutLoan hlook _ hupd _ _ _ _ =>
    have h₁ := (State.update_eq_none_iff hlook hupd (.var x)).symm
    simpa using h₁
  | freshSharedLoan hlook _ hupd _ _ _ =>
    exact (State.update_eq_none_iff hlook hupd (.var x)).symm
  | reborrowMutBorrow hlook _ hupd _ _ _ =>
    have h₁ := (State.update_eq_none_iff hlook hupd (.var x)).symm
    simpa using h₁
  | freshSharedBorrow _ _ =>
    simp
  | reborrowSharedLoan hlook _ _ _ hupd _ hrew _ _ _ _ _ _ _ hrewSplits =>
    have h₁ := ((State.update_eq_none_iff hlook hupd (.var x)).symm).trans (hrew.eq_none_iff (.var x))
    have h₂ := h₁.trans (hrewSplits.eq_none_iff (.var x))
    simpa using h₂
  | absEndSharedLoan _ hlook _ hupd _ _ =>
    exact (State.update_eq_none_iff hlook hupd (.var x)).symm
  | absEndDupSharedBorrow _ _ _ _ =>
    exact Iff.rfl
  | reborrowSharedBorrow hloan _ _ _ hupd hrew _ _ _ _ _ _ hrewSplits =>
    have h₁ := ((State.update_eq_none_iff hloan hupd (.var x)).symm).trans (hrew.eq_none_iff (.var x))
    have h₂ := h₁.trans (hrewSplits.eq_none_iff (.var x))
    simpa using h₂
  | absClearValue _ _ _ _ =>
    exact Iff.rfl
  | absDeconstructPair _ _ _ _ _ =>
    exact Iff.rfl
  | absDeconstructSum _ _ _ _ _ =>
    exact Iff.rfl
  | anonValue _ _ =>
    simp
  | absPerm _ _ _ =>
    exact Iff.rfl
  | substLoan _ _ =>
    simp

theorem inDom_iff {S₀ S₁ : EnvState} (h : StateRelEnv S₀ S₁) (x : Var) :
    S₀.inDom x ↔ S₁.inDom x := by
  simp only [EnvState.inDom, State.inDom, Option.isSome_iff_ne_none, ne_eq]
  exact not_congr (h.var_eq_none_iff x)

theorem freshVarShift_eq {S₀ S₁ : EnvState} (h : StateRelEnv S₀ S₁) :
    S₀.freshVarShift = S₁.freshVarShift := by
  apply State.freshVarShift_eq_of_var_dom_iff
  intro x
  exact h.inDom_iff x

theorem iff_exists_stateRelMEnv {S₀ S₁ : EnvState} :
    StateRelEnv S₀ S₁ ↔ ∃ m, StateRelMEnv m S₀ S₁ :=
  ⟨StateRelEnv.to_stateRelMEnv, fun ⟨_, h⟩ => h.to_stateRelEnv⟩

end StateRelEnv

theorem ValStateRelEnv.refl (v : Val) (S : EnvState) : ValStateRelEnv v S v S := by
  intro x _ _
  exact .refl (S.set (.var x) v)

def EnvState.Disjoint (S₁ S₂ : EnvState) : Prop :=
  State.Disjoint S₁.Ω S₂.Ω

def EnvState.union (S₁ S₂ : EnvState) : EnvState :=
  { Ω := State.union S₁.Ω S₂.Ω, ρ := S₁.ρ ++ S₂.ρ }

def FramableEnv (S_f S : EnvState) : Prop :=
  Framable S_f.Ω S.Ω

end LeanDev.LLBCSharp
