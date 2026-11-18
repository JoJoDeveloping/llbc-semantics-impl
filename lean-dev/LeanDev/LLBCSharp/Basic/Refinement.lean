import LeanDev.LLBCSharp.Basic.RefinementBase
import LeanDev.LLBCSharp.Basic.EnvState

/-!
# HLLC-Instrumented State Refinement (`StateRelHLLC`, `StateRelEnv`)

This file builds on `LeanDev.LLBCSharp.Basic.Refinement` and `LeanDev.LLBCSharp.HLLC.Basic.State`
to provide:
1. HLLC hole reading/updating, value translation, and symbolic value binding (`bindValSyms`,
   `holeToExprHLLC`, `holeToExprStateHLLC`, `holeUpdateExprHLLC`, `TranslateValHLLC`,
   `HoleOrValToExprHLLC`).
2. `Prop`-valued HLLC continuation and environment transformers for `ToAbs` and `MergeAbs`
   (`ToAbsHLLC`, `ToAbsEnv`, `MergeAbsHLLC`, `MergeAbsEnv`), carrying their synthesized
   continuation or updated environment as an output index.
3. `StateRelHLLC`: the HLLC continuation-transforming refinement relation (`k_r ↦ k_l`).
4. `StateRelEnv`, `ValStateRelEnv`, and `StateRelMEnv` on bundled `EnvState`s (`S = (Ω, ρ)`),
   updating both `S.Ω` and `S.ρ` in lockstep.
-/

namespace LeanDev.LLBCSharp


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

/-- Extract each active `.borrowMut` leaf of `v` from `e_u` in the left-to-right order of
`v.activeBorrowsMutTyped`, plugging `.loanMut` parameters into inner `.loanMut` positions. -/
def extractBorrowsMutExprs : Val → HLLC.Expr → List ((Loan × HLLC.Ty) × Var) → List HLLC.Expr
  | .borrowMut _ w, e_u, table => [reconstructBorrowedVal w e_u table]
  | .pair v₀ v₁, e_u, table =>
    extractBorrowsMutExprs v₀ (.fst e_u) table ++ extractBorrowsMutExprs v₁ (.snd e_u) table
  | .left v _, e_u, table =>
    let e_in := HLLC.Expr.matchSum e_u (tmpVar 0) (.var (tmpVar 0)) (tmpVar 0) .panic
    extractBorrowsMutExprs v e_in table
  | .right v _, e_u, table =>
    let e_in := HLLC.Expr.matchSum e_u (tmpVar 0) .panic (tmpVar 0) (.var (tmpVar 0))
    extractBorrowsMutExprs v e_in table
  | .loanShr _ v, e_u, table =>
    extractBorrowsMutExprs v e_u table
  | _, _, _ => []

/-- Synthesize the HLLC `let`-binding for `ToAbs.sharedLoan`. -/
def synthesizeToAbsSharedLoan (e_u : HLLC.Expr) (v : Val)
    (absId : AbsId) (k : HLLC.Expr) (idx : Nat) : HLLC.Expr :=
  let loansTyped := v.activeLoansMutTyped
  let q := loansTyped.length
  let param := tmpVar idx
  let loanVars := (List.range q).map (fun i => tmpVar (idx + 1 + i))
  let table := loansTyped.zip loanVars
  let outExpr := mkTupleExpr (extractBorrowsMutExprs v e_u table)
  let body := letTuple loanVars (.var param) outExpr (idx + 1 + q)
  .letIn (backVar absId) (.lam param body) k

/-- Compute the closed HLLC backward closure and update `ρ` for `ToAbs.sharedLoan`. -/
def applyToAbsSharedLoanEnv (e_u : HLLC.Expr) (v : Val)
    (absId : AbsId) (ρ : HLLCEnv) (idx : Nat) : HLLCEnv :=
  let loansTyped := v.activeLoansMutTyped
  let q := loansTyped.length
  let param := tmpVar idx
  let loanVars := (List.range q).map (fun i => tmpVar (idx + 1 + i))
  let table := loansTyped.zip loanVars
  let outExpr := mkTupleExpr (extractBorrowsMutExprs v (e_u.substMany ρ) table)
  let body := letTuple loanVars (.var param) outExpr (idx + 1 + q)
  ρ.set (backVar absId) (.lam param body)

/-- Source expression for `u` when converting `Ω (.unnamed u) = some v` to region abstractions in `(Ω, ρ)`. -/
inductive ToAbsSourceExpr (Ω : State) (ρ : HLLCEnv) (u : Unnamed) (v : Val) : HLLC.Expr → Prop where
  | bound {hv : HLLC.Val} (hlook : ρ.lookup? (anonVar u) = some hv) :
      ToAbsSourceExpr Ω ρ u v (.val hv)
  | unbound (hbot : v.isBot = Bool.true) (hlook : ρ.lookup? (anonVar u) = none) :
      ToAbsSourceExpr Ω ρ u v (.val (defaultHLLCVal v.ty))

theorem ToAbsSourceExpr.det {Ω : State} {ρ : HLLCEnv} {u : Unnamed} {v : Val} {e₀ e₁ : HLLC.Expr}
    (h₀ : ToAbsSourceExpr Ω ρ u v e₀) (h₁ : ToAbsSourceExpr Ω ρ u v e₁) : e₀ = e₁ := by
  cases h₀ with
  | bound hb₀ =>
    cases h₁ with
    | bound hb₁ => rw [hb₀] at hb₁; cases hb₁; rfl
    | unbound _ hu₁ => rw [hb₀] at hu₁; cases hu₁
  | unbound _ hu₀ =>
    cases h₁ with
    | bound hb₁ => rw [hu₀] at hb₁; cases hb₁
    | unbound _ _ => rfl

/-- Seed `identToHLLC id_root` with `defaultHLLCVal τ` when `freshMutLoan` borrows a root `.bot`
value (`h = .id id_root` and `v.isBot = Bool.true`), matching `StateRelHLLC.freshMutLoan`. -/
def initFreshMutLoanRootEnv (h : Hole) (v : Val) (τ : Ty) (ρ : HLLCEnv) : HLLCEnv :=
  match h with
  | .id id_root => if v.isBot then ρ.set (identToHLLC id_root) (defaultHLLCVal τ) else ρ
  | _ => ρ

theorem initFreshMutLoanRootEnv_noTmpVars (h : Hole) (v : Val) (τ : Ty) {ρ : HLLCEnv}
    (hno : ρ.NoTmpVars) : (initFreshMutLoanRootEnv h v τ ρ).NoTmpVars := by
  cases h with
  | id id_root =>
    simp only [initFreshMutLoanRootEnv]
    split
    · exact HLLCEnv.noTmpVars_set hno (identToHLLC_ne_tmpVar id_root) _
    · exact hno
  | _ => exact hno

theorem initFreshMutLoanRootEnv_lookup?_symVar (h : Hole) (v : Val) (τ : Ty) (ρ : HLLCEnv) (σ : SymId) :
    (initFreshMutLoanRootEnv h v τ ρ).lookup? (symVar σ) = ρ.lookup? (symVar σ) := by
  cases h with
  | id id_root =>
    simp only [initFreshMutLoanRootEnv]
    split
    · simp [(identToHLLC_ne_symVar id_root σ).symm]
    · rfl
  | _ => rfl

theorem initFreshMutLoanRootEnv_lookup?_backVar (h : Hole) (v : Val) (τ : Ty) (ρ : HLLCEnv) (a : AbsId) :
    (initFreshMutLoanRootEnv h v τ ρ).lookup? (backVar a) = ρ.lookup? (backVar a) := by
  cases h with
  | id id_root =>
    simp only [initFreshMutLoanRootEnv]
    split
    · simp [(identToHLLC_ne_backVar id_root a).symm]
    · rfl
  | _ => rfl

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
  | sharedBorrow {e_u : HLLC.Expr} (absId : AbsId) (regions : List RegionVar) (ℓ : Loan) (τ : Ty)
      {k : HLLC.Expr} {idx : Nat} :
      ToAbsHLLC e_u (.borrowShr ℓ τ) [{ absId := absId, regions := regions, vals := [.borrowShr ℓ τ] }] k idx
        (.letIn (backVar absId) (.val (.lam (tmpVar idx) (.val (.lit .unit)))) k)
  | sharedLoan {e_u : HLLC.Expr} (absId : AbsId) (regions : List RegionVar) (ℓ : Loan) (v : Val)
      {k : HLLC.Expr} {idx : Nat} :
      ToAbsHLLC e_u (.loanShr ℓ v) [{ absId := absId, regions := regions, vals := [.loanShr ℓ v] }] k idx
        (synthesizeToAbsSharedLoan e_u v absId k idx)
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
  | sharedBorrow {e_u : HLLC.Expr} (absId : AbsId) (regions : List RegionVar) (ℓ : Loan) (τ : Ty)
      {ρ : HLLCEnv} {idx : Nat} :
      ToAbsEnv e_u (.borrowShr ℓ τ) [{ absId := absId, regions := regions, vals := [.borrowShr ℓ τ] }] ρ idx
        (ρ.set (backVar absId) (.lam (tmpVar idx) (.val (.lit .unit))))
  | sharedLoan {e_u : HLLC.Expr} (absId : AbsId) (regions : List RegionVar) (ℓ : Loan) (v : Val)
      {ρ : HLLCEnv} {idx : Nat} :
      ToAbsEnv e_u (.loanShr ℓ v) [{ absId := absId, regions := regions, vals := [.loanShr ℓ v] }] ρ idx
        (applyToAbsSharedLoanEnv e_u v absId ρ idx)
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
  | sharedBorrow absId regions ℓ τ => exact .sharedBorrow absId regions ℓ τ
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
  | sharedBorrow absId regions ℓ τ => exact .sharedBorrow absId regions ℓ τ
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
  | sharedBorrow absId _ _ _ => exact HLLCEnv.noTmpVars_set h (backVar_ne_tmpVar absId) _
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

/-! ## Unguarded Core Refinement Relation (`StateRelCore`) -/

/-- Unguarded structural core of `StateRelHLLC` / `StateRelEnv` (without continuations and without
    the 4 HLLC/IrisWP-only guards on `mergeAbs`, `freshMutLoan`, `freshSharedLoan`, `reborrowMutBorrow`),
    used to share pure `State.WF` preservation proofs across `StateRelHLLC` and `StateRelEnv`. -/
inductive StateRelCore : State → State → Prop where
  | refl (Ω : State) : StateRelCore Ω Ω
  | trans {Ω₀ Ω₁ Ω₂ : State}
      (h₀₁ : StateRelCore Ω₀ Ω₁) (h₁₂ : StateRelCore Ω₁ Ω₂) :
      StateRelCore Ω₀ Ω₂
  | toSymbolic {Ω_l Ω_r : State} {h : Hole} {v : Val} {σ : SymId} {τ : Ty}
      (hlook : Ω_l.lookup h = some v) (hplain : v.isPlainVal = Bool.true)
      (hfresh : Ω_l.FreshSym σ) (hupd : Ω_l.update h (.sym σ τ) = some Ω_r)
      (hsize : v.sizeof = τ.sizeof := by rfl) (hty : v.ty = τ := by first | rfl | assumption)
      (huniq : h.UniqueAbsIn Ω_l := by first | trivial | decide) :
      StateRelCore Ω_l Ω_r
  | moveValue {Ω_l Ω₁ : State} {h : Hole} {v : Val} {u : Unnamed} {τ : Ty}
      (hlook : Ω_l.lookup h = some v) (hnoOuterLoan : v.hasOuterLoan = Bool.false)
      (hnotInBor : h.insideBorrowedValue = Bool.false) (hnotInAbs : h.insideAbs = Bool.false)
      (hupd : Ω_l.update h (.bot τ) = some Ω₁) (hfresh : Ω₁ (.unnamed u) = none)
      (hsize : v.sizeof = τ.sizeof := by rfl) (hnotBot : v.isBot = Bool.false := by decide)
      (hty : EqUpToRegions (stateValTy Ω_l v) τ := by first | exact .refl _ | decide | assumption) :
      StateRelCore Ω_l (Ω₁.set (.unnamed u) v)
  | toAbs {Ω_l : State} {u : Unnamed} {v : Val} {As : List RegionAbs}
      (hlook : Ω_l (.unnamed u) = some v) (htoAbs : ToAbs v As)
      (hnodup : (As.map RegionAbs.absId).Nodup) (hfresh : ∀ A ∈ As, Ω_l.FreshAbsId A.absId) :
      StateRelCore Ω_l ((Ω_l.erase (.unnamed u)).pushAbsList As)
  | mergeAbs {Ω_l : State} {A₀ A₁ A : RegionAbs}
      (hA₀ : Ω_l.findAbs? A₀.absId = some A₀) (hA₁ : Ω_l.findAbs? A₁.absId = some A₁)
      (hne : A₀.absId ≠ A₁.absId) (hmerge : MergeAbs A₀ A₁ A)
      (huniq₀ : Ω_l.UniqueAbsAt A₀.absId := by first | trivial | decide)
      (huniq₁ : Ω_l.UniqueAbsAt A₁.absId := by first | trivial | decide)
      (hfreshAbs : ((Ω_l.removeAbs A₀.absId).removeAbs A₁.absId).FreshAbsId A.absId := by decide)
      (hnoDupShr : ∀ ℓ : Loan, A₁.containsBorrowShrRes ℓ = Bool.true → A.containsBorrowShrRes ℓ = Bool.false →
          ¬ ((Ω_l.removeAbs A₀.absId).removeAbs A₁.absId).containsLoanShr ℓ)
      (hnoDupMut : ∀ ℓ : Loan, A₀.containsLoanMut ℓ = Bool.true → A.containsLoanMut ℓ = Bool.false →
          ((Ω_l.removeAbs A₀.absId).removeAbs A₁.absId).FreshLoan ℓ ∧ A.containsLoan ℓ = Bool.false) :
      StateRelCore Ω_l (((Ω_l.removeAbs A₀.absId).removeAbs A₁.absId).pushAbs A)
  | clearAbs {Ω_l : State} {A : RegionAbs}
      (hA : Ω_l.findAbs? A.absId = some A) (hempty : A.vals = [])
      (huniq : Ω_l.UniqueAbsAt A.absId := by first | trivial | decide) :
      StateRelCore Ω_l (Ω_l.removeAbs A.absId)
  | freshMutLoan {Ω_l Ω₁ : State} {h : Hole} {v : Val} {ℓ : Loan} {τ : Ty} {u : Unnamed}
      (hlook : Ω_l.lookup h = some v) (hfreshLoan : Ω_l.FreshLoan ℓ)
      (hupd : Ω_l.update h (.loanMut ℓ τ) = some Ω₁) (hfreshAnon : Ω₁ (.unnamed u) = none)
      (hsize : v.sizeof = τ.sizeof := by rfl)
      (hnotInShr : h.insideSharedValue = Bool.false := by decide)
      (hnotInAbs : h.insideAbs = Bool.false := by decide)
      (hty : EqUpToRegions (stateValTy Ω_l v) τ := by first | exact .refl _ | decide | assumption) :
      StateRelCore Ω_l (Ω₁.set (.unnamed u) (.borrowMut ℓ v))
  | freshSharedLoan {Ω_l Ω_r : State} {h : Hole} {v : Val} {ℓ : Loan}
      (hlook : Ω_l.lookup h = some v) (hfreshLoan : Ω_l.FreshLoan ℓ)
      (hupd : Ω_l.update h (.loanShr ℓ v) = some Ω_r)
      (hnotLoanShr : ∀ ℓ₀ w, v ≠ .loanShr ℓ₀ w := by rintro _ _ ⟨⟩)
      (huniq : h.UniqueAbsIn Ω_l := by first | trivial | decide)
      (hnotStepShr : ∀ h', h ≠ .step h' .loanShr := by rintro _ ⟨⟩)
      (hcan : v.canTakeImmBor = Bool.true := by decide) :
      StateRelCore Ω_l Ω_r
  | reborrowMutBorrow {Ω_l Ω₁ : State} {h : Hole} {ℓ₀ ℓ₁ : Loan} {v : Val} {τ : Ty} {u : Unnamed}
      (hlook : Ω_l.lookup h = some (.borrowMut ℓ₀ v)) (hfreshLoan : Ω_l.FreshLoan ℓ₁)
      (hupd : Ω_l.update h (.borrowMut ℓ₁ v) = some Ω₁) (hfreshAnon : Ω₁ (.unnamed u) = none)
      (hsize : v.sizeof = τ.sizeof := by rfl)
      (huniq : h.UniqueAbsIn Ω_l := by first | trivial | decide)
      (hty : EqUpToRegions (stateValTy Ω_l v) τ := by first | exact .refl _ | decide | assumption) :
      StateRelCore Ω_l (Ω₁.set (.unnamed u) (.borrowMut ℓ₀ (.loanMut ℓ₁ τ)))
  | freshSharedBorrow {Ω_l : State} {h : Hole} {ℓ : Loan} {v : Val} {u : Unnamed} {τ : Ty}
      (hlook : Ω_l.lookup h = some (.loanShr ℓ v)) (hfreshAnon : Ω_l (.unnamed u) = none)
      (hty : EqUpToRegions v.ty τ := by first | exact .refl _ | decide | assumption) :
      StateRelCore Ω_l (Ω_l.set (.unnamed u) (.borrowShr ℓ τ))
  | reborrowSharedLoan {Ω_l Ω₁ Ω₂ Ω₃ : State} {h_loan : Hole} {ℓ₀ ℓ₁ : Loan} {v v_keep v_fresh : Val}
      {splits : List (Loan × Loan)} {absId : AbsId} {regions : List RegionVar}
      (hlook : Ω_l.lookup h_loan = some (.loanShr ℓ₀ v))
      (hpart : SharedReborrowVal Ω_l v v_keep v_fresh splits)
      (hfreshLoan : Ω_l.FreshLoan ℓ₁) (hfreshAbs : Ω_l.FreshAbsId absId)
      (hupd : Ω_l.update h_loan (.loanShr ℓ₁ v_fresh) = some Ω₁)
      (hnoLoanShr : ¬ Ω₁.containsLoanShr ℓ₀) (hrew : RewriteBorrowShrRes ℓ₀ ℓ₁ Ω₁ Ω₂)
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
      StateRelCore Ω_l
        (Ω₃.pushAbs { absId := absId, regions := regions, vals := [.borrowShr ℓ₁ v_fresh.ty, .loanShr ℓ₀ v_keep] })
  | absEndSharedLoan {Ω_l Ω_r : State} {h : Hole} {ℓ : Loan} {v : Val}
      (hinAbs : h.insideAbs = Bool.true) (hlook : Ω_l.lookup h = some (.loanShr ℓ v))
      (hnoBor : ¬ Ω_l.containsBorrowShrRes ℓ) (hupd : Ω_l.update h v = some Ω_r)
      (hfreshLoan : Ω_r.FreshLoan ℓ) (huniq : h.UniqueAbsIn Ω_l := by first | trivial | decide) :
      StateRelCore Ω_l Ω_r
  | absEndDupSharedBorrow {Ω_l : State} {A : RegionAbs} {ℓ : Loan} {τ₁ τ₂ : Ty} {pre suf : List Val}
      (hA : Ω_l.findAbs? A.absId = some A) (hvals : A.vals = pre ++ [.borrowShr ℓ τ₁, .borrowShr ℓ τ₂] ++ suf)
      (hloan : ∃ h_loan v_loan, Ω_l.lookup h_loan = some (.loanShr ℓ v_loan))
      (huniq : Ω_l.UniqueAbsAt A.absId := by first | trivial | decide) :
      StateRelCore Ω_l (Ω_l.updateAbsVals A.absId (pre ++ [.borrowShr ℓ τ₁] ++ suf))
  | reborrowSharedBorrow {Ω_l Ω₁ Ω₂ Ω_r : State} {h_loan : Hole} {ℓ₀ ℓ₁ : Loan} {v v_keep v_fresh : Val}
      {splits : List (Loan × Loan)} {absId : AbsId} {regions : List RegionVar}
      (hloan : Ω_l.lookup h_loan = some (.loanShr ℓ₀ v))
      (hpart : SharedReborrowVal Ω_l v v_keep v_fresh splits)
      (hfreshLoan : Ω_l.FreshLoan ℓ₁) (hfreshAbs : Ω_l.FreshAbsId absId)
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
      StateRelCore Ω_l
        (Ω_r.pushAbs { absId := absId, regions := regions, vals := [.borrowShr ℓ₀ v_keep.ty, .loanShr ℓ₁ v_fresh] })
  | absClearValue {Ω_l : State} {A : RegionAbs} {v : Val} {pre suf : List Val}
      (hA : Ω_l.findAbs? A.absId = some A) (hplain : v.hasNoLoansOrBorrows = Bool.true)
      (hvals : A.vals = pre ++ [v] ++ suf) (huniq : Ω_l.UniqueAbsAt A.absId := by first | trivial | decide) :
      StateRelCore Ω_l (Ω_l.updateAbsVals A.absId (pre ++ suf))
  | absDeconstructPair {Ω_l : State} {A : RegionAbs} {v₀ v₁ : Val} {pre suf : List Val}
      (hA : Ω_l.findAbs? A.absId = some A) (hvals : A.vals = pre ++ [.pair v₀ v₁] ++ suf)
      (hplain₀ : v₀.hasNoBorrows = Bool.true := by decide) (hplain₁ : v₁.hasNoBorrows = Bool.true := by decide)
      (huniq : Ω_l.UniqueAbsAt A.absId := by first | trivial | decide) :
      StateRelCore Ω_l (Ω_l.updateAbsVals A.absId (pre ++ [v₀, v₁] ++ suf))
  | absDeconstructSum {Ω_l : State} {A : RegionAbs} {w v : Val} {τ : Ty} {pre suf : List Val}
      (hA : Ω_l.findAbs? A.absId = some A) (hw : w = .left v τ ∨ w = .right v τ)
      (hvals : A.vals = pre ++ [w] ++ suf) (hplain : v.hasNoBorrows = Bool.true := by decide)
      (huniq : Ω_l.UniqueAbsAt A.absId := by first | trivial | decide) :
      StateRelCore Ω_l (Ω_l.updateAbsVals A.absId (pre ++ [v] ++ suf))
  | anonValue {Ω_l : State} {u : Unnamed} {v : Val}
      (hfreshAnon : Ω_l (.unnamed u) = none) (hclear : v.isAnonClearable = Bool.true) :
      StateRelCore Ω_l (Ω_l.set (.unnamed u) v)
  | absPerm {Ω_l : State} {A : RegionAbs} {vals' : List Val}
      (hA : Ω_l.findAbs? A.absId = some A) (hperm : A.vals.Perm vals')
      (huniq : Ω_l.UniqueAbsAt A.absId := by first | trivial | decide) :
      StateRelCore Ω_l (Ω_l.updateAbsVals A.absId vals')
  | substLoan {Ω_l : State} {ℓ_new ℓ_old : Loan}
      (hfresh : Ω_l.FreshLoan ℓ_new) (hvalid : Ω_l.ValidSubstLoan ℓ_old) :
      StateRelCore Ω_l (Ω_l.substLoan ℓ_new ℓ_old)
  | botCongr {Ω_l Ω_r : State} {h : Hole} {τ₁ τ₂ : Ty}
      (hlook : Ω_l.lookup h = some (.bot τ₁)) (hupd : Ω_l.update h (.bot τ₂) = some Ω_r)
      (hty : EqUpToRegions τ₁ τ₂ := by first | exact .refl _ | decide | assumption)
      (huniq : h.UniqueAbsIn Ω_l := by first | trivial | decide) :
      StateRelCore Ω_l Ω_r
  | borrowCongr {Ω_l Ω_r : State} {h : Hole} {ℓ : Loan} {τ₁ τ₂ : Ty} {v₁ v₂ : Val}
      (hv : (v₁ = .borrowShr ℓ τ₁ ∧ v₂ = .borrowShr ℓ τ₂) ∨
            (v₁ = .borrowRes ℓ τ₁ ∧ v₂ = .borrowRes ℓ τ₂))
      (hlook : Ω_l.lookup h = some v₁) (hupd : Ω_l.update h v₂ = some Ω_r)
      (hty : EqUpToRegions τ₁ τ₂ := by first | exact .refl _ | decide | assumption)
      (huniq : h.UniqueAbsIn Ω_l := by first | trivial | decide) :
      StateRelCore Ω_l Ω_r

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
  | toSymbolic {Ω_l Ω_r : State} {h : Hole} {v : Val} {σ : SymId} {τ : Ty} {k_r e_v : HLLC.Expr}
      (hlook : Ω_l.lookup h = some v)
      (hplain : v.isPlainVal = Bool.true)
      (hfresh : Ω_l.FreshSym σ)
      (hupd : Ω_l.update h (.sym σ τ) = some Ω_r)
      (he : HoleOrValToExprHLLC Ω_l h v e_v)
      (hsize : v.sizeof = τ.sizeof := by rfl)
      (hty : v.ty = τ := by first | rfl | assumption)
      (huniq : h.UniqueAbsIn Ω_l := by first | trivial | decide) :
      StateRelHLLC Ω_l Ω_r k_r (.letIn (symVar σ) e_v k_r)
  | moveValue {Ω_l Ω₁ : State} {h : Hole} {v : Val} {u : Unnamed} {τ : Ty} {k_r e_v : HLLC.Expr}
      (hlook : Ω_l.lookup h = some v)
      (hnoOuterLoan : v.hasOuterLoan = Bool.false)
      (hnotInBor : h.insideBorrowedValue = Bool.false)
      (hnotInAbs : h.insideAbs = Bool.false)
      (hupd : Ω_l.update h (.bot τ) = some Ω₁)
      (hfresh : Ω₁ (.unnamed u) = none)
      (he : HoleOrValToExprHLLC Ω_l h v e_v)
      (hsize : v.sizeof = τ.sizeof := by rfl)
      (hnotBot : v.isBot = Bool.false := by decide)
      (hty : EqUpToRegions (stateValTy Ω_l v) τ := by first | exact .refl _ | decide | assumption) :
      StateRelHLLC Ω_l (Ω₁.set (.unnamed u) v) k_r (.letIn (anonVar u) e_v k_r)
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
        by intro _ h₁ h₂; rw [h₁] at *; cases h₂)
      (hnoUncancMut : ∀ ℓ : Loan,
        A₀.containsLoanMut ℓ = Bool.true → A₁.containsBorrowMut ℓ = Bool.true →
          A.containsLoanMut ℓ = Bool.false :=
        by intro _ h₀ h₁; rw [h₀] at *; cases h₁) :
      StateRelHLLC Ω_l (((Ω_l.removeAbs A₀.absId).removeAbs A₁.absId).pushAbs A) k_r k_l
  | clearAbs {Ω_l : State} {A : RegionAbs} {k_r : HLLC.Expr}
      (hA : Ω_l.findAbs? A.absId = some A)
      (hempty : A.vals = [])
      (huniq : Ω_l.UniqueAbsAt A.absId := by first | trivial | decide) :
      StateRelHLLC Ω_l (Ω_l.removeAbs A.absId) k_r k_r
  | freshMutLoan {Ω_l Ω₁ : State} {h : Hole} {v : Val} {ℓ : Loan} {τ : Ty} {u : Unnamed} {k_r e_v : HLLC.Expr}
      (hlook : Ω_l.lookup h = some v)
      (hfreshLoan : Ω_l.FreshLoan ℓ)
      (hupd : Ω_l.update h (.loanMut ℓ τ) = some Ω₁)
      (hfreshAnon : Ω₁ (.unnamed u) = none)
      (he : HoleOrValToExprHLLC Ω_l h v e_v)
      (hsize : v.sizeof = τ.sizeof := by rfl)
      (hnotInShr : h.insideSharedValue = Bool.false := by decide)
      (hnotInAbs : h.insideAbs = Bool.false := by decide)
      (hty : EqUpToRegions (stateValTy Ω_l v) τ := by first | exact .refl _ | decide | assumption)
      (hhasAddr : h.hasLLBCAddr = Bool.true := by decide) :
      StateRelHLLC Ω_l (Ω₁.set (.unnamed u) (.borrowMut ℓ v)) k_r
        (.letIn (anonVar u) e_v
          (match h with
           | .id id_root =>
             if v.isBot then .letIn (identToHLLC id_root) (.val (defaultHLLCVal τ)) k_r else k_r
           | _ => k_r))
  | freshSharedLoan {Ω_l Ω_r : State} {h : Hole} {v : Val} {ℓ : Loan} {k_r : HLLC.Expr}
      (hlook : Ω_l.lookup h = some v)
      (hfreshLoan : Ω_l.FreshLoan ℓ)
      (hupd : Ω_l.update h (.loanShr ℓ v) = some Ω_r)
      (hnotLoanShr : ∀ ℓ₀ w, v ≠ .loanShr ℓ₀ w := by rintro _ _ ⟨⟩)
      (huniq : h.UniqueAbsIn Ω_l := by first | trivial | decide)
      (hnotStepShr : ∀ h', h ≠ .step h' .loanShr := by rintro _ ⟨⟩)
      (hcan : v.canTakeImmBor = Bool.true := by decide)
      (hnotInShr : h.insideSharedValue = Bool.false := by decide)
      (hnotInAbs : h.insideAbs = Bool.false := by decide)
      (hhasAddr : h.hasLLBCAddr = Bool.true := by decide) :
      StateRelHLLC Ω_l Ω_r k_r k_r
  | reborrowMutBorrow {Ω_l Ω₁ : State} {h : Hole} {ℓ₀ ℓ₁ : Loan} {v : Val} {τ : Ty} {u : Unnamed}
      {k_r e_v : HLLC.Expr}
      (hlook : Ω_l.lookup h = some (.borrowMut ℓ₀ v))
      (hfreshLoan : Ω_l.FreshLoan ℓ₁)
      (hupd : Ω_l.update h (.borrowMut ℓ₁ v) = some Ω₁)
      (hfreshAnon : Ω₁ (.unnamed u) = none)
      (he : HoleOrValToExprHLLC Ω_l h v e_v)
      (hsize : v.sizeof = τ.sizeof := by rfl)
      (huniq : h.UniqueAbsIn Ω_l := by first | trivial | decide)
      (hty : EqUpToRegions (stateValTy Ω_l v) τ := by first | exact .refl _ | decide | assumption)
      (hnotInShr : h.insideSharedValue = Bool.false := by decide)
      (hnotInAbs : h.insideAbs = Bool.false := by decide) :
      StateRelHLLC Ω_l (Ω₁.set (.unnamed u) (.borrowMut ℓ₀ (.loanMut ℓ₁ τ))) k_r
        (.letIn (anonVar u) e_v k_r)
  | freshSharedBorrow {Ω_l : State} {h : Hole} {ℓ : Loan} {v : Val} {u : Unnamed} {τ : Ty}
      {k_r e_v : HLLC.Expr}
      (hlook : Ω_l.lookup h = some (.loanShr ℓ v))
      (hfreshAnon : Ω_l (.unnamed u) = none)
      (he : HoleOrValToExprHLLC Ω_l h v e_v)
      (hty : EqUpToRegions v.ty τ := by first | exact .refl _ | decide | assumption) :
      StateRelHLLC Ω_l (Ω_l.set (.unnamed u) (.borrowShr ℓ τ)) k_r
        (.letIn (anonVar u) e_v k_r)
  | reborrowSharedLoan {Ω_l Ω₁ Ω₂ Ω₃ : State} {h_loan : Hole} {ℓ₀ ℓ₁ : Loan} {v v_keep v_fresh : Val}
      {splits : List (Loan × Loan)}
      {absId : AbsId} {regions : List RegionVar} {k_r e_v : HLLC.Expr}
      (hlook : Ω_l.lookup h_loan = some (.loanShr ℓ₀ v))
      (hpart : SharedReborrowVal Ω_l v v_keep v_fresh splits)
      (hfreshLoan : Ω_l.FreshLoan ℓ₁)
      (hfreshAbs : Ω_l.FreshAbsId absId)
      (hupd : Ω_l.update h_loan (.loanShr ℓ₁ v_fresh) = some Ω₁)
      (hnoLoanShr : ¬ Ω₁.containsLoanShr ℓ₀)
      (hrew : RewriteBorrowShrRes ℓ₀ ℓ₁ Ω₁ Ω₂)
      (he : HoleOrValToExprHLLC Ω_l h_loan v e_v)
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
          { absId := absId, regions := regions, vals := [.borrowShr ℓ₁ v_fresh.ty, .loanShr ℓ₀ v_keep] })
        k_r
        (bindValSyms v_fresh e_v
          (.letIn (backVar absId) (.val (.lam (tmpVar 0) (.val (.lit .unit)))) k_r))
  | absEndSharedLoan {Ω_l Ω_r : State} {h : Hole} {ℓ : Loan} {v : Val} {k_r : HLLC.Expr}
      (hinAbs : h.insideAbs = Bool.true)
      (hlook : Ω_l.lookup h = some (.loanShr ℓ v))
      (hnoBor : ¬ Ω_l.containsBorrowShrRes ℓ)
      (hupd : Ω_l.update h v = some Ω_r)
      (hfreshLoan : Ω_r.FreshLoan ℓ)
      (huniq : h.UniqueAbsIn Ω_l := by first | trivial | decide) :
      StateRelHLLC Ω_l Ω_r k_r k_r
  | absEndDupSharedBorrow {Ω_l : State} {A : RegionAbs} {ℓ : Loan} {τ₁ τ₂ : Ty} {pre suf : List Val} {k_r : HLLC.Expr}
      (hA : Ω_l.findAbs? A.absId = some A)
      (hvals : A.vals = pre ++ [.borrowShr ℓ τ₁, .borrowShr ℓ τ₂] ++ suf)
      (hloan : ∃ h_loan v_loan, Ω_l.lookup h_loan = some (.loanShr ℓ v_loan))
      (huniq : Ω_l.UniqueAbsAt A.absId := by first | trivial | decide) :
      StateRelHLLC Ω_l (Ω_l.updateAbsVals A.absId (pre ++ [.borrowShr ℓ τ₁] ++ suf)) k_r k_r
  | reborrowSharedBorrow {Ω_l Ω₁ Ω₂ Ω_r : State} {h_loan : Hole} {ℓ₀ ℓ₁ : Loan} {v v_keep v_fresh : Val}
      {splits : List (Loan × Loan)}
      {absId : AbsId} {regions : List RegionVar} {k_r e_v : HLLC.Expr}
      (hloan : Ω_l.lookup h_loan = some (.loanShr ℓ₀ v))
      (hpart : SharedReborrowVal Ω_l v v_keep v_fresh splits)
      (hfreshLoan : Ω_l.FreshLoan ℓ₁)
      (hfreshAbs : Ω_l.FreshAbsId absId)
      (hupd : Ω_l.update h_loan (.loanShr ℓ₀ v_keep) = some Ω₁)
      (hrew : RewriteBorrowShr ℓ₀ ℓ₁ Ω₁ Ω₂)
      (he : HoleOrValToExprHLLC Ω_l h_loan v e_v)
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
          { absId := absId, regions := regions, vals := [.borrowShr ℓ₀ v_keep.ty, .loanShr ℓ₁ v_fresh] })
        k_r
        (bindValSyms v_fresh e_v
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
  | anonValue {Ω_l : State} {u : Unnamed} {v : Val} {k_r e_v : HLLC.Expr}
      (hfreshAnon : Ω_l (.unnamed u) = none)
      (hclear : v.isAnonClearable = Bool.true)
      (he : TranslateValHLLC Ω_l v e_v) :
      StateRelHLLC Ω_l (Ω_l.set (.unnamed u) v) k_r (.letIn (anonVar u) e_v k_r)
  | absPerm {Ω_l : State} {A : RegionAbs} {vals' : List Val} {k_r : HLLC.Expr}
      (hA : Ω_l.findAbs? A.absId = some A)
      (hperm : A.vals.Perm vals')
      (huniq : Ω_l.UniqueAbsAt A.absId := by first | trivial | decide) :
      StateRelHLLC Ω_l (Ω_l.updateAbsVals A.absId vals') k_r (synthesizeAbsPermCont A vals' k_r)
  | substLoan {Ω_l : State} {ℓ_new ℓ_old : Loan} {k_r : HLLC.Expr}
      (hfresh : Ω_l.FreshLoan ℓ_new)
      (hvalid : Ω_l.ValidSubstLoan ℓ_old) :
      StateRelHLLC Ω_l (Ω_l.substLoan ℓ_new ℓ_old) k_r k_r
  | botCongr {Ω_l Ω_r : State} {h : Hole} {τ₁ τ₂ : Ty} {k_r : HLLC.Expr}
      (hlook : Ω_l.lookup h = some (.bot τ₁))
      (hupd : Ω_l.update h (.bot τ₂) = some Ω_r)
      (hty : EqUpToRegions τ₁ τ₂ := by first | exact .refl _ | decide | assumption)
      (huniq : h.UniqueAbsIn Ω_l := by first | trivial | decide) :
      StateRelHLLC Ω_l Ω_r k_r k_r
  | borrowCongr {Ω_l Ω_r : State} {h : Hole} {ℓ : Loan} {τ₁ τ₂ : Ty} {v₁ v₂ : Val} {k_r : HLLC.Expr}
      (hv : (v₁ = .borrowShr ℓ τ₁ ∧ v₂ = .borrowShr ℓ τ₂) ∨
            (v₁ = .borrowRes ℓ τ₁ ∧ v₂ = .borrowRes ℓ τ₂))
      (hlook : Ω_l.lookup h = some v₁)
      (hupd : Ω_l.update h v₂ = some Ω_r)
      (hty : EqUpToRegions τ₁ τ₂ := by first | exact .refl _ | decide | assumption)
      (huniq : h.UniqueAbsIn Ω_l := by first | trivial | decide) :
      StateRelHLLC Ω_l Ω_r k_r k_r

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
  | envEquiv {Ω : State} {ρ₀ ρ₁ : HLLCEnv}
      (hsym : ∀ σ, ¬ Ω.FreshSym σ → ∃ hv, ρ₀.lookup? (symVar σ) = some hv ∧ ρ₁.lookup? (symVar σ) = some hv)
      (habs : ∀ A ∈ Ω.abs, ∃ x₀ b₀ x₁ b₁,
        ρ₀.lookup? (backVar A.absId) = some (.lam x₀ b₀) ∧
        ρ₁.lookup? (backVar A.absId) = some (.lam x₁ b₁) ∧
        ClosureEquiv (.lam x₀ b₀) (.lam x₁ b₁))
      (hlive : ∀ id w, Ω id = some w → w.isBot = Bool.false →
        ∃ hv₀ hv₁, ρ₀.lookup? (identToHLLC id) = some hv₀ ∧
          ρ₁.lookup? (identToHLLC id) = some hv₁ ∧ ValLiveAgree w hv₀ hv₁)
      (htmp : ∀ idx, ρ₀.lookup? (tmpVar idx) = ρ₁.lookup? (tmpVar idx)) :
      StateRelEnv { Ω := Ω, ρ := ρ₀ } { Ω := Ω, ρ := ρ₁ }
  | trans {S₀ S₁ S₂ : EnvState}
      (h₀₁ : StateRelEnv S₀ S₁)
      (h₁₂ : StateRelEnv S₁ S₂) :
      StateRelEnv S₀ S₂
  | toSymbolic {S_l : EnvState} {Ω_r : State} {h : Hole} {v : Val} {σ : SymId} {τ : Ty}
      {hv : HLLC.Val}
      (hlook : S_l.lookup h = some v)
      (hplain : v.isPlainVal = Bool.true)
      (hfresh : S_l.FreshSym σ)
      (hupd : S_l.Ω.update h (.sym σ τ) = some Ω_r)
      (heval : EvalVal S_l.Ω S_l.ρ v (some hv))
      (hsize : v.sizeof = τ.sizeof := by rfl)
      (hty : v.ty = τ := by first | rfl | assumption)
      (huniq : h.UniqueAbsIn S_l.Ω := by first | trivial | decide) :
      StateRelEnv S_l
        (S_l.stepTo Ω_r (S_l.ρ.set (symVar σ) hv))
  | moveValue {S_l : EnvState} {Ω₁ : State} {h : Hole} {v : Val} {u : Unnamed} {τ : Ty}
      {hv? : Option HLLC.Val} {ρ' : HLLCEnv}
      (hlook : S_l.lookup h = some v)
      (hnoOuterLoan : v.hasOuterLoan = Bool.false)
      (hnotInBor : h.insideBorrowedValue = Bool.false)
      (hnotInAbs : h.insideAbs = Bool.false)
      (hupd : S_l.Ω.update h (.bot τ) = some Ω₁)
      (hfresh : Ω₁ (.unnamed u) = none)
      (heval : EvalHoleOrVal S_l.Ω S_l.ρ h v hv?)
      (href : RefreshHoleRootEnv (Ω₁.set (.unnamed u) v) h (S_l.ρ.setOpt (anonVar u) hv?) ρ')
      (hsize : v.sizeof = τ.sizeof := by rfl)
      (hnotBot : v.isBot = Bool.false := by decide)
      (hty : EqUpToRegions (stateValTy S_l.Ω v) τ := by first | exact .refl _ | decide | assumption) :
      StateRelEnv S_l (S_l.stepTo (Ω₁.set (.unnamed u) v) ρ')
  | toAbs {S_l : EnvState} {u : Unnamed} {v : Val} {As : List RegionAbs}
      {e_src : HLLC.Expr} {ρ_out : HLLCEnv}
      (hlook : S_l (.unnamed u) = some v)
      (hsrc : ToAbsSourceExpr S_l.Ω S_l.ρ u v e_src)
      (htoAbs : ToAbsEnv e_src v As (S_l.ρ.erase (anonVar u)) 0 ρ_out)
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
      {hv? : Option HLLC.Val} {ρ' : HLLCEnv}
      (hlook : S_l.lookup h = some v)
      (hfreshLoan : S_l.FreshLoan ℓ)
      (hupd : S_l.Ω.update h (.loanMut ℓ τ) = some Ω₁)
      (hfreshAnon : Ω₁ (.unnamed u) = none)
      (heval : EvalHoleOrVal S_l.Ω S_l.ρ h v hv?)
      (href : RefreshHoleRootEnv (Ω₁.set (.unnamed u) (.borrowMut ℓ v)) h
        (initFreshMutLoanRootEnv h v τ (S_l.ρ.setOpt (anonVar u) hv?)) ρ')
      (hsize : v.sizeof = τ.sizeof := by rfl)
      (hnotInShr : h.insideSharedValue = Bool.false := by decide)
      (hnotInAbs : h.insideAbs = Bool.false := by decide)
      (hty : EqUpToRegions (stateValTy S_l.Ω v) τ := by first | exact .refl _ | decide | assumption) :
      StateRelEnv S_l (S_l.stepTo (Ω₁.set (.unnamed u) (.borrowMut ℓ v)) ρ')
  | freshSharedLoan {S_l : EnvState} {Ω_r : State} {h : Hole} {v : Val} {ℓ : Loan}
      (hlook : S_l.lookup h = some v)
      (hfreshLoan : S_l.FreshLoan ℓ)
      (hupd : S_l.Ω.update h (.loanShr ℓ v) = some Ω_r)
      (hnotLoanShr : ∀ ℓ₀ w, v ≠ .loanShr ℓ₀ w := by rintro _ _ ⟨⟩)
      (huniq : h.UniqueAbsIn S_l.Ω := by first | trivial | decide)
      (hnotStepShr : ∀ h', h ≠ .step h' .loanShr := by rintro _ ⟨⟩)
      (hcan : v.canTakeImmBor = Bool.true := by decide) :
      StateRelEnv S_l (S_l.stepTo Ω_r S_l.ρ)
  | reborrowMutBorrow {S_l : EnvState} {Ω₁ : State} {h : Hole} {ℓ₀ ℓ₁ : Loan} {v : Val} {τ : Ty} {u : Unnamed}
      {hv? : Option HLLC.Val}
      (hlook : S_l.lookup h = some (.borrowMut ℓ₀ v))
      (hfreshLoan : S_l.FreshLoan ℓ₁)
      (hupd : S_l.Ω.update h (.borrowMut ℓ₁ v) = some Ω₁)
      (hfreshAnon : Ω₁ (.unnamed u) = none)
      (heval : EvalHoleOrVal S_l.Ω S_l.ρ h v hv?)
      (hsize : v.sizeof = τ.sizeof := by rfl)
      (huniq : h.UniqueAbsIn S_l.Ω := by first | trivial | decide)
      (hty : EqUpToRegions (stateValTy S_l.Ω v) τ := by first | exact .refl _ | decide | assumption) :
      StateRelEnv S_l
        (S_l.stepTo (Ω₁.set (.unnamed u) (.borrowMut ℓ₀ (.loanMut ℓ₁ τ)))
          (S_l.ρ.setOpt (anonVar u) hv?))
  | freshSharedBorrow {S_l : EnvState} {h : Hole} {ℓ : Loan} {v : Val} {u : Unnamed} {τ : Ty}
      {hv? : Option HLLC.Val}
      (hlook : S_l.lookup h = some (.loanShr ℓ v))
      (hfreshAnon : S_l (.unnamed u) = none)
      (heval : EvalHoleOrVal S_l.Ω S_l.ρ h v hv?)
      (hty : EqUpToRegions v.ty τ := by first | exact .refl _ | decide | assumption) :
      StateRelEnv S_l
        (S_l.stepTo (S_l.Ω.set (.unnamed u) (.borrowShr ℓ τ))
          (S_l.ρ.setOpt (anonVar u) hv?))
  | reborrowSharedLoan {S_l : EnvState} {Ω₁ Ω₂ Ω₃ : State} {h_loan : Hole} {ℓ₀ ℓ₁ : Loan} {v v_keep v_fresh : Val}
      {splits : List (Loan × Loan)}
      {absId : AbsId} {regions : List RegionVar} {hv? : Option HLLC.Val}
      (hlook : S_l.lookup h_loan = some (.loanShr ℓ₀ v))
      (hpart : SharedReborrowVal S_l.Ω v v_keep v_fresh splits)
      (hfreshLoan : S_l.FreshLoan ℓ₁)
      (hfreshAbs : S_l.FreshAbsId absId)
      (hupd : S_l.Ω.update h_loan (.loanShr ℓ₁ v_fresh) = some Ω₁)
      (hnoLoanShr : ¬ Ω₁.containsLoanShr ℓ₀)
      (hrew : RewriteBorrowShrRes ℓ₀ ℓ₁ Ω₁ Ω₂)
      (heval : EvalHoleOrVal S_l.Ω S_l.ρ h_loan v hv?)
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
          (Ω₃.pushAbs { absId := absId, regions := regions, vals := [.borrowShr ℓ₁ v_fresh.ty, .loanShr ℓ₀ v_keep] })
          ((bindValSymsOptEnv v_fresh hv? S_l.ρ).set
            (backVar absId) (.lam (tmpVar 0) (.val (.lit .unit)))))
  | absEndSharedLoan {S_l : EnvState} {Ω_r : State} {h : Hole} {ℓ : Loan} {v : Val}
      (hinAbs : h.insideAbs = Bool.true)
      (hlook : S_l.lookup h = some (.loanShr ℓ v))
      (hnoBor : ¬ S_l.Ω.containsBorrowShrRes ℓ)
      (hupd : S_l.Ω.update h v = some Ω_r)
      (hfreshLoan : Ω_r.FreshLoan ℓ)
      (huniq : h.UniqueAbsIn S_l.Ω := by first | trivial | decide) :
      StateRelEnv S_l (S_l.stepTo Ω_r S_l.ρ)
  | absEndDupSharedBorrow {S_l : EnvState} {A : RegionAbs} {ℓ : Loan} {τ₁ τ₂ : Ty} {pre suf : List Val}
      (hA : S_l.findAbs? A.absId = some A)
      (hvals : A.vals = pre ++ [.borrowShr ℓ τ₁, .borrowShr ℓ τ₂] ++ suf)
      (hloan : ∃ h_loan v_loan, S_l.lookup h_loan = some (.loanShr ℓ v_loan))
      (huniq : S_l.UniqueAbsAt A.absId := by first | trivial | decide) :
      StateRelEnv S_l (S_l.stepTo (S_l.Ω.updateAbsVals A.absId (pre ++ [.borrowShr ℓ τ₁] ++ suf)) S_l.ρ)
  | reborrowSharedBorrow {S_l : EnvState} {Ω₁ Ω₂ Ω_r : State} {h_loan : Hole} {ℓ₀ ℓ₁ : Loan} {v v_keep v_fresh : Val}
      {splits : List (Loan × Loan)}
      {absId : AbsId} {regions : List RegionVar} {hv? : Option HLLC.Val}
      (hloan : S_l.lookup h_loan = some (.loanShr ℓ₀ v))
      (hpart : SharedReborrowVal S_l.Ω v v_keep v_fresh splits)
      (hfreshLoan : S_l.FreshLoan ℓ₁)
      (hfreshAbs : S_l.FreshAbsId absId)
      (hupd : S_l.Ω.update h_loan (.loanShr ℓ₀ v_keep) = some Ω₁)
      (hrew : RewriteBorrowShr ℓ₀ ℓ₁ Ω₁ Ω₂)
      (heval : EvalHoleOrVal S_l.Ω S_l.ρ h_loan v hv?)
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
          (Ω_r.pushAbs { absId := absId, regions := regions, vals := [.borrowShr ℓ₀ v_keep.ty, .loanShr ℓ₁ v_fresh] })
          ((bindValSymsOptEnv v_fresh hv? S_l.ρ).set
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
  | anonValue {S_l : EnvState} {u : Unnamed} {v : Val} {hv? : Option HLLC.Val}
      (hfreshAnon : S_l (.unnamed u) = none)
      (hclear : v.isAnonClearable = Bool.true)
      (heval : EvalValDefault S_l.Ω S_l.ρ v hv?) :
      StateRelEnv S_l
        (S_l.stepTo (S_l.Ω.set (.unnamed u) v) (S_l.ρ.setOpt (anonVar u) hv?))
  | absPerm {S_l : EnvState} {A : RegionAbs} {vals' : List Val}
      (hA : S_l.findAbs? A.absId = some A)
      (hperm : A.vals.Perm vals')
      (huniq : S_l.UniqueAbsAt A.absId := by first | trivial | decide) :
      StateRelEnv S_l (S_l.permAbsVals A vals')
  | substLoan {S_l : EnvState} {ℓ_new ℓ_old : Loan}
      (hfresh : S_l.FreshLoan ℓ_new)
      (hvalid : S_l.ValidSubstLoan ℓ_old) :
      StateRelEnv S_l (S_l.stepTo (S_l.Ω.substLoan ℓ_new ℓ_old) S_l.ρ)
  | botCongr {S_l : EnvState} {Ω_r : State} {h : Hole} {τ₁ τ₂ : Ty}
      (hlook : S_l.lookup h = some (.bot τ₁))
      (hupd : S_l.Ω.update h (.bot τ₂) = some Ω_r)
      (hty : EqUpToRegions τ₁ τ₂ := by first | exact .refl _ | decide | assumption)
      (huniq : h.UniqueAbsIn S_l.Ω := by first | trivial | decide) :
      StateRelEnv S_l (S_l.stepTo Ω_r S_l.ρ)
  | borrowCongr {S_l : EnvState} {Ω_r : State} {h : Hole} {ℓ : Loan} {τ₁ τ₂ : Ty} {v₁ v₂ : Val}
      (hv : (v₁ = .borrowShr ℓ τ₁ ∧ v₂ = .borrowShr ℓ τ₂) ∨
            (v₁ = .borrowRes ℓ τ₁ ∧ v₂ = .borrowRes ℓ τ₂))
      (hlook : S_l.lookup h = some v₁)
      (hupd : S_l.Ω.update h v₂ = some Ω_r)
      (hty : EqUpToRegions τ₁ τ₂ := by first | exact .refl _ | decide | assumption)
      (huniq : h.UniqueAbsIn S_l.Ω := by first | trivial | decide) :
      StateRelEnv S_l (S_l.stepTo Ω_r S_l.ρ)

private theorem val_containsSym_false_of_isAnonClearable {v : Val}
    (h : v.isAnonClearable = Bool.true) (σ : SymId) :
    v.containsSym σ = Bool.false := by
  induction v with
  | lit _ | bot _ => rfl
  | left v _ ih | right v _ ih => exact ih h
  | pair v₀ v₁ ih₀ ih₁ =>
    simp only [Val.isAnonClearable, Bool.and_eq_true] at h
    simp [Val.containsSym, ih₀ h.1, ih₁ h.2]
  | loanMut _ _ | borrowMut _ _ | loanShr _ _ | borrowShr _ _ | borrowRes _ _ | sym _ _ | ignored _ =>
    simp [Val.isAnonClearable] at h

private theorem toAbs_containsSym_imp {v : Val} {As : List RegionAbs} (h : ToAbs v As)
    {A : RegionAbs} (hA : A ∈ As) {σ : SymId} (hsym : A.containsSym σ = Bool.true) :
    v.containsSym σ = Bool.true := by
  induction h generalizing A with
  | empty _ => cases hA
  | plain _ _ _ =>
    simp only [List.mem_singleton] at hA; subst hA
    simpa [RegionAbs.containsSym] using hsym
  | sumLeft _ ih | sumRight _ ih => exact ih hA hsym
  | pair _ _ _ ihl ihr =>
    rcases List.mem_append.mp hA with hl | hr
    · simp [Val.containsSym, ihl hl hsym]
    · simp [Val.containsSym, ihr hr hsym]
  | sharedBorrow _ _ _ _ | mutLoan _ _ _ _ =>
    simp only [List.mem_singleton] at hA; subst hA
    simp [RegionAbs.containsSym, Val.containsSym] at hsym
  | sharedLoan _ _ _ _ =>
    simp only [List.mem_singleton] at hA; subst hA
    simpa [RegionAbs.containsSym, Val.containsSym] using hsym
  | mutBorrow _ _ _ _ _ _ _ ih =>
    simp only [List.mem_singleton] at hA; subst hA
    simp only [RegionAbs.containsSym, List.any_cons, Val.containsSym, Bool.false_or,
      List.any_flatMap, List.any_eq_true] at hsym
    rcases hsym with ⟨B, hB, hBsym⟩
    exact ih hB (List.any_eq_true.mpr hBsym)

private theorem set_backVar_single_props (ρ : HLLCEnv) (absId : AbsId)
    (regions : List RegionVar) (vals : List Val) (x₀ : Var) (b₀ : HLLC.Expr) :
    (∀ σ, (ρ.set (backVar absId) (.lam x₀ b₀)).lookup? (symVar σ) = ρ.lookup? (symVar σ)) ∧
    (∀ a, (∃ x body, ρ.lookup? (backVar a) = some (.lam x body)) →
      ∃ x body, (ρ.set (backVar absId) (.lam x₀ b₀)).lookup? (backVar a) = some (.lam x body)) ∧
    (∀ B ∈ ([{ absId := absId, regions := regions, vals := vals }] : List RegionAbs),
      ∃ x body, (ρ.set (backVar absId) (.lam x₀ b₀)).lookup? (backVar B.absId) = some (.lam x body)) := by
  refine ⟨fun σ => by simp [symVar_ne_backVar σ absId], fun a ⟨x, b, ha⟩ => ?_, fun B hB => ?_⟩
  · by_cases heq : a = absId
    · subst heq; exact ⟨x₀, b₀, by simp⟩
    · exact ⟨x, b, by simp [mt backVar_inj.mp heq, ha]⟩
  · simp only [List.mem_singleton] at hB; subst hB
    exact ⟨x₀, b₀, by simp⟩

private theorem toAbsEnv_lookup_props {e_u : HLLC.Expr} {v : Val} {As : List RegionAbs}
    {ρ ρ_out : HLLCEnv} {idx : Nat} (h : ToAbsEnv e_u v As ρ idx ρ_out) :
    (∀ σ, ρ_out.lookup? (symVar σ) = ρ.lookup? (symVar σ)) ∧
    (∀ a, (∃ x body, ρ.lookup? (backVar a) = some (.lam x body)) →
      ∃ x body, ρ_out.lookup? (backVar a) = some (.lam x body)) ∧
    (∀ A ∈ As, ∃ x body, ρ_out.lookup? (backVar A.absId) = some (.lam x body)) := by
  induction h with
  | empty _ => exact ⟨fun _ => rfl, fun _ h => h, fun _ h => nomatch h⟩
  | plain _ _ _ | sharedBorrow _ _ _ _ | mutLoan _ _ _ _
  | sharedLoan _ _ _ _ | mutBorrow _ _ _ _ _ _ _ =>
    exact set_backVar_single_props _ _ _ _ _ _
  | sumLeft _ ih | sumRight _ ih => exact ih
  | pair _ _ _ ihl ihr =>
    refine ⟨fun σ => (ihr.1 σ).trans (ihl.1 σ), fun a ha => ihr.2.1 a (ihl.2.1 a ha), fun A hA => ?_⟩
    rcases List.mem_append.mp hA with hl | hr
    · exact ihr.2.1 A.absId (ihl.2.2 A hl)
    · exact ihr.2.2 A hr

private theorem mergeAbs_containsSym_imp {A₀ A₁ A : RegionAbs} (h : MergeAbs A₀ A₁ A)
    {σ : SymId} (hsym : A.containsSym σ = Bool.true) :
    A₀.containsSym σ = Bool.true ∨ A₁.containsSym σ = Bool.true := by
  induction h with
  | union A₀ A₁ _ =>
    simpa [RegionAbs.containsSym, List.any_append, Bool.or_eq_true] using hsym
  | mutCancel hvals₀ hvals₁ _ ih =>
    rcases ih hsym with h₀ | h₁
    · simp only [RegionAbs.containsSym, List.any_eq_true] at h₀ ⊢
      rcases h₀ with ⟨w, hw, hws⟩
      left; refine ⟨w, ?_, hws⟩; rw [hvals₀]
      rcases List.mem_append.mp hw with hp | hs
      · exact List.mem_append_left _ (List.mem_append_left _ hp)
      · exact List.mem_append_right _ hs
    · simp only [RegionAbs.containsSym, List.any_eq_true] at h₁ ⊢
      rcases h₁ with ⟨w, hw, hws⟩
      right; refine ⟨w, ?_, hws⟩; rw [hvals₁]
      rcases List.mem_append.mp hw with hp | hs
      · exact List.mem_append_left _ (List.mem_append_left _ hp)
      · exact List.mem_append_right _ hs
  | sharedCancel _ hvals₁ _ ih =>
    rcases ih hsym with h₀ | h₁
    · exact .inl h₀
    · simp only [RegionAbs.containsSym, List.any_eq_true] at h₁ ⊢
      rcases h₁ with ⟨w, hw, hws⟩
      right; refine ⟨w, ?_, hws⟩; rw [hvals₁]
      rcases List.mem_append.mp hw with hp | hs
      · exact List.mem_append_left _ (List.mem_append_left _ hp)
      · exact List.mem_append_right _ hs

private theorem sharedReborrowVal_containsSym_keep {Ω : State} {v v_k v_f : Val}
    {splits : List (Loan × Loan)} (h : SharedReborrowVal Ω v v_k v_f splits)
    {σ : SymId} (hsym : v_k.containsSym σ = Bool.true) :
    v.containsSym σ = Bool.true := by
  induction h with
  | lit _ | borrowShr _ _ => simp [Val.containsSym] at hsym
  | sym _ _ _ _ => exact hsym
  | left _ _ ih | right _ _ ih | loanShr_keep _ ih | loanShr_fresh _ ih
  | loanShr_split_keep _ ih | loanShr_split_fresh _ ih => exact ih hsym
  | pair _ _ _ iha ihb =>
    simp only [Val.containsSym, Bool.or_eq_true] at hsym ⊢
    exact hsym.imp iha ihb

private theorem rewriteBorrowShr_containsSym {ℓ₀ ℓ₁ : Loan} {Ω₁ Ω₂ : State}
    (h : RewriteBorrowShr ℓ₀ ℓ₁ Ω₁ Ω₂) {σ : SymId} (hsym : Ω₂.containsSym σ) :
    Ω₁.containsSym σ := by
  induction h with
  | refl => exact hsym
  | step _ _ hupd _ ih =>
    rcases EnvState.containsSym_of_update hupd hsym with hw | hprev
    · simp [Val.containsSym] at hw
    · exact ih hprev

private theorem rewriteBorrowShrRes_containsSym {ℓ₀ ℓ₁ : Loan} {Ω₁ Ω₂ : State}
    (h : RewriteBorrowShrRes ℓ₀ ℓ₁ Ω₁ Ω₂) {σ : SymId} (hsym : Ω₂.containsSym σ) :
    Ω₁.containsSym σ := by
  induction h with
  | refl => exact hsym
  | stepShr _ _ hupd _ ih | stepRes _ _ hupd _ ih =>
    rcases EnvState.containsSym_of_update hupd hsym with hw | hprev
    · simp [Val.containsSym] at hw
    · exact ih hprev

private theorem rewriteBorrowShrList_containsSym {splits : List (Loan × Loan)} {Ω₁ Ω₂ : State}
    (h : RewriteBorrowShrList splits Ω₁ Ω₂) {σ : SymId} (hsym : Ω₂.containsSym σ) :
    Ω₁.containsSym σ := by
  induction h with
  | nil _ => exact hsym
  | cons hstep _ ih => exact rewriteBorrowShr_containsSym hstep (ih hsym)

private theorem rewriteBorrowShr_abs {ℓ₀ ℓ₁ : Loan} {Ω₁ Ω₂ : State}
    (h : RewriteBorrowShr ℓ₀ ℓ₁ Ω₁ Ω₂) {B : RegionAbs} (hB : B ∈ Ω₂.abs) :
    ∃ A ∈ Ω₁.abs, B.absId = A.absId := by
  induction h generalizing B with
  | refl => exact ⟨B, hB, rfl⟩
  | step _ _ hupd _ ih =>
    obtain ⟨B₁, hB₁, hId₁⟩ := EnvState.abs_of_update hupd hB
    obtain ⟨A, hA, hId₀⟩ := ih hB₁
    exact ⟨A, hA, hId₁.trans hId₀⟩

private theorem rewriteBorrowShrRes_abs {ℓ₀ ℓ₁ : Loan} {Ω₁ Ω₂ : State}
    (h : RewriteBorrowShrRes ℓ₀ ℓ₁ Ω₁ Ω₂) {B : RegionAbs} (hB : B ∈ Ω₂.abs) :
    ∃ A ∈ Ω₁.abs, B.absId = A.absId := by
  induction h generalizing B with
  | refl => exact ⟨B, hB, rfl⟩
  | stepShr _ _ hupd _ ih | stepRes _ _ hupd _ ih =>
    obtain ⟨B₁, hB₁, hId₁⟩ := EnvState.abs_of_update hupd hB
    obtain ⟨A, hA, hId₀⟩ := ih hB₁
    exact ⟨A, hA, hId₁.trans hId₀⟩

private theorem rewriteBorrowShrList_abs {splits : List (Loan × Loan)} {Ω₁ Ω₂ : State}
    (h : RewriteBorrowShrList splits Ω₁ Ω₂) {B : RegionAbs} (hB : B ∈ Ω₂.abs) :
    ∃ A ∈ Ω₁.abs, B.absId = A.absId := by
  induction h generalizing B with
  | nil _ => exact ⟨B, hB, rfl⟩
  | cons hstep _ ih =>
    obtain ⟨B₁, hB₁, hId₁⟩ := ih hB
    obtain ⟨A, hA, hId₀⟩ := rewriteBorrowShr_abs hstep hB₁
    exact ⟨A, hA, hId₁.trans hId₀⟩

private theorem abs_of_updateAbsVals {Ω : State} {absId : AbsId} {vals' : List Val}
    {B : RegionAbs} (hB : B ∈ (Ω.updateAbsVals absId vals').abs) :
    ∃ A ∈ Ω.abs, B.absId = A.absId := by
  simp only [State.updateAbsVals, List.mem_map] at hB
  rcases hB with ⟨A, hA, rfl⟩
  by_cases heq : A.absId == absId <;> simp [heq] <;> exact ⟨A, hA, rfl⟩

private theorem rhoWF_stepTo_same_ρ {S : EnvState} {Ω' : State}
    (hwf : S.RhoWF)
    (hsym : ∀ σ, Ω'.containsSym σ → S.Ω.containsSym σ)
    (habs : ∀ B ∈ Ω'.abs, ∃ A ∈ S.Ω.abs, B.absId = A.absId) :
    (S.stepTo Ω' S.ρ).RhoWF where
  sym_bound σ hnot := hwf.sym_bound σ fun hf => hf (hsym σ (Classical.not_not.mp hnot))
  abs_bound B hB := by
    obtain ⟨A, hA, hId⟩ := habs B hB
    simpa [EnvState.stepTo, hId] using hwf.abs_bound A hA
  no_tmp := hwf.no_tmp

private theorem lookup?_set_self (ρ : HLLCEnv) (x : Var) (v : HLLC.Val) :
    (ρ.set x v).lookup? x = some v := by simp

private theorem lookup?_set_ne (ρ : HLLCEnv) {x y : Var} (hne : y ≠ x) (v : HLLC.Val) :
    (ρ.set x v).lookup? y = ρ.lookup? y := by simp [hne]

private theorem lookup?_erase_ne (ρ : HLLCEnv) {x y : Var} (hne : y ≠ x) :
    (ρ.erase x).lookup? y = ρ.lookup? y := by simp [hne]

theorem StateRelEnv.preserves_rhoWF {S₀ S₁ : EnvState}
    (h : StateRelEnv S₀ S₁) (hwf : S₀.RhoWF) : S₁.RhoWF := by
  induction h with
  | refl _ => exact hwf
  | envEquiv hsym habs _ htmp =>
    exact {
      sym_bound := fun σ hnot => by obtain ⟨hv, _, h₁⟩ := hsym σ hnot; exact ⟨hv, h₁⟩
      abs_bound := fun A hA => by obtain ⟨_, _, x₁, b₁, _, h₁, _⟩ := habs A hA; exact ⟨x₁, b₁, h₁⟩
      no_tmp := fun idx => by rw [← htmp idx]; exact hwf.no_tmp idx
    }
  | trans _ _ ih₁ ih₂ => exact ih₂ (ih₁ hwf)
  | @toSymbolic S_l Ω_r h v σ₀ τ hv hlook _ _ hupd =>
    refine ⟨fun σ hnot => ?_, fun B hB => ?_, HLLCEnv.noTmpVars_set hwf.no_tmp (symVar_ne_tmpVar σ₀) _⟩
    · dsimp only [EnvState.stepTo]
      by_cases heq : σ = σ₀
      · subst heq; exact ⟨_, lookup?_set_self _ _ _⟩
      · rw [lookup?_set_ne _ (mt symVar_inj.mp heq)]
        apply hwf.sym_bound σ; intro hf; apply hnot; intro hs
        rcases EnvState.containsSym_of_update hupd hs with hw | hΩ
        · simp [Val.containsSym] at hw; exact absurd hw heq
        · exact hf hΩ
    · obtain ⟨A, hA, hId⟩ := EnvState.abs_of_update hupd hB
      obtain ⟨x, b, hb⟩ := hwf.abs_bound A hA
      exact ⟨x, b, by dsimp only [EnvState.stepTo]; rw [lookup?_set_ne _ (symVar_ne_backVar σ₀ B.absId).symm, hId]; exact hb⟩
  | moveValue hlook _ _ _ hupd _ _ href =>
    refine ⟨fun σ hnot => ?_, fun B hB => ?_, href.noTmpVars (HLLCEnv.noTmpVars_setOpt hwf.no_tmp (anonVar_ne_tmpVar _) _)⟩
    · dsimp only [EnvState.stepTo]
      rw [href.lookup?_symVar, HLLCEnv.lookup?_setOpt_of_ne _ (anonVar_ne_symVar _ σ).symm]
      apply hwf.sym_bound σ; intro hf; apply hnot; intro hs
      rcases EnvState.containsSym_set hs with hv | hΩ₁
      · exact hf (EnvState.containsSym_of_lookup hlook hv)
      · rcases EnvState.containsSym_of_update hupd hΩ₁ with hbot | hΩ
        · simp [Val.containsSym] at hbot
        · exact hf hΩ
    · obtain ⟨A, hA, hId⟩ := EnvState.abs_of_update hupd hB
      obtain ⟨x, b, hb⟩ := hwf.abs_bound A hA
      exact ⟨x, b, by dsimp only [EnvState.stepTo]; rw [href.lookup?_backVar, HLLCEnv.lookup?_setOpt_of_ne _ (anonVar_ne_backVar _ B.absId).symm, hId]; exact hb⟩
  | toAbs hlook _ htoAbs =>
    have hp := toAbsEnv_lookup_props htoAbs
    refine ⟨fun σ hnot => ?_, fun B hB => ?_,
      htoAbs.preserves_noTmpVars (HLLCEnv.noTmpVars_erase hwf.no_tmp _)⟩
    · dsimp only [EnvState.stepTo]
      rw [hp.1 σ, lookup?_erase_ne _ (anonVar_ne_symVar _ σ).symm]
      apply hwf.sym_bound σ; intro hf; apply hnot; intro hs
      rcases EnvState.containsSym_pushAbsList hs with ⟨A, hA, hAsym⟩ | her
      · exact hf (.inl ⟨_, _, hlook, toAbs_containsSym_imp htoAbs.toToAbs hA hAsym⟩)
      · exact hf (EnvState.containsSym_erase her)
    · dsimp only [EnvState.stepTo] at hB ⊢
      simp only [State.pushAbsList, State.erase, List.mem_append] at hB
      rcases hB with hB | hB
      · obtain ⟨x, b, hb⟩ := hwf.abs_bound B hB
        exact hp.2.1 B.absId ⟨x, b, by rw [lookup?_erase_ne _ (anonVar_ne_backVar _ B.absId).symm]; exact hb⟩
      · exact hp.2.2 B hB
  | @mergeAbs S_l A₀ A₁ A ρ_out hA₀ hA₁ _ hmerge =>
    cases hmerge with
    | mk hm =>
      refine ⟨fun σ hnot => ?_, fun B hB => ?_, HLLCEnv.noTmpVars_applyMergeAbsHLLC hwf.no_tmp⟩
      · dsimp only [EnvState.stepTo, applyMergeAbsHLLC]
        rw [lookup?_set_ne _ (symVar_ne_backVar σ A.absId),
            lookup?_erase_ne _ (symVar_ne_backVar σ A₁.absId),
            lookup?_erase_ne _ (symVar_ne_backVar σ A₀.absId)]
        apply hwf.sym_bound σ; intro hf; apply hnot; intro hs
        rcases EnvState.containsSym_pushAbs hs with hAsym | hrem
        · rcases mergeAbs_containsSym_imp hm hAsym with h₀ | h₁
          · exact hf (.inr ⟨A₀, List.mem_of_find?_eq_some hA₀, h₀⟩)
          · exact hf (.inr ⟨A₁, List.mem_of_find?_eq_some hA₁, h₁⟩)
        · exact hf (EnvState.containsSym_removeAbs (EnvState.containsSym_removeAbs hrem))
      · dsimp only [EnvState.stepTo] at hB ⊢
        simp only [State.pushAbs, List.mem_append, List.mem_singleton] at hB
        dsimp only [applyMergeAbsHLLC]
        rcases hB with hB | rfl
        · simp only [State.removeAbs, List.mem_filter, bne_iff_ne, ne_eq] at hB
          obtain ⟨⟨hB_mem, hne₀⟩, hne₁⟩ := hB
          by_cases heqA : B.absId = A.absId
          · rw [heqA]; exact ⟨_, _, lookup?_set_self _ _ _⟩
          · obtain ⟨x, b, hb⟩ := hwf.abs_bound B hB_mem
            exact ⟨x, b, by rw [lookup?_set_ne _ (mt backVar_inj.mp heqA),
              lookup?_erase_ne _ (mt backVar_inj.mp hne₁),
              lookup?_erase_ne _ (mt backVar_inj.mp hne₀)]; exact hb⟩
        · exact ⟨_, _, lookup?_set_self _ _ _⟩
  | clearAbs _ =>
    refine ⟨fun σ hnot => ?_, fun B hB => ?_, HLLCEnv.noTmpVars_erase hwf.no_tmp _⟩
    · dsimp only [EnvState.stepTo]
      rw [lookup?_erase_ne _ (symVar_ne_backVar σ _)]
      exact hwf.sym_bound σ fun hf => hnot fun hs => hf (EnvState.containsSym_removeAbs hs)
    · dsimp only [EnvState.stepTo] at hB ⊢
      simp only [State.removeAbs, List.mem_filter, bne_iff_ne, ne_eq] at hB
      obtain ⟨x, b, hb⟩ := hwf.abs_bound B hB.1
      exact ⟨x, b, by rw [lookup?_erase_ne _ (mt backVar_inj.mp hB.2)]; exact hb⟩
  | freshMutLoan hlook _ hupd _ _ href =>
    refine ⟨fun σ hnot => ?_, fun B hB => ?_,
      href.noTmpVars (initFreshMutLoanRootEnv_noTmpVars _ _ _
        (HLLCEnv.noTmpVars_setOpt hwf.no_tmp (anonVar_ne_tmpVar _) _))⟩
    · dsimp only [EnvState.stepTo]
      rw [href.lookup?_symVar, initFreshMutLoanRootEnv_lookup?_symVar,
          HLLCEnv.lookup?_setOpt_of_ne _ (anonVar_ne_symVar _ σ).symm]
      apply hwf.sym_bound σ; intro hf; apply hnot; intro hs
      rcases EnvState.containsSym_set hs with hv | hΩ₁
      · exact hf (EnvState.containsSym_of_lookup hlook hv)
      · rcases EnvState.containsSym_of_update hupd hΩ₁ with hlm | hΩ
        · simp [Val.containsSym] at hlm
        · exact hf hΩ
    · obtain ⟨A, hA, hId⟩ := EnvState.abs_of_update hupd hB
      obtain ⟨x, b, hb⟩ := hwf.abs_bound A hA
      exact ⟨x, b, by
        dsimp only [EnvState.stepTo]
        rw [href.lookup?_backVar, initFreshMutLoanRootEnv_lookup?_backVar,
            HLLCEnv.lookup?_setOpt_of_ne _ (anonVar_ne_backVar _ B.absId).symm, hId]
        exact hb⟩
  | freshSharedLoan hlook _ hupd =>
    refine rhoWF_stepTo_same_ρ hwf (fun σ hs => ?_) (fun _ => EnvState.abs_of_update hupd)
    rcases EnvState.containsSym_of_update hupd hs with hw | hΩ
    · exact EnvState.containsSym_of_lookup hlook hw
    · exact hΩ
  | reborrowMutBorrow hlook _ hupd =>
    refine ⟨fun σ hnot => ?_, fun B hB => ?_, HLLCEnv.noTmpVars_setOpt hwf.no_tmp (anonVar_ne_tmpVar _) _⟩
    · dsimp only [EnvState.stepTo]
      rw [HLLCEnv.lookup?_setOpt_of_ne _ (anonVar_ne_symVar _ σ).symm]
      apply hwf.sym_bound σ; intro hf; apply hnot; intro hs
      rcases EnvState.containsSym_set hs with hw | hΩ₁
      · simp [Val.containsSym] at hw
      · rcases EnvState.containsSym_of_update hupd hΩ₁ with hv | hΩ
        · exact hf (EnvState.containsSym_of_lookup hlook hv)
        · exact hf hΩ
    · obtain ⟨A, hA, hId⟩ := EnvState.abs_of_update hupd hB
      obtain ⟨x, b, hb⟩ := hwf.abs_bound A hA
      exact ⟨x, b, by dsimp only [EnvState.stepTo]; rw [HLLCEnv.lookup?_setOpt_of_ne _ (anonVar_ne_backVar _ B.absId).symm, hId]; exact hb⟩
  | freshSharedBorrow =>
    refine ⟨fun σ hnot => ?_, fun B hB => ?_, HLLCEnv.noTmpVars_setOpt hwf.no_tmp (anonVar_ne_tmpVar _) _⟩
    · dsimp only [EnvState.stepTo]
      rw [HLLCEnv.lookup?_setOpt_of_ne _ (anonVar_ne_symVar _ σ).symm]
      apply hwf.sym_bound σ; intro hf; apply hnot; intro hs
      rcases EnvState.containsSym_set hs with hw | hΩ
      · simp [Val.containsSym] at hw
      · exact hf hΩ
    · obtain ⟨x, b, hb⟩ := hwf.abs_bound B hB
      exact ⟨x, b, by dsimp only [EnvState.stepTo]; rw [HLLCEnv.lookup?_setOpt_of_ne _ (anonVar_ne_backVar _ B.absId).symm]; exact hb⟩
  | @reborrowSharedLoan S_l Ω₁ Ω₂ Ω₃ h_loan ℓ₀ ℓ₁ v v_keep v_fresh splits absId regions hv?
      hlook hpart _ _ hupd _ hrew _ _ _ _ _ _ _ _ hrewSplits =>
    refine ⟨fun σ hnot => ?_, fun B hB => ?_,
      HLLCEnv.noTmpVars_set (HLLCEnv.noTmpVars_bindValSymsOptEnv v_fresh hv? hwf.no_tmp)
        (backVar_ne_tmpVar absId) _⟩
    · dsimp only [EnvState.stepTo]
      rw [lookup?_set_ne _ (symVar_ne_backVar σ absId)]
      by_cases hvf : σ ∈ v_fresh.allSyms
      · exact HLLCEnv.lookup?_bindValSymsEnv_of_mem_allSyms _ S_l.ρ hvf
      · obtain ⟨w, hw⟩ := hwf.sym_bound σ (fun hf => hnot fun hs => by
          rcases EnvState.containsSym_pushAbs hs with hAsym | hΩ₃
          · simp only [RegionAbs.containsSym, List.any_cons, List.any_nil, Bool.or_false,
              Val.containsSym, Bool.false_or] at hAsym
            exact hf (EnvState.containsSym_of_lookup hlook
              (sharedReborrowVal_containsSym_keep hpart hAsym))
          · have hΩ₁ := rewriteBorrowShrRes_containsSym hrew
              (rewriteBorrowShrList_containsSym hrewSplits hΩ₃)
            rcases EnvState.containsSym_of_update hupd hΩ₁ with hfr | hΩ
            · exact hvf (Val.containsSym_iff_mem_allSyms.mp hfr)
            · exact hf hΩ)
        exact HLLCEnv.lookup?_bindValSymsEnv_symVar_of_some v_fresh _ hw
    · dsimp only [EnvState.stepTo] at hB ⊢
      simp only [State.pushAbs, List.mem_append, List.mem_singleton] at hB
      rcases hB with hB | rfl
      · obtain ⟨B₂, hB₂, hId₂⟩ := rewriteBorrowShrList_abs hrewSplits hB
        obtain ⟨B₁, hB₁, hId₁⟩ := rewriteBorrowShrRes_abs hrew hB₂
        obtain ⟨A, hA, hId₀⟩ := EnvState.abs_of_update hupd hB₁
        by_cases heq : B.absId = absId
        · rw [heq]; exact ⟨_, _, lookup?_set_self _ _ _⟩
        · obtain ⟨x, b, hb⟩ := hwf.abs_bound A hA
          exact ⟨x, b, by
            rw [lookup?_set_ne _ (mt backVar_inj.mp heq),
                bindValSymsOptEnv, HLLCEnv.lookup?_bindValSymsEnv_backVar,
                hId₂.trans (hId₁.trans hId₀)]
            exact hb⟩
      · exact ⟨_, _, lookup?_set_self _ _ _⟩
  | absEndSharedLoan _ hlook _ hupd =>
    refine rhoWF_stepTo_same_ρ hwf (fun σ hs => ?_) (fun _ => EnvState.abs_of_update hupd)
    rcases EnvState.containsSym_of_update hupd hs with hw | hΩ
    · exact EnvState.containsSym_of_lookup hlook hw
    · exact hΩ
  | absEndDupSharedBorrow hA hvals =>
    refine rhoWF_stepTo_same_ρ hwf (fun σ hs => ?_) (fun _ => abs_of_updateAbsVals)
    rcases EnvState.containsSym_updateAbsVals hs with ⟨w, hw, hws⟩ | hΩ; rotate_left; exact hΩ
    simp only [List.mem_append, List.mem_singleton] at hw
    rcases hw with (hp | rfl) | hsuf
    · exact .inr ⟨_, List.mem_of_find?_eq_some hA, List.any_eq_true.mpr ⟨w, by rw [hvals]; exact List.mem_append_left _ (List.mem_append_left _ hp), hws⟩⟩
    · simp [Val.containsSym] at hws
    · exact .inr ⟨_, List.mem_of_find?_eq_some hA, List.any_eq_true.mpr ⟨w, by rw [hvals]; exact List.mem_append_right _ hsuf, hws⟩⟩
  | @reborrowSharedBorrow S_l Ω₁ Ω₂ Ω_r h_loan ℓ₀ ℓ₁ v v_keep v_fresh splits absId regions hv?
      hloan hpart _ _ hupd hrew _ _ _ _ _ _ _ hrewSplits =>
    refine ⟨fun σ hnot => ?_, fun B hB => ?_,
      HLLCEnv.noTmpVars_set (HLLCEnv.noTmpVars_bindValSymsOptEnv v_fresh hv? hwf.no_tmp)
        (backVar_ne_tmpVar absId) _⟩
    · dsimp only [EnvState.stepTo]
      rw [lookup?_set_ne _ (symVar_ne_backVar σ absId)]
      by_cases hvf : σ ∈ v_fresh.allSyms
      · exact HLLCEnv.lookup?_bindValSymsEnv_of_mem_allSyms _ S_l.ρ hvf
      · obtain ⟨w, hw⟩ := hwf.sym_bound σ (fun hf => hnot fun hs => by
          rcases EnvState.containsSym_pushAbs hs with hAsym | hΩ_r
          · simp only [RegionAbs.containsSym, List.any_cons, List.any_nil, Bool.or_false,
              Val.containsSym, Bool.false_or] at hAsym
            exact hvf (Val.containsSym_iff_mem_allSyms.mp hAsym)
          · have hΩ₁ := rewriteBorrowShr_containsSym hrew
              (rewriteBorrowShrList_containsSym hrewSplits hΩ_r)
            rcases EnvState.containsSym_of_update hupd hΩ₁ with hkp | hΩ
            · exact hf (EnvState.containsSym_of_lookup hloan
                (sharedReborrowVal_containsSym_keep hpart hkp))
            · exact hf hΩ)
        exact HLLCEnv.lookup?_bindValSymsEnv_symVar_of_some v_fresh _ hw
    · dsimp only [EnvState.stepTo] at hB ⊢
      simp only [State.pushAbs, List.mem_append, List.mem_singleton] at hB
      rcases hB with hB | rfl
      · obtain ⟨B₂, hB₂, hId₂⟩ := rewriteBorrowShrList_abs hrewSplits hB
        obtain ⟨B₁, hB₁, hId₁⟩ := rewriteBorrowShr_abs hrew hB₂
        obtain ⟨A, hA, hId₀⟩ := EnvState.abs_of_update hupd hB₁
        by_cases heq : B.absId = absId
        · rw [heq]; exact ⟨_, _, lookup?_set_self _ _ _⟩
        · obtain ⟨x, b, hb⟩ := hwf.abs_bound A hA
          exact ⟨x, b, by
            rw [lookup?_set_ne _ (mt backVar_inj.mp heq),
                bindValSymsOptEnv, HLLCEnv.lookup?_bindValSymsEnv_backVar,
                hId₂.trans (hId₁.trans hId₀)]
            exact hb⟩
      · exact ⟨_, _, lookup?_set_self _ _ _⟩
  | absClearValue hA _ hvals =>
    refine rhoWF_stepTo_same_ρ hwf (fun σ hs => ?_) (fun _ => abs_of_updateAbsVals)
    rcases EnvState.containsSym_updateAbsVals hs with ⟨w, hw, hws⟩ | hΩ; rotate_left; exact hΩ
    refine .inr ⟨_, List.mem_of_find?_eq_some hA, List.any_eq_true.mpr ⟨w, ?_, hws⟩⟩
    rw [hvals]
    rcases List.mem_append.mp hw with hp | hsuf
    · exact List.mem_append_left _ (List.mem_append_left _ hp)
    · exact List.mem_append_right _ hsuf
  | absDeconstructPair hA hvals =>
    refine rhoWF_stepTo_same_ρ hwf (fun σ hs => ?_) (fun _ => abs_of_updateAbsVals)
    rcases EnvState.containsSym_updateAbsVals hs with ⟨w, hw, hws⟩ | hΩ; rotate_left; exact hΩ
    have hA_mem := List.mem_of_find?_eq_some hA
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with (hp | (rfl | rfl)) | hsuf
    · exact .inr ⟨_, hA_mem, List.any_eq_true.mpr ⟨w, by rw [hvals]; exact List.mem_append_left _ (List.mem_append_left _ hp), hws⟩⟩
    · exact .inr ⟨_, hA_mem, List.any_eq_true.mpr ⟨_, by rw [hvals]; exact List.mem_append_left _ (List.mem_append_right _ (List.mem_singleton_self _)), by simp [Val.containsSym, hws]⟩⟩
    · exact .inr ⟨_, hA_mem, List.any_eq_true.mpr ⟨_, by rw [hvals]; exact List.mem_append_left _ (List.mem_append_right _ (List.mem_singleton_self _)), by simp [Val.containsSym, hws]⟩⟩
    · exact .inr ⟨_, hA_mem, List.any_eq_true.mpr ⟨w, by rw [hvals]; exact List.mem_append_right _ hsuf, hws⟩⟩
  | absDeconstructSum hA hw_eq hvals =>
    refine rhoWF_stepTo_same_ρ hwf (fun σ hs => ?_) (fun _ => abs_of_updateAbsVals)
    rcases EnvState.containsSym_updateAbsVals hs with ⟨w, hw, hws⟩ | hΩ; rotate_left; exact hΩ
    have hA_mem := List.mem_of_find?_eq_some hA
    simp only [List.mem_append, List.mem_singleton] at hw
    rcases hw with (hp | rfl) | hsuf
    · exact .inr ⟨_, hA_mem, List.any_eq_true.mpr ⟨w, by rw [hvals]; exact List.mem_append_left _ (List.mem_append_left _ hp), hws⟩⟩
    · rcases hw_eq with rfl | rfl
      · exact .inr ⟨_, hA_mem, List.any_eq_true.mpr ⟨_, by rw [hvals]; exact List.mem_append_left _ (List.mem_append_right _ (List.mem_singleton_self _)), by simpa [Val.containsSym] using hws⟩⟩
      · exact .inr ⟨_, hA_mem, List.any_eq_true.mpr ⟨_, by rw [hvals]; exact List.mem_append_left _ (List.mem_append_right _ (List.mem_singleton_self _)), by simpa [Val.containsSym] using hws⟩⟩
    · exact .inr ⟨_, hA_mem, List.any_eq_true.mpr ⟨w, by rw [hvals]; exact List.mem_append_right _ hsuf, hws⟩⟩
  | anonValue _ hclear =>
    refine ⟨fun σ hnot => ?_, fun B hB => ?_, HLLCEnv.noTmpVars_setOpt hwf.no_tmp (anonVar_ne_tmpVar _) _⟩
    · dsimp only [EnvState.stepTo]
      rw [HLLCEnv.lookup?_setOpt_of_ne _ (anonVar_ne_symVar _ σ).symm]
      apply hwf.sym_bound σ; intro hf; apply hnot; intro hs
      rcases EnvState.containsSym_set hs with hw | hΩ
      · rw [val_containsSym_false_of_isAnonClearable hclear σ] at hw; cases hw
      · exact hf hΩ
    · obtain ⟨x, b, hb⟩ := hwf.abs_bound B hB
      exact ⟨x, b, by dsimp only [EnvState.stepTo]; rw [HLLCEnv.lookup?_setOpt_of_ne _ (anonVar_ne_backVar _ B.absId).symm]; exact hb⟩
  | @absPerm S_l A vals' hA hperm =>
    have hup := hwf.updateAbsVals_of_perm hA hperm
    refine ⟨fun σ hnot => ?_, fun B hB => ?_, HLLCEnv.noTmpVars_applyAbsPermHLLC hwf.no_tmp⟩
    · dsimp only [EnvState.permAbsVals, EnvState.stepTo, applyAbsPermHLLC]
      rw [lookup?_set_ne _ (symVar_ne_backVar σ A.absId)]
      exact hup.sym_bound σ hnot
    · obtain ⟨x, b, hb⟩ := hup.abs_bound B hB
      dsimp only [EnvState.permAbsVals, EnvState.stepTo, applyAbsPermHLLC]
      by_cases heq : B.absId = A.absId
      · rw [heq]; exact ⟨_, _, lookup?_set_self _ _ _⟩
      · exact ⟨x, b, by rw [lookup?_set_ne _ (mt backVar_inj.mp heq)]; simpa [EnvState.ρ_updateAbsVals] using hb⟩
  | substLoan =>
    refine rhoWF_stepTo_same_ρ hwf (fun _ => EnvState.containsSym_substLoan) (fun B hB => ?_)
    simp only [State.substLoan, List.mem_map] at hB
    rcases hB with ⟨A, hA, rfl⟩; exact ⟨A, hA, rfl⟩
  | botCongr _ hupd =>
    refine rhoWF_stepTo_same_ρ hwf (fun σ hs => ?_) (fun _ => EnvState.abs_of_update hupd)
    rcases EnvState.containsSym_of_update hupd hs with hw | hΩ
    · simp [Val.containsSym] at hw
    · exact hΩ
  | borrowCongr hv _ hupd =>
    refine rhoWF_stepTo_same_ρ hwf (fun σ hs => ?_) (fun _ => EnvState.abs_of_update hupd)
    rcases EnvState.containsSym_of_update hupd hs with hw | hΩ
    · rcases hv with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> simp [Val.containsSym] at hw
    · exact hΩ

/-- Value-in-state refinement lifted to bundled `EnvState`s (`[P2-1-1]`). -/
def ValStateRelEnv (v₀ : Val) (S₀ : EnvState) (v₁ : Val) (S₁ : EnvState) : Prop :=
  ∀ (x : Var) (hv₀? hv₁? : Option HLLC.Val),
    S₀ (.var x) = none → S₁ (.var x) = none →
    EvalVal S₀.Ω S₀.ρ v₀ hv₀? →
    EvalVal S₁.Ω S₁.ρ v₁ hv₁? →
    StateRelEnv
      (S₀.stepTo (S₀.Ω.set (.var x) v₀) (S₀.ρ.setOpt (progVar x) hv₀?))
      (S₁.stepTo (S₁.Ω.set (.var x) v₁) (S₁.ρ.setOpt (progVar x) hv₁?))

/-- Step-indexed state refinement on bundled `EnvState`s (`S₀ ≤_m S₁`), counting
`mergeAbs` steps in `m` and tracking `S₀.ρ ↦ S₁.ρ` in lockstep with `StateRelEnv`. -/
inductive StateRelMEnv : Nat → EnvState → EnvState → Prop where
  | refl (S : EnvState) :
      StateRelMEnv 0 S S
  | envEquiv {Ω : State} {ρ₀ ρ₁ : HLLCEnv}
      (hsym : ∀ σ, ¬ Ω.FreshSym σ → ∃ hv, ρ₀.lookup? (symVar σ) = some hv ∧ ρ₁.lookup? (symVar σ) = some hv)
      (habs : ∀ A ∈ Ω.abs, ∃ x₀ b₀ x₁ b₁,
        ρ₀.lookup? (backVar A.absId) = some (.lam x₀ b₀) ∧
        ρ₁.lookup? (backVar A.absId) = some (.lam x₁ b₁) ∧
        ClosureEquiv (.lam x₀ b₀) (.lam x₁ b₁))
      (hlive : ∀ id w, Ω id = some w → w.isBot = Bool.false →
        ∃ hv₀ hv₁, ρ₀.lookup? (identToHLLC id) = some hv₀ ∧
          ρ₁.lookup? (identToHLLC id) = some hv₁ ∧ ValLiveAgree w hv₀ hv₁)
      (htmp : ∀ idx, ρ₀.lookup? (tmpVar idx) = ρ₁.lookup? (tmpVar idx)) :
      StateRelMEnv 0 { Ω := Ω, ρ := ρ₀ } { Ω := Ω, ρ := ρ₁ }
  | trans {m₁ m₂ : Nat} {S₀ S₁ S₂ : EnvState}
      (h₀₁ : StateRelMEnv m₁ S₀ S₁)
      (h₁₂ : StateRelMEnv m₂ S₁ S₂) :
      StateRelMEnv (m₁ + m₂) S₀ S₂
  | toSymbolic {S_l : EnvState} {Ω_r : State} {h : Hole} {v : Val} {σ : SymId} {τ : Ty}
      {hv : HLLC.Val}
      (hlook : S_l.lookup h = some v)
      (hplain : v.isPlainVal = Bool.true)
      (hfresh : S_l.FreshSym σ)
      (hupd : S_l.Ω.update h (.sym σ τ) = some Ω_r)
      (heval : EvalVal S_l.Ω S_l.ρ v (some hv))
      (hsize : v.sizeof = τ.sizeof := by rfl)
      (hty : v.ty = τ := by first | rfl | assumption)
      (huniq : h.UniqueAbsIn S_l.Ω := by first | trivial | decide) :
      StateRelMEnv 0 S_l
        (S_l.stepTo Ω_r (S_l.ρ.set (symVar σ) hv))
  | moveValue {S_l : EnvState} {Ω₁ : State} {h : Hole} {v : Val} {u : Unnamed} {τ : Ty}
      {hv? : Option HLLC.Val} {ρ' : HLLCEnv}
      (hlook : S_l.lookup h = some v)
      (hnoOuterLoan : v.hasOuterLoan = Bool.false)
      (hnotInBor : h.insideBorrowedValue = Bool.false)
      (hnotInAbs : h.insideAbs = Bool.false)
      (hupd : S_l.Ω.update h (.bot τ) = some Ω₁)
      (hfresh : Ω₁ (.unnamed u) = none)
      (heval : EvalHoleOrVal S_l.Ω S_l.ρ h v hv?)
      (href : RefreshHoleRootEnv (Ω₁.set (.unnamed u) v) h (S_l.ρ.setOpt (anonVar u) hv?) ρ')
      (hsize : v.sizeof = τ.sizeof := by rfl)
      (hnotBot : v.isBot = Bool.false := by decide)
      (hty : EqUpToRegions (stateValTy S_l.Ω v) τ := by first | exact .refl _ | decide | assumption) :
      StateRelMEnv 0 S_l (S_l.stepTo (Ω₁.set (.unnamed u) v) ρ')
  | toAbs {S_l : EnvState} {u : Unnamed} {v : Val} {As : List RegionAbs}
      {e_src : HLLC.Expr} {ρ_out : HLLCEnv}
      (hlook : S_l (.unnamed u) = some v)
      (hsrc : ToAbsSourceExpr S_l.Ω S_l.ρ u v e_src)
      (htoAbs : ToAbsEnv e_src v As (S_l.ρ.erase (anonVar u)) 0 ρ_out)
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
      {hv? : Option HLLC.Val} {ρ' : HLLCEnv}
      (hlook : S_l.lookup h = some v)
      (hfreshLoan : S_l.FreshLoan ℓ)
      (hupd : S_l.Ω.update h (.loanMut ℓ τ) = some Ω₁)
      (hfreshAnon : Ω₁ (.unnamed u) = none)
      (heval : EvalHoleOrVal S_l.Ω S_l.ρ h v hv?)
      (href : RefreshHoleRootEnv (Ω₁.set (.unnamed u) (.borrowMut ℓ v)) h
        (initFreshMutLoanRootEnv h v τ (S_l.ρ.setOpt (anonVar u) hv?)) ρ')
      (hsize : v.sizeof = τ.sizeof := by rfl)
      (hnotInShr : h.insideSharedValue = Bool.false := by decide)
      (hnotInAbs : h.insideAbs = Bool.false := by decide)
      (hty : EqUpToRegions (stateValTy S_l.Ω v) τ := by first | exact .refl _ | decide | assumption) :
      StateRelMEnv 0 S_l (S_l.stepTo (Ω₁.set (.unnamed u) (.borrowMut ℓ v)) ρ')
  | freshSharedLoan {S_l : EnvState} {Ω_r : State} {h : Hole} {v : Val} {ℓ : Loan}
      (hlook : S_l.lookup h = some v)
      (hfreshLoan : S_l.FreshLoan ℓ)
      (hupd : S_l.Ω.update h (.loanShr ℓ v) = some Ω_r)
      (hnotLoanShr : ∀ ℓ₀ w, v ≠ .loanShr ℓ₀ w := by rintro _ _ ⟨⟩)
      (huniq : h.UniqueAbsIn S_l.Ω := by first | trivial | decide)
      (hnotStepShr : ∀ h', h ≠ .step h' .loanShr := by rintro _ ⟨⟩)
      (hcan : v.canTakeImmBor = Bool.true := by decide) :
      StateRelMEnv 0 S_l (S_l.stepTo Ω_r S_l.ρ)
  | reborrowMutBorrow {S_l : EnvState} {Ω₁ : State} {h : Hole} {ℓ₀ ℓ₁ : Loan} {v : Val} {τ : Ty} {u : Unnamed}
      {hv? : Option HLLC.Val}
      (hlook : S_l.lookup h = some (.borrowMut ℓ₀ v))
      (hfreshLoan : S_l.FreshLoan ℓ₁)
      (hupd : S_l.Ω.update h (.borrowMut ℓ₁ v) = some Ω₁)
      (hfreshAnon : Ω₁ (.unnamed u) = none)
      (heval : EvalHoleOrVal S_l.Ω S_l.ρ h v hv?)
      (hsize : v.sizeof = τ.sizeof := by rfl)
      (huniq : h.UniqueAbsIn S_l.Ω := by first | trivial | decide)
      (hty : EqUpToRegions (stateValTy S_l.Ω v) τ := by first | exact .refl _ | decide | assumption) :
      StateRelMEnv 0 S_l
        (S_l.stepTo (Ω₁.set (.unnamed u) (.borrowMut ℓ₀ (.loanMut ℓ₁ τ)))
          (S_l.ρ.setOpt (anonVar u) hv?))
  | freshSharedBorrow {S_l : EnvState} {h : Hole} {ℓ : Loan} {v : Val} {u : Unnamed} {τ : Ty}
      {hv? : Option HLLC.Val}
      (hlook : S_l.lookup h = some (.loanShr ℓ v))
      (hfreshAnon : S_l (.unnamed u) = none)
      (heval : EvalHoleOrVal S_l.Ω S_l.ρ h v hv?)
      (hty : EqUpToRegions v.ty τ := by first | exact .refl _ | decide | assumption) :
      StateRelMEnv 0 S_l
        (S_l.stepTo (S_l.Ω.set (.unnamed u) (.borrowShr ℓ τ))
          (S_l.ρ.setOpt (anonVar u) hv?))
  | reborrowSharedLoan {S_l : EnvState} {Ω₁ Ω₂ Ω₃ : State} {h_loan : Hole} {ℓ₀ ℓ₁ : Loan} {v v_keep v_fresh : Val}
      {splits : List (Loan × Loan)}
      {absId : AbsId} {regions : List RegionVar} {hv? : Option HLLC.Val}
      (hlook : S_l.lookup h_loan = some (.loanShr ℓ₀ v))
      (hpart : SharedReborrowVal S_l.Ω v v_keep v_fresh splits)
      (hfreshLoan : S_l.FreshLoan ℓ₁)
      (hfreshAbs : S_l.FreshAbsId absId)
      (hupd : S_l.Ω.update h_loan (.loanShr ℓ₁ v_fresh) = some Ω₁)
      (hnoLoanShr : ¬ Ω₁.containsLoanShr ℓ₀)
      (hrew : RewriteBorrowShrRes ℓ₀ ℓ₁ Ω₁ Ω₂)
      (heval : EvalHoleOrVal S_l.Ω S_l.ρ h_loan v hv?)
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
          (Ω₃.pushAbs { absId := absId, regions := regions, vals := [.borrowShr ℓ₁ v_fresh.ty, .loanShr ℓ₀ v_keep] })
          ((bindValSymsOptEnv v_fresh hv? S_l.ρ).set
            (backVar absId) (.lam (tmpVar 0) (.val (.lit .unit)))))
  | absEndSharedLoan {S_l : EnvState} {Ω_r : State} {h : Hole} {ℓ : Loan} {v : Val}
      (hinAbs : h.insideAbs = Bool.true)
      (hlook : S_l.lookup h = some (.loanShr ℓ v))
      (hnoBor : ¬ S_l.Ω.containsBorrowShrRes ℓ)
      (hupd : S_l.Ω.update h v = some Ω_r)
      (hfreshLoan : Ω_r.FreshLoan ℓ)
      (huniq : h.UniqueAbsIn S_l.Ω := by first | trivial | decide) :
      StateRelMEnv 0 S_l (S_l.stepTo Ω_r S_l.ρ)
  | absEndDupSharedBorrow {S_l : EnvState} {A : RegionAbs} {ℓ : Loan} {τ₁ τ₂ : Ty} {pre suf : List Val}
      (hA : S_l.findAbs? A.absId = some A)
      (hvals : A.vals = pre ++ [.borrowShr ℓ τ₁, .borrowShr ℓ τ₂] ++ suf)
      (hloan : ∃ h_loan v_loan, S_l.lookup h_loan = some (.loanShr ℓ v_loan))
      (huniq : S_l.UniqueAbsAt A.absId := by first | trivial | decide) :
      StateRelMEnv 0 S_l (S_l.stepTo (S_l.Ω.updateAbsVals A.absId (pre ++ [.borrowShr ℓ τ₁] ++ suf)) S_l.ρ)
  | reborrowSharedBorrow {S_l : EnvState} {Ω₁ Ω₂ Ω_r : State} {h_loan : Hole} {ℓ₀ ℓ₁ : Loan} {v v_keep v_fresh : Val}
      {splits : List (Loan × Loan)}
      {absId : AbsId} {regions : List RegionVar} {hv? : Option HLLC.Val}
      (hloan : S_l.lookup h_loan = some (.loanShr ℓ₀ v))
      (hpart : SharedReborrowVal S_l.Ω v v_keep v_fresh splits)
      (hfreshLoan : S_l.FreshLoan ℓ₁)
      (hfreshAbs : S_l.FreshAbsId absId)
      (hupd : S_l.Ω.update h_loan (.loanShr ℓ₀ v_keep) = some Ω₁)
      (hrew : RewriteBorrowShr ℓ₀ ℓ₁ Ω₁ Ω₂)
      (heval : EvalHoleOrVal S_l.Ω S_l.ρ h_loan v hv?)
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
          (Ω_r.pushAbs { absId := absId, regions := regions, vals := [.borrowShr ℓ₀ v_keep.ty, .loanShr ℓ₁ v_fresh] })
          ((bindValSymsOptEnv v_fresh hv? S_l.ρ).set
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
  | anonValue {S_l : EnvState} {u : Unnamed} {v : Val} {hv? : Option HLLC.Val}
      (hfreshAnon : S_l (.unnamed u) = none)
      (hclear : v.isAnonClearable = Bool.true)
      (heval : EvalValDefault S_l.Ω S_l.ρ v hv?) :
      StateRelMEnv 0 S_l
        (S_l.stepTo (S_l.Ω.set (.unnamed u) v) (S_l.ρ.setOpt (anonVar u) hv?))
  | absPerm {S_l : EnvState} {A : RegionAbs} {vals' : List Val}
      (hA : S_l.findAbs? A.absId = some A)
      (hperm : A.vals.Perm vals')
      (huniq : S_l.UniqueAbsAt A.absId := by first | trivial | decide) :
      StateRelMEnv 0 S_l (S_l.permAbsVals A vals')
  | substLoan {S_l : EnvState} {ℓ_new ℓ_old : Loan}
      (hfresh : S_l.FreshLoan ℓ_new)
      (hvalid : S_l.ValidSubstLoan ℓ_old) :
      StateRelMEnv 0 S_l (S_l.stepTo (S_l.Ω.substLoan ℓ_new ℓ_old) S_l.ρ)
  | botCongr {S_l : EnvState} {Ω_r : State} {h : Hole} {τ₁ τ₂ : Ty}
      (hlook : S_l.lookup h = some (.bot τ₁))
      (hupd : S_l.Ω.update h (.bot τ₂) = some Ω_r)
      (hty : EqUpToRegions τ₁ τ₂ := by first | exact .refl _ | decide | assumption)
      (huniq : h.UniqueAbsIn S_l.Ω := by first | trivial | decide) :
      StateRelMEnv 0 S_l (S_l.stepTo Ω_r S_l.ρ)
  | borrowCongr {S_l : EnvState} {Ω_r : State} {h : Hole} {ℓ : Loan} {τ₁ τ₂ : Ty} {v₁ v₂ : Val}
      (hv : (v₁ = .borrowShr ℓ τ₁ ∧ v₂ = .borrowShr ℓ τ₂) ∨
            (v₁ = .borrowRes ℓ τ₁ ∧ v₂ = .borrowRes ℓ τ₂))
      (hlook : S_l.lookup h = some v₁)
      (hupd : S_l.Ω.update h v₂ = some Ω_r)
      (hty : EqUpToRegions τ₁ τ₂ := by first | exact .refl _ | decide | assumption)
      (huniq : h.UniqueAbsIn S_l.Ω := by first | trivial | decide) :
      StateRelMEnv 0 S_l (S_l.stepTo Ω_r S_l.ρ)

theorem StateRelMEnv.to_stateRelEnv {m : Nat} {S₀ S₁ : EnvState}
    (h : StateRelMEnv m S₀ S₁) : StateRelEnv S₀ S₁ := by
  induction h with
  | refl S => exact .refl S
  | envEquiv hsym habs hlive htmp => exact .envEquiv hsym habs hlive htmp
  | trans _ _ ih₁ ih₂ => exact .trans ih₁ ih₂
  | toSymbolic hlook hplain hfresh hupd heval hsize hty huniq =>
    exact .toSymbolic hlook hplain hfresh hupd heval hsize hty huniq
  | moveValue hlook hnoOuter hnotInBor hnotInAbs hupd hfresh heval href hsize hnotBot hty =>
    exact .moveValue hlook hnoOuter hnotInBor hnotInAbs hupd hfresh heval href hsize hnotBot hty
  | toAbs hlook hsrc htoAbs hnodup hfresh => exact .toAbs hlook hsrc htoAbs hnodup hfresh
  | mergeAbs hA₀ hA₁ hne hmerge huniq₀ huniq₁ hfreshAbs hnoDupShr hnoDupMut =>
    exact .mergeAbs hA₀ hA₁ hne hmerge huniq₀ huniq₁ hfreshAbs hnoDupShr hnoDupMut
  | clearAbs hA hempty huniq => exact .clearAbs hA hempty huniq
  | freshMutLoan hlook hfreshLoan hupd hfreshAnon heval href hsize hnotInShr hnotInAbs hty =>
    exact .freshMutLoan hlook hfreshLoan hupd hfreshAnon heval href hsize hnotInShr hnotInAbs hty
  | freshSharedLoan hlook hfreshLoan hupd hnotLoanShr huniq hnotStepShr hcan =>
    exact .freshSharedLoan hlook hfreshLoan hupd hnotLoanShr huniq hnotStepShr hcan
  | reborrowMutBorrow hlook hfreshLoan hupd hfreshAnon heval hsize huniq hty =>
    exact .reborrowMutBorrow hlook hfreshLoan hupd hfreshAnon heval hsize huniq hty
  | freshSharedBorrow hlook hfreshAnon heval hty => exact .freshSharedBorrow hlook hfreshAnon heval hty
  | reborrowSharedLoan hlook hpart hfreshLoan hfreshAbs hupd hnoLoanShr hrew heval hnoMut hnodupInner huniqInner huniq hfreshSplits hneSplits hnodupSplits hrewSplits =>
    exact .reborrowSharedLoan hlook hpart hfreshLoan hfreshAbs hupd hnoLoanShr hrew heval hnoMut hnodupInner huniqInner huniq hfreshSplits hneSplits hnodupSplits hrewSplits
  | absEndSharedLoan hinAbs hlook hnoBor hupd hfreshLoan huniq =>
    exact .absEndSharedLoan hinAbs hlook hnoBor hupd hfreshLoan huniq
  | absEndDupSharedBorrow hA hvals hloan huniq => exact .absEndDupSharedBorrow hA hvals hloan huniq
  | reborrowSharedBorrow hloan hpart hfreshLoan hfreshAbs hupd hrew heval hnodupInner huniqInner huniq hfreshSplits hneSplits hnodupSplits hrewSplits =>
    exact .reborrowSharedBorrow hloan hpart hfreshLoan hfreshAbs hupd hrew heval hnodupInner huniqInner huniq hfreshSplits hneSplits hnodupSplits hrewSplits
  | absClearValue hA hplain hvals huniq => exact .absClearValue hA hplain hvals huniq
  | absDeconstructPair hA hvals hplain₀ hplain₁ huniq =>
    exact .absDeconstructPair hA hvals hplain₀ hplain₁ huniq
  | absDeconstructSum hA hw hvals hplain huniq => exact .absDeconstructSum hA hw hvals hplain huniq
  | anonValue hfreshAnon hclear heval => exact .anonValue hfreshAnon hclear heval
  | absPerm hA hperm huniq => exact .absPerm hA hperm huniq
  | substLoan hfresh hvalid => exact .substLoan hfresh hvalid
  | botCongr hlook hupd hty huniq => exact .botCongr hlook hupd hty huniq
  | borrowCongr hv hlook hupd hty huniq => exact .borrowCongr hv hlook hupd hty huniq

theorem StateRelEnv.to_stateRelMEnv {S₀ S₁ : EnvState}
    (h : StateRelEnv S₀ S₁) : ∃ m, StateRelMEnv m S₀ S₁ := by
  induction h with
  | refl S => exact ⟨0, .refl S⟩
  | envEquiv hsym habs hlive htmp => exact ⟨0, .envEquiv hsym habs hlive htmp⟩
  | trans _ _ ih₁ ih₂ =>
    obtain ⟨m₁, h₁⟩ := ih₁; obtain ⟨m₂, h₂⟩ := ih₂
    exact ⟨m₁ + m₂, .trans h₁ h₂⟩
  | toSymbolic hlook hplain hfresh hupd heval hsize hty huniq =>
    exact ⟨0, .toSymbolic hlook hplain hfresh hupd heval hsize hty huniq⟩
  | moveValue hlook hnoOuter hnotInBor hnotInAbs hupd hfresh heval href hsize hnotBot hty =>
    exact ⟨0, .moveValue hlook hnoOuter hnotInBor hnotInAbs hupd hfresh heval href hsize hnotBot hty⟩
  | toAbs hlook hsrc htoAbs hnodup hfresh => exact ⟨0, .toAbs hlook hsrc htoAbs hnodup hfresh⟩
  | mergeAbs hA₀ hA₁ hne hmerge huniq₀ huniq₁ hfreshAbs hnoDupShr hnoDupMut =>
    exact ⟨1, .mergeAbs hA₀ hA₁ hne hmerge huniq₀ huniq₁ hfreshAbs hnoDupShr hnoDupMut⟩
  | clearAbs hA hempty huniq => exact ⟨0, .clearAbs hA hempty huniq⟩
  | freshMutLoan hlook hfreshLoan hupd hfreshAnon heval href hsize hnotInShr hnotInAbs hty =>
    exact ⟨0, .freshMutLoan hlook hfreshLoan hupd hfreshAnon heval href hsize hnotInShr hnotInAbs hty⟩
  | freshSharedLoan hlook hfreshLoan hupd hnotLoanShr huniq hnotStepShr hcan =>
    exact ⟨0, .freshSharedLoan hlook hfreshLoan hupd hnotLoanShr huniq hnotStepShr hcan⟩
  | reborrowMutBorrow hlook hfreshLoan hupd hfreshAnon heval hsize huniq hty =>
    exact ⟨0, .reborrowMutBorrow hlook hfreshLoan hupd hfreshAnon heval hsize huniq hty⟩
  | freshSharedBorrow hlook hfreshAnon heval hty => exact ⟨0, .freshSharedBorrow hlook hfreshAnon heval hty⟩
  | reborrowSharedLoan hlook hpart hfreshLoan hfreshAbs hupd hnoLoanShr hrew heval hnoMut hnodupInner huniqInner huniq hfreshSplits hneSplits hnodupSplits hrewSplits =>
    exact ⟨0, .reborrowSharedLoan hlook hpart hfreshLoan hfreshAbs hupd hnoLoanShr hrew heval hnoMut hnodupInner huniqInner huniq hfreshSplits hneSplits hnodupSplits hrewSplits⟩
  | absEndSharedLoan hinAbs hlook hnoBor hupd hfreshLoan huniq =>
    exact ⟨0, .absEndSharedLoan hinAbs hlook hnoBor hupd hfreshLoan huniq⟩
  | absEndDupSharedBorrow hA hvals hloan huniq => exact ⟨0, .absEndDupSharedBorrow hA hvals hloan huniq⟩
  | reborrowSharedBorrow hloan hpart hfreshLoan hfreshAbs hupd hrew heval hnodupInner huniqInner huniq hfreshSplits hneSplits hnodupSplits hrewSplits =>
    exact ⟨0, .reborrowSharedBorrow hloan hpart hfreshLoan hfreshAbs hupd hrew heval hnodupInner huniqInner huniq hfreshSplits hneSplits hnodupSplits hrewSplits⟩
  | absClearValue hA hplain hvals huniq => exact ⟨0, .absClearValue hA hplain hvals huniq⟩
  | absDeconstructPair hA hvals hplain₀ hplain₁ huniq =>
    exact ⟨0, .absDeconstructPair hA hvals hplain₀ hplain₁ huniq⟩
  | absDeconstructSum hA hw hvals hplain huniq => exact ⟨0, .absDeconstructSum hA hw hvals hplain huniq⟩
  | anonValue hfreshAnon hclear heval => exact ⟨0, .anonValue hfreshAnon hclear heval⟩
  | absPerm hA hperm huniq => exact ⟨0, .absPerm hA hperm huniq⟩
  | substLoan hfresh hvalid => exact ⟨0, .substLoan hfresh hvalid⟩
  | botCongr hlook hupd hty huniq => exact ⟨0, .botCongr hlook hupd hty huniq⟩
  | borrowCongr hv hlook hupd hty huniq => exact ⟨0, .borrowCongr hv hlook hupd hty huniq⟩

theorem Hole.rootIdent?_ne_of_lookup_some {Ω : State} {h : Hole} {v : Val} {id₀ id₁ : Ident}
    (hlook : Ω.lookup h = some v) (hroot : h.rootIdent? = some id₀) (hnone : Ω id₁ = none) :
    id₀ ≠ id₁ := by
  induction h generalizing v with
  | id x =>
    cases hroot
    rintro rfl
    change Ω.get? id₀ = some v at hlook
    change Ω.get? id₀ = none at hnone
    rw [hnone] at hlook
    cases hlook
  | abs _ _ => cases hroot
  | step h' δ ih =>
    cases hw : Ω.lookup h' with
    | none => cases δ <;> simp [State.lookup, hw] at hlook
    | some w => exact ih hw hroot

theorem RefreshHoleRootEnv.lookup?_of_ne_root {Ω_upd : State} {h : Hole} {ρ ρ' : HLLCEnv}
    {id₁ : Ident} (href : RefreshHoleRootEnv Ω_upd h ρ ρ')
    (hne : ∀ id₀, h.rootIdent? = some id₀ → id₀ ≠ id₁) :
    ρ'.lookup? (identToHLLC id₁) = ρ.lookup? (identToHLLC id₁) := by
  cases href with
  | noneRoot _ => rfl
  | someRoot hroot href_id =>
    have hne' : identToHLLC id₁ ≠ identToHLLC _ := mt identToHLLC_inj.mp (Ne.symm (hne _ hroot))
    cases href_id with
    | active _ _ _ => exact HLLCEnv.lookup?_setOpt_of_ne ρ hne' _
    | inactive _ => rfl

namespace StateRelEnv

theorem le_reborrow_mutBorrow_abs {S_l S₁ : EnvState} {h : Hole} {ℓ₀ ℓ₁ : Loan}
    {v : Val} {τ : Ty} {u : Unnamed} {absId : AbsId} {regions : List RegionVar}
    {hv : HLLC.Val}
    (hlook : S_l.lookup h = some (.borrowMut ℓ₀ v))
    (hfreshLoan : S_l.FreshLoan ℓ₁)
    (hupd : S_l.update h (.borrowMut ℓ₁ v) = some S₁)
    (hfreshAnon : S₁ (.unnamed u) = none)
    (hfreshAbs : S₁.FreshAbsId absId)
    (heval : EvalHoleOrVal S_l.Ω S_l.ρ h v (some hv))
    (hsize : v.sizeof = τ.sizeof := by rfl)
    (huniq : h.UniqueAbsIn S_l.Ω := by first | trivial | decide)
    (hty : EqUpToRegions (stateValTy S_l.Ω v) τ := by first | exact .refl _ | decide | assumption) :
    ∃ ρ',
      StateRelEnv S_l
        { Ω := S₁.Ω.pushAbs { absId := absId, regions := regions, vals := [.borrowMut ℓ₀ (.ignored τ), .loanMut ℓ₁ τ] }
          ρ := ρ' } := by
  let S_mid := S_l.stepTo (S₁.Ω.set (.unnamed u) (.borrowMut ℓ₀ (.loanMut ℓ₁ τ)))
    (S_l.ρ.set (anonVar u) hv)
  have hstep₁ : StateRelEnv S_l S_mid :=
    StateRelEnv.reborrowMutBorrow hlook hfreshLoan (EnvState.update_Ω_eq hupd) hfreshAnon heval hsize huniq hty
  have hsrc : ToAbsSourceExpr S_mid.Ω S_mid.ρ u (.borrowMut ℓ₀ (.loanMut ℓ₁ τ)) (.val hv) :=
    .bound (lookup?_set_self _ _ _)
  have htoAbs : ToAbsEnv (.val hv)
      (.borrowMut ℓ₀ (.loanMut ℓ₁ τ))
      [{ absId := absId, regions := regions, vals := [.borrowMut ℓ₀ (.ignored τ), .loanMut ℓ₁ τ] }]
      (S_mid.ρ.erase (anonVar u)) 0 _ :=
    ToAbsEnv.mutBorrow absId regions rfl (ToAbs.mutLoan (absId + 1) regions ℓ₁ τ) (by simp) rfl
  have hstep₂ :=
    StateRelEnv.toAbs (S_l := S_mid)
      (u := u) (State.set_self S₁.Ω (.unnamed u) _) hsrc htoAbs htoAbs.nodup_absId
      (by intro A hA; simp at hA; subst hA; exact hfreshAbs.set (.unnamed u) _)
  dsimp only [S_mid, EnvState.stepTo] at hstep₂
  rw [State.erase_set_of_none hfreshAnon] at hstep₂
  exact ⟨_, StateRelEnv.trans hstep₁ hstep₂⟩

theorem le_reborrow_mutLoan_abs {S_l S₁ : EnvState} {h : Hole} {ℓ₀ ℓ₁ : Loan}
    {τ : Ty} {u : Unnamed} {absId : AbsId} {regions : List RegionVar} {ρ_ref : HLLCEnv}
    (hlook : S_l.lookup h = some (.loanMut ℓ₀ τ))
    (hfreshLoan : S_l.FreshLoan ℓ₁)
    (hupd : S_l.update h (.loanMut ℓ₁ τ) = some S₁)
    (hfreshAnon : S₁ (.unnamed u) = none)
    (hfreshAbs : S₁.FreshAbsId absId)
    (href : RefreshHoleRootEnv (S₁.Ω.set (.unnamed u) (.borrowMut ℓ₁ (.loanMut ℓ₀ τ))) h
      (initFreshMutLoanRootEnv h (.loanMut ℓ₀ τ) τ (S_l.ρ.set (anonVar u) (defaultHLLCVal τ))) ρ_ref)
    (hnotInShr : h.insideSharedValue = Bool.false := by decide)
    (hnotInAbs : h.insideAbs = Bool.false := by decide) :
    ∃ ρ',
      StateRelEnv S_l
        { Ω := S₁.Ω.pushAbs { absId := absId, regions := regions, vals := [.borrowMut ℓ₁ (.ignored τ), .loanMut ℓ₀ τ] }
          ρ := ρ' } := by
  let S_mid := S_l.stepTo (S₁.Ω.set (.unnamed u) (.borrowMut ℓ₁ (.loanMut ℓ₀ τ))) ρ_ref
  have hlook_Ω : S_l.Ω.lookup h = some (.loanMut ℓ₀ τ) := hlook
  have heval : EvalHoleOrVal S_l.Ω S_l.ρ h (.loanMut ℓ₀ τ) (some (defaultHLLCVal τ)) :=
    .noneHole (by simp [holeToExprStateHLLC, hlook_Ω, Val.stripLoans]) (.loanMut ℓ₀ τ)
  have hstep₁ : StateRelEnv S_l S_mid :=
    StateRelEnv.freshMutLoan hlook hfreshLoan (EnvState.update_Ω_eq hupd) hfreshAnon heval href rfl hnotInShr hnotInAbs
      (eqUpToRegions_stateValTy_of_hasNoBorrowsOrBot S_l.Ω rfl rfl)
  have hnone_l : S_l.Ω (.unnamed u) = none :=
    (State.update_eq_none_iff hlook (EnvState.update_Ω_eq hupd) (.unnamed u)).mp hfreshAnon
  have hinit_eq : initFreshMutLoanRootEnv h (.loanMut ℓ₀ τ) τ (S_l.ρ.set (anonVar u) (defaultHLLCVal τ)) =
      S_l.ρ.set (anonVar u) (defaultHLLCVal τ) := by
    cases h <;> rfl
  have hlook_u : S_mid.ρ.lookup? (anonVar u) = some (defaultHLLCVal τ) := by
    change ρ_ref.lookup? (identToHLLC (.unnamed u)) = some (defaultHLLCVal τ)
    rw [href.lookup?_of_ne_root (fun _ hroot => Hole.rootIdent?_ne_of_lookup_some hlook_Ω hroot hnone_l), hinit_eq]
    exact lookup?_set_self _ _ _
  have hsrc : ToAbsSourceExpr S_mid.Ω S_mid.ρ u (.borrowMut ℓ₁ (.loanMut ℓ₀ τ)) (.val (defaultHLLCVal τ)) :=
    .bound hlook_u
  have htoAbs : ToAbsEnv (.val (defaultHLLCVal τ))
      (.borrowMut ℓ₁ (.loanMut ℓ₀ τ))
      [{ absId := absId, regions := regions, vals := [.borrowMut ℓ₁ (.ignored τ), .loanMut ℓ₀ τ] }]
      (S_mid.ρ.erase (anonVar u)) 0 _ :=
    ToAbsEnv.mutBorrow absId regions rfl (ToAbs.mutLoan (absId + 1) regions ℓ₀ τ) (by simp) rfl
  have hstep₂ :=
    StateRelEnv.toAbs (S_l := S_mid)
      (u := u) (State.set_self S₁.Ω (.unnamed u) _) hsrc htoAbs htoAbs.nodup_absId
      (by intro A hA; simp at hA; subst hA; exact hfreshAbs.set (.unnamed u) _)
  dsimp only [S_mid, EnvState.stepTo] at hstep₂
  rw [State.erase_set_of_none hfreshAnon] at hstep₂
  exact ⟨_, StateRelEnv.trans hstep₁ hstep₂⟩

theorem le_fresh_mutLoan_abs {S_l S₁ : EnvState} {h : Hole} {v : Val} {ℓ : Loan}
    {τ : Ty} {u : Unnamed} {absId : AbsId} {regions : List RegionVar}
    {hv : HLLC.Val} {ρ_ref : HLLCEnv}
    (hlook : S_l.lookup h = some v)
    (hnoLoansBorrows : v.hasNoLoansOrBorrows = Bool.true)
    (hnoBorBot : v.hasNoBorrowsOrBot = Bool.true)
    (hfreshLoan : S_l.FreshLoan ℓ)
    (hupd : S_l.update h (.loanMut ℓ τ) = some S₁)
    (hfreshAnon : S₁ (.unnamed u) = none)
    (hfreshAbs : S₁.FreshAbsId absId)
    (heval : EvalHoleOrVal S_l.Ω S_l.ρ h v (some hv))
    (href : RefreshHoleRootEnv (S₁.Ω.set (.unnamed u) (.borrowMut ℓ v)) h
      (initFreshMutLoanRootEnv h v τ (S_l.ρ.set (anonVar u) hv)) ρ_ref)
    (hsize : v.sizeof = τ.sizeof := by rfl)
    (hty : v.ty = τ := by first | rfl | assumption)
    (hnotInShr : h.insideSharedValue = Bool.false := by decide)
    (hnotInAbs : h.insideAbs = Bool.false := by decide) :
    ∃ ρ',
      StateRelEnv S_l
        { Ω := S₁.Ω.pushAbs { absId := absId, regions := regions, vals := [.borrowMut ℓ (.ignored τ)] }
          ρ := ρ' } := by
  let S_mid := S_l.stepTo (S₁.Ω.set (.unnamed u) (.borrowMut ℓ v)) ρ_ref
  have hlook_Ω : S_l.Ω.lookup h = some v := hlook
  have hstep₁ : StateRelEnv S_l S_mid :=
    StateRelEnv.freshMutLoan hlook hfreshLoan (EnvState.update_Ω_eq hupd) hfreshAnon heval href hsize hnotInShr hnotInAbs
      (eqUpToRegions_stateValTy_of_hasNoBorrowsOrBot S_l.Ω hnoBorBot hty)
  have hnone_l : S_l.Ω (.unnamed u) = none :=
    (State.update_eq_none_iff hlook (EnvState.update_Ω_eq hupd) (.unnamed u)).mp hfreshAnon
  have hnotBot : v.isBot = Bool.false := by
    cases v <;> simp_all [Val.hasNoBorrowsOrBot, Val.isBot]
  have hinit_eq : initFreshMutLoanRootEnv h v τ (S_l.ρ.set (anonVar u) hv) =
      S_l.ρ.set (anonVar u) hv := by
    cases h <;> simp [initFreshMutLoanRootEnv, hnotBot]
  have hlook_u : S_mid.ρ.lookup? (anonVar u) = some hv := by
    change ρ_ref.lookup? (identToHLLC (.unnamed u)) = some hv
    rw [href.lookup?_of_ne_root (fun _ hroot => Hole.rootIdent?_ne_of_lookup_some hlook_Ω hroot hnone_l), hinit_eq]
    exact lookup?_set_self _ _ _
  have hsrc : ToAbsSourceExpr S_mid.Ω S_mid.ρ u (.borrowMut ℓ v) (.val hv) :=
    .bound hlook_u
  have htoAbs : ToAbsEnv (.val hv)
      (.borrowMut ℓ v)
      [{ absId := absId, regions := regions, vals := [.borrowMut ℓ (.ignored τ)] }]
      (S_mid.ρ.erase (anonVar u)) 0 _ :=
    ToAbsEnv.mutBorrow absId regions hnoBorBot (ToAbs.empty hnoLoansBorrows) (by simp) hsize hty
  have hstep₂ :=
    StateRelEnv.toAbs (S_l := S_mid)
      (u := u) (State.set_self S₁.Ω (.unnamed u) _) hsrc htoAbs htoAbs.nodup_absId
      (by intro A hA; simp at hA; subst hA; exact hfreshAbs.set (.unnamed u) _)
  dsimp only [S_mid, EnvState.stepTo] at hstep₂
  rw [State.erase_set_of_none hfreshAnon] at hstep₂
  exact ⟨_, StateRelEnv.trans hstep₁ hstep₂⟩

theorem absPerm_append_comm {S_l : EnvState} {A : RegionAbs} {vs₁ vs₂ : List Val}
    (hA : S_l.findAbs? A.absId = some A)
    (hvals : A.vals = vs₁ ++ vs₂)
    (huniq : S_l.UniqueAbsAt A.absId := by first | trivial | decide) :
    StateRelEnv S_l (S_l.permAbsVals A (vs₂ ++ vs₁)) := by
  refine StateRelEnv.absPerm hA ?_ huniq
  rw [hvals]
  exact List.perm_append_comm

theorem var_eq_none_iff {S₀ S₁ : EnvState} (h : StateRelEnv S₀ S₁) (x : Var) :
    S₀ (.var x) = none ↔ S₁ (.var x) = none := by
  induction h with
  | refl _ => exact Iff.rfl
  | envEquiv _ _ _ _ => exact Iff.rfl
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  | toSymbolic hlook _ _ hupd _ _ _ _ =>
    exact (State.update_eq_none_iff hlook hupd (.var x)).symm
  | moveValue hlook _ _ _ hupd _ _ _ _ _ _ =>
    have h₁ := (State.update_eq_none_iff hlook hupd (.var x)).symm
    simpa using h₁
  | toAbs _ _ _ _ _ =>
    simp
  | mergeAbs _ _ _ _ _ _ _ _ _ =>
    exact Iff.rfl
  | clearAbs _ _ _ =>
    exact Iff.rfl
  | freshMutLoan hlook _ hupd _ _ _ _ _ _ _ =>
    have h₁ := (State.update_eq_none_iff hlook hupd (.var x)).symm
    simpa using h₁
  | freshSharedLoan hlook _ hupd _ _ _ _ =>
    exact (State.update_eq_none_iff hlook hupd (.var x)).symm
  | reborrowMutBorrow hlook _ hupd _ _ _ _ _ =>
    have h₁ := (State.update_eq_none_iff hlook hupd (.var x)).symm
    simpa using h₁
  | freshSharedBorrow _ _ _ _ =>
    simp
  | reborrowSharedLoan hlook _ _ _ hupd _ hrew _ _ _ _ _ _ _ _ hrewSplits =>
    have h₁ := ((State.update_eq_none_iff hlook hupd (.var x)).symm).trans (hrew.eq_none_iff (.var x))
    have h₂ := h₁.trans (hrewSplits.eq_none_iff (.var x))
    simpa using h₂
  | absEndSharedLoan _ hlook _ hupd _ _ =>
    exact (State.update_eq_none_iff hlook hupd (.var x)).symm
  | absEndDupSharedBorrow _ _ _ _ =>
    exact Iff.rfl
  | reborrowSharedBorrow hloan _ _ _ hupd hrew _ _ _ _ _ _ _ hrewSplits =>
    have h₁ := ((State.update_eq_none_iff hloan hupd (.var x)).symm).trans (hrew.eq_none_iff (.var x))
    have h₂ := h₁.trans (hrewSplits.eq_none_iff (.var x))
    simpa using h₂
  | absClearValue _ _ _ _ =>
    exact Iff.rfl
  | absDeconstructPair _ _ _ _ _ =>
    exact Iff.rfl
  | absDeconstructSum _ _ _ _ _ =>
    exact Iff.rfl
  | anonValue _ _ _ =>
    simp
  | absPerm _ _ _ =>
    exact Iff.rfl
  | substLoan _ _ =>
    simp
  | botCongr hlook hupd _ _ =>
    exact (State.update_eq_none_iff hlook hupd (.var x)).symm
  | borrowCongr _ hlook hupd _ _ =>
    exact (State.update_eq_none_iff hlook hupd (.var x)).symm

theorem inDom_iff {S₀ S₁ : EnvState} (h : StateRelEnv S₀ S₁) (x : Var) :
    S₀.inDom x ↔ S₁.inDom x := by
  simp only [EnvState.inDom, State.inDom, Option.isSome_iff_ne_none, ne_eq]
  exact not_congr (h.var_eq_none_iff x)

theorem freshVarShift_eq {S₀ S₁ : EnvState} (h : StateRelEnv S₀ S₁) :
    S₀.freshVarShift = S₁.freshVarShift := by
  apply State.freshVarShift_eq_of_var_dom_iff
  intro x
  exact h.inDom_iff x

end StateRelEnv

theorem ValStateRelEnv.refl (v : Val) (S : EnvState) : ValStateRelEnv v S v S := by
  intro x hv₀? hv₁? _ _ h₀ h₁
  rw [EvalVal.det h₀ h₁]
  exact .refl _

def EnvState.Disjoint (S₁ S₂ : EnvState) : Prop :=
  State.Disjoint S₁.Ω S₂.Ω

def EnvState.union (S₁ S₂ : EnvState) : EnvState :=
  { Ω := State.union S₁.Ω S₂.Ω, ρ := S₁.ρ ++ S₂.ρ }


/-! ## 1. Equivalence for Refinement Building Blocks (`ToAbs`, `MergeAbs`) -/

theorem ToAbs.exists_hllc {v : Val} {As : List RegionAbs} (h : ToAbs v As)
    (e_u k_in : HLLC.Expr) (idx : Nat) :
    ∃ k_out, ToAbsHLLC e_u v As k_in idx k_out := by
  induction h generalizing e_u k_in idx with
  | empty hplain => exact ⟨k_in, .empty hplain⟩
  | plain absId regions hplain => exact ⟨_, .plain absId regions hplain⟩
  | sumLeft _ ih =>
    obtain ⟨k_out, ih'⟩ := ih (.var (tmpVar idx)) k_in (idx + 2)
    exact ⟨_, .sumLeft ih'⟩
  | sumRight _ ih =>
    obtain ⟨k_out, ih'⟩ := ih (.var (tmpVar idx)) k_in (idx + 2)
    exact ⟨_, .sumRight ih'⟩
  | pair _ _ hdisj ihl ihr =>
    obtain ⟨k_mid, ihr'⟩ := ihr (.var (tmpVar (idx + 1))) k_in (idx + 2)
    obtain ⟨k_out, ihl'⟩ := ihl (.var (tmpVar idx)) k_mid (idx + 2)
    exact ⟨_, .pair ihl' ihr' hdisj⟩
  | sharedBorrow absId regions ℓ τ => exact ⟨_, .sharedBorrow absId regions ℓ τ⟩
  | sharedLoan absId regions ℓ v => exact ⟨_, .sharedLoan absId regions ℓ v⟩
  | mutLoan absId regions ℓ τ => exact ⟨_, .mutLoan absId regions ℓ τ⟩
  | mutBorrow absId regions hnoBor hinner hfresh hsize hty _ =>
    exact ⟨_, .mutBorrow absId regions hnoBor hinner hfresh hsize hty⟩

theorem ToAbs.exists_env {v : Val} {As : List RegionAbs} (h : ToAbs v As)
    (e_u : HLLC.Expr) (ρ_in : HLLCEnv) (idx : Nat) :
    ∃ ρ_out, ToAbsEnv e_u v As ρ_in idx ρ_out := by
  induction h generalizing e_u ρ_in idx with
  | empty hplain => exact ⟨ρ_in, .empty hplain⟩
  | plain absId regions hplain => exact ⟨_, .plain absId regions hplain⟩
  | sumLeft _ ih =>
    obtain ⟨ρ_out, ih'⟩ := ih (projectSumLeftExpr e_u idx) ρ_in (idx + 2)
    exact ⟨ρ_out, .sumLeft ih'⟩
  | sumRight _ ih =>
    obtain ⟨ρ_out, ih'⟩ := ih (projectSumRightExpr e_u idx) ρ_in (idx + 2)
    exact ⟨ρ_out, .sumRight ih'⟩
  | pair _ _ hdisj ihl ihr =>
    obtain ⟨ρ_mid, ihl'⟩ := ihl (projectFstExpr e_u) ρ_in (idx + 2)
    obtain ⟨ρ_out, ihr'⟩ := ihr (projectSndExpr e_u) ρ_mid (idx + 2)
    exact ⟨ρ_out, .pair ihl' ihr' hdisj⟩
  | sharedBorrow absId regions ℓ τ => exact ⟨_, .sharedBorrow absId regions ℓ τ⟩
  | sharedLoan absId regions ℓ v => exact ⟨_, .sharedLoan absId regions ℓ v⟩
  | mutLoan absId regions ℓ τ => exact ⟨_, .mutLoan absId regions ℓ τ⟩
  | mutBorrow absId regions hnoBor hinner hfresh hsize hty _ =>
    exact ⟨_, .mutBorrow absId regions hnoBor hinner hfresh hsize hty⟩

theorem MergeAbs.exists_hllc {A₀ A₁ A : RegionAbs} (h : MergeAbs A₀ A₁ A) (k_in : HLLC.Expr) :
    ∃ k_out, MergeAbsHLLC A₀ A₁ A k_in k_out :=
  ⟨_, .mk h⟩

theorem MergeAbs.exists_env {A₀ A₁ A : RegionAbs} (h : MergeAbs A₀ A₁ A) (ρ_in : HLLCEnv) :
    ∃ ρ_out, MergeAbsEnv A₀ A₁ A ρ_in ρ_out :=
  ⟨_, .mk h⟩


theorem RefreshIdentEnv.exists (Ω : State) (id : Ident) (ρ : HLLCEnv)
    (heval : ∀ w, Ω id = some w → w.isBot = Bool.false →
      ∃ hv?, EvalValWithPrev Ω ρ w (ρ.lookup? (identToHLLC id)) hv?) :
    ∃ ρ', RefreshIdentEnv Ω id ρ ρ' := by
  by_cases hlook : ∃ w, Ω id = some w ∧ w.isBot = Bool.false
  · obtain ⟨w, hw, hnotBot⟩ := hlook
    obtain ⟨hv?, he⟩ := heval w hw hnotBot
    exact ⟨ρ.setOpt (identToHLLC id) hv?, .active hw hnotBot he⟩
  · refine ⟨ρ, .inactive ?_⟩
    by_cases hsome : ∃ w, Ω id = some w
    · obtain ⟨w, hw⟩ := hsome
      have hbot : w.isBot = Bool.true := by
        cases hb : w.isBot
        · exfalso; apply hlook; exact ⟨w, hw, hb⟩
        · rfl
      exact Or.inr ⟨w, hw, hbot⟩
    · left
      cases hnone : Ω id with
      | none => rfl
      | some w => exfalso; apply hsome; exact ⟨w, hnone⟩

/-- Project any `StateRelHLLC` derivation to the unguarded `StateRelCore` relation. -/
theorem StateRelHLLC.toCore {Ω₀ Ω₁ : State} {k₁ k₀ : HLLC.Expr}
    (h : StateRelHLLC Ω₀ Ω₁ k₁ k₀) : StateRelCore Ω₀ Ω₁ := by
  induction h with
  | refl => exact .refl _
  | trans _ _ ih₁ ih₂ => exact .trans ih₁ ih₂
  | toSymbolic hlook hplain hfresh hupd _ hsize hty huniq =>
    exact .toSymbolic hlook hplain hfresh hupd hsize hty huniq
  | moveValue hlook hnoOuterLoan hnotInBor hnotInAbs hupd hfresh _ hsize hnotBot hty =>
    exact .moveValue hlook hnoOuterLoan hnotInBor hnotInAbs hupd hfresh hsize hnotBot hty
  | toAbs hlook htoAbs hnodup hfresh =>
    exact .toAbs hlook htoAbs.toToAbs hnodup hfresh
  | mergeAbs hA₀ hA₁ hne hmerge huniq₀ huniq₁ hfreshAbs hnoDupShr hnoDupMut _ =>
    exact .mergeAbs hA₀ hA₁ hne hmerge.toMergeAbs huniq₀ huniq₁ hfreshAbs hnoDupShr hnoDupMut
  | clearAbs hA hempty huniq => exact .clearAbs hA hempty huniq
  | freshMutLoan hlook hfreshLoan hupd hfreshAnon _ hsize hnotInShr hnotInAbs hty _ =>
    exact .freshMutLoan hlook hfreshLoan hupd hfreshAnon hsize hnotInShr hnotInAbs hty
  | freshSharedLoan hlook hfreshLoan hupd hnotLoanShr huniq hnotStepShr hcan _ _ _ =>
    exact .freshSharedLoan hlook hfreshLoan hupd hnotLoanShr huniq hnotStepShr hcan
  | reborrowMutBorrow hlook hfreshLoan hupd hfreshAnon _ hsize huniq hty _ _ =>
    exact .reborrowMutBorrow hlook hfreshLoan hupd hfreshAnon hsize huniq hty
  | freshSharedBorrow hlook hfreshAnon _ hty => exact .freshSharedBorrow hlook hfreshAnon hty
  | reborrowSharedLoan hlook hpart hfreshLoan hfreshAbs hupd hnoLoanShr hrew _ hnoMut hnodupInner huniqInner huniq hfreshSplits hneSplits hnodupSplits hrewSplits =>
    exact .reborrowSharedLoan hlook hpart hfreshLoan hfreshAbs hupd hnoLoanShr hrew hnoMut hnodupInner huniqInner huniq hfreshSplits hneSplits hnodupSplits hrewSplits
  | absEndSharedLoan hinAbs hlook hnoBor hupd hfreshLoan huniq =>
    exact .absEndSharedLoan hinAbs hlook hnoBor hupd hfreshLoan huniq
  | absEndDupSharedBorrow hA hvals hloan huniq => exact .absEndDupSharedBorrow hA hvals hloan huniq
  | reborrowSharedBorrow hloan hpart hfreshLoan hfreshAbs hupd hrew _ hnodupInner huniqInner huniq hfreshSplits hneSplits hnodupSplits hrewSplits =>
    exact .reborrowSharedBorrow hloan hpart hfreshLoan hfreshAbs hupd hrew hnodupInner huniqInner huniq hfreshSplits hneSplits hnodupSplits hrewSplits
  | absClearValue hA hplain hvals huniq => exact .absClearValue hA hplain hvals huniq
  | absDeconstructPair hA hvals hplain₀ hplain₁ huniq => exact .absDeconstructPair hA hvals hplain₀ hplain₁ huniq
  | absDeconstructSum hA hw hvals hplain huniq => exact .absDeconstructSum hA hw hvals hplain huniq
  | anonValue hfreshAnon hclear _ => exact .anonValue hfreshAnon hclear
  | absPerm hA hperm huniq => exact .absPerm hA hperm huniq
  | substLoan hfresh hvalid => exact .substLoan hfresh hvalid
  | botCongr hlook hupd hty huniq => exact .botCongr hlook hupd hty huniq
  | borrowCongr hv hlook hupd hty huniq => exact .borrowCongr hv hlook hupd hty huniq

/-- Project any bundled `StateRelEnv` derivation to the unguarded `StateRelCore` relation. -/
theorem StateRelEnv.toCore {S₀ S₁ : EnvState} (h : StateRelEnv S₀ S₁) :
    StateRelCore S₀.Ω S₁.Ω := by
  induction h with
  | refl => exact .refl _
  | envEquiv => exact .refl _
  | trans _ _ ih₁ ih₂ => exact .trans ih₁ ih₂
  | toSymbolic hlook hplain hfresh hupd _ hsize hty huniq =>
    exact .toSymbolic hlook hplain hfresh hupd hsize hty huniq
  | moveValue hlook hnoOuterLoan hnotInBor hnotInAbs hupd hfresh _ _ hsize hnotBot hty =>
    exact .moveValue hlook hnoOuterLoan hnotInBor hnotInAbs hupd hfresh hsize hnotBot hty
  | toAbs hlook _ htoAbs hnodup hfresh => exact .toAbs hlook htoAbs.toToAbs hnodup hfresh
  | mergeAbs hA₀ hA₁ hne hmerge huniq₀ huniq₁ hfreshAbs hnoDupShr hnoDupMut =>
    exact .mergeAbs hA₀ hA₁ hne hmerge.toMergeAbs huniq₀ huniq₁ hfreshAbs hnoDupShr hnoDupMut
  | clearAbs hA hempty huniq => exact .clearAbs hA hempty huniq
  | freshMutLoan hlook hfreshLoan hupd hfreshAnon _ _ hsize hnotInShr hnotInAbs hty =>
    exact .freshMutLoan hlook hfreshLoan hupd hfreshAnon hsize hnotInShr hnotInAbs hty
  | freshSharedLoan hlook hfreshLoan hupd hnotLoanShr huniq hnotStepShr hcan =>
    exact .freshSharedLoan hlook hfreshLoan hupd hnotLoanShr huniq hnotStepShr hcan
  | reborrowMutBorrow hlook hfreshLoan hupd hfreshAnon _ hsize huniq hty =>
    exact .reborrowMutBorrow hlook hfreshLoan hupd hfreshAnon hsize huniq hty
  | freshSharedBorrow hlook hfreshAnon _ hty => exact .freshSharedBorrow hlook hfreshAnon hty
  | reborrowSharedLoan hlook hpart hfreshLoan hfreshAbs hupd hnoLoanShr hrew _ hnoMut hnodupInner huniqInner huniq hfreshSplits hneSplits hnodupSplits hrewSplits =>
    exact .reborrowSharedLoan hlook hpart hfreshLoan hfreshAbs hupd hnoLoanShr hrew hnoMut hnodupInner huniqInner huniq hfreshSplits hneSplits hnodupSplits hrewSplits
  | absEndSharedLoan hinAbs hlook hnoBor hupd hfreshLoan huniq =>
    exact .absEndSharedLoan hinAbs hlook hnoBor hupd hfreshLoan huniq
  | absEndDupSharedBorrow hA hvals hloan huniq => exact .absEndDupSharedBorrow hA hvals hloan huniq
  | reborrowSharedBorrow hloan hpart hfreshLoan hfreshAbs hupd hrew _ hnodupInner huniqInner huniq hfreshSplits hneSplits hnodupSplits hrewSplits =>
    exact .reborrowSharedBorrow hloan hpart hfreshLoan hfreshAbs hupd hrew hnodupInner huniqInner huniq hfreshSplits hneSplits hnodupSplits hrewSplits
  | absClearValue hA hplain hvals huniq => exact .absClearValue hA hplain hvals huniq
  | absDeconstructPair hA hvals hplain₀ hplain₁ huniq => exact .absDeconstructPair hA hvals hplain₀ hplain₁ huniq
  | absDeconstructSum hA hw hvals hplain huniq => exact .absDeconstructSum hA hw hvals hplain huniq
  | anonValue hfreshAnon hclear _ => exact .anonValue hfreshAnon hclear
  | absPerm hA hperm huniq => exact .absPerm hA hperm huniq
  | substLoan hfresh hvalid => exact .substLoan hfresh hvalid
  | botCongr hlook hupd hty huniq => exact .botCongr hlook hupd hty huniq
  | borrowCongr hv hlook hupd hty huniq => exact .borrowCongr hv hlook hupd hty huniq


end LeanDev.LLBCSharp
