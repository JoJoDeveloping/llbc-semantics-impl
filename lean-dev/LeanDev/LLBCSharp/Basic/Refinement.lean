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

theorem ToAbsHLLC.nodup_absId {e_u : HLLC.Expr} {v : Val} {As : List RegionAbs}
    {k k_out : HLLC.Expr} {idx : Nat} (h : ToAbsHLLC e_u v As k idx k_out) :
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

/-- Continuation-transforming region abstraction merge judgment (`: Prop`),
carrying the synthesized HLLC continuation `k_out : HLLC.Expr` as its output index. -/
inductive MergeAbsHLLC (A₀ A₁ A : RegionAbs) (k : HLLC.Expr) : HLLC.Expr → Prop where
  | mk (hmerge : MergeAbs A₀ A₁ A) :
      MergeAbsHLLC A₀ A₁ A k (synthesizeMergeAbsCont A₀ A₁ A k)

theorem MergeAbsHLLC.toMergeAbs {A₀ A₁ A : RegionAbs} {k k_out : HLLC.Expr}
    (h : MergeAbsHLLC A₀ A₁ A k k_out) : MergeAbs A₀ A₁ A := by
  cases h with
  | mk hmerge => exact hmerge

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

namespace StateRelEnv

end StateRelEnv


/-! ## 1. Equivalence for Refinement Building Blocks (`ToAbs`, `MergeAbs`) -/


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


end LeanDev.LLBCSharp
