import Lean
import LeanDev.ITree.Iris.Tactics
import LeanDev.Elab.CompileLLBC
import LeanDev.LinkedProgNestedAdequacy

/-!
# Shared State-Stripping CBV `ITree` Normalizer & Multi-Lifetime Adequacy Wrappers (`Examples/NormITreeMulti.lean`)

Provides the shared proof-producing `MetaM` CBV `ITree` normalizer and two-function
`LinkedProgNested` adequacy wrappers used across Stage 3b-3 multi-lifetime
`(&'2 mut Int, &'3 mut Int)` caller adequacy modules
(`GenericSafeAdequacyMulti`, `GenericSafeAdequacyMulti2`, `GenericSafeAdequacyMulti3`):
1. Continuation- and `State`-abstracting `ITree` normalization (`normITreeCbvFuel`,
   `whnfITreeCbv`, `stripEnvFromStateAbs?`, `normAbsListExpr`, `peelStateLookup?`,
   `norm_itree_cbv`, `step_wp_itree_dag`, `gen_wp_cont`, `mk_multi_caller_body`).
2. Reusable `multiCallerLinkedProg`, `multiCaller_adequate_of_wp` (Stage 1b), and
   `multiCallerDag_adequate_of_wp` (Stage 2b DAG) linked-program `.NotStuck` adequacy wrappers.
-/

namespace LeanDev.LLBC.NormITreeMulti

open LeanDev
open LeanDev.ITree LeanDev.ITree.Iris
open LeanDev.LLBC
open LeanDev.LLBCSharp
open _root_.Iris _root_.Iris.BI _root_.Iris.ProofMode

/-! ## Section 1: State-Stripping & Continuation-Abstracting `ITree` Normalization -/

scoped elab "gen_wp_cont" : tactic => Lean.Elab.Tactic.withMainContext do
  let mvarId ← Lean.Elab.Tactic.getMainGoal
  let tgt ← mvarId.getType
  let wpExpr := tgt.getAppArgs.back!
  let wpFn := wpExpr.getAppFn
  let wpArgs := wpExpr.getAppArgs
  let isWpConst (n : Lean.Name) : Bool :=
    n == ``ITree.Iris.wp || n == ``ITree.Iris.wpWith ||
    n == ``ITree.Iris.wpWithFail || n == ``ITree.Iris.wpWithAbort ||
    n == ``ITree.Iris.wpM || n == ``ITree.Iris.wpMWith ||
    n == ``ITree.Iris.wpMWithFail || n == ``ITree.Iris.wpMWithAbort ||
    n == ``ITree.Iris.wpPure || n == ``ITree.Iris.wpPureWith ||
    n == ``ITree.Iris.wpPureWithFail || n == ``ITree.Iris.wpPureWithAbort
  if let .const wn _ := wpFn then
    if isWpConst wn && wpArgs.size >= 1 then
      let k := wpArgs.back!
      let kTy ← Lean.Meta.inferType k
      let goalType ← Lean.Meta.withLocalDeclD `k_wp kTy fun kVar => do
        let wp' := Lean.mkAppN wpFn (wpArgs.set! (wpArgs.size - 1) kVar)
        let tgt' := Lean.mkAppN tgt.getAppFn (tgt.getAppArgs.set! (tgt.getAppArgs.size - 1) wp')
        let eqTy ← Lean.Meta.mkEq k kVar
        Lean.Meta.withLocalDeclD `hk_wp eqTy fun hkVar =>
          Lean.Meta.mkForallFVars #[kVar, hkVar] tgt'
      let newMVar ← Lean.Meta.mkFreshExprSyntheticOpaqueMVar goalType
      mvarId.assign (Lean.mkAppN newMVar #[k, ← Lean.Meta.mkEqRefl k])
      let (_, mvarId') ← newMVar.mvarId!.intro `k_wp
      let (_, mvarId'') ← mvarId'.intro `hk_wp
      Lean.Elab.Tactic.replaceMainGoal [mvarId'']

scoped elab "mk_multi_caller_body " stx:term : tactic => Lean.Elab.Tactic.withMainContext do
  let g ← Lean.Elab.Tactic.getMainGoal
  let tm ← Lean.Elab.Term.elabTerm stx none
  let some tm' ← Lean.Meta.unfoldDefinition? tm | throwError "unfold failed"
  let fnApp := tm'.appFn!
  let opt := fnApp.appFn!.appArg!
  let xs := tm'.appArg!
  let fnTerm ← Lean.withOptions (fun o => Lean.Meta.Tactic.Cbv.cbv.maxSteps.set o 1000000) do
    match ← Lean.Meta.Tactic.Cbv.cbvEntry opt with
    | .step e' _ _ _ =>
      if e'.isAppOfArity ``Option.some 2 then pure e'.appArg!
      else throwError "expected some"
    | .rfl _ _ => throwError "cbv rfl"
  g.assign (fnTerm.beta #[xs])

def isITreeStop (n : Lean.Name) : Bool :=
  n == ``ITree.bind || n == ``ITree.ret || n == ``ITree.later ||
  n == ``ITree.unwind || n == ``ITree.abort || n == ``ITree.ub ||
  n == ``ITree.vis || n == ``ITree.trigger || n == ``ITree.catchUnwind

def fastEqTransKnown (ty a b c p1 p2 : Lean.Expr) : Lean.MetaM Lean.Expr := do
  let u ← Lean.Meta.getLevel ty
  return Lean.mkAppN (Lean.mkConst ``Eq.trans [u]) #[ty, a, b, c, p1, p2]

def joinEqProofsKnown (ty a b c : Lean.Expr) (p1? p2? : Option Lean.Expr) :
    Lean.MetaM (Option Lean.Expr) := do
  match p1?, p2? with
  | none, p => return p
  | p, none => return p
  | some p1, some p2 => return some (← fastEqTransKnown ty a b c p1 p2)

def fastEqTrans (p1 p2 : Lean.Expr) : Lean.MetaM Lean.Expr := do
  let ty1 ← Lean.Meta.inferType p1
  let ty2 ← Lean.Meta.inferType p2
  if let some (α, a, b1) := ty1.eq? then
    if let some (_, b2, c) := ty2.eq? then
      if b1 == b2 then
        let u ← Lean.Meta.getLevel α
        return Lean.mkAppN (Lean.mkConst ``Eq.trans [u]) #[α, a, b1, c, p1, p2]
  Lean.Meta.mkEqTrans p1 p2

def joinEqProofs (p1? p2? : Option Lean.Expr) : Lean.MetaM (Option Lean.Expr) := do
  match p1?, p2? with
  | none, p => pure p
  | p, none => pure p
  | some p1, some p2 => some <$> fastEqTrans p1 p2

def congrArgAt? (fn : Lean.Expr) (curArgs : Array Lean.Expr) (i : Nat)
    (newArg : Lean.Expr) (pf : Lean.Expr) : Lean.MetaM (Option Lean.Expr) := do
  try
    let a := curArgs[i]!
    let lhsE := Lean.mkAppN fn curArgs
    let aTy ← Lean.Meta.inferType a
    let f ← Lean.Meta.withLocalDeclD `x aTy fun x =>
      Lean.Meta.mkLambdaFVars #[x] (Lean.mkAppN fn (curArgs.set! i x))
    let rhsTy ← Lean.Meta.inferType lhsE
    let u ← Lean.Meta.getLevel aTy
    let v ← Lean.Meta.getLevel rhsTy
    return some (Lean.mkAppN (Lean.mkConst ``congrArg [u, v]) #[aTy, rhsTy, a, newArg, f, pf])
  catch _ => return none

theorem abs_set_eq {Ω₁ Ω₂ : State} (h : Ω₁.abs = Ω₂.abs) (k : LLBCSharp.Ident) (w : LLBCSharp.Val) :
    (Ω₁.set k w).abs = Ω₂.abs := h

theorem abs_erase_eq {Ω₁ Ω₂ : State} (h : Ω₁.abs = Ω₂.abs) (k : LLBCSharp.Ident) :
    (Ω₁.erase k).abs = Ω₂.abs := h

theorem abs_mk_env (env : LLBCSharp.Env) (abs : List RegionAbs) :
    (LLBCSharp.State.mk env abs).abs = (LLBCSharp.State.mk State.empty.env abs).abs := rfl

theorem abs_updateAbsVals {Ω₁ Ω₂ : State} (h : Ω₁.abs = Ω₂.abs) (a : AbsId) (vs : List LLBCSharp.Val) :
    (Ω₁.updateAbsVals a vs).abs = (Ω₂.updateAbsVals a vs).abs := by
  simp [LLBCSharp.State.updateAbsVals, h]

theorem abs_updateAbsProjs {Ω₁ Ω₂ : State} (h : Ω₁.abs = Ω₂.abs) (a : AbsId) (ps : List LLBCSharp.AbsProj) :
    (Ω₁.updateAbsProjs a ps).abs = (Ω₂.updateAbsProjs a ps).abs := by
  simp [LLBCSharp.State.updateAbsProjs, h]

theorem abs_updateAbs {Ω₁ Ω₂ : State} (h : Ω₁.abs = Ω₂.abs) (a : AbsId)
    (vs : List LLBCSharp.Val) (ps : List LLBCSharp.AbsProj) :
    (Ω₁.updateAbs a vs ps).abs = (Ω₂.updateAbs a vs ps).abs := by
  simp [LLBCSharp.State.updateAbs, h]

theorem abs_updateAbsNoPureShr {Ω₁ Ω₂ : State} (h : Ω₁.abs = Ω₂.abs) (a : AbsId) (b : Bool) :
    (Ω₁.updateAbsNoPureShr a b).abs = (Ω₂.updateAbsNoPureShr a b).abs := by
  simp [LLBCSharp.State.updateAbsNoPureShr, h]

theorem abs_pushAbs {Ω₁ Ω₂ : State} (h : Ω₁.abs = Ω₂.abs) (A : RegionAbs) :
    (Ω₁.pushAbs A).abs = (Ω₂.pushAbs A).abs := by
  simp [LLBCSharp.State.pushAbs, h]

theorem abs_pushAbsList {Ω₁ Ω₂ : State} (h : Ω₁.abs = Ω₂.abs) (As : List RegionAbs) :
    (Ω₁.pushAbsList As).abs = (Ω₂.pushAbsList As).abs := by
  simp [LLBCSharp.State.pushAbsList, h]

theorem abs_removeAbs {Ω₁ Ω₂ : State} (h : Ω₁.abs = Ω₂.abs) (a : AbsId) :
    (Ω₁.removeAbs a).abs = (Ω₂.removeAbs a).abs := by
  simp [LLBCSharp.State.removeAbs, h]

theorem abs_removeWaitsOnAll {Ω₁ Ω₂ : State} (h : Ω₁.abs = Ω₂.abs) (a : AbsId) :
    (Ω₁.removeWaitsOnAll a).abs = (Ω₂.removeWaitsOnAll a).abs := by
  simp [LLBCSharp.State.removeWaitsOnAll, h]

theorem abs_rewriteWaitsOnAll {Ω₁ Ω₂ : State} (h : Ω₁.abs = Ω₂.abs) (a_new a_old : AbsId) :
    (Ω₁.rewriteWaitsOnAll a_new a_old).abs = (Ω₂.rewriteWaitsOnAll a_new a_old).abs := by
  simp [LLBCSharp.State.rewriteWaitsOnAll, h]

theorem abs_resolvePendingLoanProjs {Ω₁ Ω₂ : State} (h : Ω₁.abs = Ω₂.abs)
    (ℓ : Loan) (σ_new : LLBCSharp.SymId) :
    (Ω₁.resolvePendingLoanProjs ℓ σ_new).abs = (Ω₂.resolvePendingLoanProjs ℓ σ_new).abs := by
  simp [LLBCSharp.State.resolvePendingLoanProjs, h]

theorem abs_expandSymPairProjs {Ω₁ Ω₂ : State} (h : Ω₁.abs = Ω₂.abs)
    (σ σ₀ σ₁ : LLBCSharp.SymId) (τ₀ τ₁ : LLBCSharp.Ty) :
    (Ω₁.expandSymPairProjs σ σ₀ σ₁ τ₀ τ₁).abs = (Ω₂.expandSymPairProjs σ σ₀ σ₁ τ₀ τ₁).abs := by
  simp [LLBCSharp.State.expandSymPairProjs, h]

theorem abs_expandSymRefProjs {Ω₁ Ω₂ : State} (h : Ω₁.abs = Ω₂.abs)
    (ownerId : AbsId) (ℓ : Loan) (σ σ₀ : LLBCSharp.SymId) (ρ : LLBC.RegionVar) (τ₀ : LLBCSharp.Ty) :
    (Ω₁.expandSymRefProjs ownerId ℓ σ σ₀ ρ τ₀).abs = (Ω₂.expandSymRefProjs ownerId ℓ σ σ₀ ρ τ₀).abs := by
  simp [LLBCSharp.State.expandSymRefProjs, h]

theorem abs_expandSymRefMutNestedProjs {Ω₁ Ω₂ : State} (h : Ω₁.abs = Ω₂.abs)
    (ownerId : AbsId) (ℓ : Loan) (σ σ₀ : LLBCSharp.SymId) (r : LLBC.RegionVar) (τ₀ : LLBCSharp.Ty) :
    (Ω₁.expandSymRefMutNestedProjs ownerId ℓ σ σ₀ r τ₀).abs =
      (Ω₂.expandSymRefMutNestedProjs ownerId ℓ σ σ₀ r τ₀).abs := by
  simp [LLBCSharp.State.expandSymRefMutNestedProjs, h]

theorem abs_expandSymSumLeftProjs {Ω₁ Ω₂ : State} (h : Ω₁.abs = Ω₂.abs)
    (σ σ₀ : LLBCSharp.SymId) (τ₀ : LLBCSharp.Ty) :
    (Ω₁.expandSymSumLeftProjs σ σ₀ τ₀).abs = (Ω₂.expandSymSumLeftProjs σ σ₀ τ₀).abs := by
  simp [LLBCSharp.State.expandSymSumLeftProjs, h]

theorem abs_expandSymSumRightProjs {Ω₁ Ω₂ : State} (h : Ω₁.abs = Ω₂.abs)
    (σ σ₁ : LLBCSharp.SymId) (τ₁ : LLBCSharp.Ty) :
    (Ω₁.expandSymSumRightProjs σ σ₁ τ₁).abs = (Ω₂.expandSymSumRightProjs σ σ₁ τ₁).abs := by
  simp [LLBCSharp.State.expandSymSumRightProjs, h]

theorem abs_updateAbsListMulti {Ω₁ Ω₂ : State} (h : Ω₁.abs = Ω₂.abs)
    (targets : List LLBCSharp.SplitPendingTarget) (v_gb : LLBCSharp.Val) (τ_in : LLBCSharp.Ty) :
    (LLBCSharp.updateAbsListMulti Ω₁ targets v_gb τ_in).abs =
      (LLBCSharp.updateAbsListMulti Ω₂ targets v_gb τ_in).abs := by
  simp [LLBCSharp.updateAbsListMulti, h]

theorem abs_initSymState (fd : LLBCSharp.FunDecl) (paramVals : List LLBCSharp.Val)
    (A_in : List RegionAbs) :
    (fd.initSymState paramVals A_in).abs = (LLBCSharp.State.mk State.empty.env A_in).abs :=
  LLBCSharp.FunDecl.initSymState_abs fd paramVals A_in

theorem abs_bindVars_eq {Ω₁ Ω₂ : State} (h : Ω₁.abs = Ω₂.abs)
    (vars : List (LLBC.Var × LLBCSharp.Val)) :
    (Ω₁.bindVars vars).abs = Ω₂.abs := by
  rw [LLBCSharp.State.abs_bindVars, h]

theorem abs_bindBotVars_eq {Ω₁ Ω₂ : State} (h : Ω₁.abs = Ω₂.abs)
    (vars : List (LLBC.Var × LLBCSharp.Ty)) :
    (Ω₁.bindBotVars vars).abs = Ω₂.abs := by
  rw [LLBCSharp.State.abs_bindBotVars, h]

theorem abs_substLoan {Ω₁ Ω₂ : State} (h : Ω₁.abs = Ω₂.abs) (ℓ_new ℓ_old : Loan) :
    (Ω₁.substLoan ℓ_new ℓ_old).abs = (Ω₂.substLoan ℓ_new ℓ_old).abs := by
  simp [LLBCSharp.State.substLoan, h]

theorem abs_substSym {Ω₁ Ω₂ : State} (h : Ω₁.abs = Ω₂.abs)
    (σ : LLBCSharp.SymId) (w : LLBCSharp.Val) :
    (Ω₁.substSym σ w).abs = (Ω₂.substSym σ w).abs := by
  simp [LLBCSharp.State.substSym, h]

theorem abs_substSymB {Ω₁ Ω₂ : State} (h : Ω₁.abs = Ω₂.abs)
    (σ_new σ_old : LLBCSharp.SymId) :
    (Ω₁.substSymB σ_new σ_old).abs = (Ω₂.substSymB σ_new σ_old).abs := by
  simp [LLBCSharp.State.substSymB, h]

theorem abs_substSymFast {Ω₁ Ω₂ : State} (h : Ω₁.abs = Ω₂.abs)
    (σ : LLBCSharp.SymId) (w : LLBCSharp.Val) :
    (Ω₁.substSymFast σ w).abs = (Ω₂.substSymFast σ w).abs := by
  simp [LLBCSharp.State.substSymFast, h]

theorem abs_substLoanFast {Ω₁ Ω₂ : State} (h : Ω₁.abs = Ω₂.abs) (ℓ_new ℓ_old : Loan) :
    (Ω₁.substLoanFast ℓ_new ℓ_old).abs = (Ω₂.substLoanFast ℓ_new ℓ_old).abs := by
  simp [LLBCSharp.State.substLoanFast, h]

theorem abs_substSymBFast {Ω₁ Ω₂ : State} (h : Ω₁.abs = Ω₂.abs)
    (σ_new σ_old : LLBCSharp.SymId) :
    (Ω₁.substSymBFast σ_new σ_old).abs = (Ω₂.substSymBFast σ_new σ_old).abs := by
  simp [LLBCSharp.State.substSymBFast, h]

theorem applyProjLinksITree_nil_eq_local {E : Effect}
    (table : List ((SlotKey × DataTy) × DataVal)) (ρ : SemEnv E) :
    LLBCSharp.applyProjLinksITree table [] ρ = some ρ := rfl

theorem applyProjLinksNestedITree_nil_eq_local {E : Effect}
    (edgeChildTys : AbsId → AbsId → List DataTy)
    (absList : List RegionAbs)
    (outTable : List ((SlotKey × DataTy) × DataVal)) (ρ : SemEnv E) :
    LLBCSharp.applyProjLinksNestedITree edgeChildTys absList outTable [] ρ = some ρ := rfl

theorem edgeChildTysOf_eq_of_abs_eq {Ω₁ Ω₂ : State} (h : Ω₁.abs = Ω₂.abs)
    (p c : AbsId) :
    Ω₁.edgeChildTysOf p c = Ω₂.edgeChildTysOf p c := by
  simp [LLBCSharp.State.edgeChildTysOf, LLBCSharp.State.findAbs?, h]

theorem findAbs?_eq_of_abs_eq {Ω₁ Ω₂ : State} (h : Ω₁.abs = Ω₂.abs) (a : AbsId) :
    Ω₁.findAbs? a = Ω₂.findAbs? a := by
  simp [LLBCSharp.State.findAbs?, h]

theorem applyReorgEndAbsNestedITree_congr_abs {E : Effect} {R : Type}
    (A : RegionAbs) (absPreResolve : List RegionAbs)
    {Ω₁ Ω₂ : State} (h : Ω₁.abs = Ω₂.abs)
    (links : List ProjReleaseLink) (pairs : List (Unnamed × SymId × LLBCSharp.Ty))
    (nestedPairs : List (Unnamed × Loan × SymId × LLBCSharp.Ty))
    (k_shr : ContITree E R) (ρ : SemEnv E) :
    LLBCSharp.applyReorgEndAbsNestedITree A absPreResolve Ω₁ links pairs nestedPairs k_shr ρ =
      LLBCSharp.applyReorgEndAbsNestedITree A absPreResolve Ω₂ links pairs nestedPairs k_shr ρ := by
  have he : Ω₁.edgeChildTysOf = Ω₂.edgeChildTysOf := by
    funext p c; exact edgeChildTysOf_eq_of_abs_eq h p c
  simp only [LLBCSharp.applyReorgEndAbsNestedITree, he, h]

theorem hole_insideAbs_of_root_abs {h : LLBCSharp.Hole} {a : AbsId} {i : Nat}
    (hr : h.root = .abs a i) : h.insideAbs = true := by
  induction h with
  | id _ => simp [LLBCSharp.Hole.root] at hr
  | abs _ _ => rfl
  | step h _ ih => exact ih hr

theorem lookup_eq_of_insideAbs {h : LLBCSharp.Hole} {Ω₁ Ω₂ : State}
    (habs : h.insideAbs = true) (heq : Ω₁.abs = Ω₂.abs) :
    Ω₁.lookup h = Ω₂.lookup h := by
  induction h with
  | id _ => simp [LLBCSharp.Hole.insideAbs] at habs
  | abs a idx => simp [LLBCSharp.State.lookup, LLBCSharp.State.findAbs?, heq]
  | step h δ ih => cases δ <;> simp [LLBCSharp.State.lookup, ih habs]

theorem lookup_eq_of_env_eq {h : LLBCSharp.Hole} {Ω₁ Ω₂ : State}
    (hn : h.insideAbs = false) (heq : Ω₁.env = Ω₂.env) :
    Ω₁.lookup h = Ω₂.lookup h := by
  induction h with
  | id _ => simp [LLBCSharp.State.lookup, LLBCSharp.State.get?, heq]
  | abs _ _ => simp [LLBCSharp.Hole.insideAbs] at hn
  | step h δ ih => cases δ <;> simp [LLBCSharp.State.lookup, ih hn]

def lookupValAux (v₀ : Option LLBCSharp.Val) : LLBCSharp.Hole → Option LLBCSharp.Val
  | .id _ => v₀
  | .abs _ _ => none
  | .step h .fst => match lookupValAux v₀ h with | some (.pair v _) => some v | _ => none
  | .step h .snd => match lookupValAux v₀ h with | some (.pair _ v) => some v | _ => none
  | .step h .left => match lookupValAux v₀ h with | some (.left v _) => some v | _ => none
  | .step h .right => match lookupValAux v₀ h with | some (.right v _) => some v | _ => none
  | .step h .borrowMut => match lookupValAux v₀ h with | some (.borrowMut _ v) => some v | _ => none
  | .step h .loanShr => match lookupValAux v₀ h with | some (.loanShr _ v) => some v | _ => none

def holeToITreeStateOfLookupVal {E : Effect} (ov : Option LLBCSharp.Val) (h : LLBCSharp.Hole) :
    Option (SemEnv E → ITree (BaseE ⊕ₑ E) DataVal) :=
  match ov.map LLBCSharp.Val.stripLoans with
  | some (.sym σ _) | some (.symB σ _)
  | some (.borrowMut _ (.sym σ _)) | some (.borrowMut _ (.symB σ _)) =>
    some (fun ρ =>
      match ρ.getVar (.sym σ) with
      | some dv => .ret dv
      | none => ITree.ub)
  | some (.bot _) | some (.loanMut _ _) | none => none
  | _ => LLBCSharp.evalHoleITree h

theorem lookup_set_ne_of_root {Ω : State} {i j : LLBCSharp.Ident} {w : LLBCSharp.Val}
    {h : LLBCSharp.Hole} (hr : h.root = .id i) (hne : (i == j) = false) :
    (Ω.set j w).lookup h = Ω.lookup h := by
  induction h with
  | id _ =>
    simp only [LLBCSharp.Hole.root, LLBCSharp.HoleRoot.id.injEq] at hr
    subst hr
    simp [LLBCSharp.State.lookup, hne]
  | abs _ _ => simp [LLBCSharp.Hole.root] at hr
  | step h δ ih => cases δ <;> simp [LLBCSharp.State.lookup, ih hr]

theorem lookup_eq_lookupValAux_set {Ω : State} {j : LLBCSharp.Ident} {w : LLBCSharp.Val}
    {h : LLBCSharp.Hole} (hr : h.root = .id j) :
    (Ω.set j w).lookup h = lookupValAux (some w) h := by
  induction h with
  | id _ =>
    simp only [LLBCSharp.Hole.root, LLBCSharp.HoleRoot.id.injEq] at hr
    subst hr
    simp [LLBCSharp.State.lookup, lookupValAux]
  | abs _ _ => simp [LLBCSharp.Hole.root] at hr
  | step h δ ih =>
    cases δ <;> simp only [LLBCSharp.State.lookup, lookupValAux] <;> rw [ih hr] <;> rfl

theorem lookup_eq_lookupValAux_set_beq {Ω : State} {i j : LLBCSharp.Ident} {w : LLBCSharp.Val}
    {h : LLBCSharp.Hole} (hr : h.root = .id i) (hbeq : (i == j) = true) :
    (Ω.set j w).lookup h = lookupValAux (some w) h := by
  have heq : i = j := beq_iff_eq.mp hbeq
  subst heq
  exact lookup_eq_lookupValAux_set hr

theorem lookup_erase_ne_of_root {Ω : State} {i j : LLBCSharp.Ident}
    {h : LLBCSharp.Hole} (hr : h.root = .id i) (hne : (i == j) = false) :
    (Ω.erase j).lookup h = Ω.lookup h := by
  induction h with
  | id _ =>
    simp only [LLBCSharp.Hole.root, LLBCSharp.HoleRoot.id.injEq] at hr
    subst hr
    simp [LLBCSharp.State.lookup, hne]
  | abs _ _ => simp [LLBCSharp.Hole.root] at hr
  | step h δ ih => cases δ <;> simp [LLBCSharp.State.lookup, ih hr]

theorem lookup_erase_eq_none_of_root {Ω : State} {j : LLBCSharp.Ident}
    {h : LLBCSharp.Hole} (hr : h.root = .id j) :
    (Ω.erase j).lookup h = none := by
  induction h with
  | id _ =>
    simp only [LLBCSharp.Hole.root, LLBCSharp.HoleRoot.id.injEq] at hr
    subst hr
    simp [LLBCSharp.State.lookup]
  | abs _ _ => simp [LLBCSharp.Hole.root] at hr
  | step h δ ih => cases δ <;> simp [LLBCSharp.State.lookup, ih hr]

theorem lookup_erase_eq_none_beq {Ω : State} {i j : LLBCSharp.Ident}
    {h : LLBCSharp.Hole} (hr : h.root = .id i) (hbeq : (i == j) = true) :
    (Ω.erase j).lookup h = none := by
  have heq : i = j := beq_iff_eq.mp hbeq
  subst heq
  exact lookup_erase_eq_none_of_root hr

theorem lookup_empty_not_insideAbs {h : LLBCSharp.Hole}
    (hn : h.insideAbs = false) :
    State.empty.lookup h = none := by
  induction h with
  | id _ => simp [LLBCSharp.State.lookup]
  | abs _ _ => simp [LLBCSharp.Hole.insideAbs] at hn
  | step h δ ih => cases δ <;> simp [LLBCSharp.State.lookup, ih hn]

theorem holeToITreeState_congr_st {E : Effect} {Ω₁ Ω₂ : State} {h : LLBCSharp.Hole}
    (heq : Ω₁.lookup h = Ω₂.lookup h) :
    LLBCSharp.holeToITreeState (E := E) Ω₁ h = LLBCSharp.holeToITreeState (E := E) Ω₂ h := by
  simp [LLBCSharp.holeToITreeState, heq]

theorem holeToITreeState_congr_lookup {E : Effect} {Ω : State} {h : LLBCSharp.Hole}
    {ov : Option LLBCSharp.Val} (heq : Ω.lookup h = ov) :
    LLBCSharp.holeToITreeState (E := E) Ω h = holeToITreeStateOfLookupVal (E := E) ov h := by
  simp only [LLBCSharp.holeToITreeState, holeToITreeStateOfLookupVal, heq]
  rfl

theorem update_abs_map_eq_of_insideAbs {h : LLBCSharp.Hole} {Ω₁ Ω₂ : State}
    {w : LLBCSharp.Val} (habs : h.insideAbs = true) (heq : Ω₁.abs = Ω₂.abs) :
    (Ω₁.update h w).map (·.abs) = (Ω₂.update h w).map (·.abs) := by
  induction h generalizing w with
  | id _ => simp [LLBCSharp.Hole.insideAbs] at habs
  | abs a idx =>
    simp only [LLBCSharp.State.update, LLBCSharp.State.findAbs?, LLBCSharp.State.updateAbsVals, heq]
    cases Ω₂.abs.find? (fun A => A.absId == a) with
    | none => rfl
    | some A => split <;> simp
  | step h δ ih =>
    have hlk := lookup_eq_of_insideAbs (h := h) habs heq
    cases δ <;> simp only [LLBCSharp.State.update] <;> rw [hlk] <;>
      cases Ω₂.lookup h with
      | none => rfl
      | some sv => cases sv <;> dsimp only <;> first | rfl | exact ih habs

theorem update_bind_findAbs?_eq_of_map {o₁ o₂ : Option State}
    (hmap : o₁.map (·.abs) = o₂.map (·.abs)) (absId : AbsId) :
    o₁.bind (·.findAbs? absId) = o₂.bind (·.findAbs? absId) := by
  cases o₁ <;> cases o₂ <;> simp [LLBCSharp.State.findAbs?] at hmap ⊢
  exact congrArg (List.find? (fun A => A.absId == absId)) hmap

theorem update_isSome_of_lookup_isSome {h : LLBCSharp.Hole} {Ω : State}
    {w : LLBCSharp.Val} (hl : (Ω.lookup h).isSome = true) :
    (Ω.update h w).isSome = true := by
  induction h generalizing w with
  | id _ => simp [LLBCSharp.State.update]
  | abs a idx =>
    simp only [LLBCSharp.State.lookup] at hl
    simp only [LLBCSharp.State.update]
    cases hfa : Ω.findAbs? a <;> simp [hfa] at hl ⊢
    case some A => simp [hl]
  | step h δ ih =>
    cases δ <;> simp only [LLBCSharp.State.lookup, LLBCSharp.State.update] at hl ⊢ <;>
      (rcases hlh : Ω.lookup h with _ | sv <;> simp [hlh] at hl ⊢) <;>
      cases sv <;> simp at hl ⊢ <;> exact ih (by simp [hlh])

def applyReorgEndMutAbsLookupParts (abs : List RegionAbs) (bv? : Option LLBCSharp.Val)
    (absId : AbsId) (h_loan h_borrow : LLBCSharp.Hole) :
    Option (RegionAbs × Loan × LLBCSharp.Ty × RegionAbs) :=
  let Ωa : State := { State.empty with abs := abs }
  match Ωa.findAbs? absId, Ωa.lookup h_loan, bv? with
  | some A, some (.loanMut ℓ τ), some (.borrowMut _ v) =>
    let r := if h_borrow.insideAbs then
      (Ωa.update h_borrow (.bot (.refMut 0 v.ty))).bind fun Ω₁ =>
        (Ω₁.update h_loan v).bind (·.findAbs? absId)
    else
      (Ωa.update h_loan v).bind (·.findAbs? absId)
    match r with
    | some A' => some (A, ℓ, τ, A')
    | none => none
  | _, _, _ => none

def applyReorgEndMutITreeAux {E : Effect} {R : Type} (Ω : State) (h_loan h_borrow : LLBCSharp.Hole)
    (k : ContITree E R) (ρ : SemEnv E) : ITree (BaseE ⊕ₑ E) R :=
  Option.casesOn (holeToITreeState Ω h_borrow)
    (k ρ)
    (fun m_v =>
      HoleRoot.casesOn h_loan.root
        (fun _ =>
          Option.casesOn (holeUpdateITree h_loan m_v)
            (k ρ)
            (fun p => ITree.bind (p.2 ρ) fun dv_upd => k (ρ.setVar (identKey p.1) dv_upd)))
        (fun absId _ =>
          Option.casesOn (applyReorgEndMutAbsLookupParts Ω.abs (Ω.lookup h_borrow) absId h_loan h_borrow)
            (k ρ)
            (fun r =>
              Option.casesOn (ρ.getBack absId)
                ITree.ub
                (fun backA =>
                  ITree.bind (m_v ρ) fun dv_v =>
                    let back' : BackClosure E := fun remVals =>
                      let remTable := r.2.2.2.inSlotData.zip remVals
                      let fullTable := ((SlotKey.loan r.2.1, eraseTyData r.2.2.1), dv_v) :: remTable
                      let fullArgs := r.1.inSlotData.map (lookupSlotDataVal fullTable)
                      backA (fullArgs ++ remVals.drop r.2.2.2.inSlotData.length)
                    k (ρ.setBack absId back')))))

theorem applyReorgEndMutITree_eq_aux {E : Effect} {R : Type} (Ω : State)
    (h_loan h_borrow : LLBCSharp.Hole) (k : ContITree E R) (ρ : SemEnv E) :
    LLBCSharp.applyReorgEndMutITree Ω h_loan h_borrow k ρ =
      applyReorgEndMutITreeAux Ω h_loan h_borrow k ρ := by
  unfold LLBCSharp.applyReorgEndMutITree applyReorgEndMutITreeAux applyReorgEndMutAbsLookupParts
  cases holeToITreeState Ω h_borrow with
  | none => rfl
  | some m_v =>
    rcases hr : h_loan.root with _ | ⟨absId, _⟩
    · dsimp only
      cases h_hu : holeUpdateITree h_loan m_v <;> rfl
    · dsimp only
      have hl_abs : h_loan.insideAbs = true := hole_insideAbs_of_root_abs hr
      let Ωa : State := { State.empty with abs := Ω.abs }
      have heqa : Ω.abs = Ωa.abs := rfl
      have hfa : Ω.findAbs? absId = Ωa.findAbs? absId := rfl
      have hlk : Ω.lookup h_loan = Ωa.lookup h_loan := lookup_eq_of_insideAbs hl_abs heqa
      rw [hfa, hlk]
      rcases h1 : Ωa.findAbs? absId with _ | A
      · simp
      · rcases h2 : Ωa.lookup h_loan with _ | sv₁
        · simp
        · rcases h3 : Ω.lookup h_borrow with _ | sv₂
          · simp
          · cases sv₁ with
            | loanMut ℓ τ =>
              cases sv₂ with
              | borrowMut _ v =>
                dsimp only
                have hres :
                    ((Ω.update h_borrow (.bot (.refMut 0 v.ty))).bind fun Ω₁ =>
                      (Ω₁.update h_loan v).bind (·.findAbs? absId)) =
                    (if h_borrow.insideAbs then
                      (Ωa.update h_borrow (.bot (.refMut 0 v.ty))).bind fun Ω₁ =>
                        (Ω₁.update h_loan v).bind (·.findAbs? absId)
                    else
                      (Ωa.update h_loan v).bind (·.findAbs? absId)) := by
                  by_cases hbi : h_borrow.insideAbs = true
                  · simp only [hbi, ↓reduceIte]
                    have hm := update_abs_map_eq_of_insideAbs (w := .bot (.refMut 0 v.ty)) hbi heqa
                    rcases h4a : Ω.update h_borrow (.bot (.refMut 0 v.ty)) with _ | Ω₁ <;>
                      rcases h4b : Ωa.update h_borrow (.bot (.refMut 0 v.ty)) with _ | Ω₂
                    · rfl
                    · simp [h4a, h4b] at hm
                    · simp [h4a, h4b] at hm
                    · simp only [h4a, h4b, Option.map_some] at hm
                      simp only [Option.bind_some]
                      exact update_bind_findAbs?_eq_of_map
                        (update_abs_map_eq_of_insideAbs hl_abs (Option.some.inj hm)) absId
                  · have hbn : h_borrow.insideAbs = false := Bool.eq_false_iff.mpr hbi
                    simp only [hbn, Bool.false_eq_true, ↓reduceIte]
                    have his : (Ω.update h_borrow (.bot (.refMut 0 v.ty))).isSome = true :=
                      update_isSome_of_lookup_isSome (by simp [h3])
                    rcases h4 : Ω.update h_borrow (.bot (.refMut 0 v.ty)) with _ | Ω₁
                    · simp [h4] at his
                    · simp only [Option.bind_some]
                      have habs1 : Ω₁.abs = Ωa.abs :=
                        (LLBCSharp.State.update_abs_eq_of_not_insideAbs hbn h4).trans heqa
                      exact update_bind_findAbs?_eq_of_map
                        (update_abs_map_eq_of_insideAbs hl_abs habs1) absId
                suffices hmain :
                    Option.casesOn (motive := fun _ => ITree (BaseE ⊕ₑ E) R)
                      ((Ω.update h_borrow (.bot (.refMut 0 v.ty))).bind fun Ω₁ =>
                        (Ω₁.update h_loan v).bind (·.findAbs? absId))
                      (k ρ)
                      (fun A' =>
                        Option.casesOn (ρ.getBack absId) ITree.ub fun backA =>
                          ITree.bind (m_v ρ) fun dv_v =>
                            k (ρ.setBack absId fun remVals =>
                              backA (List.map (lookupSlotDataVal
                                (((SlotKey.loan ℓ, eraseTyData τ), dv_v) :: A'.inSlotData.zip remVals))
                                A.inSlotData ++ remVals.drop A'.inSlotData.length))) =
                    Option.casesOn (motive := fun _ => ITree (BaseE ⊕ₑ E) R)
                      (match (if h_borrow.insideAbs then
                          (Ωa.update h_borrow (.bot (.refMut 0 v.ty))).bind fun Ω₁ =>
                            (Ω₁.update h_loan v).bind (·.findAbs? absId)
                        else
                          (Ωa.update h_loan v).bind (·.findAbs? absId)) with
                       | some A' => some (A, ℓ, τ, A')
                       | none => none)
                      (k ρ)
                      (fun r =>
                        Option.casesOn (ρ.getBack absId) ITree.ub fun backA =>
                          ITree.bind (m_v ρ) fun dv_v =>
                            k (ρ.setBack absId fun remVals =>
                              backA (List.map (lookupSlotDataVal
                                (((SlotKey.loan r.2.1, eraseTyData r.2.2.1), dv_v) :: r.2.2.2.inSlotData.zip remVals))
                                r.1.inSlotData ++ remVals.drop r.2.2.2.inSlotData.length))) by
                  refine Eq.trans ?_ hmain
                  cases Ω.update h_borrow (.bot (.refMut 0 v.ty))
                  · rfl
                  · rename_i Ω₁
                    dsimp only
                    simp only [Option.bind_some]
                    cases Ω₁.update h_loan v
                    · rfl
                    · rename_i Ω'
                      dsimp only
                      simp only [Option.bind_some]
                      cases Ω'.findAbs? absId
                      · rfl
                      · dsimp only
                        cases ρ.getBack absId <;> rfl
                rw [hres]
                cases (if h_borrow.insideAbs then
                    (Ωa.update h_borrow (.bot (.refMut 0 v.ty))).bind fun Ω₁ =>
                      (Ω₁.update h_loan v).bind (·.findAbs? absId)
                  else
                    (Ωa.update h_loan v).bind (·.findAbs? absId)) with
                | none => rfl
                | some A' => cases ρ.getBack absId <;> rfl
              | _ => simp
            | _ => simp

def applyReorgSplitPendingMultiAbsParts (abs : List RegionAbs) (bv? : Option LLBCSharp.Val)
    (absId : AbsId) (h_loan h_borrow : LLBCSharp.Hole)
    (τ_in : LLBCSharp.Ty) (targets : List LLBCSharp.SplitPendingTarget) :
    Option (RegionAbs × RegionAbs × List RegionAbs × LLBCSharp.Val × LLBCSharp.Val) :=
  let Ωa : State := { State.empty with abs := abs }
  let R_all := targets.flatMap LLBCSharp.SplitPendingTarget.R_reg
  match bv? with
  | some (.borrowMut _ v_gb) =>
    let v_outer := (LLBCSharp.splitPendingByTyDag R_all v_gb τ_in).1
    match Ωa.findAbs? absId with
    | some A_outer =>
      let oΩ₂ := if h_borrow.insideAbs then
        (Ωa.update h_borrow (.bot (.refMut 0 v_gb.ty))).bind (·.update h_loan v_outer)
      else
        Ωa.update h_loan v_outer
      match oΩ₂ with
      | some Ω₂ =>
        match Ω₂.findAbs? absId with
        | some A_outer' => some (A_outer, A_outer', Ω₂.abs, v_gb, v_outer)
        | none => none
      | none => none
    | none => none
  | _ => none

def applyReorgSplitPendingMultiITreeAux {E : Effect} {R_eff : Type}
    (abs : List RegionAbs) (m_v? : Option (SemEnv E → ITree (BaseE ⊕ₑ E) DataVal))
    (bv? : Option LLBCSharp.Val) (h_loan h_borrow : LLBCSharp.Hole)
    (ℓ : Loan) (τ_in : LLBCSharp.Ty) (targets : List LLBCSharp.SplitPendingTarget)
    (k : ContITree E R_eff) (ρ : SemEnv E) : ITree (BaseE ⊕ₑ E) R_eff :=
  let edgeChildTys := ({ State.empty with abs := abs } : State).edgeChildTysOf
  Option.casesOn m_v? (k ρ) fun m_v =>
    HoleRoot.casesOn h_loan.root (fun _ => k ρ) fun absId _ =>
      Option.casesOn (applyReorgSplitPendingMultiAbsParts abs bv? absId h_loan h_borrow τ_in targets) (k ρ) fun r =>
        let A_outer := r.1
        let A_outer' := r.2.1
        let abs₂ := r.2.2.1
        let v_gb := r.2.2.2.1
        let v_outer := r.2.2.2.2
        let Ω₂a : State := { State.empty with abs := abs₂ }
        let updatePipeBacks (ρ₀ : SemEnv E) : Option (SemEnv E) :=
          targets.foldlM (fun ρ_acc t =>
            match Ω₂a.findAbs? t.pipeId, ρ_acc.getBack t.pipeId with
            | some A_pipe, some backPipe =>
              let (_, pipe_vals, pipe_projs) := LLBCSharp.splitPendingByTyDag t.R_reg v_gb τ_in
              let A_pipe' : RegionAbs :=
                { A_pipe with
                  vals := A_pipe.vals ++ pipe_vals
                  projs := t.pre_p ++ t.suf_p ++ pipe_projs
                  noPureShr := A_pipe.noPureShr || !LLBCSharp.noShrPipeSymB t.R_reg v_gb }
              let backPipe' : BackClosure E := fun pipeInVals =>
                ITree.bind (backPipe pipeInVals) fun pipeOutVals =>
                  let oldOutTable := A_pipe.allOutSlotData.zip pipeOutVals
                  let dv_pending := match LLBCSharp.giveBackDataTyDag? t.R_reg τ_in with
                    | some dty => lookupSlotDataVal oldOutTable (.pending ℓ t.R_reg, dty)
                    | none => .lit .unit
                  let extraOut := LLBCSharp.pipeResolvedOutTableDag t.R_reg dv_pending v_gb τ_in
                  .ret (A_pipe'.allOutSlotData.map (lookupSlotDataVal (extraOut ++ oldOutTable)) ++
                    pipeOutVals.drop A_pipe.allOutSlotData.length)
              some (ρ_acc.setBack t.pipeId backPipe')
            | _, _ => none) ρ₀
        match ρ.getBack absId, updatePipeBacks ρ with
        | some backOuter, some ρ_pipes =>
          ITree.bind (m_v ρ) fun dv_v =>
            let backOuter' : BackClosure E := fun remVals =>
              let remTable := (A_outer'.allInSlotData edgeChildTys).zip remVals
              let dv_loan := LLBCSharp.outerMergeLoansVal remTable v_outer dv_v
              let fullTable := ((SlotKey.loan ℓ, eraseTyData τ_in), dv_loan) :: remTable
              let fullArgs := (A_outer.allInSlotData edgeChildTys).map (lookupSlotDataVal fullTable)
              backOuter (fullArgs ++ remVals.drop (A_outer'.allInSlotData edgeChildTys).length)
            k (ρ_pipes.setBack absId backOuter')
        | _, _ => ITree.ub

theorem applyReorgSplitPendingMultiITree_eq_aux {E : Effect} {R_eff : Type}
    (Ω : State) (h_loan h_borrow : LLBCSharp.Hole)
    (ℓ : Loan) (τ_in : LLBCSharp.Ty) (targets : List LLBCSharp.SplitPendingTarget)
    (k : ContITree E R_eff) (ρ : SemEnv E) :
    LLBCSharp.applyReorgSplitPendingMultiITree Ω h_loan h_borrow ℓ τ_in targets k ρ =
      applyReorgSplitPendingMultiITreeAux Ω.abs (holeToITreeState Ω h_borrow) (Ω.lookup h_borrow)
        h_loan h_borrow ℓ τ_in targets k ρ := by
  unfold LLBCSharp.applyReorgSplitPendingMultiITree applyReorgSplitPendingMultiITreeAux
    applyReorgSplitPendingMultiAbsParts
  have hedge : Ω.edgeChildTysOf = ({ State.empty with abs := Ω.abs } : State).edgeChildTysOf := by
    funext p c; exact edgeChildTysOf_eq_of_abs_eq rfl p c
  rw [hedge]
  cases holeToITreeState Ω h_borrow with
  | none => rfl
  | some m_v =>
    rcases hr : h_loan.root with _ | ⟨absId, _⟩
    · rfl
    · rcases hlk : Ω.lookup h_borrow with _ | sv
      · rfl
      · cases sv with
        | lit _ | rawPtr _ | left _ _ | right _ _ | pair _ _ | bot _ | loanMut _ _
        | loanShr _ _ | borrowShr _ _ | borrowRes _ _ | sym _ _ | symB _ _ | ignored _ => rfl
        | borrowMut _ v_gb =>
          dsimp only
          have hl_abs : h_loan.insideAbs = true := hole_insideAbs_of_root_abs hr
          let Ωa : State := { State.empty with abs := Ω.abs }
          have hfa : Ω.findAbs? absId = Ωa.findAbs? absId := rfl
          rw [hfa]
          cases Ωa.findAbs? absId with
          | none => rfl
          | some A_outer =>
            dsimp only
            let v_outer := (LLBCSharp.splitPendingByTyDag (targets.flatMap LLBCSharp.SplitPendingTarget.R_reg) v_gb τ_in).1
            have hmap :
                ((Ω.update h_borrow (.bot (.refMut 0 v_gb.ty))).bind (·.update h_loan v_outer)).map (·.abs) =
                ((if h_borrow.insideAbs then
                    (Ωa.update h_borrow (.bot (.refMut 0 v_gb.ty))).bind (·.update h_loan v_outer)
                  else
                    Ωa.update h_loan v_outer)).map (·.abs) := by
              by_cases hbi : h_borrow.insideAbs = true
              · simp only [hbi, ↓reduceIte]
                have hm1 := update_abs_map_eq_of_insideAbs (Ω₁ := Ω) (Ω₂ := Ωa) (w := .bot (.refMut 0 v_gb.ty)) hbi rfl
                rcases h1a : Ω.update h_borrow (.bot (.refMut 0 v_gb.ty)) with _ | Ω₁ <;>
                  rcases h1b : Ωa.update h_borrow (.bot (.refMut 0 v_gb.ty)) with _ | Ω₁'
                · rfl
                · simp [h1a, h1b] at hm1
                · simp [h1a, h1b] at hm1
                · simp only [h1a, h1b, Option.map_some] at hm1
                  exact update_abs_map_eq_of_insideAbs hl_abs (Option.some.inj hm1)
              · have hbn : h_borrow.insideAbs = false := Bool.eq_false_iff.mpr hbi
                simp only [hbn, Bool.false_eq_true, ↓reduceIte]
                have his : (Ω.update h_borrow (.bot (.refMut 0 v_gb.ty))).isSome = true :=
                  update_isSome_of_lookup_isSome (by simp [hlk])
                rcases h1 : Ω.update h_borrow (.bot (.refMut 0 v_gb.ty)) with _ | Ω₁
                · simp [h1] at his
                · have habs1 : Ω₁.abs = Ωa.abs :=
                    LLBCSharp.State.update_abs_eq_of_not_insideAbs (Ω := Ω) hbn h1
                  exact update_abs_map_eq_of_insideAbs hl_abs habs1
            rcases h1a : Ω.update h_borrow (.bot (.refMut 0 v_gb.ty)) with _ | Ω₁
            · rw [h1a] at hmap; dsimp only [Option.bind_none, Option.map_none] at hmap
              cases h2b : (if h_borrow.insideAbs then
                  (Ωa.update h_borrow (.bot (.refMut 0 v_gb.ty))).bind (·.update h_loan v_outer)
                else Ωa.update h_loan v_outer) with
              | none => rfl
              | some _ => rw [h2b] at hmap; simp at hmap
            · rw [h1a] at hmap; simp only [Option.bind_some] at hmap
              rcases h2a : Ω₁.update h_loan v_outer with _ | Ω₂ <;>
                rcases h2b : (if h_borrow.insideAbs then
                    (Ωa.update h_borrow (.bot (.refMut 0 v_gb.ty))).bind (·.update h_loan v_outer)
                  else Ωa.update h_loan v_outer) with _ | Ω₂'
              · dsimp only; rw [h2a]
              · rw [h2a, h2b] at hmap; simp at hmap
              · rw [h2a, h2b] at hmap; simp at hmap
              · rw [h2a, h2b] at hmap
                simp only [Option.map_some, Option.some.injEq] at hmap
                have hfind : ∀ a, Ω₂.findAbs? a = ({ State.empty with abs := Ω₂'.abs } : State).findAbs? a :=
                  fun a => findAbs?_eq_of_abs_eq hmap a
                dsimp only
                rw [h2a]
                dsimp only
                rw [hfind absId]
                have hfa2 : Ω₂'.findAbs? absId = ({ State.empty with abs := Ω₂'.abs } : State).findAbs? absId := rfl
                rw [hfa2]
                cases ({ State.empty with abs := Ω₂'.abs } : State).findAbs? absId with
                | none => rfl
                | some A_outer' =>
                  dsimp only
                  have hf : Ω₂.findAbs? = ({ State.empty with abs := Ω₂'.abs } : State).findAbs? :=
                    funext hfind
                  simp only [hf]
                  rfl

def applyReorgExpandSymPairITreeAux {E : Effect} {R : Type}
    (abs : List RegionAbs) (m_h? : Option (SemEnv E → ITree (BaseE ⊕ₑ E) DataVal))
    (σ σ₀ σ₁ : LLBCSharp.SymId) (τ₀ τ₁ : LLBCSharp.Ty)
    (k : ContITree E R) (ρ : SemEnv E) : ITree (BaseE ⊕ₑ E) R :=
  let m_h := m_h?.getD (fun _ => .ret (.lit .unit))
  ITree.bind (m_h ρ) fun
    | .pair dv₀ dv₁ =>
      let ρ₁ := (ρ.setVar (.sym σ₀) dv₀).setVar (.sym σ₁) dv₁
      match LLBCSharp.applyAbsBackWrap? σ (LLBCSharp.wrapBackExpandPair σ σ₀ σ₁ τ₀ τ₁) abs ρ₁ with
      | some ρ₂ => k ρ₂
      | none => ITree.ub
    | _ => ITree.ub

theorem applyReorgExpandSymPairITree_eq_aux {E : Effect} {R : Type}
    (Ω : State) (h : LLBCSharp.Hole) (σ σ₀ σ₁ : LLBCSharp.SymId) (τ₀ τ₁ : LLBCSharp.Ty)
    (k : ContITree E R) (ρ : SemEnv E) :
    LLBCSharp.applyReorgExpandSymPairITree Ω h σ σ₀ σ₁ τ₀ τ₁ k ρ =
      applyReorgExpandSymPairITreeAux Ω.abs (holeToITreeState Ω h) σ σ₀ σ₁ τ₀ τ₁ k ρ := rfl

def applyReorgExpandSymRefMutNestedITreeAux {E : Effect} {R_eff : Type}
    (abs : List RegionAbs) (m_h? : Option (SemEnv E → ITree (BaseE ⊕ₑ E) DataVal))
    (ownerId : AbsId) (ℓ : Loan) (σ σ₀ : LLBCSharp.SymId) (r : LLBC.RegionVar) (τ₀ : LLBCSharp.Ty)
    (k : ContITree E R_eff) (ρ : SemEnv E) : ITree (BaseE ⊕ₑ E) R_eff :=
  let edgeChildTys := ({ State.empty with abs := abs } : State).edgeChildTysOf
  let m_h := m_h?.getD (fun _ => .ret (.lit .unit))
  ITree.bind (m_h ρ) fun dv =>
    let ρ₁ := ρ.setVar (.sym σ₀) dv
    let wrapA (A : RegionAbs) (backA : BackClosure E) : BackClosure E :=
      let A_projs := A.expandSymRefMutNested σ σ₀ r
      let A' := if A.absId == ownerId then { A_projs with vals := A_projs.vals ++ [.loanMut ℓ τ₀] } else A_projs
      LLBCSharp.wrapBackExpandRefMutNested edgeChildTys ownerId ℓ σ σ₀ r A A' backA
    match LLBCSharp.applyAbsBackWrap? σ wrapA abs ρ₁ with
    | some ρ₂ => k ρ₂
    | none => ITree.ub

theorem applyReorgExpandSymRefMutNestedITree_eq_aux {E : Effect} {R_eff : Type}
    (Ω : State) (h : LLBCSharp.Hole) (ownerId : AbsId) (ℓ : Loan)
    (σ σ₀ : LLBCSharp.SymId) (r : LLBC.RegionVar) (τ₀ : LLBCSharp.Ty)
    (k : ContITree E R_eff) (ρ : SemEnv E) :
    LLBCSharp.applyReorgExpandSymRefMutNestedITree Ω h ownerId ℓ σ σ₀ r τ₀ k ρ =
      applyReorgExpandSymRefMutNestedITreeAux Ω.abs (holeToITreeState Ω h) ownerId ℓ σ σ₀ r τ₀ k ρ := by
  unfold LLBCSharp.applyReorgExpandSymRefMutNestedITree applyReorgExpandSymRefMutNestedITreeAux
  have hedge : Ω.edgeChildTysOf = ({ State.empty with abs := Ω.abs } : State).edgeChildTysOf := by
    funext p c; exact edgeChildTysOf_eq_of_abs_eq rfl p c
  rw [hedge]; rfl

theorem optCasesOn_some.{v, u} {α : Type u} {β : Sort v} (x : α) (n : β) (s : α → β) :
    @Option.casesOn.{v, u} α (fun _ => β) (some x) n s = s x := rfl

theorem optCasesOn_none.{v, u} {α : Type u} {β : Sort v} (n : β) (s : α → β) :
    @Option.casesOn.{v, u} α (fun _ => β) none n s = n := rfl

theorem holeRootCasesOn_id.{u} {β : Sort u} (i : LLBCSharp.Ident) (f : LLBCSharp.Ident → β)
    (g : AbsId → Nat → β) :
    @LLBCSharp.HoleRoot.casesOn.{u} (fun _ => β) (.id i) f g = f i := rfl

theorem holeRootCasesOn_abs.{u} {β : Sort u} (a : AbsId) (k : Nat) (f : LLBCSharp.Ident → β)
    (g : AbsId → Nat → β) :
    @LLBCSharp.HoleRoot.casesOn.{u} (fun _ => β) (.abs a k) f g = g a k := rfl

theorem ite_eq_of_dec_isTrue.{u} {α : Sort u} {c : Prop} {d : Decidable c}
    {hc : c} (hd : d = Decidable.isTrue hc) (t e : α) :
    @ite α c d t e = t := by
  subst hd; rfl

theorem ite_eq_of_dec_isFalse.{u} {α : Sort u} {c : Prop} {d : Decidable c}
    {hc : ¬ c} (hd : d = Decidable.isFalse hc) (t e : α) :
    @ite α c d t e = e := by
  subst hd; rfl

theorem semEnv_mk_congr {E : Effect} {v₁ v₂ : DataEnv} {b₁ b₂ : BackEnv E}
    (hv : v₁ = v₂) (hb : b₁ = b₂) :
    LLBCSharp.SemEnv.mk v₁ b₁ = LLBCSharp.SemEnv.mk v₂ b₂ := by
  subst hv; subst hb; rfl

theorem itree_bind_congr_lhs {E : Effect} {α β : Type} {t₁ t₂ : ITree E α}
    (h : t₁ = t₂) (k : α → ITree E β) :
    ITree.bind t₁ k = ITree.bind t₂ k := by
  subst h; rfl

def reduceCasesDiscrIdx? (e : Lean.Expr) : Option Nat :=
  match e.getAppFn with
  | .const ``Option.casesOn _ => if e.getAppNumArgs >= 5 then some 2 else none
  | .const ``Option.rec _ => if e.getAppNumArgs >= 5 then some 4 else none
  | .const ``LLBCSharp.HoleRoot.casesOn _ => if e.getAppNumArgs >= 4 then some 1 else none
  | .const ``LLBCSharp.HoleRoot.rec _ => if e.getAppNumArgs >= 4 then some 3 else none
  | _ => none

def absOpCongrs : Array (Lean.Name × Nat × Lean.Name) :=
  #[ (``LLBCSharp.State.updateAbsVals, 3, ``abs_updateAbsVals)
   , (``LLBCSharp.State.updateAbsProjs, 3, ``abs_updateAbsProjs)
   , (``LLBCSharp.State.updateAbs, 4, ``abs_updateAbs)
   , (``LLBCSharp.State.updateAbsNoPureShr, 3, ``abs_updateAbsNoPureShr)
   , (``LLBCSharp.State.pushAbs, 2, ``abs_pushAbs)
   , (``LLBCSharp.State.pushAbsList, 2, ``abs_pushAbsList)
   , (``LLBCSharp.State.removeAbs, 2, ``abs_removeAbs)
   , (``LLBCSharp.State.removeWaitsOnAll, 2, ``abs_removeWaitsOnAll)
   , (``LLBCSharp.State.rewriteWaitsOnAll, 3, ``abs_rewriteWaitsOnAll)
   , (``LLBCSharp.State.resolvePendingLoanProjs, 3, ``abs_resolvePendingLoanProjs)
   , (``LLBCSharp.State.expandSymPairProjs, 6, ``abs_expandSymPairProjs)
   , (``LLBCSharp.State.expandSymRefProjs, 7, ``abs_expandSymRefProjs)
   , (``LLBCSharp.State.expandSymRefMutNestedProjs, 7, ``abs_expandSymRefMutNestedProjs)
   , (``LLBCSharp.State.expandSymSumLeftProjs, 4, ``abs_expandSymSumLeftProjs)
   , (``LLBCSharp.State.expandSymSumRightProjs, 4, ``abs_expandSymSumRightProjs)
   , (``LLBCSharp.updateAbsListMulti, 4, ``abs_updateAbsListMulti) ]

partial def stripEnvFromStateAbs? (fuel : Nat) (st : Lean.Expr) :
    Lean.MetaM (Option (Lean.Expr × Lean.Expr)) := do
  if fuel == 0 then return none
  let sfn := st.getAppFn
  let sargs := st.getAppArgs
  if sfn.isConstOf ``LLBCSharp.State.set && sargs.size == 3 then
    let st₀ := sargs[0]!
    let k := sargs[1]!
    let w := sargs[2]!
    match ← stripEnvFromStateAbs? (fuel - 1) st₀ with
    | some (st', pf) =>
      return some (st', Lean.mkAppN (Lean.mkConst ``abs_set_eq) #[st₀, st', pf, k, w])
    | none =>
      return some (st₀, Lean.mkAppN (Lean.mkConst ``LLBCSharp.State.set_abs) #[st₀, k, w])
  if sfn.isConstOf ``LLBCSharp.State.erase && sargs.size == 2 then
    let st₀ := sargs[0]!
    let k := sargs[1]!
    match ← stripEnvFromStateAbs? (fuel - 1) st₀ with
    | some (st', pf) =>
      return some (st', Lean.mkAppN (Lean.mkConst ``abs_erase_eq) #[st₀, st', pf, k])
    | none =>
      return some (st₀, Lean.mkAppN (Lean.mkConst ``LLBCSharp.State.erase_abs) #[st₀, k])
  if sfn.isConstOf ``LLBCSharp.FunDecl.initSymState && sargs.size == 3 then
    let emptyEnv := Lean.mkApp (Lean.mkConst ``LLBCSharp.State.env) (Lean.mkConst ``LLBCSharp.State.empty)
    let st' := Lean.mkAppN (Lean.mkConst ``LLBCSharp.State.mk) #[emptyEnv, sargs[2]!]
    let pf := Lean.mkAppN (Lean.mkConst ``abs_initSymState) #[sargs[0]!, sargs[1]!, sargs[2]!]
    return some (st', pf)
  if sfn.isConstOf ``LLBCSharp.State.bindVars && sargs.size == 2 then
    let st₀ := sargs[0]!
    let vars := sargs[1]!
    match ← stripEnvFromStateAbs? (fuel - 1) st₀ with
    | some (st', pf) =>
      return some (st', Lean.mkAppN (Lean.mkConst ``abs_bindVars_eq) #[st₀, st', pf, vars])
    | none =>
      return some (st₀, Lean.mkAppN (Lean.mkConst ``LLBCSharp.State.abs_bindVars) #[st₀, vars])
  if sfn.isConstOf ``LLBCSharp.State.bindBotVars && sargs.size == 2 then
    let st₀ := sargs[0]!
    let vars := sargs[1]!
    match ← stripEnvFromStateAbs? (fuel - 1) st₀ with
    | some (st', pf) =>
      return some (st', Lean.mkAppN (Lean.mkConst ``abs_bindBotVars_eq) #[st₀, st', pf, vars])
    | none =>
      return some (st₀, Lean.mkAppN (Lean.mkConst ``LLBCSharp.State.abs_bindBotVars) #[st₀, vars])
  if sfn.isConstOf ``LLBCSharp.State.mk && sargs.size == 2 then
    let emptyEnv := Lean.mkApp (Lean.mkConst ``LLBCSharp.State.env) (Lean.mkConst ``LLBCSharp.State.empty)
    if sargs[0]! != emptyEnv then
      let st' := Lean.mkAppN sfn #[emptyEnv, sargs[1]!]
      let pf := Lean.mkAppN (Lean.mkConst ``abs_mk_env) #[sargs[0]!, sargs[1]!]
      return some (st', pf)
    return none
  for (opNm, nargs, thmNm) in absOpCongrs do
    if sfn.isConstOf opNm && sargs.size == nargs then
      let st₀ := sargs[0]!
      if let some (st', pf) ← stripEnvFromStateAbs? (fuel - 1) st₀ then
        let res := Lean.mkAppN sfn (sargs.set! 0 st')
        let mut thmArgs : Array Lean.Expr := #[st₀, st', pf]
        for j in [1:nargs] do
          thmArgs := thmArgs.push sargs[j]!
        return some (res, Lean.mkAppN (Lean.mkConst thmNm) thmArgs)
      return none
  for (opNm, nargs, thmNm) in
      #[ (``LLBCSharp.State.substLoan, 3, ``abs_substLoan)
       , (``LLBCSharp.State.substSym, 3, ``abs_substSym)
       , (``LLBCSharp.State.substSymB, 3, ``abs_substSymB)
       , (``LLBCSharp.State.substSymFast, 3, ``abs_substSymFast)
       , (``LLBCSharp.State.substLoanFast, 3, ``abs_substLoanFast)
       , (``LLBCSharp.State.substSymBFast, 3, ``abs_substSymBFast) ] do
    if sfn.isConstOf opNm && sargs.size == nargs then
      let st₀ := sargs[0]!
      if let some (st', pf) ← stripEnvFromStateAbs? (fuel - 1) st₀ then
        let res := Lean.mkAppN sfn (sargs.set! 0 st')
        let mut thmArgs : Array Lean.Expr := #[st₀, st', pf]
        for j in [1:nargs] do
          thmArgs := thmArgs.push sargs[j]!
        return some (res, Lean.mkAppN (Lean.mkConst thmNm) thmArgs)
      return none
  return none

partial def exprMentionsAnyConst (e : Lean.Expr) (pred : Lean.Name → Bool) : Bool :=
  let rec go (stack : List Lean.Expr) (seen : Std.HashSet Lean.Expr) : Bool :=
    match stack with
    | [] => false
    | cur :: rest =>
      if seen.contains cur then go rest seen
      else
        let seen := seen.insert cur
        match cur with
        | .const n _ => if pred n then true else go rest seen
        | .app f x => go (f :: x :: rest) seen
        | .lam _ ty b _ => go (ty :: b :: rest) seen
        | .forallE _ ty b _ => go (ty :: b :: rest) seen
        | .letE _ ty v b _ => go (ty :: v :: b :: rest) seen
        | .mdata _ b => go (b :: rest) seen
        | .proj _ _ s => go (s :: rest) seen
        | _ => go rest seen
  go [e] {}

def exprMentionsHeavyState (e : Lean.Expr) : Bool :=
  exprMentionsAnyConst e fun n =>
    n == ``LLBCSharp.State.set || n == ``LLBCSharp.State.erase ||
    n == ``LLBCSharp.FunDecl.initSymState

partial def normAbsListExpr (fuel : Nat) (e : Lean.Expr) : Lean.MetaM Lean.Meta.Simp.Result := do
  if fuel == 0 then return { expr := e }
  let fn := e.getAppFn
  let args := e.getAppArgs
  if fn.isConstOf ``LLBCSharp.State.abs && args.size == 1 then
    let mut eCur := e
    let mut pTot? : Option Lean.Expr := none
    if let some (st', pf) ← stripEnvFromStateAbs? 200 args[0]! then
      eCur := Lean.mkApp (Lean.mkConst ``LLBCSharp.State.abs) st'
      pTot? := some pf
    if eCur.isAppOfArity ``LLBCSharp.State.abs 1 && eCur.appArg!.isAppOfArity ``LLBCSharp.State.mk 2 then
      let absArg := eCur.appArg!.appArg!
      let rSub ← normAbsListExpr (fuel - 1) absArg
      if rSub.expr != absArg then
        if let some pfSub := rSub.proof? then
          let pfSub' ← Lean.Meta.mkExpectedTypeHint pfSub (← Lean.Meta.mkEq eCur rSub.expr)
          eCur := rSub.expr
          pTot? ← joinEqProofs pTot? (some pfSub')
      else
        let pfHead ← Lean.Meta.mkExpectedTypeHint (← Lean.Meta.mkEqRefl absArg) (← Lean.Meta.mkEq eCur absArg)
        eCur := absArg
        pTot? ← joinEqProofs pTot? (some pfHead)
    if !eCur.hasFVar && !eCur.hasLooseBVars && !exprMentionsHeavyState eCur then
      if let .step eVal pfCbv _ _ ← Lean.Meta.Tactic.Cbv.cbvEntry eCur then
        if eVal != eCur then
          eCur := eVal
          pTot? ← joinEqProofs pTot? (some pfCbv)
    return { expr := eCur, proof? := pTot? }
  if (fn.isConstOf ``List.map && args.size == 4) ||
     (fn.isConstOf ``List.filterMap && args.size == 4) ||
     (fn.isConstOf ``List.flatMap && args.size == 4) ||
     (fn.isConstOf ``List.filter && args.size == 3) then
    let idx := args.size - 1
    let mut cur := e
    let mut pTot? : Option Lean.Expr := none
    let r ← normAbsListExpr (fuel - 1) args[idx]!
    if let some prf := r.proof? then
      if r.expr != args[idx]! then
        if let some congPf ← congrArgAt? fn args idx r.expr prf then
          cur := Lean.mkAppN fn (args.set! idx r.expr)
          pTot? := some congPf
    if !cur.hasFVar && !cur.hasLooseBVars && !exprMentionsHeavyState cur then
      if let .step eVal pfCbv _ _ ← Lean.Meta.Tactic.Cbv.cbvEntry cur then
        if eVal != cur then
          cur := eVal
          pTot? ← joinEqProofs pTot? (some pfCbv)
    return { expr := cur, proof? := pTot? }
  if fn.isConstOf ``List.cons && args.size == 3 then
    let mut cur := e
    let mut pTot? : Option Lean.Expr := none
    let hd := args[1]!
    if !hd.getAppFn.isConstOf ``LLBCSharp.RegionAbs.mk && !hd.hasFVar && !hd.hasLooseBVars &&
       !exprMentionsHeavyState hd then
      if let .step hd' pfHd _ _ ← Lean.Meta.Tactic.Cbv.cbvEntry hd then
        if hd' != hd then
          if let some congPf ← congrArgAt? fn args 1 hd' pfHd then
            cur := Lean.mkAppN fn (args.set! 1 hd')
            pTot? := some congPf
    let cargs := cur.getAppArgs
    let r ← normAbsListExpr (fuel - 1) cargs[2]!
    if let some prf := r.proof? then
      if r.expr != cargs[2]! then
        if let some congPf ← congrArgAt? fn cargs 2 r.expr prf then
          cur := Lean.mkAppN fn (cargs.set! 2 r.expr)
          pTot? ← joinEqProofs pTot? (some congPf)
    return { expr := cur, proof? := pTot? }
  if fn.isConstOf ``List.append && args.size == 3 then
    let mut cur := e
    let mut pTot? : Option Lean.Expr := none
    for idx in [1, 2] do
      let cargs := cur.getAppArgs
      let r ← normAbsListExpr (fuel - 1) cargs[idx]!
      if let some prf := r.proof? then
        if r.expr != cargs[idx]! then
          if let some congPf ← congrArgAt? fn cargs idx r.expr prf then
            cur := Lean.mkAppN fn (cargs.set! idx r.expr)
            pTot? ← joinEqProofs pTot? (some congPf)
    if !cur.hasFVar && !cur.hasLooseBVars && !exprMentionsHeavyState cur then
      if let .step eVal pfCbv _ _ ← Lean.Meta.Tactic.Cbv.cbvEntry cur then
        if eVal != cur then
          cur := eVal
          pTot? ← joinEqProofs pTot? (some pfCbv)
    return { expr := cur, proof? := pTot? }
  if fn.isConstOf ``HAppend.hAppend && args.size == 6 then
    let mut cur := e
    let mut pTot? : Option Lean.Expr := none
    for idx in [4, 5] do
      let cargs := cur.getAppArgs
      let r ← normAbsListExpr (fuel - 1) cargs[idx]!
      if let some prf := r.proof? then
        if r.expr != cargs[idx]! then
          if let some congPf ← congrArgAt? fn cargs idx r.expr prf then
            cur := Lean.mkAppN fn (cargs.set! idx r.expr)
            pTot? ← joinEqProofs pTot? (some congPf)
    if !cur.hasFVar && !cur.hasLooseBVars && !exprMentionsHeavyState cur then
      if let .step eVal pfCbv _ _ ← Lean.Meta.Tactic.Cbv.cbvEntry cur then
        if eVal != cur then
          cur := eVal
          pTot? ← joinEqProofs pTot? (some pfCbv)
    return { expr := cur, proof? := pTot? }
  if !e.isAppOfArity ``List.nil 1 && !e.hasFVar && !e.hasLooseBVars && !exprMentionsHeavyState e then
    if let .step eVal pfCbv _ _ ← Lean.Meta.Tactic.Cbv.cbvEntry e then
      if eVal != e then
        return { expr := eVal, proof? := some pfCbv }
  return { expr := e }

partial def peelStateLookup? (stOrig holeE : Lean.Expr) :
    Lean.MetaM (Option (Lean.Expr × Lean.Expr)) := do
  if exprMentionsHeavyState holeE then return none
  let haExpr := Lean.mkApp (Lean.mkConst ``LLBCSharp.Hole.insideAbs) holeE
  let haRes? : Option (Bool × Lean.Expr) ← do
    match ← Lean.Meta.Tactic.Cbv.cbvEntry haExpr with
    | .step e' pf _ _ =>
      if e'.isConstOf ``Bool.false then pure (some (false, pf))
      else if e'.isConstOf ``Bool.true then pure (some (true, pf))
      else pure none
    | .rfl _ _ => pure none
  let some (isAbs, hPf) := haRes? | return none
  let mut stCur := stOrig
  let mut pLoop? : Option Lean.Expr := none
  if !isAbs then
    let rootExpr := Lean.mkApp (Lean.mkConst ``LLBCSharp.Hole.root) holeE
    let rootRes? : Option (Lean.Expr × Lean.Expr) ← do
      match ← Lean.Meta.Tactic.Cbv.cbvEntry rootExpr with
      | .step r' rPf _ _ =>
        if r'.isAppOfArity ``LLBCSharp.HoleRoot.id 1 then pure (some (r'.appArg!, rPf)) else pure none
      | .rfl _ _ => pure none
    for _ in [:200] do
      let sfn := stCur.getAppFn
      let sargs := stCur.getAppArgs
      if (absOpCongrs.any (fun p => sfn.isConstOf p.1 && sargs.size == p.2.1)) then
        let stNext := sargs[0]!
        let fieldRefl ← Lean.Meta.mkEqRefl (Lean.mkApp (Lean.mkConst ``LLBCSharp.State.env) stNext)
        let stepPf := Lean.mkAppN (Lean.mkConst ``lookup_eq_of_env_eq)
          #[holeE, stCur, stNext, hPf, fieldRefl]
        pLoop? ← joinEqProofs pLoop? (some stepPf)
        stCur := stNext
      else if sfn.isConstOf ``LLBCSharp.State.mk && sargs.size == 2 &&
              !sargs[1]!.isAppOfArity ``List.nil 1 then
        let nilAbs := Lean.mkApp (Lean.mkConst ``List.nil [Lean.Level.zero]) (Lean.mkConst ``LLBCSharp.RegionAbs)
        let stNext := Lean.mkAppN sfn #[sargs[0]!, nilAbs]
        let fieldRefl ← Lean.Meta.mkEqRefl (Lean.mkApp (Lean.mkConst ``LLBCSharp.State.env) stNext)
        let stepPf := Lean.mkAppN (Lean.mkConst ``lookup_eq_of_env_eq)
          #[holeE, stCur, stNext, hPf, fieldRefl]
        pLoop? ← joinEqProofs pLoop? (some stepPf)
        stCur := stNext
      else if sfn.isConstOf ``LLBCSharp.State.empty && sargs.size == 0 then
        let noneVal := Lean.mkApp (Lean.mkConst ``Option.none [Lean.Level.zero]) (Lean.mkConst ``LLBCSharp.Val)
        let stepPf := Lean.mkAppN (Lean.mkConst ``lookup_empty_not_insideAbs) #[holeE, hPf]
        pLoop? ← joinEqProofs pLoop? (some stepPf)
        return pLoop?.map (noneVal, ·)
      else if let some (iE, rootPf) := rootRes? then
        if sfn.isConstOf ``LLBCSharp.State.set && sargs.size == 3 then
          let stNext := sargs[0]!
          let jE := sargs[1]!
          let wE := sargs[2]!
          let beqExpr ← Lean.Meta.mkAppM ``BEq.beq #[iE, jE]
          match ← Lean.Meta.Tactic.Cbv.cbvEntry beqExpr with
          | .step bRes bPf _ _ =>
            if bRes.isConstOf ``Bool.false then
              let stepPf := Lean.mkAppN (Lean.mkConst ``lookup_set_ne_of_root)
                #[stNext, iE, jE, wE, holeE, rootPf, bPf]
              pLoop? ← joinEqProofs pLoop? (some stepPf)
              stCur := stNext
            else if bRes.isConstOf ``Bool.true then
              let stepPf := Lean.mkAppN (Lean.mkConst ``lookup_eq_lookupValAux_set_beq)
                #[stNext, iE, jE, wE, holeE, rootPf, bPf]
              pLoop? ← joinEqProofs pLoop? (some stepPf)
              let someW ← Lean.Meta.mkAppM ``Option.some #[wE]
              let rhs := Lean.mkAppN (Lean.mkConst ``lookupValAux) #[someW, holeE]
              return pLoop?.map (rhs, ·)
            else break
          | .rfl _ _ => break
        else if sfn.isConstOf ``LLBCSharp.State.erase && sargs.size == 2 then
          let stNext := sargs[0]!
          let jE := sargs[1]!
          let beqExpr ← Lean.Meta.mkAppM ``BEq.beq #[iE, jE]
          match ← Lean.Meta.Tactic.Cbv.cbvEntry beqExpr with
          | .step bRes bPf _ _ =>
            if bRes.isConstOf ``Bool.false then
              let stepPf := Lean.mkAppN (Lean.mkConst ``lookup_erase_ne_of_root)
                #[stNext, iE, jE, holeE, rootPf, bPf]
              pLoop? ← joinEqProofs pLoop? (some stepPf)
              stCur := stNext
            else if bRes.isConstOf ``Bool.true then
              let noneVal := Lean.mkApp (Lean.mkConst ``Option.none [Lean.Level.zero]) (Lean.mkConst ``LLBCSharp.Val)
              let stepPf := Lean.mkAppN (Lean.mkConst ``lookup_erase_eq_none_beq)
                #[stNext, iE, jE, holeE, rootPf, bPf]
              pLoop? ← joinEqProofs pLoop? (some stepPf)
              return pLoop?.map (noneVal, ·)
            else break
          | .rfl _ _ => break
        else break
      else break
  else
    if let some (st', pAbs) ← stripEnvFromStateAbs? 200 stCur then
      let stepPf := Lean.mkAppN (Lean.mkConst ``lookup_eq_of_insideAbs)
        #[holeE, stCur, st', hPf, pAbs]
      pLoop? ← joinEqProofs pLoop? (some stepPf)
      stCur := st'
  if stCur != stOrig then
    let rhs := Lean.mkAppN (Lean.mkConst ``LLBCSharp.State.lookup) #[stCur, holeE]
    return pLoop?.map (rhs, ·)
  return none

def exprMentionsSemEnvOrITree (e : Lean.Expr) : Bool :=
  exprMentionsAnyConst e fun n =>
    n == ``LLBCSharp.SemEnv || n == ``LLBCSharp.SemEnv.mk ||
    n == ``LLBCSharp.SemEnv.setVar || n == ``LLBCSharp.SemEnv.setBack ||
    n == ``LLBCSharp.SemEnv.setVarOpt || n == ``ITree ||
    n == ``ITree.bind || n == ``ITree.ret || n == ``ITree.later

partial def stripHeavyStateInExprAux
    (cache : IO.Ref (Std.HashMap Lean.Expr Lean.Meta.Simp.Result))
    (fuel : Nat) (e : Lean.Expr) : Lean.MetaM Lean.Meta.Simp.Result := do
  if fuel == 0 || !exprMentionsHeavyState e || e.hasLooseBVars then
    return { expr := e }
  if !e.hasFVar then
    let c ← cache.get
    if let some res := c[e]? then return res
    if c.size > 400 then return { expr := e }
  let save (res : Lean.Meta.Simp.Result) : Lean.MetaM Lean.Meta.Simp.Result := do
    if !e.hasFVar then
      cache.modify (·.insert e res)
    return res
  let fn := e.getAppFn
  let args := e.getAppArgs
  if fn.isConstOf ``LLBCSharp.State.abs && args.size == 1 then
    let r0 ← normAbsListExpr 200 e
    if r0.expr != e then
      if exprMentionsHeavyState r0.expr then
        let r1 ← stripHeavyStateInExprAux cache (fuel - 1) r0.expr
        if r1.expr != r0.expr then
          let pf? ← joinEqProofsKnown (← Lean.Meta.inferType e) e r0.expr r1.expr r0.proof? r1.proof?
          return ← save { expr := r1.expr, proof? := pf? }
      return ← save r0
  if fn.isConstOf ``LLBCSharp.State.findAbs? && args.size == 2 then
    if let some (st', pf) ← stripEnvFromStateAbs? 200 args[0]! then
      let res := Lean.mkAppN fn (args.set! 0 st')
      let prf := Lean.mkAppN (Lean.mkConst ``findAbs?_eq_of_abs_eq) #[args[0]!, st', pf, args[1]!]
      return ← save { expr := res, proof? := some prf }
  if fn.isConstOf ``LLBCSharp.State.edgeChildTysOf && args.size == 3 then
    if let some (st', pf) ← stripEnvFromStateAbs? 200 args[0]! then
      let res := Lean.mkAppN fn (args.set! 0 st')
      let prf := Lean.mkAppN (Lean.mkConst ``edgeChildTysOf_eq_of_abs_eq) #[args[0]!, st', pf, args[1]!, args[2]!]
      return ← save { expr := res, proof? := some prf }
  if fn.isConstOf ``LLBCSharp.State.lookup && args.size == 2 then
    if exprMentionsHeavyState args[1]! then
      let rh ← stripHeavyStateInExprAux cache (fuel - 1) args[1]!
      let rh2 ←
        if !exprMentionsHeavyState rh.expr then
          try
            match ← Lean.Meta.Tactic.Cbv.cbvEntry rh.expr with
            | .step e' pf _ _ =>
              let pfTot ← joinEqProofsKnown (← Lean.Meta.inferType e') args[1]! rh.expr e' rh.proof? (some pf)
              pure { expr := e', proof? := pfTot : Lean.Meta.Simp.Result }
            | .rfl _ _ => pure rh
          catch _ => pure rh
        else pure rh
      if rh2.expr != args[1]! then
        let curE := Lean.mkAppN fn (args.set! 1 rh2.expr)
        let mut p1? : Option Lean.Expr := none
        if let some ph := rh2.proof? then
          p1? ← congrArgAt? fn args 1 rh2.expr ph
        if let some (rhs, prf) ← peelStateLookup? args[0]! rh2.expr then
          let pTot? ← joinEqProofsKnown (← Lean.Meta.inferType rhs) e curE rhs p1? (some prf)
          return ← save { expr := rhs, proof? := pTot? }
        return ← save { expr := curE, proof? := p1? }
    if let some (rhs, prf) ← peelStateLookup? args[0]! args[1]! then
      return ← save { expr := rhs, proof? := some prf }
  if e.isApp then
    let mut curArgs := args
    let mut cur := e
    let mut pTot? : Option Lean.Expr := none
    let eTy ← Lean.Meta.inferType e
    for i in [:args.size] do
      let a := curArgs[i]!
      if exprMentionsHeavyState a && !a.hasLooseBVars then
        let prefixFn := Lean.mkAppN fn (curArgs.extract 0 i)
        let prefixTy ← Lean.Meta.whnf (← Lean.Meta.inferType prefixFn)
        let nonDep := match prefixTy with
          | .forallE _ _ body _ => !body.hasLooseBVars
          | _ => false
        if nonDep then
          let ra ← stripHeavyStateInExprAux cache (fuel - 1) a
          if ra.expr != a then
            match ra.proof? with
            | none =>
              curArgs := curArgs.set! i ra.expr
              cur := Lean.mkAppN fn curArgs
            | some pf =>
              if let some congPf ← congrArgAt? fn curArgs i ra.expr pf then
                let old := cur
                curArgs := curArgs.set! i ra.expr
                cur := Lean.mkAppN fn curArgs
                pTot? ← joinEqProofsKnown eTy e old cur pTot? (some congPf)
    return ← save { expr := cur, proof? := pTot? }
  if let .lam nm ty b bi := e then
    if exprMentionsHeavyState b then
      return ← save (← Lean.Meta.withLocalDecl nm bi ty fun x => do
        let bx := b.instantiate1 x
        let rb ← stripHeavyStateInExprAux cache (fuel - 1) bx
        if rb.expr != bx then
          let e' ← Lean.Meta.mkLambdaFVars #[x] rb.expr
          match rb.proof? with
          | none => return { expr := e' }
          | some pbx =>
            let pfLam ← Lean.Meta.mkLambdaFVars #[x] pbx
            let pf ← Lean.Meta.mkAppM ``funext #[pfLam]
            return { expr := e', proof? := some pf }
        return { expr := e })
  return ← save { expr := e }

def stripHeavyStateInExpr (fuel : Nat) (e : Lean.Expr) : Lean.MetaM Lean.Meta.Simp.Result := do
  let cache ← IO.mkRef ({} : Std.HashMap Lean.Expr Lean.Meta.Simp.Result)
  stripHeavyStateInExprAux cache fuel e

partial def reduceProdProjs (e : Lean.Expr) : Lean.Expr :=
  match e with
  | .proj ``Prod 0 s =>
    let s' := reduceProdProjs s
    if s'.isAppOfArity ``Prod.mk 4 then s'.getAppArgs[2]! else .proj ``Prod 0 s'
  | .proj ``Prod 1 s =>
    let s' := reduceProdProjs s
    if s'.isAppOfArity ``Prod.mk 4 then s'.getAppArgs[3]! else .proj ``Prod 1 s'
  | .app .. =>
    let fn := e.getAppFn
    let args := e.getAppArgs
    if fn.isConstOf ``Prod.fst && args.size == 3 then
      let s' := reduceProdProjs args[2]!
      if s'.isAppOfArity ``Prod.mk 4 then s'.getAppArgs[2]!
      else Lean.mkAppN fn (args.set! 2 s')
    else if fn.isConstOf ``Prod.snd && args.size == 3 then
      let s' := reduceProdProjs args[2]!
      if s'.isAppOfArity ``Prod.mk 4 then s'.getAppArgs[3]!
      else Lean.mkAppN fn (args.set! 2 s')
    else
      Lean.mkAppN (reduceProdProjs fn) (args.map reduceProdProjs)
  | .mdata md b => .mdata md (reduceProdProjs b)
  | _ => e

partial def normPureCbv (e : Lean.Expr) : Lean.MetaM Lean.Meta.Simp.Result := do
  if e.hasFVar || e.hasLooseBVars || exprMentionsSemEnvOrITree e then
    return { expr := e }
  let mut cur := e
  let mut pTot? : Option Lean.Expr := none
  if exprMentionsHeavyState cur then
    let rStrip ← stripHeavyStateInExpr 40 cur
    if rStrip.expr != cur then
      cur := rStrip.expr
      pTot? := rStrip.proof?
  if exprMentionsHeavyState cur then
    return { expr := cur, proof? := pTot? }
  try
    match ← Lean.Meta.Tactic.Cbv.cbvEntry cur with
    | .step e' pf _ _ =>
      let pFinal? ← joinEqProofsKnown (← Lean.Meta.inferType e') e cur e' pTot? (some pf)
      return { expr := e', proof? := pFinal? }
    | .rfl _ _ => return { expr := cur, proof? := pTot? }
  catch _ =>
    return { expr := cur, proof? := pTot? }

partial def isPureCbvTy (ty : Lean.Expr) : Bool :=
  if ty.isForall || ty.isSort then false
  else
    let fn := ty.getAppFn
    let args := ty.getAppArgs
    if fn.isConstOf ``Bool || fn.isConstOf ``Nat || fn.isConstOf ``Int ||
       fn.isConstOf ``String || fn.isConstOf ``Unit || fn.isConstOf ``PUnit ||
       fn.isConstOf ``LLBC.Lit || fn.isConstOf ``LLBC.DataVal || fn.isConstOf ``LLBC.DataTy ||
       fn.isConstOf ``LLBC.Ty || fn.isConstOf ``LLBC.Var ||
       fn.isConstOf ``LLBC.RegionVar || fn.isConstOf ``LLBC.Loan ||
       fn.isConstOf ``LLBC.Place || fn.isConstOf ``LLBC.Operand || fn.isConstOf ``LLBC.Rval ||
       fn.isConstOf ``LLBCSharp.Ty || fn.isConstOf ``LLBCSharp.DataTy ||
       fn.isConstOf ``LLBCSharp.Unnamed || fn.isConstOf ``LLBCSharp.AbsProj ||
       fn.isConstOf ``LLBCSharp.VarKey || fn.isConstOf ``LLBCSharp.DataEnv ||
       fn.isConstOf ``LLBCSharp.RegionAbs || fn.isConstOf ``LLBCSharp.ProjReleaseLink ||
       fn.isConstOf ``LLBCSharp.SlotKey || fn.isConstOf ``LLBCSharp.AbsId ||
       fn.isConstOf ``LLBCSharp.SymId || fn.isConstOf ``LLBCSharp.Place ||
       fn.isConstOf ``LLBCSharp.Operand || fn.isConstOf ``LLBCSharp.Rval ||
       fn.isConstOf ``LLBCSharp.Val || fn.isConstOf ``LLBCSharp.Hole ||
       fn.isConstOf ``LLBCSharp.SplitPendingTarget then
      true
    else if (fn.isConstOf ``List || fn.isConstOf ``Option) && args.size == 1 then
      isPureCbvTy args[0]!
    else if (fn.isConstOf ``Prod || fn.isConstOf ``Sum) && args.size == 2 then
      isPureCbvTy args[0]! && isPureCbvTy args[1]!
    else
      false

def isSemArgNormConst (n : Lean.Name) : Bool :=
  n == ``LLBCSharp.applyProjLinksITree ||
  n == ``LLBCSharp.applyProjLinksNestedITree ||
  n == ``LLBCSharp.applyPendingLoanWrapsITree ||
  n == ``LLBCSharp.applyChildOutsITree ||
  n == ``LLBCSharp.applyAbsBackWrap? ||
  n == ``LLBCSharp.applyReorgEndAbsITree ||
  n == ``LLBCSharp.applyReorgEndAbsNestedITree ||
  n == ``LLBCSharp.applyReorgEndMutITree ||
  n == ``LLBCSharp.applyReorgEndShrLoanITree ||
  n == ``LLBCSharp.applyAssignITree ||
  n == ``LLBCSharp.applyCallSymbolicITree ||
  n == ``LLBCSharp.applyCallSymbolicDagITree ||
  n == ``LLBCSharp.applyCallSymbolicWithPanicITree ||
  n == ``LLBCSharp.applyCallSymbolicDagWithPanicITree ||
  n == ``LLBCSharp.runCallOkBranch ||
  n == ``LLBCSharp.runCallDagOkBranch ||
  n == ``LLBCSharp.bindDefaultCallBacks ||
  n == ``LLBCSharp.bindCallBacks ||
  n == ``LLBCSharp.bindCallBacksNestedAux ||
  n == ``LLBCSharp.bindStaticCallBacks ||
  n == ``LLBCSharp.bindCallBacksFor ||
  n == ``LLBCSharp.bindCallPanicBacksFor ||
  n == ``LLBCSharp.bindCallPanicBacksNestedAux ||
  n == ``LLBCSharp.bindCallBacksDagAux ||
  n == ``LLBCSharp.bindCallBacksDagFor ||
  n == ``LLBCSharp.bindCallPanicBacksDagFor ||
  n == ``LLBCSharp.bindCallPanicBacksDagAux ||
  n == ``LLBCSharp.evalHoleITree ||
  n == ``LLBCSharp.holeUpdateITree ||
  n == ``LLBCSharp.holeToITreeState ||
  n == ``LLBCSharp.translatePlaceUpdateITree ||
  n == ``LLBCSharp.translateOperandITree ||
  n == ``LLBCSharp.SemEnv.getVar ||
  n == ``LLBCSharp.SemEnv.getBack ||
  n == ``LLBCSharp.SemEnv.setBack ||
  n == ``LLBCSharp.SemEnv.setVar ||
  n == ``LLBCSharp.SemEnv.setVarOpt ||
  n == ``LLBCSharp.BackEnv.set ||
  n == ``LLBCSharp.BackEnv.lookup? ||
  n == ``LLBCSharp.bindEndAbsPairs ||
  n == ``LLBCSharp.bindValSymsValITree ||
  n == ``LLBCSharp.EvalArgsListITree

partial def isNormalizedBackList (e : Lean.Expr) : Bool :=
  if e.isFVar || e.isAppOfArity ``List.nil 1 then true
  else if e.isAppOfArity ``List.cons 3 then
    let hd := e.appFn!.appArg!
    let tl := e.appArg!
    hd.isAppOfArity ``Prod.mk 4 &&
      (let k := hd.appFn!.appArg!;
       k.isAppOf ``OfNat.ofNat || k.isConstOf ``Nat.zero || k.isAppOf ``Nat.succ) &&
      isNormalizedBackList tl
  else false

def isFinalContConst (n : Lean.Name) : Bool :=
  n == ``LLBCSharp.finalContITree || n == ``LLBCSharp.finalContPanicITree ||
  n == ``LLBCSharp.finalContNestedITree || n == ``LLBCSharp.finalContNestedPanicITree ||
  n == ``LLBCSharp.finalContDagITree || n == ``LLBCSharp.finalContDagPanicITree

def findContArgIdx? (fn : Lean.Expr) (args : Array Lean.Expr) :
    Option (Nat × Option Nat × Option Lean.Expr) :=
  if let .const n _ := fn then
    if isITreeStop n || isFinalContConst n then
      none
    else if args.size < 4 then none
    else
      let kIdx := args.size - 2
      let kFn := args[kIdx]!.getAppFn
      let kIsFinal := match kFn with | .const kn _ => isFinalContConst kn | _ => false
      if args[kIdx]!.isFVar || args[kIdx]!.hasLooseBVars || kIsFinal then
        none
      else if n == ``LLBCSharp.applyAssignITree && args.size == 10 then
        let kTy := Lean.mkApp2 (Lean.mkConst ``LLBCSharp.ContITree) args[0]! args[1]!
        some (8, (if !args[2]!.isFVar then some 2 else none), some kTy)
      else if (n == ``LLBCSharp.applyCallSymbolicDagITree || n == ``LLBCSharp.applyCallSymbolicITree) &&
          args.size == 14 then
        let kTy := Lean.mkApp2 (Lean.mkConst ``LLBCSharp.ContITree) args[0]! args[1]!
        some (12, (if !args[3]!.isFVar then some 3 else none), some kTy)
      else if n == ``LLBCSharp.applyReorgEndMutITree ||
         n == ``applyReorgEndMutITreeAux ||
         n == ``LLBCSharp.applyReorgEndShrLoanITree ||
         n == ``LLBCSharp.applyReorgExpandPairITree ||
         n == ``LLBCSharp.applyReorgEndAbsITree ||
         n == ``LLBCSharp.applyReorgEndAbsNestedITree ||
         n == ``LLBCSharp.applyReorgSplitPendingMutITree ||
         n == ``LLBCSharp.applyReorgSplitPendingMultiITree ||
         n == ``applyReorgSplitPendingMultiITreeAux ||
         n == ``LLBCSharp.applyReorgExpandSymPairITree ||
         n == ``applyReorgExpandSymPairITreeAux ||
         n == ``LLBCSharp.applyReorgExpandSymRefMutITree ||
         n == ``LLBCSharp.applyReorgExpandSymRefMutNestedITree ||
         n == ``applyReorgExpandSymRefMutNestedITreeAux ||
         n == ``LLBCSharp.applyReorgExpandSymRefITree then
        let kTy := Lean.mkApp2 (Lean.mkConst ``LLBCSharp.ContITree) args[0]! args[1]!
        some (kIdx, none, some kTy)
      else if n == ``LLBCSharp.initSymWrapITree && args.size >= 6 then
        let eEff := args[0]!
        let resTy := Lean.mkApp (Lean.mkConst ``LLBCSharp.FnOutcome) eEff
        let kTy := Lean.mkApp2 (Lean.mkConst ``LLBCSharp.ContITree) eEff resTy
        some (kIdx, none, some kTy)
      else none
  else none

mutual

partial def normBackListProof (fuel : Nat) (e : Lean.Expr) : Lean.MetaM Lean.Meta.Simp.Result := do
  if fuel == 0 || isNormalizedBackList e then return { expr := e }
  let r ← whnfITreeCbv fuel e
  let cur := r.expr
  let fn := cur.getAppFn
  let args := cur.getAppArgs
  if fn.isConstOf ``List.cons && args.size == 3 then
    let mut curE := cur
    let mut pTot? := r.proof?
    let eTy ← Lean.Meta.inferType e
    let hd := args[1]!
    let rHd ← whnfITreeCbv (fuel / 2) hd
    if rHd.expr != hd then
      match rHd.proof? with
      | none =>
        curE := Lean.mkAppN fn (curE.getAppArgs.set! 1 rHd.expr)
      | some pHd =>
        if let some cPf ← congrArgAt? fn curE.getAppArgs 1 rHd.expr pHd then
          let old := curE
          curE := Lean.mkAppN fn (curE.getAppArgs.set! 1 rHd.expr)
          pTot? ← joinEqProofsKnown eTy e old curE pTot? (some cPf)
    let hd2 := curE.getAppArgs[1]!
    if hd2.isAppOfArity ``Prod.mk 4 then
      let pArgs := hd2.getAppArgs
      let rId ← normPureCbv pArgs[2]!
      if rId.expr != pArgs[2]! then
        if let some pId := rId.proof? then
          if let some cPair ← congrArgAt? hd2.getAppFn pArgs 2 rId.expr pId then
            let newPair := Lean.mkAppN hd2.getAppFn (pArgs.set! 2 rId.expr)
            if let some cCons ← congrArgAt? fn curE.getAppArgs 1 newPair cPair then
              let old := curE
              curE := Lean.mkAppN fn (curE.getAppArgs.set! 1 newPair)
              pTot? ← joinEqProofsKnown eTy e old curE pTot? (some cCons)
    let cArgs := curE.getAppArgs
    let rTl ← normBackListProof (fuel - 1) cArgs[2]!
    if rTl.expr != cArgs[2]! then
      match rTl.proof? with
      | none =>
        curE := Lean.mkAppN fn (cArgs.set! 2 rTl.expr)
      | some pTl =>
        if let some cPf ← congrArgAt? fn cArgs 2 rTl.expr pTl then
          let old := curE
          curE := Lean.mkAppN fn (cArgs.set! 2 rTl.expr)
          pTot? ← joinEqProofsKnown eTy e old curE pTot? (some cPf)
    return { expr := curE, proof? := pTot? }
  return r

partial def normSemEnvFast (fuel : Nat) (ρ : Lean.Expr) : Lean.MetaM Lean.Meta.Simp.Result := do
  let rMk ← whnfITreeCbv fuel ρ
  let cur := rMk.expr
  if cur.isAppOfArity ``LLBCSharp.SemEnv.mk 3 then
    let args := cur.getAppArgs
    let effE := args[0]!
    let varsE := args[1]!
    let backsE := args[2]!
    let varsE0 := reduceProdProjs varsE
    let rVars0 ←
      if exprMentionsSemEnvOrITree varsE0 then whnfITreeCbv (fuel / 2) varsE0
      else pure { expr := varsE0 }
    let rVars1 ← normPureCbv (reduceProdProjs rVars0.expr)
    let vars' := rVars1.expr
    let pVars? ← joinEqProofsKnown (← Lean.Meta.inferType varsE) varsE rVars0.expr vars' rVars0.proof? rVars1.proof?
    let rBacks ← normBackListProof (fuel / 2) backsE
    if vars' != varsE || rBacks.expr != backsE then
      let resE := Lean.mkApp3 (Lean.mkConst ``LLBCSharp.SemEnv.mk) effE vars' rBacks.expr
      let pStep? ← match pVars?, rBacks.proof? with
        | none, none => pure none
        | pv?, pb? => do
          let pv ← match pv? with | some p => pure p | none => Lean.Meta.mkEqRefl varsE
          let pb ← match pb? with | some p => pure p | none => Lean.Meta.mkEqRefl backsE
          let pv' ← Lean.Meta.mkExpectedTypeHint pv (← Lean.Meta.mkEq varsE vars')
          let pb' ← Lean.Meta.mkExpectedTypeHint pb (← Lean.Meta.mkEq backsE rBacks.expr)
          pure (some (Lean.mkAppN (Lean.mkConst ``semEnv_mk_congr)
            #[effE, varsE, vars', backsE, rBacks.expr, pv', pb']))
      let ρTy ← Lean.Meta.inferType ρ
      let pTot? ← joinEqProofsKnown ρTy ρ cur resE rMk.proof? pStep?
      return { expr := resE, proof? := pTot? }
  return rMk

partial def whnfITreeCbv (fuel : Nat) (e : Lean.Expr) : Lean.MetaM Lean.Meta.Simp.Result := do
  let mut cur := e
  let mut pTot? : Option Lean.Expr := none
  for _ in [:fuel] do
    if cur.getAppFn.isLambda then
      cur := cur.headBeta
      continue
    if let .proj sn idx s := cur then
      if sn == ``LLBCSharp.SemEnv && !s.isFVar && !s.isAppOfArity ``LLBCSharp.SemEnv.mk 3 then
        let rs ← normSemEnvFast (fuel / 2) s
        if rs.expr != s then
          let next := Lean.Expr.proj sn idx rs.expr
          match rs.proof? with
          | none => cur := next; continue
          | some pf =>
            let sTy ← Lean.Meta.inferType s
            let f ← Lean.Meta.withLocalDeclD `s sTy fun x =>
              Lean.Meta.mkLambdaFVars #[x] (Lean.Expr.proj sn idx x)
            let congPf ← Lean.Meta.mkCongrArg f pf
            let curOld := cur
            cur := next
            pTot? ← joinEqProofsKnown (← Lean.Meta.inferType cur) e curOld cur pTot? (some congPf)
            continue
    let fnPre := cur.getAppFn
    if (fnPre.isConstOf ``LLBCSharp.SemEnv.vars || fnPre.isConstOf ``LLBCSharp.SemEnv.backs) &&
       cur.getAppNumArgs == 2 then
      let args := cur.getAppArgs
      let s := args[1]!
      if !s.isFVar && !s.isAppOfArity ``LLBCSharp.SemEnv.mk 3 then
        let rs ← normSemEnvFast (fuel / 2) s
        if rs.expr != s then
          match rs.proof? with
          | none => cur := Lean.mkAppN fnPre (args.set! 1 rs.expr); continue
          | some pf =>
            if let some congPf ← congrArgAt? fnPre args 1 rs.expr pf then
              let curOld := cur
              cur := Lean.mkAppN fnPre (args.set! 1 rs.expr)
              pTot? ← joinEqProofsKnown (← Lean.Meta.inferType cur) e curOld cur pTot? (some congPf)
              continue
    if fnPre.isConstOf ``ite && cur.getAppNumArgs == 5 then
      let args := cur.getAppArgs
      let dec := args[2]!
      if !dec.hasFVar && !dec.hasLooseBVars && !exprMentionsHeavyState dec && !exprMentionsSemEnvOrITree dec then
        let rDec ← normPureCbv dec
        let d0 := rDec.expr.consumeMData
        if d0.isAppOfArity ``Decidable.isTrue 2 then
          let next := args[3]!
          let hd ← match rDec.proof? with | some pf => pure pf | none => Lean.Meta.mkEqRefl dec
          let prf := Lean.mkAppN (Lean.mkConst ``ite_eq_of_dec_isTrue fnPre.constLevels!)
            #[args[0]!, args[1]!, dec, d0.appArg!, hd, args[3]!, args[4]!]
          let curOld := cur
          cur := next
          pTot? ← joinEqProofsKnown (← Lean.Meta.inferType cur) e curOld cur pTot? (some prf)
          continue
        if d0.isAppOfArity ``Decidable.isFalse 2 then
          let next := args[4]!
          let hd ← match rDec.proof? with | some pf => pure pf | none => Lean.Meta.mkEqRefl dec
          let prf := Lean.mkAppN (Lean.mkConst ``ite_eq_of_dec_isFalse fnPre.constLevels!)
            #[args[0]!, args[1]!, dec, d0.appArg!, hd, args[3]!, args[4]!]
          let curOld := cur
          cur := next
          pTot? ← joinEqProofsKnown (← Lean.Meta.inferType cur) e curOld cur pTot? (some prf)
          continue
    if (← Lean.Meta.matchMatcherApp? cur (alsoCasesOn := true)).isNone &&
       (reduceCasesDiscrIdx? cur).isNone then
      cur ← Lean.Meta.withConfig (fun cfg => { cfg with zetaHave := true }) (Lean.Meta.whnfCore cur)
    let fn := cur.getAppFn
    if fn.isFVar then return { expr := cur, proof? := pTot? }
    if let .const n _ := fn then
      if isITreeStop n || n == ``LLBCSharp.SemEnv.mk ||
         n == ``List.nil || n == ``List.cons ||
         n == ``Option.none || n == ``Option.some || n == ``Prod.mk ||
         n == ``Sum.inl || n == ``Sum.inr then
        return { expr := cur, proof? := pTot? }
      if (findContArgIdx? fn cur.getAppArgs).isSome then
        return { expr := cur, proof? := pTot? }
      if (n == ``LLBCSharp.translateOperandITree || n == ``LLBCSharp.translatePlaceITree) &&
         cur.getAppNumArgs == 4 &&
         (!cur.getAppArgs[1]!.isFVar ||
          (cur.getAppArgs[3]!.isAppOfArity ``LLBCSharp.SemEnv.mk 3 &&
           !cur.getAppArgs[3]!.getAppArgs[2]!.isFVar)) then
        return { expr := cur, proof? := pTot? }
      if n == ``LLBCSharp.applyProjLinksITree && cur.getAppNumArgs == 4 then
        let args := cur.getAppArgs
        if args[2]!.consumeMData.isAppOfArity ``List.nil 1 then
          let res ← Lean.Meta.mkAppM ``Option.some #[args[3]!]
          let prf ← Lean.Meta.mkAppM ``applyProjLinksITree_nil_eq_local #[args[1]!, args[3]!]
          let curOld := cur
          cur := res
          pTot? ← joinEqProofsKnown (← Lean.Meta.inferType cur) e curOld cur pTot? (some prf)
          continue
      if n == ``LLBCSharp.applyProjLinksNestedITree && cur.getAppNumArgs == 6 then
        let args := cur.getAppArgs
        let linksE := args[4]!
        let linksR ←
          if !linksE.hasFVar && !linksE.hasLooseBVars && !exprMentionsHeavyState linksE then
            normPureCbv linksE
          else
            whnfITreeCbv (fuel / 2) linksE
        if linksR.expr.consumeMData.isAppOfArity ``List.nil 1 then
          let mut prfNil := Lean.mkAppN (Lean.mkConst ``applyProjLinksNestedITree_nil_eq_local)
            #[args[0]!, args[1]!, args[2]!, args[3]!, args[5]!]
          if linksR.expr != linksE then
            if let some lp := linksR.proof? then
              if let some congPf ← congrArgAt? fn args 4 linksR.expr lp then
                prfNil ← fastEqTrans congPf prfNil
          if linksR.proof?.isSome || linksR.expr == linksE then
            let curOld := cur
            cur ← Lean.Meta.mkAppM ``Option.some #[args[5]!]
            pTot? ← joinEqProofsKnown (← Lean.Meta.inferType cur) e curOld cur pTot? (some prfNil)
            continue
      if n == ``LLBCSharp.applyReorgEndMutITree && cur.getAppNumArgs == 7 then
        let args := cur.getAppArgs
        let prf ← Lean.Meta.mkAppM ``applyReorgEndMutITree_eq_aux
          #[args[2]!, args[3]!, args[4]!, args[5]!, args[6]!]
        let curOld := cur
        cur := Lean.mkAppN (Lean.mkConst ``applyReorgEndMutITreeAux fn.constLevels!) args
        pTot? ← joinEqProofsKnown (← Lean.Meta.inferType cur) e curOld cur pTot? (some prf)
        continue
      if n == ``LLBCSharp.applyReorgExpandSymPairITree && cur.getAppNumArgs == 11 then
        let args := cur.getAppArgs
        let prf ← Lean.Meta.mkAppM ``applyReorgExpandSymPairITree_eq_aux
          #[args[2]!, args[3]!, args[4]!, args[5]!, args[6]!, args[7]!, args[8]!, args[9]!, args[10]!]
        let absE := Lean.mkApp (Lean.mkConst ``LLBCSharp.State.abs) args[2]!
        let mhE := Lean.mkAppN (Lean.mkConst ``LLBCSharp.holeToITreeState) #[args[0]!, args[2]!, args[3]!]
        let curOld := cur
        cur := Lean.mkAppN (Lean.mkConst ``applyReorgExpandSymPairITreeAux fn.constLevels!)
          #[args[0]!, args[1]!, absE, mhE, args[4]!, args[5]!, args[6]!, args[7]!, args[8]!, args[9]!, args[10]!]
        pTot? ← joinEqProofsKnown (← Lean.Meta.inferType cur) e curOld cur pTot? (some prf)
        continue
      if n == ``applyReorgExpandSymPairITreeAux &&
         cur.getAppNumArgs == 11 && !cur.hasLooseBVars then
        let args := cur.getAppArgs
        let rAbs ← normPureCbv args[2]!
        if let some prf := rAbs.proof? then
          if rAbs.expr != args[2]! then
            if let some congPf ← congrArgAt? fn args 2 rAbs.expr prf then
              let curOld := cur
              cur := Lean.mkAppN fn (args.set! 2 rAbs.expr)
              pTot? ← joinEqProofsKnown (← Lean.Meta.inferType cur) e curOld cur pTot? (some congPf)
              continue
      if n == ``LLBCSharp.applyReorgExpandSymRefMutNestedITree && cur.getAppNumArgs == 12 then
        let args := cur.getAppArgs
        let prf ← Lean.Meta.mkAppM ``applyReorgExpandSymRefMutNestedITree_eq_aux
          #[args[2]!, args[3]!, args[4]!, args[5]!, args[6]!, args[7]!, args[8]!, args[9]!, args[10]!, args[11]!]
        let absE := Lean.mkApp (Lean.mkConst ``LLBCSharp.State.abs) args[2]!
        let mhE := Lean.mkAppN (Lean.mkConst ``LLBCSharp.holeToITreeState) #[args[0]!, args[2]!, args[3]!]
        let curOld := cur
        cur := Lean.mkAppN (Lean.mkConst ``applyReorgExpandSymRefMutNestedITreeAux fn.constLevels!)
          #[args[0]!, args[1]!, absE, mhE, args[4]!, args[5]!, args[6]!, args[7]!, args[8]!, args[9]!, args[10]!, args[11]!]
        pTot? ← joinEqProofsKnown (← Lean.Meta.inferType cur) e curOld cur pTot? (some prf)
        continue
      if n == ``applyReorgExpandSymRefMutNestedITreeAux &&
         cur.getAppNumArgs == 12 && !cur.hasLooseBVars then
        let args := cur.getAppArgs
        let rAbs ← normPureCbv args[2]!
        if let some prf := rAbs.proof? then
          if rAbs.expr != args[2]! then
            if let some congPf ← congrArgAt? fn args 2 rAbs.expr prf then
              let curOld := cur
              cur := Lean.mkAppN fn (args.set! 2 rAbs.expr)
              pTot? ← joinEqProofsKnown (← Lean.Meta.inferType cur) e curOld cur pTot? (some congPf)
              continue
      if n == ``LLBCSharp.applyReorgSplitPendingMultiITree && cur.getAppNumArgs == 10 then
        let args := cur.getAppArgs
        let prf ← Lean.Meta.mkAppM ``applyReorgSplitPendingMultiITree_eq_aux
          #[args[2]!, args[3]!, args[4]!, args[5]!, args[6]!, args[7]!, args[8]!, args[9]!]
        let absE := Lean.mkApp (Lean.mkConst ``LLBCSharp.State.abs) args[2]!
        let mvE := Lean.mkAppN (Lean.mkConst ``LLBCSharp.holeToITreeState) #[args[0]!, args[2]!, args[4]!]
        let bvE := Lean.mkAppN (Lean.mkConst ``LLBCSharp.State.lookup) #[args[2]!, args[4]!]
        let curOld := cur
        cur := Lean.mkAppN (Lean.mkConst ``applyReorgSplitPendingMultiITreeAux fn.constLevels!)
          #[args[0]!, args[1]!, absE, mvE, bvE, args[3]!, args[4]!, args[5]!, args[6]!, args[7]!, args[8]!, args[9]!]
        pTot? ← joinEqProofsKnown (← Lean.Meta.inferType cur) e curOld cur pTot? (some prf)
        continue
      if n == ``applyReorgSplitPendingMultiITreeAux &&
         cur.getAppNumArgs == 12 && !cur.hasLooseBVars then
        let args := cur.getAppArgs
        let rAbs ← normPureCbv args[2]!
        if let some prf := rAbs.proof? then
          if rAbs.expr != args[2]! then
            if let some congPf ← congrArgAt? fn args 2 rAbs.expr prf then
              let curOld := cur
              cur := Lean.mkAppN fn (args.set! 2 rAbs.expr)
              pTot? ← joinEqProofsKnown (← Lean.Meta.inferType cur) e curOld cur pTot? (some congPf)
              continue
        let rTargets ← normPureCbv args[9]!
        if let some prf := rTargets.proof? then
          if rTargets.expr != args[9]! then
            if let some congPf ← congrArgAt? fn args 9 rTargets.expr prf then
              let curOld := cur
              cur := Lean.mkAppN fn (args.set! 9 rTargets.expr)
              pTot? ← joinEqProofsKnown (← Lean.Meta.inferType cur) e curOld cur pTot? (some congPf)
              continue
      if n == ``applyReorgSplitPendingMultiAbsParts &&
         cur.getAppNumArgs == 7 && !cur.hasLooseBVars then
        let args := cur.getAppArgs
        let r0 ← normPureCbv args[0]!
        if let some prf := r0.proof? then
          if r0.expr != args[0]! then
            if let some congPf ← congrArgAt? fn args 0 r0.expr prf then
              let curOld := cur
              cur := Lean.mkAppN fn (args.set! 0 r0.expr)
              pTot? ← joinEqProofsKnown (← Lean.Meta.inferType cur) e curOld cur pTot? (some congPf)
              continue
        let r6 ← normPureCbv args[6]!
        if let some prf := r6.proof? then
          if r6.expr != args[6]! then
            if let some congPf ← congrArgAt? fn args 6 r6.expr prf then
              let curOld := cur
              cur := Lean.mkAppN fn (args.set! 6 r6.expr)
              pTot? ← joinEqProofsKnown (← Lean.Meta.inferType cur) e curOld cur pTot? (some congPf)
              continue
        let r1 ← whnfITreeCbv (fuel / 2) args[1]!
        if r1.expr != args[1]! then
          match r1.proof? with
          | none =>
            cur := Lean.mkAppN fn (args.set! 1 r1.expr)
            continue
          | some prf =>
            if let some congPf ← congrArgAt? fn args 1 r1.expr prf then
              let curOld := cur
              cur := Lean.mkAppN fn (args.set! 1 r1.expr)
              pTot? ← joinEqProofsKnown (← Lean.Meta.inferType cur) e curOld cur pTot? (some congPf)
              continue
      if n == ``LLBCSharp.applyReorgEndAbsNestedITree && cur.getAppNumArgs == 10 && !cur.hasLooseBVars then
        let args := cur.getAppArgs
        let argA := args[2]!
        if !argA.getAppFn.isConstOf ``LLBCSharp.RegionAbs.mk && !argA.hasFVar then
          let rA ← normPureCbv argA
          if rA.expr != argA then
            match rA.proof? with
            | none =>
              cur := Lean.mkAppN fn (args.set! 2 rA.expr)
              continue
            | some prf =>
              if let some congPf ← congrArgAt? fn args 2 rA.expr prf then
                let curOld := cur
                cur := Lean.mkAppN fn (args.set! 2 rA.expr)
                pTot? ← joinEqProofsKnown (← Lean.Meta.inferType cur) e curOld cur pTot? (some congPf)
                continue
        let absPre := args[3]!
        let rPre ← normPureCbv absPre
        if rPre.expr != absPre then
          match rPre.proof? with
          | none =>
            cur := Lean.mkAppN fn (args.set! 3 rPre.expr)
            continue
          | some prf =>
            if let some congPf ← congrArgAt? fn args 3 rPre.expr prf then
              let curOld := cur
              cur := Lean.mkAppN fn (args.set! 3 rPre.expr)
              pTot? ← joinEqProofsKnown (← Lean.Meta.inferType cur) e curOld cur pTot? (some congPf)
              continue
        let stOrig := args[4]!
        let emptyEnv := Lean.mkApp (Lean.mkConst ``LLBCSharp.State.env) (Lean.mkConst ``LLBCSharp.State.empty)
        let alreadyFlat :=
          stOrig.isAppOfArity ``LLBCSharp.State.mk 2 &&
          stOrig.appFn!.appArg! == emptyEnv &&
          (stOrig.appArg!.isAppOfArity ``List.nil 1 || stOrig.appArg!.isAppOfArity ``List.cons 3)
        if !alreadyFlat && !stOrig.hasFVar then
          let absE := Lean.mkApp (Lean.mkConst ``LLBCSharp.State.abs) stOrig
          let rAbs ← normPureCbv absE
          let stNew := Lean.mkAppN (Lean.mkConst ``LLBCSharp.State.mk) #[emptyEnv, rAbs.expr]
          if stNew != stOrig then
            let pfAbs ← match rAbs.proof? with | some p => pure p | none => Lean.Meta.mkEqRefl absE
            let pfAbs' ← Lean.Meta.mkExpectedTypeHint pfAbs
              (← Lean.Meta.mkEq absE (Lean.mkApp (Lean.mkConst ``LLBCSharp.State.abs) stNew))
            let prf := Lean.mkAppN (Lean.mkConst ``applyReorgEndAbsNestedITree_congr_abs)
              #[args[0]!, args[1]!, args[2]!, args[3]!, stOrig, stNew, pfAbs',
                args[5]!, args[6]!, args[7]!, args[8]!, args[9]!]
            let curOld := cur
            cur := Lean.mkAppN fn (args.set! 4 stNew)
            pTot? ← joinEqProofsKnown (← Lean.Meta.inferType cur) e curOld cur pTot? (some prf)
            continue
      if n == ``LLBCSharp.State.edgeChildTysOf && cur.getAppNumArgs == 3 && !cur.hasLooseBVars then
        let args := cur.getAppArgs
        if let some (st', pf) ← stripEnvFromStateAbs? 200 args[0]! then
          let prf := Lean.mkAppN (Lean.mkConst ``edgeChildTysOf_eq_of_abs_eq)
            #[args[0]!, st', pf, args[1]!, args[2]!]
          let curOld := cur
          cur := Lean.mkAppN fn (args.set! 0 st')
          pTot? ← joinEqProofsKnown (← Lean.Meta.inferType cur) e curOld cur pTot? (some prf)
          continue
      if n == ``LLBCSharp.State.findAbs? && cur.getAppNumArgs == 2 && !cur.hasLooseBVars then
        let args := cur.getAppArgs
        if let some (st', pf) ← stripEnvFromStateAbs? 200 args[0]! then
          let prf := Lean.mkAppN (Lean.mkConst ``findAbs?_eq_of_abs_eq)
            #[args[0]!, st', pf, args[1]!]
          let curOld := cur
          cur := Lean.mkAppN fn (args.set! 0 st')
          pTot? ← joinEqProofsKnown (← Lean.Meta.inferType cur) e curOld cur pTot? (some prf)
          continue
      if n == ``LLBCSharp.State.abs && cur.getAppNumArgs == 1 && !cur.hasLooseBVars then
        let rAbs ← normPureCbv cur
        if rAbs.expr != cur then
          let curOld := cur
          cur := rAbs.expr
          pTot? ← joinEqProofsKnown (← Lean.Meta.inferType cur) e curOld cur pTot? rAbs.proof?
          continue
      if n == ``LLBCSharp.State.lookup && cur.getAppNumArgs == 2 && !cur.hasLooseBVars then
        let largs := cur.getAppArgs
        if exprMentionsHeavyState largs[1]! then
          let rh ← normPureCbv largs[1]!
          if rh.expr != largs[1]! then
            match rh.proof? with
            | none => cur := Lean.mkAppN fn (largs.set! 1 rh.expr); continue
            | some ph =>
              if let some congPf ← congrArgAt? fn largs 1 rh.expr ph then
                let curOld := cur
                cur := Lean.mkAppN fn (largs.set! 1 rh.expr)
                pTot? ← joinEqProofsKnown (← Lean.Meta.inferType cur) e curOld cur pTot? (some congPf)
                continue
        if let some (rhs, prf) ← peelStateLookup? largs[0]! largs[1]! then
          let curOld := cur
          cur := rhs
          pTot? ← joinEqProofsKnown (← Lean.Meta.inferType cur) e curOld cur pTot? (some prf)
          continue
      if n == ``LLBCSharp.holeToITreeState && cur.getAppNumArgs == 3 && !cur.hasLooseBVars then
        let hargs := cur.getAppArgs
        let effE := hargs[0]!
        let stOrig := hargs[1]!
        let holeE := hargs[2]!
        if exprMentionsHeavyState holeE then
          let rh ← normPureCbv holeE
          if rh.expr != holeE then
            match rh.proof? with
            | none => cur := Lean.mkAppN fn (hargs.set! 2 rh.expr); continue
            | some ph =>
              if let some congPf ← congrArgAt? fn hargs 2 rh.expr ph then
                let curOld := cur
                cur := Lean.mkAppN fn (hargs.set! 2 rh.expr)
                pTot? ← joinEqProofsKnown (← Lean.Meta.inferType cur) e curOld cur pTot? (some congPf)
                continue
        if let some (rhsLookup, lkpPf) ← peelStateLookup? stOrig holeE then
          if rhsLookup.isAppOfArity ``LLBCSharp.State.lookup 2 then
            let stNew := rhsLookup.appFn!.appArg!
            let prf := Lean.mkAppN (Lean.mkConst ``holeToITreeState_congr_st)
              #[effE, stOrig, stNew, holeE, lkpPf]
            let curOld := cur
            cur := Lean.mkAppN fn #[effE, stNew, holeE]
            pTot? ← joinEqProofsKnown (← Lean.Meta.inferType cur) e curOld cur pTot? (some prf)
            continue
          else
            let prf := Lean.mkAppN (Lean.mkConst ``holeToITreeState_congr_lookup)
              #[effE, stOrig, holeE, rhsLookup, lkpPf]
            let curOld := cur
            cur := Lean.mkAppN (Lean.mkConst ``holeToITreeStateOfLookupVal) #[effE, rhsLookup, holeE]
            pTot? ← joinEqProofsKnown (← Lean.Meta.inferType cur) e curOld cur pTot? (some prf)
            continue
      if n == ``applyReorgEndMutAbsLookupParts &&
         cur.getAppNumArgs == 5 && !cur.hasLooseBVars then
        let args := cur.getAppArgs
        let r0 ← normPureCbv args[0]!
        if let some prf := r0.proof? then
          if r0.expr != args[0]! then
            if let some congPf ← congrArgAt? fn args 0 r0.expr prf then
              let curOld := cur
              cur := Lean.mkAppN fn (args.set! 0 r0.expr)
              pTot? ← joinEqProofsKnown (← Lean.Meta.inferType cur) e curOld cur pTot? (some congPf)
              continue
        let r1 ← whnfITreeCbv (fuel / 2) args[1]!
        if r1.expr != args[1]! then
          match r1.proof? with
          | none =>
            cur := Lean.mkAppN fn (args.set! 1 r1.expr)
            continue
          | some prf =>
            if let some congPf ← congrArgAt? fn args 1 r1.expr prf then
              let curOld := cur
              cur := Lean.mkAppN fn (args.set! 1 r1.expr)
              pTot? ← joinEqProofsKnown (← Lean.Meta.inferType cur) e curOld cur pTot? (some congPf)
              continue
      if !cur.hasLooseBVars && !cur.hasFVar && !exprMentionsHeavyState cur &&
         (n == ``LLBCSharp.applyProjLinksITree ||
          n == ``LLBCSharp.holeToITreeState || n == ``LLBCSharp.holeUpdateITree ||
          n == ``LLBCSharp.State.lookup || n == ``LLBCSharp.State.abs ||
          n == ``LLBCSharp.State.edgeChildTysOf || n == ``LLBCSharp.State.findAbs? ||
          n == ``lookupValAux ||
          n == ``holeToITreeStateOfLookupVal ||
          n == ``applyReorgEndMutAbsLookupParts ||
          n == ``applyReorgSplitPendingMultiAbsParts) then
        match ← Lean.Meta.Tactic.Cbv.cbvEntry cur with
        | .step cur' pf _ _ =>
          if cur' != cur then
            let curOld := cur
            cur := cur'
            pTot? ← joinEqProofsKnown (← Lean.Meta.inferType cur) e curOld cur pTot? (some pf)
            continue
        | .rfl _ _ => pure ()
      if n == ``LLBCSharp.SemEnv.getVar && cur.getAppNumArgs == 3 then
        let args := cur.getAppArgs
        let rρ ← normSemEnvFast 120 args[1]!
        if rρ.expr.isAppOfArity ``LLBCSharp.SemEnv.mk 3 then
          let varsE := reduceProdProjs rρ.expr.getAppArgs[1]!
          let lk ← Lean.Meta.mkAppM ``LLBCSharp.DataEnv.lookup? #[varsE, reduceProdProjs args[2]!]
          if !lk.hasFVar && !lk.hasLooseBVars && !exprMentionsHeavyState lk && !exprMentionsSemEnvOrITree lk then
            let rl ← normPureCbv lk
            let curOld := cur
            let mut pStep? : Option Lean.Expr := none
            if rρ.expr != args[1]! then
              if let some pρ := rρ.proof? then
                if let some cPf ← congrArgAt? fn args 1 rρ.expr pρ then
                  pStep? := some cPf
            let midE := Lean.mkAppN fn (args.set! 1 rρ.expr)
            let pTotStep? ← match pStep?, rl.proof? with
              | none, none => pure none
              | some p1, none =>
                some <$> Lean.Meta.mkExpectedTypeHint p1 (← Lean.Meta.mkEq curOld rl.expr)
              | none, some p2 =>
                some <$> Lean.Meta.mkExpectedTypeHint p2 (← Lean.Meta.mkEq curOld rl.expr)
              | some p1, some p2 =>
                let p2' ← Lean.Meta.mkExpectedTypeHint p2 (← Lean.Meta.mkEq midE rl.expr)
                some <$> fastEqTransKnown (← Lean.Meta.inferType rl.expr) curOld midE rl.expr p1 p2'
            cur := rl.expr
            pTot? ← joinEqProofsKnown (← Lean.Meta.inferType cur) e curOld cur pTot? pTotStep?
            return { expr := cur, proof? := pTot? }
      if (n == ``LLBCSharp.DataEnv.set || n == ``LLBCSharp.DataEnv.setOpt) && cur.getAppNumArgs == 3 then
        let args := cur.getAppArgs
        if exprMentionsSemEnvOrITree args[0]! then
          let r0 ← whnfITreeCbv (fuel / 2) args[0]!
          if r0.expr != args[0]! then
            match r0.proof? with
            | none => cur := Lean.mkAppN fn (args.set! 0 r0.expr); continue
            | some pf =>
              if let some congPf ← congrArgAt? fn args 0 r0.expr pf then
                let curOld := cur
                cur := Lean.mkAppN fn (args.set! 0 r0.expr)
                pTot? ← joinEqProofsKnown (← Lean.Meta.inferType cur) e curOld cur pTot? (some congPf)
                continue
        else if !cur.hasFVar && !cur.hasLooseBVars && !exprMentionsHeavyState cur then
          let rc ← normPureCbv cur
          if rc.expr != cur then
            let curOld := cur
            cur := rc.expr
            pTot? ← joinEqProofsKnown (← Lean.Meta.inferType cur) e curOld cur pTot? rc.proof?
            return { expr := cur, proof? := pTot? }
    if let some idx := reduceCasesDiscrIdx? cur then
      let args := cur.getAppArgs
      let d := args[idx]!
      let dTy ← Lean.Meta.whnf (← Lean.Meta.inferType d)
      if !dTy.isAppOf ``ITree then
        let rDisc ← whnfITreeCbv (fuel / 2) d
        if rDisc.expr != d then
          match rDisc.proof? with
          | none =>
            cur := Lean.mkAppN fn (args.set! idx rDisc.expr)
            continue
          | some prf =>
            if let some congPf ← congrArgAt? fn args idx rDisc.expr prf then
              let curOld := cur
              cur := Lean.mkAppN fn (args.set! idx rDisc.expr)
              pTot? ← joinEqProofsKnown (← Lean.Meta.inferType cur) e curOld cur pTot? (some congPf)
              continue
      let d0 := d.consumeMData
      if fn.isConstOf ``Option.casesOn && args.size == 5 then
        if let .lam _ _ β _ := args[1]!.consumeMData then
          if !β.hasLooseBVars then
            if d0.isAppOfArity ``Option.some 2 then
              let x := d0.appArg!
              let next := Lean.mkApp args[4]! x
              if pTot?.isSome then
                let prf := Lean.mkAppN (Lean.mkConst ``optCasesOn_some fn.constLevels!)
                  #[args[0]!, β, x, args[3]!, args[4]!]
                pTot? ← joinEqProofsKnown β e cur next pTot? (some prf)
              cur := next
              continue
            if d0.isAppOfArity ``Option.none 1 then
              let next := args[3]!
              if pTot?.isSome then
                let prf := Lean.mkAppN (Lean.mkConst ``optCasesOn_none fn.constLevels!)
                  #[args[0]!, β, args[3]!, args[4]!]
                pTot? ← joinEqProofsKnown β e cur next pTot? (some prf)
              cur := next
              continue
      if fn.isConstOf ``LLBCSharp.HoleRoot.casesOn && args.size == 4 then
        if let .lam _ _ β _ := args[0]!.consumeMData then
          if !β.hasLooseBVars then
            if d0.isAppOfArity ``LLBCSharp.HoleRoot.id 1 then
              let x := d0.appArg!
              let next := Lean.mkApp args[2]! x
              if pTot?.isSome then
                let prf := Lean.mkAppN (Lean.mkConst ``holeRootCasesOn_id fn.constLevels!)
                  #[β, x, args[2]!, args[3]!]
                pTot? ← joinEqProofsKnown β e cur next pTot? (some prf)
              cur := next
              continue
            if d0.isAppOfArity ``LLBCSharp.HoleRoot.abs 2 then
              let a := d0.appFn!.appArg!
              let k0 := d0.appArg!
              let next := Lean.mkAppN args[3]! #[a, k0]
              if pTot?.isSome then
                let prf := Lean.mkAppN (Lean.mkConst ``holeRootCasesOn_abs fn.constLevels!)
                  #[β, a, k0, args[2]!, args[3]!]
                pTot? ← joinEqProofsKnown β e cur next pTot? (some prf)
              cur := next
              continue
      let cur' ← Lean.Meta.whnfCore cur
      if cur' != cur then
        cur := cur'
        continue
    if let some m ← Lean.Meta.matchMatcherApp? cur (alsoCasesOn := true) then
      if m.discrs.size == 1 || m.discrs.size == 2 then
        let mut discrs' : Array Lean.Expr := #[]
        let mut proofs : Array (Lean.Expr × Lean.Expr × Option Lean.Expr) := #[]
        let mut changed := false
        let mut anyProof := false
        for d in m.discrs do
          let dTy ← Lean.Meta.whnf (← Lean.Meta.inferType d)
          if !dTy.isAppOf ``ITree then
            let rd ←
              if isPureCbvTy dTy && !d.hasFVar && !d.hasLooseBVars &&
                 !exprMentionsSemEnvOrITree d && !exprMentionsHeavyState d then
                normPureCbv d
              else
                whnfITreeCbv (fuel / 2) d
            discrs' := discrs'.push rd.expr
            if rd.expr != d then changed := true
            if rd.proof?.isSome then anyProof := true
            proofs := proofs.push (d, rd.expr, rd.proof?)
          else
            discrs' := discrs'.push d
            proofs := proofs.push (d, d, none)
        if changed then
          let m' := { m with discrs := discrs' }.toExpr
          if !anyProof then
            cur := m'
            continue
          let pMatch? ← try
            let motiveW ← Lean.Meta.whnf m.motive
            let mut body := motiveW
            for _ in [:m.discrs.size] do
              if let .lam _ _ b _ := body then body := b
            if body.hasLooseBVars then pure none
            else
              let mFn := cur.getAppFn
              let mut mArgs := cur.getAppArgs
              let basePos := m.getFirstDiscrPos
              let curTy ← Lean.Meta.inferType cur
              let mut curM := cur
              let mut pAcc? : Option Lean.Expr := none
              let mut ok := true
              for k in [:proofs.size] do
                let (d, d', prf?) := proofs[k]!
                if d' != d then
                  let pos := basePos + k
                  if pos < mArgs.size then
                    match prf? with
                    | none =>
                      mArgs := mArgs.set! pos d'
                      curM := Lean.mkAppN mFn mArgs
                    | some prf =>
                      if let some cPf ← congrArgAt? mFn mArgs pos d' prf then
                        let oldM := curM
                        mArgs := mArgs.set! pos d'
                        curM := Lean.mkAppN mFn mArgs
                        pAcc? ← joinEqProofsKnown curTy cur oldM curM pAcc? (some cPf)
                      else ok := false
                  else ok := false
              if ok then pure pAcc? else pure none
          catch _ => pure none
          if let some p1 := pMatch? then
            let curOld := cur
            cur := m'
            pTot? ← joinEqProofsKnown (← Lean.Meta.inferType cur) e curOld cur pTot? (some p1)
            continue
        let cur' ← Lean.Meta.whnfCore cur
        if cur' != cur then
          cur := cur'
          continue
    if let .const n _ := fn then
      if isSemArgNormConst n then
        let args := cur.getAppArgs
        let mut curArgs := args
        let mut stepped := false
        for i in [:args.size] do
          let a := curArgs[i]!
          if a.isFVar then continue
          let aTy ← Lean.Meta.whnf (← Lean.Meta.inferType a)
          let afn := a.getAppFn
          if aTy.isAppOf ``LLBCSharp.State then continue
          if aTy.isAppOf ``LLBCSharp.SemEnv && !afn.isConstOf ``LLBCSharp.SemEnv.mk then
            let ra ← normSemEnvFast 200 a
            if ra.expr != a then
              match ra.proof? with
              | none =>
                curArgs := curArgs.set! i ra.expr
                cur := Lean.mkAppN fn curArgs
                stepped := true
                break
              | some pf =>
                if let some congPf ← congrArgAt? fn curArgs i ra.expr pf then
                  let curOld := cur
                  curArgs := curArgs.set! i ra.expr
                  cur := Lean.mkAppN fn curArgs
                  pTot? ← joinEqProofsKnown (← Lean.Meta.inferType cur) e curOld cur pTot? (some congPf)
                  stepped := true
                  break
          else if isPureCbvTy aTy && !a.hasFVar && !a.hasLooseBVars &&
              !afn.isConstOf ``List.nil && !afn.isConstOf ``Bool.true &&
              !afn.isConstOf ``Bool.false && !afn.isConstOf ``Nat.zero &&
              !afn.isConstOf ``OfNat.ofNat then
            let ra ← normPureCbv a
            if ra.expr != a then
              match ra.proof? with
              | none =>
                curArgs := curArgs.set! i ra.expr
                cur := Lean.mkAppN fn curArgs
                stepped := true
                break
              | some pf =>
                if let some congPf ← congrArgAt? fn curArgs i ra.expr pf then
                  let curOld := cur
                  curArgs := curArgs.set! i ra.expr
                  cur := Lean.mkAppN fn curArgs
                  pTot? ← joinEqProofsKnown (← Lean.Meta.inferType cur) e curOld cur pTot? (some congPf)
                  stepped := true
                  break
        if stepped then continue
    if let some e' ← Lean.Meta.unfoldDefinition? cur then
      cur := e'
      continue
    return { expr := cur, proof? := pTot? }
  return { expr := cur, proof? := pTot? }

end

partial def normITreeCbvFuel (fuel : Nat) (eTy : Lean.Expr) (e : Lean.Expr) :
    Lean.MetaM Lean.Meta.Simp.Result := do
  let mut cur := e
  let mut pAccum? : Option Lean.Expr := none
  let mut remFuel := fuel
  while remFuel > 0 do
    remFuel := remFuel - 1
    let e0 ← Lean.Meta.withConfig (fun cfg => { cfg with zetaHave := true }) (Lean.Meta.whnfCore cur)
    let fn0 := e0.getAppFn
    let args0 := e0.getAppArgs
    if let some (kIdx, stIdx?, kTy?) := findContArgIdx? fn0 args0 then
      let kArg := args0[kIdx]!
      let kTy ← match kTy? with | some t => pure t | none => Lean.Meta.inferType kArg
      let backsAbs? : Option (Nat × Lean.Expr × Lean.Expr × Lean.Expr) :=
        if fn0.isConstOf ``LLBCSharp.applyAssignITree ||
           fn0.isConstOf ``LLBCSharp.applyReorgExpandPairITree then
          let rIdx := args0.size - 1
          let ρArg := args0[rIdx]!
          if ρArg.getAppFn.isConstOf ``LLBCSharp.SemEnv.mk && ρArg.getAppNumArgs == 3 then
            let bArg := ρArg.getAppArgs[2]!
            if !bArg.isFVar then some (rIdx, ρArg.getAppArgs[0]!, ρArg.getAppArgs[1]!, bArg) else none
          else none
        else none
      let runAbs (stArg? : Option (Nat × Lean.Expr)) : Lean.MetaM (Lean.Expr × Option Lean.Expr × Nat) := do
        let go (argsBase : Array Lean.Expr) (extraVars : Array Lean.Expr) :
            Lean.MetaM (Lean.Expr × Option Lean.Expr × Nat) := do
          Lean.Meta.withLocalDeclD `k_step kTy fun kVar => do
            let eAbs := Lean.mkAppN fn0 (argsBase.set! kIdx kVar)
            let mut rAbs ← normITreeCbvFuel remFuel eTy eAbs
            let rFn := rAbs.expr.getAppFn
            let rArgs := rAbs.expr.getAppArgs
            if rFn == kVar && rArgs.size == 1 then
              let ρ := rArgs[0]!
              if !ρ.isFVar && !ρ.getAppFn.isConstOf ``LLBCSharp.SemEnv.mk then
                let rρ ← normSemEnvFast 200 ρ
                if rρ.expr != ρ then
                  let eOld := rAbs.expr
                  let eNew := Lean.mkApp kVar rρ.expr
                  let pStep? ← match rρ.proof? with
                    | none => pure none
                    | some pρ => some <$> Lean.Meta.mkCongrArg kVar pρ
                  rAbs := { expr := eNew, proof? := ← joinEqProofsKnown eTy eAbs eOld eNew rAbs.proof? pStep? }
            else if rFn.isConstOf ``ITree.later && rArgs.size == 3 then
              let inner := rArgs[2]!
              if inner.getAppFn == kVar && inner.getAppNumArgs == 1 then
                let ρ := inner.getAppArgs[0]!
                if !ρ.isFVar && !ρ.getAppFn.isConstOf ``LLBCSharp.SemEnv.mk then
                  let rρ ← normSemEnvFast 200 ρ
                  if rρ.expr != ρ then
                    let eOld := rAbs.expr
                    let innerNew := Lean.mkApp kVar rρ.expr
                    let latHead := Lean.mkAppN rFn (rArgs.extract 0 2)
                    let eNew := Lean.mkApp latHead innerNew
                    let pStep? ← match rρ.proof? with
                      | none => pure none
                      | some pρ =>
                        let p1 ← Lean.Meta.mkCongrArg kVar pρ
                        some <$> Lean.Meta.mkCongrArg latHead p1
                    rAbs := { expr := eNew, proof? := ← joinEqProofsKnown eTy eAbs eOld eNew rAbs.proof? pStep? }
            let vars := extraVars.push kVar
            let pLam? ← match rAbs.proof? with
              | none => pure none
              | some pf => some <$> Lean.Meta.mkLambdaFVars vars pf
            let eLam ← Lean.Meta.mkLambdaFVars vars rAbs.expr
            let headKind : Nat :=
              if rAbs.expr.getAppFn == kVar && rAbs.expr.getAppNumArgs == 1 then 1
              else if rAbs.expr.isAppOfArity ``ITree.later 3 &&
                      rAbs.expr.appArg!.isApp && rAbs.expr.appArg!.appFn! == kVar then 2
              else 0
            return (eLam, pLam?, headKind)
        let goWithBacks (argsBase : Array Lean.Expr) (extraVars : Array Lean.Expr) :
            Lean.MetaM (Lean.Expr × Option Lean.Expr × Nat) := do
          match backsAbs? with
          | none => go argsBase extraVars
          | some (rIdx, eEff, varsArg, _) =>
            let backsTy := Lean.mkApp (Lean.mkConst ``LLBCSharp.BackEnv) eEff
            Lean.Meta.withLocalDeclD `backs_step backsTy fun bVar => do
              let ρNew := Lean.mkApp3 (Lean.mkConst ``LLBCSharp.SemEnv.mk) eEff varsArg bVar
              go (argsBase.set! rIdx ρNew) (extraVars.push bVar)
        match stArg? with
        | none => goWithBacks args0 #[]
        | some (sIdx, _) =>
          Lean.Meta.withLocalDeclD `st_step (Lean.mkConst ``LLBCSharp.State) fun stVar =>
            goWithBacks (args0.set! sIdx stVar) #[stVar]
      let stArg? := stIdx?.map (fun sIdx => (sIdx, args0[sIdx]!))
      let (eLam, pLam?, headKind) ← runAbs stArg?
      let mut instArgs : Array Lean.Expr := #[]
      if let some (_, stVal) := stArg? then instArgs := instArgs.push stVal
      if let some (_, _, _, bVal) := backsAbs? then instArgs := instArgs.push bVal
      instArgs := instArgs.push kArg
      let eInst := eLam.beta instArgs
      let pInst? := pLam?.map (fun pf => Lean.mkAppN pf instArgs)
      if headKind == 1 then
        pAccum? ← joinEqProofsKnown eTy e cur eInst pAccum? pInst?
        cur := eInst
        continue
      else if headKind == 2 && eInst.isAppOfArity ``ITree.later 3 then
        let rest ← normITreeCbvFuel remFuel eTy eInst.appArg!
        let latHead := eInst.appFn!
        let eFin := Lean.mkApp latHead rest.expr
        let pRest? ← match rest.proof? with
          | none => pure none
          | some pr => some <$> Lean.Meta.mkCongrArg latHead pr
        let pStep? ← joinEqProofsKnown eTy e0 eInst eFin pInst? pRest?
        pAccum? ← joinEqProofsKnown eTy e cur eFin pAccum? pStep?
        return { expr := eFin, proof? := pAccum? }
      else
        pAccum? ← joinEqProofsKnown eTy e cur eInst pAccum? pInst?
        return { expr := eInst, proof? := pAccum? }
    if (fn0.isConstOf ``LLBCSharp.translateOperandITree || fn0.isConstOf ``LLBCSharp.translatePlaceITree) &&
        args0.size == 4 then
      let needSt := !args0[1]!.isFVar
      let backsInfo? : Option (Lean.Expr × Lean.Expr × Lean.Expr) :=
        if args0[3]!.isAppOfArity ``LLBCSharp.SemEnv.mk 3 && !args0[3]!.getAppArgs[2]!.isFVar then
          let ra := args0[3]!.getAppArgs
          some (ra[0]!, ra[1]!, ra[2]!)
        else none
      if needSt || backsInfo?.isSome then
        let goOp (argsBase : Array Lean.Expr) (vars : Array Lean.Expr) :
            Lean.MetaM (Lean.Expr × Option Lean.Expr) := do
          let eAbs := Lean.mkAppN fn0 argsBase
          let rAbs ← normITreeCbvFuel remFuel eTy eAbs
          let pLam? ← match rAbs.proof? with
            | none => pure none
            | some pf => some <$> Lean.Meta.mkLambdaFVars vars pf
          let eLam ← Lean.Meta.mkLambdaFVars vars rAbs.expr
          return (eLam, pLam?)
        let runWithBacks (argsBase : Array Lean.Expr) (vars : Array Lean.Expr) :
            Lean.MetaM (Lean.Expr × Option Lean.Expr) := do
          match backsInfo? with
          | none => goOp argsBase vars
          | some (eEff, varsArg, _) =>
            let backsTy := Lean.mkApp (Lean.mkConst ``LLBCSharp.BackEnv) eEff
            Lean.Meta.withLocalDeclD `backs_op backsTy fun bVar =>
              let ρNew := Lean.mkApp3 (Lean.mkConst ``LLBCSharp.SemEnv.mk) eEff varsArg bVar
              goOp (argsBase.set! 3 ρNew) (vars.push bVar)
        let (eLam, pLam?) ←
          if needSt then
            Lean.Meta.withLocalDeclD `st_op (Lean.mkConst ``LLBCSharp.State) fun stVar =>
              runWithBacks (args0.set! 1 stVar) #[stVar]
          else
            runWithBacks args0 #[]
        let mut instArgs : Array Lean.Expr := #[]
        if needSt then instArgs := instArgs.push args0[1]!
        if let some (_, _, bVal) := backsInfo? then instArgs := instArgs.push bVal
        let eInst := eLam.beta instArgs
        let pInst? := pLam?.map (fun pf => Lean.mkAppN pf instArgs)
        pAccum? ← joinEqProofsKnown eTy e cur eInst pAccum? pInst?
        return { expr := eInst, proof? := pAccum? }
    let r₁ ← whnfITreeCbv 1500 e0
    let e₁ := r₁.expr
    let p₁? := r₁.proof?
    if (findContArgIdx? e₁.getAppFn e₁.getAppArgs).isSome ||
       ((e₁.getAppFn.isConstOf ``LLBCSharp.translateOperandITree ||
         e₁.getAppFn.isConstOf ``LLBCSharp.translatePlaceITree) &&
        e₁.getAppNumArgs == 4 &&
        (!e₁.getAppArgs[1]!.isFVar ||
         (e₁.getAppArgs[3]!.isAppOfArity ``LLBCSharp.SemEnv.mk 3 &&
          !e₁.getAppArgs[3]!.getAppArgs[2]!.isFVar))) then
      pAccum? ← joinEqProofsKnown eTy e cur e₁ pAccum? p₁?
      cur := e₁
      continue
    let wrap := fun (r : Lean.Meta.Simp.Result) => do
      let pStep? ← joinEqProofsKnown eTy e0 e₁ r.expr p₁? r.proof?
      let pTot? ← joinEqProofsKnown eTy e cur r.expr pAccum? pStep?
      return { expr := r.expr, proof? := pTot? }
    let fn := e₁.getAppFn
    let args := e₁.getAppArgs
    if fn.isFVar then
      let mut curArgs := args
      let mut curE := e₁
      let mut pArg? : Option Lean.Expr := none
      for i in [:args.size] do
        let a := curArgs[i]!
        let aTy ← Lean.Meta.whnf (← Lean.Meta.inferType a)
        if isPureCbvTy aTy && !a.hasFVar && !a.hasLooseBVars && !exprMentionsSemEnvOrITree a then
          let ra ← normPureCbv a
          if ra.expr != a then
            match ra.proof? with
            | none =>
              curArgs := curArgs.set! i ra.expr
              curE := Lean.mkAppN fn curArgs
            | some pf =>
              if let some congPf ← congrArgAt? fn curArgs i ra.expr pf then
                let eOld := curE
                curArgs := curArgs.set! i ra.expr
                curE := Lean.mkAppN fn curArgs
                pArg? ← joinEqProofsKnown eTy e₁ eOld curE pArg? (some congPf)
      if pArg?.isSome || curArgs != args then
        return ← wrap { expr := curE, proof? := pArg? }
      return ← wrap { expr := e₁ }
    if fn.isConstOf ``ITree.later && args.size == 3 then
      let res ← normITreeCbvFuel remFuel eTy args[2]!
      match res.proof? with
      | none => return ← wrap { expr := Lean.mkAppN fn (args.set! 2 res.expr) }
      | some p =>
        let f := Lean.mkAppN fn (args.extract 0 2)
        return ← wrap { expr := Lean.mkApp f res.expr, proof? := some (← Lean.Meta.mkCongrArg f p) }
    if fn.isConstOf ``ITree.bind && args.size == 5 then
      let t := args[3]!
      let k := args[4]!
      let tTy ← Lean.Meta.mkAppM ``ITree #[args[0]!, args[1]!]
      let rt ← normITreeCbvFuel remFuel tTy t
      let t' := rt.expr
      let eStep1 := Lean.mkAppN fn ((args.set! 3 t').set! 4 k)
      let p_step1? ← match rt.proof? with
        | none => pure none
        | some pt =>
          pure (some (Lean.mkAppN (Lean.mkConst ``itree_bind_congr_lhs)
            #[args[0]!, args[1]!, args[2]!, t, t', pt, k]))
      let tfn := t'.getAppFn
      let targs := t'.getAppArgs
      if tfn.isConstOf ``ITree.ret && targs.size == 3 then
        let r := targs[2]!
        let p_br := Lean.mkAppN (Lean.mkConst ``ITree.bind_ret fn.constLevels!) #[args[0]!, args[1]!, args[2]!, r, k]
        let k' := k.beta #[r]
        let p1 ← match p_step1? with | none => pure p_br | some p1 => fastEqTransKnown eTy e₁ eStep1 k' p1 p_br
        let pStep? ← joinEqProofsKnown eTy e0 e₁ k' p₁? (some p1)
        pAccum? ← joinEqProofsKnown eTy e cur k' pAccum? pStep?
        cur := k'
        continue
      if tfn.isConstOf ``ITree.bind && targs.size == 5 then
        let p_assoc ← Lean.Meta.mkAppM ``ITree.bind_assoc #[targs[3]!, targs[4]!, k]
        let fnTy ← Lean.Meta.whnf (← Lean.Meta.inferType targs[4]!)
        let rTy := fnTy.bindingDomain!
        let next ← Lean.Meta.withLocalDeclD `r rTy fun x => do
          let b ← Lean.Meta.mkAppM ``ITree.bind #[targs[4]!.beta #[x], k]
          Lean.Meta.mkLambdaFVars #[x] b
        let nextBind ← Lean.Meta.mkAppM ``ITree.bind #[targs[3]!, next]
        let p1 ← match p_step1? with | none => pure p_assoc | some p1 => fastEqTransKnown eTy e₁ eStep1 nextBind p1 p_assoc
        let pStep? ← joinEqProofsKnown eTy e0 e₁ nextBind p₁? (some p1)
        pAccum? ← joinEqProofsKnown eTy e cur nextBind pAccum? pStep?
        cur := nextBind
        continue
      if tfn.isConstOf ``ITree.later && targs.size == 3 then
        let p_lat := Lean.mkAppN (Lean.mkConst ``ITree.bind_later fn.constLevels!) #[args[0]!, args[1]!, args[2]!, targs[2]!, k]
        let nextBind := Lean.mkAppN fn #[args[0]!, args[1]!, args[2]!, targs[2]!, k]
        let rn ← normITreeCbvFuel remFuel eTy nextBind
        let inner := Lean.mkAppN tfn ((targs.extract 0 2).push rn.expr)
        let p_lat' ← match rn.proof? with
          | none => pure p_lat
          | some pn =>
            let eLat := Lean.mkAppN tfn ((targs.extract 0 2).push nextBind)
            fastEqTransKnown eTy eStep1 eLat inner p_lat (← Lean.Meta.mkCongrArg (Lean.mkAppN tfn (targs.extract 0 2)) pn)
        let p_tot ← joinEqProofsKnown eTy e₁ eStep1 inner p_step1? (some p_lat')
        return ← wrap { expr := inner, proof? := p_tot }
      if (tfn.isConstOf ``ITree.unwind || tfn.isConstOf ``ITree.abort || tfn.isConstOf ``ITree.ub) &&
         targs.size == 3 then
        let thm :=
          if tfn.isConstOf ``ITree.unwind then ``ITree.bind_unwind
          else if tfn.isConstOf ``ITree.abort then ``ITree.bind_abort
          else ``ITree.bind_ub
        if let some (p_b, rhs) ← (try
            let p ← Lean.Meta.mkAppOptM thm #[some targs[0]!, some targs[1]!, some targs[2]!, some args[2]!, some k]
            match (← Lean.Meta.inferType p).eq? with
            | some (_, _, rhs) => pure (some (p, rhs))
            | none => pure none
          catch _ => pure none) then
          let p_tot ← joinEqProofsKnown eTy e₁ eStep1 rhs p_step1? (some p_b)
          return ← wrap { expr := rhs, proof? := p_tot }
      return ← wrap { expr := eStep1, proof? := p_step1? }
    if fn.isConstOf ``ITree.catchUnwind && args.size == 3 then
      let t := args[2]!
      let baseE := Lean.mkConst ``ITree.BaseE (fn.constLevels!)
      let sumE := Lean.mkApp2 (Lean.mkConst ``ITree.SumE (fn.constLevels!)) baseE args[0]!
      let tTy ← Lean.Meta.mkAppM ``ITree #[sumE, args[1]!]
      let rt ← normITreeCbvFuel remFuel tTy t
      let t' := rt.expr
      let cuHead := Lean.mkAppN fn (args.extract 0 2)
      let eStep1 := Lean.mkApp cuHead t'
      let p_step1? ← match rt.proof? with
        | none => pure none
        | some pt => some <$> Lean.Meta.mkCongrArg cuHead pt
      let tfn := t'.getAppFn
      let targs := t'.getAppArgs
      if tfn.isConstOf ``ITree.ret && targs.size == 3 then
        let p_cu ← Lean.Meta.mkAppOptM ``ITree.catchUnwind_ret #[some args[0]!, some args[1]!, some targs[2]!]
        if let some (_, _, rhs) := (← Lean.Meta.inferType p_cu).eq? then
          let p_tot ← joinEqProofsKnown eTy e₁ eStep1 rhs p_step1? (some p_cu)
          return ← wrap { expr := rhs, proof? := p_tot }
      if tfn.isConstOf ``ITree.later && targs.size == 3 then
        let p_lat ← Lean.Meta.mkAppOptM ``ITree.catchUnwind_later #[some args[0]!, some args[1]!, some targs[2]!]
        let nextCu := Lean.mkApp cuHead targs[2]!
        let rn ← normITreeCbvFuel remFuel eTy nextCu
        if let some (_, _, eLat) := (← Lean.Meta.inferType p_lat).eq? then
          let latFn := eLat.appFn!
          let inner := Lean.mkApp latFn rn.expr
          let p_lat' ← match rn.proof? with
            | none => pure p_lat
            | some pn => fastEqTransKnown eTy eStep1 eLat inner p_lat (← Lean.Meta.mkCongrArg latFn pn)
          let p_tot ← joinEqProofsKnown eTy e₁ eStep1 inner p_step1? (some p_lat')
          return ← wrap { expr := inner, proof? := p_tot }
      if (tfn.isConstOf ``ITree.unwind || tfn.isConstOf ``ITree.abort || tfn.isConstOf ``ITree.ub) &&
         targs.size == 3 then
        let thm :=
          if tfn.isConstOf ``ITree.unwind then ``ITree.catchUnwind_unwind
          else if tfn.isConstOf ``ITree.abort then ``ITree.catchUnwind_abort
          else ``ITree.catchUnwind_ub
        if let some (p_cu, rhs) ← (try
            let p ← Lean.Meta.mkAppOptM thm #[some args[0]!, some args[1]!]
            match (← Lean.Meta.inferType p).eq? with
            | some (_, _, rhs) => pure (some (p, rhs))
            | none => pure none
          catch _ => pure none) then
          let p_tot ← joinEqProofsKnown eTy e₁ eStep1 rhs p_step1? (some p_cu)
          return ← wrap { expr := rhs, proof? := p_tot }
      return ← wrap { expr := eStep1, proof? := p_step1? }
    return ← wrap { expr := e₁ }
  throwError "normITreeCbvFuel fuel out at: {cur.getAppFn}"

scoped elab "norm_itree_cbv" : conv => do
  let lhs ← Lean.Elab.Tactic.Conv.getLhs
  let lhsTy ← Lean.Meta.inferType lhs
  let lhsTyW ← Lean.Meta.whnf lhsTy
  unless lhsTy.isAppOf ``ITree || lhsTyW.isAppOf ``CoInd do
    throwError "norm_itree_cbv: expected ITree expression, got type {lhsTy}"
  let res ← normITreeCbvFuel 400 lhsTy lhs
  Lean.Elab.Tactic.Conv.applySimpResult res

scoped macro "step_wp_itree_dag" : tactic =>
  `(tactic|
    ((first
       | (conv => arg 2; arg 5; norm_itree_cbv)
       | (conv => arg 1; arg 5; norm_itree_cbv)
       | (conv => arg 2; arg 4; norm_itree_cbv)
       | (conv => arg 1; arg 4; norm_itree_cbv)
       | (conv => arg 2; arg 3; norm_itree_cbv)
       | (conv => arg 1; arg 3; norm_itree_cbv)
       | (conv => arg 2; arg 2; norm_itree_cbv)
       | (conv => arg 1; arg 2; norm_itree_cbv));
     try wp_pures))

/-! ## Section 2: Shared Two-Function `LinkedProgNested` Adequacy Wrappers -/

def multiCallerLinkedProg (callee : SafeFunDecl) (mainFd : LLBC.FunDecl)
    (f_sem_callee : FnSem EmptyE) (f_sem_main : FnSem EmptyE) : LinkedProgNested EmptyE :=
  { externFuns := []
    safeFuns := [callee, SafeFunDecl.ofDecl mainFd]
    safeFnEnv := fun nm =>
      if nm == callee.decl.name then some f_sem_callee
      else if nm == mainFd.name then some f_sem_main
      else none }

theorem multiCallerLinkedProg_nodup {callee : SafeFunDecl} {mainFd : LLBC.FunDecl}
    {f_sem_callee f_sem_main : FnSem EmptyE} (hne : callee.decl.name ≠ mainFd.name) :
    ((multiCallerLinkedProg callee mainFd f_sem_callee f_sem_main).allSigs.map (·.name)).Nodup := by
  simp [multiCallerLinkedProg, LinkedProgNested.allSigs, LLBC.FunDecl.sig, hne]

theorem multiCallerLinkedProg_safe_wf {callee : SafeFunDecl} {mainFd : LLBC.FunDecl}
    {f_sem_callee f_sem_main : FnSem EmptyE}
    (hc : funDeclNestedSigWF callee.toSymbolicFunDecl = true)
    (hm : funDeclNestedSigWF (SafeFunDecl.ofDecl mainFd).toSymbolicFunDecl = true) :
    ∀ fd ∈ (multiCallerLinkedProg callee mainFd f_sem_callee f_sem_main).safeFuns,
      funDeclNestedSigWF fd.toSymbolicFunDecl = true := by
  intro fd hfd
  simp only [multiCallerLinkedProg, List.mem_cons, List.not_mem_nil, or_false] at hfd
  rcases hfd with rfl | rfl <;> assumption

theorem multiCallerLinkedProg_safe_dag_wf {callee : SafeFunDecl} {mainFd : LLBC.FunDecl}
    {f_sem_callee f_sem_main : FnSem EmptyE}
    (hc : funDeclDagSigWF callee.toSymbolicFunDecl = true)
    (hm : funDeclDagSigWF (SafeFunDecl.ofDecl mainFd).toSymbolicFunDecl = true) :
    ∀ fd ∈ (multiCallerLinkedProg callee mainFd f_sem_callee f_sem_main).safeFuns,
      funDeclDagSigWF fd.toSymbolicFunDecl = true := by
  intro fd hfd
  simp only [multiCallerLinkedProg, List.mem_cons, List.not_mem_nil, or_false] at hfd
  rcases hfd with rfl | rfl <;> assumption

theorem multiCaller_adequate_of_wp
    (callee : SafeFunDecl) (mainFd : LLBC.FunDecl)
    (f_sem_callee : FnSem EmptyE)
    (mainSem : FnEnv EmptyE → FnSem EmptyE)
    (n : Int)
    (hcallee_wf : funDeclNestedSigWF callee.toSymbolicFunDecl = true)
    (hmain_wf : funDeclNestedSigWF (SafeFunDecl.ofDecl mainFd).toSymbolicFunDecl = true)
    (hne : callee.decl.name ≠ mainFd.name)
    (hcalled : (SafeFunDecl.ofDecl mainFd).toSymbolicFunDecl.body.calledFuns = [callee.decl.name])
    (hbc_callee : BorrowChecksSafeNested
      (multiCallerLinkedProg callee mainFd f_sem_callee
        (mainSem (fun nm => if nm == callee.decl.name then some f_sem_callee else none))).toSymbolicProg
      (multiCallerLinkedProg callee mainFd f_sem_callee
        (mainSem (fun nm => if nm == callee.decl.name then some f_sem_callee else none))).fnEnv
      callee.toSymbolicFunDecl f_sem_callee)
    (hbc_main : let baseEnv : FnEnv EmptyE := fun nm => if nm == callee.decl.name then some f_sem_callee else none
      BorrowChecksSafeNested
        (multiCallerLinkedProg callee mainFd f_sem_callee (mainSem baseEnv)).toSymbolicProg
        baseEnv (SafeFunDecl.ofDecl mainFd).toSymbolicFunDecl (mainSem baseEnv))
    (hparams : mainFd.sig.params = [] := by rfl)
    (hnb : (toSymbolicTy mainFd.sig.retTy).hasBorrows = false := by rfl)
    (hout : mainFd.sig.outlives = [] := by rfl)
    (hwp : ∀ [LLBC.Iris.LLBCBaseGS .hasLC LLBC.Iris.LLBCS],
      ⊢@{IProp LLBC.Iris.LLBCS}
        ITree.Iris.wp MagicSpecs.empty ⊤
          (mainSem (fun nm => if nm == callee.decl.name then some f_sem_callee else none) [])
          (fun r => iprop(⌜Sum.casesOn r (fun ret => ret.1 = .lit (.int n)) (fun _ => False)⌝))) :
    let baseEnv : FnEnv EmptyE := fun nm => if nm == callee.decl.name then some f_sem_callee else none
    let lp := multiCallerLinkedProg callee mainFd f_sem_callee (mainSem baseEnv)
    _root_.Iris.ProgramLogic.adequate .NotStuck
      (PL.Iris.Expr.call mainFd.name [])
      (initPLProgRtState lp.toPLProg)
      (fun v _ => v = .val [.lit (.int n)]) := by
  intro baseEnv lp
  have hbc : ∀ fd ∈ lp.safeFuns, ∃ f_sem, lp.fnEnv fd.decl.name = some f_sem ∧
      BorrowChecksSafeNested lp.toSymbolicProg lp.fnEnv fd.toSymbolicFunDecl f_sem := by
    intro fd hfd
    simp only [lp, multiCallerLinkedProg, List.mem_cons, List.not_mem_nil, or_false] at hfd
    rcases hfd with rfl | rfl
    · exact ⟨f_sem_callee, by simp [lp, multiCallerLinkedProg, LinkedProgNested.fnEnv], hbc_callee⟩
    · refine ⟨mainSem baseEnv, by simp [lp, multiCallerLinkedProg, LinkedProgNested.fnEnv, hne.symm], ?_⟩
      refine BorrowChecksSafeNested.congr_fnEnv (fun fn hmem => ?_) hbc_main
      rw [hcalled] at hmem
      simp only [List.mem_singleton] at hmem
      subst hmem
      simp [lp, multiCallerLinkedProg, LinkedProgNested.fnEnv, baseEnv]
  have hsafe : ∀ [LLBC.Iris.LLBCBaseGS .hasLC LLBC.Iris.LLBCS],
      SafeFnBodySoundNestedProp .NotStuck LLBC.Iris.LLBCS lp
        (fun _ => MagicSpecs.empty (hlc := .hasLC) (GF := LLBC.Iris.LLBCS)) :=
    fun [_] => safeFnBodySoundNestedProp_of_stage1b _ (fun _ h => nomatch h)
      (multiCallerLinkedProg_safe_wf hcallee_wf hmain_wf) hbc
  refine pl_adequate_lit_of_linkedProgNested_wp_gen (GF := LLBC.Iris.LLBCS) (lp := lp)
    (multiCallerLinkedProg_nodup hne) (fun _ h => nomatch h) hbc (.int n)
    (sig := mainFd.sig)
    (by simp [lp, LinkedProgNested.findSig?, multiCallerLinkedProg, LinkedProgNested.allSigs, LLBC.FunDecl.sig, hne])
    hparams hnb (f_sem := mainSem baseEnv)
    (by simp [lp, multiCallerLinkedProg, LinkedProgNested.fnEnv, hne.symm])
    (fun [_] _ => ?_) hout
  imodintro; iexists (fun _ => MagicSpecs.empty)
  isplitl []
  · ipureintro; exact ⟨hsafe, fun _ h => nomatch h⟩
  · exact @hwp _

theorem multiCallerDag_adequate_of_wp
    (callee : SafeFunDecl) (mainFd : LLBC.FunDecl)
    (f_sem_callee : FnSem EmptyE)
    (mainSem : FnEnv EmptyE → FnSem EmptyE)
    (n : Int)
    (hcallee_wf : funDeclDagSigWF callee.toSymbolicFunDecl = true)
    (hmain_wf : funDeclDagSigWF (SafeFunDecl.ofDecl mainFd).toSymbolicFunDecl = true)
    (hne : callee.decl.name ≠ mainFd.name)
    (hcalled : (SafeFunDecl.ofDecl mainFd).toSymbolicFunDecl.body.calledFuns = [callee.decl.name])
    (hbc_callee : BorrowChecksSafeNested
      (multiCallerLinkedProg callee mainFd f_sem_callee
        (mainSem (fun nm => if nm == callee.decl.name then some f_sem_callee else none))).toSymbolicProg
      (multiCallerLinkedProg callee mainFd f_sem_callee
        (mainSem (fun nm => if nm == callee.decl.name then some f_sem_callee else none))).fnEnv
      callee.toSymbolicFunDecl f_sem_callee)
    (hbc_main : let baseEnv : FnEnv EmptyE := fun nm => if nm == callee.decl.name then some f_sem_callee else none
      BorrowChecksSafeNested
        (multiCallerLinkedProg callee mainFd f_sem_callee (mainSem baseEnv)).toSymbolicProg
        baseEnv (SafeFunDecl.ofDecl mainFd).toSymbolicFunDecl (mainSem baseEnv))
    (hparams : mainFd.sig.params = [] := by rfl)
    (hnb : (toSymbolicTy mainFd.sig.retTy).hasBorrows = false := by rfl)
    (hout : mainFd.sig.outlives = [] := by rfl)
    (hwp : ∀ [LLBC.Iris.LLBCBaseGS .hasLC LLBC.Iris.LLBCS],
      ⊢@{IProp LLBC.Iris.LLBCS}
        ITree.Iris.wp MagicSpecs.empty ⊤
          (mainSem (fun nm => if nm == callee.decl.name then some f_sem_callee else none) [])
          (fun r => iprop(⌜Sum.casesOn r (fun ret => ret.1 = .lit (.int n)) (fun _ => False)⌝))) :
    let baseEnv : FnEnv EmptyE := fun nm => if nm == callee.decl.name then some f_sem_callee else none
    let lp := multiCallerLinkedProg callee mainFd f_sem_callee (mainSem baseEnv)
    _root_.Iris.ProgramLogic.adequate .NotStuck
      (PL.Iris.Expr.call mainFd.name [])
      (initPLProgRtState lp.toPLProg)
      (fun v _ => v = .val [.lit (.int n)]) := by
  intro baseEnv lp
  have hbc : ∀ fd ∈ lp.safeFuns, ∃ f_sem, lp.fnEnv fd.decl.name = some f_sem ∧
      BorrowChecksSafeNested lp.toSymbolicProg lp.fnEnv fd.toSymbolicFunDecl f_sem := by
    intro fd hfd
    simp only [lp, multiCallerLinkedProg, List.mem_cons, List.not_mem_nil, or_false] at hfd
    rcases hfd with rfl | rfl
    · exact ⟨f_sem_callee, by simp [lp, multiCallerLinkedProg, LinkedProgNested.fnEnv], hbc_callee⟩
    · refine ⟨mainSem baseEnv, by simp [lp, multiCallerLinkedProg, LinkedProgNested.fnEnv, hne.symm], ?_⟩
      refine BorrowChecksSafeNested.congr_fnEnv (fun fn hmem => ?_) hbc_main
      rw [hcalled] at hmem
      simp only [List.mem_singleton] at hmem
      subst hmem
      simp [lp, multiCallerLinkedProg, LinkedProgNested.fnEnv, baseEnv]
  have hsafe : ∀ [LLBC.Iris.LLBCBaseGS .hasLC LLBC.Iris.LLBCS],
      SafeFnBodySoundNestedProp .NotStuck LLBC.Iris.LLBCS lp
        (fun _ => MagicSpecs.empty (hlc := .hasLC) (GF := LLBC.Iris.LLBCS)) :=
    fun [_] => safeFnBodySoundNestedProp_of_dag _ (fun _ h => nomatch h)
      (multiCallerLinkedProg_safe_dag_wf hcallee_wf hmain_wf) hbc
  refine pl_adequate_lit_of_linkedProgNested_wp_gen (GF := LLBC.Iris.LLBCS) (lp := lp)
    (multiCallerLinkedProg_nodup hne) (fun _ h => nomatch h) hbc (.int n)
    (sig := mainFd.sig)
    (by simp [lp, LinkedProgNested.findSig?, multiCallerLinkedProg, LinkedProgNested.allSigs, LLBC.FunDecl.sig, hne])
    hparams hnb (f_sem := mainSem baseEnv)
    (by simp [lp, multiCallerLinkedProg, LinkedProgNested.fnEnv, hne.symm])
    (fun [_] _ => ?_) hout
  imodintro; iexists (fun _ => MagicSpecs.empty)
  isplitl []
  · ipureintro; exact ⟨hsafe, fun _ h => nomatch h⟩
  · exact @hwp _

abbrev noPol : LLBCSharp.State → LLBCSharp.Stmt → Option (List ReorgStep) :=
  fun _ _ => none

theorem borrowChecksSafeNested_of_synthSome {E : Effect}
    {prog : LLBCSharp.Prog} {fnEnv : FnEnv E} {fd : LLBCSharp.FunDecl} {fuel : Nat}
    (hsome : (synthesizeFunSemITree? noPol prog fnEnv fd fuel).isSome = true) :
    BorrowChecksSafeNested prog fnEnv fd
      ((synthesizeFunSemITree? noPol prog fnEnv fd fuel).get hsome) :=
  borrowChecksSafeNested_of_flat_compiled
    (borrowChecksSem_of_synthesizeFunSemITree? (Option.some_get hsome).symm)

theorem borrowChecksSafeNested_of_synthSome_getD {E : Effect}
    {prog : LLBCSharp.Prog} {fnEnv : FnEnv E} {fd : LLBCSharp.FunDecl} {fuel : Nat}
    {dflt : FnSem E}
    (hsome : (synthesizeFunSemITree? noPol prog fnEnv fd fuel).isSome = true) :
    BorrowChecksSafeNested prog fnEnv fd
      ((synthesizeFunSemITree? noPol prog fnEnv fd fuel).getD dflt) := by
  cases h : synthesizeFunSemITree? noPol prog fnEnv fd fuel with
  | none => simp [h] at hsome
  | some sem =>
    exact borrowChecksSafeNested_of_flat_compiled
      (borrowChecksSem_of_synthesizeFunSemITree? h)

end LeanDev.LLBC.NormITreeMulti
