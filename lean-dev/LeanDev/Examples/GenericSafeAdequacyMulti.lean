import LeanDev.Examples.GenericSafeCallersMulti
import LeanDev.Examples.GenericSafeInstMulti
import LeanDev.Examples.NormITreeLhs
import LeanDev.UnsafeAutomation
import LeanDev.ITree.Iris.Tactics

/-!
# Parametric End-to-End `PL.Iris` Adequacy for Multi-Lifetime `(&'2 mut Int, &'3 mut Int)` Callers (`Examples/GenericSafeAdequacyMulti.lean`)

Proves end-to-end `_root_.Iris.ProgramLogic.adequate .NotStuck` return-value theorems
for all 4 concrete closed callers in `Examples/GenericSafeCallersMulti.lean`
(`main_id_mut_pair`, `main_swap_mut_pair`, `main_choose_mut_pair`, `main_f_mut2_mut_pair`),
parameterized over `f_sem_callee`, its `BorrowChecksSafeNested` proof, and a
tau/bind-insensitive `wpPure` functional specification.
-/

namespace LeanDev.LLBC.GenericSafeAdequacyMulti

open LeanDev
open LeanDev.ITree LeanDev.ITree.Iris
open LeanDev.LLBC
open LeanDev.LLBCSharp
open LeanDev.LLBC.GenericSafeMulti
open LeanDev.LLBC.GenericSafeMultiInst
open _root_.Iris _root_.Iris.BI _root_.Iris.ProofMode

/-! ## Section 1: Pure `fnEnv` / `Prog` Helpers & Generic Adequacy Wrappers -/

local elab "gen_wp_cont" : tactic => Lean.Elab.Tactic.withMainContext do
  let mvarId ← Lean.Elab.Tactic.getMainGoal
  let tgt ← mvarId.getType
  let wpExpr := tgt.getAppArgs.back!
  let wpFn := wpExpr.getAppFn
  let wpArgs := wpExpr.getAppArgs
  if wpFn.isConstOf ``ITree.Iris.wp && wpArgs.size >= 1 then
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

private def isITreeStopName (c : Lean.Name) : Bool :=
  c == ``ITree.bind || c == ``ITree.ret || c == ``ITree.later ||
  c == ``ITree.panic || c == ``ITree.ub || c == ``ITree.trigger

private def isFSemHeadExpr (fn : Lean.Expr) : Bool :=
  match fn with
  | .const n _ => n == ``LeanDev.ExternFun.fSem || n == ``LeanDev.ExternFunNested.fSem
  | _ => false

private partial def isCbvMetaTy : Lean.Expr → Bool
  | e =>
    let fn := e.getAppFn
    let args := e.getAppArgs
    if fn.isConstOf ``Bool || fn.isConstOf ``Nat ||
       fn.isConstOf ``LLBCSharp.RegionAbs || fn.isConstOf ``LLBCSharp.ProjReleaseLink ||
       fn.isConstOf ``LLBCSharp.DataTy || fn.isConstOf ``LLBC.Ty ||
       fn.isConstOf ``LLBCSharp.SlotKey || fn.isConstOf ``LLBC.RegionVar ||
       fn.isConstOf ``LLBCSharp.AbsId || fn.isConstOf ``LLBCSharp.SymId then true
    else if (fn.isConstOf ``List || fn.isConstOf ``Option) && args.size == 1 then
      isCbvMetaTy args[0]!
    else if fn.isConstOf ``Prod && args.size == 2 then
      isCbvMetaTy args[0]! && isCbvMetaTy args[1]!
    else false

private def isNormHeadConst (n : Lean.Name) : Bool :=
  n == ``LLBCSharp.applyProjLinksITree ||
  n == ``LLBCSharp.applyProjLinksNestedITree ||
  n == ``LLBCSharp.applyPendingLoanWrapsITree ||
  n == ``LLBCSharp.applyChildOutsITree ||
  n == ``LLBCSharp.applyReorgEndAbsITree ||
  n == ``LLBCSharp.applyReorgEndAbsNestedITree ||
  n == ``LLBCSharp.applyReorgEndMutITree ||
  n == ``LLBCSharp.applyReorgEndShrLoanITree ||
  n == ``LLBCSharp.applyReorgExpandSymPairITree ||
  n == ``LLBCSharp.applyReorgExpandSymRefMutITree ||
  n == ``LLBCSharp.applyReorgExpandSymRefMutNestedITree ||
  n == ``LLBCSharp.applyReorgExpandSymRefITree ||
  n == ``LLBCSharp.applyReorgSplitPendingMutITree ||
  n == ``LLBCSharp.applyReorgSplitPendingMultiITree ||
  n == ``LLBCSharp.applyAssignITree ||
  n == ``LLBCSharp.applyCallSymbolicITree ||
  n == ``LLBCSharp.evalHoleITree ||
  n == ``LLBCSharp.holeUpdateITree ||
  n == ``LLBCSharp.holeToITreeState ||
  n == ``LLBCSharp.translatePlaceUpdateITree ||
  n == ``LLBCSharp.SemEnv.getVar ||
  n == ``LLBCSharp.SemEnv.getBack ||
  n == ``LLBCSharp.bindEndAbsPairs ||
  n == ``LLBCSharp.bindValSymsValITree ||
  n == ``LLBCSharp.EvalArgsListITree ||
  n == ``LLBCSharp.synthesizeMergeAbsITree ||
  n == ``LLBCSharp.synthesizeMergeAbsWaitsITree ||
  n == ``LLBCSharp.synthesizeMergeParentChildITree ||
  n == ``LLBCSharp.synthesizeAbsPermITree ||
  n == ``LLBCSharp.synthesizeAbsPermProjsITree

private def fastEqTrans (p1 p2 : Lean.Expr) : Lean.MetaM Lean.Expr := do
  let ty1 ← Lean.Meta.inferType p1
  let ty2 ← Lean.Meta.inferType p2
  if let some (α, a, b1) := ty1.eq? then
    if let some (_, b2, c) := ty2.eq? then
      if b1 == b2 then
        let u ← Lean.Meta.getLevel α
        return Lean.mkAppN (Lean.mkConst ``Eq.trans [u]) #[α, a, b1, c, p1, p2]
  Lean.Meta.mkEqTrans p1 p2

private def joinEqProofs (p1? p2? : Option Lean.Expr) : Lean.MetaM (Option Lean.Expr) := do
  match p1?, p2? with
  | none, p => pure p
  | p, none => pure p
  | some p1, some p2 => some <$> fastEqTrans p1 p2

private def congrArgAt? (fn : Lean.Expr) (args : Array Lean.Expr) (i : Nat)
    (aNew prf : Lean.Expr) : Lean.MetaM (Option Lean.Expr) := do
  let aOld := args[i]!
  let aTy ← Lean.Meta.inferType aOld
  let cur := Lean.mkAppN fn args
  let curTy ← Lean.Meta.inferType cur
  let f ← Lean.Meta.withLocalDeclD `x aTy fun x =>
    Lean.Meta.mkLambdaFVars #[x] (Lean.mkAppN fn (args.set! i x))
  let u ← Lean.Meta.getLevel aTy
  let v ← Lean.Meta.getLevel curTy
  return some (Lean.mkAppN (Lean.mkConst ``congrArg [u, v])
    #[aTy, curTy, aOld, aNew, f, prf])

private theorem abs_set_eq {Ω₁ Ω₂ : State} (h : Ω₁.abs = Ω₂.abs) (k : LLBCSharp.Ident) (w : LLBCSharp.Val) :
    (Ω₁.set k w).abs = Ω₂.abs := h

private theorem abs_erase_eq {Ω₁ Ω₂ : State} (h : Ω₁.abs = Ω₂.abs) (k : LLBCSharp.Ident) :
    (Ω₁.erase k).abs = Ω₂.abs := h

private theorem abs_mk_env (env : LLBCSharp.Env) (abs : List RegionAbs) :
    (LLBCSharp.State.mk env abs).abs = (LLBCSharp.State.mk State.empty.env abs).abs := rfl

private theorem abs_updateAbsVals {Ω₁ Ω₂ : State} (h : Ω₁.abs = Ω₂.abs) (a : AbsId) (vs : List LLBCSharp.Val) :
    (Ω₁.updateAbsVals a vs).abs = (Ω₂.updateAbsVals a vs).abs := by
  simp [LLBCSharp.State.updateAbsVals, h]

private theorem abs_updateAbsProjs {Ω₁ Ω₂ : State} (h : Ω₁.abs = Ω₂.abs) (a : AbsId) (ps : List LLBCSharp.AbsProj) :
    (Ω₁.updateAbsProjs a ps).abs = (Ω₂.updateAbsProjs a ps).abs := by
  simp [LLBCSharp.State.updateAbsProjs, h]

private theorem abs_updateAbs {Ω₁ Ω₂ : State} (h : Ω₁.abs = Ω₂.abs) (a : AbsId)
    (vs : List LLBCSharp.Val) (ps : List LLBCSharp.AbsProj) :
    (Ω₁.updateAbs a vs ps).abs = (Ω₂.updateAbs a vs ps).abs := by
  simp [LLBCSharp.State.updateAbs, h]

private theorem abs_updateAbsNoPureShr {Ω₁ Ω₂ : State} (h : Ω₁.abs = Ω₂.abs) (a : AbsId) (b : Bool) :
    (Ω₁.updateAbsNoPureShr a b).abs = (Ω₂.updateAbsNoPureShr a b).abs := by
  simp [LLBCSharp.State.updateAbsNoPureShr, h]

private theorem abs_pushAbs {Ω₁ Ω₂ : State} (h : Ω₁.abs = Ω₂.abs) (A : RegionAbs) :
    (Ω₁.pushAbs A).abs = (Ω₂.pushAbs A).abs := by
  simp [LLBCSharp.State.pushAbs, h]

private theorem abs_pushAbsList {Ω₁ Ω₂ : State} (h : Ω₁.abs = Ω₂.abs) (As : List RegionAbs) :
    (Ω₁.pushAbsList As).abs = (Ω₂.pushAbsList As).abs := by
  simp [LLBCSharp.State.pushAbsList, h]

private theorem abs_removeAbs {Ω₁ Ω₂ : State} (h : Ω₁.abs = Ω₂.abs) (a : AbsId) :
    (Ω₁.removeAbs a).abs = (Ω₂.removeAbs a).abs := by
  simp [LLBCSharp.State.removeAbs, h]

private theorem abs_removeWaitsOnAll {Ω₁ Ω₂ : State} (h : Ω₁.abs = Ω₂.abs) (a : AbsId) :
    (Ω₁.removeWaitsOnAll a).abs = (Ω₂.removeWaitsOnAll a).abs := by
  simp [LLBCSharp.State.removeWaitsOnAll, h]

private theorem abs_rewriteWaitsOnAll {Ω₁ Ω₂ : State} (h : Ω₁.abs = Ω₂.abs) (a_new a_old : AbsId) :
    (Ω₁.rewriteWaitsOnAll a_new a_old).abs = (Ω₂.rewriteWaitsOnAll a_new a_old).abs := by
  simp [LLBCSharp.State.rewriteWaitsOnAll, h]

private theorem abs_resolvePendingLoanProjs {Ω₁ Ω₂ : State} (h : Ω₁.abs = Ω₂.abs)
    (ℓ : Loan) (σ_new : LLBCSharp.SymId) :
    (Ω₁.resolvePendingLoanProjs ℓ σ_new).abs = (Ω₂.resolvePendingLoanProjs ℓ σ_new).abs := by
  simp [LLBCSharp.State.resolvePendingLoanProjs, h]

private theorem abs_expandSymPairProjs {Ω₁ Ω₂ : State} (h : Ω₁.abs = Ω₂.abs)
    (σ σ₀ σ₁ : LLBCSharp.SymId) (τ₀ τ₁ : LLBCSharp.Ty) :
    (Ω₁.expandSymPairProjs σ σ₀ σ₁ τ₀ τ₁).abs = (Ω₂.expandSymPairProjs σ σ₀ σ₁ τ₀ τ₁).abs := by
  simp [LLBCSharp.State.expandSymPairProjs, h]

private theorem abs_expandSymRefProjs {Ω₁ Ω₂ : State} (h : Ω₁.abs = Ω₂.abs)
    (ownerId : AbsId) (ℓ : Loan) (σ σ₀ : LLBCSharp.SymId) (ρ : LLBC.RegionVar) (τ₀ : LLBCSharp.Ty) :
    (Ω₁.expandSymRefProjs ownerId ℓ σ σ₀ ρ τ₀).abs = (Ω₂.expandSymRefProjs ownerId ℓ σ σ₀ ρ τ₀).abs := by
  simp [LLBCSharp.State.expandSymRefProjs, h]

private theorem abs_expandSymRefMutNestedProjs {Ω₁ Ω₂ : State} (h : Ω₁.abs = Ω₂.abs)
    (ownerId : AbsId) (ℓ : Loan) (σ σ₀ : LLBCSharp.SymId) (r : LLBC.RegionVar) (τ₀ : LLBCSharp.Ty) :
    (Ω₁.expandSymRefMutNestedProjs ownerId ℓ σ σ₀ r τ₀).abs =
      (Ω₂.expandSymRefMutNestedProjs ownerId ℓ σ σ₀ r τ₀).abs := by
  simp [LLBCSharp.State.expandSymRefMutNestedProjs, h]

private theorem abs_expandSymSumLeftProjs {Ω₁ Ω₂ : State} (h : Ω₁.abs = Ω₂.abs)
    (σ σ₀ : LLBCSharp.SymId) (τ₀ : LLBCSharp.Ty) :
    (Ω₁.expandSymSumLeftProjs σ σ₀ τ₀).abs = (Ω₂.expandSymSumLeftProjs σ σ₀ τ₀).abs := by
  simp [LLBCSharp.State.expandSymSumLeftProjs, h]

private theorem abs_expandSymSumRightProjs {Ω₁ Ω₂ : State} (h : Ω₁.abs = Ω₂.abs)
    (σ σ₁ : LLBCSharp.SymId) (τ₁ : LLBCSharp.Ty) :
    (Ω₁.expandSymSumRightProjs σ σ₁ τ₁).abs = (Ω₂.expandSymSumRightProjs σ σ₁ τ₁).abs := by
  simp [LLBCSharp.State.expandSymSumRightProjs, h]

private theorem abs_updateAbsListMulti {Ω₁ Ω₂ : State} (h : Ω₁.abs = Ω₂.abs)
    (targets : List LLBCSharp.SplitPendingTarget) (v_gb : LLBCSharp.Val) (τ_in : LLBCSharp.Ty) :
    (LLBCSharp.updateAbsListMulti Ω₁ targets v_gb τ_in).abs =
      (LLBCSharp.updateAbsListMulti Ω₂ targets v_gb τ_in).abs := by
  simp [LLBCSharp.updateAbsListMulti, h]

private theorem applyProjLinksITree_nil_eq_local {E : Effect}
    (table : List ((SlotKey × DataTy) × DataVal)) (ρ : SemEnv E) :
    LLBCSharp.applyProjLinksITree table [] ρ = some ρ := rfl

private theorem applyProjLinksNestedITree_nil_eq_local {E : Effect}
    (edgeChildTys : AbsId → AbsId → List DataTy)
    (absList : List RegionAbs)
    (outTable : List ((SlotKey × DataTy) × DataVal)) (ρ : SemEnv E) :
    LLBCSharp.applyProjLinksNestedITree edgeChildTys absList outTable [] ρ = some ρ := rfl

private theorem edgeChildTysOf_eq_of_abs_eq {Ω₁ Ω₂ : State} (h : Ω₁.abs = Ω₂.abs)
    (p c : AbsId) :
    Ω₁.edgeChildTysOf p c = Ω₂.edgeChildTysOf p c := by
  simp [LLBCSharp.State.edgeChildTysOf, LLBCSharp.State.findAbs?, h]

private theorem findAbs?_eq_of_abs_eq {Ω₁ Ω₂ : State} (h : Ω₁.abs = Ω₂.abs) (a : AbsId) :
    Ω₁.findAbs? a = Ω₂.findAbs? a := by
  simp [LLBCSharp.State.findAbs?, h]

private theorem applyReorgEndAbsNestedITree_congr_abs {E : Effect} {R : Type}
    (A : RegionAbs) (absPreResolve : List RegionAbs)
    {Ω₁ Ω₂ : State} (h : Ω₁.abs = Ω₂.abs)
    (links : List LLBCSharp.ProjReleaseLink) (pairs : List (LLBCSharp.Unnamed × LLBCSharp.SymId × LLBCSharp.Ty))
    (nestedPairs : List (LLBCSharp.Unnamed × LLBCSharp.Loan × LLBCSharp.SymId × LLBCSharp.Ty))
    (k_shr : ContITree E R) (ρ : SemEnv E) :
    LLBCSharp.applyReorgEndAbsNestedITree A absPreResolve Ω₁ links pairs nestedPairs k_shr ρ =
      LLBCSharp.applyReorgEndAbsNestedITree A absPreResolve Ω₂ links pairs nestedPairs k_shr ρ := by
  have he : Ω₁.edgeChildTysOf = Ω₂.edgeChildTysOf := by
    funext p c; exact edgeChildTysOf_eq_of_abs_eq h p c
  simp only [LLBCSharp.applyReorgEndAbsNestedITree, he, h]

private theorem hole_insideAbs_of_root_abs {h : LLBCSharp.Hole} {a : AbsId} {i : Nat}
    (hr : h.root = .abs a i) : h.insideAbs = true := by
  induction h with
  | id _ => simp [LLBCSharp.Hole.root] at hr
  | abs _ _ => rfl
  | step h _ ih => exact ih hr

private theorem lookup_eq_of_insideAbs {h : LLBCSharp.Hole} {Ω₁ Ω₂ : State}
    (habs : h.insideAbs = true) (heq : Ω₁.abs = Ω₂.abs) :
    Ω₁.lookup h = Ω₂.lookup h := by
  induction h with
  | id _ => simp [LLBCSharp.Hole.insideAbs] at habs
  | abs a idx => simp [LLBCSharp.State.lookup, LLBCSharp.State.findAbs?, heq]
  | step h δ ih => cases δ <;> simp [LLBCSharp.State.lookup, ih habs]

private theorem lookup_eq_of_env_eq {h : LLBCSharp.Hole} {Ω₁ Ω₂ : State}
    (hn : h.insideAbs = false) (heq : Ω₁.env = Ω₂.env) :
    Ω₁.lookup h = Ω₂.lookup h := by
  induction h with
  | id i => simp [LLBCSharp.State.lookup, LLBCSharp.State.get?, heq]
  | abs _ _ => simp [LLBCSharp.Hole.insideAbs] at hn
  | step h δ ih => cases δ <;> simp [LLBCSharp.State.lookup, ih hn]

private theorem holeToITreeState_eq_of_env_eq {E : Effect} {Ω₁ Ω₂ : State} {h : LLBCSharp.Hole}
    (hn : h.insideAbs = false) (heq : Ω₁.env = Ω₂.env) :
    LLBCSharp.holeToITreeState (E := E) Ω₁ h = LLBCSharp.holeToITreeState (E := E) Ω₂ h := by
  simp [LLBCSharp.holeToITreeState, lookup_eq_of_env_eq hn heq]

private theorem holeToITreeState_eq_of_abs_eq {E : Effect} {Ω₁ Ω₂ : State} {h : LLBCSharp.Hole}
    (ha : h.insideAbs = true) (heq : Ω₁.abs = Ω₂.abs) :
    LLBCSharp.holeToITreeState (E := E) Ω₁ h = LLBCSharp.holeToITreeState (E := E) Ω₂ h := by
  simp [LLBCSharp.holeToITreeState, lookup_eq_of_insideAbs ha heq]

private def lookupValAux (v₀ : Option LLBCSharp.Val) : LLBCSharp.Hole → Option LLBCSharp.Val
  | .id _ => v₀
  | .abs _ _ => none
  | .step h .fst => match lookupValAux v₀ h with | some (.pair v _) => some v | _ => none
  | .step h .snd => match lookupValAux v₀ h with | some (.pair _ v) => some v | _ => none
  | .step h .left => match lookupValAux v₀ h with | some (.left v _) => some v | _ => none
  | .step h .right => match lookupValAux v₀ h with | some (.right v _) => some v | _ => none
  | .step h .borrowMut => match lookupValAux v₀ h with | some (.borrowMut _ v) => some v | _ => none
  | .step h .loanShr => match lookupValAux v₀ h with | some (.loanShr _ v) => some v | _ => none

private def holeToITreeStateOfLookupVal {E : Effect} (ov : Option LLBCSharp.Val) (h : LLBCSharp.Hole) :
    Option (SemEnv E → ITree (BaseE ⊕ₑ E) DataVal) :=
  match ov.map LLBCSharp.Val.stripLoans with
  | some (.sym σ _) | some (.symB σ _)
  | some (.borrowMut _ (.sym σ _)) | some (.borrowMut _ (.symB σ _)) =>
    some (fun ρ =>
      match ρ.getVar (.sym σ) with
      | some dv => .ret dv
      | none => ITree.panic)
  | some (.bot _) | some (.loanMut _ _) | none => none
  | _ => LLBCSharp.evalHoleITree h

private theorem lookup_set_ne_of_root {Ω : State} {i j : LLBCSharp.Ident} {w : LLBCSharp.Val}
    {h : LLBCSharp.Hole} (hr : h.root = .id i) (hne : (i == j) = false) :
    (Ω.set j w).lookup h = Ω.lookup h := by
  induction h with
  | id k =>
    simp only [LLBCSharp.Hole.root, LLBCSharp.HoleRoot.id.injEq] at hr
    subst hr
    simp [LLBCSharp.State.lookup, hne]
  | abs _ _ => simp [LLBCSharp.Hole.root] at hr
  | step h δ ih => cases δ <;> simp [LLBCSharp.State.lookup, ih hr]

private theorem lookup_eq_lookupValAux_set {Ω : State} {j : LLBCSharp.Ident} {w : LLBCSharp.Val}
    {h : LLBCSharp.Hole} (hr : h.root = .id j) :
    (Ω.set j w).lookup h = lookupValAux (some w) h := by
  induction h with
  | id i =>
    simp only [LLBCSharp.Hole.root, LLBCSharp.HoleRoot.id.injEq] at hr
    subst hr
    simp [LLBCSharp.State.lookup, lookupValAux]
  | abs _ _ => simp [LLBCSharp.Hole.root] at hr
  | step h δ ih =>
    cases δ <;> simp only [LLBCSharp.State.lookup, lookupValAux] <;> rw [ih hr] <;> rfl

private theorem lookup_eq_lookupValAux_set_beq {Ω : State} {i j : LLBCSharp.Ident} {w : LLBCSharp.Val}
    {h : LLBCSharp.Hole} (hr : h.root = .id i) (hbeq : (i == j) = true) :
    (Ω.set j w).lookup h = lookupValAux (some w) h := by
  have heq : i = j := beq_iff_eq.mp hbeq
  subst heq
  exact lookup_eq_lookupValAux_set hr

private theorem lookup_erase_ne_of_root {Ω : State} {i j : LLBCSharp.Ident}
    {h : LLBCSharp.Hole} (hr : h.root = .id i) (hne : (i == j) = false) :
    (Ω.erase j).lookup h = Ω.lookup h := by
  induction h with
  | id k =>
    simp only [LLBCSharp.Hole.root, LLBCSharp.HoleRoot.id.injEq] at hr
    subst hr
    simp [LLBCSharp.State.lookup, hne]
  | abs _ _ => simp [LLBCSharp.Hole.root] at hr
  | step h δ ih => cases δ <;> simp [LLBCSharp.State.lookup, ih hr]

private theorem lookup_erase_eq_none_of_root {Ω : State} {j : LLBCSharp.Ident}
    {h : LLBCSharp.Hole} (hr : h.root = .id j) :
    (Ω.erase j).lookup h = none := by
  induction h with
  | id i =>
    simp only [LLBCSharp.Hole.root, LLBCSharp.HoleRoot.id.injEq] at hr
    subst hr
    simp [LLBCSharp.State.lookup]
  | abs _ _ => simp [LLBCSharp.Hole.root] at hr
  | step h δ ih => cases δ <;> simp [LLBCSharp.State.lookup, ih hr]

private theorem lookup_erase_eq_none_beq {Ω : State} {i j : LLBCSharp.Ident}
    {h : LLBCSharp.Hole} (hr : h.root = .id i) (hbeq : (i == j) = true) :
    (Ω.erase j).lookup h = none := by
  have heq : i = j := beq_iff_eq.mp hbeq
  subst heq
  exact lookup_erase_eq_none_of_root hr

private theorem lookup_empty_not_insideAbs {h : LLBCSharp.Hole}
    (hn : h.insideAbs = false) :
    State.empty.lookup h = none := by
  induction h with
  | id i => simp [LLBCSharp.State.lookup]
  | abs _ _ => simp [LLBCSharp.Hole.insideAbs] at hn
  | step h δ ih => cases δ <;> simp [LLBCSharp.State.lookup, ih hn]

private theorem holeToITreeState_congr_st {E : Effect} {Ω₁ Ω₂ : State} {h : LLBCSharp.Hole}
    (heq : Ω₁.lookup h = Ω₂.lookup h) :
    LLBCSharp.holeToITreeState (E := E) Ω₁ h = LLBCSharp.holeToITreeState (E := E) Ω₂ h := by
  simp [LLBCSharp.holeToITreeState, heq]

private theorem holeToITreeState_congr_lookup {E : Effect} {Ω : State} {h : LLBCSharp.Hole}
    {ov : Option LLBCSharp.Val} (heq : Ω.lookup h = ov) :
    LLBCSharp.holeToITreeState (E := E) Ω h = holeToITreeStateOfLookupVal (E := E) ov h := by
  simp only [LLBCSharp.holeToITreeState, holeToITreeStateOfLookupVal, heq]
  rfl

private theorem update_abs_map_eq_of_insideAbs {h : LLBCSharp.Hole} {Ω₁ Ω₂ : State}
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

private theorem update_bind_findAbs?_eq_of_map {o₁ o₂ : Option State}
    (hmap : o₁.map (·.abs) = o₂.map (·.abs)) (absId : AbsId) :
    o₁.bind (·.findAbs? absId) = o₂.bind (·.findAbs? absId) := by
  cases o₁ <;> cases o₂ <;> simp [LLBCSharp.State.findAbs?] at hmap ⊢
  exact congrArg (List.find? (fun A => A.absId == absId)) hmap

private theorem update_isSome_of_lookup_isSome {h : LLBCSharp.Hole} {Ω : State}
    {w : LLBCSharp.Val} (hl : (Ω.lookup h).isSome = true) :
    (Ω.update h w).isSome = true := by
  induction h generalizing w with
  | id i => simp [LLBCSharp.State.update]
  | abs a idx =>
    simp only [LLBCSharp.State.lookup] at hl
    simp only [LLBCSharp.State.update]
    cases hfa : Ω.findAbs? a <;> simp [hfa] at hl ⊢
    case some A => simp [hl]
  | step h δ ih =>
    cases δ <;> simp only [LLBCSharp.State.lookup, LLBCSharp.State.update] at hl ⊢ <;>
      (rcases hlh : Ω.lookup h with _ | sv <;> simp [hlh] at hl ⊢) <;>
      cases sv <;> simp at hl ⊢ <;> exact ih (by simp [hlh])

private def applyReorgEndMutAbsLookupParts (abs : List RegionAbs) (bv? : Option LLBCSharp.Val)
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

private def applyReorgEndMutITreeAux {E : Effect} {R : Type} (Ω : State) (h_loan h_borrow : LLBCSharp.Hole)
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
                ITree.panic
                (fun backA =>
                  ITree.bind (m_v ρ) fun dv_v =>
                    let back' : BackClosure E := fun remVals =>
                      let remTable := r.2.2.2.inSlotData.zip remVals
                      let fullTable := ((SlotKey.loan r.2.1, eraseTyData r.2.2.1), dv_v) :: remTable
                      let fullArgs := r.1.inSlotData.map (lookupSlotDataVal fullTable)
                      backA (fullArgs ++ remVals.drop r.2.2.2.inSlotData.length)
                    k (ρ.setBack absId back')))))

private theorem applyReorgEndMutITree_eq_aux {E : Effect} {R : Type} (Ω : State)
    (h_loan h_borrow : LLBCSharp.Hole) (k : ContITree E R) (ρ : SemEnv E) :
    LLBCSharp.applyReorgEndMutITree Ω h_loan h_borrow k ρ =
      applyReorgEndMutITreeAux Ω h_loan h_borrow k ρ := by
  unfold LLBCSharp.applyReorgEndMutITree applyReorgEndMutITreeAux applyReorgEndMutAbsLookupParts
  cases holeToITreeState Ω h_borrow with
  | none => rfl
  | some m_v =>
    rcases hr : h_loan.root with _ | ⟨absId, idx⟩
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
                        Option.casesOn (ρ.getBack absId) ITree.panic fun backA =>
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
                        Option.casesOn (ρ.getBack absId) ITree.panic fun backA =>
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

private theorem optCasesOn_some.{v, u} {α : Type u} {β : Sort v} (x : α) (n : β) (s : α → β) :
    @Option.casesOn.{v, u} α (fun _ => β) (some x) n s = s x := rfl

private theorem optCasesOn_none.{v, u} {α : Type u} {β : Sort v} (n : β) (s : α → β) :
    @Option.casesOn.{v, u} α (fun _ => β) none n s = n := rfl

private theorem holeRootCasesOn_id.{u} {β : Sort u} (i : LLBCSharp.Ident) (f : LLBCSharp.Ident → β)
    (g : AbsId → Nat → β) :
    @LLBCSharp.HoleRoot.casesOn.{u} (fun _ => β) (.id i) f g = f i := rfl

private theorem holeRootCasesOn_abs.{u} {β : Sort u} (a : AbsId) (k : Nat) (f : LLBCSharp.Ident → β)
    (g : AbsId → Nat → β) :
    @LLBCSharp.HoleRoot.casesOn.{u} (fun _ => β) (.abs a k) f g = g a k := rfl

private def reduceCasesDiscrIdx? (e : Lean.Expr) : Option Nat :=
  match e.getAppFn with
  | .const ``Option.casesOn _ => if e.getAppNumArgs >= 5 then some 2 else none
  | .const ``Option.rec _ => if e.getAppNumArgs >= 5 then some 4 else none
  | .const ``LLBCSharp.HoleRoot.casesOn _ => if e.getAppNumArgs >= 4 then some 1 else none
  | .const ``LLBCSharp.HoleRoot.rec _ => if e.getAppNumArgs >= 4 then some 3 else none
  | _ => none

private def fastEqTransKnown (ty a b c p1 p2 : Lean.Expr) : Lean.MetaM Lean.Expr := do
  return Lean.mkAppN (Lean.mkConst ``Eq.trans [← Lean.Meta.getLevel ty]) #[ty, a, b, c, p1, p2]

private def joinEqProofsKnown (ty a b c : Lean.Expr)
    (p1? p2? : Option Lean.Expr) : Lean.MetaM (Option Lean.Expr) := do
  match p1?, p2? with
  | none, _ => return p2?
  | some _, none => return p1?
  | some p1, some p2 => return some (← fastEqTransKnown ty a b c p1 p2)

private def exprMentionsHeavyState (e : Lean.Expr) : Bool :=
  (e.find? fun s =>
    match s with
    | .const n _ =>
      n == ``LLBCSharp.State.set || n == ``LLBCSharp.State.erase ||
      n == ``LLBCSharp.FunDecl.initSymState
    | _ => false).isSome

private theorem abs_initSymState (fd : LLBCSharp.FunDecl) (paramVals : List LLBCSharp.Val)
    (A_in : List RegionAbs) :
    (fd.initSymState paramVals A_in).abs = (LLBCSharp.State.mk State.empty.env A_in).abs :=
  LLBCSharp.FunDecl.initSymState_abs fd paramVals A_in

private theorem abs_bindVars_eq {Ω₁ Ω₂ : State} (h : Ω₁.abs = Ω₂.abs)
    (vars : List (LLBC.Var × LLBCSharp.Val)) :
    (Ω₁.bindVars vars).abs = Ω₂.abs := by
  rw [LLBCSharp.State.abs_bindVars, h]

private theorem abs_bindBotVars_eq {Ω₁ Ω₂ : State} (h : Ω₁.abs = Ω₂.abs)
    (vars : List (LLBC.Var × LLBCSharp.Ty)) :
    (Ω₁.bindBotVars vars).abs = Ω₂.abs := by
  rw [LLBCSharp.State.abs_bindBotVars, h]

private theorem abs_substLoan {Ω₁ Ω₂ : State} (h : Ω₁.abs = Ω₂.abs) (ℓ_new ℓ_old : Loan) :
    (Ω₁.substLoan ℓ_new ℓ_old).abs = (Ω₂.substLoan ℓ_new ℓ_old).abs := by
  simp [LLBCSharp.State.substLoan, h]

private theorem abs_substSym {Ω₁ Ω₂ : State} (h : Ω₁.abs = Ω₂.abs)
    (σ : LLBCSharp.SymId) (w : LLBCSharp.Val) :
    (Ω₁.substSym σ w).abs = (Ω₂.substSym σ w).abs := by
  simp [LLBCSharp.State.substSym, h]

private theorem abs_substSymB {Ω₁ Ω₂ : State} (h : Ω₁.abs = Ω₂.abs)
    (σ_new σ_old : LLBCSharp.SymId) :
    (Ω₁.substSymB σ_new σ_old).abs = (Ω₂.substSymB σ_new σ_old).abs := by
  simp [LLBCSharp.State.substSymB, h]

private def applyReorgSplitPendingMultiAbsParts (abs : List RegionAbs) (bv? : Option LLBCSharp.Val)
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

private def applyReorgSplitPendingMultiITreeAux {E : Effect} {R_eff : Type}
    (abs : List RegionAbs) (m_v? : Option (SemEnv E → ITree (BaseE ⊕ₑ E) DataVal))
    (bv? : Option LLBCSharp.Val) (h_loan h_borrow : LLBCSharp.Hole)
    (ℓ : Loan) (τ_in : LLBCSharp.Ty) (targets : List LLBCSharp.SplitPendingTarget)
    (k : ContITree E R_eff) (ρ : SemEnv E) : ITree (BaseE ⊕ₑ E) R_eff :=
  let edgeChildTys := ({ State.empty with abs := abs } : State).edgeChildTysOf
  Option.casesOn m_v? (k ρ) fun m_v =>
    LLBCSharp.HoleRoot.casesOn h_loan.root (fun _ => k ρ) fun absId _ =>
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
        | _, _ => ITree.panic

private theorem applyReorgSplitPendingMultiITree_eq_aux {E : Effect} {R_eff : Type}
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
    rcases hr : h_loan.root with _ | ⟨absId, idx⟩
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

private def absOpCongrs : Array (Lean.Name × Nat × Lean.Name) :=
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

private partial def stripEnvFromStateAbs? (fuel : Nat) (st : Lean.Expr) :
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
       , (``LLBCSharp.State.substSymB, 3, ``abs_substSymB) ] do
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

private partial def normAbsListExpr (fuel : Nat) (e : Lean.Expr) : Lean.MetaM Lean.Meta.Simp.Result := do
  if fuel == 0 then return { expr := e }
  let fn := e.getAppFn
  let args := e.getAppArgs
  if fn.isConstOf ``LLBCSharp.State.abs && args.size == 1 then
    if let some (st', pf) ← stripEnvFromStateAbs? 200 args[0]! then
      let e' := Lean.mkApp (Lean.mkConst ``LLBCSharp.State.abs) st'
      return { expr := e', proof? := some pf }
    return { expr := e }
  if (fn.isConstOf ``List.map && args.size == 4) ||
     (fn.isConstOf ``List.filter && args.size == 3) ||
     (fn.isConstOf ``List.cons && args.size == 3) then
    let idx := args.size - 1
    let r ← normAbsListExpr (fuel - 1) args[idx]!
    if let some prf := r.proof? then
      if let some congPf ← congrArgAt? fn args idx r.expr prf then
        return { expr := Lean.mkAppN fn (args.set! idx r.expr), proof? := some congPf }
  if fn.isConstOf ``List.append && args.size == 3 then
    let mut cur := e
    let mut pTot? : Option Lean.Expr := none
    for idx in [1, 2] do
      let cargs := cur.getAppArgs
      let r ← normAbsListExpr (fuel - 1) cargs[idx]!
      if let some prf := r.proof? then
        if let some congPf ← congrArgAt? fn cargs idx r.expr prf then
          cur := Lean.mkAppN fn (cargs.set! idx r.expr)
          pTot? ← joinEqProofs pTot? (some congPf)
    return { expr := cur, proof? := pTot? }
  if fn.isConstOf ``HAppend.hAppend && args.size == 6 then
    let mut cur := e
    let mut pTot? : Option Lean.Expr := none
    for idx in [4, 5] do
      let cargs := cur.getAppArgs
      let r ← normAbsListExpr (fuel - 1) cargs[idx]!
      if let some prf := r.proof? then
        if let some congPf ← congrArgAt? fn cargs idx r.expr prf then
          cur := Lean.mkAppN fn (cargs.set! idx r.expr)
          pTot? ← joinEqProofs pTot? (some congPf)
    return { expr := cur, proof? := pTot? }
  return { expr := e }

private partial def peelStateLookup? (stOrig holeE : Lean.Expr) :
    Lean.MetaM (Option (Lean.Expr × Lean.Expr)) := do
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

mutual
  private partial def normDataValFastCbv (fuel : Nat) (e : Lean.Expr) : Lean.MetaM Lean.Expr := do
    if fuel == 0 then return e
    let r ← whnfNoITreeIter (fuel / 2) e false
    let e := r.expr
    let fn := e.getAppFn
    let args := e.getAppArgs
    if fn.isConstOf ``LLBCSharp.DataVal.lit && args.size == 1 then
      let l ← Lean.Meta.whnf args[0]!
      return Lean.mkAppN fn (args.set! 0 l)
    if fn.isConstOf ``LLBCSharp.DataVal.pair && args.size == 2 then
      let a ← normDataValFastCbv (fuel - 1) args[0]!
      let b ← normDataValFastCbv (fuel - 1) args[1]!
      return Lean.mkAppN fn ((args.set! 0 a).set! 1 b)
    return e

  private partial def normDataEnvCbv (fuel : Nat) (e : Lean.Expr) : Lean.MetaM Lean.Expr := do
    if fuel == 0 then return e
    let e := (← whnfNoITreeIter (fuel / 2) e false).expr
    let fn := e.getAppFn
    let args := e.getAppArgs
    if fn.isConstOf ``List.cons && args.size == 3 then
      let hd := (← whnfNoITreeIter (fuel / 2) args[1]! false).expr
      let hdFn := hd.getAppFn
      let hdArgs := hd.getAppArgs
      let hd' ←
        if hdFn.isConstOf ``Prod.mk && hdArgs.size == 4 then
          let k' := (← whnfNoITreeIter (fuel / 2) hdArgs[2]! false).expr
          let v' ← normDataValFastCbv fuel hdArgs[3]!
          pure (Lean.mkAppN hdFn ((hdArgs.set! 2 k').set! 3 v'))
        else pure hd
      let tl' ← normDataEnvCbv (fuel - 1) args[2]!
      return Lean.mkAppN fn ((args.set! 1 hd').set! 2 tl')
    return e

  private partial def normBackEnvCbv (fuel : Nat) (e : Lean.Expr) : Lean.MetaM Lean.Expr := do
    if fuel == 0 then return e
    let e := (← whnfNoITreeIter (fuel / 2) e false).expr
    let fn := e.getAppFn
    let args := e.getAppArgs
    if fn.isConstOf ``List.cons && args.size == 3 then
      let hd := (← whnfNoITreeIter (fuel / 2) args[1]! false).expr
      let hdFn := hd.getAppFn
      let hdArgs := hd.getAppArgs
      let hd' ←
        if hdFn.isConstOf ``Prod.mk && hdArgs.size == 4 then
          let k' := (← whnfNoITreeIter (fuel / 2) hdArgs[2]! false).expr
          pure (Lean.mkAppN hdFn (hdArgs.set! 2 k'))
        else pure hd
      let tl' ← normBackEnvCbv (fuel - 1) args[2]!
      return Lean.mkAppN fn ((args.set! 1 hd').set! 2 tl')
    return e

  private partial def normSemEnvCbv (fuel : Nat) (ρ : Lean.Expr) : Lean.MetaM Lean.Expr := do
    let varsExpr ← Lean.Meta.mkAppM ``LLBCSharp.SemEnv.vars #[ρ]
    let backsExpr ← Lean.Meta.mkAppM ``LLBCSharp.SemEnv.backs #[ρ]
    let vars' ← normDataEnvCbv fuel varsExpr
    let backs' ← normBackEnvCbv fuel backsExpr
    Lean.Meta.mkAppM ``LLBCSharp.SemEnv.mk #[vars', backs']

  private partial def whnfNoITreeIter (fuel : Nat) (e : Lean.Expr)
      (allowCbv : Bool := true) (tag : Nat := 0) : Lean.MetaM Lean.Meta.Simp.Result := do
    let mut cur := e
    let mut pTot? : Option Lean.Expr := none
    for _ in [:fuel] do
      if isFSemHeadExpr cur.getAppFn then
        return { expr := cur, proof? := pTot? }
      if cur.getAppFn.isLambda then
        cur := cur.headBeta
        continue
      if (← Lean.Meta.matchMatcherApp? cur (alsoCasesOn := true)).isNone &&
         (reduceCasesDiscrIdx? cur).isNone then
        cur ← Lean.Meta.whnfCore cur
      let fn := cur.getAppFn
      if isFSemHeadExpr fn then
        return { expr := cur, proof? := pTot? }
      if let .const n _ := fn then
        if isITreeStopName n then
          return { expr := cur, proof? := pTot? }
        if n == ``LLBCSharp.applyProjLinksITree && cur.getAppNumArgs == 4 then
          let args := cur.getAppArgs
          if args[2]!.consumeMData.isAppOfArity ``List.nil 1 then
            let res ← Lean.Meta.mkAppM ``Option.some #[args[3]!]
            let prf ← Lean.Meta.mkAppM ``applyProjLinksITree_nil_eq_local #[args[1]!, args[3]!]
            cur := res
            pTot? ← joinEqProofs pTot? (some prf)
            continue
        if n == ``LLBCSharp.applyProjLinksNestedITree && cur.getAppNumArgs == 6 then
          let args := cur.getAppArgs
          let linksE := args[4]!
          let linksR ←
            if !linksE.hasFVar && !linksE.hasLooseBVars then
              match ← Lean.Meta.Tactic.Cbv.cbvEntry linksE with
              | .step e' pf _ _ => pure ({ expr := e', proof? := some pf } : Lean.Meta.Simp.Result)
              | .rfl _ _ => whnfNoITreeIter (fuel / 2) linksE allowCbv tag
            else
              whnfNoITreeIter (fuel / 2) linksE allowCbv tag
          if linksR.expr.consumeMData.isAppOfArity ``List.nil 1 then
            let mut prfNil := Lean.mkAppN (Lean.mkConst ``applyProjLinksNestedITree_nil_eq_local)
              #[args[0]!, args[1]!, args[2]!, args[3]!, args[5]!]
            if linksR.expr != linksE then
              if let some lp := linksR.proof? then
                if let some congPf ← congrArgAt? fn args 4 linksR.expr lp then
                  prfNil ← fastEqTrans congPf prfNil
            if linksR.proof?.isSome || linksR.expr == linksE then
              cur ← Lean.Meta.mkAppM ``Option.some #[args[5]!]
              pTot? ← joinEqProofs pTot? (some prfNil)
              continue
        if n == ``LLBCSharp.applyReorgEndMutITree && cur.getAppNumArgs == 7 then
          let args := cur.getAppArgs
          let prf ← Lean.Meta.mkAppM ``applyReorgEndMutITree_eq_aux
            #[args[2]!, args[3]!, args[4]!, args[5]!, args[6]!]
          cur := Lean.mkAppN (Lean.mkConst ``applyReorgEndMutITreeAux fn.constLevels!) args
          pTot? ← joinEqProofs pTot? (some prf)
          continue
        if n == ``LLBCSharp.applyReorgEndAbsNestedITree && cur.getAppNumArgs == 10 && !cur.hasLooseBVars then
          let args := cur.getAppArgs
          let absPre := args[3]!
          let rPre ← normAbsListExpr 200 absPre
          if let some prf := rPre.proof? then
            if rPre.expr != absPre then
              if let some congPf ← congrArgAt? fn args 3 rPre.expr prf then
                cur := Lean.mkAppN fn (args.set! 3 rPre.expr)
                pTot? ← joinEqProofs pTot? (some congPf)
                continue
          let stOrig := args[4]!
          let emptyEnv := Lean.mkApp (Lean.mkConst ``LLBCSharp.State.env) (Lean.mkConst ``LLBCSharp.State.empty)
          let alreadyFlat :=
            stOrig.isAppOfArity ``LLBCSharp.State.mk 2 &&
            stOrig.appFn!.appArg! == emptyEnv &&
            (stOrig.appArg!.isAppOfArity ``List.nil 1 || stOrig.appArg!.isAppOfArity ``List.cons 3)
          if !alreadyFlat && !stOrig.hasFVar then
            let absE := Lean.mkApp (Lean.mkConst ``LLBCSharp.State.abs) stOrig
            let r1 ← normAbsListExpr 200 absE
            let rAbs ← do
              if (r1.expr.find? (fun e => e.isConstOf ``LLBCSharp.State.set ||
                  e.isConstOf ``LLBCSharp.State.erase || e.isConstOf ``LLBCSharp.State.update)).isNone &&
                 !r1.expr.hasFVar && !r1.expr.hasLooseBVars then
                match ← Lean.Meta.Tactic.Cbv.cbvEntry r1.expr with
                | .step e2 p2 _ _ =>
                  pure ({ expr := e2, proof? := ← joinEqProofs r1.proof? (some p2) } : Lean.Meta.Simp.Result)
                | .rfl _ _ => pure r1
              else pure r1
            if let some pfAbs := rAbs.proof? then
              let stNew := Lean.mkAppN (Lean.mkConst ``LLBCSharp.State.mk) #[emptyEnv, rAbs.expr]
              let pfAbs' ← Lean.Meta.mkExpectedTypeHint pfAbs
                (← Lean.Meta.mkEq absE (Lean.mkApp (Lean.mkConst ``LLBCSharp.State.abs) stNew))
              let prf := Lean.mkAppN (Lean.mkConst ``applyReorgEndAbsNestedITree_congr_abs)
                #[args[0]!, args[1]!, args[2]!, args[3]!, stOrig, stNew, pfAbs',
                  args[5]!, args[6]!, args[7]!, args[8]!, args[9]!]
              cur := Lean.mkAppN fn (args.set! 4 stNew)
              pTot? ← joinEqProofs pTot? (some prf)
              continue
        if n == ``LLBCSharp.State.edgeChildTysOf && cur.getAppNumArgs == 3 && !cur.hasLooseBVars then
          let args := cur.getAppArgs
          if let some (st', pf) ← stripEnvFromStateAbs? 200 args[0]! then
            let prf := Lean.mkAppN (Lean.mkConst ``edgeChildTysOf_eq_of_abs_eq)
              #[args[0]!, st', pf, args[1]!, args[2]!]
            cur := Lean.mkAppN fn (args.set! 0 st')
            pTot? ← joinEqProofs pTot? (some prf)
            continue
        if n == ``LLBCSharp.State.findAbs? && cur.getAppNumArgs == 2 && !cur.hasLooseBVars then
          let args := cur.getAppArgs
          if let some (st', pf) ← stripEnvFromStateAbs? 200 args[0]! then
            let prf := Lean.mkAppN (Lean.mkConst ``findAbs?_eq_of_abs_eq)
              #[args[0]!, st', pf, args[1]!]
            cur := Lean.mkAppN fn (args.set! 0 st')
            pTot? ← joinEqProofs pTot? (some prf)
            continue
        if n == ``LLBCSharp.State.abs && cur.getAppNumArgs == 1 && !cur.hasLooseBVars then
          let rAbs ← normAbsListExpr 200 cur
          if rAbs.expr != cur then
            cur := rAbs.expr
            pTot? ← joinEqProofs pTot? rAbs.proof?
            continue
        if n == ``LLBCSharp.State.lookup && cur.getAppNumArgs == 2 && !cur.hasLooseBVars then
          let largs := cur.getAppArgs
          if let some (rhs, prf) ← peelStateLookup? largs[0]! largs[1]! then
            cur := rhs
            pTot? ← joinEqProofs pTot? (some prf)
            continue
        if n == ``LLBCSharp.holeToITreeState && cur.getAppNumArgs == 3 && !cur.hasLooseBVars then
          let hargs := cur.getAppArgs
          let effE := hargs[0]!
          let stOrig := hargs[1]!
          let holeE := hargs[2]!
          if let some (rhsLookup, lkpPf) ← peelStateLookup? stOrig holeE then
            if rhsLookup.isAppOfArity ``LLBCSharp.State.lookup 2 then
              let stNew := rhsLookup.appFn!.appArg!
              let prf := Lean.mkAppN (Lean.mkConst ``holeToITreeState_congr_st)
                #[effE, stOrig, stNew, holeE, lkpPf]
              cur := Lean.mkAppN fn #[effE, stNew, holeE]
              pTot? ← joinEqProofs pTot? (some prf)
              continue
            else
              let prf := Lean.mkAppN (Lean.mkConst ``holeToITreeState_congr_lookup)
                #[effE, stOrig, holeE, rhsLookup, lkpPf]
              cur := Lean.mkAppN (Lean.mkConst ``holeToITreeStateOfLookupVal) #[effE, rhsLookup, holeE]
              pTot? ← joinEqProofs pTot? (some prf)
              continue
        if n == ``LeanDev.LLBC.GenericSafeAdequacyMulti.applyReorgEndMutAbsLookupParts &&
           cur.getAppNumArgs == 5 && !cur.hasLooseBVars then
          let args := cur.getAppArgs
          let r0 ← normAbsListExpr 200 args[0]!
          let mut stepped := false
          if let some prf := r0.proof? then
            if r0.expr != args[0]! then
              if let some congPf ← congrArgAt? fn args 0 r0.expr prf then
                cur := Lean.mkAppN fn (args.set! 0 r0.expr)
                pTot? ← joinEqProofs pTot? (some congPf)
                stepped := true
          if stepped then continue
          let r1 ← whnfNoITreeIter (fuel / 2) args[1]! allowCbv tag
          if r1.expr != args[1]! then
            match r1.proof? with
            | none =>
              cur := Lean.mkAppN fn (args.set! 1 r1.expr)
              continue
            | some prf =>
              if let some congPf ← congrArgAt? fn args 1 r1.expr prf then
                cur := Lean.mkAppN fn (args.set! 1 r1.expr)
                pTot? ← joinEqProofs pTot? (some congPf)
                continue
        if allowCbv && !cur.hasLooseBVars &&
           (n == ``LLBCSharp.applyProjLinksITree ||
            n == ``LLBCSharp.holeToITreeState || n == ``LLBCSharp.holeUpdateITree ||
            n == ``LLBCSharp.State.lookup ||
            n == ``LeanDev.LLBC.GenericSafeAdequacyMulti.lookupValAux ||
            n == ``LeanDev.LLBC.GenericSafeAdequacyMulti.holeToITreeStateOfLookupVal ||
            ((n == ``LLBCSharp.State.abs || n == ``LLBCSharp.State.edgeChildTysOf ||
              n == ``LLBCSharp.State.findAbs? ||
              n == ``LeanDev.LLBC.GenericSafeAdequacyMulti.applyReorgEndMutAbsLookupParts) &&
              (cur.find? (fun e => e.isConstOf ``LLBCSharp.State.set ||
                e.isConstOf ``LLBCSharp.State.erase || e.isConstOf ``LLBCSharp.State.update)).isNone)) then
          match ← Lean.Meta.Tactic.Cbv.cbvEntry cur with
          | .step cur' pf _ _ =>
            if cur' != cur then
              cur := cur'
              pTot? ← joinEqProofs pTot? (some pf)
              continue
          | .rfl _ _ => pure ()
      if let some idx := reduceCasesDiscrIdx? cur then
        let args := cur.getAppArgs
        let d := args[idx]!
        let dTy ← Lean.Meta.whnf (← Lean.Meta.inferType d)
        if !dTy.isAppOf ``ITree then
          let rDisc ← whnfNoITreeIter (fuel / 2) d allowCbv tag
          if rDisc.expr != d then
            match rDisc.proof? with
            | none =>
              cur := Lean.mkAppN fn (args.set! idx rDisc.expr)
              continue
            | some prf =>
              if let some congPf ← congrArgAt? fn args idx rDisc.expr prf then
                cur := Lean.mkAppN fn (args.set! idx rDisc.expr)
                pTot? ← joinEqProofs pTot? (some congPf)
                continue
        let d0 := d.consumeMData
        if fn.isConstOf ``Option.casesOn && args.size == 5 then
          if let .lam _ _ β _ := args[1]!.consumeMData then
            if !β.hasLooseBVars then
              if d0.isAppOfArity ``Option.some 2 then
                let x := d0.appArg!
                if pTot?.isSome then
                  let prf := Lean.mkAppN (Lean.mkConst ``optCasesOn_some fn.constLevels!)
                    #[args[0]!, β, x, args[3]!, args[4]!]
                  pTot? ← joinEqProofs pTot? (some prf)
                cur := Lean.mkApp args[4]! x
                continue
              if d0.isAppOfArity ``Option.none 1 then
                if pTot?.isSome then
                  let prf := Lean.mkAppN (Lean.mkConst ``optCasesOn_none fn.constLevels!)
                    #[args[0]!, β, args[3]!, args[4]!]
                  pTot? ← joinEqProofs pTot? (some prf)
                cur := args[3]!
                continue
        if fn.isConstOf ``LLBCSharp.HoleRoot.casesOn && args.size == 4 then
          if let .lam _ _ β _ := args[0]!.consumeMData then
            if !β.hasLooseBVars then
              if d0.isAppOfArity ``LLBCSharp.HoleRoot.id 1 then
                let x := d0.appArg!
                if pTot?.isSome then
                  let prf := Lean.mkAppN (Lean.mkConst ``holeRootCasesOn_id fn.constLevels!)
                    #[β, x, args[2]!, args[3]!]
                  pTot? ← joinEqProofs pTot? (some prf)
                cur := Lean.mkApp args[2]! x
                continue
              if d0.isAppOfArity ``LLBCSharp.HoleRoot.abs 2 then
                let a := d0.appFn!.appArg!
                let k0 := d0.appArg!
                if pTot?.isSome then
                  let prf := Lean.mkAppN (Lean.mkConst ``holeRootCasesOn_abs fn.constLevels!)
                    #[β, a, k0, args[2]!, args[3]!]
                  pTot? ← joinEqProofs pTot? (some prf)
                cur := Lean.mkAppN args[3]! #[a, k0]
                continue
        let cur' ← Lean.Meta.whnfCore cur
        if cur' != cur then
          cur := cur'
          continue
      if let some m ← Lean.Meta.matchMatcherApp? cur (alsoCasesOn := true) then
        if m.discrs.size == 1 then
          let d := m.discrs[0]!
          let dTy ← Lean.Meta.whnf (← Lean.Meta.inferType d)
          if !dTy.isAppOf ``ITree then
            let rDisc ← whnfNoITreeIter (fuel / 2) d allowCbv tag
            let d' := rDisc.expr
            if d' != d then
              let mut pMatch? : Option Lean.Expr := none
              if let some prf := rDisc.proof? then
                let motiveW ← Lean.Meta.whnf m.motive
                if let .lam _ _ motiveBody _ := motiveW then
                  if !motiveBody.hasLooseBVars then
                    pMatch? ← Lean.Meta.withLocalDeclD `d dTy fun x => do
                      let mX := { m with discrs := #[x] }.toExpr
                      let f ← Lean.Meta.mkLambdaFVars #[x] mX
                      let u ← Lean.Meta.getLevel dTy
                      let v ← Lean.Meta.getLevel motiveBody
                      return some (Lean.mkAppN (Lean.mkConst ``congrArg [u, v])
                        #[dTy, motiveBody, d, d', f, prf])
              if rDisc.proof?.isNone || pMatch?.isSome then
                cur := { m with discrs := #[d'] }.toExpr
                pTot? ← joinEqProofs pTot? pMatch?
                continue
        else if m.discrs.size == 2 then
          let d₀ := m.discrs[0]!
          let d₁ := m.discrs[1]!
          let d₀Ty ← Lean.Meta.whnf (← Lean.Meta.inferType d₀)
          let d₁Ty ← Lean.Meta.whnf (← Lean.Meta.inferType d₁)
          if !d₀Ty.isAppOf ``ITree && !d₁Ty.isAppOf ``ITree then
            let r₀ ← whnfNoITreeIter (fuel / 2) d₀ allowCbv
            let r₁ ← whnfNoITreeIter (fuel / 2) d₁ allowCbv
            let d₀' := r₀.expr
            let d₁' := r₁.expr
            if d₀' != d₀ || d₁' != d₁ then
              let mut pMatch? : Option Lean.Expr := none
              if r₀.proof?.isSome || r₁.proof?.isSome then
                let motiveW ← Lean.Meta.whnf m.motive
                if let .lam _ _ (.lam _ _ motiveBody _) _ := motiveW then
                  if !motiveBody.hasLooseBVars then
                    pMatch? ← Lean.Meta.withLocalDeclD `d0 d₀Ty fun x₀ =>
                      Lean.Meta.withLocalDeclD `d1 d₁Ty fun x₁ => do
                        let mX := { m with discrs := #[x₀, x₁] }.toExpr
                        let f ← Lean.Meta.mkLambdaFVars #[x₀, x₁] mX
                        try
                          let mut p ← Lean.Meta.mkEqRefl f
                          for (d, r) in #[(d₀, r₀), (d₁, r₁)] do
                            if r.expr == d then
                              p ← Lean.Meta.mkCongrFun p d
                            else
                              let prf ← match r.proof? with
                                | some prf => pure prf
                                | none => Lean.Meta.mkEqRefl d
                              p ← Lean.Meta.mkCongr p prf
                          pure (some p)
                        catch _ => pure none
              if (r₀.proof?.isNone && r₁.proof?.isNone) || pMatch?.isSome then
                cur := { m with discrs := #[d₀', d₁'] }.toExpr
                pTot? ← joinEqProofs pTot? pMatch?
                continue
        let cur' ← Lean.Meta.whnfCore cur
        if cur' != cur then
          cur := cur'
          continue
      if let .const n _ := fn then
        if isNormHeadConst n then
          let args := cur.getAppArgs
          let mut stepped := false
          for i in [:args.size] do
            let a := args[i]!
            let aTy ← Lean.Meta.whnf (← Lean.Meta.inferType a)
            let afn := a.getAppFn
            if aTy.isAppOf ``LLBCSharp.SemEnv && !a.isFVar &&
               !afn.isConstOf ``LLBCSharp.SemEnv.mk then
              let a' ← normSemEnvCbv 40 a
              if a' != a then
                cur := Lean.mkAppN fn (args.set! i a')
                stepped := true
                break
            if isCbvMetaTy aTy && !a.hasFVar && !a.hasLooseBVars &&
               !afn.isConstOf ``LLBCSharp.State.mk && !afn.isConstOf ``LLBCSharp.RegionAbs.mk &&
               !afn.isConstOf ``List.nil && !afn.isConstOf ``List.cons then
              if allowCbv then
                let rAbs ← normAbsListExpr 200 a
                if rAbs.expr != a then
                  if let some prf := rAbs.proof? then
                    if let some congPf ← congrArgAt? fn args i rAbs.expr prf then
                      cur := Lean.mkAppN fn (args.set! i rAbs.expr)
                      pTot? ← joinEqProofs pTot? (some congPf)
                      stepped := true
                      break
                if (a.find? (fun e => e.isConstOf ``LLBCSharp.State.set ||
                    e.isConstOf ``LLBCSharp.State.erase || e.isConstOf ``LLBCSharp.State.update)).isNone then
                  match ← Lean.Meta.Tactic.Cbv.cbvEntry a with
                  | .step a' pf _ _ =>
                    if a' != a then
                      if let some congPf ← congrArgAt? fn args i a' pf then
                        cur := Lean.mkAppN fn (args.set! i a')
                        pTot? ← joinEqProofs pTot? (some congPf)
                        stepped := true
                        break
                  | .rfl _ _ => pure ()
              else if (a.find? (fun e => e.isConstOf ``LLBCSharp.State.set ||
                  e.isConstOf ``LLBCSharp.State.erase || e.isConstOf ``LLBCSharp.State.update)).isNone then
                let a' ← Lean.Meta.reduce (skipTypes := true) (skipProofs := true) a
                if a' != a then
                  cur := Lean.mkAppN fn (args.set! i a')
                  stepped := true
                  break
            if afn.isConstOf ``ite || afn.isConstOf ``dite ||
               (← Lean.Meta.matchMatcherApp? a).isSome then
              let ra ← whnfNoITreeIter (fuel / 2) a false
              if ra.expr != a && ra.proof?.isNone then
                cur := Lean.mkAppN fn (args.set! i ra.expr)
                stepped := true
                break
          if stepped then continue
      if let some cur' ← Lean.Meta.unfoldDefinition? cur then
        cur := cur'
        continue
      return { expr := cur, proof? := pTot? }
    return { expr := cur, proof? := pTot? }
end

private def applyReorgExpandSymPairITreeAux {E : Effect} {R : Type}
    (abs : List RegionAbs) (m_h? : Option (SemEnv E → ITree (BaseE ⊕ₑ E) DataVal))
    (σ σ₀ σ₁ : LLBCSharp.SymId) (τ₀ τ₁ : LLBCSharp.Ty)
    (k : ContITree E R) (ρ : SemEnv E) : ITree (BaseE ⊕ₑ E) R :=
  let m_h := m_h?.getD (fun _ => .ret (.lit .unit))
  ITree.bind (m_h ρ) fun
    | .pair dv₀ dv₁ =>
      let ρ₁ := (ρ.setVar (.sym σ₀) dv₀).setVar (.sym σ₁) dv₁
      match LLBCSharp.applyAbsBackWrap? σ (LLBCSharp.wrapBackExpandPair σ σ₀ σ₁ τ₀ τ₁) abs ρ₁ with
      | some ρ₂ => k ρ₂
      | none => ITree.panic
    | _ => ITree.panic

private theorem applyReorgExpandSymPairITree_eq_aux {E : Effect} {R : Type}
    (Ω : State) (h : LLBCSharp.Hole) (σ σ₀ σ₁ : LLBCSharp.SymId) (τ₀ τ₁ : LLBCSharp.Ty)
    (k : ContITree E R) (ρ : SemEnv E) :
    LLBCSharp.applyReorgExpandSymPairITree Ω h σ σ₀ σ₁ τ₀ τ₁ k ρ =
      applyReorgExpandSymPairITreeAux Ω.abs (holeToITreeState Ω h) σ σ₀ σ₁ τ₀ τ₁ k ρ := rfl

private def applyReorgExpandSymRefMutNestedITreeAux {E : Effect} {R_eff : Type}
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
    | none => ITree.panic

private theorem applyReorgExpandSymRefMutNestedITree_eq_aux {E : Effect} {R_eff : Type}
    (Ω : State) (h : LLBCSharp.Hole) (ownerId : AbsId) (ℓ : Loan)
    (σ σ₀ : LLBCSharp.SymId) (r : LLBC.RegionVar) (τ₀ : LLBCSharp.Ty)
    (k : ContITree E R_eff) (ρ : SemEnv E) :
    LLBCSharp.applyReorgExpandSymRefMutNestedITree Ω h ownerId ℓ σ σ₀ r τ₀ k ρ =
      applyReorgExpandSymRefMutNestedITreeAux Ω.abs (holeToITreeState Ω h) ownerId ℓ σ σ₀ r τ₀ k ρ := by
  unfold LLBCSharp.applyReorgExpandSymRefMutNestedITree applyReorgExpandSymRefMutNestedITreeAux
  have hedge : Ω.edgeChildTysOf = ({ State.empty with abs := Ω.abs } : State).edgeChildTysOf := by
    funext p c; exact edgeChildTysOf_eq_of_abs_eq rfl p c
  rw [hedge]
  rfl

private theorem ite_eq_of_dec_isTrue.{u} {α : Sort u} {c : Prop} {d : Decidable c}
    {hc : c} (hd : d = Decidable.isTrue hc) (t e : α) :
    @ite α c d t e = t := by
  subst hd; rfl

private theorem ite_eq_of_dec_isFalse.{u} {α : Sort u} {c : Prop} {d : Decidable c}
    {hc : ¬ c} (hd : d = Decidable.isFalse hc) (t e : α) :
    @ite α c d t e = e := by
  subst hd; rfl

private def exprMentionsSemEnvOrITree (e : Lean.Expr) : Bool :=
  (e.find? fun s =>
    match s with
    | .const n _ =>
      n == ``LLBCSharp.SemEnv || n == ``LLBCSharp.SemEnv.mk ||
      n == ``ITree || n == ``LLBCSharp.BackClosure
    | _ => false).isSome

private partial def isPureCbvTy (ty : Lean.Expr) : Bool :=
  let fn := ty.getAppFn
  let args := ty.getAppArgs
  if fn.isConstOf ``Bool || fn.isConstOf ``Nat || fn.isConstOf ``Int ||
     fn.isConstOf ``String || fn.isConstOf ``Char || fn.isConstOf ``UInt8 ||
     fn.isConstOf ``LLBC.Lit || fn.isConstOf ``LLBC.DataVal || fn.isConstOf ``LLBC.DataTy ||
     fn.isConstOf ``LLBC.Ident || fn.isConstOf ``LLBC.Var || fn.isConstOf ``LLBC.Loan ||
     fn.isConstOf ``LLBC.RegionVar || fn.isConstOf ``LLBCSharp.Ty ||
     fn.isConstOf ``LLBCSharp.RegionAbs || fn.isConstOf ``LLBCSharp.ProjReleaseLink ||
     fn.isConstOf ``LLBCSharp.SlotKey || fn.isConstOf ``LLBCSharp.AbsId ||
     fn.isConstOf ``LLBCSharp.SymId || fn.isConstOf ``LLBCSharp.Place ||
     fn.isConstOf ``LLBCSharp.Operand || fn.isConstOf ``LLBCSharp.Rval ||
     fn.isConstOf ``LLBCSharp.Val || fn.isConstOf ``LLBCSharp.Hole ||
     fn.isConstOf ``LLBCSharp.SplitPendingTarget || fn.isConstOf ``LLBC.FunDecl then
    true
  else if (fn.isConstOf ``List || fn.isConstOf ``Option) && args.size == 1 then
    isPureCbvTy args[0]!
  else if fn.isConstOf ``Prod && args.size == 2 then
    isPureCbvTy args[0]! && isPureCbvTy args[1]!
  else
    false

private def isSemArgNormConst (n : Lean.Name) : Bool :=
  n == ``LLBCSharp.applyProjLinksITree ||
  n == ``LLBCSharp.applyProjLinksNestedITree ||
  n == ``LLBCSharp.applyPendingLoanWrapsITree ||
  n == ``LLBCSharp.applyChildOutsITree ||
  n == ``LLBCSharp.applyReorgEndAbsITree ||
  n == ``LLBCSharp.applyReorgEndAbsNestedITree ||
  n == ``LLBCSharp.applyReorgEndMutITree ||
  n == ``applyReorgEndMutITreeAux ||
  n == ``LLBCSharp.applyReorgEndShrLoanITree ||
  n == ``LLBCSharp.applyAssignITree ||
  n == ``LLBCSharp.applyCallSymbolicDagITree ||
  n == ``LLBCSharp.applyCallSymbolicITree ||
  n == ``LLBCSharp.applyReorgSplitPendingMutITree ||
  n == ``LLBCSharp.applyReorgSplitPendingMultiITree ||
  n == ``applyReorgSplitPendingMultiITreeAux ||
  n == ``LLBCSharp.applyReorgExpandPairITree ||
  n == ``LLBCSharp.applyReorgExpandSymPairITree ||
  n == ``applyReorgExpandSymPairITreeAux ||
  n == ``LLBCSharp.applyReorgExpandSymRefMutITree ||
  n == ``LLBCSharp.applyReorgExpandSymRefMutNestedITree ||
  n == ``applyReorgExpandSymRefMutNestedITreeAux ||
  n == ``LLBCSharp.applyAbsBackWrap? ||
  n == ``LLBCSharp.applyReorgExpandSymRefITree ||
  n == ``LLBCSharp.initSymWrapITree ||
  n == ``LLBCSharp.bindEndAbsPairs ||
  n == ``LLBCSharp.lookupSlotDataVal ||
  n == ``LLBCSharp.SemEnv.getBack ||
  n == ``LLBCSharp.SemEnv.setBack ||
  n == ``LLBCSharp.SemEnv.getVar ||
  n == ``LLBCSharp.SemEnv.setVar ||
  n == ``LLBCSharp.adaptFinalBacksDag ||
  n == ``LLBCSharp.adaptFinalBacksDagAux ||
  n == ``LLBCSharp.adaptFinalBacksNested ||
  n == ``LLBCSharp.adaptFinalBacksNestedAux ||
  n == ``LLBCSharp.wrapBackSlot ||
  n == ``LLBCSharp.pipeResolvedOutTableDag

private partial def normPureCbv (e : Lean.Expr) : Lean.MetaM Lean.Meta.Simp.Result := do
  if e.hasFVar || e.hasLooseBVars || exprMentionsHeavyState e || exprMentionsSemEnvOrITree e then
    return { expr := e }
  match ← Lean.Meta.Tactic.Cbv.cbvEntry e with
  | .step e' pf _ _ =>
    if e' != e then return { expr := e', proof? := some pf } else return { expr := e }
  | .rfl _ _ => return { expr := e }

private partial def normAbsListSafe (fuel : Nat) (e : Lean.Expr) : Lean.MetaM Lean.Meta.Simp.Result := do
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
      let rSub ← normAbsListSafe (fuel - 1) absArg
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
     (fn.isConstOf ``List.filter && args.size == 3) ||
     (fn.isConstOf ``List.cons && args.size == 3) then
    let idx := args.size - 1
    let r ← normAbsListSafe (fuel - 1) args[idx]!
    if let some prf := r.proof? then
      if let some congPf ← congrArgAt? fn args idx r.expr prf then
        return { expr := Lean.mkAppN fn (args.set! idx r.expr), proof? := some congPf }
  if fn.isConstOf ``List.append && args.size == 3 then
    let mut cur := e
    let mut pTot? : Option Lean.Expr := none
    for idx in [1, 2] do
      let cargs := cur.getAppArgs
      let r ← normAbsListSafe (fuel - 1) cargs[idx]!
      if let some prf := r.proof? then
        if let some congPf ← congrArgAt? fn cargs idx r.expr prf then
          cur := Lean.mkAppN fn (cargs.set! idx r.expr)
          pTot? ← joinEqProofs pTot? (some congPf)
    return { expr := cur, proof? := pTot? }
  if fn.isConstOf ``HAppend.hAppend && args.size == 6 then
    let mut cur := e
    let mut pTot? : Option Lean.Expr := none
    for idx in [4, 5] do
      let cargs := cur.getAppArgs
      let r ← normAbsListSafe (fuel - 1) cargs[idx]!
      if let some prf := r.proof? then
        if let some congPf ← congrArgAt? fn cargs idx r.expr prf then
          cur := Lean.mkAppN fn (cargs.set! idx r.expr)
          pTot? ← joinEqProofs pTot? (some congPf)
    return { expr := cur, proof? := pTot? }
  return { expr := e }

private theorem semEnv_mk_congr {E : Effect} {v₁ v₂ : LLBCSharp.DataEnv}
    {b₁ b₂ : LLBCSharp.BackEnv E} (hv : v₁ = v₂) (hb : b₁ = b₂) :
    LLBCSharp.SemEnv.mk v₁ b₁ = LLBCSharp.SemEnv.mk v₂ b₂ := by
  subst hv; subst hb; rfl

private partial def normPureDefeq (fuel : Nat) (e : Lean.Expr) : Lean.MetaM Lean.Expr := do
  let mut cur := e
  for _ in [:fuel] do
    let fn := cur.getAppFn
    if fn.isFVar then return cur
    if fn.isLambda then
      cur := cur.headBeta
      continue
    if fn.isConstOf ``List.cons && cur.getAppNumArgs == 3 then
      let args := cur.getAppArgs
      let hd' ← normPureDefeq (fuel / 2) args[1]!
      let tl' ← normPureDefeq (fuel - 1) args[2]!
      return Lean.mkAppN fn ((args.set! 1 hd').set! 2 tl')
    if fn.isConstOf ``Prod.mk && cur.getAppNumArgs == 4 then
      let args := cur.getAppArgs
      let a' ← normPureDefeq (fuel / 2) args[2]!
      let b' ← normPureDefeq (fuel / 2) args[3]!
      return Lean.mkAppN fn ((args.set! 2 a').set! 3 b')
    let cur' ← Lean.Meta.whnfCore cur
    if cur' != cur then
      cur := cur'
      continue
    if let some m ← Lean.Meta.matchMatcherApp? cur (alsoCasesOn := true) then
      if m.discrs.size == 1 then
        let d' ← normPureDefeq (fuel / 2) m.discrs[0]!
        if d' != m.discrs[0]! then
          cur := { m with discrs := #[d'] }.toExpr
          continue
    if let .const n _ := fn then
      if n == ``List.nil || n == ``Bool.true || n == ``Bool.false ||
         n == ``Nat.zero || n == ``Int.ofNat || n == ``Int.negSucc then
        return cur
      if let some e' ← Lean.Meta.unfoldDefinition? cur then
        cur := e'
        continue
    return cur
  return cur

private partial def normBackListDefeq (fuel : Nat) (e : Lean.Expr) : Lean.MetaM Lean.Expr := do
  let mut cur := e
  for _ in [:fuel] do
    let fn := cur.getAppFn
    if fn.isFVar then return cur
    if fn.isLambda then
      cur := cur.headBeta
      continue
    if fn.isConstOf ``List.cons && cur.getAppNumArgs == 3 then
      let args := cur.getAppArgs
      let tl' ← normBackListDefeq (fuel - 1) args[2]!
      if args[1]!.isAppOfArity ``Prod.mk 4 then
        let pArgs := args[1]!.getAppArgs
        let id' ← normPureDefeq 50 pArgs[2]!
        return Lean.mkAppN fn ((args.set! 1 (Lean.mkAppN (args[1]!.getAppFn) (pArgs.set! 2 id'))).set! 2 tl')
      return Lean.mkAppN fn (args.set! 2 tl')
    let cur' ← Lean.Meta.whnfCore cur
    if cur' != cur then
      cur := cur'
      continue
    if fn.isConstOf ``Option.casesOn && cur.getAppNumArgs == 5 then
      let args := cur.getAppArgs
      let d' ← normBackListDefeq (fuel / 2) args[2]!
      if d' != args[2]! then
        cur := Lean.mkAppN fn (args.set! 2 d')
        continue
    if let some m ← Lean.Meta.matchMatcherApp? cur (alsoCasesOn := true) then
      if m.discrs.size == 1 then
        let d0 := m.discrs[0]!
        let d' ← if !d0.hasFVar && !d0.hasLooseBVars && !exprMentionsHeavyState d0 && !exprMentionsSemEnvOrITree d0 then
          pure (← normPureDefeq (fuel / 2) d0)
        else
          normBackListDefeq (fuel / 2) d0
        if d' != d0 then
          cur := { m with discrs := #[d'] }.toExpr
          continue
    if let .const n _ := fn then
      if n == ``List.nil || n == ``Option.none || n == ``Option.some then
        return cur
      if n == ``LLBCSharp.applyProjLinksITree && cur.getAppNumArgs == 4 then
        let args := cur.getAppArgs
        if args[2]!.isAppOfArity ``List.nil 1 then
          cur := Lean.mkAppN (Lean.mkConst ``Option.some [Lean.Level.zero])
            #[Lean.mkApp (Lean.mkConst ``LLBCSharp.SemEnv) args[0]!, args[3]!]
          continue
      if let some e' ← Lean.Meta.unfoldDefinition? cur then
        cur := e'
        continue
    return cur
  return cur

private partial def peelSemEnvToMk (fuel : Nat) (ρ : Lean.Expr) : Lean.MetaM Lean.Meta.Simp.Result := do
  let mut cur := ρ
  let mut pTot? : Option Lean.Expr := none
  let curTy ← Lean.Meta.inferType ρ
  for _ in [:fuel] do
    let fn := cur.getAppFn
    if fn.isFVar then return { expr := cur, proof? := pTot? }
    if fn.isConstOf ``LLBCSharp.SemEnv.mk && cur.getAppNumArgs == 3 then
      return { expr := cur, proof? := pTot? }
    if fn.isLambda then
      cur := cur.headBeta
      continue
    if fn.isConstOf ``LLBCSharp.applyProjLinksITree && cur.getAppNumArgs == 4 then
      let args := cur.getAppArgs
      let rl ← normPureCbv args[2]!
      if rl.expr.isAppOfArity ``List.nil 1 then
        let prfNil := Lean.mkAppN (Lean.mkConst ``applyProjLinksITree_nil_eq_local) #[args[0]!, args[1]!, args[3]!]
        let prf ← match rl.proof? with
          | none => pure prfNil
          | some pl =>
            if let some cPf ← congrArgAt? fn args 2 rl.expr pl then
              fastEqTransKnown curTy cur (Lean.mkAppN fn (args.set! 2 rl.expr))
                (Lean.mkAppN (Lean.mkConst ``Option.some [Lean.Level.zero]) #[Lean.mkApp (Lean.mkConst ``LLBCSharp.SemEnv) args[0]!, args[3]!])
                cPf prfNil
            else pure prfNil
        let curOld := cur
        cur := Lean.mkAppN (Lean.mkConst ``Option.some [Lean.Level.zero])
          #[Lean.mkApp (Lean.mkConst ``LLBCSharp.SemEnv) args[0]!, args[3]!]
        pTot? ← joinEqProofsKnown curTy ρ curOld cur pTot? (some prf)
        continue
    if fn.isConstOf ``Option.casesOn && cur.getAppNumArgs == 5 then
      let args := cur.getAppArgs
      let rDisc ← peelSemEnvToMk (fuel / 2) args[2]!
      if rDisc.expr != args[2]! then
        match rDisc.proof? with
        | none => cur := Lean.mkAppN fn (args.set! 2 rDisc.expr); continue
        | some prf =>
          if let some congPf ← congrArgAt? fn args 2 rDisc.expr prf then
            let curOld := cur
            cur := Lean.mkAppN fn (args.set! 2 rDisc.expr)
            pTot? ← joinEqProofsKnown curTy ρ curOld cur pTot? (some congPf)
            continue
      let d0 := rDisc.expr.consumeMData
      if let .lam _ _ β _ := args[1]!.consumeMData then
        if !β.hasLooseBVars then
          if d0.isAppOfArity ``Option.some 2 then
            let x := d0.appArg!
            let next := Lean.mkApp args[4]! x
            if pTot?.isSome then
              let prf := Lean.mkAppN (Lean.mkConst ``optCasesOn_some fn.constLevels!) #[args[0]!, β, x, args[3]!, args[4]!]
              pTot? ← joinEqProofsKnown β ρ cur next pTot? (some prf)
            cur := next
            continue
          if d0.isAppOfArity ``Option.none 1 then
            let next := args[3]!
            if pTot?.isSome then
              let prf := Lean.mkAppN (Lean.mkConst ``optCasesOn_none fn.constLevels!) #[args[0]!, β, args[3]!, args[4]!]
              pTot? ← joinEqProofsKnown β ρ cur next pTot? (some prf)
            cur := next
            continue
    let cur' ← Lean.Meta.whnfCore cur
    if cur' != cur then
      cur := cur'
      continue
    if let some m ← Lean.Meta.matchMatcherApp? cur (alsoCasesOn := true) then
      if m.discrs.size == 1 then
        let d0 := m.discrs[0]!
        let rd ← if !d0.hasFVar && !d0.hasLooseBVars && !exprMentionsHeavyState d0 && !exprMentionsSemEnvOrITree d0 then
          normPureCbv d0
        else
          peelSemEnvToMk (fuel / 2) d0
        if rd.expr != d0 then
          match rd.proof? with
          | none => cur := { m with discrs := #[rd.expr] }.toExpr; continue
          | some prf =>
            if let some congPf ← (try
              Lean.Meta.withLocalDeclD `d (← Lean.Meta.inferType d0) fun x => do
                let f ← Lean.Meta.mkLambdaFVars #[x] ({ m with discrs := #[x] }.toExpr)
                some <$> Lean.Meta.mkCongrArg f prf
            catch _ => pure none) then
              let curOld := cur
              cur := { m with discrs := #[rd.expr] }.toExpr
              pTot? ← joinEqProofsKnown curTy ρ curOld cur pTot? (some congPf)
              continue
    if fn.isConstOf ``ite && cur.getAppNumArgs == 5 then
      let args := cur.getAppArgs
      let dec := args[2]!
      if !dec.hasFVar && !dec.hasLooseBVars && !exprMentionsHeavyState dec && !exprMentionsSemEnvOrITree dec then
        match ← Lean.Meta.Tactic.Cbv.cbvEntry dec with
        | .step dec' pf _ _ =>
          if dec'.isAppOfArity ``Decidable.isTrue 2 then
            let hc := dec'.appArg!
            let prf := Lean.mkAppN (Lean.mkConst ``ite_eq_of_dec_isTrue fn.constLevels!)
              #[args[0]!, args[1]!, dec, hc, pf, args[3]!, args[4]!]
            let curOld := cur
            cur := args[3]!
            pTot? ← joinEqProofsKnown curTy ρ curOld cur pTot? (some prf)
            continue
          if dec'.isAppOfArity ``Decidable.isFalse 2 then
            let hc := dec'.appArg!
            let prf := Lean.mkAppN (Lean.mkConst ``ite_eq_of_dec_isFalse fn.constLevels!)
              #[args[0]!, args[1]!, dec, hc, pf, args[3]!, args[4]!]
            let curOld := cur
            cur := args[4]!
            pTot? ← joinEqProofsKnown curTy ρ curOld cur pTot? (some prf)
            continue
        | .rfl _ _ =>
          if dec.isAppOfArity ``Decidable.isTrue 2 then
            cur := args[3]!
            continue
          if dec.isAppOfArity ``Decidable.isFalse 2 then
            cur := args[4]!
            continue
    if let .const n _ := fn then
      if n == ``Option.none || n == ``Option.some || n == ``List.nil || n == ``List.cons then
        return { expr := cur, proof? := pTot? }
      if let some e' ← Lean.Meta.unfoldDefinition? cur then
        cur := e'
        continue
    return { expr := cur, proof? := pTot? }
  return { expr := cur, proof? := pTot? }

private partial def normSemEnvFast (fuel : Nat) (ρ : Lean.Expr) : Lean.MetaM Lean.Meta.Simp.Result := do
  let rMk ← peelSemEnvToMk fuel ρ
  let cur := rMk.expr
  if cur.isAppOfArity ``LLBCSharp.SemEnv.mk 3 then
    let args := cur.getAppArgs
    let effE := args[0]!
    let varsE := args[1]!
    let backsE := args[2]!
    let rVars ← normPureCbv varsE
    let vars' ← if rVars.proof?.isSome then pure rVars.expr else normPureDefeq 120 varsE
    let backs' ← normBackListDefeq 120 backsE
    if vars' != varsE || backs' != backsE then
      let resE := Lean.mkApp3 (Lean.mkConst ``LLBCSharp.SemEnv.mk) effE vars' backs'
      let pStep? ← match rVars.proof? with
        | some pv =>
          let pb ← Lean.Meta.mkEqRefl backsE
          let hvType ← Lean.Meta.mkEq varsE vars'
          let hbType ← Lean.Meta.mkEq backsE backs'
          let pv' ← Lean.Meta.mkExpectedTypeHint pv hvType
          let pb' ← Lean.Meta.mkExpectedTypeHint pb hbType
          pure (some (Lean.mkAppN (Lean.mkConst ``semEnv_mk_congr) #[effE, varsE, vars', backsE, backs', pv', pb']))
        | none => pure none
      let ρTy ← Lean.Meta.inferType ρ
      let pTot? ← match pStep? with
        | some ps => joinEqProofsKnown ρTy ρ cur resE rMk.proof? (some ps)
        | none =>
          if let some pm := rMk.proof? then
            some <$> Lean.Meta.mkExpectedTypeHint pm (← Lean.Meta.mkEq ρ resE)
          else pure none
      return { expr := resE, proof? := pTot? }
  return rMk

private partial def whnfITreeCbv (fuel : Nat) (e : Lean.Expr) : Lean.MetaM Lean.Meta.Simp.Result := do
  let mut cur := e
  let mut pTot? : Option Lean.Expr := none
  let curTy ← Lean.Meta.inferType e
  for _ in [:fuel] do
    if isFSemHeadExpr cur.getAppFn then
      return { expr := cur, proof? := pTot? }
    if cur.getAppFn.isLambda then
      cur := cur.headBeta
      continue
    if (← Lean.Meta.matchMatcherApp? cur (alsoCasesOn := true)).isNone &&
       (reduceCasesDiscrIdx? cur).isNone then
      let cur' ← Lean.Meta.whnfCore cur
      if cur' != cur then
        cur := cur'
        continue
    let fn := cur.getAppFn
    if isFSemHeadExpr fn then
      return { expr := cur, proof? := pTot? }
    if let .const n _ := fn then
      if isITreeStopName n then
        return { expr := cur, proof? := pTot? }
      if n == ``LLBCSharp.applyProjLinksITree && cur.getAppNumArgs == 4 then
        let args := cur.getAppArgs
        let rl ← normPureCbv args[2]!
        if rl.expr.isAppOfArity ``List.nil 1 then
          let optSem := Lean.mkApp (Lean.mkConst ``LLBCSharp.SemEnv) args[0]!
          let someRhs := Lean.mkAppN (Lean.mkConst ``Option.some [Lean.Level.zero]) #[optSem, args[3]!]
          let prfNil := Lean.mkAppN (Lean.mkConst ``applyProjLinksITree_nil_eq_local) #[args[0]!, args[1]!, args[3]!]
          let prf ← match rl.proof? with
            | none => pure prfNil
            | some pl =>
              if let some cPf ← congrArgAt? fn args 2 rl.expr pl then
                fastEqTransKnown curTy cur (Lean.mkAppN fn (args.set! 2 rl.expr)) someRhs cPf prfNil
              else pure prfNil
          let curOld := cur
          cur := someRhs
          pTot? ← joinEqProofsKnown curTy e curOld cur pTot? (some prf)
          continue
      if n == ``LLBCSharp.applyProjLinksNestedITree && cur.getAppNumArgs == 6 then
        let args := cur.getAppArgs
        let rl ← normPureCbv args[4]!
        if rl.expr.isAppOfArity ``List.nil 1 then
          let optSem := Lean.mkApp (Lean.mkConst ``LLBCSharp.SemEnv) args[0]!
          let someRhs := Lean.mkAppN (Lean.mkConst ``Option.some [Lean.Level.zero]) #[optSem, args[5]!]
          let prfNil := Lean.mkAppN (Lean.mkConst ``applyProjLinksNestedITree_nil_eq_local)
            #[args[0]!, args[1]!, args[2]!, args[3]!, args[5]!]
          let prf ← match rl.proof? with
            | none => pure prfNil
            | some pl =>
              if let some cPf ← congrArgAt? fn args 4 rl.expr pl then
                fastEqTransKnown curTy cur (Lean.mkAppN fn (args.set! 4 rl.expr)) someRhs cPf prfNil
              else pure prfNil
          let curOld := cur
          cur := someRhs
          pTot? ← joinEqProofsKnown curTy e curOld cur pTot? (some prf)
          continue
      if n == ``LLBCSharp.applyReorgEndMutITree && cur.getAppNumArgs == 7 then
        let args := cur.getAppArgs
        let prf := Lean.mkAppN (Lean.mkConst ``applyReorgEndMutITree_eq_aux) args
        let curOld := cur
        cur := Lean.mkAppN (Lean.mkConst ``applyReorgEndMutITreeAux fn.constLevels!) args
        pTot? ← joinEqProofsKnown curTy e curOld cur pTot? (some prf)
        continue
      if n == ``LLBCSharp.applyReorgSplitPendingMultiITree && cur.getAppNumArgs == 10 then
        let args := cur.getAppArgs
        let effE := args[0]!
        let retE := args[1]!
        let stOrig := args[2]!
        let hLoan := args[3]!
        let hBorrow := args[4]!
        let loanE := args[5]!
        let tyE := args[6]!
        let tgtsE := args[7]!
        let kE := args[8]!
        let rhoE := args[9]!
        let prf := Lean.mkAppN (Lean.mkConst ``applyReorgSplitPendingMultiITree_eq_aux)
          #[effE, retE, stOrig, hLoan, hBorrow, loanE, tyE, tgtsE, kE, rhoE]
        let absE := Lean.mkApp (Lean.mkConst ``LLBCSharp.State.abs) stOrig
        let holeITreeE := Lean.mkAppN (Lean.mkConst ``LLBCSharp.holeToITreeState) #[effE, stOrig, hBorrow]
        let lkpE := Lean.mkAppN (Lean.mkConst ``LLBCSharp.State.lookup) #[stOrig, hBorrow]
        let curOld := cur
        cur := Lean.mkAppN (Lean.mkConst ``applyReorgSplitPendingMultiITreeAux)
          #[effE, retE, absE, holeITreeE, lkpE, hLoan, hBorrow, loanE, tyE, tgtsE, kE, rhoE]
        pTot? ← joinEqProofsKnown curTy e curOld cur pTot? (some prf)
        continue
      if n == ``LLBCSharp.applyReorgExpandSymPairITree && cur.getAppNumArgs == 11 then
        let args := cur.getAppArgs
        let prf := Lean.mkAppN (Lean.mkConst ``applyReorgExpandSymPairITree_eq_aux) args
        let absE := Lean.mkApp (Lean.mkConst ``LLBCSharp.State.abs) args[2]!
        let holeITreeE := Lean.mkAppN (Lean.mkConst ``LLBCSharp.holeToITreeState) #[args[0]!, args[2]!, args[3]!]
        let curOld := cur
        cur := Lean.mkAppN (Lean.mkConst ``applyReorgExpandSymPairITreeAux)
          #[args[0]!, args[1]!, absE, holeITreeE, args[4]!, args[5]!, args[6]!, args[7]!, args[8]!, args[9]!, args[10]!]
        pTot? ← joinEqProofsKnown curTy e curOld cur pTot? (some prf)
        continue
      if n == ``applyReorgExpandSymPairITreeAux && cur.getAppNumArgs == 11 && !cur.hasLooseBVars then
        let args := cur.getAppArgs
        let rAbs ← normAbsListSafe 200 args[2]!
        if let some prf := rAbs.proof? then
          if rAbs.expr != args[2]! then
            if let some congPf ← congrArgAt? fn args 2 rAbs.expr prf then
              let curOld := cur
              cur := Lean.mkAppN fn (args.set! 2 rAbs.expr)
              pTot? ← joinEqProofsKnown curTy e curOld cur pTot? (some congPf)
              continue
        let rHole ← whnfITreeCbv (fuel / 2) args[3]!
        if rHole.expr != args[3]! then
          match rHole.proof? with
          | none => cur := Lean.mkAppN fn (args.set! 3 rHole.expr); continue
          | some prf =>
            if let some congPf ← congrArgAt? fn args 3 rHole.expr prf then
              let curOld := cur
              cur := Lean.mkAppN fn (args.set! 3 rHole.expr)
              pTot? ← joinEqProofsKnown curTy e curOld cur pTot? (some congPf)
              continue
      if n == ``LLBCSharp.applyReorgExpandSymRefMutNestedITree && cur.getAppNumArgs == 12 then
        let args := cur.getAppArgs
        let prf := Lean.mkAppN (Lean.mkConst ``applyReorgExpandSymRefMutNestedITree_eq_aux) args
        let absE := Lean.mkApp (Lean.mkConst ``LLBCSharp.State.abs) args[2]!
        let holeITreeE := Lean.mkAppN (Lean.mkConst ``LLBCSharp.holeToITreeState) #[args[0]!, args[2]!, args[3]!]
        let curOld := cur
        cur := Lean.mkAppN (Lean.mkConst ``applyReorgExpandSymRefMutNestedITreeAux)
          #[args[0]!, args[1]!, absE, holeITreeE, args[4]!, args[5]!, args[6]!, args[7]!, args[8]!, args[9]!, args[10]!, args[11]!]
        pTot? ← joinEqProofsKnown curTy e curOld cur pTot? (some prf)
        continue
      if n == ``applyReorgExpandSymRefMutNestedITreeAux && cur.getAppNumArgs == 12 && !cur.hasLooseBVars then
        let args := cur.getAppArgs
        let rAbs ← normAbsListSafe 200 args[2]!
        if let some prf := rAbs.proof? then
          if rAbs.expr != args[2]! then
            if let some congPf ← congrArgAt? fn args 2 rAbs.expr prf then
              let curOld := cur
              cur := Lean.mkAppN fn (args.set! 2 rAbs.expr)
              pTot? ← joinEqProofsKnown curTy e curOld cur pTot? (some congPf)
              continue
        let rHole ← whnfITreeCbv (fuel / 2) args[3]!
        if rHole.expr != args[3]! then
          match rHole.proof? with
          | none => cur := Lean.mkAppN fn (args.set! 3 rHole.expr); continue
          | some prf =>
            if let some congPf ← congrArgAt? fn args 3 rHole.expr prf then
              let curOld := cur
              cur := Lean.mkAppN fn (args.set! 3 rHole.expr)
              pTot? ← joinEqProofsKnown curTy e curOld cur pTot? (some congPf)
              continue
      if n == ``LLBCSharp.applyReorgEndAbsNestedITree && cur.getAppNumArgs == 10 && !cur.hasLooseBVars then
        let args := cur.getAppArgs
        let absPre := args[3]!
        let rPre ← normAbsListSafe 200 absPre
        if let some prf := rPre.proof? then
          if rPre.expr != absPre then
            if let some congPf ← congrArgAt? fn args 3 rPre.expr prf then
              let curOld := cur
              cur := Lean.mkAppN fn (args.set! 3 rPre.expr)
              pTot? ← joinEqProofsKnown curTy e curOld cur pTot? (some congPf)
              continue
        let stOrig := args[4]!
        let emptyEnv := Lean.mkApp (Lean.mkConst ``LLBCSharp.State.env) (Lean.mkConst ``LLBCSharp.State.empty)
        let alreadyFlat :=
          stOrig.isAppOfArity ``LLBCSharp.State.mk 2 &&
          stOrig.appFn!.appArg! == emptyEnv &&
          (stOrig.appArg!.isAppOfArity ``List.nil 1 || stOrig.appArg!.isAppOfArity ``List.cons 3)
        if !alreadyFlat && !stOrig.hasFVar then
          let absE := Lean.mkApp (Lean.mkConst ``LLBCSharp.State.abs) stOrig
          let rAbs ← normAbsListSafe 200 absE
          if let some pfAbs := rAbs.proof? then
            let stNew := Lean.mkAppN (Lean.mkConst ``LLBCSharp.State.mk) #[emptyEnv, rAbs.expr]
            let pfAbs' ← Lean.Meta.mkExpectedTypeHint pfAbs
              (← Lean.Meta.mkEq absE (Lean.mkApp (Lean.mkConst ``LLBCSharp.State.abs) stNew))
            let prf := Lean.mkAppN (Lean.mkConst ``applyReorgEndAbsNestedITree_congr_abs)
              #[args[0]!, args[1]!, args[2]!, args[3]!, stOrig, stNew, pfAbs',
                args[5]!, args[6]!, args[7]!, args[8]!, args[9]!]
            let curOld := cur
            cur := Lean.mkAppN fn (args.set! 4 stNew)
            pTot? ← joinEqProofsKnown curTy e curOld cur pTot? (some prf)
            continue
      if n == ``LLBCSharp.State.edgeChildTysOf && cur.getAppNumArgs == 3 && !cur.hasLooseBVars then
        let args := cur.getAppArgs
        if let some (st', pf) ← stripEnvFromStateAbs? 200 args[0]! then
          let prf := Lean.mkAppN (Lean.mkConst ``edgeChildTysOf_eq_of_abs_eq)
            #[args[0]!, st', pf, args[1]!, args[2]!]
          let curOld := cur
          cur := Lean.mkAppN fn (args.set! 0 st')
          pTot? ← joinEqProofsKnown curTy e curOld cur pTot? (some prf)
          continue
      if n == ``LLBCSharp.State.findAbs? && cur.getAppNumArgs == 2 && !cur.hasLooseBVars then
        let args := cur.getAppArgs
        if let some (st', pf) ← stripEnvFromStateAbs? 200 args[0]! then
          let prf := Lean.mkAppN (Lean.mkConst ``findAbs?_eq_of_abs_eq)
            #[args[0]!, st', pf, args[1]!]
          let curOld := cur
          cur := Lean.mkAppN fn (args.set! 0 st')
          pTot? ← joinEqProofsKnown curTy e curOld cur pTot? (some prf)
          continue
      if n == ``LLBCSharp.State.abs && cur.getAppNumArgs == 1 && !cur.hasLooseBVars then
        let rAbs ← normAbsListSafe 200 cur
        if rAbs.expr != cur then
          let curOld := cur
          cur := rAbs.expr
          pTot? ← joinEqProofsKnown curTy e curOld cur pTot? rAbs.proof?
          continue
      if n == ``LLBCSharp.State.lookup && cur.getAppNumArgs == 2 && !cur.hasLooseBVars then
        let largs := cur.getAppArgs
        if let some (rhs, prf) ← peelStateLookup? largs[0]! largs[1]! then
          let curOld := cur
          cur := rhs
          pTot? ← joinEqProofsKnown curTy e curOld cur pTot? (some prf)
          continue
      if n == ``LLBCSharp.holeToITreeState && cur.getAppNumArgs == 3 && !cur.hasLooseBVars then
        let hargs := cur.getAppArgs
        let effE := hargs[0]!
        let stOrig := hargs[1]!
        let holeE := hargs[2]!
        if let some (rhsLookup, lkpPf) ← peelStateLookup? stOrig holeE then
          if rhsLookup.isAppOfArity ``LLBCSharp.State.lookup 2 then
            let stNew := rhsLookup.appFn!.appArg!
            let prf := Lean.mkAppN (Lean.mkConst ``holeToITreeState_congr_st)
              #[effE, stOrig, stNew, holeE, lkpPf]
            let curOld := cur
            cur := Lean.mkAppN fn #[effE, stNew, holeE]
            pTot? ← joinEqProofsKnown curTy e curOld cur pTot? (some prf)
            continue
          else
            let prf := Lean.mkAppN (Lean.mkConst ``holeToITreeState_congr_lookup)
              #[effE, stOrig, holeE, rhsLookup, lkpPf]
            let curOld := cur
            cur := Lean.mkAppN (Lean.mkConst ``holeToITreeStateOfLookupVal) #[effE, rhsLookup, holeE]
            pTot? ← joinEqProofsKnown curTy e curOld cur pTot? (some prf)
            continue
      if n == ``applyReorgEndMutAbsLookupParts && cur.getAppNumArgs == 5 && !cur.hasLooseBVars then
        let args := cur.getAppArgs
        let r0 ← normAbsListSafe 200 args[0]!
        if let some prf := r0.proof? then
          if r0.expr != args[0]! then
            if let some congPf ← congrArgAt? fn args 0 r0.expr prf then
              let curOld := cur
              cur := Lean.mkAppN fn (args.set! 0 r0.expr)
              pTot? ← joinEqProofsKnown curTy e curOld cur pTot? (some congPf)
              continue
        let r1 ← whnfITreeCbv (fuel / 2) args[1]!
        if r1.expr != args[1]! then
          match r1.proof? with
          | none => cur := Lean.mkAppN fn (args.set! 1 r1.expr); continue
          | some prf =>
            if let some congPf ← congrArgAt? fn args 1 r1.expr prf then
              let curOld := cur
              cur := Lean.mkAppN fn (args.set! 1 r1.expr)
              pTot? ← joinEqProofsKnown curTy e curOld cur pTot? (some congPf)
              continue
      if n == ``applyReorgSplitPendingMultiAbsParts && cur.getAppNumArgs == 7 && !cur.hasLooseBVars then
        let args := cur.getAppArgs
        let r0 ← normAbsListSafe 200 args[0]!
        if let some prf := r0.proof? then
          if r0.expr != args[0]! then
            if let some congPf ← congrArgAt? fn args 0 r0.expr prf then
              let curOld := cur
              cur := Lean.mkAppN fn (args.set! 0 r0.expr)
              pTot? ← joinEqProofsKnown curTy e curOld cur pTot? (some congPf)
              continue
        let r1 ← whnfITreeCbv (fuel / 2) args[1]!
        if r1.expr != args[1]! then
          match r1.proof? with
          | none => cur := Lean.mkAppN fn (args.set! 1 r1.expr); continue
          | some prf =>
            if let some congPf ← congrArgAt? fn args 1 r1.expr prf then
              let curOld := cur
              cur := Lean.mkAppN fn (args.set! 1 r1.expr)
              pTot? ← joinEqProofsKnown curTy e curOld cur pTot? (some congPf)
              continue
      if !cur.hasLooseBVars && !cur.hasFVar && !exprMentionsHeavyState cur &&
         (n == ``LLBCSharp.applyProjLinksITree ||
          n == ``LLBCSharp.holeToITreeState || n == ``LLBCSharp.holeUpdateITree ||
          n == ``LLBCSharp.State.lookup || n == ``LLBCSharp.State.abs ||
          n == ``LLBCSharp.State.edgeChildTysOf || n == ``LLBCSharp.State.findAbs? ||
          n == ``lookupValAux || n == ``holeToITreeStateOfLookupVal ||
          n == ``applyReorgEndMutAbsLookupParts || n == ``applyReorgSplitPendingMultiAbsParts) then
        match ← Lean.Meta.Tactic.Cbv.cbvEntry cur with
        | .step cur' pf _ _ =>
          if cur' != cur then
            let curOld := cur
            cur := cur'
            pTot? ← joinEqProofsKnown curTy e curOld cur pTot? (some pf)
            continue
        | .rfl _ _ => pure ()
      if n == ``LLBCSharp.SemEnv.getVar && cur.getAppNumArgs == 3 then
        let args := cur.getAppArgs
        let rρ ← normSemEnvFast 120 args[1]!
        if rρ.expr.isAppOfArity ``LLBCSharp.SemEnv.mk 3 then
          let varsE := rρ.expr.getAppArgs[1]!
          let lk ← Lean.Meta.mkAppM ``LLBCSharp.DataEnv.lookup? #[varsE, args[2]!]
          if !lk.hasFVar && !lk.hasLooseBVars && !exprMentionsHeavyState lk && !exprMentionsSemEnvOrITree lk then
            let rl ← normPureCbv lk
            if rl.expr != cur then
              let curOld := cur
              let prf? ← match rρ.proof? with
                | none => pure rl.proof?
                | some pρ =>
                  if let some cPf ← congrArgAt? fn args 1 rρ.expr pρ then
                    joinEqProofsKnown curTy curOld (Lean.mkAppN fn (args.set! 1 rρ.expr)) rl.expr (some cPf) rl.proof?
                  else pure rl.proof?
              if prf?.isSome || rρ.proof?.isNone then
                pTot? ← joinEqProofsKnown curTy e curOld rl.expr pTot? prf?
                return { expr := rl.expr, proof? := pTot? }
      if n == ``ite && cur.getAppNumArgs == 5 then
        let args := cur.getAppArgs
        let dec := args[2]!
        if !dec.hasFVar && !dec.hasLooseBVars && !exprMentionsHeavyState dec && !exprMentionsSemEnvOrITree dec then
          match ← Lean.Meta.Tactic.Cbv.cbvEntry dec with
          | .step dec' pf _ _ =>
            if dec'.isAppOfArity ``Decidable.isTrue 2 then
              let hc := dec'.appArg!
              let prf := Lean.mkAppN (Lean.mkConst ``ite_eq_of_dec_isTrue fn.constLevels!)
                #[args[0]!, args[1]!, dec, hc, pf, args[3]!, args[4]!]
              let curOld := cur
              cur := args[3]!
              pTot? ← joinEqProofsKnown curTy e curOld cur pTot? (some prf)
              continue
            if dec'.isAppOfArity ``Decidable.isFalse 2 then
              let hc := dec'.appArg!
              let prf := Lean.mkAppN (Lean.mkConst ``ite_eq_of_dec_isFalse fn.constLevels!)
                #[args[0]!, args[1]!, dec, hc, pf, args[3]!, args[4]!]
              let curOld := cur
              cur := args[4]!
              pTot? ← joinEqProofsKnown curTy e curOld cur pTot? (some prf)
              continue
          | .rfl _ _ =>
            if dec.isAppOfArity ``Decidable.isTrue 2 then
              cur := args[3]!
              continue
            if dec.isAppOfArity ``Decidable.isFalse 2 then
              cur := args[4]!
              continue
      if n == ``dite && cur.getAppNumArgs == 5 then
        let args := cur.getAppArgs
        let dec := args[2]!
        if !dec.hasFVar && !dec.hasLooseBVars && !exprMentionsHeavyState dec && !exprMentionsSemEnvOrITree dec then
          if let .step dec' _ _ _ ← Lean.Meta.Tactic.Cbv.cbvEntry dec then
            if dec' != dec then
              cur := Lean.mkAppN fn (args.set! 2 dec')
              continue
    if let some idx := reduceCasesDiscrIdx? cur then
      let args := cur.getAppArgs
      let d := args[idx]!
      let dTy ← Lean.Meta.whnf (← Lean.Meta.inferType d)
      if !dTy.isAppOf ``ITree then
        let rDisc ← whnfITreeCbv (fuel / 2) d
        if rDisc.expr != d then
          match rDisc.proof? with
          | none => cur := Lean.mkAppN fn (args.set! idx rDisc.expr); continue
          | some prf =>
            if let some congPf ← congrArgAt? fn args idx rDisc.expr prf then
              let curOld := cur
              cur := Lean.mkAppN fn (args.set! idx rDisc.expr)
              pTot? ← joinEqProofsKnown curTy e curOld cur pTot? (some congPf)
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
              let rec buildLam (idx : Nat) (xs : Array Lean.Expr) : Lean.MetaM Lean.Expr := do
                if idx < m.discrs.size then
                  let dTy ← Lean.Meta.inferType m.discrs[idx]!
                  Lean.Meta.withLocalDeclD (Lean.Name.mkSimple ("d" ++ toString idx)) dTy fun x =>
                    buildLam (idx + 1) (xs.push x)
                else
                  Lean.Meta.mkLambdaFVars xs ({ m with discrs := xs }.toExpr)
              let f ← buildLam 0 #[]
              let mut p ← Lean.Meta.mkEqRefl f
              for (d, d', prf?) in proofs do
                if d' == d then p ← Lean.Meta.mkCongrFun p d
                else
                  let prf ← match prf? with | some prf => pure prf | none => Lean.Meta.mkEqRefl d
                  p ← Lean.Meta.mkCongr p prf
              pure (some p)
          catch _ => pure none
          if let some p1 := pMatch? then
            let curOld := cur
            cur := m'
            pTot? ← joinEqProofsKnown curTy e curOld cur pTot? (some p1)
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
            let ra ← normSemEnvFast 120 a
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
                  pTot? ← joinEqProofsKnown curTy e curOld cur pTot? (some congPf)
                  stepped := true
                  break
          else if isPureCbvTy aTy && !a.hasFVar && !a.hasLooseBVars &&
              !exprMentionsSemEnvOrITree a && !exprMentionsHeavyState a &&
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
                  pTot? ← joinEqProofsKnown curTy e curOld cur pTot? (some congPf)
                  stepped := true
                  break
        if stepped then continue
    if let some e' ← Lean.Meta.unfoldDefinition? cur then
      cur := e'
      continue
    return { expr := cur, proof? := pTot? }
  return { expr := cur, proof? := pTot? }

private def findContArgIdx? (fn : Lean.Expr) (args : Array Lean.Expr) :
    Option (Nat × Bool) :=
  match fn with
  | .const n _ =>
    if args.size < 4 then none
    else
      let kIdx := args.size - 2
      if args[kIdx]!.isFVar || args[kIdx]!.hasLooseBVars ||
         args[kIdx]!.getAppFn.isConstOf ``LLBCSharp.finalContITree then none
      else if (n == ``LLBCSharp.applyAssignITree && args.size == 10) ||
              (n == ``LLBCSharp.applyReorgExpandPairITree && args.size == 7) ||
              ((n == ``LLBCSharp.applyCallSymbolicDagITree || n == ``LLBCSharp.applyCallSymbolicITree) && args.size == 14) then
        some (kIdx, true)
      else if n == ``LLBCSharp.applyReorgEndMutITree ||
              n == ``applyReorgEndMutITreeAux ||
              n == ``LLBCSharp.applyReorgEndShrLoanITree ||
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
              n == ``LLBCSharp.applyReorgExpandSymRefITree ||
              n == ``LLBCSharp.initSymWrapITree then
        some (kIdx, false)
      else none
  | _ => none

private partial def normITreeProofCbv (fuel : Nat) (eTy : Lean.Expr) (e : Lean.Expr) :
    Lean.MetaM Lean.Meta.Simp.Result := do
  let mut cur := e
  let mut pAccum? : Option Lean.Expr := none
  let mut remFuel := fuel
  while remFuel > 0 do
    remFuel := remFuel - 1
    let e0 ← Lean.Meta.withConfig (fun cfg => { cfg with zetaHave := true }) (Lean.Meta.whnfCore cur)
    let fn0 := e0.getAppFn
    let args0 := e0.getAppArgs
    if !e0.hasLooseBVars then
      if let some (kIdx, absBacks) := findContArgIdx? fn0 args0 then
        let kArg := args0[kIdx]!
        let kTy :=
          if fn0.isConstOf ``LLBCSharp.initSymWrapITree && args0.size >= 6 then
            let eEff := args0[0]!
            let bcTy := Lean.mkApp (Lean.mkConst ``LLBCSharp.BackClosure) eEff
            let resTy := Lean.mkApp2 (Lean.mkConst ``Prod [0, 0])
              (Lean.mkConst ``LLBC.DataVal) (Lean.mkApp (Lean.mkConst ``List [0]) bcTy)
            Lean.mkApp2 (Lean.mkConst ``LLBCSharp.ContITree) eEff resTy
          else
            Lean.mkApp2 (Lean.mkConst ``LLBCSharp.ContITree) args0[0]! args0[1]!
        let backsAbs? : Option (Nat × Lean.Expr × Lean.Expr × Lean.Expr) :=
          if absBacks then
            let rIdx := args0.size - 1
            let ρArg := args0[rIdx]!
            if ρArg.getAppFn.isConstOf ``LLBCSharp.SemEnv.mk && ρArg.getAppNumArgs == 3 &&
               !ρArg.getAppArgs[2]!.isFVar then
              some (rIdx, ρArg.getAppArgs[0]!, ρArg.getAppArgs[1]!, ρArg.getAppArgs[2]!)
            else none
          else none
        let runAbs : Lean.MetaM (Lean.Expr × Option Lean.Expr × Lean.Expr × Lean.Expr) := do
          let finish (argsBase : Array Lean.Expr) (extraVars : Array Lean.Expr) :
              Lean.MetaM (Lean.Expr × Option Lean.Expr × Lean.Expr × Lean.Expr) := do
            Lean.Meta.withLocalDeclD `k_step kTy fun kVar => do
              let eAbs := Lean.mkAppN fn0 (argsBase.set! kIdx kVar)
              let mut rAbs ← normITreeProofCbv remFuel eTy eAbs
              let rFn := rAbs.expr.getAppFn
              let rArgs := rAbs.expr.getAppArgs
              if rFn == kVar && rArgs.size == 1 then
                let ρ := rArgs[0]!
                if !ρ.isFVar && !ρ.getAppFn.isConstOf ``LLBCSharp.SemEnv.mk then
                  let rρ ← normSemEnvFast 120 ρ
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
                    let rρ ← normSemEnvFast 120 ρ
                    if rρ.expr != ρ then
                      let eOld := rAbs.expr
                      let latHead := Lean.mkAppN rFn (rArgs.extract 0 2)
                      let eNew := Lean.mkApp latHead (Lean.mkApp kVar rρ.expr)
                      let pStep? ← match rρ.proof? with
                        | none => pure none
                        | some pρ =>
                          let p1 ← Lean.Meta.mkCongrArg kVar pρ
                          some <$> Lean.Meta.mkCongrArg latHead p1
                      rAbs := { expr := eNew, proof? := ← joinEqProofsKnown eTy eAbs eOld eNew rAbs.proof? pStep? }
              let vars := extraVars.push kVar
              let pLam? ← rAbs.proof?.mapM (Lean.Meta.mkLambdaFVars vars)
              let eLam ← Lean.Meta.mkLambdaFVars vars rAbs.expr
              return (eLam, pLam?, rAbs.expr, eAbs)
          match backsAbs? with
          | none => finish args0 #[]
          | some (rIdx, eEff, varsArg, _) =>
            let backsTy := Lean.mkApp (Lean.mkConst ``LLBCSharp.BackEnv) eEff
            Lean.Meta.withLocalDeclD `backs_step backsTy fun bVar => do
              let ρNew := Lean.mkApp3 (Lean.mkConst ``LLBCSharp.SemEnv.mk) eEff varsArg bVar
              finish (args0.set! rIdx ρNew) #[bVar]
        let (eLam, pLam?, rExpr0, eAbs0) ← runAbs
        if rExpr0 != eAbs0 then
          let mut instArgs : Array Lean.Expr := #[]
          if let some (_, _, _, bVal) := backsAbs? then
            instArgs := instArgs.push bVal
          instArgs := instArgs.push kArg
          let eInst := eLam.beta instArgs
          let pInst? := pLam?.map (Lean.mkAppN · instArgs)
          let rf0 := rExpr0.getAppFn
          let ra0 := rExpr0.getAppArgs
          if (rf0.isFVar && ra0.size == 1 && eInst.isApp && eInst.appFn! == kArg) then
            pAccum? ← joinEqProofsKnown eTy e cur eInst pAccum? pInst?
            cur := eInst
            continue
          if rf0.isConstOf ``ITree.later && ra0.size == 3 && ra0[2]!.isApp && ra0[2]!.appFn!.isFVar &&
             eInst.isAppOfArity ``ITree.later 3 then
            let inner := eInst.appArg!
            let rest ← normITreeProofCbv remFuel eTy inner
            let latHead := eInst.appFn!
            let finalE := Lean.mkApp latHead rest.expr
            let pStep? ← match rest.proof? with
              | none => pure none
              | some pf => some <$> Lean.Meta.mkCongrArg latHead pf
            let pTot1? ← joinEqProofsKnown eTy e0 eInst finalE pInst? pStep?
            let pTot? ← joinEqProofsKnown eTy e cur finalE pAccum? pTot1?
            return { expr := finalE, proof? := pTot? }
          let pTot? ← joinEqProofsKnown eTy e cur eInst pAccum? pInst?
          return { expr := eInst, proof? := pTot? }
    let r₁ ← whnfITreeCbv 2000 cur
    let e₁ := r₁.expr
    let p₁? := r₁.proof?
    if (findContArgIdx? e₁.getAppFn e₁.getAppArgs).isSome then
      pAccum? ← joinEqProofsKnown eTy e cur e₁ pAccum? p₁?
      cur := e₁
      continue
    let fn := e₁.getAppFn
    let args := e₁.getAppArgs
    let wrap := fun (r : Lean.Meta.Simp.Result) => do
      let pStep? ← joinEqProofsKnown eTy cur e₁ r.expr p₁? r.proof?
      let pTot? ← joinEqProofsKnown eTy e cur r.expr pAccum? pStep?
      return { expr := r.expr, proof? := pTot? }
    if fn.isConstOf ``ITree.later && args.size == 3 then
      let res ← normITreeProofCbv remFuel eTy args[2]!
      match res.proof? with
      | none => return ← wrap { expr := Lean.mkAppN fn (args.set! 2 res.expr) }
      | some p =>
        let f := Lean.mkAppN fn (args.extract 0 2)
        return ← wrap { expr := Lean.mkApp f res.expr, proof? := some (← Lean.Meta.mkCongrArg f p) }
    if fn.isConstOf ``ITree.bind && args.size == 5 then
      let t := args[3]!
      let k := args[4]!
      let tTy ← Lean.Meta.mkAppM ``ITree #[args[0]!, args[1]!]
      let rt ← normITreeProofCbv remFuel tTy t
      let t' := rt.expr
      let eStep1 := Lean.mkAppN fn ((args.set! 3 t').set! 4 k)
      let p_step1? ← match rt.proof? with
        | none => pure none
        | some pt =>
          let f := Lean.mkAppN fn (args.extract 0 3)
          let pf ← Lean.Meta.mkCongrArg f pt
          pure (some (← Lean.Meta.mkCongrFun pf k))
      let tfn := t'.getAppFn
      let targs := t'.getAppArgs
      if tfn.isConstOf ``ITree.ret && targs.size == 3 then
        let r := targs[2]!
        let p_br := Lean.mkAppN (Lean.mkConst ``ITree.bind_ret fn.constLevels!) #[args[0]!, args[1]!, args[2]!, r, k]
        let k' := k.beta #[r]
        let p1 ← match p_step1? with | none => pure p_br | some p1 => fastEqTransKnown eTy e₁ eStep1 k' p1 p_br
        let pStep? ← joinEqProofsKnown eTy cur e₁ k' p₁? (some p1)
        pAccum? ← joinEqProofsKnown eTy e cur k' pAccum? pStep?
        cur := k'
        continue
      if tfn.isConstOf ``ITree.bind && targs.size == 5 then
        let p_assoc ← Lean.Meta.mkAppM ``ITree.bind_assoc #[targs[3]!, targs[4]!, k]
        let fnTy ← Lean.Meta.whnf (← Lean.Meta.inferType targs[4]!)
        let rTy := fnTy.bindingDomain!
        let next ← Lean.Meta.withLocalDeclD `r rTy fun x => do
          let b ← Lean.Meta.mkAppM ``ITree.bind #[← Lean.Meta.whnfCore (targs[4]!.beta #[x]), k]
          Lean.Meta.mkLambdaFVars #[x] b
        let nextBind ← Lean.Meta.mkAppM ``ITree.bind #[targs[3]!, next]
        let p1 ← match p_step1? with | none => pure p_assoc | some p1 => fastEqTransKnown eTy e₁ eStep1 nextBind p1 p_assoc
        let pStep? ← joinEqProofsKnown eTy cur e₁ nextBind p₁? (some p1)
        pAccum? ← joinEqProofsKnown eTy e cur nextBind pAccum? pStep?
        cur := nextBind
        continue
      if tfn.isConstOf ``ITree.later && targs.size == 3 then
        let p_lat := Lean.mkAppN (Lean.mkConst ``ITree.bind_later fn.constLevels!) #[args[0]!, args[1]!, args[2]!, targs[2]!, k]
        let nextBind := Lean.mkAppN fn #[args[0]!, args[1]!, args[2]!, targs[2]!, k]
        let rn ← normITreeProofCbv remFuel eTy nextBind
        let inner := Lean.mkAppN tfn ((targs.extract 0 2).push rn.expr)
        let p_lat' ← match rn.proof? with
          | none => pure p_lat
          | some pn =>
            let eLat := Lean.mkAppN tfn ((targs.extract 0 2).push nextBind)
            fastEqTransKnown eTy eStep1 eLat inner p_lat (← Lean.Meta.mkCongrArg (Lean.mkAppN tfn (targs.extract 0 2)) pn)
        let p_tot ← joinEqProofsKnown eTy e₁ eStep1 inner p_step1? (some p_lat')
        return ← wrap { expr := inner, proof? := p_tot }
      return ← wrap { expr := eStep1, proof? := p_step1? }
    if fn.isFVar then
      let mut curArgs := args
      let mut curE := e₁
      let mut pArg? : Option Lean.Expr := none
      for i in [:args.size] do
        let a := curArgs[i]!
        let aTy ← Lean.Meta.whnf (← Lean.Meta.inferType a)
        if isPureCbvTy aTy && !a.hasFVar && !a.hasLooseBVars && !exprMentionsSemEnvOrITree a && !exprMentionsHeavyState a then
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
    return ← wrap { expr := e₁ }
  throwError "normITreeProofCbv fuel out at: {cur.getAppFn}"

local elab "norm_itree_cbv" : conv => do
  let lhs ← Lean.Elab.Tactic.Conv.getLhs
  let lhsTy ← Lean.Meta.inferType lhs
  let res ← normITreeProofCbv 400 lhsTy lhs
  Lean.Elab.Tactic.Conv.applySimpResult res

local macro "step_wp_itree" : tactic =>
  `(tactic| ((conv => arg 2; arg 3; norm_itree_lhs); try wp_pures))

local macro "step_wp_itree_dag" : tactic =>
  `(tactic| ((conv => arg 2; arg 3; norm_itree_cbv); try wp_pures))

private theorem borrowChecksSafeNested_congr_fnEnv {E : Effect}
    {prog : LLBCSharp.Prog} {fnEnv₀ fnEnv₁ : FnEnv E} {fd : LLBCSharp.FunDecl}
    {fSem : FnSem E}
    (h : ∀ fn ∈ fd.body.calledFuns, fnEnv₁ fn = fnEnv₀ fn)
    (hbc : BorrowChecksSafeNested prog fnEnv₀ fd fSem) :
    BorrowChecksSafeNested prog fnEnv₁ fd fSem := by
  have h' : ∀ fn, fd.body.callsFun? fn = true → fnEnv₁ fn = fnEnv₀ fn :=
    fun fn hc => h fn (fd.body.callsFun?_mem_calledFuns fn hc)
  rcases hbc with hflat | hnest | ⟨hnot1b, hdag⟩
  · exact .inl (BorrowChecksSem.congr_fnEnv h' hflat)
  · exact .inr (.inl (BorrowChecksSemNested.congr_fnEnv h' hnest))
  · exact .inr (.inr ⟨hnot1b, BorrowChecksSemDag.congr_fnEnv h' hdag⟩)

private def multiCallerLinkedProg (callee : SafeFunDecl) (mainFd : LLBC.FunDecl)
    (f_sem_callee : FnSem EmptyE) (f_sem_main : FnSem EmptyE) : LinkedProgNested EmptyE :=
  { externFuns := []
    safeFuns := [callee, SafeFunDecl.ofDecl mainFd]
    safeFnEnv := fun nm =>
      if nm == callee.decl.name then some f_sem_callee
      else if nm == mainFd.name then some f_sem_main
      else none }

private theorem multiCallerLinkedProg_nodup {callee : SafeFunDecl} {mainFd : LLBC.FunDecl}
    {f_sem_callee f_sem_main : FnSem EmptyE} (hne : callee.decl.name ≠ mainFd.name) :
    ((multiCallerLinkedProg callee mainFd f_sem_callee f_sem_main).allSigs.map (·.name)).Nodup := by
  simp [multiCallerLinkedProg, LinkedProgNested.allSigs, LLBC.FunDecl.sig, hne]

private theorem multiCallerLinkedProg_safe_wf {callee : SafeFunDecl} {mainFd : LLBC.FunDecl}
    {f_sem_callee f_sem_main : FnSem EmptyE}
    (hc : funDeclNestedSigWF callee.toSymbolicFunDecl = true)
    (hm : funDeclNestedSigWF (SafeFunDecl.ofDecl mainFd).toSymbolicFunDecl = true) :
    ∀ fd ∈ (multiCallerLinkedProg callee mainFd f_sem_callee f_sem_main).safeFuns,
      funDeclNestedSigWF fd.toSymbolicFunDecl = true := by
  intro fd hfd
  simp only [multiCallerLinkedProg, List.mem_cons, List.not_mem_nil, or_false] at hfd
  rcases hfd with rfl | rfl <;> assumption

private theorem multiCallerLinkedProg_safe_dag_wf {callee : SafeFunDecl} {mainFd : LLBC.FunDecl}
    {f_sem_callee f_sem_main : FnSem EmptyE}
    (hc : funDeclDagSigWF callee.toSymbolicFunDecl = true)
    (hm : funDeclDagSigWF (SafeFunDecl.ofDecl mainFd).toSymbolicFunDecl = true) :
    ∀ fd ∈ (multiCallerLinkedProg callee mainFd f_sem_callee f_sem_main).safeFuns,
      funDeclDagSigWF fd.toSymbolicFunDecl = true := by
  intro fd hfd
  simp only [multiCallerLinkedProg, List.mem_cons, List.not_mem_nil, or_false] at hfd
  rcases hfd with rfl | rfl <;> assumption

private theorem multiCaller_adequate_of_wp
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
          (fun r => iprop(⌜r.1 = .lit (.int n)⌝))) :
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
      refine borrowChecksSafeNested_congr_fnEnv (fun fn hmem => ?_) hbc_main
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

private theorem multiCallerDag_adequate_of_wp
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
          (fun r => iprop(⌜r.1 = .lit (.int n)⌝))) :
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
      refine borrowChecksSafeNested_congr_fnEnv (fun fn hmem => ?_) hbc_main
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

/-! ## Section 2: `(&'2 mut Int, &'3 mut Int)` Multi-Lifetime Swap Caller -/

def mainSwapMutPairLinkedProg (f_sem_swap : FnSem EmptyE) : LinkedProgNested EmptyE :=
  let baseEnv : FnEnv EmptyE := fun nm => if nm == "swap" then some f_sem_swap else none
  multiCallerLinkedProg swapMutPairSafeDecl mainSwapMutPairDecl f_sem_swap (mainSwapMutPairSem baseEnv)

local elab "mk_swap_body " f:ident : tactic => Lean.Elab.Tactic.withMainContext do
  let g ← Lean.Elab.Tactic.getMainGoal
  let stx ← `(mainSwapMutPairSem (fun nm => if nm == "swap" then some $f else none) [])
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

private def swapBody (f_sem_swap : FnSem EmptyE) :
    ITree (BaseE ⊕ₑ EmptyE) (LLBC.DataVal × List (LLBCSharp.BackClosure EmptyE)) := by
  mk_swap_body f_sem_swap

private theorem swapBody_eq (f_sem_swap : FnSem EmptyE) :
    mainSwapMutPairSem (fun nm => if nm == "swap" then some f_sem_swap else none) [] =
      swapBody f_sem_swap := by
  rfl

private theorem mainSwapMutPair_wp (f_sem_swap : FnSem EmptyE)
    (hwp_swap : ∀ [_root_.Iris.InvGS_gen .hasLC LLBC.Iris.LLBCS] (a b c d : Int),
      ⊢@{IProp LLBC.Iris.LLBCS}
        wpPure ⊤ (f_sem_swap [.pair (.lit (.int a)) (.lit (.int b)), .pair (.lit (.int c)) (.lit (.int d))]) (fun r => iprop(
          ⌜r.1 = .pair (.pair (.lit (.int c)) (.lit (.int d))) (.pair (.lit (.int a)) (.lit (.int b)))⌝ ∗
          ∃ b₀ b_pipe₂ b_main₂ b_pipe₃ b_main₃,
            ⌜r.2 = [b₀, b_pipe₂, b_main₂, b_pipe₃, b_main₃]⌝ ∗
            (∀ (u₀₀ : Int) (u₀₁ : Int) (u₁₀ : Int) (u₁₁ : Int), wpPure ⊤
              (b₀ [.pair (.lit (.int u₀₀)) (.lit (.int u₀₁)), .pair (.lit (.int u₁₀)) (.lit (.int u₁₁))])
              (fun outs => iprop(⌜outs = [
                .pair (.lit (.int u₁₀)) (.lit (.int u₁₁)),
                .pair (.lit (.int u₀₀)) (.lit (.int u₀₁)),
                .lit (.int u₀₀), .lit (.int u₁₀),
                .lit (.int u₀₁), .lit (.int u₁₁)]⌝))) ∗
            (∀ (p₀ : Int) (p₁ : Int) (c₀ : Int) (c₁ : Int), wpPure ⊤
              (b_pipe₂ [.lit (.int p₀), .lit (.int p₁), .lit (.int c₀), .lit (.int c₁)])
              (fun outs => iprop(⌜outs = [.lit (.int p₁), .lit (.int p₀)]⌝))) ∗
            (∀ (wx : Int) (wy : Int), wpPure ⊤
              (b_main₂ [.lit (.int wx), .lit (.int wy)])
              (fun outs => iprop(⌜outs = [.lit (.int wy), .lit (.int wx)]⌝))) ∗
            (∀ (p₀ : Int) (p₁ : Int) (c₀ : Int) (c₁ : Int), wpPure ⊤
              (b_pipe₃ [.lit (.int p₀), .lit (.int p₁), .lit (.int c₀), .lit (.int c₁)])
              (fun outs => iprop(⌜outs = [.lit (.int p₁), .lit (.int p₀)]⌝))) ∗
            (∀ (wx : Int) (wy : Int), wpPure ⊤
              (b_main₃ [.lit (.int wx), .lit (.int wy)])
              (fun outs => iprop(⌜outs = [.lit (.int wy), .lit (.int wx)]⌝))))))
    [LLBC.Iris.LLBCBaseGS .hasLC LLBC.Iris.LLBCS] :
    ⊢@{IProp LLBC.Iris.LLBCS}
      ITree.Iris.wp MagicSpecs.empty ⊤
        (mainSwapMutPairSem (fun nm => if nm == "swap" then some f_sem_swap else none) [])
        (fun r => iprop(⌜r.1 = .lit (.int 0)⌝)) := by
  istart
  rw [swapBody_eq f_sem_swap]
  dsimp only [swapBody]
  step_wp_itree_dag
  wp_step_later
  wp_bind
  gen_wp_cont
  iapply (wpWith_wand (MSpecs := MagicSpecs.empty) (M := ⊤) (Φ_panic := iprop(False))
    (Φ₁ := fun r => iprop(⌜r.1 = .pair (.pair (.lit (.int 30)) (.lit (.int 40))) (.pair (.lit (.int 10)) (.lit (.int 20)))⌝ ∗
      ∃ b₀ b_pipe₂ b_main₂ b_pipe₃ b_main₃,
        ⌜r.2 = [b₀, b_pipe₂, b_main₂, b_pipe₃, b_main₃]⌝ ∗
        (∀ (u₀₀ : Int) (u₀₁ : Int) (u₁₀ : Int) (u₁₁ : Int), wpPure ⊤
          (b₀ [.pair (.lit (.int u₀₀)) (.lit (.int u₀₁)), .pair (.lit (.int u₁₀)) (.lit (.int u₁₁))])
          (fun outs => iprop(⌜outs = [
            .pair (.lit (.int u₁₀)) (.lit (.int u₁₁)),
            .pair (.lit (.int u₀₀)) (.lit (.int u₀₁)),
            .lit (.int u₀₀), .lit (.int u₁₀),
            .lit (.int u₀₁), .lit (.int u₁₁)]⌝))) ∗
        (∀ (p₀ : Int) (p₁ : Int) (c₀ : Int) (c₁ : Int), wpPure ⊤
          (b_pipe₂ [.lit (.int p₀), .lit (.int p₁), .lit (.int c₀), .lit (.int c₁)])
          (fun outs => iprop(⌜outs = [.lit (.int p₁), .lit (.int p₀)]⌝))) ∗
        (∀ (wx : Int) (wy : Int), wpPure ⊤
          (b_main₂ [.lit (.int wx), .lit (.int wy)])
          (fun outs => iprop(⌜outs = [.lit (.int wy), .lit (.int wx)]⌝))) ∗
        (∀ (p₀ : Int) (p₁ : Int) (c₀ : Int) (c₁ : Int), wpPure ⊤
          (b_pipe₃ [.lit (.int p₀), .lit (.int p₁), .lit (.int c₀), .lit (.int c₁)])
          (fun outs => iprop(⌜outs = [.lit (.int p₁), .lit (.int p₀)]⌝))) ∗
        (∀ (wx : Int) (wy : Int), wpPure ⊤
          (b_main₃ [.lit (.int wx), .lit (.int wy)])
          (fun outs => iprop(⌜outs = [.lit (.int wy), .lit (.int wx)]⌝))))))
  · iintro %res ⟨%hres, %b₀, %b_pipe₂, %b_main₂, %b_pipe₃, %b_main₃, %hbacks, Hb₀, Hb_pipe₂, Hb_main₂, Hb_pipe₃, Hb_main₃⟩
    rcases res with ⟨rv, bs⟩
    dsimp only at hres hbacks
    subst hres; subst hbacks
    subst hk_wp
    dsimp only
    step_wp_itree_dag
    wp_bind
    gen_wp_cont
    ispecialize Hb₀ $$ %(100 : Int) %(200 : Int) %(300 : Int) %(400 : Int)
    iapply (wpWith_wand (MSpecs := MagicSpecs.empty) (M := ⊤) (Φ_panic := iprop(False))
      (Φ₁ := fun outs => iprop(⌜outs = [
        .pair (.lit (.int 300)) (.lit (.int 400)),
        .pair (.lit (.int 100)) (.lit (.int 200)),
        .lit (.int 100), .lit (.int 300),
        .lit (.int 200), .lit (.int 400)]⌝))) $$ [Hb_pipe₂ Hb_main₂ Hb_pipe₃ Hb_main₃] Hb₀
    iintro %outs₀ %houts₀
    subst houts₀
    subst hk_wp
    dsimp only
    step_wp_itree_dag
    wp_bind
    gen_wp_cont
    ispecialize Hb_pipe₂ $$ %(300 : Int) %(100 : Int) %(100 : Int) %(300 : Int)
    iapply (wpWith_wand (MSpecs := MagicSpecs.empty) (M := ⊤) (Φ_panic := iprop(False))
      (Φ₁ := fun outs => iprop(⌜outs = [.lit (.int 100), .lit (.int 300)]⌝)))
      $$ [Hb_main₂ Hb_pipe₃ Hb_main₃] Hb_pipe₂
    iintro %outs_p2 %houts_p2
    subst houts_p2
    subst hk_wp
    dsimp only
    step_wp_itree_dag
    wp_bind
    gen_wp_cont
    ispecialize Hb_main₂ $$ %(100 : Int) %(300 : Int)
    iapply (wpWith_wand (MSpecs := MagicSpecs.empty) (M := ⊤) (Φ_panic := iprop(False))
      (Φ₁ := fun outs => iprop(⌜outs = [.lit (.int 300), .lit (.int 100)]⌝)))
      $$ [Hb_pipe₃ Hb_main₃] Hb_main₂
    iintro %outs_m2 %houts_m2
    subst houts_m2
    subst hk_wp
    dsimp only
    step_wp_itree_dag
    wp_bind
    gen_wp_cont
    ispecialize Hb_pipe₃ $$ %(400 : Int) %(200 : Int) %(200 : Int) %(400 : Int)
    iapply (wpWith_wand (MSpecs := MagicSpecs.empty) (M := ⊤) (Φ_panic := iprop(False))
      (Φ₁ := fun outs => iprop(⌜outs = [.lit (.int 200), .lit (.int 400)]⌝)))
      $$ [Hb_main₃] Hb_pipe₃
    iintro %outs_p3 %houts_p3
    subst houts_p3
    subst hk_wp
    dsimp only
    step_wp_itree_dag
    wp_bind
    gen_wp_cont
    ispecialize Hb_main₃ $$ %(200 : Int) %(400 : Int)
    iapply (wpWith_wand (MSpecs := MagicSpecs.empty) (M := ⊤) (Φ_panic := iprop(False))
      (Φ₁ := fun outs => iprop(⌜outs = [.lit (.int 400), .lit (.int 200)]⌝)))
      $$ [] Hb_main₃
    iintro %outs_m3 %houts_m3
    subst houts_m3
    subst hk_wp
    dsimp only
    step_wp_itree_dag
  · iapply (hwp_swap 10 20 30 40)

theorem mainSwapMutPair_adequate (f_sem_swap : FnSem EmptyE)
    (hbc_swap : BorrowChecksSafeNested (mainSwapMutPairLinkedProg f_sem_swap).toSymbolicProg
      (mainSwapMutPairLinkedProg f_sem_swap).fnEnv swapMutPairSafeDecl.toSymbolicFunDecl f_sem_swap)
    (hwp_swap : ∀ [_root_.Iris.InvGS_gen .hasLC LLBC.Iris.LLBCS] (a b c d : Int),
      ⊢@{IProp LLBC.Iris.LLBCS}
        wpPure ⊤ (f_sem_swap [.pair (.lit (.int a)) (.lit (.int b)), .pair (.lit (.int c)) (.lit (.int d))]) (fun r => iprop(
          ⌜r.1 = .pair (.pair (.lit (.int c)) (.lit (.int d))) (.pair (.lit (.int a)) (.lit (.int b)))⌝ ∗
          ∃ b₀ b_pipe₂ b_main₂ b_pipe₃ b_main₃,
            ⌜r.2 = [b₀, b_pipe₂, b_main₂, b_pipe₃, b_main₃]⌝ ∗
            (∀ (u₀₀ : Int) (u₀₁ : Int) (u₁₀ : Int) (u₁₁ : Int), wpPure ⊤
              (b₀ [.pair (.lit (.int u₀₀)) (.lit (.int u₀₁)), .pair (.lit (.int u₁₀)) (.lit (.int u₁₁))])
              (fun outs => iprop(⌜outs = [
                .pair (.lit (.int u₁₀)) (.lit (.int u₁₁)),
                .pair (.lit (.int u₀₀)) (.lit (.int u₀₁)),
                .lit (.int u₀₀), .lit (.int u₁₀),
                .lit (.int u₀₁), .lit (.int u₁₁)]⌝))) ∗
            (∀ (p₀ : Int) (p₁ : Int) (c₀ : Int) (c₁ : Int), wpPure ⊤
              (b_pipe₂ [.lit (.int p₀), .lit (.int p₁), .lit (.int c₀), .lit (.int c₁)])
              (fun outs => iprop(⌜outs = [.lit (.int p₁), .lit (.int p₀)]⌝))) ∗
            (∀ (wx : Int) (wy : Int), wpPure ⊤
              (b_main₂ [.lit (.int wx), .lit (.int wy)])
              (fun outs => iprop(⌜outs = [.lit (.int wy), .lit (.int wx)]⌝))) ∗
            (∀ (p₀ : Int) (p₁ : Int) (c₀ : Int) (c₁ : Int), wpPure ⊤
              (b_pipe₃ [.lit (.int p₀), .lit (.int p₁), .lit (.int c₀), .lit (.int c₁)])
              (fun outs => iprop(⌜outs = [.lit (.int p₁), .lit (.int p₀)]⌝))) ∗
            (∀ (wx : Int) (wy : Int), wpPure ⊤
              (b_main₃ [.lit (.int wx), .lit (.int wy)])
              (fun outs => iprop(⌜outs = [.lit (.int wy), .lit (.int wx)]⌝)))))) :
    _root_.Iris.ProgramLogic.adequate .NotStuck
      (PL.Iris.Expr.call "main_swap_mut_pair" [])
      (initPLProgRtState (mainSwapMutPairLinkedProg f_sem_swap).toPLProg)
      (fun v _ => v = .val [.lit (.int 0)]) :=
  multiCallerDag_adequate_of_wp swapMutPairSafeDecl mainSwapMutPairDecl f_sem_swap mainSwapMutPairSem
    0 swapMutPairSafeDecl_wf (by decide) (by decide) (by decide) hbc_swap
    (mainSwapMutPair_borrowChecksSafeNested _) (hwp := fun [_] => mainSwapMutPair_wp f_sem_swap hwp_swap)

theorem swap_mut_pair_adequate :
    _root_.Iris.ProgramLogic.adequate .NotStuck
      (PL.Iris.Expr.call "main_swap_mut_pair" [])
      (initPLProgRtState (mainSwapMutPairLinkedProg f_sem_swap_mut_pair).toPLProg)
      (fun v _ => v = .val [.lit (.int 0)]) :=
  mainSwapMutPair_adequate f_sem_swap_mut_pair
    (swapMutPair_borrowChecksSafeNested _ _)
    (fun [_] a b c d => swapMutPair_wp_spec a b c d)

end LeanDev.LLBC.GenericSafeAdequacyMulti
