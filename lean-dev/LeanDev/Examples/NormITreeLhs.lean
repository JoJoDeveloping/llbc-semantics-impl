import LeanDev.ITree.Iris.Tactics
import LeanDev.LLBCSharp.Basic.RefinementITree
import LeanDev.LLBCSharp.Basic.SemanticsITree

/-!
# Shared Head-Only `ITree` Normalization Engine (`Examples/NormITreeLhs.lean`)

Provides the shared `norm_itree_lhs` conv tactic and `step_wp_itree` WP stepping macro
used across Stage 3 / 3b adequacy proofs (`GenericSafeAdequacyPure`,
`GenericSafeAdequacyMutex`, and generic callers with calls/reorganizations/merges):
1. Stops at `ITree.{bind,ret,later,panic,ub,trigger}`, FVars, and `ExternFun{,Nested}.fSem`
   heads without unfolding coinductive `ITree` internals (`CoInd.corec_approx`).
2. Pre-normalizes `SemEnv` (`normDataEnv` / `normBackEnv` / `normDataValFast`) and closed
   metadata (`isPureMetaTy`) before unfolding whitelisted `LLBCSharp` / `Generic` ITree
   transformers (including `LLBCSharp.synthesizeMergeAbsITree` and
   `LeanDev.LLBCSharp.Generic.holeOrFallbackReaderITree`).
3. Supports both 1-discriminant and 2-discriminant `match` reduction (such as
   `synthesizeMergeAbsITree`'s `match ρ.getBack A₁.absId, ρ.getBack A₀.absId`), with
   raised fuel caps (`1500` in `whnfNoITree`, `400` in `normITreeProofFuel`).

Imports are kept strictly minimal (`ITree.Iris.Tactics`, `RefinementITree`, `SemanticsITree`)
so `NormITreeLhs` introduces no dependency on `IrisWP/*`, `LinkedProg*`, or `Generic/*`.
-/

namespace LeanDev.LLBC.NormITreeLhs

open LeanDev
open LeanDev.ITree LeanDev.ITree.Iris
open LeanDev.LLBC
open LeanDev.LLBCSharp
open _root_.Iris _root_.Iris.BI _root_.Iris.ProofMode

private theorem applyProjLinksITree_nil_eq {E : Effect}
    (table : List ((SlotKey × DataTy) × DataVal)) (ρ : SemEnv E) :
    LLBCSharp.applyProjLinksITree table [] ρ = some ρ := rfl

-- Canonical names for downstream `LinkedProg*` / `Generic` heads without importing those modules.
private def externFunName : Lean.Name := .mkStr2 "LeanDev" "ExternFun"
private def externFunFSemName : Lean.Name := .mkStr3 "LeanDev" "ExternFun" "fSem"
private def externFunNestedName : Lean.Name := .mkStr2 "LeanDev" "ExternFunNested"
private def externFunNestedFSemName : Lean.Name := .mkStr3 "LeanDev" "ExternFunNested" "fSem"
private def holeOrFallbackReaderName : Lean.Name :=
  .mkStr4 "LeanDev" "LLBCSharp" "Generic" "holeOrFallbackReaderITree"

private def isITreeStopConst (c : Lean.Name) : Bool :=
  c == ``ITree.bind || c == ``ITree.ret || c == ``ITree.later ||
  c == ``ITree.unwind || c == ``ITree.abort || c == ``ITree.ub ||
  c == ``ITree.vis || c == ``ITree.trigger || c == ``ITree.catchUnwind

private def isFSemHead (f : Lean.Expr) : Bool :=
  f.isConstOf externFunNestedFSemName || f.isConstOf externFunFSemName ||
  match f with
  | .proj s _ _ => s == externFunNestedName || s == externFunName
  | _ => false

private partial def normModelVal (e : Lean.Expr) : Lean.MetaM Lean.Expr := do
  let e ← Lean.Meta.whnf e
  let fn := e.getAppFn
  let args := e.getAppArgs
  if fn.isConstOf ``LLBC.ModelVal.nat && args.size == 1 then
    let n ← Lean.Meta.whnf args[0]!
    return Lean.mkAppN fn (args.set! 0 n)
  if fn.isConstOf ``LLBC.ModelVal.prod && args.size == 2 then
    let a ← normModelVal args[0]!
    let b ← normModelVal args[1]!
    return Lean.mkAppN fn ((args.set! 0 a).set! 1 b)
  return e

private partial def normDataVal (e : Lean.Expr) : Lean.MetaM Lean.Expr := do
  let e ← Lean.Meta.whnf e
  let fn := e.getAppFn
  let args := e.getAppArgs
  if fn.isConstOf ``LLBCSharp.DataVal.lit && args.size == 1 then
    let l ← Lean.Meta.whnf args[0]!
    return Lean.mkAppN fn (args.set! 0 l)
  if fn.isConstOf ``LLBCSharp.DataVal.pair && args.size == 2 then
    let a ← normDataVal args[0]!
    let b ← normDataVal args[1]!
    return Lean.mkAppN fn ((args.set! 0 a).set! 1 b)
  if fn.isConstOf ``LLBCSharp.DataVal.adt && args.size == 2 then
    let nm ← Lean.Meta.whnf args[0]!
    let mv ← normModelVal args[1]!
    return Lean.mkAppN fn ((args.set! 0 nm).set! 1 mv)
  return e

private partial def normDataValList (e : Lean.Expr) : Lean.MetaM Lean.Expr := do
  let e ← Lean.Meta.whnf e
  let fn := e.getAppFn
  let args := e.getAppArgs
  if fn.isConstOf ``List.cons && args.size == 3 then
    let hd ← normDataVal args[1]!
    let tl ← normDataValList args[2]!
    return Lean.mkAppN fn ((args.set! 1 hd).set! 2 tl)
  return e

private partial def isPureMetaTy (ty : Lean.Expr) : Bool :=
  let fn := ty.getAppFn
  let args := ty.getAppArgs
  if fn.isConstOf ``Bool || fn.isConstOf ``Nat ||
     fn.isConstOf ``Unit || fn.isConstOf ``PUnit ||
     fn.isConstOf ``LLBCSharp.RegionAbs || fn.isConstOf ``LLBCSharp.ProjReleaseLink ||
     fn.isConstOf ``LLBCSharp.DataTy || fn.isConstOf ``LLBC.Ty ||
     fn.isConstOf ``LLBCSharp.SlotKey || fn.isConstOf ``LLBC.RegionVar ||
     fn.isConstOf ``LLBCSharp.AbsId || fn.isConstOf ``LLBCSharp.SymId then
    true
  else if (fn.isConstOf ``List || fn.isConstOf ``Option) && args.size == 1 then
    isPureMetaTy args[0]!
  else if (fn.isConstOf ``Prod || fn.isConstOf ``Sum) && args.size == 2 then
    isPureMetaTy args[0]! && isPureMetaTy args[1]!
  else if ty.isForall then
    let body := ty.bindingBody!
    if body.isForall then
      isPureMetaTy body.bindingBody!
    else false
  else
    false

private partial def reducePureClosedMeta (e : Lean.Expr) : Lean.MetaM Lean.Expr :=
  Lean.Meta.transform e fun sub => do
    if sub.hasFVar || sub.hasLooseBVars then
      return .continue
    if sub.isLit || sub.isSort || sub.isForall then
      return .done sub
    let fn := sub.getAppFn
    if fn.isConstOf ``Nat.zero || fn.isConstOf ``Nat.succ ||
       fn.isConstOf ``Bool.true || fn.isConstOf ``Bool.false ||
       fn.isConstOf ``List.nil || fn.isConstOf ``Option.none ||
       fn.isConstOf ``OfNat.ofNat then
      return .done sub
    let ty ← Lean.Meta.inferType sub
    if ty.isSort then
      return .done sub
    if (← Lean.Meta.isProof sub) then
      return .done sub
    if isPureMetaTy ty then
      let sub' ← Lean.Meta.reduce (skipTypes := true) (skipProofs := true) sub
      return .done sub'
    return .continue

private def isSemEnvNormConst (n : Lean.Name) : Bool :=
  n == ``LLBCSharp.applyProjLinksITree ||
  n == ``LLBCSharp.applyProjLinksNestedITree ||
  n == ``LLBCSharp.applyPendingLoanWrapsITree ||
  n == ``LLBCSharp.applyChildOutsITree ||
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
  n == ``LLBCSharp.SemEnv.getVar ||
  n == ``LLBCSharp.SemEnv.getBack ||
  n == ``LLBCSharp.bindEndAbsPairs ||
  n == ``LLBCSharp.bindValSymsValITree ||
  n == ``LLBCSharp.EvalArgsListITree ||
  n == ``LLBCSharp.synthesizeMergeAbsITree ||
  n == ``LLBCSharp.synthesizeMergeAbsWaitsITree ||
  n == ``LLBCSharp.synthesizeMergeParentChildITree ||
  n == ``LLBCSharp.synthesizeAbsPermITree ||
  n == ``LLBCSharp.synthesizeAbsPermProjsITree ||
  n == ``LLBCSharp.synthesizeToAbsMutBorrowITree ||
  n == ``LLBCSharp.synthesizeToAbsSharedLoanITree ||
  n == ``LLBCSharp.synthesizeToAbsSymBITree ||
  n == ``LLBCSharp.synthesizeToAbsWithBorrowsITree ||
  n == holeOrFallbackReaderName

mutual
  private partial def normDataValFast (fuel : Nat) (e : Lean.Expr) : Lean.MetaM Lean.Expr := do
    if fuel == 0 then return e
    let r ← whnfNoITree fuel e
    let e := r.expr
    let fn := e.getAppFn
    let args := e.getAppArgs
    if fn.isConstOf ``LLBCSharp.DataVal.lit && args.size == 1 then
      let l ← Lean.Meta.whnf args[0]!
      return Lean.mkAppN fn (args.set! 0 l)
    if fn.isConstOf ``LLBCSharp.DataVal.pair && args.size == 2 then
      let a ← normDataValFast (fuel - 1) args[0]!
      let b ← normDataValFast (fuel - 1) args[1]!
      return Lean.mkAppN fn ((args.set! 0 a).set! 1 b)
    if fn.isConstOf ``LLBCSharp.DataVal.adt && args.size == 2 then
      let nm ← Lean.Meta.whnf args[0]!
      let mv ← normModelVal args[1]!
      return Lean.mkAppN fn ((args.set! 0 nm).set! 1 mv)
    return e

  private partial def normDataEnv (fuel : Nat) (e : Lean.Expr) : Lean.MetaM Lean.Expr := do
    if fuel == 0 then return e
    let e := (← whnfNoITree fuel e).expr
    let fn := e.getAppFn
    let args := e.getAppArgs
    if fn.isConstOf ``List.cons && args.size == 3 then
      let hd := (← whnfNoITree fuel args[1]!).expr
      let hdFn := hd.getAppFn
      let hdArgs := hd.getAppArgs
      let hd' ←
        if hdFn.isConstOf ``Prod.mk && hdArgs.size == 4 then
          let k' := (← whnfNoITree fuel hdArgs[2]!).expr
          let v' ← normDataValFast fuel hdArgs[3]!
          pure (Lean.mkAppN hdFn ((hdArgs.set! 2 k').set! 3 v'))
        else pure hd
      let tl' ← normDataEnv (fuel - 1) args[2]!
      return Lean.mkAppN fn ((args.set! 1 hd').set! 2 tl')
    return e

  private partial def normBackEnv (fuel : Nat) (e : Lean.Expr) : Lean.MetaM Lean.Expr := do
    if fuel == 0 then return e
    let e := (← whnfNoITree fuel e).expr
    let fn := e.getAppFn
    let args := e.getAppArgs
    if fn.isConstOf ``List.cons && args.size == 3 then
      let hd := (← whnfNoITree fuel args[1]!).expr
      let hdFn := hd.getAppFn
      let hdArgs := hd.getAppArgs
      let hd' ←
        if hdFn.isConstOf ``Prod.mk && hdArgs.size == 4 then
          let k' := (← whnfNoITree fuel hdArgs[2]!).expr
          pure (Lean.mkAppN hdFn (hdArgs.set! 2 k'))
        else pure hd
      let tl' ← normBackEnv (fuel - 1) args[2]!
      return Lean.mkAppN fn ((args.set! 1 hd').set! 2 tl')
    return e

  private partial def normSemEnv (fuel : Nat) (ρ : Lean.Expr) : Lean.MetaM Lean.Expr := do
    let varsExpr ← Lean.Meta.mkAppM ``LLBCSharp.SemEnv.vars #[ρ]
    let backsExpr ← Lean.Meta.mkAppM ``LLBCSharp.SemEnv.backs #[ρ]
    let vars' ← normDataEnv fuel varsExpr
    let backs' ← normBackEnv fuel backsExpr
    Lean.Meta.mkAppM ``LLBCSharp.SemEnv.mk #[vars', backs']

  private partial def whnfNoITree (fuel : Nat) (e : Lean.Expr) : Lean.MetaM Lean.Meta.Simp.Result := do
    match fuel with
    | 0 => throwError "whnfNoITree fuel out at: {e.getAppFn}"
    | fuel + 1 =>
      if isFSemHead e.getAppFn then
        return { expr := e }
      let e ← Lean.Meta.whnfCore e
      let fn := e.getAppFn
      if isFSemHead fn then
        return { expr := e }
      if let .const n _ := fn then
        if isITreeStopConst n then
          return { expr := e }
        if n == ``LLBCSharp.applyProjLinksITree && e.getAppNumArgs == 4 then
          let args := e.getAppArgs
          if args[2]!.consumeMData.isAppOfArity ``List.nil 1 then
            let res ← Lean.Meta.mkAppM ``Option.some #[args[3]!]
            let prf ← Lean.Meta.mkAppM ``applyProjLinksITree_nil_eq #[args[1]!, args[3]!]
            return { expr := res, proof? := some prf }
      if let some m ← Lean.Meta.matchMatcherApp? e then
        if m.discrs.size == 1 then
          let d := m.discrs[0]!
          let dTy ← Lean.Meta.whnf (← Lean.Meta.inferType d)
          if !dTy.isAppOf ``ITree then
            let rDisc ← whnfNoITree fuel d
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
              let m' := { m with discrs := #[d'] }.toExpr
              if rDisc.proof?.isNone || pMatch?.isSome then
                let rest ← whnfNoITree fuel m'
                let pTot? ← match pMatch?, rest.proof? with
                  | none, p => pure p
                  | some p1, none => pure (some p1)
                  | some p1, some p2 => some <$> Lean.Meta.mkEqTrans p1 p2
                return { expr := rest.expr, proof? := pTot? }
        else if m.discrs.size == 2 then
          let d₀ := m.discrs[0]!
          let d₁ := m.discrs[1]!
          let d₀Ty ← Lean.Meta.whnf (← Lean.Meta.inferType d₀)
          let d₁Ty ← Lean.Meta.whnf (← Lean.Meta.inferType d₁)
          if !d₀Ty.isAppOf ``ITree && !d₁Ty.isAppOf ``ITree then
            let r₀ ← whnfNoITree fuel d₀
            let r₁ ← whnfNoITree fuel d₁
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
              let m' := { m with discrs := #[d₀', d₁'] }.toExpr
              if (r₀.proof?.isNone && r₁.proof?.isNone) || pMatch?.isSome then
                let rest ← whnfNoITree fuel m'
                let pTot? ← match pMatch?, rest.proof? with
                  | none, p => pure p
                  | some p1, none => pure (some p1)
                  | some p1, some p2 => some <$> Lean.Meta.mkEqTrans p1 p2
                return { expr := rest.expr, proof? := pTot? }
      if let .const n _ := fn then
        if isSemEnvNormConst n then
          let args := e.getAppArgs
          for i in [:args.size] do
            let a := args[i]!
            let aTy ← Lean.Meta.whnf (← Lean.Meta.inferType a)
            let afn := a.getAppFn
            if aTy.isAppOf ``LLBCSharp.SemEnv && !a.isFVar &&
               !afn.isConstOf ``LLBCSharp.SemEnv.mk then
              let a' ← normSemEnv fuel a
              if a' != a then
                return ← whnfNoITree fuel (Lean.mkAppN fn (args.set! i a'))
            if isPureMetaTy aTy && !a.hasFVar &&
               !afn.isConstOf ``LLBCSharp.RegionAbs.mk && !afn.isConstOf ``List.nil &&
               !afn.isConstOf ``List.cons then
              let a' ← Lean.Meta.reduce (skipTypes := true) (skipProofs := true) a
              if a' != a then
                return ← whnfNoITree fuel (Lean.mkAppN fn (args.set! i a'))
            if afn.isConstOf ``ite || afn.isConstOf ``dite ||
               (← Lean.Meta.matchMatcherApp? a).isSome then
              let ra ← whnfNoITree fuel a
              if ra.expr != a && ra.proof?.isNone then
                return ← whnfNoITree fuel (Lean.mkAppN fn (args.set! i ra.expr))
      if let some e' ← Lean.Meta.unfoldDefinition? e then
        return ← whnfNoITree fuel e'
      return { expr := e }
end

private partial def normITreeProofFuel (fuel : Nat) (e : Lean.Expr) : Lean.MetaM Lean.Meta.Simp.Result := do
  if fuel == 0 then
    throwError "normITreeProof fuel out at: {e.getAppFn}"
  let fuel' := fuel - 1
  let r₁ ← whnfNoITree 1500 e
  let e₁ := r₁.expr
  let p₁? := r₁.proof?
  let fn := e₁.getAppFn
  let args := e₁.getAppArgs
  let wrap := fun (r : Lean.Meta.Simp.Result) => do
    match p₁?, r.proof? with
    | none, _ => return r
    | some p1, none => return { expr := r.expr, proof? := some p1 }
    | some p1, some p2 => return { expr := r.expr, proof? := some (← Lean.Meta.mkEqTrans p1 p2) }
  if fn.isConstOf ``ITree.later && args.size == 3 then
    let res ← normITreeProofFuel fuel' args[2]!
    match res.proof? with
    | none => return ← wrap { expr := Lean.mkAppN fn (args.set! 2 res.expr) }
    | some p =>
      let f := Lean.mkAppN fn (args.extract 0 2)
      return ← wrap { expr := Lean.mkApp f res.expr, proof? := some (← Lean.Meta.mkCongrArg f p) }
  if fn.isConstOf ``ITree.bind && args.size == 5 then
    let t := args[3]!
    let k := args[4]!
    let rt ← normITreeProofFuel fuel' t
    let t' := rt.expr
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
      let p_br ← Lean.Meta.mkAppM ``ITree.bind_ret #[r, k]
      let k' ← Lean.Meta.whnfCore (k.beta #[r])
      let rk ← normITreeProofFuel fuel' k'
      let p1 ← match p_step1? with
        | none => pure p_br
        | some p1 => Lean.Meta.mkEqTrans p1 p_br
      let p_tot ← match rk.proof? with
        | none => pure p1
        | some p2 => Lean.Meta.mkEqTrans p1 p2
      return ← wrap { expr := rk.expr, proof? := some p_tot }
    if tfn.isConstOf ``ITree.bind && targs.size == 5 then
      let p_assoc ← Lean.Meta.mkAppM ``ITree.bind_assoc #[targs[3]!, targs[4]!, k]
      let fnTy ← Lean.Meta.whnf (← Lean.Meta.inferType targs[4]!)
      let rTy := fnTy.bindingDomain!
      let next ← Lean.Meta.withLocalDeclD `r rTy fun x => do
        let b ← Lean.Meta.mkAppM ``ITree.bind #[← Lean.Meta.whnfCore (targs[4]!.beta #[x]), k]
        Lean.Meta.mkLambdaFVars #[x] b
      let nextBind ← Lean.Meta.mkAppM ``ITree.bind #[targs[3]!, next]
      let rn ← normITreeProofFuel fuel' nextBind
      let p1 ← match p_step1? with
        | none => pure p_assoc
        | some p1 => Lean.Meta.mkEqTrans p1 p_assoc
      let p_tot ← match rn.proof? with
        | none => pure p1
        | some p2 => Lean.Meta.mkEqTrans p1 p2
      return ← wrap { expr := rn.expr, proof? := some p_tot }
    if tfn.isConstOf ``ITree.later && targs.size == 3 then
      let p_lat ← Lean.Meta.mkAppM ``ITree.bind_later #[targs[2]!, k]
      let nextBind ← Lean.Meta.mkAppM ``ITree.bind #[targs[2]!, k]
      let rn ← normITreeProofFuel fuel' nextBind
      let inner := Lean.mkAppN tfn ((targs.extract 0 2).push rn.expr)
      let p_lat' ← match rn.proof? with
        | none => pure p_lat
        | some pn =>
          let lf := Lean.mkAppN tfn (targs.extract 0 2)
          Lean.Meta.mkEqTrans p_lat (← Lean.Meta.mkCongrArg lf pn)
      let p_tot ← match p_step1? with
        | none => pure p_lat'
        | some p1 => Lean.Meta.mkEqTrans p1 p_lat'
      return ← wrap { expr := inner, proof? := some p_tot }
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
        let p_tot ← match p_step1? with
          | none => pure p_b
          | some p1 => Lean.Meta.mkEqTrans p1 p_b
        return ← wrap { expr := rhs, proof? := some p_tot }
    return ← wrap { expr := Lean.mkAppN fn ((args.set! 3 t').set! 4 k), proof? := p_step1? }
  if fn.isConstOf ``ITree.catchUnwind && args.size == 3 then
    let t := args[2]!
    let rt ← normITreeProofFuel fuel' t
    let t' := rt.expr
    let cuHead := Lean.mkAppN fn (args.extract 0 2)
    let p_step1? ← match rt.proof? with
      | none => pure none
      | some pt => some <$> Lean.Meta.mkCongrArg cuHead pt
    let tfn := t'.getAppFn
    let targs := t'.getAppArgs
    if tfn.isConstOf ``ITree.ret && targs.size == 3 then
      let p_cu ← Lean.Meta.mkAppOptM ``ITree.catchUnwind_ret #[some args[0]!, some args[1]!, some targs[2]!]
      if let some (_, _, rhs) := (← Lean.Meta.inferType p_cu).eq? then
        let p_tot ← match p_step1? with
          | none => pure p_cu
          | some p1 => Lean.Meta.mkEqTrans p1 p_cu
        return ← wrap { expr := rhs, proof? := some p_tot }
    if tfn.isConstOf ``ITree.later && targs.size == 3 then
      let p_lat ← Lean.Meta.mkAppOptM ``ITree.catchUnwind_later #[some args[0]!, some args[1]!, some targs[2]!]
      let nextCu := Lean.mkApp cuHead targs[2]!
      let rn ← normITreeProofFuel fuel' nextCu
      let latHead := Lean.mkAppN tfn (targs.extract 0 2)
      let inner := Lean.mkApp latHead rn.expr
      let p_lat' ← match rn.proof? with
        | none => pure p_lat
        | some pn => Lean.Meta.mkEqTrans p_lat (← Lean.Meta.mkCongrArg latHead pn)
      let p_tot ← match p_step1? with
        | none => pure p_lat'
        | some p1 => Lean.Meta.mkEqTrans p1 p_lat'
      return ← wrap { expr := inner, proof? := some p_tot }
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
        let p_tot ← match p_step1? with
          | none => pure p_cu
          | some p1 => Lean.Meta.mkEqTrans p1 p_cu
        return ← wrap { expr := rhs, proof? := some p_tot }
    return ← wrap { expr := Lean.mkApp cuHead t', proof? := p_step1? }
  if fn.isFVar || isFSemHead fn then
    let mut changed := false
    let mut newArgs := args
    for i in [:args.size] do
      let a := args[i]!
      if (← Lean.Meta.inferType a).isAppOf ``List then
        let a' ← normDataValList a
        if a' != a then
          newArgs := newArgs.set! i a'
          changed := true
    if changed then
      let e' := Lean.mkAppN fn newArgs
      return ← wrap { expr := e', proof? := some (← Lean.Meta.mkEqRefl e') }
    return ← wrap { expr := e₁ }
  return ← wrap { expr := e₁ }

/-- Head-only `ITree` normalizer stopping at `ITree.{bind,ret,later,unwind,abort,ub,vis,trigger,catchUnwind}`,
    FVars, and `ExternFun{,Nested}.fSem` heads. -/
elab "norm_itree_lhs" : conv => do
  let lhs ← Lean.Elab.Tactic.Conv.getLhs
  let rawTy ← Lean.Meta.inferType lhs
  let lhsTy ← Lean.Meta.whnf rawTy
  unless rawTy.isAppOf ``ITree || lhsTy.isAppOf ``CoInd do
    throwError "norm_itree_lhs: expected ITree expression, got type {rawTy}"
  let lhs0 ← reducePureClosedMeta lhs
  let res ← normITreeProofFuel 400 lhs0
  let expr' ← reducePureClosedMeta res.expr
  Lean.Elab.Tactic.Conv.applySimpResult { expr := expr', proof? := res.proof? }

/-- Normalize the `ITree` argument of any `wpWithAbort` / `wpWithFail` / `wpWith` / `wp` /
    `wpM*` / `wpPure*` goal via `norm_itree_lhs` and discharge leaf goals when possible. -/
macro "step_wp_itree" : tactic =>
  `(tactic|
    ((first
       | (conv => arg 2; arg 5; norm_itree_lhs)
       | (conv => arg 1; arg 5; norm_itree_lhs)
       | (conv => arg 2; arg 4; norm_itree_lhs)
       | (conv => arg 1; arg 4; norm_itree_lhs)
       | (conv => arg 2; arg 3; norm_itree_lhs)
       | (conv => arg 1; arg 3; norm_itree_lhs)
       | (conv => arg 2; arg 2; norm_itree_lhs)
       | (conv => arg 1; arg 2; norm_itree_lhs));
     try wp_val))

section SmokeTests

private theorem smoke_bind_ret {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF]
    (MSpec : MagicSpecs GF EmptyE) (n : Nat) :
    ⊢@{IProp GF}
      wpWith MSpec ⊤ iprop(False)
        (ITree.bind (ITree.ret n) fun k => ITree.ret (k + 1))
        (fun r => iprop(⌜r = n + 1⌝)) := by
  step_wp_itree

private theorem smoke_catchUnwind_wpWithFail {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF]
    (MSpec : MagicSpecs GF EmptyE) (n : Nat) :
    ⊢@{IProp GF}
      wpWithFail MSpec ⊤ FailPost.none
        (ITree.bind (ITree.ret n : ITree (BaseE ⊕ₑ EmptyE) Nat).catchUnwind fun
          | .inl k => ITree.ret (k + 1)
          | .inr () => ITree.ub)
        (fun r => iprop(⌜r = n + 1⌝)) := by
  step_wp_itree

private theorem smoke_merge_abs {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF]
    (MSpec : MagicSpecs GF EmptyE)
    (b0 b1 : LLBCSharp.BackClosure EmptyE) (v : LLBC.DataVal) :
    let A0 : LLBCSharp.RegionAbs := { absId := 0, vals := [] };
    let A1 : LLBCSharp.RegionAbs := { absId := 1, vals := [] };
    let Am : LLBCSharp.RegionAbs := { absId := 2, vals := [] };
    let ρ : LLBCSharp.SemEnv EmptyE :=
      ((LLBCSharp.SemEnv.empty.setVar (.prog "ret") v).setBack 0 b0).setBack 1 b1;
    ⊢@{IProp GF}
      wpWith MSpec ⊤ iprop(False)
        (LLBCSharp.synthesizeMergeAbsITree A0 A1 Am
          (fun ρ' =>
            match ρ'.getVar (.prog "ret") with
            | some dv => ITree.ret dv
            | none => ITree.ub)
          ρ)
        (fun r => iprop(⌜r = v⌝)) := by
  intro A0 A1 Am ρ
  step_wp_itree

private theorem smoke_two_discr_proof {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF]
    (MSpec : MagicSpecs GF EmptyE) (v : LLBC.DataVal) :
    let ρ : LLBCSharp.SemEnv EmptyE := LLBCSharp.SemEnv.empty.setVar (.prog "ret") v;
    ⊢@{IProp GF}
      wpWith MSpec ⊤ iprop(False)
        (match LLBCSharp.applyProjLinksITree ([] : List ((SlotKey × DataTy) × DataVal)) [] ρ,
               LLBCSharp.applyProjLinksITree ([] : List ((SlotKey × DataTy) × DataVal)) [] ρ with
         | some ρ₁, some ρ₂ =>
           match ρ₁.getVar (.prog "ret"), ρ₂.getVar (.prog "ret") with
           | some dv₁, some _ => ITree.ret dv₁
           | _, _ => ITree.ub
         | _, _ => ITree.ub)
        (fun r => iprop(⌜r = v⌝)) := by
  intro ρ
  step_wp_itree

end SmokeTests

end LeanDev.LLBC.NormITreeLhs
