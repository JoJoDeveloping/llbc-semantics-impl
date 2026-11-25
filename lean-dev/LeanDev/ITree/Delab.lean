/-
  Idiomatic `do`-Notation Delaborator & Pretty-Printer for `ITree` Programs
  (`LeanDev/ITree/Delab.lean`).

  Registers `Lean.PrettyPrinter.Delaborator` hooks for `ITree.bind`, `ITree.ret`,
  and `ITree.later` so `#print` and the Infoview render compiled `ITree` terms
  using clean Lean `do`-notation without altering the underlying kernel `Expr`s.
-/
import Lean
import LeanDev.ITree.ITree

namespace LeanDev.ITree.Delab

open Lean PrettyPrinter Delaborator SubExpr

/-- Controls whether `ITree.later` steps are displayed when pretty-printing `ITree` terms.
    Set `pp.itree.later false` for compact inspection without `.later` ticks. -/
register_option pp.itree.later : Bool := {
  defValue := true
  descr := "(pretty printer) display `ITree.later` steps around `ITree` computations"
}

/-- Returns the effective value of `pp.itree.later`. -/
def getPPITreeLater (o : Options) : Bool :=
  o.get pp.itree.later.name pp.itree.later.defValue

/-- Tree describing how a bound tuple variable is accessed via `Prod.fst` / `Prod.snd`. -/
private inductive ProjTree where
  | unused
  | whole
  | pair (fst snd : ProjTree)
  deriving Inhabited, BEq

private def ProjTree.merge : ProjTree → ProjTree → ProjTree
  | .unused, t => t
  | t, .unused => t
  | .whole, _ => .whole
  | _, .whole => .whole
  | .pair a1 b1, .pair a2 b2 => .pair (a1.merge a2) (b1.merge b2)

private def ProjTree.ofPath : List Bool → ProjTree
  | [] => .whole
  | false :: rest => .pair (ProjTree.ofPath rest) .unused
  | true :: rest => .pair .unused (ProjTree.ofPath rest)

/-- If `e` is a chain of `Prod.fst`/`Prod.snd` (or `Prod` projections) rooted at `xFvarId`,
    returns the projection path (`false` = `fst`, `true` = `snd`) from `xFvarId` outward. -/
private partial def asFVarProjPath? (xFvarId : FVarId) (e : Expr) : Option (List Bool) :=
  go e []
where
  go (e : Expr) (acc : List Bool) : Option (List Bool) :=
    let e := e.consumeMData
    if e == .fvar xFvarId then
      some acc
    else
      match e with
      | .proj ``Prod 0 inner => go inner (false :: acc)
      | .proj ``Prod 1 inner => go inner (true :: acc)
      | _ =>
        if e.isAppOfArity ``Prod.fst 3 then
          let args := e.getAppArgs
          if !args[0]!.hasAnyFVar (· == xFvarId) && !args[1]!.hasAnyFVar (· == xFvarId) then
            go args[2]! (false :: acc)
          else none
        else if e.isAppOfArity ``Prod.snd 3 then
          let args := e.getAppArgs
          if !args[0]!.hasAnyFVar (· == xFvarId) && !args[1]!.hasAnyFVar (· == xFvarId) then
            go args[2]! (true :: acc)
          else none
        else none

/-- Collects how `xFvarId` is accessed throughout `e`. -/
private partial def collectProjTree (xFvarId : FVarId) (e : Expr) : ProjTree :=
  if !e.hasAnyFVar (· == xFvarId) then
    .unused
  else if let some path := asFVarProjPath? xFvarId e then
    ProjTree.ofPath path
  else
    match e with
    | .app f a => (collectProjTree xFvarId f).merge (collectProjTree xFvarId a)
    | .lam _ d b _ => (collectProjTree xFvarId d).merge (collectProjTree xFvarId b)
    | .forallE _ d b _ => (collectProjTree xFvarId d).merge (collectProjTree xFvarId b)
    | .letE _ t v b _ =>
      ((collectProjTree xFvarId t).merge (collectProjTree xFvarId v)).merge
        (collectProjTree xFvarId b)
    | .mdata _ inner => collectProjTree xFvarId inner
    | .proj _ _ inner => collectProjTree xFvarId inner
    | .fvar fid => if fid == xFvarId then .whole else .unused
    | _ => .unused

/-- Bound projection tree mapping each `.whole` leaf to a fresh `FVar` expression. -/
private inductive BoundProjTree where
  | unused
  | whole (fvar : Expr)
  | pair (fst snd : BoundProjTree)

private def BoundProjTree.lookupPrefix? : List Bool → BoundProjTree → Option (Expr × List Bool)
  | path, .whole fv => some (fv, path)
  | false :: rest, .pair a _ => a.lookupPrefix? rest
  | true :: rest, .pair _ b => b.lookupPrefix? rest
  | _, _ => none

/-- Replaces projection chains rooted at `xFvarId` with the fresh `FVar`s in `tree`. -/
private partial def substProjTree (xFvarId : FVarId) (tree : BoundProjTree) (e : Expr) : Expr :=
  if !e.hasAnyFVar (· == xFvarId) then
    e
  else if let some path := asFVarProjPath? xFvarId e then
    match tree.lookupPrefix? path with
    | some (fv, remainingPath) =>
      remainingPath.foldl (fun acc isSnd => Expr.proj ``Prod (if isSnd then 1 else 0) acc) fv
    | none => e
  else
    match e with
    | .app f a => e.updateApp! (substProjTree xFvarId tree f) (substProjTree xFvarId tree a)
    | .lam _ d b bi =>
      e.updateLambda! bi (substProjTree xFvarId tree d) (substProjTree xFvarId tree b)
    | .forallE _ d b bi =>
      e.updateForall! bi (substProjTree xFvarId tree d) (substProjTree xFvarId tree b)
    | .letE _ t v b nd =>
      e.updateLet! (substProjTree xFvarId tree t) (substProjTree xFvarId tree v)
        (substProjTree xFvarId tree b) nd
    | .mdata _ inner => e.updateMData! (substProjTree xFvarId tree inner)
    | .proj _ _ inner => e.updateProj! (substProjTree xFvarId tree inner)
    | _ => e

/-- Checks whether `ty` is a function returning `ITree` (typical of Aeneas backward closures). -/
private partial def isITreeArrowTy (ty : Expr) : Bool :=
  match ty with
  | .forallE _ _ b _ => isITreeArrowTy b
  | _ => ty.isAppOf ``LeanDev.ITree.ITree

/-- Chooses a readable candidate binder name for a destructured tuple leaf. -/
private def suggestLeafName (baseName : Name) (ty : Expr) (isFstOfPairWithBack : Bool) : Name :=
  let baseClean := baseName.eraseMacroScopes
  if isITreeArrowTy ty then
    `back
  else if isFstOfPairWithBack &&
      (baseClean == `x || baseClean == `r || baseClean == `a || baseClean.isAnonymous) then
    `res
  else if baseClean.isAnonymous then
    `x
  else
    baseClean

/-- Builds a pattern `Term` from component pattern terms, flattening right-nested pairs. -/
private def mkPairPat (p1 p2 : Term) : DelabM Term := do
  match p2 with
  | `(($x, $xs,*)) => `(($p1, $x, $xs,*))
  | _ => `(($p1, $p2))

/-- Allocates local declarations for every `.whole` leaf of `tree` and passes the resulting
    pattern syntax and `BoundProjTree` to `k`. -/
private partial def withProjTreeBinders {α : Type}
    (baseName : Name) (ty : Expr) (body : Expr) (tree : ProjTree)
    (avoid : NameSet) (k : Term → BoundProjTree → DelabM α) : DelabM α := do
  match tree with
  | .unused =>
    k (← `(_)) .unused
  | .whole =>
    let cand := suggestLeafName baseName ty false
    let n ← getUnusedName cand body (avoid := avoid)
    Meta.withLocalDecl n .default ty fun fv =>
      k (mkIdent n) (.whole fv)
  | .pair t1 t2 =>
    let tyWhnf ← Meta.whnf ty
    match_expr tyWhnf with
    | Prod αTy βTy =>
      let hasBack := match t2 with
        | .whole => isITreeArrowTy βTy
        | .pair _ _ => true
        | .unused => false
      match t1 with
      | .whole =>
        let cand1 := suggestLeafName baseName αTy hasBack
        let n1 ← getUnusedName cand1 body (avoid := avoid)
        Meta.withLocalDecl n1 .default αTy fun fv1 =>
          withProjTreeBinders baseName βTy body t2 (avoid.insert n1) fun p2 bt2 => do
            k (← mkPairPat (mkIdent n1) p2) (.pair (.whole fv1) bt2)
      | _ =>
        withProjTreeBinders baseName αTy body t1 avoid fun p1 bt1 =>
          withProjTreeBinders baseName βTy body t2 avoid fun p2 bt2 => do
            k (← mkPairPat p1 p2) (.pair bt1 bt2)
    | _ =>
      let cand := suggestLeafName baseName ty false
      let n ← getUnusedName cand body (avoid := avoid)
      Meta.withLocalDecl n .default ty fun fv =>
        k (mkIdent n) (.whole fv)

/-- Checks if the current `SubExpr` is `Prod.casesOn α β motive (.fvar scrutId) (fun a b => body)`
    where `scrutId` does not appear inside the alternative lambda. -/
private def isProdCasesOnFVar (scrutId : FVarId) (e : Expr) : Bool :=
  if e.isAppOfArity ``Prod.casesOn 5 then
    let args := e.getAppArgs
    let scrut := args[3]!
    let alt := args[4]!
    scrut == .fvar scrutId && !alt.hasAnyFVar (· == scrutId) &&
      alt.isLambda && alt.bindingBody!.isLambda
  else
    false

/-- Recursively enters `Prod.casesOn scrut (fun a b => body')` (and nested `Prod.casesOn` on
    `a` or `b`), builds a tuple pattern `pat`, and runs `cont pat` in the inner `SubExpr`. -/
private partial def withProdCases {α : Type}
    (scrutId : FVarId) (cont : Term → DelabM α) : DelabM α := do
  let e ← getExpr
  guard <| isProdCasesOnFVar scrutId e
  withNaryArg 4 do
    let n1 ← getUnusedName (← getExpr).bindingName! (← getExpr).bindingBody!
    withBindingBody' n1 (fun fv1 => pure fv1) fun fv1 => do
      let n2 ← getUnusedName (← getExpr).bindingName! (← getExpr).bindingBody!
      withBindingBody' n2 (fun fv2 => pure fv2) fun fv2 => do
        let inner ← getExpr
        let fid1 := fv1.fvarId!
        let fid2 := fv2.fvarId!
        if isProdCasesOnFVar fid1 inner then
          withProdCases fid1 fun p1 => do
            let inner1 ← getExpr
            if isProdCasesOnFVar fid2 inner1 then
              withProdCases fid2 fun p2 => do
                cont (← mkPairPat p1 p2)
            else
              let p2 : Term ← if inner1.hasAnyFVar (· == fid2) then pure (mkIdent n2) else `(_)
              cont (← mkPairPat p1 p2)
        else if isProdCasesOnFVar fid2 inner then
          withProdCases fid2 fun p2 => do
            let inner1 ← getExpr
            let p1 : Term ← if inner1.hasAnyFVar (· == fid1) then pure (mkIdent n1) else `(_)
            cont (← mkPairPat p1 p2)
        else
          let p1 : Term ← if inner.hasAnyFVar (· == fid1) then pure (mkIdent n1) else `(_)
          let p2 : Term ← if inner.hasAnyFVar (· == fid2) then pure (mkIdent n2) else `(_)
          cont (← mkPairPat p1 p2)

/-- Converts a list of `doElem` syntax nodes into a `doSeq`. -/
private def mkDoSeq (elems : List (TSyntax `doElem)) :
    DelabM (TSyntax ``Parser.Term.doSeq) := do
  let items ← elems.toArray.mapM fun el => `(Parser.Term.doSeqItem|$el:doElem)
  `(Parser.Term.doSeq|$items:doSeqItem*)

mutual

/-- Delaborates an `ITree` expression as a sequence of `doElem`s, flattening `ITree.bind`
    and `let` chains and rendering tail `ITree.ret` / `if` / `dite` / `casesOn` cleanly. -/
partial def delabDoElems : DelabM (List (TSyntax `doElem)) := do
  let e ← getExpr
  if e.isAppOfArity ``LeanDev.ITree.ITree.bind 5 then
    let args := e.getAppArgs
    let α := args[1]!
    let k := args[4]!
    if k.isLambda then
      let maStx ← withNaryArg 3 delab
      withNaryArg 4 do
        let Expr.lam n dom body _ ← getExpr | failure
        if !body.hasLooseBVar 0 then
          let αWhnf ← Meta.whnf α
          let item ←
            if αWhnf.isConstOf ``Unit || αWhnf.isConstOf ``PUnit then
              `(doElem|$maStx:term)
            else
              `(doElem|let _ ← $maStx:term)
          withBindingBody n do
            return item :: (← delabDoElems)
        else
          let tmpName ← MonadQuotation.addMacroScope `_itree_bind_tmp
          let (isProdCases, tree) ← Meta.withLocalDeclD tmpName dom fun fv => do
            let bodyInst := body.instantiate1 fv
            pure (isProdCasesOnFVar fv.fvarId! bodyInst, collectProjTree fv.fvarId! bodyInst)
          if isProdCases then
            let n' ← getUnusedName n body
            withBindingBody' n' (fun fv => pure fv) fun fv =>
              withProdCases fv.fvarId! fun pat => do
                let item ← `(doElem|let $pat:term ← $maStx:term)
                return item :: (← delabDoElems)
          else
            match tree with
            | .pair _ _ =>
              Meta.withLocalDeclD tmpName dom fun fv => do
                let bodyInst := body.instantiate1 fv
                withProjTreeBinders n dom bodyInst tree {} fun pat btree => do
                  let bodySub := substProjTree fv.fvarId! btree bodyInst
                  let item ← `(doElem|let $pat:term ← $maStx:term)
                  let rest ← withTheReader SubExpr
                    (fun cfg => { cfg with expr := bodySub, pos := cfg.pos.pushBindingBody })
                    delabDoElems
                  return item :: rest
            | _ =>
              let n' ← getUnusedName n body
              withBindingBody n' do
                let idStx := mkIdent n'
                let item ← `(doElem|let $idStx:term ← $maStx:term)
                return item :: (← delabDoElems)
    else
      let stx ← delab
      return [← `(doElem|$stx:term)]
  else if e.isLet then
    let Expr.letE n t v b nondep ← getExpr | unreachable!
    let n ← getUnusedName n b
    let stxV ← descend v 1 delab
    let showType ← getPPOption getPPLetVarTypes
    let item ←
      if showType then
        let stxT ← descend t 0 delab
        if nondep then
          `(doElem|have $(mkIdent n) : $stxT := $stxV)
        else
          `(doElem|let $(mkIdent n) : $stxT := $stxV)
      else
        if nondep then
          `(doElem|have $(mkIdent n) := $stxV)
        else
          `(doElem|let $(mkIdent n) := $stxV)
    Meta.withLetDecl n t v (nondep := nondep) fun fvar =>
      descend (b.instantiate1 fvar) 2 do
        return item :: (← delabDoElems)
  else if e.isAppOfArity ``LeanDev.ITree.ITree.later 3 then
    if !(← getPPOption getPPITreeLater) then
      withAppArg delabDoElems
    else
      let stx ← delab
      return [← `(doElem|$stx:term)]
  else
    delabDoTail

/-- Delaborates the tail expression of a `do` block without introducing redundant `do` keywords. -/
partial def delabDoTail : DelabM (List (TSyntax `doElem)) := do
  let e ← getExpr
  if e.isAppOfArity ``LeanDev.ITree.ITree.ret 3 then
    let rStx ← withAppArg delab
    return [← `(doElem|return $rStx)]
  else if e.isAppOfArity ``ite 5 then
    let cStx ← withNaryArg 1 delab
    let tSeq ← withNaryArg 3 delabDoSeq
    let eSeq ← withNaryArg 4 delabDoSeq
    return [← `(doElem|if $cStx then $tSeq else $eSeq)]
  else if e.isAppOfArity ``dite 5 then
    let args := e.getAppArgs
    if args[3]!.isLambda && args[4]!.isLambda then
      let cStx ← withNaryArg 1 delab
      let tUses := args[3]!.bindingBody!.hasLooseBVar 0
      let eUses := args[4]!.bindingBody!.hasLooseBVar 0
      let (tSeq, hName) ← withNaryArg 3 do
        let n ← getUnusedName (← getExpr).bindingName! (← getExpr).bindingBody!
        withBindingBody n do
          return (← delabDoSeq, n)
      let eSeq ← withNaryArg 4 do
        withBindingBody hName delabDoSeq
      if !tUses && !eUses then
        return [← `(doElem|if $cStx then $tSeq else $eSeq)]
      else
        return [← `(doElem|if $(mkIdent hName):ident : $cStx then $tSeq else $eSeq)]
    else
      let stx ← delab
      return [← `(doElem|$stx:term)]
  else if e.isAppOfArity ``cond 4 then
    let cStx ← withNaryArg 1 delab
    let tSeq ← withNaryArg 2 delabDoSeq
    let eSeq ← withNaryArg 3 delabDoSeq
    let discr ← `(Parser.Term.matchDiscr|$cStx:term)
    let trueId := mkIdent `true
    let falseId := mkIdent `false
    return [← `(doElem|match $discr:matchDiscr with | $trueId:ident => $tSeq | $falseId:ident => $eSeq)]
  else if e.isAppOfArity ``Bool.casesOn 4 then
    let cStx ← withNaryArg 1 delab
    let fSeq ← withNaryArg 2 delabDoSeq
    let tSeq ← withNaryArg 3 delabDoSeq
    let discr ← `(Parser.Term.matchDiscr|$cStx:term)
    let trueId := mkIdent `true
    let falseId := mkIdent `false
    return [← `(doElem|match $discr:matchDiscr with | $trueId:ident => $tSeq | $falseId:ident => $fSeq)]
  else if e.isAppOfArity ``Sum.casesOn 6 then
    let args := e.getAppArgs
    if args[4]!.isLambda && args[5]!.isLambda then
      let scrutStx ← withNaryArg 3 delab
      let (aPat, flSeq) ← withNaryArg 4 delabCasesBranch
      let (bPat, frSeq) ← withNaryArg 5 delabCasesBranch
      let discr ← `(Parser.Term.matchDiscr|$scrutStx:term)
      let inlIdent := mkIdent `inl
      let inrIdent := mkIdent `inr
      return [← `(doElem|match $discr:matchDiscr with | .$inlIdent:ident $aPat => $flSeq | .$inrIdent:ident $bPat => $frSeq)]
    else
      let stx ← delab
      return [← `(doElem|$stx:term)]
  else if e.isAppOfArity ``Option.casesOn 5 then
    let args := e.getAppArgs
    if args[4]!.isLambda then
      let scrutStx ← withNaryArg 2 delab
      let fnSeq ← withNaryArg 3 delabDoSeq
      let (aPat, fsSeq) ← withNaryArg 4 delabCasesBranch
      let discr ← `(Parser.Term.matchDiscr|$scrutStx:term)
      let noneId := mkIdent `none
      let someId := mkIdent `some
      return [← `(doElem|match $discr:matchDiscr with | $noneId:ident => $fnSeq | $someId:ident $aPat => $fsSeq)]
    else
      let stx ← delab
      return [← `(doElem|$stx:term)]
  else
    let stx ← delab
    return [← `(doElem|$stx:term)]
where
  delabCasesBranch : DelabM (Term × TSyntax ``Parser.Term.doSeq) := do
    let e ← getExpr
    let used := e.bindingBody!.hasLooseBVar 0
    let n ← getUnusedName e.bindingName! e.bindingBody!
    let seq ← withBindingBody n delabDoSeq
    let pat : Term ← if used then pure (mkIdent n) else `(_)
    return (pat, seq)

/-- Delaborates an `ITree` expression as a `doSeq` (flattening binds inside `do` branches). -/
partial def delabDoSeq : DelabM (TSyntax ``Parser.Term.doSeq) := do
  let elems ← delabDoElems
  mkDoSeq elems

end

/-- Delaborates `ITree.bind` chains as idiomatic Lean `do`-notation. -/
@[delab app.LeanDev.ITree.ITree.bind]
def delabITreeBind : Delab := whenNotPPOption getPPExplicit <| whenPPOption getPPNotation do
  let e ← getExpr
  guard <| e.isAppOfArity ``LeanDev.ITree.ITree.bind 5
  guard <| e.getAppArgs[4]!.isLambda
  let seq ← delabDoSeq
  `(do $seq)

/-- Delaborates standalone `ITree.ret r` as `pure r`. -/
@[delab app.LeanDev.ITree.ITree.ret]
def delabITreeRet : Delab :=
  whenNotPPOption getPPExplicit <| whenPPOption getPPNotation <| withOverApp 3 do
    let r ← withAppArg delab
    let pureId := mkIdent `pure
    `($pureId $r)

/-- Delaborates `ITree.later t` as prefix `ITree.later t` (instead of postfix `.later`),
    or hides the `.later` step completely when `pp.itree.later` is `false`. -/
@[delab app.LeanDev.ITree.ITree.later]
def delabITreeLater : Delab :=
  whenNotPPOption getPPExplicit <| whenPPOption getPPNotation <| withOverApp 3 do
    if !(← getPPOption getPPITreeLater) then
      withAppArg delab
    else
      let fn ← withBoundedAppFn 3 delabConst
      let body ← withAppArg delab
      `($fn $body)

end LeanDev.ITree.Delab
