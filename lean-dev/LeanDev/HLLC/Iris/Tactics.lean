/-
  Iris-Style Stepping Tactics for the Syntactic HLLC Weakest Precondition
  (`LeanDev/HLLC/Iris/Tactics.lean`).

  All tactics are `scoped` in `LeanDev.HLLC.Iris` and act on goals of the form
  `⊢ wp E prog e Φ`, `P ⊢ wp E prog e Φ`, `… ⊢ wpWith MSpecs E prog e Φ`, or an Iris proof-mode
  goal `Δ ⊢ wpWith MSpecs E prog e Φ` (also via the notations `HLLC_WP[prog] e {{ r, Q }}`,
  `HLLC_WP[prog] e @ E {{ r, Q }}`, `HLLC_WP[prog; MSpecs] e {{ r, Q }}`, and
  `HLLC_WP[prog; MSpecs] e @ E {{ r, Q }}`):

  - `wp_val`        : `wp E prog (.val v) Φ` ↦ `|={E}=> Φ (.val v)` (collapsing directly to
                      `wp E prog e' Φ'` via `fupd_wp` when exiting `wp_bind`; also `.lam` / `.panic`)
                      and atomically closes `|={E}=> ⌜φ⌝` when `done` / `rfl` / `trivial` / `decide`
                      discharges `φ`, leaving `|={E}=> post` untouched otherwise.
  - `wp_pure`       : one pure call-by-value reduction step on the active redex, found automatically
                      inside the evaluation context (`let`, `unop`, `binop`, `pair`, `fst`, `snd`,
                      `inl`, `inr`, `matchSum`, `ite`, `app`, `lam`, bubbling `panic`), followed by
                      syntactic normalisation of substitutions and primitive operations.
  - `wp_pures`      : repeats `wp_pure` as long as possible, then `wp_val` if a value remains.
  - `wp_bind [pat]` : `WP-bind` on the active redex (or the sub-expression matching `pat`).
  - `wp_call [h]`   : unfolds the active function call `fn [.val v₁, ...]` (locating `prog.findFun? fn`
                      from a hypothesis `h`, the local context, or by `whnfD` to `some fd`, certified
                      by `rfl`; the applications of `simplify` left in a simplified program
                      `simplifyProg raw` are then evaluated by `simp`).
  - `wp_loop`       : unrolls the active loop `loop (.val v_init) x_acc e_body` once inside any
                      evaluation context.
  - `wp_apply h` / `wp_let h` : chains a specification `h : ⊢ wp E_spec prog e Ψ` (pure or spatial `Ψ`,
                      automatically lifting `E_spec ⊆ E` such as `∅ ⊆ E` via `wp_mask_mono`) into the
                      goal at the position of `e`.
  - `wp_simp`       : only normalises the program expression (substitutions, `Ectx.fill`, ...).
-/
import Lean
import LeanDev.HLLC.Iris.WeakestPre
import LeanDev.HLLC.Simplifier

open Lean hiding Expr
open Lean renaming Expr → LExpr
open Lean.Meta Lean.Elab Lean.Elab.Tactic

namespace LeanDev.HLLC.Iris

open LeanDev.LLBC (Var FunName Lit UnOp BinOp)

/-! ## 1. Reduction of Closed HLLC Terms -/

/-- Decode a closed `String` term to its value by `whnfD`-reducing it to
    `String.ofByteArray ⟨⟨[b₀, …]⟩⟩ _` and decoding the UTF-8 bytes `bᵢ`. -/
partial def strLit? (e : LExpr) : MetaM (Option String) := do
  let e ← whnfD e
  if let .lit (.strVal s) := e then return some s
  let some ba := e.getAppArgs[0]? | return none
  let some arr := (← whnfD ba).getAppArgs[0]? | return none
  let some l := (← whnfD arr).getAppArgs[1]? | return none
  let mut bytes : Array UInt8 := #[]
  let mut l ← whnfD l
  while l.isAppOfArity ``List.cons 3 do
    let some k := (← whnfD (mkApp (mkConst ``UInt8.toNat) (l.getArg! 1))).rawNatLit? | return none
    bytes := bytes.push k.toUInt8
    l ← whnfD (l.getArg! 2)
  unless l.isAppOfArity ``List.nil 1 do return none
  return String.fromUTF8? ⟨bytes⟩

/-- Decode a closed `Int` term to its value by `whnfD`-reducing it to `Int.ofNat n` / `Int.negSucc n`. -/
def intLit? (e : LExpr) : MetaM (Option Int) := do
  let e ← whnfD e
  let isOfNat := e.isAppOfArity ``Int.ofNat 1
  unless isOfNat || e.isAppOfArity ``Int.negSucc 1 do return none
  let some n := (← whnfD e.appArg!).rawNatLit? | return none
  return some (if isOfNat then Int.ofNat n else Int.negSucc n)

/-- Reduce a term of inductive type (an HLLC expression, value, function declaration, …) to
    constructor normal form by repeated `whnfD`, turning `String` / `Int` leaves into literals.
    Applications `simplify e` of the (well-founded, hence not definitionally computable) simplifier
    are kept, with `e` reduced. The result is definitionally equal to `e`. -/
partial def deepReduce (e : LExpr) : MetaM LExpr := do
  if e.isAppOfArity ``simplify 1 then
    return mkApp e.appFn! (← deepReduce e.appArg!)
  let ty ← whnfD (← inferType e)
  if ty.isConstOf ``String then
    if let some s ← strLit? e then return toExpr s
    return e
  if ty.isConstOf ``Int then
    if let some i ← intLit? e then return toExpr i
    return e
  let e ← whnfD e
  let .const c _ := e.getAppFn | return e
  let some (.ctorInfo ci) := (← getEnv).find? c | return e
  let mut args := e.getAppArgs
  for i in [ci.numParams:args.size] do
    unless ← isProof args[i]! do
      args := args.set! i (← deepReduce args[i]!)
  return mkAppN e.getAppFn args

/-! ## 2. Goal Recognition -/

/-- A recognised weakest-precondition goal `… ⊢ wpWith MSpecs E prog e Φ` (arity 8:
    `hlc`, `GF`, `instInv`, `MSpecs`, `E`, `prog`, `e`, `Φ`). -/
structure WpGoal where
  /-- The goal metavariable. -/
  mvar : MVarId
  /-- The wrapper around the conclusion (`Entails' PROP bi Δ`, `Entails PROP inst Δ`, or
      `EmpValid PROP inst`), as a function of the conclusion. -/
  wrap : LExpr → LExpr
  /-- Universe levels of `wpWith`. -/
  lvls : List Level
  hlc : LExpr
  GF : LExpr
  /-- The `InvGS_gen hlc GF` instance. -/
  instInv : LExpr
  MSpecs : LExpr
  E : LExpr
  prog : LExpr
  e : LExpr
  Φ : LExpr
  /-- The full conclusion of the goal. -/
  concl : LExpr

/-- Recognise `Entails' PROP bi Δ G` / `Entails PROP inst Δ G` / `EmpValid PROP inst G`. -/
def getConclusion? (target : LExpr) : Option ((LExpr → LExpr) × LExpr) :=
  let t := target.consumeMData
  let fn := t.getAppFn
  let n := t.getAppNumArgs
  if fn.isConstOf ``_root_.Iris.ProofMode.Entails' && n == 4 then
    some (fun G => mkApp t.appFn! G, t.appArg!)
  else if fn.isConstOf ``_root_.Iris.BI.BIBase.Entails && n == 4 then
    some (fun G => mkApp t.appFn! G, t.appArg!)
  else if fn.isConstOf ``_root_.Iris.BI.BIBase.EmpValid && n == 3 then
    some (fun G => mkApp t.appFn! G, t.appArg!)
  else none

/-- Parse the main goal as a `WpGoal` (`… ⊢ wpWith MSpecs E prog e Φ` or `… ⊢ wp E prog e Φ`). -/
def getWpGoal (tacName : String) : TacticM WpGoal := do
  let g ← getMainGoal
  g.withContext do
    let target ← instantiateMVars (← g.getType)
    let some (wrap, concl) := getConclusion? target
      | throwError "{tacName}: the goal is not an entailment `… ⊢ wpWith MSpecs E prog e Φ`:{indentExpr target}"
    let concl := concl.consumeMData
    let conclW ← if concl.isAppOfArity ``wpWith 8 then pure concl else whnfR concl
    unless conclW.isAppOfArity ``wpWith 8 do
      throwError "{tacName}: the conclusion is not a weakest precondition `wpWith MSpecs E prog e Φ`:{indentExpr concl}"
    let .const _ lvls := conclW.getAppFn
      | throwError "{tacName}: unexpected head in `wpWith`"
    let args := conclW.getAppArgs
    return { mvar := g, wrap, lvls,
             hlc := args[0]!, GF := args[1]!, instInv := args[2]!,
             MSpecs := args[3]!, E := args[4]!, prog := args[5]!, e := args[6]!, Φ := args[7]!,
             concl }

/-- Replace the conclusion `oldConcl` of the goal by `newConcl` using `h : oldConcl = newConcl`
    (preserving the Iris proof-mode wrapper), returning the new goal. -/
def WpGoal.replaceConcl (wg : WpGoal) (newConcl : LExpr) (h : LExpr) : MetaM MVarId :=
  wg.mvar.withContext do
    let target ← instantiateMVars (← wg.mvar.getType)
    let target := target.consumeMData
    let wrapFn := target.appFn!
    let oldConcl := target.appArg!
    let motive ← withLocalDeclD `X (← inferType oldConcl) fun X => mkLambdaFVars #[X] (mkApp wrapFn X)
    let eqPf ← mkCongrArg motive h
    let eqPf ← mkExpectedTypeHint eqPf (← mkEq target (mkApp wrapFn newConcl))
    wg.mvar.replaceTargetEq (mkApp wrapFn newConcl) eqPf

/-- Build `wpWith wg.MSpecs wg.E wg.prog e Φ` with the same `hlc`, `GF`, `instInv`, `MSpecs`, `E`, `prog`. -/
def WpGoal.mkWp (wg : WpGoal) (e : LExpr) (Φ : LExpr := wg.Φ) : LExpr :=
  mkAppN (mkConst ``wpWith wg.lvls) #[wg.hlc, wg.GF, wg.instInv, wg.MSpecs, wg.E, wg.prog, e, Φ]

/-- Apply a `wpWith_*` lemma whose first six parameters are
    `{hlc} {GF} [InvGS_gen hlc GF] {MSpecs} {E} {prog}` to the remaining arguments. -/
def WpGoal.mkStep (wg : WpGoal) (lemma : Name) (args : Array (Option LExpr)) : MetaM LExpr :=
  mkAppOptM lemma
    (#[some wg.hlc, some wg.GF, some wg.instInv, some wg.MSpecs, some wg.E, some wg.prog] ++ args)

/-! ## 3. HLLC Syntax Inspection -/

def exprConsts : List Name :=
  [``Expr.val, ``Expr.var, ``Expr.unop, ``Expr.binop, ``Expr.pair, ``Expr.fst, ``Expr.snd,
   ``Expr.inl, ``Expr.inr, ``Expr.matchSum, ``Expr.ite, ``Expr.letIn, ``Expr.lam, ``Expr.app,
   ``Expr.call, ``Expr.magic, ``Expr.loop, ``Expr.panic, ``Expr.ub]

/-- Head-normalise an HLLC expression term: unfold reducible abbreviations (`Expr.int`, `Expr.bool`,
    `Expr.unit`, `Expr.lit`) and the sugar `Expr.seq` / `Expr.assert_` / `Expr.letPair`. -/
partial def headNorm (e : LExpr) : MetaM LExpr := do
  let e ← whnfR e
  match e.getAppFn.constName? with
  | some n =>
    if n == ``Expr.seq || n == ``Expr.assert_ || n == ``Expr.letPair then
      match ← unfoldDefinition? e with
      | some e' => headNorm e'
      | none => return e
    else return e
  | none => return e

/-- If `e` is (reducibly) a value expression `Expr.val v`, return `v`. -/
def getVal? (e : LExpr) : MetaM (Option LExpr) := do
  let e ← headNorm e
  if e.isAppOfArity ``Expr.val 1 then return some e.appArg! else return none

/-- Head-normalise a value term (unfolding `Val.int`, `Val.bool`, `Val.unit`). -/
def headNormVal (v : LExpr) : MetaM LExpr := whnfR v

/-- Decompose a syntactic list literal `[a, b, …]` into its elements. -/
partial def listLit? (l : LExpr) : MetaM (Option (Array LExpr)) := do
  let l ← whnfR l
  if l.isAppOfArity ``List.nil 1 then return some #[]
  else if l.isAppOfArity ``List.cons 3 then
    let some rest ← listLit? (l.getArg! 2) | return none
    return some (#[l.getArg! 1] ++ rest)
  else return none

def mkExprList (es : Array LExpr) : LExpr :=
  es.foldr (fun e acc => mkApp3 (mkConst ``List.cons [.zero]) (mkConst ``Expr) e acc)
    (mkApp (mkConst ``List.nil [.zero]) (mkConst ``Expr))

def mkValList (vs : Array LExpr) : LExpr :=
  vs.foldr (fun v acc => mkApp3 (mkConst ``List.cons [.zero]) (mkConst ``Val) v acc)
    (mkApp (mkConst ``List.nil [.zero]) (mkConst ``Val))

def mkEctxList (items : Array LExpr) : LExpr :=
  items.foldr (fun k acc => mkApp3 (mkConst ``List.cons [.zero]) (mkConst ``EctxItem) k acc)
    (mkApp (mkConst ``List.nil [.zero]) (mkConst ``EctxItem))

/-- One frame of a call-by-value evaluation context: the reified `EctxItem` and the syntactic
    re-plugging function. -/
structure Frame where
  item : LExpr
  plug : LExpr → LExpr

instance : Inhabited Frame := ⟨{ item := default, plug := id }⟩

/-- An evaluation context, outermost frame first. -/
abbrev Frames := Array Frame

/-- Plug `hole` into the frames (outermost first). -/
def plugFrames (fs : Frames) (hole : LExpr) : LExpr :=
  fs.foldr (fun f acc => f.plug acc) hole

/-- The reified `Ectx` (innermost item first, matching `Ectx.fill`). -/
def framesToEctx (fs : Frames) : LExpr :=
  mkEctxList (fs.reverse.map (·.item))

/-- The result of locating the active redex of an expression. -/
inductive Decomp where
  /-- The whole expression is a value `Expr.val v`. -/
  | value (v : LExpr)
  /-- The active redex `redex` (head-normalised) sits inside the frames `K`. -/
  | redex (K : Frames) (redex : LExpr)

/-- Locate the active call-by-value redex of `e`, descending through evaluation contexts. -/
partial def decompose (e : LExpr) : MetaM Decomp := go e #[]
where
  go (e : LExpr) (K : Frames) : MetaM Decomp := do
    let e ← headNorm e
    let fn := e.getAppFn
    let args := e.getAppArgs
    let push (item : LExpr) (plug : LExpr → LExpr) := K.push { item, plug }
    match fn.constName?, args.size with
    | some ``Expr.val, 1 =>
      if K.isEmpty then return .value args[0]! else return .redex K e
    | some ``Expr.unop, 2 =>
      let op := args[0]!; let a := args[1]!
      if (← getVal? a).isSome then return .redex K e
      go a (push (mkApp (mkConst ``EctxItem.unop) op) (fun h => mkApp2 (mkConst ``Expr.unop) op h))
    | some ``Expr.binop, 3 =>
      let op := args[0]!; let a := args[1]!; let b := args[2]!
      match ← getVal? a with
      | none =>
        go a (push (mkApp2 (mkConst ``EctxItem.binopL) op b)
          (fun h => mkApp3 (mkConst ``Expr.binop) op h b))
      | some va =>
        if (← getVal? b).isSome then return .redex K e
        go b (push (mkApp2 (mkConst ``EctxItem.binopR) op va)
          (fun h => mkApp3 (mkConst ``Expr.binop) op a h))
    | some ``Expr.pair, 2 =>
      let a := args[0]!; let b := args[1]!
      match ← getVal? a with
      | none =>
        go a (push (mkApp (mkConst ``EctxItem.pairL) b) (fun h => mkApp2 (mkConst ``Expr.pair) h b))
      | some va =>
        if (← getVal? b).isSome then return .redex K e
        go b (push (mkApp (mkConst ``EctxItem.pairR) va) (fun h => mkApp2 (mkConst ``Expr.pair) a h))
    | some ``Expr.fst, 1 =>
      let a := args[0]!
      if (← getVal? a).isSome then return .redex K e
      go a (push (mkConst ``EctxItem.fst) (fun h => mkApp (mkConst ``Expr.fst) h))
    | some ``Expr.snd, 1 =>
      let a := args[0]!
      if (← getVal? a).isSome then return .redex K e
      go a (push (mkConst ``EctxItem.snd) (fun h => mkApp (mkConst ``Expr.snd) h))
    | some ``Expr.inl, 1 =>
      let a := args[0]!
      if (← getVal? a).isSome then return .redex K e
      go a (push (mkConst ``EctxItem.inl) (fun h => mkApp (mkConst ``Expr.inl) h))
    | some ``Expr.inr, 1 =>
      let a := args[0]!
      if (← getVal? a).isSome then return .redex K e
      go a (push (mkConst ``EctxItem.inr) (fun h => mkApp (mkConst ``Expr.inr) h))
    | some ``Expr.matchSum, 5 =>
      let a := args[0]!
      if (← getVal? a).isSome then return .redex K e
      go a (push (mkApp4 (mkConst ``EctxItem.matchSum) args[1]! args[2]! args[3]! args[4]!)
        (fun h => mkApp5 (mkConst ``Expr.matchSum) h args[1]! args[2]! args[3]! args[4]!))
    | some ``Expr.ite, 3 =>
      let c := args[0]!
      if (← getVal? c).isSome then return .redex K e
      go c (push (mkApp2 (mkConst ``EctxItem.ite) args[1]! args[2]!)
        (fun h => mkApp3 (mkConst ``Expr.ite) h args[1]! args[2]!))
    | some ``Expr.letIn, 3 =>
      let x := args[0]!; let a := args[1]!; let b := args[2]!
      if (← getVal? a).isSome then return .redex K e
      go a (push (mkApp2 (mkConst ``EctxItem.letIn) x b)
        (fun h => mkApp3 (mkConst ``Expr.letIn) x h b))
    | some ``Expr.app, 2 =>
      let f := args[0]!; let a := args[1]!
      match ← getVal? f with
      | none =>
        go f (push (mkApp (mkConst ``EctxItem.appL) a) (fun h => mkApp2 (mkConst ``Expr.app) h a))
      | some vf =>
        if (← getVal? a).isSome then return .redex K e
        go a (push (mkApp (mkConst ``EctxItem.appR) vf) (fun h => mkApp2 (mkConst ``Expr.app) f h))
    | some ``Expr.call, 2 =>
      let fnName := args[0]!
      let some argList ← listLit? args[1]!
        | return .redex K e
      let mut before : Array LExpr := #[]
      let mut i := 0
      for a in argList do
        match ← getVal? a with
        | some va => before := before.push va
        | none =>
          let after := argList.extract (i + 1) argList.size
          let item := mkApp3 (mkConst ``EctxItem.callArg) fnName (mkValList before) (mkExprList after)
          let plug := fun h => mkApp2 (mkConst ``Expr.call) fnName
            (mkExprList (argList.extract 0 i ++ #[h] ++ after))
          return ← go a (push item plug)
        i := i + 1
      return .redex K e
    | some ``Expr.magic, 3 =>
      let op := args[0]!; let retTy := args[1]!
      let some argList ← listLit? args[2]!
        | return .redex K e
      let mut before : Array LExpr := #[]
      let mut i := 0
      for a in argList do
        match ← getVal? a with
        | some va => before := before.push va
        | none =>
          let after := argList.extract (i + 1) argList.size
          let item := mkApp4 (mkConst ``EctxItem.magicArg) op retTy (mkValList before) (mkExprList after)
          let plug := fun h => mkApp3 (mkConst ``Expr.magic) op retTy
            (mkExprList (argList.extract 0 i ++ #[h] ++ after))
          return ← go a (push item plug)
        i := i + 1
      return .redex K e
    | some ``Expr.loop, 3 =>
      let a := args[0]!
      if (← getVal? a).isSome then return .redex K e
      go a (push (mkApp2 (mkConst ``EctxItem.loopInit) args[1]! args[2]!)
        (fun h => mkApp3 (mkConst ``Expr.loop) h args[1]! args[2]!))
    | _, _ => return .redex K e

/-! ## 4. Syntactic Normalisation by `simp` -/

/-- Simp lemmas normalising substitutions, context plugging and list bookkeeping. -/
def substSimpUnfold : Array Name :=
  #[``Expr.subst, ``Expr.substList, ``Expr.substMany, ``EctxItem.valExprs, ``Ectx.fill,
    ``EctxItem.fillItem, ``LoopPost, ``LoopPostVal]

def substSimpLemmas : Array Name :=
  #[``List.foldl_cons, ``List.foldl_nil, ``List.map_cons, ``List.map_nil,
    ``List.zip_cons_cons, ``List.zip_nil_left, ``List.zip_nil_right,
    ``List.append_nil, ``List.nil_append, ``List.cons_append,
    ``beq_self_eq_true, ``Bool.false_eq_true, ``Bool.true_eq_false, ``eq_self_iff_true,
    ``if_true, ``if_false, ``ite_true, ``ite_false, ``bne_iff_ne, ``ne_eq, ``not_false_eq_true,
    ``not_true_eq_false]

/-- Simp lemmas evaluating primitive operations on literal values. -/
def valSimpUnfold : Array Name := #[``evalUnOp, ``evalBinOp]

def valSimpLemmas : Array Name :=
  #[``decide_eq_true_eq, ``decide_true, ``decide_false, ``Bool.not_true, ``Bool.not_false,
    ``eq_self_iff_true, ``Int.sub_self, ``Int.add_zero, ``Int.zero_add, ``Int.mul_one, ``Int.one_mul]

/-- Definitions unfolded when evaluating the simplifier `simplify` on closed expressions. -/
def simplifySimpUnfold : Array Name :=
  #[``simplifyFunDecl, ``betaStep, ``Expr.substSimple, ``Expr.substSimpleExpr,
    ``Expr.substSimpleExprList, ``Expr.canSubstSimpleExpr, ``Expr.canSubstSimpleExprList,
    ``Expr.isSimple, ``Expr.varCount, ``Expr.varCountList, ``Expr.redexWeight,
    ``Expr.redexWeightList, ``Val.redexWeight, ``Expr.isVarOf, ``Expr.closedIn, ``Expr.closedInList,
    ``Expr.hasVar, ``Expr.hasVarList]

/-- Unfolding lemmas of the simplifier `simplify` (and boolean / list bookkeeping). -/
def simplifySimpLemmas : Array Name :=
  #[``simplify_val, ``simplify_var, ``simplify_panic, ``simplify_ub, ``simplify_unop, ``simplify_binop,
    ``simplify_pair, ``simplify_fst, ``simplify_snd, ``simplify_inl, ``simplify_inr,
    ``simplify_matchSum, ``simplify_ite, ``simplify_letIn, ``simplify_lam, ``simplify_app,
    ``simplify_call, ``simplify_magic, ``simplify_loop, ``simplifyHead_eq,
    ``Bool.and_true, ``Bool.true_and, ``Bool.and_false, ``Bool.false_and, ``Bool.or_true,
    ``Bool.true_or, ``Bool.or_false, ``Bool.false_or,
    ``List.contains_cons, ``List.contains_nil, ``List.elem_cons, ``List.elem_nil,
    ``Nat.add_zero, ``Nat.zero_add]

def mkSimpCtx (unfold : Array Name) (lemmas : Array Name) (post : Bool := false)
    (maxSteps : Nat := Simp.defaultMaxSteps) : MetaM Simp.Context := do
  let mut thms : SimpTheorems := {}
  for n in unfold do
    if let some eqns ← getEqnsFor? n then
      for eqThm in eqns do
        thms ← thms.addConst eqThm (post := post)
    else
      thms ← thms.addDeclToUnfold n
  for n in lemmas do
    if (← getEnv).contains n then
      thms ← thms.addConst n (post := post)
  Simp.mkContext (config := { maxSteps }) (simpTheorems := #[thms])
    (congrTheorems := ← getSimpCongrTheorems)

/-- Run `simp` on a term with the given lemma sets and the default simprocs
    (`String.reduceBEq`, `reduceIte`, `Int.reduceAdd`, …), skipping closed closure values
    `Val.lam` (whose bodies are never modified by `Expr.subst` or `Ectx.fill`). -/
def simpWith (unfold lemmas : Array Name) (e : LExpr) : MetaM Simp.Result := do
  let ctx ← mkSimpCtx unfold lemmas
  let simprocs ← Simp.getSimprocs
  let base := Simp.mkDefaultMethodsCore #[simprocs]
  let methods : Simp.Methods := { base with
    pre := fun sub => do
      if sub.isAppOf ``Val.lam then
        return .done { expr := sub }
      base.pre sub
  }
  let (r, _) ← Simp.main e ctx (methods := methods)
  return r

/-- Normalise substitutions / `Ectx.fill` in a program expression; returns the new expression and a
    proof of `e = e'`. -/
def normalizeExpr (e : LExpr) : MetaM (LExpr × LExpr) := do
  if e.isAppOfArity ``Expr.subst 3 then
    let x := e.getArg! 0
    let v := e.getArg! 1
    let body := e.getArg! 2
    if body.isAppOfArity ``Expr.var 1 && body.appArg! == x then
      let res := mkApp (mkConst ``Expr.val) v
      let pf ← mkExpectedTypeHint (mkApp2 (mkConst ``subst_var_self) x v) (← mkEq e res)
      return (res, pf)
    if body.isAppOfArity ``Expr.loop 3 then
      let init := body.getArg! 0
      let x_acc := body.getArg! 1
      let e_body := body.getArg! 2
      if init.isAppOfArity ``Expr.var 1 && init.appArg! == x && x_acc == x then
        let res := mkApp3 (mkConst ``Expr.loop) (mkApp (mkConst ``Expr.val) v) x e_body
        let pf ← mkExpectedTypeHint (mkApp3 (mkConst ``subst_loop_self) x v e_body) (← mkEq e res)
        return (res, pf)
  let r ← simpWith substSimpUnfold (substSimpLemmas ++ valSimpLemmas) e
  let pf ← mkExpectedTypeHint (← r.getProof) (← mkEq e r.expr)
  return (r.expr, pf)

/-- Evaluate a primitive-operation application (`evalUnOp op v` / `evalBinOp op v₀ v₁`),
    returning `(v', proof : _ = some v')` if it reduces to `some v'`. -/
def evalPrim? (app : LExpr) : MetaM (Option (LExpr × LExpr)) := do
  let r ← simpWith valSimpUnfold (valSimpLemmas ++ substSimpLemmas) app
  let res := r.expr
  if res.isAppOfArity ``Option.some 2 then
    let pf ← mkExpectedTypeHint (← r.getProof) (← mkEq app res)
    return some (res.appArg!, pf)
  return none

/-- Evaluate the applications of the simplifier `simplify` in a (closed, `deepReduce`d) term `e`
    by `simp` with the unfolding lemmas `simplifySimp*`, used bottom-up (as post-lemmas, so that
    arguments are simplified before the enclosing `simplify`/`simplifyHead` is unfolded).
    Returns `(e', proof of e = e')`, or `none` when `e` contains no `simplify`. -/
def evalSimplify? (e : LExpr) : MetaM (Option (LExpr × LExpr)) := do
  unless (e.find? (·.isConstOf ``simplify)).isSome do return none
  let ctx ← mkSimpCtx simplifySimpUnfold
    (simplifySimpLemmas ++ substSimpLemmas ++ valSimpLemmas) (post := true) (maxSteps := 10000000)
  let (r, _) ← Simp.main e ctx (methods := Simp.mkDefaultMethodsCore #[← Simp.getSimprocs])
  let pf ← mkExpectedTypeHint (← r.getProof) (← mkEq e r.expr)
  return some (r.expr, pf)

/-! ## 5. Pure Head Steps -/

/-- A pure head step `e ↦ e'` together with `h : ∀ Ψ, wp E prog e Ψ = wp E prog e' Ψ`. -/
structure HeadStep where
  e' : LExpr
  h : LExpr

/-- Why the active redex cannot be reduced by a pure step. -/
inductive NoStep where
  | call (fnName : LExpr)
  | magic (op : LExpr)
  | loop
  | stuck (msg : MessageData)

/-- Compute the pure head step of the (head-normalised) redex `r`. -/
def headStep (wg : WpGoal) (r : LExpr) : MetaM (Except NoStep HeadStep) := do
  let fn := r.getAppFn
  let args := r.getAppArgs
  let mkVal (v : LExpr) : LExpr := mkApp (mkConst ``Expr.val) v
  match fn.constName?, args.size with
  | some ``Expr.lam, 2 =>
    let x := args[0]!; let body := args[1]!
    let h ← wg.mkStep ``wpWith_step_lam #[x, body]
    return .ok { e' := mkVal (mkApp2 (mkConst ``Val.lam) x body), h }
  | some ``Expr.unop, 2 =>
    let op := args[0]!
    let some v ← getVal? args[1]! | return .error (.stuck m!"unop argument is not a value")
    let some (v', hop) ← evalPrim? (mkApp2 (mkConst ``evalUnOp) op v)
      | return .error (.stuck m!"cannot evaluate `evalUnOp {op} {v}`")
    let h ← wg.mkStep ``wpWith_step_unop #[none, none, none, hop]
    return .ok { e' := mkVal v', h }
  | some ``Expr.binop, 3 =>
    let op := args[0]!
    let some v₀ ← getVal? args[1]! | return .error (.stuck m!"binop argument is not a value")
    let some v₁ ← getVal? args[2]! | return .error (.stuck m!"binop argument is not a value")
    let some (v', hop) ← evalPrim? (mkApp3 (mkConst ``evalBinOp) op v₀ v₁)
      | return .error (.stuck m!"cannot evaluate `evalBinOp {op} {v₀} {v₁}`")
    let h ← wg.mkStep ``wpWith_step_binop #[none, none, none, none, hop]
    return .ok { e' := mkVal v', h }
  | some ``Expr.pair, 2 =>
    let some v₀ ← getVal? args[0]! | return .error (.stuck m!"pair component is not a value")
    let some v₁ ← getVal? args[1]! | return .error (.stuck m!"pair component is not a value")
    let h ← wg.mkStep ``wpWith_step_pair #[v₀, v₁]
    return .ok { e' := mkVal (mkApp2 (mkConst ``Val.pair) v₀ v₁), h }
  | some ``Expr.fst, 1 =>
    let some v ← getVal? args[0]! | return .error (.stuck m!"fst argument is not a value")
    let v ← headNormVal v
    unless v.isAppOfArity ``Val.pair 2 do return .error (.stuck m!"fst of a non-pair value {v}")
    let h ← wg.mkStep ``wpWith_step_fst #[v.getArg! 0, v.getArg! 1]
    return .ok { e' := mkVal (v.getArg! 0), h }
  | some ``Expr.snd, 1 =>
    let some v ← getVal? args[0]! | return .error (.stuck m!"snd argument is not a value")
    let v ← headNormVal v
    unless v.isAppOfArity ``Val.pair 2 do return .error (.stuck m!"snd of a non-pair value {v}")
    let h ← wg.mkStep ``wpWith_step_snd #[v.getArg! 0, v.getArg! 1]
    return .ok { e' := mkVal (v.getArg! 1), h }
  | some ``Expr.inl, 1 =>
    let some v ← getVal? args[0]! | return .error (.stuck m!"inl argument is not a value")
    let h ← wg.mkStep ``wpWith_step_inl #[v]
    return .ok { e' := mkVal (mkApp (mkConst ``Val.inl) v), h }
  | some ``Expr.inr, 1 =>
    let some v ← getVal? args[0]! | return .error (.stuck m!"inr argument is not a value")
    let h ← wg.mkStep ``wpWith_step_inr #[v]
    return .ok { e' := mkVal (mkApp (mkConst ``Val.inr) v), h }
  | some ``Expr.matchSum, 5 =>
    let some v ← getVal? args[0]! | return .error (.stuck m!"match scrutinee is not a value")
    let v ← headNormVal v
    let x₀ := args[1]!; let e₀ := args[2]!; let x₁ := args[3]!; let e₁ := args[4]!
    if v.isAppOfArity ``Val.inl 1 then
      let h ← wg.mkStep ``wpWith_step_matchSum_inl #[v.appArg!, x₀, e₀, x₁, e₁]
      return .ok { e' := mkApp3 (mkConst ``Expr.subst) x₀ v.appArg! e₀, h }
    else if v.isAppOfArity ``Val.inr 1 then
      let h ← wg.mkStep ``wpWith_step_matchSum_inr #[v.appArg!, x₀, e₀, x₁, e₁]
      return .ok { e' := mkApp3 (mkConst ``Expr.subst) x₁ v.appArg! e₁, h }
    else return .error (.stuck m!"match scrutinee is not a sum value: {v}")
  | some ``Expr.ite, 3 =>
    let some v ← getVal? args[0]! | return .error (.stuck m!"if-condition is not a value")
    let v ← headNormVal v
    unless v.isAppOfArity ``Val.lit 1 do return .error (.stuck m!"if-condition is not a boolean: {v}")
    let l ← whnfR v.appArg!
    unless l.isAppOfArity ``Lit.bool 1 do return .error (.stuck m!"if-condition is not a boolean: {v}")
    let b := l.appArg!
    -- normalise the boolean (e.g. `decide (1 = 1)` ↦ `true`)
    let rb ← simpWith valSimpUnfold (valSimpLemmas ++ substSimpLemmas) b
    let b' := rb.expr
    let et := args[1]!; let ee := args[2]!
    if b'.isConstOf ``Bool.true then
      let hb ← mkExpectedTypeHint (← rb.getProof) (← mkEq b (mkConst ``Bool.true))
      let h ← wg.mkStep ``wpWith_step_ite_true #[none, hb, et, ee]
      return .ok { e' := et, h }
    else if b'.isConstOf ``Bool.false then
      let hb ← mkExpectedTypeHint (← rb.getProof) (← mkEq b (mkConst ``Bool.false))
      let h ← wg.mkStep ``wpWith_step_ite_false #[none, hb, et, ee]
      return .ok { e' := ee, h }
    else return .error (.stuck m!"if-condition `{b}` is not a boolean literal (case split on it first)")
  | some ``Expr.letIn, 3 =>
    let x := args[0]!; let e₂ := args[2]!
    let some v ← getVal? args[1]! | return .error (.stuck m!"let-bound expression is not a value")
    let h ← wg.mkStep ``wpWith_step_letIn #[x, v, e₂]
    return .ok { e' := mkApp3 (mkConst ``Expr.subst) x v e₂, h }
  | some ``Expr.app, 2 =>
    let some vf ← getVal? args[0]! | return .error (.stuck m!"applied function is not a value")
    let some va ← getVal? args[1]! | return .error (.stuck m!"function argument is not a value")
    let vf ← headNormVal vf
    unless vf.isAppOfArity ``Val.lam 2 do return .error (.stuck m!"applying a non-lambda value {vf}")
    let x := vf.getArg! 0; let body := vf.getArg! 1
    let h ← wg.mkStep ``wpWith_step_app #[x, body, va]
    return .ok { e' := mkApp3 (mkConst ``Expr.subst) x va body, h }
  | some ``Expr.call, 2 => return .error (.call args[0]!)
  | some ``Expr.magic, 3 => return .error (.magic args[0]!)
  | some ``Expr.loop, 3 => return .error .loop
  | some ``Expr.var, 1 => return .error (.stuck m!"free variable {args[0]!}: the program is stuck")
  | some ``Expr.panic, 0 => return .error (.stuck m!"panic")
  | some ``Expr.ub, 0 => return .error (.stuck m!"ub")
  | _, _ => return .error (.stuck m!"unrecognised expression {r}")

/-- Rewrite the goal `wpWith MSpecs E prog (K[e]) Φ` into `wpWith MSpecs E prog (K[e'']) Φ` given a
    head step `e ↦ e'` with `e'` normalising to `e''`. -/
def WpGoal.applyStep (wg : WpGoal) (K : Frames) (step : HeadStep) : TacticM Unit := do
  let (e'', hnorm) ← normalizeExpr step.e'
  let Klist := framesToEctx K
  let eq ← wg.mkStep ``wpWith_pure_step #[Klist, none, none, none, step.h, hnorm, wg.Φ]
  let newE := plugFrames K e''
  let newConcl := wg.mkWp newE
  let eq ← mkExpectedTypeHint eq (← mkEq wg.concl newConcl)
  let g' ← wg.replaceConcl newConcl eq
  replaceMainGoal [g']

/-- Perform one pure step; returns `false` (without failing) if the active redex cannot be reduced
    purely because it is a value, a call, a magic primitive, or a loop; throws on genuinely stuck programs. -/
def wpPureCore (wg : WpGoal) (tacName : String) : TacticM Bool := wg.mvar.withContext do
  match ← decompose wg.e with
  | .value _ => return false
  | .redex K r =>
    if r.isConstOf ``Expr.panic then
      if K.isEmpty then return false
      -- bubble the panic to the root
      let eq ← wg.mkStep ``wpWith_step_panic_ctx #[framesToEctx K, wg.Φ]
      let newConcl := wg.mkWp (mkConst ``Expr.panic)
      let eq ← mkExpectedTypeHint eq (← mkEq wg.concl newConcl)
      let g' ← wg.replaceConcl newConcl eq
      replaceMainGoal [g']
      return true
    match ← headStep wg r with
    | .ok step => wg.applyStep K step; return true
    | .error (.call _) => return false
    | .error (.magic _) => return false
    | .error .loop => return false
    | .error (.stuck msg) => throwError "{tacName}: cannot reduce the active redex{indentExpr r}\n{msg}"

/-! ## 6. `wp_val` -/

/-- Reduce `bindVal Φ f (.val v)` to `f v` and `bindVal Φ f .panic` to `Φ .panic` (iteratively). -/
partial def reduceBindVal (e : LExpr) : MetaM LExpr := do
  let e := e.headBeta
  if e.isAppOfArity ``bindVal 4 then
    let r ← whnfR (e.getArg! 3)
    if r.isAppOfArity ``RtVal.val 1 then
      return ← reduceBindVal (mkApp (e.getArg! 2) r.appArg!).headBeta
    else if r.isConstOf ``RtVal.panic then
      return ← reduceBindVal (mkApp (e.getArg! 1) r).headBeta
  return e

/-- Check whether a reduced postcondition body is syntactically pure (`⌜φ⌝` or `loopPost`). -/
def isPurePost (post : LExpr) : Bool :=
  let p := post.consumeMData
  p.isAppOfArity ``_root_.Iris.BI.BIBase.pure 3 || p.isAppOf ``loopPost

/-- Turn `wpWith MSpecs E prog (.val v) Φ` (or `.lam` / `.panic`) into `some false` when collapsing directly
    to `wpWith MSpecs E prog e' Φ'` (via `fupd_wpWith` when exiting `wp_bind`), `some isPure` when
    rewriting to `iprop(|={E}=> post)`, and `none` if `wg.e` is not a value/panic. -/
def wpValCore (wg : WpGoal) : TacticM (Option Bool) := wg.mvar.withContext do
  let e ← headNorm wg.e
  let fn := e.getAppFn
  let args := e.getAppArgs
  let (eq, r) ←
    match fn.constName?, args.size with
    | some ``Expr.val, 1 =>
      pure (← wg.mkStep ``wpWith_val #[args[0]!, wg.Φ], mkApp (mkConst ``RtVal.val) args[0]!)
    | some ``Expr.lam, 2 =>
      pure (← wg.mkStep ``wpWith_lam #[args[0]!, args[1]!, wg.Φ],
        mkApp (mkConst ``RtVal.val) (mkApp2 (mkConst ``Val.lam) args[0]! args[1]!))
    | some ``Expr.panic, 0 =>
      pure (← wg.mkStep ``wpWith_panic #[wg.Φ], mkConst ``RtVal.panic)
    | _, _ => return none
  let post ← reduceBindVal (mkApp wg.Φ r).headBeta
  let eqTy ← instantiateMVars (← inferType eq)
  let fupdHead := eqTy.appArg!.appFn!
  let fupdPost := mkApp fupdHead post
  let postC := post.consumeMData
  let postW ← if postC.isAppOfArity ``wpWith 8 then pure postC else whnfR postC
  if postW.isAppOfArity ``wpWith 8 then
    let pArgs := postW.getAppArgs
    if ← withReducible (isDefEq pArgs[1]! wg.GF <&&> isDefEq pArgs[3]! wg.MSpecs <&&> isDefEq pArgs[4]! wg.E) then
      let eq₁ ← mkExpectedTypeHint eq (← mkEq wg.concl fupdPost)
      let hAbs ← mkAppOptM ``fupd_wpWith
        #[some pArgs[0]!, some pArgs[1]!, some pArgs[2]!, some pArgs[3]!,
          some pArgs[4]!, some pArgs[5]!, some pArgs[6]!, some pArgs[7]!]
      let eq₂ ← mkExpectedTypeHint hAbs (← mkEq fupdPost post)
      let g' ← wg.replaceConcl post (← mkEqTrans eq₁ eq₂)
      replaceMainGoal [g']
      return some false
  let eq ← mkExpectedTypeHint eq (← mkEq wg.concl fupdPost)
  let g' ← wg.replaceConcl fupdPost eq
  replaceMainGoal [g']
  return some (isPurePost post)

/-- After `wp_val`, atomically discharge `|={E}=> ⌜φ⌝` when `done | rfl | trivial | decide`
    closes `φ`, leaving `|={E}=> post` untouched when spatial/ghost obligations remain so
    `imod` + `imodintro` work. Never unifies non-pure `IProp GF` goals against `⌜?φ⌝`. -/
def wpValFinish (tryPure : Bool) : TacticM Unit := do
  unless tryPure do return
  let g ← getMainGoal
  let isPM ← g.withContext do
    let tgt := (← instantiateMVars (← g.getType)).consumeMData
    return tgt.getAppFn.isConstOf ``_root_.Iris.ProofMode.Entails'
  if isPM then
    evalTactic (← `(tactic|
      try (imodintro;
           iintro !%;
           try simp only [LoopPost, LoopPostVal, loopPost];
           first | done | rfl | trivial | decide)))
  else
    evalTactic (← `(tactic|
      try (refine (_root_.Iris.BI.pure_intro ?_).trans _root_.Iris.fupd_intro;
           try simp only [LoopPost, LoopPostVal, loopPost];
           first | done | rfl | trivial | decide)))

scoped elab "wp_val" : tactic => do
  let wg ← getWpGoal "wp_val"
  let some tryPure ← wpValCore wg
    | throwError "wp_val: the expression is not a value:{indentExpr wg.e}"
  wpValFinish tryPure

/-! ## 7. `wp_pure`, `wp_pures`, `wp_simp` -/

scoped elab "wp_pure" : tactic => do
  let wg ← getWpGoal "wp_pure"
  unless ← wpPureCore wg "wp_pure" do
    throwError "wp_pure: no pure reduction step applies to{indentExpr wg.e}"

/-- Normalise the program expression of the goal (substitutions, `Ectx.fill`, …) without stepping. -/
def wpSimpCore (wg : WpGoal) : TacticM Bool := wg.mvar.withContext do
  let (e', h) ← normalizeExpr wg.e
  if e' == wg.e then return false
  let newConcl := wg.mkWp e'
  let motive ← withLocalDeclD `X (mkConst ``Expr) fun X => mkLambdaFVars #[X] (wg.mkWp X)
  let eq ← mkCongrArg motive h
  let eq ← mkExpectedTypeHint eq (← mkEq wg.concl newConcl)
  let g' ← wg.replaceConcl newConcl eq
  replaceMainGoal [g']
  return true

scoped elab "wp_simp" : tactic => do
  let wg ← getWpGoal "wp_simp"
  discard <| wpSimpCore wg

/-- Maximal number of pure steps performed by `wp_pures`. -/
def maxPureSteps : Nat := 10000

scoped elab "wp_pures" : tactic => do
  let wg₀ ← getWpGoal "wp_pures"
  discard <| wpSimpCore wg₀
  let mut progress := false
  let mut n := 0
  let mut stuck? : Option Exception := none
  while n < maxPureSteps do
    let wg ← getWpGoal "wp_pures"
    match ← (try (pure (.ok (← wpPureCore wg "wp_pures"))) catch ex => pure (.error ex) :
        TacticM (Except Exception Bool)) with
    | .ok true =>
      progress := true
      n := n + 1
    | .ok false => break
    | .error ex => stuck? := some ex; break
  let wg ← getWpGoal "wp_pures"
  if let some tryPure ← wpValCore wg then
    wpValFinish tryPure
    progress := true
  unless progress do
    if let some ex := stuck? then throw ex
    throwError "wp_pures: no pure reduction step applies to{indentExpr wg.e}"

/-! ## 8. `wp_bind` -/

/-- Rewrite `wp E prog (K[e]) Φ` into `wp E prog e (bindVal Φ fun v => wp E prog (K[.val v]) Φ)`. -/
def WpGoal.bindAt (wg : WpGoal) (K : Frames) (redex : LExpr) : TacticM Unit := do
  if K.isEmpty then throwError "wp_bind: the expression is already the active redex"
  let Klist := framesToEctx K
  let eq ← wg.mkStep ``wpWith_bind_eq #[Klist, redex, wg.Φ]
  let Φ' ← withLocalDeclD `v (mkConst ``Val) fun v =>
    mkLambdaFVars #[v] (wg.mkWp (plugFrames K (mkApp (mkConst ``Expr.val) v)))
  let bindPost ← mkAppOptM ``bindVal #[none, some wg.Φ, some Φ']
  let newConcl := wg.mkWp redex bindPost
  let eq ← mkExpectedTypeHint eq (← mkEq wg.concl newConcl)
  let g' ← wg.replaceConcl newConcl eq
  replaceMainGoal [g']

/-- Find the outermost position on the active evaluation path of `e` whose sub-expression
    satisfies `pred` (tested at the root first, then at every context position towards the redex). -/
def findOnPath (e : LExpr) (pred : LExpr → MetaM Bool) : MetaM (Option (Frames × LExpr)) := do
  if ← pred e then return some (#[], e)
  match ← decompose e with
  | .value _ => return none
  | .redex K' r =>
    for i in [1:K'.size+1] do
      let prefixK := K'.extract 0 i
      let sub := plugFrames (K'.extract i K'.size) r
      if ← pred sub then return some (prefixK, sub)
    return none

scoped syntax (name := wpBind) "wp_bind" (ppSpace colGt term)? : tactic

elab_rules : tactic
  | `(tactic| wp_bind) => do
    let wg ← getWpGoal "wp_bind"
    wg.mvar.withContext do
      match ← decompose wg.e with
      | .value _ => throwError "wp_bind: the expression is a value"
      | .redex K r => wg.bindAt K r
  | `(tactic| wp_bind $pat:term) => do
    let wg ← getWpGoal "wp_bind"
    wg.mvar.withContext do
      let pat ← Tactic.elabTerm pat (some (mkConst ``Expr))
      let some (K, r) ← findOnPath wg.e (fun sub => withReducible (isDefEq sub pat))
        | throwError "wp_bind: no sub-expression on the active evaluation path matches{indentExpr pat}"
      wg.bindAt K r

/-! ## 9. `wp_call` and `wp_loop` -/

/-- Locate `prog.findFun? fn = some fd` for the call being unfolded. Returns `(fd, hfind)`. -/
def findFunDecl (wg : WpGoal) (fnName : LExpr) (hyp? : Option LExpr) : TacticM (LExpr × LExpr) :=
  wg.mvar.withContext do
    let lookup := mkApp2 (mkConst ``Prog.findFun?) wg.prog fnName
    let mkTy (fd : LExpr) : MetaM LExpr := do
      mkEq lookup (mkApp2 (mkConst ``Option.some [.zero]) (mkConst ``FunDecl) fd)
    -- (a) explicit hypothesis
    if let some h := hyp? then
      let ty ← whnfR (← instantiateMVars (← inferType h))
      let fd ← mkFreshExprMVar (mkConst ``FunDecl)
      unless ← isDefEq ty (← mkTy fd) do
        throwError "wp_call: the hypothesis has type{indentExpr ty}\nbut `{lookup} = some ?fd` was expected"
      return (← instantiateMVars fd, h)
    -- (b) local context
    for decl in ← getLCtx do
      if decl.isImplementationDetail then continue
      let ty ← instantiateMVars decl.type
      if ty.isAppOf ``Eq then
        let fd ← mkFreshExprMVar (mkConst ``FunDecl)
        if ← withReducible (isDefEq ty (← mkTy fd)) then
          return (← instantiateMVars fd, decl.toExpr)
    -- (c) definitional unfolding (`whnfD` + `deepReduce` + `evalSimplify?`)
    let withDepth {α} (x : MetaM α) : MetaM α :=
      withTheReader Core.Context (fun ctx => { ctx with maxRecDepth := max ctx.maxRecDepth 100000 }) x
    let r ← withDepth (whnfD lookup)
    if r.isAppOfArity ``Option.some 2 then
      let fd ← withDepth (deepReduce r.appArg!)
      let someC := mkApp (mkConst ``Option.some [.zero]) (mkConst ``FunDecl)
      let pf ← mkExpectedTypeHint (← mkEqRefl (mkApp someC fd)) (← mkTy fd)
      match ← withDepth (evalSimplify? fd) with
      | some (fd', hfd) =>
        let pf ← mkEqTrans pf (← mkCongrArg someC hfd)
        return (fd', ← mkExpectedTypeHint pf (← mkTy fd'))
      | none => return (fd, pf)
    throwError "wp_call: cannot determine `{lookup}`; provide a hypothesis `h : {lookup} = some fd` via `wp_call h`"

/-- Unfold the active call. -/
def wpCallCore (wg : WpGoal) (hyp? : Option LExpr) : TacticM Unit := wg.mvar.withContext do
  let (K, r) ← match ← decompose wg.e with
    | .value _ => throwError "wp_call: the expression is a value"
    | .redex K r => pure (K, r)
  unless r.isAppOfArity ``Expr.call 2 do
    throwError "wp_call: the active redex is not a function call (use `wp_pures` first):{indentExpr r}"
  let fnName := r.getArg! 0
  let some argList ← listLit? (r.getArg! 1)
    | throwError "wp_call: the argument list is not a syntactic list:{indentExpr (r.getArg! 1)}"
  let mut vs : Array LExpr := #[]
  for a in argList do
    let some v ← getVal? a
      | throwError "wp_call: call argument is not a value (use `wp_pures` first):{indentExpr a}"
    vs := vs.push v
  let vsList := mkValList vs
  let (fd, hfind) ← findFunDecl wg fnName hyp?
  -- arity side condition `fd.params.length = vs.length`
  let params := mkApp (mkConst ``FunDecl.params) fd
  let lenL ← mkAppM ``List.length #[params]
  let lenR ← mkAppM ``List.length #[vsList]
  let mut sideGoals : Array MVarId := #[]
  let hlen ← if ← isDefEq lenL lenR then
      mkExpectedTypeHint (← mkEqRefl lenR) (← mkEq lenL lenR)
    else
      let m ← mkFreshExprSyntheticOpaqueMVar (← mkEq lenL lenR) (tag := `hlen)
      sideGoals := sideGoals.push m.mvarId!
      pure m
  let h ← wg.mkStep ``wpWith_step_call #[none, none, none, hfind, hlen]
  -- the unfolded body `fd.body.substMany ((fd.params.map Prod.fst).zip vs)`
  let fst ← mkAppOptM ``Prod.fst #[some (mkConst ``Var), some (mkConst ``Ty)]
  let names ← mkAppM ``List.map #[fst, params]
  let zipped ← mkAppM ``List.zip #[names, vsList]
  let body' ← mkAppM ``Expr.substMany #[mkApp (mkConst ``FunDecl.body) fd, zipped]
  wg.applyStep K { e' := body', h }
  unless sideGoals.isEmpty do
    replaceMainGoal ((← getGoals) ++ sideGoals.toList)

scoped syntax (name := wpCall) "wp_call" (ppSpace colGt term)? : tactic

elab_rules : tactic
  | `(tactic| wp_call) => do
    let wg ← getWpGoal "wp_call"
    wpCallCore wg none
  | `(tactic| wp_call $h:term) => do
    let wg ← getWpGoal "wp_call"
    let h ← wg.mvar.withContext <| Tactic.elabTerm h none
    wpCallCore wg (some h)

/-- Unroll the active loop `loop (.val v_init) x_acc e_body` once inside any evaluation context. -/
def wpLoopCore (wg : WpGoal) : TacticM Unit := wg.mvar.withContext do
  let (K, r) ← match ← decompose wg.e with
    | .value _ => throwError "wp_loop: the expression is a value"
    | .redex K r => pure (K, r)
  unless r.isAppOfArity ``Expr.loop 3 do
    throwError "wp_loop: the active redex is not a loop (use `wp_pures` first):{indentExpr r}"
  let some v_init ← getVal? (r.getArg! 0)
    | throwError "wp_loop: loop initialiser is not a value (use `wp_pures` first):{indentExpr (r.getArg! 0)}"
  let x_acc := r.getArg! 1
  let e_body := r.getArg! 2
  let bodySub := mkApp3 (mkConst ``Expr.subst) x_acc v_init e_body
  let (e_body', hsub) ← normalizeExpr bodySub
  let h ← wg.mkStep ``wpWith_step_loop #[v_init, x_acc, e_body, e_body', hsub]
  let varAcc := mkApp (mkConst ``Expr.var) x_acc
  let loopCont := mkApp3 (mkConst ``Expr.loop) varAcc x_acc e_body
  let e'' := mkApp5 (mkConst ``Expr.matchSum) e_body' x_acc loopCont x_acc varAcc
  let Klist := framesToEctx K
  let eq ← wg.mkStep ``wpWith_ctx_congr #[Klist, none, none, h, wg.Φ]
  let newE := plugFrames K e''
  let newConcl := wg.mkWp newE
  let eq ← mkExpectedTypeHint eq (← mkEq wg.concl newConcl)
  let g' ← wg.replaceConcl newConcl eq
  replaceMainGoal [g']

scoped elab "wp_loop" : tactic => do
  let wg ← getWpGoal "wp_loop"
  wpLoopCore wg

/-! ## 10. `wp_apply` / `wp_let` -/

/-- Instantiate the theorem `declName` with fresh metavariables for all its arguments; returns the
    applied term, the argument metavariables with their binder names, and the conclusion. -/
def instantiateLemma (declName : Name) : MetaM (LExpr × Array (Name × LExpr × BinderInfo) × LExpr) := do
  let f ← mkConstWithFreshMVarLevels declName
  let ty ← inferType f
  let (mvars, bis, concl) ← forallMetaTelescope ty
  let mut names : Array Name := #[]
  let mut t := ty
  for _ in [:mvars.size] do
    names := names.push t.bindingName!
    t := t.bindingBody!
  let infos := (names.zip (mvars.zip bis)).map fun (n, m, b) => (n, m, b)
  return (mkAppN f mvars, infos, concl)

def lookupArg (infos : Array (Name × LExpr × BinderInfo)) (n : Name) : MetaM LExpr := do
  match infos.find? (·.1 == n) with
  | some (_, m, _) => return m
  | none => throwError "internal error: lemma has no argument named `{n}`"

/-- Synthesize all still-unassigned instance-implicit arguments. -/
def synthInstArgs (infos : Array (Name × LExpr × BinderInfo)) : MetaM Unit := do
  for (_, m, bi) in infos do
    if bi.isInstImplicit && !(← m.mvarId!.isAssigned) then
      let ty ← instantiateMVars (← inferType m)
      let inst ← synthInstance ty
      unless ← isDefEq m inst do
        throwError "failed to synthesize instance {ty}"

/-- The shape of a specification's postcondition. -/
inductive SpecShape where
  /-- `fun r => ⌜r = .val v⌝` -/
  | eqVal (v : LExpr)
  /-- `fun r => ⌜φ r⌝` -/
  | pure (φ : LExpr)
  /-- anything else -/
  | general

def specShape (Ψ : LExpr) : MetaM SpecShape := do
  let Ψ ← instantiateMVars Ψ
  match Ψ with
  | .lam n ty body bi =>
    let body := body.consumeMData
    if body.isAppOfArity ``_root_.Iris.BI.BIBase.pure 3 then
      let p := body.appArg!
      -- `r = .val v` with `r` the bound variable
      if p.isAppOfArity ``Eq 3 && p.getArg! 1 == .bvar 0 && !(p.getArg! 2).hasLooseBVars then
        let rhs ← whnfR (p.getArg! 2)
        if rhs.isAppOfArity ``RtVal.val 1 then return .eqVal rhs.appArg!
      return .pure (.lam n ty p bi)
    return .general
  | _ => return .general

section SpecLift
open _root_.Iris _root_.Iris.BI _root_.Iris.Std

theorem panic_elim_pure {PROP : Type u} [BI PROP] {Q : PROP} {φ : Prop}
    (h : ¬ φ) : iprop(⌜φ⌝) ⊢ Q :=
  pure_elim' fun hφ => (h hφ).elim

theorem panic_sep_l {PROP : Type u} [BI PROP] {P₁ P₂ Q : PROP}
    (h : P₁ ⊢ iprop(P₂ -∗ Q)) : iprop(P₁ ∗ P₂) ⊢ Q :=
  (sep_mono_left h).trans wand_elim_left

theorem panic_sep_r {PROP : Type u} [BI PROP] {P₁ P₂ Q : PROP}
    (h : P₂ ⊢ iprop(P₁ -∗ Q)) : iprop(P₁ ∗ P₂) ⊢ Q :=
  (sep_mono_right h).trans wand_elim_right

theorem panic_elim_exists {PROP : Type u} [BI PROP] {α : Sort v} {Φ : α → PROP} {Q : PROP}
    (h : ∀ x, Φ x ⊢ Q) : iprop(∃ x, Φ x) ⊢ Q :=
  exists_elim h

theorem wp_spec_to_wpWith {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF]
    {MSpecs : MagicSpecs GF} {E : CoPset} {prog : Prog} {e : Expr} {Ψ : Post GF}
    (h : ⊢ wp E prog e Ψ) : ⊢ wpWith MSpecs E prog e Ψ :=
  h.trans wp_to_wpWith

end SpecLift

/-- Run `stx` atomically on `g`, succeeding iff `g` is closed with zero logged errors and no recovery `sorry`. -/
def trySolveGoal (g : MVarId) (stx : TSyntax `tactic) : TacticM Bool := do
  let saved ← saveState
  let initMsgs := (← getThe Core.State).messages
  modifyThe Core.State fun s => { s with messages := {} }
  try
    let gs ← withoutRecover <| evalTacticAt stx g
    let newMsgs := (← getThe Core.State).messages
    if gs.isEmpty && !newMsgs.hasErrors then
      modifyThe Core.State fun s => { s with messages := initMsgs ++ newMsgs }
      return true
    saved.restore
    modifyThe Core.State fun s => { s with messages := initMsgs }
    return false
  catch _ =>
    saved.restore
    modifyThe Core.State fun s => { s with messages := initMsgs }
    return false

/-- Try to discharge a pure negated panic goal `¬ φ .panic`. -/
def tryClosePureNeg (g : MVarId) : TacticM Bool := do
  let candidates : Array (TSyntax `tactic) := #[
    ← `(tactic| nofun),
    ← `(tactic| (intro h; cases h)),
    ← `(tactic| (intro h; simp [RtVal.int, RtVal.bool, RtVal.unit, RtVal.lit] at h)),
    ← `(tactic| simp [RtVal.int, RtVal.bool, RtVal.unit, RtVal.lit]),
    ← `(tactic| decide)
  ]
  for tac in candidates do
    if ← trySolveGoal g tac then return true
  return false

/-- Try to discharge an entailment panic side-goal `Ψ .panic ⊢ |={E}=> Φ .panic` (supporting `False`,
    `fupd_intro`, `.rfl`, and contradicted pure propositions under arbitrary `∃` and `∗`, while
    guarding `IProp GF` equality checks with `withReducible` so `OFunctor.Fix` is never unfolded). -/
partial def tryClosePanicEntails (fuel : Nat) (g : MVarId) : TacticM Bool := g.withContext do
  let saved₀ ← saveState
  let tgt ← Core.betaReduce (← instantiateMVars (← g.getType))
  let g ← try g.replaceTargetDefEq tgt catch _ => saved₀.restore; return false
  let tgtC := tgt.consumeMData
  unless tgtC.isAppOfArity ``_root_.Iris.BI.BIBase.Entails 4 do
    saved₀.restore; return false
  let lhs := (tgtC.getArg! 2).consumeMData
  let rhs := (tgtC.getArg! 3).consumeMData
  if rhs.isAppOfArity ``_root_.Iris.FUpd.fupd 5 then
    if ← withReducible (isDefEq lhs (rhs.getArg! 4)) then
      if ← trySolveGoal g (← `(tactic| exact _root_.Iris.fupd_intro)) then return true
  if ← withReducible (isDefEq lhs rhs) then
    if ← trySolveGoal g (← `(tactic| exact .rfl)) then return true
  if lhs.isAppOfArity ``_root_.Iris.BI.BIBase.pure 3 then
    let saved ← saveState
    try
      let [g'] ← g.apply (← mkConstWithFreshMVarLevels ``panic_elim_pure) | saved.restore
      if ← tryClosePureNeg g' then return true
      saved.restore
    catch _ => saved.restore
  if fuel > 0 then
    if lhs.isAppOf ``_root_.Iris.BI.BIBase.«exists» then
      let saved ← saveState
      try
        let [g'] ← g.apply (← mkConstWithFreshMVarLevels ``panic_elim_exists) | saved.restore
        let (_, g'') ← g'.intro1P
        if ← tryClosePanicEntails (fuel - 1) g'' then return true
        saved.restore
      catch _ => saved.restore
    if lhs.isAppOfArity ``_root_.Iris.BI.BIBase.sep 4 then
      for lem in #[``panic_sep_r, ``panic_sep_l] do
        let saved ← saveState
        try
          let [g'] ← g.apply (← mkConstWithFreshMVarLevels lem) | saved.restore
          if ← tryClosePanicEntails (fuel - 1) g' then return true
          saved.restore
        catch _ => saved.restore
  saved₀.restore
  return false

/-- Try to close a side goal `¬ φ .panic` or `Ψ .panic ⊢ |={E}=> Φ .panic`. -/
def tryCloseSide (g : MVarId) : TacticM (Option MVarId) := g.withContext do
  let tgt ← Core.betaReduce (← instantiateMVars (← g.getType))
  if tgt.consumeMData.isAppOfArity ``_root_.Iris.BI.BIBase.Entails 4 then
    if ← tryClosePanicEntails 16 g then return none else return some g
  else
    if ← tryClosePureNeg g then return none else return some g

/-- Try to close a mask inclusion goal `E_spec ⊆ wg.E` (`∅ ⊆ E`, `E ⊆ ⊤`, `E ⊆ E`, or local hyp). -/
def tryCloseMaskSubset (g : MVarId) : TacticM Bool := do
  let candidates : Array (TSyntax `tactic) := #[
    ← `(tactic| exact _root_.Iris.Std.LawfulSet.empty_subset),
    ← `(tactic| exact _root_.CoPset.subseteq_top),
    ← `(tactic| exact _root_.Iris.Std.LawfulSet.subset_refl),
    ← `(tactic| assumption),
    ← `(tactic| simp [_root_.Iris.Std.LawfulSet.empty_subset, _root_.CoPset.subseteq_top])
  ]
  for tac in candidates do
    if ← trySolveGoal g tac then return true
  return false

/-- After applying a chaining lemma, bring a continuation goal `… → P ⊢ wp E prog e Φ` into the
    original Iris goal shape (introducing bound variables / hypotheses, restoring the wrapper)
    and normalise `e`. -/
def finishContGoal (wg : WpGoal) (g : MVarId) (introNames : List Name) : TacticM MVarId := do
  let mut g := g
  for n in introNames do
    let (_, g') ← g.intro n
    g := g'
  g.withContext do
    let tgt ← instantiateMVars (← g.getType)
    let some (_, concl) := getConclusion? tgt
      | throwError "internal error: unexpected continuation goal{indentExpr tgt}"
    let g' ← g.replaceTargetDefEq (wg.wrap concl)
    let gs ← try evalTacticAt (← `(tactic| wp_simp)) g' catch _ => pure [g']
    match gs with
    | [g''] => return g''
    | _ => return g'

/-- Elaborate a specification term and expose `⊢ wpWith wg.MSpecs wg.E wg.prog e Ψ`
    (lifting magic-free `wp` specifications to `wg.MSpecs` via `wp_spec_to_wpWith` and lifting
    smaller masks `E_spec ⊆ wg.E`, such as `∅ ⊆ wg.E` or `E_spec ⊆ ⊤`, via `wpWith_spec_mask_mono`);
    returns `(hspec, mvars, e, Ψ)`. -/
def elabSpec (wg : WpGoal) (stx : Syntax) : TacticM (LExpr × Array LExpr × LExpr × LExpr) :=
  wg.mvar.withContext do
    let h ← Term.elabTerm stx none
    let h ← instantiateMVars h
    let ty ← instantiateMVars (← inferType h)
    -- NB: non-reducing telescope: reducing would unfold `⊢ P` through the concrete `BI` instance
    let (mvars, _, body) ← forallMetaTelescope ty
    let body ← instantiateMVars body
    let some (_, concl) := getConclusion? body
      | throwError "wp_apply: the specification does not have the form `⊢ wpWith MSpecs E prog e Ψ`:{indentExpr ty}"
    let concl := concl.consumeMData
    let conclW ← if concl.isAppOfArity ``wpWith 8 then pure concl else whnfR concl
    unless conclW.isAppOfArity ``wpWith 8 do
      throwError "wp_apply: the specification does not have the form `⊢ wpWith MSpecs E prog e Ψ`:{indentExpr ty}"
    unless ← isDefEq (conclW.getArg! 1) wg.GF do
      throwError "wp_apply: the specification uses ghost functors{indentExpr (conclW.getArg! 1)}\nbut the goal uses{indentExpr wg.GF}"
    unless ← isDefEq (conclW.getArg! 0) wg.hlc do
      throwError "wp_apply: the specification uses `HasLC`{indentExpr (conclW.getArg! 0)}\nbut the goal uses{indentExpr wg.hlc}"
    discard <| isDefEq (conclW.getArg! 2) wg.instInv
    unless ← isDefEq (conclW.getArg! 5) wg.prog do
      throwError "wp_apply: the specification is about program{indentExpr (conclW.getArg! 5)}\nbut the goal is about{indentExpr wg.prog}"
    let specMSpecs ← instantiateMVars (conclW.getArg! 3)
    let mut specTerm := mkAppN h mvars
    let mut needsSpecLift := false
    if !(← isDefEq specMSpecs wg.MSpecs) then
      let emptyMSpecs ← mkAppOptM ``MagicSpecs.empty #[some wg.hlc, some wg.GF, some wg.instInv]
      unless ← isDefEq specMSpecs emptyMSpecs do
        throwError "wp_apply: the specification uses MagicSpecs{indentExpr specMSpecs}\nbut the goal uses{indentExpr wg.MSpecs}"
      needsSpecLift := true
    let specE ← instantiateMVars (conclW.getArg! 4)
    let sameMask ← isDefEq specE wg.E
    Term.synthesizeSyntheticMVarsNoPostponing
    let h ← instantiateMVars h
    specTerm := mkAppN h mvars
    let specE ← instantiateMVars (conclW.getArg! 4)
    let e₁ ← instantiateMVars (conclW.getArg! 6)
    let Ψ ← instantiateMVars (conclW.getArg! 7)
    if needsSpecLift then
      specTerm ← mkAppOptM ``wp_spec_to_wpWith
        #[some wg.hlc, some wg.GF, some wg.instInv, some wg.MSpecs,
          some specE, some wg.prog, some e₁, some Ψ, some specTerm]
    if sameMask then
      return (specTerm, mvars, e₁, Ψ)
    let subTy ← mkAppOptM ``HasSubset.Subset
      #[some (mkConst ``_root_.CoPset), none, some specE, some wg.E]
    let mSub ← mkFreshExprSyntheticOpaqueMVar subTy (tag := `hmask)
    unless ← tryCloseMaskSubset mSub.mvarId! do
      throwError "wp_apply: the specification has mask{indentExpr specE}\nwhich is not automatically a subset of goal mask{indentExpr wg.E}"
    let hSub ← instantiateMVars mSub
    let hLifted ← mkAppOptM ``wpWith_spec_mask_mono
      #[some wg.hlc, some wg.GF, some wg.instInv, some wg.MSpecs, some wg.prog,
        some specE, some wg.E, some e₁, some Ψ, some hSub, some specTerm]
    return (hLifted, mvars, e₁, Ψ)

/-- Core of `wp_apply`: chain `hspec : ⊢ wpWith wg.MSpecs wg.E wg.prog e₁ Ψ` into the goal. -/
def wpApplyCore (wg : WpGoal) (stx : Syntax) : TacticM Unit := wg.mvar.withContext do
  let (hspec, specMVars, e₁, Ψ) ← elabSpec wg stx
  -- locate `e₁` inside the goal expression along the active evaluation path
  let some (K, _) ← findOnPath wg.e (fun sub => isDefEq sub e₁)
    | throwError "wp_apply: the specification's expression{indentExpr e₁}\ndoes not occur on the active evaluation path of{indentExpr wg.e}"
  let shape ← specShape Ψ
  let isLet := K.size == 1 && (K[0]!.item.isAppOfArity ``EctxItem.letIn 2)
  -- choose the chaining lemma
  let lemmaName :=
    match shape, isLet with
    | .eqVal _, true => ``wpWith_letIn_eq_val_entails
    | .pure _, true => ``wpWith_letIn_pure_entails
    | .general, true => ``wpWith_letIn_spec
    | .eqVal _, false => ``wpWith_bind_eq_val_entails
    | .pure _, false => ``wpWith_bind_pure_entails
    | .general, false => ``wpWith_bind_spec
  let (pf, infos, concl) ← instantiateLemma lemmaName
  -- fix hlc / GF / MSpecs / E / prog and InvGS_gen instance first
  unless ← isDefEq (← lookupArg infos `hlc) wg.hlc do throwError "wp_apply: HasLC mismatch"
  unless ← isDefEq (← lookupArg infos `GF) wg.GF do throwError "wp_apply: GF mismatch"
  unless ← isDefEq (← lookupArg infos `MSpecs) wg.MSpecs do throwError "wp_apply: MagicSpecs mismatch"
  unless ← isDefEq (← lookupArg infos `E) wg.E do throwError "wp_apply: mask mismatch"
  unless ← isDefEq (← lookupArg infos `prog) wg.prog do throwError "wp_apply: program mismatch"
  for (_, m, bi) in infos do
    if bi.isInstImplicit && !(← m.mvarId!.isAssigned) then
      let ty ← instantiateMVars (← inferType m)
      if ty.isAppOf ``_root_.Iris.InvGS_gen then discard <| isDefEq m wg.instInv
  -- evaluation context (non-let case): `K := fun hole => K[hole]` with an explicit `IsEctx` instance
  unless isLet do
    let Kfun ← withLocalDeclD `hole (mkConst ``Expr) fun hole => mkLambdaFVars #[hole] (plugFrames K hole)
    let Km ← lookupArg infos `K
    unless ← isDefEq Km Kfun do throwError "wp_apply: failed to assign the evaluation context"
    let Klist := framesToEctx K
    let fillEq ← withLocalDeclD `e (mkConst ``Expr) fun e => do
      let lhs := (mkApp Kfun e).headBeta
      let rhs := mkApp2 (mkConst ``Ectx.fill) Klist e
      let pf ← mkExpectedTypeHint (← mkEqRefl lhs) (← mkEq lhs rhs)
      mkLambdaFVars #[e] pf
    let instK := mkApp3 (mkConst ``IsEctx.mk) Kfun Klist fillEq
    -- the instance argument is anonymous: find the mvar of type `IsEctx _`
    let mut instM? : Option LExpr := none
    for (_, m, bi) in infos do
      if bi.isInstImplicit then
        let ty ← instantiateMVars (← inferType m)
        if ty.isAppOf ``IsEctx then instM? := some m
    let some instM := instM? | throwError "wp_apply: internal error: no `IsEctx` argument"
    unless ← isDefEq instM instK do throwError "wp_apply: failed to assign the `IsEctx` instance"
  -- unify the conclusion with the goal
  let target ← instantiateMVars (← wg.mvar.getType)
  unless ← isDefEq concl target do
    throwError "wp_apply: failed to unify the chaining lemma's conclusion{indentExpr concl}\nwith the goal{indentExpr target}"
  -- the specification
  let hwpArgName := match shape with | .general => `hspec | _ => `hwp
  let hwpM ← lookupArg infos hwpArgName
  let okTy ← isDefEq (← inferType hwpM) (← inferType hspec)
  unless okTy && (← isDefEq hwpM hspec) do
    throwError "wp_apply: failed to use the specification{indentExpr (← inferType hspec)}\nfor the premise{indentExpr (← instantiateMVars (← inferType hwpM))}"
  synthInstArgs infos
  -- assign the goal
  let pf ← instantiateMVars pf
  wg.mvar.assign pf
  -- collect new goals
  let mut newGoals : Array MVarId := #[]
  match shape with
  | .eqVal _ =>
    let hcont ← lookupArg infos `hcont
    newGoals := newGoals.push (← finishContGoal wg hcont.mvarId! [])
  | .pure _ =>
    let hnp ← lookupArg infos `hnot_panic
    let hcont ← lookupArg infos `hcont
    newGoals := newGoals.push (← finishContGoal wg hcont.mvarId! [`v, `hv])
    if let some g := ← tryCloseSide hnp.mvarId! then newGoals := newGoals.push g
  | .general =>
    let hcont ← lookupArg infos `hcont
    let hpanic ← lookupArg infos `hpanic
    let g ← hcont.mvarId!.withContext do
      let tgt ← instantiateMVars (← hcont.mvarId!.getType)
      let some (_, concl) := getConclusion? tgt | pure hcont.mvarId!
      hcont.mvarId!.replaceTargetDefEq (wg.wrap concl)
    newGoals := newGoals.push g
    if let some g := ← tryCloseSide hpanic.mvarId! then newGoals := newGoals.push g
  -- remaining specification arguments that could not be inferred
  for m in specMVars ++ (← getMVars hspec).map LExpr.mvar do
    let m ← instantiateMVars m
    if m.isMVar && !(← m.mvarId!.isAssigned) && !newGoals.contains m.mvarId! then
      newGoals := newGoals.push m.mvarId!
  replaceMainGoal newGoals.toList

scoped syntax (name := wpApply) "wp_apply" ppSpace colGt term : tactic
scoped syntax (name := wpLet) "wp_let" ppSpace colGt term : tactic

elab_rules : tactic
  | `(tactic| wp_apply $h:term) => do
    let wg ← getWpGoal "wp_apply"
    wpApplyCore wg h
  | `(tactic| wp_let $h:term) => do
    let wg ← getWpGoal "wp_let"
    wpApplyCore wg h

/-! ## 11. Tactic Regression Checks -/

section TacticRegression
open _root_.Iris _root_.Iris.BI _root_.Iris.ProofMode

-- 1. `wp_bind` + `wp_val` collapses `|={E}=> wp E ...` cleanly without leaving an outer `|={E}=>`,
--    and `wp_pures` closes pure postconditions automatically.
example {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF]
    (E : CoPset) (prog : Prog) :
    ⊢@{IProp GF} HLLC_WP[prog] (.letIn "x" (.binop .add (.int 20) (.int 1)) (.binop .add (.var "x") (.var "x"))) @ E
      {{ r, ⌜r = .int 42⌝ }} := by
  wp_bind
  wp_pure
  wp_val
  wp_pures

-- 2. When spatial/ghost obligations remain after `wp_pures`, `|={E}=> post` is kept intact so
--    `imod` + `imodintro` work seamlessly.
example {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF]
    (E : CoPset) (prog : Prog) (P : IProp GF) :
    iprop((|={E}=> P) ⊢ HLLC_WP[prog] (.binop .add (.int 2) (.int 3)) @ E {{ r, P ∗ ⌜r = .int 5⌝ }}) := by
  iintro HP
  wp_pures
  imod HP
  imodintro
  iframe HP
  ipureintro
  rfl

-- 3. `wp_apply` automatically lifts a `∅`-mask specification into any mask `E` via `wp_mask_mono`.
private theorem ex_empty_mask_spec {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF]
    (prog : Prog) :
    ⊢@{IProp GF} HLLC_WP[prog] (.binop .add (.int 10) (.int 5)) @ ∅ {{ r, ⌜r = .int 15⌝ }} := by
  wp_pures

example {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF]
    (E : CoPset) (prog : Prog) :
    ⊢@{IProp GF} HLLC_WP[prog] (.letIn "y" (.binop .add (.int 10) (.int 5)) (.binop .add (.var "y") (.int 1))) @ E
      {{ r, ⌜r = .int 16⌝ }} := by
  wp_apply (ex_empty_mask_spec prog)
  wp_pures

-- 4. `wp_apply` on a spatial specification (`∃` + `∗` + `⌜r = .val _⌝`) discharges panic side-goal
--    cleanly without unfolding `IProp GF`.
private theorem ex_spatial_spec {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF]
    (prog : Prog) (P : IProp GF) (hP : ⊢ P) :
    ⊢@{IProp GF} HLLC_WP[prog] (.binop .add (.int 4) (.int 3)) @ ∅
      {{ r, ∃ n : Int, P ∗ ⌜r = .int n ∧ n = 7⌝ }} := by
  wp_pures
  imodintro
  iexists 7
  isplitl
  · exact hP
  · ipureintro; exact ⟨rfl, rfl⟩

example {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF]
    (E : CoPset) (prog : Prog) (P : IProp GF) (hP : ⊢ P) :
    ⊢@{IProp GF} HLLC_WP[prog] (.letIn "z" (.binop .add (.int 4) (.int 3)) (.binop .add (.var "z") (.int 3))) @ E
      {{ r, P ∗ ⌜r = .int 10⌝ }} := by
  wp_apply (ex_spatial_spec prog P hP)
  iintro %v ⟨%n, HP, %heq, %hn⟩
  subst hn
  cases heq
  wp_pures
  imodintro
  iframe HP
  ipureintro
  rfl

-- 5. `wpWith` (`HLLC_WP[prog; MSpecs]`): pure stepping into `.magic` arguments, `wp_bind`,
--    `wp_apply` lifting a magic-free `wp` spec into `wpWith MSpecs`, and `wpWith_magic_hoare`.
example {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF]
    (E : CoPset) (prog : Prog) (P : IProp GF) :
    let spec : HoareMagicSpec GF :=
      HoareMagicSpec.mkSimple (fun vs => iprop(P ∗ ⌜vs = [Val.int 15]⌝))
        (fun _ r => iprop(⌜r = .int 100⌝))
    let MSpecs := MagicSpecs.single "oracle" spec
    iprop(P ⊢ HLLC_WP[prog; MSpecs]
      (.letIn "a" (.magic "oracle" .int [.letIn "y" (.binop .add (.int 10) (.int 5)) (.var "y")])
        (.binop .add (.var "a") (.int 1))) @ E
      {{ r, ⌜r = .int 101⌝ }}) := by
  intro spec MSpecs
  iintro HP
  wp_bind
  wp_apply (ex_empty_mask_spec prog)
  wp_pures
  wp_pures
  wp_bind
  dsimp only [MSpecs, MagicSpecs.single]
  have h : ([Expr.val (.int 15)] : List Expr) = EctxItem.valExprs [Val.int 15] := rfl
  rw [h]
  iapply (wpWith_wand (Φ₁ := fun r => iprop(⌜r = .int 100⌝))) $$ [] [HP]
  · iintro %r %hr
    cases hr
    dsimp only [bindVal]
    wp_pures
  · iapply (wpWith_magic_hoare (tbl := fun op' => if op' == "oracle" then some spec else none)
      (op := "oracle") (retTy := .int) (s := spec) rfl [Val.int 15] ()
      (fun r => iprop(⌜r = .int 100⌝)))
    isplitl [HP]
    · dsimp only [spec, HoareMagicSpec.mkSimple]
      isplitl [HP]
      · iexact HP
      · ipureintro; rfl
    · iintro %r; dsimp only [spec, HoareMagicSpec.mkSimple]; iintro %hr; imodintro; ipureintro; exact hr

-- 6. `wpM` (`[HasMagicSpecs GF]`): full ProofMode (`imod`, `iframe`) and tactic (`wp_bind`,
--    `wp_apply`, `wp_pures`, `wp_call`) parity without unfolding `wpM`.
private def doubleProg : Prog :=
  [{ name := "inc", params := [("x", .int)], retTy := .int,
     body := .binop .add (.var "x") (.int 1) }]

example {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF] [HasMagicSpecs GF]
    (E : CoPset) (P R : IProp GF) :
    iprop((|={E}=> P) ∗ (|==> R) ⊢ wpM E doubleProg
      (.letIn "a" (.call "inc" [.binop .add (.int 10) (.int 5)])
        (.binop .add (.var "a") (.int 1)))
      (fun r => iprop(P ∗ R ∗ ⌜r = .int 17⌝))) := by
  iintro ⟨HP, HR⟩
  imod HP
  imod HR
  wp_bind
  wp_pures
  wp_call
  wp_pures
  iframe HP HR
  ipureintro
  rfl

example {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF] [HasMagicSpecs GF]
    (E : CoPset) (P : IProp GF) (prog : Prog) :
    iprop(P ⊢ wpM E prog
      (.letIn "y" (.binop .add (.int 10) (.int 5)) (.binop .add (.var "y") (.int 1)))
      (fun r => iprop(P ∗ ⌜r = .int 16⌝))) := by
  iintro HP
  wp_apply (ex_empty_mask_spec prog)
  wp_pures
  iframe HP
  ipureintro
  rfl

end TacticRegression

end LeanDev.HLLC.Iris
