/-
  Iris-Style Stepping Tactics for the Syntactic HLLC Weakest Precondition
  (`LeanDev/HLLC/Iris/Tactics.lean`).

  All tactics are `scoped` in `LeanDev.HLLC.Iris` and act on goals of the form
  `⊢ wp prog e Φ`, `P ⊢ wp prog e Φ`, or an Iris proof-mode goal `Δ ⊢ wp prog e Φ`
  (also via the notation `HLLC_WP[prog] e {{ r, Q }}`):

  - `wp_val`        : `wp prog (.val v) Φ` ↦ `Φ (.val v)` (also `.lam` / `.panic`) and tries to
                      close a resulting pure goal `⌜φ⌝` by `rfl` / `trivial` / `decide`.
  - `wp_pure`       : one pure call-by-value reduction step on the active redex, found automatically
                      inside the evaluation context (`let`, `unop`, `binop`, `pair`, `fst`, `snd`,
                      `inl`, `inr`, `matchSum`, `ite`, `app`, `lam`, bubbling `panic`), followed by
                      syntactic normalisation of substitutions and primitive operations.
  - `wp_pures`      : repeats `wp_pure` as long as possible, then `wp_val` if a value remains.
  - `wp_bind [pat]` : `WP-bind` on the active redex (or the sub-expression matching `pat`).
  - `wp_call [h]`   : unfolds the active function call `fn [.val v₁, ...]` (locating `prog.findFun? fn`
                      from a hypothesis `h`, the local context, or by evaluating closed programs,
                      certified by `rfl` directly or on the computable copy of a `ProgUnfold` instance).
  - `wp_loop`       : unrolls the active loop `loop (.val v_init) x_acc e_body` once inside any
                      evaluation context.
  - `wp_apply h` / `wp_let h` : chains a specification `h : ⊢ wp prog e Ψ` (pure or spatial `Ψ`)
                      into the goal at the position of `e` (`let x = e in e₂` or any evaluation context).
  - `wp_simp`       : only normalises the program expression (substitutions, `Ectx.fill`, ...).
-/
import Lean
import LeanDev.HLLC.Iris.WeakestPre

open Lean hiding Expr
open Lean renaming Expr → LExpr
open Lean.Meta Lean.Elab Lean.Elab.Tactic

namespace LeanDev.HLLC

open LeanDev.LLBC (Var FunName Lit UnOp BinOp)

/-! ## 1. Reification of HLLC Syntax (`ToExpr` Instances) -/

instance : ToExpr Lit where
  toTypeExpr := mkConst ``LeanDev.LLBC.Lit
  toExpr
    | .bool b => mkApp (mkConst ``LeanDev.LLBC.Lit.bool) (toExpr b)
    | .int n => mkApp (mkConst ``LeanDev.LLBC.Lit.int) (toExpr n)
    | .unit => mkConst ``LeanDev.LLBC.Lit.unit

instance : ToExpr UnOp where
  toTypeExpr := mkConst ``LeanDev.LLBC.UnOp
  toExpr
    | .neg => mkConst ``LeanDev.LLBC.UnOp.neg
    | .not => mkConst ``LeanDev.LLBC.UnOp.not

instance : ToExpr BinOp where
  toTypeExpr := mkConst ``LeanDev.LLBC.BinOp
  toExpr
    | .add => mkConst ``LeanDev.LLBC.BinOp.add
    | .sub => mkConst ``LeanDev.LLBC.BinOp.sub
    | .mul => mkConst ``LeanDev.LLBC.BinOp.mul
    | .le => mkConst ``LeanDev.LLBC.BinOp.le
    | .eq => mkConst ``LeanDev.LLBC.BinOp.eq

partial def Ty.toLExpr : Ty → LExpr
  | .bool => mkConst ``Ty.bool
  | .int => mkConst ``Ty.int
  | .unit => mkConst ``Ty.unit
  | .pair τ₀ τ₁ => mkApp2 (mkConst ``Ty.pair) τ₀.toLExpr τ₁.toLExpr
  | .sum τ₀ τ₁ => mkApp2 (mkConst ``Ty.sum) τ₀.toLExpr τ₁.toLExpr
  | .fn τ₀ τ₁ => mkApp2 (mkConst ``Ty.fn) τ₀.toLExpr τ₁.toLExpr

instance : ToExpr Ty where
  toTypeExpr := mkConst ``Ty
  toExpr := Ty.toLExpr

mutual
  partial def Expr.toLExpr : Expr → LExpr
    | .val v => mkApp (mkConst ``Expr.val) v.toLExpr
    | .var x => mkApp (mkConst ``Expr.var) (toExpr x)
    | .unop op e => mkApp2 (mkConst ``Expr.unop) (toExpr op) e.toLExpr
    | .binop op e₀ e₁ => mkApp3 (mkConst ``Expr.binop) (toExpr op) e₀.toLExpr e₁.toLExpr
    | .pair e₀ e₁ => mkApp2 (mkConst ``Expr.pair) e₀.toLExpr e₁.toLExpr
    | .fst e => mkApp (mkConst ``Expr.fst) e.toLExpr
    | .snd e => mkApp (mkConst ``Expr.snd) e.toLExpr
    | .inl e => mkApp (mkConst ``Expr.inl) e.toLExpr
    | .inr e => mkApp (mkConst ``Expr.inr) e.toLExpr
    | .matchSum e x₀ e₀ x₁ e₁ =>
        mkApp5 (mkConst ``Expr.matchSum) e.toLExpr (toExpr x₀) e₀.toLExpr (toExpr x₁) e₁.toLExpr
    | .ite ec et ee => mkApp3 (mkConst ``Expr.ite) ec.toLExpr et.toLExpr ee.toLExpr
    | .letIn x e₁ e₂ => mkApp3 (mkConst ``Expr.letIn) (toExpr x) e₁.toLExpr e₂.toLExpr
    | .lam x body => mkApp2 (mkConst ``Expr.lam) (toExpr x) body.toLExpr
    | .app ef ea => mkApp2 (mkConst ``Expr.app) ef.toLExpr ea.toLExpr
    | .call fn args => mkApp2 (mkConst ``Expr.call) (toExpr fn) (Expr.listToLExpr args)
    | .loop e_init x e_body =>
        mkApp3 (mkConst ``Expr.loop) e_init.toLExpr (toExpr x) e_body.toLExpr
    | .panic => mkConst ``Expr.panic

  partial def Expr.listToLExpr : List Expr → LExpr
    | [] => mkApp (mkConst ``List.nil [.zero]) (mkConst ``Expr)
    | e :: es => mkApp3 (mkConst ``List.cons [.zero]) (mkConst ``Expr) e.toLExpr (Expr.listToLExpr es)

  partial def Val.toLExpr : Val → LExpr
    | .lit l => mkApp (mkConst ``Val.lit) (toExpr l)
    | .pair v₀ v₁ => mkApp2 (mkConst ``Val.pair) v₀.toLExpr v₁.toLExpr
    | .inl v => mkApp (mkConst ``Val.inl) v.toLExpr
    | .inr v => mkApp (mkConst ``Val.inr) v.toLExpr
    | .lam x body => mkApp2 (mkConst ``Val.lam) (toExpr x) body.toLExpr
end

instance : ToExpr Expr where
  toTypeExpr := mkConst ``Expr
  toExpr := Expr.toLExpr

instance : ToExpr Val where
  toTypeExpr := mkConst ``Val
  toExpr := Val.toLExpr

instance : ToExpr FunDecl where
  toTypeExpr := mkConst ``FunDecl
  toExpr fd :=
    mkApp4 (mkConst ``FunDecl.mk) (toExpr fd.name) (toExpr fd.params) (toExpr fd.retTy)
      (toExpr fd.body)

/-- Evaluate a closed term of type `Option FunDecl` with the compiled interpreter. -/
unsafe def evalFunDecl?Unsafe (e : LExpr) : MetaM (Option FunDecl) :=
  Lean.Meta.evalExpr (Option FunDecl) (mkApp (mkConst ``Option [.zero]) (mkConst ``FunDecl)) e

@[implemented_by evalFunDecl?Unsafe]
opaque evalFunDecl? (e : LExpr) : MetaM (Option FunDecl)

end LeanDev.HLLC

namespace LeanDev.HLLC.Iris

open LeanDev.LLBC (Var FunName Lit UnOp BinOp)

/-! ## 2. Goal Recognition -/

/-- A recognised weakest-precondition goal `… ⊢ wp prog e Φ`. -/
structure WpGoal where
  /-- The goal metavariable. -/
  mvar : MVarId
  /-- The wrapper around the conclusion (`Entails' PROP bi Δ`, `Entails PROP inst Δ`, or
      `EmpValid PROP inst`), as a function of the conclusion. -/
  wrap : LExpr → LExpr
  /-- Universe level of `PROP`. -/
  u : Level
  PROP : LExpr
  /-- The `BI PROP` instance. -/
  inst : LExpr
  prog : LExpr
  e : LExpr
  Φ : LExpr
  /-- The full conclusion `wp prog e Φ`. -/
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

/-- Parse the main goal as a `WpGoal`. -/
def getWpGoal (tacName : String) : TacticM WpGoal := do
  let g ← getMainGoal
  g.withContext do
    let target ← instantiateMVars (← g.getType)
    let some (wrap, concl) := getConclusion? target
      | throwError "{tacName}: the goal is not an entailment `… ⊢ wp prog e Φ`:{indentExpr target}"
    let concl := concl.consumeMData
    let conclW ← if concl.isAppOfArity ``wp 5 then pure concl else whnfR concl
    unless conclW.isAppOfArity ``wp 5 do
      throwError "{tacName}: the conclusion is not a weakest precondition `wp prog e Φ`:{indentExpr concl}"
    let .const _ [u] := conclW.getAppFn
      | throwError "{tacName}: unexpected universe levels in `wp`"
    let args := conclW.getAppArgs
    return { mvar := g, wrap, u, PROP := args[0]!, inst := args[1]!, prog := args[2]!,
             e := args[3]!, Φ := args[4]!, concl := conclW }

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

/-- Build `wp prog e Φ` for the same `PROP`/`prog`/`Φ` as `wg`. -/
def WpGoal.mkWp (wg : WpGoal) (e : LExpr) (Φ : LExpr := wg.Φ) : LExpr :=
  mkApp5 (mkConst ``wp [wg.u]) wg.PROP wg.inst wg.prog e Φ

/-- Apply a lemma of the section `StructuralRules` (whose first three parameters are
    `{PROP} [BI PROP] {prog}`) to the remaining explicit/implicit arguments. -/
def WpGoal.mkStep (wg : WpGoal) (lemma : Name) (args : Array (Option LExpr)) : MetaM LExpr :=
  mkAppOptM lemma (#[some wg.PROP, some wg.inst, some wg.prog] ++ args)

/-! ## 3. HLLC Syntax Inspection -/

def exprConsts : List Name :=
  [``Expr.val, ``Expr.var, ``Expr.unop, ``Expr.binop, ``Expr.pair, ``Expr.fst, ``Expr.snd,
   ``Expr.inl, ``Expr.inr, ``Expr.matchSum, ``Expr.ite, ``Expr.letIn, ``Expr.lam, ``Expr.app,
   ``Expr.call, ``Expr.loop, ``Expr.panic]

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

def mkSimpCtx (unfold : Array Name) (lemmas : Array Name) : MetaM Simp.Context := do
  let mut thms : SimpTheorems := {}
  for n in unfold do
    if let some eqns ← getEqnsFor? n then
      for eqThm in eqns do
        thms ← thms.addConst eqThm (post := false)
    else
      thms ← thms.addDeclToUnfold n
  for n in lemmas do
    if (← getEnv).contains n then
      thms ← thms.addConst n (post := false)
  Simp.mkContext (config := {}) (simpTheorems := #[thms]) (congrTheorems := ← getSimpCongrTheorems)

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

/-! ## 5. Pure Head Steps -/

/-- A pure head step `e ↦ e'` together with `h : ∀ Ψ, wp prog e Ψ = wp prog e' Ψ`. -/
structure HeadStep where
  e' : LExpr
  h : LExpr

/-- Why the active redex cannot be reduced by a pure step. -/
inductive NoStep where
  | call (fnName : LExpr)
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
    let h ← wg.mkStep ``wp_step_lam #[x, body]
    return .ok { e' := mkVal (mkApp2 (mkConst ``Val.lam) x body), h }
  | some ``Expr.unop, 2 =>
    let op := args[0]!
    let some v ← getVal? args[1]! | return .error (.stuck m!"unop argument is not a value")
    let some (v', hop) ← evalPrim? (mkApp2 (mkConst ``evalUnOp) op v)
      | return .error (.stuck m!"cannot evaluate `evalUnOp {op} {v}`")
    let h ← wg.mkStep ``wp_step_unop #[none, none, none, hop]
    return .ok { e' := mkVal v', h }
  | some ``Expr.binop, 3 =>
    let op := args[0]!
    let some v₀ ← getVal? args[1]! | return .error (.stuck m!"binop argument is not a value")
    let some v₁ ← getVal? args[2]! | return .error (.stuck m!"binop argument is not a value")
    let some (v', hop) ← evalPrim? (mkApp3 (mkConst ``evalBinOp) op v₀ v₁)
      | return .error (.stuck m!"cannot evaluate `evalBinOp {op} {v₀} {v₁}`")
    let h ← wg.mkStep ``wp_step_binop #[none, none, none, none, hop]
    return .ok { e' := mkVal v', h }
  | some ``Expr.pair, 2 =>
    let some v₀ ← getVal? args[0]! | return .error (.stuck m!"pair component is not a value")
    let some v₁ ← getVal? args[1]! | return .error (.stuck m!"pair component is not a value")
    let h ← wg.mkStep ``wp_step_pair #[v₀, v₁]
    return .ok { e' := mkVal (mkApp2 (mkConst ``Val.pair) v₀ v₁), h }
  | some ``Expr.fst, 1 =>
    let some v ← getVal? args[0]! | return .error (.stuck m!"fst argument is not a value")
    let v ← headNormVal v
    unless v.isAppOfArity ``Val.pair 2 do return .error (.stuck m!"fst of a non-pair value {v}")
    let h ← wg.mkStep ``wp_step_fst #[v.getArg! 0, v.getArg! 1]
    return .ok { e' := mkVal (v.getArg! 0), h }
  | some ``Expr.snd, 1 =>
    let some v ← getVal? args[0]! | return .error (.stuck m!"snd argument is not a value")
    let v ← headNormVal v
    unless v.isAppOfArity ``Val.pair 2 do return .error (.stuck m!"snd of a non-pair value {v}")
    let h ← wg.mkStep ``wp_step_snd #[v.getArg! 0, v.getArg! 1]
    return .ok { e' := mkVal (v.getArg! 1), h }
  | some ``Expr.inl, 1 =>
    let some v ← getVal? args[0]! | return .error (.stuck m!"inl argument is not a value")
    let h ← wg.mkStep ``wp_step_inl #[v]
    return .ok { e' := mkVal (mkApp (mkConst ``Val.inl) v), h }
  | some ``Expr.inr, 1 =>
    let some v ← getVal? args[0]! | return .error (.stuck m!"inr argument is not a value")
    let h ← wg.mkStep ``wp_step_inr #[v]
    return .ok { e' := mkVal (mkApp (mkConst ``Val.inr) v), h }
  | some ``Expr.matchSum, 5 =>
    let some v ← getVal? args[0]! | return .error (.stuck m!"match scrutinee is not a value")
    let v ← headNormVal v
    let x₀ := args[1]!; let e₀ := args[2]!; let x₁ := args[3]!; let e₁ := args[4]!
    if v.isAppOfArity ``Val.inl 1 then
      let h ← wg.mkStep ``wp_step_matchSum_inl #[v.appArg!, x₀, e₀, x₁, e₁]
      return .ok { e' := mkApp3 (mkConst ``Expr.subst) x₀ v.appArg! e₀, h }
    else if v.isAppOfArity ``Val.inr 1 then
      let h ← wg.mkStep ``wp_step_matchSum_inr #[v.appArg!, x₀, e₀, x₁, e₁]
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
      let h ← wg.mkStep ``wp_step_ite_true #[none, hb, et, ee]
      return .ok { e' := et, h }
    else if b'.isConstOf ``Bool.false then
      let hb ← mkExpectedTypeHint (← rb.getProof) (← mkEq b (mkConst ``Bool.false))
      let h ← wg.mkStep ``wp_step_ite_false #[none, hb, et, ee]
      return .ok { e' := ee, h }
    else return .error (.stuck m!"if-condition `{b}` is not a boolean literal (case split on it first)")
  | some ``Expr.letIn, 3 =>
    let x := args[0]!; let e₂ := args[2]!
    let some v ← getVal? args[1]! | return .error (.stuck m!"let-bound expression is not a value")
    let h ← wg.mkStep ``wp_step_letIn #[x, v, e₂]
    return .ok { e' := mkApp3 (mkConst ``Expr.subst) x v e₂, h }
  | some ``Expr.app, 2 =>
    let some vf ← getVal? args[0]! | return .error (.stuck m!"applied function is not a value")
    let some va ← getVal? args[1]! | return .error (.stuck m!"function argument is not a value")
    let vf ← headNormVal vf
    unless vf.isAppOfArity ``Val.lam 2 do return .error (.stuck m!"applying a non-lambda value {vf}")
    let x := vf.getArg! 0; let body := vf.getArg! 1
    let h ← wg.mkStep ``wp_step_app #[x, body, va]
    return .ok { e' := mkApp3 (mkConst ``Expr.subst) x va body, h }
  | some ``Expr.call, 2 => return .error (.call args[0]!)
  | some ``Expr.loop, 3 => return .error .loop
  | some ``Expr.var, 1 => return .error (.stuck m!"free variable {args[0]!}: the program is stuck")
  | some ``Expr.panic, 0 => return .error (.stuck m!"panic")
  | _, _ => return .error (.stuck m!"unrecognised expression {r}")

/-- Rewrite the goal `wp prog (K[e]) Φ` into `wp prog (K[e'']) Φ` given a head step `e ↦ e'`
    with `e'` normalising to `e''`. -/
def WpGoal.applyStep (wg : WpGoal) (K : Frames) (step : HeadStep) : TacticM Unit := do
  let (e'', hnorm) ← normalizeExpr step.e'
  let Klist := framesToEctx K
  let eq ← wg.mkStep ``wp_pure_step #[Klist, none, none, none, step.h, hnorm, wg.Φ]
  let newE := plugFrames K e''
  let newConcl := wg.mkWp newE
  let eq ← mkExpectedTypeHint eq (← mkEq wg.concl newConcl)
  let g' ← wg.replaceConcl newConcl eq
  replaceMainGoal [g']

/-- Perform one pure step; returns `false` (without failing) if the active redex cannot be reduced
    purely because it is a value, a call, or a loop; throws on genuinely stuck programs. -/
def wpPureCore (wg : WpGoal) (tacName : String) : TacticM Bool := wg.mvar.withContext do
  match ← decompose wg.e with
  | .value _ => return false
  | .redex K r =>
    if r.isConstOf ``Expr.panic then
      if K.isEmpty then return false
      -- bubble the panic to the root
      let eq ← wg.mkStep ``wp_step_panic_ctx #[framesToEctx K, wg.Φ]
      let newConcl := wg.mkWp (mkConst ``Expr.panic)
      let eq ← mkExpectedTypeHint eq (← mkEq wg.concl newConcl)
      let g' ← wg.replaceConcl newConcl eq
      replaceMainGoal [g']
      return true
    match ← headStep wg r with
    | .ok step => wg.applyStep K step; return true
    | .error (.call _) => return false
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

/-- Turn `wp prog (.val v) Φ` (or `.lam` / `.panic`) into `Φ (.val v)`; returns `false` if the
    expression is not a value. -/
def wpValCore (wg : WpGoal) : TacticM Bool := wg.mvar.withContext do
  let e ← headNorm wg.e
  let fn := e.getAppFn
  let args := e.getAppArgs
  let (eq, r) ←
    match fn.constName?, args.size with
    | some ``Expr.val, 1 =>
      pure (← wg.mkStep ``wp_val #[args[0]!, wg.Φ], mkApp (mkConst ``RtVal.val) args[0]!)
    | some ``Expr.lam, 2 =>
      pure (← wg.mkStep ``wp_lam #[args[0]!, args[1]!, wg.Φ],
        mkApp (mkConst ``RtVal.val) (mkApp2 (mkConst ``Val.lam) args[0]! args[1]!))
    | some ``Expr.panic, 0 =>
      pure (← wg.mkStep ``wp_panic #[wg.Φ], mkConst ``RtVal.panic)
    | _, _ => return false
  let newConcl ← reduceBindVal (mkApp wg.Φ r).headBeta
  let eq ← mkExpectedTypeHint eq (← mkEq wg.concl newConcl)
  let g' ← wg.replaceConcl newConcl eq
  replaceMainGoal [g']
  return true

/-- After `wp_val`, try to discharge a pure postcondition. -/
def wpValFinish : TacticM Unit := do
  evalTactic (← `(tactic| try (refine _root_.Iris.BI.pure_intro ?_)))
  evalTactic (← `(tactic| try simp only [LoopPost, LoopPostVal, loopPost]))
  evalTactic (← `(tactic| try (first | done | rfl | trivial | decide)))

scoped elab "wp_val" : tactic => do
  let wg ← getWpGoal "wp_val"
  unless ← wpValCore wg do
    throwError "wp_val: the expression is not a value:{indentExpr wg.e}"
  wpValFinish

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
  if ← wpValCore wg then
    wpValFinish
    progress := true
  unless progress do
    if let some ex := stuck? then throw ex
    throwError "wp_pures: no pure reduction step applies to{indentExpr wg.e}"

/-! ## 8. `wp_bind` -/

/-- Rewrite `wp prog (K[e]) Φ` into `wp prog e (bindVal Φ fun v => wp prog (K[.val v]) Φ)`. -/
def WpGoal.bindAt (wg : WpGoal) (K : Frames) (redex : LExpr) : TacticM Unit := do
  if K.isEmpty then throwError "wp_bind: the expression is already the active redex"
  let Klist := framesToEctx K
  let eq ← wg.mkStep ``wp_bind_eq #[Klist, redex, wg.Φ]
  let Φ' ← withLocalDeclD `v (mkConst ``Val) fun v =>
    mkLambdaFVars #[v] (wg.mkWp (plugFrames K (mkApp (mkConst ``Expr.val) v)))
  let bindPost := mkApp3 (mkConst ``bindVal [wg.u]) wg.PROP wg.Φ Φ'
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

/-! ## 9. `wp_call` -/

/-- A program `p` together with a definitionally computable copy `unfolded` (e.g. a simplified
    program `simplifyProg raw`, whose well-founded simplifier does not reduce by `rfl`, together
    with its structurally recursive evaluation). `wp_call` uses an instance to certify
    `p.findFun? fn = some fd` by `rfl` on `unfolded`. -/
class ProgUnfold (p : Prog) where
  unfolded : Prog
  eq : p = unfolded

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
    -- (c) closed program: evaluate with the compiled interpreter and certify by `rfl`
    let progI ← instantiateMVars wg.prog
    let fnI ← instantiateMVars fnName
    if !progI.hasFVar && !progI.hasMVar && !fnI.hasFVar && !fnI.hasMVar then
      let lookupI := mkApp2 (mkConst ``Prog.findFun?) progI fnI
      match ← (try evalFunDecl? lookupI catch _ => pure none) with
      | some fd =>
        let fdE := toExpr fd
        let ty ← mkTy fdE
        let someFd := mkApp2 (mkConst ``Option.some [.zero]) (mkConst ``FunDecl) fdE
        let withDepth {α} (x : MetaM α) : MetaM α :=
          withTheReader Core.Context (fun ctx => { ctx with maxRecDepth := max ctx.maxRecDepth 100000 }) x
        -- (c') a `ProgUnfold` instance: certify by `rfl` on the computable copy
        if let some inst ← (try synthInstance? (mkApp (mkConst ``ProgUnfold) progI) catch _ => pure none) then
          let unfolded := mkApp2 (mkConst ``ProgUnfold.unfolded) progI inst
          let lookup' := mkApp2 (mkConst ``Prog.findFun?) unfolded fnI
          if ← withDepth (isDefEq lookup' someFd) then
            let heq := mkApp2 (mkConst ``ProgUnfold.eq) progI inst
            let motive ← withLocalDeclD `p (mkConst ``Prog) fun p =>
              mkLambdaFVars #[p] (mkApp2 (mkConst ``Prog.findFun?) p fnI)
            let hcongr ← mkCongrArg motive heq
            let pf ← mkEqTrans hcongr (← mkExpectedTypeHint (← mkEqRefl someFd) (← mkEq lookup' someFd))
            return (fdE, ← mkExpectedTypeHint pf ty)
        let ok ← withDepth (isDefEq lookup someFd)
        unless ok do
          throwError "wp_call: evaluated `{lookupI}` to `some {fdE}` but could not certify it by `rfl`"
        let pf ← mkExpectedTypeHint (← mkEqRefl someFd) ty
        return (fdE, pf)
      | none => pure ()
    -- (d) definitional unfolding
    let r ← whnfD lookup
    if r.isAppOfArity ``Option.some 2 then
      let fd := r.appArg!
      let ty ← mkTy fd
      let pf ← mkExpectedTypeHint (← mkEqRefl r) ty
      return (fd, pf)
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
  let h ← wg.mkStep ``wp_step_call #[none, none, none, hfind, hlen]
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
  let h ← wg.mkStep ``wp_step_loop #[v_init, x_acc, e_body, e_body', hsub]
  let varAcc := mkApp (mkConst ``Expr.var) x_acc
  let loopCont := mkApp3 (mkConst ``Expr.loop) varAcc x_acc e_body
  let e'' := mkApp5 (mkConst ``Expr.matchSum) e_body' x_acc loopCont x_acc varAcc
  let Klist := framesToEctx K
  let eq ← wg.mkStep ``wp_ctx_congr #[Klist, none, none, h, wg.Φ]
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

/-- Try to close a side goal `¬ φ .panic` / `Ψ .panic ⊢ Φ .panic`. -/
def tryCloseSide (g : MVarId) : TacticM (Option MVarId) := do
  let gs ← try evalTacticAt (← `(tactic|
      first
      | nofun
      | (intro h; cases h)
      | (intro h; simp at h)
      | simp
      | decide
      | (iintro %h; exact h.elim))) g
    catch _ => pure [g]
  match gs with
  | [] => return none
  | [g'] => return some g'
  | _ => return some g

/-- After applying a chaining lemma, bring a continuation goal `… → P ⊢ wp prog e Φ` into the
    original Iris goal shape (introducing bound variables / hypotheses) and normalise `e`. -/
def finishContGoal (wg : WpGoal) (g : MVarId) (introNames : List Name) : TacticM MVarId := do
  let mut g := g
  for n in introNames do
    let (_, g') ← g.intro n
    g := g'
  g.withContext do
    let tgt ← instantiateMVars (← g.getType)
    let some (_, concl) := getConclusion? tgt
      | throwError "internal error: unexpected continuation goal{indentExpr tgt}"
    -- restore the wrapper of the original goal
    let g' ← g.replaceTargetDefEq (wg.wrap concl)
    -- normalise the program expression
    let gs ← try evalTacticAt (← `(tactic| wp_simp)) g' catch _ => pure [g']
    match gs with
    | [g''] => return g''
    | _ => return g'

/-- Elaborate a specification term and expose `⊢ wp prog e Ψ` by instantiating leading binders
    with metavariables; returns the instantiated spec, the new metavariables, and `(e, Ψ)`. -/
def elabSpec (wg : WpGoal) (stx : Syntax) : TacticM (LExpr × Array LExpr × LExpr × LExpr) :=
  wg.mvar.withContext do
    -- elaborate without insisting on pending instance problems (`BI ?PROP` is resolved once the
    -- specification is unified with the goal's `PROP`)
    let h ← Term.elabTerm stx none
    let h ← instantiateMVars h
    let ty ← instantiateMVars (← inferType h)
    -- NB: non-reducing telescope: reducing would unfold `⊢ P` through the concrete `BI` instance
    let (mvars, _, body) ← forallMetaTelescope ty
    let body ← instantiateMVars body
    let some (_, concl) := getConclusion? body
      | throwError "wp_apply: the specification does not have the form `⊢ wp prog e Ψ`:{indentExpr ty}"
    let concl ← if concl.isAppOfArity ``wp 5 then pure concl else whnfR concl
    unless concl.isAppOfArity ``wp 5 do
      throwError "wp_apply: the specification does not have the form `⊢ wp prog e Ψ`:{indentExpr ty}"
    -- the spec must live in the same separation logic and be about the same program
    unless ← isDefEq (concl.getArg! 0) wg.PROP do
      throwError "wp_apply: the specification lives in{indentExpr (concl.getArg! 0)}\nbut the goal lives in{indentExpr wg.PROP}"
    unless ← isDefEq (concl.getArg! 2) wg.prog do
      throwError "wp_apply: the specification is about program{indentExpr (concl.getArg! 2)}\nbut the goal is about{indentExpr wg.prog}"
    Term.synthesizeSyntheticMVarsNoPostponing
    let h ← instantiateMVars h
    return (mkAppN h mvars, mvars, ← instantiateMVars (concl.getArg! 3), ← instantiateMVars (concl.getArg! 4))

/-- Core of `wp_apply`: chain `hspec : ⊢ wp prog e₁ Ψ` into the goal. -/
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
    | .eqVal _, true => ``wp_letIn_eq_val_entails
    | .pure _, true => ``wp_letIn_pure_entails
    | .general, true => ``wp_letIn_spec
    | .eqVal _, false => ``wp_bind_eq_val_entails
    | .pure _, false => ``wp_bind_pure_entails
    | .general, false => ``wp_bind_spec
  let (pf, infos, concl) ← instantiateLemma lemmaName
  -- fix PROP / BI instance / prog first
  unless ← isDefEq (← lookupArg infos `PROP) wg.PROP do throwError "wp_apply: PROP mismatch"
  unless ← isDefEq (← lookupArg infos `prog) wg.prog do throwError "wp_apply: program mismatch"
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

end LeanDev.HLLC.Iris
