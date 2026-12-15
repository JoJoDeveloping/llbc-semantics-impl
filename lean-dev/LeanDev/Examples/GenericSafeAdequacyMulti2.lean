import LeanDev.Examples.GenericSafeCallersMulti
import LeanDev.Examples.GenericSafeInstMulti
import LeanDev.Examples.NormITreeMulti

/-!
# Parametric & Closed End-to-End `PL.Iris` Adequacy for `choose<'0, (&'2 mut Int, &'3 mut Int)>` (`Examples/GenericSafeAdequacyMulti2.lean`)

Stage 3b-3 payoff proving both parametric and closed unconditional
`_root_.Iris.ProgramLogic.adequate .NotStuck` return-value theorems for the multi-lifetime
`choose` caller `main_choose_mut_pair` (`Examples/GenericSafeCallersMulti.lean`):
1. `mainChooseMutPair_adequate` (parameterized over `f_sem_choose`, its `BorrowChecksSafeNested`
   proof, and its `wpPure` functional specification)
2. `choose_mut_pair_adequate` (closed unconditional adequacy instantiated with
   `f_sem_choose_mut_pair` from `Examples/GenericSafeInstMulti.lean`, returning `0`)
-/

namespace LeanDev.LLBC.GenericSafeAdequacyMulti2

open LeanDev
open LeanDev.ITree LeanDev.ITree.Iris
open LeanDev.LLBC
open LeanDev.LLBCSharp
open LeanDev.LLBC.GenericSafeMulti
open LeanDev.LLBC.GenericSafeMultiInst
open LeanDev.LLBC.NormITreeMulti
open _root_.Iris _root_.Iris.BI _root_.Iris.ProofMode

/-! ## `(&'2 mut Int, &'3 mut Int)` Multi-Lifetime `choose` Caller Adequacy -/

def mainChooseMutPairLinkedProg (f_sem_choose : FnSem EmptyE) : LinkedProgNested EmptyE :=
  let baseEnv : FnEnv EmptyE := fun nm => if nm == "choose" then some f_sem_choose else none
  multiCallerLinkedProg chooseMutPairSafeDecl mainChooseMutPairDecl f_sem_choose (mainChooseMutPairSem baseEnv)

private def runCbvExpr (e : Lean.Expr) : Lean.MetaM Lean.Expr :=
  Lean.withOptions (fun o => Lean.Meta.Tactic.Cbv.cbv.maxSteps.set o 1000000) do
    match ← Lean.Meta.Tactic.Cbv.cbvEntry e with
    | .step e' _ _ _ => pure e'
    | .rfl _ _ => pure e

private partial def unpackListExpr (e : Lean.Expr) : Array Lean.Expr :=
  if e.isAppOfArity ``List.cons 3 then
    #[e.appFn!.appArg!] ++ unpackListExpr e.appArg!
  else
    #[]

private def mkListExpr (ty : Lean.Expr) (xs : Array Lean.Expr) : Lean.MetaM Lean.Expr := do
  let u ← Lean.Meta.getLevel ty
  let nilE := Lean.mkApp (Lean.mkConst ``List.nil [u]) ty
  let consFn := Lean.mkApp (Lean.mkConst ``List.cons [u]) ty
  return xs.foldr (fun x acc => Lean.mkApp2 consFn x acc) nilE

local elab "cbv_eval_only " stx:term : tactic => Lean.Elab.Tactic.withMainContext do
  let g ← Lean.Elab.Tactic.getMainGoal
  let tm ← Lean.Elab.Term.elabTerm stx (some (← g.getType))
  g.assign (← runCbvExpr tm)

local elab "mk_abst_from_eval " evalStx:term:max fdStx:term:max : tactic =>
    Lean.Elab.Tactic.withMainContext do
  let g ← Lean.Elab.Tactic.getMainGoal
  let emptyE := Lean.mkConst ``EmptyE [0]
  let outTy := Lean.mkApp (Lean.mkConst ``LLBCSharp.FnOutcome) emptyE
  let contTy := Lean.mkApp2 (Lean.mkConst ``LLBCSharp.ContITree) emptyE outTy
  let evalApp ← Lean.Elab.Term.elabTerm evalStx none
  let some evalUnf ← Lean.Meta.unfoldDefinition? evalApp | throwError "unfold eval failed"
  let S_expr := evalUnf.appFn!.appArg!
  let F_expr := evalUnf.appArg!
  let fd ← Lean.Elab.Term.elabTerm fdStx (some (Lean.mkConst ``LLBCSharp.FunDecl))
  let initRes ← runCbvExpr (← Lean.Meta.mkAppM ``LLBCSharp.FunDecl.initStateAuto? #[fd])
  let initPair := initRes.appArg!
  let paramVals := initPair.appFn!.appArg!
  let Ω₀ := initPair.appArg!
  let branches := unpackListExpr S_expr
  let decls : Array (Lean.Name × (Array Lean.Expr → Lean.Elab.Tactic.TacticM Lean.Expr)) :=
    branches.mapIdx fun i _ => (Lean.Name.mkSimple s!"k_{i}", fun _ => pure contTy)
  let fnAbst ← Lean.Meta.withLocalDeclsD decls fun kVars => do
    let kList ← mkListExpr contTy kVars
    let fkApp := Lean.mkApp F_expr kList
    let absField ← Lean.Meta.mkProjection Ω₀ `abs
    let allAbsIds ← Lean.Meta.mkAppM ``List.map
      #[Lean.mkConst ``LLBCSharp.RegionAbs.absId, absField]
    let wrapFn ← Lean.Meta.mkAppOptM ``LLBCSharp.initSymWrapITree
      #[some emptyE, some fd, some allAbsIds, some paramVals, some absField]
    let mapped ← Lean.Meta.mkAppM ``Option.map #[wrapFn, fkApp]
    let mappedRes ← runCbvExpr mapped
    unless mappedRes.isAppOfArity ``Option.some 2 do throwError "F K not some"
    Lean.Meta.mkLambdaFVars kVars mappedRes.appArg!
  g.assign fnAbst

local elab "mk_ret_cont_from_eval " evalStx:term:max fdStx:term:max : tactic =>
    Lean.Elab.Tactic.withMainContext do
  let g ← Lean.Elab.Tactic.getMainGoal
  let emptyE := Lean.mkConst ``EmptyE [0]
  let evalApp ← Lean.Elab.Term.elabTerm evalStx none
  let some evalUnf ← Lean.Meta.unfoldDefinition? evalApp | throwError "unfold eval failed"
  let S_expr := evalUnf.appFn!.appArg!
  let fd ← Lean.Elab.Term.elabTerm fdStx (some (Lean.mkConst ``LLBCSharp.FunDecl))
  let initRes ← runCbvExpr (← Lean.Meta.mkAppM ``LLBCSharp.FunDecl.initStateAuto? #[fd])
  let Ω₀ := initRes.appArg!.appArg!
  let branches := unpackListExpr S_expr
  for b in branches do
    if b.appFn!.appArg!.isConstOf ``LLBCSharp.Outcome.ret then
      let chk ← Lean.Meta.mkAppOptM ``LLBCSharp.checkBranchITree?
        #[some emptyE, some fd, some Ω₀, some b]
      let chkRes ← runCbvExpr chk
      unless chkRes.isAppOfArity ``Option.some 2 do throwError "checkBranch ret not some"
      g.assign chkRes.appArg!
      return
  throwError "no ret branch found"

local elab "mk_caller_from_parts " evalStx:term:max abstStx:term:max kretStx:term:max fdStx:term:max : tactic =>
    Lean.Elab.Tactic.withMainContext do
  let g ← Lean.Elab.Tactic.getMainGoal
  let emptyE := Lean.mkConst ``EmptyE [0]
  let outTy := Lean.mkApp (Lean.mkConst ``LLBCSharp.FnOutcome) emptyE
  let contTy := Lean.mkApp2 (Lean.mkConst ``LLBCSharp.ContITree) emptyE outTy
  let evalApp ← Lean.Elab.Term.elabTerm evalStx none
  let some evalUnf ← Lean.Meta.unfoldDefinition? evalApp | throwError "unfold eval failed"
  let S_expr := evalUnf.appFn!.appArg!
  let abstFn ← Lean.Elab.Term.elabTerm abstStx none
  let kret ← Lean.Elab.Term.elabTerm kretStx (some contTy)
  let fd ← Lean.Elab.Term.elabTerm fdStx (some (Lean.mkConst ``LLBCSharp.FunDecl))
  let initRes ← runCbvExpr (← Lean.Meta.mkAppM ``LLBCSharp.FunDecl.initStateAuto? #[fd])
  let Ω₀ := initRes.appArg!.appArg!
  let dfltCont ← Lean.Elab.Term.elabTerm
    (← `(fun (_ : LLBCSharp.SemEnv EmptyE) => (ITree.ub : ITree (BaseE ⊕ₑ EmptyE) (FnOutcome EmptyE))))
    (some contTy)
  let branches := unpackListExpr S_expr
  let mut realConts : Array Lean.Expr := #[]
  for b in branches do
    if b.appFn!.appArg!.isConstOf ``LLBCSharp.Outcome.ret then
      realConts := realConts.push kret
    else
      let chk ← Lean.Meta.mkAppOptM ``LLBCSharp.checkBranchITree?
        #[some emptyE, some fd, some Ω₀, some b]
      realConts := realConts.push (← Lean.Meta.mkAppM ``Option.getD #[chk, dfltCont])
  let nilDataVal := Lean.mkApp (Lean.mkConst ``List.nil [0]) (Lean.mkConst ``LLBC.DataVal)
  g.assign (Lean.mkApp (Lean.mkAppN abstFn realConts) nilDataVal)

private abbrev chooseMainFd : LLBCSharp.FunDecl :=
  (SafeFunDecl.ofDecl mainChooseMutPairDecl).toSymbolicFunDecl

set_option maxRecDepth 2048 in
private def chooseEvalRes (f_sem_choose : FnSem EmptyE) :
    List (Outcome × LLBCSharp.State) × BranchContI EmptyE (FnOutcome EmptyE) := by
  cbv_eval_only (
    let Ω₀ := (chooseMainFd.initStateAuto?.getD ([], LLBCSharp.State.empty)).2
    match evalStmtWithPolicyITree? noPol chooseMainFd.regions 200 mainChooseMutPairProg
        (fun nm => if nm == "choose" then some f_sem_choose else none)
        (R := FnOutcome EmptyE) Ω₀ chooseMainFd.body chooseMainFd.retVar
        (mainChooseMutPairProg.mayUnwind (fun _ => Bool.false)) with
    | some (Sr, Fr) => postReorgPanicBranchesITree chooseMainFd.regions Sr Fr
    | none => ([], fun _ => none))

set_option maxRecDepth 2048 in
private def chooseFnAbst (f_sem_choose : FnSem EmptyE) :
    ContITree EmptyE (FnOutcome EmptyE) →
    ContITree EmptyE (FnOutcome EmptyE) →
    ContITree EmptyE (FnOutcome EmptyE) →
    ContITree EmptyE (FnOutcome EmptyE) →
    ContITree EmptyE (FnOutcome EmptyE) → FnSem EmptyE := by
  mk_abst_from_eval (chooseEvalRes f_sem_choose) chooseMainFd

set_option maxRecDepth 2048 in
private def chooseKRet (_f_sem_choose : FnSem EmptyE) : ContITree EmptyE (FnOutcome EmptyE) := by
  mk_ret_cont_from_eval (chooseEvalRes _f_sem_choose) chooseMainFd

set_option maxRecDepth 2048 in
private def chooseBody (f_sem_choose : FnSem EmptyE) :
    ITree (BaseE ⊕ₑ EmptyE) (FnOutcome EmptyE) := by
  mk_caller_from_parts (chooseEvalRes f_sem_choose) (chooseFnAbst f_sem_choose) (chooseKRet f_sem_choose) chooseMainFd

set_option maxRecDepth 2048 in
private theorem chooseBody_eq (f_sem_choose : FnSem EmptyE) :
    mainChooseMutPairSem (fun nm => if nm == "choose" then some f_sem_choose else none) [] =
      chooseBody f_sem_choose := by
  rfl

set_option maxRecDepth 2048 in
private theorem mainChooseMutPair_wp [LLBC.Iris.LLBCBaseGS .hasLC LLBC.Iris.LLBCS]
    (f_sem_choose : FnSem EmptyE)
    (hwp_choose : ∀ [_root_.Iris.InvGS_gen .hasLC LLBC.Iris.LLBCS] (ax bx cy dy : Int),
      ⊢@{IProp LLBC.Iris.LLBCS}
        wpPure ⊤ (f_sem_choose [.lit (.bool false),
            .pair (.lit (.int ax)) (.lit (.int bx)),
            .pair (.lit (.int cy)) (.lit (.int dy))]) (fun r => iprop(
          ∃ b₀ b_pipe₂ b_main₂ b_pipe₃ b_main₃,
            ⌜r = .inl (.pair (.lit (.int cy)) (.lit (.int dy)),
              [b₀, b_pipe₂, b_main₂, b_pipe₃, b_main₃])⌝ ∗
            (∀ (w₀ w₁ : Int), wpPure ⊤
              (b₀ [.pair (.lit (.int w₀)) (.lit (.int w₁))])
              (fun outs => iprop(⌜outs = [
                .pair (.lit (.int ax)) (.lit (.int bx)),
                .pair (.lit (.int w₀)) (.lit (.int w₁)),
                .lit (.int w₀), .lit (.int w₁)]⌝))) ∗
            (∀ (p₀ p₁ c₀ : Int), wpPure ⊤
              (b_pipe₂ [.lit (.int p₀), .lit (.int p₁), .lit (.int c₀)])
              (fun outs => iprop(⌜outs = [.lit (.int p₁), .lit (.int p₀)]⌝))) ∗
            (∀ (wx wy : Int), wpPure ⊤
              (b_main₂ [.lit (.int wx), .lit (.int wy)])
              (fun outs => iprop(⌜outs = [.lit (.int wy), .lit (.int wx)]⌝))) ∗
            (∀ (p₀ p₁ c₀ : Int), wpPure ⊤
              (b_pipe₃ [.lit (.int p₀), .lit (.int p₁), .lit (.int c₀)])
              (fun outs => iprop(⌜outs = [.lit (.int p₁), .lit (.int p₀)]⌝))) ∗
            (∀ (wx wy : Int), wpPure ⊤
              (b_main₃ [.lit (.int wx), .lit (.int wy)])
              (fun outs => iprop(⌜outs = [.lit (.int wy), .lit (.int wx)]⌝)))))) :
    ⊢@{IProp LLBC.Iris.LLBCS}
      ITree.Iris.wp MagicSpecs.empty ⊤
        (mainChooseMutPairSem (fun nm => if nm == "choose" then some f_sem_choose else none) [])
        (fun r => iprop(⌜Sum.casesOn r (fun ret => ret.1 = .lit (.int 0)) (fun _ => False)⌝)) := by
  istart
  rw [chooseBody_eq f_sem_choose]
  dsimp only [chooseBody, chooseFnAbst, chooseKRet]
  step_wp_itree_dag
  wp_step_later
  wp_bind
  gen_wp_cont
  iapply (wpWith_wand (MSpecs := MagicSpecs.empty) (M := ⊤) (Φ_panic := iprop(False))
    (Φ₁ := fun r => iprop(
      ∃ b₀ b_pipe₂ b_main₂ b_pipe₃ b_main₃,
        ⌜r = .inl (.pair (.lit (.int 30)) (.lit (.int 40)),
          [b₀, b_pipe₂, b_main₂, b_pipe₃, b_main₃])⌝ ∗
        (∀ (w₀ w₁ : Int), wpPure ⊤
          (b₀ [.pair (.lit (.int w₀)) (.lit (.int w₁))])
          (fun outs => iprop(⌜outs = [
            .pair (.lit (.int 10)) (.lit (.int 20)),
            .pair (.lit (.int w₀)) (.lit (.int w₁)),
            .lit (.int w₀), .lit (.int w₁)]⌝))) ∗
        (∀ (p₀ p₁ c₀ : Int), wpPure ⊤
          (b_pipe₂ [.lit (.int p₀), .lit (.int p₁), .lit (.int c₀)])
          (fun outs => iprop(⌜outs = [.lit (.int p₁), .lit (.int p₀)]⌝))) ∗
        (∀ (wx wy : Int), wpPure ⊤
          (b_main₂ [.lit (.int wx), .lit (.int wy)])
          (fun outs => iprop(⌜outs = [.lit (.int wy), .lit (.int wx)]⌝))) ∗
        (∀ (p₀ p₁ c₀ : Int), wpPure ⊤
          (b_pipe₃ [.lit (.int p₀), .lit (.int p₁), .lit (.int c₀)])
          (fun outs => iprop(⌜outs = [.lit (.int p₁), .lit (.int p₀)]⌝))) ∗
        (∀ (wx wy : Int), wpPure ⊤
          (b_main₃ [.lit (.int wx), .lit (.int wy)])
          (fun outs => iprop(⌜outs = [.lit (.int wy), .lit (.int wx)]⌝))))))
  · iintro %res ⟨%b₀, %b_pipe₂, %b_main₂, %b_pipe₃, %b_main₃, %hres, Hb₀, Hb_pipe₂, Hb_main₂, Hb_pipe₃, Hb_main₃⟩
    subst hres
    subst hk_wp
    dsimp only
    step_wp_itree_dag
    wp_bind
    gen_wp_cont
    ispecialize Hb₀ $$ %(100 : Int) %(200 : Int)
    iapply (wpWith_wand (MSpecs := MagicSpecs.empty) (M := ⊤) (Φ_panic := iprop(False))
      (Φ₁ := fun outs => iprop(⌜outs = [
        .pair (.lit (.int 10)) (.lit (.int 20)),
        .pair (.lit (.int 100)) (.lit (.int 200)),
        .lit (.int 100), .lit (.int 200)]⌝))) $$ [Hb_pipe₂ Hb_main₂ Hb_pipe₃ Hb_main₃] Hb₀
    iintro %outs₀ %houts₀
    subst houts₀
    subst hk_wp
    dsimp only
    step_wp_itree_dag
    wp_bind
    gen_wp_cont
    ispecialize Hb_pipe₂ $$ %(10 : Int) %(100 : Int) %(100 : Int)
    iapply (wpWith_wand (MSpecs := MagicSpecs.empty) (M := ⊤) (Φ_panic := iprop(False))
      (Φ₁ := fun outs => iprop(⌜outs = [.lit (.int 100), .lit (.int 10)]⌝)))
      $$ [Hb_main₂ Hb_pipe₃ Hb_main₃] Hb_pipe₂
    iintro %outs_p2 %houts_p2
    subst houts_p2
    subst hk_wp
    dsimp only
    step_wp_itree_dag
    wp_bind
    gen_wp_cont
    ispecialize Hb_main₂ $$ %(100 : Int) %(10 : Int)
    iapply (wpWith_wand (MSpecs := MagicSpecs.empty) (M := ⊤) (Φ_panic := iprop(False))
      (Φ₁ := fun outs => iprop(⌜outs = [.lit (.int 10), .lit (.int 100)]⌝)))
      $$ [Hb_pipe₃ Hb_main₃] Hb_main₂
    iintro %outs_m2 %houts_m2
    subst houts_m2
    subst hk_wp
    dsimp only
    step_wp_itree_dag
    wp_bind
    gen_wp_cont
    ispecialize Hb_pipe₃ $$ %(20 : Int) %(200 : Int) %(200 : Int)
    iapply (wpWith_wand (MSpecs := MagicSpecs.empty) (M := ⊤) (Φ_panic := iprop(False))
      (Φ₁ := fun outs => iprop(⌜outs = [.lit (.int 200), .lit (.int 20)]⌝)))
      $$ [Hb_main₃] Hb_pipe₃
    iintro %outs_p3 %houts_p3
    subst houts_p3
    subst hk_wp
    dsimp only
    step_wp_itree_dag
    wp_bind
    gen_wp_cont
    ispecialize Hb_main₃ $$ %(200 : Int) %(20 : Int)
    iapply (wpWith_wand (MSpecs := MagicSpecs.empty) (M := ⊤) (Φ_panic := iprop(False))
      (Φ₁ := fun outs => iprop(⌜outs = [.lit (.int 20), .lit (.int 200)]⌝)))
      $$ [] Hb_main₃
    iintro %outs_m3 %houts_m3
    subst houts_m3
    subst hk_wp
    dsimp only
    step_wp_itree_dag
  · iapply (hwp_choose 10 20 30 40)

theorem mainChooseMutPair_adequate (f_sem_choose : FnSem EmptyE)
    (hbc_choose : BorrowChecksSafeNested (mainChooseMutPairLinkedProg f_sem_choose).toSymbolicProg
      (mainChooseMutPairLinkedProg f_sem_choose).fnEnv chooseMutPairSafeDecl.toSymbolicFunDecl f_sem_choose)
    (hwp_choose : ∀ [_root_.Iris.InvGS_gen .hasLC LLBC.Iris.LLBCS] (ax bx cy dy : Int),
      ⊢@{IProp LLBC.Iris.LLBCS}
        wpPure ⊤ (f_sem_choose [.lit (.bool false),
            .pair (.lit (.int ax)) (.lit (.int bx)),
            .pair (.lit (.int cy)) (.lit (.int dy))]) (fun r => iprop(
          ∃ b₀ b_pipe₂ b_main₂ b_pipe₃ b_main₃,
            ⌜r = .inl (.pair (.lit (.int cy)) (.lit (.int dy)),
              [b₀, b_pipe₂, b_main₂, b_pipe₃, b_main₃])⌝ ∗
            (∀ (w₀ w₁ : Int), wpPure ⊤
              (b₀ [.pair (.lit (.int w₀)) (.lit (.int w₁))])
              (fun outs => iprop(⌜outs = [
                .pair (.lit (.int ax)) (.lit (.int bx)),
                .pair (.lit (.int w₀)) (.lit (.int w₁)),
                .lit (.int w₀), .lit (.int w₁)]⌝))) ∗
            (∀ (p₀ p₁ c₀ : Int), wpPure ⊤
              (b_pipe₂ [.lit (.int p₀), .lit (.int p₁), .lit (.int c₀)])
              (fun outs => iprop(⌜outs = [.lit (.int p₁), .lit (.int p₀)]⌝))) ∗
            (∀ (wx wy : Int), wpPure ⊤
              (b_main₂ [.lit (.int wx), .lit (.int wy)])
              (fun outs => iprop(⌜outs = [.lit (.int wy), .lit (.int wx)]⌝))) ∗
            (∀ (p₀ p₁ c₀ : Int), wpPure ⊤
              (b_pipe₃ [.lit (.int p₀), .lit (.int p₁), .lit (.int c₀)])
              (fun outs => iprop(⌜outs = [.lit (.int p₁), .lit (.int p₀)]⌝))) ∗
            (∀ (wx wy : Int), wpPure ⊤
              (b_main₃ [.lit (.int wx), .lit (.int wy)])
              (fun outs => iprop(⌜outs = [.lit (.int wy), .lit (.int wx)]⌝)))))) :
    _root_.Iris.ProgramLogic.adequate .NotStuck
      (PL.Iris.Expr.call "main_choose_mut_pair" [])
      (initPLProgRtState (mainChooseMutPairLinkedProg f_sem_choose).toPLProg)
      (fun v _ => v = .val [.lit (.int 0)]) :=
  multiCallerDag_adequate_of_wp chooseMutPairSafeDecl mainChooseMutPairDecl f_sem_choose
    mainChooseMutPairSem 0 chooseMutPairSafeDecl_wf (by decide) (by decide) (by decide) hbc_choose
    (mainChooseMutPair_borrowChecksSafeNested _) (hwp := fun [_] => mainChooseMutPair_wp f_sem_choose hwp_choose)

theorem choose_mut_pair_adequate :
    _root_.Iris.ProgramLogic.adequate .NotStuck
      (PL.Iris.Expr.call "main_choose_mut_pair" [])
      (initPLProgRtState (mainChooseMutPairLinkedProg f_sem_choose_mut_pair).toPLProg)
      (fun v _ => v = .val [.lit (.int 0)]) :=
  mainChooseMutPair_adequate f_sem_choose_mut_pair
    (chooseMutPair_borrowChecksSafeNested _ _)
    (fun [_] ax bx cy dy => chooseMutPair_wp_spec ax bx cy dy)

end LeanDev.LLBC.GenericSafeAdequacyMulti2
