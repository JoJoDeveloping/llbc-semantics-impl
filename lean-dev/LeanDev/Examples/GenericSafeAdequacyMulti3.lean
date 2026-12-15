import LeanDev.Examples.GenericSafeCallersMulti
import LeanDev.Examples.GenericSafeInstMulti
import LeanDev.Examples.NormITreeMulti

/-!
# Parametric & Closed End-to-End `PL.Iris` Adequacy for `f_mut2<'0, '1, (&'2 mut Int, &'3 mut Int)>` (`Examples/GenericSafeAdequacyMulti3.lean`)

Stage 3b-3 payoff proving both parametric and closed unconditional
`_root_.Iris.ProgramLogic.adequate .NotStuck` return-value theorems for the multi-lifetime
`f_mut2` caller `main_f_mut2_mut_pair` (`Examples/GenericSafeCallersMulti.lean`):
1. `mainFMut2MutPair_adequate` (parameterized over `f_sem_fmut2`, its `BorrowChecksSafeNested`
   proof, and its `wpPure` functional specification)
2. `f_mut2_mut_pair_adequate` (closed unconditional adequacy instantiated with
   `f_sem_fmut2_mut_pair` from `Examples/GenericSafeInstMulti.lean`, returning `0`)
-/

namespace LeanDev.LLBC.GenericSafeAdequacyMulti3

open LeanDev
open LeanDev.ITree LeanDev.ITree.Iris
open LeanDev.LLBC
open LeanDev.LLBCSharp
open LeanDev.LLBC.GenericSafeMulti
open LeanDev.LLBC.GenericSafeMultiInst
open LeanDev.LLBC.NormITreeMulti
open _root_.Iris _root_.Iris.BI _root_.Iris.ProofMode

/-! ## `(&'2 mut Int, &'3 mut Int)` Multi-Lifetime `f_mut2` Caller Adequacy -/

def mainFMut2MutPairLinkedProg (f_sem_fmut2 : FnSem EmptyE) : LinkedProgNested EmptyE :=
  let baseEnv : FnEnv EmptyE := fun nm => if nm == "f_mut2" then some f_sem_fmut2 else none
  multiCallerLinkedProg fMut2MutPairSafeDecl mainFMut2MutPairDecl f_sem_fmut2 (mainFMut2MutPairSem baseEnv)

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

private abbrev fmut2MainFd : LLBCSharp.FunDecl :=
  (SafeFunDecl.ofDecl mainFMut2MutPairDecl).toSymbolicFunDecl

set_option maxRecDepth 2048 in
private def fmut2EvalRes (f_sem_fmut2 : FnSem EmptyE) :
    List (Outcome × LLBCSharp.State) × BranchContI EmptyE (FnOutcome EmptyE) := by
  cbv_eval_only (
    let Ω₀ := (fmut2MainFd.initStateAuto?.getD ([], LLBCSharp.State.empty)).2
    match evalStmtWithPolicyITree? noPol fmut2MainFd.regions 200 mainFMut2MutPairProg
        (fun nm => if nm == "f_mut2" then some f_sem_fmut2 else none)
        (R := FnOutcome EmptyE) Ω₀ fmut2MainFd.body fmut2MainFd.retVar
        (mainFMut2MutPairProg.mayUnwind (fun _ => Bool.false)) with
    | some (Sr, Fr) => postReorgPanicBranchesITree fmut2MainFd.regions Sr Fr
    | none => ([], fun _ => none))

set_option maxRecDepth 2048 in
private def fmut2FnAbst (f_sem_fmut2 : FnSem EmptyE) :
    ContITree EmptyE (FnOutcome EmptyE) →
    ContITree EmptyE (FnOutcome EmptyE) →
    ContITree EmptyE (FnOutcome EmptyE) →
    ContITree EmptyE (FnOutcome EmptyE) →
    ContITree EmptyE (FnOutcome EmptyE) → FnSem EmptyE := by
  mk_abst_from_eval (fmut2EvalRes f_sem_fmut2) fmut2MainFd

set_option maxRecDepth 2048 in
private def fmut2KRet (_f_sem_fmut2 : FnSem EmptyE) : ContITree EmptyE (FnOutcome EmptyE) := by
  mk_ret_cont_from_eval (fmut2EvalRes _f_sem_fmut2) fmut2MainFd

set_option maxRecDepth 2048 in
private def fmut2Body (f_sem_fmut2 : FnSem EmptyE) :
    ITree (BaseE ⊕ₑ EmptyE) (FnOutcome EmptyE) := by
  mk_caller_from_parts (fmut2EvalRes f_sem_fmut2) (fmut2FnAbst f_sem_fmut2) (fmut2KRet f_sem_fmut2) fmut2MainFd

set_option maxRecDepth 2048 in
private theorem fmut2Body_eq (f_sem_fmut2 : FnSem EmptyE) :
    mainFMut2MutPairSem (fun nm => if nm == "f_mut2" then some f_sem_fmut2 else none) [] =
      fmut2Body f_sem_fmut2 := by
  rfl

set_option maxRecDepth 2048 in
private theorem mainFMut2MutPair_wp (f_sem_fmut2 : FnSem EmptyE)
    (hwp_fmut2 : ∀ [_root_.Iris.InvGS_gen .hasLC LLBC.Iris.LLBCS] (ax bx cy dy : Int),
      ⊢@{IProp LLBC.Iris.LLBCS}
        wpPure ⊤ (f_sem_fmut2 [.pair (.lit (.int ax)) (.lit (.int bx)),
            .pair (.lit (.int cy)) (.lit (.int dy))]) (fun r => iprop(
          ∃ b₀ b₁ b_pipe₂ b_main₂ b_pipe₃ b_main₃,
            ⌜r = .inl (.pair (.pair (.lit (.int ax)) (.lit (.int bx))) (.pair (.lit (.int cy)) (.lit (.int dy))),
              [b₀, b₁, b_pipe₂, b_main₂, b_pipe₃, b_main₃])⌝ ∗
            (∀ (wx₀ wx₁ : Int), wpPure ⊤
              (b₀ [.pair (.lit (.int wx₀)) (.lit (.int wx₁))])
              (fun outs => iprop(⌜outs = [
                .pair (.lit (.int wx₀)) (.lit (.int wx₁)),
                .lit (.int wx₀), .lit (.int wx₁)]⌝))) ∗
            (∀ (wy₀ wy₁ : Int), wpPure ⊤
              (b₁ [.pair (.lit (.int wy₀)) (.lit (.int wy₁))])
              (fun outs => iprop(⌜outs = [
                .pair (.lit (.int wy₀)) (.lit (.int wy₁)),
                .lit (.int wy₀), .lit (.int wy₁)]⌝))) ∗
            (∀ (p₀ p₁ c₀ c₁ : Int), wpPure ⊤
              (b_pipe₂ [.lit (.int p₀), .lit (.int p₁), .lit (.int c₀), .lit (.int c₁)])
              (fun outs => iprop(⌜outs = [.lit (.int p₀), .lit (.int p₁)]⌝))) ∗
            (∀ (wx wy : Int), wpPure ⊤
              (b_main₂ [.lit (.int wx), .lit (.int wy)])
              (fun outs => iprop(⌜outs = [.lit (.int wx), .lit (.int wy)]⌝))) ∗
            (∀ (p₀ p₁ c₀ c₁ : Int), wpPure ⊤
              (b_pipe₃ [.lit (.int p₀), .lit (.int p₁), .lit (.int c₀), .lit (.int c₁)])
              (fun outs => iprop(⌜outs = [.lit (.int p₀), .lit (.int p₁)]⌝))) ∗
            (∀ (wx wy : Int), wpPure ⊤
              (b_main₃ [.lit (.int wx), .lit (.int wy)])
              (fun outs => iprop(⌜outs = [.lit (.int wx), .lit (.int wy)]⌝))))))
    [LLBC.Iris.LLBCBaseGS .hasLC LLBC.Iris.LLBCS] :
    ⊢@{IProp LLBC.Iris.LLBCS}
      ITree.Iris.wp MagicSpecs.empty ⊤
        (mainFMut2MutPairSem (fun nm => if nm == "f_mut2" then some f_sem_fmut2 else none) [])
        (fun r => iprop(⌜Sum.casesOn r (fun ret => ret.1 = .lit (.int 0)) (fun _ => False)⌝)) := by
  istart
  rw [fmut2Body_eq f_sem_fmut2]
  dsimp only [fmut2Body, fmut2FnAbst, fmut2KRet]
  step_wp_itree_dag
  wp_step_later
  wp_bind
  gen_wp_cont
  iapply (wpWith_wand (MSpecs := MagicSpecs.empty) (M := ⊤) (Φ_panic := iprop(False))
    (Φ₁ := fun r => iprop(
      ∃ b₀ b₁ b_pipe₂ b_main₂ b_pipe₃ b_main₃,
        ⌜r = .inl (.pair (.pair (.lit (.int 10)) (.lit (.int 20))) (.pair (.lit (.int 30)) (.lit (.int 40))),
          [b₀, b₁, b_pipe₂, b_main₂, b_pipe₃, b_main₃])⌝ ∗
        (∀ (wx₀ wx₁ : Int), wpPure ⊤
          (b₀ [.pair (.lit (.int wx₀)) (.lit (.int wx₁))])
          (fun outs => iprop(⌜outs = [
            .pair (.lit (.int wx₀)) (.lit (.int wx₁)),
            .lit (.int wx₀), .lit (.int wx₁)]⌝))) ∗
        (∀ (wy₀ wy₁ : Int), wpPure ⊤
          (b₁ [.pair (.lit (.int wy₀)) (.lit (.int wy₁))])
          (fun outs => iprop(⌜outs = [
            .pair (.lit (.int wy₀)) (.lit (.int wy₁)),
            .lit (.int wy₀), .lit (.int wy₁)]⌝))) ∗
        (∀ (p₀ p₁ c₀ c₁ : Int), wpPure ⊤
          (b_pipe₂ [.lit (.int p₀), .lit (.int p₁), .lit (.int c₀), .lit (.int c₁)])
          (fun outs => iprop(⌜outs = [.lit (.int p₀), .lit (.int p₁)]⌝))) ∗
        (∀ (wx wy : Int), wpPure ⊤
          (b_main₂ [.lit (.int wx), .lit (.int wy)])
          (fun outs => iprop(⌜outs = [.lit (.int wx), .lit (.int wy)]⌝))) ∗
        (∀ (p₀ p₁ c₀ c₁ : Int), wpPure ⊤
          (b_pipe₃ [.lit (.int p₀), .lit (.int p₁), .lit (.int c₀), .lit (.int c₁)])
          (fun outs => iprop(⌜outs = [.lit (.int p₀), .lit (.int p₁)]⌝))) ∗
        (∀ (wx wy : Int), wpPure ⊤
          (b_main₃ [.lit (.int wx), .lit (.int wy)])
          (fun outs => iprop(⌜outs = [.lit (.int wx), .lit (.int wy)]⌝))))))
  · iintro %res ⟨%b₀, %b₁, %b_pipe₂, %b_main₂, %b_pipe₃, %b_main₃, %hres,
      Hb₀, Hb₁, Hb_pipe₂, Hb_main₂, Hb_pipe₃, Hb_main₃⟩
    subst hres
    subst hk_wp
    dsimp only
    step_wp_itree_dag
    wp_bind
    gen_wp_cont
    ispecialize Hb₀ $$ %(100 : Int) %(200 : Int)
    iapply (wpWith_wand (MSpecs := MagicSpecs.empty) (M := ⊤) (Φ_panic := iprop(False))
      (Φ₁ := fun outs => iprop(⌜outs = [
        .pair (.lit (.int 100)) (.lit (.int 200)),
        .lit (.int 100), .lit (.int 200)]⌝)))
      $$ [Hb₁ Hb_pipe₂ Hb_main₂ Hb_pipe₃ Hb_main₃] Hb₀
    iintro %outs₀ %houts₀
    subst houts₀
    subst hk_wp
    dsimp only
    step_wp_itree_dag
    wp_bind
    gen_wp_cont
    ispecialize Hb₁ $$ %(300 : Int) %(400 : Int)
    iapply (wpWith_wand (MSpecs := MagicSpecs.empty) (M := ⊤) (Φ_panic := iprop(False))
      (Φ₁ := fun outs => iprop(⌜outs = [
        .pair (.lit (.int 300)) (.lit (.int 400)),
        .lit (.int 300), .lit (.int 400)]⌝)))
      $$ [Hb_pipe₂ Hb_main₂ Hb_pipe₃ Hb_main₃] Hb₁
    iintro %outs₁ %houts₁
    subst houts₁
    subst hk_wp
    dsimp only
    step_wp_itree_dag
    wp_bind
    gen_wp_cont
    ispecialize Hb_pipe₂ $$ %(100 : Int) %(300 : Int) %(100 : Int) %(300 : Int)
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
      (Φ₁ := fun outs => iprop(⌜outs = [.lit (.int 100), .lit (.int 300)]⌝)))
      $$ [Hb_pipe₃ Hb_main₃] Hb_main₂
    iintro %outs_m2 %houts_m2
    subst houts_m2
    subst hk_wp
    dsimp only
    step_wp_itree_dag
    wp_bind
    gen_wp_cont
    ispecialize Hb_pipe₃ $$ %(200 : Int) %(400 : Int) %(200 : Int) %(400 : Int)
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
      (Φ₁ := fun outs => iprop(⌜outs = [.lit (.int 200), .lit (.int 400)]⌝)))
      $$ [] Hb_main₃
    iintro %outs_m3 %houts_m3
    subst houts_m3
    subst hk_wp
    dsimp only
    step_wp_itree_dag
  · iapply (hwp_fmut2 10 20 30 40)

theorem mainFMut2MutPair_adequate (f_sem_fmut2 : FnSem EmptyE)
    (hbc_fmut2 : BorrowChecksSafeNested (mainFMut2MutPairLinkedProg f_sem_fmut2).toSymbolicProg
      (mainFMut2MutPairLinkedProg f_sem_fmut2).fnEnv fMut2MutPairSafeDecl.toSymbolicFunDecl f_sem_fmut2)
    (hwp_fmut2 : ∀ [_root_.Iris.InvGS_gen .hasLC LLBC.Iris.LLBCS] (ax bx cy dy : Int),
      ⊢@{IProp LLBC.Iris.LLBCS}
        wpPure ⊤ (f_sem_fmut2 [.pair (.lit (.int ax)) (.lit (.int bx)),
            .pair (.lit (.int cy)) (.lit (.int dy))]) (fun r => iprop(
          ∃ b₀ b₁ b_pipe₂ b_main₂ b_pipe₃ b_main₃,
            ⌜r = .inl (.pair (.pair (.lit (.int ax)) (.lit (.int bx))) (.pair (.lit (.int cy)) (.lit (.int dy))),
              [b₀, b₁, b_pipe₂, b_main₂, b_pipe₃, b_main₃])⌝ ∗
            (∀ (wx₀ wx₁ : Int), wpPure ⊤
              (b₀ [.pair (.lit (.int wx₀)) (.lit (.int wx₁))])
              (fun outs => iprop(⌜outs = [
                .pair (.lit (.int wx₀)) (.lit (.int wx₁)),
                .lit (.int wx₀), .lit (.int wx₁)]⌝))) ∗
            (∀ (wy₀ wy₁ : Int), wpPure ⊤
              (b₁ [.pair (.lit (.int wy₀)) (.lit (.int wy₁))])
              (fun outs => iprop(⌜outs = [
                .pair (.lit (.int wy₀)) (.lit (.int wy₁)),
                .lit (.int wy₀), .lit (.int wy₁)]⌝))) ∗
            (∀ (p₀ p₁ c₀ c₁ : Int), wpPure ⊤
              (b_pipe₂ [.lit (.int p₀), .lit (.int p₁), .lit (.int c₀), .lit (.int c₁)])
              (fun outs => iprop(⌜outs = [.lit (.int p₀), .lit (.int p₁)]⌝))) ∗
            (∀ (wx wy : Int), wpPure ⊤
              (b_main₂ [.lit (.int wx), .lit (.int wy)])
              (fun outs => iprop(⌜outs = [.lit (.int wx), .lit (.int wy)]⌝))) ∗
            (∀ (p₀ p₁ c₀ c₁ : Int), wpPure ⊤
              (b_pipe₃ [.lit (.int p₀), .lit (.int p₁), .lit (.int c₀), .lit (.int c₁)])
              (fun outs => iprop(⌜outs = [.lit (.int p₀), .lit (.int p₁)]⌝))) ∗
            (∀ (wx wy : Int), wpPure ⊤
              (b_main₃ [.lit (.int wx), .lit (.int wy)])
              (fun outs => iprop(⌜outs = [.lit (.int wx), .lit (.int wy)]⌝)))))) :
    _root_.Iris.ProgramLogic.adequate .NotStuck
      (PL.Iris.Expr.call "main_f_mut2_mut_pair" [])
      (initPLProgRtState (mainFMut2MutPairLinkedProg f_sem_fmut2).toPLProg)
      (fun v _ => v = .val [.lit (.int 0)]) :=
  multiCallerDag_adequate_of_wp fMut2MutPairSafeDecl mainFMut2MutPairDecl f_sem_fmut2
    mainFMut2MutPairSem 0 fMut2MutPairSafeDecl_wf (by decide) (by decide) (by decide) hbc_fmut2
    (mainFMut2MutPair_borrowChecksSafeNested _) (hwp := fun [_] => mainFMut2MutPair_wp f_sem_fmut2 hwp_fmut2)

theorem f_mut2_mut_pair_adequate :
    _root_.Iris.ProgramLogic.adequate .NotStuck
      (PL.Iris.Expr.call "main_f_mut2_mut_pair" [])
      (initPLProgRtState (mainFMut2MutPairLinkedProg f_sem_fmut2_mut_pair).toPLProg)
      (fun v _ => v = .val [.lit (.int 0)]) :=
  mainFMut2MutPair_adequate f_sem_fmut2_mut_pair
    (fMut2MutPair_borrowChecksSafeNested _ _)
    (fun [_] ax bx cy dy => fMut2MutPair_wp_spec ax bx cy dy)

end LeanDev.LLBC.GenericSafeAdequacyMulti3
