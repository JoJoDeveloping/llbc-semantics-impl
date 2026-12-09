import LeanDev.Examples.GenericSafeCallers
import LeanDev.Examples.Lib.Cell
import LeanDev.Examples.NormITreeLhs
import LeanDev.UnsafeAutomation
import LeanDev.ITree.Iris.Tactics

/-!
# Parametric End-to-End `PL.Iris` Adequacy for Pure & `Cell<Int>` Callers (`Examples/GenericSafeAdequacyPure.lean`)

Proves end-to-end `_root_.Iris.ProgramLogic.adequate .NotStuck` return-value theorems
for all 12 callers in `Examples/GenericSafeCallers.lean` (8 Pure `Int` / `&'2 mut Int`
callers and 4 `Cell<Int>` callers), parameterized over the monomorphized callee's
`f_sem_callee`, its `BorrowChecksSafeNested` proof, and a tau/bind-insensitive
`wpWith` / `wpPure` functional specification.
-/

namespace LeanDev.LLBC.GenericSafeAdequacyPure

open LeanDev
open LeanDev.ITree LeanDev.ITree.Iris
open LeanDev.LLBC
open LeanDev.LLBCSharp
open LeanDev.LLBCSharp.Generic LeanDev.LLBCSharp.Generic.Decls
open LeanDev.LLBC.UnsafeCellLib
open LeanDev.LLBC.CellLib
open LeanDev.LLBC.GenericSafeExterns
open LeanDev.LLBC.GenericSafeCallers
open _root_.Iris _root_.Iris.BI _root_.Iris.ProofMode

/-! ## Section 1: Pure `fnEnv` / `Prog` Congruence & WP Continuation Helpers -/

elab "gen_wp_cont" : tactic => Lean.Elab.Tactic.withMainContext do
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

macro "step_wp_itree" : tactic =>
  `(tactic| ((conv => arg 2; arg 3; norm_itree_lhs); try wp_pures))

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

private def pureCallerLinkedProg (callee : SafeFunDecl) (mainFd : LLBC.FunDecl)
    (f_sem_callee : FnSem EmptyE) (f_sem_main : FnSem EmptyE) : LinkedProgNested EmptyE :=
  { externFuns := []
    safeFuns := [callee, SafeFunDecl.ofDecl mainFd]
    safeFnEnv := fun nm =>
      if nm == callee.decl.name then some f_sem_callee
      else if nm == mainFd.name then some f_sem_main
      else none }

private theorem pureCallerLinkedProg_nodup {callee : SafeFunDecl} {mainFd : LLBC.FunDecl}
    {f_sem_callee f_sem_main : FnSem EmptyE} (hne : callee.decl.name ≠ mainFd.name) :
    ((pureCallerLinkedProg callee mainFd f_sem_callee f_sem_main).allSigs.map (·.name)).Nodup := by
  simp [pureCallerLinkedProg, LinkedProgNested.allSigs, LLBC.FunDecl.sig, hne]

private theorem pureCallerLinkedProg_safe_wf {callee : SafeFunDecl} {mainFd : LLBC.FunDecl}
    {f_sem_callee f_sem_main : FnSem EmptyE}
    (hc : funDeclNestedSigWF callee.toSymbolicFunDecl = true)
    (hm : funDeclNestedSigWF (SafeFunDecl.ofDecl mainFd).toSymbolicFunDecl = true) :
    ∀ fd ∈ (pureCallerLinkedProg callee mainFd f_sem_callee f_sem_main).safeFuns,
      funDeclNestedSigWF fd.toSymbolicFunDecl = true := by
  intro fd hfd
  simp only [pureCallerLinkedProg, List.mem_cons, List.not_mem_nil, or_false] at hfd
  rcases hfd with rfl | rfl <;> assumption

private theorem pureCallerLinkedProg_safe_dag_wf {callee : SafeFunDecl} {mainFd : LLBC.FunDecl}
    {f_sem_callee f_sem_main : FnSem EmptyE}
    (hc : funDeclDagSigWF callee.toSymbolicFunDecl = true)
    (hm : funDeclDagSigWF (SafeFunDecl.ofDecl mainFd).toSymbolicFunDecl = true) :
    ∀ fd ∈ (pureCallerLinkedProg callee mainFd f_sem_callee f_sem_main).safeFuns,
      funDeclDagSigWF fd.toSymbolicFunDecl = true := by
  intro fd hfd
  simp only [pureCallerLinkedProg, List.mem_cons, List.not_mem_nil, or_false] at hfd
  rcases hfd with rfl | rfl <;> assumption

private theorem pureCaller_adequate_of_wp
    (callee : SafeFunDecl) (mainFd : LLBC.FunDecl)
    (f_sem_callee : FnSem EmptyE)
    (mainSem : FnEnv EmptyE → FnSem EmptyE)
    (n : Int)
    (hcallee_wf : funDeclNestedSigWF callee.toSymbolicFunDecl = true)
    (hmain_wf : funDeclNestedSigWF (SafeFunDecl.ofDecl mainFd).toSymbolicFunDecl = true)
    (hne : callee.decl.name ≠ mainFd.name)
    (hcalled : (SafeFunDecl.ofDecl mainFd).toSymbolicFunDecl.body.calledFuns = [callee.decl.name])
    (hbc_callee : BorrowChecksSafeNested
      (pureCallerLinkedProg callee mainFd f_sem_callee
        (mainSem (fun nm => if nm == callee.decl.name then some f_sem_callee else none))).toSymbolicProg
      (pureCallerLinkedProg callee mainFd f_sem_callee
        (mainSem (fun nm => if nm == callee.decl.name then some f_sem_callee else none))).fnEnv
      callee.toSymbolicFunDecl f_sem_callee)
    (hbc_main : let baseEnv : FnEnv EmptyE := fun nm => if nm == callee.decl.name then some f_sem_callee else none
      BorrowChecksSafeNested
        (pureCallerLinkedProg callee mainFd f_sem_callee (mainSem baseEnv)).toSymbolicProg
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
    let lp := pureCallerLinkedProg callee mainFd f_sem_callee (mainSem baseEnv)
    _root_.Iris.ProgramLogic.adequate .NotStuck
      (PL.Iris.Expr.call mainFd.name [])
      (initPLProgRtState lp.toPLProg)
      (fun v _ => v = .val [.lit (.int n)]) := by
  intro baseEnv lp
  have hbc : ∀ fd ∈ lp.safeFuns, ∃ f_sem, lp.fnEnv fd.decl.name = some f_sem ∧
      BorrowChecksSafeNested lp.toSymbolicProg lp.fnEnv fd.toSymbolicFunDecl f_sem := by
    intro fd hfd
    simp only [lp, pureCallerLinkedProg, List.mem_cons, List.not_mem_nil, or_false] at hfd
    rcases hfd with rfl | rfl
    · exact ⟨f_sem_callee, by simp [lp, pureCallerLinkedProg, LinkedProgNested.fnEnv], hbc_callee⟩
    · refine ⟨mainSem baseEnv, by simp [lp, pureCallerLinkedProg, LinkedProgNested.fnEnv, hne.symm], ?_⟩
      refine borrowChecksSafeNested_congr_fnEnv (fun fn hmem => ?_) hbc_main
      rw [hcalled] at hmem
      simp only [List.mem_singleton] at hmem
      subst hmem
      simp [lp, pureCallerLinkedProg, LinkedProgNested.fnEnv, baseEnv]
  have hsafe : ∀ [LLBC.Iris.LLBCBaseGS .hasLC LLBC.Iris.LLBCS],
      SafeFnBodySoundNestedProp .NotStuck LLBC.Iris.LLBCS lp
        (fun _ => MagicSpecs.empty (hlc := .hasLC) (GF := LLBC.Iris.LLBCS)) :=
    fun [_] => safeFnBodySoundNestedProp_of_stage1b _ (fun _ h => nomatch h)
      (pureCallerLinkedProg_safe_wf hcallee_wf hmain_wf) hbc
  refine pl_adequate_lit_of_linkedProgNested_wp_gen (GF := LLBC.Iris.LLBCS) (lp := lp)
    (pureCallerLinkedProg_nodup hne) (fun _ h => nomatch h) hbc (.int n)
    (sig := mainFd.sig) (by simp [lp, LinkedProgNested.findSig?, pureCallerLinkedProg, LinkedProgNested.allSigs, LLBC.FunDecl.sig, hne])
    hparams hnb (f_sem := mainSem baseEnv)
    (by simp [lp, pureCallerLinkedProg, LinkedProgNested.fnEnv, hne.symm])
    (fun [_] _ => ?_) hout
  imodintro; iexists (fun _ => MagicSpecs.empty)
  isplitl []
  · ipureintro; exact ⟨hsafe, fun _ h => nomatch h⟩
  · exact @hwp _

private theorem pureCallerDag_adequate_of_wp
    (callee : SafeFunDecl) (mainFd : LLBC.FunDecl)
    (f_sem_callee : FnSem EmptyE)
    (mainSem : FnEnv EmptyE → FnSem EmptyE)
    (n : Int)
    (hcallee_wf : funDeclDagSigWF callee.toSymbolicFunDecl = true)
    (hmain_wf : funDeclDagSigWF (SafeFunDecl.ofDecl mainFd).toSymbolicFunDecl = true)
    (hne : callee.decl.name ≠ mainFd.name)
    (hcalled : (SafeFunDecl.ofDecl mainFd).toSymbolicFunDecl.body.calledFuns = [callee.decl.name])
    (hbc_callee : BorrowChecksSafeNested
      (pureCallerLinkedProg callee mainFd f_sem_callee
        (mainSem (fun nm => if nm == callee.decl.name then some f_sem_callee else none))).toSymbolicProg
      (pureCallerLinkedProg callee mainFd f_sem_callee
        (mainSem (fun nm => if nm == callee.decl.name then some f_sem_callee else none))).fnEnv
      callee.toSymbolicFunDecl f_sem_callee)
    (hbc_main : let baseEnv : FnEnv EmptyE := fun nm => if nm == callee.decl.name then some f_sem_callee else none
      BorrowChecksSafeNested
        (pureCallerLinkedProg callee mainFd f_sem_callee (mainSem baseEnv)).toSymbolicProg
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
    let lp := pureCallerLinkedProg callee mainFd f_sem_callee (mainSem baseEnv)
    _root_.Iris.ProgramLogic.adequate .NotStuck
      (PL.Iris.Expr.call mainFd.name [])
      (initPLProgRtState lp.toPLProg)
      (fun v _ => v = .val [.lit (.int n)]) := by
  intro baseEnv lp
  have hbc : ∀ fd ∈ lp.safeFuns, ∃ f_sem, lp.fnEnv fd.decl.name = some f_sem ∧
      BorrowChecksSafeNested lp.toSymbolicProg lp.fnEnv fd.toSymbolicFunDecl f_sem := by
    intro fd hfd
    simp only [lp, pureCallerLinkedProg, List.mem_cons, List.not_mem_nil, or_false] at hfd
    rcases hfd with rfl | rfl
    · exact ⟨f_sem_callee, by simp [lp, pureCallerLinkedProg, LinkedProgNested.fnEnv], hbc_callee⟩
    · refine ⟨mainSem baseEnv, by simp [lp, pureCallerLinkedProg, LinkedProgNested.fnEnv, hne.symm], ?_⟩
      refine borrowChecksSafeNested_congr_fnEnv (fun fn hmem => ?_) hbc_main
      rw [hcalled] at hmem
      simp only [List.mem_singleton] at hmem
      subst hmem
      simp [lp, pureCallerLinkedProg, LinkedProgNested.fnEnv, baseEnv]
  have hsafe : ∀ [LLBC.Iris.LLBCBaseGS .hasLC LLBC.Iris.LLBCS],
      SafeFnBodySoundNestedProp .NotStuck LLBC.Iris.LLBCS lp
        (fun _ => MagicSpecs.empty (hlc := .hasLC) (GF := LLBC.Iris.LLBCS)) :=
    fun [_] => safeFnBodySoundNestedProp_of_dag _ (fun _ h => nomatch h)
      (pureCallerLinkedProg_safe_dag_wf hcallee_wf hmain_wf) hbc
  refine pl_adequate_lit_of_linkedProgNested_wp_gen (GF := LLBC.Iris.LLBCS) (lp := lp)
    (pureCallerLinkedProg_nodup hne) (fun _ h => nomatch h) hbc (.int n)
    (sig := mainFd.sig) (by simp [lp, LinkedProgNested.findSig?, pureCallerLinkedProg, LinkedProgNested.allSigs, LLBC.FunDecl.sig, hne])
    hparams hnb (f_sem := mainSem baseEnv)
    (by simp [lp, pureCallerLinkedProg, LinkedProgNested.fnEnv, hne.symm])
    (fun [_] _ => ?_) hout
  imodintro; iexists (fun _ => MagicSpecs.empty)
  isplitl []
  · ipureintro; exact ⟨hsafe, fun _ h => nomatch h⟩
  · exact @hwp _

/-! ## Section 2: Pure `Int` & `&'2 mut Int` Callers (8) -/

def mainIdIntLinkedProg (f_sem_id : FnSem EmptyE) : LinkedProgNested EmptyE :=
  let baseEnv : FnEnv EmptyE := fun nm => if nm == "id" then some f_sem_id else none
  pureCallerLinkedProg idIntSafeDecl mainIdIntDecl f_sem_id (mainIdIntSem baseEnv)

theorem mainIdInt_adequate (f_sem_id : FnSem EmptyE)
    (hbc_id : BorrowChecksSafeNested (mainIdIntLinkedProg f_sem_id).toSymbolicProg
      (mainIdIntLinkedProg f_sem_id).fnEnv idIntSafeDecl.toSymbolicFunDecl f_sem_id)
    (hwp_id : ∀ [_root_.Iris.InvGS_gen .hasLC LLBC.Iris.LLBCS] (v : Int),
      ⊢@{IProp LLBC.Iris.LLBCS}
        wpPure ⊤ (f_sem_id [.lit (.int v)]) (fun r => iprop(⌜r.1 = .lit (.int v)⌝))) :
    _root_.Iris.ProgramLogic.adequate .NotStuck
      (PL.Iris.Expr.call "main_id_int" [])
      (initPLProgRtState (mainIdIntLinkedProg f_sem_id).toPLProg)
      (fun v _ => v = .val [.lit (.int 42)]) := by
  refine pureCaller_adequate_of_wp idIntSafeDecl mainIdIntDecl f_sem_id mainIdIntSem
    42 idIntSafeDecl_wf (by decide) (by decide) (by decide) hbc_id
    (mainIdInt_borrowChecksSafeNested _) (hwp := fun [_] => ?_)
  istart
  unfold mainIdIntSem
  conv => arg 2; arg 3; congr; · whnf
  dsimp only [Option.get]
  step_wp_itree
  wp_step_later
  wp_bind
  iapply (wpWith_wand (MSpecs := MagicSpecs.empty) (M := ⊤) (Φ_panic := iprop(False))
    (Φ₁ := fun r => iprop(⌜r.1 = .lit (.int 42)⌝)))
  · iintro %res %hres
    rcases res with ⟨rv, bs⟩
    dsimp only at hres
    subst hres
    step_wp_itree
  · iapply (hwp_id 42)

def mainIdMutIntLinkedProg (f_sem_id : FnSem EmptyE) : LinkedProgNested EmptyE :=
  let baseEnv : FnEnv EmptyE := fun nm => if nm == "id" then some f_sem_id else none
  pureCallerLinkedProg idMutIntSafeDecl mainIdMutIntDecl f_sem_id (mainIdMutIntSem baseEnv)

theorem mainIdMutInt_adequate (f_sem_id : FnSem EmptyE)
    (hbc_id : BorrowChecksSafeNested (mainIdMutIntLinkedProg f_sem_id).toSymbolicProg
      (mainIdMutIntLinkedProg f_sem_id).fnEnv idMutIntSafeDecl.toSymbolicFunDecl f_sem_id)
    (hwp_id : ∀ [_root_.Iris.InvGS_gen .hasLC LLBC.Iris.LLBCS] (v : Int),
      ⊢@{IProp LLBC.Iris.LLBCS}
        wpPure ⊤ (f_sem_id [.lit (.int v)]) (fun r => iprop(
          ⌜r.1 = .lit (.int v)⌝ ∗
          ∃ back, ⌜r.2 = [back]⌝ ∗
            (∀ z : Int, wpPure ⊤ (back [.lit (.int z)]) (fun outs => iprop(⌜outs = [.lit (.int z)]⌝)))))) :
    _root_.Iris.ProgramLogic.adequate .NotStuck
      (PL.Iris.Expr.call "main_id_mut_int" [])
      (initPLProgRtState (mainIdMutIntLinkedProg f_sem_id).toPLProg)
      (fun v _ => v = .val [.lit (.int 42)]) := by
  refine pureCaller_adequate_of_wp idMutIntSafeDecl mainIdMutIntDecl f_sem_id mainIdMutIntSem
    42 idMutIntSafeDecl_wf (by decide) (by decide) (by decide) hbc_id
    (mainIdMutInt_borrowChecksSafeNested _) (hwp := fun [_] => ?_)
  istart
  unfold mainIdMutIntSem
  conv => arg 2; arg 3; congr; · whnf
  dsimp only [Option.get]
  step_wp_itree
  wp_step_later
  wp_bind
  iapply (wpWith_wand (MSpecs := MagicSpecs.empty) (M := ⊤) (Φ_panic := iprop(False))
    (Φ₁ := fun r => iprop(⌜r.1 = .lit (.int 10)⌝ ∗
      ∃ back, ⌜r.2 = [back]⌝ ∗
        (∀ z : Int, wpPure ⊤ (back [.lit (.int z)]) (fun outs => iprop(⌜outs = [.lit (.int z)]⌝))))))
  · iintro %res ⟨%hres, %back, %hbacks, Hback⟩
    rcases res with ⟨rv, bs⟩
    dsimp only at hres hbacks
    subst hres; subst hbacks
    step_wp_itree
    wp_bind
    ispecialize Hback $$ %(42 : Int)
    iapply (wpWith_wand (MSpecs := MagicSpecs.empty) (M := ⊤) (Φ_panic := iprop(False))
      (Φ₁ := fun outs => iprop(⌜outs = [.lit (.int 42)]⌝))) $$ [] Hback
    iintro %outs %houts
    subst houts
    step_wp_itree
  · iapply (hwp_id 10)

def mainSwapIntLinkedProg (f_sem_swap : FnSem EmptyE) : LinkedProgNested EmptyE :=
  let baseEnv : FnEnv EmptyE := fun nm => if nm == "swap" then some f_sem_swap else none
  pureCallerLinkedProg swapIntSafeDecl mainSwapIntDecl f_sem_swap (mainSwapIntSem baseEnv)

theorem mainSwapInt_adequate (f_sem_swap : FnSem EmptyE)
    (hbc_swap : BorrowChecksSafeNested (mainSwapIntLinkedProg f_sem_swap).toSymbolicProg
      (mainSwapIntLinkedProg f_sem_swap).fnEnv swapIntSafeDecl.toSymbolicFunDecl f_sem_swap)
    (hwp_swap : ∀ [_root_.Iris.InvGS_gen .hasLC LLBC.Iris.LLBCS] (vx vy : Int),
      ⊢@{IProp LLBC.Iris.LLBCS}
        wpPure ⊤ (f_sem_swap [.lit (.int vx), .lit (.int vy)]) (fun r => iprop(
          ⌜r.1 = .pair (.lit (.int vy)) (.lit (.int vx))⌝ ∗
          ∃ back, ⌜r.2 = [back]⌝ ∗
            (∀ (wx : Int) (wy : Int), wpPure ⊤ (back [.lit (.int wx), .lit (.int wy)])
              (fun outs => iprop(⌜outs = [.lit (.int wy), .lit (.int wx)]⌝)))))) :
    _root_.Iris.ProgramLogic.adequate .NotStuck
      (PL.Iris.Expr.call "main_swap_int" [])
      (initPLProgRtState (mainSwapIntLinkedProg f_sem_swap).toPLProg)
      (fun v _ => v = .val [.lit (.int 100)]) := by
  refine pureCaller_adequate_of_wp swapIntSafeDecl mainSwapIntDecl f_sem_swap mainSwapIntSem
    100 swapIntSafeDecl_wf (by decide) (by decide) (by decide) hbc_swap
    (mainSwapInt_borrowChecksSafeNested _) (hwp := fun [_] => ?_)
  istart
  unfold mainSwapIntSem
  conv => arg 2; arg 3; congr; · whnf
  dsimp only [Option.get]
  step_wp_itree
  wp_step_later
  wp_bind
  iapply (wpWith_wand (MSpecs := MagicSpecs.empty) (M := ⊤) (Φ_panic := iprop(False))
    (Φ₁ := fun r => iprop(⌜r.1 = .pair (.lit (.int 20)) (.lit (.int 10))⌝ ∗
      ∃ back, ⌜r.2 = [back]⌝ ∗
        (∀ (wx : Int) (wy : Int), wpPure ⊤ (back [.lit (.int wx), .lit (.int wy)])
          (fun outs => iprop(⌜outs = [.lit (.int wy), .lit (.int wx)]⌝))))))
  · iintro %res ⟨%hres, %back, %hbacks, Hback⟩
    rcases res with ⟨rv, bs⟩
    dsimp only at hres hbacks
    subst hres; subst hbacks
    step_wp_itree
    wp_bind
    ispecialize Hback $$ %(100 : Int) %(200 : Int)
    iapply (wpWith_wand (MSpecs := MagicSpecs.empty) (M := ⊤) (Φ_panic := iprop(False))
      (Φ₁ := fun outs => iprop(⌜outs = [.lit (.int 200), .lit (.int 100)]⌝))) $$ [] Hback
    iintro %outs %houts
    subst houts
    step_wp_itree
  · iapply (hwp_swap 10 20)

def mainSwapMutIntLinkedProg (f_sem_swap : FnSem EmptyE) : LinkedProgNested EmptyE :=
  let baseEnv : FnEnv EmptyE := fun nm => if nm == "swap" then some f_sem_swap else none
  pureCallerLinkedProg swapMutIntSafeDecl mainSwapMutIntDecl f_sem_swap (mainSwapMutIntSem baseEnv)

theorem mainSwapMutInt_adequate (f_sem_swap : FnSem EmptyE)
    (hbc_swap : BorrowChecksSafeNested (mainSwapMutIntLinkedProg f_sem_swap).toSymbolicProg
      (mainSwapMutIntLinkedProg f_sem_swap).fnEnv swapMutIntSafeDecl.toSymbolicFunDecl f_sem_swap)
    (hwp_swap : ∀ [_root_.Iris.InvGS_gen .hasLC LLBC.Iris.LLBCS] (vx vy : Int),
      ⊢@{IProp LLBC.Iris.LLBCS}
        wpPure ⊤ (f_sem_swap [.lit (.int vx), .lit (.int vy)]) (fun r => iprop(
          ⌜r.1 = .pair (.lit (.int vy)) (.lit (.int vx))⌝ ∗
          ∃ b₀ b_pipe b_main, ⌜r.2 = [b₀, b_pipe, b_main]⌝ ∗
            (∀ (u₀ : Int) (u₁ : Int), wpPure ⊤ (b₀ [.lit (.int u₀), .lit (.int u₁)])
              (fun outs => iprop(⌜outs = [.lit (.int u₁), .lit (.int u₀), .lit (.int u₀), .lit (.int u₁)]⌝))) ∗
            (∀ (p₀ : Int) (p₁ : Int) (c₀ : Int) (c₁ : Int), wpPure ⊤ (b_pipe [.lit (.int p₀), .lit (.int p₁), .lit (.int c₀), .lit (.int c₁)])
              (fun outs => iprop(⌜outs = [.lit (.int p₁), .lit (.int p₀)]⌝))) ∗
            (∀ (wx : Int) (wy : Int), wpPure ⊤ (b_main [.lit (.int wx), .lit (.int wy)])
              (fun outs => iprop(⌜outs = [.lit (.int wy), .lit (.int wx)]⌝)))))) :
    _root_.Iris.ProgramLogic.adequate .NotStuck
      (PL.Iris.Expr.call "main_swap_mut_int" [])
      (initPLProgRtState (mainSwapMutIntLinkedProg f_sem_swap).toPLProg)
      (fun v _ => v = .val [.lit (.int 100)]) := by
  refine pureCallerDag_adequate_of_wp swapMutIntSafeDecl mainSwapMutIntDecl f_sem_swap mainSwapMutIntSem
    100 swapMutIntSafeDecl_wf (by decide) (by decide) (by decide) hbc_swap
    (mainSwapMutInt_borrowChecksSafeNested _) (hwp := fun [_] => ?_)
  istart
  unfold mainSwapMutIntSem
  conv => arg 2; arg 3; congr; · whnf
  dsimp only [Option.get]
  step_wp_itree
  wp_step_later
  wp_bind
  iapply (wpWith_wand (MSpecs := MagicSpecs.empty) (M := ⊤) (Φ_panic := iprop(False))
    (Φ₁ := fun r => iprop(⌜r.1 = .pair (.lit (.int 20)) (.lit (.int 10))⌝ ∗
      ∃ b₀ b_pipe b_main, ⌜r.2 = [b₀, b_pipe, b_main]⌝ ∗
        (∀ (u₀ : Int) (u₁ : Int), wpPure ⊤ (b₀ [.lit (.int u₀), .lit (.int u₁)])
          (fun outs => iprop(⌜outs = [.lit (.int u₁), .lit (.int u₀), .lit (.int u₀), .lit (.int u₁)]⌝))) ∗
        (∀ (p₀ : Int) (p₁ : Int) (c₀ : Int) (c₁ : Int), wpPure ⊤ (b_pipe [.lit (.int p₀), .lit (.int p₁), .lit (.int c₀), .lit (.int c₁)])
          (fun outs => iprop(⌜outs = [.lit (.int p₁), .lit (.int p₀)]⌝))) ∗
        (∀ (wx : Int) (wy : Int), wpPure ⊤ (b_main [.lit (.int wx), .lit (.int wy)])
          (fun outs => iprop(⌜outs = [.lit (.int wy), .lit (.int wx)]⌝))))))
  · iintro %res ⟨%hres, %b₀, %b_pipe, %b_main, %hbacks, Hb₀, Hb_pipe, Hb_main⟩
    rcases res with ⟨rv, bs⟩
    dsimp only at hres hbacks
    subst hres; subst hbacks
    step_wp_itree
    wp_bind
    ispecialize Hb₀ $$ %(100 : Int) %(200 : Int)
    iapply (wpWith_wand (MSpecs := MagicSpecs.empty) (M := ⊤) (Φ_panic := iprop(False))
      (Φ₁ := fun outs => iprop(⌜outs = [.lit (.int 200), .lit (.int 100), .lit (.int 100), .lit (.int 200)]⌝)))
      $$ [Hb_pipe Hb_main] Hb₀
    iintro %outs₀ %houts₀
    subst houts₀
    step_wp_itree
    wp_bind
    ispecialize Hb_pipe $$ %(200 : Int) %(100 : Int) %(100 : Int) %(200 : Int)
    iapply (wpWith_wand (MSpecs := MagicSpecs.empty) (M := ⊤) (Φ_panic := iprop(False))
      (Φ₁ := fun outs => iprop(⌜outs = [.lit (.int 100), .lit (.int 200)]⌝))) $$ [Hb_main] Hb_pipe
    iintro %outs₁ %houts₁
    subst houts₁
    step_wp_itree
    wp_bind
    ispecialize Hb_main $$ %(100 : Int) %(200 : Int)
    iapply (wpWith_wand (MSpecs := MagicSpecs.empty) (M := ⊤) (Φ_panic := iprop(False))
      (Φ₁ := fun outs => iprop(⌜outs = [.lit (.int 200), .lit (.int 100)]⌝))) $$ [] Hb_main
    iintro %outs₂ %houts₂
    subst houts₂
    step_wp_itree
  · iapply (hwp_swap 10 20)

def mainChooseIntLinkedProg (f_sem_choose : FnSem EmptyE) : LinkedProgNested EmptyE :=
  let baseEnv : FnEnv EmptyE := fun nm => if nm == "choose" then some f_sem_choose else none
  pureCallerLinkedProg chooseIntSafeDecl mainChooseIntDecl f_sem_choose (mainChooseIntSem baseEnv)

theorem mainChooseInt_adequate (f_sem_choose : FnSem EmptyE)
    (hbc_choose : BorrowChecksSafeNested (mainChooseIntLinkedProg f_sem_choose).toSymbolicProg
      (mainChooseIntLinkedProg f_sem_choose).fnEnv chooseIntSafeDecl.toSymbolicFunDecl f_sem_choose)
    (hwp_choose : ∀ [_root_.Iris.InvGS_gen .hasLC LLBC.Iris.LLBCS] (vx : Int) (vy : Int),
      ⊢@{IProp LLBC.Iris.LLBCS}
        wpPure ⊤ (f_sem_choose [.lit (.bool true), .lit (.int vx), .lit (.int vy)]) (fun r => iprop(
          ⌜r.1 = .lit (.int vx)⌝ ∗
          ∃ back, ⌜r.2 = [back]⌝ ∗
            (∀ w : Int, wpPure ⊤ (back [.lit (.int w)])
              (fun outs => iprop(⌜outs = [.lit (.int w), .lit (.int vy)]⌝)))))) :
    _root_.Iris.ProgramLogic.adequate .NotStuck
      (PL.Iris.Expr.call "main_choose_int" [])
      (initPLProgRtState (mainChooseIntLinkedProg f_sem_choose).toPLProg)
      (fun v _ => v = .val [.lit (.int 99)]) := by
  refine pureCaller_adequate_of_wp chooseIntSafeDecl mainChooseIntDecl f_sem_choose mainChooseIntSem
    99 chooseIntSafeDecl_wf (by decide) (by decide) (by decide) hbc_choose
    (mainChooseInt_borrowChecksSafeNested _) (hwp := fun [_] => ?_)
  istart
  unfold mainChooseIntSem
  conv => arg 2; arg 3; congr; · whnf
  dsimp only [Option.get]
  step_wp_itree
  wp_step_later
  wp_bind
  iapply (wpWith_wand (MSpecs := MagicSpecs.empty) (M := ⊤) (Φ_panic := iprop(False))
    (Φ₁ := fun r => iprop(⌜r.1 = .lit (.int 10)⌝ ∗
      ∃ back, ⌜r.2 = [back]⌝ ∗
        (∀ w : Int, wpPure ⊤ (back [.lit (.int w)])
          (fun outs => iprop(⌜outs = [.lit (.int w), .lit (.int 20)]⌝))))))
  · iintro %res ⟨%hres, %back, %hbacks, Hback⟩
    rcases res with ⟨rv, bs⟩
    dsimp only at hres hbacks
    subst hres; subst hbacks
    step_wp_itree
    wp_bind
    ispecialize Hback $$ %(99 : Int)
    iapply (wpWith_wand (MSpecs := MagicSpecs.empty) (M := ⊤) (Φ_panic := iprop(False))
      (Φ₁ := fun outs => iprop(⌜outs = [.lit (.int 99), .lit (.int 20)]⌝))) $$ [] Hback
    iintro %outs %houts
    subst houts
    step_wp_itree
  · iapply (hwp_choose 10 20)

def mainFMut2IntLinkedProg (f_sem_fmut2 : FnSem EmptyE) : LinkedProgNested EmptyE :=
  let baseEnv : FnEnv EmptyE := fun nm => if nm == "f_mut2" then some f_sem_fmut2 else none
  pureCallerLinkedProg fMut2IntSafeDecl mainFMut2IntDecl f_sem_fmut2 (mainFMut2IntSem baseEnv)

theorem mainFMut2Int_adequate (f_sem_fmut2 : FnSem EmptyE)
    (hbc_fmut2 : BorrowChecksSafeNested (mainFMut2IntLinkedProg f_sem_fmut2).toSymbolicProg
      (mainFMut2IntLinkedProg f_sem_fmut2).fnEnv fMut2IntSafeDecl.toSymbolicFunDecl f_sem_fmut2)
    (hwp_fmut2 : ∀ [_root_.Iris.InvGS_gen .hasLC LLBC.Iris.LLBCS] (vx : Int) (vy : Int),
      ⊢@{IProp LLBC.Iris.LLBCS}
        wpPure ⊤ (f_sem_fmut2 [.lit (.int vx), .lit (.int vy)]) (fun r => iprop(
          ⌜r.1 = .pair (.lit (.int vx)) (.lit (.int vy))⌝ ∗
          ∃ b₀ b₁, ⌜r.2 = [b₀, b₁]⌝ ∗
            (∀ wx : Int, wpPure ⊤ (b₀ [.lit (.int wx)]) (fun outs => iprop(⌜outs = [.lit (.int wx)]⌝))) ∗
            (∀ wy : Int, wpPure ⊤ (b₁ [.lit (.int wy)]) (fun outs => iprop(⌜outs = [.lit (.int wy)]⌝)))))) :
    _root_.Iris.ProgramLogic.adequate .NotStuck
      (PL.Iris.Expr.call "main_f_mut2_int" [])
      (initPLProgRtState (mainFMut2IntLinkedProg f_sem_fmut2).toPLProg)
      (fun v _ => v = .val [.lit (.int 200)]) := by
  refine pureCaller_adequate_of_wp fMut2IntSafeDecl mainFMut2IntDecl f_sem_fmut2 mainFMut2IntSem
    200 fMut2IntSafeDecl_wf (by decide) (by decide) (by decide) hbc_fmut2
    (mainFMut2Int_borrowChecksSafeNested _) (hwp := fun [_] => ?_)
  istart
  unfold mainFMut2IntSem
  conv => arg 2; arg 3; congr; · whnf
  dsimp only [Option.get]
  step_wp_itree
  wp_step_later
  wp_bind
  iapply (wpWith_wand (MSpecs := MagicSpecs.empty) (M := ⊤) (Φ_panic := iprop(False))
    (Φ₁ := fun r => iprop(⌜r.1 = .pair (.lit (.int 10)) (.lit (.int 20))⌝ ∗
      ∃ b₀ b₁, ⌜r.2 = [b₀, b₁]⌝ ∗
        (∀ wx : Int, wpPure ⊤ (b₀ [.lit (.int wx)]) (fun outs => iprop(⌜outs = [.lit (.int wx)]⌝))) ∗
        (∀ wy : Int, wpPure ⊤ (b₁ [.lit (.int wy)]) (fun outs => iprop(⌜outs = [.lit (.int wy)]⌝))))))
  · iintro %res ⟨%hres, %b₀, %b₁, %hbacks, Hb₀, Hb₁⟩
    rcases res with ⟨rv, bs⟩
    dsimp only at hres hbacks
    subst hres; subst hbacks
    step_wp_itree
    wp_bind
    ispecialize Hb₁ $$ %(200 : Int)
    iapply (wpWith_wand (MSpecs := MagicSpecs.empty) (M := ⊤) (Φ_panic := iprop(False))
      (Φ₁ := fun outs => iprop(⌜outs = [.lit (.int 200)]⌝))) $$ [Hb₀] Hb₁
    iintro %outs₁ %houts₁
    subst houts₁
    step_wp_itree
    wp_bind
    ispecialize Hb₀ $$ %(100 : Int)
    iapply (wpWith_wand (MSpecs := MagicSpecs.empty) (M := ⊤) (Φ_panic := iprop(False))
      (Φ₁ := fun outs => iprop(⌜outs = [.lit (.int 100)]⌝))) $$ [] Hb₀
    iintro %outs₀ %houts₀
    subst houts₀
    step_wp_itree
  · iapply (hwp_fmut2 10 20)

def mainChooseMutIntLinkedProg (f_sem_choose : FnSem EmptyE) : LinkedProgNested EmptyE :=
  let baseEnv : FnEnv EmptyE := fun nm => if nm == "choose" then some f_sem_choose else none
  pureCallerLinkedProg chooseMutIntSafeDecl mainChooseMutIntDecl f_sem_choose (mainChooseMutIntSem baseEnv)

theorem mainChooseMutInt_adequate (f_sem_choose : FnSem EmptyE)
    (hbc_choose : BorrowChecksSafeNested (mainChooseMutIntLinkedProg f_sem_choose).toSymbolicProg
      (mainChooseMutIntLinkedProg f_sem_choose).fnEnv chooseMutIntSafeDecl.toSymbolicFunDecl f_sem_choose)
    (hwp_choose : ∀ [_root_.Iris.InvGS_gen .hasLC LLBC.Iris.LLBCS] (vx : Int) (vy : Int),
      ⊢@{IProp LLBC.Iris.LLBCS}
        wpPure ⊤ (f_sem_choose [.lit (.bool false), .lit (.int vx), .lit (.int vy)]) (fun r => iprop(
          ⌜r.1 = .lit (.int vy)⌝ ∗
          ∃ b₀ b_pipe b_main, ⌜r.2 = [b₀, b_pipe, b_main]⌝ ∗
            (∀ w : Int, wpPure ⊤ (b₀ [.lit (.int w)])
              (fun outs => iprop(⌜outs = [.lit (.int vx), .lit (.int w), .lit (.int w)]⌝))) ∗
            (∀ (p₀ : Int) (p₁ : Int) (c₀ : Int), wpPure ⊤
              (b_pipe [.lit (.int p₀), .lit (.int p₁), .lit (.int c₀)])
              (fun outs => iprop(⌜outs = [.lit (.int p₁), .lit (.int p₀)]⌝))) ∗
            (∀ (wx : Int) (wy : Int), wpPure ⊤ (b_main [.lit (.int wx), .lit (.int wy)])
              (fun outs => iprop(⌜outs = [.lit (.int wy), .lit (.int wx)]⌝)))))) :
    _root_.Iris.ProgramLogic.adequate .NotStuck
      (PL.Iris.Expr.call "main_choose_mut_int" [])
      (initPLProgRtState (mainChooseMutIntLinkedProg f_sem_choose).toPLProg)
      (fun v _ => v = .val [.lit (.int 99)]) := by
  refine pureCallerDag_adequate_of_wp chooseMutIntSafeDecl mainChooseMutIntDecl f_sem_choose mainChooseMutIntSem
    99 chooseMutIntSafeDecl_wf (by decide) (by decide) (by decide) hbc_choose
    (mainChooseMutInt_borrowChecksSafeNested _) (hwp := fun [_] => ?_)
  istart
  unfold mainChooseMutIntSem
  conv => arg 2; arg 3; congr; · whnf
  dsimp only [Option.get]
  step_wp_itree
  wp_step_later
  wp_bind
  iapply (wpWith_wand (MSpecs := MagicSpecs.empty) (M := ⊤) (Φ_panic := iprop(False))
    (Φ₁ := fun r => iprop(⌜r.1 = .lit (.int 20)⌝ ∗
      ∃ b₀ b_pipe b_main, ⌜r.2 = [b₀, b_pipe, b_main]⌝ ∗
        (∀ w : Int, wpPure ⊤ (b₀ [.lit (.int w)])
          (fun outs => iprop(⌜outs = [.lit (.int 10), .lit (.int w), .lit (.int w)]⌝))) ∗
        (∀ (p₀ : Int) (p₁ : Int) (c₀ : Int), wpPure ⊤
          (b_pipe [.lit (.int p₀), .lit (.int p₁), .lit (.int c₀)])
          (fun outs => iprop(⌜outs = [.lit (.int p₁), .lit (.int p₀)]⌝))) ∗
        (∀ (wx : Int) (wy : Int), wpPure ⊤ (b_main [.lit (.int wx), .lit (.int wy)])
          (fun outs => iprop(⌜outs = [.lit (.int wy), .lit (.int wx)]⌝))))))
  · iintro %res ⟨%hres, %b₀, %b_pipe, %b_main, %hbacks, Hb₀, Hb_pipe, Hb_main⟩
    rcases res with ⟨rv, bs⟩
    dsimp only at hres hbacks
    subst hres; subst hbacks
    step_wp_itree
    wp_bind
    ispecialize Hb₀ $$ %(99 : Int)
    iapply (wpWith_wand (MSpecs := MagicSpecs.empty) (M := ⊤) (Φ_panic := iprop(False))
      (Φ₁ := fun outs => iprop(⌜outs = [.lit (.int 10), .lit (.int 99), .lit (.int 99)]⌝)))
      $$ [Hb_pipe Hb_main] Hb₀
    iintro %outs₀ %houts₀
    subst houts₀
    step_wp_itree
    wp_bind
    ispecialize Hb_pipe $$ %(10 : Int) %(99 : Int) %(99 : Int)
    iapply (wpWith_wand (MSpecs := MagicSpecs.empty) (M := ⊤) (Φ_panic := iprop(False))
      (Φ₁ := fun outs => iprop(⌜outs = [.lit (.int 99), .lit (.int 10)]⌝))) $$ [Hb_main] Hb_pipe
    iintro %outs₁ %houts₁
    subst houts₁
    step_wp_itree
    wp_bind
    ispecialize Hb_main $$ %(99 : Int) %(10 : Int)
    iapply (wpWith_wand (MSpecs := MagicSpecs.empty) (M := ⊤) (Φ_panic := iprop(False))
      (Φ₁ := fun outs => iprop(⌜outs = [.lit (.int 10), .lit (.int 99)]⌝))) $$ [] Hb_main
    iintro %outs₂ %houts₂
    subst houts₂
    step_wp_itree
  · iapply (hwp_choose 10 20)

def mainFMut2MutIntLinkedProg (f_sem_fmut2 : FnSem EmptyE) : LinkedProgNested EmptyE :=
  let baseEnv : FnEnv EmptyE := fun nm => if nm == "f_mut2" then some f_sem_fmut2 else none
  pureCallerLinkedProg fMut2MutIntSafeDecl mainFMut2MutIntDecl f_sem_fmut2 (mainFMut2MutIntSem baseEnv)

theorem mainFMut2MutInt_adequate (f_sem_fmut2 : FnSem EmptyE)
    (hbc_fmut2 : BorrowChecksSafeNested (mainFMut2MutIntLinkedProg f_sem_fmut2).toSymbolicProg
      (mainFMut2MutIntLinkedProg f_sem_fmut2).fnEnv fMut2MutIntSafeDecl.toSymbolicFunDecl f_sem_fmut2)
    (hwp_fmut2 : ∀ [_root_.Iris.InvGS_gen .hasLC LLBC.Iris.LLBCS] (vx : Int) (vy : Int),
      ⊢@{IProp LLBC.Iris.LLBCS}
        wpPure ⊤ (f_sem_fmut2 [.lit (.int vx), .lit (.int vy)]) (fun r => iprop(
          ⌜r.1 = .pair (.lit (.int vx)) (.lit (.int vy))⌝ ∗
          ∃ b₀ b₁ b_pipe b_main, ⌜r.2 = [b₀, b₁, b_pipe, b_main]⌝ ∗
            (∀ wx : Int, wpPure ⊤ (b₀ [.lit (.int wx)])
              (fun outs => iprop(⌜outs = [.lit (.int wx), .lit (.int wx)]⌝))) ∗
            (∀ wy : Int, wpPure ⊤ (b₁ [.lit (.int wy)])
              (fun outs => iprop(⌜outs = [.lit (.int wy), .lit (.int wy)]⌝))) ∗
            (∀ (p₀ : Int) (p₁ : Int) (c₀ : Int) (c₁ : Int), wpPure ⊤
              (b_pipe [.lit (.int p₀), .lit (.int p₁), .lit (.int c₀), .lit (.int c₁)])
              (fun outs => iprop(⌜outs = [.lit (.int p₀), .lit (.int p₁)]⌝))) ∗
            (∀ (wx : Int) (wy : Int), wpPure ⊤ (b_main [.lit (.int wx), .lit (.int wy)])
              (fun outs => iprop(⌜outs = [.lit (.int wx), .lit (.int wy)]⌝)))))) :
    _root_.Iris.ProgramLogic.adequate .NotStuck
      (PL.Iris.Expr.call "main_f_mut2_mut_int" [])
      (initPLProgRtState (mainFMut2MutIntLinkedProg f_sem_fmut2).toPLProg)
      (fun v _ => v = .val [.lit (.int 200)]) := by
  refine pureCallerDag_adequate_of_wp fMut2MutIntSafeDecl mainFMut2MutIntDecl f_sem_fmut2 mainFMut2MutIntSem
    200 fMut2MutIntSafeDecl_wf (by decide) (by decide) (by decide) hbc_fmut2
    (mainFMut2MutInt_borrowChecksSafeNested _) (hwp := fun [_] => ?_)
  istart
  unfold mainFMut2MutIntSem
  conv => arg 2; arg 3; congr; · whnf
  dsimp only [Option.get]
  step_wp_itree
  wp_step_later
  wp_bind
  iapply (wpWith_wand (MSpecs := MagicSpecs.empty) (M := ⊤) (Φ_panic := iprop(False))
    (Φ₁ := fun r => iprop(⌜r.1 = .pair (.lit (.int 10)) (.lit (.int 20))⌝ ∗
      ∃ b₀ b₁ b_pipe b_main, ⌜r.2 = [b₀, b₁, b_pipe, b_main]⌝ ∗
        (∀ wx : Int, wpPure ⊤ (b₀ [.lit (.int wx)])
          (fun outs => iprop(⌜outs = [.lit (.int wx), .lit (.int wx)]⌝))) ∗
        (∀ wy : Int, wpPure ⊤ (b₁ [.lit (.int wy)])
          (fun outs => iprop(⌜outs = [.lit (.int wy), .lit (.int wy)]⌝))) ∗
        (∀ (p₀ : Int) (p₁ : Int) (c₀ : Int) (c₁ : Int), wpPure ⊤
          (b_pipe [.lit (.int p₀), .lit (.int p₁), .lit (.int c₀), .lit (.int c₁)])
          (fun outs => iprop(⌜outs = [.lit (.int p₀), .lit (.int p₁)]⌝))) ∗
        (∀ (wx : Int) (wy : Int), wpPure ⊤ (b_main [.lit (.int wx), .lit (.int wy)])
          (fun outs => iprop(⌜outs = [.lit (.int wx), .lit (.int wy)]⌝))))))
  · iintro %res ⟨%hres, %b₀, %b₁, %b_pipe, %b_main, %hbacks, Hb₀, Hb₁, Hb_pipe, Hb_main⟩
    rcases res with ⟨rv, bs⟩
    dsimp only at hres hbacks
    subst hres; subst hbacks
    step_wp_itree
    wp_bind
    ispecialize Hb₀ $$ %(100 : Int)
    iapply (wpWith_wand (MSpecs := MagicSpecs.empty) (M := ⊤) (Φ_panic := iprop(False))
      (Φ₁ := fun outs => iprop(⌜outs = [.lit (.int 100), .lit (.int 100)]⌝))) $$ [Hb₁ Hb_pipe Hb_main] Hb₀
    iintro %outs₀ %houts₀
    subst houts₀
    step_wp_itree
    wp_bind
    ispecialize Hb₁ $$ %(200 : Int)
    iapply (wpWith_wand (MSpecs := MagicSpecs.empty) (M := ⊤) (Φ_panic := iprop(False))
      (Φ₁ := fun outs => iprop(⌜outs = [.lit (.int 200), .lit (.int 200)]⌝))) $$ [Hb_pipe Hb_main] Hb₁
    iintro %outs₁ %houts₁
    subst houts₁
    step_wp_itree
    wp_bind
    gen_wp_cont
    ispecialize Hb_pipe $$ %(100 : Int) %(200 : Int) %(100 : Int) %(200 : Int)
    iapply (wpWith_wand (MSpecs := MagicSpecs.empty) (M := ⊤) (Φ_panic := iprop(False))
      (Φ₁ := fun outs => iprop(⌜outs = [.lit (.int 100), .lit (.int 200)]⌝))) $$ [Hb_main] Hb_pipe
    iintro %outs_p %houts_p
    subst hk_wp
    dsimp only
    subst houts_p
    step_wp_itree
    wp_bind
    gen_wp_cont
    ispecialize Hb_main $$ %(100 : Int) %(200 : Int)
    iapply (wpWith_wand (MSpecs := MagicSpecs.empty) (M := ⊤) (Φ_panic := iprop(False))
      (Φ₁ := fun outs => iprop(⌜outs = [.lit (.int 100), .lit (.int 200)]⌝))) $$ [] Hb_main
    iintro %outs_m %houts_m
    subst hk_wp
    dsimp only
    subst houts_m
    step_wp_itree
  · iapply (hwp_fmut2 10 20)

/-! ## Section 3: `Cell<Int>` Callers (4) -/

private def cellBaseEnv (calleeName : LLBC.FunName) (f_sem_callee : FnSem SpecE) : FnEnv SpecE :=
  fun nm =>
    if nm == calleeName then some f_sem_callee
    else (cellExternFunsInt.find? (fun ef => ef.sig.name == nm)).map (·.fSem)

private noncomputable def cellCallerLinkedProg
    (callee : SafeFunDecl) (mainFd : LLBC.FunDecl)
    (f_sem_callee : FnSem SpecE) (f_sem_main : FnSem SpecE) : LinkedProgNested SpecE :=
  { externFuns := cellExternFunsInt
    safeFuns := [callee, SafeFunDecl.ofDecl mainFd]
    safeFnEnv := fun nm =>
      if nm == callee.decl.name then some f_sem_callee
      else if nm == mainFd.name then some f_sem_main
      else none
    adtEnv := fun {_ _} => dynMgCellAdtEnv
    adtEnv_wf := fun {_ _} => dynMgCellAdtEnv_wf }

private theorem cellCallerLinkedProg_nodup {callee : SafeFunDecl} {mainFd : LLBC.FunDecl}
    {f_sem_callee f_sem_main : FnSem SpecE}
    (hnd : ([callee.decl.name, mainFd.name] ++ cellExternFunsInt.map (fun ef => ef.sig.name)).Nodup) :
    ((cellCallerLinkedProg callee mainFd f_sem_callee f_sem_main).allSigs.map (·.name)).Nodup := by
  simpa [cellCallerLinkedProg, LinkedProgNested.allSigs, LLBC.FunDecl.sig, List.map_map,
    Function.comp_def] using hnd

private theorem cellCallerLinkedProg_safe_wf {callee : SafeFunDecl} {mainFd : LLBC.FunDecl}
    (hcallee_wf : funDeclNestedSigWF callee.toSymbolicFunDecl = true)
    (hmain_wf : funDeclNestedSigWF (SafeFunDecl.ofDecl mainFd).toSymbolicFunDecl = true) :
    ∀ fd ∈ [callee, SafeFunDecl.ofDecl mainFd], funDeclNestedSigWF fd.toSymbolicFunDecl = true := by
  intro fd hfd
  simp only [List.mem_cons, List.not_mem_nil, _root_.or_false] at hfd
  rcases hfd with rfl | rfl <;> assumption

private theorem list_find?_eq_none_of_not_mem_map {α : Type _} {xs : List α} {f : α → String}
    {nm : String} (hnot : nm ∉ xs.map f) :
    xs.find? (fun x => f x == nm) = none := by
  rw [List.find?_eq_none]
  intro x hx heq
  exact hnot (List.mem_map.mpr ⟨x, hx, by simpa using heq⟩)

private theorem cellCaller_adequate_of_wp
    (callee : SafeFunDecl) (mainFd : LLBC.FunDecl)
    (f_sem_callee : FnSem SpecE)
    (mainSem : FnEnv SpecE → FnSem SpecE)
    (n : Int)
    (hcallee_wf : funDeclNestedSigWF callee.toSymbolicFunDecl = true)
    (hmain_wf : funDeclNestedSigWF (SafeFunDecl.ofDecl mainFd).toSymbolicFunDecl = true)
    (hne : callee.decl.name ≠ mainFd.name)
    (hnd : ([callee.decl.name, mainFd.name] ++ cellExternFunsInt.map (fun ef => ef.sig.name)).Nodup)
    (hno_rec : mainFd.name ∉ (SafeFunDecl.ofDecl mainFd).toSymbolicFunDecl.body.calledFuns)
    (hbc_callee : BorrowChecksSafeNested
      (cellCallerLinkedProg callee mainFd f_sem_callee
        (mainSem (cellBaseEnv callee.decl.name f_sem_callee))).toSymbolicProg
      (cellCallerLinkedProg callee mainFd f_sem_callee
        (mainSem (cellBaseEnv callee.decl.name f_sem_callee))).fnEnv
      callee.toSymbolicFunDecl f_sem_callee)
    (hbc_main : let baseEnv := cellBaseEnv callee.decl.name f_sem_callee
      BorrowChecksSafeNested
        (cellCallerLinkedProg callee mainFd f_sem_callee (mainSem baseEnv)).toSymbolicProg
        baseEnv (SafeFunDecl.ofDecl mainFd).toSymbolicFunDecl (mainSem baseEnv))
    (hparams : mainFd.sig.params = [] := by rfl)
    (hnb : (toSymbolicTy mainFd.sig.retTy).hasBorrows = false := by rfl)
    (hout : mainFd.sig.outlives = [] := by rfl)
    (hwp : ∀ [LLBC.Iris.LLBCGS .hasLC MgCellS] [_root_.Iris.InvGS_gen .hasLC MgCellS]
      [CellGpreS MgCellS] (γt : LLBC.ThreadId) (MSpec : MagicSpecs MgCellS SpecE),
      CellMagicSpecsIn γt MSpec →
      ⊢@{IProp MgCellS}
        ITree.Iris.wp MSpec ⊤
          (mainSem (cellBaseEnv callee.decl.name f_sem_callee) [])
          (fun r => iprop(⌜r.1 = .lit (.int n)⌝))) :
    let baseEnv := cellBaseEnv callee.decl.name f_sem_callee
    let lp := cellCallerLinkedProg callee mainFd f_sem_callee (mainSem baseEnv)
    _root_.Iris.ProgramLogic.adequate .NotStuck
      (PL.Iris.Expr.call mainFd.name [])
      (initPLProgRtState lp.toPLProg)
      (fun v _ => v = .val [.lit (.int n)]) := by
  intro baseEnv lp
  have hlp_nd : (lp.allSigs.map (·.name)).Nodup := cellCallerLinkedProg_nodup hnd
  have hnd' := hnd
  simp only [List.cons_append, List.nil_append, List.nodup_cons, List.mem_cons] at hnd'
  have hcallee_not_ext : callee.decl.name ∉ cellExternFunsInt.map (fun ef => ef.sig.name) :=
    fun h => hnd'.1 (Or.inr h)
  have hmain_not_ext : mainFd.name ∉ cellExternFunsInt.map (fun ef => ef.sig.name) :=
    hnd'.2.1
  have hfind_callee_none :
      cellExternFunsInt.find? (fun ef => ef.sig.name == callee.decl.name) = none :=
    list_find?_eq_none_of_not_mem_map hcallee_not_ext
  have hfind_main_none :
      cellExternFunsInt.find? (fun ef => ef.sig.name == mainFd.name) = none :=
    list_find?_eq_none_of_not_mem_map hmain_not_ext
  have hbc : ∀ fd ∈ lp.safeFuns, ∃ f_sem, lp.fnEnv fd.decl.name = some f_sem ∧
      BorrowChecksSafeNested lp.toSymbolicProg lp.fnEnv fd.toSymbolicFunDecl f_sem := by
    intro fd hfd
    simp only [lp, cellCallerLinkedProg, List.mem_cons, List.not_mem_nil, _root_.or_false] at hfd
    rcases hfd with rfl | rfl
    · exact ⟨f_sem_callee, by simp [lp, cellCallerLinkedProg, LinkedProgNested.fnEnv, hfind_callee_none], hbc_callee⟩
    · refine ⟨mainSem baseEnv, by simp [lp, cellCallerLinkedProg, LinkedProgNested.fnEnv, hfind_main_none, hne.symm], ?_⟩
      refine borrowChecksSafeNested_congr_fnEnv (fun fn hmem => ?_) hbc_main
      have hfn_ne : fn ≠ mainFd.name := fun heq => hno_rec (heq ▸ hmem)
      simp only [lp, cellCallerLinkedProg, LinkedProgNested.fnEnv, baseEnv, cellBaseEnv]
      by_cases hcal : fn == callee.decl.name
      · have hceq : fn = callee.decl.name := beq_iff_eq.mp hcal
        subst hceq
        simp [hfind_callee_none]
      · simp [hcal, hfn_ne]
        cases List.find? (fun x => x.sig.name == fn) cellExternFunsInt <;> rfl
  refine pl_adequate_lit_of_linkedProgNested_wp_gen (GF := MgCellS) (lp := lp)
    hlp_nd cellExternFunsInt_wf hbc (.int n)
    (sig := mainFd.sig) (by simp [lp, LinkedProgNested.findSig?, cellCallerLinkedProg, LinkedProgNested.allSigs, LLBC.FunDecl.sig, hne])
    hparams hnb (f_sem := mainSem baseEnv)
    (by simp [lp, cellCallerLinkedProg, LinkedProgNested.fnEnv, hfind_main_none, hne.symm])
    (fun [_] γt => ?_) hout
  letI : LLBC.Iris.LLBCGS .hasLC MgCellS := lpNestedGS lp
  let hPair : Nonempty (MutexGuardLib.MutexGuardGpreS MgCellS × CellGpreS MgCellS) :=
    ⟨(instMutexGuardGpreS_MgCellS, instCellGpreS_MgCellS)⟩
  let instPair := Classical.choice hPair
  letI : MutexGuardLib.MutexGuardGpreS MgCellS := instPair.1
  letI : CellGpreS MgCellS := instPair.2
  let MSpecs : LLBC.ThreadId → MagicSpecs MgCellS SpecE := fun t => mgCellMagicSpecs t
  have hsafe : SafeFnBodySoundNestedProp .NotStuck MgCellS lp MSpecs :=
    safeFnBodySoundNestedProp_of_stage1b MSpecs cellExternFunsInt_wf
      (cellCallerLinkedProg_safe_wf hcallee_wf hmain_wf) hbc
  have hadt : HasCellAdtEnv (hlc := .hasLC) (GF := MgCellS) (lp.adtEnv (hlc := .hasLC) (GF := MgCellS)) := by
    change HasCellAdtEnv (hlc := .hasLC) (GF := MgCellS)
      (dynMgCellAdtEnv (hlc := .hasLC) (GF := MgCellS))
    rw [dynMgCellAdtEnv_eq hPair]
    exact mgCellAdtEnv_hasCellAdtEnv
  have hext : ∀ ef ∈ lp.externFuns,
      @ExternFnBodySoundNested .hasLC .NotStuck MgCellS _ SpecE MSpecs lp ef :=
    cellExternFunsInt_sound (GF := MgCellS) (fun _ h => h) hlp_nd hadt mgCellMagicSpecs_hasCellMagicSpecs
  imodintro; iexists MSpecs
  isplitl []
  · ipureintro; exact ⟨hsafe, hext⟩
  · exact @hwp _ _ instPair.2 γt (MSpecs γt) (mgCellMagicSpecs_cellMagicSpecsIn γt)

private theorem cellNew_int_fSem_eq (n : Int) (name : String) :
    (cellNewExternOf .int name).toNested.fSem [.lit (.int n)] =
      ITree.bind (SpecE.call "cell" "new" [.lit (.int n)]
        (.data (.adt "Cell" .nat)) (some (1, .bot .int)))
        (fun cid => ITree.ret (.adt "Cell" (.nat cid), [])) := rfl

private theorem wp_cellNew_int_fSem {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] [_root_.Iris.InvGS_gen hlc GF] [CellGpreS GF]
    {MSpec : MagicSpecs GF SpecE} {γt : LLBC.ThreadId}
    (hc : CellMagicSpecsIn γt MSpec) {M : CoPset}
    (n : Int) (name : String)
    (Q : LLBC.DataVal × List (LLBCSharp.BackClosure SpecE) → IProp GF) :
    ⊢@{IProp GF}
      (∀ cid : Nat, cellModel cid (.lit (.int n)) -∗ Q (.adt "Cell" (.nat cid), [])) -∗
      ITree.Iris.wp MSpec M
        ((cellNewExternOf .int name).toNested.fSem [.lit (.int n)]) Q := by
  iintro HQ
  dsimp only [ITree.Iris.wp]
  rw [cellNew_int_fSem_eq, wpWith_bind_eq]
  have h1 := wp_cell_new_trigger (hlc := hlc) (GF := GF) hc (M := M) (Φ_panic := iprop(False)) .int n
  dsimp only [toSymbolicTy, toDataVal] at h1
  rw [SpecE.call]
  ihave H1 := h1
  iapply (wpWith_wand (MSpecs := MSpec) (M := M)) $$ [HQ] H1
  iintro %cid Hmod
  rw [wpWith_ret]; imodintro
  iapply HQ $$ Hmod

private theorem cellIntoInner_int_fSem_eq (cid : Nat) (name : String) :
    (cellIntoInnerExternOf .int name).toNested.fSem [.adt "Cell" (.nat cid)] =
      ITree.bind (ITree.bind (SpecE.call "cell" "into_inner" [.adt "Cell" (.nat cid)]
        (.data .int) (some (1, .bot .int))) (fun z => .ret (dataToEraseTy .int z)))
        (fun res => ITree.ret (.lit (.int res), [])) := rfl

private theorem wp_cellIntoInner_int_fSem {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] [_root_.Iris.InvGS_gen hlc GF] [CellGpreS GF]
    {MSpec : MagicSpecs GF SpecE} {γt : LLBC.ThreadId}
    (hc : CellMagicSpecsIn γt MSpec) {M : CoPset}
    (cid : Nat) (n : Int) (name : String)
    (Q : LLBC.DataVal × List (LLBCSharp.BackClosure SpecE) → IProp GF) :
    ⊢@{IProp GF}
      cellModel cid (.lit (.int n)) -∗
      Q (.lit (.int n), []) -∗
      ITree.Iris.wp MSpec M
        ((cellIntoInnerExternOf .int name).toNested.fSem [.adt "Cell" (.nat cid)]) Q := by
  iintro Hmod HQ
  dsimp only [ITree.Iris.wp]
  rw [cellIntoInner_int_fSem_eq, wpWith_bind_eq, wpWith_bind_eq]
  have h1 := wp_cell_into_inner_trigger (hlc := hlc) (GF := GF) hc (M := M) (Φ_panic := iprop(False))
    .int .int cid n
  dsimp only [toSymbolicTy, eraseTyData, toDataVal, fromDataValD] at h1
  rw [SpecE.call]
  ihave H1 := h1 $$ Hmod
  iapply (wpWith_wand (MSpecs := MSpec) (M := M)) $$ [HQ] H1
  iintro %z %hz
  rw [hz]
  simp only [dataToEraseTy, ofDataValD, Option.getD]
  rw [wpWith_ret]; imodintro
  rw [wpWith_ret]; imodintro
  iexact HQ

private theorem cellSet_int_fSem_eq (hnb : (toSymbolicTy .int).hasBorrows = Bool.false)
    (cid : Nat) (n : Int) (name : String) :
    (cellSetExternOf .int hnb name).toNested.fSem [.adt "Cell" (.nat cid), .lit (.int n)] =
      ITree.bind (SpecE.call "cell" "set" [.adt "Cell" (.nat cid), .lit (.int n)]
        (.data .unit) (some (1, .bot .int)))
        (fun _ => ITree.ret (.lit .unit, [])) := rfl

private theorem wp_cellSet_int_fSem {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] [_root_.Iris.InvGS_gen hlc GF] [CellGpreS GF]
    {MSpec : MagicSpecs GF SpecE} {γt : LLBC.ThreadId}
    (hc : CellMagicSpecsIn γt MSpec) {M : CoPset}
    (hnb : (toSymbolicTy .int).hasBorrows = Bool.false)
    (cid : Nat) {hv_old : LLBCSharp.DataVal} (n : Int) (name : String)
    (Q : LLBC.DataVal × List (LLBCSharp.BackClosure SpecE) → IProp GF) :
    ⊢@{IProp GF}
      cellModel cid hv_old -∗
      (cellModel cid (.lit (.int n)) -∗ Q (.lit .unit, [])) -∗
      ITree.Iris.wp MSpec M
        ((cellSetExternOf .int hnb name).toNested.fSem [.adt "Cell" (.nat cid), .lit (.int n)]) Q := by
  iintro Hmod HQ
  dsimp only [ITree.Iris.wp]
  rw [cellSet_int_fSem_eq hnb, wpWith_bind_eq]
  have h1 := wp_cell_set_trigger (hlc := hlc) (GF := GF) hc (M := M) (Φ_panic := iprop(False))
    .int cid (hv_old := hv_old) n
  dsimp only [toSymbolicTy, toDataVal] at h1
  rw [SpecE.call]
  ihave H1 := h1 $$ Hmod
  iapply (wpWith_wand (MSpecs := MSpec) (M := M)) $$ [HQ] H1
  iintro %_ Hmod'
  rw [wpWith_ret]; imodintro
  iapply HQ $$ Hmod'

noncomputable def mainIdCellLinkedProg (f_sem_id : FnSem SpecE) : LinkedProgNested SpecE :=
  let baseEnv := cellBaseEnv "id" f_sem_id
  cellCallerLinkedProg idCellIntSafeDecl mainIdCellDecl f_sem_id (mainIdCellSem baseEnv)

theorem mainIdCell_adequate (f_sem_id : FnSem SpecE)
    (hbc_id : BorrowChecksSafeNested (mainIdCellLinkedProg f_sem_id).toSymbolicProg
      (mainIdCellLinkedProg f_sem_id).fnEnv idCellIntSafeDecl.toSymbolicFunDecl f_sem_id)
    (hwp_id : ∀ [_root_.Iris.InvGS_gen .hasLC MgCellS] (MSpecs : MagicSpecs MgCellS SpecE) (cid : Nat),
      ⊢@{IProp MgCellS}
        ITree.Iris.wp MSpecs ⊤
          (f_sem_id [.adt "Cell" (.nat cid)])
          (fun r => iprop(⌜r.1 = .adt "Cell" (.nat cid)⌝))) :
    _root_.Iris.ProgramLogic.adequate .NotStuck
      (PL.Iris.Expr.call "main_id_cell" [])
      (initPLProgRtState (mainIdCellLinkedProg f_sem_id).toPLProg)
      (fun v _ => v = .val [.lit (.int 42)]) := by
  refine cellCaller_adequate_of_wp idCellIntSafeDecl mainIdCellDecl f_sem_id mainIdCellSem
    42 idCellIntSafeDecl_wf (by decide) (by decide) (by decide) (by decide) hbc_id
    (mainIdCell_borrowChecksSafeNested _) (hwp := fun [_] [_] [_] γt MSpec hin => ?_)
  istart
  unfold mainIdCellSem
  conv => arg 2; arg 3; congr; · whnf
  dsimp only [Option.get]
  step_wp_itree
  wp_step_later
  wp_bind
  iapply (wp_cellNew_int_fSem hin 42 "cell_new")
  iintro %cid Hmod
  step_wp_itree
  wp_step_later
  wp_bind
  iapply (wpWith_wand (MSpecs := MSpec) (M := ⊤) (Φ_panic := iprop(False))
    (Φ₁ := fun r => iprop(⌜r.1 = .adt "Cell" (.nat cid)⌝))) $$ [Hmod]
  · iintro %res %hres
    rcases res with ⟨rv, bs⟩
    dsimp only at hres
    subst hres
    step_wp_itree
    wp_step_later
    wp_bind
    iapply (wp_cellIntoInner_int_fSem hin cid 42 "cell_into_inner") $$ Hmod
    step_wp_itree
  · iapply (hwp_id MSpec cid)

noncomputable def mainSwapCellLinkedProg (f_sem_swap : FnSem SpecE) : LinkedProgNested SpecE :=
  let baseEnv := cellBaseEnv "swap" f_sem_swap
  cellCallerLinkedProg swapCellIntSafeDecl mainSwapCellDecl f_sem_swap (mainSwapCellSem baseEnv)

theorem mainSwapCell_adequate (f_sem_swap : FnSem SpecE)
    (hbc_swap : BorrowChecksSafeNested (mainSwapCellLinkedProg f_sem_swap).toSymbolicProg
      (mainSwapCellLinkedProg f_sem_swap).fnEnv swapCellIntSafeDecl.toSymbolicFunDecl f_sem_swap)
    (hwp_swap : ∀ [_root_.Iris.InvGS_gen .hasLC MgCellS] (MSpecs : MagicSpecs MgCellS SpecE)
      (cid₁ : Nat) (cid₂ : Nat),
      ⊢@{IProp MgCellS}
        ITree.Iris.wp MSpecs ⊤
          (f_sem_swap [.adt "Cell" (.nat cid₁), .adt "Cell" (.nat cid₂)]) (fun r => iprop(
          ⌜r.1 = .pair (.adt "Cell" (.nat cid₂)) (.adt "Cell" (.nat cid₁))⌝ ∗
          ∃ back, ⌜r.2 = [back]⌝ ∗
            (∀ (w₁ : Nat) (w₂ : Nat), ITree.Iris.wp MSpecs ⊤
              (back [.adt "Cell" (.nat w₁), .adt "Cell" (.nat w₂)])
              (fun outs => iprop(⌜outs = [.adt "Cell" (.nat w₂), .adt "Cell" (.nat w₁)]⌝)))))) :
    _root_.Iris.ProgramLogic.adequate .NotStuck
      (PL.Iris.Expr.call "main_swap_cell" [])
      (initPLProgRtState (mainSwapCellLinkedProg f_sem_swap).toPLProg)
      (fun v _ => v = .val [.lit (.int 99)]) := by
  refine cellCaller_adequate_of_wp swapCellIntSafeDecl mainSwapCellDecl f_sem_swap mainSwapCellSem
    99 swapCellIntSafeDecl_wf (by decide) (by decide) (by decide) (by decide) hbc_swap
    (mainSwapCell_borrowChecksSafeNested _) (hwp := fun [_] [_] [_] γt MSpec hin => ?_)
  istart
  unfold mainSwapCellSem
  conv => arg 2; arg 3; congr; · whnf
  dsimp only [Option.get]
  step_wp_itree
  wp_step_later
  wp_bind
  iapply (wp_cellNew_int_fSem hin 10 "cell_new")
  iintro %cid₁ Hmod₁
  step_wp_itree
  wp_step_later
  wp_bind
  iapply (wp_cellNew_int_fSem hin 20 "cell_new")
  iintro %cid₂ Hmod₂
  step_wp_itree
  wp_step_later
  wp_bind
  iapply (wpWith_wand (MSpecs := MSpec) (M := ⊤) (Φ_panic := iprop(False))
    (Φ₁ := fun r => iprop(⌜r.1 = .pair (.adt "Cell" (.nat cid₂)) (.adt "Cell" (.nat cid₁))⌝ ∗
      ∃ back, ⌜r.2 = [back]⌝ ∗
        (∀ (w₁ : Nat) (w₂ : Nat), ITree.Iris.wp MSpec ⊤
          (back [.adt "Cell" (.nat w₁), .adt "Cell" (.nat w₂)])
          (fun outs => iprop(⌜outs = [.adt "Cell" (.nat w₂), .adt "Cell" (.nat w₁)]⌝))))))
    $$ [Hmod₁ Hmod₂]
  · iintro %res ⟨%hres, %back, %hbacks, Hback⟩
    rcases res with ⟨rv, bs⟩
    dsimp only at hres hbacks
    subst hres; subst hbacks
    step_wp_itree
    wp_step_later
    wp_bind
    iapply (wp_cellSet_int_fSem hin rfl cid₂ 99 "cell_set") $$ Hmod₂
    iintro Hmod₂'
    step_wp_itree
    wp_bind
    ispecialize Hback $$ %cid₂ %cid₁
    iapply (wpWith_wand (MSpecs := MSpec) (M := ⊤) (Φ_panic := iprop(False))
      (Φ₁ := fun outs => iprop(⌜outs = [.adt "Cell" (.nat cid₁), .adt "Cell" (.nat cid₂)]⌝)))
      $$ [Hmod₁ Hmod₂'] Hback
    iintro %outs %houts
    subst houts
    step_wp_itree
    wp_step_later
    wp_bind
    iapply (wp_cellIntoInner_int_fSem hin cid₂ 99 "cell_into_inner") $$ Hmod₂'
    step_wp_itree
  · iapply (hwp_swap MSpec cid₁ cid₂)

noncomputable def mainChooseCellLinkedProg (f_sem_choose : FnSem SpecE) : LinkedProgNested SpecE :=
  let baseEnv := cellBaseEnv "choose" f_sem_choose
  cellCallerLinkedProg chooseCellIntSafeDecl mainChooseCellDecl f_sem_choose (mainChooseCellSem baseEnv)

theorem mainChooseCell_adequate (f_sem_choose : FnSem SpecE)
    (hbc_choose : BorrowChecksSafeNested (mainChooseCellLinkedProg f_sem_choose).toSymbolicProg
      (mainChooseCellLinkedProg f_sem_choose).fnEnv chooseCellIntSafeDecl.toSymbolicFunDecl f_sem_choose)
    (hwp_choose : ∀ [_root_.Iris.InvGS_gen .hasLC MgCellS] (MSpecs : MagicSpecs MgCellS SpecE)
      (cid₁ : Nat) (cid₂ : Nat),
      ⊢@{IProp MgCellS}
        ITree.Iris.wp MSpecs ⊤
          (f_sem_choose [.lit (.bool true), .adt "Cell" (.nat cid₁), .adt "Cell" (.nat cid₂)]) (fun r => iprop(
          ⌜r.1 = .adt "Cell" (.nat cid₁)⌝ ∗
          ∃ back, ⌜r.2 = [back]⌝ ∗
            (∀ w : Nat, ITree.Iris.wp MSpecs ⊤
              (back [.adt "Cell" (.nat w)])
              (fun outs => iprop(⌜outs = [.adt "Cell" (.nat w), .adt "Cell" (.nat cid₂)]⌝)))))) :
    _root_.Iris.ProgramLogic.adequate .NotStuck
      (PL.Iris.Expr.call "main_choose_cell" [])
      (initPLProgRtState (mainChooseCellLinkedProg f_sem_choose).toPLProg)
      (fun v _ => v = .val [.lit (.int 77)]) := by
  refine cellCaller_adequate_of_wp chooseCellIntSafeDecl mainChooseCellDecl f_sem_choose mainChooseCellSem
    77 chooseCellIntSafeDecl_wf (by decide) (by decide) (by decide) (by decide) hbc_choose
    (mainChooseCell_borrowChecksSafeNested _) (hwp := fun [_] [_] [_] γt MSpec hin => ?_)
  istart
  unfold mainChooseCellSem
  conv => arg 2; arg 3; congr; · whnf
  dsimp only [Option.get]
  step_wp_itree
  wp_step_later
  wp_bind
  iapply (wp_cellNew_int_fSem hin 10 "cell_new")
  iintro %cid₁ Hmod₁
  step_wp_itree
  wp_step_later
  wp_bind
  iapply (wp_cellNew_int_fSem hin 20 "cell_new")
  iintro %cid₂ Hmod₂
  step_wp_itree
  wp_step_later
  wp_bind
  iapply (wpWith_wand (MSpecs := MSpec) (M := ⊤) (Φ_panic := iprop(False))
    (Φ₁ := fun r => iprop(⌜r.1 = .adt "Cell" (.nat cid₁)⌝ ∗
      ∃ back, ⌜r.2 = [back]⌝ ∗
        (∀ w : Nat, ITree.Iris.wp MSpec ⊤
          (back [.adt "Cell" (.nat w)])
          (fun outs => iprop(⌜outs = [.adt "Cell" (.nat w), .adt "Cell" (.nat cid₂)]⌝))))))
    $$ [Hmod₁ Hmod₂]
  · iintro %res ⟨%hres, %back, %hbacks, Hback⟩
    rcases res with ⟨rv, bs⟩
    dsimp only at hres hbacks
    subst hres; subst hbacks
    step_wp_itree
    wp_step_later
    wp_bind
    iapply (wp_cellSet_int_fSem hin rfl cid₁ 77 "cell_set") $$ Hmod₁
    iintro Hmod₁'
    step_wp_itree
    wp_bind
    ispecialize Hback $$ %cid₁
    iapply (wpWith_wand (MSpecs := MSpec) (M := ⊤) (Φ_panic := iprop(False))
      (Φ₁ := fun outs => iprop(⌜outs = [.adt "Cell" (.nat cid₁), .adt "Cell" (.nat cid₂)]⌝)))
      $$ [Hmod₂ Hmod₁'] Hback
    iintro %outs %houts
    subst houts
    step_wp_itree
    wp_step_later
    wp_bind
    iapply (wp_cellIntoInner_int_fSem hin cid₁ 77 "cell_into_inner") $$ Hmod₁'
    step_wp_itree
  · iapply (hwp_choose MSpec cid₁ cid₂)

noncomputable def mainFMut2CellLinkedProg (f_sem_fmut2 : FnSem SpecE) : LinkedProgNested SpecE :=
  let baseEnv := cellBaseEnv "f_mut2" f_sem_fmut2
  cellCallerLinkedProg fMut2CellIntSafeDecl mainFMut2CellDecl f_sem_fmut2 (mainFMut2CellSem baseEnv)

theorem mainFMut2Cell_adequate (f_sem_fmut2 : FnSem SpecE)
    (hbc_fmut2 : BorrowChecksSafeNested (mainFMut2CellLinkedProg f_sem_fmut2).toSymbolicProg
      (mainFMut2CellLinkedProg f_sem_fmut2).fnEnv fMut2CellIntSafeDecl.toSymbolicFunDecl f_sem_fmut2)
    (hwp_fmut2 : ∀ [_root_.Iris.InvGS_gen .hasLC MgCellS] (MSpecs : MagicSpecs MgCellS SpecE)
      (cid₁ : Nat) (cid₂ : Nat),
      ⊢@{IProp MgCellS}
        ITree.Iris.wp MSpecs ⊤
          (f_sem_fmut2 [.adt "Cell" (.nat cid₁), .adt "Cell" (.nat cid₂)]) (fun r => iprop(
          ⌜r.1 = .pair (.adt "Cell" (.nat cid₁)) (.adt "Cell" (.nat cid₂))⌝ ∗
          ∃ b₀ b₁, ⌜r.2 = [b₀, b₁]⌝ ∗
            (∀ w₁ : Nat, ITree.Iris.wp MSpecs ⊤
              (b₀ [.adt "Cell" (.nat w₁)])
              (fun outs => iprop(⌜outs = [.adt "Cell" (.nat w₁)]⌝))) ∗
            (∀ w₂ : Nat, ITree.Iris.wp MSpecs ⊤
              (b₁ [.adt "Cell" (.nat w₂)])
              (fun outs => iprop(⌜outs = [.adt "Cell" (.nat w₂)]⌝)))))) :
    _root_.Iris.ProgramLogic.adequate .NotStuck
      (PL.Iris.Expr.call "main_f_mut2_cell" [])
      (initPLProgRtState (mainFMut2CellLinkedProg f_sem_fmut2).toPLProg)
      (fun v _ => v = .val [.lit (.int 20)]) := by
  refine cellCaller_adequate_of_wp fMut2CellIntSafeDecl mainFMut2CellDecl f_sem_fmut2 mainFMut2CellSem
    20 fMut2CellIntSafeDecl_wf (by decide) (by decide) (by decide) (by decide) hbc_fmut2
    (mainFMut2Cell_borrowChecksSafeNested _) (hwp := fun [_] [_] [_] γt MSpec hin => ?_)
  istart
  unfold mainFMut2CellSem
  conv => arg 2; arg 3; congr; · whnf
  dsimp only [Option.get]
  step_wp_itree
  wp_step_later
  wp_bind
  iapply (wp_cellNew_int_fSem hin 10 "cell_new")
  iintro %cid₁ Hmod₁
  step_wp_itree
  wp_step_later
  wp_bind
  iapply (wp_cellNew_int_fSem hin 20 "cell_new")
  iintro %cid₂ Hmod₂
  step_wp_itree
  wp_step_later
  wp_bind
  iapply (wpWith_wand (MSpecs := MSpec) (M := ⊤) (Φ_panic := iprop(False))
    (Φ₁ := fun r => iprop(⌜r.1 = .pair (.adt "Cell" (.nat cid₁)) (.adt "Cell" (.nat cid₂))⌝ ∗
      ∃ b₀ b₁, ⌜r.2 = [b₀, b₁]⌝ ∗
        (∀ w₁ : Nat, ITree.Iris.wp MSpec ⊤
          (b₀ [.adt "Cell" (.nat w₁)])
          (fun outs => iprop(⌜outs = [.adt "Cell" (.nat w₁)]⌝))) ∗
        (∀ w₂ : Nat, ITree.Iris.wp MSpec ⊤
          (b₁ [.adt "Cell" (.nat w₂)])
          (fun outs => iprop(⌜outs = [.adt "Cell" (.nat w₂)]⌝))))))
    $$ [Hmod₁ Hmod₂]
  · iintro %res ⟨%hres, %b₀, %b₁, %hbacks, Hb₀, Hb₁⟩
    rcases res with ⟨rv, bs⟩
    dsimp only at hres hbacks
    subst hres; subst hbacks
    step_wp_itree
    wp_step_later
    wp_bind
    iapply (wp_cellSet_int_fSem hin rfl cid₁ 55 "cell_set") $$ Hmod₁
    iintro Hmod₁'
    step_wp_itree
    wp_bind
    ispecialize Hb₁ $$ %cid₂
    iapply (wpWith_wand (MSpecs := MSpec) (M := ⊤) (Φ_panic := iprop(False))
      (Φ₁ := fun outs => iprop(⌜outs = [.adt "Cell" (.nat cid₂)]⌝)))
      $$ [Hmod₁' Hmod₂ Hb₀] Hb₁
    iintro %outs₁ %houts₁
    subst houts₁
    step_wp_itree
    wp_step_later
    wp_bind
    iapply (wp_cellIntoInner_int_fSem hin cid₂ 20 "cell_into_inner") $$ Hmod₂
    step_wp_itree
    wp_bind
    ispecialize Hb₀ $$ %cid₁
    iapply (wpWith_wand (MSpecs := MSpec) (M := ⊤) (Φ_panic := iprop(False))
      (Φ₁ := fun outs => iprop(⌜outs = [.adt "Cell" (.nat cid₁)]⌝)))
      $$ [Hmod₁'] Hb₀
    iintro %outs₀ %houts₀
    subst houts₀
    step_wp_itree
  · iapply (hwp_fmut2 MSpec cid₁ cid₂)

end LeanDev.LLBC.GenericSafeAdequacyPure
