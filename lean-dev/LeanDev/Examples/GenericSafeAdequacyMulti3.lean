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

local elab "mk_multi_caller_body_fast " stx:term : tactic => Lean.Elab.Tactic.withMainContext do
  let g ← Lean.Elab.Tactic.getMainGoal
  let tm ← Lean.Elab.Term.elabTerm stx none
  let some tm' ← Lean.Meta.unfoldDefinition? tm | throwError "unfold failed"
  let fnApp := tm'.appFn!
  let opt := fnApp.appFn!.appArg!
  let xs := tm'.appArg!
  let fnTerm ← Lean.withOptions (fun o => Lean.Meta.Tactic.Cbv.cbv.maxSteps.set o 250000) do
    match ← Lean.Meta.Tactic.Cbv.cbvEntry opt with
    | .step e' _ _ _ =>
      if e'.isAppOfArity ``Option.some 2 then pure e'.appArg!
      else throwError "expected some"
    | .rfl _ _ => throwError "cbv rfl"
  g.assign (fnTerm.beta #[xs])

private def fmut2Body (f_sem_fmut2 : FnSem EmptyE) :
    ITree (BaseE ⊕ₑ EmptyE) (LLBC.DataVal × List (LLBCSharp.BackClosure EmptyE)) := by
  mk_multi_caller_body_fast (mainFMut2MutPairSem (fun nm => if nm == "f_mut2" then some f_sem_fmut2 else none) [])

private theorem fmut2Body_eq (f_sem_fmut2 : FnSem EmptyE) :
    mainFMut2MutPairSem (fun nm => if nm == "f_mut2" then some f_sem_fmut2 else none) [] =
      fmut2Body f_sem_fmut2 := by
  rfl

private theorem mainFMut2MutPair_wp (f_sem_fmut2 : FnSem EmptyE)
    (hwp_fmut2 : ∀ [_root_.Iris.InvGS_gen .hasLC LLBC.Iris.LLBCS] (ax bx cy dy : Int),
      ⊢@{IProp LLBC.Iris.LLBCS}
        wpPure ⊤ (f_sem_fmut2 [.pair (.lit (.int ax)) (.lit (.int bx)),
            .pair (.lit (.int cy)) (.lit (.int dy))]) (fun r => iprop(
          ⌜r.1 = .pair (.pair (.lit (.int ax)) (.lit (.int bx))) (.pair (.lit (.int cy)) (.lit (.int dy)))⌝ ∗
          ∃ b₀ b₁ b_pipe₂ b_main₂ b_pipe₃ b_main₃,
            ⌜r.2 = [b₀, b₁, b_pipe₂, b_main₂, b_pipe₃, b_main₃]⌝ ∗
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
        (fun r => iprop(⌜r.1 = .lit (.int 0)⌝)) := by
  istart
  rw [fmut2Body_eq f_sem_fmut2]
  dsimp only [fmut2Body]
  step_wp_itree_dag
  wp_step_later
  wp_bind
  gen_wp_cont
  iapply (wpWith_wand (MSpecs := MagicSpecs.empty) (M := ⊤) (Φ_panic := iprop(False))
    (Φ₁ := fun r => iprop(
      ⌜r.1 = .pair (.pair (.lit (.int 10)) (.lit (.int 20))) (.pair (.lit (.int 30)) (.lit (.int 40)))⌝ ∗
      ∃ b₀ b₁ b_pipe₂ b_main₂ b_pipe₃ b_main₃,
        ⌜r.2 = [b₀, b₁, b_pipe₂, b_main₂, b_pipe₃, b_main₃]⌝ ∗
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
  · iintro %res ⟨%hres, %b₀, %b₁, %b_pipe₂, %b_main₂, %b_pipe₃, %b_main₃, %hbacks,
      Hb₀, Hb₁, Hb_pipe₂, Hb_main₂, Hb_pipe₃, Hb_main₃⟩
    rcases res with ⟨rv, bs⟩
    dsimp only at hres hbacks
    subst hres; subst hbacks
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
          ⌜r.1 = .pair (.pair (.lit (.int ax)) (.lit (.int bx))) (.pair (.lit (.int cy)) (.lit (.int dy)))⌝ ∗
          ∃ b₀ b₁ b_pipe₂ b_main₂ b_pipe₃ b_main₃,
            ⌜r.2 = [b₀, b₁, b_pipe₂, b_main₂, b_pipe₃, b_main₃]⌝ ∗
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
