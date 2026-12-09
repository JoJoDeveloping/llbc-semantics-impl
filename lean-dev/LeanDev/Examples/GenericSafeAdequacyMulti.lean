import LeanDev.Examples.GenericSafeCallersMulti
import LeanDev.Examples.GenericSafeInstMulti
import LeanDev.Examples.NormITreeMulti

/-!
# Parametric & Closed End-to-End `PL.Iris` Adequacy for `swap<(&'2 mut Int, &'3 mut Int)>` (`Examples/GenericSafeAdequacyMulti.lean`)

Stage 3b-3 payoff proving both parametric and closed unconditional
`_root_.Iris.ProgramLogic.adequate .NotStuck` return-value theorems for the multi-lifetime
`swap` caller `main_swap_mut_pair` (`Examples/GenericSafeCallersMulti.lean`):
1. `mainSwapMutPair_adequate` (parameterized over `f_sem_swap`, its `BorrowChecksSafeNested`
   proof, and its `wpPure` functional specification)
2. `swap_mut_pair_adequate` (closed unconditional adequacy instantiated with
   `f_sem_swap_mut_pair` from `Examples/GenericSafeInstMulti.lean`, returning `0`)
-/

namespace LeanDev.LLBC.GenericSafeAdequacyMulti

open LeanDev
open LeanDev.ITree LeanDev.ITree.Iris
open LeanDev.LLBC
open LeanDev.LLBCSharp
open LeanDev.LLBC.GenericSafeMulti
open LeanDev.LLBC.GenericSafeMultiInst
open LeanDev.LLBC.NormITreeMulti
open _root_.Iris _root_.Iris.BI _root_.Iris.ProofMode

/-! ## `(&'2 mut Int, &'3 mut Int)` Multi-Lifetime `swap` Caller Adequacy -/

def mainSwapMutPairLinkedProg (f_sem_swap : FnSem EmptyE) : LinkedProgNested EmptyE :=
  let baseEnv : FnEnv EmptyE := fun nm => if nm == "swap" then some f_sem_swap else none
  multiCallerLinkedProg swapMutPairSafeDecl mainSwapMutPairDecl f_sem_swap (mainSwapMutPairSem baseEnv)

private def swapBody (f_sem_swap : FnSem EmptyE) :
    ITree (BaseE ⊕ₑ EmptyE) (LLBC.DataVal × List (LLBCSharp.BackClosure EmptyE)) := by
  mk_multi_caller_body (mainSwapMutPairSem (fun nm => if nm == "swap" then some f_sem_swap else none) [])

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
