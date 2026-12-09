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

private def chooseBody (f_sem_choose : FnSem EmptyE) :
    ITree (BaseE ⊕ₑ EmptyE) (LLBC.DataVal × List (LLBCSharp.BackClosure EmptyE)) := by
  mk_multi_caller_body (mainChooseMutPairSem (fun nm => if nm == "choose" then some f_sem_choose else none) [])

private theorem chooseBody_eq (f_sem_choose : FnSem EmptyE) :
    mainChooseMutPairSem (fun nm => if nm == "choose" then some f_sem_choose else none) [] =
      chooseBody f_sem_choose := by
  rfl

private theorem mainChooseMutPair_wp [LLBC.Iris.LLBCBaseGS .hasLC LLBC.Iris.LLBCS]
    (f_sem_choose : FnSem EmptyE)
    (hwp_choose : ∀ [_root_.Iris.InvGS_gen .hasLC LLBC.Iris.LLBCS] (ax bx cy dy : Int),
      ⊢@{IProp LLBC.Iris.LLBCS}
        wpPure ⊤ (f_sem_choose [.lit (.bool false),
            .pair (.lit (.int ax)) (.lit (.int bx)),
            .pair (.lit (.int cy)) (.lit (.int dy))]) (fun r => iprop(
          ⌜r.1 = .pair (.lit (.int cy)) (.lit (.int dy))⌝ ∗
          ∃ b₀ b_pipe₂ b_main₂ b_pipe₃ b_main₃,
            ⌜r.2 = [b₀, b_pipe₂, b_main₂, b_pipe₃, b_main₃]⌝ ∗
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
        (fun r => iprop(⌜r.1 = .lit (.int 0)⌝)) := by
  istart
  rw [chooseBody_eq f_sem_choose]
  dsimp only [chooseBody]
  step_wp_itree_dag
  wp_step_later
  wp_bind
  gen_wp_cont
  iapply (wpWith_wand (MSpecs := MagicSpecs.empty) (M := ⊤) (Φ_panic := iprop(False))
    (Φ₁ := fun r => iprop(⌜r.1 = .pair (.lit (.int 30)) (.lit (.int 40))⌝ ∗
      ∃ b₀ b_pipe₂ b_main₂ b_pipe₃ b_main₃,
        ⌜r.2 = [b₀, b_pipe₂, b_main₂, b_pipe₃, b_main₃]⌝ ∗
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
  · iintro %res ⟨%hres, %b₀, %b_pipe₂, %b_main₂, %b_pipe₃, %b_main₃, %hbacks, Hb₀, Hb_pipe₂, Hb_main₂, Hb_pipe₃, Hb_main₃⟩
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
          ⌜r.1 = .pair (.lit (.int cy)) (.lit (.int dy))⌝ ∗
          ∃ b₀ b_pipe₂ b_main₂ b_pipe₃ b_main₃,
            ⌜r.2 = [b₀, b_pipe₂, b_main₂, b_pipe₃, b_main₃]⌝ ∗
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
