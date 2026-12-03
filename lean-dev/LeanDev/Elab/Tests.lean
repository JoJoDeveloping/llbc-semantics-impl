import LeanDev.Elab.CompileLLBC
import LeanDev.ITree.Iris.WeakestPre
import LeanDev.ITree.Iris.Tactics

namespace LeanDev.Elab.Tests

open LeanDev.ITree
open LeanDev.ITree.Iris
open LeanDev.LLBCSharp
open _root_.Iris _root_.Iris.Std _root_.Iris.BI _root_.Iris.ProofMode

/-! ## 1. Pure Arithmetic & Branching (`abs_diff`) -/

def absDiffFd : FunDecl where
  name := "abs_diff"
  regions := []
  params := [("x", .int), ("y", .int)]
  locals := [("c", .bool)]
  retVar := "ret"
  retTy := .int
  body :=
    .seq (.assign (.var "c" .bool) (.binop .le (.copy (.var "x" .int)) (.copy (.var "y" .int))))
      (.seq (.ite (.move (.var "c" .bool))
        (.assign (.var "ret" .int) (.binop .sub (.move (.var "y" .int)) (.move (.var "x" .int))))
        (.assign (.var "ret" .int) (.binop .sub (.move (.var "x" .int)) (.move (.var "y" .int)))))
        .ret)

#compile_llbc [absDiffFd] absDiffFd

#print abs_diff
#print axioms abs_diff_borrow_checks

/-! ## 2. Mutable Borrow with Backward Closure (`incr(&mut x)`) -/

def incrFd : FunDecl where
  name := "incr"
  regions := [0]
  params := [("x", .refMut 0 .int)]
  locals := [("v", .int), ("nv", .int)]
  retVar := "ret"
  retTy := .unit
  body :=
    .seq (.assign (.var "v" .int) (.op (.copy (.deref (.var "x" (.refMut 0 .int))))))
      (.seq (.assign (.var "nv" .int) (.binop .add (.move (.var "v" .int)) (.lit (.int 1))))
        (.seq (.assign (.deref (.var "x" (.refMut 0 .int))) (.op (.move (.var "nv" .int))))
          (.seq (.assign (.var "ret" .unit) (.op (.lit .unit)))
            .ret)))

#compile_llbc [incrFd] incrFd

#print incr
#print axioms incr_borrow_checks

section WPTests

variable {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF]

theorem abs_diff_wpPure (x y : Int) :
    ⊢@{IProp GF} wpPure ⊤ (abs_diff (x, y))
      (fun r => iprop(⌜r = Int.ofNat (x - y).natAbs⌝)) := by
  dsimp only [abs_diff]
  by_cases h : x ≤ y
  · simp only [h, ↓reduceIte]
    wp_pures
    ipureintro
    change y - x = ((x - y).natAbs : Int)
    rw [Int.ofNat_natAbs_of_nonpos (by omega)]
    omega
  · simp only [h, ↓reduceIte]
    wp_pures
    ipureintro
    change x - y = ((x - y).natAbs : Int)
    rw [Int.ofNat_natAbs_of_nonneg (by omega)]

theorem incr_wpPure (x : Int) :
    ⊢@{IProp GF} wpPure ⊤ (incr x)
      (fun res => iprop(⌜res.1 = ()⌝ ∗ wpPure ⊤ (res.2 ()) (fun x' => iprop(⌜x' = x + 1⌝)))) := by
  dsimp only [incr]
  wp_pures
  imodintro
  isplitr
  · ipureintro; trivial
  · wp_pures

end WPTests

/-! ## 3. Loop Function (`sum_loop`) -/

def sumLoopFd : FunDecl where
  name := "sum_loop"
  regions := []
  params := [("n", .int)]
  locals := [("acc", .int), ("c", .bool)]
  retVar := "ret"
  retTy := .int
  body :=
    .seq (.assign (.var "acc" .int) (.op (.lit (.int 0))))
      (.seq (.loop
        (.seq (.assign (.var "c" .bool) (.binop .le (.copy (.var "n" .int)) (.lit (.int 0))))
          (.ite (.move (.var "c" .bool))
            (.brk 0)
            (.seq (.assign (.var "acc" .int) (.binop .add (.move (.var "acc" .int)) (.copy (.var "n" .int))))
              (.seq (.assign (.var "n" .int) (.binop .sub (.move (.var "n" .int)) (.lit (.int 1))))
                (.cont 0))))))
        (.seq (.assign (.var "ret" .int) (.op (.move (.var "acc" .int))))
          .ret))

#compile_llbc [sumLoopFd] sumLoopFd

#print sum_loop
#print axioms sum_loop_borrow_checks

section WPTestsLoop

variable {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF]

theorem sum_loop_wpPure (n : Int) :
    ⊢@{IProp GF} wpPure ⊤ (sum_loop n)
      (fun r => iprop(⌜r = if n ≤ 0 then 0 else n * (n + 1) / 2⌝)) := by
  dsimp only [sum_loop]
  wp_bind
  by_cases hn : n ≤ 0
  · rw [ITree.loop_unfold]
    wp_bind
    simp only [hn, ↓reduceIte]
    wp_pures
  · let I : Int × Int × Int × Int → IProp GF := fun st =>
      iprop(⌜0 ≤ st.2.1 ∧ 2 * st.1 + st.2.1 * (st.2.1 + 1) = n * (n + 1)⌝)
    iapply (wp_loop_invariant (GF := GF) (MSpecs := MagicSpecs.empty) (M := ⊤) I _ (0, n, 0, n))
    · iintro !> %a ⟨%h0, %heq⟩
      by_cases ha : a.2.1 ≤ 0
      · simp only [ha, hn, ↓reduceIte]
        wp_pures
        imodintro
        ipureintro
        have ha0 : a.2.1 = 0 := by omega
        rw [ha0] at heq
        have hmul : n * (n + 1) = 2 * a.1 := by omega
        rw [hmul, Int.mul_ediv_cancel_left _ (by omega)]
      · simp only [ha, ↓reduceIte]
        wp_pures
        imodintro
        inext
        ipureintro
        dsimp only
        refine ⟨by omega, ?_⟩
        calc
          2 * (a.1 + a.2.1) + (a.2.1 - 1) * (a.2.1 - 1 + 1)
            = 2 * a.1 + 2 * a.2.1 + (a.2.1 - 1) * a.2.1 := by
                rw [Int.mul_add, Int.sub_add_cancel]
          _ = 2 * a.1 + a.2.1 * (a.2.1 + 1) := by
                rw [Int.sub_mul, Int.one_mul, Int.mul_add, Int.mul_one]; omega
          _ = n * (n + 1) := heq
    · ipureintro
      dsimp only
      exact ⟨by omega, by simp⟩

end WPTestsLoop

/-! ## 4. Recursive Function (`sum_rec` via `ITree.mrec` + `CallE`) -/

def sumRecFd : FunDecl where
  name := "sum_rec"
  regions := []
  params := [("n", .int)]
  locals := [("c", .bool), ("n1", .int), ("sub", .int)]
  retVar := "ret"
  retTy := .int
  body :=
    .seq (.assign (.var "c" .bool) (.binop .le (.copy (.var "n" .int)) (.lit (.int 0))))
      (.seq (.ite (.move (.var "c" .bool))
        (.assign (.var "ret" .int) (.op (.lit (.int 0))))
        (.seq (.assign (.var "n1" .int) (.binop .sub (.copy (.var "n" .int)) (.lit (.int 1))))
          (.seq (.call (.var "sub" .int) "sum_rec" [.move (.var "n1" .int)])
            (.assign (.var "ret" .int) (.binop .add (.move (.var "n" .int)) (.move (.var "sub" .int)))))))
        .ret)

#compile_llbc [sumRecFd] sumRecFd

#print sum_rec_body
#print sum_rec
#print axioms sum_rec_borrow_checks

section WPTestsRec

variable {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF]

theorem sum_rec_wpPure (n : Int) :
    ⊢@{IProp GF} wpPure ⊤ (sum_rec n)
      (fun r => iprop(⌜r = if n ≤ 0 then 0 else n * (n + 1) / 2⌝)) := by
  iloeb as IH generalizing %n
  dsimp only [sum_rec]
  have hbody : sum_rec_body () n =
      if n ≤ 0 then ITree.ret 0
      else (ITree.call () (n - 1)).bind fun r => ITree.ret (n + r) := rfl
  rw [hbody]
  by_cases hn : n ≤ 0
  · simp only [hn, ↓reduceIte]
    wp_pures
  · simp only [hn, ↓reduceIte]
    rw [mrec_bind]
    wp_bind
    wp_mrec
    imodintro
    inext
    iapply wpWith_wand $$ [] (IH $$ %(n - 1))
    iintro %r %hr
    wp_pures
    imodintro
    ipureintro
    subst hr
    by_cases hn1 : n - 1 ≤ 0
    · have hnEq : n = 1 := by omega
      subst hnEq
      simp
    · simp only [hn1, ↓reduceIte]
      have hmul : (n - 1) * (n - 1 + 1) + n * 2 = n * (n + 1) := by
        rw [Int.sub_add_cancel, Int.sub_mul, Int.one_mul, Int.mul_add, Int.mul_one]
        omega
      rw [← hmul, Int.add_mul_ediv_right _ _ (by omega)]
      omega

end WPTestsRec

/-! ## 5. External Callee via `(fnEnv := ...)` (`abs_diff_plus1`) -/

def absDiffPlus1Fd : FunDecl where
  name := "abs_diff_plus1"
  regions := []
  params := [("x", .int), ("y", .int)]
  locals := [("d", .int)]
  retVar := "ret"
  retTy := .int
  body :=
    .seq (.call (.var "d" .int) "abs_diff" [.move (.var "x" .int), .move (.var "y" .int)])
      (.seq (.assign (.var "ret" .int) (.binop .add (.move (.var "d" .int)) (.lit (.int 1))))
        .ret)

#compile_llbc (fnEnv := fun nm => if nm == "abs_diff" then some (wrapFnToSem absDiffFd abs_diff) else none)
  [absDiffFd, absDiffPlus1Fd] absDiffPlus1Fd

#print abs_diff_plus1
#print axioms abs_diff_plus1_borrow_checks

section WPTestsCall

variable {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF]

theorem abs_diff_plus1_wpPure (x y : Int) :
    ⊢@{IProp GF} wpPure ⊤ (abs_diff_plus1 (x, y))
      (fun r => iprop(⌜r = Int.ofNat (x - y).natAbs + 1⌝)) := by
  dsimp only [abs_diff_plus1]
  wp_step_later
  wp_bind
  iapply (wpWith_wand (Φ₁ := fun d => iprop(⌜d = Int.ofNat (x - y).natAbs⌝)))
  · iintro %d %hd
    wp_pures
  · iapply (abs_diff_wpPure x y)

end WPTestsCall

/-! ## 6. Whole-Program `#compile_llbc_prog` (`LLBC.Prog` `[refIncrDecl, mainDecl]`) -/

def refIncrDecl : LeanDev.LLBC.FunDecl where
  name := "ref_incr"
  regions := [0]
  params := [("x", .refMut 0 .int)]
  locals := []
  retVar := "ret"
  retTy := .unit
  body :=
    .seq (.assign (.deref (.var "x" (.refMut 0 .int)))
        (.binop .add (.copy (.deref (.var "x" (.refMut 0 .int)))) (.lit (.int 1))))
      (.seq (.assign (.var "ret" .unit) (.op (.lit .unit)))
        .ret)

def mainDecl : LeanDev.LLBC.FunDecl where
  name := "main"
  regions := [0]
  params := []
  locals := [("y", .int), ("py", .refMut 0 .int), ("cond", .bool), ("call_ret", .unit)]
  retVar := "ret"
  retTy := .unit
  body :=
    .seq (.assign (.var "y" .int) (.op (.lit (.int 0))))
      (.seq (.assign (.var "py" (.refMut 0 .int)) (.mutBorrow (.var "y" .int)))
        (.seq (.call (.var "call_ret" .unit) "ref_incr" [.move (.var "py" (.refMut 0 .int))])
          (.seq (.assign (.var "cond" .bool) (.binop .eq (.copy (.var "y" .int)) (.lit (.int 1))))
            (.seq (.ite (.copy (.var "cond" .bool)) .skip .panic)
              (.seq (.output (.var "y" .int))
                (.seq (.assign (.var "ret" .unit) (.op (.lit .unit)))
                  .ret))))))

def refIncrProg : LeanDev.LLBC.Prog := [refIncrDecl, mainDecl]

#compile_llbc_prog refIncrProg

#print ref_incr
#print main
#print refIncrProg_fnEnv
#print axioms ref_incr_borrow_checks
#print axioms main_borrow_checks
#print axioms refIncrProg_borrow_checks

example : refIncrProg_fnEnv "ref_incr" = some (wrapFnToSem (toSymbolicFunDecl refIncrDecl) ref_incr) := by
  simp

section WPTestsProg

variable {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF]

theorem ref_incr_wpPure (x : Int) :
    ⊢@{IProp GF} wpPure ⊤ (ref_incr x)
      (fun res => iprop(⌜res.1 = ()⌝ ∗ wpPure ⊤ (res.2 ()) (fun x' => iprop(⌜x' = x + 1⌝)))) := by
  dsimp only [ref_incr]
  wp_pures
  imodintro
  isplitr
  · ipureintro; trivial
  · wp_pures

theorem main_wpPure :
    ⊢@{IProp GF} wpPure ⊤ (main ()) (fun res => iprop(⌜res = ()⌝)) := by
  dsimp only [main]
  wp_step_later
  wp_bind
  iapply (wpWith_wand (Φ₁ := fun res => iprop(⌜res.1 = ()⌝ ∗ wpPure ⊤ (res.2 ()) (fun x' => iprop(⌜x' = 0 + 1⌝)))))
  · iintro %res ⟨%h1, Hback⟩
    wp_bind
    iapply wpWith_wand $$ [] Hback
    iintro %x' %hx'
    subst hx'
    simp only [show (0 + 1 : Int) = 1 from rfl, ↓reduceIte]
    wp_pures
  · iapply (ref_incr_wpPure 0)

end WPTestsProg

/-! ## 6. Manual Reorganization Schedule (`(reorg := ...)`) -/

def reorgMutFd : FunDecl where
  name := "reorg_mut"
  regions := [0]
  params := [("x", .refMut 0 .int)]
  locals := [("r", .refMut 1 .int), ("v", .int)]
  retVar := "ret"
  retTy := .int
  body :=
    .seq (.assign (.var "r" (.refMut 1 .int)) (.mutBorrow (.deref (.var "x" (.refMut 0 .int)))))
      (.seq (.assign (.deref (.var "r" (.refMut 1 .int))) (.op (.lit (.int 42))))
        (.seq (.assign (.var "v" .int) (.op (.copy (.deref (.var "x" (.refMut 0 .int))))))
          (.seq (.assign (.var "ret" .int) (.op (.move (.var "v" .int))))
            .ret)))

def reorgMutManual : Stmt → List ReorgStep
  | .assign (.var "v" .int) (.op (.copy (.deref (.var "x" (.refMut 0 .int))))) => [.endMut 2]
  | _ => []

#compile_llbc (reorg := reorgMutManual) [reorgMutFd] reorgMutFd

#print reorg_mut
#print axioms reorg_mut_borrow_checks

section ManualReorgWPTests

variable {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF]

theorem reorg_mut_wpPure (x : Int) :
    ⊢@{IProp GF} wpPure ⊤ (reorg_mut x)
      (fun res => iprop(⌜res.1 = 42⌝ ∗ wpPure ⊤ (res.2 ()) (fun x' => iprop(⌜x' = 42⌝)))) := by
  dsimp only [reorg_mut]
  wp_pures
  imodintro
  isplitr
  · ipureintro; trivial
  · wp_pures

end ManualReorgWPTests

/-! ## 7. `absPermProjs` & `absClearSymB` Regression Tests (`rev-stage1a-core` `P2-1`) -/

def idEitherMutFd : FunDecl where
  name := "id_either_mut"
  regions := [0]
  params := [("x", .sum (.refMut 0 .int) .unit)]
  locals := []
  retVar := "ret"
  retTy := .sum (.refMut 0 .int) .unit
  body :=
    .seq (.assign (.var "ret" (.sum (.refMut 0 .int) .unit))
        (.op (.move (.var "x" (.sum (.refMut 0 .int) .unit)))))
      .ret

#compile_llbc [idEitherMutFd] idEitherMutFd

#print id_either_mut
#print axioms id_either_mut_borrow_checks

def testRegAdt (ρ : RegionVar) : LeanDev.LLBC.AdtSpec :=
  .mk "TestRegAdt" .nil 0 .unit
    { isFreeze := Bool.true, isSend := Bool.false, isSync := Bool.false }
    [ρ] [none]

def dropRefRegAdtFd : FunDecl where
  name := "drop_ref_reg_adt"
  regions := [0, 1]
  params := [("x", .ref 1 (.adt (testRegAdt 0)))]
  locals := []
  retVar := "ret"
  retTy := .unit
  body :=
    .seq (.assign (.var "ret" .unit) (.op (.lit .unit)))
      .ret

#compile_llbc [dropRefRegAdtFd] dropRefRegAdtFd

#print drop_ref_reg_adt
#print axioms drop_ref_reg_adt_borrow_checks

end LeanDev.Elab.Tests
