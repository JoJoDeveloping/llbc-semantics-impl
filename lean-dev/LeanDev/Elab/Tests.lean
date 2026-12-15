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

/-! ## 8. First-Class `'static` Lifetimes (`A_static`, `freezeStatic`, Join, & Zero-Back-Closure) -/

def boxLeakStaticIntFd : FunDecl where
  name := "box_leak_static_int"
  regions := []
  params := [("x", .int)]
  locals := []
  retVar := "ret"
  retTy := .refMut staticRegion .int
  body := .panic

def boxLeakStaticEnv : FnEnv EmptyE
  | "box_leak_static_int" => some fun
    | [dv] => .ret (.inl (dv, []))
    | _ => ITree.ub
  | _ => none

def addTenFinFd : FunDecl where
  name := "add_ten_fin"
  regions := [0]
  params := [("r", .refMut 0 .int)]
  locals := []
  retVar := "ret"
  retTy := .unit
  body :=
    .seq (.assign (.deref (.var "r" (.refMut 0 .int)))
        (.binop .add (.copy (.deref (.var "r" (.refMut 0 .int)))) (.lit (.int 10))))
      (.seq (.assign (.var "ret" .unit) (.op (.lit .unit))) .ret)

def readStaticShrFd : FunDecl where
  name := "read_static_shr"
  regions := []
  params := [("s", .ref staticRegion .int)]
  locals := []
  retVar := "ret"
  retTy := .int
  body :=
    .seq (.assign (.var "ret" .int) (.op (.copy (.deref (.var "s" (.ref staticRegion .int))))))
      .ret

def bumpStaticMutFd : FunDecl where
  name := "bump_static_mut"
  regions := []
  params := [("p", .refMut staticRegion .int)]
  locals := []
  retVar := "ret"
  retTy := .refMut staticRegion .int
  body :=
    .seq (.assign (.deref (.var "p" (.refMut staticRegion .int)))
        (.binop .add (.copy (.deref (.var "p" (.refMut staticRegion .int)))) (.lit (.int 1))))
      (.seq (.assign (.var "ret" (.refMut staticRegion .int))
          (.op (.move (.var "p" (.refMut staticRegion .int)))))
        .ret)

def makeStaticShrFd : FunDecl where
  name := "make_static_shr"
  regions := []
  params := [("x", .int)]
  locals := [("p", .refMut staticRegion .int)]
  retVar := "ret"
  retTy := .ref staticRegion .int
  body :=
    .seq (.call (.var "p" (.refMut staticRegion .int)) "box_leak_static_int" [.copy (.var "x" .int)])
      (.seq (.assign (.var "ret" (.ref staticRegion .int))
          (.sharedBorrow (.deref (.var "p" (.refMut staticRegion .int)))))
        .ret)

def staticWorkflowFd : FunDecl where
  name := "static_workflow"
  regions := []
  params := [("cond", .bool)]
  locals := [
    ("p", .refMut staticRegion .int),
    ("r_tmp", .refMut 0 .int),
    ("u_tmp", .unit),
    ("q", .refMut staticRegion .int),
    ("q2", .refMut staticRegion .int),
    ("pf", .refMut staticRegion .int),
    ("sf", .ref staticRegion .int),
    ("vf", .int),
    ("acc", .int)
  ]
  retVar := "ret"
  retTy := .int
  body :=
    .seq (.call (.var "p" (.refMut staticRegion .int)) "box_leak_static_int" [.lit (.int 10)])
    (.seq (.assign (.deref (.var "p" (.refMut staticRegion .int)))
        (.binop .add (.copy (.deref (.var "p" (.refMut staticRegion .int)))) (.lit (.int 32))))
    (.seq (.assign (.var "r_tmp" (.refMut 0 .int))
        (.mutBorrow (.deref (.var "p" (.refMut staticRegion .int)))))
    (.seq (.call (.var "u_tmp" .unit) "add_ten_fin" [.move (.var "r_tmp" (.refMut 0 .int))])
    (.seq (.ite (.copy (.var "cond" .bool))
        (.call (.var "q" (.refMut staticRegion .int)) "box_leak_static_int" [.lit (.int 1)])
        (.call (.var "q" (.refMut staticRegion .int)) "box_leak_static_int" [.lit (.int 2)]))
    (.seq (.call (.var "q2" (.refMut staticRegion .int)) "bump_static_mut"
        [.move (.var "q" (.refMut staticRegion .int))])
    (.seq (.call (.var "pf" (.refMut staticRegion .int)) "box_leak_static_int" [.lit (.int 5)])
    (.seq (.assign (.var "sf" (.ref staticRegion .int))
        (.sharedBorrow (.deref (.var "pf" (.refMut staticRegion .int)))))
    (.seq (.call (.var "vf" .int) "read_static_shr" [.move (.var "sf" (.ref staticRegion .int))])
    (.seq (.assign (.var "acc" .int)
        (.binop .add (.copy (.deref (.var "p" (.refMut staticRegion .int))))
          (.copy (.deref (.var "q2" (.refMut staticRegion .int))))))
    (.seq (.assign (.var "ret" .int)
        (.binop .add (.copy (.var "acc" .int)) (.copy (.var "vf" .int))))
      .ret))))))))))

def staticTestProg : Prog :=
  [boxLeakStaticIntFd, addTenFinFd, readStaticShrFd, bumpStaticMutFd, makeStaticShrFd, staticWorkflowFd]

#compile_llbc (fnEnv := boxLeakStaticEnv) staticTestProg addTenFinFd
#compile_llbc (fnEnv := boxLeakStaticEnv) staticTestProg readStaticShrFd
#compile_llbc (fnEnv := boxLeakStaticEnv) staticTestProg bumpStaticMutFd
#compile_llbc (fnEnv := boxLeakStaticEnv) staticTestProg makeStaticShrFd

def staticFullEnv : FnEnv EmptyE :=
  buildFnEnv
    [ ("add_ten_fin", wrapFnToSem addTenFinFd add_ten_fin),
      ("read_static_shr", wrapFnToSem readStaticShrFd read_static_shr),
      ("bump_static_mut", wrapFnToSem bumpStaticMutFd bump_static_mut),
      ("make_static_shr", wrapFnToSem makeStaticShrFd make_static_shr) ]
    boxLeakStaticEnv

#compile_llbc (fnEnv := staticFullEnv) staticTestProg staticWorkflowFd

-- Verify zero backward closures on `'static`-returning functions (`EraseReturn` is pure `Int`!):
example : (bump_static_mut : Int → ITree (BaseE ⊕ₑ EmptyE) Int) = bump_static_mut := rfl
example : (make_static_shr : Int → ITree (BaseE ⊕ₑ EmptyE) Int) = make_static_shr := rfl
example : (static_workflow : Bool → ITree (BaseE ⊕ₑ EmptyE) Int) = static_workflow := rfl

-- Negative borrow-checker tests: reject `'0 ↦ 'static` escalation and invalid `'static` shapes
example :
    let Ω_fin : State :=
      { env := ∅
        abs := [{ absId := 0, regions := [0], vals := [.loanMut 1 .int] }] }
    wellTypedArg? Ω_fin [0] (.borrowMut 1 (.lit (.int 0))) (.refMut staticRegion .int) = Bool.false := by
  decide

example :
    let Ω_fin : State :=
      { env := ∅
        abs := [{ absId := 0, regions := [0], vals := [.loanShr 1 (.lit (.int 0))] }] }
    wellTypedArg? Ω_fin [0] (.borrowShr 1 .int) (.ref staticRegion .int) = Bool.false := by
  decide

example : (Ty.refMut 0 (.ref staticRegion .int)).staticShapeOk = Bool.false := by decide
example : (Ty.ref staticRegion (.ref 0 .int)).staticShapeOk = Bool.false := by decide
example : (Ty.sum (.refMut staticRegion .int) .unit).staticShapeOk = Bool.false := by decide

-- Test `if/else` join of branch-local `&'static Int` shared borrows (both via `make_static_shr`
-- and via branch-local `box_leak_static_int` + `&*p` frozen across `botVars` join!)
def staticShrJoinFd : FunDecl where
  name := "static_shr_join"
  regions := []
  params := [("c1", .bool), ("c2", .bool)]
  locals := [
    ("s1", .ref staticRegion .int),
    ("p_l", .refMut staticRegion .int),
    ("p_r", .refMut staticRegion .int),
    ("s2", .ref staticRegion .int),
    ("v1", .int),
    ("v2", .int)
  ]
  retVar := "ret"
  retTy := .int
  body :=
    .seq (.ite (.copy (.var "c1" .bool))
        (.call (.var "s1" (.ref staticRegion .int)) "make_static_shr" [.lit (.int 10)])
        (.call (.var "s1" (.ref staticRegion .int)) "make_static_shr" [.lit (.int 20)]))
    (.seq (.ite (.copy (.var "c2" .bool))
        (.seq (.call (.var "p_l" (.refMut staticRegion .int)) "box_leak_static_int" [.lit (.int 3)])
          (.assign (.var "s2" (.ref staticRegion .int))
            (.sharedBorrow (.deref (.var "p_l" (.refMut staticRegion .int))))))
        (.seq (.call (.var "p_r" (.refMut staticRegion .int)) "box_leak_static_int" [.lit (.int 4)])
          (.assign (.var "s2" (.ref staticRegion .int))
            (.sharedBorrow (.deref (.var "p_r" (.refMut staticRegion .int)))))))
    (.seq (.call (.var "v1" .int) "read_static_shr" [.move (.var "s1" (.ref staticRegion .int))])
    (.seq (.call (.var "v2" .int) "read_static_shr" [.move (.var "s2" (.ref staticRegion .int))])
    (.seq (.assign (.var "ret" .int)
        (.binop .add (.copy (.var "v1" .int)) (.copy (.var "v2" .int))))
      .ret))))

def staticShrJoinProg : Prog := staticTestProg ++ [staticShrJoinFd]

#compile_llbc (fnEnv := staticFullEnv) staticShrJoinProg staticShrJoinFd

example : (static_shr_join : Bool × Bool → ITree (BaseE ⊕ₑ EmptyE) Int) = static_shr_join := rfl

-- Test `#compile_llbc_prog` mixing a Stage-1b nested signature with a flat `'static` function
-- (exercising `BorrowChecksSem.to_borrowChecksSemNested` when `Ω₀.abs` holds `A_static`):
def nestedIdForProgFd : FunDecl where
  name := "nested_id_for_prog"
  regions := [0, 1]
  params := [("pp", .refMut 0 (.refMut 1 .int))]
  locals := []
  retVar := "ret"
  retTy := .refMut 0 (.refMut 1 .int)
  body :=
    .seq (.assign (.var "ret" (.refMut 0 (.refMut 1 .int)))
        (.op (.move (.var "pp" (.refMut 0 (.refMut 1 .int))))))
      .ret

def mixedStaticNestedProg : LLBCSharp.Prog :=
  [readStaticShrFd, bumpStaticMutFd, nestedIdForProgFd]

namespace MixedStaticNestedProg
#compile_llbc_prog mixedStaticNestedProg
end MixedStaticNestedProg

/-! ## 9. Fix #6 Structural Pair Freeze, Sub-Borrow `&((*q).0)`, & `'static` Loop Regression Tests -/

def readFinIntFd : FunDecl where
  name := "read_fin_int"
  regions := [0]
  params := [("r", .ref 0 .int)]
  locals := []
  retVar := "ret"
  retTy := .int
  body :=
    .seq (.assign (.var "ret" .int) (.op (.copy (.deref (.var "r" (.ref 0 .int))))))
      .ret

def sumFinAndStaticFd : FunDecl where
  name := "sum_fin_and_static"
  regions := [0]
  params := [("pr", .pair (.ref 0 .int) (.ref staticRegion .int))]
  locals := [("a", .int), ("b", .int)]
  retVar := "ret"
  retTy := .int
  body :=
    .seq (.assign (.var "a" .int)
        (.op (.copy (.deref (.proj (.var "pr" (.pair (.ref 0 .int) (.ref staticRegion .int))) .fst)))))
    (.seq (.assign (.var "b" .int)
        (.op (.copy (.deref (.proj (.var "pr" (.pair (.ref 0 .int) (.ref staticRegion .int))) .snd)))))
    (.seq (.assign (.var "ret" .int) (.binop .add (.move (.var "a" .int)) (.move (.var "b" .int))))
      .ret))

def fix6SelectiveFreezeFd : FunDecl where
  name := "fix6_selective_freeze"
  regions := []
  params := [
    ("p1", .refMut staticRegion .int),
    ("p2", .refMut staticRegion .int),
    ("p3", .refMut staticRegion .int),
    ("q", .ref staticRegion (.pair .int .int))
  ]
  locals := [
    ("s1_fin", .ref 0 .int),
    ("v1", .int),
    ("s1_p", .ref 0 .int),
    ("s2_p", .ref staticRegion .int),
    ("v2", .int),
    ("s3_a", .ref 0 .int),
    ("s3_b", .ref staticRegion .int),
    ("v3", .int),
    ("sq0", .ref staticRegion .int),
    ("vq0", .int),
    ("vq1", .int),
    ("acc", .int)
  ]
  retVar := "ret"
  retTy := .int
  body :=
    -- 1. Finite `&'0 Int` helper must NOT freeze `p1`, so `*p1 := *p1 + 5` succeeds afterwards:
    .seq (.assign (.var "s1_fin" (.ref 0 .int))
        (.sharedBorrow (.deref (.var "p1" (.refMut staticRegion .int)))))
    (.seq (.call (.var "v1" .int) "read_fin_int" [.move (.var "s1_fin" (.ref 0 .int))])
    (.seq (.assign (.deref (.var "p1" (.refMut staticRegion .int)))
        (.binop .add (.copy (.deref (.var "p1" (.refMut staticRegion .int)))) (.lit (.int 5))))
    -- 2. Structural pair `(&*p1, &*p2)` -> `(&'0 Int, &'static Int)` freezes ONLY `p2`, keeping `p1` mutable:
    (.seq (.assign (.var "s1_p" (.ref 0 .int))
        (.sharedBorrow (.deref (.var "p1" (.refMut staticRegion .int)))))
    (.seq (.assign (.var "s2_p" (.ref staticRegion .int))
        (.sharedBorrow (.deref (.var "p2" (.refMut staticRegion .int)))))
    (.seq (.call (.var "v2" .int) "sum_fin_and_static"
        [.pair (.move (.var "s1_p" (.ref 0 .int))) (.move (.var "s2_p" (.ref staticRegion .int)))])
    (.seq (.assign (.deref (.var "p1" (.refMut staticRegion .int)))
        (.binop .add (.copy (.deref (.var "p1" (.refMut staticRegion .int)))) (.move (.var "v2" .int))))
    -- 3. Pair `(&*p3, &*p3)` where component 0 -> `&'0 Int` and component 1 -> `&'static Int`:
    (.seq (.assign (.var "s3_a" (.ref 0 .int))
        (.sharedBorrow (.deref (.var "p3" (.refMut staticRegion .int)))))
    (.seq (.assign (.var "s3_b" (.ref staticRegion .int))
        (.sharedBorrow (.deref (.var "p3" (.refMut staticRegion .int)))))
    (.seq (.call (.var "v3" .int) "sum_fin_and_static"
        [.pair (.move (.var "s3_a" (.ref 0 .int))) (.move (.var "s3_b" (.ref staticRegion .int)))])
    -- 4. Sub-borrow `&((*q).fst)` at `&'static Int` (`WellTypedArg.staticShared` at inner sub-hole + inner sub-loan end):
    (.seq (.assign (.var "sq0" (.ref staticRegion .int))
        (.sharedBorrow (.proj (.deref (.var "q" (.ref staticRegion (.pair .int .int)))) .fst)))
    (.seq (.call (.var "vq0" .int) "read_static_shr" [.move (.var "sq0" (.ref staticRegion .int))])
    (.seq (.assign (.var "vq1" .int)
        (.op (.copy (.proj (.deref (.var "q" (.ref staticRegion (.pair .int .int)))) .snd))))
    (.seq (.assign (.var "acc" .int)
        (.binop .add (.copy (.deref (.var "p1" (.refMut staticRegion .int)))) (.move (.var "v1" .int))))
    (.seq (.assign (.var "acc" .int) (.binop .add (.move (.var "acc" .int)) (.move (.var "v3" .int))))
    (.seq (.assign (.var "acc" .int) (.binop .add (.move (.var "acc" .int)) (.move (.var "vq0" .int))))
    (.seq (.assign (.var "ret" .int) (.binop .add (.move (.var "acc" .int)) (.move (.var "vq1" .int))))
      .ret))))))))))))))))

def partialMoveStaticPairFd : FunDecl where
  name := "partial_move_static_pair"
  regions := []
  params := [
    ("cond", .bool),
    ("pr", .pair (.refMut staticRegion .int) (.refMut staticRegion .int))
  ]
  locals := [("dropped_fst", .refMut staticRegion .int)]
  retVar := "ret"
  retTy := .int
  body :=
    .seq (.ite (.copy (.var "cond" .bool))
        (.assign (.var "dropped_fst" (.refMut staticRegion .int))
          (.op (.move (.proj (.var "pr" (.pair (.refMut staticRegion .int) (.refMut staticRegion .int))) .fst))))
        .skip)
      (.seq (.assign (.var "ret" .int)
          (.op (.copy (.deref (.proj (.var "pr" (.pair (.refMut staticRegion .int) (.refMut staticRegion .int))) .snd)))))
        .ret)

def fix6StaticPairProg : LLBCSharp.Prog :=
  [readFinIntFd, readStaticShrFd, sumFinAndStaticFd, fix6SelectiveFreezeFd, partialMoveStaticPairFd]

namespace Fix6StaticPairProg
#compile_llbc_prog fix6StaticPairProg
example :
    (fix6_selective_freeze : Int × Int × Int × (Int × Int) → ITree (BaseE ⊕ₑ EmptyE) Int) =
    fix6_selective_freeze := rfl
example :
    (partial_move_static_pair : Bool × (Int × Int) → ITree (BaseE ⊕ₑ EmptyE) Int) =
    partial_move_static_pair := rfl
end Fix6StaticPairProg

-- Loops with live `'static` borrow in `A_static` (both pure `'static` loop and mixed `'0 + 'static` loop):
def staticLoopAccumFd : FunDecl where
  name := "static_loop_accum"
  regions := []
  params := [("p", .refMut staticRegion .int), ("n", .int)]
  locals := [("c", .bool)]
  retVar := "ret"
  retTy := .int
  body :=
    .seq (.loop
      (.seq (.assign (.var "c" .bool) (.binop .le (.copy (.var "n" .int)) (.lit (.int 0))))
        (.ite (.move (.var "c" .bool))
          (.brk 0)
          (.seq (.assign (.deref (.var "p" (.refMut staticRegion .int)))
              (.binop .add (.copy (.deref (.var "p" (.refMut staticRegion .int)))) (.copy (.var "n" .int))))
            (.seq (.assign (.var "n" .int) (.binop .sub (.move (.var "n" .int)) (.lit (.int 1))))
              (.cont 0))))))
      (.seq (.assign (.var "ret" .int) (.op (.copy (.deref (.var "p" (.refMut staticRegion .int))))))
        .ret)

def staticAndFinLoopFd : FunDecl where
  name := "static_and_fin_loop"
  regions := [0]
  params := [("r_fin", .refMut 0 .int), ("p_st", .refMut staticRegion .int), ("n", .int)]
  locals := [("c", .bool)]
  retVar := "ret"
  retTy := .int
  body :=
    .seq (.loop
      (.seq (.assign (.var "c" .bool) (.binop .le (.copy (.var "n" .int)) (.lit (.int 0))))
        (.ite (.move (.var "c" .bool))
          (.brk 0)
          (.seq (.assign (.deref (.var "r_fin" (.refMut 0 .int)))
              (.binop .add (.copy (.deref (.var "r_fin" (.refMut 0 .int)))) (.lit (.int 1))))
            (.seq (.assign (.deref (.var "p_st" (.refMut staticRegion .int)))
                (.binop .add (.copy (.deref (.var "p_st" (.refMut staticRegion .int)))) (.copy (.var "n" .int))))
              (.seq (.assign (.var "n" .int) (.binop .sub (.move (.var "n" .int)) (.lit (.int 1))))
                (.cont 0)))))))
      (.seq (.assign (.var "ret" .int) (.op (.copy (.deref (.var "p_st" (.refMut staticRegion .int))))))
        .ret)

def staticLoopProg : LLBCSharp.Prog :=
  [staticLoopAccumFd, staticAndFinLoopFd]

namespace StaticLoopProg
#compile_llbc_prog staticLoopProg
example : (static_loop_accum : Int × Int → ITree (BaseE ⊕ₑ EmptyE) Int) = static_loop_accum := rfl
example :
    (static_and_fin_loop :
      Int × Int × Int → ITree (BaseE ⊕ₑ EmptyE) (Int × (Unit → ITree (BaseE ⊕ₑ EmptyE) Int))) =
    static_and_fin_loop := rfl
end StaticLoopProg

/-! ## 10. Phase 4 Panic/Unwinding, Abort, Recursive Tier-1 Unwind, & Tier-3 (`FnLeanPanic*`) Suite -/

-- 10a. Self-recursive panicking Tier-1 function (`ITree.mrec` + `ITree.unwind`)
def checkedSumRecDecl : LeanDev.LLBC.FunDecl where
  name := "checked_sum_rec"
  regions := []
  params := [("n", .int)]
  locals := [("c_neg", .bool), ("c_zero", .bool), ("n1", .int), ("sub", .int)]
  retVar := "ret"
  retTy := .int
  body :=
    .seq (.assign (.var "c_neg" .bool) (.binop .le (.copy (.var "n" .int)) (.lit (.int (-1)))))
      (.ite (.move (.var "c_neg" .bool))
        .panic
        (.seq (.assign (.var "c_zero" .bool) (.binop .eq (.copy (.var "n" .int)) (.lit (.int 0))))
          (.seq (.ite (.move (.var "c_zero" .bool))
            (.assign (.var "ret" .int) (.op (.lit (.int 0))))
            (.seq (.assign (.var "n1" .int) (.binop .sub (.copy (.var "n" .int)) (.lit (.int 1))))
              (.seq (.call (.var "sub" .int) "checked_sum_rec" [.move (.var "n1" .int)])
                (.assign (.var "ret" .int) (.binop .add (.move (.var "n" .int)) (.move (.var "sub" .int)))))))
            .ret)))

#compile_llbc [checkedSumRecDecl] checkedSumRecDecl

example : (checked_sum_rec : Int → ITree (BaseE ⊕ₑ EmptyE) Int) = checked_sum_rec := rfl

-- 10b. Double-panic `.abort` guard (`onUnwind := .abort` makes `mayUnwind = false` and emits `_noUnwind`)
def mayFailTier1Decl : LeanDev.LLBC.FunDecl where
  name := "may_fail_tier1"
  regions := []
  params := [("x", .int)]
  locals := [("c", .bool)]
  retVar := "ret"
  retTy := .int
  body :=
    .seq (.assign (.var "c" .bool) (.binop .le (.copy (.var "x" .int)) (.lit (.int 0))))
      (.ite (.move (.var "c" .bool))
        .panic
        (.seq (.assign (.var "ret" .int) (.op (.move (.var "x" .int)))) .ret))

def guardedByAbortDecl : LeanDev.LLBC.FunDecl where
  name := "guarded_by_abort"
  regions := []
  params := [("x", .int)]
  locals := [("y", .int)]
  retVar := "ret"
  retTy := .int
  body :=
    .seq (.call (.var "y" .int) "may_fail_tier1" [.move (.var "x" .int)] .abort)
      (.seq (.assign (.var "ret" .int) (.binop .add (.move (.var "y" .int)) (.lit (.int 1))))
        .ret)

namespace AbortGuardProg
def abortGuardProg : LeanDev.LLBC.Prog := [mayFailTier1Decl, guardedByAbortDecl]
#compile_llbc_prog abortGuardProg
example : HasDeepNoUnwind.deepNoUnwind guarded_by_abort := guarded_by_abort_noUnwind
end AbortGuardProg

-- 10c. Mixed Tier-1 + Tier-2 + Tier-3 (Stage 1a Flat) `#compile_llbc_prog`
def tier2AddDecl : LeanDev.LLBC.FunDecl where
  name := "ref_add"
  regions := [0]
  params := [("r", .refMut 0 .int), ("d", .int)]
  locals := []
  retVar := "ret"
  retTy := .unit
  body :=
    .seq (.assign (.deref (.var "r" (.refMut 0 .int)))
        (.binop .add (.copy (.deref (.var "r" (.refMut 0 .int)))) (.move (.var "d" .int))))
      (.seq (.assign (.var "ret" .unit) (.op (.lit .unit))) .ret)

def tier3CheckedIncrDecl : LeanDev.LLBC.FunDecl where
  name := "checked_incr"
  regions := [0]
  params := [("r", .refMut 0 .int), ("lim", .int)]
  locals := [("nv", .int), ("bad", .bool)]
  retVar := "ret"
  retTy := .int
  body :=
    .seq (.assign (.var "nv" .int)
        (.binop .add (.copy (.deref (.var "r" (.refMut 0 .int)))) (.lit (.int 1))))
    (.seq (.assign (.deref (.var "r" (.refMut 0 .int))) (.op (.copy (.var "nv" .int))))
    (.seq (.assign (.var "bad" .bool) (.binop .le (.copy (.var "lim" .int)) (.copy (.var "nv" .int))))
      (.ite (.move (.var "bad" .bool))
        .panic
        (.seq (.assign (.var "ret" .int) (.op (.move (.var "nv" .int)))) .ret))))

def tier1CallerUnwDecl : LeanDev.LLBC.FunDecl where
  name := "caller_tier3_unw"
  regions := [0]
  params := [("init", .int), ("lim", .int)]
  locals := [("y", .int), ("p1", .refMut 0 .int), ("u", .unit), ("p2", .refMut 0 .int), ("v", .int)]
  retVar := "ret"
  retTy := .int
  body :=
    .seq (.assign (.var "y" .int) (.op (.move (.var "init" .int))))
    (.seq (.assign (.var "p1" (.refMut 0 .int)) (.mutBorrow (.var "y" .int)))
    (.seq (.call (.var "u" .unit) "ref_add" [.move (.var "p1" (.refMut 0 .int)), .lit (.int 5)])
    (.seq (.assign (.var "p2" (.refMut 0 .int)) (.mutBorrow (.var "y" .int)))
    (.seq (.call (.var "v" .int) "checked_incr" [.move (.var "p2" (.refMut 0 .int)), .move (.var "lim" .int)])
    (.seq (.assign (.var "ret" .int) (.binop .add (.move (.var "v" .int)) (.copy (.var "y" .int))))
      .ret)))))

def tier1CallerRecoverDecl : LeanDev.LLBC.FunDecl where
  name := "caller_tier3_recover"
  regions := [0]
  params := [("init", .int), ("lim", .int)]
  locals := [("y", .int), ("p", .refMut 0 .int), ("v", .int)]
  retVar := "ret"
  retTy := .int
  body :=
    .seq (.assign (.var "y" .int) (.op (.move (.var "init" .int))))
    (.seq (.assign (.var "p" (.refMut 0 .int)) (.mutBorrow (.var "y" .int)))
    (.seq (.call (.var "v" .int) "checked_incr"
        [.move (.var "p" (.refMut 0 .int)), .move (.var "lim" .int)]
        (.seq (.assign (.var "ret" .int) (.op (.copy (.var "y" .int)))) .ret))
    (.seq (.assign (.var "ret" .int) (.binop .add (.move (.var "v" .int)) (.copy (.var "y" .int))))
      .ret)))

namespace MixedTier3FlatProg
def mixedTier3Prog : LeanDev.LLBC.Prog :=
  [tier2AddDecl, tier3CheckedIncrDecl, tier1CallerUnwDecl, tier1CallerRecoverDecl]

#compile_llbc_prog mixedTier3Prog

-- Tier 2 signature: `(PUnit × (PUnit → ITree _ Int))`
example :
    (ref_add : Int × Int → ITree (BaseE ⊕ₑ EmptyE) (PUnit × (PUnit → ITree (BaseE ⊕ₑ EmptyE) Int))) =
    ref_add := rfl

-- Tier 3 signature: `(Int × (PUnit → ITree _ Int)) ⊕ (PUnit → ITree _ Int)` + `BorrowChecksITreePanic`
example :
    (checked_incr :
      Int × Int →
        ITree (BaseE ⊕ₑ EmptyE)
          ((Int × (PUnit → ITree (BaseE ⊕ₑ EmptyE) Int)) ⊕ (PUnit → ITree (BaseE ⊕ₑ EmptyE) Int))) =
    checked_incr := rfl

example :
    BorrowChecksITreePanic (toSymbolicProg mixedTier3Prog)
      (buildFnEnv [("ref_add", wrapFnToSem (toSymbolicFunDecl tier2AddDecl) ref_add)] (fun _ => none))
      (toSymbolicFunDecl tier3CheckedIncrDecl) checked_incr :=
  checked_incr_borrow_checks

-- `<prog>_fnEnv` wraps Tier-3 `checked_incr` with `wrapFnToSemPanic`:
example :
    mixedTier3Prog_fnEnv "checked_incr" =
      some (wrapFnToSemPanic (toSymbolicFunDecl tier3CheckedIncrDecl) checked_incr) := by
  simp

-- Tier 1 callers keep clean `Int × Int → ITree (BaseE ⊕ₑ EmptyE) Int` signature:
example : (caller_tier3_unw : Int × Int → ITree (BaseE ⊕ₑ EmptyE) Int) = caller_tier3_unw := rfl
example : (caller_tier3_recover : Int × Int → ITree (BaseE ⊕ₑ EmptyE) Int) = caller_tier3_recover := rfl
end MixedTier3FlatProg

-- 10d. Tier-3 Stage 1b Nested (`&'0 mut &'1 mut Int` conditional panic)
def tier3NestedSetDecl : LeanDev.LLBC.FunDecl where
  name := "nested_checked_set"
  regions := [0, 1]
  params := [("pp", .refMut 0 (.refMut 1 .int)), ("fail", .bool)]
  locals := []
  retVar := "ret"
  retTy := .unit
  body :=
    .seq (.assign (.deref (.deref (.var "pp" (.refMut 0 (.refMut 1 .int))))) (.op (.lit (.int 77))))
      (.ite (.move (.var "fail" .bool))
        .panic
        (.seq (.assign (.var "ret" .unit) (.op (.lit .unit))) .ret))

def tier3NestedIdDecl : LeanDev.LLBC.FunDecl where
  name := "nested_checked_id"
  regions := [0, 1]
  params := [("pp", .refMut 0 (.refMut 1 .int)), ("fail", .bool)]
  locals := []
  retVar := "ret"
  retTy := .refMut 0 (.refMut 1 .int)
  body :=
    .ite (.move (.var "fail" .bool))
      .panic
      (.seq (.assign (.var "ret" (.refMut 0 (.refMut 1 .int)))
          (.op (.move (.var "pp" (.refMut 0 (.refMut 1 .int))))))
        .ret)

namespace Tier3NestedProg
def tier3NestedProg : LeanDev.LLBC.Prog := [tier3NestedSetDecl, tier3NestedIdDecl]
#compile_llbc_prog tier3NestedProg

example :
    BorrowChecksITreePanicNested
      (SafeProg.toSymbolicProg (SafeProg.inferOfProg tier3NestedProg))
      (fun _ => none)
      (SafeFunDecl.toSymbolicFunDecl (SafeFunDecl.inferOfDecl tier3NestedSetDecl))
      nested_checked_set :=
  nested_checked_set_borrow_checks

example :
    BorrowChecksITreePanicNested
      (SafeProg.toSymbolicProg (SafeProg.inferOfProg tier3NestedProg))
      (buildFnEnv [("nested_checked_set",
        wrapFnToSemPanicNested
          (SafeFunDecl.toSymbolicFunDecl (SafeFunDecl.inferOfDecl tier3NestedSetDecl))
          nested_checked_set)] (fun _ => none))
      (SafeFunDecl.toSymbolicFunDecl (SafeFunDecl.inferOfDecl tier3NestedIdDecl))
      nested_checked_id :=
  nested_checked_id_borrow_checks
end Tier3NestedProg

-- 10e. Tier-3 Stage 2b DAG (`outlives := [(0, 1)]` conditional reborrow + panic dropping `retVar`)
def tier3DagChooseDecl : LeanDev.LLBC.FunDecl where
  name := "dag_choose_or_panic"
  regions := [0, 1]
  outlives := [(0, 1)]
  params := [("take_first", .bool), ("fail", .bool), ("x", .refMut 0 .int), ("y", .refMut 1 .int)]
  locals := []
  retVar := "ret"
  retTy := .refMut 1 .int
  body :=
    .seq (.ite (.move (.var "take_first" .bool))
        (.assign (.var "ret" (.refMut 1 .int)) (.mutBorrow (.deref (.var "x" (.refMut 0 .int)))))
        (.assign (.var "ret" (.refMut 1 .int)) (.op (.move (.var "y" (.refMut 1 .int))))))
      (.ite (.move (.var "fail" .bool))
        .panic
        .ret)

namespace Tier3DagProg
def tier3DagProg : LeanDev.LLBC.Prog := [tier3DagChooseDecl]
#compile_llbc_prog tier3DagProg

example :
    BorrowChecksITreePanicDag
      (SafeProg.toSymbolicProg (SafeProg.inferOfProg tier3DagProg))
      (fun _ => none)
      (SafeFunDecl.toSymbolicFunDecl (SafeFunDecl.inferOfDecl tier3DagChooseDecl))
      dag_choose_or_panic :=
  dag_choose_or_panic_borrow_checks
end Tier3DagProg

-- 10f. Cross-program `wrapFnToSemPanic` auto-detection & explicit `(externMayUnwind := ...)` option
namespace ExternUnwindTests
def checkedIncrExtStub : FunDecl where
  name := "checked_incr"
  regions := [0]
  params := [("r", .refMut 0 .int), ("lim", .int)]
  locals := []
  retVar := "_extern_ret"
  retTy := .int
  body := .panic

def extCallerFd : FunDecl := toSymbolicFunDecl tier1CallerRecoverDecl

-- Auto-detects `wrapFnToSemPanic` in `mixedTier3Prog_fnEnv` without explicit `(externMayUnwind := ...)`:
#compile_llbc (name := ext_caller_auto) (fnEnv := MixedTier3FlatProg.mixedTier3Prog_fnEnv)
  [checkedIncrExtStub, extCallerFd] extCallerFd

-- Explicit `(externMayUnwind := ...)` option on `#compile_llbc`:
#compile_llbc (name := ext_caller_opt) (fnEnv := MixedTier3FlatProg.mixedTier3Prog_fnEnv)
  (externMayUnwind := fun nm => nm == "checked_incr")
  [checkedIncrExtStub, extCallerFd] extCallerFd

example : (ext_caller_auto : Int × Int → ITree (BaseE ⊕ₑ EmptyE) Int) = ext_caller_opt := rfl
end ExternUnwindTests

-- 10g. Strict Zero-Extra-Axiom Verification (`[propext, Classical.choice, Quot.sound]` only)
/--
info: 'LeanDev.Elab.Tests.checked_sum_rec_borrow_checks' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms checked_sum_rec_borrow_checks

/--
info: 'LeanDev.Elab.Tests.AbortGuardProg.abortGuardProg_borrow_checks' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms AbortGuardProg.abortGuardProg_borrow_checks

/--
info: 'LeanDev.Elab.Tests.MixedTier3FlatProg.mixedTier3Prog_borrow_checks' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MixedTier3FlatProg.mixedTier3Prog_borrow_checks

/--
info: 'LeanDev.Elab.Tests.Tier3NestedProg.tier3NestedProg_borrow_checks' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Tier3NestedProg.tier3NestedProg_borrow_checks

/--
info: 'LeanDev.Elab.Tests.Tier3DagProg.tier3DagProg_borrow_checks' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Tier3DagProg.tier3DagProg_borrow_checks

/--
info: 'LeanDev.Elab.Tests.ExternUnwindTests.ext_caller_opt_borrow_checks' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ExternUnwindTests.ext_caller_opt_borrow_checks

end LeanDev.Elab.Tests
