/-
  Delaborator & Pretty-Printer Tests for `#compile_llbc` `ITree` Programs
  (`LeanDev/Elab/DelabTests.lean`).

  Tests `#print`, `#print_itree`, `pp.itree.later`, and `pp.all` on:
  - pure arithmetic & branching
  - mutable-borrow backward closures (unused value and used value)
  - multi-region mutable borrows (`swap_mut`)
  - `Sum` / `Option` / `Bool` / `dite` / `Prod.casesOn` control flow
  - loops (`ITree.loop`) and mutual/self recursion (`ITree.mrec` + `ITree.call`)
  - `SpecE` externs using `ITree.trigger` called from `#compile_llbc`
-/
import LeanDev.LLBC
import LeanDev.Elab.CompileLLBC
import LeanDev.ITree.Delab
import LeanDev.Examples.Utils.FormatITree

namespace LeanDev.Elab.DelabTests

open LeanDev.ITree
open LeanDev.LLBCSharp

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

/--
info: def LeanDev.Elab.DelabTests.abs_diff : Int × Int → ITree (BaseE ⊕ₑ EmptyE) Int :=
fun args => if args.fst ≤ args.snd then pure (args.snd - args.fst) else pure (args.fst - args.snd)
-/
#guard_msgs in
#print abs_diff

/-! ## 2. Mutable Borrow Backward Closures (`ref_incr`, `main_incr`) -/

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

def mainIncrDecl : LeanDev.LLBC.FunDecl where
  name := "main_incr"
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
              (.seq (.assign (.var "ret" .unit) (.op (.lit .unit)))
                .ret)))))

def incrProg : LeanDev.LLBC.Prog := [refIncrDecl, mainIncrDecl]

#compile_llbc_prog incrProg

/--
info: def LeanDev.Elab.DelabTests.ref_incr : Int → ITree (BaseE ⊕ₑ EmptyE) (PUnit × (PUnit → ITree (BaseE ⊕ₑ EmptyE) Int)) :=
fun args => pure ((), fun y => pure (args + 1))
-/
#guard_msgs in
#print ref_incr

/--
info: def LeanDev.Elab.DelabTests.main_incr : PUnit → ITree (BaseE ⊕ₑ EmptyE) PUnit :=
fun args =>
  ITree.later
    (do
      let (_, back) ← ref_incr 0
      let a ← back ()
      if a = 1 then 
        return ()
      else
        ITree.unwind)
-/
#guard_msgs in
#print main_incr

section NoLater
set_option pp.itree.later false in
/--
info: def LeanDev.Elab.DelabTests.main_incr : PUnit → ITree (BaseE ⊕ₑ EmptyE) PUnit :=
fun args => do
  let (_, back) ← ref_incr 0
  let a ← back ()
  if a = 1 then 
    return ()
  else
    ITree.unwind
-/
#guard_msgs in
#print main_incr
end NoLater

/--
info: def LeanDev.Elab.DelabTests.main_incr : PUnit → ITree (BaseE ⊕ₑ EmptyE) PUnit :=
fun args => do
  let (_, back) ← ref_incr 0
  let a ← back ()
  if a = 1 then 
    return ()
  else
    ITree.unwind
-/
#guard_msgs in
#print_itree! main_incr

section PPAll
set_option pp.all true in
/--
info: def LeanDev.Elab.DelabTests.main_incr : PUnit.{1} →
  LeanDev.ITree.ITree.{0} (LeanDev.ITree.SumE.{0} LeanDev.ITree.BaseE.{0} LeanDev.ITree.EmptyE.{0}) PUnit.{1} :=
fun (args : PUnit.{1}) =>
  @LeanDev.ITree.ITree.later.{0} (LeanDev.ITree.SumE.{0} LeanDev.ITree.BaseE.{0} LeanDev.ITree.EmptyE.{0}) PUnit.{1}
    (@LeanDev.ITree.ITree.bind.{0} (LeanDev.ITree.SumE.{0} LeanDev.ITree.BaseE.{0} LeanDev.ITree.EmptyE.{0})
      (Prod.{0, 0} PUnit.{1}
        (PUnit.{1} →
          LeanDev.ITree.ITree.{0} (LeanDev.ITree.SumE.{0} LeanDev.ITree.BaseE.{0} LeanDev.ITree.EmptyE.{0}) Int))
      PUnit.{1} (LeanDev.Elab.DelabTests.ref_incr (@OfNat.ofNat.{0} Int (nat_lit 0) (@instOfNat (nat_lit 0))))
      fun
        (a :
          Prod.{0, 0} PUnit.{1}
            (PUnit.{1} →
              LeanDev.ITree.ITree.{0} (LeanDev.ITree.SumE.{0} LeanDev.ITree.BaseE.{0} LeanDev.ITree.EmptyE.{0}) Int)) =>
      @LeanDev.ITree.ITree.bind.{0} (LeanDev.ITree.SumE.{0} LeanDev.ITree.BaseE.{0} LeanDev.ITree.EmptyE.{0}) Int
        PUnit.{1} (a.2 Unit.unit) fun (a : Int) =>
        @ite.{1}
          (LeanDev.ITree.ITree.{0} (LeanDev.ITree.SumE.{0} LeanDev.ITree.BaseE.{0} LeanDev.ITree.EmptyE.{0}) PUnit.{1})
          (@Eq.{1} Int a (@OfNat.ofNat.{0} Int (nat_lit 1) (@instOfNat (nat_lit 1))))
          (Int.instDecidableEq a (@OfNat.ofNat.{0} Int (nat_lit 1) (@instOfNat (nat_lit 1))))
          (@LeanDev.ITree.ITree.ret.{0} (LeanDev.ITree.SumE.{0} LeanDev.ITree.BaseE.{0} LeanDev.ITree.EmptyE.{0}) Unit
            Unit.unit)
          (@LeanDev.ITree.ITree.unwind.{0} (LeanDev.ITree.SumE.{0} LeanDev.ITree.BaseE.{0} LeanDev.ITree.EmptyE.{0})
            (@LeanDev.ITree.instSubeffectInl.{0} LeanDev.ITree.BaseE.{0} LeanDev.ITree.BaseE.{0}
              LeanDev.ITree.EmptyE.{0} (@LeanDev.ITree.instSubeffectRefl.{0} LeanDev.ITree.BaseE.{0}))
            PUnit.{1}))
-/
#guard_msgs in
#print main_incr
end PPAll

/-! ## 3. Returning Value + Backward Closure (`bump_and_get`, `main_bump`) -/

def bumpAndGetDecl : LeanDev.LLBC.FunDecl where
  name := "bump_and_get"
  regions := [0]
  params := [("x", .refMut 0 .int)]
  locals := [("v", .int)]
  retVar := "ret"
  retTy := .int
  body :=
    .seq (.assign (.var "v" .int) (.op (.copy (.deref (.var "x" (.refMut 0 .int))))))
      (.seq (.assign (.deref (.var "x" (.refMut 0 .int))) (.binop .add (.copy (.var "v" .int)) (.lit (.int 1))))
        (.seq (.assign (.var "ret" .int) (.op (.move (.var "v" .int))))
          .ret))

def mainBumpDecl : LeanDev.LLBC.FunDecl where
  name := "main_bump"
  regions := [0]
  params := []
  locals := [("y", .int), ("py", .refMut 0 .int), ("r", .int), ("c1", .bool), ("c2", .bool)]
  retVar := "ret"
  retTy := .unit
  body :=
    .seq (.assign (.var "y" .int) (.op (.lit (.int 10))))
      (.seq (.assign (.var "py" (.refMut 0 .int)) (.mutBorrow (.var "y" .int)))
        (.seq (.call (.var "r" .int) "bump_and_get" [.move (.var "py" (.refMut 0 .int))])
          (.seq (.assign (.var "c1" .bool) (.binop .eq (.copy (.var "r" .int)) (.lit (.int 10))))
            (.seq (.ite (.move (.var "c1" .bool)) .skip .panic)
              (.seq (.assign (.var "c2" .bool) (.binop .eq (.copy (.var "y" .int)) (.lit (.int 11))))
                (.seq (.ite (.move (.var "c2" .bool)) .skip .panic)
                  (.seq (.assign (.var "ret" .unit) (.op (.lit .unit)))
                    .ret)))))))

def bumpProg : LeanDev.LLBC.Prog := [bumpAndGetDecl, mainBumpDecl]

#compile_llbc_prog bumpProg

/--
info: def LeanDev.Elab.DelabTests.main_bump : PUnit → ITree (BaseE ⊕ₑ EmptyE) PUnit :=
fun args =>
  ITree.later
    (do
      let (res, back) ← bump_and_get 10
      if res = 10 then 
        let a ← back ()
        if a = 11 then 
          return ()
        else
          ITree.unwind
      else
        let _ ← back ()
        ITree.unwind)
-/
#guard_msgs in
#print main_bump

/-! ## 4. Multi-Region Borrow & `Sum` Match (`swap_mut`, `opt_unwrap`) -/

def pairMut01 : LeanDev.LLBC.Ty := .pair (.refMut 0 .int) (.refMut 1 .int)
def pairMut10 : LeanDev.LLBC.Ty := .pair (.refMut 1 .int) (.refMut 0 .int)

def swapMutDecl : LeanDev.LLBC.FunDecl where
  name := "swap_mut"
  regions := [0, 1]
  params := [("z", pairMut01)]
  locals := []
  retVar := "ret"
  retTy := pairMut10
  body :=
    .seq (.assign (.var "ret" pairMut10)
        (.op (.pair (.move (.proj (.var "z" pairMut01) .snd)) (.move (.proj (.var "z" pairMut01) .fst)))))
      .ret

def mainSwapDecl : LeanDev.LLBC.FunDecl where
  name := "main_swap"
  regions := [0, 1]
  params := []
  locals := [("x", .int), ("y", .int), ("px", .refMut 0 .int), ("py", .refMut 1 .int),
    ("z", pairMut01), ("r", pairMut10), ("c1", .bool), ("c2", .bool)]
  retVar := "ret"
  retTy := .unit
  body :=
    .seq (.assign (.var "x" .int) (.op (.lit (.int 0))))
      (.seq (.assign (.var "y" .int) (.op (.lit (.int 1))))
        (.seq (.assign (.var "px" (.refMut 0 .int)) (.mutBorrow (.var "x" .int)))
          (.seq (.assign (.var "py" (.refMut 1 .int)) (.mutBorrow (.var "y" .int)))
            (.seq (.assign (.var "z" pairMut01) (.op (.pair (.move (.var "px" (.refMut 0 .int))) (.move (.var "py" (.refMut 1 .int))))))
              (.seq (.call (.var "r" pairMut10) "swap_mut" [.move (.var "z" pairMut01)])
                (.seq (.assign (.deref (.proj (.var "r" pairMut10) .fst)) (.op (.lit (.int 2))))
                  (.seq (.assign (.deref (.proj (.var "r" pairMut10) .snd)) (.op (.lit (.int 3))))
                    (.seq (.assign (.var "c1" .bool) (.binop .eq (.copy (.var "y" .int)) (.lit (.int 2))))
                      (.seq (.ite (.move (.var "c1" .bool)) .skip .panic)
                        (.seq (.assign (.var "c2" .bool) (.binop .eq (.copy (.var "x" .int)) (.lit (.int 3))))
                          (.seq (.ite (.move (.var "c2" .bool)) .skip .panic)
                            (.seq (.assign (.var "ret" .unit) (.op (.lit .unit)))
                              .ret))))))))))))

def swapProg : LeanDev.LLBC.Prog := [swapMutDecl, mainSwapDecl]

#compile_llbc_prog swapProg

/--
info: def LeanDev.Elab.DelabTests.main_swap : PUnit → ITree (BaseE ⊕ₑ EmptyE) PUnit :=
fun args =>
  ITree.later
    (do
      let (_, back, back_1) ← swap_mut (0, 1)
      let a ← back_1 2
      if a = 2 then 
        let a ← back 3
        if a = 3 then 
          return ()
        else
          ITree.unwind
      else
        let _ ← back 3
        ITree.unwind)
-/
#guard_msgs in
#print main_swap

/-! ## 5. Loop & Recursion (`sum_loop`, `sum_rec`) -/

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

/--
info: def LeanDev.Elab.DelabTests.sum_loop : Int → ITree (BaseE ⊕ₑ EmptyE) Int :=
fun args => do
  let (a, _) ←
    ITree.loop
        (fun a =>
          if a.snd.fst ≤ 0 then pure (Sum.inr (a.fst, a.snd.fst, a.snd.snd.fst, a.snd.snd.snd))
          else pure (Sum.inl (a.fst + a.snd.fst, a.snd.fst - 1, a.fst + a.snd.fst, a.snd.fst - 1)))
        (0, args, 0, args)
  return a
-/
#guard_msgs in
#print sum_loop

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

/--
info: def LeanDev.Elab.DelabTests.sum_rec_body : Unit →
  Int → ITree ((CallE Unit (fun _ => Int) fun _ => Int) ⊕ₑ BaseE ⊕ₑ EmptyE) Int :=
fun _ args =>
  if args ≤ 0 then pure 0
  else do
    let r ← ITree.call () (args - 1)
    return args + r
-/
#guard_msgs in
#print sum_rec_body

/-! ## 6. `SpecE` Extern (`ITree.trigger`) + `#compile_llbc` Client -/

inductive CounterI : Type where
  | get
  | set (v : Int)

abbrev CounterI.O : CounterI → Type
  | .get => Int
  | .set _ => Unit

abbrev CounterE : Effect.{0} where
  I := CounterI
  O := CounterI.O

abbrev readAndBumpStub : FunDecl where
  name := "read_and_bump"
  regions := []
  params := [("delta", .int)]
  locals := []
  retVar := "ret"
  retTy := .int
  body := .ret

def readAndBumpFn : FnLean CounterE readAndBumpStub :=
  fun (delta : Int) =>
    ITree.bind (ITree.trigger (E₁ := CounterE) (E₂ := BaseE ⊕ₑ CounterE) .get) fun (cur : Int) =>
      ITree.bind (ITree.trigger (E₁ := CounterE) (E₂ := BaseE ⊕ₑ CounterE) (.set (cur + delta))) fun _ =>
        ITree.ret cur

def clientCounterDecl : FunDecl where
  name := "client_counter"
  regions := []
  params := []
  locals := [("v", .int), ("cond", .bool)]
  retVar := "ret"
  retTy := .unit
  body :=
    .seq (.call (.var "v" .int) "read_and_bump" [.lit (.int 5)])
      (.seq (.assign (.var "cond" .bool) (.binop .eq (.copy (.var "v" .int)) (.lit (.int 0))))
        (.seq (.ite (.move (.var "cond" .bool)) .skip .panic)
          (.seq (.assign (.var "ret" .unit) (.op (.lit .unit)))
            .ret)))

def counterFnEnv : FnEnv CounterE :=
  buildFnEnv [("read_and_bump", wrapFnToSem readAndBumpStub readAndBumpFn)] (fun _ => none)

#compile_llbc (eff := CounterE) (fnEnv := counterFnEnv)
  [readAndBumpStub, clientCounterDecl] clientCounterDecl

/--
info: def LeanDev.Elab.DelabTests.readAndBumpFn : FnLean CounterE readAndBumpStub :=
fun delta => do
  let cur ← ITree.trigger CounterI.get
  ITree.trigger (CounterI.set (cur + delta))
  return cur
-/
#guard_msgs in
#print readAndBumpFn

/--
info: def LeanDev.Elab.DelabTests.client_counter : PUnit → ITree (BaseE ⊕ₑ CounterE) PUnit :=
fun args =>
  ITree.later
    (do
      let a ← ITree.trigger CounterI.get
      ITree.trigger (CounterI.set (a + 5))
      if a = 0 then 
        return ()
      else
        ITree.unwind)
-/
#guard_msgs in
#print client_counter

/-! ## 7. Additional Delaborator Cases (`Prod.casesOn`, `Sum.casesOn`, `Option.casesOn`, `dite`, `Bool.casesOn`, `ITree.loop`) -/

def testProdCases (call : Int → ITree (BaseE ⊕ₑ EmptyE) (Int × (Int → ITree (BaseE ⊕ₑ EmptyE) Int))) :
    ITree (BaseE ⊕ₑ EmptyE) Int :=
  ITree.bind (call 0) fun p =>
    Prod.casesOn p fun v k =>
      ITree.bind (k v) fun y =>
        ITree.ret y

/--
info: def LeanDev.Elab.DelabTests.testProdCases : (Int →
    ITree (BaseE ⊕ₑ EmptyE) (Int × (Int → ITree (BaseE ⊕ₑ EmptyE) Int))) →
  ITree (BaseE ⊕ₑ EmptyE) Int :=
fun call => do
  let (v, k) ← call 0
  let y ← k v
  return y
-/
#guard_msgs in
#print testProdCases

def testSumOptBoolDite (s : ITree (BaseE ⊕ₑ EmptyE) (PUnit ⊕ Option Int))
    (b : Bool) (n : Int) : ITree (BaseE ⊕ₑ EmptyE) Int :=
  ITree.bind s fun x =>
    Sum.casesOn x
      (fun _ =>
        Bool.casesOn b
          ITree.unwind
          (if _h : n ≥ 0 then ITree.ret n else ITree.ret (-n)))
      (fun opt =>
        Option.casesOn opt
          ITree.unwind
          (fun v => ITree.ret (v + 1)))

/--
info: def LeanDev.Elab.DelabTests.testSumOptBoolDite : ITree (BaseE ⊕ₑ EmptyE) (PUnit ⊕ Option Int) →
  Bool → Int → ITree (BaseE ⊕ₑ EmptyE) Int :=
fun s b n => do
  let x ← s
  match x with
  | .inl _ =>
    match b with
    | true =>
      if n ≥ 0 then 
        return n
      else
        return -n
    | false =>
      ITree.unwind
  | .inr opt =>
    match opt with
    | none =>
      ITree.unwind
    | some v =>
      return v + 1
-/
#guard_msgs in
#print testSumOptBoolDite

def testLoopWithBind (n : Int) : ITree (BaseE ⊕ₑ EmptyE) Int :=
  ITree.loop (fun s =>
    ITree.bind (ITree.ret s) fun cur =>
      if cur ≤ 0 then ITree.ret (.inr cur) else ITree.ret (.inl (cur - 1))) n

/--
info: def LeanDev.Elab.DelabTests.testLoopWithBind : Int → ITree (BaseE ⊕ₑ EmptyE) Int :=
fun n =>
  ITree.loop
    (fun s => do
      let cur ← pure s
      if cur ≤ 0 then 
        return Sum.inr cur
      else
        return Sum.inl (cur - 1))
    n
-/
#guard_msgs in
#print testLoopWithBind

/-! ## 8. Panic/Unwind & Abort Lowering (`ITree.unwind`, `ITree.abort`, Clean Call vs `catchUnwind`) -/

def checkedPosDecl : LeanDev.LLBC.FunDecl where
  name := "checked_pos"
  regions := []
  params := [("x", .int)]
  locals := [("c", .bool)]
  retVar := "ret"
  retTy := .int
  body :=
    .seq (.assign (.var "c" .bool) (.binop .le (.copy (.var "x" .int)) (.lit (.int 0))))
      (.ite (.move (.var "c" .bool))
        .panic
        (.seq (.assign (.var "ret" .int) (.op (.move (.var "x" .int))))
          .ret))

def callPosPassthruDecl : LeanDev.LLBC.FunDecl where
  name := "call_pos_passthru"
  regions := []
  params := [("x", .int)]
  locals := [("y", .int)]
  retVar := "ret"
  retTy := .int
  body :=
    .seq (.call (.var "y" .int) "checked_pos" [.move (.var "x" .int)])
      (.seq (.assign (.var "ret" .int) (.binop .add (.move (.var "y" .int)) (.lit (.int 1))))
        .ret)

def callPosRecoverDecl : LeanDev.LLBC.FunDecl where
  name := "call_pos_recover"
  regions := []
  params := [("x", .int)]
  locals := [("y", .int)]
  retVar := "ret"
  retTy := .int
  body :=
    .seq (.call (.var "y" .int) "checked_pos" [.move (.var "x" .int)]
        (.seq (.assign (.var "ret" .int) (.op (.lit (.int (-1))))) .ret))
      (.seq (.assign (.var "ret" .int) (.binop .add (.move (.var "y" .int)) (.lit (.int 1))))
        .ret)

def abortIfNegDecl : LeanDev.LLBC.FunDecl where
  name := "abort_if_neg"
  regions := []
  params := [("x", .int)]
  locals := [("c", .bool)]
  retVar := "ret"
  retTy := .int
  body :=
    .seq (.assign (.var "c" .bool) (.binop .le (.copy (.var "x" .int)) (.lit (.int (-1)))))
      (.ite (.move (.var "c" .bool))
        .abort
        (.seq (.assign (.var "ret" .int) (.op (.move (.var "x" .int))))
          .ret))

def unwindDelabProg : LeanDev.LLBC.Prog :=
  [checkedPosDecl, callPosPassthruDecl, callPosRecoverDecl, abortIfNegDecl]

#compile_llbc_prog unwindDelabProg

/--
info: def LeanDev.Elab.DelabTests.checked_pos : Int → ITree (BaseE ⊕ₑ EmptyE) Int :=
fun args => if args ≤ 0 then ITree.unwind else pure args
-/
#guard_msgs in
#print checked_pos

/--
info: def LeanDev.Elab.DelabTests.call_pos_passthru : Int → ITree (BaseE ⊕ₑ EmptyE) Int :=
fun args =>
  ITree.later
    (do
      let a ← checked_pos args
      return a + 1)
-/
#guard_msgs in
#print call_pos_passthru

/--
info: def LeanDev.Elab.DelabTests.call_pos_recover : Int → ITree (BaseE ⊕ₑ EmptyE) Int :=
fun args =>
  ITree.later
    (do
      let a ← (checked_pos args).catchUnwind
      match a with
      | .inl a =>
        return a + 1
      | .inr _ =>
        return -1)
-/
#guard_msgs in
#print call_pos_recover

/--
info: def LeanDev.Elab.DelabTests.abort_if_neg : Int → ITree (BaseE ⊕ₑ EmptyE) Int :=
fun args => if args ≤ -1 then ITree.abort else pure args
-/
#guard_msgs in
#print abort_if_neg

end LeanDev.Elab.DelabTests
