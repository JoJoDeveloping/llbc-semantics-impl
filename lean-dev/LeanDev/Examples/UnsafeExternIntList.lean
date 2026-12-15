import LeanDev.LinkedProg
import LeanDev.Elab.CompileLLBC
import LeanDev.Examples.Utils
import LeanDev.UnsafeAutomation
import LeanDev.UnsafeAutomationProj

namespace LeanDev.LLBC.UnsafeExternIntList

open LeanDev
open LeanDev.ITree LeanDev.ITree.Iris LeanDev.UnsafeAutomation
open LeanDev.LLBC Ergonomics
open LeanDev.LLBCSharp.IrisWP
open _root_.Iris _root_.Iris.BI _root_.Iris.ProofMode

/-!
## Example: Unsafe External Singly-Linked Integer List (`intListSpec` / `List Int`)
Demonstrates proving unsafe low-level `PL` pointer/heap-allocation functions sound against pure
`List Int` `ITree` specifications via an open `SemAdtEnv` (`intListAdtEnv`) with address-free
linear `adtOwn` and fractional `adtShr` ownership, then verifying safe `LLBC` clients via
`#compile_llbc` and obtaining end-to-end Iris `.NotStuck` `PL` adequacy:
- `list_nil() -> List Int`
- `list_cons(x : int, xs : List Int) -> List Int`
- `list_len<'0>(xs : &'0 List Int) -> int` (shared-borrow read with zero heap mutation)
- `list_pop_front<'0>(xs : &'0 mut List Int) -> () + int` (mutable-borrow pop)
- `list_index<'0>(xs : &'0 List Int, idx : int) -> &'0 int` (panicking fractional element borrow)
- `list_index_mut<'0>(xs : &'0 mut List Int, idx : int) -> &'0 mut int` (panicking mutable element borrow)
- `bump_at<'0>(xs : &'0 mut List Int, idx : int, delta : int) -> ()` (safe in-place mutation client)
- `sum_pop_all<'0>(xs : &'0 mut List Int) -> int` (safe loop client summing and draining list)
- `main()` (concurrent shared `list_index` borrows, `bump_at`, `list_index == 120`, `sum_pop_all == 142`, `len == 0`)
-/

section Definitions

def intListSpec : LLBC.AdtSpec :=
  .mk "IntList" .nil 1 (.list .int) { isFreeze := true, isSend := true, isSync := true }

def listHeadCell : List PL.BlockId → PL.Cell
  | [] => .lit (.int 0)
  | bi :: _ => .ptr ⟨bi, 0⟩

def listNodes {hlc : HasLC} {GF : BundledGFunctors} [PL.Iris.PLGS hlc GF]
    (q : Qp) : List Int → List PL.BlockId → IProp GF
  | [], [] => iprop(emp)
  | x :: xs, bi :: ptrs =>
    iprop((bi ↦sz{.own q} 2) ∗
      (⟨bi, 0⟩ ↦slice{.own q} [.lit (.int x), listHeadCell ptrs]) ∗
      listNodes q xs ptrs)
  | _, _ => iprop(False)

instance instTimelessListNodes {hlc : HasLC} {GF : BundledGFunctors} [PL.Iris.PLGS hlc GF]
    (q : Qp) (xs : List Int) (ptrs : List PL.BlockId) :
    BI.Timeless (PROP := IProp GF) (listNodes q xs ptrs) := by
  induction xs generalizing ptrs with
  | nil => cases ptrs <;> unfold listNodes <;> infer_instance
  | cons x xs ih =>
    cases ptrs with
    | nil => unfold listNodes; infer_instance
    | cons bi ptrs =>
      unfold listNodes
      haveI := ih ptrs
      infer_instance

instance instFractionalListNodes {hlc : HasLC} {GF : BundledGFunctors} [LLBC.Iris.LLBCBaseGS hlc GF]
    (xs : List Int) (ptrs : List PL.BlockId) :
    Fractional (PROP := IProp GF) (fun q => listNodes q xs ptrs) := by
  induction xs generalizing ptrs with
  | nil =>
    cases ptrs with
    | nil => unfold listNodes; infer_instance
    | cons _ _ =>
      exact ⟨fun _ _ => ⟨by dsimp [listNodes]; iintro H; iexfalso; iexact H,
                         by dsimp [listNodes]; iintro ⟨H, _⟩; iexact H⟩⟩
  | cons x xs ih =>
    cases ptrs with
    | nil =>
      exact ⟨fun _ _ => ⟨by dsimp [listNodes]; iintro H; iexfalso; iexact H,
                         by dsimp [listNodes]; iintro ⟨H, _⟩; iexact H⟩⟩
    | cons bi ptrs =>
      dsimp only [listNodes]
      haveI := ih ptrs
      refine ⟨fun p q => ⟨?_, ?_⟩⟩
      · iintro ⟨Hsz, Hsl, Htail⟩
        icases (PL.Iris.instFractionalBlockSize bi 2).fractional p q |>.mp $$ Hsz with ⟨Hsz1, Hsz2⟩
        icases (LLBC.Iris.instFractionalPointsToSlice ⟨bi, 0⟩ [.lit (.int x), listHeadCell ptrs]).fractional p q |>.mp $$ Hsl with ⟨Hsl1, Hsl2⟩
        icases (ih ptrs).fractional p q |>.mp $$ Htail with ⟨Ht1, Ht2⟩
        isplitl [Hsz1 Hsl1 Ht1]
        · iframe Hsz1 Hsl1 Ht1
        · iframe Hsz2 Hsl2 Ht2
      · iintro ⟨⟨Hsz1, Hsl1, Ht1⟩, ⟨Hsz2, Hsl2, Ht2⟩⟩
        isplitl [Hsz1 Hsz2]
        · iapply (PL.Iris.instFractionalBlockSize bi 2).fractional p q |>.mpr; iframe Hsz1 Hsz2
        isplitl [Hsl1 Hsl2]
        · iapply (LLBC.Iris.instFractionalPointsToSlice ⟨bi, 0⟩ [.lit (.int x), listHeadCell ptrs]).fractional p q |>.mpr
          iframe Hsl1 Hsl2
        · iapply (ih ptrs).fractional p q |>.mpr; iframe Ht1 Ht2

def intListSemAdtEntry {hlc : HasLC} {GF : BundledGFunctors} [LLBC.Iris.LLBCBaseGS hlc GF] :
    LLBC.Iris.SemAdtEntry hlc GF intListSpec where
  adtOwn _ mv aux vs :=
    match LLBC.ofModelVal (.list .int) mv, LLBC.ofModelVal (.list .nat) aux with
    | some xs, some ptrs =>
      iprop(⌜ptrs.length = xs.length ∧ vs = [listHeadCell ptrs, .lit (.int (xs.length : Int))]⌝ ∗
        listNodes 1 xs ptrs)
    | _, _ => iprop(False)
  adtShr _ q a mv aux :=
    match LLBC.ofModelVal (.list .int) mv, LLBC.ofModelVal (.list .nat) aux with
    | some xs, some ptrs =>
      iprop(⌜ptrs.length = xs.length⌝ ∗
        (a ↦slice{.own q} [listHeadCell ptrs, .lit (.int (xs.length : Int))]) ∗
        listNodes q xs ptrs)
    | _, _ => iprop(False)
  timeless_own _ mv aux _ := by
    cases LLBC.ofModelVal (.list .int) mv <;> cases LLBC.ofModelVal (.list .nat) aux <;> infer_instance
  fractional_shr _ a mv aux := by
    cases h1 : LLBC.ofModelVal (.list .int) mv <;> cases h2 : LLBC.ofModelVal (.list .nat) aux
    · exact ⟨fun _ _ => ⟨by iintro H; iexfalso; iexact H, by iintro ⟨H, _⟩; iexact H⟩⟩
    · exact ⟨fun _ _ => ⟨by iintro H; iexfalso; iexact H, by iintro ⟨H, _⟩; iexact H⟩⟩
    · exact ⟨fun _ _ => ⟨by iintro H; iexfalso; iexact H, by iintro ⟨H, _⟩; iexact H⟩⟩
    · rename_i xs ptrs
      dsimp only
      refine ⟨fun p q => ⟨?_, ?_⟩⟩
      · iintro ⟨%hlen, Hsl, Hn⟩
        icases (LLBC.Iris.instFractionalPointsToSlice a [listHeadCell ptrs, .lit (.int (xs.length : Int))]).fractional p q |>.mp $$ Hsl
          with ⟨Hs1, Hs2⟩
        icases (instFractionalListNodes xs ptrs).fractional p q |>.mp $$ Hn
          with ⟨Hn1, Hn2⟩
        isplitl [Hs1 Hn1]
        · iframe Hs1 Hn1; ipureintro; exact hlen
        · iframe Hs2 Hn2; ipureintro; exact hlen
      · iintro ⟨⟨%hlen, Hs1, Hn1⟩, ⟨_, Hs2, Hn2⟩⟩
        isplit; · ipureintro; exact hlen
        isplitl [Hs1 Hs2]
        · iapply (LLBC.Iris.instFractionalPointsToSlice a [listHeadCell ptrs, .lit (.int (xs.length : Int))]).fractional p q |>.mpr
          iframe Hs1 Hs2
        · iapply (instFractionalListNodes xs ptrs).fractional p q |>.mpr
          iframe Hn1 Hn2
  share := by
    intro E γt a mv ownAux vs _
    cases h1 : LLBC.ofModelVal (.list .int) mv <;> cases h2 : LLBC.ofModelVal (.list .nat) ownAux
    · iintro ⟨_, Hfalse⟩; iexfalso; iexact Hfalse
    · iintro ⟨_, Hfalse⟩; iexfalso; iexact Hfalse
    · iintro ⟨_, Hfalse⟩; iexfalso; iexact Hfalse
    · iintro ⟨Hsl, ⟨%hlen, %hvs⟩, Hn⟩
      subst hvs
      imodintro
      iexists ownAux
      rw [h2]; dsimp only
      iframe Hsl Hn
      ipureintro; exact hlen
  unshare := by
    intro E γt a mv shrAux _
    cases h1 : LLBC.ofModelVal (.list .int) mv <;> cases h2 : LLBC.ofModelVal (.list .nat) shrAux
    · iintro Hfalse; iexfalso; iexact Hfalse
    · iintro Hfalse; iexfalso; iexact Hfalse
    · iintro Hfalse; iexfalso; iexact Hfalse
    · rename_i xs ptrs
      iintro ⟨%hlen, Hsl, Hn⟩
      imodintro
      iexists shrAux, [listHeadCell ptrs, .lit (.int (xs.length : Int))]
      isplit; · ipureintro; rfl
      iframe Hsl
      rw [h2]; dsimp only
      iframe Hn
      ipureintro; exact ⟨hlen, rfl⟩
  hSend _ mv aux _ _ _ _ := by
    cases LLBC.ofModelVal (.list .int) mv <;> cases LLBC.ofModelVal (.list .nat) aux <;> iintro $
  hSync _ mv aux _ _ _ _ _ := by
    cases LLBC.ofModelVal (.list .int) mv <;> cases LLBC.ofModelVal (.list .nat) aux <;> iintro $

def intListAdtEnv {hlc : HasLC} {GF : BundledGFunctors} [LLBC.Iris.LLBCBaseGS hlc GF] :
    LLBC.Iris.SemAdtEnv hlc GF :=
  fun s _ =>
    if h : s = intListSpec then h ▸ intListSemAdtEntry else LLBC.Iris.SemAdtEntry.empty s

theorem intListAdtEnv_wf {hlc : HasLC} {GF : BundledGFunctors} [LLBC.Iris.LLBCBaseGS hlc GF] :
    LLBC.Iris.WellFormedSemAdtEnv (intListAdtEnv (hlc := hlc) (GF := GF)) :=
  LLBC.Iris.WellFormedSemAdtEnv.ofEntries _

@[simp]
private theorem evalAdtSpecSem_intList {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCBaseGS hlc GF] :
    LLBC.Iris.evalAdtSpecSem (intListAdtEnv (hlc := hlc) (GF := GF)) intListSpec =
      intListSemAdtEntry := by
  rw [LLBC.Iris.evalAdtSpecSem_eq]
  exact dite_eq_left_of_eq_true (eq_true rfl)

def listNilSig : FunSig :=
  { name := "list_nil", regions := [], params := [], retTy := .adt intListSpec }

def listConsSig : FunSig :=
  { name := "list_cons", regions := [], params := [("x", .int), ("xs", .adt intListSpec)],
    retTy := .adt intListSpec }

def listLenSig : FunSig :=
  { name := "list_len", regions := [0], params := [("xs", .ref 0 (.adt intListSpec))],
    retTy := .int }

def listPopFrontSig : FunSig :=
  { name := "list_pop_front", regions := [0], params := [("xs", .refMut 0 (.adt intListSpec))],
    retTy := .sum .unit .int }

def listIndexSig : FunSig :=
  { name := "list_index", regions := [0],
    params := [("xs", .ref 0 (.adt intListSpec)), ("idx", .int)],
    retTy := .ref 0 .int }

def listIndexMutSig : FunSig :=
  { name := "list_index_mut", regions := [0],
    params := [("xs", .refMut 0 (.adt intListSpec)), ("idx", .int)],
    retTy := .refMut 0 .int }

def listNilPLDecl : PL.FunDecl :=
  { name := "list_nil"
    params := []
    locals := []
    retVar := "ret"
    retSz := 2
    body := .seq (.assign (.var "ret") (.op (.pair (.lit (.int 0)) (.lit (.int 0))))) .ret }

def listConsPLDecl : PL.FunDecl :=
  { name := "list_cons"
    params := ["x", "xs"]
    locals := [("node", 1), ("new_len", 1)]
    retVar := "ret"
    retSz := 2
    body :=
      .seq (.alloc (.var "node") 2)
        (.seq (.assign (.deref (.var "node"))
                (.op (.pair (.copy (.var "x") 1) (.copy (.proj (.var "xs") 0) 1))))
          (.seq (.assign (.var "new_len")
                  (.binop .add (.copy (.proj (.var "xs") 1) 1) (.lit (.int 1))))
            (.seq (.assign (.var "ret")
                    (.op (.pair (.copy (.var "node") 1) (.copy (.var "new_len") 1))))
              .ret))) }

def listLenPLDecl : PL.FunDecl :=
  { name := "list_len"
    params := ["xs"]
    locals := []
    retVar := "ret"
    retSz := 1
    body := .seq (.assign (.var "ret") (.op (.copy (.proj (.deref (.var "xs")) 1) 1))) .ret }

def listPopFrontPLDecl : PL.FunDecl :=
  { name := "list_pop_front"
    params := ["xs"]
    locals := [("len", 1), ("node", 1), ("hd", 1), ("tl", 1), ("new_len", 1)]
    retVar := "ret"
    retSz := 2
    body :=
      .seq (.assign (.var "len") (.op (.copy (.proj (.deref (.var "xs")) 1) 1)))
        (.seq
          (.ite (.copy (.var "len") 1)
            (.seq (.assign (.var "node") (.op (.copy (.proj (.deref (.var "xs")) 0) 1)))
              (.seq (.assign (.var "hd") (.op (.copy (.proj (.deref (.var "node")) 0) 1)))
                (.seq (.assign (.var "tl") (.op (.copy (.proj (.deref (.var "node")) 1) 1)))
                  (.seq (.assign (.var "new_len") (.binop .sub (.copy (.var "len") 1) (.lit (.int 1))))
                    (.seq (.assign (.proj (.deref (.var "xs")) 0) (.op (.copy (.var "tl") 1)))
                      (.seq (.assign (.proj (.deref (.var "xs")) 1) (.op (.copy (.var "new_len") 1)))
                        (.seq (.free (.copy (.var "node") 1))
                          (.assign (.var "ret") (.op (.right (.copy (.var "hd") 1) 1))))))))))
            (.assign (.var "ret") (.op (.left (.lit .unit) 1))))
          .ret) }

def listIndexLoopStmt : PL.Stmt :=
  .loop
    (.seq (.assign (.var "cond") (.binop .eq (.copy (.var "rem") 1) (.lit (.int 0))))
      (.ite (.copy (.var "cond") 1)
        (.brk 0)
        (.seq (.assign (.var "cur") (.op (.copy (.proj (.deref (.var "cur")) 1) 1)))
          (.seq (.assign (.var "rem") (.binop .sub (.copy (.var "rem") 1) (.lit (.int 1))))
            (.cont 0)))))

def listIndexBodyPL : PL.Stmt :=
  .seq (.assign (.var "cond") (.binop .le (.copy (.var "idx") 1) (.lit (.int (-1)))))
    (.seq
      (.ite (.copy (.var "cond") 1) .panic .skip)
      (.seq (.assign (.var "len") (.op (.copy (.proj (.deref (.var "xs")) 1) 1)))
        (.seq (.assign (.var "cond") (.binop .le (.copy (.var "len") 1) (.copy (.var "idx") 1)))
          (.seq
            (.ite (.copy (.var "cond") 1) .panic .skip)
            (.seq (.assign (.var "cur") (.op (.copy (.proj (.deref (.var "xs")) 0) 1)))
              (.seq (.assign (.var "rem") (.op (.copy (.var "idx") 1)))
                (.seq listIndexLoopStmt
                  (.seq (.assign (.var "ret") (.op (.copy (.var "cur") 1)))
                    .ret))))))))

def listIndexPLDecl : PL.FunDecl :=
  { name := "list_index"
    params := ["xs", "idx"]
    locals := [("cond", 1), ("len", 1), ("cur", 1), ("rem", 1)]
    retVar := "ret"
    retSz := 1
    body := listIndexBodyPL }

def listIndexMutPLDecl : PL.FunDecl :=
  { name := "list_index_mut"
    params := ["xs", "idx"]
    locals := [("cond", 1), ("len", 1), ("cur", 1), ("rem", 1)]
    retVar := "ret"
    retSz := 1
    body := listIndexBodyPL }

def listNilFn : Unit → ITree (BaseE ⊕ₑ EmptyE) (List Int) :=
  fun _ => .ret []

def listConsFn : Int × List Int → ITree (BaseE ⊕ₑ EmptyE) (List Int) :=
  fun (x, xs) => .ret (x :: xs)

theorem listConsFn_noUnwind : LLBCSharp.HasDeepNoUnwind.deepNoUnwind listConsFn :=
  fun ⟨_, _⟩ => LLBCSharp.noUnwindWith_ret trivial

def listLenFn : List Int → ITree (BaseE ⊕ₑ EmptyE) Int :=
  fun xs => .ret (xs.length : Int)

def listPopFrontFn : List Int →
    ITree (BaseE ⊕ₑ EmptyE) ((Unit ⊕ Int) × (Unit → ITree (BaseE ⊕ₑ EmptyE) (List Int))) :=
  fun xs => match xs with
    | []     => .ret (.inl (), fun _ => .ret [])
    | h :: t => .ret (.inr h,  fun _ => .ret t)

theorem listPopFrontFn_noUnwind : LLBCSharp.HasDeepNoUnwind.deepNoUnwind listPopFrontFn := by
  intro xs
  cases xs with
  | nil => exact LLBCSharp.noUnwindWith_ret ⟨trivial, fun _ => LLBCSharp.noUnwindWith_ret trivial⟩
  | cons h t => exact LLBCSharp.noUnwindWith_ret ⟨trivial, fun _ => LLBCSharp.noUnwindWith_ret trivial⟩

def listIndexFn : List Int × Int → ITree (BaseE ⊕ₑ EmptyE) Int :=
  fun p =>
    if p.2 < 0 then ITree.unwind
    else Option.casesOn p.1[p.2.toNat]? ITree.unwind (fun x => .ret x)

def listIndexMutFn : List Int × Int →
    ITree (BaseE ⊕ₑ EmptyE)
      ((Int × (Int → ITree (BaseE ⊕ₑ EmptyE) (List Int))) ⊕
       (Unit → ITree (BaseE ⊕ₑ EmptyE) (List Int))) :=
  fun p =>
    if p.2 < 0 then .ret (.inr (fun _ => .ret p.1))
    else
      let i := p.2.toNat
      Option.casesOn p.1[i]?
        (.ret (.inr (fun _ => .ret p.1)))
        (fun x => .ret (.inl (x, fun x' => .ret (p.1.set i x'))))

theorem listIndexMutFn_noUnwind : LLBCSharp.HasDeepNoUnwind.deepNoUnwind listIndexMutFn := by
  intro ⟨xs, idx⟩
  dsimp only [listIndexMutFn]
  by_cases hneg : idx < 0
  · simp only [hneg, ↓reduceIte]
    exact LLBCSharp.noUnwindWith_ret (fun _ => LLBCSharp.noUnwindWith_ret trivial)
  · simp only [hneg, ↓reduceIte]
    cases xs[idx.toNat]? with
    | none => exact LLBCSharp.noUnwindWith_ret (fun _ => LLBCSharp.noUnwindWith_ret trivial)
    | some x => exact LLBCSharp.noUnwindWith_ret ⟨trivial, fun _ => LLBCSharp.noUnwindWith_ret trivial⟩

def listNilExtern : ExternFun EmptyE := ExternFun.ofFnLean listNilSig listNilPLDecl listNilFn
def listConsExtern : ExternFun EmptyE := ExternFun.ofFnLean listConsSig listConsPLDecl listConsFn
def listLenExtern : ExternFun EmptyE := ExternFun.ofFnLean listLenSig listLenPLDecl listLenFn
def listPopFrontExtern : ExternFun EmptyE := ExternFun.ofFnLean listPopFrontSig listPopFrontPLDecl listPopFrontFn
def listIndexExtern : ExternFun EmptyE := ExternFun.ofFnLean listIndexSig listIndexPLDecl listIndexFn
def listIndexMutExtern : ExternFun EmptyE := ExternFun.ofFnLeanPanic listIndexMutSig listIndexMutPLDecl listIndexMutFn

def externFuns : List (ExternFun EmptyE) :=
  [listNilExtern, listConsExtern, listLenExtern, listPopFrontExtern,
   listIndexExtern, listIndexMutExtern]

def XS_BUMP : TypedVar := Var.of "xs" (.refMut 0 (.adt intListSpec))
def IDX_BUMP : TypedVar := Var.of "idx" .int
def DELTA_BUMP : TypedVar := Var.of "delta" .int
def M_BUMP : TypedVar := Var.of "m" (.refMut 0 (.adt intListSpec))
def P_BUMP : TypedVar := Var.of "p" (.refMut 0 .int)
def RET_BUMP : TypedVar := Var.of "ret" .unit

def bumpAtDecl : FunDecl :=
  { name := "bump_at"
    regions := [0]
    params := [XS_BUMP.decl, IDX_BUMP.decl, DELTA_BUMP.decl]
    locals := [M_BUMP.decl, P_BUMP.decl]
    retVar := RET_BUMP
    retTy := .unit
    body := seq [
      M_BUMP.assign_to (XS_BUMP.deref.borrowed Mut),
      call P_BUMP "list_index_mut" [M_BUMP.moved, IDX_BUMP.copied],
      .assign P_BUMP.deref (Operand.add (.copy P_BUMP.deref) DELTA_BUMP.copied),
      RET_BUMP.assign_to u,
      ret
    ] }

def XS_SUM : TypedVar := Var.of "xs" (.refMut 0 (.adt intListSpec))
def R_SUM : TypedVar := Var.of "r" (.refMut 0 (.adt intListSpec))
def ACC_SUM : TypedVar := Var.of "acc" .int
def POP_RES : TypedVar := Var.of "pop_res" (.sum .unit .int)
def H_SUM : TypedVar := Var.of "h" .int
def U_TMP : TypedVar := Var.of "u_tmp" .unit
def RET_SUM : TypedVar := Var.of "ret" .int

def sumPopAllDecl : FunDecl :=
  { name := "sum_pop_all"
    regions := [0]
    params := [XS_SUM.decl]
    locals := [ACC_SUM.decl, R_SUM.decl, POP_RES.decl, H_SUM.decl, U_TMP.decl]
    retVar := RET_SUM
    retTy := .int
    body := seq [
      ACC_SUM.assign_to (i 0),
      looping (seq [
        R_SUM.assign_to (XS_SUM.deref.borrowed Mut),
        call POP_RES "list_pop_front" [R_SUM.moved],
        matchon POP_RES.toPlace
          (seq [U_TMP.assign_to (POP_RES.field Left |>.moved), break_n 0])
          (seq [
            H_SUM.assign_to (POP_RES.field Right |>.copied),
            ACC_SUM.assign_to (ACC_SUM.copied.add H_SUM.copied),
            R_SUM.assign_to (XS_SUM.deref.borrowed Mut),
            continue_n 0
          ])
      ]),
      RET_SUM.assign_to ACC_SUM.copied,
      ret
    ] }

def XS_MAIN : TypedVar := Var.of "xs" (.adt intListSpec)
def XS1_MAIN : TypedVar := Var.of "xs1" (.adt intListSpec)
def XS2_MAIN : TypedVar := Var.of "xs2" (.adt intListSpec)
def XS3_MAIN : TypedVar := Var.of "xs3" (.adt intListSpec)
def R1_MAIN : TypedVar := Var.of "r1" (.ref 0 (.adt intListSpec))
def R2_MAIN : TypedVar := Var.of "r2" (.ref 0 (.adt intListSpec))
def E0_MAIN : TypedVar := Var.of "e0" (.ref 0 .int)
def E2_MAIN : TypedVar := Var.of "e2" (.ref 0 .int)
def SUM02_MAIN : TypedVar := Var.of "sum02" .int
def C_MAIN : TypedVar := Var.of "c" .bool
def M_MAIN : TypedVar := Var.of "m" (.refMut 0 (.adt intListSpec))
def U_BUMP_MAIN : TypedVar := Var.of "u_bump" .unit
def E1_MAIN : TypedVar := Var.of "e1" (.ref 0 .int)
def SUM_MAIN : TypedVar := Var.of "sum" .int
def LEN2_MAIN : TypedVar := Var.of "len2" .int
def RET_MAIN : TypedVar := Var.of "ret" .unit

def mainDecl : FunDecl :=
  { name := "main"
    regions := []
    params := []
    locals := [XS_MAIN.decl, XS1_MAIN.decl, XS2_MAIN.decl, XS3_MAIN.decl,
               R1_MAIN.decl, R2_MAIN.decl, E0_MAIN.decl, E2_MAIN.decl,
               SUM02_MAIN.decl, C_MAIN.decl, M_MAIN.decl, U_BUMP_MAIN.decl,
               E1_MAIN.decl, SUM_MAIN.decl, LEN2_MAIN.decl]
    retVar := RET_MAIN
    retTy := .unit
    body := seq [
      call XS1_MAIN "list_nil" [],
      call XS2_MAIN "list_cons" [i 12, XS1_MAIN.moved],
      call XS3_MAIN "list_cons" [i 20, XS2_MAIN.moved],
      call XS_MAIN "list_cons" [i 10, XS3_MAIN.moved],
      R1_MAIN.assign_to (XS_MAIN.borrowed Shr),
      call E0_MAIN "list_index" [R1_MAIN.moved, i 0],
      R2_MAIN.assign_to (XS_MAIN.borrowed Shr),
      call E2_MAIN "list_index" [R2_MAIN.moved, i 2],
      SUM02_MAIN.assign_to (Operand.add (.copy E0_MAIN.deref) (.copy E2_MAIN.deref)),
      C_MAIN.assign_to (SUM02_MAIN.copied.eq (i 22)),
      assert_ C_MAIN.copied,
      M_MAIN.assign_to (XS_MAIN.borrowed Mut),
      call U_BUMP_MAIN "bump_at" [M_MAIN.moved, i 1, i 100],
      R1_MAIN.assign_to (XS_MAIN.borrowed Shr),
      call E1_MAIN "list_index" [R1_MAIN.moved, i 1],
      C_MAIN.assign_to (Operand.eq (.copy E1_MAIN.deref) (i 120)),
      assert_ C_MAIN.copied,
      M_MAIN.assign_to (XS_MAIN.borrowed Mut),
      call SUM_MAIN "sum_pop_all" [M_MAIN.moved],
      C_MAIN.assign_to (SUM_MAIN.copied.eq (i 142)),
      assert_ C_MAIN.copied,
      R1_MAIN.assign_to (XS_MAIN.borrowed Shr),
      call LEN2_MAIN "list_len" [R1_MAIN.moved],
      C_MAIN.assign_to (LEN2_MAIN.copied.eq (i 0)),
      assert_ C_MAIN.copied,
      RET_MAIN.assign_to u,
      ret
    ] }

def safeFuns : LLBC.Prog := [sumPopAllDecl, bumpAtDecl, mainDecl]

def symProg : LLBCSharp.Prog :=
  LLBCSharp.toSymbolicProg safeFuns ++ externFuns.map (fun ef => ef.sig.toSymbolicStub)

#compile_llbc (eff := EmptyE)
  (fnEnv := LLBCSharp.buildFnEnv
    [ ("list_nil", LLBCSharp.wrapFnToSem listNilSig.toSymbolicStub listNilFn),
      ("list_cons", LLBCSharp.wrapFnToSem listConsSig.toSymbolicStub listConsFn),
      ("list_len", LLBCSharp.wrapFnToSem listLenSig.toSymbolicStub listLenFn),
      ("list_pop_front", LLBCSharp.wrapFnToSem listPopFrontSig.toSymbolicStub listPopFrontFn) ]
    fun _ => none)
  symProg (LLBCSharp.toSymbolicFunDecl sumPopAllDecl)

#compile_llbc (eff := EmptyE)
  (fnEnv := LLBCSharp.buildFnEnv
    [ ("list_index_mut", LLBCSharp.wrapFnToSemPanic listIndexMutSig.toSymbolicStub listIndexMutFn) ]
    fun _ => none)
  symProg (LLBCSharp.toSymbolicFunDecl bumpAtDecl)

#compile_llbc (eff := EmptyE)
  (fnEnv := LLBCSharp.buildFnEnv
    [ ("sum_pop_all", LLBCSharp.wrapFnToSem (LLBCSharp.toSymbolicFunDecl sumPopAllDecl) sum_pop_all),
      ("bump_at", LLBCSharp.wrapFnToSemPanic (LLBCSharp.toSymbolicFunDecl bumpAtDecl) bump_at),
      ("list_nil", LLBCSharp.wrapFnToSem listNilSig.toSymbolicStub listNilFn),
      ("list_cons", LLBCSharp.wrapFnToSem listConsSig.toSymbolicStub listConsFn),
      ("list_len", LLBCSharp.wrapFnToSem listLenSig.toSymbolicStub listLenFn),
      ("list_pop_front", LLBCSharp.wrapFnToSem listPopFrontSig.toSymbolicStub listPopFrontFn),
      ("list_index", LLBCSharp.wrapFnToSem listIndexSig.toSymbolicStub listIndexFn),
      ("list_index_mut", LLBCSharp.wrapFnToSemPanic listIndexMutSig.toSymbolicStub listIndexMutFn) ]
    fun _ => none)
  symProg (LLBCSharp.toSymbolicFunDecl mainDecl)

def safeFnEnv : LLBCSharp.FnEnv EmptyE :=
  LLBCSharp.buildFnEnv
    [ ("sum_pop_all", LLBCSharp.wrapFnToSem (LLBCSharp.toSymbolicFunDecl sumPopAllDecl) sum_pop_all),
      ("bump_at", LLBCSharp.wrapFnToSemPanic (LLBCSharp.toSymbolicFunDecl bumpAtDecl) bump_at),
      ("main", LLBCSharp.wrapFnToSem (LLBCSharp.toSymbolicFunDecl mainDecl) main) ]
    fun _ => none

def linkedProg : LinkedProg EmptyE :=
  { externFuns := externFuns
    safeFuns := safeFuns
    safeFnEnv := safeFnEnv
    adtEnv := fun {_ _ _} => intListAdtEnv
    adtEnv_wf := fun {_ _ _} => intListAdtEnv_wf }

end Definitions

section Soundness

theorem listNil_wellFormed : listNilExtern.WellFormed := by prove_extern_wf
theorem listCons_wellFormed : listConsExtern.WellFormed := by prove_extern_wf
theorem listLen_wellFormed : listLenExtern.WellFormed := by prove_extern_wf
theorem listPopFront_wellFormed : listPopFrontExtern.WellFormed := by prove_extern_wf
theorem listIndex_wellFormed : listIndexExtern.WellFormed := by prove_extern_wf
theorem listIndexMut_wellFormed : listIndexMutExtern.WellFormed := by prove_extern_wf

theorem wp_listNil_pl_body {hlc : HasLC} {st : Stuckness} {E : CoPset}
    {GF : BundledGFunctors} [PL.Iris.PLGS hlc GF]
    {calleeEnv : PL.Iris.VarEnv} {retBlock : PL.BlockId}
    {Φ : PL.Iris.RtVal → IProp GF}
    (hret : calleeEnv "ret" = some retBlock) :
    ⊢@{IProp GF}
      (retBlock ↦sz 2) -∗
      (⟨retBlock, 0⟩ ↦slice [.bot, .bot]) -∗
      ▷ Φ (.val [.lit (.int 0), .lit (.int 0)]) -∗
      WP (PL.Iris.Expr.callWrap [] retBlock 2
          (PL.Iris.toRuntimeStmt calleeEnv listNilPLDecl.body)) @ st ; E {{ Φ }} := by
  iintro Hret_sz Hret_sl HΦ
  dsimp only [listNilPLDecl, PL.Iris.toRuntimeStmt, PL.Iris.toRuntimeRval,
    PL.Iris.toRuntimeOperand, PL.Iris.toRuntimePlace]
  rw [hret]; dsimp only
  pl_steps
  iexact HΦ

private theorem ownVal_intList_intro {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF]
    (hadt : LLBC.Iris.LLBCGS.adtEnv (hlc := hlc) (GF := GF) = intListAdtEnv)
    {γt : LLBC.ThreadId} {xs : List Int} {ptrs : List PL.BlockId}
    (hplen : ptrs.length = xs.length) :
    listNodes (GF := GF) 1 xs ptrs ⊢
      LLBC.Iris.ownVal γt
        (.adt intListSpec (LLBC.toModelVal (.list .int) xs) (LLBC.toModelVal (.list .nat) ptrs)
          [listHeadCell ptrs, .lit (.int (xs.length : Int))])
        [listHeadCell ptrs, .lit (.int (xs.length : Int))] := by
  unfold LLBC.Iris.ownVal
  dsimp only [LLBC.Iris.HasValConcretizes, LLBC.Iris.ownValCellsNoAddr]
  rw [hadt, evalAdtSpecSem_intList]
  dsimp only [intListSemAdtEntry]
  simp only [LLBC.ofModelVal_toModelVal]
  iintro Hnodes
  isplit; · ipureintro; exact ⟨by trivial, by trivial⟩
  isplit; · ipureintro; trivial
  iframe Hnodes; ipureintro; exact ⟨hplen, by trivial⟩

private theorem ownVal_intList_elim {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF]
    (hadt : LLBC.Iris.LLBCGS.adtEnv (hlc := hlc) (GF := GF) = intListAdtEnv)
    {γt : LLBC.ThreadId} {v_llbc : LLBC.Val} {vs : PL.PLVal} {xs : List Int}
    (hp : LLBCSharp.IrisWP.OwnPlainValTy (.adt intListSpec) v_llbc
      (.adt "IntList" (LLBC.toModelVal (.list .int) xs))) :
    LLBC.Iris.ownVal (GF := GF) γt v_llbc vs ⊢
      ∃ ptrs : List PL.BlockId,
        ⌜ptrs.length = xs.length ∧ vs = [listHeadCell ptrs, .lit (.int (xs.length : Int))]⌝ ∗
        listNodes 1 xs ptrs := by
  obtain ⟨mv, ownAux, vs', rfl, heq, _, _⟩ := hp.inv_adt
  injection heq with _ hmv
  subst hmv
  unfold LLBC.Iris.ownVal
  dsimp only [LLBC.Iris.HasValConcretizes, LLBC.Iris.ownValCellsNoAddr]
  rw [hadt, evalAdtSpecSem_intList]
  dsimp only [intListSemAdtEntry]
  simp only [LLBC.ofModelVal_toModelVal]
  cases haux : LLBC.ofModelVal (.list .nat) ownAux with
  | none => iintro ⟨_, _, Hfalse⟩; iexfalso; iexact Hfalse
  | some ptrs =>
    iintro ⟨⟨%hvs, _⟩, _, ⟨%hplen, %hvs'⟩, Hnodes⟩
    subst hvs hvs'
    iexists ptrs; iframe Hnodes; ipureintro; exact ⟨hplen, rfl⟩

private theorem ownValCells_intList_intro {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF]
    (hadt : LLBC.Iris.LLBCGS.adtEnv (hlc := hlc) (GF := GF) = intListAdtEnv)
    {γt : LLBC.ThreadId} {a : PL.Addr} {xs : List Int} {ptrs : List PL.BlockId}
    (hplen : ptrs.length = xs.length) :
    (a ↦slice [listHeadCell ptrs, .lit (.int (xs.length : Int))]) -∗
    listNodes (GF := GF) 1 xs ptrs -∗
    LLBC.Iris.ownValCells γt a
      (.adt intListSpec (LLBC.toModelVal (.list .int) xs) (LLBC.toModelVal (.list .nat) ptrs)
        [listHeadCell ptrs, .lit (.int (xs.length : Int))]) := by
  dsimp only [LLBC.Iris.ownValCells]
  rw [hadt, evalAdtSpecSem_intList]
  dsimp only [intListSemAdtEntry]
  simp only [LLBC.ofModelVal_toModelVal]
  iintro Hsl Hnodes
  isplit; · ipureintro; trivial
  iframe Hsl Hnodes
  ipureintro; exact ⟨hplen, by trivial⟩

private theorem ownValCells_intList_elim {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF]
    (hadt : LLBC.Iris.LLBCGS.adtEnv (hlc := hlc) (GF := GF) = intListAdtEnv)
    {γt : LLBC.ThreadId} {a : PL.Addr} {v_llbc : LLBC.Val} {xs : List Int}
    (hp : LLBCSharp.IrisWP.OwnPlainValTy (.adt intListSpec) v_llbc
      (.adt "IntList" (LLBC.toModelVal (.list .int) xs))) :
    LLBC.Iris.ownValCells (GF := GF) γt a v_llbc ⊢
      ∃ ptrs : List PL.BlockId, ⌜ptrs.length = xs.length⌝ ∗
        (a ↦slice [listHeadCell ptrs, .lit (.int (xs.length : Int))]) ∗
        listNodes 1 xs ptrs := by
  obtain ⟨mv, ownAux, vs', rfl, heq, _, _⟩ := hp.inv_adt
  injection heq with _ hmv
  subst hmv
  dsimp only [LLBC.Iris.ownValCells]
  rw [hadt, evalAdtSpecSem_intList]
  dsimp only [intListSemAdtEntry]
  simp only [LLBC.ofModelVal_toModelVal]
  cases haux : LLBC.ofModelVal (.list .nat) ownAux with
  | none => iintro ⟨_, _, Hfalse⟩; iexfalso; iexact Hfalse
  | some ptrs =>
    iintro ⟨_, Hsl, ⟨%hplen, %hvs'⟩, Hnodes⟩
    subst hvs'
    iexists ptrs; iframe Hsl Hnodes; ipureintro; exact hplen

private theorem shrValCells_intList_intro {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF]
    (hadt : LLBC.Iris.LLBCGS.adtEnv (hlc := hlc) (GF := GF) = intListAdtEnv)
    {γt : LLBC.ThreadId} {q : Qp} {a : PL.Addr} {xs : List Int} {ptrs : List PL.BlockId}
    (hplen : ptrs.length = xs.length) :
    (a ↦slice{.own q} [listHeadCell ptrs, .lit (.int (xs.length : Int))]) -∗
    listNodes (GF := GF) q xs ptrs -∗
    LLBC.Iris.shrValCells γt q a
      (.adtShr intListSpec (LLBC.toModelVal (.list .int) xs) (LLBC.toModelVal (.list .nat) ptrs)) := by
  dsimp only [LLBC.Iris.shrValCells]
  rw [hadt, evalAdtSpecSem_intList]
  dsimp only [intListSemAdtEntry]
  simp only [LLBC.ofModelVal_toModelVal]
  iintro Hsl Hnodes
  iframe Hsl Hnodes; ipureintro; exact hplen

private theorem shrValCells_intList_elim {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF]
    (hadt : LLBC.Iris.LLBCGS.adtEnv (hlc := hlc) (GF := GF) = intListAdtEnv)
    {γt : LLBC.ThreadId} {q : Qp} {a : PL.Addr} {u : LLBC.Val} {xs : List Int}
    (hp : LLBCSharp.IrisWP.ShrPlainValTy (.adt intListSpec) u
      (.adt "IntList" (LLBC.toModelVal (.list .int) xs))) :
    LLBC.Iris.shrValCells (GF := GF) γt q a u ⊢
      ∃ ptrs : List PL.BlockId,
        ⌜u = .adtShr intListSpec (LLBC.toModelVal (.list .int) xs) (LLBC.toModelVal (.list .nat) ptrs) ∧
          ptrs.length = xs.length⌝ ∗
        (a ↦slice{.own q} [listHeadCell ptrs, .lit (.int (xs.length : Int))]) ∗
        listNodes q xs ptrs := by
  obtain ⟨mv, shrAux, rfl, heq, _⟩ := hp.inv_adt
  injection heq with _ hmv
  subst hmv
  dsimp only [LLBC.Iris.shrValCells]
  rw [hadt, evalAdtSpecSem_intList]
  dsimp only [intListSemAdtEntry]
  simp only [LLBC.ofModelVal_toModelVal]
  cases haux : LLBC.ofModelVal (.list .nat) shrAux with
  | none => iintro Hfalse; iexfalso; iexact Hfalse
  | some ptrs =>
    have haux_eq : shrAux = LLBC.toModelVal (.list .nat) ptrs :=
      (LLBC.ofModelVal_eq_some_iff.mp haux).symm
    subst haux_eq
    iintro ⟨%hplen, Hsl, Hnodes⟩
    iexists ptrs; iframe Hsl Hnodes; ipureintro; exact ⟨rfl, hplen⟩

theorem listNil_externFnBodySound {hlc : HasLC} {st : Stuckness}
    {GF : BundledGFunctors} [instBase : LLBC.Iris.LLBCBaseGS hlc GF]
    {lp : LinkedProg EmptyE}
    (hadt : lp.adtEnv (hlc := hlc) (GF := GF) = intListAdtEnv)
    (hfind : lp.fnEnv "list_nil" = some listNilExtern.fSem) :
    ExternFnBodySound st (fun _ => MagicSpecs.empty (hlc := hlc) (GF := GF)) lp listNilExtern := by
  refine externFnBodySound_nullary' (hlc := hlc) (st := st) (GF := GF)
    (MSpecs := fun _ => MagicSpecs.empty) (ef := listNilExtern) (fLean := listNilFn) hfind (hbody := ?_)
  intro instGS γt E hsub i hi_fn hi_fd hi_pls hi_ll hi_hvs hi_shr calleeEnv localBlocks' retBlock hlb hlu
  letI := instGS
  letI : HasMagicSpecs GF EmptyE := { mspecs := MagicSpecs.empty }
  unpack_callee_frame
  iintro _ _ Hwp Hret_sz Hret_sl _
  iapply LLBC.Iris.lwp_of_wp
  iapply _root_.Iris.wp_fupd
  have hbody := wp_listNil_pl_body (st := st) (E := E) (Φ := fun v => iprop(|={E}=> funSpecPost γt E i v)) h_ret
  dsimp only [listNilPLDecl] at hbody
  iapply hbody $$ Hret_sz Hret_sl [Hwp]
  iintro !>
  let v_ret : LLBC.Val :=
    .adt intListSpec (LLBC.toModelVal (.list .int) []) (LLBC.toModelVal (.list .nat) [])
      [listHeadCell [], .lit (.int 0)]
  ihave Hown_ret : LLBC.Iris.ownVal γt v_ret [.lit (.int 0), .lit (.int 0)] $$ []
  · dsimp only [v_ret]
    rw [show [PL.Cell.lit (.int 0), PL.Cell.lit (.int 0)] =
      [listHeadCell [], .lit (.int (([] : List Int).length : Int))] from rfl]
    iapply (ownVal_intList_intro hadt (γt := γt) (xs := []) (ptrs := []) rfl)
    dsimp only [listNodes]; ipureintro; trivial
  imodintro
  irevert Hwp
  dsimp only [listNilFn]
  erw [wpWithFail_ret, wrapReturnData_eq_of_noRegions _ rfl]
  simp only [listNilSig, LLBC.FunSig.toSymbolicStub, LLBCSharp.toSymbolicTy, LLBCSharp.toDataVal]
  iintro Hwp
  iapply (extern_post_plain' (i := i) v_ret (.adt intListSpec.name (LLBC.toModelVal intListSpec.model []))
    (by rw [hi_fd]; exact .plain rfl (.adt (LLBC.toModelVal_hasTy intListSpec.model []) rfl))
    (hno_mut := by rw [hi_fd]; rfl)
    (hlen_vs := by rw [hi_fd]; rfl)
    (hlen_v := by rw [hi_fd]; rfl)
    (hshr_empty := by simp [hi_fd, listNilSig, LLBC.FunSig.toSymbolicStub, LLBCSharp.toSymbolicTy,
      LLBCSharp.IrisWP.llbcShrLeaves]))
    $$ Hown_ret Hwp
  · rw [hi_fd]; exact BI.BigSepL.bigSepL_nil_intro

theorem wp_listCons_pl_body {hlc : HasLC} {st : Stuckness} {E : CoPset}
    {GF : BundledGFunctors} [PL.Iris.PLGS hlc GF]
    {calleeEnv : PL.Iris.VarEnv} {b_x b_xs b_node b_newLen retBlock : PL.BlockId}
    {x : Int} {head : PL.Cell} {len_xs : Nat}
    {Φ : PL.Iris.RtVal → IProp GF}
    (hx : calleeEnv "x" = some b_x)
    (hxs : calleeEnv "xs" = some b_xs)
    (hnode : calleeEnv "node" = some b_node)
    (hnewLen : calleeEnv "new_len" = some b_newLen)
    (hret : calleeEnv "ret" = some retBlock) :
    ⊢@{IProp GF}
      (retBlock ↦sz 2) -∗
      (⟨retBlock, 0⟩ ↦slice [.bot, .bot]) -∗
      PL.Iris.ownBlocks
        [(b_x, [.lit (.int x)]),
         (b_xs, [head, .lit (.int (len_xs : Int))]),
         (b_node, [.bot]),
         (b_newLen, [.bot])] -∗
      (∀ bi,
        (bi ↦sz 2) -∗
        (⟨bi, 0⟩ ↦slice [.lit (.int x), head]) -∗
        Φ (.val [.ptr ⟨bi, 0⟩, .lit (.int ((len_xs : Int) + 1))])) -∗
      WP (PL.Iris.Expr.callWrap [b_x, b_xs, b_node, b_newLen] retBlock 2
          (PL.Iris.toRuntimeStmt calleeEnv listConsPLDecl.body)) @ st ; E {{ Φ }} := by
  simp only [PL.Iris.ownBlocks_cons, PL.Iris.ownBlocks_nil, List.length]
  iintro Hret_sz Hret_sl ⟨Hbx_sz, Hbx_sl, Hbxs_sz, Hbxs_sl, Hbnode_sz, Hbnode_sl, Hbnl_sz, Hbnl_sl, _⟩ HΦ
  dsimp only [listConsPLDecl, PL.Iris.toRuntimeStmt, PL.Iris.toRuntimeRval,
    PL.Iris.toRuntimeOperand, PL.Iris.toRuntimePlace]
  rw [hx, hxs, hnode, hnewLen, hret]; dsimp only
  pl_steps
  iintro %bi Hbi_sz Hbi_sl
  pl_steps
  try dsimp only [PL.PLVal.int]
  iapply HΦ $$ %bi Hbi_sz Hbi_sl

theorem listCons_externFnBodySound {hlc : HasLC} {st : Stuckness}
    {GF : BundledGFunctors} [instBase : LLBC.Iris.LLBCBaseGS hlc GF]
    {lp : LinkedProg EmptyE}
    (hadt : lp.adtEnv (hlc := hlc) (GF := GF) = intListAdtEnv)
    (hfind : lp.fnEnv "list_cons" = some listConsExtern.fSem) :
    ExternFnBodySound st (fun _ => MagicSpecs.empty (hlc := hlc) (GF := GF)) lp listConsExtern := by
  refine externFnBodySound_binary_plain_plain' (hlc := hlc) (st := st) (GF := GF)
    (MSpecs := fun _ => MagicSpecs.empty) (ef := listConsExtern) (fLean := listConsFn) hfind (hbody := ?_)
  intro instGS γt E hsub i hi_fn hi_fd x_arg xs_arg vs_x vs_xs v_x v_xs
    hi_pls hi_ll hi_hvs hi_shr hp_x hp_xs calleeEnv b_x b_xs localBlocks' retBlock hlb hlu
  letI := instGS
  letI : HasMagicSpecs GF EmptyE := { mspecs := MagicSpecs.empty }
  change Int at x_arg
  change List Int at xs_arg
  rcases localBlocks' with _ | ⟨b_node, _ | ⟨b_new_len, _ | _⟩⟩ <;> try cases hlb
  unpack_callee_frame
  cases hp_x
  iintro _ _ Hown_x Hown_xs Hwp Hret_sz Hret_sl Hbx_sz Hbx_sl Hbxs_sz Hbxs_sl Hlocs
  icases (ownVal_intList_elim hadt hp_xs) $$ Hown_xs with ⟨%ptrs, ⟨%hplen_xs, %hvs_xs⟩, Hnodes_xs⟩
  subst hvs_xs
  icases ownVal_lit_elim γt (.int x_arg) vs_x $$ Hown_x with %hvs_x
  subst hvs_x
  iapply LLBC.Iris.lwp_of_wp
  iapply _root_.Iris.wp_fupd
  have hbody := wp_listCons_pl_body (st := st) (E := E) (x := x_arg) (head := listHeadCell ptrs)
    (len_xs := xs_arg.length) (Φ := fun v => iprop(|={E}=> funSpecPost γt E i v))
    h_x h_xs h_node h_new_len h_ret
  dsimp only [listConsPLDecl] at hbody
  iapply hbody $$ Hret_sz Hret_sl
    [Hbx_sz Hbx_sl Hbxs_sz Hbxs_sl Hlocs] [Hwp Hnodes_xs]
  · simp only [PL.Iris.ownBlocks_cons, PL.compileLit]
    iframe Hbx_sz Hbx_sl Hbxs_sz Hbxs_sl Hlocs
  iintro %bi Hbi_sz Hbi_sl
  have hlen_cons : (bi :: ptrs).length = (x_arg :: xs_arg).length := by simp [hplen_xs]
  have hlen_int : (xs_arg.length : Int) + 1 = ((x_arg :: xs_arg).length : Int) := by simp
  let vs_ret : PL.PLVal := [.ptr ⟨bi, 0⟩, .lit (.int ((xs_arg.length : Int) + 1))]
  let v_ret : LLBC.Val :=
    .adt intListSpec (LLBC.toModelVal (.list .int) (x_arg :: xs_arg))
      (LLBC.toModelVal (.list .nat) (bi :: ptrs)) vs_ret
  ihave Hnodes_ret : listNodes 1 (x_arg :: xs_arg) (bi :: ptrs) $$ [Hbi_sz Hbi_sl Hnodes_xs]
  · dsimp only [listNodes]; iframe Hbi_sz Hbi_sl Hnodes_xs
  ihave Hown_ret : LLBC.Iris.ownVal γt v_ret vs_ret $$ [Hnodes_ret]
  · have heq_vs : vs_ret = [listHeadCell (bi :: ptrs), .lit (.int ((x_arg :: xs_arg).length : Int))] := by
      dsimp only [vs_ret, listHeadCell]; rw [hlen_int]
    dsimp only [v_ret]; rw [heq_vs]
    iapply (ownVal_intList_intro hadt (γt := γt) hlen_cons) $$ Hnodes_ret
  imodintro
  irevert Hwp
  dsimp only [listConsFn]
  erw [cast_eq, wpWithFail_ret, wrapReturnData_eq_of_noRegions _ rfl]
  simp only [listConsSig, LLBC.FunSig.toSymbolicStub, LLBCSharp.toSymbolicTy, LLBCSharp.toDataVal]
  iintro Hwp
  iapply (extern_post_plain' (i := i) v_ret (.adt intListSpec.name (LLBC.toModelVal intListSpec.model (x_arg :: xs_arg)))
    (by rw [hi_fd]; exact .plain rfl (.adt (LLBC.toModelVal_hasTy intListSpec.model (x_arg :: xs_arg)) rfl))
    (hno_mut := by rw [hi_fd]; rfl)
    (hlen_vs := by rw [hi_fd]; rfl)
    (hlen_v := by rw [hi_fd]; rfl)
    (hshr_empty := by simp [hi_fd, listConsSig, LLBC.FunSig.toSymbolicStub, LLBCSharp.toSymbolicTy,
      LLBCSharp.IrisWP.llbcShrLeaves]))
    $$ Hown_ret Hwp
  · rw [hi_fd]; exact BI.BigSepL.bigSepL_nil_intro

theorem wp_listLen_pl_body {hlc : HasLC} {st : Stuckness} {E : CoPset}
    {GF : BundledGFunctors} [PL.Iris.PLGS hlc GF]
    {calleeEnv : PL.Iris.VarEnv} {b_xs retBlock : PL.BlockId} {a : PL.Addr}
    {q : Qp} {head : PL.Cell} {len_xs : Nat}
    {Φ : PL.Iris.RtVal → IProp GF}
    (hxs : calleeEnv "xs" = some b_xs)
    (hret : calleeEnv "ret" = some retBlock) :
    ⊢@{IProp GF}
      (retBlock ↦sz 1) -∗
      (⟨retBlock, 0⟩ ↦slice [.bot]) -∗
      PL.Iris.ownBlocks [(b_xs, [.ptr a])] -∗
      (a ↦slice{.own q} [head, .lit (.int (len_xs : Int))]) -∗
      ((a ↦slice{.own q} [head, .lit (.int (len_xs : Int))]) -∗
        Φ (.val [.lit (.int (len_xs : Int))])) -∗
      WP (PL.Iris.Expr.callWrap [b_xs] retBlock 1
          (PL.Iris.toRuntimeStmt calleeEnv listLenPLDecl.body)) @ st ; E {{ Φ }} := by
  simp only [PL.Iris.ownBlocks_cons, PL.Iris.ownBlocks_nil, List.length]
  iintro Hret_sz Hret_sl ⟨Hbxs_sz, Hbxs_sl, _⟩ Ha_sl HΦ
  dsimp only [listLenPLDecl, PL.Iris.toRuntimeStmt, PL.Iris.toRuntimeRval,
    PL.Iris.toRuntimeOperand, PL.Iris.toRuntimePlace]
  rw [hxs, hret]; dsimp only
  pl_steps
  iapply HΦ $$ Ha_sl

theorem listLen_externFnBodySound {hlc : HasLC} {st : Stuckness}
    {GF : BundledGFunctors} [instBase : LLBC.Iris.LLBCBaseGS hlc GF]
    {lp : LinkedProg EmptyE}
    (hadt : lp.adtEnv (hlc := hlc) (GF := GF) = intListAdtEnv)
    (hfind : lp.fnEnv "list_len" = some listLenExtern.fSem) :
    ExternFnBodySound st (fun _ => MagicSpecs.empty (hlc := hlc) (GF := GF)) lp listLenExtern := by
  refine externFnBodySound_unary_shr' (hlc := hlc) (st := st) (GF := GF)
    (MSpecs := fun _ => MagicSpecs.empty) (ef := listLenExtern) (fLean := listLenFn) hfind (hbody := ?_)
    (hnb_in := by simp [LLBCSharp.toSymbolicTy, LLBCSharp.Ty.hasBorrows, intListSpec,
      LLBC.AdtSpec.regionArgs, LLBC.AdtSpec.typeArgs, LLBC.TyList.hasBorrows])
  intro instGS γt E hsub i hi_fn hi_fd args ℓ_pl F_in q v_in a
    hi_pls hi_ll hi_hvs hi_shr hp_in hsz_in calleeEnv b_xs localBlocks' retBlock hlb hlu
  letI := instGS
  letI : HasMagicSpecs GF EmptyE := { mspecs := MagicSpecs.empty }
  change List Int at args
  unpack_callee_frame
  iintro _ _ #Haddr Hshr_cells Hrem Hwp Hret_sz Hret_sl Hbxs_sz Hbxs_sl _
  icases (shrValCells_intList_elim hadt hp_in) $$ Hshr_cells
    with ⟨%ptrs, ⟨%hv_in_eq, %hplen⟩, Ha_sl, Hnodes⟩
  subst hv_in_eq
  iapply LLBC.Iris.lwp_of_wp
  iapply _root_.Iris.wp_fupd
  have hbody := wp_listLen_pl_body (st := st) (E := E) (a := a) (q := q) (head := listHeadCell ptrs) (len_xs := args.length)
    (Φ := fun v => iprop(|={E}=> funSpecPost γt E i v)) h_xs h_ret
  dsimp only [listLenPLDecl] at hbody
  iapply hbody $$
    Hret_sz Hret_sl [Hbxs_sz Hbxs_sl] Ha_sl
  · simp only [PL.Iris.ownBlocks_cons, PL.Iris.ownBlocks_nil]
    iframe Hbxs_sz Hbxs_sl
  iintro Ha_sl
  imodintro
  ihave Htok : shrLoanTokFrac γt ℓ_pl F_in.toShrFrac
      (.adtShr intListSpec (LLBC.toModelVal (.list .int) args) (LLBC.toModelVal (.list .nat) ptrs))
      $$ [Hrem Ha_sl Hnodes]
  · iapply Hrem; unfold LLBC.Iris.shrLoanTok; iexists a; iframe Haddr
    iapply (shrValCells_intList_intro hadt hplen) $$ Ha_sl Hnodes
  irevert Hwp
  dsimp only [listLenFn]
  erw [cast_eq, wpWithFail_ret, wrapReturnData_eq_of_noMut _ rfl]
  simp only [listLenSig, LLBC.FunSig.toSymbolicStub, LLBCSharp.toSymbolicTy, LLBCSharp.toDataVal]
  iintro Hwp
  have hno_mut : i.fd.hasMutSignature = Bool.false := by
    rw [hi_fd]
    simp [listLenSig, LLBC.FunSig.toSymbolicStub, LLBCSharp.FunDecl.hasMutSignature,
      LLBCSharp.toSymbolicTy, LLBCSharp.Ty.hasMutBorrows, intListSpec,
      LLBC.AdtSpec.regionArgs, LLBC.AdtSpec.regionBackModels, LLBC.AdtSpec.typeArgs,
      LLBC.TyList.hasMutBorrowsIn]
  have hno_proj : i.fd.hasProjSig = Bool.false := by
    rw [hi_fd]
    simp [listLenSig, LLBC.FunSig.toSymbolicStub, LLBCSharp.FunDecl.hasProjSig,
      LLBCSharp.toSymbolicTy, LLBCSharp.Ty.hasProjTy, LLBCSharp.Ty.hasBorrows,
      intListSpec, LLBC.AdtSpec.hasBorrows, LLBC.TyList.hasBorrows]
  dsimp only [listLenSig] at hi_fd
  iapply (UnsafeAutomation.extern_post_plain
      (.lit (.int (args.length : Int))) (.lit (.int (args.length : Int)))
      hno_mut (by rw [hi_fd]; rfl) rfl rfl (by rw [hi_fd]; rfl)
      (by rw [hi_fd]; exact .plain rfl (.int _)) (by rw [hi_fd]; rfl)) $$ [] [Hwp]
  · have hlit := ownVal_lit_intro (GF := GF) γt (.int (args.length : Int))
    dsimp only [PL.compileLit] at hlit
    iapply hlit
  · iexact Hwp
  · simp only [hno_proj, Bool.false_eq_true, ↓reduceIte]
    rw [hi_fd]
    dsimp only [listLenSig, LLBC.FunSig.toSymbolicStub, List.map, List.zip,
      List.zipWith_cons_cons, List.zipWith_nil_left]
    rw [BI.BigSepL.bigSepL_singleton.to_eq]
    dsimp only
    simp_abs_interp
    iapply (concreteAbsInterpG_shr_keep γt E ℓ_pl a F_in _) $$ Haddr Htok

theorem wp_listPopFront_pl_body_nil {hlc : HasLC} {st : Stuckness} {E : CoPset}
    {GF : BundledGFunctors} [PL.Iris.PLGS hlc GF]
    {calleeEnv : PL.Iris.VarEnv}
    {b_xs b_len b_node b_hd b_tl b_newLen retBlock : PL.BlockId} {a : PL.Addr} {head : PL.Cell}
    {Φ : PL.Iris.RtVal → IProp GF}
    (hxs : calleeEnv "xs" = some b_xs)
    (hlen : calleeEnv "len" = some b_len)
    (hnode : calleeEnv "node" = some b_node)
    (hhd : calleeEnv "hd" = some b_hd)
    (htl : calleeEnv "tl" = some b_tl)
    (hnl : calleeEnv "new_len" = some b_newLen)
    (hret : calleeEnv "ret" = some retBlock) :
    ⊢@{IProp GF}
      (retBlock ↦sz 2) -∗
      (⟨retBlock, 0⟩ ↦slice [.bot, .bot]) -∗
      PL.Iris.ownBlocks
        [(b_xs, [.ptr a]),
         (b_len, [.bot]),
         (b_node, [.bot]),
         (b_hd, [.bot]),
         (b_tl, [.bot]),
         (b_newLen, [.bot])] -∗
      (a ↦slice [head, .lit (.int 0)]) -∗
      ((a ↦slice [head, .lit (.int 0)]) -∗
        Φ (.val [.lit (.int 0), .lit .unit])) -∗
      WP (PL.Iris.Expr.callWrap [b_xs, b_len, b_node, b_hd, b_tl, b_newLen] retBlock 2
          (PL.Iris.toRuntimeStmt calleeEnv listPopFrontPLDecl.body)) @ st ; E {{ Φ }} := by
  simp only [PL.Iris.ownBlocks_cons, PL.Iris.ownBlocks_nil, List.length]
  iintro Hret_sz Hret_sl
    ⟨Hbxs_sz, Hbxs_sl, Hblen_sz, Hblen_sl, Hbnode_sz, Hbnode_sl,
     Hbhd_sz, Hbhd_sl, Hbtl_sz, Hbtl_sl, Hbnl_sz, Hbnl_sl, _⟩ Ha_sl HΦ
  dsimp only [listPopFrontPLDecl, PL.Iris.toRuntimeStmt, PL.Iris.toRuntimeRval,
    PL.Iris.toRuntimeOperand, PL.Iris.toRuntimePlace,
    PL.Operand.sumPad, PL.Operand.sizeof, PL.Cell.false, PL.Cell.true]
  rw [hxs, hlen, hnode, hhd, htl, hnl, hret]; dsimp only
  try simp only [Nat.max_self, Nat.sub_self, List.replicate]
  pl_steps
  iapply HΦ $$ Ha_sl

theorem wp_listPopFront_pl_body_cons {hlc : HasLC} {st : Stuckness} {E : CoPset}
    {GF : BundledGFunctors} [PL.Iris.PLGS hlc GF]
    {calleeEnv : PL.Iris.VarEnv}
    {b_xs b_len b_node b_hd b_tl b_newLen retBlock bi : PL.BlockId}
    {a : PL.Addr} {h : Int} {tl_cell : PL.Cell} {len_t : Nat}
    {Φ : PL.Iris.RtVal → IProp GF}
    (hxs : calleeEnv "xs" = some b_xs)
    (hlen : calleeEnv "len" = some b_len)
    (hnode : calleeEnv "node" = some b_node)
    (hhd : calleeEnv "hd" = some b_hd)
    (htl : calleeEnv "tl" = some b_tl)
    (hnl : calleeEnv "new_len" = some b_newLen)
    (hret : calleeEnv "ret" = some retBlock) :
    ⊢@{IProp GF}
      (retBlock ↦sz 2) -∗
      (⟨retBlock, 0⟩ ↦slice [.bot, .bot]) -∗
      PL.Iris.ownBlocks
        [(b_xs, [.ptr a]), (b_len, [.bot]), (b_node, [.bot]),
         (b_hd, [.bot]), (b_tl, [.bot]), (b_newLen, [.bot])] -∗
      (a ↦slice [.ptr ⟨bi, 0⟩, .lit (.int ((len_t + 1 : Nat) : Int))]) -∗
      (bi ↦sz 2) -∗
      (⟨bi, 0⟩ ↦slice [.lit (.int h), tl_cell]) -∗
      ((a ↦slice [tl_cell, .lit (.int (len_t : Int))]) -∗
        Φ (.val [.lit (.int 1), .lit (.int h)])) -∗
      WP (PL.Iris.Expr.callWrap [b_xs, b_len, b_node, b_hd, b_tl, b_newLen] retBlock 2
          (PL.Iris.toRuntimeStmt calleeEnv listPopFrontPLDecl.body)) @ st ; E {{ Φ }} := by
  simp only [PL.Iris.ownBlocks_cons, PL.Iris.ownBlocks_nil, List.length]
  iintro Hret_sz Hret_sl
    ⟨Hbxs_sz, Hbxs_sl, Hblen_sz, Hblen_sl, Hbnode_sz, Hbnode_sl,
     Hbhd_sz, Hbhd_sl, Hbtl_sz, Hbtl_sl, Hbnl_sz, Hbnl_sl, _⟩ Ha_sl Hbi_sz Hbi_sl HΦ
  dsimp only [listPopFrontPLDecl, PL.Iris.toRuntimeStmt, PL.Iris.toRuntimeRval,
    PL.Iris.toRuntimeOperand, PL.Iris.toRuntimePlace,
    PL.Operand.sumPad, PL.Operand.sizeof, PL.Cell.false, PL.Cell.true]
  rw [hxs, hlen, hnode, hhd, htl, hnl, hret]; dsimp only
  try simp only [Nat.max_self, Nat.sub_self, List.replicate]
  pl_steps
  rw [show ((len_t + 1 : Nat) : Int) - 1 = (len_t : Int) from by omega]
  dsimp only [PL.PLVal.int]
  pl_steps
  try dsimp only [PL.Iris.RtVal.unit]
  pl_steps
  iapply HΦ $$ Ha_sl

private theorem listPopFrontBack_concreteAbsInterpG {hlc : HasLC} {E : CoPset}
    {GF : BundledGFunctors} [LLBC.Iris.LLBCGS hlc GF]
    [HasMagicSpecs GF EmptyE]
    (hadt : LLBC.Iris.LLBCGS.adtEnv (hlc := hlc) (GF := GF) = intListAdtEnv)
    {γt : LLBC.ThreadId} {ℓ_pl : LLBC.Loan} (xs_out : List Int) (ptrs_out : List PL.BlockId)
    (hplen : ptrs_out.length = xs_out.length) {a : PL.Addr} :
    ⊢@{IProp GF}
      (ℓ_pl ↦addr a) -∗
      (a ↦slice [listHeadCell ptrs_out, .lit (.int (xs_out.length : Int))]) -∗
      listNodes 1 xs_out ptrs_out -∗
      ConcreteAbsInterpG (Eff := EmptyE) γt E
        [] [(ℓ_pl, LLBCSharp.Ty.adt intListSpec)] [] []
        (LLBCSharp.wrapBackClosure [] [LLBCSharp.DataTy.adt "IntList" (.list .int)]
          (fun _ => .ret xs_out))
        Bool.true := by
  iintro #Haddr Ha_sl Hnodes
  iapply (concreteAbsInterpG_mut_out_only_framed γt E
    iprop((a ↦slice [listHeadCell ptrs_out, .lit (.int (xs_out.length : Int))]) ∗ listNodes 1 xs_out ptrs_out)
    ℓ_pl (LLBCSharp.Ty.adt intListSpec) a _ fun Φ_fail Ψ => by
      iintro ⟨Ha_sl, Hnodes⟩ #Haddr Hwp
      irevert Hwp
      dsimp only [wpMWithFail]
      rw [show ([] : List LLBCSharp.DataVal) = LLBCSharp.toDataTupleD [] () from rfl,
        LLBCSharp.wrapBackClosure_toDataTupleD, ITree.bind_ret, wpWithFail_ret]
      dsimp only [LLBCSharp.toDataTupleD, LLBCSharp.toDataValD]
      iintro HΨ; imod HΨ; imodintro
      iexists .adt "IntList" (LLBC.toModelVal (.list .int) xs_out),
        .adt intListSpec (LLBC.toModelVal (.list .int) xs_out) (LLBC.toModelVal (.list .nat) ptrs_out)
          [listHeadCell ptrs_out, .lit (.int (xs_out.length : Int))]
      isplitl []; · ipureintro; exact OwnPlainValTy.adt (LLBC.toModelVal_hasTy _ _) rfl
      iframe HΨ
      iapply (ownValCells_intList_intro hadt hplen) $$ Ha_sl Hnodes)
    $$ [Ha_sl Hnodes] Haddr
  iframe Ha_sl Hnodes

theorem listPopFront_externFnBodySound {hlc : HasLC} {st : Stuckness}
    {GF : BundledGFunctors} [instBase : LLBC.Iris.LLBCBaseGS hlc GF]
    {lp : LinkedProg EmptyE}
    (hadt : lp.adtEnv (hlc := hlc) (GF := GF) = intListAdtEnv)
    (hfind : lp.fnEnv "list_pop_front" = some listPopFrontExtern.fSem) :
    ExternFnBodySound st (fun _ => MagicSpecs.empty (hlc := hlc) (GF := GF)) lp listPopFrontExtern := by
  refine externFnBodySound_unary_mut' (hlc := hlc) (st := st) (GF := GF)
    (MSpecs := fun _ => MagicSpecs.empty) (ef := listPopFrontExtern) (fLean := listPopFrontFn) hfind (hbody := ?_)
    (hnb_in := by simp [LLBCSharp.toSymbolicTy, LLBCSharp.Ty.hasBorrows, intListSpec,
      LLBC.AdtSpec.regionArgs, LLBC.AdtSpec.typeArgs, LLBC.TyList.hasBorrows])
  intro instGS γt E hsub i hi_fn hi_fd args ℓ_pl v_in_llbc a
    hi_pls hv_eq hi_hvs hshr_nil hp_in calleeEnv b_xs localBlocks' retBlock hlb hlu
  letI := instGS
  letI : HasMagicSpecs GF EmptyE := { mspecs := MagicSpecs.empty }
  change List Int at args
  rcases localBlocks' with _ | ⟨b_len, _ | ⟨b_node, _ | ⟨b_hd, _ | ⟨b_tl, _ | ⟨b_new_len, _ | _⟩⟩⟩⟩⟩ <;> try cases hlb
  unpack_callee_frame
  have hwrap_pop : ∀ (v : Unit ⊕ Int) (xs_out : List Int),
      LLBCSharp.wrapReturnData (E := EmptyE) listPopFrontSig.toSymbolicStub (v, fun _ => .ret xs_out) =
        (match v with
          | .inl () => LLBCSharp.DataVal.inl (.lit .unit)
          | .inr h => LLBCSharp.DataVal.inr (.lit (.int h)),
          [@LLBCSharp.wrapBackClosure EmptyE [] [LLBCSharp.DataTy.adt "IntList" (.list .int)]
            (fun _ => .ret xs_out)]) := by
    intro v xs_out
    unfold LLBCSharp.wrapReturnData
    split
    · rcases v with ⟨⟩ | h <;> (dsimp only [LLBCSharp.toDataVal]; erw [cast_eq]; rfl)
    · rename_i hneg; exact False.elim (hneg rfl)
  iintro _ _ #Haddr Hcells_xs Hwp Hret_sz Hret_sl Hbxs_sz Hbxs_sl Hlocs
  ihave Hown : PL.Iris.ownBlocks
      [(b_xs, [.ptr a]), (b_len, [.bot]), (b_node, [.bot]),
       (b_hd, [.bot]), (b_tl, [.bot]), (b_new_len, [.bot])] $$
      [Hbxs_sz Hbxs_sl Hlocs]
  · simp only [PL.Iris.ownBlocks_cons]
    iframe Hbxs_sz Hbxs_sl Hlocs
  icases (ownValCells_intList_elim hadt hp_in) $$ Hcells_xs with ⟨%ptrs, %hplen, Ha_sl, Hnodes⟩
  iapply LLBC.Iris.lwp_of_wp
  iapply _root_.Iris.wp_fupd
  cases args with
  | nil =>
    have hptrs_nil : ptrs = [] := List.eq_nil_of_length_eq_zero hplen
    subst hptrs_nil
    irevert Ha_sl Hwp; dsimp only [listHeadCell, List.length, listPopFrontFn]
    rw [show ((0 : Nat) : Int) = 0 from rfl]
    erw [cast_eq, wpWithFail_ret, hwrap_pop (.inl ()) []]
    iintro Ha_sl Hwp
    have hbody := wp_listPopFront_pl_body_nil (st := st) (E := E) (a := a) (head := .lit (.int 0))
      (Φ := fun v => iprop(|={E}=> funSpecPost γt E i v)) h_xs h_len h_node h_hd h_tl h_new_len h_ret
    dsimp only [listPopFrontPLDecl] at hbody
    iapply hbody $$ Hret_sz Hret_sl Hown Ha_sl
    iintro Ha_sl
    imodintro
    iapply (extern_post_mut_0' (ρ := 0) ((LLBC.Val.lit .unit).left .int) (LLBCSharp.DataVal.inl (.lit .unit))
      (LLBCSharp.wrapBackClosure [] [LLBCSharp.DataTy.adt "IntList" (.list .int)] (fun _ => .ret []))
      (by simp only [hi_fd, listPopFrontSig, LLBC.FunSig.toSymbolicStub, LLBCSharp.toSymbolicTy]
          exact .plain rfl (.left .unit rfl))
      (hregs := by rw [hi_fd]; rfl)
      (hmut := by rw [hi_fd]; rfl)
      (hlen_vs := by rw [hi_fd]; rfl)
      (hlen_v := by rw [hi_fd]; rfl)
      (hshr_empty := by simp [hi_fd, listPopFrontSig, LLBC.FunSig.toSymbolicStub, LLBCSharp.toSymbolicTy,
        LLBCSharp.IrisWP.llbcShrLeaves])
      (hno_proj := by rw [hi_fd]; simp [listPopFrontSig, LLBC.FunSig.toSymbolicStub,
        LLBCSharp.FunDecl.hasProjSig, LLBCSharp.toSymbolicTy, LLBCSharp.Ty.hasProjTy,
        LLBCSharp.Ty.hasBorrows, intListSpec, LLBC.AdtSpec.hasBorrows, LLBC.TyList.hasBorrows]))
      $$ [] Hwp [Ha_sl]
    · unfold LLBC.Iris.ownVal
      dsimp only [LLBC.Iris.HasValConcretizes, LLBC.Iris.ownValCellsNoAddr]
      isplit
      · iexists [.lit .unit], []; isplitl []; · ipureintro; exact ⟨rfl, rfl⟩
        · ipureintro; rfl
      · ipureintro; trivial
    · simp only [hi_fd, hv_eq, hshr_nil, listPopFrontSig, LLBC.FunSig.toSymbolicStub,
        LLBCSharp.toSymbolicTy, LLBCSharp.IrisWP.llbcLoansAt, LLBCSharp.IrisWP.shrTokAt,
        List.map, List.zip, List.zipWith, List.flatMap, List.flatten, List.filter,
        beq_self_eq_true, Bool.not_false, ↓reduceIte, List.append]
      ihave Ha_sl' : (a ↦slice [listHeadCell [], .lit (.int (([] : List Int).length : Int))]) $$ [Ha_sl]
      · dsimp only [listHeadCell, List.length]; iexact Ha_sl
      ihave Hnodes_0 : listNodes (GF := GF) 1 [] [] $$ []
      · dsimp only [listNodes]; ipureintro; trivial
      iapply (listPopFrontBack_concreteAbsInterpG hadt (xs_out := []) (ptrs_out := []) rfl)
        $$ Haddr Ha_sl' Hnodes_0
  | cons h t =>
    cases ptrs with
    | nil => cases hplen
    | cons bi ptrs' =>
      have hplen' : ptrs'.length = t.length := by simpa using hplen
      irevert Hnodes; unfold listNodes; iintro Hnodes
      icases Hnodes with ⟨Hbi_sz, Hbi_sl, Hnodes_t⟩
      irevert Ha_sl Hwp; dsimp only [listHeadCell, List.length, listPopFrontFn]
      erw [cast_eq, wpWithFail_ret, hwrap_pop (.inr h) t]
      iintro Ha_sl Hwp
      have hbody := wp_listPopFront_pl_body_cons (st := st) (E := E)
        (a := a) (h := h) (tl_cell := listHeadCell ptrs') (bi := bi) (len_t := t.length)
        (Φ := fun v => iprop(|={E}=> funSpecPost γt E i v)) h_xs h_len h_node h_hd h_tl h_new_len h_ret
      dsimp only [listPopFrontPLDecl] at hbody
      iapply hbody $$ Hret_sz Hret_sl Hown Ha_sl Hbi_sz [Hbi_sl]
      · dsimp only [listHeadCell]; iexact Hbi_sl
      iintro Ha_sl
      imodintro
      iapply (extern_post_mut_0' (ρ := 0) ((LLBC.Val.lit (.int h)).right .unit) (LLBCSharp.DataVal.inr (.lit (.int h)))
        (LLBCSharp.wrapBackClosure [] [LLBCSharp.DataTy.adt "IntList" (.list .int)] (fun _ => .ret t))
        (by simp only [hi_fd, listPopFrontSig, LLBC.FunSig.toSymbolicStub, LLBCSharp.toSymbolicTy]
            exact .plain rfl (.right (.int _) rfl))
        (hregs := by rw [hi_fd]; rfl)
        (hmut := by rw [hi_fd]; rfl)
        (hlen_vs := by rw [hi_fd]; rfl)
        (hlen_v := by rw [hi_fd]; rfl)
        (hshr_empty := by simp [hi_fd, listPopFrontSig, LLBC.FunSig.toSymbolicStub, LLBCSharp.toSymbolicTy,
          LLBCSharp.IrisWP.llbcShrLeaves])
        (hno_proj := by rw [hi_fd]; simp [listPopFrontSig, LLBC.FunSig.toSymbolicStub,
          LLBCSharp.FunDecl.hasProjSig, LLBCSharp.toSymbolicTy, LLBCSharp.Ty.hasProjTy,
          LLBCSharp.Ty.hasBorrows, intListSpec, LLBC.AdtSpec.hasBorrows, LLBC.TyList.hasBorrows]))
        $$ [] Hwp [Ha_sl Hnodes_t]
      · unfold LLBC.Iris.ownVal
        dsimp only [LLBC.Iris.HasValConcretizes, LLBC.Iris.ownValCellsNoAddr]
        isplit
        · iexists [.lit (.int h)], []; isplitl []; · ipureintro; exact ⟨rfl, rfl⟩
          · ipureintro; rfl
        · ipureintro; trivial
      · simp only [hi_fd, hv_eq, hshr_nil, listPopFrontSig, LLBC.FunSig.toSymbolicStub,
        LLBCSharp.toSymbolicTy, LLBCSharp.IrisWP.llbcLoansAt, LLBCSharp.IrisWP.shrTokAt,
        List.map, List.zip, List.zipWith, List.flatMap, List.flatten, List.filter,
        beq_self_eq_true, Bool.not_false, ↓reduceIte, List.append]
        ihave Ha_sl' : (a ↦slice [listHeadCell ptrs', .lit (.int (t.length : Int))]) $$ [Ha_sl]
        · dsimp only [listHeadCell]; iexact Ha_sl
        iapply (listPopFrontBack_concreteAbsInterpG hadt (xs_out := t) (ptrs_out := ptrs') hplen')
          $$ Haddr Ha_sl' Hnodes_t

private theorem listNodes_cons_elim {hlc : HasLC} {GF : BundledGFunctors}
    [PL.Iris.PLGS hlc GF]
    (q : Qp) (x : Int) (xs : List Int) (bi : PL.BlockId) (ptrs : List PL.BlockId) :
    ⊢@{IProp GF}
      listNodes q (x :: xs) (bi :: ptrs) -∗
      (bi ↦sz{.own q} 2) ∗
      (⟨bi, 0⟩ ↦cell{.own q} .lit (.int x)) ∗
      (⟨bi, 1⟩ ↦cell{.own q} listHeadCell ptrs) ∗
      listNodes q xs ptrs := by
  iintro Hnodes
  irevert Hnodes; dsimp only [listNodes]
  iintro ⟨Hsz, Hsl, Htail⟩
  rw [PL.Iris.pointsToSlice_cons]
  icases Hsl with ⟨Hc0, Hc1_sl⟩
  dsimp only [PL.Addr.shift]
  icases (PL.Iris.pointsToSlice_singleton ⟨bi, 1⟩ (.own q) (listHeadCell ptrs)).mp $$ Hc1_sl with Hc1
  iframe Hsz Hc0 Hc1 Htail

private theorem listNodes_cons_cells {hlc : HasLC} {GF : BundledGFunctors}
    [PL.Iris.PLGS hlc GF]
    (q : Qp) (x : Int) (xs : List Int) (bi : PL.BlockId) (ptrs : List PL.BlockId) :
    ⊢@{IProp GF}
      (bi ↦sz{.own q} 2) -∗
      (⟨bi, 0⟩ ↦cell{.own q} .lit (.int x)) -∗
      (⟨bi, 1⟩ ↦cell{.own q} listHeadCell ptrs) -∗
      listNodes q xs ptrs -∗
      listNodes q (x :: xs) (bi :: ptrs) := by
  iintro Hsz Hc0 Hc1 Htail
  dsimp only [listNodes]
  iframe Hsz Htail
  rw [PL.Iris.pointsToSlice_cons, addr_mk_shift]
  isplitl [Hc0]; · iexact Hc0
  · iapply (PL.Iris.pointsToSlice_singleton ⟨bi, 1⟩ (.own q) (listHeadCell ptrs)).mpr $$ Hc1

private theorem twp_listIndex_loop {hlc : HasLC} {st : Stuckness} {E : CoPset}
    {GF : BundledGFunctors} [PL.Iris.PLGS hlc GF]
    {calleeEnv : PL.Iris.VarEnv} {b_cond b_cur b_rem : PL.BlockId} {q : Qp}
    {Φ : PL.Iris.RtVal → IProp GF}
    (hcond : calleeEnv "cond" = some b_cond)
    (hcur : calleeEnv "cur" = some b_cur)
    (hrem : calleeEnv "rem" = some b_rem) :
    ∀ (rem : Nat) (x_hd : Int) (xs_tl : List Int) (bi_cur : PL.BlockId) (ptrs_tl : List PL.BlockId)
      (hlen : ptrs_tl.length = xs_tl.length) (hrem_le : rem ≤ xs_tl.length) (c_cond : PL.Cell),
    ⊢@{IProp GF}
      (⟨b_cond, 0⟩ ↦cell c_cond) -∗
      (⟨b_cur, 0⟩ ↦cell .ptr ⟨bi_cur, 0⟩) -∗
      (⟨b_rem, 0⟩ ↦cell .lit (.int (rem : Int))) -∗
      listNodes q (x_hd :: xs_tl) (bi_cur :: ptrs_tl) -∗
      ((⟨b_cond, 0⟩ ↦cell .lit (.int 1)) -∗
       (⟨b_cur, 0⟩ ↦cell .ptr ⟨(bi_cur :: ptrs_tl)[rem]'(by simp [hlen]; omega), 0⟩) -∗
       (⟨b_rem, 0⟩ ↦cell .lit (.int 0)) -∗
       listNodes q (x_hd :: xs_tl) (bi_cur :: ptrs_tl) -∗
       Φ .unit) -∗
      WP (PL.Iris.toRuntimeStmt calleeEnv listIndexLoopStmt) @ st ; E [{ Φ }] := by
  intro rem
  induction rem with
  | zero =>
    intro x_hd xs_tl bi_cur ptrs_tl hlen _ c_cond
    iintro Hbcond Hbcur Hbrem Hnodes HΦ
    dsimp only [listIndexLoopStmt]
    iapply twp_pl_loop
    dsimp only [PL.Iris.toRuntimeStmt, PL.Iris.toRuntimeRval,
      PL.Iris.toRuntimeOperand, PL.Iris.toRuntimePlace]
    rw [hcond, hcur, hrem]; dsimp only
    pl_steps
    rw [show ((0 : Nat) : Int) = 0 from rfl]
    simp only [PL.PLVal.int, ↓reduceIte]
    pl_steps
    iapply HΦ $$ Hbcond Hbcur Hbrem Hnodes
  | succ rem' ih =>
    intro x_hd xs_tl bi_cur ptrs_tl hlen hrem_le c_cond
    cases xs_tl with
    | nil => simp at hrem_le
    | cons x_next xs_tl2 =>
      cases ptrs_tl with
      | nil => cases hlen
      | cons bi_next ptrs_tl2 =>
        have hlen' : ptrs_tl2.length = xs_tl2.length := by simpa using hlen
        have hrem_le' : rem' ≤ xs_tl2.length := by simp at hrem_le; omega
        iintro Hbcond Hbcur Hbrem Hnodes HΦ
        icases (listNodes_cons_elim q x_hd (x_next :: xs_tl2) bi_cur (bi_next :: ptrs_tl2)) $$ Hnodes
          with ⟨Hbi_sz, Hbi0, Hbi1_raw, Htail⟩
        ihave Hbi1 : ⟨bi_cur, 1⟩ ↦cell{.own q} .ptr ⟨bi_next, 0⟩ $$ [Hbi1_raw]
        · dsimp only [listHeadCell]; iexact Hbi1_raw
        dsimp only [listIndexLoopStmt]
        iapply twp_pl_loop
        dsimp only [PL.Iris.toRuntimeStmt, PL.Iris.toRuntimeRval,
          PL.Iris.toRuntimeOperand, PL.Iris.toRuntimePlace]
        rw [hcond, hcur, hrem]; dsimp only
        pl_steps
        simp only [show ¬(((rem' + 1 : Nat) : Int) = 0) from by omega, PL.PLVal.int, ↓reduceIte]
        pl_steps
        rw [show ((rem' + 1 : Nat) : Int) - 1 = (rem' : Int) from by omega]
        dsimp only [PL.PLVal.int]
        pl_step; pl_step
        ihave Hih : WP (PL.Iris.toRuntimeStmt calleeEnv listIndexLoopStmt) @ st ; E [{ Φ }]
            $$ [Hbcond Hbcur Hbrem Htail Hbi_sz Hbi0 Hbi1 HΦ]
        · iapply (ih x_next xs_tl2 bi_next ptrs_tl2 hlen' hrem_le' (.lit (.int 0)))
            $$ Hbcond Hbcur Hbrem Htail
          iintro Hbcond Hbcur Hbrem Htail
          ihave Hbi1' : (⟨bi_cur, 1⟩ ↦cell{.own q} listHeadCell (bi_next :: ptrs_tl2)) $$ [Hbi1]
          · dsimp only [listHeadCell]; iexact Hbi1
          iapply HΦ $$ Hbcond Hbcur Hbrem
          iapply (listNodes_cons_cells q x_hd (x_next :: xs_tl2) bi_cur (bi_next :: ptrs_tl2))
            $$ Hbi_sz Hbi0 Hbi1' Htail
        irevert Hih
        dsimp only [listIndexLoopStmt, PL.Iris.toRuntimeStmt, PL.Iris.toRuntimeRval,
          PL.Iris.toRuntimeOperand, PL.Iris.toRuntimePlace]
        rw [hcond, hcur, hrem]; dsimp only
        iintro Hih; iexact Hih

private theorem wp_listIndexBody_neg {hlc : HasLC} {st : Stuckness} {E : CoPset}
    {GF : BundledGFunctors} [PL.Iris.PLGS hlc GF]
    {calleeEnv : PL.Iris.VarEnv}
    {b_xs b_idx b_cond b_len b_cur b_rem retBlock : PL.BlockId}
    {a : PL.Addr} {idx : Int} (hneg : idx < 0)
    {Φ : PL.Iris.RtVal → IProp GF}
    (hidx : calleeEnv "idx" = some b_idx)
    (hcond : calleeEnv "cond" = some b_cond) :
    ⊢@{IProp GF}
      (retBlock ↦sz 1) -∗
      (⟨retBlock, 0⟩ ↦slice [.bot]) -∗
      PL.Iris.ownBlocks
        [(b_xs, [.ptr a]), (b_idx, [.lit (.int idx)]),
         (b_cond, [.bot]), (b_len, [.bot]), (b_cur, [.bot]), (b_rem, [.bot])] -∗
      ▷ Φ (.eff .panic) -∗
      WP (PL.Iris.Expr.callWrap [b_xs, b_idx, b_cond, b_len, b_cur, b_rem] retBlock 1
          (PL.Iris.toRuntimeStmt calleeEnv listIndexBodyPL)) @ st ; E {{ Φ }} := by
  simp only [PL.Iris.ownBlocks_cons, PL.Iris.ownBlocks_nil, List.length]
  iintro _ _ ⟨_, _, _, Hbidx_sl, _, Hbcond_sl, _⟩ HΦ
  dsimp only [listIndexBodyPL, PL.Iris.toRuntimeStmt, PL.Iris.toRuntimeRval,
    PL.Iris.toRuntimeOperand, PL.Iris.toRuntimePlace]
  rw [hidx, hcond]; dsimp only
  pl_bind; iapply _root_.Iris.twp.to_wp
  pl_steps
  simp only [show idx ≤ -1 from by omega, PL.PLVal.int, ↓reduceIte]
  pl_steps
  iexact HΦ

private theorem wp_listIndexBody_oob {hlc : HasLC} {st : Stuckness} {E : CoPset}
    {GF : BundledGFunctors} [PL.Iris.PLGS hlc GF]
    {calleeEnv : PL.Iris.VarEnv}
    {b_xs b_idx b_cond b_len b_cur b_rem retBlock : PL.BlockId}
    {a : PL.Addr} {q : Qp} {head : PL.Cell} {len_xs : Nat}
    {idx : Int} (hnonneg : 0 ≤ idx) (hoob : (len_xs : Int) ≤ idx)
    {Φ : PL.Iris.RtVal → IProp GF}
    (hxs : calleeEnv "xs" = some b_xs) (hidx : calleeEnv "idx" = some b_idx)
    (hcond : calleeEnv "cond" = some b_cond) (hlen_v : calleeEnv "len" = some b_len) :
    ⊢@{IProp GF}
      (retBlock ↦sz 1) -∗
      (⟨retBlock, 0⟩ ↦slice [.bot]) -∗
      PL.Iris.ownBlocks
        [(b_xs, [.ptr a]), (b_idx, [.lit (.int idx)]),
         (b_cond, [.bot]), (b_len, [.bot]), (b_cur, [.bot]), (b_rem, [.bot])] -∗
      (a ↦slice{.own q} [head, .lit (.int (len_xs : Int))]) -∗
      ▷ ((a ↦slice{.own q} [head, .lit (.int (len_xs : Int))]) -∗ Φ (.eff .panic)) -∗
      WP (PL.Iris.Expr.callWrap [b_xs, b_idx, b_cond, b_len, b_cur, b_rem] retBlock 1
          (PL.Iris.toRuntimeStmt calleeEnv listIndexBodyPL)) @ st ; E {{ Φ }} := by
  simp only [PL.Iris.ownBlocks_cons, PL.Iris.ownBlocks_nil, List.length]
  iintro _ _ ⟨_, Hbxs_sl, _, Hbidx_sl, _, Hbcond_sl, _, Hblen_sl, _⟩ Ha_sl HΦ
  dsimp only [listIndexBodyPL, PL.Iris.toRuntimeStmt, PL.Iris.toRuntimeRval,
    PL.Iris.toRuntimeOperand, PL.Iris.toRuntimePlace]
  rw [hxs, hidx, hcond, hlen_v]; dsimp only
  pl_bind; iapply _root_.Iris.twp.to_wp
  pl_steps
  simp only [show ¬(idx ≤ -1) from by omega, PL.PLVal.int, ↓reduceIte]
  pl_steps
  simp only [hoob, PL.PLVal.int, ↓reduceIte]
  pl_steps
  iapply HΦ $$ Ha_sl

private theorem wp_listIndexBody_ok {hlc : HasLC} {st : Stuckness} {E : CoPset}
    {GF : BundledGFunctors} [PL.Iris.PLGS hlc GF]
    {calleeEnv : PL.Iris.VarEnv}
    {b_xs b_idx b_cond b_len b_cur b_rem retBlock : PL.BlockId}
    {a : PL.Addr} {q : Qp} {x_hd : Int} {xs_tl : List Int}
    {bi_hd : PL.BlockId} {ptrs_tl : List PL.BlockId}
    {idx : Int} (hnonneg : 0 ≤ idx) (hlen : ptrs_tl.length = xs_tl.length)
    (hlt : idx < ((x_hd :: xs_tl).length : Int))
    {Φ : PL.Iris.RtVal → IProp GF}
    (hxs : calleeEnv "xs" = some b_xs) (hidx : calleeEnv "idx" = some b_idx)
    (hcond : calleeEnv "cond" = some b_cond) (hlen_v : calleeEnv "len" = some b_len)
    (hcur : calleeEnv "cur" = some b_cur) (hrem : calleeEnv "rem" = some b_rem)
    (hret : calleeEnv "ret" = some retBlock) :
    ⊢@{IProp GF}
      (retBlock ↦sz 1) -∗
      (⟨retBlock, 0⟩ ↦slice [.bot]) -∗
      PL.Iris.ownBlocks
        [(b_xs, [.ptr a]), (b_idx, [.lit (.int idx)]),
         (b_cond, [.bot]), (b_len, [.bot]), (b_cur, [.bot]), (b_rem, [.bot])] -∗
      (a ↦slice{.own q} [.ptr ⟨bi_hd, 0⟩, .lit (.int ((x_hd :: xs_tl).length : Int))]) -∗
      listNodes q (x_hd :: xs_tl) (bi_hd :: ptrs_tl) -∗
      ((a ↦slice{.own q} [.ptr ⟨bi_hd, 0⟩, .lit (.int ((x_hd :: xs_tl).length : Int))]) -∗
       listNodes q (x_hd :: xs_tl) (bi_hd :: ptrs_tl) -∗
       Φ (.val [.ptr ⟨(bi_hd :: ptrs_tl)[idx.toNat]'(by simp only [List.length_cons, hlen] at hlt ⊢; omega), 0⟩])) -∗
      WP (PL.Iris.Expr.callWrap [b_xs, b_idx, b_cond, b_len, b_cur, b_rem] retBlock 1
          (PL.Iris.toRuntimeStmt calleeEnv listIndexBodyPL)) @ st ; E {{ Φ }} := by
  simp only [PL.Iris.ownBlocks_cons, PL.Iris.ownBlocks_nil, List.length]
  iintro Hret_sz Hret_sl
    ⟨Hbxs_sz, Hbxs_sl, Hbidx_sz, Hbidx_sl, Hbcond_sz, Hbcond_sl,
     Hblen_sz, Hblen_sl, Hbcur_sz, Hbcur_sl, Hbrem_sz, Hbrem_sl, _⟩ Ha_sl Hnodes HΦ
  have hnat : (idx.toNat : Int) = idx := Int.toNat_of_nonneg hnonneg
  have hrem_le : idx.toNat ≤ xs_tl.length := by simp only [List.length_cons] at hlt; omega
  dsimp only [listIndexBodyPL, PL.Iris.toRuntimeStmt, PL.Iris.toRuntimeRval,
    PL.Iris.toRuntimeOperand, PL.Iris.toRuntimePlace]
  rw [hxs, hidx, hcond, hlen_v, hcur, hrem, hret]; dsimp only
  pl_bind; iapply _root_.Iris.twp.to_wp
  pl_steps
  simp only [show ¬(idx ≤ -1) from by omega, PL.PLVal.int, ↓reduceIte]
  pl_steps
  simp only [show ¬(((xs_tl.length + 1 : Nat) : Int) ≤ idx) from by omega, PL.PLVal.int, ↓reduceIte]
  pl_step; pl_step; pl_step; pl_step; pl_step; pl_step; pl_step; pl_step
  pl_step; pl_step; pl_step; pl_step; pl_step; pl_step; pl_step; pl_step
  icases (PL.Iris.pointsToSlice_singleton ⟨b_cond, 0⟩ (.own 1) _).mp $$ Hbcond_sl with Hbcond_c
  icases (PL.Iris.pointsToSlice_singleton ⟨b_cur, 0⟩ (.own 1) _).mp $$ Hbcur_sl with Hbcur_c
  icases (PL.Iris.pointsToSlice_singleton ⟨b_rem, 0⟩ (.own 1) _).mp $$ Hbrem_sl with Hbrem_c
  ihave Hbrem_c' : ⟨b_rem, 0⟩ ↦cell .lit (.int (idx.toNat : Int)) $$ [Hbrem_c]
  · rw [hnat]; iexact Hbrem_c
  iapply (twp_listIndex_loop (st := st) (E := E) (q := q) hcond hcur hrem
    idx.toNat x_hd xs_tl bi_hd ptrs_tl hlen hrem_le (.lit (.int 0)))
    $$ Hbcond_c Hbcur_c Hbrem_c' Hnodes
  iintro Hbcond_c Hbcur_c Hbrem_c Hnodes
  ihave Hbcond_sl : (⟨b_cond, 0⟩ ↦slice [.lit (.int 1)]) $$ [Hbcond_c]
  · iapply (PL.Iris.pointsToSlice_singleton ⟨b_cond, 0⟩ (.own 1) _).mpr $$ Hbcond_c
  ihave Hbcur_sl : (⟨b_cur, 0⟩ ↦slice [.ptr ⟨(bi_hd :: ptrs_tl)[idx.toNat]'(by simp only [List.length_cons, hlen] at hlt ⊢; omega), 0⟩]) $$ [Hbcur_c]
  · iapply (PL.Iris.pointsToSlice_singleton ⟨b_cur, 0⟩ (.own 1) _).mpr $$ Hbcur_c
  ihave Hbrem_sl : (⟨b_rem, 0⟩ ↦slice [.lit (.int 0)]) $$ [Hbrem_c]
  · iapply (PL.Iris.pointsToSlice_singleton ⟨b_rem, 0⟩ (.own 1) _).mpr $$ Hbrem_c
  pl_steps
  try dsimp only [PL.Iris.RtVal.unit]
  pl_steps
  iapply HΦ $$ Ha_sl Hnodes

private theorem listNodes_zipper {hlc : HasLC} {GF : BundledGFunctors}
    [PL.Iris.PLGS hlc GF]
    (q : Qp) :
    ∀ (k : Nat) (xs : List Int) (ptrs : List PL.BlockId)
      (hlen : ptrs.length = xs.length) (hk : k < xs.length),
    ⊢@{IProp GF}
      listNodes q xs ptrs -∗
      (⟨ptrs[k]'(by omega), 0⟩ ↦cell{.own q} .lit (.int (xs[k]'hk))) ∗
      (∀ x', (⟨ptrs[k]'(by omega), 0⟩ ↦cell{.own q} .lit (.int x')) -∗
        listNodes q (xs.set k x') ptrs) := by
  intro k
  induction k with
  | zero =>
    intro xs ptrs hlen hk
    cases xs with
    | nil => simp at hk
    | cons x xs' =>
      cases ptrs with
      | nil => simp at hlen
      | cons bi ptrs' =>
        iintro Hnodes
        icases (listNodes_cons_elim q x xs' bi ptrs') $$ Hnodes with ⟨Hbi_sz, Hbi0, Hbi1, Htail⟩
        simp only [List.getElem_cons_zero]
        isplitl [Hbi0]; · iexact Hbi0
        iintro %x' Hbi0'
        simp only [List.set_cons_zero]
        iapply (listNodes_cons_cells q x' xs' bi ptrs') $$ Hbi_sz Hbi0' Hbi1 Htail
  | succ k' ih =>
    intro xs ptrs hlen hk
    cases xs with
    | nil => simp at hk
    | cons x xs' =>
      cases ptrs with
      | nil => simp at hlen
      | cons bi ptrs' =>
        have hlen' : ptrs'.length = xs'.length := by simpa using hlen
        have hk' : k' < xs'.length := by simp at hk; omega
        iintro Hnodes
        icases (listNodes_cons_elim q x xs' bi ptrs') $$ Hnodes with ⟨Hbi_sz, Hbi0, Hbi1, Htail⟩
        icases (ih xs' ptrs' hlen' hk') $$ Htail with ⟨Hk, Hclose⟩
        simp only [List.getElem_cons_succ]
        isplitl [Hk]; · iexact Hk
        iintro %x' Hk'
        simp only [List.set_cons_succ]
        iapply (listNodes_cons_cells q x (xs'.set k' x') bi ptrs') $$ Hbi_sz Hbi0 Hbi1
        iapply Hclose $$ %x' Hk'

private theorem listIndexBack_concreteAbsInterpG {hlc : HasLC} {E : CoPset}
    {GF : BundledGFunctors} [LLBC.Iris.LLBCGS hlc GF] [HasMagicSpecs GF EmptyE]
    (hadt : LLBC.Iris.LLBCGS.adtEnv (hlc := hlc) (GF := GF) = intListAdtEnv)
    {γt : LLBC.ThreadId} {ℓ_pl ℓ_ret : LLBC.Loan} {F : ShrFrac} {q : Qp} {a : PL.Addr}
    {k : Nat} {xs : List Int} {ptrs : List PL.BlockId}
    (hk : k < xs.length) (hplen : ptrs.length = xs.length) :
    ⊢@{IProp GF}
      (ℓ_pl ↦addr a) -∗
      (ℓ_ret ↦addr ⟨ptrs[k]'(by omega), 0⟩) -∗
      ((ℓ_pl ↦shr[γt]{q}
        (.adtShr intListSpec (LLBC.toModelVal (.list .int) xs) (LLBC.toModelVal (.list .nat) ptrs))) -∗
        shrLoanTokFrac γt ℓ_pl F
          (.adtShr intListSpec (LLBC.toModelVal (.list .int) xs) (LLBC.toModelVal (.list .nat) ptrs))) -∗
      (a ↦slice{.own q} [listHeadCell ptrs, .lit (.int (xs.length : Int))]) -∗
      (∀ x', (⟨ptrs[k]'(by omega), 0⟩ ↦cell{.own q} .lit (.int x')) -∗
        listNodes q (xs.set k x') ptrs) -∗
      ConcreteAbsInterpG (Eff := EmptyE) γt E
        [] []
        [(ℓ_ret, ShrFrac.const q, .lit (.int (xs[k]'hk)))]
        [(ℓ_pl, F,
          .adtShr intListSpec (LLBC.toModelVal (.list .int) xs) (LLBC.toModelVal (.list .nat) ptrs))]
        unitBackITree Bool.true := by
  let u_in : LLBC.Val :=
    .adtShr intListSpec (LLBC.toModelVal (.list .int) xs) (LLBC.toModelVal (.list .nat) ptrs)
  iintro #Haddr_pl #Haddr_ret Hrem Ha_sl Hclose
  have Hrestore :
      ⊢@{IProp GF}
        (ℓ_pl ↦addr a) -∗
        (ℓ_ret ↦addr ⟨ptrs[k]'(by omega), 0⟩) -∗
        ((ℓ_pl ↦shr[γt]{q} u_in) -∗ shrLoanTokFrac γt ℓ_pl F u_in) -∗
        (a ↦slice{.own q} [listHeadCell ptrs, .lit (.int (xs.length : Int))]) -∗
        (∀ x', (⟨ptrs[k]'(by omega), 0⟩ ↦cell{.own q} .lit (.int x')) -∗
          listNodes q (xs.set k x') ptrs) -∗
        rawShrTokBag γt [(ℓ_ret, ShrFrac.const q, .lit (.int (xs[k]'hk)))] -∗
        rawShrTokBag γt [(ℓ_pl, F, u_in)] := by
    iintro #Hp #Hr Hrem Ha_sl Hclose Hshr_in
    irevert Hshr_in; dsimp only [rawShrTokBag, rawShrTok]
    iintro ⟨⟨%a_r, Htok_r, #_⟩, _⟩
    ihave Htok_r' : (ℓ_ret ↦shr[γt]{q} .lit (.int (xs[k]'hk))) $$ [Htok_r]
    · iapply (shrLoanTokFrac_const_equiv γt ℓ_ret q (.lit (.int (xs[k]'hk)))).mp $$ Htok_r
    irevert Htok_r'
    unfold LLBC.Iris.shrLoanTok; iintro ⟨%a_r', #Hr', Hvc_r⟩
    icases (LLBC.Iris.loanAddrTok_agree_wand) $$ Hr Hr' with %ha_eq
    subst ha_eq
    irevert Hvc_r; rw [LLBC.Iris.shrValCells.eq_def]; dsimp only [PL.compileLit]; iintro Hvc_r
    ihave Hnodes : listNodes q xs ptrs $$ [Hclose Hvc_r]
    · ihave Hnodes_set : listNodes q (xs.set k (xs[k]'hk)) ptrs $$ [Hclose Hvc_r]
      · iapply Hclose $$ %(xs[k]'hk) Hvc_r
      irevert Hnodes_set; rw [List.set_getElem_self]; iintro H; iexact H
    isplitr []
    · iexists a
      isplitl [Hrem Ha_sl Hnodes]
      · iapply Hrem; iexists a; iframe Hp
        iapply (shrValCells_intList_intro hadt hplen) $$ Ha_sl Hnodes
      · iexact Hp
    · ipureintro; trivial
  dsimp only [LLBCSharp.IrisWP.ConcreteAbsInterpG]
  isplit
  · iintro _ Hshr_in; imodintro
    iapply Hrestore $$ Haddr_pl Haddr_ret Hrem Ha_sl Hclose Hshr_in
  · iintro %loanHVs %Φ_panic %Ψ %hlen_l Hwp_b _ Hshr_in
    have hnil_l : loanHVs = [] := List.eq_nil_of_length_eq_zero hlen_l
    subst hnil_l
    irevert Hwp_b
    dsimp only [unitBackITree, wpMWithFail]
    rw [wpWithFail_ret]
    iintro Hwp_b
    imod Hwp_b; imodintro
    iexists []
    isplitl []; · ipureintro; rfl
    iframe Hwp_b
    isplitl []
    · rw [LLBCSharp.IrisWP.absMutBorrowOutputs.eq_def]; dsimp only; ipureintro; trivial
    · iapply Hrestore $$ Haddr_pl Haddr_ret Hrem Ha_sl Hclose Hshr_in

private theorem listIndex_externFnBodySound_ok {hlc : HasLC} {st : Stuckness} {E : CoPset}
    {GF : BundledGFunctors} [LLBC.Iris.LLBCGS hlc GF] [HasMagicSpecs GF EmptyE]
    {lp : LinkedProg EmptyE}
    (hadt : LLBC.Iris.LLBCGS.adtEnv (hlc := hlc) (GF := GF) = intListAdtEnv)
    {γt : LLBC.ThreadId}
    {i : FunSpecIdx (hlc := hlc) (GF := GF) (Eff := EmptyE) lp.toSymbolicProg}
    (hfd : i.fd = listIndexSig.toSymbolicStub)
    {ℓ_pl : LLBC.Loan} {F_in : PosFrac} {q : Qp} {a : PL.Addr}
    {x_hd : Int} {xs_tl : List Int} {bi_hd : PL.BlockId} {ptrs_tl : List PL.BlockId}
    {idx_arg : Int} (hnonneg : 0 ≤ idx_arg) (hlt_nat : idx_arg.toNat < (x_hd :: xs_tl).length)
    (hplen : ptrs_tl.length = xs_tl.length)
    (hv_eq : i.arg_llbcs = [.borrowShr ℓ_pl, .lit (.int idx_arg)])
    (hshr_eq : i.shrArgs = [(0, ℓ_pl, F_in,
      .adtShr intListSpec (LLBC.toModelVal (.list .int) (x_hd :: xs_tl))
        (LLBC.toModelVal (.list .nat) (bi_hd :: ptrs_tl)))])
    {calleeEnv : PL.Iris.VarEnv}
    {b_xs b_idx b_cond b_len b_cur b_rem retBlock : PL.BlockId}
    (hxs : calleeEnv "xs" = some b_xs) (hidx : calleeEnv "idx" = some b_idx)
    (hcond : calleeEnv "cond" = some b_cond) (hlen_v : calleeEnv "len" = some b_len)
    (hcur : calleeEnv "cur" = some b_cur) (hrem : calleeEnv "rem" = some b_rem)
    (hret : calleeEnv "ret" = some retBlock) :
    ⊢@{IProp GF}
      (ℓ_pl ↦addr a) -∗
      (retBlock ↦sz 1) -∗
      (⟨retBlock, 0⟩ ↦slice [.bot]) -∗
      PL.Iris.ownBlocks
        [(b_xs, [.ptr a]), (b_idx, [.lit (.int idx_arg)]),
         (b_cond, [.bot]), (b_len, [.bot]), (b_cur, [.bot]), (b_rem, [.bot])] -∗
      (a ↦slice{.own q}
        [listHeadCell (bi_hd :: ptrs_tl), .lit (.int ((x_hd :: xs_tl).length : Int))]) -∗
      listNodes q (x_hd :: xs_tl) (bi_hd :: ptrs_tl) -∗
      ((ℓ_pl ↦shr[γt]{q}
        (.adtShr intListSpec (LLBC.toModelVal (.list .int) (x_hd :: xs_tl))
          (LLBC.toModelVal (.list .nat) (bi_hd :: ptrs_tl)))) -∗
        shrLoanTokFrac γt ℓ_pl F_in.toShrFrac
          (.adtShr intListSpec (LLBC.toModelVal (.list .int) (x_hd :: xs_tl))
            (LLBC.toModelVal (.list .nat) (bi_hd :: ptrs_tl)))) -∗
      (|={E}=> i.Ψ_itree (.inl (.lit (.int ((x_hd :: xs_tl)[idx_arg.toNat]'hlt_nat)), []))) -∗
      WP (PL.Iris.Expr.callWrap [b_xs, b_idx, b_cond, b_len, b_cur, b_rem] retBlock 1
          (PL.Iris.toRuntimeStmt calleeEnv listIndexBodyPL)) @ st ; E {{ funSpecPost γt E i }} := by
  iintro #Haddr Hret_sz Hret_sl Hown Ha_sl Hnodes Hrem Hwp
  have hlt : idx_arg < ((x_hd :: xs_tl).length : Int) := by omega
  have hplen_full : (bi_hd :: ptrs_tl).length = (x_hd :: xs_tl).length := by simp [hplen]
  irevert Ha_sl; dsimp only [listHeadCell]; iintro Ha_sl
  iapply _root_.Iris.wp_fupd
  iapply (wp_listIndexBody_ok (q := q) hnonneg hplen hlt hxs hidx hcond hlen_v hcur hrem hret)
    $$ Hret_sz Hret_sl Hown Ha_sl Hnodes
  iintro Ha_back Hnodes
  ihave Ha_back' : a ↦slice{.own q}
      [listHeadCell (bi_hd :: ptrs_tl), .lit (.int ((x_hd :: xs_tl).length : Int))]
      $$ [Ha_back]
  · dsimp only [listHeadCell]; iexact Ha_back
  icases (listNodes_zipper q idx_arg.toNat (x_hd :: xs_tl) (bi_hd :: ptrs_tl)
      hplen_full hlt_nat) $$ Hnodes with ⟨Hk, Hclose⟩
  have hidx_lt : idx_arg.toNat < (bi_hd :: ptrs_tl).length := by
    rw [hplen_full]; exact hlt_nat
  imod (LLBC.Iris.loanAddrTok_alloc ⟨(bi_hd :: ptrs_tl)[idx_arg.toNat]'hidx_lt, 0⟩)
    with ⟨%ℓ_ret, #Haddr_ret⟩
  imodintro
  let x_res := (x_hd :: xs_tl)[idx_arg.toNat]'hlt_nat
  ihave Hshr_ret : rawShrTokBag γt [(ℓ_ret, (PosFrac.const q).toShrFrac, .lit (.int x_res))]
      $$ [Hk]
  · dsimp only [rawShrTokBag, rawShrTok]
    isplitr []
    · iexists ⟨(bi_hd :: ptrs_tl)[idx_arg.toNat]'hidx_lt, 0⟩
      isplitl [Hk]
      · rw [PosFrac.const_toShrFrac]
        iapply (shrLoanTokFrac_const_equiv γt ℓ_ret q (.lit (.int x_res))).mpr
        unfold LLBC.Iris.shrLoanTok
        iexists ⟨(bi_hd :: ptrs_tl)[idx_arg.toNat]'hidx_lt, 0⟩
        isplitl []; · iexact Haddr_ret
        rw [LLBC.Iris.shrValCells.eq_def]; dsimp only [PL.compileLit]
        iexact Hk
      · iexact Haddr_ret
    · ipureintro; trivial
  have hno_mut : i.fd.hasNonStaticMutSignature = Bool.false := by
    rw [hfd]; decide
  have hno_proj : i.fd.hasProjSig = Bool.false := by
    rw [hfd]
    simp [listIndexSig, LLBC.FunSig.toSymbolicStub, LLBCSharp.FunDecl.hasProjSig,
      LLBCSharp.toSymbolicTy, LLBCSharp.Ty.hasProjTy, LLBCSharp.Ty.hasBorrows,
      intListSpec, LLBC.AdtSpec.hasBorrows, LLBC.TyList.hasBorrows]
  unfold LLBCSharp.IrisWP.funSpecPost
  simp only [hno_mut, hno_proj, Bool.false_eq_true, ↓reduceIte]
  rw [hfd]
  dsimp only [listIndexSig, LLBC.FunSig.toSymbolicStub, LLBCSharp.toSymbolicTy, List.length]
  iexists (.borrowShr ℓ_ret), (.lit (.int x_res)), [], [(0, ℓ_ret, PosFrac.const q, .lit (.int x_res))]
  isplitl []
  · ipureintro
    refine ⟨rfl, rfl, rfl, rfl, TyMatchesLLBC.shr rfl, rfl, ?_⟩
    exact ShrTokMatch.cons_noNested rfl ⟨rfl, rfl, ShrPlainValTy.int _, rfl⟩ ShrTokMatch.nil
  isplitl []
  · unfold LLBC.Iris.ownVal
    dsimp only [LLBC.Iris.HasValConcretizes, LLBC.Iris.ownValCellsNoAddr]
    isplit
    · iexists ⟨(bi_hd :: ptrs_tl)[idx_arg.toNat]'hidx_lt, 0⟩; iframe Haddr_ret; ipureintro; rfl
    · ipureintro; trivial
  iframe Hwp
  isplitl [Hshr_ret]
  · dsimp only [List.map]; iexact Hshr_ret
  · dsimp only [List.zip, List.zipWith_cons_cons, List.zipWith_nil_left, List.map]
    iapply BI.BigSepL.bigSepL_singleton.mpr
    simp_abs_interp
    rw [PosFrac.const_toShrFrac]
    iapply (listIndexBack_concreteAbsInterpG hadt hlt_nat hplen_full)
      $$ Haddr Haddr_ret Hrem Ha_back' Hclose

theorem listIndex_externFnBodySound {hlc : HasLC} {st : Stuckness}
    {GF : BundledGFunctors} [instBase : LLBC.Iris.LLBCBaseGS hlc GF]
    {lp : LinkedProg EmptyE}
    (hadt : lp.adtEnv (hlc := hlc) (GF := GF) = intListAdtEnv)
    (hfind : lp.fnEnv "list_index" = some listIndexExtern.fSem) :
    ExternFnBodySound st (fun _ => MagicSpecs.empty (hlc := hlc) (GF := GF)) lp listIndexExtern := by
  refine externFnBodySound_binary_shr_plain' (hlc := hlc) (st := st) (GF := GF)
    (MSpecs := fun _ => MagicSpecs.empty) (ef := listIndexExtern) (fLean := listIndexFn) hfind (hbody := ?_)
    (hnb₀ := by simp [LLBCSharp.toSymbolicTy, LLBCSharp.Ty.hasBorrows, intListSpec,
      LLBC.AdtSpec.regionArgs, LLBC.AdtSpec.typeArgs, LLBC.TyList.hasBorrows])
  intro instGS γt E hsub i hi_fn hi_fd xs_arg idx_arg ℓ_pl F_in q v_in a vs_idx v_idx
    hi_pls hi_ll hi_hvs hi_shr hp_in hsz_in hp_idx calleeEnv b_xs b_idx localBlocks' retBlock hlb hlu
  letI := instGS
  letI : HasMagicSpecs GF EmptyE := { mspecs := MagicSpecs.empty }
  change List Int at xs_arg
  change Int at idx_arg
  rcases localBlocks' with _ | ⟨b_cond, _ | ⟨b_len, _ | ⟨b_cur, _ | ⟨b_rem, _ | _⟩⟩⟩⟩ <;> try cases hlb
  unpack_callee_frame
  cases hp_idx
  iintro _ _ #Haddr Hshr_cells Hrem Hown_idx Hwp Hret_sz Hret_sl Hbxs_sz Hbxs_sl Hbidx_sz Hbidx_sl Hlocs
  icases ownVal_lit_elim γt (.int idx_arg) vs_idx $$ Hown_idx with %hvs_idx
  subst hvs_idx
  ihave Hown : PL.Iris.ownBlocks
      [(b_xs, [.ptr a]), (b_idx, [.lit (.int idx_arg)]),
       (b_cond, [.bot]), (b_len, [.bot]), (b_cur, [.bot]), (b_rem, [.bot])] $$
      [Hbxs_sz Hbxs_sl Hbidx_sz Hbidx_sl Hlocs]
  · simp only [PL.Iris.ownBlocks_cons, PL.compileLit]
    iframe Hbxs_sz Hbxs_sl Hbidx_sz Hbidx_sl Hlocs
  have hfd_stub : i.fd = listIndexSig.toSymbolicStub := by rw [hi_fd]
  have hv_eq : i.arg_llbcs = [.borrowShr ℓ_pl, .lit (.int idx_arg)] := by rw [hi_ll]
  have hno_mut_i : i.fd.hasMutSignature = Bool.false := by
    rw [hi_fd]
    simp [listIndexSig, LLBC.FunSig.toSymbolicStub, LLBCSharp.FunDecl.hasMutSignature,
      LLBCSharp.toSymbolicTy, LLBCSharp.Ty.hasMutBorrows, intListSpec,
      LLBC.AdtSpec.regionArgs, LLBC.AdtSpec.regionBackModels, LLBC.AdtSpec.typeArgs,
      LLBC.TyList.hasMutBorrowsIn]
  have hno_proj_i : i.fd.hasProjSig = Bool.false := by
    rw [hi_fd]
    simp [listIndexSig, LLBC.FunSig.toSymbolicStub, LLBCSharp.FunDecl.hasProjSig,
      LLBCSharp.toSymbolicTy, LLBCSharp.Ty.hasProjTy, LLBCSharp.Ty.hasBorrows,
      intListSpec, LLBC.AdtSpec.hasBorrows, LLBC.TyList.hasBorrows]
  have hfail : (listIndexExtern.fnLeanFailPost i.Φ_fail i.Ψ_itree).onUnwind = i.Ψ_itree (.inr []) := rfl
  iapply LLBC.Iris.lwp_of_wp
  by_cases hneg : idx_arg < 0
  · irevert Hwp; dsimp only [listIndexFn]; erw [cast_eq]; simp only [hneg, ↓reduceIte]; erw [wpWithFail_unwind, hfail]; iintro Hwp
    iapply (wp_listIndexBody_neg hneg h_idx h_cond) $$ Hret_sz Hret_sl Hown
    iintro !>
    ihave Htok : shrLoanTokFrac γt ℓ_pl F_in.toShrFrac v_in $$ [Hrem Hshr_cells]
    · iapply Hrem; unfold LLBC.Iris.shrLoanTok; iexists a; iframe Haddr Hshr_cells
    iapply (extern_post_panic_shr_0 (ρ := 0) (by rw [hi_fd]; rfl) hno_mut_i hno_proj_i) $$ Hwp
    simp only [hi_fd, hv_eq, hi_shr, listIndexSig, LLBC.FunSig.toSymbolicStub,
      LLBCSharp.toSymbolicTy, LLBCSharp.IrisWP.llbcLoansAt, LLBCSharp.IrisWP.shrTokAt,
      List.map, List.zip, List.zipWith_cons_cons, List.zipWith_nil_left, List.flatMap, List.flatten,
      List.filter, beq_self_eq_true, Bool.not_false, List.append]
    iapply (concreteAbsInterpG_shr_keep γt E ℓ_pl a F_in v_in) $$ Haddr Htok
  · have hnonneg : 0 ≤ idx_arg := by omega
    icases (shrValCells_intList_elim hadt hp_in) $$ Hshr_cells
      with ⟨%ptrs, ⟨%hv_in_eq, %hplen⟩, Ha_sl, Hnodes⟩
    subst hv_in_eq
    by_cases hoob : (xs_arg.length : Int) ≤ idx_arg
    · have hnone : xs_arg[idx_arg.toNat]? = none := List.getElem?_eq_none (by omega)
      irevert Hwp; dsimp only [listIndexFn]; erw [cast_eq]; simp only [hneg, ↓reduceIte, hnone]; erw [wpWithFail_unwind, hfail]; iintro Hwp
      iapply (wp_listIndexBody_oob (q := q) (len_xs := xs_arg.length) hnonneg hoob h_xs h_idx h_cond h_len)
        $$ Hret_sz Hret_sl Hown Ha_sl
      iintro !> Ha_sl
      ihave Htok : shrLoanTokFrac γt ℓ_pl F_in.toShrFrac
          (.adtShr intListSpec (LLBC.toModelVal (.list .int) xs_arg) (LLBC.toModelVal (.list .nat) ptrs))
          $$ [Hrem Ha_sl Hnodes]
      · iapply Hrem; unfold LLBC.Iris.shrLoanTok; iexists a; iframe Haddr
        iapply (shrValCells_intList_intro hadt hplen) $$ Ha_sl Hnodes
      iapply (extern_post_panic_shr_0 (ρ := 0) (by rw [hi_fd]; rfl) hno_mut_i hno_proj_i) $$ Hwp
      simp only [hi_fd, hv_eq, hi_shr, listIndexSig, LLBC.FunSig.toSymbolicStub,
        LLBCSharp.toSymbolicTy, LLBCSharp.IrisWP.llbcLoansAt, LLBCSharp.IrisWP.shrTokAt,
        List.map, List.zip, List.zipWith_cons_cons, List.zipWith_nil_left, List.flatMap, List.flatten,
        List.filter, beq_self_eq_true, Bool.not_false, List.append]
      iapply (concreteAbsInterpG_shr_keep γt E ℓ_pl a F_in _) $$ Haddr Htok
    · have hlt_nat : idx_arg.toNat < xs_arg.length := by omega
      cases xs_arg with | nil => simp at hlt_nat | cons x_hd xs_tl =>
      cases ptrs with | nil => simp at hplen | cons bi_hd ptrs_tl =>
      have hplen' : ptrs_tl.length = xs_tl.length := by simpa using hplen
      have hsome : (x_hd :: xs_tl)[idx_arg.toNat]? = some ((x_hd :: xs_tl)[idx_arg.toNat]'hlt_nat) :=
        List.getElem?_eq_getElem hlt_nat
      irevert Hwp; dsimp only [listIndexFn]
      erw [cast_eq]; simp only [hneg, ↓reduceIte, hsome]
      erw [wpWithFail_ret, wrapReturnData_eq_of_noMut _ rfl]
      dsimp only [listIndexSig, LLBC.FunSig.toSymbolicStub, LLBCSharp.toSymbolicTy, LLBCSharp.toDataVal]
      iintro Hwp
      have hshr_eq' : i.shrArgs = [(0, ℓ_pl, F_in,
          .adtShr intListSpec (LLBC.toModelVal (.list .int) (x_hd :: xs_tl))
            (LLBC.toModelVal (.list .nat) (bi_hd :: ptrs_tl)))] := by rw [hi_shr]
      iapply (listIndex_externFnBodySound_ok hadt hfd_stub hnonneg hlt_nat hplen'
        hv_eq hshr_eq' h_xs h_idx h_cond h_len h_cur h_rem h_ret)
        $$ Haddr Hret_sz Hret_sl Hown Ha_sl Hnodes Hrem Hwp

private theorem listIndexMutBack_concreteAbsInterpG {hlc : HasLC} {E : CoPset}
    {GF : BundledGFunctors} [LLBC.Iris.LLBCGS hlc GF] [HasMagicSpecs GF EmptyE]
    (hadt : LLBC.Iris.LLBCGS.adtEnv (hlc := hlc) (GF := GF) = intListAdtEnv)
    {γt : LLBC.ThreadId} {ℓ_pl ℓ_ret : LLBC.Loan} {a : PL.Addr}
    {k : Nat} {xs : List Int} {ptrs : List PL.BlockId}
    (hk : k < xs.length) (hplen : ptrs.length = xs.length) :
    ⊢@{IProp GF}
      (ℓ_pl ↦addr a) -∗
      (ℓ_ret ↦addr ⟨ptrs[k]'(by omega), 0⟩) -∗
      (a ↦slice [listHeadCell ptrs, .lit (.int (xs.length : Int))]) -∗
      (∀ x', (⟨ptrs[k]'(by omega), 0⟩ ↦cell .lit (.int x')) -∗
        listNodes 1 (xs.set k x') ptrs) -∗
      ConcreteAbsInterpG (Eff := EmptyE) γt E
        [(ℓ_ret, LLBCSharp.Ty.int)]
        [(ℓ_pl, LLBCSharp.Ty.adt intListSpec)] [] []
        (LLBCSharp.wrapBackClosure [LLBCSharp.DataTy.int] [LLBCSharp.DataTy.adt "IntList" (.list .int)]
          (fun x' => .ret (xs.set k x')))
        Bool.true := by
  iintro #Haddr_pl #Haddr_ret Ha_sl Hclose
  have hpk : k < ptrs.length := by omega
  iapply (concreteAbsInterpG_mut_single_framed γt E
    iprop((a ↦slice [listHeadCell ptrs, .lit (.int (xs.length : Int))]) ∗
      (∀ x', (⟨ptrs[k]'hpk, 0⟩ ↦cell .lit (.int x')) -∗ listNodes 1 (xs.set k x') ptrs))
    ℓ_ret LLBCSharp.Ty.int ⟨ptrs[k]'hpk, 0⟩
    ℓ_pl (LLBCSharp.Ty.adt intListSpec) a _ fun hv_in v_in Φ_fail Ψ hown_in => by
      obtain ⟨x', rfl, rfl⟩ : ∃ x' : Int, v_in = .lit (.int x') ∧ hv_in = .lit (.int x') := by
        cases hown_in with | int x' => exact ⟨x', rfl, rfl⟩
      iintro ⟨Ha_sl, Hclose⟩ #Haddr_r #Haddr_p Hcells_r Hwp
      irevert Hcells_r; rw [LLBC.Iris.ownValCells.eq_def]; dsimp only [PL.compileLit]; iintro Hcell_x'
      ihave Hnodes' : listNodes 1 (xs.set k x') ptrs $$ [Hclose Hcell_x']
      · iapply Hclose $$ %x' Hcell_x'
      irevert Hwp
      dsimp only [wpMWithFail]
      rw [show [LLBCSharp.DataVal.lit (.int x')] = LLBCSharp.toDataTupleD [LLBCSharp.DataTy.int] x' from rfl,
        LLBCSharp.wrapBackClosure_toDataTupleD, ITree.bind_ret, wpWithFail_ret]
      dsimp only [LLBCSharp.toDataTupleD, LLBCSharp.toDataValD]
      iintro HΨ; imod HΨ; imodintro
      have hplen' : ptrs.length = (xs.set k x').length := by rw [List.length_set]; exact hplen
      iexists .adt "IntList" (LLBC.toModelVal (.list .int) (xs.set k x')),
        .adt intListSpec (LLBC.toModelVal (.list .int) (xs.set k x'))
          (LLBC.toModelVal (.list .nat) ptrs)
          [listHeadCell ptrs, .lit (.int ((xs.set k x').length : Int))]
      isplitl []; · ipureintro; exact OwnPlainValTy.adt (LLBC.toModelVal_hasTy _ _) rfl
      iframe HΨ
      iapply (ownValCells_intList_intro hadt hplen') $$ [Ha_sl] Hnodes'
      simp only [List.length_set]; iexact Ha_sl)
    $$ [Ha_sl Hclose] Haddr_ret Haddr_pl
  iframe Ha_sl Hclose

private theorem listIndexMut_externFnBodySound_ok {hlc : HasLC} {st : Stuckness} {E : CoPset}
    {GF : BundledGFunctors} [LLBC.Iris.LLBCGS hlc GF] [HasMagicSpecs GF EmptyE]
    {lp : LinkedProg EmptyE}
    (hadt : LLBC.Iris.LLBCGS.adtEnv (hlc := hlc) (GF := GF) = intListAdtEnv)
    {γt : LLBC.ThreadId}
    {i : FunSpecIdx (hlc := hlc) (GF := GF) (Eff := EmptyE) lp.toSymbolicProg}
    (hfd : i.fd = listIndexMutSig.toSymbolicStub)
    {ℓ_pl : LLBC.Loan} {v_in_llbc : LLBC.Val} {a : PL.Addr}
    {x_hd : Int} {xs_tl : List Int} {bi_hd : PL.BlockId} {ptrs_tl : List PL.BlockId}
    {idx_arg : Int} (hnonneg : 0 ≤ idx_arg) (hlt_nat : idx_arg.toNat < (x_hd :: xs_tl).length)
    (hplen : ptrs_tl.length = xs_tl.length)
    (hv_eq : i.arg_llbcs = [.borrowMut ℓ_pl v_in_llbc, .lit (.int idx_arg)])
    (hshr_nil : i.shrArgs = [])
    {calleeEnv : PL.Iris.VarEnv}
    {b_xs b_idx b_cond b_len b_cur b_rem retBlock : PL.BlockId}
    (hxs : calleeEnv "xs" = some b_xs) (hidx : calleeEnv "idx" = some b_idx)
    (hcond : calleeEnv "cond" = some b_cond) (hlen_v : calleeEnv "len" = some b_len)
    (hcur : calleeEnv "cur" = some b_cur) (hrem : calleeEnv "rem" = some b_rem)
    (hret : calleeEnv "ret" = some retBlock) :
    ⊢@{IProp GF}
      (ℓ_pl ↦addr a) -∗
      (retBlock ↦sz 1) -∗ (⟨retBlock, 0⟩ ↦slice [.bot]) -∗
      PL.Iris.ownBlocks
        [(b_xs, [.ptr a]), (b_idx, [.lit (.int idx_arg)]),
         (b_cond, [.bot]), (b_len, [.bot]), (b_cur, [.bot]), (b_rem, [.bot])] -∗
      (a ↦slice [listHeadCell (bi_hd :: ptrs_tl), .lit (.int ((x_hd :: xs_tl).length : Int))]) -∗
      listNodes 1 (x_hd :: xs_tl) (bi_hd :: ptrs_tl) -∗
      (|={E}=> i.Ψ_itree (.inl (.lit (.int ((x_hd :: xs_tl)[idx_arg.toNat]'hlt_nat)),
        [@LLBCSharp.wrapBackClosure EmptyE [LLBCSharp.DataTy.int] [LLBCSharp.DataTy.adt "IntList" (.list .int)]
          (fun x' => .ret ((x_hd :: xs_tl).set idx_arg.toNat x'))]))) -∗
      WP (PL.Iris.Expr.callWrap [b_xs, b_idx, b_cond, b_len, b_cur, b_rem] retBlock 1
          (PL.Iris.toRuntimeStmt calleeEnv listIndexBodyPL)) @ st ; E {{ funSpecPost γt E i }} := by
  iintro #Haddr Hret_sz Hret_sl Hown Ha_sl Hnodes Hwp
  have hlt : idx_arg < ((x_hd :: xs_tl).length : Int) := by omega
  have hplen_full : (bi_hd :: ptrs_tl).length = (x_hd :: xs_tl).length := by simp [hplen]
  irevert Ha_sl; dsimp only [listHeadCell]; iintro Ha_sl
  iapply _root_.Iris.wp_fupd
  iapply (wp_listIndexBody_ok (q := 1) hnonneg hplen hlt hxs hidx hcond hlen_v hcur hrem hret)
    $$ Hret_sz Hret_sl Hown Ha_sl Hnodes
  iintro Ha_back Hnodes
  ihave Ha_back' : a ↦slice [listHeadCell (bi_hd :: ptrs_tl), .lit (.int ((x_hd :: xs_tl).length : Int))]
      $$ [Ha_back]
  · dsimp only [listHeadCell]; iexact Ha_back
  icases (listNodes_zipper 1 idx_arg.toNat (x_hd :: xs_tl) (bi_hd :: ptrs_tl)
      hplen_full hlt_nat) $$ Hnodes with ⟨Hk, Hclose⟩
  have hidx_lt : idx_arg.toNat < (bi_hd :: ptrs_tl).length := by rw [hplen_full]; exact hlt_nat
  imod (LLBC.Iris.loanAddrTok_alloc ⟨(bi_hd :: ptrs_tl)[idx_arg.toNat]'hidx_lt, 0⟩)
    with ⟨%ℓ_ret, #Haddr_ret⟩
  imodintro
  let x_res := (x_hd :: xs_tl)[idx_arg.toNat]'hlt_nat
  iapply (extern_post_mut_0' (ρ := 0) (.borrowMut ℓ_ret (.lit (.int x_res))) (.lit (.int x_res))
      (LLBCSharp.wrapBackClosure [LLBCSharp.DataTy.int] [LLBCSharp.DataTy.adt "IntList" (.list .int)]
        (fun x' => .ret ((x_hd :: xs_tl).set idx_arg.toNat x')))
      (by rw [hfd]; exact .mut rfl (.int _))
      (hregs := by rw [hfd]; rfl)
      (hmut := by rw [hfd]; rfl)
      (hlen_vs := by rw [hfd]; rfl)
      (hlen_v := by rw [hfd]; rfl)
      (hshr_empty := by simp [hfd, listIndexMutSig, LLBC.FunSig.toSymbolicStub, LLBCSharp.toSymbolicTy,
        LLBCSharp.IrisWP.llbcShrLeaves])
      (hno_proj := by rw [hfd]; simp [listIndexMutSig, LLBC.FunSig.toSymbolicStub,
        LLBCSharp.FunDecl.hasProjSig, LLBCSharp.toSymbolicTy, LLBCSharp.Ty.hasProjTy,
        LLBCSharp.Ty.hasBorrows, intListSpec, LLBC.AdtSpec.hasBorrows, LLBC.TyList.hasBorrows]))
    $$ [Hk] Hwp [Ha_back' Hclose]
  · unfold LLBC.Iris.ownVal
    dsimp only [LLBC.Iris.HasValConcretizes, LLBC.Iris.ownValCellsNoAddr]
    isplit
    · iexists ⟨(bi_hd :: ptrs_tl)[idx_arg.toNat]'hidx_lt, 0⟩; iframe Haddr_ret; ipureintro; rfl
    · iexists ⟨(bi_hd :: ptrs_tl)[idx_arg.toNat]'hidx_lt, 0⟩
      iframe Haddr_ret
      rw [LLBC.Iris.ownValCells.eq_def]; dsimp only [PL.compileLit]; iexact Hk
  · simp only [hfd, hv_eq, hshr_nil, listIndexMutSig, LLBC.FunSig.toSymbolicStub,
      LLBCSharp.toSymbolicTy, LLBCSharp.IrisWP.llbcLoansAt, LLBCSharp.IrisWP.shrTokAt,
      List.map, List.zip, List.zipWith_cons_cons, List.zipWith_nil_left, List.flatMap, List.flatten,
      List.filter, beq_self_eq_true, Bool.not_false, ↓reduceIte, List.append]
    iapply (listIndexMutBack_concreteAbsInterpG hadt hlt_nat hplen_full)
      $$ Haddr Haddr_ret Ha_back' Hclose

private theorem listIndexMut_wrapReturnData (r : Int) (xs : List Int) (k : Nat) :
    LLBCSharp.wrapReturnData (E := EmptyE) listIndexMutSig.toSymbolicStub (r, fun x' => .ret (xs.set k x')) =
      (LLBCSharp.DataVal.lit (.int r),
        [@LLBCSharp.wrapBackClosure EmptyE [LLBCSharp.DataTy.int] [LLBCSharp.DataTy.adt "IntList" (.list .int)]
          (fun x' => .ret (xs.set k x'))]) := by
  unfold LLBCSharp.wrapReturnData
  split
  · dsimp only [LLBCSharp.toDataVal]; erw [cast_eq]; rfl
  · rename_i hneg; exact False.elim (hneg rfl)

private theorem wpWithFail_listIndexMut_panic {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] (ms : MagicSpecs GF EmptyE) (E : CoPset)
    (Φ_fail : FailPost GF) (Ψ : LLBCSharp.FnOutcome EmptyE → IProp GF)
    (hcast : (List Int × Int) =
      LLBCSharp.EraseTuple (listIndexMutExtern.sig.toSymbolicStub.params.map Prod.snd))
    (xs : List Int) (idx : Int)
    (hfn : listIndexMutFn (xs, idx) = .ret (.inr (fun _ => .ret xs))) :
    ⊢@{IProp GF}
      wpWithFail ms E Φ_fail
        ((listIndexMutFn : LLBCSharp.FnLeanPanic EmptyE listIndexMutSig.toSymbolicStub)
          (cast hcast (xs, idx)))
        (fun s => Sum.rec
          (fun res => Ψ (.inl (LLBCSharp.wrapReturnData listIndexMutSig.toSymbolicStub res)))
          (fun pbs => Ψ (.inr (LLBCSharp.wrapPanicReturnData listIndexMutSig.toSymbolicStub pbs))) s) -∗
      (|={E}=> Ψ (.inr [@LLBCSharp.wrapBackClosure EmptyE [] [LLBCSharp.DataTy.adt "IntList" (.list .int)]
        (fun _ => .ret xs)])) := by
  have ht : ((listIndexMutFn : LLBCSharp.FnLeanPanic EmptyE listIndexMutSig.toSymbolicStub)
      (cast hcast (xs, idx))) =
      .ret (.inr (show LLBCSharp.ErasePanicReturn EmptyE listIndexMutSig.toSymbolicStub from
        fun _ => .ret xs)) := by
    erw [cast_eq]; exact hfn
  rw [ht, wpWithFail_ret]
  dsimp only
  rw [LLBCSharp.wrapPanicReturnData_mut_raw listIndexMutSig.toSymbolicStub rfl _ (fun _ => .ret xs) HEq.rfl]
  exact BI.wand_intro BI.sep_elim_right

private theorem wpWithFail_listIndexMut_ok {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] (ms : MagicSpecs GF EmptyE) (E : CoPset)
    (Φ_fail : FailPost GF) (Ψ : LLBCSharp.FnOutcome EmptyE → IProp GF)
    (hcast : (List Int × Int) =
      LLBCSharp.EraseTuple (listIndexMutExtern.sig.toSymbolicStub.params.map Prod.snd))
    (r : Int) (xs : List Int) (idx : Int)
    (hfn : listIndexMutFn (xs, idx) = .ret (.inl (r, fun x' => .ret (xs.set idx.toNat x')))) :
    ⊢@{IProp GF}
      wpWithFail ms E Φ_fail
        ((listIndexMutFn : LLBCSharp.FnLeanPanic EmptyE listIndexMutSig.toSymbolicStub)
          (cast hcast (xs, idx)))
        (fun s => Sum.rec
          (fun res => Ψ (.inl (LLBCSharp.wrapReturnData listIndexMutSig.toSymbolicStub res)))
          (fun pbs => Ψ (.inr (LLBCSharp.wrapPanicReturnData listIndexMutSig.toSymbolicStub pbs))) s) -∗
      (|={E}=> Ψ (.inl (.lit (.int r),
        [@LLBCSharp.wrapBackClosure EmptyE [LLBCSharp.DataTy.int] [LLBCSharp.DataTy.adt "IntList" (.list .int)]
          (fun x' => .ret (xs.set idx.toNat x'))]))) := by
  have ht : ((listIndexMutFn : LLBCSharp.FnLeanPanic EmptyE listIndexMutSig.toSymbolicStub)
      (cast hcast (xs, idx))) =
      .ret (.inl (show LLBCSharp.EraseReturn EmptyE listIndexMutSig.toSymbolicStub from
        (r, fun x' => .ret (xs.set idx.toNat x')))) := by
    erw [cast_eq]; exact hfn
  rw [ht, wpWithFail_ret]
  dsimp only
  rw [listIndexMut_wrapReturnData]
  iintro H; iexact H

theorem listIndexMut_externFnBodySound {hlc : HasLC} {st : Stuckness}
    {GF : BundledGFunctors} [instBase : LLBC.Iris.LLBCBaseGS hlc GF]
    {lp : LinkedProg EmptyE}
    (hadt : lp.adtEnv (hlc := hlc) (GF := GF) = intListAdtEnv)
    (hfind : lp.fnEnv "list_index_mut" = some listIndexMutExtern.fSem) :
    ExternFnBodySound st (fun _ => MagicSpecs.empty (hlc := hlc) (GF := GF)) lp listIndexMutExtern := by
  refine externFnBodySound_of_fnLeanPanic_2 (hlc := hlc) (st := st) (GF := GF)
    (MSpecs := fun _ => MagicSpecs.empty) (ef := listIndexMutExtern) (fLean := listIndexMutFn)
    hfind rfl rfl rfl (hbody := ?_)
  intro instGS γt E hsub i hi_fn hi_fd xs_arg idx_arg vs_xs vs_idx v_xs_llbc v_idx
    hi_pls hi_ll hi_hvs htm_xs htm_idx hshr calleeEnv b_xs b_idx localBlocks' retBlock hlb hlu
  letI := instGS
  letI : HasMagicSpecs GF EmptyE := { mspecs := MagicSpecs.empty }
  change List Int at xs_arg
  change Int at idx_arg
  rcases localBlocks' with _ | ⟨b_cond, _ | ⟨b_len, _ | ⟨b_cur, _ | ⟨b_rem, _ | _⟩⟩⟩⟩ <;> try cases hlb
  unpack_callee_frame
  cases htm_xs with
  | plain hnb _ => cases hnb
  | mutProj hproj _ _ =>
    simp [LLBCSharp.toSymbolicTy, LLBCSharp.Ty.hasBorrows,
      intListSpec, LLBC.AdtSpec.hasBorrows, LLBC.TyList.hasBorrows] at hproj
  | «mut» _ hp_in =>
  rename_i ℓ_pl v_in_llbc _
  cases htm_idx with
  | plain _ hp_idx =>
  cases hp_idx
  have hi_shr : i.shrArgs = [] := by
    cases h : i.shrArgs with
    | nil => rfl
    | cons _ _ =>
      rw [h] at hshr
      simp [LLBCSharp.toSymbolicTy, LLBCSharp.IrisWP.llbcShrLeaves] at hshr
  iintro _ _ ⟨_, Hown_xs⟩ ⟨_, Hown_idx⟩ _ Hwp Hret_sz Hret_sl Hbxs_sz Hbxs_sl Hbidx_sz Hbidx_sl Hlocs
  icases ownVal_borrowMut_elim γt ℓ_pl v_in_llbc vs_xs $$ Hown_xs with ⟨%a, #Haddr, %hvs_xs, Hcells_xs⟩
  subst hvs_xs
  icases ownVal_lit_elim γt (.int idx_arg) vs_idx $$ Hown_idx with %hvs_idx
  subst hvs_idx
  ihave Hown : PL.Iris.ownBlocks
      [(b_xs, [.ptr a]), (b_idx, [.lit (.int idx_arg)]),
       (b_cond, [.bot]), (b_len, [.bot]), (b_cur, [.bot]), (b_rem, [.bot])] $$
      [Hbxs_sz Hbxs_sl Hbidx_sz Hbidx_sl Hlocs]
  · simp only [PL.Iris.ownBlocks_cons, PL.compileLit, List.length]
    iframe Hbxs_sz Hbxs_sl Hbidx_sz Hbidx_sl Hlocs
  have hfd_stub : i.fd = listIndexMutSig.toSymbolicStub := by rw [hi_fd]
  have hv_eq : i.arg_llbcs = [.borrowMut ℓ_pl v_in_llbc, .lit (.int idx_arg)] := by rw [hi_ll]
  have hno_proj_m : i.fd.hasProjSig = Bool.false := by
    rw [hi_fd]
    simp [listIndexMutSig, LLBC.FunSig.toSymbolicStub, LLBCSharp.FunDecl.hasProjSig,
      LLBCSharp.toSymbolicTy, LLBCSharp.Ty.hasProjTy, LLBCSharp.Ty.hasBorrows,
      intListSpec, LLBC.AdtSpec.hasBorrows, LLBC.TyList.hasBorrows]
  icases (ownValCells_intList_elim hadt hp_in) $$ Hcells_xs with ⟨%ptrs, %hplen, Ha_sl, Hnodes⟩
  iapply LLBC.Iris.lwp_of_wp
  by_cases hneg : idx_arg < 0
  · ihave Hwp : (|={E}=> i.Ψ_itree (.inr
        [@LLBCSharp.wrapBackClosure EmptyE [] [LLBCSharp.DataTy.adt "IntList" (.list .int)]
          (fun _ => .ret xs_arg)])) $$ [Hwp]
    · iapply (wpWithFail_listIndexMut_panic MagicSpecs.empty E i.Φ_fail i.Ψ_itree rfl xs_arg idx_arg
        (by simp [listIndexMutFn, hneg]))
      istop; exact BI.sep_elim_left
    iapply (wp_listIndexBody_neg hneg h_idx h_cond) $$ Hret_sz Hret_sl Hown
    iintro !>
    iapply (extern_post_panic_mut_0 (ρ := 0)
        (LLBCSharp.wrapBackClosure [] [LLBCSharp.DataTy.adt "IntList" (.list .int)] (fun _ => .ret xs_arg))
        (by rw [hi_fd]; rfl) (by rw [hi_fd]; rfl) hno_proj_m) $$ Hwp
    simp only [hi_fd, hv_eq, hi_shr, listIndexMutSig, LLBC.FunSig.toSymbolicStub,
      LLBCSharp.toSymbolicTy, LLBCSharp.IrisWP.llbcLoansAt, LLBCSharp.IrisWP.shrTokAt,
      List.map, List.zip, List.zipWith_cons_cons, List.zipWith_nil_left, List.flatMap, List.flatten,
      List.filter, beq_self_eq_true, Bool.not_false, ↓reduceIte, List.append]
    iapply (listPopFrontBack_concreteAbsInterpG hadt xs_arg ptrs hplen) $$ Haddr Ha_sl Hnodes
  · have hnonneg : 0 ≤ idx_arg := by omega
    by_cases hoob : (xs_arg.length : Int) ≤ idx_arg
    · have hnone : xs_arg[idx_arg.toNat]? = none := List.getElem?_eq_none (by omega)
      ihave Hwp : (|={E}=> i.Ψ_itree (.inr
          [@LLBCSharp.wrapBackClosure EmptyE [] [LLBCSharp.DataTy.adt "IntList" (.list .int)]
            (fun _ => .ret xs_arg)])) $$ [Hwp]
      · iapply (wpWithFail_listIndexMut_panic MagicSpecs.empty E i.Φ_fail i.Ψ_itree rfl xs_arg idx_arg
          (by simp [listIndexMutFn, hneg, hnone]))
        istop; exact BI.sep_elim_left
      iapply (wp_listIndexBody_oob (q := 1) (len_xs := xs_arg.length) hnonneg hoob h_xs h_idx h_cond h_len)
        $$ Hret_sz Hret_sl Hown Ha_sl
      iintro !> Ha_sl
      iapply (extern_post_panic_mut_0 (ρ := 0)
          (LLBCSharp.wrapBackClosure [] [LLBCSharp.DataTy.adt "IntList" (.list .int)] (fun _ => .ret xs_arg))
          (by rw [hi_fd]; rfl) (by rw [hi_fd]; rfl) hno_proj_m) $$ Hwp
      simp only [hi_fd, hv_eq, hi_shr, listIndexMutSig, LLBC.FunSig.toSymbolicStub,
        LLBCSharp.toSymbolicTy, LLBCSharp.IrisWP.llbcLoansAt, LLBCSharp.IrisWP.shrTokAt,
        List.map, List.zip, List.zipWith_cons_cons, List.zipWith_nil_left, List.flatMap, List.flatten,
        List.filter, beq_self_eq_true, Bool.not_false, ↓reduceIte, List.append]
      iapply (listPopFrontBack_concreteAbsInterpG hadt xs_arg ptrs hplen) $$ Haddr Ha_sl Hnodes
    · have hlt_nat : idx_arg.toNat < xs_arg.length := by omega
      cases xs_arg with | nil => simp at hlt_nat | cons x_hd xs_tl =>
      cases ptrs with | nil => simp at hplen | cons bi_hd ptrs_tl =>
      have hplen' : ptrs_tl.length = xs_tl.length := by simpa using hplen
      have hsome : (x_hd :: xs_tl)[idx_arg.toNat]? = some ((x_hd :: xs_tl)[idx_arg.toNat]'hlt_nat) :=
        List.getElem?_eq_getElem hlt_nat
      ihave Hwp : (|={E}=> i.Ψ_itree (.inl (.lit (.int ((x_hd :: xs_tl)[idx_arg.toNat]'hlt_nat)),
          [@LLBCSharp.wrapBackClosure EmptyE [LLBCSharp.DataTy.int] [LLBCSharp.DataTy.adt "IntList" (.list .int)]
            (fun x' => .ret ((x_hd :: xs_tl).set idx_arg.toNat x'))]))) $$ [Hwp]
      · iapply (wpWithFail_listIndexMut_ok MagicSpecs.empty E i.Φ_fail i.Ψ_itree rfl
          ((x_hd :: xs_tl)[idx_arg.toNat]'hlt_nat)
          (x_hd :: xs_tl) idx_arg (by simp [listIndexMutFn, hneg, hsome]))
        istop; exact BI.sep_elim_left
      iapply (listIndexMut_externFnBodySound_ok hadt hfd_stub hnonneg hlt_nat hplen'
        hv_eq hi_shr h_xs h_idx h_cond h_len h_cur h_rem h_ret)
        $$ Haddr Hret_sz Hret_sl Hown Ha_sl Hnodes Hwp

end Soundness

/-!
## 3. High-Level `ITree` Weakest Preconditions (`wp_sum_pop_all`, `wp_main`)

Functional `ITree.Iris.wpPure` specifications on the native compiled `ITree`s `sum_pop_all`
and `main` using `wp_loop_invariant` cleanly independent of `PL` pointers or `SemAdtEnv`.
-/

section HighLevelWPs

theorem wp_sum_pop_all {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF]
    (xs : List Int) :
    ⊢@{IProp GF} wpPure ⊤ (sum_pop_all xs)
      (fun res => iprop(⌜res.1 = xs.sum⌝ ∗
        wpPure ⊤ (res.2 ()) (fun xs' => iprop(⌜xs' = []⌝)))) := by
  dsimp only [sum_pop_all]
  wp_bind
  let I : (Int × List Int × Int × List Int) ×
      (List Int → ITree (BaseE ⊕ₑ EmptyE) (List Int)) → IProp GF :=
    fun a => iprop(⌜a.1.1 + a.1.2.1.sum = xs.sum⌝ ∗
      □ ∀ y, wpPure ⊤ (a.2 y) (fun z => iprop(⌜z = y⌝)))
  iapply (wp_loop_invariant (GF := GF) (MSpecs := MagicSpecs.empty) (M := ⊤) I _
    ((0, xs, 0, xs), fun y => ITree.ret y))
  · iintro !> %a ⟨%hsum, #Hback⟩
    wp_step_later
    dsimp only [listPopFrontFn]
    cases hxs : a.1.2.1 with
    | nil =>
      dsimp only
      wp_simp
      rw [wp_ret]
      imodintro
      wp_simp
      rw [wpPure_ret]
      imodintro
      isplitr
      · rw [hxs] at hsum
        have hsum0 : a.1.1 = xs.sum := by simpa using hsum
        ipureintro; exact hsum0
      · iapply Hback $$ %([])
    | cons h t =>
      dsimp only
      wp_simp
      rw [wp_ret]
      imodintro
      inext
      dsimp only [I]
      isplitl []
      · rw [hxs] at hsum
        ipureintro
        simp only [List.sum_cons] at hsum
        omega
      · iintro !> %y
        iapply Hback $$ %y
  · dsimp only [I]
    isplitl []
    · ipureintro; exact Int.zero_add _
    · iintro !> %y; wp_pures

theorem listIndexFn_neg (xs : List Int) (idx : Int) (hneg : idx < 0) :
    listIndexFn (xs, idx) = ITree.unwind := by
  simp only [listIndexFn, hneg, ↓reduceIte]

theorem listIndexFn_oob (xs : List Int) (idx : Int) (hoob : (xs.length : Int) ≤ idx) :
    listIndexFn (xs, idx) = ITree.unwind := by
  by_cases hneg : idx < 0
  · simp only [listIndexFn, hneg, ↓reduceIte]
  · have hnone : xs[idx.toNat]? = none := List.getElem?_eq_none (by omega)
    simp only [listIndexFn, hneg, ↓reduceIte, hnone]

theorem listIndexFn_neg_one (xs : List Int) : listIndexFn (xs, -1) = ITree.unwind :=
  listIndexFn_neg xs (-1) (by omega)

theorem listIndexFn_len (xs : List Int) : listIndexFn (xs, xs.length) = ITree.unwind :=
  listIndexFn_oob xs xs.length (by omega)

theorem listIndexMutFn_neg (xs : List Int) (idx : Int) (hneg : idx < 0) :
    listIndexMutFn (xs, idx) = .ret (.inr (fun _ => .ret xs)) := by
  simp only [listIndexMutFn, hneg, ↓reduceIte]

theorem listIndexMutFn_oob (xs : List Int) (idx : Int) (hoob : (xs.length : Int) ≤ idx) :
    listIndexMutFn (xs, idx) = .ret (.inr (fun _ => .ret xs)) := by
  by_cases hneg : idx < 0
  · simp only [listIndexMutFn, hneg, ↓reduceIte]
  · have hnone : xs[idx.toNat]? = none := List.getElem?_eq_none (by omega)
    simp only [listIndexMutFn, hneg, ↓reduceIte, hnone]

theorem listIndexMutFn_neg_one (xs : List Int) :
    listIndexMutFn (xs, -1) = .ret (.inr (fun _ => .ret xs)) :=
  listIndexMutFn_neg xs (-1) (by omega)

theorem listIndexMutFn_len (xs : List Int) :
    listIndexMutFn (xs, xs.length) = .ret (.inr (fun _ => .ret xs)) :=
  listIndexMutFn_oob xs xs.length (by omega)

theorem wp_bump_at {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF]
    (xs : List Int) (idx delta : Int) (hnonneg : 0 ≤ idx) (hk : idx.toNat < xs.length) :
    ⊢@{IProp GF} wpPure ⊤ (bump_at (xs, idx, delta))
      (fun out => iprop(∃ res, ⌜out = .inl res ∧ res.1 = ()⌝ ∗
        wpPure ⊤ (res.2 ()) (fun xs' => iprop(⌜xs' = xs.set idx.toNat (xs[idx.toNat]'hk + delta)⌝)))) := by
  dsimp only [bump_at, listIndexMutFn]
  have hnotneg : ¬(idx < 0) := by omega
  have hsome : xs[idx.toNat]? = some (xs[idx.toNat]'hk) := List.getElem?_eq_getElem hk
  simp only [hnotneg, hsome, ↓reduceIte]
  itree_steps
  iexists _
  isplitl []
  · ipureintro; exact ⟨rfl, trivial⟩
  · itree_steps

theorem wp_main {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF] :
    ⊢@{IProp GF} wpPure ⊤ (main ()) (fun r => iprop(⌜r = ()⌝)) := by
  dsimp only [main, listNilFn, listConsFn, listIndexFn]
  wp_simp
  simp only [show ¬((0 : Int) < 0) from by omega, show ¬((2 : Int) < 0) from by omega, ↓reduceIte]
  rw [show ([10, 20, 12] : List Int)[(0 : Int).toNat]? = some 10 from rfl,
      show ([10, 20, 12] : List Int)[(2 : Int).toNat]? = some 12 from rfl]
  wp_simp
  simp only [show (10 : Int) + 12 = 22 from rfl, ↓reduceIte]
  repeat wp_step_later
  wp_bind
  have hnn1 : (0 : Int) ≤ 1 := by omega
  have hk1 : (1 : Int).toNat < ([10, 20, 12] : List Int).length := by decide
  iapply (wpWith_wand (Φ₁ := fun out => iprop(∃ res, ⌜out = .inl res ∧ res.1 = ()⌝ ∗
      wpPure ⊤ (res.2 ()) (fun xs' =>
        iprop(⌜xs' = ([10, 20, 12] : List Int).set (1 : Int).toNat
          (([10, 20, 12] : List Int)[(1 : Int).toNat]'hk1 + 100)⌝)))))
  · iintro %out ⟨%res, ⟨%hout, _⟩, Hback⟩
    subst hout
    dsimp only
    wp_bind
    iapply wpWith_wand $$ [] Hback
    iintro %xs' %hxs'
    have hxs_eq : xs' = [10, 120, 12] := by
      rw [hxs']
      simp only [show (1 : Int).toNat = 1 from rfl]
      rw [show ([10, 20, 12] : List Int)[1]'hk1 = 20 from rfl]
      rfl
    subst hxs_eq
    dsimp only [listIndexFn, listLenFn]
    simp only [show ¬((1 : Int) < 0) from by omega, ↓reduceIte]
    rw [show ([10, 120, 12] : List Int)[(1 : Int).toNat]? = some 120 from rfl]
    wp_simp
    simp only [↓reduceIte]
    repeat wp_step_later
    wp_bind
    iapply (wpWith_wand (Φ₁ := fun res2 => iprop(⌜res2.1 = ([10, 120, 12] : List Int).sum⌝ ∗
        wpPure ⊤ (res2.2 ()) (fun xs'' => iprop(⌜xs'' = []⌝)))))
    · iintro %res2 ⟨%hsum, Hback2⟩
      have h142 : res2.1 = 142 := hsum.trans (by decide)
      simp only [h142, ↓reduceIte]
      wp_bind
      iapply wpWith_wand $$ [] Hback2
      iintro %xs'' %hxs''; subst hxs''
      simp only [show (([] : List Int).length : Int) = 0 from rfl, ↓reduceIte]
      wp_step_later
      wp_pures
    · iapply (wp_sum_pop_all [10, 120, 12])
  · iapply (wp_bump_at [10, 20, 12] 1 100 hnn1 hk1)

end HighLevelWPs

/-!
## 4. Connecting to Adequacy
-/

section Adequacy

theorem sumPopAll_borrowChecksSem :
    LLBCSharp.BorrowChecksSem linkedProg.toSymbolicProg linkedProg.fnEnv
      (LLBCSharp.toSymbolicFunDecl sumPopAllDecl)
      (LLBCSharp.wrapFnToSem (LLBCSharp.toSymbolicFunDecl sumPopAllDecl) sum_pop_all) := by
  prove_borrow_checks sum_pop_all_borrow_checks

theorem bumpAt_borrowChecksSem :
    LLBCSharp.BorrowChecksSem linkedProg.toSymbolicProg linkedProg.fnEnv
      (LLBCSharp.toSymbolicFunDecl bumpAtDecl)
      (LLBCSharp.wrapFnToSemPanic (LLBCSharp.toSymbolicFunDecl bumpAtDecl) bump_at) := by
  refine (bump_at_borrow_checks.congr_fnEnv_called ?_).to_borrowChecksSem
  intro fn hmem
  have hc : (LLBCSharp.toSymbolicFunDecl bumpAtDecl).body.calledFuns = ["list_index_mut"] := by decide
  rw [hc] at hmem
  have := List.mem_singleton.mp hmem; subst this; rfl

theorem main_borrowChecksSem :
    LLBCSharp.BorrowChecksSem linkedProg.toSymbolicProg linkedProg.fnEnv
      (LLBCSharp.toSymbolicFunDecl mainDecl)
      (LLBCSharp.wrapFnToSem (LLBCSharp.toSymbolicFunDecl mainDecl) main) := by
  prove_borrow_checks main_borrow_checks

theorem safe_borrowChecksSem :
    ∀ fd ∈ linkedProg.safeFuns, ∃ f_sem, linkedProg.fnEnv fd.name = some f_sem ∧
      LLBCSharp.BorrowChecksSem linkedProg.toSymbolicProg linkedProg.fnEnv
        (LLBCSharp.toSymbolicFunDecl fd) f_sem := by
  intro fd hmem
  simp only [linkedProg, safeFuns, List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with rfl | rfl | rfl
  · exact ⟨_, rfl, sumPopAll_borrowChecksSem⟩
  · exact ⟨_, rfl, bumpAt_borrowChecksSem⟩
  · exact ⟨_, rfl, main_borrowChecksSem⟩

/-- Iris `.NotStuck` adequacy for `main`: combines `#compile_llbc` `BorrowChecksSem` functions,
    `ExternFnBodySound` proofs, and `wp_main` via `pl_adequate_unit_of_linked_pure_itree_wp`. -/
theorem main_adequate :
    _root_.Iris.ProgramLogic.adequate .NotStuck
      (PL.Iris.Expr.call "main" [])
      (initPLProgRtState linkedProg.toPLProg)
      (fun v _ => v = .val [.lit .unit]) := by
  refine pl_adequate_unit_of_linked_pure_itree_wp
    (lp := linkedProg) (sig := mainDecl.sig)
    (by decide)
    (fun ef hef => by
      simp only [linkedProg, externFuns, List.mem_cons, List.not_mem_nil, _root_.or_false] at hef
      rcases hef with rfl | rfl | rfl | rfl | rfl | rfl
      · exact listNil_wellFormed
      · exact listCons_wellFormed
      · exact listLen_wellFormed
      · exact listPopFront_wellFormed
      · exact listIndex_wellFormed
      · exact listIndexMut_wellFormed)
    safe_borrowChecksSem
    (fun [_] ef hef => by
      simp only [linkedProg, externFuns, List.mem_cons, List.not_mem_nil, _root_.or_false] at hef
      rcases hef with rfl | rfl | rfl | rfl | rfl | rfl
      · exact listNil_externFnBodySound rfl rfl
      · exact listCons_externFnBodySound rfl rfl
      · exact listLen_externFnBodySound rfl rfl
      · exact listPopFront_externFnBodySound rfl rfl
      · exact listIndex_externFnBodySound rfl rfl
      · exact listIndexMut_externFnBodySound rfl rfl)
    rfl rfl rfl main
    (f_sem := LLBCSharp.wrapFnToSem (LLBCSharp.toSymbolicFunDecl mainDecl) main)
    rfl
    (wrapFnToSem_nil_unit_eq rfl rfl rfl HEq.rfl)
    (fun [_] => wp_main)

end Adequacy

private def externSigToStr (sig : LLBC.FunSig) : String :=
  let regionsStr :=
    if sig.regions.isEmpty then ""
    else s!"<{String.intercalate ", " (sig.regions.map fun ρ => s!"'{ρ}")}>"
  let paramsStr := String.intercalate ", " (sig.params.map fun (x, τ) => s!"{x} : {τ}")
  s!"extern fn {sig.name}{regionsStr}({paramsStr}) -> {sig.retTy};"

def example_unsafe_extern_int_list : IO Unit := do
  IO.println "=== unsafe_extern_int_list ==="
  let externStr := String.intercalate "\n" (linkedProg.externFuns.map fun ef => externSigToStr ef.sig)
  IO.println s!"LLBC:\n{externStr}\n\n{Prog.toStr safeFuns}\n"
  IO.println s!"Linked PL:\n{PL.Prog.toStr linkedProg.toPLProg}\n"

end LeanDev.LLBC.UnsafeExternIntList
