import LeanDev.LinkedProg
import LeanDev.Elab.CompileLLBC
import LeanDev.Examples.Utils
import LeanDev.UnsafeAutomation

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

def listLenFn : List Int → ITree (BaseE ⊕ₑ EmptyE) Int :=
  fun xs => .ret (xs.length : Int)

def listPopFrontFn : List Int →
    ITree (BaseE ⊕ₑ EmptyE) ((Unit ⊕ Int) × (Unit → ITree (BaseE ⊕ₑ EmptyE) (List Int))) :=
  fun xs => match xs with
    | []     => .ret (.inl (), fun _ => .ret [])
    | h :: t => .ret (.inr h,  fun _ => .ret t)

def listIndexFn : List Int × Int → ITree (BaseE ⊕ₑ EmptyE) Int :=
  fun (xs, idx) =>
    if idx < 0 then ITree.panic
    else match xs[idx.toNat]? with
      | some x => .ret x
      | none => ITree.panic

def listIndexMutFn : List Int × Int →
    ITree (BaseE ⊕ₑ EmptyE) (Int × (Int → ITree (BaseE ⊕ₑ EmptyE) (List Int))) :=
  fun (xs, idx) =>
    if idx < 0 then ITree.panic
    else
      let i := idx.toNat
      match xs[i]? with
      | some x => .ret (x, fun x' => .ret (xs.set i x'))
      | none => ITree.panic

def listNilExtern : ExternFun EmptyE := ExternFun.ofFnLean listNilSig listNilPLDecl listNilFn
def listConsExtern : ExternFun EmptyE := ExternFun.ofFnLean listConsSig listConsPLDecl listConsFn
def listLenExtern : ExternFun EmptyE := ExternFun.ofFnLean listLenSig listLenPLDecl listLenFn
def listPopFrontExtern : ExternFun EmptyE := ExternFun.ofFnLean listPopFrontSig listPopFrontPLDecl listPopFrontFn
def listIndexExtern : ExternFun EmptyE := ExternFun.ofFnLean listIndexSig listIndexPLDecl listIndexFn
def listIndexMutExtern : ExternFun EmptyE := ExternFun.ofFnLean listIndexMutSig listIndexMutPLDecl listIndexMutFn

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
    [ ("list_index_mut", LLBCSharp.wrapFnToSem listIndexMutSig.toSymbolicStub listIndexMutFn) ]
    fun _ => none)
  symProg (LLBCSharp.toSymbolicFunDecl bumpAtDecl)

#compile_llbc (eff := EmptyE)
  (fnEnv := LLBCSharp.buildFnEnv
    [ ("sum_pop_all", LLBCSharp.wrapFnToSem (LLBCSharp.toSymbolicFunDecl sumPopAllDecl) sum_pop_all),
      ("bump_at", LLBCSharp.wrapFnToSem (LLBCSharp.toSymbolicFunDecl bumpAtDecl) bump_at),
      ("list_nil", LLBCSharp.wrapFnToSem listNilSig.toSymbolicStub listNilFn),
      ("list_cons", LLBCSharp.wrapFnToSem listConsSig.toSymbolicStub listConsFn),
      ("list_len", LLBCSharp.wrapFnToSem listLenSig.toSymbolicStub listLenFn),
      ("list_pop_front", LLBCSharp.wrapFnToSem listPopFrontSig.toSymbolicStub listPopFrontFn),
      ("list_index", LLBCSharp.wrapFnToSem listIndexSig.toSymbolicStub listIndexFn),
      ("list_index_mut", LLBCSharp.wrapFnToSem listIndexMutSig.toSymbolicStub listIndexMutFn) ]
    fun _ => none)
  symProg (LLBCSharp.toSymbolicFunDecl mainDecl)

def safeFnEnv : LLBCSharp.FnEnv EmptyE :=
  LLBCSharp.buildFnEnv
    [ ("sum_pop_all", LLBCSharp.wrapFnToSem (LLBCSharp.toSymbolicFunDecl sumPopAllDecl) sum_pop_all),
      ("bump_at", LLBCSharp.wrapFnToSem (LLBCSharp.toSymbolicFunDecl bumpAtDecl) bump_at),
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

theorem listNil_wellFormed : listNilExtern.WellFormed := ⟨⟨rfl, rfl, rfl, by decide⟩, by decide⟩
theorem listCons_wellFormed : listConsExtern.WellFormed := ⟨⟨rfl, rfl, rfl, by decide⟩, by decide⟩
theorem listLen_wellFormed : listLenExtern.WellFormed := ⟨⟨rfl, rfl, rfl, by decide⟩, by decide⟩
theorem listPopFront_wellFormed : listPopFrontExtern.WellFormed := ⟨⟨rfl, rfl, rfl, by decide⟩, by decide⟩
theorem listIndex_wellFormed : listIndexExtern.WellFormed := ⟨⟨rfl, rfl, rfl, by decide⟩, by decide⟩
theorem listIndexMut_wellFormed : listIndexMutExtern.WellFormed := ⟨⟨rfl, rfl, rfl, by decide⟩, by decide⟩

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
  dsimp only [listNilPLDecl]
  pl_steps
  simp only [List.cons_append, List.nil_append]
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

private theorem fupd_inv_cast {hlc : HasLC} {GF : BundledGFunctors} {E : CoPset}
    (inv1 inv2 : _root_.Iris.InvGS_gen hlc GF) (h : inv1 = inv2) (P : IProp GF) :
    (@_root_.Iris.FUpd.fupd _ (@_root_.Iris.uPred_fupd_instance GF hlc inv1) E E P) ⊢
    (@_root_.Iris.FUpd.fupd _ (@_root_.Iris.uPred_fupd_instance GF hlc inv2) E E P) := by
  subst h; iintro H; iexact H

private theorem addr_base_cast {hlc : HasLC} {GF : BundledGFunctors}
    (b1 b2 : LLBC.Iris.LLBCBaseGpreS hlc GF) (h : b1 = b2) (ℓ : LLBC.Loan) (a : PL.Addr) :
    (@LLBC.Iris.loanAddrTok hlc GF b1 ℓ a) ⊢ (@LLBC.Iris.loanAddrTok hlc GF b2 ℓ a) := by
  subst h; iintro H; iexact H

theorem listNil_externFnBodySound {hlc : HasLC} {st : Stuckness}
    {GF : BundledGFunctors} [instBase : LLBC.Iris.LLBCBaseGS hlc GF]
    {lp : LinkedProg EmptyE}
    (hadt : lp.adtEnv (hlc := hlc) (GF := GF) = intListAdtEnv)
    (hfind : lp.fnEnv "list_nil" = some listNilExtern.fSem) :
    ExternFnBodySound st (fun _ => MagicSpecs.empty (hlc := hlc) (GF := GF)) lp listNilExtern := by
  refine externFnBodySound_nullary (hlc := hlc) (st := st) (GF := GF)
    (MSpecs := fun _ => MagicSpecs.empty) (ef := listNilExtern) (fLean := listNilFn) hfind (hbody := ?_)
  intro instGS γt E hsub i hi_fn hi_fd hi_pls hi_ll hi_hvs hi_shr calleeEnv localBlocks' retBlock hlb hlu
  letI := instGS
  let instPLGS : PL.Iris.PLGS hlc GF := instGS.toLLBCBaseGS.toPLGS
  let instInv : _root_.Iris.InvGS_gen hlc GF := instGS.toLLBCBaseGS.toPLGS.invGS
  letI : HasMagicSpecs GF EmptyE := { mspecs := @MagicSpecs.empty hlc GF instBase.toPLGS.invGS EmptyE }
  have hpl_eq : instPLGS = instBase.toPLGS := rfl
  have hinv_eq : instInv = instBase.toPLGS.invGS := rfl
  rcases localBlocks' with _ | _ <;> try cases hlb
  have hret : calleeEnv "ret" = some retBlock := by
    simpa [listNilExtern, ExternFun.ofFnLean, listNilPLDecl, PL.lookupVarBlock] using hlu "ret"
  iintro _ _ Hwp Hret_sz Hret_sl _
  ihave Hret_pl :
      ((retBlock ↦sz 2) ∗ (⟨retBlock, 0⟩ ↦slice [.bot, .bot])) $$ [Hret_sz Hret_sl]
  · rw [hpl_eq, show listNilExtern.plDecl.retSz = 2 from rfl]
    dsimp only [List.replicate]
    iframe Hret_sz Hret_sl
  icases Hret_pl with ⟨Hret_sz, Hret_sl⟩
  dsimp only [listNilExtern, ExternFun.ofFnLean]
  rw [show listNilPLDecl.retSz = 2 from rfl]
  iapply LLBC.Iris.lwp_of_wp
  iapply _root_.Iris.wp_fupd
  iapply (wp_listNil_pl_body hret) $$ Hret_sz Hret_sl [Hwp]
  iapply _root_.Iris.BI.later_intro
  let v_ret : LLBC.Val :=
    .adt intListSpec (LLBC.toModelVal (.list .int) []) (LLBC.toModelVal (.list .nat) [])
      [listHeadCell [], .lit (.int 0)]
  ihave Hown_ret : LLBC.Iris.ownVal γt v_ret [.lit (.int 0), .lit (.int 0)] $$ []
  · ihave Hown_nil : LLBC.Iris.ownVal γt
        (.adt intListSpec (LLBC.toModelVal (.list .int) []) (LLBC.toModelVal (.list .nat) [])
          [listHeadCell [], .lit (.int (([] : List Int).length : Int))])
        [listHeadCell [], .lit (.int (([] : List Int).length : Int))] $$ []
    · iapply (ownVal_intList_intro hadt (γt := γt) (xs := []) (ptrs := []) rfl)
      dsimp only [listNodes]; ipureintro; trivial
    irevert Hown_nil
    dsimp only [listHeadCell, List.length]
    rw [show ((0 : Nat) : Int) = 0 from rfl]
    iintro Hown_nil
    dsimp only [v_ret, listHeadCell, List.length]
    iexact Hown_nil
  imodintro
  have hnomut : i.fd.hasMutSignature = Bool.false := by rw [hi_fd]; rfl
  have hregs : i.fd.regions = [] := by rw [hi_fd]; rfl
  have hret_ty : i.fd.retTy = LLBCSharp.Ty.adt intListSpec := by rw [hi_fd]; rfl
  iapply (extern_post_plain v_ret (.adt "IntList" (LLBC.toModelVal (.list .int) []))
    hnomut (by rw [hret_ty]; rfl) rfl rfl (by rw [hret_ty]; rfl)
    (by rw [hret_ty]; exact TyMatchesLLBC.plain rfl (.adt (LLBC.toModelVal_hasTy _ _) rfl))
    (by rw [hret_ty]; rfl)) $$ Hown_ret [Hwp]
  · irevert Hwp
    dsimp only [listNilFn]
    try erw [cast_eq]
    erw [wpWith_ret]
    have hwrap_nil :
        LLBCSharp.wrapReturnData (E := EmptyE) listNilSig.toSymbolicStub ([] : List Int) =
          (.adt "IntList" (LLBC.toModelVal (.list .int) []), ([] : List (LLBCSharp.BackClosure EmptyE))) := by
      unfold LLBCSharp.wrapReturnData
      split
      · rename_i hpos; cases hpos
      · dsimp only [LLBCSharp.toDataVal]; erw [cast_eq]; rfl
    rw [hwrap_nil]
    iintro Hwp
    iapply (fupd_inv_cast _ _ hinv_eq.symm) $$ Hwp
  · rw [hregs]; exact BI.BigSepL.bigSepL_nil_intro

private theorem pointsToSlice_pair_elim {hlc : HasLC} {GF : BundledGFunctors} [PL.Iris.PLGS hlc GF]
    (a : PL.Addr) (dq : DFrac) (c₀ c₁ : PL.Cell) :
    (a ↦slice{dq} [c₀, c₁] : IProp GF) ⊢ (a ↦cell{dq} c₀) ∗ (a.shift 1 ↦slice{dq} [c₁]) := by
  rw [PL.Iris.pointsToSlice_cons]

private theorem pointsToSlice_pair_intro {hlc : HasLC} {GF : BundledGFunctors} [PL.Iris.PLGS hlc GF]
    (a : PL.Addr) (dq : DFrac) (c₀ c₁ : PL.Cell) :
    (a ↦cell{dq} c₀) ∗ (a.shift 1 ↦slice{dq} [c₁]) ⊢ (a ↦slice{dq} [c₀, c₁] : IProp GF) := by
  rw [PL.Iris.pointsToSlice_cons a dq c₀ [c₁]]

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
        ▷ Φ (.val [.ptr ⟨bi, 0⟩, .lit (.int ((len_xs : Int) + 1))])) -∗
      WP (PL.Iris.Expr.callWrap [b_x, b_xs, b_node, b_newLen] retBlock 2
          (PL.Iris.toRuntimeStmt calleeEnv listConsPLDecl.body)) @ st ; E {{ Φ }} := by
  simp only [PL.Iris.ownBlocks_cons, PL.Iris.ownBlocks_nil, List.length]
  iintro Hret_sz Hret_sl ⟨Hbx_sz, Hbx_sl, Hbxs_sz, Hbxs_sl, Hbnode_sz, Hbnode_sl, Hbnl_sz, Hbnl_sl, _⟩ HΦ
  icases (pointsToSlice_pair_elim ⟨b_xs, 0⟩ (.own 1) head (.lit (.int (len_xs : Int)))) $$ Hbxs_sl
    with ⟨Hbxs_0, Hbxs_1⟩
  irevert Hbxs_1; dsimp only [PL.Addr.shift]; iintro Hbxs_1
  icases (PL.Iris.pointsToSlice_singleton ⟨b_xs, 1⟩ (.own 1) (.lit (.int (len_xs : Int)))).mp $$ Hbxs_1
    with Hbxs_1
  dsimp only [listConsPLDecl, PL.Iris.toRuntimeStmt, PL.Iris.toRuntimeRval,
    PL.Iris.toRuntimeOperand, PL.Iris.toRuntimePlace]
  rw [hx, hxs, hnode, hnewLen, hret]; dsimp only
  pl_steps
  iintro %bi Hbi_sz Hbi_sl
  try dsimp only [List.replicate]
  try dsimp only [PL.Addr.shift, PL.Iris.evalBinOp]
  pl_steps
  try dsimp only [PL.Addr.shift, PL.Iris.evalBinOp]
  pl_steps
  try dsimp only [PL.Addr.shift]
  iapply PL.Iris.twp_load_cell $$ Hbxs_1; iintro Hbxs_1
  pl_steps
  ihave Hbxs_sl : ⟨b_xs, 0⟩ ↦slice [head, .lit (.int (len_xs : Int))] $$ [Hbxs_0 Hbxs_1]
  · iapply pointsToSlice_pair_intro
    isplitl [Hbxs_0]; · iexact Hbxs_0
    · rw [show (({ blockId := b_xs } : PL.Addr).shift 1) = ⟨b_xs, 1⟩ from rfl]
      iapply (PL.Iris.pointsToSlice_singleton ⟨b_xs, 1⟩ (.own 1) _).mpr $$ Hbxs_1
  try simp only [List.cons_append, List.nil_append]
  pl_steps
  irevert Hbnl_sl Hret_sl
  try dsimp only [PL.Iris.evalBinOp]
  iintro Hbnl_sl Hret_sl
  iapply (PL.Iris.wp_callWrap_ret
    [(b_x, [.lit (.int x)]),
     (b_xs, [head, .lit (.int (len_xs : Int))]),
     (b_node, [.ptr ⟨bi, 0⟩]),
     (b_newLen, [.lit (.int ((len_xs : Int) + 1))])]
    (localBlocks := [b_x, b_xs, b_node, b_newLen])
    (retSz := 2)
    (v_ret := [.ptr ⟨bi, 0⟩, .lit (.int ((len_xs : Int) + 1))])
    rfl rfl) $$
    [Hbx_sz Hbx_sl Hbxs_sz Hbxs_sl Hbnode_sz Hbnode_sl Hbnl_sz Hbnl_sl] Hret_sz [Hret_sl]
  · simp only [PL.Iris.ownBlocks_cons, PL.Iris.ownBlocks_nil]
    iframe Hbx_sz Hbx_sl Hbxs_sz Hbxs_sl Hbnode_sz Hbnode_sl Hbnl_sz Hbnl_sl
    try (ipureintro; trivial)
  · iexact Hret_sl
  try simp only [List.cons_append, List.nil_append]
  iapply HΦ $$ %bi Hbi_sz Hbi_sl

theorem listCons_externFnBodySound {hlc : HasLC} {st : Stuckness}
    {GF : BundledGFunctors} [instBase : LLBC.Iris.LLBCBaseGS hlc GF]
    {lp : LinkedProg EmptyE}
    (hadt : lp.adtEnv (hlc := hlc) (GF := GF) = intListAdtEnv)
    (hfind : lp.fnEnv "list_cons" = some listConsExtern.fSem) :
    ExternFnBodySound st (fun _ => MagicSpecs.empty (hlc := hlc) (GF := GF)) lp listConsExtern := by
  refine externFnBodySound_binary_plain_plain (hlc := hlc) (st := st) (GF := GF)
    (MSpecs := fun _ => MagicSpecs.empty) (ef := listConsExtern) (fLean := listConsFn) hfind (hbody := ?_)
  intro instGS γt E hsub i hi_fn hi_fd x_arg xs_arg vs_x vs_xs v_x v_xs
    hi_pls hi_ll hi_hvs hi_shr hp_x hp_xs calleeEnv b_x b_xs localBlocks' retBlock hlb hlu
  letI := instGS
  let instPLGS : PL.Iris.PLGS hlc GF := instGS.toLLBCBaseGS.toPLGS
  let instInv : _root_.Iris.InvGS_gen hlc GF := instGS.toLLBCBaseGS.toPLGS.invGS
  letI : HasMagicSpecs GF EmptyE := { mspecs := @MagicSpecs.empty hlc GF instBase.toPLGS.invGS EmptyE }
  have hpl_eq : instPLGS = instBase.toPLGS := rfl
  have hinv_eq : instInv = instBase.toPLGS.invGS := rfl
  change Int at x_arg
  change List Int at xs_arg
  rcases localBlocks' with _ | ⟨b_node, _ | ⟨b_newLen, _ | _⟩⟩ <;> try cases hlb
  have hx : calleeEnv "x" = some b_x := by
    simpa [listConsExtern, ExternFun.ofFnLean, listConsPLDecl, PL.lookupVarBlock] using hlu "x"
  have hxs : calleeEnv "xs" = some b_xs := by
    simpa [listConsExtern, ExternFun.ofFnLean, listConsPLDecl, PL.lookupVarBlock] using hlu "xs"
  have hnode : calleeEnv "node" = some b_node := by
    simpa [listConsExtern, ExternFun.ofFnLean, listConsPLDecl, PL.lookupVarBlock] using hlu "node"
  have hnl : calleeEnv "new_len" = some b_newLen := by
    simpa [listConsExtern, ExternFun.ofFnLean, listConsPLDecl, PL.lookupVarBlock] using hlu "new_len"
  have hret : calleeEnv "ret" = some retBlock := by
    simpa [listConsExtern, ExternFun.ofFnLean, listConsPLDecl, PL.lookupVarBlock] using hlu "ret"
  cases hp_x
  iintro _ _ Hown_x Hown_xs Hwp Hret_sz Hret_sl Hbx_sz Hbx_sl Hbxs_sz Hbxs_sl Hlocs
  icases (ownVal_intList_elim (hlc := hlc) (GF := GF) hadt hp_xs) $$ Hown_xs
    with ⟨%ptrs, ⟨%hplen_xs, %hvs_xs⟩, Hnodes_xs⟩
  subst hvs_xs
  irevert Hown_x; unfold LLBC.Iris.ownVal
  dsimp only [LLBC.Iris.HasValConcretizes, LLBC.Iris.ownValCellsNoAddr, PL.compileLit]
  iintro ⟨%hvs_x, _⟩
  subst hvs_x
  ihave Hpl :
      ((retBlock ↦sz 2) ∗ (⟨retBlock, 0⟩ ↦slice [.bot, .bot]) ∗
       PL.Iris.ownBlocks
         [(b_x, [.lit (.int x_arg)]),
          (b_xs, [listHeadCell ptrs, .lit (.int (xs_arg.length : Int))]),
          (b_node, [.bot]),
          (b_newLen, [.bot])]) $$ [Hret_sz Hret_sl Hbx_sz Hbx_sl Hbxs_sz Hbxs_sl Hlocs]
  · rw [hpl_eq, show listConsExtern.plDecl.retSz = 2 from rfl]
    dsimp only [listConsExtern, ExternFun.ofFnLean, listConsPLDecl, List.zipWith, List.map, List.replicate,
      PL.compileLit]
    simp only [PL.Iris.ownBlocks_cons, PL.Iris.ownBlocks_nil, List.zip_cons_cons, List.zip_nil_left,
      List.length_singleton]
    iframe Hret_sz Hret_sl Hbx_sz Hbx_sl Hbxs_sz Hbxs_sl Hlocs
  icases Hpl with ⟨Hret_sz, Hret_sl, Hown⟩
  dsimp only [listConsExtern, ExternFun.ofFnLean]
  rw [show listConsPLDecl.retSz = 2 from rfl]
  iapply LLBC.Iris.lwp_of_wp
  iapply _root_.Iris.wp_fupd
  iapply (wp_listCons_pl_body hx hxs hnode hnl hret) $$ Hret_sz Hret_sl Hown [Hwp Hnodes_xs]
  iintro %bi Hbi_sz Hbi_sl
  iapply _root_.Iris.BI.later_intro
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
  have hnomut : i.fd.hasMutSignature = Bool.false := by rw [hi_fd]; rfl
  have hregs : i.fd.regions = [] := by rw [hi_fd]; rfl
  have hret_ty : i.fd.retTy = LLBCSharp.Ty.adt intListSpec := by rw [hi_fd]; rfl
  iapply (extern_post_plain v_ret (.adt "IntList" (LLBC.toModelVal (.list .int) (x_arg :: xs_arg)))
    hnomut (by rw [hret_ty]; rfl) rfl rfl (by rw [hret_ty]; rfl)
    (by rw [hret_ty]; exact TyMatchesLLBC.plain rfl (.adt (LLBC.toModelVal_hasTy _ _) rfl))
    (by rw [hret_ty]; rfl)) $$ Hown_ret [Hwp]
  · irevert Hwp
    dsimp only [listConsFn]
    erw [cast_eq, wpWith_ret]
    have hwrap_cons : ∀ r : List Int,
        LLBCSharp.wrapReturnData (E := EmptyE) listConsSig.toSymbolicStub r =
          (.adt "IntList" (LLBC.toModelVal (.list .int) r), ([] : List (LLBCSharp.BackClosure EmptyE))) := by
      intro r
      unfold LLBCSharp.wrapReturnData
      split
      · rename_i hpos; cases hpos
      · dsimp only [LLBCSharp.toDataVal]; erw [cast_eq]; rfl
    rw [hwrap_cons]
    iintro Hwp
    iapply (fupd_inv_cast _ _ hinv_eq.symm) $$ Hwp
  · rw [hregs]; exact BI.BigSepL.bigSepL_nil_intro

theorem wp_listLen_pl_body {hlc : HasLC} {st : Stuckness} {E : CoPset}
    {GF : BundledGFunctors} [PL.Iris.PLGS hlc GF]
    {calleeEnv : PL.Iris.VarEnv} {b_xs retBlock : PL.BlockId} {a : PL.Addr}
    {q : Qp} {len_xs : Nat}
    {Φ : PL.Iris.RtVal → IProp GF}
    (hxs : calleeEnv "xs" = some b_xs)
    (hret : calleeEnv "ret" = some retBlock) :
    ⊢@{IProp GF}
      (retBlock ↦sz 1) -∗
      (⟨retBlock, 0⟩ ↦slice [.bot]) -∗
      PL.Iris.ownBlocks [(b_xs, [.ptr a])] -∗
      (a.shift 1 ↦cell{.own q} .lit (.int (len_xs : Int))) -∗
      ((a.shift 1 ↦cell{.own q} .lit (.int (len_xs : Int))) -∗
        ▷ Φ (.val [.lit (.int (len_xs : Int))])) -∗
      WP (PL.Iris.Expr.callWrap [b_xs] retBlock 1
          (PL.Iris.toRuntimeStmt calleeEnv listLenPLDecl.body)) @ st ; E {{ Φ }} := by
  simp only [PL.Iris.ownBlocks_cons, PL.Iris.ownBlocks_nil, List.length]
  iintro Hret_sz Hret_sl ⟨Hbxs_sz, Hbxs_sl, _⟩ Ha1 HΦ
  dsimp only [listLenPLDecl, PL.Iris.toRuntimeStmt, PL.Iris.toRuntimeRval,
    PL.Iris.toRuntimeOperand, PL.Iris.toRuntimePlace]
  rw [hxs, hret]; dsimp only
  pl_steps
  iapply HΦ $$ Ha1

theorem listLen_externFnBodySound {hlc : HasLC} {st : Stuckness}
    {GF : BundledGFunctors} [instBase : LLBC.Iris.LLBCBaseGS hlc GF]
    {lp : LinkedProg EmptyE}
    (hadt : lp.adtEnv (hlc := hlc) (GF := GF) = intListAdtEnv)
    (hfind : lp.fnEnv "list_len" = some listLenExtern.fSem) :
    ExternFnBodySound st (fun _ => MagicSpecs.empty (hlc := hlc) (GF := GF)) lp listLenExtern := by
  refine externFnBodySound_unary_shr (hlc := hlc) (st := st) (GF := GF)
    (MSpecs := fun _ => MagicSpecs.empty) (ef := listLenExtern) (fLean := listLenFn) hfind (hbody := ?_)
  intro instGS γt E hsub i hi_fn hi_fd args ℓ_pl F_in q v_in a
    hi_pls hi_ll hi_hvs hi_shr hp_in hsz_in calleeEnv b_xs localBlocks' retBlock hlb hlu
  letI := instGS
  let instPLGS : PL.Iris.PLGS hlc GF := instGS.toLLBCBaseGS.toPLGS
  let instInv : _root_.Iris.InvGS_gen hlc GF := instGS.toLLBCBaseGS.toPLGS.invGS
  letI : HasMagicSpecs GF EmptyE := { mspecs := @MagicSpecs.empty hlc GF instBase.toPLGS.invGS EmptyE }
  have hpl_eq : instPLGS = instBase.toPLGS := rfl
  have hinv_eq : instInv = instBase.toPLGS.invGS := rfl
  rcases localBlocks' with _ | _ <;> try cases hlb
  have hxs : calleeEnv "xs" = some b_xs := by
    simpa [listLenExtern, ExternFun.ofFnLean, listLenPLDecl, PL.lookupVarBlock] using hlu "xs"
  have hret : calleeEnv "ret" = some retBlock := by
    simpa [listLenExtern, ExternFun.ofFnLean, listLenPLDecl, PL.lookupVarBlock] using hlu "ret"
  have hbase_eq : instGS.toLLBCBaseGS.toLLBCBaseGpreS = instBase.toLLBCBaseGpreS := rfl
  iintro _ _ #Haddr Hshr_cells Hrem Hwp Hret_sz Hret_sl Hbxs_sz Hbxs_sl _
  ihave #Haddr : (@LLBC.Iris.loanAddrTok hlc GF
      (inferInstance : LLBC.Iris.LLBCGS hlc GF).toLLBCBaseGS.toLLBCBaseGpreS ℓ_pl a) $$ []
  · iapply (addr_base_cast instBase.toLLBCBaseGpreS _ hbase_eq.symm) $$ Haddr
  ihave Hpl :
      ((retBlock ↦sz 1) ∗ (⟨retBlock, 0⟩ ↦slice [.bot]) ∗
       PL.Iris.ownBlocks [(b_xs, [.ptr a])]) $$ [Hret_sz Hret_sl Hbxs_sz Hbxs_sl]
  · rw [hpl_eq, show listLenExtern.plDecl.retSz = 1 from rfl]
    dsimp only [List.replicate]
    simp only [PL.Iris.ownBlocks_cons, PL.Iris.ownBlocks_nil, List.length_singleton]
    iframe Hret_sz Hret_sl Hbxs_sz Hbxs_sl
  icases Hpl with ⟨Hret_sz, Hret_sl, Hown⟩
  icases (shrValCells_intList_elim (hlc := hlc) (GF := GF) hadt hp_in) $$ Hshr_cells
    with ⟨%ptrs, ⟨%hv_in_eq, %hplen⟩, Ha_sl, Hnodes⟩
  subst hv_in_eq
  icases (pointsToSlice_pair_elim a (.own q) (listHeadCell ptrs)
    (.lit (.int (args.length : Int)))) $$ Ha_sl with ⟨Ha0, Ha1⟩
  icases (PL.Iris.pointsToSlice_singleton (a.shift 1) (.own q) (.lit (.int (args.length : Int)))).mp $$ Ha1
    with Ha1_c
  dsimp only [listLenExtern, ExternFun.ofFnLean]
  rw [show listLenPLDecl.retSz = 1 from rfl]
  iapply LLBC.Iris.lwp_of_wp
  iapply _root_.Iris.wp_fupd
  iapply (wp_listLen_pl_body (a := a) (q := q) (len_xs := args.length) hxs hret) $$ Hret_sz Hret_sl Hown Ha1_c
  iintro Ha1_c
  iapply _root_.Iris.BI.later_intro
  imodintro
  have hnomut : i.fd.hasMutSignature = Bool.false := by rw [hi_fd]; rfl
  have hregs : i.fd.regions = [0] := by rw [hi_fd]; rfl
  have hemit : i.fd.emitBack = false := by rw [hi_fd]; rfl
  have hret_ty : i.fd.retTy = LLBCSharp.Ty.int := by rw [hi_fd]; rfl
  iapply (extern_post_plain (.lit (.int (args.length : Int))) (.lit (.int (args.length : Int)))
    hnomut (by rw [hret_ty]; rfl) rfl rfl (by rw [hret_ty]; rfl)
    (by rw [hret_ty]; exact TyMatchesLLBC.plain rfl (.int _))
    (by rw [hret_ty]; rfl)) $$ [] [Hwp]
  · unfold LLBC.Iris.ownVal
    dsimp only [LLBC.Iris.HasValConcretizes, LLBC.Iris.ownValCellsNoAddr]
    isplit <;> ipureintro <;> trivial
  · irevert Hwp
    dsimp only [listLenFn]
    erw [cast_eq, wpWith_ret]
    have hwrap_len : ∀ r : Int,
        LLBCSharp.wrapReturnData (E := EmptyE) listLenSig.toSymbolicStub r =
          (.lit (.int r), ([] : List (LLBCSharp.BackClosure EmptyE))) := by
      intro r
      unfold LLBCSharp.wrapReturnData
      split
      · rename_i hpos; cases hpos
      · dsimp only [LLBCSharp.toDataVal]; erw [cast_eq]; rfl
    rw [hwrap_len]
    iintro Hwp
    iapply (fupd_inv_cast _ _ hinv_eq.symm) $$ Hwp
  · rw [hregs, hi_fd, hi_ll, hi_shr]
    dsimp only [listLenExtern, ExternFun.ofFnLean, listLenSig, LLBC.FunSig.toSymbolicStub,
      List.zipWith, List.zip, List.map, LLBCSharp.IrisWP.llbcLoansAt, LLBCSharp.IrisWP.shrTokAt,
      LLBCSharp.toSymbolicTy]
    rw [BI.BigSepL.bigSepL_singleton.to_eq]
    simp only [Bool.not_false, List.flatMap, List.flatten, List.filter, List.map,
      beq_self_eq_true, LLBCSharp.IrisWP.llbcLoansAt, List.append]
    ihave Hshr_back : rawShrTok γt ℓ_pl F_in.toShrFrac
        (.adtShr intListSpec (LLBC.toModelVal (.list .int) args) (LLBC.toModelVal (.list .nat) ptrs))
        $$ [Hrem Ha0 Ha1_c Hnodes]
    · unfold rawShrTok; iexists a
      isplitl [Hrem Ha0 Ha1_c Hnodes]
      · iapply Hrem; unfold LLBC.Iris.shrLoanTok; iexists a; iframe Haddr
        iapply (shrValCells_intList_intro hadt hplen) $$ [Ha0 Ha1_c] Hnodes
        iapply pointsToSlice_pair_intro
        isplitl [Ha0]; · iexact Ha0
        · dsimp only [PL.Addr.shift]
          iapply (PL.Iris.pointsToSlice_singleton { blockId := a.blockId, offset := a.offset + 1 }
            (.own q) (.lit (.int (args.length : Int)))).mpr $$ Ha1_c
      · iexact Haddr
    dsimp only [ConcreteAbsInterpG]
    isplit
    · iintro _ _; imodintro; dsimp only [rawShrTokBag]
      isplitl [Hshr_back]; · iexact Hshr_back
      · ipureintro; trivial
    · iintro %loanHVs %Φ_panic %Ψ %hlen_l Hwp_b _ _
      have hnil_l : loanHVs = [] := List.eq_nil_of_length_eq_zero hlen_l
      subst hnil_l
      irevert Hwp_b; dsimp only [unitBackITree, wpMWith]; rw [wpWith_ret]; iintro Hwp_b
      imod Hwp_b; imodintro
      iexists []
      isplitl []; · ipureintro; rfl
      iframe Hwp_b
      dsimp only [List.flatten, List.append_nil, absMutBorrowOutputs, rawShrTokBag]
      isplitl []; · ipureintro; trivial
      isplitl [Hshr_back]; · iexact Hshr_back
      · ipureintro; trivial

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
        ▷ Φ (.val [.lit (.int 0), .lit .unit])) -∗
      WP (PL.Iris.Expr.callWrap [b_xs, b_len, b_node, b_hd, b_tl, b_newLen] retBlock 2
          (PL.Iris.toRuntimeStmt calleeEnv listPopFrontPLDecl.body)) @ st ; E {{ Φ }} := by
  simp only [PL.Iris.ownBlocks_cons, PL.Iris.ownBlocks_nil, List.length]
  iintro Hret_sz Hret_sl
    ⟨Hbxs_sz, Hbxs_sl, Hblen_sz, Hblen_sl, Hbnode_sz, Hbnode_sl,
     Hbhd_sz, Hbhd_sl, Hbtl_sz, Hbtl_sl, Hbnl_sz, Hbnl_sl, _⟩ Ha_sl HΦ
  icases (pointsToSlice_pair_elim a (.own 1) head (.lit (.int 0))) $$ Ha_sl with ⟨Ha0, Ha1⟩
  icases (PL.Iris.pointsToSlice_singleton (a.shift 1) (.own 1) (.lit (.int 0))).mp $$ Ha1 with Ha1
  dsimp only [listPopFrontPLDecl, PL.Iris.toRuntimeStmt, PL.Iris.toRuntimeRval,
    PL.Iris.toRuntimeOperand, PL.Iris.toRuntimePlace,
    PL.Operand.sumPad, PL.Operand.sizeof, PL.Cell.false, PL.Cell.true]
  rw [hxs, hlen, hnode, hhd, htl, hnl, hret]; dsimp only
  try simp only [Nat.max_self, Nat.sub_self, List.replicate]
  pl_steps
  try simp only [List.cons_append, List.nil_append]
  ihave Ha_back : a ↦slice [head, .lit (.int 0)] $$ [Ha0 Ha1]
  · rw [PL.Iris.pointsToSlice_cons]; iframe Ha0
    iapply (PL.Iris.pointsToSlice_singleton (a.shift 1) (.own 1) (.lit (.int 0))).mpr $$ Ha1
  try simp only [List.cons_append, List.nil_append]
  iapply HΦ $$ Ha_back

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
        ▷ Φ (.val [.lit (.int 1), .lit (.int h)])) -∗
      WP (PL.Iris.Expr.callWrap [b_xs, b_len, b_node, b_hd, b_tl, b_newLen] retBlock 2
          (PL.Iris.toRuntimeStmt calleeEnv listPopFrontPLDecl.body)) @ st ; E {{ Φ }} := by
  simp only [PL.Iris.ownBlocks_cons, PL.Iris.ownBlocks_nil, List.length]
  iintro Hret_sz Hret_sl
    ⟨Hbxs_sz, Hbxs_sl, Hblen_sz, Hblen_sl, Hbnode_sz, Hbnode_sl,
     Hbhd_sz, Hbhd_sl, Hbtl_sz, Hbtl_sl, Hbnl_sz, Hbnl_sl, _⟩ Ha_sl Hbi_sz Hbi_sl HΦ
  icases (pointsToSlice_pair_elim a (.own 1) (.ptr ⟨bi, 0⟩) (.lit (.int ((len_t + 1 : Nat) : Int)))) $$ Ha_sl
    with ⟨Ha0, Ha1⟩
  icases (PL.Iris.pointsToSlice_singleton (a.shift 1) (.own 1) (.lit (.int ((len_t + 1 : Nat) : Int)))).mp $$ Ha1 with Ha1
  icases (pointsToSlice_pair_elim ⟨bi, 0⟩ (.own 1) (.lit (.int h)) tl_cell) $$ Hbi_sl with ⟨Hbi0, Hbi1⟩
  irevert Hbi1; dsimp only [PL.Addr.shift]; iintro Hbi1
  icases (PL.Iris.pointsToSlice_singleton ⟨bi, 1⟩ (.own 1) tl_cell).mp $$ Hbi1 with Hbi1
  dsimp only [listPopFrontPLDecl, PL.Iris.toRuntimeStmt, PL.Iris.toRuntimeRval,
    PL.Iris.toRuntimeOperand, PL.Iris.toRuntimePlace,
    PL.Operand.sumPad, PL.Operand.sizeof, PL.Cell.false, PL.Cell.true]
  rw [hxs, hlen, hnode, hhd, htl, hnl, hret]; dsimp only
  try simp only [Nat.max_self, Nat.sub_self, List.replicate]
  pl_steps
  try dsimp only [PL.Addr.shift]
  iapply PL.Iris.twp_load_cell $$ Ha1; iintro Ha1
  pl_steps
  try rw [PL.Addr.shift_zero]
  pl_steps
  try dsimp only [PL.Addr.shift]; try simp only [Nat.zero_add]
  pl_steps
  try dsimp only [PL.Addr.shift]; try simp only [Nat.zero_add]
  pl_steps
  try dsimp only [PL.Iris.evalBinOp]
  rw [show ((len_t + 1 : Nat) : Int) - 1 = (len_t : Int) from by omega]
  pl_steps
  try rw [PL.Addr.shift_zero]
  pl_steps
  try dsimp only [PL.Addr.shift]
  pl_steps
  ihave Hbi_sl : ⟨bi, 0⟩ ↦slice [.lit (.int h), tl_cell] $$ [Hbi0 Hbi1]
  · iapply pointsToSlice_pair_intro
    isplitl [Hbi0]; · iexact Hbi0
    · rw [show (({ blockId := bi, offset := 0 } : PL.Addr).shift 1) = ⟨bi, 1⟩ from rfl]
      iapply (PL.Iris.pointsToSlice_singleton ⟨bi, 1⟩ (.own 1) tl_cell).mpr $$ Hbi1
  pl_steps
  try dsimp only
  pl_steps
  ihave Ha_back : a ↦slice [tl_cell, .lit (.int (len_t : Int))] $$ [Ha0 Ha1]
  · iapply pointsToSlice_pair_intro
    isplitl [Ha0]; · iexact Ha0
    · dsimp only [PL.Addr.shift]
      iapply (PL.Iris.pointsToSlice_singleton { blockId := a.blockId, offset := a.offset + 1 }
        (.own 1) (.lit (.int (len_t : Int)))).mpr $$ Ha1
  try simp only [List.cons_append, List.nil_append]
  iapply HΦ $$ Ha_back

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
  let b_back : LLBCSharp.BackClosure EmptyE :=
    LLBCSharp.wrapBackClosure [] [LLBCSharp.DataTy.adt "IntList" (.list .int)]
      (fun _ => .ret xs_out)
  have hb_eq : b_back [] = ITree.ret [.adt "IntList" (LLBC.toModelVal (.list .int) xs_out)] := by
    dsimp only [b_back]
    change LLBCSharp.wrapBackClosure [] [LLBCSharp.DataTy.adt "IntList" (.list .int)]
        (fun _ => .ret xs_out) (LLBCSharp.toDataTupleD [] ()) = _
    rw [LLBCSharp.wrapBackClosure_toDataTupleD, ITree.bind_ret]; rfl
  iintro #Haddr Ha_sl Hnodes
  dsimp only [LLBCSharp.IrisWP.ConcreteAbsInterpG]
  isplit
  · iintro _ Hraw; imodintro; iexact Hraw
  iintro %loanHVs %Φ_panic %Ψ %hlen_l Hwp _ Hraw
  have hnil : loanHVs = [] := List.eq_nil_of_length_eq_zero hlen_l
  subst hnil
  dsimp only [b_back] at hb_eq
  irevert Hwp; dsimp only [wpMWith]; rw [hb_eq, wpWith_ret]
  iintro HΨ; imod HΨ; imodintro
  iexists [.adt "IntList" (LLBC.toModelVal (.list .int) xs_out)]
  isplitl []; · ipureintro; rfl
  iframe HΨ Hraw
  dsimp only [LLBCSharp.IrisWP.absMutBorrowOutputs, id_eq]
  isplitl [Ha_sl Hnodes]
  · iexists (.adt intListSpec (LLBC.toModelVal (.list .int) xs_out)
      (LLBC.toModelVal (.list .nat) ptrs_out)
      [listHeadCell ptrs_out, .lit (.int (xs_out.length : Int))])
    isplitl [Ha_sl Hnodes]
    · unfold LLBC.Iris.mutLoanTok; iexists a; iframe Haddr
      iapply (ownValCells_intList_intro hadt hplen) $$ Ha_sl Hnodes
    · ipureintro; exact OwnPlainValTy.adt (LLBC.toModelVal_hasTy _ _) rfl
  · ipureintro; trivial

theorem listPopFront_externFnBodySound {hlc : HasLC} {st : Stuckness}
    {GF : BundledGFunctors} [instBase : LLBC.Iris.LLBCBaseGS hlc GF]
    {lp : LinkedProg EmptyE}
    (hadt : lp.adtEnv (hlc := hlc) (GF := GF) = intListAdtEnv)
    (hfind : lp.fnEnv "list_pop_front" = some listPopFrontExtern.fSem) :
    ExternFnBodySound st (fun _ => MagicSpecs.empty (hlc := hlc) (GF := GF)) lp listPopFrontExtern := by
  refine externFnBodySound_unary_mut (hlc := hlc) (st := st) (GF := GF)
    (MSpecs := fun _ => MagicSpecs.empty) (ef := listPopFrontExtern) (fLean := listPopFrontFn) hfind (hbody := ?_)
  intro instGS γt E hsub i hi_fn hi_fd args ℓ_pl v_in_llbc a
    hi_pls hv_eq hi_hvs hshr_nil hp_in calleeEnv b_xs localBlocks' retBlock hlb hlu
  letI := instGS
  let instPLGS : PL.Iris.PLGS hlc GF := instGS.toLLBCBaseGS.toPLGS
  let instInv : _root_.Iris.InvGS_gen hlc GF := instGS.toLLBCBaseGS.toPLGS.invGS
  letI : HasMagicSpecs GF EmptyE := { mspecs := @MagicSpecs.empty hlc GF instBase.toPLGS.invGS EmptyE }
  have hpl_eq : instPLGS = instBase.toPLGS := rfl
  have hinv_eq : instInv = instBase.toPLGS.invGS := rfl
  change List Int at args
  rcases localBlocks' with _ | ⟨b_len, _ | ⟨b_node, _ | ⟨b_hd, _ | ⟨b_tl, _ | ⟨b_newLen, _ | _⟩⟩⟩⟩⟩ <;>
    try cases hlb
  have hxs : calleeEnv "xs" = some b_xs := by
    simpa [listPopFrontExtern, ExternFun.ofFnLean, listPopFrontPLDecl, PL.lookupVarBlock] using hlu "xs"
  have hlen : calleeEnv "len" = some b_len := by
    simpa [listPopFrontExtern, ExternFun.ofFnLean, listPopFrontPLDecl, PL.lookupVarBlock] using hlu "len"
  have hnode : calleeEnv "node" = some b_node := by
    simpa [listPopFrontExtern, ExternFun.ofFnLean, listPopFrontPLDecl, PL.lookupVarBlock] using hlu "node"
  have hhd : calleeEnv "hd" = some b_hd := by
    simpa [listPopFrontExtern, ExternFun.ofFnLean, listPopFrontPLDecl, PL.lookupVarBlock] using hlu "hd"
  have htl : calleeEnv "tl" = some b_tl := by
    simpa [listPopFrontExtern, ExternFun.ofFnLean, listPopFrontPLDecl, PL.lookupVarBlock] using hlu "tl"
  have hnl : calleeEnv "new_len" = some b_newLen := by
    simpa [listPopFrontExtern, ExternFun.ofFnLean, listPopFrontPLDecl, PL.lookupVarBlock] using hlu "new_len"
  have hret : calleeEnv "ret" = some retBlock := by
    simpa [listPopFrontExtern, ExternFun.ofFnLean, listPopFrontPLDecl, PL.lookupVarBlock] using hlu "ret"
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
  have hbase_eq : instGS.toLLBCBaseGS.toLLBCBaseGpreS = instBase.toLLBCBaseGpreS := rfl
  iintro _ _ #Haddr Hcells_xs Hwp Hret_sz Hret_sl Hbxs_sz Hbxs_sl Hlocs
  ihave #Haddr : (@LLBC.Iris.loanAddrTok hlc GF
      (inferInstance : LLBC.Iris.LLBCGS hlc GF).toLLBCBaseGS.toLLBCBaseGpreS ℓ_pl a) $$ []
  · iapply (addr_base_cast instBase.toLLBCBaseGpreS _ hbase_eq.symm) $$ Haddr
  ihave Hpl :
      ((retBlock ↦sz 2) ∗ (⟨retBlock, 0⟩ ↦slice [.bot, .bot]) ∗
       PL.Iris.ownBlocks
         [(b_xs, [.ptr a]), (b_len, [.bot]), (b_node, [.bot]),
          (b_hd, [.bot]), (b_tl, [.bot]), (b_newLen, [.bot])]) $$ [Hret_sz Hret_sl Hbxs_sz Hbxs_sl Hlocs]
  · rw [hpl_eq, show listPopFrontExtern.plDecl.retSz = 2 from rfl]
    dsimp only [listPopFrontExtern, ExternFun.ofFnLean, listPopFrontPLDecl, List.zipWith, List.map, List.replicate]
    simp only [PL.Iris.ownBlocks_cons, PL.Iris.ownBlocks_nil, List.zip_cons_cons, List.zip_nil_left,
      List.length_singleton]
    iframe Hret_sz Hret_sl Hbxs_sz Hbxs_sl Hlocs
  icases Hpl with ⟨Hret_sz, Hret_sl, Hown⟩
  icases (ownValCells_intList_elim (hlc := hlc) (GF := GF) hadt hp_in) $$ Hcells_xs
    with ⟨%ptrs, %hplen, Ha_sl, Hnodes⟩
  have hregs : i.fd.regions = [0] := by rw [hi_fd]; rfl
  have hmut : i.fd.hasMutSignature = Bool.true := by rw [hi_fd]; rfl
  have hret_ty : i.fd.retTy = LLBCSharp.Ty.unit.sum LLBCSharp.Ty.int := by rw [hi_fd]; rfl
  dsimp only [listPopFrontExtern, ExternFun.ofFnLean]
  rw [show listPopFrontPLDecl.retSz = 2 from rfl]
  iapply LLBC.Iris.lwp_of_wp
  iapply _root_.Iris.wp_fupd
  cases args with
  | nil =>
    have hptrs_nil : ptrs = [] := List.eq_nil_of_length_eq_zero hplen
    subst hptrs_nil
    irevert Ha_sl Hwp; dsimp only [listHeadCell, List.length, listPopFrontFn, wpPureWith]
    rw [show ((0 : Nat) : Int) = 0 from rfl]
    erw [wpWith_ret, hwrap_pop (.inl ()) []]
    iintro Ha_sl Hwp
    ihave Hwp : |={E}=>
        (i.Ψ_itree (LLBCSharp.DataVal.inl (.lit .unit),
          [@LLBCSharp.wrapBackClosure EmptyE [] [LLBCSharp.DataTy.adt "IntList" (.list .int)]
            (fun _ => ITree.ret [])])) $$ [Hwp]
    · iapply (fupd_inv_cast _ _ hinv_eq.symm) $$ Hwp
    iapply (wp_listPopFront_pl_body_nil (head := .lit (.int 0)) hxs hlen hnode hhd htl hnl hret) $$
      Hret_sz Hret_sl Hown Ha_sl
    iintro Ha_sl
    iapply _root_.Iris.BI.later_intro
    iapply (extern_post_mut_0 (ρ := 0) ((LLBC.Val.lit .unit).left .int) (LLBCSharp.DataVal.inl (.lit .unit))
      (LLBCSharp.wrapBackClosure [] [LLBCSharp.DataTy.adt "IntList" (.list .int)] (fun _ => .ret []))
      hregs hmut (by rw [hret_ty]; rfl) rfl rfl (by rw [hret_ty]; rfl)
      (by rw [hret_ty]; exact TyMatchesLLBC.plain rfl (.left (.unit) rfl))
      (by rw [hret_ty]; rfl)) $$ [] Hwp [Ha_sl]
    · unfold LLBC.Iris.ownVal
      dsimp only [LLBC.Iris.HasValConcretizes, LLBC.Iris.ownValCellsNoAddr]
      isplit
      · iexists [.lit .unit], []; isplitl []; · ipureintro; exact ⟨rfl, rfl⟩
        · ipureintro; rfl
      · ipureintro; trivial
    · rw [hi_fd, hv_eq, hshr_nil]
      dsimp only [listPopFrontExtern, ExternFun.ofFnLean, listPopFrontSig, LLBC.FunSig.toSymbolicStub,
        LLBCSharp.toSymbolicTy, LLBCSharp.IrisWP.llbcLoansAt, LLBCSharp.IrisWP.shrTokAt,
        List.map, List.zip_cons_cons, List.zip_nil_left, List.flatMap, List.flatten, List.filter, List.append]
      simp only [beq_self_eq_true, ↓reduceIte, Bool.not_false]
      rw [show ([(ℓ_pl, LLBCSharp.Ty.adt intListSpec)].append ([] : List (LLBC.Loan × LLBCSharp.Ty))) =
        [(ℓ_pl, LLBCSharp.Ty.adt intListSpec)] from rfl]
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
      irevert Ha_sl Hwp; dsimp only [listHeadCell, List.length, listPopFrontFn, wpPureWith]
      erw [wpWith_ret, hwrap_pop (.inr h) t]
      iintro Ha_sl Hwp
      ihave Hwp : (|={E}=> i.Ψ_itree
          (match Sum.inr h with
            | .inl () => LLBCSharp.DataVal.inl (.lit .unit)
            | .inr h => LLBCSharp.DataVal.inr (.lit (.int h)),
            [@LLBCSharp.wrapBackClosure EmptyE [] [LLBCSharp.DataTy.adt "IntList" (.list .int)]
              (fun _ => .ret t)])) $$ [Hwp]
      · iapply (fupd_inv_cast _ _ hinv_eq.symm) $$ Hwp
      iapply (wp_listPopFront_pl_body_cons (bi := bi) (len_t := t.length) hxs hlen hnode hhd htl hnl hret) $$
        Hret_sz Hret_sl Hown Ha_sl Hbi_sz Hbi_sl
      iintro Ha_sl
      iapply _root_.Iris.BI.later_intro
      iapply (extern_post_mut_0 (ρ := 0) ((LLBC.Val.lit (.int h)).right .unit) (LLBCSharp.DataVal.inr (.lit (.int h)))
        (LLBCSharp.wrapBackClosure [] [LLBCSharp.DataTy.adt "IntList" (.list .int)] (fun _ => .ret t))
        hregs hmut (by rw [hret_ty]; rfl) rfl rfl (by rw [hret_ty]; rfl)
        (by rw [hret_ty]; exact TyMatchesLLBC.plain rfl (.right (.int h) rfl))
        (by rw [hret_ty]; rfl)) $$ [] Hwp [Ha_sl Hnodes_t]
      · unfold LLBC.Iris.ownVal
        dsimp only [LLBC.Iris.HasValConcretizes, LLBC.Iris.ownValCellsNoAddr]
        isplit
        · iexists [.lit (.int h)], []; isplitl []; · ipureintro; exact ⟨rfl, rfl⟩
          · ipureintro; rfl
        · ipureintro; trivial
      · rw [hi_fd, hv_eq, hshr_nil]
        dsimp only [listPopFrontExtern, ExternFun.ofFnLean, listPopFrontSig, LLBC.FunSig.toSymbolicStub,
          LLBCSharp.toSymbolicTy, LLBCSharp.IrisWP.llbcLoansAt, LLBCSharp.IrisWP.shrTokAt,
          List.map, List.zip_cons_cons, List.zip_nil_left, List.flatMap, List.flatten, List.filter, List.append]
        simp only [beq_self_eq_true, ↓reduceIte, Bool.not_false]
        rw [show ([(ℓ_pl, LLBCSharp.Ty.adt intListSpec)].append ([] : List (LLBC.Loan × LLBCSharp.Ty))) =
          [(ℓ_pl, LLBCSharp.Ty.adt intListSpec)] from rfl]
        ihave Ha_sl' : (a ↦slice [listHeadCell ptrs', .lit (.int (t.length : Int))]) $$ [Ha_sl]
        · dsimp only [listHeadCell]; iexact Ha_sl
        iapply (listPopFrontBack_concreteAbsInterpG hadt (xs_out := t) (ptrs_out := ptrs') hplen')
          $$ Haddr Ha_sl' Hnodes_t

private theorem twp_pl_loop {hlc : HasLC} {st : Stuckness} {E : CoPset}
    {GF : BundledGFunctors} [PL.Iris.PLGS hlc GF]
    {env : PL.Iris.VarEnv} {body : PL.Stmt} {Φ : PL.Iris.RtVal → IProp GF} :
    WP (PL.Iris.toRuntimeStmt env body) @ st ; E [{ w,
      match w with
      | .val v => WP (PL.Iris.Expr.loop (.val (.val v)) (PL.Iris.toRuntimeStmt env body)) @ st ; E [{ Φ }]
      | .eff (.brk 0) => Φ .unit
      | .eff (.brk (i + 1)) => Φ (.eff (.brk i))
      | .eff (.cont 0) => WP (PL.Iris.toRuntimeStmt env (.loop body)) @ st ; E [{ Φ }]
      | .eff (.cont (i + 1)) => Φ (.eff (.cont i))
      | .eff .panic => Φ (.eff .panic)
      | .eff .ret => Φ (.eff .ret) }] ⊢
      WP (PL.Iris.toRuntimeStmt env (.loop body)) @ st ; E [{ Φ }] := by
  dsimp only [PL.Iris.toRuntimeStmt]
  rw [← show (PL.Iris.EctxItem.loop (PL.Iris.toRuntimeStmt env body)).fillItem
      (PL.Iris.toRuntimeStmt env body) =
      .loop (PL.Iris.toRuntimeStmt env body) (PL.Iris.toRuntimeStmt env body) from rfl]
  iintro Hbody
  iapply (PL.Iris.twp_bind_fillItem (.loop (PL.Iris.toRuntimeStmt env body)))
  iapply _root_.Iris.twp.wand $$ Hbody
  iintro %w Hw
  dsimp only [PL.Iris.EctxItem.fillItem]
  cases w with
  | val v => iexact Hw
  | eff eff =>
    cases eff with
    | brk i =>
      cases i with
      | zero => iapply PL.Iris.twp_loop_brk_zero $$ Hw
      | succ i => iapply PL.Iris.twp_loop_brk_succ $$ Hw
    | cont i =>
      cases i with
      | zero => iapply PL.Iris.twp_loop_cont_zero $$ Hw
      | succ i => iapply PL.Iris.twp_loop_cont_succ $$ Hw
    | panic => iapply PL.Iris.twp_loop_panic $$ Hw
    | ret => iapply PL.Iris.twp_loop_ret $$ Hw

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
  icases (pointsToSlice_pair_elim ⟨bi, 0⟩ (.own q) (.lit (.int x)) (listHeadCell ptrs)) $$ Hsl
    with ⟨Hc0, Hc1_sl⟩
  ihave Hc1 : ⟨bi, 1⟩ ↦cell{.own q} listHeadCell ptrs $$ [Hc1_sl]
  · irevert Hc1_sl; dsimp only [PL.Addr.shift]; iintro Hc1_sl
    iapply (PL.Iris.pointsToSlice_singleton ⟨bi, 1⟩ (.own q) (listHeadCell ptrs)).mp $$ Hc1_sl
  isplitl [Hsz]; · iexact Hsz
  isplitl [Hc0]; · iexact Hc0
  isplitl [Hc1]; · iexact Hc1
  iexact Htail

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
  isplitl [Hsz]; · iexact Hsz
  isplitr [Htail]
  · iapply pointsToSlice_pair_intro
    isplitl [Hc0]; · iexact Hc0
    · rw [show (({ blockId := bi } : PL.Addr).shift 1) = ⟨bi, 1⟩ from rfl]
      iapply (PL.Iris.pointsToSlice_singleton ⟨bi, 1⟩ (.own q) (listHeadCell ptrs)).mpr $$ Hc1
  · iexact Htail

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
    try dsimp only [PL.Iris.evalBinOp]
    rw [show ((0 : Nat) : Int) = 0 from rfl]
    simp only [↓reduceIte]
    pl_steps
    irevert HΦ; simp only [List.getElem_cons_zero]; iintro HΦ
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
        try dsimp only [PL.Iris.evalBinOp]
        simp only [show ¬(((rem' + 1 : Nat) : Int) = 0) from by omega, ↓reduceIte]
        pl_steps
        try dsimp only [PL.Addr.shift]
        pl_steps
        try dsimp only [PL.Iris.evalBinOp]
        rw [show ((rem' + 1 : Nat) : Int) - 1 = (rem' : Int) from by omega]
        iapply PL.Iris.twp_store_cell $$ Hbrem; iintro Hbrem
        iapply PL.Iris.twp_val
        dsimp only
        ihave Hih : WP (PL.Iris.toRuntimeStmt calleeEnv listIndexLoopStmt) @ st ; E [{ Φ }]
            $$ [Hbcond Hbcur Hbrem Htail Hbi_sz Hbi0 Hbi1 HΦ]
        · iapply (ih x_next xs_tl2 bi_next ptrs_tl2 hlen' hrem_le' (.lit (.int 0)))
            $$ Hbcond Hbcur Hbrem Htail
          iintro Hbcond Hbcur Hbrem Htail
          irevert HΦ; simp only [List.getElem_cons_succ]; iintro HΦ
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
  pl_steps
  try dsimp only [PL.Iris.evalBinOp]
  simp only [show idx ≤ -1 from by omega, ↓reduceIte]
  pl_steps
  iapply PL.Iris.wp_callWrap_panic
  iexact HΦ

private theorem wp_listIndexBody_oob {hlc : HasLC} {st : Stuckness} {E : CoPset}
    {GF : BundledGFunctors} [PL.Iris.PLGS hlc GF]
    {calleeEnv : PL.Iris.VarEnv}
    {b_xs b_idx b_cond b_len b_cur b_rem retBlock : PL.BlockId}
    {a : PL.Addr} {q : Qp} {len_xs : Nat}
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
      (a.shift 1 ↦cell{.own q} .lit (.int (len_xs : Int))) -∗
      ▷ Φ (.eff .panic) -∗
      WP (PL.Iris.Expr.callWrap [b_xs, b_idx, b_cond, b_len, b_cur, b_rem] retBlock 1
          (PL.Iris.toRuntimeStmt calleeEnv listIndexBodyPL)) @ st ; E {{ Φ }} := by
  simp only [PL.Iris.ownBlocks_cons, PL.Iris.ownBlocks_nil, List.length]
  iintro _ _ ⟨_, Hbxs_sl, _, Hbidx_sl, _, Hbcond_sl, _, Hblen_sl, _⟩ Ha1_c HΦ
  dsimp only [listIndexBodyPL, PL.Iris.toRuntimeStmt, PL.Iris.toRuntimeRval,
    PL.Iris.toRuntimeOperand, PL.Iris.toRuntimePlace]
  rw [hxs, hidx, hcond, hlen_v]; dsimp only
  pl_steps
  try dsimp only [PL.Iris.evalBinOp]
  simp only [show ¬(idx ≤ -1) from by omega, ↓reduceIte]
  pl_steps
  try dsimp only [PL.Iris.evalBinOp]
  simp only [hoob, ↓reduceIte]
  pl_steps
  iapply PL.Iris.wp_callWrap_panic
  iexact HΦ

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
       ▷ Φ (.val [.ptr ⟨(bi_hd :: ptrs_tl)[idx.toNat]'(by simp only [List.length_cons, hlen] at hlt ⊢; omega), 0⟩])) -∗
      WP (PL.Iris.Expr.callWrap [b_xs, b_idx, b_cond, b_len, b_cur, b_rem] retBlock 1
          (PL.Iris.toRuntimeStmt calleeEnv listIndexBodyPL)) @ st ; E {{ Φ }} := by
  simp only [PL.Iris.ownBlocks_cons, PL.Iris.ownBlocks_nil, List.length]
  iintro Hret_sz Hret_sl
    ⟨Hbxs_sz, Hbxs_sl, Hbidx_sz, Hbidx_sl, Hbcond_sz, Hbcond_sl,
     Hblen_sz, Hblen_sl, Hbcur_sz, Hbcur_sl, Hbrem_sz, Hbrem_sl, _⟩ Ha_sl Hnodes HΦ
  icases (pointsToSlice_pair_elim a (.own q) (.ptr ⟨bi_hd, 0⟩)
    (.lit (.int ((x_hd :: xs_tl).length : Int)))) $$ Ha_sl with ⟨Ha0, Ha1⟩
  icases (PL.Iris.pointsToSlice_singleton (a.shift 1) (.own q)
    (.lit (.int ((x_hd :: xs_tl).length : Int)))).mp $$ Ha1 with Ha1
  have hnat : (idx.toNat : Int) = idx := Int.toNat_of_nonneg hnonneg
  have hrem_le : idx.toNat ≤ xs_tl.length := by simp only [List.length_cons] at hlt; omega
  dsimp only [listIndexBodyPL, PL.Iris.toRuntimeStmt, PL.Iris.toRuntimeRval,
    PL.Iris.toRuntimeOperand, PL.Iris.toRuntimePlace]
  rw [hxs, hidx, hcond, hlen_v, hcur, hrem, hret]; dsimp only
  icases (PL.Iris.pointsToSlice_singleton ⟨b_xs, 0⟩ (.own 1) (.ptr a)).mp $$ Hbxs_sl with Hbxs_c
  icases (PL.Iris.pointsToSlice_singleton ⟨b_idx, 0⟩ (.own 1) (.lit (.int idx))).mp $$ Hbidx_sl with Hbidx_c
  icases (PL.Iris.pointsToSlice_singleton ⟨b_cond, 0⟩ (.own 1) .bot).mp $$ Hbcond_sl with Hbcond_c
  icases (PL.Iris.pointsToSlice_singleton ⟨b_len, 0⟩ (.own 1) .bot).mp $$ Hblen_sl with Hblen_c
  icases (PL.Iris.pointsToSlice_singleton ⟨b_cur, 0⟩ (.own 1) .bot).mp $$ Hbcur_sl with Hbcur_c
  icases (PL.Iris.pointsToSlice_singleton ⟨b_rem, 0⟩ (.own 1) .bot).mp $$ Hbrem_sl with Hbrem_c
  pl_steps
  try dsimp only [PL.Iris.evalBinOp]
  simp only [show ¬(idx ≤ -1) from by omega, ↓reduceIte]
  pl_steps
  try dsimp only [PL.Addr.shift]; try simp only [Nat.zero_add]
  pl_steps
  try dsimp only [PL.Iris.evalBinOp]
  simp only [show ¬(((x_hd :: xs_tl).length : Int) ≤ idx) from by omega, ↓reduceIte]
  pl_steps
  try rw [PL.Addr.shift_zero]
  try pl_step; try pl_step; try pl_step; try pl_step; try pl_step; try pl_step
  try pl_step; try pl_step; try pl_step; try pl_step; try pl_step; try pl_step
  ihave Hbxs_sl : (⟨b_xs, 0⟩ ↦slice [.ptr a]) $$ [Hbxs_c]
  · iapply (PL.Iris.pointsToSlice_singleton ⟨b_xs, 0⟩ (.own 1) _).mpr $$ Hbxs_c
  ihave Hbidx_sl : (⟨b_idx, 0⟩ ↦slice [.lit (.int idx)]) $$ [Hbidx_c]
  · iapply (PL.Iris.pointsToSlice_singleton ⟨b_idx, 0⟩ (.own 1) _).mpr $$ Hbidx_c
  ihave Hblen_sl : (⟨b_len, 0⟩ ↦slice [.lit (.int ((x_hd :: xs_tl).length : Int))]) $$ [Hblen_c]
  · iapply (PL.Iris.pointsToSlice_singleton ⟨b_len, 0⟩ (.own 1) _).mpr $$ Hblen_c
  ihave Hbrem_c' : ⟨b_rem, 0⟩ ↦cell .lit (.int (idx.toNat : Int)) $$ [Hbrem_c]
  · rw [hnat]; iexact Hbrem_c
  try iapply PL.Iris.twp_seq
  iapply (twp_listIndex_loop (st := st) (E := E) (q := q) hcond hcur hrem
    idx.toNat x_hd xs_tl bi_hd ptrs_tl hlen hrem_le (.lit (.int 0)))
    $$ Hbcond_c Hbcur_c Hbrem_c' Hnodes
  iintro Hbcond_c Hbcur_c Hbrem_c Hnodes
  icases (PL.Iris.pointsToSlice_singleton ⟨retBlock, 0⟩ (.own 1) .bot).mp $$ Hret_sl with Hret_c
  try dsimp only [PL.Iris.RtVal.unit]
  try pl_step; try pl_step; try pl_step; try pl_step; try pl_step; try pl_step
  try (iapply PL.Iris.twp_store_cell $$ Hret_c; iintro Hret_c; iapply PL.Iris.twp_val)
  ihave Hret_sl : (⟨retBlock, 0⟩ ↦slice [.ptr ⟨(bi_hd :: ptrs_tl)[idx.toNat]'(by simp only [List.length_cons, hlen] at hlt ⊢; omega), 0⟩]) $$ [Hret_c]
  · iapply (PL.Iris.pointsToSlice_singleton ⟨retBlock, 0⟩ (.own 1) _).mpr $$ Hret_c
  ihave Hbcond_sl : (⟨b_cond, 0⟩ ↦slice [.lit (.int 1)]) $$ [Hbcond_c]
  · iapply (PL.Iris.pointsToSlice_singleton ⟨b_cond, 0⟩ (.own 1) _).mpr $$ Hbcond_c
  ihave Hbcur_sl : (⟨b_cur, 0⟩ ↦slice [.ptr ⟨(bi_hd :: ptrs_tl)[idx.toNat]'(by simp only [List.length_cons, hlen] at hlt ⊢; omega), 0⟩]) $$ [Hbcur_c]
  · iapply (PL.Iris.pointsToSlice_singleton ⟨b_cur, 0⟩ (.own 1) _).mpr $$ Hbcur_c
  ihave Hbrem_sl : (⟨b_rem, 0⟩ ↦slice [.lit (.int 0)]) $$ [Hbrem_c]
  · iapply (PL.Iris.pointsToSlice_singleton ⟨b_rem, 0⟩ (.own 1) _).mpr $$ Hbrem_c
  iapply (PL.Iris.wp_callWrap_ret
    [(b_xs, [.ptr a]), (b_idx, [.lit (.int idx)]), (b_cond, [.lit (.int 1)]),
     (b_len, [.lit (.int ((x_hd :: xs_tl).length : Int))]),
     (b_cur, [.ptr ⟨(bi_hd :: ptrs_tl)[idx.toNat]'(by simp only [List.length_cons, hlen] at hlt ⊢; omega), 0⟩]),
     (b_rem, [.lit (.int 0)])]
    (localBlocks := [b_xs, b_idx, b_cond, b_len, b_cur, b_rem])
    (retSz := 1)
    (v_ret := [.ptr ⟨(bi_hd :: ptrs_tl)[idx.toNat]'(by simp only [List.length_cons, hlen] at hlt ⊢; omega), 0⟩])
    rfl rfl) $$
    [Hbxs_sz Hbxs_sl Hbidx_sz Hbidx_sl Hbcond_sz Hbcond_sl Hblen_sz Hblen_sl Hbcur_sz Hbcur_sl Hbrem_sz Hbrem_sl]
    Hret_sz [Hret_sl]
  · simp only [PL.Iris.ownBlocks_cons, PL.Iris.ownBlocks_nil]
    iframe Hbxs_sz Hbxs_sl Hbidx_sz Hbidx_sl Hbcond_sz Hbcond_sl Hblen_sz Hblen_sl Hbcur_sz Hbcur_sl Hbrem_sz Hbrem_sl
  · iexact Hret_sl
  ihave Ha_back : a ↦slice{.own q} [.ptr ⟨bi_hd, 0⟩, .lit (.int ((x_hd :: xs_tl).length : Int))]
      $$ [Ha0 Ha1]
  · iapply pointsToSlice_pair_intro; isplitl [Ha0]; · iexact Ha0
    · dsimp only [PL.Addr.shift]
      iapply (PL.Iris.pointsToSlice_singleton { blockId := a.blockId, offset := a.offset + 1 } (.own q)
        (.lit (.int ((x_hd :: xs_tl).length : Int)))).mpr $$ Ha1
  try simp only [List.cons_append, List.nil_append]
  iapply HΦ $$ Ha_back Hnodes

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
    dsimp only [unitBackITree, wpMWith]
    rw [wpWith_ret]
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
      (|={E}=> i.Ψ_itree (.lit (.int ((x_hd :: xs_tl)[idx_arg.toNat]'hlt_nat)), [])) -∗
      WP (PL.Iris.Expr.callWrap [b_xs, b_idx, b_cond, b_len, b_cur, b_rem] retBlock 1
          (PL.Iris.toRuntimeStmt calleeEnv listIndexBodyPL)) @ st ; E {{ funSpecPost γt E i }} := by
  let u_in : LLBC.Val :=
    .adtShr intListSpec (LLBC.toModelVal (.list .int) (x_hd :: xs_tl))
      (LLBC.toModelVal (.list .nat) (bi_hd :: ptrs_tl))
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
  iapply _root_.Iris.BI.later_intro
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
  unfold funSpecPost; dsimp only [LLBCSharp.FunDecl.hasMutSignature, LLBCSharp.Ty.hasMutBorrows]
  rw [hfd]
  dsimp only [listIndexSig, LLBC.FunSig.toSymbolicStub, LLBCSharp.toSymbolicTy,
    LLBCSharp.FunDecl.hasMutSignature, LLBCSharp.Ty.hasMutBorrows, List.any, List.map]
  iexists (.borrowShr ℓ_ret), (.lit (.int x_res)), [], [(0, ℓ_ret, PosFrac.const q, .lit (.int x_res))]
  isplitl []
  · ipureintro
    exact ⟨rfl, rfl, rfl, rfl, TyMatchesLLBC.shr rfl, rfl, by refine .cons ⟨rfl, rfl, by constructor, rfl⟩ .nil⟩
  isplitl []
  · unfold LLBC.Iris.ownVal
    dsimp only [LLBC.Iris.HasValConcretizes, LLBC.Iris.ownValCellsNoAddr]
    isplit
    · iexists ⟨(bi_hd :: ptrs_tl)[idx_arg.toNat]'hidx_lt, 0⟩
      isplitl []; · iexact Haddr_ret
      · ipureintro; rfl
    · ipureintro; trivial
  simp only [List.map, Bool.or_false, Bool.false_eq_true, ↓reduceIte]
  iframe Hshr_ret Hwp
  rw [hv_eq, hshr_eq]
  simp only [Bool.not_false, List.zip_cons_cons, List.zip_nil_left]
  iapply BI.BigSepL.bigSepL_singleton.mpr
  rw [show LLBCSharp.IrisWP.llbcLoansAt 0 (LLBCSharp.Ty.ref 0 LLBCSharp.Ty.int) (.borrowShr ℓ_ret) = [] from rfl,
      show List.flatMap (fun q : (String × LLBCSharp.Ty) × LLBC.Val =>
            LLBCSharp.IrisWP.llbcLoansAt 0 q.1.2 q.2)
          [(("xs", LLBCSharp.Ty.ref 0 (LLBCSharp.Ty.adt intListSpec)), .borrowShr ℓ_pl),
           (("idx", LLBCSharp.Ty.int), .lit (.int idx_arg))] = [] from rfl,
      show LLBCSharp.IrisWP.shrTokAt 0 [(0, ℓ_ret, PosFrac.const q, .lit (.int x_res))] =
        [(ℓ_ret, ShrFrac.const q, .lit (.int x_res))] from by
          simp only [LLBCSharp.IrisWP.shrTokAt, List.filter_cons, beq_self_eq_true, ↓reduceIte,
            List.filter_nil, List.map_cons, List.map_nil, PosFrac.const_toShrFrac],
      show LLBCSharp.IrisWP.shrTokAt 0 [(0, ℓ_pl, F_in, u_in)] =
        [(ℓ_pl, F_in.toShrFrac, u_in)] from rfl]
  iapply (listIndexBack_concreteAbsInterpG hadt hlt_nat hplen_full)
    $$ Haddr Haddr_ret Hrem Ha_back' Hclose

theorem listIndex_externFnBodySound {hlc : HasLC} {st : Stuckness}
    {GF : BundledGFunctors} [instBase : LLBC.Iris.LLBCBaseGS hlc GF]
    {lp : LinkedProg EmptyE}
    (hadt : lp.adtEnv (hlc := hlc) (GF := GF) = intListAdtEnv)
    (hfind : lp.fnEnv "list_index" = some listIndexExtern.fSem) :
    ExternFnBodySound st (fun _ => MagicSpecs.empty (hlc := hlc) (GF := GF)) lp listIndexExtern := by
  refine externFnBodySound_binary_shr_plain (hlc := hlc) (st := st) (GF := GF)
    (MSpecs := fun _ => MagicSpecs.empty) (ef := listIndexExtern) (fLean := listIndexFn) hfind (hbody := ?_)
  intro instGS γt E hsub i hi_fn hi_fd xs_arg idx_arg ℓ_pl F_in q v_in a vs_idx v_idx
    hi_pls hi_ll hi_hvs hi_shr hp_in hsz_in hp_idx calleeEnv b_xs b_idx localBlocks' retBlock hlb hlu
  letI := instGS
  let instPLGS : PL.Iris.PLGS hlc GF := instGS.toLLBCBaseGS.toPLGS
  let instInv : _root_.Iris.InvGS_gen hlc GF := instGS.toLLBCBaseGS.toPLGS.invGS
  letI : HasMagicSpecs GF EmptyE := { mspecs := @MagicSpecs.empty hlc GF instBase.toPLGS.invGS EmptyE }
  have hpl_eq : instPLGS = instBase.toPLGS := rfl
  have hinv_eq : instInv = instBase.toPLGS.invGS := rfl
  change List Int at xs_arg
  change Int at idx_arg
  rcases localBlocks' with _ | ⟨b_cond, _ | ⟨b_len, _ | ⟨b_cur, _ | ⟨b_rem, _ | _⟩⟩⟩⟩ <;> try cases hlb
  have hxs : calleeEnv "xs" = some b_xs := by
    simpa [listIndexExtern, ExternFun.ofFnLean, listIndexPLDecl, PL.lookupVarBlock] using hlu "xs"
  have hidx : calleeEnv "idx" = some b_idx := by
    simpa [listIndexExtern, ExternFun.ofFnLean, listIndexPLDecl, PL.lookupVarBlock] using hlu "idx"
  have hcond : calleeEnv "cond" = some b_cond := by
    simpa [listIndexExtern, ExternFun.ofFnLean, listIndexPLDecl, PL.lookupVarBlock] using hlu "cond"
  have hlen_v : calleeEnv "len" = some b_len := by
    simpa [listIndexExtern, ExternFun.ofFnLean, listIndexPLDecl, PL.lookupVarBlock] using hlu "len"
  have hcur : calleeEnv "cur" = some b_cur := by
    simpa [listIndexExtern, ExternFun.ofFnLean, listIndexPLDecl, PL.lookupVarBlock] using hlu "cur"
  have hrem : calleeEnv "rem" = some b_rem := by
    simpa [listIndexExtern, ExternFun.ofFnLean, listIndexPLDecl, PL.lookupVarBlock] using hlu "rem"
  have hret : calleeEnv "ret" = some retBlock := by
    simpa [listIndexExtern, ExternFun.ofFnLean, listIndexPLDecl, PL.lookupVarBlock] using hlu "ret"
  cases hp_idx
  have hbase_eq : instGS.toLLBCBaseGS.toLLBCBaseGpreS = instBase.toLLBCBaseGpreS := rfl
  iintro _ _ #Haddr Hshr_cells Hrem Hown_idx Hwp Hret_sz Hret_sl Hbxs_sz Hbxs_sl Hbidx_sz Hbidx_sl Hlocs
  ihave #Haddr : (@LLBC.Iris.loanAddrTok hlc GF
      (inferInstance : LLBC.Iris.LLBCGS hlc GF).toLLBCBaseGS.toLLBCBaseGpreS ℓ_pl a) $$ []
  · iapply (addr_base_cast instBase.toLLBCBaseGpreS _ hbase_eq.symm) $$ Haddr
  irevert Hown_idx; unfold LLBC.Iris.ownVal
  dsimp only [LLBC.Iris.HasValConcretizes, LLBC.Iris.ownValCellsNoAddr, PL.compileLit]
  iintro ⟨%hvs_idx, _⟩
  subst hvs_idx
  ihave Hpl :
      ((retBlock ↦sz 1) ∗ (⟨retBlock, 0⟩ ↦slice [.bot]) ∗
       PL.Iris.ownBlocks
         [(b_xs, [.ptr a]), (b_idx, [.lit (.int idx_arg)]),
          (b_cond, [.bot]), (b_len, [.bot]), (b_cur, [.bot]), (b_rem, [.bot])]) $$
      [Hret_sz Hret_sl Hbxs_sz Hbxs_sl Hbidx_sz Hbidx_sl Hlocs]
  · rw [hpl_eq, show listIndexExtern.plDecl.retSz = 1 from rfl]
    dsimp only [listIndexExtern, ExternFun.ofFnLean, listIndexPLDecl, List.zipWith, List.map, List.replicate,
      PL.compileLit]
    simp only [PL.Iris.ownBlocks_cons, PL.Iris.ownBlocks_nil, List.zip_cons_cons, List.zip_nil_left,
      List.length_singleton]
    iframe Hret_sz Hret_sl Hbxs_sz Hbxs_sl Hbidx_sz Hbidx_sl Hlocs
  icases Hpl with ⟨Hret_sz, Hret_sl, Hown⟩
  have hfd_stub : i.fd = listIndexSig.toSymbolicStub := by rw [hi_fd]; rfl
  have hv_eq : i.arg_llbcs = [.borrowShr ℓ_pl, .lit (.int idx_arg)] := by
    rw [hi_ll]
  dsimp only [listIndexExtern, ExternFun.ofFnLean, listIndexPLDecl]
  iapply LLBC.Iris.lwp_of_wp
  by_cases hneg : idx_arg < 0
  · irevert Hwp; dsimp only [listIndexFn]; erw [cast_eq]; simp only [hneg, ↓reduceIte]; erw [ITree.Iris.wpWith_panic]; iintro Hwp
    iapply (wp_listIndexBody_neg hneg hidx hcond) $$ Hret_sz Hret_sl Hown
    iapply _root_.Iris.BI.later_intro; unfold funSpecPost; dsimp only
    iapply (fupd_inv_cast _ _ hinv_eq.symm) $$ Hwp
  · have hnonneg : 0 ≤ idx_arg := by omega
    icases (shrValCells_intList_elim (hlc := hlc) (GF := GF) hadt hp_in) $$ Hshr_cells
      with ⟨%ptrs, ⟨%hv_in_eq, %hplen⟩, Ha_sl, Hnodes⟩
    subst hv_in_eq
    by_cases hoob : (xs_arg.length : Int) ≤ idx_arg
    · have hnone : xs_arg[idx_arg.toNat]? = none := List.getElem?_eq_none (by omega)
      irevert Hwp; dsimp only [listIndexFn]; erw [cast_eq]; simp only [hneg, ↓reduceIte, hnone]; erw [ITree.Iris.wpWith_panic]; iintro Hwp
      icases (pointsToSlice_pair_elim a (.own q) (listHeadCell ptrs)
        (.lit (.int (xs_arg.length : Int)))) $$ Ha_sl with ⟨_, Ha1⟩
      icases (PL.Iris.pointsToSlice_singleton (a.shift 1) (.own q) (.lit (.int (xs_arg.length : Int)))).mp $$ Ha1 with Ha1_c
      iapply (wp_listIndexBody_oob (q := q) (len_xs := xs_arg.length) hnonneg hoob hxs hidx hcond hlen_v)
        $$ Hret_sz Hret_sl Hown Ha1_c
      iapply _root_.Iris.BI.later_intro; unfold funSpecPost; dsimp only
      iapply (fupd_inv_cast _ _ hinv_eq.symm) $$ Hwp
    · have hlt_nat : idx_arg.toNat < xs_arg.length := by omega
      cases xs_arg with | nil => simp at hlt_nat | cons x_hd xs_tl =>
      cases ptrs with | nil => simp at hplen | cons bi_hd ptrs_tl =>
      have hplen' : ptrs_tl.length = xs_tl.length := by simpa using hplen
      have hsome : (x_hd :: xs_tl)[idx_arg.toNat]? = some ((x_hd :: xs_tl)[idx_arg.toNat]'hlt_nat) :=
        List.getElem?_eq_getElem hlt_nat
      have hwrap_index : ∀ r : Int, LLBCSharp.wrapReturnData (E := EmptyE) listIndexSig.toSymbolicStub r =
          (.lit (.int r), ([] : List (LLBCSharp.BackClosure EmptyE))) := by
        intro r; unfold LLBCSharp.wrapReturnData; split
        · rename_i hpos; cases hpos
        · dsimp only [LLBCSharp.toDataVal]; erw [cast_eq]; rfl
      irevert Hwp; dsimp only [listIndexFn]; erw [cast_eq]; simp only [hneg, ↓reduceIte, hsome]; erw [wpWith_ret, hwrap_index]; iintro Hwp
      ihave Hwp : (|={E}=> i.Ψ_itree (LLBCSharp.DataVal.lit (.int ((x_hd :: xs_tl)[idx_arg.toNat]'hlt_nat)), [])) $$ [Hwp]
      · iapply (fupd_inv_cast _ _ hinv_eq.symm) $$ Hwp
      have hshr_eq' : i.shrArgs = [(0, ℓ_pl, F_in,
          .adtShr intListSpec (LLBC.toModelVal (.list .int) (x_hd :: xs_tl))
            (LLBC.toModelVal (.list .nat) (bi_hd :: ptrs_tl)))] := by
        rw [hi_shr]
      iapply (listIndex_externFnBodySound_ok hadt hfd_stub hnonneg hlt_nat hplen'
        hv_eq hshr_eq' hxs hidx hcond hlen_v hcur hrem hret)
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
  let b_back : LLBCSharp.BackClosure EmptyE :=
    LLBCSharp.wrapBackClosure [LLBCSharp.DataTy.int] [LLBCSharp.DataTy.adt "IntList" (.list .int)]
      (fun x' => .ret (xs.set k x'))
  iintro #Haddr_pl #Haddr_ret Ha_sl Hclose
  dsimp only [ConcreteAbsInterpG]
  isplit
  · iintro _ Hraw; imodintro; iexact Hraw
  iintro %loanHVs %Φ_panic %Ψ %hlen_l Hwp Hloans _
  rcases loanHVs with _ | ⟨hv, _ | _⟩ <;> try cases hlen_l
  irevert Hloans; rw [absMutLoanInputs.eq_def]; dsimp only
  iintro ⟨⟨%v_in, Hmut, %hown_in⟩, _⟩
  obtain ⟨x', rfl, rfl⟩ : ∃ x' : Int, v_in = .lit (.int x') ∧ hv = .lit (.int x') := by
    cases hown_in with | int x' => exact ⟨x', rfl, rfl⟩
  have hb_eq : b_back [LLBCSharp.DataVal.lit (.int x')] =
      ITree.ret [.adt "IntList" (LLBC.toModelVal (.list .int) (xs.set k x'))] := by
    dsimp only [b_back]
    change LLBCSharp.wrapBackClosure [LLBCSharp.DataTy.int] [LLBCSharp.DataTy.adt "IntList" (.list .int)]
        (fun x' => .ret (xs.set k x')) (LLBCSharp.toDataTupleD [LLBCSharp.DataTy.int] x') = _
    rw [LLBCSharp.wrapBackClosure_toDataTupleD, ITree.bind_ret]; rfl
  irevert Hwp; dsimp only [wpMWith]; dsimp only [b_back] at hb_eq; rw [hb_eq, wpWith_ret]; iintro HΨ
  irevert Hmut; unfold LLBC.Iris.mutLoanTok; dsimp only [id]; iintro ⟨%a_r, #Haddr_r', Hcells_r⟩
  icases (LLBC.Iris.loanAddrTok_agree_wand) $$ Haddr_ret Haddr_r' with %ha_eq; subst ha_eq
  irevert Hcells_r; rw [LLBC.Iris.ownValCells.eq_def]; dsimp only [PL.compileLit]; iintro Hcell_x'
  ihave Hnodes' : listNodes 1 (xs.set k x') ptrs $$ [Hclose Hcell_x']
  · iapply Hclose $$ %x' Hcell_x'
  imod HΨ; imodintro
  iexists [.adt "IntList" (LLBC.toModelVal (.list .int) (xs.set k x'))]
  isplitl []; · ipureintro; rfl
  iframe HΨ
  have hplen' : ptrs.length = (xs.set k x').length := by rw [List.length_set]; exact hplen
  isplitl [Ha_sl Hnodes']
  · let v_out : LLBC.Val :=
      .adt intListSpec (LLBC.toModelVal (.list .int) (xs.set k x'))
        (LLBC.toModelVal (.list .nat) ptrs)
        [listHeadCell ptrs, .lit (.int ((xs.set k x').length : Int))]
    rw [absMutBorrowOutputs.eq_def]; dsimp only
    isplitl [Ha_sl Hnodes']
    · iexists v_out
      isplitl [Ha_sl Hnodes']
      · dsimp only [id, LLBC.Iris.mutLoanTok]
        iexists a; iframe Haddr_pl
        iapply (ownValCells_intList_intro hadt hplen') $$ [Ha_sl] Hnodes'
        simp only [List.length_set]; iexact Ha_sl
      · ipureintro; exact OwnPlainValTy.adt (LLBC.toModelVal_hasTy _ _) rfl
    · rw [absMutBorrowOutputs.eq_def]; dsimp only; ipureintro; trivial
  · unfold rawShrTokBag; ipureintro; trivial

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
      (|={E}=> i.Ψ_itree (.lit (.int ((x_hd :: xs_tl)[idx_arg.toNat]'hlt_nat)),
        [@LLBCSharp.wrapBackClosure EmptyE [LLBCSharp.DataTy.int] [LLBCSharp.DataTy.adt "IntList" (.list .int)]
          (fun x' => .ret ((x_hd :: xs_tl).set idx_arg.toNat x'))])) -∗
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
  iapply _root_.Iris.BI.later_intro
  icases (listNodes_zipper 1 idx_arg.toNat (x_hd :: xs_tl) (bi_hd :: ptrs_tl)
      hplen_full hlt_nat) $$ Hnodes with ⟨Hk, Hclose⟩
  have hidx_lt : idx_arg.toNat < (bi_hd :: ptrs_tl).length := by rw [hplen_full]; exact hlt_nat
  imod (LLBC.Iris.loanAddrTok_alloc ⟨(bi_hd :: ptrs_tl)[idx_arg.toNat]'hidx_lt, 0⟩)
    with ⟨%ℓ_ret, #Haddr_ret⟩
  imodintro
  let x_res := (x_hd :: xs_tl)[idx_arg.toNat]'hlt_nat
  have hregs : i.fd.regions = [0] := by rw [hfd]; rfl
  have hmut : i.fd.hasMutSignature = Bool.true := by rw [hfd]; rfl
  have hret_ty : i.fd.retTy = LLBCSharp.Ty.refMut 0 LLBCSharp.Ty.int := by rw [hfd]; rfl
  iapply (extern_post_mut_0 (.borrowMut ℓ_ret (.lit (.int x_res))) (.lit (.int x_res))
    (LLBCSharp.wrapBackClosure [LLBCSharp.DataTy.int] [LLBCSharp.DataTy.adt "IntList" (.list .int)]
      (fun x' => .ret ((x_hd :: xs_tl).set idx_arg.toNat x')))
    hregs hmut (by rw [hret_ty]; rfl) rfl rfl (by rw [hret_ty]; rfl)
    (by rw [hret_ty]; exact TyMatchesLLBC.«mut» rfl (by constructor))
    (by rw [hret_ty]; rfl)) $$ [Hk] Hwp [Ha_back' Hclose]
  · unfold LLBC.Iris.ownVal
    dsimp only [LLBC.Iris.HasValConcretizes, LLBC.Iris.ownValCellsNoAddr]
    isplit
    · iexists ⟨(bi_hd :: ptrs_tl)[idx_arg.toNat]'hidx_lt, 0⟩
      isplitl []; · iexact Haddr_ret
      · ipureintro; rfl
    · iexists ⟨(bi_hd :: ptrs_tl)[idx_arg.toNat]'hidx_lt, 0⟩
      isplitl []; · iexact Haddr_ret
      · rw [LLBC.Iris.ownValCells.eq_def]; dsimp only [PL.compileLit]; iexact Hk
  · rw [hfd, hv_eq, hshr_nil]
    dsimp only [listIndexMutSig, LLBC.FunSig.toSymbolicStub, LLBCSharp.toSymbolicTy,
      List.map, List.zip_cons_cons, List.zip_nil_left, Bool.not_false]
    rw [show LLBCSharp.IrisWP.llbcLoansAt 0 (LLBCSharp.Ty.refMut 0 LLBCSharp.Ty.int)
          (.borrowMut ℓ_ret (.lit (.int x_res))) = [(ℓ_ret, LLBCSharp.Ty.int)] from rfl,
        show List.flatMap (fun q : (String × LLBCSharp.Ty) × LLBC.Val =>
              LLBCSharp.IrisWP.llbcLoansAt 0 q.1.2 q.2)
            [(("xs", LLBCSharp.Ty.refMut 0 (LLBCSharp.Ty.adt intListSpec)),
                .borrowMut ℓ_pl v_in_llbc),
             (("idx", LLBCSharp.Ty.int), .lit (.int idx_arg))] = [(ℓ_pl, LLBCSharp.Ty.adt intListSpec)] from rfl,
        show LLBCSharp.IrisWP.shrTokAt (0 : LLBC.RegionVar) ([] : List _) = [] from rfl]
    simp only [Bool.not_false]
    iapply (listIndexMutBack_concreteAbsInterpG hadt hlt_nat hplen_full)
      $$ Haddr Haddr_ret Ha_back' Hclose

theorem listIndexMut_externFnBodySound {hlc : HasLC} {st : Stuckness}
    {GF : BundledGFunctors} [instBase : LLBC.Iris.LLBCBaseGS hlc GF]
    {lp : LinkedProg EmptyE}
    (hadt : lp.adtEnv (hlc := hlc) (GF := GF) = intListAdtEnv)
    (hfind : lp.fnEnv "list_index_mut" = some listIndexMutExtern.fSem) :
    ExternFnBodySound st (fun _ => MagicSpecs.empty (hlc := hlc) (GF := GF)) lp listIndexMutExtern := by
  refine externFnBodySound_binary_mut_plain (hlc := hlc) (st := st) (GF := GF)
    (MSpecs := fun _ => MagicSpecs.empty) (ef := listIndexMutExtern) (fLean := listIndexMutFn) hfind (hbody := ?_)
  intro instGS γt E hsub i hi_fn hi_fd xs_arg idx_arg ℓ_pl v_in_llbc a vs_idx v_idx
    hi_pls hi_ll hi_hvs hi_shr hp_in hp_idx calleeEnv b_xs b_idx localBlocks' retBlock hlb hlu
  letI := instGS
  let instPLGS : PL.Iris.PLGS hlc GF := instGS.toLLBCBaseGS.toPLGS
  let instInv : _root_.Iris.InvGS_gen hlc GF := instGS.toLLBCBaseGS.toPLGS.invGS
  letI : HasMagicSpecs GF EmptyE := { mspecs := @MagicSpecs.empty hlc GF instBase.toPLGS.invGS EmptyE }
  have hpl_eq : instPLGS = instBase.toPLGS := rfl
  have hinv_eq : instInv = instBase.toPLGS.invGS := rfl
  change List Int at xs_arg
  change Int at idx_arg
  rcases localBlocks' with _ | ⟨b_cond, _ | ⟨b_len, _ | ⟨b_cur, _ | ⟨b_rem, _ | _⟩⟩⟩⟩ <;> try cases hlb
  have hxs : calleeEnv "xs" = some b_xs := by
    simpa [listIndexMutExtern, ExternFun.ofFnLean, listIndexMutPLDecl, PL.lookupVarBlock] using hlu "xs"
  have hidx : calleeEnv "idx" = some b_idx := by
    simpa [listIndexMutExtern, ExternFun.ofFnLean, listIndexMutPLDecl, PL.lookupVarBlock] using hlu "idx"
  have hcond : calleeEnv "cond" = some b_cond := by
    simpa [listIndexMutExtern, ExternFun.ofFnLean, listIndexMutPLDecl, PL.lookupVarBlock] using hlu "cond"
  have hlen_v : calleeEnv "len" = some b_len := by
    simpa [listIndexMutExtern, ExternFun.ofFnLean, listIndexMutPLDecl, PL.lookupVarBlock] using hlu "len"
  have hcur : calleeEnv "cur" = some b_cur := by
    simpa [listIndexMutExtern, ExternFun.ofFnLean, listIndexMutPLDecl, PL.lookupVarBlock] using hlu "cur"
  have hrem : calleeEnv "rem" = some b_rem := by
    simpa [listIndexMutExtern, ExternFun.ofFnLean, listIndexMutPLDecl, PL.lookupVarBlock] using hlu "rem"
  have hret : calleeEnv "ret" = some retBlock := by
    simpa [listIndexMutExtern, ExternFun.ofFnLean, listIndexMutPLDecl, PL.lookupVarBlock] using hlu "ret"
  cases hp_idx
  have hbase_eq : instGS.toLLBCBaseGS.toLLBCBaseGpreS = instBase.toLLBCBaseGpreS := rfl
  iintro _ _ #Haddr Hcells_xs Hown_idx Hwp Hret_sz Hret_sl Hbxs_sz Hbxs_sl Hbidx_sz Hbidx_sl Hlocs
  ihave #Haddr : (@LLBC.Iris.loanAddrTok hlc GF
      (inferInstance : LLBC.Iris.LLBCGS hlc GF).toLLBCBaseGS.toLLBCBaseGpreS ℓ_pl a) $$ []
  · iapply (addr_base_cast instBase.toLLBCBaseGpreS _ hbase_eq.symm) $$ Haddr
  irevert Hown_idx; unfold LLBC.Iris.ownVal
  dsimp only [LLBC.Iris.HasValConcretizes, LLBC.Iris.ownValCellsNoAddr, PL.compileLit]
  iintro ⟨%hvs_idx, _⟩
  subst hvs_idx
  ihave Hpl :
      ((retBlock ↦sz 1) ∗ (⟨retBlock, 0⟩ ↦slice [.bot]) ∗
       PL.Iris.ownBlocks
         [(b_xs, [.ptr a]), (b_idx, [.lit (.int idx_arg)]),
          (b_cond, [.bot]), (b_len, [.bot]), (b_cur, [.bot]), (b_rem, [.bot])]) $$
      [Hret_sz Hret_sl Hbxs_sz Hbxs_sl Hbidx_sz Hbidx_sl Hlocs]
  · rw [hpl_eq, show listIndexMutExtern.plDecl.retSz = 1 from rfl]
    dsimp only [listIndexMutExtern, ExternFun.ofFnLean, listIndexMutPLDecl, List.zipWith, List.map, List.replicate,
      PL.compileLit]
    simp only [PL.Iris.ownBlocks_cons, PL.Iris.ownBlocks_nil, List.zip_cons_cons, List.zip_nil_left,
      List.length_singleton]
    iframe Hret_sz Hret_sl Hbxs_sz Hbxs_sl Hbidx_sz Hbidx_sl Hlocs
  icases Hpl with ⟨Hret_sz, Hret_sl, Hown⟩
  have hfd_stub : i.fd = listIndexMutSig.toSymbolicStub := by rw [hi_fd]; rfl
  have hv_eq : i.arg_llbcs = [.borrowMut ℓ_pl v_in_llbc, .lit (.int idx_arg)] := by
    rw [hi_ll]
  dsimp only [listIndexMutExtern, ExternFun.ofFnLean, listIndexMutPLDecl]
  iapply LLBC.Iris.lwp_of_wp
  by_cases hneg : idx_arg < 0
  · irevert Hwp; dsimp only [listIndexMutFn]; erw [cast_eq]; simp only [hneg, ↓reduceIte]; erw [ITree.Iris.wpWith_panic]; iintro Hwp
    iapply (wp_listIndexBody_neg hneg hidx hcond) $$ Hret_sz Hret_sl Hown
    iapply _root_.Iris.BI.later_intro; unfold funSpecPost; dsimp only
    iapply (fupd_inv_cast _ _ hinv_eq.symm) $$ Hwp
  · have hnonneg : 0 ≤ idx_arg := by omega
    icases (ownValCells_intList_elim (hlc := hlc) (GF := GF) hadt hp_in) $$ Hcells_xs
      with ⟨%ptrs, %hplen, Ha_sl, Hnodes⟩
    by_cases hoob : (xs_arg.length : Int) ≤ idx_arg
    · have hnone : xs_arg[idx_arg.toNat]? = none := List.getElem?_eq_none (by omega)
      irevert Hwp; dsimp only [listIndexMutFn]; erw [cast_eq]; simp only [hneg, ↓reduceIte, hnone]; erw [ITree.Iris.wpWith_panic]; iintro Hwp
      icases (pointsToSlice_pair_elim a (.own 1) (listHeadCell ptrs)
        (.lit (.int (xs_arg.length : Int)))) $$ Ha_sl with ⟨_, Ha1⟩
      icases (PL.Iris.pointsToSlice_singleton (a.shift 1) (.own 1) (.lit (.int (xs_arg.length : Int)))).mp $$ Ha1 with Ha1_c
      iapply (wp_listIndexBody_oob (q := 1) (len_xs := xs_arg.length) hnonneg hoob hxs hidx hcond hlen_v)
        $$ Hret_sz Hret_sl Hown Ha1_c
      iapply _root_.Iris.BI.later_intro; unfold funSpecPost; dsimp only
      iapply (fupd_inv_cast _ _ hinv_eq.symm) $$ Hwp
    · have hlt_nat : idx_arg.toNat < xs_arg.length := by omega
      cases xs_arg with | nil => simp at hlt_nat | cons x_hd xs_tl =>
      cases ptrs with | nil => simp at hplen | cons bi_hd ptrs_tl =>
      have hplen' : ptrs_tl.length = xs_tl.length := by simpa using hplen
      have hsome : (x_hd :: xs_tl)[idx_arg.toNat]? = some ((x_hd :: xs_tl)[idx_arg.toNat]'hlt_nat) :=
        List.getElem?_eq_getElem hlt_nat
      have hwrap_mut : ∀ (r : Int) (k_back : Int → ITree (BaseE ⊕ₑ EmptyE) (List Int)),
          LLBCSharp.wrapReturnData (E := EmptyE) listIndexMutSig.toSymbolicStub (r, k_back) =
            (.lit (.int r), [@LLBCSharp.wrapBackClosure EmptyE [LLBCSharp.DataTy.int] [LLBCSharp.DataTy.adt "IntList" (.list .int)] k_back]) := by
        intro r k_back; unfold LLBCSharp.wrapReturnData; split
        · dsimp only [LLBCSharp.toDataVal]; erw [cast_eq]; rfl
        · rename_i hneg'; exact False.elim (hneg' rfl)
      irevert Hwp; dsimp only [listIndexMutFn]; erw [cast_eq]; simp only [hneg, ↓reduceIte, hsome]; erw [wpWith_ret, hwrap_mut]; iintro Hwp
      ihave Hwp : (|={E}=> i.Ψ_itree (LLBCSharp.DataVal.lit (.int ((x_hd :: xs_tl)[idx_arg.toNat]'hlt_nat)),
          [@LLBCSharp.wrapBackClosure EmptyE [LLBCSharp.DataTy.int] [LLBCSharp.DataTy.adt "IntList" (.list .int)]
            (fun x' => ITree.ret ((x_hd :: xs_tl).set idx_arg.toNat x'))])) $$ [Hwp]
      · iapply (fupd_inv_cast _ _ hinv_eq.symm) $$ Hwp
      iapply (listIndexMut_externFnBodySound_ok hadt hfd_stub hnonneg hlt_nat hplen'
        hv_eq hi_shr hxs hidx hcond hlen_v hcur hrem hret)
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
    listIndexFn (xs, idx) = ITree.panic := by
  simp only [listIndexFn, hneg, ↓reduceIte]

theorem listIndexFn_oob (xs : List Int) (idx : Int) (hoob : (xs.length : Int) ≤ idx) :
    listIndexFn (xs, idx) = ITree.panic := by
  by_cases hneg : idx < 0
  · simp only [listIndexFn, hneg, ↓reduceIte]
  · have hnone : xs[idx.toNat]? = none := List.getElem?_eq_none (by omega)
    simp only [listIndexFn, hneg, ↓reduceIte, hnone]

theorem listIndexFn_neg_one (xs : List Int) : listIndexFn (xs, -1) = ITree.panic :=
  listIndexFn_neg xs (-1) (by omega)

theorem listIndexFn_len (xs : List Int) : listIndexFn (xs, xs.length) = ITree.panic :=
  listIndexFn_oob xs xs.length (by omega)

theorem listIndexMutFn_neg (xs : List Int) (idx : Int) (hneg : idx < 0) :
    listIndexMutFn (xs, idx) = ITree.panic := by
  simp only [listIndexMutFn, hneg, ↓reduceIte]

theorem listIndexMutFn_oob (xs : List Int) (idx : Int) (hoob : (xs.length : Int) ≤ idx) :
    listIndexMutFn (xs, idx) = ITree.panic := by
  by_cases hneg : idx < 0
  · simp only [listIndexMutFn, hneg, ↓reduceIte]
  · have hnone : xs[idx.toNat]? = none := List.getElem?_eq_none (by omega)
    simp only [listIndexMutFn, hneg, ↓reduceIte, hnone]

theorem listIndexMutFn_neg_one (xs : List Int) : listIndexMutFn (xs, -1) = ITree.panic :=
  listIndexMutFn_neg xs (-1) (by omega)

theorem listIndexMutFn_len (xs : List Int) : listIndexMutFn (xs, xs.length) = ITree.panic :=
  listIndexMutFn_oob xs xs.length (by omega)

theorem wp_bump_at {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF]
    (xs : List Int) (idx delta : Int) (hnonneg : 0 ≤ idx) (hk : idx.toNat < xs.length) :
    ⊢@{IProp GF} wpPure ⊤ (bump_at (xs, idx, delta))
      (fun res => iprop(⌜res.1 = ()⌝ ∗
        wpPure ⊤ (res.2 ()) (fun xs' => iprop(⌜xs' = xs.set idx.toNat (xs[idx.toNat]'hk + delta)⌝)))) := by
  dsimp only [bump_at, listIndexMutFn]
  have hnotneg : ¬(idx < 0) := by omega
  have hsome : xs[idx.toNat]? = some (xs[idx.toNat]'hk) := List.getElem?_eq_getElem hk
  simp only [hnotneg, hsome, ↓reduceIte]
  wp_simp
  repeat wp_step_later
  rw [wpPure_ret]
  imodintro
  isplitl []
  · ipureintro; trivial
  · wp_pures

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
  iapply (wpWith_wand (Φ₁ := fun res => iprop(⌜res.1 = ()⌝ ∗
      wpPure ⊤ (res.2 ()) (fun xs' =>
        iprop(⌜xs' = ([10, 20, 12] : List Int).set (1 : Int).toNat
          (([10, 20, 12] : List Int)[(1 : Int).toNat]'hk1 + 100)⌝)))))
  · iintro %res ⟨_, Hback⟩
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
  refine LLBCSharp.BorrowChecksITree.to_borrowChecksSem ?_
  refine LLBCSharp.BorrowChecksITree.congr_fnEnv_called (fun fn hmem => ?_)
    sum_pop_all_borrow_checks
  have heq : (LLBCSharp.toSymbolicFunDecl sumPopAllDecl).body.calledFuns =
      ["list_pop_front"] := by decide
  rw [heq] at hmem
  rcases List.mem_singleton.mp hmem with rfl
  rfl

theorem bumpAt_borrowChecksSem :
    LLBCSharp.BorrowChecksSem linkedProg.toSymbolicProg linkedProg.fnEnv
      (LLBCSharp.toSymbolicFunDecl bumpAtDecl)
      (LLBCSharp.wrapFnToSem (LLBCSharp.toSymbolicFunDecl bumpAtDecl) bump_at) := by
  refine LLBCSharp.BorrowChecksITree.to_borrowChecksSem ?_
  refine LLBCSharp.BorrowChecksITree.congr_fnEnv_called (fun fn hmem => ?_)
    bump_at_borrow_checks
  have heq : (LLBCSharp.toSymbolicFunDecl bumpAtDecl).body.calledFuns =
      ["list_index_mut"] := by decide
  rw [heq] at hmem
  rcases List.mem_singleton.mp hmem with rfl
  rfl

theorem main_borrowChecksSem :
    LLBCSharp.BorrowChecksSem linkedProg.toSymbolicProg linkedProg.fnEnv
      (LLBCSharp.toSymbolicFunDecl mainDecl)
      (LLBCSharp.wrapFnToSem (LLBCSharp.toSymbolicFunDecl mainDecl) main) := by
  refine LLBCSharp.BorrowChecksITree.to_borrowChecksSem ?_
  refine LLBCSharp.BorrowChecksITree.congr_fnEnv_called (fun fn hmem => ?_)
    main_borrow_checks
  have hall : ∀ x ∈ (LLBCSharp.toSymbolicFunDecl mainDecl).body.calledFuns,
      x = "list_nil" ∨ x = "list_cons" ∨ x = "list_index" ∨ x = "bump_at" ∨
      x = "sum_pop_all" ∨ x = "list_len" := by decide
  rcases hall fn hmem with rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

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
