import LeanDev.LinkedProg
import LeanDev.Elab.CompileLLBC
import LeanDev.Examples.Utils

namespace LeanDev.LLBC.UnsafeExternIntList

open LeanDev
open LeanDev.ITree LeanDev.ITree.Iris
open LeanDev.LLBC Ergonomics
open LeanDev.LLBCSharp.IrisWP
open _root_.Iris _root_.Iris.BI _root_.Iris.ProofMode

/-!
## Example: Unsafe External Singly-Linked Integer List (`ExternTy.intList` / `List Int`)
Demonstrates proving unsafe low-level `PL` pointer/heap-allocation functions sound against pure
`List Int` `ITree` specifications with linear/fractional `!Copy` `externHeap` ownership, then
verifying safe `LLBC` clients via `#compile_llbc` and obtaining end-to-end Iris `.NotStuck`
`PL` adequacy:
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

def listNilSig : FunSig :=
  { name := "list_nil", regions := [], params := [], retTy := .extern .intList }

def listConsSig : FunSig :=
  { name := "list_cons", regions := [], params := [("x", .int), ("xs", .extern .intList)],
    retTy := .extern .intList }

def listLenSig : FunSig :=
  { name := "list_len", regions := [0], params := [("xs", .ref 0 (.extern .intList))],
    retTy := .int }

def listPopFrontSig : FunSig :=
  { name := "list_pop_front", regions := [0], params := [("xs", .refMut 0 (.extern .intList))],
    retTy := .sum .unit .int }

def listIndexSig : FunSig :=
  { name := "list_index", regions := [0],
    params := [("xs", .ref 0 (.extern .intList)), ("idx", .int)],
    retTy := .ref 0 .int }

def listIndexMutSig : FunSig :=
  { name := "list_index_mut", regions := [0],
    params := [("xs", .refMut 0 (.extern .intList)), ("idx", .int)],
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

def XS_BUMP : TypedVar := Var.of "xs" (.refMut 0 (.extern .intList))
def IDX_BUMP : TypedVar := Var.of "idx" .int
def DELTA_BUMP : TypedVar := Var.of "delta" .int
def M_BUMP : TypedVar := Var.of "m" (.refMut 0 (.extern .intList))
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

def XS_SUM : TypedVar := Var.of "xs" (.refMut 0 (.extern .intList))
def R_SUM : TypedVar := Var.of "r" (.refMut 0 (.extern .intList))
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

def XS_MAIN : TypedVar := Var.of "xs" (.extern .intList)
def XS1_MAIN : TypedVar := Var.of "xs1" (.extern .intList)
def XS2_MAIN : TypedVar := Var.of "xs2" (.extern .intList)
def XS3_MAIN : TypedVar := Var.of "xs3" (.extern .intList)
def R1_MAIN : TypedVar := Var.of "r1" (.ref 0 (.extern .intList))
def R2_MAIN : TypedVar := Var.of "r2" (.ref 0 (.extern .intList))
def E0_MAIN : TypedVar := Var.of "e0" (.ref 0 .int)
def E2_MAIN : TypedVar := Var.of "e2" (.ref 0 .int)
def SUM02_MAIN : TypedVar := Var.of "sum02" .int
def C_MAIN : TypedVar := Var.of "c" .bool
def M_MAIN : TypedVar := Var.of "m" (.refMut 0 (.extern .intList))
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
    safeFnEnv := safeFnEnv }

end Definitions

section Soundness

theorem listNil_wellFormed : listNilExtern.WellFormed := ⟨⟨rfl, rfl, rfl, by decide⟩, by decide⟩
theorem listCons_wellFormed : listConsExtern.WellFormed := ⟨⟨rfl, rfl, rfl, by decide⟩, by decide⟩
theorem listLen_wellFormed : listLenExtern.WellFormed := ⟨⟨rfl, rfl, rfl, by decide⟩, by decide⟩
theorem listPopFront_wellFormed : listPopFrontExtern.WellFormed := ⟨⟨rfl, rfl, rfl, by decide⟩, by decide⟩
theorem listIndex_wellFormed : listIndexExtern.WellFormed := ⟨⟨rfl, rfl, rfl, by decide⟩, by decide⟩
theorem listIndexMut_wellFormed : listIndexMutExtern.WellFormed := ⟨⟨rfl, rfl, rfl, by decide⟩, by decide⟩

private theorem llbcInv_extract_anon_borrowMut_intList {hlc : HasLC} {E : CoPset}
    {GF : BundledGFunctors} [LLBC.Iris.LLBCGS hlc GF]
    (hsub : ↑LLBC.Iris.llbcN ⊆ E) {u : LLBC.Unnamed} {ℓ : LLBC.Loan} {a : PL.Addr}
    {xs : List Int} {ptrs : List PL.BlockId} :
    ⊢@{IProp GF}
      LLBC.Iris.LLBCInv -∗
      (u ↦anon (LLBC.Val.borrowMut ℓ (.extern .intList (.intList xs) ptrs))) -∗
      (ℓ ↦addr a) ={E}=∗
        (u ↦anon (LLBC.Val.rawPtr 0 0)) ∗
        (ℓ ↦addr a) ∗
        (∃ vs, ⌜LLBC.Iris.ExternStack .intList (.intList xs) ptrs vs⌝ ∗ a ↦slice vs) ∗
        LLBC.Iris.externHeap 1 .intList (.intList xs) ptrs := by
  iintro Hinv Hu Haddr
  iapply (LLBC.Iris.llbcInv_open hsub
    (P := iprop((u ↦anon (LLBC.Val.borrowMut ℓ (.extern .intList (.intList xs) ptrs))) ∗ (ℓ ↦addr a))) ?_)
    $$ Hinv [Hu Haddr]
  · unfold LLBC.Iris.LLBCInvBody LLBC.Iris.ownAddrMap LLBC.Iris.pointsToAnon
    iintro ⟨%Ω, %m_addr, %addrof, %hwf, Hloc_auth, ⟨Haddr_auth, Haddr_map⟩, Hcells⟩ ⟨Hu, Haddr⟩
    icases (LLBC.Iris.pointsToLoc_lookup) $$ Hloc_auth Hu with %hget_u
    icases (LLBC.Iris.loanAddrTok_lookup) $$ Haddr_auth Haddr with %hget_ℓ
    have haddr_eq : addrof ℓ = a := hwf.addr_sound ℓ a hget_ℓ
    icases (LLBC.Iris.ownStateCells_insert_acc hget_u) $$ Hcells with ⟨Hloc_u, Hclose_cells⟩
    irevert Hloc_u
    unfold LLBC.Iris.locCells LLBC.Iris.valCellsOpt LLBC.Iris.RtLoc.toAddr? LLBC.Iris.valCellsNoAddr
    dsimp only
    rw [haddr_eq, LLBC.Iris.valCells_extern]
    iintro Hloc_u
    icases Hloc_u with ⟨Hsz, Hstack, Hheap⟩
    imod (LLBC.Iris.pointsToLoc_update (.rawPtr 0 0)) $$ Hloc_auth Hu with ⟨Hloc_auth', Hu'⟩
    ihave Hcells' : LLBC.Iris.ownStateCells addrof (Ω.set (.anon u) (.rawPtr 0 0)) $$ [Hsz Hclose_cells]
    · iapply Hclose_cells
      dsimp only [LLBC.Val.sizeof]
      iframe Hsz
    have hwf' : LLBC.Iris.LLBCInvWF (Ω.set (.anon u) (.rawPtr 0 0)) m_addr addrof :=
      hwf.update_loc rfl
    imodintro
    isplitl [Hloc_auth' Haddr_auth Haddr_map Hcells']
    · iexists (Ω.set (.anon u) (.rawPtr 0 0)), m_addr, addrof
      iframe Hloc_auth' Haddr_auth Haddr_map Hcells'
      ipureintro; exact hwf'
    · iframe Hu' Haddr Hstack Hheap
  · iframe Hu Haddr

private theorem llbcInv_extract_anon_intList {hlc : HasLC} {E : CoPset}
    {GF : BundledGFunctors} [LLBC.Iris.LLBCGS hlc GF]
    (hsub : ↑LLBC.Iris.llbcN ⊆ E) {u : LLBC.Unnamed}
    {xs : List Int} {ptrs : List PL.BlockId} :
    ⊢@{IProp GF}
      LLBC.Iris.LLBCInv -∗
      (u ↦anon (LLBC.Val.extern .intList (.intList xs) ptrs)) ={E}=∗
        (u ↦anon (LLBC.Val.rawPtr 0 0)) ∗
        LLBC.Iris.externHeap 1 .intList (.intList xs) ptrs := by
  iintro Hinv Hu
  iapply (LLBC.Iris.llbcInv_open hsub
    (P := iprop(u ↦anon (LLBC.Val.extern .intList (.intList xs) ptrs))) ?_) $$ Hinv Hu
  unfold LLBC.Iris.LLBCInvBody LLBC.Iris.pointsToAnon
  iintro ⟨%Ω, %m_addr, %addrof, %hwf, Hloc_auth, Haddr, Hcells⟩ Hu
  icases (LLBC.Iris.pointsToLoc_lookup) $$ Hloc_auth Hu with %hget_u
  icases (LLBC.Iris.ownStateCells_insert_acc hget_u) $$ Hcells with ⟨Hloc_u, Hclose_cells⟩
  irevert Hloc_u
  unfold LLBC.Iris.locCells LLBC.Iris.valCellsOpt LLBC.Iris.RtLoc.toAddr? LLBC.Iris.valCellsNoAddr
  dsimp only
  iintro ⟨Hsz, Hheap⟩
  imod (LLBC.Iris.pointsToLoc_update (.rawPtr 0 0)) $$ Hloc_auth Hu with ⟨Hloc_auth', Hu'⟩
  ihave Hcells' : LLBC.Iris.ownStateCells addrof (Ω.set (.anon u) (.rawPtr 0 0)) $$ [Hclose_cells]
  · iapply Hclose_cells
    unfold LLBC.Iris.locSizeTok
    isplit <;> (ipureintro; trivial)
  have hwf' : LLBC.Iris.LLBCInvWF (Ω.set (.anon u) (.rawPtr 0 0)) m_addr addrof :=
    hwf.update_loc rfl
  imodintro
  isplitl [Hloc_auth' Haddr Hcells']
  · iexists (Ω.set (.anon u) (.rawPtr 0 0)), m_addr, addrof
    iframe Hloc_auth' Haddr Hcells'
    ipureintro; exact hwf'
  · iframe Hu' Hheap

private theorem llbcInv_restore_anon_borrowMut_intList {hlc : HasLC} {E : CoPset}
    {GF : BundledGFunctors} [LLBC.Iris.LLBCGS hlc GF]
    (hsub : ↑LLBC.Iris.llbcN ⊆ E) {u : LLBC.Unnamed} {ℓ : LLBC.Loan} {a : PL.Addr}
    {xs' : List Int} {ptrs' : List PL.BlockId} :
    ⊢@{IProp GF}
      LLBC.Iris.LLBCInv -∗
      (u ↦anon (LLBC.Val.rawPtr 0 0)) -∗
      (ℓ ↦addr a) -∗
      (∃ vs, ⌜LLBC.Iris.ExternStack .intList (.intList xs') ptrs' vs⌝ ∗ a ↦slice vs) -∗
      LLBC.Iris.externHeap 1 .intList (.intList xs') ptrs' ={E}=∗
        (u ↦anon (LLBC.Val.borrowMut ℓ (.extern .intList (.intList xs') ptrs'))) ∗
        (ℓ ↦addr a) := by
  iintro Hinv Hu Haddr Hstack Hheap
  iapply (LLBC.Iris.llbcInv_open hsub
    (P := iprop((u ↦anon (LLBC.Val.rawPtr 0 0)) ∗ (ℓ ↦addr a) ∗
      (∃ vs, ⌜LLBC.Iris.ExternStack .intList (.intList xs') ptrs' vs⌝ ∗ a ↦slice vs) ∗
      LLBC.Iris.externHeap 1 .intList (.intList xs') ptrs')) ?_) $$
    Hinv [Hu Haddr Hstack Hheap]
  · unfold LLBC.Iris.LLBCInvBody LLBC.Iris.ownAddrMap LLBC.Iris.pointsToAnon
    iintro ⟨%Ω, %m_addr, %addrof, %hwf, Hloc_auth, ⟨Haddr_auth, Haddr_map⟩, Hcells⟩ ⟨Hu, Haddr, Hstack, Hheap⟩
    icases (LLBC.Iris.pointsToLoc_lookup) $$ Hloc_auth Hu with %hget_u
    icases (LLBC.Iris.loanAddrTok_lookup) $$ Haddr_auth Haddr with %hget_ℓ
    have haddr_eq : addrof ℓ = a := hwf.addr_sound ℓ a hget_ℓ
    icases (LLBC.Iris.ownStateCells_insert_acc hget_u) $$ Hcells with ⟨Hloc_u, Hclose_cells⟩
    irevert Hloc_u
    unfold LLBC.Iris.locCells LLBC.Iris.valCellsOpt LLBC.Iris.RtLoc.toAddr? LLBC.Iris.valCellsNoAddr
    iintro Hloc_u
    icases Hloc_u with ⟨Hsz, _⟩
    let v' : LLBC.Val := LLBC.Val.borrowMut ℓ (.extern .intList (.intList xs') ptrs')
    imod (LLBC.Iris.pointsToLoc_update v') $$ Hloc_auth Hu with ⟨Hloc_auth', Hu'⟩
    ihave Hcells' : LLBC.Iris.ownStateCells addrof (Ω.set (.anon u) v') $$ [Hsz Hstack Hheap Hclose_cells]
    · iapply Hclose_cells
      dsimp only [v', LLBC.Val.sizeof]
      iframe Hsz
      rw [haddr_eq, LLBC.Iris.valCells_extern]
      iframe Hstack Hheap
    have hwf' : LLBC.Iris.LLBCInvWF (Ω.set (.anon u) v') m_addr addrof :=
      hwf.update_loc rfl
    imodintro
    isplitl [Hloc_auth' Haddr_auth Haddr_map Hcells']
    · iexists (Ω.set (.anon u) v'), m_addr, addrof
      iframe Hloc_auth' Haddr_auth Haddr_map Hcells'
      ipureintro; exact hwf'
    · iframe Hu' Haddr
  · iframe Hu Haddr Hstack Hheap

private theorem wp_callWrap_twp {hlc : HasLC} {st : Stuckness} {E : CoPset}
    {GF : BundledGFunctors} [PL.Iris.PLGS hlc GF]
    {lbs : List PL.BlockId} {retBlock : PL.BlockId} {retSz : Nat}
    {e : PL.Iris.Expr} {Φ : PL.Iris.RtVal → IProp GF} :
    ⊢@{IProp GF}
      WP e @ st ; E [{ v, WP (PL.Iris.Expr.callWrap lbs retBlock retSz (.val v)) @ st ; E {{ Φ }} }] -∗
      WP (PL.Iris.Expr.callWrap lbs retBlock retSz e) @ st ; E {{ Φ }} := by
  iintro H
  have hb : PL.Iris.Expr.callWrap lbs retBlock retSz e =
      (PL.Iris.EctxItem.callWrap lbs retBlock retSz).fillItem e := rfl
  rw [hb]
  iapply (PL.Iris.wp_bind_fillItem (.callWrap lbs retBlock retSz))
  iapply _root_.Iris.twp.to_wp
  dsimp only [PL.Iris.EctxItem.fillItem]
  iexact H

private theorem twp_bind_storeR {hlc : HasLC} {st : Stuckness} {E : CoPset}
    {GF : BundledGFunctors} [PL.Iris.PLGS hlc GF]
    {e₀ e₁ : PL.Iris.Expr} {Φ : PL.Iris.RtVal → IProp GF} :
    ⊢@{IProp GF}
      WP e₁ @ st ; E [{ v, WP (e₀.store (.val v)) @ st ; E [{ Φ }] }] -∗
      WP (e₀.store e₁) @ st ; E [{ Φ }] := by
  iintro H
  have hb : e₀.store e₁ = (PL.Iris.EctxItem.storeR e₀).fillItem e₁ := rfl
  rw [hb]; iapply (PL.Iris.twp_bind_fillItem (.storeR e₀)); dsimp only [PL.Iris.EctxItem.fillItem]; iexact H

private theorem twp_bind_storeL {hlc : HasLC} {st : Stuckness} {E : CoPset}
    {GF : BundledGFunctors} [PL.Iris.PLGS hlc GF]
    {e₀ : PL.Iris.Expr} {v₁ : PL.PLVal} {Φ : PL.Iris.RtVal → IProp GF} :
    ⊢@{IProp GF}
      WP e₀ @ st ; E [{ v, WP (PL.Iris.Expr.store (.val v) (.val (.val v₁))) @ st ; E [{ Φ }] }] -∗
      WP (PL.Iris.Expr.store e₀ (.val (.val v₁))) @ st ; E [{ Φ }] := by
  iintro H
  have hb : PL.Iris.Expr.store e₀ (.val (.val v₁)) = (PL.Iris.EctxItem.storeL v₁).fillItem e₀ := rfl
  rw [hb]; iapply (PL.Iris.twp_bind_fillItem (.storeL v₁)); dsimp only [PL.Iris.EctxItem.fillItem]; iexact H

private theorem twp_bind_splatL {hlc : HasLC} {st : Stuckness} {E : CoPset}
    {GF : BundledGFunctors} [PL.Iris.PLGS hlc GF]
    {e₀ e₁ : PL.Iris.Expr} {Φ : PL.Iris.RtVal → IProp GF} :
    ⊢@{IProp GF}
      WP e₀ @ st ; E [{ v, WP (PL.Iris.Expr.splat (.val v) e₁) @ st ; E [{ Φ }] }] -∗
      WP (e₀.splat e₁) @ st ; E [{ Φ }] := by
  iintro H
  have hb : e₀.splat e₁ = (PL.Iris.EctxItem.splatL e₁).fillItem e₀ := rfl
  rw [hb]; iapply (PL.Iris.twp_bind_fillItem (.splatL e₁)); dsimp only [PL.Iris.EctxItem.fillItem]; iexact H

private theorem twp_bind_splatR {hlc : HasLC} {st : Stuckness} {E : CoPset}
    {GF : BundledGFunctors} [PL.Iris.PLGS hlc GF]
    {v₀ : PL.PLVal} {e₁ : PL.Iris.Expr} {Φ : PL.Iris.RtVal → IProp GF} :
    ⊢@{IProp GF}
      WP e₁ @ st ; E [{ v, WP (PL.Iris.Expr.splat (.val (.val v₀)) (.val v)) @ st ; E [{ Φ }] }] -∗
      WP (PL.Iris.Expr.splat (.val (.val v₀)) e₁) @ st ; E [{ Φ }] := by
  iintro H
  have hb : PL.Iris.Expr.splat (.val (.val v₀)) e₁ = (PL.Iris.EctxItem.splatR v₀).fillItem e₁ := rfl
  rw [hb]; iapply (PL.Iris.twp_bind_fillItem (.splatR v₀)); dsimp only [PL.Iris.EctxItem.fillItem]; iexact H

private theorem twp_bind_load {hlc : HasLC} {st : Stuckness} {E : CoPset}
    {GF : BundledGFunctors} [PL.Iris.PLGS hlc GF]
    {e : PL.Iris.Expr} {sz : Nat} {Φ : PL.Iris.RtVal → IProp GF} :
    ⊢@{IProp GF}
      WP e @ st ; E [{ v, WP (PL.Iris.Expr.load (.val v) sz) @ st ; E [{ Φ }] }] -∗
      WP (e.load sz) @ st ; E [{ Φ }] := by
  iintro H
  have hb : e.load sz = (PL.Iris.EctxItem.load sz).fillItem e := rfl
  rw [hb]; iapply (PL.Iris.twp_bind_fillItem (.load sz)); dsimp only [PL.Iris.EctxItem.fillItem]; iexact H

private theorem twp_bind_proj {hlc : HasLC} {st : Stuckness} {E : CoPset}
    {GF : BundledGFunctors} [PL.Iris.PLGS hlc GF]
    {e : PL.Iris.Expr} {off : PL.Offset} {Φ : PL.Iris.RtVal → IProp GF} :
    ⊢@{IProp GF}
      WP e @ st ; E [{ v, WP (PL.Iris.Expr.proj (.val v) off) @ st ; E [{ Φ }] }] -∗
      WP (e.proj off) @ st ; E [{ Φ }] := by
  iintro H
  have hb : e.proj off = (PL.Iris.EctxItem.proj off).fillItem e := rfl
  rw [hb]; iapply (PL.Iris.twp_bind_fillItem (.proj off)); dsimp only [PL.Iris.EctxItem.fillItem]; iexact H

private theorem twp_bind_binopL {hlc : HasLC} {st : Stuckness} {E : CoPset}
    {GF : BundledGFunctors} [PL.Iris.PLGS hlc GF]
    {op : PL.BinOp} {e₀ e₁ : PL.Iris.Expr} {Φ : PL.Iris.RtVal → IProp GF} :
    ⊢@{IProp GF}
      WP e₀ @ st ; E [{ v, WP (PL.Iris.Expr.binop op (.val v) e₁) @ st ; E [{ Φ }] }] -∗
      WP (PL.Iris.Expr.binop op e₀ e₁) @ st ; E [{ Φ }] := by
  iintro H
  have hb : PL.Iris.Expr.binop op e₀ e₁ = (PL.Iris.EctxItem.binopL op e₁).fillItem e₀ := rfl
  rw [hb]; iapply (PL.Iris.twp_bind_fillItem (.binopL op e₁)); dsimp only [PL.Iris.EctxItem.fillItem]; iexact H

private theorem twp_bind_ite {hlc : HasLC} {st : Stuckness} {E : CoPset}
    {GF : BundledGFunctors} [PL.Iris.PLGS hlc GF]
    {c s₀ s₁ : PL.Iris.Expr} {Φ : PL.Iris.RtVal → IProp GF} :
    ⊢@{IProp GF}
      WP c @ st ; E [{ v, WP (PL.Iris.Expr.ite (.val v) s₀ s₁) @ st ; E [{ Φ }] }] -∗
      WP (c.ite s₀ s₁) @ st ; E [{ Φ }] := by
  iintro H
  have hb : c.ite s₀ s₁ = (PL.Iris.EctxItem.ite s₀ s₁).fillItem c := rfl
  rw [hb]; iapply (PL.Iris.twp_bind_fillItem (.ite s₀ s₁)); dsimp only [PL.Iris.EctxItem.fillItem]; iexact H

private theorem twp_bind_free {hlc : HasLC} {st : Stuckness} {E : CoPset}
    {GF : BundledGFunctors} [PL.Iris.PLGS hlc GF]
    {e : PL.Iris.Expr} {Φ : PL.Iris.RtVal → IProp GF} :
    ⊢@{IProp GF}
      WP e @ st ; E [{ v,
        match v with
        | .val v' => WP (PL.Iris.Expr.free (.val (.val v'))) @ st ; E [{ Φ }]
        | .eff eff => Φ (.eff eff) }] -∗
      WP (e.free) @ st ; E [{ Φ }] := by
  iintro H
  have hb : e.free = PL.Iris.EctxItem.free.fillItem e := rfl
  rw [hb]
  iapply (PL.Iris.twp_bind_fillItem .free)
  iapply _root_.Iris.twp.wand $$ H
  iintro %v Hv
  cases v with
  | val v' => dsimp only [PL.Iris.EctxItem.fillItem]; iexact Hv
  | eff eff => iapply (PL.Iris.twp_bubble_eff (Ki := .free) rfl) $$ Hv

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
  rw [hret]
  dsimp only
  iapply wp_callWrap_twp
  iapply PL.Iris.twp_seq
  iapply twp_bind_storeR
  iapply PL.Iris.twp_splat
  iapply (PL.Iris.twp_store (by decide) (by decide)) $$ Hret_sl
  iintro Hret_sl'
  iapply PL.Iris.twp_val
  irevert Hret_sl'
  simp only [List.cons_append, List.nil_append]
  iintro Hret_sl'
  iapply (PL.Iris.wp_callWrap_ret [] (localBlocks := []) (retSz := 2)
    (v_ret := [.lit (.int 0), .lit (.int 0)]) rfl rfl) $$ [] Hret_sz Hret_sl' HΦ
  simp only [PL.Iris.ownBlocks_nil]; ipureintro; trivial

private theorem externHeap_intList_nil {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] (q : Qp) :
    ⊢@{IProp GF} LLBC.Iris.externHeap q .intList (.intList []) [] := by
  unfold LLBC.Iris.externHeap LLBC.Iris.externListNodes
  dsimp only [LLBC.Iris.externHeap, LLBC.Iris.externListNodes]
  isplitl [] <;> ipureintro <;> trivial

private theorem externHeap_intList_cons {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] (q : Qp) (x : Int) (xs : List Int) (bi : PL.BlockId)
    (ptrs : List PL.BlockId) (hlen : ptrs.length = xs.length) :
    ⊢@{IProp GF}
      (bi ↦sz{.own q} 2) -∗
      (⟨bi, 0⟩ ↦slice{.own q} [.lit (.int x), LLBC.Iris.ExternHeadCell ptrs]) -∗
      LLBC.Iris.externListNodes q xs ptrs -∗
      LLBC.Iris.externHeap q .intList (.intList (x :: xs)) (bi :: ptrs) := by
  dsimp only [LLBC.Iris.externHeap, LLBC.Iris.externListNodes]
  iintro Hsz Hsl Htl
  isplitl []; · ipureintro; simpa using hlen
  · iframe Hsz Hsl Htl

theorem listNil_externFnBodySound {hlc : HasLC} {st : Stuckness} {E : CoPset}
    {GF : BundledGFunctors} [LLBC.Iris.LLBCGS hlc GF]
    {lp : LinkedProg EmptyE} {MSpecs : MagicSpecs GF EmptyE}
    (hsub : ↑LLBC.Iris.llbcN ⊆ E)
    (hfind : lp.fnEnv "list_nil" = some listNilExtern.fSem) :
    ExternFnBodySound st E MSpecs lp listNilExtern := by
  refine externFnBodySound_of_fnLean (hlc := hlc) (st := st) (E := E) (GF := GF)
    (MSpecs := MSpecs) (ef := listNilExtern) (fLean := listNilFn) hfind rfl ?_
  intro i _ hfd u_anons args hlen_ll _ _ _ _ _
  change Unit at args
  have hlen_pls : i.arg_pls.length = 0 := by
    simpa [hfd, listNilExtern, ExternFun.ofFnLean, listNilSig] using i.hlen_pls
  have hnil_pls : i.arg_pls = [] := List.eq_nil_of_length_eq_zero hlen_pls
  dsimp only [listNilExtern, ExternFun.ofFnLean, listNilSig, LLBC.FunSig.toSymbolicStub]
  iintro #Hinv _ _ _ _ Hwp %calleeEnv %paramBlocks %localBlocks' %retBlock ⟨%hpb, %hlb, %hlu⟩
  have hnil_pb : paramBlocks = [] := List.eq_nil_of_length_eq_zero (hpb.trans hlen_pls)
  have hnil_lb : localBlocks' = [] := List.eq_nil_of_length_eq_zero hlb
  subst hnil_pb; subst hnil_lb
  rw [show listNilPLDecl.retSz = 2 from rfl, show listNilPLDecl.locals = [] from rfl]
  simp only [List.nil_append, List.zip, List.map, List.replicate]
  iintro Hret_sz Hret_sl _
  have hret : calleeEnv "ret" = some retBlock := by
    simpa [listNilExtern, ExternFun.ofFnLean, listNilPLDecl, PL.Iris.lookupVarBlock] using hlu "ret"
  iapply _root_.Iris.wp_fupd
  iapply (wp_listNil_pl_body hret) $$ Hret_sz Hret_sl [Hwp]
  iapply _root_.Iris.BI.later_intro
  have hvc_nil : ⊢@{IProp GF} LLBC.Iris.HasValConcretizes
      (.extern .intList (.intList []) []) [.lit (.int 0), .lit (.int 0)] := by
    rw [LLBC.Iris.HasValConcretizes.eq_def]
    ipureintro; exact ⟨rfl, rfl⟩
  ihave #Hvc_ret := hvc_nil
  ihave Hheap_nil : LLBC.Iris.externHeap 1 .intList (.intList []) [] $$ []
  · iapply (externHeap_intList_nil 1)
  imod (llbcInv_alloc_anon_with hsub (v := .extern .intList (.intList []) [])
      (P := LLBC.Iris.externHeap 1 .intList (.intList []) []) rfl (fun _ => .rfl))
    $$ Hinv Hheap_nil with ⟨%u_ret, Hu_ret⟩
  imodintro
  unfold funSpecPost; dsimp only [LLBCSharp.FunDecl.hasMutSignature, LLBCSharp.Ty.hasMutBorrows]
  rw [hfd]
  dsimp only [listNilExtern, ExternFun.ofFnLean, listNilSig, LLBC.FunSig.toSymbolicStub,
    LLBCSharp.toSymbolicTy, LLBCSharp.FunDecl.hasMutSignature, LLBCSharp.Ty.hasMutBorrows,
    List.any, List.map]
  have hwrap_nil :
      LLBCSharp.wrapReturnData (E := EmptyE) listNilSig.toSymbolicStub ([] : List Int) =
        (.extern (.intList []), ([] : List (LLBCSharp.BackClosure EmptyE))) := by
    unfold LLBCSharp.wrapReturnData
    split
    · rename_i hpos; cases hpos
    · dsimp only [LLBCSharp.toDataVal]; erw [cast_eq]; rfl
  iexists (.extern .intList (.intList []) []), u_ret, (.extern (.intList [])), [], []
  isplitl []
  · ipureintro; exact ⟨rfl, rfl, rfl, TyMatchesLLBC.plain rfl (.extern [] rfl), rfl, .nil⟩
  iframe Hvc_ret Hu_ret
  isplitl []; · unfold rawShrTokBag; dsimp only [List.map]; ipureintro; trivial
  isplitl [Hwp]
  · simp only [Bool.or_false, Bool.false_eq_true, ↓reduceIte]
    irevert Hwp
    dsimp only [listNilFn, wpMWith]
    erw [wpWith_ret, hwrap_nil]
    iintro H; iexact H
  · rw [List.zip_nil_left, List.zip_nil_left]
    iapply BI.BigSepL.bigSepL_nil.mpr; ipureintro; trivial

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
  dsimp only [listConsPLDecl, PL.Iris.toRuntimeStmt, PL.Iris.toRuntimeRval,
    PL.Iris.toRuntimeOperand, PL.Iris.toRuntimePlace]
  rw [hx, hxs, hnode, hnewLen, hret]
  dsimp only
  icases (PL.Iris.pointsToSlice_singleton ⟨b_x, 0⟩ (.own 1) (.lit (.int x))).mp $$ Hbx_sl with Hbx_c
  icases (PL.Iris.pointsToSlice_singleton ⟨b_node, 0⟩ (.own 1) .bot).mp $$ Hbnode_sl with Hbnode_c
  icases (PL.Iris.pointsToSlice_singleton ⟨b_newLen, 0⟩ (.own 1) .bot).mp $$ Hbnl_sl with Hbnl_c
  icases (pointsToSlice_pair_elim ⟨b_xs, 0⟩ (.own 1) head (.lit (.int (len_xs : Int)))) $$ Hbxs_sl
    with ⟨Hbxs_0, Hbxs_1⟩
  irevert Hbxs_1; dsimp only [PL.Addr.shift]; iintro Hbxs_1
  icases (PL.Iris.pointsToSlice_singleton ⟨b_xs, 1⟩ (.own 1) (.lit (.int (len_xs : Int)))).mp $$ Hbxs_1 with Hbxs_1c
  iapply wp_callWrap_twp
  iapply PL.Iris.twp_seq
  iapply twp_bind_storeR
  iapply PL.Iris.twp_alloc
  iintro %bi Hbi_sz Hbi_sl
  iapply PL.Iris.twp_store_cell $$ Hbnode_c
  iintro Hbnode_c
  iapply PL.Iris.twp_seq
  iapply twp_bind_storeR
  iapply twp_bind_splatL
  iapply PL.Iris.twp_load_cell $$ Hbx_c
  iintro Hbx_c
  iapply twp_bind_splatR
  iapply twp_bind_load
  iapply PL.Iris.twp_proj
  dsimp only [PL.Addr.shift]
  iapply PL.Iris.twp_load_cell $$ Hbxs_0
  iintro Hbxs_0
  iapply PL.Iris.twp_splat
  iapply twp_bind_storeL
  iapply PL.Iris.twp_load_cell $$ Hbnode_c
  iintro Hbnode_c
  iapply (PL.Iris.twp_store (by decide) (by simp)) $$ Hbi_sl
  iintro Hbi_sl
  irevert Hbi_sl
  simp only [List.cons_append, List.nil_append]
  iintro Hbi_sl
  iapply PL.Iris.twp_seq
  iapply twp_bind_storeR
  iapply twp_bind_binopL
  iapply twp_bind_load
  iapply PL.Iris.twp_proj
  dsimp only [PL.Addr.shift]
  iapply PL.Iris.twp_load_cell $$ Hbxs_1c
  iintro Hbxs_1c
  iapply PL.Iris.twp_binop
  dsimp only [PL.Iris.evalBinOp]
  iapply PL.Iris.twp_store_cell $$ Hbnl_c
  iintro Hbnl_c
  iapply PL.Iris.twp_seq
  iapply twp_bind_storeR
  iapply twp_bind_splatL
  iapply PL.Iris.twp_load_cell $$ Hbnode_c
  iintro Hbnode_c
  iapply twp_bind_splatR
  iapply PL.Iris.twp_load_cell $$ Hbnl_c
  iintro Hbnl_c
  iapply PL.Iris.twp_splat
  iapply (PL.Iris.twp_store (by decide) (by simp)) $$ Hret_sl
  iintro Hret_sl
  iapply PL.Iris.twp_val
  irevert Hret_sl
  simp only [List.cons_append, List.nil_append]
  iintro Hret_sl
  iapply (PL.Iris.wp_callWrap_ret
    [(b_x, [.lit (.int x)]),
     (b_xs, [head, .lit (.int (len_xs : Int))]),
     (b_node, [.ptr ⟨bi, 0⟩]),
     (b_newLen, [.lit (.int ((len_xs : Int) + 1))])]
    (localBlocks := [b_x, b_xs, b_node, b_newLen]) (retSz := 2)
    (v_ret := [.ptr ⟨bi, 0⟩, .lit (.int ((len_xs : Int) + 1))]) rfl rfl) $$
    [Hbx_sz Hbx_c Hbxs_sz Hbxs_0 Hbxs_1c Hbnode_sz Hbnode_c Hbnl_sz Hbnl_c] Hret_sz Hret_sl
    (HΦ $$ %bi Hbi_sz Hbi_sl)
  simp only [PL.Iris.ownBlocks_cons, PL.Iris.ownBlocks_nil]
  isplitl [Hbx_sz]; · iexact Hbx_sz
  isplitl [Hbx_c]; · iapply (PL.Iris.pointsToSlice_singleton ⟨b_x, 0⟩ (.own 1) (.lit (.int x))).mpr $$ Hbx_c
  isplitl [Hbxs_sz]; · iexact Hbxs_sz
  isplitl [Hbxs_0 Hbxs_1c]
  · iapply pointsToSlice_pair_intro
    isplitl [Hbxs_0]; · iexact Hbxs_0
    · rw [show (({ blockId := b_xs } : PL.Addr).shift 1) = ⟨b_xs, 1⟩ from rfl]
      iapply (PL.Iris.pointsToSlice_singleton ⟨b_xs, 1⟩ (.own 1) (.lit (.int (len_xs : Int)))).mpr $$ Hbxs_1c
  isplitl [Hbnode_sz]; · iexact Hbnode_sz
  isplitl [Hbnode_c]; · iapply (PL.Iris.pointsToSlice_singleton ⟨b_node, 0⟩ (.own 1) (.ptr ⟨bi, 0⟩)).mpr $$ Hbnode_c
  isplitl [Hbnl_sz]; · iexact Hbnl_sz
  isplitl [Hbnl_c]
  · iapply (PL.Iris.pointsToSlice_singleton ⟨b_newLen, 0⟩ (.own 1) (.lit (.int ((len_xs : Int) + 1)))).mpr $$ Hbnl_c
  · ipureintro; trivial

theorem listCons_externFnBodySound {hlc : HasLC} {st : Stuckness} {E : CoPset}
    {GF : BundledGFunctors} [LLBC.Iris.LLBCGS hlc GF]
    {lp : LinkedProg EmptyE} {MSpecs : MagicSpecs GF EmptyE}
    (hsub : ↑LLBC.Iris.llbcN ⊆ E)
    (hfind : lp.fnEnv "list_cons" = some listConsExtern.fSem) :
    ExternFnBodySound st E MSpecs lp listConsExtern := by
  refine externFnBodySound_of_fnLean (hlc := hlc) (st := st) (E := E) (GF := GF)
    (MSpecs := MSpecs) (ef := listConsExtern) (fLean := listConsFn) hfind rfl ?_
  intro i _ hfd u_anons args hlen_ll hlen_hv hlen_u hargs htm _
  change Int × List Int at args
  have hlen_pls : i.arg_pls.length = 2 := by
    simpa [hfd, listConsExtern, ExternFun.ofFnLean, listConsSig] using i.hlen_pls
  dsimp only [listConsExtern, ExternFun.ofFnLean, listConsSig, LLBC.FunSig.toSymbolicStub] at hlen_ll hlen_u
  obtain ⟨vs_x, vs_xs, hvs_eq⟩ : ∃ vs_x vs_xs, i.arg_pls = [vs_x, vs_xs] := by
    rcases x : i.arg_pls with _ | ⟨a, _ | ⟨b, _ | _⟩⟩ <;> simp_all
  obtain ⟨v_x, v_xs, hv_eq⟩ : ∃ v_x v_xs, i.arg_llbcs = [v_x, v_xs] := by
    rcases x : i.arg_llbcs with _ | ⟨a, _ | ⟨b, _ | _⟩⟩ <;> simp_all
  obtain ⟨u_x, u_xs, rfl⟩ : ∃ u_x u_xs, u_anons = [u_x, u_xs] := by
    rcases x : u_anons with _ | ⟨a, _ | ⟨b, _ | _⟩⟩ <;> simp_all
  rcases args with ⟨x_arg, xs_arg⟩
  rw [hv_eq, hargs] at htm
  dsimp only [listConsExtern, ExternFun.ofFnLean, listConsSig, LLBC.FunSig.toSymbolicStub, List.map,
    LLBCSharp.toSymbolicTy, List.zip_cons_cons, List.zip_nil_left,
    LLBCSharp.toDataTuple, LLBCSharp.toDataVal] at htm hargs
  cases htm with
  | cons htm_x htl =>
    cases htl with
    | cons htm_xs _ =>
      cases htm_x with
      | plain _ hp_x =>
        cases hp_x
        cases htm_xs with
        | plain _ hp_xs =>
          cases hp_xs with
          | extern ptrs hev =>
            cases hev
            rw [hvs_eq, hv_eq]
            dsimp only [List.zip, List.zipWith, listConsExtern, ExternFun.ofFnLean, listConsSig,
              listConsFn, LLBC.FunSig.toSymbolicStub]
            iintro #Hinv _ _ ⟨⟨Hvc_x, _⟩, ⟨Hvc_xs, Hu_xs⟩, _⟩ _ Hwp
              %calleeEnv %paramBlocks %localBlocks' %retBlock ⟨%hpb, %hlb, %hlu⟩
            rcases paramBlocks with _ | ⟨b_x, _ | ⟨b_xs, _ | _⟩⟩ <;> try cases hpb
            rcases localBlocks' with _ | ⟨b_node, _ | ⟨b_newLen, _ | _⟩⟩ <;> try cases hlb
            rw [show listConsPLDecl.retSz = 2 from rfl,
              show listConsPLDecl.locals = [("node", 1), ("new_len", 1)] from rfl]
            simp only [List.cons_append, List.nil_append, List.zipWith, List.map, List.replicate]
            iintro Hret_sz Hret_sl Hown
            have hx : calleeEnv "x" = some b_x := by
              simpa [listConsExtern, ExternFun.ofFnLean, listConsPLDecl, PL.Iris.lookupVarBlock] using hlu "x"
            have hxs : calleeEnv "xs" = some b_xs := by
              simpa [listConsExtern, ExternFun.ofFnLean, listConsPLDecl, PL.Iris.lookupVarBlock] using hlu "xs"
            have hnode : calleeEnv "node" = some b_node := by
              simpa [listConsExtern, ExternFun.ofFnLean, listConsPLDecl, PL.Iris.lookupVarBlock] using hlu "node"
            have hnl : calleeEnv "new_len" = some b_newLen := by
              simpa [listConsExtern, ExternFun.ofFnLean, listConsPLDecl, PL.Iris.lookupVarBlock] using hlu "new_len"
            have hret : calleeEnv "ret" = some retBlock := by
              simpa [listConsExtern, ExternFun.ofFnLean, listConsPLDecl, PL.Iris.lookupVarBlock] using hlu "ret"
            irevert Hvc_x Hvc_xs
            rw [LLBC.Iris.HasValConcretizes.eq_def, LLBC.Iris.HasValConcretizes.eq_def]
            iintro Hvc_x Hvc_xs
            icases Hvc_x with %hvs_x
            icases Hvc_xs with %hstack_xs
            rcases hstack_xs with ⟨hplen_xs, hvs_xs⟩
            dsimp only [PL.compileLit] at hvs_x
            subst hvs_x; subst hvs_xs
            iapply _root_.Iris.fupd_wp
            imod (llbcInv_extract_anon_intList hsub) $$ Hinv Hu_xs with ⟨_, Hheap_xs⟩
            imodintro
            irevert Hheap_xs
            unfold LLBC.Iris.externHeap
            iintro ⟨_, Hnodes_xs⟩
            iapply _root_.Iris.wp_fupd
            iapply (wp_listCons_pl_body hx hxs hnode hnl hret) $$ Hret_sz Hret_sl Hown [Hwp Hnodes_xs]
            iintro %bi Hbi_sz Hbi_sl
            iapply _root_.Iris.BI.later_intro
            have hlen_cons : (bi :: ptrs).length = (x_arg :: xs_arg).length := by simp [hplen_xs]
            have hlen_int : (xs_arg.length : Int) + 1 = ((x_arg :: xs_arg).length : Int) := by simp
            let v_ret : LLBC.Val := .extern .intList (.intList (x_arg :: xs_arg)) (bi :: ptrs)
            let vs_ret : PL.PLVal := [.ptr ⟨bi, 0⟩, .lit (.int ((xs_arg.length : Int) + 1))]
            have hvc_ret_eq : ⊢@{IProp GF} LLBC.Iris.HasValConcretizes v_ret vs_ret := by
              rw [LLBC.Iris.HasValConcretizes.eq_def]
              ipureintro; exact ⟨hlen_cons, by dsimp only [vs_ret, LLBC.Iris.ExternHeadCell]; rw [hlen_int]⟩
            ihave #Hvc_ret := hvc_ret_eq
            ihave Hheap_ret : LLBC.Iris.externHeap 1 .intList (.intList (x_arg :: xs_arg)) (bi :: ptrs)
                $$ [Hbi_sz Hbi_sl Hnodes_xs]
            · iapply (externHeap_intList_cons 1 x_arg xs_arg bi ptrs hplen_xs) $$ Hbi_sz Hbi_sl Hnodes_xs
            imod (llbcInv_alloc_anon_with hsub (v := v_ret)
                (P := LLBC.Iris.externHeap 1 .intList (.intList (x_arg :: xs_arg)) (bi :: ptrs)) rfl (fun _ => .rfl))
              $$ Hinv Hheap_ret with ⟨%u_ret, Hu_ret⟩
            imodintro
            unfold funSpecPost; dsimp only [LLBCSharp.FunDecl.hasMutSignature, LLBCSharp.Ty.hasMutBorrows]
            rw [hfd]
            dsimp only [listConsExtern, ExternFun.ofFnLean, listConsSig, LLBC.FunSig.toSymbolicStub,
              LLBCSharp.toSymbolicTy, LLBCSharp.FunDecl.hasMutSignature, LLBCSharp.Ty.hasMutBorrows,
              List.any, List.map]
            have hwrap_cons : ∀ r : List Int,
                LLBCSharp.wrapReturnData (E := EmptyE) listConsSig.toSymbolicStub r =
                  (.extern (.intList r), ([] : List (LLBCSharp.BackClosure EmptyE))) := by
              intro r
              unfold LLBCSharp.wrapReturnData
              split
              · rename_i hpos; cases hpos
              · dsimp only [LLBCSharp.toDataVal]; erw [cast_eq]; rfl
            iexists v_ret, u_ret, (.extern (.intList (x_arg :: xs_arg))), [], []
            isplitl []
            · ipureintro; exact ⟨rfl, rfl, rfl, TyMatchesLLBC.plain rfl (.extern (bi :: ptrs) rfl), rfl, .nil⟩
            iframe Hvc_ret Hu_ret
            isplitl []; · unfold rawShrTokBag; dsimp only [List.map]; ipureintro; trivial
            isplitl [Hwp]
            · simp only [Bool.or_false, Bool.false_eq_true, ↓reduceIte]
              irevert Hwp
              erw [wpWith_ret, hwrap_cons]
              iintro H; iexact H
            · rw [List.zip_nil_left]
              iapply BI.BigSepL.bigSepL_nil.mpr; ipureintro; trivial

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
  rw [hxs, hret]
  dsimp only
  icases (PL.Iris.pointsToSlice_singleton ⟨b_xs, 0⟩ (.own 1) (.ptr a)).mp $$ Hbxs_sl with Hbxs_c
  icases (PL.Iris.pointsToSlice_singleton ⟨retBlock, 0⟩ (.own 1) .bot).mp $$ Hret_sl with Hret_c
  iapply wp_callWrap_twp
  iapply PL.Iris.twp_seq
  iapply twp_bind_storeR
  iapply twp_bind_load
  iapply twp_bind_proj
  iapply PL.Iris.twp_load_cell $$ Hbxs_c
  iintro Hbxs_c
  iapply PL.Iris.twp_proj
  iapply PL.Iris.twp_load_cell $$ Ha1
  iintro Ha1
  iapply PL.Iris.twp_store_cell $$ Hret_c
  iintro Hret_c
  iapply PL.Iris.twp_val
  iapply (PL.Iris.wp_callWrap_ret [(b_xs, [.ptr a])]
    (localBlocks := [b_xs]) (retSz := 1) (v_ret := [.lit (.int (len_xs : Int))]) rfl rfl) $$
    [Hbxs_sz Hbxs_c] Hret_sz [Hret_c] (HΦ $$ Ha1)
  · unfold PL.Iris.ownBlocks
    isplitl [Hbxs_sz]; · iexact Hbxs_sz
    isplitl [Hbxs_c]; · iapply (PL.Iris.pointsToSlice_singleton ⟨b_xs, 0⟩ (.own 1) (.ptr a)).mpr $$ Hbxs_c
    · simp only [PL.Iris.ownBlocks_nil]; ipureintro; trivial
  · iapply (PL.Iris.pointsToSlice_singleton ⟨retBlock, 0⟩ (.own 1) (.lit (.int (len_xs : Int)))).mpr $$ Hret_c

theorem listLen_externFnBodySound {hlc : HasLC} {st : Stuckness} {E : CoPset}
    {GF : BundledGFunctors} [LLBC.Iris.LLBCGS hlc GF]
    {lp : LinkedProg EmptyE} {MSpecs : MagicSpecs GF EmptyE}
    (hsub : ↑LLBC.Iris.llbcN ⊆ E)
    (hfind : lp.fnEnv "list_len" = some listLenExtern.fSem) :
    ExternFnBodySound st E MSpecs lp listLenExtern := by
  refine externFnBodySound_of_fnLean (hlc := hlc) (st := st) (E := E) (GF := GF)
    (MSpecs := MSpecs) (ef := listLenExtern) (fLean := listLenFn) hfind rfl ?_
  intro i _ hfd u_anons args hlen_ll hlen_hv hlen_u hargs htm hshr
  change List Int at args
  have hlen_pls : i.arg_pls.length = 1 := by
    simpa [hfd, listLenExtern, ExternFun.ofFnLean, listLenSig] using i.hlen_pls
  dsimp only [listLenExtern, ExternFun.ofFnLean, listLenSig, LLBC.FunSig.toSymbolicStub] at hlen_ll hlen_u
  obtain ⟨vs_xs, hvs_eq⟩ : ∃ vs_xs, i.arg_pls = [vs_xs] := by
    rcases x : i.arg_pls with _ | ⟨a, _ | _⟩ <;> simp_all
  obtain ⟨v_xs, hv_eq⟩ : ∃ v_xs, i.arg_llbcs = [v_xs] := by
    rcases x : i.arg_llbcs with _ | ⟨a, _ | _⟩ <;> simp_all
  obtain ⟨u_xs, rfl⟩ : ∃ u_xs, u_anons = [u_xs] := by
    rcases x : u_anons with _ | ⟨a, _ | _⟩ <;> simp_all
  rw [hv_eq, hargs] at htm hshr
  dsimp only [listLenExtern, ExternFun.ofFnLean, listLenSig, LLBC.FunSig.toSymbolicStub, List.map,
    LLBCSharp.toSymbolicTy, List.zip_cons_cons, List.zip_nil_left,
    LLBCSharp.toDataTuple, LLBCSharp.toDataVal] at htm hshr hargs
  cases htm with
  | cons htm_xs _ =>
    cases htm_xs with
    | plain hnb _ => cases hnb
    | @shr _ _ ℓ_pl _ hnb =>
      dsimp only [List.flatMap, List.append_nil, llbcShrLeaves] at hshr
      obtain ⟨s0, hshr_eq⟩ : ∃ s0, i.shrArgs = [s0] := by
        rcases hx : i.shrArgs with _ | ⟨s0, _ | ⟨_, _⟩⟩
        · rw [hx] at hshr; cases hshr
        · exact ⟨s0, rfl⟩
        · rw [hx] at hshr; cases hshr with | cons _ htl => cases htl
      rw [hshr_eq] at hshr
      cases hshr with
      | @cons _ _ shr_tl _ hmatch_s0 hshr_tl =>
        cases hshr_tl
        rcases s0 with ⟨ρ_s, ℓ_s, F, v_in⟩
        rcases hmatch_s0 with ⟨hρ_eq, hℓ_eq, hown_in, hsz_in⟩
        dsimp only at hρ_eq hℓ_eq hshr_eq
        subst hρ_eq; subst ℓ_s
        cases hown_in with
        | extern ptrs hev =>
          cases hev
          rw [hvs_eq, hv_eq, hshr_eq]
          dsimp only [List.zip, List.zipWith, listLenExtern, ExternFun.ofFnLean, listLenSig,
            listLenFn, LLBC.FunSig.toSymbolicStub]
          iintro #Hinv _ _ ⟨⟨Hvc_xs, _⟩, _⟩ Hshr_bag Hwp
            %calleeEnv %paramBlocks %localBlocks' %retBlock ⟨%hpb, %hlb, %hlu⟩
          rcases paramBlocks with _ | ⟨b_xs, _ | _⟩ <;> try cases hpb
          have hnil_lb : localBlocks' = [] := List.eq_nil_of_length_eq_zero hlb
          subst hnil_lb
          rw [show listLenPLDecl.retSz = 1 from rfl, show listLenPLDecl.locals = [] from rfl]
          simp only [List.append_nil, List.zipWith, List.map, List.replicate]
          iintro Hret_sz Hret_sl Hown
          have hxs : calleeEnv "xs" = some b_xs := by
            simpa [listLenExtern, ExternFun.ofFnLean, listLenPLDecl, PL.Iris.lookupVarBlock] using hlu "xs"
          have hret : calleeEnv "ret" = some retBlock := by
            simpa [listLenExtern, ExternFun.ofFnLean, listLenPLDecl, PL.Iris.lookupVarBlock] using hlu "ret"
          irevert Hvc_xs; rw [LLBC.Iris.HasValConcretizes.eq_def]; iintro Hvc_xs
          icases Hvc_xs with ⟨%a, %hvs_xs, #Haddr⟩
          subst hvs_xs
          irevert Hshr_bag; unfold rawShrTokBag rawShrTok; iintro Hshr_bag
          icases Hshr_bag with ⟨⟨%a_pl, Htok_frac, #Haddr_pl⟩, _⟩
          icases (shrLoanTokFrac_extract_uniform ℓ_pl F (.extern .intList (.intList args) ptrs)) $$ Htok_frac with
            ⟨%q, Hshr_q, Hrem⟩
          irevert Hshr_q; unfold LLBC.Iris.shrLoanTok; iintro Hshr_q
          icases Hshr_q with ⟨%a', #Haddr', Hshr_cells⟩
          icases (LLBC.Iris.loanAddrTok_agree_wand) $$ Haddr Haddr' with %ha_eq
          subst ha_eq
          irevert Hshr_cells; rw [LLBC.Iris.shrValCells.eq_def]; iintro Hshr_cells
          icases Hshr_cells with ⟨⟨%vs_node, %hstack, Ha_sl⟩, Hheap⟩
          rcases hstack with ⟨hplen, rfl⟩
          icases (pointsToSlice_pair_elim a (.own q) (LLBC.Iris.ExternHeadCell ptrs)
            (.lit (.int (args.length : Int)))) $$ Ha_sl with ⟨Ha0, Ha1⟩
          icases (PL.Iris.pointsToSlice_singleton (a.shift 1) (.own q) (.lit (.int (args.length : Int)))).mp $$ Ha1
            with Ha1_c
          iapply _root_.Iris.wp_fupd
          iapply (wp_listLen_pl_body hxs hret) $$ Hret_sz Hret_sl Hown Ha1_c
          iintro Ha1_c
          iapply _root_.Iris.BI.later_intro
          ihave Hshr_back : rawShrTok ℓ_pl F.toShrFrac (LLBC.Val.extern .intList (.intList args) ptrs)
              $$ [Hrem Ha0 Ha1_c Hheap]
          · unfold rawShrTok
            iexists a
            isplitl [Hrem Ha0 Ha1_c Hheap]
            · iapply Hrem
              iexists a
              iframe Haddr'
              rw [LLBC.Iris.shrValCells.eq_def]
              isplitr [Hheap]
              · iexists [LLBC.Iris.ExternHeadCell ptrs, .lit (.int (args.length : Int))]
                isplitl []; · ipureintro; exact ⟨hplen, rfl⟩
                · iapply pointsToSlice_pair_intro
                  isplitl [Ha0]; · iexact Ha0
                  · dsimp only [PL.Addr.shift]
                    iapply (PL.Iris.pointsToSlice_singleton { blockId := a.blockId, offset := a.offset + 1 }
                      (.own q) (.lit (.int (args.length : Int)))).mpr $$ Ha1_c
              · iexact Hheap
            · iexact Haddr
          imod (llbcInv_alloc_anon_copy_lit hsub (.int (args.length : Int))) $$ Hinv with ⟨%u_ret, Hu_ret⟩
          imodintro
          unfold funSpecPost; dsimp only [LLBCSharp.FunDecl.hasMutSignature, LLBCSharp.Ty.hasMutBorrows]
          rw [hfd]
          dsimp only [listLenExtern, ExternFun.ofFnLean, listLenSig, LLBC.FunSig.toSymbolicStub,
            LLBCSharp.toSymbolicTy, LLBCSharp.FunDecl.hasMutSignature, LLBCSharp.Ty.hasMutBorrows,
            List.any, List.map]
          have hwrap_len : ∀ r : Int,
              LLBCSharp.wrapReturnData (E := EmptyE) listLenSig.toSymbolicStub r =
                (.lit (.int r), ([] : List (LLBCSharp.BackClosure EmptyE))) := by
            intro r
            unfold LLBCSharp.wrapReturnData
            split
            · rename_i hpos; cases hpos
            · dsimp only [LLBCSharp.toDataVal]; erw [cast_eq]; rfl
          iexists (.lit (.int (args.length : Int))), u_ret, (.lit (.int (args.length : Int))), [], []
          isplitl []
          · ipureintro; exact ⟨rfl, rfl, rfl, TyMatchesLLBC.plain rfl (.int _), rfl, .nil⟩
          isplitl []
          · rw [LLBC.Iris.HasValConcretizes.eq_def]; ipureintro; rfl
          iframe Hu_ret
          isplitl []
          · unfold rawShrTokBag; dsimp only [List.map]; ipureintro; trivial
          isplitl [Hwp]
          · simp only [Bool.or_false, Bool.false_eq_true, ↓reduceIte]
            irevert Hwp
            erw [wpWith_ret, hwrap_len]
            iintro H; iexact H
          · rw [hv_eq, hshr_eq]
            simp only [Bool.or_false, Bool.false_eq_true, Bool.not_false, ↓reduceIte,
              List.zip_cons_cons, List.zip_nil_left]
            iapply BI.BigSepL.bigSepL_singleton.mpr
            rw [show LLBCSharp.IrisWP.llbcLoansAt 0 LLBCSharp.Ty.int (.lit (.int (args.length : Int))) = [] from rfl,
                show List.flatMap (fun q : (String × LLBCSharp.Ty) × LLBC.Val =>
                      LLBCSharp.IrisWP.llbcLoansAt 0 q.1.2 q.2)
                    [(("xs", LLBCSharp.Ty.ref 0 (LLBCSharp.Ty.extern .intList)), .borrowShr ℓ_pl)] = [] from rfl,
                show LLBCSharp.IrisWP.shrTokAt (0 : LLBC.RegionVar) ([] : List _) = [] from rfl,
                show LLBCSharp.IrisWP.shrTokAt 0 [(0, ℓ_pl, F, LLBC.Val.extern .intList (.intList args) ptrs)] =
                  [(ℓ_pl, F.toShrFrac, LLBC.Val.extern .intList (.intList args) ptrs)] from rfl]
            dsimp only [ConcreteAbsInterpG]
            isplit
            · iintro _ _; imodintro; dsimp only [rawShrTokBag]
              isplitl [Hshr_back]; · iexact Hshr_back
              · ipureintro; trivial
            · iintro %loanHVs %Φ_panic %Ψ %hlen_l Hwp_b _ _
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
  dsimp only [listPopFrontPLDecl, PL.Iris.toRuntimeStmt, PL.Iris.toRuntimeRval,
    PL.Iris.toRuntimeOperand, PL.Iris.toRuntimePlace, PL.Operand.sumPad, PL.Operand.sizeof,
    PL.Cell.false, PL.Cell.true]
  rw [hxs, hlen, hnode, hhd, htl, hnl, hret]
  dsimp only
  simp only [Nat.max_self, Nat.sub_self, List.replicate]
  icases (PL.Iris.pointsToSlice_singleton ⟨b_xs, 0⟩ (.own 1) (.ptr a)).mp $$ Hbxs_sl with Hbxs_c
  icases (PL.Iris.pointsToSlice_singleton ⟨b_len, 0⟩ (.own 1) .bot).mp $$ Hblen_sl with Hblen_c
  icases (pointsToSlice_pair_elim a (.own 1) head (.lit (.int 0))) $$ Ha_sl with ⟨Ha0, Ha1⟩
  icases (PL.Iris.pointsToSlice_singleton (a.shift 1) (.own 1) (.lit (.int 0))).mp $$ Ha1 with Ha1_c
  iapply wp_callWrap_twp
  iapply PL.Iris.twp_seq
  iapply twp_bind_storeR
  iapply twp_bind_load
  iapply twp_bind_proj
  iapply PL.Iris.twp_load_cell $$ Hbxs_c; iintro Hbxs_c
  iapply PL.Iris.twp_proj
  iapply PL.Iris.twp_load_cell $$ Ha1_c; iintro Ha1_c
  iapply PL.Iris.twp_store_cell $$ Hblen_c; iintro Hblen_c
  iapply PL.Iris.twp_seq
  iapply twp_bind_ite
  iapply PL.Iris.twp_load_cell $$ Hblen_c; iintro Hblen_c
  iapply PL.Iris.twp_ite_false
  iapply twp_bind_storeR
  iapply twp_bind_splatR
  iapply PL.Iris.twp_splat
  iapply PL.Iris.twp_splat
  iapply (PL.Iris.twp_store (by decide) (by simp)) $$ Hret_sl; iintro Hret_sl
  iapply PL.Iris.twp_val
  irevert Hret_sl; simp only [List.cons_append, List.nil_append]; iintro Hret_sl
  ihave Ha_back : a ↦slice [head, .lit (.int 0)] $$ [Ha0 Ha1_c]
  · rw [PL.Iris.pointsToSlice_cons]; iframe Ha0
    iapply (PL.Iris.pointsToSlice_singleton (a.shift 1) (.own 1) (.lit (.int 0))).mpr $$ Ha1_c
  iapply (PL.Iris.wp_callWrap_ret
    [(b_xs, [.ptr a]), (b_len, [.lit (.int 0)]), (b_node, [.bot]),
     (b_hd, [.bot]), (b_tl, [.bot]), (b_newLen, [.bot])]
    (localBlocks := [b_xs, b_len, b_node, b_hd, b_tl, b_newLen]) (retSz := 2)
    (v_ret := [.lit (.int 0), .lit .unit]) rfl rfl) $$
    [Hbxs_sz Hbxs_c Hblen_sz Hblen_c Hbnode_sz Hbnode_sl Hbhd_sz Hbhd_sl Hbtl_sz Hbtl_sl Hbnl_sz Hbnl_sl]
    Hret_sz Hret_sl (HΦ $$ Ha_back)
  simp only [PL.Iris.ownBlocks_cons, PL.Iris.ownBlocks_nil]
  isplitl [Hbxs_sz]; · iexact Hbxs_sz
  isplitl [Hbxs_c]; · iapply (PL.Iris.pointsToSlice_singleton ⟨b_xs, 0⟩ (.own 1) (.ptr a)).mpr $$ Hbxs_c
  isplitl [Hblen_sz]; · iexact Hblen_sz
  isplitl [Hblen_c]; · iapply (PL.Iris.pointsToSlice_singleton ⟨b_len, 0⟩ (.own 1) (.lit (.int 0))).mpr $$ Hblen_c
  isplitl [Hbnode_sz]; · iexact Hbnode_sz
  isplitl [Hbnode_sl]; · iexact Hbnode_sl
  isplitl [Hbhd_sz]; · iexact Hbhd_sz
  isplitl [Hbhd_sl]; · iexact Hbhd_sl
  isplitl [Hbtl_sz]; · iexact Hbtl_sz
  isplitl [Hbtl_sl]; · iexact Hbtl_sl
  isplitl [Hbnl_sz]; · iexact Hbnl_sz
  isplitl [Hbnl_sl]; · iexact Hbnl_sl
  · ipureintro; trivial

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
  dsimp only [listPopFrontPLDecl, PL.Iris.toRuntimeStmt, PL.Iris.toRuntimeRval,
    PL.Iris.toRuntimeOperand, PL.Iris.toRuntimePlace, PL.Operand.sumPad, PL.Operand.sizeof,
    PL.Cell.false, PL.Cell.true]
  rw [hxs, hlen, hnode, hhd, htl, hnl, hret]
  dsimp only
  simp only [Nat.max_self, Nat.sub_self, List.replicate]
  icases (PL.Iris.pointsToSlice_singleton ⟨b_xs, 0⟩ (.own 1) (.ptr a)).mp $$ Hbxs_sl with Hbxs_c
  icases (PL.Iris.pointsToSlice_singleton ⟨b_len, 0⟩ (.own 1) .bot).mp $$ Hblen_sl with Hblen_c
  icases (PL.Iris.pointsToSlice_singleton ⟨b_node, 0⟩ (.own 1) .bot).mp $$ Hbnode_sl with Hbnode_c
  icases (PL.Iris.pointsToSlice_singleton ⟨b_hd, 0⟩ (.own 1) .bot).mp $$ Hbhd_sl with Hbhd_c
  icases (PL.Iris.pointsToSlice_singleton ⟨b_tl, 0⟩ (.own 1) .bot).mp $$ Hbtl_sl with Hbtl_c
  icases (PL.Iris.pointsToSlice_singleton ⟨b_newLen, 0⟩ (.own 1) .bot).mp $$ Hbnl_sl with Hbnl_c
  icases (pointsToSlice_pair_elim a (.own 1) (.ptr ⟨bi, 0⟩) (.lit (.int ((len_t + 1 : Nat) : Int)))) $$ Ha_sl
    with ⟨Ha0, Ha1⟩
  icases (PL.Iris.pointsToSlice_singleton (a.shift 1) (.own 1) (.lit (.int ((len_t + 1 : Nat) : Int)))).mp $$ Ha1
    with Ha1_c
  icases (pointsToSlice_pair_elim ⟨bi, 0⟩ (.own 1) (.lit (.int h)) tl_cell) $$ Hbi_sl with ⟨Hbi0, Hbi1_sl⟩
  ihave Hbi1 : ⟨bi, 1⟩ ↦cell{.own 1} tl_cell $$ [Hbi1_sl]
  · irevert Hbi1_sl; dsimp only [PL.Addr.shift]; iintro Hbi1_sl
    iapply (PL.Iris.pointsToSlice_singleton ⟨bi, 1⟩ (.own 1) tl_cell).mp $$ Hbi1_sl
  iapply wp_callWrap_twp
  iapply PL.Iris.twp_seq
  iapply twp_bind_storeR
  iapply twp_bind_load
  iapply twp_bind_proj
  iapply PL.Iris.twp_load_cell $$ Hbxs_c; iintro Hbxs_c
  iapply PL.Iris.twp_proj
  iapply PL.Iris.twp_load_cell $$ Ha1_c; iintro Ha1_c
  iapply PL.Iris.twp_store_cell $$ Hblen_c; iintro Hblen_c
  iapply PL.Iris.twp_seq
  iapply twp_bind_ite
  iapply PL.Iris.twp_load_cell $$ Hblen_c; iintro Hblen_c
  iapply (PL.Iris.twp_ite_true (by omega))
  iapply PL.Iris.twp_seq
  iapply twp_bind_storeR
  iapply twp_bind_load
  iapply twp_bind_proj
  iapply PL.Iris.twp_load_cell $$ Hbxs_c; iintro Hbxs_c
  iapply PL.Iris.twp_proj
  have ha0_eq : a.shift 0 = a := by cases a; simp [PL.Addr.shift]
  rw [ha0_eq]
  iapply PL.Iris.twp_load_cell $$ Ha0; iintro Ha0
  iapply PL.Iris.twp_store_cell $$ Hbnode_c; iintro Hbnode_c
  iapply PL.Iris.twp_seq
  iapply twp_bind_storeR
  iapply twp_bind_load
  iapply twp_bind_proj
  iapply PL.Iris.twp_load_cell $$ Hbnode_c; iintro Hbnode_c
  iapply PL.Iris.twp_proj
  dsimp only [PL.Addr.shift]
  iapply PL.Iris.twp_load_cell $$ Hbi0; iintro Hbi0
  iapply PL.Iris.twp_store_cell $$ Hbhd_c; iintro Hbhd_c
  iapply PL.Iris.twp_seq
  iapply twp_bind_storeR
  iapply twp_bind_load
  iapply twp_bind_proj
  iapply PL.Iris.twp_load_cell $$ Hbnode_c; iintro Hbnode_c
  iapply PL.Iris.twp_proj
  dsimp only [PL.Addr.shift]
  iapply PL.Iris.twp_load_cell $$ Hbi1; iintro Hbi1
  iapply PL.Iris.twp_store_cell $$ Hbtl_c; iintro Hbtl_c
  iapply PL.Iris.twp_seq
  iapply twp_bind_storeR
  iapply twp_bind_binopL
  iapply PL.Iris.twp_load_cell $$ Hblen_c; iintro Hblen_c
  iapply PL.Iris.twp_binop
  dsimp only [PL.Iris.evalBinOp]
  have hsub_eq : ((len_t + 1 : Nat) : Int) - 1 = (len_t : Int) := by omega
  rw [hsub_eq]
  iapply PL.Iris.twp_store_cell $$ Hbnl_c; iintro Hbnl_c
  iapply PL.Iris.twp_seq
  iapply twp_bind_storeR
  iapply PL.Iris.twp_load_cell $$ Hbtl_c; iintro Hbtl_c
  iapply twp_bind_storeL
  iapply twp_bind_proj
  iapply PL.Iris.twp_load_cell $$ Hbxs_c; iintro Hbxs_c
  iapply PL.Iris.twp_proj
  rw [ha0_eq]
  iapply PL.Iris.twp_store_cell $$ Ha0; iintro Ha0
  iapply PL.Iris.twp_seq
  iapply twp_bind_storeR
  iapply PL.Iris.twp_load_cell $$ Hbnl_c; iintro Hbnl_c
  iapply twp_bind_storeL
  iapply twp_bind_proj
  iapply PL.Iris.twp_load_cell $$ Hbxs_c; iintro Hbxs_c
  iapply PL.Iris.twp_proj
  try (dsimp only [PL.Addr.shift])
  iapply PL.Iris.twp_store_cell $$ Ha1_c; iintro Ha1_c
  ihave Hbi_sl : ⟨bi, 0⟩ ↦slice [.lit (.int h), tl_cell] $$ [Hbi0 Hbi1]
  · iapply pointsToSlice_pair_intro
    isplitl [Hbi0]; · iexact Hbi0
    · rw [show (({ blockId := bi, offset := 0 } : PL.Addr).shift 1) = ⟨bi, 1⟩ from rfl]
      iapply (PL.Iris.pointsToSlice_singleton ⟨bi, 1⟩ (.own 1) tl_cell).mpr $$ Hbi1
  iapply PL.Iris.twp_seq
  iapply twp_bind_free
  iapply PL.Iris.twp_load_cell $$ Hbnode_c; iintro Hbnode_c
  iapply (PL.Iris.twp_free (sz := 2) rfl) $$ Hbi_sz Hbi_sl
  iapply twp_bind_storeR
  iapply twp_bind_splatR
  iapply twp_bind_splatL
  iapply PL.Iris.twp_load_cell $$ Hbhd_c; iintro Hbhd_c
  iapply PL.Iris.twp_splat
  iapply PL.Iris.twp_splat
  iapply (PL.Iris.twp_store (by decide) (by simp)) $$ Hret_sl; iintro Hret_sl
  iapply PL.Iris.twp_val
  irevert Hret_sl; simp only [List.cons_append, List.nil_append]; iintro Hret_sl
  ihave Ha_back : a ↦slice [tl_cell, .lit (.int (len_t : Int))] $$ [Ha0 Ha1_c]
  · iapply pointsToSlice_pair_intro
    isplitl [Ha0]; · iexact Ha0
    · dsimp only [PL.Addr.shift]
      iapply (PL.Iris.pointsToSlice_singleton { blockId := a.blockId, offset := a.offset + 1 } (.own 1) (.lit (.int (len_t : Int)))).mpr $$ Ha1_c
  iapply (PL.Iris.wp_callWrap_ret
    [(b_xs, [.ptr a]), (b_len, [.lit (.int ((len_t + 1 : Nat) : Int))]), (b_node, [.ptr ⟨bi, 0⟩]),
     (b_hd, [.lit (.int h)]), (b_tl, [tl_cell]), (b_newLen, [.lit (.int (len_t : Int))])]
    (localBlocks := [b_xs, b_len, b_node, b_hd, b_tl, b_newLen]) (retSz := 2)
    (v_ret := [.lit (.int 1), .lit (.int h)]) rfl rfl) $$
    [Hbxs_sz Hbxs_c Hblen_sz Hblen_c Hbnode_sz Hbnode_c Hbhd_sz Hbhd_c Hbtl_sz Hbtl_c Hbnl_sz Hbnl_c]
    Hret_sz Hret_sl (HΦ $$ Ha_back)
  simp only [PL.Iris.ownBlocks_cons, PL.Iris.ownBlocks_nil]
  isplitl [Hbxs_sz]; · iexact Hbxs_sz
  isplitl [Hbxs_c]; · iapply (PL.Iris.pointsToSlice_singleton ⟨b_xs, 0⟩ (.own 1) (.ptr a)).mpr $$ Hbxs_c
  isplitl [Hblen_sz]; · iexact Hblen_sz
  isplitl [Hblen_c]; · iapply (PL.Iris.pointsToSlice_singleton ⟨b_len, 0⟩ (.own 1) (.lit (.int ((len_t + 1 : Nat) : Int)))).mpr $$ Hblen_c
  isplitl [Hbnode_sz]; · iexact Hbnode_sz
  isplitl [Hbnode_c]; · iapply (PL.Iris.pointsToSlice_singleton ⟨b_node, 0⟩ (.own 1) (.ptr ⟨bi, 0⟩)).mpr $$ Hbnode_c
  isplitl [Hbhd_sz]; · iexact Hbhd_sz
  isplitl [Hbhd_c]; · iapply (PL.Iris.pointsToSlice_singleton ⟨b_hd, 0⟩ (.own 1) (.lit (.int h))).mpr $$ Hbhd_c
  isplitl [Hbtl_sz]; · iexact Hbtl_sz
  isplitl [Hbtl_c]; · iapply (PL.Iris.pointsToSlice_singleton ⟨b_tl, 0⟩ (.own 1) tl_cell).mpr $$ Hbtl_c
  isplitl [Hbnl_sz]; · iexact Hbnl_sz
  isplitl [Hbnl_c]; · iapply (PL.Iris.pointsToSlice_singleton ⟨b_newLen, 0⟩ (.own 1) (.lit (.int (len_t : Int)))).mpr $$ Hbnl_c
  · ipureintro; trivial

private theorem listPopFrontBack_concreteAbsInterpG {hlc : HasLC} {E : CoPset}
    {GF : BundledGFunctors} [LLBC.Iris.LLBCGS hlc GF]
    [HasMagicSpecs GF EmptyE]
    {u : LLBC.Unnamed} {ℓ_pl : LLBC.Loan} (xs_out : List Int) (ptrs_out : List PL.BlockId) :
    ⊢@{IProp GF}
      (u ↦anon (LLBC.Val.borrowMut ℓ_pl (.extern .intList (.intList xs_out) ptrs_out))) -∗
      ConcreteAbsInterpG (Eff := EmptyE) E
        [] [(ℓ_pl, LLBCSharp.Ty.extern .intList)] [] []
        (LLBCSharp.wrapBackClosure [] [LLBCSharp.DataTy.extern .intList] (fun _ => .ret xs_out))
        Bool.true := by
  let b_back : LLBCSharp.BackClosure EmptyE :=
    LLBCSharp.wrapBackClosure [] [LLBCSharp.DataTy.extern .intList] (fun _ => .ret xs_out)
  iintro Hu
  dsimp only [ConcreteAbsInterpG]
  isplit
  · iintro _ Hraw; imodintro; iexact Hraw
  iintro %loanHVs %Φ_panic %Ψ %hlen_l Hwp _ _
  have hnil : loanHVs = [] := List.eq_nil_of_length_eq_zero hlen_l
  subst hnil
  have hb_eq : b_back [] = ITree.ret [.extern (.intList xs_out)] := by
    dsimp only [b_back]
    change LLBCSharp.wrapBackClosure [] [LLBCSharp.DataTy.extern .intList]
        (fun _ => .ret xs_out) (LLBCSharp.toDataTupleD [] ()) = _
    rw [LLBCSharp.wrapBackClosure_toDataTupleD, ITree.bind_ret]
    rfl
  irevert Hwp
  dsimp only [wpMWith]
  dsimp only [b_back] at hb_eq
  rw [hb_eq, wpWith_ret]
  iintro HΨ
  imod HΨ
  imodintro
  iexists [.extern (.intList xs_out)]
  isplitl []; · ipureintro; rfl
  iframe HΨ
  rw [absMutBorrowOutputs.eq_def]
  dsimp only
  isplitl [Hu]
  · isplitl [Hu]
    · iexists u, (.extern .intList (.intList xs_out) ptrs_out)
      dsimp only [id]
      iframe Hu
      ipureintro; exact OwnPlainValTy.extern ptrs_out rfl
    · rw [absMutBorrowOutputs.eq_def]
      dsimp only; ipureintro; trivial
  · unfold rawShrTokBag; ipureintro; trivial

theorem listPopFront_externFnBodySound {hlc : HasLC} {st : Stuckness} {E : CoPset}
    {GF : BundledGFunctors} [LLBC.Iris.LLBCGS hlc GF]
    {lp : LinkedProg EmptyE} {MSpecs : MagicSpecs GF EmptyE}
    (hsub : ↑LLBC.Iris.llbcN ⊆ E)
    (hfind : lp.fnEnv "list_pop_front" = some listPopFrontExtern.fSem) :
    ExternFnBodySound st E MSpecs lp listPopFrontExtern := by
  refine externFnBodySound_of_fnLean (hlc := hlc) (st := st) (E := E) (GF := GF)
    (MSpecs := MSpecs) (ef := listPopFrontExtern) (fLean := listPopFrontFn) hfind rfl ?_
  intro i _ hfd u_anons args hlen_ll hlen_hv hlen_u hargs htm hshr
  change List Int at args
  have hlen_pls : i.arg_pls.length = 1 := by
    simpa [hfd, listPopFrontExtern, ExternFun.ofFnLean, listPopFrontSig] using i.hlen_pls
  dsimp only [listPopFrontExtern, ExternFun.ofFnLean, listPopFrontSig, LLBC.FunSig.toSymbolicStub] at hlen_ll hlen_u
  have hwrap_pop : ∀ (v : Unit ⊕ Int) (xs_out : List Int),
      LLBCSharp.wrapReturnData (E := EmptyE) listPopFrontSig.toSymbolicStub (v, fun _ => .ret xs_out) =
        (match v with
          | .inl () => LLBCSharp.DataVal.inl (.lit .unit)
          | .inr h => LLBCSharp.DataVal.inr (.lit (.int h)),
          [@LLBCSharp.wrapBackClosure EmptyE [] [LLBCSharp.DataTy.extern .intList] (fun _ => .ret xs_out)]) := by
    intro v xs_out
    unfold LLBCSharp.wrapReturnData
    split
    · rcases v with ⟨⟩ | h <;> (dsimp only [LLBCSharp.toDataVal]; erw [cast_eq]; rfl)
    · rename_i hneg; exact False.elim (hneg rfl)
  obtain ⟨vs_xs, hvs_eq⟩ : ∃ vs_xs, i.arg_pls = [vs_xs] := by
    rcases x : i.arg_pls with _ | ⟨a, _ | _⟩ <;> simp_all
  obtain ⟨v_xs, hv_eq⟩ : ∃ v_xs, i.arg_llbcs = [v_xs] := by
    rcases x : i.arg_llbcs with _ | ⟨a, _ | _⟩ <;> simp_all
  obtain ⟨u_xs, rfl⟩ : ∃ u_xs, u_anons = [u_xs] := by
    rcases x : u_anons with _ | ⟨a, _ | _⟩ <;> simp_all
  rw [hv_eq, hargs] at htm
  dsimp only [listPopFrontExtern, ExternFun.ofFnLean, listPopFrontSig, LLBC.FunSig.toSymbolicStub, List.map,
    LLBCSharp.toSymbolicTy, List.zip_cons_cons, List.zip_nil_left,
    LLBCSharp.toDataTuple, LLBCSharp.toDataVal] at htm hargs
  cases htm with
  | cons htm_xs _ =>
    cases htm_xs with
    | plain hnb _ => cases hnb
    | @«mut» _ _ ℓ_pl v_in_llbc _ _ hp_in =>
      cases hp_in with
      | extern ptrs hev =>
        cases hev
        have hshr_nil : i.shrArgs = [] := by
          rw [hv_eq, hargs] at hshr
          dsimp only [listPopFrontExtern, ExternFun.ofFnLean, listPopFrontSig, LLBC.FunSig.toSymbolicStub,
            List.map, LLBCSharp.toSymbolicTy, LLBCSharp.toDataTuple, LLBCSharp.toDataVal] at hshr
          simp only [List.zip_cons_cons, List.zip_nil_left, List.flatMap_cons, List.flatMap_nil,
            List.append_nil, llbcShrLeaves] at hshr
          rcases hx : i.shrArgs with _ | ⟨_, _⟩
          · rfl
          · rw [hx] at hshr; cases hshr
        rw [hvs_eq, hv_eq]
        dsimp only [List.zip, List.zipWith, listPopFrontExtern, ExternFun.ofFnLean, listPopFrontSig,
          listPopFrontFn, LLBC.FunSig.toSymbolicStub]
        iintro #Hinv _ _ ⟨⟨Hvc_xs, Hu_xs⟩, _⟩ _ Hwp
          %calleeEnv %paramBlocks %localBlocks' %retBlock ⟨%hpb, %hlb, %hlu⟩
        rcases paramBlocks with _ | ⟨b_xs, _ | _⟩ <;> try cases hpb
        rcases localBlocks' with _ | ⟨b_len, _ | ⟨b_node, _ | ⟨b_hd, _ | ⟨b_tl, _ | ⟨b_newLen, _ | _⟩⟩⟩⟩⟩ <;>
          try cases hlb
        rw [show listPopFrontPLDecl.retSz = 2 from rfl,
          show listPopFrontPLDecl.locals =
            [("len", 1), ("node", 1), ("hd", 1), ("tl", 1), ("new_len", 1)] from rfl]
        dsimp only [List.zipWith, List.map, List.replicate]
        simp only [List.cons_append, List.nil_append]
        iintro Hret_sz Hret_sl Hown
        have hxs : calleeEnv "xs" = some b_xs := by
          simpa [listPopFrontExtern, ExternFun.ofFnLean, listPopFrontPLDecl, PL.Iris.lookupVarBlock] using hlu "xs"
        have hlen : calleeEnv "len" = some b_len := by
          simpa [listPopFrontExtern, ExternFun.ofFnLean, listPopFrontPLDecl, PL.Iris.lookupVarBlock] using hlu "len"
        have hnode : calleeEnv "node" = some b_node := by
          simpa [listPopFrontExtern, ExternFun.ofFnLean, listPopFrontPLDecl, PL.Iris.lookupVarBlock] using hlu "node"
        have hhd : calleeEnv "hd" = some b_hd := by
          simpa [listPopFrontExtern, ExternFun.ofFnLean, listPopFrontPLDecl, PL.Iris.lookupVarBlock] using hlu "hd"
        have htl : calleeEnv "tl" = some b_tl := by
          simpa [listPopFrontExtern, ExternFun.ofFnLean, listPopFrontPLDecl, PL.Iris.lookupVarBlock] using hlu "tl"
        have hnl : calleeEnv "new_len" = some b_newLen := by
          simpa [listPopFrontExtern, ExternFun.ofFnLean, listPopFrontPLDecl, PL.Iris.lookupVarBlock] using hlu "new_len"
        have hret : calleeEnv "ret" = some retBlock := by
          simpa [listPopFrontExtern, ExternFun.ofFnLean, listPopFrontPLDecl, PL.Iris.lookupVarBlock] using hlu "ret"
        irevert Hvc_xs; rw [LLBC.Iris.HasValConcretizes.eq_def]; iintro Hvc_xs
        icases Hvc_xs with ⟨%a, %hvs_xs, #Haddr⟩
        subst hvs_xs
        iapply _root_.Iris.fupd_wp
        imod (llbcInv_extract_anon_borrowMut_intList hsub) $$ Hinv Hu_xs Haddr
          with ⟨Hu_raw, _, ⟨%vs_list, %hstack, Ha_sl⟩, Hheap⟩
        imodintro
        rcases hstack with ⟨hplen, rfl⟩
        irevert Hheap; unfold LLBC.Iris.externHeap; iintro Hheap
        icases Hheap with ⟨_, Hnodes⟩
        iapply _root_.Iris.wp_fupd
        cases args with
        | nil =>
          have hptrs_nil : ptrs = [] := List.eq_nil_of_length_eq_zero hplen
          subst hptrs_nil
          irevert Ha_sl; dsimp only [LLBC.Iris.ExternHeadCell, List.length]; iintro Ha_sl
          iapply (wp_listPopFront_pl_body_nil hxs hlen hnode hhd htl hnl hret) $$
            Hret_sz Hret_sl Hown Ha_sl
          iintro Ha_sl
          iapply _root_.Iris.BI.later_intro
          ihave Hheap0 : LLBC.Iris.externHeap 1 .intList (.intList []) [] $$ []
          · iapply (externHeap_intList_nil 1)
          imod (llbcInv_restore_anon_borrowMut_intList hsub (xs' := []) (ptrs' := [])) $$
            Hinv Hu_raw Haddr [Ha_sl] Hheap0 with ⟨Hu_rest, _⟩
          · iexists [.lit (.int 0), .lit (.int 0)]; iframe Ha_sl; ipureintro; exact ⟨rfl, rfl⟩
          have hvc_inl : ⊢@{IProp GF} LLBC.Iris.HasValConcretizes
              ((LLBC.Val.lit .unit).left .int) [.lit (.int 0), .lit .unit] := by
            rw [LLBC.Iris.HasValConcretizes.eq_def]
            iexists [.lit .unit], []
            isplitl []; · ipureintro; exact ⟨rfl, rfl⟩
            · rw [LLBC.Iris.HasValConcretizes.eq_def]; ipureintro; rfl
          ihave #Hvc_ret := hvc_inl
          imod (llbcInv_alloc_anon_copy hsub rfl (LLBC.CopyVal.sumLeft (τ₁ := .int) (.scalar .unit))) $$
            Hinv Hvc_ret with ⟨%u_ret, Hu_ret⟩
          imodintro
          let b_back : LLBCSharp.BackClosure EmptyE :=
            LLBCSharp.wrapBackClosure [] [LLBCSharp.DataTy.extern .intList] (fun _ => .ret [])
          unfold funSpecPost; dsimp only [LLBCSharp.FunDecl.hasMutSignature, LLBCSharp.Ty.hasMutBorrows]
          rw [hfd]
          dsimp only [listPopFrontExtern, ExternFun.ofFnLean, listPopFrontSig, LLBC.FunSig.toSymbolicStub,
            LLBCSharp.toSymbolicTy, LLBCSharp.FunDecl.hasMutSignature, LLBCSharp.Ty.hasMutBorrows,
            List.any, List.map]
          iexists ((LLBC.Val.lit .unit).left .int), u_ret, (LLBCSharp.DataVal.inl (.lit .unit)), [b_back], []
          isplitl []
          · ipureintro
            exact ⟨rfl, rfl, rfl, TyMatchesLLBC.plain rfl (.left (.unit) rfl), rfl, .nil⟩
          iframe Hvc_ret Hu_ret
          isplitl []; · unfold rawShrTokBag; dsimp only [List.map]; ipureintro; trivial
          isplitl [Hwp]
          · simp only [Bool.or_false, ↓reduceIte]
            irevert Hwp
            erw [wpWith_ret, hwrap_pop (.inl ()) []]
            iintro H; iexact H
          · rw [hv_eq, hshr_nil]
            simp only [Bool.or_false, Bool.not_false, ↓reduceIte,
              List.zip_cons_cons, List.zip_nil_left]
            iapply BI.BigSepL.bigSepL_singleton.mpr
            rw [show LLBCSharp.IrisWP.llbcLoansAt 0 (LLBCSharp.Ty.unit.sum LLBCSharp.Ty.int)
                  ((LLBC.Val.lit .unit).left .int) = [] from rfl,
                show List.flatMap (fun q : (String × LLBCSharp.Ty) × LLBC.Val =>
                      LLBCSharp.IrisWP.llbcLoansAt 0 q.1.2 q.2)
                    [(("xs", LLBCSharp.Ty.refMut 0 (LLBCSharp.Ty.extern .intList)),
                        LLBC.Val.borrowMut ℓ_pl (LLBC.Val.extern .intList (.intList []) []))] =
                  [(ℓ_pl, LLBCSharp.Ty.extern .intList)] from rfl,
                show LLBCSharp.IrisWP.shrTokAt (0 : LLBC.RegionVar) ([] : List _) = [] from rfl]
            let _ : HasMagicSpecs GF EmptyE := { mspecs := MSpecs }
            iapply listPopFrontBack_concreteAbsInterpG $$ Hu_rest
        | cons h t =>
          cases ptrs with
          | nil => cases hplen
          | cons bi ptrs' =>
            have hplen' : ptrs'.length = t.length := by simpa using hplen
            irevert Hnodes; unfold LLBC.Iris.externListNodes; iintro Hnodes
            icases Hnodes with ⟨Hbi_sz, Hbi_sl, Hnodes_t⟩
            irevert Ha_sl; dsimp only [LLBC.Iris.ExternHeadCell, List.length]; iintro Ha_sl
            iapply (wp_listPopFront_pl_body_cons hxs hlen hnode hhd htl hnl hret) $$
              Hret_sz Hret_sl Hown Ha_sl Hbi_sz Hbi_sl
            iintro Ha_sl
            iapply _root_.Iris.BI.later_intro
            ihave Hheap_t : LLBC.Iris.externHeap 1 .intList (.intList t) ptrs' $$ [Hnodes_t]
            · unfold LLBC.Iris.externHeap; isplitl []; · ipureintro; exact hplen'
              · iexact Hnodes_t
            imod (llbcInv_restore_anon_borrowMut_intList hsub (xs' := t) (ptrs' := ptrs')) $$
              Hinv Hu_raw Haddr [Ha_sl] Hheap_t with ⟨Hu_rest, _⟩
            · iexists [LLBC.Iris.ExternHeadCell ptrs', .lit (.int (t.length : Int))]
              isplitr [Ha_sl]
              · ipureintro; exact ⟨hplen', rfl⟩
              · dsimp only [LLBC.Iris.ExternHeadCell]; iexact Ha_sl
            have hvc_inr : ⊢@{IProp GF} LLBC.Iris.HasValConcretizes
                ((LLBC.Val.lit (.int h)).right .unit) [.lit (.int 1), .lit (.int h)] := by
              rw [LLBC.Iris.HasValConcretizes.eq_def]
              iexists [.lit (.int h)], []
              isplitl []; · ipureintro; exact ⟨rfl, rfl⟩
              · rw [LLBC.Iris.HasValConcretizes.eq_def]; ipureintro; rfl
            ihave #Hvc_ret := hvc_inr
            imod (llbcInv_alloc_anon_copy hsub rfl (LLBC.CopyVal.sumRight (τ₀ := .unit) (.scalar (.int h)))) $$
              Hinv Hvc_ret with ⟨%u_ret, Hu_ret⟩
            imodintro
            let b_back : LLBCSharp.BackClosure EmptyE :=
              LLBCSharp.wrapBackClosure [] [LLBCSharp.DataTy.extern .intList] (fun _ => .ret t)
            unfold funSpecPost; dsimp only [LLBCSharp.FunDecl.hasMutSignature, LLBCSharp.Ty.hasMutBorrows]
            rw [hfd]
            dsimp only [listPopFrontExtern, ExternFun.ofFnLean, listPopFrontSig, LLBC.FunSig.toSymbolicStub,
              LLBCSharp.toSymbolicTy, LLBCSharp.FunDecl.hasMutSignature, LLBCSharp.Ty.hasMutBorrows,
              List.any, List.map]
            iexists ((LLBC.Val.lit (.int h)).right .unit), u_ret, (LLBCSharp.DataVal.inr (.lit (.int h))), [b_back], []
            isplitl []
            · ipureintro
              exact ⟨rfl, rfl, rfl, TyMatchesLLBC.plain rfl (.right (.int h) rfl), rfl, .nil⟩
            iframe Hvc_ret Hu_ret
            isplitl []; · unfold rawShrTokBag; dsimp only [List.map]; ipureintro; trivial
            isplitl [Hwp]
            · simp only [Bool.or_false, ↓reduceIte]
              irevert Hwp
              erw [wpWith_ret, hwrap_pop (.inr h) t]
              iintro H; iexact H
            · rw [hv_eq, hshr_nil]
              simp only [Bool.or_false, Bool.not_false, ↓reduceIte,
                List.zip_cons_cons, List.zip_nil_left]
              iapply BI.BigSepL.bigSepL_singleton.mpr
              rw [show LLBCSharp.IrisWP.llbcLoansAt 0 (LLBCSharp.Ty.unit.sum LLBCSharp.Ty.int)
                    ((LLBC.Val.lit (.int h)).right .unit) = [] from rfl,
                  show List.flatMap (fun q : (String × LLBCSharp.Ty) × LLBC.Val =>
                        LLBCSharp.IrisWP.llbcLoansAt 0 q.1.2 q.2)
                      [(("xs", LLBCSharp.Ty.refMut 0 (LLBCSharp.Ty.extern .intList)),
                          LLBC.Val.borrowMut ℓ_pl (LLBC.Val.extern .intList (.intList (h :: t)) (bi :: ptrs')))] =
                    [(ℓ_pl, LLBCSharp.Ty.extern .intList)] from rfl,
                  show LLBCSharp.IrisWP.shrTokAt (0 : LLBC.RegionVar) ([] : List _) = [] from rfl]
              let _ : HasMagicSpecs GF EmptyE := { mspecs := MSpecs }
              iapply listPopFrontBack_concreteAbsInterpG $$ Hu_rest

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

private theorem externListNodes_cons_elim {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF]
    (q : Qp) (x : Int) (xs : List Int) (bi : PL.BlockId) (ptrs : List PL.BlockId) :
    ⊢@{IProp GF}
      LLBC.Iris.externListNodes q (x :: xs) (bi :: ptrs) -∗
      (bi ↦sz{.own q} 2) ∗
      (⟨bi, 0⟩ ↦cell{.own q} .lit (.int x)) ∗
      (⟨bi, 1⟩ ↦cell{.own q} LLBC.Iris.ExternHeadCell ptrs) ∗
      LLBC.Iris.externListNodes q xs ptrs := by
  iintro Hnodes
  irevert Hnodes; dsimp only [LLBC.Iris.externListNodes]
  iintro ⟨Hsz, Hsl, Htail⟩
  icases (pointsToSlice_pair_elim ⟨bi, 0⟩ (.own q) (.lit (.int x)) (LLBC.Iris.ExternHeadCell ptrs)) $$ Hsl
    with ⟨Hc0, Hc1_sl⟩
  ihave Hc1 : ⟨bi, 1⟩ ↦cell{.own q} LLBC.Iris.ExternHeadCell ptrs $$ [Hc1_sl]
  · irevert Hc1_sl; dsimp only [PL.Addr.shift]; iintro Hc1_sl
    iapply (PL.Iris.pointsToSlice_singleton ⟨bi, 1⟩ (.own q) (LLBC.Iris.ExternHeadCell ptrs)).mp $$ Hc1_sl
  isplitl [Hsz]; · iexact Hsz
  isplitl [Hc0]; · iexact Hc0
  isplitl [Hc1]; · iexact Hc1
  iexact Htail

private theorem externListNodes_cons_cells {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF]
    (q : Qp) (x : Int) (xs : List Int) (bi : PL.BlockId) (ptrs : List PL.BlockId) :
    ⊢@{IProp GF}
      (bi ↦sz{.own q} 2) -∗
      (⟨bi, 0⟩ ↦cell{.own q} .lit (.int x)) -∗
      (⟨bi, 1⟩ ↦cell{.own q} LLBC.Iris.ExternHeadCell ptrs) -∗
      LLBC.Iris.externListNodes q xs ptrs -∗
      LLBC.Iris.externListNodes q (x :: xs) (bi :: ptrs) := by
  iintro Hsz Hc0 Hc1 Htail
  dsimp only [LLBC.Iris.externListNodes]
  isplitl [Hsz]; · iexact Hsz
  isplitr [Htail]
  · iapply pointsToSlice_pair_intro
    isplitl [Hc0]; · iexact Hc0
    · rw [show (({ blockId := bi } : PL.Addr).shift 1) = ⟨bi, 1⟩ from rfl]
      iapply (PL.Iris.pointsToSlice_singleton ⟨bi, 1⟩ (.own q) (LLBC.Iris.ExternHeadCell ptrs)).mpr $$ Hc1
  · iexact Htail

private theorem twp_listIndex_loop {hlc : HasLC} {st : Stuckness} {E : CoPset}
    {GF : BundledGFunctors} [LLBC.Iris.LLBCGS hlc GF]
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
      LLBC.Iris.externListNodes q (x_hd :: xs_tl) (bi_cur :: ptrs_tl) -∗
      ((⟨b_cond, 0⟩ ↦cell .lit (.int 1)) -∗
       (⟨b_cur, 0⟩ ↦cell .ptr ⟨(bi_cur :: ptrs_tl)[rem]'(by simp [hlen]; omega), 0⟩) -∗
       (⟨b_rem, 0⟩ ↦cell .lit (.int 0)) -∗
       LLBC.Iris.externListNodes q (x_hd :: xs_tl) (bi_cur :: ptrs_tl) -∗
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
    rw [hcond, hrem]
    dsimp only
    iapply PL.Iris.twp_seq
    iapply twp_bind_storeR
    iapply twp_bind_binopL
    iapply PL.Iris.twp_load_cell $$ Hbrem; iintro Hbrem
    iapply PL.Iris.twp_binop
    dsimp only [PL.Iris.evalBinOp]
    rw [show ((0 : Nat) : Int) = 0 from rfl]
    simp only [↓reduceIte]
    iapply PL.Iris.twp_store_cell $$ Hbcond; iintro Hbcond
    iapply twp_bind_ite
    iapply PL.Iris.twp_load_cell $$ Hbcond; iintro Hbcond
    iapply (PL.Iris.twp_ite_true (by decide))
    iapply PL.Iris.twp_val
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
        icases (externListNodes_cons_elim q x_hd (x_next :: xs_tl2) bi_cur (bi_next :: ptrs_tl2)) $$ Hnodes
          with ⟨Hbi_sz, Hbi0, Hbi1_raw, Htail⟩
        ihave Hbi1 : ⟨bi_cur, 1⟩ ↦cell{.own q} .ptr ⟨bi_next, 0⟩ $$ [Hbi1_raw]
        · dsimp only [LLBC.Iris.ExternHeadCell]; iexact Hbi1_raw
        dsimp only [listIndexLoopStmt]
        iapply twp_pl_loop
        dsimp only [PL.Iris.toRuntimeStmt, PL.Iris.toRuntimeRval,
          PL.Iris.toRuntimeOperand, PL.Iris.toRuntimePlace]
        rw [hcond, hcur, hrem]
        dsimp only
        iapply PL.Iris.twp_seq
        iapply twp_bind_storeR
        iapply twp_bind_binopL
        iapply PL.Iris.twp_load_cell $$ Hbrem; iintro Hbrem
        iapply PL.Iris.twp_binop
        dsimp only [PL.Iris.evalBinOp]
        simp only [show ¬(((rem' + 1 : Nat) : Int) = 0) from by omega, ↓reduceIte]
        iapply PL.Iris.twp_store_cell $$ Hbcond; iintro Hbcond
        iapply twp_bind_ite
        iapply PL.Iris.twp_load_cell $$ Hbcond; iintro Hbcond
        iapply PL.Iris.twp_ite_false
        iapply PL.Iris.twp_seq
        iapply twp_bind_storeR
        iapply twp_bind_load
        iapply twp_bind_proj
        iapply PL.Iris.twp_load_cell $$ Hbcur; iintro Hbcur
        iapply PL.Iris.twp_proj
        dsimp only [PL.Addr.shift]
        iapply PL.Iris.twp_load_cell $$ Hbi1; iintro Hbi1
        iapply PL.Iris.twp_store_cell $$ Hbcur; iintro Hbcur
        iapply PL.Iris.twp_seq
        iapply twp_bind_storeR
        iapply twp_bind_binopL
        iapply PL.Iris.twp_load_cell $$ Hbrem; iintro Hbrem
        iapply PL.Iris.twp_binop
        dsimp only [PL.Iris.evalBinOp]
        rw [show ((rem' + 1 : Nat) : Int) - 1 = (rem' : Int) from by omega]
        iapply PL.Iris.twp_store_cell $$ Hbrem; iintro Hbrem
        iapply PL.Iris.twp_val
        ihave Hih : WP (PL.Iris.toRuntimeStmt calleeEnv listIndexLoopStmt) @ st ; E [{ Φ }]
            $$ [Hbcond Hbcur Hbrem Htail Hbi_sz Hbi0 Hbi1 HΦ]
        · iapply (ih x_next xs_tl2 bi_next ptrs_tl2 hlen' hrem_le' (.lit (.int 0)))
            $$ Hbcond Hbcur Hbrem Htail
          iintro Hbcond Hbcur Hbrem Htail
          irevert HΦ; simp only [List.getElem_cons_succ]; iintro HΦ
          ihave Hbi1' : (⟨bi_cur, 1⟩ ↦cell{.own q} LLBC.Iris.ExternHeadCell (bi_next :: ptrs_tl2)) $$ [Hbi1]
          · dsimp only [LLBC.Iris.ExternHeadCell]; iexact Hbi1
          iapply HΦ $$ Hbcond Hbcur Hbrem
          iapply (externListNodes_cons_cells q x_hd (x_next :: xs_tl2) bi_cur (bi_next :: ptrs_tl2))
            $$ Hbi_sz Hbi0 Hbi1' Htail
        irevert Hih
        dsimp only [listIndexLoopStmt, PL.Iris.toRuntimeStmt, PL.Iris.toRuntimeRval,
          PL.Iris.toRuntimeOperand, PL.Iris.toRuntimePlace]
        rw [hcond, hcur, hrem]; dsimp only
        iintro Hih; iexact Hih

private theorem twp_bind_binopR {hlc : HasLC} {st : Stuckness} {E : CoPset}
    {GF : BundledGFunctors} [PL.Iris.PLGS hlc GF]
    {op : PL.BinOp} {v₀ : PL.PLVal} {e₁ : PL.Iris.Expr} {Φ : PL.Iris.RtVal → IProp GF} :
    ⊢@{IProp GF}
      WP e₁ @ st ; E [{ v, WP (PL.Iris.Expr.binop op (.val (.val v₀)) (.val v)) @ st ; E [{ Φ }] }] -∗
      WP (PL.Iris.Expr.binop op (.val (.val v₀)) e₁) @ st ; E [{ Φ }] := by
  iintro H
  have hb : PL.Iris.Expr.binop op (.val (.val v₀)) e₁ =
      (PL.Iris.EctxItem.binopR op v₀).fillItem e₁ := rfl
  rw [hb]; iapply (PL.Iris.twp_bind_fillItem (.binopR op v₀))
  dsimp only [PL.Iris.EctxItem.fillItem]; iexact H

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
  icases (PL.Iris.pointsToSlice_singleton ⟨b_idx, 0⟩ (.own 1) (.lit (.int idx))).mp $$ Hbidx_sl with Hbidx_c
  icases (PL.Iris.pointsToSlice_singleton ⟨b_cond, 0⟩ (.own 1) .bot).mp $$ Hbcond_sl with Hbcond_c
  dsimp only [listIndexBodyPL, PL.Iris.toRuntimeStmt, PL.Iris.toRuntimeRval,
    PL.Iris.toRuntimeOperand, PL.Iris.toRuntimePlace]
  rw [hidx, hcond]
  dsimp only
  iapply wp_callWrap_twp
  iapply PL.Iris.twp_seq
  iapply twp_bind_storeR
  iapply twp_bind_binopL
  iapply PL.Iris.twp_load_cell $$ Hbidx_c; iintro Hbidx_c
  iapply PL.Iris.twp_binop
  dsimp only [PL.Iris.evalBinOp]
  simp only [show idx ≤ -1 from by omega, ↓reduceIte]
  iapply PL.Iris.twp_store_cell $$ Hbcond_c; iintro Hbcond_c
  iapply PL.Iris.twp_seq
  iapply twp_bind_ite
  iapply PL.Iris.twp_load_cell $$ Hbcond_c; iintro Hbcond_c
  iapply (PL.Iris.twp_ite_true (by decide))
  iapply PL.Iris.twp_val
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
  icases (PL.Iris.pointsToSlice_singleton ⟨b_xs, 0⟩ (.own 1) (.ptr a)).mp $$ Hbxs_sl with Hbxs_c
  icases (PL.Iris.pointsToSlice_singleton ⟨b_idx, 0⟩ (.own 1) (.lit (.int idx))).mp $$ Hbidx_sl with Hbidx_c
  icases (PL.Iris.pointsToSlice_singleton ⟨b_cond, 0⟩ (.own 1) .bot).mp $$ Hbcond_sl with Hbcond_c
  icases (PL.Iris.pointsToSlice_singleton ⟨b_len, 0⟩ (.own 1) .bot).mp $$ Hblen_sl with Hblen_c
  dsimp only [listIndexBodyPL, PL.Iris.toRuntimeStmt, PL.Iris.toRuntimeRval,
    PL.Iris.toRuntimeOperand, PL.Iris.toRuntimePlace]
  rw [hxs, hidx, hcond, hlen_v]
  dsimp only
  iapply wp_callWrap_twp
  iapply PL.Iris.twp_seq
  iapply twp_bind_storeR; iapply twp_bind_binopL
  iapply PL.Iris.twp_load_cell $$ Hbidx_c; iintro Hbidx_c
  iapply PL.Iris.twp_binop; dsimp only [PL.Iris.evalBinOp]
  simp only [show ¬(idx ≤ -1) from by omega, ↓reduceIte]
  iapply PL.Iris.twp_store_cell $$ Hbcond_c; iintro Hbcond_c
  iapply PL.Iris.twp_seq
  iapply twp_bind_ite
  iapply PL.Iris.twp_load_cell $$ Hbcond_c; iintro Hbcond_c
  iapply PL.Iris.twp_ite_false; iapply PL.Iris.twp_val
  iapply PL.Iris.twp_seq
  iapply twp_bind_storeR; iapply twp_bind_load; iapply twp_bind_proj
  iapply PL.Iris.twp_load_cell $$ Hbxs_c; iintro Hbxs_c
  iapply PL.Iris.twp_proj
  iapply PL.Iris.twp_load_cell $$ Ha1_c; iintro Ha1_c
  iapply PL.Iris.twp_store_cell $$ Hblen_c; iintro Hblen_c
  iapply PL.Iris.twp_seq
  iapply twp_bind_storeR; iapply twp_bind_binopL
  iapply PL.Iris.twp_load_cell $$ Hblen_c; iintro Hblen_c
  iapply twp_bind_binopR
  iapply PL.Iris.twp_load_cell $$ Hbidx_c; iintro Hbidx_c
  iapply PL.Iris.twp_binop; dsimp only [PL.Iris.evalBinOp]
  simp only [hoob, ↓reduceIte]
  iapply PL.Iris.twp_store_cell $$ Hbcond_c; iintro Hbcond_c
  iapply PL.Iris.twp_seq
  iapply twp_bind_ite
  iapply PL.Iris.twp_load_cell $$ Hbcond_c; iintro Hbcond_c
  iapply (PL.Iris.twp_ite_true (by decide)); iapply PL.Iris.twp_val
  iapply PL.Iris.wp_callWrap_panic
  iexact HΦ

private theorem wp_listIndexBody_ok {hlc : HasLC} {st : Stuckness} {E : CoPset}
    {GF : BundledGFunctors} [LLBC.Iris.LLBCGS hlc GF]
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
      LLBC.Iris.externListNodes q (x_hd :: xs_tl) (bi_hd :: ptrs_tl) -∗
      ((a ↦slice{.own q} [.ptr ⟨bi_hd, 0⟩, .lit (.int ((x_hd :: xs_tl).length : Int))]) -∗
       LLBC.Iris.externListNodes q (x_hd :: xs_tl) (bi_hd :: ptrs_tl) -∗
       ▷ Φ (.val [.ptr ⟨(bi_hd :: ptrs_tl)[idx.toNat]'(by simp only [List.length_cons, hlen] at hlt ⊢; omega), 0⟩])) -∗
      WP (PL.Iris.Expr.callWrap [b_xs, b_idx, b_cond, b_len, b_cur, b_rem] retBlock 1
          (PL.Iris.toRuntimeStmt calleeEnv listIndexBodyPL)) @ st ; E {{ Φ }} := by
  simp only [PL.Iris.ownBlocks_cons, PL.Iris.ownBlocks_nil, List.length]
  iintro Hret_sz Hret_sl
    ⟨Hbxs_sz, Hbxs_sl, Hbidx_sz, Hbidx_sl, Hbcond_sz, Hbcond_sl,
     Hblen_sz, Hblen_sl, Hbcur_sz, Hbcur_sl, Hbrem_sz, Hbrem_sl, _⟩ Ha_sl Hnodes HΦ
  icases (PL.Iris.pointsToSlice_singleton ⟨b_xs, 0⟩ (.own 1) (.ptr a)).mp $$ Hbxs_sl with Hbxs_c
  icases (PL.Iris.pointsToSlice_singleton ⟨b_idx, 0⟩ (.own 1) (.lit (.int idx))).mp $$ Hbidx_sl with Hbidx_c
  icases (PL.Iris.pointsToSlice_singleton ⟨b_cond, 0⟩ (.own 1) .bot).mp $$ Hbcond_sl with Hbcond_c
  icases (PL.Iris.pointsToSlice_singleton ⟨b_len, 0⟩ (.own 1) .bot).mp $$ Hblen_sl with Hblen_c
  icases (PL.Iris.pointsToSlice_singleton ⟨b_cur, 0⟩ (.own 1) .bot).mp $$ Hbcur_sl with Hbcur_c
  icases (PL.Iris.pointsToSlice_singleton ⟨b_rem, 0⟩ (.own 1) .bot).mp $$ Hbrem_sl with Hbrem_c
  icases (PL.Iris.pointsToSlice_singleton ⟨retBlock, 0⟩ (.own 1) .bot).mp $$ Hret_sl with Hret_c
  icases (pointsToSlice_pair_elim a (.own q) (.ptr ⟨bi_hd, 0⟩)
    (.lit (.int ((x_hd :: xs_tl).length : Int)))) $$ Ha_sl with ⟨Ha0, Ha1⟩
  icases (PL.Iris.pointsToSlice_singleton (a.shift 1) (.own q)
    (.lit (.int ((x_hd :: xs_tl).length : Int)))).mp $$ Ha1 with Ha1_c
  have ha0_eq : a.shift 0 = a := by cases a; simp [PL.Addr.shift]
  have hnat : (idx.toNat : Int) = idx := Int.toNat_of_nonneg hnonneg
  have hrem_le : idx.toNat ≤ xs_tl.length := by simp only [List.length_cons] at hlt; omega
  dsimp only [listIndexBodyPL, PL.Iris.toRuntimeStmt, PL.Iris.toRuntimeRval,
    PL.Iris.toRuntimeOperand, PL.Iris.toRuntimePlace]
  rw [hxs, hidx, hcond, hlen_v, hcur, hrem, hret]; dsimp only
  iapply wp_callWrap_twp
  iapply PL.Iris.twp_seq; iapply twp_bind_storeR; iapply twp_bind_binopL
  iapply PL.Iris.twp_load_cell $$ Hbidx_c; iintro Hbidx_c
  iapply PL.Iris.twp_binop; dsimp only [PL.Iris.evalBinOp]
  simp only [show ¬(idx ≤ -1) from by omega, ↓reduceIte]
  iapply PL.Iris.twp_store_cell $$ Hbcond_c; iintro Hbcond_c
  iapply PL.Iris.twp_seq; iapply twp_bind_ite
  iapply PL.Iris.twp_load_cell $$ Hbcond_c; iintro Hbcond_c
  iapply PL.Iris.twp_ite_false; iapply PL.Iris.twp_val
  iapply PL.Iris.twp_seq; iapply twp_bind_storeR; iapply twp_bind_load; iapply twp_bind_proj
  iapply PL.Iris.twp_load_cell $$ Hbxs_c; iintro Hbxs_c; iapply PL.Iris.twp_proj
  iapply PL.Iris.twp_load_cell $$ Ha1_c; iintro Ha1_c
  iapply PL.Iris.twp_store_cell $$ Hblen_c; iintro Hblen_c
  iapply PL.Iris.twp_seq; iapply twp_bind_storeR; iapply twp_bind_binopL
  iapply PL.Iris.twp_load_cell $$ Hblen_c; iintro Hblen_c
  iapply twp_bind_binopR; iapply PL.Iris.twp_load_cell $$ Hbidx_c; iintro Hbidx_c
  iapply PL.Iris.twp_binop; dsimp only [PL.Iris.evalBinOp]
  simp only [show ¬(((x_hd :: xs_tl).length : Int) ≤ idx) from by omega, ↓reduceIte]
  iapply PL.Iris.twp_store_cell $$ Hbcond_c; iintro Hbcond_c
  iapply PL.Iris.twp_seq; iapply twp_bind_ite
  iapply PL.Iris.twp_load_cell $$ Hbcond_c; iintro Hbcond_c
  iapply PL.Iris.twp_ite_false; iapply PL.Iris.twp_val
  iapply PL.Iris.twp_seq; iapply twp_bind_storeR; iapply twp_bind_load; iapply twp_bind_proj
  iapply PL.Iris.twp_load_cell $$ Hbxs_c; iintro Hbxs_c; iapply PL.Iris.twp_proj
  rw [ha0_eq]; iapply PL.Iris.twp_load_cell $$ Ha0; iintro Ha0
  iapply PL.Iris.twp_store_cell $$ Hbcur_c; iintro Hbcur_c
  iapply PL.Iris.twp_seq; iapply twp_bind_storeR
  iapply PL.Iris.twp_load_cell $$ Hbidx_c; iintro Hbidx_c
  iapply PL.Iris.twp_store_cell $$ Hbrem_c; iintro Hbrem_c
  ihave Hbrem_c' : ⟨b_rem, 0⟩ ↦cell .lit (.int (idx.toNat : Int)) $$ [Hbrem_c]
  · rw [hnat]; iexact Hbrem_c
  iapply PL.Iris.twp_seq
  iapply (twp_listIndex_loop (st := st) (E := E) (q := q) hcond hcur hrem
    idx.toNat x_hd xs_tl bi_hd ptrs_tl hlen hrem_le (.lit (.int 0)))
    $$ Hbcond_c Hbcur_c Hbrem_c' Hnodes
  iintro Hbcond_c Hbcur_c Hbrem_c Hnodes
  iapply PL.Iris.twp_seq; iapply twp_bind_storeR
  iapply PL.Iris.twp_load_cell $$ Hbcur_c; iintro Hbcur_c
  iapply PL.Iris.twp_store_cell $$ Hret_c; iintro Hret_c
  iapply PL.Iris.twp_val
  ihave Ha_back : a ↦slice{.own q} [.ptr ⟨bi_hd, 0⟩, .lit (.int ((x_hd :: xs_tl).length : Int))]
      $$ [Ha0 Ha1_c]
  · iapply pointsToSlice_pair_intro; isplitl [Ha0]; · iexact Ha0
    · iapply (PL.Iris.pointsToSlice_singleton (a.shift 1) (.own q) _).mpr $$ Ha1_c
  have hidx_lt : idx.toNat < (bi_hd :: ptrs_tl).length := by
    simp only [List.length_cons, hlen] at hlt ⊢; omega
  iapply (PL.Iris.wp_callWrap_ret
    [(b_xs, [.ptr a]), (b_idx, [.lit (.int idx)]),
     (b_cond, [.lit (.int 1)]), (b_len, [.lit (.int ((x_hd :: xs_tl).length : Int))]),
     (b_cur, [.ptr ⟨(bi_hd :: ptrs_tl)[idx.toNat]'hidx_lt, 0⟩]),
     (b_rem, [.lit (.int 0)])]
    (localBlocks := [b_xs, b_idx, b_cond, b_len, b_cur, b_rem]) (retSz := 1)
    (v_ret := [.ptr ⟨(bi_hd :: ptrs_tl)[idx.toNat]'hidx_lt, 0⟩]) rfl rfl) $$
    [Hbxs_sz Hbxs_c Hbidx_sz Hbidx_c Hbcond_sz Hbcond_c Hblen_sz Hblen_c Hbcur_sz Hbcur_c Hbrem_sz Hbrem_c]
    Hret_sz [Hret_c] (HΦ $$ Ha_back Hnodes)
  · simp only [PL.Iris.ownBlocks_cons, PL.Iris.ownBlocks_nil]
    isplitl [Hbxs_sz]; · iexact Hbxs_sz
    isplitl [Hbxs_c]; · iapply (PL.Iris.pointsToSlice_singleton ⟨b_xs, 0⟩ (.own 1) _).mpr $$ Hbxs_c
    isplitl [Hbidx_sz]; · iexact Hbidx_sz
    isplitl [Hbidx_c]; · iapply (PL.Iris.pointsToSlice_singleton ⟨b_idx, 0⟩ (.own 1) _).mpr $$ Hbidx_c
    isplitl [Hbcond_sz]; · iexact Hbcond_sz
    isplitl [Hbcond_c]; · iapply (PL.Iris.pointsToSlice_singleton ⟨b_cond, 0⟩ (.own 1) _).mpr $$ Hbcond_c
    isplitl [Hblen_sz]; · iexact Hblen_sz
    isplitl [Hblen_c]; · iapply (PL.Iris.pointsToSlice_singleton ⟨b_len, 0⟩ (.own 1) _).mpr $$ Hblen_c
    isplitl [Hbcur_sz]; · iexact Hbcur_sz
    isplitl [Hbcur_c]; · iapply (PL.Iris.pointsToSlice_singleton ⟨b_cur, 0⟩ (.own 1) _).mpr $$ Hbcur_c
    isplitl [Hbrem_sz]; · iexact Hbrem_sz
    isplitl [Hbrem_c]; · iapply (PL.Iris.pointsToSlice_singleton ⟨b_rem, 0⟩ (.own 1) _).mpr $$ Hbrem_c
    · ipureintro; trivial
  · iapply (PL.Iris.pointsToSlice_singleton ⟨retBlock, 0⟩ (.own 1) _).mpr $$ Hret_c

private theorem externListNodes_zipper {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF]
    (q : Qp) :
    ∀ (k : Nat) (xs : List Int) (ptrs : List PL.BlockId)
      (hlen : ptrs.length = xs.length) (hk : k < xs.length),
    ⊢@{IProp GF}
      LLBC.Iris.externListNodes q xs ptrs -∗
      (⟨ptrs[k]'(by omega), 0⟩ ↦cell{.own q} .lit (.int (xs[k]'hk))) ∗
      (∀ x', (⟨ptrs[k]'(by omega), 0⟩ ↦cell{.own q} .lit (.int x')) -∗
        LLBC.Iris.externListNodes q (xs.set k x') ptrs) := by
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
        icases (externListNodes_cons_elim q x xs' bi ptrs') $$ Hnodes with ⟨Hbi_sz, Hbi0, Hbi1, Htail⟩
        simp only [List.getElem_cons_zero]
        isplitl [Hbi0]; · iexact Hbi0
        iintro %x' Hbi0'
        simp only [List.set_cons_zero]
        iapply (externListNodes_cons_cells q x' xs' bi ptrs') $$ Hbi_sz Hbi0' Hbi1 Htail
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
        icases (externListNodes_cons_elim q x xs' bi ptrs') $$ Hnodes with ⟨Hbi_sz, Hbi0, Hbi1, Htail⟩
        icases (ih xs' ptrs' hlen' hk') $$ Htail with ⟨Hk, Hclose⟩
        simp only [List.getElem_cons_succ]
        isplitl [Hk]; · iexact Hk
        iintro %x' Hk'
        simp only [List.set_cons_succ]
        iapply (externListNodes_cons_cells q x (xs'.set k' x') bi ptrs') $$ Hbi_sz Hbi0 Hbi1
        iapply Hclose $$ %x' Hk'

private theorem llbcInv_extract_anon_borrowMut_int {hlc : HasLC} {E : CoPset}
    {GF : BundledGFunctors} [LLBC.Iris.LLBCGS hlc GF]
    (hsub : ↑LLBC.Iris.llbcN ⊆ E) {u : LLBC.Unnamed} {ℓ : LLBC.Loan} {a : PL.Addr}
    {x : Int} :
    ⊢@{IProp GF}
      LLBC.Iris.LLBCInv -∗
      (u ↦anon (LLBC.Val.borrowMut ℓ (.lit (.int x)))) -∗
      (ℓ ↦addr a) ={E}=∗
        (u ↦anon (LLBC.Val.rawPtr 0 0)) ∗
        (a ↦cell .lit (.int x)) := by
  iintro Hinv Hu Haddr
  iapply (LLBC.Iris.llbcInv_open hsub
    (P := iprop((u ↦anon (LLBC.Val.borrowMut ℓ (.lit (.int x)))) ∗ (ℓ ↦addr a))) ?_)
    $$ Hinv [Hu Haddr]
  · unfold LLBC.Iris.LLBCInvBody LLBC.Iris.ownAddrMap LLBC.Iris.pointsToAnon
    iintro ⟨%Ω, %m_addr, %addrof, %hwf, Hloc_auth, ⟨Haddr_auth, Haddr_map⟩, Hcells⟩ ⟨Hu, Haddr⟩
    icases (LLBC.Iris.pointsToLoc_lookup) $$ Hloc_auth Hu with %hget_u
    icases (LLBC.Iris.loanAddrTok_lookup) $$ Haddr_auth Haddr with %hget_ℓ
    have haddr_eq : addrof ℓ = a := hwf.addr_sound ℓ a hget_ℓ
    icases (LLBC.Iris.ownStateCells_insert_acc hget_u) $$ Hcells with ⟨Hloc_u, Hclose_cells⟩
    irevert Hloc_u
    unfold LLBC.Iris.locCells LLBC.Iris.valCellsOpt LLBC.Iris.RtLoc.toAddr? LLBC.Iris.valCellsNoAddr
    dsimp only; rw [haddr_eq]; dsimp only [LLBC.Iris.valCells, PL.compileLit]
    iintro ⟨Hsz, Ha_c⟩
    imod (LLBC.Iris.pointsToLoc_update (.rawPtr 0 0)) $$ Hloc_auth Hu with ⟨Hloc_auth', Hu'⟩
    ihave Hcells' : LLBC.Iris.ownStateCells addrof (Ω.set (.anon u) (.rawPtr 0 0)) $$ [Hsz Hclose_cells]
    · iapply Hclose_cells; dsimp only [LLBC.Val.sizeof]; iframe Hsz
    imodintro
    isplitl [Hloc_auth' Haddr_auth Haddr_map Hcells']
    · iexists (Ω.set (.anon u) (.rawPtr 0 0)), m_addr, addrof
      iframe Hloc_auth' Haddr_auth Haddr_map Hcells'
      ipureintro; exact hwf.update_loc rfl
    · iframe Hu' Ha_c
  · iframe Hu Haddr

private theorem llbcInv_alloc_anon_borrowMut_int {hlc : HasLC} {E : CoPset}
    {GF : BundledGFunctors} [LLBC.Iris.LLBCGS hlc GF]
    (hsub : ↑LLBC.Iris.llbcN ⊆ E) {ℓ : LLBC.Loan} {a : PL.Addr} {x : Int} :
    ⊢@{IProp GF}
      LLBC.Iris.LLBCInv -∗
      (ℓ ↦addr a) -∗
      (a ↦cell .lit (.int x)) ={E}=∗
        ∃ u_out : LLBC.Unnamed, (u_out ↦anon (LLBC.Val.borrowMut ℓ (.lit (.int x)))) := by
  iintro Hinv Haddr Ha_c
  iapply (LLBC.Iris.llbcInv_open hsub
    (P := iprop((ℓ ↦addr a) ∗ (a ↦cell .lit (.int x)))) ?_) $$ Hinv [Haddr Ha_c]
  · unfold LLBC.Iris.LLBCInvBody LLBC.Iris.ownAddrMap
    iintro ⟨%Ω, %m_addr, %addrof, %hwf, Hloc_auth, ⟨Haddr_auth, Haddr_map⟩, Hcells⟩ ⟨Haddr, Ha_c⟩
    icases (LLBC.Iris.loanAddrTok_lookup) $$ Haddr_auth Haddr with %hget_ℓ
    have haddr_eq : addrof ℓ = a := hwf.addr_sound ℓ a hget_ℓ
    let u_out := Ω.freshAnon
    have hfresh : Ω (.anon u_out) = none := Ω.get?_freshAnon
    imod (LLBC.Iris.pointsToAnon_alloc (.borrowMut ℓ (.lit (.int x))) hfresh) $$ Hloc_auth
      with ⟨Hloc_auth', Hu'⟩
    ihave Hcells' : LLBC.Iris.ownStateCells addrof (Ω.set (.anon u_out) (.borrowMut ℓ (.lit (.int x))))
        $$ [Hcells Ha_c]
    · iapply (LLBC.Iris.ownStateCells_insert hfresh).mpr
      iframe Hcells
      unfold LLBC.Iris.locCells LLBC.Iris.locSizeTok LLBC.Iris.RtLoc.toAddr?
        LLBC.Iris.valCellsOpt LLBC.Iris.valCellsNoAddr
      dsimp only; rw [haddr_eq]; dsimp only [LLBC.Iris.valCells, PL.compileLit]
      isplitl []; · ipureintro; trivial
      · iexact Ha_c
    imodintro
    isplitl [Hloc_auth' Haddr_auth Haddr_map Hcells']
    · iexists (Ω.set (.anon u_out) (.borrowMut ℓ (.lit (.int x)))), m_addr, addrof
      iframe Hloc_auth' Haddr_auth Haddr_map Hcells'
      ipureintro; exact hwf.update_loc rfl
    · iexists u_out; iexact Hu'
  · iframe Haddr Ha_c

private theorem listIndexBack_concreteAbsInterpG {hlc : HasLC} {E : CoPset}
    {GF : BundledGFunctors} [LLBC.Iris.LLBCGS hlc GF] [HasMagicSpecs GF EmptyE]
    {ℓ_pl ℓ_ret : LLBC.Loan} {F : ShrFrac} {q : Qp} {a : PL.Addr}
    {k : Nat} {xs : List Int} {ptrs : List PL.BlockId}
    (hk : k < xs.length) (hplen : ptrs.length = xs.length) :
    ⊢@{IProp GF}
      (ℓ_pl ↦addr a) -∗
      (ℓ_ret ↦addr ⟨ptrs[k]'(by omega), 0⟩) -∗
      ((ℓ_pl ↦shr{q} (.extern .intList (.intList xs) ptrs)) -∗
        shrLoanTokFrac ℓ_pl F (.extern .intList (.intList xs) ptrs)) -∗
      (a ↦slice{.own q} [LLBC.Iris.ExternHeadCell ptrs, .lit (.int (xs.length : Int))]) -∗
      (∀ x', (⟨ptrs[k]'(by omega), 0⟩ ↦cell{.own q} .lit (.int x')) -∗
        LLBC.Iris.externListNodes q (xs.set k x') ptrs) -∗
      ConcreteAbsInterpG (Eff := EmptyE) E
        [] []
        [(ℓ_ret, ShrFrac.const q, .lit (.int (xs[k]'hk)))]
        [(ℓ_pl, F, .extern .intList (.intList xs) ptrs)]
        unitBackITree Bool.true := by
  iintro #Haddr_pl #Haddr_ret Hrem Ha_sl Hclose
  have Hrestore :
      ⊢@{IProp GF}
        (ℓ_pl ↦addr a) -∗
        (ℓ_ret ↦addr ⟨ptrs[k]'(by omega), 0⟩) -∗
        ((ℓ_pl ↦shr{q} (.extern .intList (.intList xs) ptrs)) -∗
          shrLoanTokFrac ℓ_pl F (.extern .intList (.intList xs) ptrs)) -∗
        (a ↦slice{.own q} [LLBC.Iris.ExternHeadCell ptrs, .lit (.int (xs.length : Int))]) -∗
        (∀ x', (⟨ptrs[k]'(by omega), 0⟩ ↦cell{.own q} .lit (.int x')) -∗
          LLBC.Iris.externListNodes q (xs.set k x') ptrs) -∗
        rawShrTokBag
          [(ℓ_ret, ShrFrac.const q, .lit (.int (xs[k]'hk)))] -∗
        rawShrTokBag
          [(ℓ_pl, F, .extern .intList (.intList xs) ptrs)] := by
    iintro #Hp #Hr Hrem Ha_sl Hclose Hshr_in
    irevert Hshr_in; dsimp only [rawShrTokBag, rawShrTok]
    iintro ⟨⟨%a_r, Htok_r, #_⟩, _⟩
    ihave Htok_r' : (ℓ_ret ↦shr{q} .lit (.int (xs[k]'hk))) $$ [Htok_r]
    · iapply (shrLoanTokFrac_const_equiv ℓ_ret q (.lit (.int (xs[k]'hk)))).mp $$ Htok_r
    irevert Htok_r'
    unfold LLBC.Iris.shrLoanTok; iintro ⟨%a_r', #Hr', Hvc_r⟩
    icases (LLBC.Iris.loanAddrTok_agree_wand) $$ Hr Hr' with %ha_eq
    subst ha_eq
    irevert Hvc_r; rw [LLBC.Iris.shrValCells.eq_def]; dsimp only [PL.compileLit]; iintro Hvc_r
    ihave Hnodes : LLBC.Iris.externListNodes q xs ptrs $$ [Hclose Hvc_r]
    · ihave Hnodes_set : LLBC.Iris.externListNodes q (xs.set k (xs[k]'hk)) ptrs $$ [Hclose Hvc_r]
      · iapply Hclose $$ %(xs[k]'hk) Hvc_r
      irevert Hnodes_set; rw [List.set_getElem_self]; iintro H; iexact H
    isplitr []
    · iexists a
      isplitl [Hrem Ha_sl Hnodes]
      · iapply Hrem; iexists a; iframe Hp
        rw [LLBC.Iris.shrValCells.eq_def]
        isplitr [Hnodes]
        · iexists [LLBC.Iris.ExternHeadCell ptrs, .lit (.int (xs.length : Int))]
          isplitl []; · ipureintro; exact ⟨hplen, rfl⟩
          · iexact Ha_sl
        · unfold LLBC.Iris.externHeap; isplitl []; · ipureintro; exact hplen
          · iexact Hnodes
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
    (hsub : ↑LLBC.Iris.llbcN ⊆ E)
    {i : FunSpecIdx (hlc := hlc) (GF := GF) (Eff := EmptyE) lp.toSymbolicProg}
    (hfd : i.fd = listIndexSig.toSymbolicStub)
    {ℓ_pl : LLBC.Loan} {F_in : PosFrac} {q : Qp} {a : PL.Addr}
    {x_hd : Int} {xs_tl : List Int} {bi_hd : PL.BlockId} {ptrs_tl : List PL.BlockId}
    {idx_arg : Int} (hnonneg : 0 ≤ idx_arg) (hlt_nat : idx_arg.toNat < (x_hd :: xs_tl).length)
    (hplen : ptrs_tl.length = xs_tl.length)
    (hv_eq : i.arg_llbcs = [.borrowShr ℓ_pl, .lit (.int idx_arg)])
    (hshr_eq : i.shrArgs = [(0, ℓ_pl, F_in, .extern .intList (.intList (x_hd :: xs_tl)) (bi_hd :: ptrs_tl))])
    {calleeEnv : PL.Iris.VarEnv}
    {b_xs b_idx b_cond b_len b_cur b_rem retBlock : PL.BlockId}
    (hxs : calleeEnv "xs" = some b_xs) (hidx : calleeEnv "idx" = some b_idx)
    (hcond : calleeEnv "cond" = some b_cond) (hlen_v : calleeEnv "len" = some b_len)
    (hcur : calleeEnv "cur" = some b_cur) (hrem : calleeEnv "rem" = some b_rem)
    (hret : calleeEnv "ret" = some retBlock) :
    ⊢@{IProp GF}
      LLBC.Iris.LLBCInv -∗
      (ℓ_pl ↦addr a) -∗
      (retBlock ↦sz 1) -∗
      (⟨retBlock, 0⟩ ↦slice [.bot]) -∗
      PL.Iris.ownBlocks
        [(b_xs, [.ptr a]), (b_idx, [.lit (.int idx_arg)]),
         (b_cond, [.bot]), (b_len, [.bot]), (b_cur, [.bot]), (b_rem, [.bot])] -∗
      (a ↦slice{.own q}
        [LLBC.Iris.ExternHeadCell (bi_hd :: ptrs_tl), .lit (.int ((x_hd :: xs_tl).length : Int))]) -∗
      LLBC.Iris.externListNodes q (x_hd :: xs_tl) (bi_hd :: ptrs_tl) -∗
      ((ℓ_pl ↦shr{q} .extern .intList (.intList (x_hd :: xs_tl)) (bi_hd :: ptrs_tl)) -∗
        shrLoanTokFrac ℓ_pl F_in.toShrFrac (.extern .intList (.intList (x_hd :: xs_tl)) (bi_hd :: ptrs_tl))) -∗
      (|={E}=> i.Ψ_itree (.lit (.int ((x_hd :: xs_tl)[idx_arg.toNat]'hlt_nat)), [])) -∗
      WP (PL.Iris.Expr.callWrap [b_xs, b_idx, b_cond, b_len, b_cur, b_rem] retBlock 1
          (PL.Iris.toRuntimeStmt calleeEnv listIndexBodyPL)) @ st ; E {{ funSpecPost E i }} := by
  iintro #Hinv #Haddr Hret_sz Hret_sl Hown Ha_sl Hnodes Hrem Hwp
  have hlt : idx_arg < ((x_hd :: xs_tl).length : Int) := by omega
  have hplen_full : (bi_hd :: ptrs_tl).length = (x_hd :: xs_tl).length := by simp [hplen]
  irevert Ha_sl; dsimp only [LLBC.Iris.ExternHeadCell]; iintro Ha_sl
  iapply _root_.Iris.wp_fupd
  iapply (wp_listIndexBody_ok (q := q) hnonneg hplen hlt hxs hidx hcond hlen_v hcur hrem hret)
    $$ Hret_sz Hret_sl Hown Ha_sl Hnodes
  iintro Ha_back Hnodes
  ihave Ha_back' : a ↦slice{.own q}
      [LLBC.Iris.ExternHeadCell (bi_hd :: ptrs_tl), .lit (.int ((x_hd :: xs_tl).length : Int))]
      $$ [Ha_back]
  · dsimp only [LLBC.Iris.ExternHeadCell]; iexact Ha_back
  iapply _root_.Iris.BI.later_intro
  icases (externListNodes_zipper q idx_arg.toNat (x_hd :: xs_tl) (bi_hd :: ptrs_tl)
      hplen_full hlt_nat) $$ Hnodes with ⟨Hk, Hclose⟩
  have hidx_lt : idx_arg.toNat < (bi_hd :: ptrs_tl).length := by
    rw [hplen_full]; exact hlt_nat
  imod (LLBC.Iris.llbcInv_mint_loanAddr hsub ⟨(bi_hd :: ptrs_tl)[idx_arg.toNat]'hidx_lt, 0⟩)
    $$ Hinv with ⟨%ℓ_ret, #Haddr_ret⟩
  ihave Hvc_ret : LLBC.Iris.HasValConcretizes (.borrowShr ℓ_ret)
      [.ptr ⟨(bi_hd :: ptrs_tl)[idx_arg.toNat]'hidx_lt, 0⟩] $$ []
  · rw [LLBC.Iris.HasValConcretizes.eq_def]
    iexists ⟨(bi_hd :: ptrs_tl)[idx_arg.toNat]'hidx_lt, 0⟩
    isplitl []; · ipureintro; rfl
    · iexact Haddr_ret
  icases Hvc_ret with #Hvc_ret
  imod (llbcInv_alloc_anon_copy hsub rfl (LLBC.CopyVal.sharedBorrow ℓ_ret)) $$ Hinv Hvc_ret
    with ⟨%u_ret, Hu_ret⟩
  imodintro
  let x_res := (x_hd :: xs_tl)[idx_arg.toNat]'hlt_nat
  ihave Hshr_ret : rawShrTokBag [(ℓ_ret, (PosFrac.const q).toShrFrac, .lit (.int x_res))]
      $$ [Hk]
  · dsimp only [rawShrTokBag, rawShrTok]
    isplitr []
    · iexists ⟨(bi_hd :: ptrs_tl)[idx_arg.toNat]'hidx_lt, 0⟩
      isplitl [Hk]
      · rw [PosFrac.const_toShrFrac]
        iapply (shrLoanTokFrac_const_equiv ℓ_ret q (.lit (.int x_res))).mpr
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
  iexists (.borrowShr ℓ_ret), u_ret, (.lit (.int x_res)), [], [(0, ℓ_ret, PosFrac.const q, .lit (.int x_res))]
  isplitl []
  · ipureintro
    exact ⟨rfl, rfl, rfl, TyMatchesLLBC.shr rfl, rfl, by refine .cons ⟨rfl, rfl, by constructor, rfl⟩ .nil⟩
  simp only [List.map, Bool.or_false, Bool.false_eq_true, ↓reduceIte]
  iframe Hvc_ret Hu_ret Hshr_ret Hwp
  rw [hv_eq, hshr_eq]
  simp only [Bool.not_false, List.zip_cons_cons, List.zip_nil_left]
  iapply BI.BigSepL.bigSepL_singleton.mpr
  rw [show LLBCSharp.IrisWP.llbcLoansAt 0 (LLBCSharp.Ty.ref 0 LLBCSharp.Ty.int) (.borrowShr ℓ_ret) = [] from rfl,
      show List.flatMap (fun q : (String × LLBCSharp.Ty) × LLBC.Val =>
            LLBCSharp.IrisWP.llbcLoansAt 0 q.1.2 q.2)
          [(("xs", LLBCSharp.Ty.ref 0 (LLBCSharp.Ty.extern .intList)), .borrowShr ℓ_pl),
           (("idx", LLBCSharp.Ty.int), .lit (.int idx_arg))] = [] from rfl,
      show LLBCSharp.IrisWP.shrTokAt 0 [(0, ℓ_ret, PosFrac.const q, .lit (.int x_res))] =
        [(ℓ_ret, ShrFrac.const q, .lit (.int x_res))] from by
          simp only [LLBCSharp.IrisWP.shrTokAt, List.filter_cons, beq_self_eq_true, ↓reduceIte,
            List.filter_nil, List.map_cons, List.map_nil, PosFrac.const_toShrFrac],
      show LLBCSharp.IrisWP.shrTokAt 0
          [(0, ℓ_pl, F_in, .extern .intList (.intList (x_hd :: xs_tl)) (bi_hd :: ptrs_tl))] =
        [(ℓ_pl, F_in.toShrFrac, .extern .intList (.intList (x_hd :: xs_tl)) (bi_hd :: ptrs_tl))] from rfl]
  iapply (listIndexBack_concreteAbsInterpG hlt_nat hplen_full)
    $$ Haddr Haddr_ret Hrem Ha_back' Hclose

theorem listIndex_externFnBodySound {hlc : HasLC} {st : Stuckness} {E : CoPset}
    {GF : BundledGFunctors} [LLBC.Iris.LLBCGS hlc GF]
    {lp : LinkedProg EmptyE} {MSpecs : MagicSpecs GF EmptyE}
    (hsub : ↑LLBC.Iris.llbcN ⊆ E)
    (hfind : lp.fnEnv "list_index" = some listIndexExtern.fSem) :
    ExternFnBodySound st E MSpecs lp listIndexExtern := by
  refine externFnBodySound_of_fnLean (hlc := hlc) (st := st) (E := E) (GF := GF)
    (MSpecs := MSpecs) (ef := listIndexExtern) (fLean := listIndexFn) hfind rfl ?_
  intro i _ hfd u_anons args hlen_ll hlen_hv hlen_u hargs htm hshr
  change List Int × Int at args
  have hlen_pls : i.arg_pls.length = 2 := by
    simpa [hfd, listIndexExtern, ExternFun.ofFnLean, listIndexSig] using i.hlen_pls
  dsimp only [listIndexExtern, ExternFun.ofFnLean, listIndexSig, LLBC.FunSig.toSymbolicStub] at hlen_ll hlen_u hfd
  obtain ⟨vs_xs, vs_idx, hvs_eq⟩ : ∃ vs_xs vs_idx, i.arg_pls = [vs_xs, vs_idx] := by
    rcases x : i.arg_pls with _ | ⟨a, _ | ⟨b, _ | _⟩⟩ <;> simp_all
  obtain ⟨v_xs, v_idx, hv_eq⟩ : ∃ v_xs v_idx, i.arg_llbcs = [v_xs, v_idx] := by
    rcases x : i.arg_llbcs with _ | ⟨a, _ | ⟨b, _ | _⟩⟩ <;> simp_all
  obtain ⟨u_xs, u_idx, rfl⟩ : ∃ u_xs u_idx, u_anons = [u_xs, u_idx] := by
    rcases x : u_anons with _ | ⟨a, _ | ⟨b, _ | _⟩⟩ <;> simp_all
  rcases args with ⟨xs_arg, idx_arg⟩
  rw [hv_eq, hargs] at htm hshr
  dsimp only [listIndexExtern, ExternFun.ofFnLean, listIndexSig, LLBC.FunSig.toSymbolicStub, List.map,
    LLBCSharp.toSymbolicTy, List.zip_cons_cons, List.zip_nil_left,
    LLBCSharp.toDataTuple, LLBCSharp.toDataVal] at htm hshr hargs
  cases htm with
  | cons htm_xs htl => cases htl with | cons htm_idx _ =>
    cases htm_xs with
    | plain hnb _ => cases hnb
    | @shr _ _ ℓ_pl _ hnb =>
      have hp_idx : OwnPlainValTy .int v_idx (.lit (.int idx_arg)) := by
        cases htm_idx with
        | plain _ hp => exact hp
      cases hp_idx
      simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, llbcShrLeaves] at hshr
      obtain ⟨s0, hshr_eq⟩ : ∃ s0, i.shrArgs = [s0] := by
        rcases hx : i.shrArgs with _ | ⟨s0, _ | ⟨_, _⟩⟩
        · rw [hx] at hshr; cases hshr
        · exact ⟨s0, rfl⟩
        · rw [hx] at hshr; cases hshr with | cons _ htl => cases htl
      rw [hshr_eq] at hshr
      obtain ⟨hmatch_s0, _⟩ := List.forall₂_cons.mp hshr
      rcases s0 with ⟨ρ_s, ℓ_s, F, v_in⟩; rcases hmatch_s0 with ⟨hρ_eq, hℓ_eq, hown_in, _⟩
      dsimp only at hρ_eq hℓ_eq hshr_eq; subst hρ_eq; subst ℓ_s
      obtain ⟨ptrs, rfl⟩ : ∃ ptrs, v_in = .extern .intList (.intList xs_arg) ptrs := by
        cases hown_in with
        | extern ptrs hev => cases hev; exact ⟨ptrs, rfl⟩
      rw [hvs_eq, hv_eq, hshr_eq]
      dsimp only [List.zip, List.zipWith, listIndexExtern, ExternFun.ofFnLean, listIndexSig, LLBC.FunSig.toSymbolicStub]
      let _ : HasMagicSpecs GF EmptyE := { mspecs := MSpecs }
      iintro #Hinv _ _ ⟨⟨Hvc_xs, _⟩, ⟨Hvc_idx, _⟩, _⟩ Hshr_bag Hwp
        %calleeEnv %paramBlocks %localBlocks' %retBlock ⟨%hpb, %hlb, %hlu⟩
      rcases paramBlocks with _ | ⟨b_xs, _ | ⟨b_idx, _ | _⟩⟩ <;> try cases hpb
      rcases localBlocks' with _ | ⟨b_cond, _ | ⟨b_len, _ | ⟨b_cur, _ | ⟨b_rem, _ | _⟩⟩⟩⟩ <;> try cases hlb
      rw [show listIndexPLDecl.retSz = 1 from rfl,
        show listIndexPLDecl.locals = [("cond", 1), ("len", 1), ("cur", 1), ("rem", 1)] from rfl]
      simp only [List.zipWith, List.map, List.replicate, List.cons_append, List.nil_append]
      iintro Hret_sz Hret_sl Hown
      have hxs : calleeEnv "xs" = some b_xs := by
        simpa [listIndexExtern, ExternFun.ofFnLean, listIndexPLDecl, PL.Iris.lookupVarBlock] using hlu "xs"
      have hidx : calleeEnv "idx" = some b_idx := by
        simpa [listIndexExtern, ExternFun.ofFnLean, listIndexPLDecl, PL.Iris.lookupVarBlock] using hlu "idx"
      have hcond : calleeEnv "cond" = some b_cond := by
        simpa [listIndexExtern, ExternFun.ofFnLean, listIndexPLDecl, PL.Iris.lookupVarBlock] using hlu "cond"
      have hlen_v : calleeEnv "len" = some b_len := by
        simpa [listIndexExtern, ExternFun.ofFnLean, listIndexPLDecl, PL.Iris.lookupVarBlock] using hlu "len"
      have hcur : calleeEnv "cur" = some b_cur := by
        simpa [listIndexExtern, ExternFun.ofFnLean, listIndexPLDecl, PL.Iris.lookupVarBlock] using hlu "cur"
      have hrem : calleeEnv "rem" = some b_rem := by
        simpa [listIndexExtern, ExternFun.ofFnLean, listIndexPLDecl, PL.Iris.lookupVarBlock] using hlu "rem"
      have hret : calleeEnv "ret" = some retBlock := by
        simpa [listIndexExtern, ExternFun.ofFnLean, listIndexPLDecl, PL.Iris.lookupVarBlock] using hlu "ret"
      irevert Hvc_xs Hvc_idx; rw [LLBC.Iris.HasValConcretizes.eq_def, LLBC.Iris.HasValConcretizes.eq_def]
      iintro ⟨%a, %hvs_xs, #Haddr⟩ %hvs_idx; dsimp only [PL.compileLit] at hvs_idx; subst hvs_xs; subst hvs_idx
      dsimp only [listIndexPLDecl]
      by_cases hneg : idx_arg < 0
      · irevert Hwp; simp only [listIndexFn, hneg, ↓reduceIte]; erw [wpWith_panic]; iintro Hwp
        iapply (wp_listIndexBody_neg hneg hidx hcond) $$ Hret_sz Hret_sl Hown
        iapply _root_.Iris.BI.later_intro; unfold funSpecPost; dsimp only; iexact Hwp
      · have hnonneg : 0 ≤ idx_arg := by omega
        irevert Hshr_bag; unfold rawShrTokBag rawShrTok; iintro ⟨⟨%a_pl, Htok_frac, #Haddr_pl⟩, _⟩
        icases (shrLoanTokFrac_extract_uniform ℓ_pl F (.extern .intList (.intList xs_arg) ptrs)) $$ Htok_frac with ⟨%q, Hshr_q, Hrem⟩
        irevert Hshr_q; unfold LLBC.Iris.shrLoanTok; iintro ⟨%a', #Haddr', Hshr_cells⟩
        icases (LLBC.Iris.loanAddrTok_agree_wand) $$ Haddr Haddr' with %ha_eq; subst ha_eq
        irevert Hshr_cells; rw [LLBC.Iris.shrValCells.eq_def]; iintro ⟨⟨%vs_node, %hstack, Ha_sl⟩, Hheap⟩
        rcases hstack with ⟨hplen, rfl⟩
        irevert Hheap; unfold LLBC.Iris.externHeap; iintro ⟨_, Hnodes⟩
        by_cases hoob : (xs_arg.length : Int) ≤ idx_arg
        · have hnone : xs_arg[idx_arg.toNat]? = none := List.getElem?_eq_none (by omega)
          irevert Hwp; simp only [listIndexFn, hneg, ↓reduceIte, hnone]; erw [wpWith_panic]; iintro Hwp
          icases (pointsToSlice_pair_elim a (.own q) (LLBC.Iris.ExternHeadCell ptrs)
            (.lit (.int (xs_arg.length : Int)))) $$ Ha_sl with ⟨_, Ha1⟩
          icases (PL.Iris.pointsToSlice_singleton (a.shift 1) (.own q) (.lit (.int (xs_arg.length : Int)))).mp $$ Ha1 with Ha1_c
          iapply (wp_listIndexBody_oob (q := q) (len_xs := xs_arg.length) hnonneg hoob hxs hidx hcond hlen_v)
            $$ Hret_sz Hret_sl Hown Ha1_c
          iapply _root_.Iris.BI.later_intro; unfold funSpecPost; dsimp only; iexact Hwp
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
          irevert Hwp; simp only [listIndexFn, hneg, ↓reduceIte, hsome]; erw [wpWith_ret, hwrap_index]; iintro Hwp
          ihave Hrem' : (ℓ_pl ↦shr{q} .extern .intList (.intList (x_hd :: xs_tl)) (bi_hd :: ptrs_tl)) -∗
              shrLoanTokFrac ℓ_pl F.toShrFrac (.extern .intList (.intList (x_hd :: xs_tl)) (bi_hd :: ptrs_tl))
              $$ [Hrem]
          · iintro H; iapply Hrem; irevert H; unfold LLBC.Iris.shrLoanTok; iintro H; iexact H
          iapply (listIndex_externFnBodySound_ok hsub hfd hnonneg hlt_nat hplen'
            hv_eq hshr_eq hxs hidx hcond hlen_v hcur hrem hret)
            $$ Hinv Haddr Hret_sz Hret_sl Hown Ha_sl Hnodes Hrem' Hwp

private theorem listIndexMutBack_concreteAbsInterpG {hlc : HasLC} {E : CoPset}
    {GF : BundledGFunctors} [LLBC.Iris.LLBCGS hlc GF] [HasMagicSpecs GF EmptyE]
    (hsub : ↑LLBC.Iris.llbcN ⊆ E)
    {u_xs : LLBC.Unnamed} {ℓ_pl ℓ_ret : LLBC.Loan} {a : PL.Addr}
    {k : Nat} {xs : List Int} {ptrs : List PL.BlockId}
    (hk : k < xs.length) (hplen : ptrs.length = xs.length) :
    ⊢@{IProp GF}
      LLBC.Iris.LLBCInv -∗
      (ℓ_pl ↦addr a) -∗
      (ℓ_ret ↦addr ⟨ptrs[k]'(by omega), 0⟩) -∗
      (u_xs ↦anon (.rawPtr 0 0)) -∗
      (a ↦slice [LLBC.Iris.ExternHeadCell ptrs, .lit (.int (xs.length : Int))]) -∗
      (∀ x', (⟨ptrs[k]'(by omega), 0⟩ ↦cell .lit (.int x')) -∗
        LLBC.Iris.externListNodes 1 (xs.set k x') ptrs) -∗
      ConcreteAbsInterpG (Eff := EmptyE) E
        [(ℓ_ret, LLBCSharp.Ty.int)]
        [(ℓ_pl, LLBCSharp.Ty.extern .intList)] [] []
        (LLBCSharp.wrapBackClosure [LLBCSharp.DataTy.int] [LLBCSharp.DataTy.extern .intList]
          (fun x' => .ret (xs.set k x')))
        Bool.true := by
  let b_back : LLBCSharp.BackClosure EmptyE :=
    LLBCSharp.wrapBackClosure [LLBCSharp.DataTy.int] [LLBCSharp.DataTy.extern .intList]
      (fun x' => .ret (xs.set k x'))
  iintro #Hinv #Haddr_pl #Haddr_ret Hu_raw Ha_sl Hclose
  dsimp only [ConcreteAbsInterpG]
  isplit
  · iintro _ Hraw; imodintro; iexact Hraw
  iintro %loanHVs %Φ_panic %Ψ %hlen_l Hwp Hloans _
  rcases loanHVs with _ | ⟨hv, _ | _⟩ <;> try cases hlen_l
  irevert Hloans; rw [absMutLoanInputs.eq_def]; dsimp only
  iintro ⟨⟨%u_loan, %v_in, Hu_loan, %hown_in⟩, _⟩
  irevert Hu_loan; dsimp only [id]; iintro Hu_loan
  obtain ⟨x', rfl, rfl⟩ : ∃ x' : Int, v_in = .lit (.int x') ∧ hv = .lit (.int x') := by
    cases hown_in with
    | int x' => exact ⟨x', rfl, rfl⟩
  have hb_eq : b_back [LLBCSharp.DataVal.lit (.int x')] =
      ITree.ret [.extern (.intList (xs.set k x'))] := by
    dsimp only [b_back]
    change LLBCSharp.wrapBackClosure [LLBCSharp.DataTy.int] [LLBCSharp.DataTy.extern .intList]
        (fun x' => .ret (xs.set k x')) (LLBCSharp.toDataTupleD [LLBCSharp.DataTy.int] x') = _
    rw [LLBCSharp.wrapBackClosure_toDataTupleD, ITree.bind_ret]
    rfl
  irevert Hwp; dsimp only [wpMWith]; dsimp only [b_back] at hb_eq; rw [hb_eq, wpWith_ret]; iintro HΨ
  imod (llbcInv_extract_anon_borrowMut_int hsub) $$ Hinv Hu_loan Haddr_ret with ⟨_, Hcell_x'⟩
  ihave Hnodes' : LLBC.Iris.externListNodes 1 (xs.set k x') ptrs $$ [Hclose Hcell_x']
  · iapply Hclose $$ %x' Hcell_x'
  ihave Hheap' : LLBC.Iris.externHeap 1 .intList (.intList (xs.set k x')) ptrs $$ [Hnodes']
  · unfold LLBC.Iris.externHeap; isplitl []
    · ipureintro; rw [List.length_set]; exact hplen
    · iexact Hnodes'
  imod (llbcInv_restore_anon_borrowMut_intList hsub (xs' := xs.set k x') (ptrs' := ptrs)) $$
    Hinv Hu_raw Haddr_pl [Ha_sl] Hheap' with ⟨Hu_rest, _⟩
  · iexists [LLBC.Iris.ExternHeadCell ptrs, .lit (.int (xs.length : Int))]
    isplitr [Ha_sl]
    · ipureintro; dsimp only [LLBC.Iris.ExternStack]; simp only [List.length_set]; exact ⟨hplen, trivial⟩
    · iexact Ha_sl
  imod HΨ
  imodintro
  iexists [.extern (.intList (xs.set k x'))]
  isplitl []; · ipureintro; rfl
  iframe HΨ
  isplitl [Hu_rest]
  · rw [absMutBorrowOutputs.eq_def]; dsimp only
    isplitl [Hu_rest]
    · iexists u_xs, (.extern .intList (.intList (xs.set k x')) ptrs)
      dsimp only [id]; iframe Hu_rest
      ipureintro; exact OwnPlainValTy.extern ptrs rfl
    · rw [absMutBorrowOutputs.eq_def]; dsimp only; ipureintro; trivial
  · unfold rawShrTokBag; ipureintro; trivial

private theorem listIndexMut_externFnBodySound_ok {hlc : HasLC} {st : Stuckness} {E : CoPset}
    {GF : BundledGFunctors} [LLBC.Iris.LLBCGS hlc GF] [HasMagicSpecs GF EmptyE]
    {lp : LinkedProg EmptyE} (hsub : ↑LLBC.Iris.llbcN ⊆ E)
    {i : FunSpecIdx (hlc := hlc) (GF := GF) (Eff := EmptyE) lp.toSymbolicProg}
    (hfd : i.fd = listIndexMutSig.toSymbolicStub)
    {u_xs : LLBC.Unnamed} {ℓ_pl : LLBC.Loan} {a : PL.Addr}
    {x_hd : Int} {xs_tl : List Int} {bi_hd : PL.BlockId} {ptrs_tl : List PL.BlockId}
    {idx_arg : Int} (hnonneg : 0 ≤ idx_arg) (hlt_nat : idx_arg.toNat < (x_hd :: xs_tl).length)
    (hplen : ptrs_tl.length = xs_tl.length)
    (hv_eq : i.arg_llbcs = [.borrowMut ℓ_pl (.extern .intList (.intList (x_hd :: xs_tl)) (bi_hd :: ptrs_tl)), .lit (.int idx_arg)])
    (hshr_nil : i.shrArgs = [])
    {calleeEnv : PL.Iris.VarEnv}
    {b_xs b_idx b_cond b_len b_cur b_rem retBlock : PL.BlockId}
    (hxs : calleeEnv "xs" = some b_xs) (hidx : calleeEnv "idx" = some b_idx)
    (hcond : calleeEnv "cond" = some b_cond) (hlen_v : calleeEnv "len" = some b_len)
    (hcur : calleeEnv "cur" = some b_cur) (hrem : calleeEnv "rem" = some b_rem)
    (hret : calleeEnv "ret" = some retBlock) :
    ⊢@{IProp GF}
      LLBC.Iris.LLBCInv -∗ (ℓ_pl ↦addr a) -∗ (u_xs ↦anon (.rawPtr 0 0)) -∗
      (retBlock ↦sz 1) -∗ (⟨retBlock, 0⟩ ↦slice [.bot]) -∗
      PL.Iris.ownBlocks
        [(b_xs, [.ptr a]), (b_idx, [.lit (.int idx_arg)]),
         (b_cond, [.bot]), (b_len, [.bot]), (b_cur, [.bot]), (b_rem, [.bot])] -∗
      (a ↦slice [LLBC.Iris.ExternHeadCell (bi_hd :: ptrs_tl), .lit (.int ((x_hd :: xs_tl).length : Int))]) -∗
      LLBC.Iris.externListNodes 1 (x_hd :: xs_tl) (bi_hd :: ptrs_tl) -∗
      (|={E}=> i.Ψ_itree (.lit (.int ((x_hd :: xs_tl)[idx_arg.toNat]'hlt_nat)),
        [@LLBCSharp.wrapBackClosure EmptyE [LLBCSharp.DataTy.int] [LLBCSharp.DataTy.extern .intList]
          (fun x' => .ret ((x_hd :: xs_tl).set idx_arg.toNat x'))])) -∗
      WP (PL.Iris.Expr.callWrap [b_xs, b_idx, b_cond, b_len, b_cur, b_rem] retBlock 1
          (PL.Iris.toRuntimeStmt calleeEnv listIndexBodyPL)) @ st ; E {{ funSpecPost E i }} := by
  iintro #Hinv #Haddr Hu_raw Hret_sz Hret_sl Hown Ha_sl Hnodes Hwp
  have hlt : idx_arg < ((x_hd :: xs_tl).length : Int) := by omega
  have hplen_full : (bi_hd :: ptrs_tl).length = (x_hd :: xs_tl).length := by simp [hplen]
  irevert Ha_sl; dsimp only [LLBC.Iris.ExternHeadCell]; iintro Ha_sl
  iapply _root_.Iris.wp_fupd
  iapply (wp_listIndexBody_ok (q := 1) hnonneg hplen hlt hxs hidx hcond hlen_v hcur hrem hret)
    $$ Hret_sz Hret_sl Hown Ha_sl Hnodes
  iintro Ha_back Hnodes
  ihave Ha_back' : a ↦slice [LLBC.Iris.ExternHeadCell (bi_hd :: ptrs_tl), .lit (.int ((x_hd :: xs_tl).length : Int))]
      $$ [Ha_back]
  · dsimp only [LLBC.Iris.ExternHeadCell]; iexact Ha_back
  iapply _root_.Iris.BI.later_intro
  icases (externListNodes_zipper 1 idx_arg.toNat (x_hd :: xs_tl) (bi_hd :: ptrs_tl)
      hplen_full hlt_nat) $$ Hnodes with ⟨Hk, Hclose⟩
  have hidx_lt : idx_arg.toNat < (bi_hd :: ptrs_tl).length := by rw [hplen_full]; exact hlt_nat
  imod (LLBC.Iris.llbcInv_mint_loanAddr hsub ⟨(bi_hd :: ptrs_tl)[idx_arg.toNat]'hidx_lt, 0⟩)
    $$ Hinv with ⟨%ℓ_ret, #Haddr_ret⟩
  let x_res := (x_hd :: xs_tl)[idx_arg.toNat]'hlt_nat
  imod (llbcInv_alloc_anon_borrowMut_int hsub) $$ Hinv Haddr_ret Hk with ⟨%u_ret, Hu_ret⟩
  imodintro
  ihave Hvc_ret : LLBC.Iris.HasValConcretizes (.borrowMut ℓ_ret (.lit (.int x_res)))
      [.ptr ⟨(bi_hd :: ptrs_tl)[idx_arg.toNat]'hidx_lt, 0⟩] $$ []
  · rw [LLBC.Iris.HasValConcretizes.eq_def]
    iexists ⟨(bi_hd :: ptrs_tl)[idx_arg.toNat]'hidx_lt, 0⟩
    isplitl []; · ipureintro; rfl
    · iexact Haddr_ret
  icases Hvc_ret with #Hvc_ret
  let b_back : LLBCSharp.BackClosure EmptyE :=
    LLBCSharp.wrapBackClosure [LLBCSharp.DataTy.int] [LLBCSharp.DataTy.extern .intList]
      (fun x' => .ret ((x_hd :: xs_tl).set idx_arg.toNat x'))
  unfold funSpecPost; dsimp only [LLBCSharp.FunDecl.hasMutSignature, LLBCSharp.Ty.hasMutBorrows]
  rw [hfd]
  dsimp only [listIndexMutSig, LLBC.FunSig.toSymbolicStub, LLBCSharp.toSymbolicTy,
    LLBCSharp.FunDecl.hasMutSignature, LLBCSharp.Ty.hasMutBorrows, List.any, List.map]
  iexists (.borrowMut ℓ_ret (.lit (.int x_res))), u_ret, (.lit (.int x_res)), [b_back], []
  isplitl []
  · ipureintro; exact ⟨rfl, rfl, rfl, TyMatchesLLBC.«mut» rfl (by constructor), rfl, .nil⟩
  simp only [List.map, Bool.or_true, ↓reduceIte]
  iframe Hvc_ret Hu_ret
  isplitl []; · unfold rawShrTokBag; ipureintro; trivial
  iframe Hwp
  rw [hv_eq, hshr_nil]
  simp only [Bool.not_false, List.zip_cons_cons, List.zip_nil_left]
  iapply BI.BigSepL.bigSepL_singleton.mpr
  rw [show LLBCSharp.IrisWP.llbcLoansAt 0 (LLBCSharp.Ty.refMut 0 LLBCSharp.Ty.int)
        (.borrowMut ℓ_ret (.lit (.int x_res))) = [(ℓ_ret, LLBCSharp.Ty.int)] from rfl,
      show List.flatMap (fun q : (String × LLBCSharp.Ty) × LLBC.Val =>
            LLBCSharp.IrisWP.llbcLoansAt 0 q.1.2 q.2)
          [(("xs", LLBCSharp.Ty.refMut 0 (LLBCSharp.Ty.extern .intList)),
              .borrowMut ℓ_pl (.extern .intList (.intList (x_hd :: xs_tl)) (bi_hd :: ptrs_tl))),
           (("idx", LLBCSharp.Ty.int), .lit (.int idx_arg))] = [(ℓ_pl, LLBCSharp.Ty.extern .intList)] from rfl,
      show LLBCSharp.IrisWP.shrTokAt (0 : LLBC.RegionVar) ([] : List _) = [] from rfl]
  iapply (listIndexMutBack_concreteAbsInterpG hsub hlt_nat hplen_full)
    $$ Hinv Haddr Haddr_ret Hu_raw Ha_back' Hclose

theorem listIndexMut_externFnBodySound {hlc : HasLC} {st : Stuckness} {E : CoPset}
    {GF : BundledGFunctors} [LLBC.Iris.LLBCGS hlc GF]
    {lp : LinkedProg EmptyE} {MSpecs : MagicSpecs GF EmptyE}
    (hsub : ↑LLBC.Iris.llbcN ⊆ E)
    (hfind : lp.fnEnv "list_index_mut" = some listIndexMutExtern.fSem) :
    ExternFnBodySound st E MSpecs lp listIndexMutExtern := by
  refine externFnBodySound_of_fnLean (hlc := hlc) (st := st) (E := E) (GF := GF)
    (MSpecs := MSpecs) (ef := listIndexMutExtern) (fLean := listIndexMutFn) hfind rfl ?_
  intro i _ hfd u_anons args hlen_ll hlen_hv hlen_u hargs htm hshr
  change List Int × Int at args
  have hlen_pls : i.arg_pls.length = 2 := by
    simpa [hfd, listIndexMutExtern, ExternFun.ofFnLean, listIndexMutSig] using i.hlen_pls
  dsimp only [listIndexMutExtern, ExternFun.ofFnLean, listIndexMutSig, LLBC.FunSig.toSymbolicStub] at hlen_ll hlen_u hfd
  obtain ⟨vs_xs, vs_idx, hvs_eq⟩ : ∃ vs_xs vs_idx, i.arg_pls = [vs_xs, vs_idx] := by
    rcases x : i.arg_pls with _ | ⟨a, _ | ⟨b, _ | _⟩⟩ <;> simp_all
  obtain ⟨v_xs, v_idx, hv_eq⟩ : ∃ v_xs v_idx, i.arg_llbcs = [v_xs, v_idx] := by
    rcases x : i.arg_llbcs with _ | ⟨a, _ | ⟨b, _ | _⟩⟩ <;> simp_all
  obtain ⟨u_xs, u_idx, rfl⟩ : ∃ u_xs u_idx, u_anons = [u_xs, u_idx] := by
    rcases x : u_anons with _ | ⟨a, _ | ⟨b, _ | _⟩⟩ <;> simp_all
  rcases args with ⟨xs_arg, idx_arg⟩
  rw [hv_eq, hargs] at htm hshr
  dsimp only [listIndexMutExtern, ExternFun.ofFnLean, listIndexMutSig, LLBC.FunSig.toSymbolicStub, List.map,
    LLBCSharp.toSymbolicTy, List.zip_cons_cons, List.zip_nil_left,
    LLBCSharp.toDataTuple, LLBCSharp.toDataVal] at htm hshr hargs
  cases htm with
  | cons htm_xs htl => cases htl with | cons htm_idx _ =>
    cases htm_xs with
    | plain hnb _ => cases hnb
    | @«mut» _ _ ℓ_pl v_in_llbc _ _ hp_in =>
      obtain ⟨ptrs, rfl⟩ : ∃ ptrs, v_in_llbc = .extern .intList (.intList xs_arg) ptrs := by
        cases hp_in with | extern ptrs hev => cases hev; exact ⟨ptrs, rfl⟩
      have hp_idx : OwnPlainValTy .int v_idx (.lit (.int idx_arg)) := by
        cases htm_idx with | plain _ hp => exact hp
      cases hp_idx
      have hshr_nil : i.shrArgs = [] := by
        simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, llbcShrLeaves] at hshr
        rcases hx : i.shrArgs with _ | ⟨_, _⟩
        · rfl
        · rw [hx] at hshr; cases hshr
      rw [hvs_eq, hv_eq]
      dsimp only [List.zip, List.zipWith, listIndexMutExtern, ExternFun.ofFnLean, listIndexMutSig, LLBC.FunSig.toSymbolicStub]
      let _ : HasMagicSpecs GF EmptyE := { mspecs := MSpecs }
      iintro #Hinv _ _ ⟨⟨Hvc_xs, Hu_xs⟩, ⟨Hvc_idx, _⟩, _⟩ _ Hwp
        %calleeEnv %paramBlocks %localBlocks' %retBlock ⟨%hpb, %hlb, %hlu⟩
      rcases paramBlocks with _ | ⟨b_xs, _ | ⟨b_idx, _ | _⟩⟩ <;> try cases hpb
      rcases localBlocks' with _ | ⟨b_cond, _ | ⟨b_len, _ | ⟨b_cur, _ | ⟨b_rem, _ | _⟩⟩⟩⟩ <;> try cases hlb
      rw [show listIndexMutPLDecl.retSz = 1 from rfl,
        show listIndexMutPLDecl.locals = [("cond", 1), ("len", 1), ("cur", 1), ("rem", 1)] from rfl]
      simp only [List.zipWith, List.map, List.replicate, List.cons_append, List.nil_append]
      iintro Hret_sz Hret_sl Hown
      have hxs : calleeEnv "xs" = some b_xs := by
        simpa [listIndexMutExtern, ExternFun.ofFnLean, listIndexMutPLDecl, PL.Iris.lookupVarBlock] using hlu "xs"
      have hidx : calleeEnv "idx" = some b_idx := by
        simpa [listIndexMutExtern, ExternFun.ofFnLean, listIndexMutPLDecl, PL.Iris.lookupVarBlock] using hlu "idx"
      have hcond : calleeEnv "cond" = some b_cond := by
        simpa [listIndexMutExtern, ExternFun.ofFnLean, listIndexMutPLDecl, PL.Iris.lookupVarBlock] using hlu "cond"
      have hlen_v : calleeEnv "len" = some b_len := by
        simpa [listIndexMutExtern, ExternFun.ofFnLean, listIndexMutPLDecl, PL.Iris.lookupVarBlock] using hlu "len"
      have hcur : calleeEnv "cur" = some b_cur := by
        simpa [listIndexMutExtern, ExternFun.ofFnLean, listIndexMutPLDecl, PL.Iris.lookupVarBlock] using hlu "cur"
      have hrem : calleeEnv "rem" = some b_rem := by
        simpa [listIndexMutExtern, ExternFun.ofFnLean, listIndexMutPLDecl, PL.Iris.lookupVarBlock] using hlu "rem"
      have hret : calleeEnv "ret" = some retBlock := by
        simpa [listIndexMutExtern, ExternFun.ofFnLean, listIndexMutPLDecl, PL.Iris.lookupVarBlock] using hlu "ret"
      irevert Hvc_xs Hvc_idx; rw [LLBC.Iris.HasValConcretizes.eq_def, LLBC.Iris.HasValConcretizes.eq_def]
      iintro ⟨%a, %hvs_xs, #Haddr⟩ %hvs_idx; dsimp only [PL.compileLit] at hvs_idx; subst hvs_xs; subst hvs_idx
      dsimp only [listIndexMutPLDecl]
      by_cases hneg : idx_arg < 0
      · irevert Hwp; simp only [listIndexMutFn, hneg, ↓reduceIte]; erw [wpWith_panic]; iintro Hwp
        iapply (wp_listIndexBody_neg hneg hidx hcond) $$ Hret_sz Hret_sl Hown
        iapply _root_.Iris.BI.later_intro; unfold funSpecPost; dsimp only; iexact Hwp
      · have hnonneg : 0 ≤ idx_arg := by omega
        iapply _root_.Iris.fupd_wp
        imod (llbcInv_extract_anon_borrowMut_intList hsub) $$ Hinv Hu_xs Haddr
          with ⟨Hu_raw, _, ⟨%vs_list, %hstack, Ha_sl⟩, Hheap⟩
        imodintro
        rcases hstack with ⟨hplen, rfl⟩
        irevert Hheap; unfold LLBC.Iris.externHeap; iintro ⟨_, Hnodes⟩
        by_cases hoob : (xs_arg.length : Int) ≤ idx_arg
        · have hnone : xs_arg[idx_arg.toNat]? = none := List.getElem?_eq_none (by omega)
          irevert Hwp; simp only [listIndexMutFn, hneg, ↓reduceIte, hnone]; erw [wpWith_panic]; iintro Hwp
          icases (pointsToSlice_pair_elim a (.own 1) (LLBC.Iris.ExternHeadCell ptrs)
            (.lit (.int (xs_arg.length : Int)))) $$ Ha_sl with ⟨_, Ha1⟩
          icases (PL.Iris.pointsToSlice_singleton (a.shift 1) (.own 1) (.lit (.int (xs_arg.length : Int)))).mp $$ Ha1 with Ha1_c
          iapply (wp_listIndexBody_oob (q := 1) (len_xs := xs_arg.length) hnonneg hoob hxs hidx hcond hlen_v)
            $$ Hret_sz Hret_sl Hown Ha1_c
          iapply _root_.Iris.BI.later_intro; unfold funSpecPost; dsimp only; iexact Hwp
        · have hlt_nat : idx_arg.toNat < xs_arg.length := by omega
          cases xs_arg with | nil => simp at hlt_nat | cons x_hd xs_tl =>
          cases ptrs with | nil => simp at hplen | cons bi_hd ptrs_tl =>
          have hplen' : ptrs_tl.length = xs_tl.length := by simpa using hplen
          have hsome : (x_hd :: xs_tl)[idx_arg.toNat]? = some ((x_hd :: xs_tl)[idx_arg.toNat]'hlt_nat) :=
            List.getElem?_eq_getElem hlt_nat
          have hwrap_mut : ∀ (r : Int) (k_back : Int → ITree (BaseE ⊕ₑ EmptyE) (List Int)),
              LLBCSharp.wrapReturnData (E := EmptyE) listIndexMutSig.toSymbolicStub (r, k_back) =
                (.lit (.int r), [@LLBCSharp.wrapBackClosure EmptyE [LLBCSharp.DataTy.int] [LLBCSharp.DataTy.extern .intList] k_back]) := by
            intro r k_back; unfold LLBCSharp.wrapReturnData; split
            · dsimp only [LLBCSharp.toDataVal]; erw [cast_eq]; rfl
            · rename_i hneg'; exact False.elim (hneg' rfl)
          irevert Hwp; simp only [listIndexMutFn, hneg, ↓reduceIte, hsome]; erw [wpWith_ret, hwrap_mut]; iintro Hwp
          iapply (listIndexMut_externFnBodySound_ok hsub hfd hnonneg hlt_nat hplen'
            hv_eq hshr_nil hxs hidx hcond hlen_v hcur hrem hret)
            $$ Hinv Haddr Hu_raw Hret_sz Hret_sl Hown Ha_sl Hnodes Hwp

end Soundness

/-!
## 3. High-Level `ITree` Weakest Preconditions (`wp_sum_pop_all`, `wp_main`)

Functional `ITree.Iris.wpPure` specifications on the native compiled `ITree`s `sum_pop_all`
and `main` using `wp_loop_invariant` cleanly independent of `PL` pointers or `LLBCInv`.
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
      · exact listNil_externFnBodySound CoPset.subseteq_top rfl
      · exact listCons_externFnBodySound CoPset.subseteq_top rfl
      · exact listLen_externFnBodySound CoPset.subseteq_top rfl
      · exact listPopFront_externFnBodySound CoPset.subseteq_top rfl
      · exact listIndex_externFnBodySound CoPset.subseteq_top rfl
      · exact listIndexMut_externFnBodySound CoPset.subseteq_top rfl)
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
