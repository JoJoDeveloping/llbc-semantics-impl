import LeanDev.LinkedProg
import LeanDev.Elab.CompileLLBC
import LeanDev.Examples.Utils
import LeanDev.UnsafeAutomation

namespace LeanDev.LLBC.UnsafeExternIntVec

open LeanDev
open LeanDev.ITree LeanDev.ITree.Iris
open LeanDev.LLBC Ergonomics
open LeanDev.LLBCSharp.IrisWP
open LeanDev.UnsafeAutomation
open _root_.Iris _root_.Iris.BI _root_.Iris.ProofMode

/-!
## Example: Unsafe External Dynamic-Array Integer Vector (`intVecSpec` / `List Int`)
Demonstrates proving unsafe low-level `PL` dynamic allocation (`allocDyn`), deallocation (`free`),
and pointer arithmetic (`ptr + idx`) functions sound against pure `List Int` `ITree` specifications
via an open `SemAdtEnv` (`intVecAdtEnv`) with linear/fractional `!Copy` heap ownership, then
verifying safe `LLBC` clients via `#compile_llbc` and obtaining end-to-end Iris `.NotStuck` `PL` adequacy:
- `vec_new() -> IntVec`
- `vec_len<'0>(v : &'0 IntVec) -> int`
- `vec_push<'0>(v : &'0 mut IntVec, x : int) -> ()` (amortized O(1) growth `0 -> 1 -> 2 -> 4 -> ...`)
- `vec_pop<'0>(v : &'0 mut IntVec) -> () + int` (O(1) pop-back)
- `vec_index<'0>(v : &'0 IntVec, idx : int) -> &'0 int` (panicking O(1) shared element borrow)
- `vec_index_mut<'0>(v : &'0 mut IntVec, idx : int) -> &'0 mut int` (panicking O(1) mutable borrow)
- `vec_free(v : IntVec) -> ()` (frees backing buffer if `cap > 0`)
- `bump_at<'0>(v : &'0 mut IntVec, idx : int, delta : int) -> ()`
- `sum_pop_all<'0>(v : &'0 mut IntVec) -> int`
- `main()` (push growth, spare push, pop, concurrent shared `vec_index`, `bump_at`, `sum_pop_all`, `vec_free`)
-/

section Definitions

def intVecSpec : LLBC.AdtSpec :=
  .mk "IntVec" .nil 2 (.list .int) { isFreeze := true, isSend := true, isSync := true }

def vecCells (xs : List Int) : PL.PLVal :=
  xs.map fun x => .lit (.int x)

@[simp]
theorem vecCells_length (xs : List Int) : (vecCells xs).length = xs.length :=
  List.length_map _

def vecStackCell0 : List PL.BlockId → PL.Cell
  | [bi, _] => .ptr ⟨bi, 0⟩
  | _ => .lit (.int 0)

def vecStackCell1 : List PL.BlockId → PL.Cell
  | [_, cap] => .lit (.int (cap : Int))
  | _ => .lit (.int 0)

def vecStackProp (xs : List Int) : List PL.BlockId → Prop
  | [] => xs = []
  | [_, cap] => 1 ≤ cap ∧ xs.length ≤ cap
  | _ => False

def vecHeap {hlc : HasLC} {GF : BundledGFunctors} [PL.Iris.PLGS hlc GF]
    (q : Qp) (xs : List Int) (ptrs : List PL.BlockId) : IProp GF :=
  match ptrs with
  | [] => iprop(⌜xs = []⌝)
  | [bi, cap] =>
    iprop(⌜1 ≤ cap ∧ xs.length ≤ cap⌝ ∗
      (bi ↦sz{.own q} cap) ∗
      (⟨bi, 0⟩ ↦slice{.own q} vecCells xs) ∗
      (∃ spare, ⌜spare.length = cap - xs.length⌝ ∗ (⟨bi, xs.length⟩ ↦slice{.own q} spare)))
  | _ => iprop(False)

instance instTimelessVecHeap {hlc : HasLC} {GF : BundledGFunctors} [PL.Iris.PLGS hlc GF]
    (q : Qp) (xs : List Int) (ptrs : List PL.BlockId) :
    BI.Timeless (PROP := IProp GF) (vecHeap q xs ptrs) := by
  rcases ptrs with _ | ⟨bi, _ | ⟨cap, _ | _⟩⟩ <;> dsimp only [vecHeap] <;> infer_instance

instance instFractionalVecHeap {hlc : HasLC} {GF : BundledGFunctors} [LLBC.Iris.LLBCBaseGS hlc GF]
    (xs : List Int) (ptrs : List PL.BlockId) :
    Fractional (PROP := IProp GF) (fun q => vecHeap q xs ptrs) := by
  rcases ptrs with _ | ⟨bi, _ | ⟨cap, _ | _⟩⟩
  · dsimp only [vecHeap]; infer_instance
  · exact ⟨fun _ _ => ⟨by dsimp [vecHeap]; iintro H; iexfalso; iexact H,
                       by dsimp [vecHeap]; iintro ⟨H, _⟩; iexact H⟩⟩
  · dsimp only [vecHeap]
    refine ⟨fun p q => ⟨?_, ?_⟩⟩
    · iintro ⟨%hp, Hsz, Hsl, Hsp⟩
      icases (PL.Iris.instFractionalBlockSize bi cap).fractional p q |>.mp $$ Hsz with ⟨Hsz1, Hsz2⟩
      icases (LLBC.Iris.instFractionalPointsToSlice ⟨bi, 0⟩ (vecCells xs)).fractional p q |>.mp $$ Hsl
        with ⟨Hsl1, Hsl2⟩
      icases (LLBC.Iris.fractional_sized_slice (GF := GF) ⟨bi, xs.length⟩ (cap - xs.length)).fractional p q |>.mp
        $$ Hsp with ⟨Hsp1, Hsp2⟩
      isplitl [Hsz1 Hsl1 Hsp1]
      · isplit; · ipureintro; exact hp
        iframe Hsz1 Hsl1 Hsp1
      · isplit; · ipureintro; exact hp
        iframe Hsz2 Hsl2 Hsp2
    · iintro ⟨⟨%hp, Hsz1, Hsl1, Hsp1⟩, ⟨_, Hsz2, Hsl2, Hsp2⟩⟩
      isplit; · ipureintro; exact hp
      isplitl [Hsz1 Hsz2]
      · iapply (PL.Iris.instFractionalBlockSize bi cap).fractional p q |>.mpr; iframe Hsz1 Hsz2
      isplitl [Hsl1 Hsl2]
      · iapply (LLBC.Iris.instFractionalPointsToSlice ⟨bi, 0⟩ (vecCells xs)).fractional p q |>.mpr
        iframe Hsl1 Hsl2
      · iapply (LLBC.Iris.fractional_sized_slice (GF := GF) ⟨bi, xs.length⟩ (cap - xs.length)).fractional p q |>.mpr
        iframe Hsp1 Hsp2
  · exact ⟨fun _ _ => ⟨by dsimp [vecHeap]; iintro H; iexfalso; iexact H,
                       by dsimp [vecHeap]; iintro ⟨H, _⟩; iexact H⟩⟩

def intVecSemAdtEntry {hlc : HasLC} {GF : BundledGFunctors} [LLBC.Iris.LLBCBaseGS hlc GF] :
    LLBC.Iris.SemAdtEntry hlc GF intVecSpec where
  adtOwn _ mv aux vs :=
    match LLBC.ofModelVal (.list .int) mv, LLBC.ofModelVal (.list .nat) aux with
    | some xs, some ptrs =>
      iprop(⌜vecStackProp xs ptrs ∧
          vs = [vecStackCell0 ptrs, vecStackCell1 ptrs, .lit (.int (xs.length : Int))]⌝ ∗
        vecHeap 1 xs ptrs)
    | _, _ => iprop(False)
  adtShr _ q a mv aux :=
    match LLBC.ofModelVal (.list .int) mv, LLBC.ofModelVal (.list .nat) aux with
    | some xs, some ptrs =>
      iprop(⌜vecStackProp xs ptrs⌝ ∗
        (a ↦slice{.own q} [vecStackCell0 ptrs, vecStackCell1 ptrs, .lit (.int (xs.length : Int))]) ∗
        vecHeap q xs ptrs)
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
      · iintro ⟨%hsp, Hsl, Hh⟩
        icases (LLBC.Iris.instFractionalPointsToSlice a
          [vecStackCell0 ptrs, vecStackCell1 ptrs, .lit (.int (xs.length : Int))]).fractional p q |>.mp
          $$ Hsl with ⟨Hs1, Hs2⟩
        icases (instFractionalVecHeap xs ptrs).fractional p q |>.mp $$ Hh with ⟨Hh1, Hh2⟩
        isplitl [Hs1 Hh1]
        · iframe Hs1 Hh1; ipureintro; exact hsp
        · iframe Hs2 Hh2; ipureintro; exact hsp
      · iintro ⟨⟨%hsp, Hs1, Hh1⟩, ⟨_, Hs2, Hh2⟩⟩
        isplit; · ipureintro; exact hsp
        isplitl [Hs1 Hs2]
        · iapply (LLBC.Iris.instFractionalPointsToSlice a
            [vecStackCell0 ptrs, vecStackCell1 ptrs, .lit (.int (xs.length : Int))]).fractional p q |>.mpr
          iframe Hs1 Hs2
        · iapply (instFractionalVecHeap xs ptrs).fractional p q |>.mpr
          iframe Hh1 Hh2
  share := by
    intro E γt a mv ownAux vs _
    cases h1 : LLBC.ofModelVal (.list .int) mv <;> cases h2 : LLBC.ofModelVal (.list .nat) ownAux
    · iintro ⟨_, Hfalse⟩; iexfalso; iexact Hfalse
    · iintro ⟨_, Hfalse⟩; iexfalso; iexact Hfalse
    · iintro ⟨_, Hfalse⟩; iexfalso; iexact Hfalse
    · iintro ⟨Hsl, ⟨%hsp, %hvs⟩, Hh⟩
      subst hvs
      imodintro
      iexists ownAux
      rw [h2]; dsimp only
      iframe Hsl Hh
      ipureintro; exact hsp
  unshare := by
    intro E γt a mv shrAux _
    cases h1 : LLBC.ofModelVal (.list .int) mv <;> cases h2 : LLBC.ofModelVal (.list .nat) shrAux
    · iintro Hfalse; iexfalso; iexact Hfalse
    · iintro Hfalse; iexfalso; iexact Hfalse
    · iintro Hfalse; iexfalso; iexact Hfalse
    · rename_i xs ptrs
      iintro ⟨%hsp, Hsl, Hh⟩
      imodintro
      iexists shrAux, [vecStackCell0 ptrs, vecStackCell1 ptrs, .lit (.int (xs.length : Int))]
      isplit; · ipureintro; rfl
      iframe Hsl
      rw [h2]; dsimp only
      iframe Hh
      ipureintro; exact ⟨hsp, rfl⟩
  hSend _ mv aux _ _ _ _ := by
    cases LLBC.ofModelVal (.list .int) mv <;> cases LLBC.ofModelVal (.list .nat) aux <;> iintro $
  hSync _ mv aux _ _ _ _ _ := by
    cases LLBC.ofModelVal (.list .int) mv <;> cases LLBC.ofModelVal (.list .nat) aux <;> iintro $

def intVecAdtEnv {hlc : HasLC} {GF : BundledGFunctors} [LLBC.Iris.LLBCBaseGS hlc GF] :
    LLBC.Iris.SemAdtEnv hlc GF :=
  fun s _ =>
    if h : s = intVecSpec then h ▸ intVecSemAdtEntry else LLBC.Iris.SemAdtEntry.empty s

theorem intVecAdtEnv_wf {hlc : HasLC} {GF : BundledGFunctors} [LLBC.Iris.LLBCBaseGS hlc GF] :
    LLBC.Iris.WellFormedSemAdtEnv (intVecAdtEnv (hlc := hlc) (GF := GF)) :=
  LLBC.Iris.WellFormedSemAdtEnv.ofEntries _

@[simp]
private theorem evalAdtSpecSem_intVec {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCBaseGS hlc GF] :
    LLBC.Iris.evalAdtSpecSem (intVecAdtEnv (hlc := hlc) (GF := GF)) intVecSpec =
      intVecSemAdtEntry := by
  rw [LLBC.Iris.evalAdtSpecSem_eq]
  exact dite_eq_left_of_eq_true (eq_true rfl)

def vecNewSig : FunSig :=
  { name := "vec_new", regions := [], params := [], retTy := .adt intVecSpec }

def vecLenSig : FunSig :=
  { name := "vec_len", regions := [0], params := [("v", .ref 0 (.adt intVecSpec))],
    retTy := .int }

def vecPushSig : FunSig :=
  { name := "vec_push", regions := [0],
    params := [("v", .refMut 0 (.adt intVecSpec)), ("x", .int)],
    retTy := .unit }

def vecPopSig : FunSig :=
  { name := "vec_pop", regions := [0],
    params := [("v", .refMut 0 (.adt intVecSpec))],
    retTy := .sum .unit .int }

def vecIndexSig : FunSig :=
  { name := "vec_index", regions := [0],
    params := [("v", .ref 0 (.adt intVecSpec)), ("idx", .int)],
    retTy := .ref 0 .int }

def vecIndexMutSig : FunSig :=
  { name := "vec_index_mut", regions := [0],
    params := [("v", .refMut 0 (.adt intVecSpec)), ("idx", .int)],
    retTy := .refMut 0 .int }

def vecFreeSig : FunSig :=
  { name := "vec_free", regions := [],
    params := [("v", .adt intVecSpec)],
    retTy := .unit }

def vecNewPLDecl : PL.FunDecl :=
  { name := "vec_new"
    params := []
    locals := []
    retVar := "ret"
    retSz := 3
    body :=
      .seq (.assign (.var "ret")
        (.op (.pair (.lit (.int 0)) (.pair (.lit (.int 0)) (.lit (.int 0))))))
      .ret }

def vecLenPLDecl : PL.FunDecl :=
  { name := "vec_len"
    params := ["v"]
    locals := []
    retVar := "ret"
    retSz := 1
    body := .seq (.assign (.var "ret") (.op (.copy (.proj (.deref (.var "v")) 2) 1))) .ret }

def vecFreePLDecl : PL.FunDecl :=
  { name := "vec_free"
    params := ["v"]
    locals := [("cap", 1), ("buf", 1)]
    retVar := "ret"
    retSz := 1
    body :=
      .seq (.assign (.var "cap") (.op (.copy (.proj (.var "v") 1) 1)))
        (.seq
          (.ite (.copy (.var "cap") 1)
            (.seq (.assign (.var "buf") (.op (.copy (.proj (.var "v") 0) 1)))
              (.free (.copy (.var "buf") 1)))
            .skip)
          (.seq (.assign (.var "ret") (.op (.lit .unit))) .ret)) }

def vecPushCopyLoopStmt : PL.Stmt :=
  .loop
    (.seq (.assign (.var "cond") (.binop .eq (.copy (.var "i") 1) (.copy (.var "len") 1)))
      (.ite (.copy (.var "cond") 1)
        (.brk 0)
        (.seq (.assign (.var "src_ptr") (.binop .add (.copy (.var "buf") 1) (.copy (.var "i") 1)))
          (.seq (.assign (.var "val") (.op (.copy (.deref (.var "src_ptr")) 1)))
            (.seq (.assign (.var "dst_ptr") (.binop .add (.copy (.var "new_buf") 1) (.copy (.var "i") 1)))
              (.seq (.assign (.deref (.var "dst_ptr")) (.op (.copy (.var "val") 1)))
                (.seq (.assign (.var "i") (.binop .add (.copy (.var "i") 1) (.lit (.int 1))))
                  (.cont 0))))))))

def vecPushGrowBranchPL : PL.Stmt :=
  .seq (.assign (.var "new_cap") (.binop .mul (.copy (.var "cap") 1) (.lit (.int 2))))
    (.seq (.allocDyn (.var "new_buf") (.copy (.var "new_cap") 1))
      (.seq (.assign (.var "i") (.op (.lit (.int 0))))
        (.seq vecPushCopyLoopStmt
          (.seq (.free (.copy (.var "buf") 1))
            (.seq (.assign (.proj (.deref (.var "v")) 0) (.op (.copy (.var "new_buf") 1)))
              (.assign (.proj (.deref (.var "v")) 1) (.op (.copy (.var "new_cap") 1))))))))

def vecPushTailPL : PL.Stmt :=
  .seq (.assign (.var "buf") (.op (.copy (.proj (.deref (.var "v")) 0) 1)))
    (.seq (.assign (.var "elem_ptr") (.binop .add (.copy (.var "buf") 1) (.copy (.var "len") 1)))
      (.seq (.assign (.deref (.var "elem_ptr")) (.op (.copy (.var "x") 1)))
        (.seq (.assign (.var "new_len") (.binop .add (.copy (.var "len") 1) (.lit (.int 1))))
          (.seq (.assign (.proj (.deref (.var "v")) 2) (.op (.copy (.var "new_len") 1)))
            (.seq (.assign (.var "ret") (.op (.lit .unit))) .ret)))))

def vecPushPLDecl : PL.FunDecl :=
  { name := "vec_push"
    params := ["v", "x"]
    locals := [("buf", 1), ("cap", 1), ("len", 1), ("cond", 1), ("new_cap", 1),
               ("new_buf", 1), ("i", 1), ("src_ptr", 1), ("dst_ptr", 1), ("val", 1),
               ("elem_ptr", 1), ("new_len", 1)]
    retVar := "ret"
    retSz := 1
    body :=
      .seq (.assign (.var "buf") (.op (.copy (.proj (.deref (.var "v")) 0) 1)))
        (.seq (.assign (.var "cap") (.op (.copy (.proj (.deref (.var "v")) 1) 1)))
          (.seq (.assign (.var "len") (.op (.copy (.proj (.deref (.var "v")) 2) 1)))
            (.seq (.assign (.var "cond") (.binop .eq (.copy (.var "len") 1) (.copy (.var "cap") 1)))
              (.seq
                (.ite (.copy (.var "cond") 1)
                  (.ite (.copy (.var "cap") 1)
                    vecPushGrowBranchPL
                    (.seq (.allocDyn (.var "new_buf") (.lit (.int 1)))
                      (.seq (.assign (.proj (.deref (.var "v")) 0) (.op (.copy (.var "new_buf") 1)))
                        (.assign (.proj (.deref (.var "v")) 1) (.op (.lit (.int 1)))))))
                  .skip)
                vecPushTailPL)))) }

def vecPopPLDecl : PL.FunDecl :=
  { name := "vec_pop"
    params := ["v"]
    locals := [("len", 1), ("new_len", 1), ("buf", 1), ("elem_ptr", 1), ("val", 1)]
    retVar := "ret"
    retSz := 2
    body :=
      .seq (.assign (.var "len") (.op (.copy (.proj (.deref (.var "v")) 2) 1)))
        (.seq
          (.ite (.copy (.var "len") 1)
            (.seq (.assign (.var "new_len") (.binop .sub (.copy (.var "len") 1) (.lit (.int 1))))
              (.seq (.assign (.var "buf") (.op (.copy (.proj (.deref (.var "v")) 0) 1)))
                (.seq (.assign (.var "elem_ptr") (.binop .add (.copy (.var "buf") 1) (.copy (.var "new_len") 1)))
                  (.seq (.assign (.var "val") (.op (.copy (.deref (.var "elem_ptr")) 1)))
                    (.seq (.assign (.proj (.deref (.var "v")) 2) (.op (.copy (.var "new_len") 1)))
                      (.assign (.var "ret") (.op (.right (.copy (.var "val") 1) 1))))))))
            (.assign (.var "ret") (.op (.left (.lit .unit) 1))))
          .ret) }

def vecIndexBodyPL : PL.Stmt :=
  .seq (.assign (.var "cond") (.binop .le (.copy (.var "idx") 1) (.lit (.int (-1)))))
    (.seq
      (.ite (.copy (.var "cond") 1) .panic .skip)
      (.seq (.assign (.var "len") (.op (.copy (.proj (.deref (.var "v")) 2) 1)))
        (.seq (.assign (.var "cond") (.binop .le (.copy (.var "len") 1) (.copy (.var "idx") 1)))
          (.seq
            (.ite (.copy (.var "cond") 1) .panic .skip)
            (.seq (.assign (.var "buf") (.op (.copy (.proj (.deref (.var "v")) 0) 1)))
              (.seq (.assign (.var "ret") (.binop .add (.copy (.var "buf") 1) (.copy (.var "idx") 1)))
                .ret))))))

def vecIndexPLDecl : PL.FunDecl :=
  { name := "vec_index"
    params := ["v", "idx"]
    locals := [("cond", 1), ("len", 1), ("buf", 1)]
    retVar := "ret"
    retSz := 1
    body := vecIndexBodyPL }

def vecIndexMutPLDecl : PL.FunDecl :=
  { name := "vec_index_mut"
    params := ["v", "idx"]
    locals := [("cond", 1), ("len", 1), ("buf", 1)]
    retVar := "ret"
    retSz := 1
    body := vecIndexBodyPL }

def vecNewFn : Unit → ITree (BaseE ⊕ₑ EmptyE) (List Int) :=
  fun _ => .ret []

def vecLenFn : List Int → ITree (BaseE ⊕ₑ EmptyE) Int :=
  fun xs => .ret (xs.length : Int)

def vecPushFn : List Int × Int →
    ITree (BaseE ⊕ₑ EmptyE) (Unit × (Unit → ITree (BaseE ⊕ₑ EmptyE) (List Int))) :=
  fun (xs, x) => .ret ((), fun _ => .ret (xs ++ [x]))

def vecPopFn : List Int →
    ITree (BaseE ⊕ₑ EmptyE) ((Unit ⊕ Int) × (Unit → ITree (BaseE ⊕ₑ EmptyE) (List Int))) :=
  fun xs =>
    if h : xs = [] then .ret (.inl (), fun _ => .ret [])
    else .ret (.inr (xs.getLast h), fun _ => .ret xs.dropLast)

def vecIndexFn : List Int × Int → ITree (BaseE ⊕ₑ EmptyE) Int :=
  fun (xs, idx) =>
    if idx < 0 then ITree.panic
    else match xs[idx.toNat]? with
      | some x => .ret x
      | none => ITree.panic

def vecIndexMutFn : List Int × Int →
    ITree (BaseE ⊕ₑ EmptyE) (Int × (Int → ITree (BaseE ⊕ₑ EmptyE) (List Int))) :=
  fun (xs, idx) =>
    if idx < 0 then ITree.panic
    else
      let i := idx.toNat
      match xs[i]? with
      | some x => .ret (x, fun x' => .ret (xs.set i x'))
      | none => ITree.panic

def vecFreeFn : List Int → ITree (BaseE ⊕ₑ EmptyE) Unit :=
  fun _ => .ret ()

def vecNewExtern : ExternFun EmptyE := ExternFun.ofFnLean vecNewSig vecNewPLDecl vecNewFn
def vecLenExtern : ExternFun EmptyE := ExternFun.ofFnLean vecLenSig vecLenPLDecl vecLenFn
def vecPushExtern : ExternFun EmptyE := ExternFun.ofFnLean vecPushSig vecPushPLDecl vecPushFn
def vecPopExtern : ExternFun EmptyE := ExternFun.ofFnLean vecPopSig vecPopPLDecl vecPopFn
def vecIndexExtern : ExternFun EmptyE := ExternFun.ofFnLean vecIndexSig vecIndexPLDecl vecIndexFn
def vecIndexMutExtern : ExternFun EmptyE := ExternFun.ofFnLean vecIndexMutSig vecIndexMutPLDecl vecIndexMutFn
def vecFreeExtern : ExternFun EmptyE := ExternFun.ofFnLean vecFreeSig vecFreePLDecl vecFreeFn

def externFuns : List (ExternFun EmptyE) :=
  [vecNewExtern, vecLenExtern, vecPushExtern, vecPopExtern,
   vecIndexExtern, vecIndexMutExtern, vecFreeExtern]

def V_BUMP : TypedVar := Var.of "v" (.refMut 0 (.adt intVecSpec))
def IDX_BUMP : TypedVar := Var.of "idx" .int
def DELTA_BUMP : TypedVar := Var.of "delta" .int
def M_BUMP : TypedVar := Var.of "m" (.refMut 0 (.adt intVecSpec))
def P_BUMP : TypedVar := Var.of "p" (.refMut 0 .int)
def RET_BUMP : TypedVar := Var.of "ret" .unit

def bumpAtDecl : FunDecl :=
  { name := "bump_at"
    regions := [0]
    params := [V_BUMP.decl, IDX_BUMP.decl, DELTA_BUMP.decl]
    locals := [M_BUMP.decl, P_BUMP.decl]
    retVar := RET_BUMP
    retTy := .unit
    body := seq [
      M_BUMP.assign_to (V_BUMP.deref.borrowed Mut),
      call P_BUMP "vec_index_mut" [M_BUMP.moved, IDX_BUMP.copied],
      .assign P_BUMP.deref (Operand.add (.copy P_BUMP.deref) DELTA_BUMP.copied),
      RET_BUMP.assign_to u,
      ret
    ] }

def V_SUM : TypedVar := Var.of "v" (.refMut 0 (.adt intVecSpec))
def R_SUM : TypedVar := Var.of "r" (.refMut 0 (.adt intVecSpec))
def ACC_SUM : TypedVar := Var.of "acc" .int
def POP_RES : TypedVar := Var.of "pop_res" (.sum .unit .int)
def H_SUM : TypedVar := Var.of "h" .int
def U_TMP : TypedVar := Var.of "u_tmp" .unit
def RET_SUM : TypedVar := Var.of "ret" .int

def sumPopAllDecl : FunDecl :=
  { name := "sum_pop_all"
    regions := [0]
    params := [V_SUM.decl]
    locals := [ACC_SUM.decl, R_SUM.decl, POP_RES.decl, H_SUM.decl, U_TMP.decl]
    retVar := RET_SUM
    retTy := .int
    body := seq [
      ACC_SUM.assign_to (i 0),
      looping (seq [
        R_SUM.assign_to (V_SUM.deref.borrowed Mut),
        call POP_RES "vec_pop" [R_SUM.moved],
        matchon POP_RES.toPlace
          (seq [U_TMP.assign_to (POP_RES.field Left |>.moved), break_n 0])
          (seq [
            H_SUM.assign_to (POP_RES.field Right |>.copied),
            ACC_SUM.assign_to (ACC_SUM.copied.add H_SUM.copied),
            R_SUM.assign_to (V_SUM.deref.borrowed Mut),
            continue_n 0
          ])
      ]),
      RET_SUM.assign_to ACC_SUM.copied,
      ret
    ] }

def V_MAIN : TypedVar := Var.of "v" (.adt intVecSpec)
def M_MAIN : TypedVar := Var.of "m" (.refMut 0 (.adt intVecSpec))
def U_TMP_MAIN : TypedVar := Var.of "u_tmp" .unit
def POP_MAIN : TypedVar := Var.of "pop_res" (.sum .unit .int)
def R1_MAIN : TypedVar := Var.of "r1" (.ref 0 (.adt intVecSpec))
def R2_MAIN : TypedVar := Var.of "r2" (.ref 0 (.adt intVecSpec))
def E0_MAIN : TypedVar := Var.of "e0" (.ref 0 .int)
def E2_MAIN : TypedVar := Var.of "e2" (.ref 0 .int)
def SUM02_MAIN : TypedVar := Var.of "sum02" .int
def C_MAIN : TypedVar := Var.of "c" .bool
def E1_MAIN : TypedVar := Var.of "e1" (.ref 0 .int)
def SUM_MAIN : TypedVar := Var.of "sum" .int
def LEN2_MAIN : TypedVar := Var.of "len2" .int
def RET_MAIN : TypedVar := Var.of "ret" .unit

def mainDecl : FunDecl :=
  { name := "main"
    regions := []
    params := []
    locals := [V_MAIN.decl, M_MAIN.decl, U_TMP_MAIN.decl, POP_MAIN.decl,
               R1_MAIN.decl, R2_MAIN.decl, E0_MAIN.decl, E2_MAIN.decl,
               SUM02_MAIN.decl, C_MAIN.decl, E1_MAIN.decl, SUM_MAIN.decl, LEN2_MAIN.decl]
    retVar := RET_MAIN
    retTy := .unit
    body := seq [
      call V_MAIN "vec_new" [],
      M_MAIN.assign_to (V_MAIN.borrowed Mut),
      call U_TMP_MAIN "vec_push" [M_MAIN.moved, i 10],
      M_MAIN.assign_to (V_MAIN.borrowed Mut),
      call U_TMP_MAIN "vec_push" [M_MAIN.moved, i 20],
      M_MAIN.assign_to (V_MAIN.borrowed Mut),
      call U_TMP_MAIN "vec_push" [M_MAIN.moved, i 12],
      M_MAIN.assign_to (V_MAIN.borrowed Mut),
      call U_TMP_MAIN "vec_push" [M_MAIN.moved, i 5],
      M_MAIN.assign_to (V_MAIN.borrowed Mut),
      call POP_MAIN "vec_pop" [M_MAIN.moved],
      R1_MAIN.assign_to (V_MAIN.borrowed Shr),
      call E0_MAIN "vec_index" [R1_MAIN.moved, i 0],
      R2_MAIN.assign_to (V_MAIN.borrowed Shr),
      call E2_MAIN "vec_index" [R2_MAIN.moved, i 2],
      SUM02_MAIN.assign_to (Operand.add (.copy E0_MAIN.deref) (.copy E2_MAIN.deref)),
      C_MAIN.assign_to (SUM02_MAIN.copied.eq (i 22)),
      assert_ C_MAIN.copied,
      M_MAIN.assign_to (V_MAIN.borrowed Mut),
      call U_TMP_MAIN "bump_at" [M_MAIN.moved, i 1, i 100],
      R1_MAIN.assign_to (V_MAIN.borrowed Shr),
      call E1_MAIN "vec_index" [R1_MAIN.moved, i 1],
      C_MAIN.assign_to (Operand.eq (.copy E1_MAIN.deref) (i 120)),
      assert_ C_MAIN.copied,
      M_MAIN.assign_to (V_MAIN.borrowed Mut),
      call SUM_MAIN "sum_pop_all" [M_MAIN.moved],
      C_MAIN.assign_to (SUM_MAIN.copied.eq (i 142)),
      assert_ C_MAIN.copied,
      R1_MAIN.assign_to (V_MAIN.borrowed Shr),
      call LEN2_MAIN "vec_len" [R1_MAIN.moved],
      C_MAIN.assign_to (LEN2_MAIN.copied.eq (i 0)),
      assert_ C_MAIN.copied,
      call U_TMP_MAIN "vec_free" [V_MAIN.moved],
      RET_MAIN.assign_to u,
      ret
    ] }

def safeFuns : LLBC.Prog := [sumPopAllDecl, bumpAtDecl, mainDecl]

def symProg : LLBCSharp.Prog :=
  LLBCSharp.toSymbolicProg safeFuns ++ externFuns.map (fun ef => ef.sig.toSymbolicStub)

#compile_llbc (eff := EmptyE)
  (fnEnv := LLBCSharp.buildFnEnv
    [ ("vec_pop", LLBCSharp.wrapFnToSem vecPopSig.toSymbolicStub vecPopFn) ]
    fun _ => none)
  symProg (LLBCSharp.toSymbolicFunDecl sumPopAllDecl)

#compile_llbc (eff := EmptyE)
  (fnEnv := LLBCSharp.buildFnEnv
    [ ("vec_index_mut", LLBCSharp.wrapFnToSem vecIndexMutSig.toSymbolicStub vecIndexMutFn) ]
    fun _ => none)
  symProg (LLBCSharp.toSymbolicFunDecl bumpAtDecl)

#compile_llbc (eff := EmptyE)
  (fnEnv := LLBCSharp.buildFnEnv
    [ ("sum_pop_all", LLBCSharp.wrapFnToSem (LLBCSharp.toSymbolicFunDecl sumPopAllDecl) sum_pop_all),
      ("bump_at", LLBCSharp.wrapFnToSem (LLBCSharp.toSymbolicFunDecl bumpAtDecl) bump_at),
      ("vec_new", LLBCSharp.wrapFnToSem vecNewSig.toSymbolicStub vecNewFn),
      ("vec_len", LLBCSharp.wrapFnToSem vecLenSig.toSymbolicStub vecLenFn),
      ("vec_push", LLBCSharp.wrapFnToSem vecPushSig.toSymbolicStub vecPushFn),
      ("vec_pop", LLBCSharp.wrapFnToSem vecPopSig.toSymbolicStub vecPopFn),
      ("vec_index", LLBCSharp.wrapFnToSem vecIndexSig.toSymbolicStub vecIndexFn),
      ("vec_index_mut", LLBCSharp.wrapFnToSem vecIndexMutSig.toSymbolicStub vecIndexMutFn),
      ("vec_free", LLBCSharp.wrapFnToSem vecFreeSig.toSymbolicStub vecFreeFn) ]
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
    adtEnv := fun {_ _ _} => intVecAdtEnv
    adtEnv_wf := fun {_ _ _} => intVecAdtEnv_wf }

end Definitions

section Soundness

theorem vecNew_wellFormed : vecNewExtern.WellFormed := ⟨⟨rfl, rfl, rfl, by decide⟩, by decide⟩
theorem vecLen_wellFormed : vecLenExtern.WellFormed := ⟨⟨rfl, rfl, rfl, by decide⟩, by decide⟩
theorem vecPush_wellFormed : vecPushExtern.WellFormed := ⟨⟨rfl, rfl, rfl, by decide⟩, by decide⟩
theorem vecPop_wellFormed : vecPopExtern.WellFormed := ⟨⟨rfl, rfl, rfl, by decide⟩, by decide⟩
theorem vecIndex_wellFormed : vecIndexExtern.WellFormed := ⟨⟨rfl, rfl, rfl, by decide⟩, by decide⟩
theorem vecIndexMut_wellFormed : vecIndexMutExtern.WellFormed := ⟨⟨rfl, rfl, rfl, by decide⟩, by decide⟩
theorem vecFree_wellFormed : vecFreeExtern.WellFormed := ⟨⟨rfl, rfl, rfl, by decide⟩, by decide⟩

private theorem pointsToSlice_triple_elim {hlc : HasLC} {GF : BundledGFunctors} [PL.Iris.PLGS hlc GF]
    (a : PL.Addr) (dq : DFrac) (c₀ c₁ c₂ : PL.Cell) :
    (a ↦slice{dq} [c₀, c₁, c₂] : IProp GF) ⊢
      (a ↦cell{dq} c₀) ∗ (a.shift 1 ↦cell{dq} c₁) ∗ (a.shift 2 ↦cell{dq} c₂) := by
  rw [PL.Iris.pointsToSlice_cons, PL.Iris.pointsToSlice_cons,
    (PL.Iris.pointsToSlice_singleton _ _ _).to_eq, PL.Addr.shift_shift, show (1 : Nat) + 1 = 2 from rfl]

private theorem pointsToSlice_triple_intro {hlc : HasLC} {GF : BundledGFunctors} [PL.Iris.PLGS hlc GF]
    (a : PL.Addr) (dq : DFrac) (c₀ c₁ c₂ : PL.Cell) :
    (a ↦cell{dq} c₀) ∗ (a.shift 1 ↦cell{dq} c₁) ∗ (a.shift 2 ↦cell{dq} c₂) ⊢
      (a ↦slice{dq} [c₀, c₁, c₂] : IProp GF) := by
  rw [PL.Iris.pointsToSlice_cons, PL.Iris.pointsToSlice_cons,
    (PL.Iris.pointsToSlice_singleton _ _ _).to_eq, PL.Addr.shift_shift, show (1 : Nat) + 1 = 2 from rfl]

private theorem vecHeap_nil {hlc : HasLC} {GF : BundledGFunctors}
    [PL.Iris.PLGS hlc GF] (q : Qp) :
    ⊢@{IProp GF} vecHeap q [] [] := by
  dsimp only [vecHeap]; ipureintro; rfl

private theorem vecHeap_buf {hlc : HasLC} {GF : BundledGFunctors}
    [PL.Iris.PLGS hlc GF] (q : Qp) (xs : List Int) (bi cap : PL.BlockId)
    (hcap : 1 ≤ cap) (hlen : xs.length ≤ cap) :
    ⊢@{IProp GF}
      (bi ↦sz{.own q} cap) -∗
      (⟨bi, 0⟩ ↦slice{.own q} vecCells xs) -∗
      (∃ spare, ⌜spare.length = cap - xs.length⌝ ∗ (⟨bi, xs.length⟩ ↦slice{.own q} spare)) -∗
      vecHeap q xs [bi, cap] := by
  dsimp only [vecHeap]
  iintro Hsz Hsl Hspare
  isplitl []; · ipureintro; exact ⟨hcap, hlen⟩
  · iframe Hsz Hsl Hspare

private theorem ownVal_intVec_intro {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF]
    (hadt : LLBC.Iris.LLBCGS.adtEnv (hlc := hlc) (GF := GF) = intVecAdtEnv)
    {γt : LLBC.ThreadId} {xs : List Int} {ptrs : List PL.BlockId}
    (hsp : vecStackProp xs ptrs) :
    vecHeap (GF := GF) 1 xs ptrs ⊢
      LLBC.Iris.ownVal γt
        (.adt intVecSpec (LLBC.toModelVal (.list .int) xs) (LLBC.toModelVal (.list .nat) ptrs)
          [vecStackCell0 ptrs, vecStackCell1 ptrs, .lit (.int (xs.length : Int))])
        [vecStackCell0 ptrs, vecStackCell1 ptrs, .lit (.int (xs.length : Int))] := by
  unfold LLBC.Iris.ownVal
  dsimp only [LLBC.Iris.HasValConcretizes, LLBC.Iris.ownValCellsNoAddr]
  rw [hadt, evalAdtSpecSem_intVec]
  dsimp only [intVecSemAdtEntry]
  simp only [LLBC.ofModelVal_toModelVal]
  iintro Hheap
  isplit; · ipureintro; exact ⟨by trivial, by trivial⟩
  isplit; · ipureintro; trivial
  iframe Hheap; ipureintro; exact ⟨hsp, by trivial⟩

private theorem ownVal_intVec_elim {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF]
    (hadt : LLBC.Iris.LLBCGS.adtEnv (hlc := hlc) (GF := GF) = intVecAdtEnv)
    {γt : LLBC.ThreadId} {v_llbc : LLBC.Val} {vs : PL.PLVal} {xs : List Int}
    (hp : LLBCSharp.IrisWP.OwnPlainValTy (.adt intVecSpec) v_llbc
      (.adt "IntVec" (LLBC.toModelVal (.list .int) xs))) :
    LLBC.Iris.ownVal (GF := GF) γt v_llbc vs ⊢
      ∃ ptrs : List PL.BlockId,
        ⌜vecStackProp xs ptrs ∧
          vs = [vecStackCell0 ptrs, vecStackCell1 ptrs, .lit (.int (xs.length : Int))]⌝ ∗
        vecHeap 1 xs ptrs := by
  obtain ⟨mv, ownAux, vs', rfl, heq, _, _⟩ := hp.inv_adt
  injection heq with _ hmv
  subst hmv
  unfold LLBC.Iris.ownVal
  dsimp only [LLBC.Iris.HasValConcretizes, LLBC.Iris.ownValCellsNoAddr]
  rw [hadt, evalAdtSpecSem_intVec]
  dsimp only [intVecSemAdtEntry]
  simp only [LLBC.ofModelVal_toModelVal]
  cases haux : LLBC.ofModelVal (.list .nat) ownAux with
  | none => iintro ⟨_, _, Hfalse⟩; iexfalso; iexact Hfalse
  | some ptrs =>
    iintro ⟨⟨%hvs, _⟩, _, ⟨%hsp, %hvs'⟩, Hheap⟩
    subst hvs hvs'
    iexists ptrs; iframe Hheap; ipureintro; exact ⟨hsp, rfl⟩

private theorem ownValCells_intVec_intro {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF]
    (hadt : LLBC.Iris.LLBCGS.adtEnv (hlc := hlc) (GF := GF) = intVecAdtEnv)
    {γt : LLBC.ThreadId} {a : PL.Addr} {xs : List Int} {ptrs : List PL.BlockId}
    (hsp : vecStackProp xs ptrs) :
    (a ↦slice [vecStackCell0 ptrs, vecStackCell1 ptrs, .lit (.int (xs.length : Int))]) -∗
    vecHeap (GF := GF) 1 xs ptrs -∗
    LLBC.Iris.ownValCells γt a
      (.adt intVecSpec (LLBC.toModelVal (.list .int) xs) (LLBC.toModelVal (.list .nat) ptrs)
        [vecStackCell0 ptrs, vecStackCell1 ptrs, .lit (.int (xs.length : Int))]) := by
  dsimp only [LLBC.Iris.ownValCells]
  rw [hadt, evalAdtSpecSem_intVec]
  dsimp only [intVecSemAdtEntry]
  simp only [LLBC.ofModelVal_toModelVal]
  iintro Hsl Hheap
  isplit; · ipureintro; trivial
  iframe Hsl Hheap
  ipureintro; exact ⟨hsp, by trivial⟩

private theorem ownValCells_intVec_elim {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF]
    (hadt : LLBC.Iris.LLBCGS.adtEnv (hlc := hlc) (GF := GF) = intVecAdtEnv)
    {γt : LLBC.ThreadId} {a : PL.Addr} {v_llbc : LLBC.Val} {xs : List Int}
    (hp : LLBCSharp.IrisWP.OwnPlainValTy (.adt intVecSpec) v_llbc
      (.adt "IntVec" (LLBC.toModelVal (.list .int) xs))) :
    LLBC.Iris.ownValCells (GF := GF) γt a v_llbc ⊢
      ∃ ptrs : List PL.BlockId, ⌜vecStackProp xs ptrs⌝ ∗
        (a ↦slice [vecStackCell0 ptrs, vecStackCell1 ptrs, .lit (.int (xs.length : Int))]) ∗
        vecHeap 1 xs ptrs := by
  obtain ⟨mv, ownAux, vs', rfl, heq, _, _⟩ := hp.inv_adt
  injection heq with _ hmv
  subst hmv
  dsimp only [LLBC.Iris.ownValCells]
  rw [hadt, evalAdtSpecSem_intVec]
  dsimp only [intVecSemAdtEntry]
  simp only [LLBC.ofModelVal_toModelVal]
  cases haux : LLBC.ofModelVal (.list .nat) ownAux with
  | none => iintro ⟨_, _, Hfalse⟩; iexfalso; iexact Hfalse
  | some ptrs =>
    iintro ⟨_, Hsl, ⟨%hsp, %hvs'⟩, Hheap⟩
    subst hvs'
    iexists ptrs; iframe Hsl Hheap; ipureintro; exact hsp

private theorem shrValCells_intVec_intro {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF]
    (hadt : LLBC.Iris.LLBCGS.adtEnv (hlc := hlc) (GF := GF) = intVecAdtEnv)
    {γt : LLBC.ThreadId} {q : Qp} {a : PL.Addr} {xs : List Int} {ptrs : List PL.BlockId}
    (hsp : vecStackProp xs ptrs) :
    (a ↦slice{.own q} [vecStackCell0 ptrs, vecStackCell1 ptrs, .lit (.int (xs.length : Int))]) -∗
    vecHeap (GF := GF) q xs ptrs -∗
    LLBC.Iris.shrValCells γt q a
      (.adtShr intVecSpec (LLBC.toModelVal (.list .int) xs) (LLBC.toModelVal (.list .nat) ptrs)) := by
  dsimp only [LLBC.Iris.shrValCells]
  rw [hadt, evalAdtSpecSem_intVec]
  dsimp only [intVecSemAdtEntry]
  simp only [LLBC.ofModelVal_toModelVal]
  iintro Hsl Hheap
  iframe Hsl Hheap; ipureintro; exact hsp

private theorem shrValCells_intVec_elim {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF]
    (hadt : LLBC.Iris.LLBCGS.adtEnv (hlc := hlc) (GF := GF) = intVecAdtEnv)
    {γt : LLBC.ThreadId} {q : Qp} {a : PL.Addr} {u : LLBC.Val} {xs : List Int}
    (hp : LLBCSharp.IrisWP.ShrPlainValTy (.adt intVecSpec) u
      (.adt "IntVec" (LLBC.toModelVal (.list .int) xs))) :
    LLBC.Iris.shrValCells (GF := GF) γt q a u ⊢
      ∃ ptrs : List PL.BlockId,
        ⌜u = .adtShr intVecSpec (LLBC.toModelVal (.list .int) xs) (LLBC.toModelVal (.list .nat) ptrs) ∧
          vecStackProp xs ptrs⌝ ∗
        (a ↦slice{.own q} [vecStackCell0 ptrs, vecStackCell1 ptrs, .lit (.int (xs.length : Int))]) ∗
        vecHeap q xs ptrs := by
  obtain ⟨mv, shrAux, rfl, heq, _⟩ := hp.inv_adt
  injection heq with _ hmv
  subst hmv
  dsimp only [LLBC.Iris.shrValCells]
  rw [hadt, evalAdtSpecSem_intVec]
  dsimp only [intVecSemAdtEntry]
  simp only [LLBC.ofModelVal_toModelVal]
  cases haux : LLBC.ofModelVal (.list .nat) shrAux with
  | none => iintro Hfalse; iexfalso; iexact Hfalse
  | some ptrs =>
    have haux_eq : shrAux = LLBC.toModelVal (.list .nat) ptrs :=
      (LLBC.ofModelVal_eq_some_iff.mp haux).symm
    subst haux_eq
    iintro ⟨%hsp, Hsl, Hheap⟩
    iexists ptrs; iframe Hsl Hheap; ipureintro; exact ⟨rfl, hsp⟩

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

theorem wp_vecNew_pl_body {hlc : HasLC} {st : Stuckness} {E : CoPset}
    {GF : BundledGFunctors} [PL.Iris.PLGS hlc GF]
    {calleeEnv : PL.Iris.VarEnv} {retBlock : PL.BlockId}
    {Φ : PL.Iris.RtVal → IProp GF}
    (hret : calleeEnv "ret" = some retBlock) :
    ⊢@{IProp GF}
      (retBlock ↦sz 3) -∗
      (⟨retBlock, 0⟩ ↦slice [.bot, .bot, .bot]) -∗
      ▷ Φ (.val [.lit (.int 0), .lit (.int 0), .lit (.int 0)]) -∗
      WP (PL.Iris.Expr.callWrap [] retBlock 3
          (PL.Iris.toRuntimeStmt calleeEnv vecNewPLDecl.body)) @ st ; E {{ Φ }} := by
  iintro Hret_sz Hret_sl HΦ
  dsimp only [vecNewPLDecl, PL.Iris.toRuntimeStmt, PL.Iris.toRuntimeRval,
    PL.Iris.toRuntimeOperand, PL.Iris.toRuntimePlace]
  rw [hret]; dsimp only
  pl_steps
  simp only [List.cons_append, List.nil_append]
  iexact HΦ

private theorem fupd_inv_cast {hlc : HasLC} {GF : BundledGFunctors} {E : CoPset}
    (inv1 inv2 : _root_.Iris.InvGS_gen hlc GF) (h : inv1 = inv2) (P : IProp GF) :
    (@_root_.Iris.FUpd.fupd _ (@_root_.Iris.uPred_fupd_instance GF hlc inv1) E E P) ⊢
    (@_root_.Iris.FUpd.fupd _ (@_root_.Iris.uPred_fupd_instance GF hlc inv2) E E P) := by
  subst h; iintro H; iexact H

private theorem addr_base_cast {hlc : HasLC} {GF : BundledGFunctors}
    (b1 b2 : LLBC.Iris.LLBCBaseGpreS hlc GF) (h : b1 = b2) (ℓ : LLBC.Loan) (a : PL.Addr) :
    (@LLBC.Iris.loanAddrTok hlc GF b1 ℓ a) ⊢ (@LLBC.Iris.loanAddrTok hlc GF b2 ℓ a) := by
  subst h; iintro H; iexact H

theorem vecNew_externFnBodySound {hlc : HasLC} {st : Stuckness}
    {GF : BundledGFunctors} [instBase : LLBC.Iris.LLBCBaseGS hlc GF]
    {lp : LinkedProg EmptyE}
    (hadt : lp.adtEnv (hlc := hlc) (GF := GF) = intVecAdtEnv)
    (hfind : lp.fnEnv "vec_new" = some vecNewExtern.fSem) :
    ExternFnBodySound st (fun _ => MagicSpecs.empty (hlc := hlc) (GF := GF)) lp vecNewExtern := by
  refine externFnBodySound_nullary (hlc := hlc) (st := st) (GF := GF)
    (MSpecs := fun _ => MagicSpecs.empty) (ef := vecNewExtern) (fLean := vecNewFn) hfind (hbody := ?_)
  intro instGS γt E hsub i hi_fn hi_fd hi_pls hi_ll hi_hvs hi_shr calleeEnv localBlocks' retBlock hlb hlu
  letI := instGS
  let instPLGS : PL.Iris.PLGS hlc GF := instGS.toLLBCBaseGS.toPLGS
  let instInv : _root_.Iris.InvGS_gen hlc GF := instGS.toLLBCBaseGS.toPLGS.invGS
  letI : HasMagicSpecs GF EmptyE := { mspecs := @MagicSpecs.empty hlc GF instBase.toPLGS.invGS EmptyE }
  have hpl_eq : instPLGS = instBase.toPLGS := rfl
  have hinv_eq : instInv = instBase.toPLGS.invGS := rfl
  rcases localBlocks' with _ | _ <;> try cases hlb
  have hret : calleeEnv "ret" = some retBlock := by
    simpa [vecNewExtern, ExternFun.ofFnLean, vecNewPLDecl, PL.lookupVarBlock] using hlu "ret"
  iintro _ _ Hwp Hret_sz Hret_sl _
  ihave Hret_pl :
      ((retBlock ↦sz 3) ∗ (⟨retBlock, 0⟩ ↦slice [.bot, .bot, .bot])) $$ [Hret_sz Hret_sl]
  · rw [hpl_eq, show vecNewExtern.plDecl.retSz = 3 from rfl]
    dsimp only [List.replicate]
    iframe Hret_sz Hret_sl
  icases Hret_pl with ⟨Hret_sz, Hret_sl⟩
  dsimp only [vecNewExtern, ExternFun.ofFnLean]
  rw [show vecNewPLDecl.retSz = 3 from rfl]
  iapply LLBC.Iris.lwp_of_wp
  iapply _root_.Iris.wp_fupd
  iapply (wp_vecNew_pl_body hret) $$ Hret_sz Hret_sl [Hwp]
  iapply _root_.Iris.BI.later_intro
  let v_ret : LLBC.Val :=
    .adt intVecSpec (LLBC.toModelVal (.list .int) []) (LLBC.toModelVal (.list .nat) [])
      [vecStackCell0 [], vecStackCell1 [], .lit (.int 0)]
  ihave Hown_ret : LLBC.Iris.ownVal γt v_ret [.lit (.int 0), .lit (.int 0), .lit (.int 0)] $$ []
  · ihave Hown_nil : LLBC.Iris.ownVal γt
        (.adt intVecSpec (LLBC.toModelVal (.list .int) []) (LLBC.toModelVal (.list .nat) [])
          [vecStackCell0 [], vecStackCell1 [], .lit (.int (([] : List Int).length : Int))])
        [vecStackCell0 [], vecStackCell1 [], .lit (.int (([] : List Int).length : Int))] $$ []
    · iapply (ownVal_intVec_intro hadt (γt := γt) (xs := []) (ptrs := []) rfl)
      iapply (vecHeap_nil 1)
    irevert Hown_nil
    dsimp only [vecStackCell0, vecStackCell1, List.length]
    rw [show ((0 : Nat) : Int) = 0 from rfl]
    iintro Hown_nil
    dsimp only [v_ret, vecStackCell0, vecStackCell1, List.length]
    iexact Hown_nil
  imodintro
  have hnomut : i.fd.hasMutSignature = Bool.false := by rw [hi_fd]; rfl
  have hregs : i.fd.regions = [] := by rw [hi_fd]; rfl
  have hret_ty : i.fd.retTy = LLBCSharp.Ty.adt intVecSpec := by rw [hi_fd]; rfl
  iapply (extern_post_plain v_ret (.adt "IntVec" (LLBC.toModelVal (.list .int) []))
    hnomut (by rw [hret_ty]; rfl) rfl rfl (by rw [hret_ty]; rfl)
    (by rw [hret_ty]; exact TyMatchesLLBC.plain rfl (.adt (LLBC.toModelVal_hasTy _ _) rfl))
    (by rw [hret_ty]; rfl)) $$ Hown_ret [Hwp]
  · irevert Hwp
    dsimp only [vecNewFn]
    try erw [cast_eq]
    erw [wpWith_ret]
    have hwrap_nil :
        LLBCSharp.wrapReturnData (E := EmptyE) vecNewSig.toSymbolicStub ([] : List Int) =
          (.adt "IntVec" (LLBC.toModelVal (.list .int) []), ([] : List (LLBCSharp.BackClosure EmptyE))) := by
      unfold LLBCSharp.wrapReturnData; split
      · rename_i hpos; cases hpos
      · dsimp only [LLBCSharp.toDataVal]; erw [cast_eq]; rfl
    rw [hwrap_nil]; iintro Hwp; iapply (fupd_inv_cast _ _ hinv_eq.symm) $$ Hwp
  · rw [hregs]; exact BI.BigSepL.bigSepL_nil_intro

theorem wp_vecLen_pl_body {hlc : HasLC} {st : Stuckness} {E : CoPset}
    {GF : BundledGFunctors} [PL.Iris.PLGS hlc GF]
    {calleeEnv : PL.Iris.VarEnv} {b_v retBlock : PL.BlockId} {a : PL.Addr}
    {q : Qp} {len_xs : Nat}
    {Φ : PL.Iris.RtVal → IProp GF}
    (hv : calleeEnv "v" = some b_v)
    (hret : calleeEnv "ret" = some retBlock) :
    ⊢@{IProp GF}
      (retBlock ↦sz 1) -∗
      (⟨retBlock, 0⟩ ↦slice [.bot]) -∗
      PL.Iris.ownBlocks [(b_v, [.ptr a])] -∗
      (a.shift 2 ↦cell{.own q} .lit (.int (len_xs : Int))) -∗
      ((a.shift 2 ↦cell{.own q} .lit (.int (len_xs : Int))) -∗
        ▷ Φ (.val [.lit (.int (len_xs : Int))])) -∗
      WP (PL.Iris.Expr.callWrap [b_v] retBlock 1
          (PL.Iris.toRuntimeStmt calleeEnv vecLenPLDecl.body)) @ st ; E {{ Φ }} := by
  simp only [PL.Iris.ownBlocks_cons, PL.Iris.ownBlocks_nil, List.length]
  iintro Hret_sz Hret_sl ⟨Hbv_sz, Hbv_sl, _⟩ Ha2 HΦ
  dsimp only [vecLenPLDecl, PL.Iris.toRuntimeStmt, PL.Iris.toRuntimeRval,
    PL.Iris.toRuntimeOperand, PL.Iris.toRuntimePlace]
  rw [hv, hret]; dsimp only
  pl_steps
  iapply HΦ $$ Ha2

private theorem vecLenBack_concreteAbsInterpG {hlc : HasLC} {E : CoPset}
    {GF : BundledGFunctors} [LLBC.Iris.LLBCGS hlc GF] [HasMagicSpecs GF EmptyE]
    {γt : LLBC.ThreadId} {ℓ_pl : LLBC.Loan} {F : ShrFrac} {args : List Int} {ptrs : List PL.BlockId} :
    ⊢@{IProp GF}
      rawShrTok γt ℓ_pl F (.adtShr intVecSpec (LLBC.toModelVal (.list .int) args) (LLBC.toModelVal (.list .nat) ptrs)) -∗
      ConcreteAbsInterpG (Eff := EmptyE) γt E
        [] [] []
        [(ℓ_pl, F, .adtShr intVecSpec (LLBC.toModelVal (.list .int) args) (LLBC.toModelVal (.list .nat) ptrs))]
        unitBackITree Bool.true := by
  iintro Hshr_back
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

theorem vecLen_externFnBodySound {hlc : HasLC} {st : Stuckness}
    {GF : BundledGFunctors} [instBase : LLBC.Iris.LLBCBaseGS hlc GF]
    {lp : LinkedProg EmptyE}
    (hadt : lp.adtEnv (hlc := hlc) (GF := GF) = intVecAdtEnv)
    (hfind : lp.fnEnv "vec_len" = some vecLenExtern.fSem) :
    ExternFnBodySound st (fun _ => MagicSpecs.empty (hlc := hlc) (GF := GF)) lp vecLenExtern := by
  refine externFnBodySound_unary_shr (hlc := hlc) (st := st) (GF := GF)
    (MSpecs := fun _ => MagicSpecs.empty) (ef := vecLenExtern) (fLean := vecLenFn) hfind (hbody := ?_)
  intro instGS γt E hsub i hi_fn hi_fd args ℓ_pl F_in q v_in a
    hi_pls hi_ll hi_hvs hi_shr hp_in hsz_in calleeEnv b_v localBlocks' retBlock hlb hlu
  letI := instGS
  let instPLGS : PL.Iris.PLGS hlc GF := instGS.toLLBCBaseGS.toPLGS
  let instInv : _root_.Iris.InvGS_gen hlc GF := instGS.toLLBCBaseGS.toPLGS.invGS
  letI : HasMagicSpecs GF EmptyE := { mspecs := @MagicSpecs.empty hlc GF instBase.toPLGS.invGS EmptyE }
  have hpl_eq : instPLGS = instBase.toPLGS := rfl
  have hinv_eq : instInv = instBase.toPLGS.invGS := rfl
  change List Int at args
  rcases localBlocks' with _ | _ <;> try cases hlb
  have hv : calleeEnv "v" = some b_v := by
    simpa [vecLenExtern, ExternFun.ofFnLean, vecLenPLDecl, PL.lookupVarBlock] using hlu "v"
  have hret : calleeEnv "ret" = some retBlock := by
    simpa [vecLenExtern, ExternFun.ofFnLean, vecLenPLDecl, PL.lookupVarBlock] using hlu "ret"
  have hbase_eq : instGS.toLLBCBaseGS.toLLBCBaseGpreS = instBase.toLLBCBaseGpreS := rfl
  iintro _ _ #Haddr Hshr_cells Hrem Hwp Hret_sz Hret_sl Hbv_sz Hbv_sl _
  ihave #Haddr : (@LLBC.Iris.loanAddrTok hlc GF
      (inferInstance : LLBC.Iris.LLBCGS hlc GF).toLLBCBaseGS.toLLBCBaseGpreS ℓ_pl a) $$ []
  · iapply (addr_base_cast instBase.toLLBCBaseGpreS _ hbase_eq.symm) $$ Haddr
  ihave Hpl :
      ((retBlock ↦sz 1) ∗ (⟨retBlock, 0⟩ ↦slice [.bot]) ∗
       PL.Iris.ownBlocks [(b_v, [.ptr a])]) $$ [Hret_sz Hret_sl Hbv_sz Hbv_sl]
  · rw [hpl_eq, show vecLenExtern.plDecl.retSz = 1 from rfl]
    dsimp only [List.replicate]
    simp only [PL.Iris.ownBlocks_cons, PL.Iris.ownBlocks_nil, List.length_singleton]
    iframe Hret_sz Hret_sl Hbv_sz Hbv_sl
  icases Hpl with ⟨Hret_sz, Hret_sl, Hown⟩
  icases (shrValCells_intVec_elim (hlc := hlc) (GF := GF) hadt hp_in) $$ Hshr_cells
    with ⟨%ptrs, ⟨%hv_in_eq, %hsp⟩, Ha_sl, Hheap⟩
  subst hv_in_eq
  icases (pointsToSlice_triple_elim a (.own q) (vecStackCell0 ptrs) (vecStackCell1 ptrs)
    (.lit (.int (args.length : Int)))) $$ Ha_sl with ⟨Ha0, Ha1, Ha2⟩
  dsimp only [vecLenExtern, ExternFun.ofFnLean]
  rw [show vecLenPLDecl.retSz = 1 from rfl]
  iapply LLBC.Iris.lwp_of_wp
  iapply _root_.Iris.wp_fupd
  iapply (wp_vecLen_pl_body (a := a) (q := q) (len_xs := args.length) hv hret) $$ Hret_sz Hret_sl Hown Ha2
  iintro Ha2
  iapply _root_.Iris.BI.later_intro
  let u_in : LLBC.Val :=
    .adtShr intVecSpec (LLBC.toModelVal (.list .int) args) (LLBC.toModelVal (.list .nat) ptrs)
  ihave Hshr_back : rawShrTok γt ℓ_pl F_in.toShrFrac u_in $$ [Hrem Ha0 Ha1 Ha2 Hheap]
  · unfold rawShrTok; iexists a
    isplitl [Hrem Ha0 Ha1 Ha2 Hheap]
    · iapply Hrem; unfold LLBC.Iris.shrLoanTok; iexists a; iframe Haddr
      iapply (shrValCells_intVec_intro hadt hsp) $$ [Ha0 Ha1 Ha2] Hheap
      iapply pointsToSlice_triple_intro; iframe Ha0 Ha1 Ha2
    · iexact Haddr
  imodintro
  have hnomut : i.fd.hasMutSignature = Bool.false := by rw [hi_fd]; rfl
  have hregs : i.fd.regions = [0] := by rw [hi_fd]; rfl
  have hret_ty : i.fd.retTy = LLBCSharp.Ty.int := by rw [hi_fd]; rfl
  iapply (extern_post_plain (.lit (.int (args.length : Int))) (.lit (.int (args.length : Int)))
    hnomut (by rw [hret_ty]; rfl) rfl rfl (by rw [hret_ty]; rfl)
    (by rw [hret_ty]; exact TyMatchesLLBC.plain rfl (.int _))
    (by rw [hret_ty]; rfl)) $$ [] [Hwp] [Hshr_back]
  · unfold LLBC.Iris.ownVal
    dsimp only [LLBC.Iris.HasValConcretizes, LLBC.Iris.ownValCellsNoAddr]
    isplit <;> ipureintro <;> trivial
  · irevert Hwp
    dsimp only [vecLenFn]
    try erw [cast_eq]
    erw [wpWith_ret]
    have hwrap_len : ∀ r : Int, LLBCSharp.wrapReturnData (E := EmptyE) vecLenSig.toSymbolicStub r =
        (.lit (.int r), ([] : List (LLBCSharp.BackClosure EmptyE))) := by
      intro r; unfold LLBCSharp.wrapReturnData; split
      · rename_i hpos; cases hpos
      · dsimp only [LLBCSharp.toDataVal]; erw [cast_eq]; rfl
    rw [hwrap_len]; iintro Hwp; iapply (fupd_inv_cast _ _ hinv_eq.symm) $$ Hwp
  · rw [hregs, hi_fd, hi_ll, hi_shr]
    dsimp only [vecLenExtern, ExternFun.ofFnLean, vecLenSig, LLBC.FunSig.toSymbolicStub,
      List.zipWith, List.zip, List.map, LLBCSharp.IrisWP.llbcLoansAt, LLBCSharp.IrisWP.shrTokAt,
      LLBCSharp.toSymbolicTy]
    rw [BI.BigSepL.bigSepL_singleton.to_eq]
    simp only [Bool.not_false, List.flatMap, List.flatten, List.filter, List.map,
      beq_self_eq_true, LLBCSharp.IrisWP.llbcLoansAt, List.append]
    iapply (vecLenBack_concreteAbsInterpG (E := E)) $$ Hshr_back

theorem wp_vecFree_pl_body_nil {hlc : HasLC} {st : Stuckness} {E : CoPset}
    {GF : BundledGFunctors} [PL.Iris.PLGS hlc GF]
    {calleeEnv : PL.Iris.VarEnv} {b_v b_cap b_buf retBlock : PL.BlockId}
    {c₀ c₂ : PL.Cell} {Φ : PL.Iris.RtVal → IProp GF}
    (hv : calleeEnv "v" = some b_v)
    (hcap : calleeEnv "cap" = some b_cap)
    (hret : calleeEnv "ret" = some retBlock) :
    ⊢@{IProp GF}
      (retBlock ↦sz 1) -∗
      (⟨retBlock, 0⟩ ↦slice [.bot]) -∗
      PL.Iris.ownBlocks
        [(b_v, [c₀, .lit (.int 0), c₂]), (b_cap, [.bot]), (b_buf, [.bot])] -∗
      ▷ Φ (.val [.lit .unit]) -∗
      WP (PL.Iris.Expr.callWrap [b_v, b_cap, b_buf] retBlock 1
          (PL.Iris.toRuntimeStmt calleeEnv vecFreePLDecl.body)) @ st ; E {{ Φ }} := by
  simp only [PL.Iris.ownBlocks_cons, PL.Iris.ownBlocks_nil, List.length]
  iintro Hret_sz Hret_sl ⟨Hbv_sz, Hbv_sl, Hbcap_sz, Hbcap_sl, Hbbuf_sz, Hbbuf_sl, _⟩ HΦ
  icases (pointsToSlice_triple_elim ⟨b_v, 0⟩ (.own 1) c₀ (.lit (.int 0)) c₂) $$ Hbv_sl
    with ⟨Hbv0, Hbv1, Hbv2⟩
  dsimp only [vecFreePLDecl, PL.Iris.toRuntimeStmt, PL.Iris.toRuntimeRval,
    PL.Iris.toRuntimeOperand, PL.Iris.toRuntimePlace]
  rw [hv, hcap, hret]; dsimp only
  pl_steps
  ihave Hbv_sl : ⟨b_v, 0⟩ ↦slice [c₀, .lit (.int 0), c₂] $$ [Hbv0 Hbv1 Hbv2]
  · iapply pointsToSlice_triple_intro; iframe Hbv0 Hbv1 Hbv2
  pl_steps
  iexact HΦ

theorem wp_vecFree_pl_body_buf {hlc : HasLC} {st : Stuckness} {E : CoPset}
    {GF : BundledGFunctors} [PL.Iris.PLGS hlc GF]
    {calleeEnv : PL.Iris.VarEnv} {b_v b_cap b_buf retBlock bi : PL.BlockId}
    {cap : Nat} {c₂ : PL.Cell} {buf_cells : PL.PLVal}
    {Φ : PL.Iris.RtVal → IProp GF}
    (hcap_pos : 1 ≤ cap) (hlen_buf : buf_cells.length = cap)
    (hv : calleeEnv "v" = some b_v)
    (hcap : calleeEnv "cap" = some b_cap)
    (hbuf : calleeEnv "buf" = some b_buf)
    (hret : calleeEnv "ret" = some retBlock) :
    ⊢@{IProp GF}
      (retBlock ↦sz 1) -∗
      (⟨retBlock, 0⟩ ↦slice [.bot]) -∗
      PL.Iris.ownBlocks
        [(b_v, [.ptr ⟨bi, 0⟩, .lit (.int (cap : Int)), c₂]),
         (b_cap, [.bot]), (b_buf, [.bot])] -∗
      (bi ↦sz cap) -∗
      (⟨bi, 0⟩ ↦slice buf_cells) -∗
      ▷ Φ (.val [.lit .unit]) -∗
      WP (PL.Iris.Expr.callWrap [b_v, b_cap, b_buf] retBlock 1
          (PL.Iris.toRuntimeStmt calleeEnv vecFreePLDecl.body)) @ st ; E {{ Φ }} := by
  simp only [PL.Iris.ownBlocks_cons, PL.Iris.ownBlocks_nil, List.length]
  iintro Hret_sz Hret_sl ⟨Hbv_sz, Hbv_sl, Hbcap_sz, Hbcap_sl, Hbbuf_sz, Hbbuf_sl, _⟩ Hbi_sz Hbi_sl HΦ
  icases (pointsToSlice_triple_elim ⟨b_v, 0⟩ (.own 1) (.ptr ⟨bi, 0⟩) (.lit (.int (cap : Int))) c₂) $$ Hbv_sl
    with ⟨Hbv0, Hbv1, Hbv2⟩
  irevert Hbv1 Hbv2; dsimp only [PL.Addr.shift]; iintro Hbv1 Hbv2
  dsimp only [vecFreePLDecl, PL.Iris.toRuntimeStmt, PL.Iris.toRuntimeRval,
    PL.Iris.toRuntimeOperand, PL.Iris.toRuntimePlace]
  rw [hv, hcap, hbuf, hret]; dsimp only
  try dsimp only [PL.Addr.shift]; try simp only [Nat.zero_add]
  pl_steps
  try dsimp only [PL.Addr.shift]; try simp only [Nat.zero_add]
  pl_steps
  try rw [PL.Addr.shift_zero]
  pl_steps
  try dsimp only
  pl_steps
  ihave Hbv_sl : ⟨b_v, 0⟩ ↦slice [.ptr ⟨bi, 0⟩, .lit (.int (cap : Int)), c₂] $$ [Hbv0 Hbv1 Hbv2]
  · iapply pointsToSlice_triple_intro; iframe Hbv0
    irevert Hbv1 Hbv2; dsimp only [PL.Addr.shift]; iintro Hbv1 Hbv2; iframe Hbv1 Hbv2
  try dsimp only [PL.Addr.shift]
  pl_steps
  iexact HΦ

private theorem wp_vecFree_pl_dispatch {hlc : HasLC} {st : Stuckness} {E : CoPset}
    {GF : BundledGFunctors} [PL.Iris.PLGS hlc GF]
    {calleeEnv : PL.Iris.VarEnv} {b_v b_cap b_buf retBlock : PL.BlockId}
    {xs : List Int} {ptrs : List PL.BlockId}
    {Φ : PL.Iris.RtVal → IProp GF}
    (hsp : vecStackProp xs ptrs)
    (hv : calleeEnv "v" = some b_v)
    (hcap : calleeEnv "cap" = some b_cap)
    (hbuf : calleeEnv "buf" = some b_buf)
    (hret : calleeEnv "ret" = some retBlock) :
    ⊢@{IProp GF}
      (retBlock ↦sz 1) -∗
      (⟨retBlock, 0⟩ ↦slice [.bot]) -∗
      PL.Iris.ownBlocks
        [(b_v, [vecStackCell0 ptrs, vecStackCell1 ptrs, .lit (.int (xs.length : Int))]),
         (b_cap, [.bot]), (b_buf, [.bot])] -∗
      vecHeap 1 xs ptrs -∗
      ▷ Φ (.val [.lit .unit]) -∗
      WP (PL.Iris.Expr.callWrap [b_v, b_cap, b_buf] retBlock 1
          (PL.Iris.toRuntimeStmt calleeEnv vecFreePLDecl.body)) @ st ; E {{ Φ }} := by
  iintro Hret_sz Hret_sl Hown Hheap HΦ
  cases ptrs with
  | nil =>
    dsimp only [vecStackProp] at hsp
    subst hsp
    irevert Hown; dsimp only [vecStackCell0, vecStackCell1, List.length]; iintro Hown
    iapply (wp_vecFree_pl_body_nil hv hcap hret) $$ Hret_sz Hret_sl Hown HΦ
  | cons bi tl =>
    cases tl with
    | nil => cases hsp
    | cons cap tl2 =>
      cases tl2 with
      | nil =>
        dsimp only [vecStackProp] at hsp
        rcases hsp with ⟨hcap_pos, hlen_xs⟩
        irevert Hheap; unfold vecHeap
        iintro ⟨_, Hbi_sz, Hbi_elems, %spare, %hspare, Hbi_spare⟩
        have hlen_buf : (vecCells xs ++ spare).length = cap := by
          simp [hspare]; omega
        ihave Hbi_full : ⟨bi, 0⟩ ↦slice (vecCells xs ++ spare) $$ [Hbi_elems Hbi_spare]
        · iapply (PL.Iris.pointsToSlice_append ⟨bi, 0⟩ (.own 1) (vecCells xs) spare).mpr
          isplitl [Hbi_elems]; · iexact Hbi_elems
          · rw [show (({ blockId := bi, offset := 0 } : PL.Addr).shift (vecCells xs).length) =
                ⟨bi, xs.length⟩ by simp [PL.Addr.shift]]
            iexact Hbi_spare
        irevert Hown; dsimp only [vecStackCell0, vecStackCell1]; iintro Hown
        iapply (wp_vecFree_pl_body_buf hcap_pos hlen_buf hv hcap hbuf hret)
          $$ Hret_sz Hret_sl Hown Hbi_sz Hbi_full HΦ
      | cons _ _ => cases hsp

theorem vecFree_externFnBodySound {hlc : HasLC} {st : Stuckness}
    {GF : BundledGFunctors} [instBase : LLBC.Iris.LLBCBaseGS hlc GF]
    {lp : LinkedProg EmptyE}
    (hadt : lp.adtEnv (hlc := hlc) (GF := GF) = intVecAdtEnv)
    (hfind : lp.fnEnv "vec_free" = some vecFreeExtern.fSem) :
    ExternFnBodySound st (fun _ => MagicSpecs.empty (hlc := hlc) (GF := GF)) lp vecFreeExtern := by
  refine externFnBodySound_unary_plain (hlc := hlc) (st := st) (GF := GF)
    (MSpecs := fun _ => MagicSpecs.empty) (ef := vecFreeExtern) (fLean := vecFreeFn) hfind (hbody := ?_)
  intro instGS γt E hsub i hi_fn hi_fd args vs_v v_v
    hi_pls hi_ll hi_hvs hi_shr hp_v calleeEnv b_v localBlocks' retBlock hlb hlu
  letI := instGS
  let instPLGS : PL.Iris.PLGS hlc GF := instGS.toLLBCBaseGS.toPLGS
  let instInv : _root_.Iris.InvGS_gen hlc GF := instGS.toLLBCBaseGS.toPLGS.invGS
  letI : HasMagicSpecs GF EmptyE := { mspecs := @MagicSpecs.empty hlc GF instBase.toPLGS.invGS EmptyE }
  have hpl_eq : instPLGS = instBase.toPLGS := rfl
  have hinv_eq : instInv = instBase.toPLGS.invGS := rfl
  rcases localBlocks' with _ | ⟨b_cap, _ | ⟨b_buf, _ | _⟩⟩ <;> try cases hlb
  have hv : calleeEnv "v" = some b_v := by
    simpa [vecFreeExtern, ExternFun.ofFnLean, vecFreePLDecl, PL.lookupVarBlock] using hlu "v"
  have hcap : calleeEnv "cap" = some b_cap := by
    simpa [vecFreeExtern, ExternFun.ofFnLean, vecFreePLDecl, PL.lookupVarBlock] using hlu "cap"
  have hbuf : calleeEnv "buf" = some b_buf := by
    simpa [vecFreeExtern, ExternFun.ofFnLean, vecFreePLDecl, PL.lookupVarBlock] using hlu "buf"
  have hret : calleeEnv "ret" = some retBlock := by
    simpa [vecFreeExtern, ExternFun.ofFnLean, vecFreePLDecl, PL.lookupVarBlock] using hlu "ret"
  iintro _ _ Hown_v Hwp Hret_sz Hret_sl Hbv_sz Hbv_sl Hlocs
  icases (ownVal_intVec_elim (hlc := hlc) (GF := GF) hadt hp_v) $$ Hown_v
    with ⟨%ptrs, ⟨%hsp, %hvs_v⟩, Hheap⟩
  subst hvs_v
  ihave Hpl :
      ((retBlock ↦sz 1) ∗ (⟨retBlock, 0⟩ ↦slice [.bot]) ∗
       PL.Iris.ownBlocks
         [(b_v, [vecStackCell0 ptrs, vecStackCell1 ptrs, .lit (.int (args.length : Int))]),
          (b_cap, [.bot]), (b_buf, [.bot])]) $$ [Hret_sz Hret_sl Hbv_sz Hbv_sl Hlocs]
  · rw [hpl_eq, show vecFreeExtern.plDecl.retSz = 1 from rfl]
    dsimp only [vecFreeExtern, ExternFun.ofFnLean, vecFreePLDecl, List.zipWith, List.map, List.replicate]
    simp only [PL.Iris.ownBlocks_cons, PL.Iris.ownBlocks_nil, List.zip_cons_cons, List.zip_nil_left,
      List.length_singleton]
    iframe Hret_sz Hret_sl Hbv_sz Hbv_sl Hlocs
  icases Hpl with ⟨Hret_sz, Hret_sl, Hown⟩
  dsimp only [vecFreeExtern, ExternFun.ofFnLean]
  rw [show vecFreePLDecl.retSz = 1 from rfl]
  iapply LLBC.Iris.lwp_of_wp
  iapply _root_.Iris.wp_fupd
  iapply (wp_vecFree_pl_dispatch hsp hv hcap hbuf hret) $$ Hret_sz Hret_sl Hown Hheap [Hwp]
  iapply _root_.Iris.BI.later_intro
  imodintro
  have hnomut : i.fd.hasMutSignature = Bool.false := by rw [hi_fd]; rfl
  have hregs : i.fd.regions = [] := by rw [hi_fd]; rfl
  have hret_ty : i.fd.retTy = LLBCSharp.Ty.unit := by rw [hi_fd]; rfl
  iapply (extern_post_plain (.lit .unit) (.lit .unit)
    hnomut (by rw [hret_ty]; rfl) rfl rfl (by rw [hret_ty]; rfl)
    (by rw [hret_ty]; exact TyMatchesLLBC.plain rfl (.unit))
    (by rw [hret_ty]; rfl)) $$ [] [Hwp]
  · unfold LLBC.Iris.ownVal
    dsimp only [LLBC.Iris.HasValConcretizes, LLBC.Iris.ownValCellsNoAddr]
    isplit <;> ipureintro <;> trivial
  · irevert Hwp
    dsimp only [vecFreeFn]
    try erw [cast_eq]
    erw [wpWith_ret]
    have hwrap_free : LLBCSharp.wrapReturnData (E := EmptyE) vecFreeSig.toSymbolicStub () =
        (.lit .unit, ([] : List (LLBCSharp.BackClosure EmptyE))) := by
      unfold LLBCSharp.wrapReturnData; split
      · rename_i hpos; cases hpos
      · dsimp only [LLBCSharp.toDataVal]; erw [cast_eq]; rfl
    rw [hwrap_free]; iintro Hwp; iapply (fupd_inv_cast _ _ hinv_eq.symm) $$ Hwp
  · rw [hregs]; exact BI.BigSepL.bigSepL_nil_intro

theorem wp_vecPop_pl_body_nil {hlc : HasLC} {st : Stuckness} {E : CoPset}
    {GF : BundledGFunctors} [PL.Iris.PLGS hlc GF]
    {calleeEnv : PL.Iris.VarEnv}
    {b_v b_len b_newLen b_buf b_elemPtr b_val retBlock : PL.BlockId} {a : PL.Addr}
    {c₀ c₁ : PL.Cell} {Φ : PL.Iris.RtVal → IProp GF}
    (hv : calleeEnv "v" = some b_v)
    (hlen : calleeEnv "len" = some b_len)
    (hnl : calleeEnv "new_len" = some b_newLen)
    (hbuf : calleeEnv "buf" = some b_buf)
    (helem : calleeEnv "elem_ptr" = some b_elemPtr)
    (hval : calleeEnv "val" = some b_val)
    (hret : calleeEnv "ret" = some retBlock) :
    ⊢@{IProp GF}
      (retBlock ↦sz 2) -∗
      (⟨retBlock, 0⟩ ↦slice [.bot, .bot]) -∗
      PL.Iris.ownBlocks
        [(b_v, [.ptr a]), (b_len, [.bot]), (b_newLen, [.bot]),
         (b_buf, [.bot]), (b_elemPtr, [.bot]), (b_val, [.bot])] -∗
      (a ↦slice [c₀, c₁, .lit (.int 0)]) -∗
      ((a ↦slice [c₀, c₁, .lit (.int 0)]) -∗
        ▷ Φ (.val [.lit (.int 0), .lit .unit])) -∗
      WP (PL.Iris.Expr.callWrap [b_v, b_len, b_newLen, b_buf, b_elemPtr, b_val] retBlock 2
          (PL.Iris.toRuntimeStmt calleeEnv vecPopPLDecl.body)) @ st ; E {{ Φ }} := by
  simp only [PL.Iris.ownBlocks_cons, PL.Iris.ownBlocks_nil, List.length]
  iintro Hret_sz Hret_sl
    ⟨Hbv_sz, Hbv_sl, Hblen_sz, Hblen_sl, Hbnl_sz, Hbnl_sl,
     Hbbuf_sz, Hbbuf_sl, Hbelem_sz, Hbelem_sl, Hbval_sz, Hbval_sl, _⟩ Ha_sl HΦ
  icases (pointsToSlice_triple_elim a (.own 1) c₀ c₁ (.lit (.int 0))) $$ Ha_sl with ⟨Ha0, Ha1, Ha2⟩
  dsimp only [vecPopPLDecl, PL.Iris.toRuntimeStmt, PL.Iris.toRuntimeRval,
    PL.Iris.toRuntimeOperand, PL.Iris.toRuntimePlace, PL.Operand.sumPad, PL.Operand.sizeof,
    PL.Cell.false, PL.Cell.true]
  rw [hv, hlen, hnl, hbuf, helem, hval, hret]; dsimp only
  try simp only [Nat.max_self, Nat.sub_self, List.replicate]
  pl_steps
  try simp only [List.cons_append, List.nil_append]
  ihave Ha_back : a ↦slice [c₀, c₁, .lit (.int 0)] $$ [Ha0 Ha1 Ha2]
  · iapply pointsToSlice_triple_intro; iframe Ha0 Ha1 Ha2
  iapply HΦ $$ Ha_back

theorem wp_vecPop_pl_body_cons {hlc : HasLC} {st : Stuckness} {E : CoPset}
    {GF : BundledGFunctors} [PL.Iris.PLGS hlc GF]
    {calleeEnv : PL.Iris.VarEnv}
    {b_v b_len b_newLen b_buf b_elemPtr b_val retBlock bi : PL.BlockId}
    {a : PL.Addr} {c₁ : PL.Cell} {new_len : Nat} {val_last : Int}
    {Φ : PL.Iris.RtVal → IProp GF}
    (hv : calleeEnv "v" = some b_v) (hlen : calleeEnv "len" = some b_len)
    (hnl : calleeEnv "new_len" = some b_newLen) (hbuf : calleeEnv "buf" = some b_buf)
    (helem : calleeEnv "elem_ptr" = some b_elemPtr) (hval : calleeEnv "val" = some b_val)
    (hret : calleeEnv "ret" = some retBlock) :
    ⊢@{IProp GF}
      (retBlock ↦sz 2) -∗ (⟨retBlock, 0⟩ ↦slice [.bot, .bot]) -∗
      PL.Iris.ownBlocks
        [(b_v, [.ptr a]), (b_len, [.bot]), (b_newLen, [.bot]),
         (b_buf, [.bot]), (b_elemPtr, [.bot]), (b_val, [.bot])] -∗
      (a ↦slice [.ptr ⟨bi, 0⟩, c₁, .lit (.int ((new_len + 1 : Nat) : Int))]) -∗
      (⟨bi, new_len⟩ ↦cell .lit (.int val_last)) -∗
      ((a ↦slice [.ptr ⟨bi, 0⟩, c₁, .lit (.int (new_len : Int))]) -∗
        (⟨bi, new_len⟩ ↦cell .lit (.int val_last)) -∗
        ▷ Φ (.val [.lit (.int 1), .lit (.int val_last)])) -∗
      WP (PL.Iris.Expr.callWrap [b_v, b_len, b_newLen, b_buf, b_elemPtr, b_val] retBlock 2
          (PL.Iris.toRuntimeStmt calleeEnv vecPopPLDecl.body)) @ st ; E {{ Φ }} := by
  simp only [PL.Iris.ownBlocks_cons, PL.Iris.ownBlocks_nil, List.length]
  iintro Hret_sz Hret_sl
    ⟨Hbv_sz, Hbv_sl, Hblen_sz, Hblen_sl, Hbnl_sz, Hbnl_sl,
     Hbbuf_sz, Hbbuf_sl, Hbelem_sz, Hbelem_sl, Hbval_sz, Hbval_sl, _⟩ Ha_sl Hcell HΦ
  icases (pointsToSlice_triple_elim a (.own 1) (.ptr ⟨bi, 0⟩) c₁
    (.lit (.int ((new_len + 1 : Nat) : Int)))) $$ Ha_sl with ⟨Ha0, Ha1, Ha2⟩
  dsimp only [vecPopPLDecl, PL.Iris.toRuntimeStmt, PL.Iris.toRuntimeRval,
    PL.Iris.toRuntimeOperand, PL.Iris.toRuntimePlace, PL.Operand.sumPad, PL.Operand.sizeof,
    PL.Cell.false, PL.Cell.true]
  rw [hv, hlen, hnl, hbuf, helem, hval, hret]; dsimp only
  try simp only [Nat.max_self, Nat.sub_self, List.replicate]
  pl_steps
  try rw [PL.Addr.shift_zero]
  pl_steps
  try dsimp only [PL.Iris.evalBinOp]
  rw [show ((new_len + 1 : Nat) : Int) - 1 = (new_len : Int) from by omega]
  pl_steps
  rw [show (⟨bi, 0⟩ : PL.Addr).shift ((new_len : Int).toNat) = ⟨bi, new_len⟩ by simp [PL.Addr.shift]]
  pl_steps
  try simp only [List.cons_append, List.nil_append]
  ihave Ha_back : a ↦slice [.ptr ⟨bi, 0⟩, c₁, .lit (.int (new_len : Int))] $$ [Ha0 Ha1 Ha2]
  · iapply pointsToSlice_triple_intro; iframe Ha0 Ha1 Ha2
  iapply HΦ $$ Ha_back Hcell

private theorem vecPopBack_concreteAbsInterpG {hlc : HasLC} {E : CoPset}
    {GF : BundledGFunctors} [LLBC.Iris.LLBCGS hlc GF]
    [HasMagicSpecs GF EmptyE]
    (hadt : LLBC.Iris.LLBCGS.adtEnv (hlc := hlc) (GF := GF) = intVecAdtEnv)
    {γt : LLBC.ThreadId} {ℓ_pl : LLBC.Loan} (xs_out : List Int) (ptrs_out : List PL.BlockId)
    (hsp : vecStackProp xs_out ptrs_out) {a : PL.Addr} :
    ⊢@{IProp GF}
      (ℓ_pl ↦addr a) -∗
      (a ↦slice [vecStackCell0 ptrs_out, vecStackCell1 ptrs_out, .lit (.int (xs_out.length : Int))]) -∗
      vecHeap 1 xs_out ptrs_out -∗
      ConcreteAbsInterpG (Eff := EmptyE) γt E
        [] [(ℓ_pl, LLBCSharp.Ty.adt intVecSpec)] [] []
        (LLBCSharp.wrapBackClosure [] [LLBCSharp.DataTy.adt "IntVec" (.list .int)] (fun _ => .ret xs_out))
        Bool.true := by
  let b_back : LLBCSharp.BackClosure EmptyE :=
    LLBCSharp.wrapBackClosure [] [LLBCSharp.DataTy.adt "IntVec" (.list .int)] (fun _ => .ret xs_out)
  iintro #Haddr Ha_sl Hheap
  dsimp only [ConcreteAbsInterpG]
  isplit
  · iintro _ Hraw; imodintro; iexact Hraw
  iintro %loanHVs %Φ_panic %Ψ %hlen_l Hwp _ _
  have hnil : loanHVs = [] := List.eq_nil_of_length_eq_zero hlen_l
  subst hnil
  have hb_eq : b_back [] = ITree.ret [.adt "IntVec" (LLBC.toModelVal (.list .int) xs_out)] := by
    dsimp only [b_back]
    change LLBCSharp.wrapBackClosure [] [LLBCSharp.DataTy.adt "IntVec" (.list .int)]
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
  iexists [.adt "IntVec" (LLBC.toModelVal (.list .int) xs_out)]
  isplitl []; · ipureintro; rfl
  iframe HΨ
  rw [absMutBorrowOutputs.eq_def]
  dsimp only
  isplitl [Ha_sl Hheap]
  · let v_out : LLBC.Val :=
      .adt intVecSpec (LLBC.toModelVal (.list .int) xs_out)
        (LLBC.toModelVal (.list .nat) ptrs_out)
        [vecStackCell0 ptrs_out, vecStackCell1 ptrs_out, .lit (.int (xs_out.length : Int))]
    isplitl [Ha_sl Hheap]
    · iexists v_out
      isplitl [Ha_sl Hheap]
      · dsimp only [id, LLBC.Iris.mutLoanTok]
        iexists a
        iframe Haddr
        iapply (ownValCells_intVec_intro hadt hsp) $$ Ha_sl Hheap
      · ipureintro; exact OwnPlainValTy.adt (LLBC.toModelVal_hasTy _ _) rfl
    · rw [absMutBorrowOutputs.eq_def]
      dsimp only; ipureintro; trivial
  · unfold rawShrTokBag; ipureintro; trivial

private theorem vecPop_wrapReturnData (v : Unit ⊕ Int) (xs_out : List Int) :
    LLBCSharp.wrapReturnData (E := EmptyE) vecPopSig.toSymbolicStub (v, fun _ => .ret xs_out) =
      (match v with
        | .inl () => LLBCSharp.DataVal.inl (.lit .unit)
        | .inr h => LLBCSharp.DataVal.inr (.lit (.int h)),
        [@LLBCSharp.wrapBackClosure EmptyE [] [LLBCSharp.DataTy.adt "IntVec" (.list .int)] (fun _ => .ret xs_out)]) := by
  unfold LLBCSharp.wrapReturnData
  split
  · rcases v with ⟨⟩ | h <;> (dsimp only [LLBCSharp.toDataVal]; erw [cast_eq]; rfl)
  · rename_i hneg; exact False.elim (hneg rfl)

private theorem vecPop_externFnBodySound_nil {hlc : HasLC} {st : Stuckness} {E : CoPset}
    {GF : BundledGFunctors} [LLBC.Iris.LLBCGS hlc GF] [HasMagicSpecs GF EmptyE]
    {lp : LinkedProg EmptyE}
    (hadt : LLBC.Iris.LLBCGS.adtEnv (hlc := hlc) (GF := GF) = intVecAdtEnv)
    {γt : LLBC.ThreadId}
    {i : FunSpecIdx (hlc := hlc) (GF := GF) (Eff := EmptyE) lp.toSymbolicProg}
    (hfd : i.fd = vecPopSig.toSymbolicStub)
    {ℓ_pl : LLBC.Loan} {v_in_llbc : LLBC.Val} {a : PL.Addr}
    {ptrs : List PL.BlockId}
    (hsp : vecStackProp [] ptrs)
    (hv_eq : i.arg_llbcs = [.borrowMut ℓ_pl v_in_llbc])
    (hshr_nil : i.shrArgs = [])
    {calleeEnv : PL.Iris.VarEnv}
    {b_v b_len b_newLen b_buf b_elemPtr b_val retBlock : PL.BlockId}
    (hv : calleeEnv "v" = some b_v) (hlen : calleeEnv "len" = some b_len)
    (hnl : calleeEnv "new_len" = some b_newLen) (hbuf : calleeEnv "buf" = some b_buf)
    (helem : calleeEnv "elem_ptr" = some b_elemPtr) (hval : calleeEnv "val" = some b_val)
    (hret : calleeEnv "ret" = some retBlock) :
    ⊢@{IProp GF}
      (ℓ_pl ↦addr a) -∗
      (retBlock ↦sz 2) -∗ (⟨retBlock, 0⟩ ↦slice [.bot, .bot]) -∗
      PL.Iris.ownBlocks
        [(b_v, [.ptr a]), (b_len, [.bot]), (b_newLen, [.bot]),
         (b_buf, [.bot]), (b_elemPtr, [.bot]), (b_val, [.bot])] -∗
      (a ↦slice [vecStackCell0 ptrs, vecStackCell1 ptrs, .lit (.int (([] : List Int).length : Int))]) -∗
      vecHeap 1 [] ptrs -∗
      (|={E}=> i.Ψ_itree (.inl (.lit .unit),
        [@LLBCSharp.wrapBackClosure EmptyE [] [LLBCSharp.DataTy.adt "IntVec" (.list .int)] (fun _ => .ret [])])) -∗
      WP (PL.Iris.Expr.callWrap [b_v, b_len, b_newLen, b_buf, b_elemPtr, b_val] retBlock 2
          (PL.Iris.toRuntimeStmt calleeEnv vecPopPLDecl.body)) @ st ; E {{ funSpecPost γt E i }} := by
  iintro #Haddr Hret_sz Hret_sl Hown Ha_sl Hheap Hwp
  irevert Ha_sl; dsimp only [List.length]; iintro Ha_sl
  iapply _root_.Iris.wp_fupd
  iapply (wp_vecPop_pl_body_nil hv hlen hnl hbuf helem hval hret) $$ Hret_sz Hret_sl Hown Ha_sl
  iintro Ha_sl
  iapply _root_.Iris.BI.later_intro
  iapply (extern_post_mut_0 (ρ := 0) ((LLBC.Val.lit .unit).left .int) (LLBCSharp.DataVal.inl (.lit .unit))
    (LLBCSharp.wrapBackClosure [] [LLBCSharp.DataTy.adt "IntVec" (.list .int)] (fun _ => .ret []))
    (by simp [hfd, vecPopSig, LLBC.FunSig.toSymbolicStub])
    (by simp [hfd, vecPopSig, LLBC.FunSig.toSymbolicStub, LLBCSharp.FunDecl.hasMutSignature,
      LLBCSharp.Ty.hasMutBorrows, LLBCSharp.toSymbolicTy])
    (by simp [hfd, vecPopSig, LLBC.FunSig.toSymbolicStub, LLBCSharp.toSymbolicTy, LLBCSharp.Ty.sizeof]; try decide)
    rfl rfl
    (by simp [hfd, vecPopSig, LLBC.FunSig.toSymbolicStub, LLBCSharp.toSymbolicTy,
      LLBC.Val.sizeof, LLBCSharp.Ty.sizeof]; try decide)
    (by simp only [hfd, vecPopSig, LLBC.FunSig.toSymbolicStub, LLBCSharp.toSymbolicTy]
        exact TyMatchesLLBC.plain rfl (.left (.unit) rfl))
    (by simp [hfd, vecPopSig, LLBC.FunSig.toSymbolicStub, LLBCSharp.toSymbolicTy]; rfl)) $$ [] Hwp [Ha_sl Hheap]
  · unfold LLBC.Iris.ownVal
    dsimp only [LLBC.Iris.HasValConcretizes, LLBC.Iris.ownValCellsNoAddr]
    isplit
    · iexists [.lit .unit], []; isplitl []; · ipureintro; exact ⟨rfl, rfl⟩
      · ipureintro; rfl
    · ipureintro; trivial
  · rw [hfd, hv_eq, hshr_nil]
    dsimp only [vecPopSig, LLBC.FunSig.toSymbolicStub, LLBCSharp.toSymbolicTy,
      LLBCSharp.IrisWP.llbcLoansAt, LLBCSharp.IrisWP.shrTokAt,
      List.map, List.zip_cons_cons, List.zip_nil_left, List.flatMap, List.flatten, List.filter, List.append]
    simp only [beq_self_eq_true, ↓reduceIte, Bool.not_false]
    rw [show ([(ℓ_pl, LLBCSharp.Ty.adt intVecSpec)].append ([] : List (LLBC.Loan × LLBCSharp.Ty))) =
      [(ℓ_pl, LLBCSharp.Ty.adt intVecSpec)] from rfl]
    ihave Ha_sl' : (a ↦slice [vecStackCell0 ptrs, vecStackCell1 ptrs, .lit (.int (([] : List Int).length : Int))]) $$ [Ha_sl]
    · dsimp only [List.length]; iexact Ha_sl
    iapply (vecPopBack_concreteAbsInterpG hadt (xs_out := []) (ptrs_out := ptrs) hsp) $$ Haddr Ha_sl' Hheap

private theorem list_dropLast_append_getLast : ∀ (xs : List Int) (h : xs ≠ []),
    xs.dropLast ++ [xs.getLast h] = xs
  | [], h => absurd rfl h
  | [_], _ => rfl
  | _ :: y :: zs, _ => by
    have ih := list_dropLast_append_getLast (y :: zs) (by simp)
    simpa [List.dropLast, List.getLast] using ih

private theorem vecPop_externFnBodySound_cons {hlc : HasLC} {st : Stuckness} {E : CoPset}
    {GF : BundledGFunctors} [LLBC.Iris.LLBCGS hlc GF] [HasMagicSpecs GF EmptyE]
    {lp : LinkedProg EmptyE}
    (hadt : LLBC.Iris.LLBCGS.adtEnv (hlc := hlc) (GF := GF) = intVecAdtEnv)
    {γt : LLBC.ThreadId}
    {i : FunSpecIdx (hlc := hlc) (GF := GF) (Eff := EmptyE) lp.toSymbolicProg}
    (hfd : i.fd = vecPopSig.toSymbolicStub)
    {ℓ_pl : LLBC.Loan} {v_in_llbc : LLBC.Val} {a : PL.Addr}
    {xs : List Int} (hne : xs ≠ []) {ptrs : List PL.BlockId}
    (hsp : vecStackProp xs ptrs)
    (hv_eq : i.arg_llbcs = [.borrowMut ℓ_pl v_in_llbc])
    (hshr_nil : i.shrArgs = [])
    {calleeEnv : PL.Iris.VarEnv}
    {b_v b_len b_newLen b_buf b_elemPtr b_val retBlock : PL.BlockId}
    (hv : calleeEnv "v" = some b_v) (hlen : calleeEnv "len" = some b_len)
    (hnl : calleeEnv "new_len" = some b_newLen) (hbuf : calleeEnv "buf" = some b_buf)
    (helem : calleeEnv "elem_ptr" = some b_elemPtr) (hval : calleeEnv "val" = some b_val)
    (hret : calleeEnv "ret" = some retBlock) :
    ⊢@{IProp GF}
      (ℓ_pl ↦addr a) -∗
      (retBlock ↦sz 2) -∗ (⟨retBlock, 0⟩ ↦slice [.bot, .bot]) -∗
      PL.Iris.ownBlocks
        [(b_v, [.ptr a]), (b_len, [.bot]), (b_newLen, [.bot]),
         (b_buf, [.bot]), (b_elemPtr, [.bot]), (b_val, [.bot])] -∗
      (a ↦slice [vecStackCell0 ptrs, vecStackCell1 ptrs, .lit (.int (xs.length : Int))]) -∗
      vecHeap 1 xs ptrs -∗
      (|={E}=> i.Ψ_itree (.inr (.lit (.int (xs.getLast hne))),
        [@LLBCSharp.wrapBackClosure EmptyE [] [LLBCSharp.DataTy.adt "IntVec" (.list .int)] (fun _ => .ret xs.dropLast)])) -∗
      WP (PL.Iris.Expr.callWrap [b_v, b_len, b_newLen, b_buf, b_elemPtr, b_val] retBlock 2
          (PL.Iris.toRuntimeStmt calleeEnv vecPopPLDecl.body)) @ st ; E {{ funSpecPost γt E i }} := by
  iintro #Haddr Hret_sz Hret_sl Hown Ha_sl Hheap Hwp
  rcases ptrs with _ | ⟨bi, _ | ⟨cap, _ | _⟩⟩
  · dsimp only [vecStackProp] at hsp; exact False.elim (hne hsp)
  · cases hsp
  · dsimp only [vecStackProp] at hsp
    rcases hsp with ⟨hcap_pos, hlen_le⟩
    have hsplit : xs.dropLast ++ [xs.getLast hne] = xs := list_dropLast_append_getLast xs hne
    have hlen_eq : xs.length = xs.dropLast.length + 1 := by rw [← hsplit]; simp
    irevert Hheap; unfold vecHeap
    iintro ⟨_, Hbi_sz, Hbi_elems, %spare, %hspare, Hbi_spare⟩
    have hcells_eq : vecCells xs =
        vecCells xs.dropLast ++ [.lit (.int (xs.getLast hne))] := by
      calc vecCells xs
          = vecCells (xs.dropLast ++ [xs.getLast hne]) :=
            congrArg vecCells hsplit.symm
        _ = vecCells xs.dropLast ++ [.lit (.int (xs.getLast hne))] := by
            simp [vecCells]
    irevert Hbi_elems; rw [hcells_eq]; iintro Hbi_elems
    icases (PL.Iris.pointsToSlice_append ⟨bi, 0⟩ (.own 1)
      (vecCells xs.dropLast) [.lit (.int (xs.getLast hne))]).mp $$ Hbi_elems
      with ⟨Hbi_prefix, Hcell_sl⟩
    ihave Hcell : ⟨bi, xs.dropLast.length⟩ ↦cell .lit (.int (xs.getLast hne)) $$ [Hcell_sl]
    · irevert Hcell_sl
      rw [show (({ blockId := bi, offset := 0 } : PL.Addr).shift (vecCells xs.dropLast).length) =
            ⟨bi, xs.dropLast.length⟩ by simp [PL.Addr.shift]]
      iintro Hcell_sl
      iapply (PL.Iris.pointsToSlice_singleton ⟨bi, xs.dropLast.length⟩ (.own 1) _).mp $$ Hcell_sl
    irevert Ha_sl; dsimp only [vecStackCell0, vecStackCell1]; rw [hlen_eq]; iintro Ha_sl
    iapply _root_.Iris.wp_fupd
    iapply (wp_vecPop_pl_body_cons hv hlen hnl hbuf helem hval hret) $$ Hret_sz Hret_sl Hown Ha_sl Hcell
    iintro Ha_sl Hcell
    iapply _root_.Iris.BI.later_intro
    ihave Hspare' : ∃ spare', ⌜spare'.length = cap - xs.dropLast.length⌝ ∗ (⟨bi, xs.dropLast.length⟩ ↦slice spare')
        $$ [Hcell Hbi_spare]
    · iexists (.lit (.int (xs.getLast hne)) :: spare)
      isplitl []; · ipureintro; rw [List.length_cons, hspare, hlen_eq]; have h1 : xs.dropLast.length + 1 ≤ cap := hlen_eq ▸ hlen_le; rw [← Nat.sub_sub, Nat.sub_add_cancel (Nat.le_sub_of_add_le (by omega))]
      · rw [PL.Iris.pointsToSlice_cons]
        isplitl [Hcell]; · iexact Hcell
        · dsimp only [PL.Addr.shift]; rw [← hlen_eq]; iexact Hbi_spare
    have hsp_out : vecStackProp xs.dropLast [bi, cap] := ⟨hcap_pos, by omega⟩
    ihave Hheap' : vecHeap 1 xs.dropLast [bi, cap] $$ [Hbi_sz Hbi_prefix Hspare']
    · iapply (vecHeap_buf 1 xs.dropLast bi cap hcap_pos (by omega)) $$ Hbi_sz Hbi_prefix Hspare'
    iapply (extern_post_mut_0 (ρ := 0) ((LLBC.Val.lit (.int (xs.getLast hne))).right .unit)
      (LLBCSharp.DataVal.inr (.lit (.int (xs.getLast hne))))
      (LLBCSharp.wrapBackClosure [] [LLBCSharp.DataTy.adt "IntVec" (.list .int)] (fun _ => .ret xs.dropLast))
      (by simp [hfd, vecPopSig, LLBC.FunSig.toSymbolicStub])
      (by simp [hfd, vecPopSig, LLBC.FunSig.toSymbolicStub, LLBCSharp.FunDecl.hasMutSignature,
        LLBCSharp.Ty.hasMutBorrows, LLBCSharp.toSymbolicTy])
      (by simp [hfd, vecPopSig, LLBC.FunSig.toSymbolicStub, LLBCSharp.toSymbolicTy, LLBCSharp.Ty.sizeof]; try decide)
      rfl rfl
      (by simp [hfd, vecPopSig, LLBC.FunSig.toSymbolicStub, LLBCSharp.toSymbolicTy,
        LLBC.Val.sizeof, LLBCSharp.Ty.sizeof]; try decide)
      (by simp only [hfd, vecPopSig, LLBC.FunSig.toSymbolicStub, LLBCSharp.toSymbolicTy]
          exact TyMatchesLLBC.plain rfl (.right (.int (xs.getLast hne)) rfl))
      (by simp [hfd, vecPopSig, LLBC.FunSig.toSymbolicStub, LLBCSharp.toSymbolicTy]; rfl)) $$ [] Hwp [Ha_sl Hheap']
    · unfold LLBC.Iris.ownVal
      dsimp only [LLBC.Iris.HasValConcretizes, LLBC.Iris.ownValCellsNoAddr]
      isplit
      · iexists [.lit (.int (xs.getLast hne))], []; isplitl []; · ipureintro; exact ⟨rfl, rfl⟩
        · ipureintro; rfl
      · ipureintro; trivial
    · rw [hfd, hv_eq, hshr_nil]
      dsimp only [vecPopSig, LLBC.FunSig.toSymbolicStub, LLBCSharp.toSymbolicTy,
        LLBCSharp.IrisWP.llbcLoansAt, LLBCSharp.IrisWP.shrTokAt,
        List.map, List.zip_cons_cons, List.zip_nil_left, List.flatMap, List.flatten, List.filter, List.append]
      simp only [beq_self_eq_true, ↓reduceIte, Bool.not_false]
      rw [show ([(ℓ_pl, LLBCSharp.Ty.adt intVecSpec)].append ([] : List (LLBC.Loan × LLBCSharp.Ty))) =
        [(ℓ_pl, LLBCSharp.Ty.adt intVecSpec)] from rfl]
      ihave Ha_sl' : (a ↦slice [vecStackCell0 [bi, cap], vecStackCell1 [bi, cap], .lit (.int (xs.dropLast.length : Int))]) $$ [Ha_sl]
      · dsimp only [vecStackCell0, vecStackCell1]; iexact Ha_sl
      iapply (vecPopBack_concreteAbsInterpG hadt xs.dropLast [bi, cap] hsp_out) $$ Haddr Ha_sl' Hheap'
  · cases hsp

theorem vecPop_externFnBodySound {hlc : HasLC} {st : Stuckness}
    {GF : BundledGFunctors} [instBase : LLBC.Iris.LLBCBaseGS hlc GF]
    {lp : LinkedProg EmptyE}
    (hadt : lp.adtEnv (hlc := hlc) (GF := GF) = intVecAdtEnv)
    (hfind : lp.fnEnv "vec_pop" = some vecPopExtern.fSem) :
    ExternFnBodySound st (fun _ => MagicSpecs.empty (hlc := hlc) (GF := GF)) lp vecPopExtern := by
  refine externFnBodySound_unary_mut (hlc := hlc) (st := st) (GF := GF)
    (MSpecs := fun _ => MagicSpecs.empty) (ef := vecPopExtern) (fLean := vecPopFn) hfind (hbody := ?_)
  intro instGS γt E hsub i hi_fn hfd args ℓ_pl v_in_llbc a
    hvs_eq hv_eq hhvs_eq hshr_nil hp_in calleeEnv b_v localBlocks' retBlock hlb hlu
  letI := instGS
  let instPLGS : PL.Iris.PLGS hlc GF := instGS.toLLBCBaseGS.toPLGS
  let instInv : _root_.Iris.InvGS_gen hlc GF := instGS.toLLBCBaseGS.toPLGS.invGS
  letI : HasMagicSpecs GF EmptyE := { mspecs := @MagicSpecs.empty hlc GF instBase.toPLGS.invGS EmptyE }
  have hpl_eq : instPLGS = instBase.toPLGS := rfl
  have hinv_eq : instInv = instBase.toPLGS.invGS := rfl
  change List Int at args
  rcases localBlocks' with _ | ⟨b_len, _ | ⟨b_newLen, _ | ⟨b_buf, _ | ⟨b_elemPtr, _ | ⟨b_val, _ | _⟩⟩⟩⟩⟩ <;> try cases hlb
  have hv : calleeEnv "v" = some b_v := by simpa [vecPopExtern, ExternFun.ofFnLean, vecPopPLDecl, PL.lookupVarBlock] using hlu "v"
  have hlen : calleeEnv "len" = some b_len := by simpa [vecPopExtern, ExternFun.ofFnLean, vecPopPLDecl, PL.lookupVarBlock] using hlu "len"
  have hnl : calleeEnv "new_len" = some b_newLen := by simpa [vecPopExtern, ExternFun.ofFnLean, vecPopPLDecl, PL.lookupVarBlock] using hlu "new_len"
  have hbuf : calleeEnv "buf" = some b_buf := by simpa [vecPopExtern, ExternFun.ofFnLean, vecPopPLDecl, PL.lookupVarBlock] using hlu "buf"
  have helem : calleeEnv "elem_ptr" = some b_elemPtr := by simpa [vecPopExtern, ExternFun.ofFnLean, vecPopPLDecl, PL.lookupVarBlock] using hlu "elem_ptr"
  have hval : calleeEnv "val" = some b_val := by simpa [vecPopExtern, ExternFun.ofFnLean, vecPopPLDecl, PL.lookupVarBlock] using hlu "val"
  have hret : calleeEnv "ret" = some retBlock := by simpa [vecPopExtern, ExternFun.ofFnLean, vecPopPLDecl, PL.lookupVarBlock] using hlu "ret"
  have hbase_eq : instGS.toLLBCBaseGS.toLLBCBaseGpreS = instBase.toLLBCBaseGpreS := rfl
  iintro _ _ #Haddr Hcells_v Hwp Hret_sz Hret_sl Hb_v_sz Hb_v_sl Hlocs
  ihave #Haddr : (@LLBC.Iris.loanAddrTok hlc GF
      (inferInstance : LLBC.Iris.LLBCGS hlc GF).toLLBCBaseGS.toLLBCBaseGpreS ℓ_pl a) $$ []
  · iapply (addr_base_cast instBase.toLLBCBaseGpreS _ hbase_eq.symm) $$ Haddr
  ihave Hpl :
      ((retBlock ↦sz 2) ∗ (⟨retBlock, 0⟩ ↦slice [.bot, .bot]) ∗
       PL.Iris.ownBlocks
         [(b_v, [.ptr a]), (b_len, [.bot]), (b_newLen, [.bot]),
          (b_buf, [.bot]), (b_elemPtr, [.bot]), (b_val, [.bot])]) $$
      [Hret_sz Hret_sl Hb_v_sz Hb_v_sl Hlocs]
  · rw [hpl_eq, show vecPopExtern.plDecl.retSz = 2 from rfl]
    dsimp only [vecPopExtern, ExternFun.ofFnLean, vecPopPLDecl, List.zipWith, List.map, List.replicate]
    simp only [PL.Iris.ownBlocks_cons, PL.Iris.ownBlocks_nil, List.zip_cons_cons, List.zip_nil_left,
      List.length_singleton]
    iframe Hret_sz Hret_sl Hb_v_sz Hb_v_sl Hlocs
  icases Hpl with ⟨Hret_sz, Hret_sl, Hown⟩
  icases (ownValCells_intVec_elim (hlc := hlc) (GF := GF) hadt hp_in) $$ Hcells_v
    with ⟨%ptrs, %hsp, Ha_sl, Hheap⟩
  dsimp only [vecPopExtern, ExternFun.ofFnLean]
  rw [show vecPopPLDecl.retSz = 2 from rfl]
  iapply LLBC.Iris.lwp_of_wp
  by_cases hnil : args = []
  · subst hnil
    irevert Hwp; dsimp only [vecPopFn]; try erw [cast_eq]
    simp only [↓reduceDIte]; erw [wpWith_ret, vecPop_wrapReturnData]; iintro Hwp
    ihave Hwp : (|={E}=> i.Ψ_itree (.inl (.lit .unit),
        [@LLBCSharp.wrapBackClosure EmptyE [] [LLBCSharp.DataTy.adt "IntVec" (.list .int)] (fun _ => .ret [])])) $$ [Hwp]
    · iapply (fupd_inv_cast _ _ hinv_eq.symm) $$ Hwp
    iapply (vecPop_externFnBodySound_nil hadt hfd hsp hv_eq hshr_nil hv hlen hnl hbuf helem hval hret)
      $$ Haddr Hret_sz Hret_sl Hown Ha_sl Hheap Hwp
  · irevert Hwp; dsimp only [vecPopFn]; try erw [cast_eq]
    simp only [hnil, ↓reduceDIte]; erw [wpWith_ret, vecPop_wrapReturnData]; iintro Hwp
    ihave Hwp : (|={E}=> i.Ψ_itree (.inr (.lit (.int (args.getLast hnil))),
        [@LLBCSharp.wrapBackClosure EmptyE [] [LLBCSharp.DataTy.adt "IntVec" (.list .int)] (fun _ => .ret args.dropLast)])) $$ [Hwp]
    · iapply (fupd_inv_cast _ _ hinv_eq.symm) $$ Hwp
    iapply (vecPop_externFnBodySound_cons hadt hfd hnil hsp hv_eq hshr_nil hv hlen hnl hbuf helem hval hret)
      $$ Haddr Hret_sz Hret_sl Hown Ha_sl Hheap Hwp

private theorem twp_vecPush_copy_loop {hlc : HasLC} {st : Stuckness} {E : CoPset}
    {GF : BundledGFunctors} [PL.Iris.PLGS hlc GF]
    {calleeEnv : PL.Iris.VarEnv}
    {b_cond b_i b_len b_buf b_srcPtr b_val b_newBuf b_dstPtr : PL.BlockId}
    {bi_src bi_dst : PL.BlockId}
    (hcond : calleeEnv "cond" = some b_cond) (hi : calleeEnv "i" = some b_i)
    (hlen : calleeEnv "len" = some b_len) (hbuf : calleeEnv "buf" = some b_buf)
    (hsrc : calleeEnv "src_ptr" = some b_srcPtr) (hval : calleeEnv "val" = some b_val)
    (hnbuf : calleeEnv "new_buf" = some b_newBuf) (hdst : calleeEnv "dst_ptr" = some b_dstPtr) :
    ∀ (xs_todo : List Int) (off len_total : Nat), len_total = off + xs_todo.length →
      ∀ (c_cond c_src c_val c_dst : PL.Cell) {Φ : PL.Iris.RtVal → IProp GF},
    ⊢@{IProp GF}
      (⟨b_cond, 0⟩ ↦cell c_cond) -∗ (⟨b_i, 0⟩ ↦cell .lit (.int (off : Int))) -∗
      (⟨b_len, 0⟩ ↦cell .lit (.int (len_total : Int))) -∗
      (⟨b_buf, 0⟩ ↦cell .ptr ⟨bi_src, 0⟩) -∗ (⟨b_srcPtr, 0⟩ ↦cell c_src) -∗
      (⟨b_val, 0⟩ ↦cell c_val) -∗ (⟨b_newBuf, 0⟩ ↦cell .ptr ⟨bi_dst, 0⟩) -∗
      (⟨b_dstPtr, 0⟩ ↦cell c_dst) -∗
      (⟨bi_src, off⟩ ↦slice vecCells xs_todo) -∗
      (⟨bi_dst, off⟩ ↦slice List.replicate xs_todo.length .bot) -∗
      (∀ c_src' c_val' c_dst',
        (⟨b_cond, 0⟩ ↦cell .lit (.int 1)) -∗ (⟨b_i, 0⟩ ↦cell .lit (.int (len_total : Int))) -∗
        (⟨b_len, 0⟩ ↦cell .lit (.int (len_total : Int))) -∗
        (⟨b_buf, 0⟩ ↦cell .ptr ⟨bi_src, 0⟩) -∗ (⟨b_srcPtr, 0⟩ ↦cell c_src') -∗
        (⟨b_val, 0⟩ ↦cell c_val') -∗ (⟨b_newBuf, 0⟩ ↦cell .ptr ⟨bi_dst, 0⟩) -∗
        (⟨b_dstPtr, 0⟩ ↦cell c_dst') -∗
        (⟨bi_src, off⟩ ↦slice vecCells xs_todo) -∗
        (⟨bi_dst, off⟩ ↦slice vecCells xs_todo) -∗ Φ .unit) -∗
      WP (PL.Iris.toRuntimeStmt calleeEnv vecPushCopyLoopStmt) @ st ; E [{ Φ }] := by
  intro xs_todo
  induction xs_todo with
  | nil =>
    intro off len_total hlen_eq c_cond c_src c_val c_dst Φ
    have hoff : off = len_total := by simp at hlen_eq; omega
    subst hoff
    iintro Hbcond Hbi Hblen Hbbuf Hbsrc Hbval Hbnbuf Hbdst Hsrc_sl Hdst_sl HΦ
    dsimp only [vecPushCopyLoopStmt]; iapply twp_pl_loop
    dsimp only [PL.Iris.toRuntimeStmt, PL.Iris.toRuntimeRval,
      PL.Iris.toRuntimeOperand, PL.Iris.toRuntimePlace]
    rw [hcond, hi, hlen]; dsimp only
    pl_steps
    try dsimp only [PL.Iris.evalBinOp]
    simp only [↓reduceIte]
    pl_steps
    irevert Hdst_sl; dsimp only [List.length_nil, List.replicate, vecCells, List.map]; iintro Hdst_sl
    iapply HΦ $$ %c_src %c_val %c_dst Hbcond Hbi Hblen Hbbuf Hbsrc Hbval Hbnbuf Hbdst Hsrc_sl Hdst_sl
  | cons y ys ih =>
    intro off len_total hlen_eq c_cond c_src c_val c_dst Φ
    iintro Hbcond Hbi Hblen Hbbuf Hbsrc Hbval Hbnbuf Hbdst Hsrc_sl Hdst_sl HΦ
    irevert Hsrc_sl Hdst_sl
    rw [show vecCells (y :: ys) = .lit (.int y) :: vecCells ys from rfl,
      List.length_cons, List.replicate_succ]
    simp only [PL.Iris.pointsToSlice_cons,
      show (({ blockId := bi_src, offset := off } : PL.Addr).shift 1) = ⟨bi_src, off + 1⟩ from rfl,
      show (({ blockId := bi_dst, offset := off } : PL.Addr).shift 1) = ⟨bi_dst, off + 1⟩ from rfl]
    iintro ⟨Hsrc0, Hsrc_rest⟩ ⟨Hdst0, Hdst_rest⟩
    dsimp only [vecPushCopyLoopStmt]; iapply twp_pl_loop
    dsimp only [PL.Iris.toRuntimeStmt, PL.Iris.toRuntimeRval,
      PL.Iris.toRuntimeOperand, PL.Iris.toRuntimePlace]
    rw [hcond, hi, hlen, hbuf, hsrc, hval, hnbuf, hdst]; dsimp only
    pl_steps
    try dsimp only [PL.Iris.evalBinOp]
    have hne : (off : Int) ≠ (len_total : Int) := by simp only [List.length_cons] at hlen_eq; omega
    simp only [hne, ↓reduceIte]
    pl_steps
    rw [show (⟨bi_src, 0⟩ : PL.Addr).shift ((off : Int).toNat) = ⟨bi_src, off⟩ by simp [PL.Addr.shift]]
    pl_steps
    rw [show (⟨bi_dst, 0⟩ : PL.Addr).shift ((off : Int).toNat) = ⟨bi_dst, off⟩ by simp [PL.Addr.shift]]
    pl_steps
    try dsimp only [PL.Iris.evalBinOp]
    rw [show (off : Int) + 1 = ((off + 1 : Nat) : Int) by omega]
    iapply PL.Iris.twp_store_cell $$ Hbi; iintro Hbi; iapply PL.Iris.twp_val; dsimp only
    ihave Hih : WP (PL.Iris.toRuntimeStmt calleeEnv vecPushCopyLoopStmt) @ st ; E [{ Φ }]
        $$ [Hbcond Hbi Hblen Hbbuf Hbsrc Hbval Hbnbuf Hbdst Hsrc_rest Hdst_rest Hsrc0 Hdst0 HΦ]
    · iapply (ih (off + 1) len_total (by simp only [List.length_cons] at hlen_eq ⊢; omega)
        (.lit (.int 0)) (.ptr ⟨bi_src, off⟩) (.lit (.int y)) (.ptr ⟨bi_dst, off⟩))
        $$ Hbcond Hbi Hblen Hbbuf Hbsrc Hbval Hbnbuf Hbdst Hsrc_rest Hdst_rest
      iintro %c_src' %c_val' %c_dst' Hbcond Hbi Hblen Hbbuf Hbsrc Hbval Hbnbuf Hbdst Hsrc_rest Hdst_rest
      iapply HΦ $$ %c_src' %c_val' %c_dst' Hbcond Hbi Hblen Hbbuf Hbsrc Hbval Hbnbuf Hbdst
        [Hsrc0 Hsrc_rest] [Hdst0 Hdst_rest]
      · iframe Hsrc0 Hsrc_rest
      · iframe Hdst0 Hdst_rest
    irevert Hih; dsimp only [vecPushCopyLoopStmt, PL.Iris.toRuntimeStmt,
      PL.Iris.toRuntimeRval, PL.Iris.toRuntimeOperand, PL.Iris.toRuntimePlace]
    rw [hcond, hi, hlen, hbuf, hsrc, hval, hnbuf, hdst]; dsimp only
    iintro Hih; iexact Hih

private theorem twp_vecPush_tail {hlc : HasLC} {st : Stuckness} {E : CoPset}
    {GF : BundledGFunctors} [PL.Iris.PLGS hlc GF]
    {calleeEnv : PL.Iris.VarEnv}
    {b_v b_x b_buf b_len b_elemPtr b_newLen retBlock bi : PL.BlockId}
    {a : PL.Addr} {x : Int} {c_buf c_elem c_nl c₁ c_slot : PL.Cell} {len_xs : Nat}
    {Φ : PL.Iris.RtVal → IProp GF}
    (hv : calleeEnv "v" = some b_v) (hx : calleeEnv "x" = some b_x)
    (hbuf : calleeEnv "buf" = some b_buf) (hlen : calleeEnv "len" = some b_len)
    (helem : calleeEnv "elem_ptr" = some b_elemPtr) (hnl : calleeEnv "new_len" = some b_newLen)
    (hret : calleeEnv "ret" = some retBlock) :
    ⊢@{IProp GF}
      (⟨b_v, 0⟩ ↦cell .ptr a) -∗ (⟨b_x, 0⟩ ↦cell .lit (.int x)) -∗
      (⟨b_buf, 0⟩ ↦cell c_buf) -∗ (⟨b_len, 0⟩ ↦cell .lit (.int (len_xs : Int))) -∗
      (⟨b_elemPtr, 0⟩ ↦cell c_elem) -∗ (⟨b_newLen, 0⟩ ↦cell c_nl) -∗
      (⟨retBlock, 0⟩ ↦cell .bot) -∗
      (a ↦slice [.ptr ⟨bi, 0⟩, c₁, .lit (.int (len_xs : Int))]) -∗
      (⟨bi, len_xs⟩ ↦cell c_slot) -∗
      ((⟨b_v, 0⟩ ↦cell .ptr a) -∗ (⟨b_x, 0⟩ ↦cell .lit (.int x)) -∗
       (⟨b_buf, 0⟩ ↦cell .ptr ⟨bi, 0⟩) -∗ (⟨b_len, 0⟩ ↦cell .lit (.int (len_xs : Int))) -∗
       (⟨b_elemPtr, 0⟩ ↦cell .ptr ⟨bi, len_xs⟩) -∗
       (⟨b_newLen, 0⟩ ↦cell .lit (.int ((len_xs + 1 : Nat) : Int))) -∗
       (⟨retBlock, 0⟩ ↦cell .lit .unit) -∗
       (a ↦slice [.ptr ⟨bi, 0⟩, c₁, .lit (.int ((len_xs + 1 : Nat) : Int))]) -∗
       (⟨bi, len_xs⟩ ↦cell .lit (.int x)) -∗
       Φ (.eff .ret)) -∗
      WP (PL.Iris.toRuntimeStmt calleeEnv vecPushTailPL) @ st ; E [{ Φ }] := by
  iintro Hbv_c Hbx_c Hbbuf_c Hblen_c Hbelem_c Hbnl_c Hret_c Ha_sl Hslot HΦ
  icases (pointsToSlice_triple_elim a (.own 1) (.ptr ⟨bi, 0⟩) c₁
    (.lit (.int (len_xs : Int)))) $$ Ha_sl with ⟨Ha0, Ha1, Ha2⟩
  dsimp only [vecPushTailPL, PL.Iris.toRuntimeStmt, PL.Iris.toRuntimeRval,
    PL.Iris.toRuntimeOperand, PL.Iris.toRuntimePlace]
  rw [hv, hx, hbuf, hlen, helem, hnl, hret]; dsimp only
  pl_steps
  try rw [PL.Addr.shift_zero]
  pl_steps
  rw [show (⟨bi, 0⟩ : PL.Addr).shift ((len_xs : Int).toNat) = ⟨bi, len_xs⟩ by simp [PL.Addr.shift]]
  pl_steps
  try dsimp only [PL.Iris.evalBinOp]
  rw [show (len_xs : Int) + 1 = ((len_xs + 1 : Nat) : Int) by omega]
  pl_steps
  ihave Ha_back : a ↦slice [.ptr ⟨bi, 0⟩, c₁, .lit (.int ((len_xs + 1 : Nat) : Int))] $$ [Ha0 Ha1 Ha2]
  · iapply pointsToSlice_triple_intro; iframe Ha0 Ha1 Ha2
  iapply HΦ $$ Hbv_c Hbx_c Hbbuf_c Hblen_c Hbelem_c Hbnl_c Hret_c Ha_back Hslot

private theorem ownBlocks_vecPush_intro {hlc : HasLC} {GF : BundledGFunctors} [PL.Iris.PLGS hlc GF]
    (bs : List PL.BlockId) (cs : List PL.Cell)
    (hsz : bs.length = cs.length) :
    ([∗list] p ∈ bs.zip cs, (p.1 ↦sz 1) ∗ (⟨p.1, 0⟩ ↦cell p.2)) ⊢@{IProp GF}
      PL.Iris.ownBlocks (bs.zip (cs.map fun c => [c])) := by
  induction bs generalizing cs with
  | nil => cases cs with | nil => simp; iintro _; ipureintro; trivial | cons => cases hsz
  | cons b bs ih =>
    cases cs with
    | nil => cases hsz
    | cons c cs =>
      simp only [List.length_cons, Nat.succ.injEq] at hsz
      simp only [List.zip_cons_cons, List.map_cons, PL.Iris.ownBlocks_cons, List.length_singleton]
      iintro ⟨⟨Hsz, Hc⟩, Hrest⟩
      isplitl [Hsz]; · iexact Hsz
      isplitl [Hc]; · iapply (PL.Iris.pointsToSlice_singleton ⟨b, 0⟩ (.own 1) c).mpr $$ Hc
      · iapply (ih cs hsz) $$ Hrest

private theorem ownBlocks_vecPush14_intro {hlc : HasLC} {GF : BundledGFunctors} [PL.Iris.PLGS hlc GF]
    (b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 : PL.BlockId)
    (c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12 c13 : PL.Cell) :
    ⊢@{IProp GF}
      (b0 ↦sz 1) -∗ (⟨b0, 0⟩ ↦cell c0) -∗ (b1 ↦sz 1) -∗ (⟨b1, 0⟩ ↦cell c1) -∗
    (b2 ↦sz 1) -∗ (⟨b2, 0⟩ ↦cell c2) -∗ (b3 ↦sz 1) -∗ (⟨b3, 0⟩ ↦cell c3) -∗
    (b4 ↦sz 1) -∗ (⟨b4, 0⟩ ↦cell c4) -∗ (b5 ↦sz 1) -∗ (⟨b5, 0⟩ ↦cell c5) -∗
    (b6 ↦sz 1) -∗ (⟨b6, 0⟩ ↦cell c6) -∗ (b7 ↦sz 1) -∗ (⟨b7, 0⟩ ↦cell c7) -∗
    (b8 ↦sz 1) -∗ (⟨b8, 0⟩ ↦cell c8) -∗ (b9 ↦sz 1) -∗ (⟨b9, 0⟩ ↦cell c9) -∗
    (b10 ↦sz 1) -∗ (⟨b10, 0⟩ ↦cell c10) -∗ (b11 ↦sz 1) -∗ (⟨b11, 0⟩ ↦cell c11) -∗
    (b12 ↦sz 1) -∗ (⟨b12, 0⟩ ↦cell c12) -∗ (b13 ↦sz 1) -∗ (⟨b13, 0⟩ ↦cell c13) -∗
    PL.Iris.ownBlocks
      [(b0, [c0]), (b1, [c1]), (b2, [c2]), (b3, [c3]), (b4, [c4]), (b5, [c5]), (b6, [c6]),
       (b7, [c7]), (b8, [c8]), (b9, [c9]), (b10, [c10]), (b11, [c11]), (b12, [c12]), (b13, [c13])] := by
  iintro H0s H0c H1s H1c H2s H2c H3s H3c H4s H4c H5s H5c H6s H6c
    H7s H7c H8s H8c H9s H9c H10s H10c H11s H11c H12s H12c H13s H13c
  rw [show [(b0, [c0]), (b1, [c1]), (b2, [c2]), (b3, [c3]), (b4, [c4]), (b5, [c5]), (b6, [c6]),
      (b7, [c7]), (b8, [c8]), (b9, [c9]), (b10, [c10]), (b11, [c11]), (b12, [c12]), (b13, [c13])] =
      ([b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13].zip
        (List.map (fun c => [c]) [c0, c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, c13])) from rfl]
  iapply (ownBlocks_vecPush_intro [b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13]
    [c0, c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, c13] rfl)
  simp only [List.zip_cons_cons, List.zip_nil_left]
  iframe H0s H0c H1s H1c H2s H2c H3s H3c H4s H4c H5s H5c H6s H6c
    H7s H7c H8s H8c H9s H9c H10s H10c H11s H11c H12s H12c H13s H13c
  simp; ipureintro; trivial

theorem wp_vecPush_pl_body_nil {hlc : HasLC} {st : Stuckness} {E : CoPset}
    {GF : BundledGFunctors} [PL.Iris.PLGS hlc GF]
    {calleeEnv : PL.Iris.VarEnv}
    {b_v b_x b_buf b_cap b_len b_cond b_newCap b_newBuf b_i b_srcPtr b_dstPtr b_val b_elemPtr b_newLen retBlock : PL.BlockId}
    {a : PL.Addr} {x : Int} {Φ : PL.Iris.RtVal → IProp GF}
    (hv : calleeEnv "v" = some b_v) (hx : calleeEnv "x" = some b_x)
    (hbuf : calleeEnv "buf" = some b_buf) (hcap : calleeEnv "cap" = some b_cap)
    (hlen : calleeEnv "len" = some b_len) (hcond : calleeEnv "cond" = some b_cond)
    (hnbuf : calleeEnv "new_buf" = some b_newBuf) (helem : calleeEnv "elem_ptr" = some b_elemPtr)
    (hnl : calleeEnv "new_len" = some b_newLen) (hret : calleeEnv "ret" = some retBlock) :
    ⊢@{IProp GF}
      (retBlock ↦sz 1) -∗ (⟨retBlock, 0⟩ ↦slice [.bot]) -∗
      PL.Iris.ownBlocks
        [(b_v, [.ptr a]), (b_x, [.lit (.int x)]), (b_buf, [.bot]), (b_cap, [.bot]),
         (b_len, [.bot]), (b_cond, [.bot]), (b_newCap, [.bot]), (b_newBuf, [.bot]),
         (b_i, [.bot]), (b_srcPtr, [.bot]), (b_dstPtr, [.bot]), (b_val, [.bot]),
         (b_elemPtr, [.bot]), (b_newLen, [.bot])] -∗
      (a ↦slice [.lit (.int 0), .lit (.int 0), .lit (.int 0)]) -∗
      (∀ bi_new, (bi_new ↦sz 1) -∗ (⟨bi_new, 0⟩ ↦cell .lit (.int x)) -∗
        (a ↦slice [.ptr ⟨bi_new, 0⟩, .lit (.int 1), .lit (.int 1)]) -∗
        ▷ Φ (.val [.lit .unit])) -∗
      WP (PL.Iris.Expr.callWrap
          [b_v, b_x, b_buf, b_cap, b_len, b_cond, b_newCap, b_newBuf, b_i, b_srcPtr, b_dstPtr, b_val, b_elemPtr, b_newLen]
          retBlock 1 (PL.Iris.toRuntimeStmt calleeEnv vecPushPLDecl.body)) @ st ; E {{ Φ }} := by
  simp only [PL.Iris.ownBlocks_cons, PL.Iris.ownBlocks_nil, List.length]
  iintro Hret_sz Hret_sl
    ⟨Hbv_sz, Hbv_sl, Hbx_sz, Hbx_sl, Hbbuf_sz, Hbbuf_sl, Hbcap_sz, Hbcap_sl,
     Hblen_sz, Hblen_sl, Hbcond_sz, Hbcond_sl, HbnC_sz, HbnC_sl, Hbnbuf_sz, Hbnbuf_sl,
     Hbi_sz, Hbi_sl, Hbsrc_sz, Hbsrc_sl, Hbdst_sz, Hbdst_sl, Hbval_sz, Hbval_sl,
     Hbelem_sz, Hbelem_sl, Hbnl_sz, Hbnl_sl, _⟩ Ha_sl HΦ
  icases (PL.Iris.pointsToSlice_singleton ⟨b_v, 0⟩ (.own 1) (.ptr a)).mp $$ Hbv_sl with Hbv_c
  icases (PL.Iris.pointsToSlice_singleton ⟨b_x, 0⟩ (.own 1) (.lit (.int x))).mp $$ Hbx_sl with Hbx_c
  icases (PL.Iris.pointsToSlice_singleton ⟨b_buf, 0⟩ (.own 1) .bot).mp $$ Hbbuf_sl with Hbbuf_c
  icases (PL.Iris.pointsToSlice_singleton ⟨b_cap, 0⟩ (.own 1) .bot).mp $$ Hbcap_sl with Hbcap_c
  icases (PL.Iris.pointsToSlice_singleton ⟨b_len, 0⟩ (.own 1) .bot).mp $$ Hblen_sl with Hblen_c
  icases (PL.Iris.pointsToSlice_singleton ⟨b_cond, 0⟩ (.own 1) .bot).mp $$ Hbcond_sl with Hbcond_c
  icases (PL.Iris.pointsToSlice_singleton ⟨b_newCap, 0⟩ (.own 1) .bot).mp $$ HbnC_sl with HbnC_c
  icases (PL.Iris.pointsToSlice_singleton ⟨b_newBuf, 0⟩ (.own 1) .bot).mp $$ Hbnbuf_sl with Hbnbuf_c
  icases (PL.Iris.pointsToSlice_singleton ⟨b_i, 0⟩ (.own 1) .bot).mp $$ Hbi_sl with Hbi_c
  icases (PL.Iris.pointsToSlice_singleton ⟨b_srcPtr, 0⟩ (.own 1) .bot).mp $$ Hbsrc_sl with Hbsrc_c
  icases (PL.Iris.pointsToSlice_singleton ⟨b_dstPtr, 0⟩ (.own 1) .bot).mp $$ Hbdst_sl with Hbdst_c
  icases (PL.Iris.pointsToSlice_singleton ⟨b_val, 0⟩ (.own 1) .bot).mp $$ Hbval_sl with Hbval_c
  icases (PL.Iris.pointsToSlice_singleton ⟨b_elemPtr, 0⟩ (.own 1) .bot).mp $$ Hbelem_sl with Hbelem_c
  icases (PL.Iris.pointsToSlice_singleton ⟨b_newLen, 0⟩ (.own 1) .bot).mp $$ Hbnl_sl with Hbnl_c
  icases (PL.Iris.pointsToSlice_singleton ⟨retBlock, 0⟩ (.own 1) .bot).mp $$ Hret_sl with Hret_c
  icases (pointsToSlice_triple_elim a (.own 1) (.lit (.int 0)) (.lit (.int 0)) (.lit (.int 0))) $$ Ha_sl with ⟨Ha0, Ha1, Ha2⟩
  dsimp only [vecPushPLDecl, PL.Iris.toRuntimeStmt, PL.Iris.toRuntimeRval, PL.Iris.toRuntimeOperand, PL.Iris.toRuntimePlace]
  rw [hv, hbuf, hcap, hlen, hcond, hnbuf]; dsimp only
  pl_steps
  try rw [PL.Addr.shift_zero]
  pl_steps
  try dsimp only [PL.Iris.evalBinOp]
  simp only [↓reduceIte]
  pl_steps
  iintro %bi_new Hbi_new_sz Hbi_new_sl
  rw [show ((1 : Int).toNat) = 1 from rfl, List.replicate_succ, List.replicate_zero]
  icases (PL.Iris.pointsToSlice_singleton ⟨bi_new, 0⟩ (.own 1) .bot).mp $$ Hbi_new_sl with Hslot
  pl_steps
  try rw [PL.Addr.shift_zero]
  try pl_step; try pl_step; try pl_step; try pl_step
  try pl_step; try pl_step; try pl_step; try pl_step
  try dsimp only
  ihave Ha_mid : a ↦slice [.ptr ⟨bi_new, 0⟩, .lit (.int 1), .lit (.int ((0 : Nat) : Int))] $$ [Ha0 Ha1 Ha2]
  · iapply pointsToSlice_triple_intro; iframe Ha0 Ha1 Ha2
  iapply (twp_vecPush_tail (len_xs := 0) hv hx hbuf hlen helem hnl hret)
    $$ Hbv_c Hbx_c Hbbuf_c Hblen_c Hbelem_c Hbnl_c Hret_c Ha_mid Hslot
  iintro Hbv_c Hbx_c Hbbuf_c Hblen_c Hbelem_c Hbnl_c Hret_c Ha_back Hslot
  iapply (PL.Iris.wp_callWrap_ret
    [(b_v, [.ptr a]), (b_x, [.lit (.int x)]), (b_buf, [.ptr ⟨bi_new, 0⟩]), (b_cap, [.lit (.int 0)]),
     (b_len, [.lit (.int 0)]), (b_cond, [.lit (.int 1)]), (b_newCap, [.bot]), (b_newBuf, [.ptr ⟨bi_new, 0⟩]),
     (b_i, [.bot]), (b_srcPtr, [.bot]), (b_dstPtr, [.bot]), (b_val, [.bot]),
     (b_elemPtr, [.ptr ⟨bi_new, 0⟩]), (b_newLen, [.lit (.int 1)])]
    (localBlocks := [b_v, b_x, b_buf, b_cap, b_len, b_cond, b_newCap, b_newBuf, b_i, b_srcPtr, b_dstPtr, b_val, b_elemPtr, b_newLen])
    (retSz := 1) (v_ret := [.lit .unit]) rfl rfl) $$
    [Hbv_sz Hbv_c Hbx_sz Hbx_c Hbbuf_sz Hbbuf_c Hbcap_sz Hbcap_c Hblen_sz Hblen_c Hbcond_sz Hbcond_c
     HbnC_sz HbnC_c Hbnbuf_sz Hbnbuf_c Hbi_sz Hbi_c Hbsrc_sz Hbsrc_c Hbdst_sz Hbdst_c Hbval_sz Hbval_c
     Hbelem_sz Hbelem_c Hbnl_sz Hbnl_c]
    Hret_sz [Hret_c] (HΦ $$ %bi_new Hbi_new_sz Hslot Ha_back)
  · irevert Hblen_c Hbnl_c
    rw [show ((0 : Nat) : Int) = 0 from rfl, show ((0 + 1 : Nat) : Int) = 1 from rfl]
    iintro Hblen_c Hbnl_c
    iapply ownBlocks_vecPush14_intro $$
      Hbv_sz Hbv_c Hbx_sz Hbx_c Hbbuf_sz Hbbuf_c Hbcap_sz Hbcap_c Hblen_sz Hblen_c Hbcond_sz Hbcond_c
      HbnC_sz HbnC_c Hbnbuf_sz Hbnbuf_c Hbi_sz Hbi_c Hbsrc_sz Hbsrc_c Hbdst_sz Hbdst_c Hbval_sz Hbval_c
      Hbelem_sz Hbelem_c Hbnl_sz Hbnl_c
  · iapply (PL.Iris.pointsToSlice_singleton ⟨retBlock, 0⟩ (.own 1) _).mpr $$ Hret_c

theorem wp_vecPush_pl_body_spare {hlc : HasLC} {st : Stuckness} {E : CoPset}
    {GF : BundledGFunctors} [PL.Iris.PLGS hlc GF]
    {calleeEnv : PL.Iris.VarEnv}
    {b_v b_x b_buf b_cap b_len b_cond b_newCap b_newBuf b_i b_srcPtr b_dstPtr b_val b_elemPtr b_newLen retBlock bi : PL.BlockId}
    {a : PL.Addr} {x : Int} {cap len_xs : Nat} {c_slot : PL.Cell} (hlt : len_xs < cap)
    {Φ : PL.Iris.RtVal → IProp GF}
    (hv : calleeEnv "v" = some b_v) (hx : calleeEnv "x" = some b_x)
    (hbuf : calleeEnv "buf" = some b_buf) (hcap : calleeEnv "cap" = some b_cap)
    (hlen : calleeEnv "len" = some b_len) (hcond : calleeEnv "cond" = some b_cond)
    (helem : calleeEnv "elem_ptr" = some b_elemPtr) (hnl : calleeEnv "new_len" = some b_newLen)
    (hret : calleeEnv "ret" = some retBlock) :
    ⊢@{IProp GF}
      (retBlock ↦sz 1) -∗ (⟨retBlock, 0⟩ ↦slice [.bot]) -∗
      PL.Iris.ownBlocks
        [(b_v, [.ptr a]), (b_x, [.lit (.int x)]), (b_buf, [.bot]), (b_cap, [.bot]),
         (b_len, [.bot]), (b_cond, [.bot]), (b_newCap, [.bot]), (b_newBuf, [.bot]),
         (b_i, [.bot]), (b_srcPtr, [.bot]), (b_dstPtr, [.bot]), (b_val, [.bot]),
         (b_elemPtr, [.bot]), (b_newLen, [.bot])] -∗
      (a ↦slice [.ptr ⟨bi, 0⟩, .lit (.int (cap : Int)), .lit (.int (len_xs : Int))]) -∗
      (⟨bi, len_xs⟩ ↦cell c_slot) -∗
      ((⟨bi, len_xs⟩ ↦cell .lit (.int x)) -∗
        (a ↦slice [.ptr ⟨bi, 0⟩, .lit (.int (cap : Int)), .lit (.int ((len_xs + 1 : Nat) : Int))]) -∗
        ▷ Φ (.val [.lit .unit])) -∗
      WP (PL.Iris.Expr.callWrap
          [b_v, b_x, b_buf, b_cap, b_len, b_cond, b_newCap, b_newBuf, b_i, b_srcPtr, b_dstPtr, b_val, b_elemPtr, b_newLen]
          retBlock 1 (PL.Iris.toRuntimeStmt calleeEnv vecPushPLDecl.body)) @ st ; E {{ Φ }} := by
  simp only [PL.Iris.ownBlocks_cons, PL.Iris.ownBlocks_nil, List.length]
  iintro Hret_sz Hret_sl
    ⟨Hbv_sz, Hbv_sl, Hbx_sz, Hbx_sl, Hbbuf_sz, Hbbuf_sl, Hbcap_sz, Hbcap_sl,
     Hblen_sz, Hblen_sl, Hbcond_sz, Hbcond_sl, HbnC_sz, HbnC_sl, Hbnbuf_sz, Hbnbuf_sl,
     Hbi_sz, Hbi_sl, Hbsrc_sz, Hbsrc_sl, Hbdst_sz, Hbdst_sl, Hbval_sz, Hbval_sl,
     Hbelem_sz, Hbelem_sl, Hbnl_sz, Hbnl_sl, _⟩ Ha_sl Hslot HΦ
  icases (PL.Iris.pointsToSlice_singleton ⟨b_v, 0⟩ (.own 1) (.ptr a)).mp $$ Hbv_sl with Hbv_c
  icases (PL.Iris.pointsToSlice_singleton ⟨b_x, 0⟩ (.own 1) (.lit (.int x))).mp $$ Hbx_sl with Hbx_c
  icases (PL.Iris.pointsToSlice_singleton ⟨b_buf, 0⟩ (.own 1) .bot).mp $$ Hbbuf_sl with Hbbuf_c
  icases (PL.Iris.pointsToSlice_singleton ⟨b_cap, 0⟩ (.own 1) .bot).mp $$ Hbcap_sl with Hbcap_c
  icases (PL.Iris.pointsToSlice_singleton ⟨b_len, 0⟩ (.own 1) .bot).mp $$ Hblen_sl with Hblen_c
  icases (PL.Iris.pointsToSlice_singleton ⟨b_cond, 0⟩ (.own 1) .bot).mp $$ Hbcond_sl with Hbcond_c
  icases (PL.Iris.pointsToSlice_singleton ⟨b_newCap, 0⟩ (.own 1) .bot).mp $$ HbnC_sl with HbnC_c
  icases (PL.Iris.pointsToSlice_singleton ⟨b_newBuf, 0⟩ (.own 1) .bot).mp $$ Hbnbuf_sl with Hbnbuf_c
  icases (PL.Iris.pointsToSlice_singleton ⟨b_i, 0⟩ (.own 1) .bot).mp $$ Hbi_sl with Hbi_c
  icases (PL.Iris.pointsToSlice_singleton ⟨b_srcPtr, 0⟩ (.own 1) .bot).mp $$ Hbsrc_sl with Hbsrc_c
  icases (PL.Iris.pointsToSlice_singleton ⟨b_dstPtr, 0⟩ (.own 1) .bot).mp $$ Hbdst_sl with Hbdst_c
  icases (PL.Iris.pointsToSlice_singleton ⟨b_val, 0⟩ (.own 1) .bot).mp $$ Hbval_sl with Hbval_c
  icases (PL.Iris.pointsToSlice_singleton ⟨b_elemPtr, 0⟩ (.own 1) .bot).mp $$ Hbelem_sl with Hbelem_c
  icases (PL.Iris.pointsToSlice_singleton ⟨b_newLen, 0⟩ (.own 1) .bot).mp $$ Hbnl_sl with Hbnl_c
  icases (PL.Iris.pointsToSlice_singleton ⟨retBlock, 0⟩ (.own 1) .bot).mp $$ Hret_sl with Hret_c
  icases (pointsToSlice_triple_elim a (.own 1) (.ptr ⟨bi, 0⟩) (.lit (.int (cap : Int)))
    (.lit (.int (len_xs : Int)))) $$ Ha_sl with ⟨Ha0, Ha1, Ha2⟩
  dsimp only [vecPushPLDecl, PL.Iris.toRuntimeStmt, PL.Iris.toRuntimeRval, PL.Iris.toRuntimeOperand, PL.Iris.toRuntimePlace]
  rw [hv, hbuf, hcap, hlen, hcond]; dsimp only
  pl_steps
  try rw [PL.Addr.shift_zero]
  pl_steps
  try dsimp only [PL.Iris.evalBinOp]
  rw [show (if (len_xs : Int) = (cap : Int) then (1 : Int) else 0) = 0 from ite_eq_right (by omega)]
  try pl_step; try pl_step; try pl_step; try pl_step
  try pl_step; try pl_step; try pl_step; try pl_step
  try dsimp only
  ihave Ha_mid : a ↦slice [.ptr ⟨bi, 0⟩, .lit (.int (cap : Int)), .lit (.int (len_xs : Int))] $$ [Ha0 Ha1 Ha2]
  · iapply pointsToSlice_triple_intro; iframe Ha0 Ha1 Ha2
  iapply (twp_vecPush_tail (len_xs := len_xs) hv hx hbuf hlen helem hnl hret)
    $$ Hbv_c Hbx_c Hbbuf_c Hblen_c Hbelem_c Hbnl_c Hret_c Ha_mid Hslot
  iintro Hbv_c Hbx_c Hbbuf_c Hblen_c Hbelem_c Hbnl_c Hret_c Ha_back Hslot
  iapply (PL.Iris.wp_callWrap_ret
    [(b_v, [.ptr a]), (b_x, [.lit (.int x)]), (b_buf, [.ptr ⟨bi, 0⟩]), (b_cap, [.lit (.int (cap : Int))]),
     (b_len, [.lit (.int (len_xs : Int))]), (b_cond, [.lit (.int 0)]), (b_newCap, [.bot]), (b_newBuf, [.bot]),
     (b_i, [.bot]), (b_srcPtr, [.bot]), (b_dstPtr, [.bot]), (b_val, [.bot]),
     (b_elemPtr, [.ptr ⟨bi, len_xs⟩]), (b_newLen, [.lit (.int ((len_xs + 1 : Nat) : Int))])]
    (localBlocks := [b_v, b_x, b_buf, b_cap, b_len, b_cond, b_newCap, b_newBuf, b_i, b_srcPtr, b_dstPtr, b_val, b_elemPtr, b_newLen])
    (retSz := 1) (v_ret := [.lit .unit]) rfl rfl) $$
    [Hbv_sz Hbv_c Hbx_sz Hbx_c Hbbuf_sz Hbbuf_c Hbcap_sz Hbcap_c Hblen_sz Hblen_c Hbcond_sz Hbcond_c
     HbnC_sz HbnC_c Hbnbuf_sz Hbnbuf_c Hbi_sz Hbi_c Hbsrc_sz Hbsrc_c Hbdst_sz Hbdst_c Hbval_sz Hbval_c
     Hbelem_sz Hbelem_c Hbnl_sz Hbnl_c]
    Hret_sz [Hret_c] (HΦ $$ Hslot Ha_back)
  · iapply ownBlocks_vecPush14_intro $$
      Hbv_sz Hbv_c Hbx_sz Hbx_c Hbbuf_sz Hbbuf_c Hbcap_sz Hbcap_c Hblen_sz Hblen_c Hbcond_sz Hbcond_c
      HbnC_sz HbnC_c Hbnbuf_sz Hbnbuf_c Hbi_sz Hbi_c Hbsrc_sz Hbsrc_c Hbdst_sz Hbdst_c Hbval_sz Hbval_c
      Hbelem_sz Hbelem_c Hbnl_sz Hbnl_c
  · iapply (PL.Iris.pointsToSlice_singleton ⟨retBlock, 0⟩ (.own 1) _).mpr $$ Hret_c

private theorem twp_vecPush_grow_branch {hlc : HasLC} {st : Stuckness} {E : CoPset}
    {GF : BundledGFunctors} [PL.Iris.PLGS hlc GF]
    {calleeEnv : PL.Iris.VarEnv}
    {b_v b_buf b_cap b_len b_cond b_newCap b_newBuf b_i b_srcPtr b_dstPtr b_val bi : PL.BlockId}
    {a : PL.Addr} {cap : Nat} {xs : List Int} (hcap_pos : 1 ≤ cap) (hlen_cap : xs.length = cap)
    {Φ : PL.Iris.RtVal → IProp GF}
    (hv : calleeEnv "v" = some b_v) (hbuf : calleeEnv "buf" = some b_buf)
    (hcap : calleeEnv "cap" = some b_cap) (hlen : calleeEnv "len" = some b_len)
    (hcond : calleeEnv "cond" = some b_cond) (hnC : calleeEnv "new_cap" = some b_newCap)
    (hnbuf : calleeEnv "new_buf" = some b_newBuf) (hi : calleeEnv "i" = some b_i)
    (hsrc : calleeEnv "src_ptr" = some b_srcPtr) (hdst : calleeEnv "dst_ptr" = some b_dstPtr)
    (hval : calleeEnv "val" = some b_val) :
    ⊢@{IProp GF}
      (⟨b_v, 0⟩ ↦cell .ptr a) -∗ (⟨b_buf, 0⟩ ↦cell .ptr ⟨bi, 0⟩) -∗
      (⟨b_cap, 0⟩ ↦cell .lit (.int (cap : Int))) -∗
      (⟨b_len, 0⟩ ↦cell .lit (.int (xs.length : Int))) -∗
      (⟨b_cond, 0⟩ ↦cell .lit (.int 1)) -∗ (⟨b_newCap, 0⟩ ↦cell .bot) -∗
      (⟨b_newBuf, 0⟩ ↦cell .bot) -∗ (⟨b_i, 0⟩ ↦cell .bot) -∗
      (⟨b_srcPtr, 0⟩ ↦cell .bot) -∗ (⟨b_dstPtr, 0⟩ ↦cell .bot) -∗ (⟨b_val, 0⟩ ↦cell .bot) -∗
      (a ↦cell .ptr ⟨bi, 0⟩) -∗ (a.shift 1 ↦cell .lit (.int (cap : Int))) -∗
      (bi ↦sz cap) -∗ (⟨bi, 0⟩ ↦slice vecCells xs) -∗
      (∀ bi_new c_src' c_val' c_dst',
        (⟨b_v, 0⟩ ↦cell .ptr a) -∗ (⟨b_buf, 0⟩ ↦cell .ptr ⟨bi, 0⟩) -∗
        (⟨b_cap, 0⟩ ↦cell .lit (.int (cap : Int))) -∗
        (⟨b_len, 0⟩ ↦cell .lit (.int (xs.length : Int))) -∗
        (⟨b_cond, 0⟩ ↦cell .lit (.int 1)) -∗
        (⟨b_newCap, 0⟩ ↦cell .lit (.int ((2 * cap : Nat) : Int))) -∗
        (⟨b_newBuf, 0⟩ ↦cell .ptr ⟨bi_new, 0⟩) -∗
        (⟨b_i, 0⟩ ↦cell .lit (.int (xs.length : Int))) -∗
        (⟨b_srcPtr, 0⟩ ↦cell c_src') -∗ (⟨b_dstPtr, 0⟩ ↦cell c_dst') -∗
        (⟨b_val, 0⟩ ↦cell c_val') -∗
        (a ↦cell .ptr ⟨bi_new, 0⟩) -∗ (a.shift 1 ↦cell .lit (.int ((2 * cap : Nat) : Int))) -∗
        (bi_new ↦sz (2 * cap)) -∗ (⟨bi_new, 0⟩ ↦slice vecCells xs) -∗
        (⟨bi_new, xs.length⟩ ↦cell .bot) -∗
        (⟨bi_new, xs.length + 1⟩ ↦slice List.replicate (2 * cap - (xs.length + 1)) .bot) -∗
        Φ .unit) -∗
      WP (PL.Iris.toRuntimeStmt calleeEnv vecPushGrowBranchPL) @ st ; E [{ Φ }] := by
  iintro Hbv_c Hbbuf_c Hbcap_c Hblen_c Hbcond_c HbnC_c Hbnbuf_c Hbi_c Hbsrc_c Hbdst_c Hbval_c Ha0 Ha1 Hbi_sz Hbi_sl HΦ
  dsimp only [vecPushGrowBranchPL, PL.Iris.toRuntimeStmt, PL.Iris.toRuntimeRval,
    PL.Iris.toRuntimeOperand, PL.Iris.toRuntimePlace]
  rw [hv, hbuf, hcap, hnC, hnbuf, hi]; dsimp only
  pl_steps
  try dsimp only [PL.Iris.evalBinOp]
  rw [show (cap : Int) * 2 = ((2 * cap : Nat) : Int) by omega]
  pl_steps
  iintro %bi_new Hbi_new_sz Hbi_new_sl
  rw [show (((2 * cap : Nat) : Int)).toNat = 2 * cap from Int.toNat_natCast _]
  have hrep_app : ∀ m n : Nat,
      List.replicate (m + n) PL.Cell.bot = List.replicate m .bot ++ List.replicate n .bot := by
    intro m n; induction m with
    | zero => simp
    | succ m ih => rw [Nat.succ_add, List.replicate_succ, ih, List.replicate_succ, List.cons_append]
  have hrep_eq : List.replicate (2 * cap) PL.Cell.bot =
      List.replicate xs.length .bot ++ (.bot :: List.replicate (2 * cap - (xs.length + 1)) .bot) :=
    calc List.replicate (2 * cap) PL.Cell.bot
        = List.replicate (xs.length + (1 + (2 * cap - (xs.length + 1)))) .bot := by
            congr 1; omega
      _ = List.replicate xs.length .bot ++ (.bot :: List.replicate (2 * cap - (xs.length + 1)) .bot) := by
            rw [hrep_app, hrep_app, List.replicate_one, List.singleton_append]
  irevert Hbi_new_sl; rw [hrep_eq]; iintro Hbi_new_sl
  icases (PL.Iris.pointsToSlice_append ⟨bi_new, 0⟩ (.own 1)
    (List.replicate xs.length .bot) (.bot :: List.replicate (2 * cap - (xs.length + 1)) .bot)).mp $$ Hbi_new_sl
    with ⟨Hnew_pre, Hnew_rest⟩
  irevert Hnew_rest
  simp only [List.length_replicate, PL.Addr.shift, Nat.zero_add, PL.Iris.pointsToSlice_cons]
  iintro ⟨Hnew_slot, Hnew_spare⟩
  try pl_step; try pl_step; try pl_step; try pl_step
  ihave Hbi_c' : ⟨b_i, 0⟩ ↦cell .lit (.int ((0 : Nat) : Int)) $$ [Hbi_c]
  · iexact Hbi_c
  try iapply PL.Iris.twp_seq
  iapply (twp_vecPush_copy_loop hcond hi hlen hbuf hsrc hval hnbuf hdst
      xs 0 xs.length (by simp) (.lit (.int 1)) .bot .bot .bot)
    $$ Hbcond_c Hbi_c' Hblen_c Hbbuf_c Hbsrc_c Hbval_c Hbnbuf_c Hbdst_c Hbi_sl Hnew_pre
  iintro %c_src' %c_val' %c_dst' Hbcond_c Hbi_c Hblen_c Hbbuf_c Hbsrc_c Hbval_c Hbnbuf_c Hbdst_c Hbi_sl Hnew_pre
  try dsimp only [PL.Iris.RtVal.unit]
  try dsimp
  pl_steps
  try dsimp only [PL.Iris.RtVal.unit]
  try dsimp
  pl_steps
  try rw [PL.Addr.shift_zero]
  pl_steps
  rw [show (a.shift 1 : PL.Addr) = { blockId := a.blockId, offset := a.offset + 1 } from rfl]
  pl_steps
  iapply HΦ $$ %bi_new %c_src' %c_val' %c_dst'
    Hbv_c Hbbuf_c Hbcap_c Hblen_c Hbcond_c HbnC_c Hbnbuf_c Hbi_c Hbsrc_c Hbdst_c Hbval_c
    Ha0 Ha1 Hbi_new_sz Hnew_pre Hnew_slot Hnew_spare

theorem wp_vecPush_pl_body_grow {hlc : HasLC} {st : Stuckness} {E : CoPset}
    {GF : BundledGFunctors} [PL.Iris.PLGS hlc GF]
    {calleeEnv : PL.Iris.VarEnv}
    {b_v b_x b_buf b_cap b_len b_cond b_newCap b_newBuf b_i b_srcPtr b_dstPtr b_val b_elemPtr b_newLen retBlock bi : PL.BlockId}
    {a : PL.Addr} {x : Int} {cap : Nat} {xs : List Int} (hcap_pos : 1 ≤ cap) (hlen_cap : xs.length = cap)
    {Φ : PL.Iris.RtVal → IProp GF}
    (hv : calleeEnv "v" = some b_v) (hx : calleeEnv "x" = some b_x)
    (hbuf : calleeEnv "buf" = some b_buf) (hcap : calleeEnv "cap" = some b_cap)
    (hlen : calleeEnv "len" = some b_len) (hcond : calleeEnv "cond" = some b_cond)
    (hnC : calleeEnv "new_cap" = some b_newCap) (hnbuf : calleeEnv "new_buf" = some b_newBuf)
    (hi : calleeEnv "i" = some b_i) (hsrc : calleeEnv "src_ptr" = some b_srcPtr)
    (hdst : calleeEnv "dst_ptr" = some b_dstPtr) (hval : calleeEnv "val" = some b_val)
    (helem : calleeEnv "elem_ptr" = some b_elemPtr) (hnl : calleeEnv "new_len" = some b_newLen)
    (hret : calleeEnv "ret" = some retBlock) :
    ⊢@{IProp GF}
      (retBlock ↦sz 1) -∗ (⟨retBlock, 0⟩ ↦slice [.bot]) -∗
      PL.Iris.ownBlocks
        [(b_v, [.ptr a]), (b_x, [.lit (.int x)]), (b_buf, [.bot]), (b_cap, [.bot]),
         (b_len, [.bot]), (b_cond, [.bot]), (b_newCap, [.bot]), (b_newBuf, [.bot]),
         (b_i, [.bot]), (b_srcPtr, [.bot]), (b_dstPtr, [.bot]), (b_val, [.bot]),
         (b_elemPtr, [.bot]), (b_newLen, [.bot])] -∗
      (a ↦slice [.ptr ⟨bi, 0⟩, .lit (.int (cap : Int)), .lit (.int (xs.length : Int))]) -∗
      (bi ↦sz cap) -∗ (⟨bi, 0⟩ ↦slice vecCells xs) -∗
      (∀ bi_new, (bi_new ↦sz (2 * cap)) -∗ (⟨bi_new, 0⟩ ↦slice vecCells xs) -∗
        (⟨bi_new, xs.length⟩ ↦cell .lit (.int x)) -∗
        (⟨bi_new, xs.length + 1⟩ ↦slice List.replicate (2 * cap - (xs.length + 1)) .bot) -∗
        (a ↦slice [.ptr ⟨bi_new, 0⟩, .lit (.int ((2 * cap : Nat) : Int)), .lit (.int ((xs.length + 1 : Nat) : Int))]) -∗
        ▷ Φ (.val [.lit .unit])) -∗
      WP (PL.Iris.Expr.callWrap
          [b_v, b_x, b_buf, b_cap, b_len, b_cond, b_newCap, b_newBuf, b_i, b_srcPtr, b_dstPtr, b_val, b_elemPtr, b_newLen]
          retBlock 1 (PL.Iris.toRuntimeStmt calleeEnv vecPushPLDecl.body)) @ st ; E {{ Φ }} := by
  simp only [PL.Iris.ownBlocks_cons, PL.Iris.ownBlocks_nil, List.length]
  iintro Hret_sz Hret_sl
    ⟨Hbv_sz, Hbv_sl, Hbx_sz, Hbx_sl, Hbbuf_sz, Hbbuf_sl, Hbcap_sz, Hbcap_sl,
     Hblen_sz, Hblen_sl, Hbcond_sz, Hbcond_sl, HbnC_sz, HbnC_sl, Hbnbuf_sz, Hbnbuf_sl,
     Hbi_sz, Hbi_sl, Hbsrc_sz, Hbsrc_sl, Hbdst_sz, Hbdst_sl, Hbval_sz, Hbval_sl,
     Hbelem_sz, Hbelem_sl, Hbnl_sz, Hbnl_sl, _⟩ Ha_sl Hbi_sz_old Hbi_sl_old HΦ
  icases (PL.Iris.pointsToSlice_singleton ⟨b_v, 0⟩ (.own 1) (.ptr a)).mp $$ Hbv_sl with Hbv_c
  icases (PL.Iris.pointsToSlice_singleton ⟨b_x, 0⟩ (.own 1) (.lit (.int x))).mp $$ Hbx_sl with Hbx_c
  icases (PL.Iris.pointsToSlice_singleton ⟨b_buf, 0⟩ (.own 1) .bot).mp $$ Hbbuf_sl with Hbbuf_c
  icases (PL.Iris.pointsToSlice_singleton ⟨b_cap, 0⟩ (.own 1) .bot).mp $$ Hbcap_sl with Hbcap_c
  icases (PL.Iris.pointsToSlice_singleton ⟨b_len, 0⟩ (.own 1) .bot).mp $$ Hblen_sl with Hblen_c
  icases (PL.Iris.pointsToSlice_singleton ⟨b_cond, 0⟩ (.own 1) .bot).mp $$ Hbcond_sl with Hbcond_c
  icases (PL.Iris.pointsToSlice_singleton ⟨b_newCap, 0⟩ (.own 1) .bot).mp $$ HbnC_sl with HbnC_c
  icases (PL.Iris.pointsToSlice_singleton ⟨b_newBuf, 0⟩ (.own 1) .bot).mp $$ Hbnbuf_sl with Hbnbuf_c
  icases (PL.Iris.pointsToSlice_singleton ⟨b_i, 0⟩ (.own 1) .bot).mp $$ Hbi_sl with Hbi_c
  icases (PL.Iris.pointsToSlice_singleton ⟨b_srcPtr, 0⟩ (.own 1) .bot).mp $$ Hbsrc_sl with Hbsrc_c
  icases (PL.Iris.pointsToSlice_singleton ⟨b_dstPtr, 0⟩ (.own 1) .bot).mp $$ Hbdst_sl with Hbdst_c
  icases (PL.Iris.pointsToSlice_singleton ⟨b_val, 0⟩ (.own 1) .bot).mp $$ Hbval_sl with Hbval_c
  icases (PL.Iris.pointsToSlice_singleton ⟨b_elemPtr, 0⟩ (.own 1) .bot).mp $$ Hbelem_sl with Hbelem_c
  icases (PL.Iris.pointsToSlice_singleton ⟨b_newLen, 0⟩ (.own 1) .bot).mp $$ Hbnl_sl with Hbnl_c
  icases (PL.Iris.pointsToSlice_singleton ⟨retBlock, 0⟩ (.own 1) .bot).mp $$ Hret_sl with Hret_c
  icases (pointsToSlice_triple_elim a (.own 1) (.ptr ⟨bi, 0⟩) (.lit (.int (cap : Int)))
    (.lit (.int (xs.length : Int)))) $$ Ha_sl with ⟨Ha0, Ha1, Ha2⟩
  dsimp only [vecPushPLDecl, PL.Iris.toRuntimeStmt, PL.Iris.toRuntimeRval, PL.Iris.toRuntimeOperand, PL.Iris.toRuntimePlace]
  rw [hv, hbuf, hcap, hlen, hcond]; dsimp only
  pl_steps
  try rw [PL.Addr.shift_zero]
  pl_steps
  try dsimp only [PL.Iris.evalBinOp]
  rw [show (if (xs.length : Int) = (cap : Int) then (1 : Int) else 0) = 1 from ite_eq_left (by omega)]
  try pl_step; try pl_step; try pl_step; try pl_step
  try pl_step; try pl_step; try pl_step; try pl_step
  try dsimp only [PL.Iris.EctxItem.fillItem]
  try iapply (PL.Iris.twp_ite_true (by omega))
  iapply (twp_vecPush_grow_branch hcap_pos hlen_cap hv hbuf hcap hlen hcond hnC hnbuf hi hsrc hdst hval)
    $$ Hbv_c Hbbuf_c Hbcap_c Hblen_c Hbcond_c HbnC_c Hbnbuf_c Hbi_c Hbsrc_c Hbdst_c Hbval_c Ha0 Ha1 Hbi_sz_old Hbi_sl_old
  iintro %bi_new %c_src' %c_val' %c_dst'
    Hbv_c Hbbuf_c Hbcap_c Hblen_c Hbcond_c HbnC_c Hbnbuf_c Hbi_c Hbsrc_c Hbdst_c Hbval_c
    Ha0 Ha1 Hbi_new_sz Hnew_pre Hnew_slot Hnew_spare
  dsimp only
  ihave Ha_mid : a ↦slice [.ptr ⟨bi_new, 0⟩, .lit (.int ((2 * cap : Nat) : Int)), .lit (.int (xs.length : Int))]
      $$ [Ha0 Ha1 Ha2]
  · iapply pointsToSlice_triple_intro; iframe Ha0 Ha1 Ha2
  iapply (twp_vecPush_tail (len_xs := xs.length) hv hx hbuf hlen helem hnl hret)
    $$ Hbv_c Hbx_c Hbbuf_c Hblen_c Hbelem_c Hbnl_c Hret_c Ha_mid Hnew_slot
  iintro Hbv_c Hbx_c Hbbuf_c Hblen_c Hbelem_c Hbnl_c Hret_c Ha_back Hnew_slot
  iapply (PL.Iris.wp_callWrap_ret
    [(b_v, [.ptr a]), (b_x, [.lit (.int x)]), (b_buf, [.ptr ⟨bi_new, 0⟩]), (b_cap, [.lit (.int (cap : Int))]),
     (b_len, [.lit (.int (xs.length : Int))]), (b_cond, [.lit (.int 1)]),
     (b_newCap, [.lit (.int ((2 * cap : Nat) : Int))]), (b_newBuf, [.ptr ⟨bi_new, 0⟩]),
     (b_i, [.lit (.int (xs.length : Int))]), (b_srcPtr, [c_src']), (b_dstPtr, [c_dst']), (b_val, [c_val']),
     (b_elemPtr, [.ptr ⟨bi_new, xs.length⟩]), (b_newLen, [.lit (.int ((xs.length + 1 : Nat) : Int))])]
    (localBlocks := [b_v, b_x, b_buf, b_cap, b_len, b_cond, b_newCap, b_newBuf, b_i, b_srcPtr, b_dstPtr, b_val, b_elemPtr, b_newLen])
    (retSz := 1) (v_ret := [.lit .unit]) rfl rfl) $$
    [Hbv_sz Hbv_c Hbx_sz Hbx_c Hbbuf_sz Hbbuf_c Hbcap_sz Hbcap_c Hblen_sz Hblen_c Hbcond_sz Hbcond_c
     HbnC_sz HbnC_c Hbnbuf_sz Hbnbuf_c Hbi_sz Hbi_c Hbsrc_sz Hbsrc_c Hbdst_sz Hbdst_c Hbval_sz Hbval_c
     Hbelem_sz Hbelem_c Hbnl_sz Hbnl_c]
    Hret_sz [Hret_c] (HΦ $$ %bi_new Hbi_new_sz Hnew_pre Hnew_slot Hnew_spare Ha_back)
  · iapply ownBlocks_vecPush14_intro $$
      Hbv_sz Hbv_c Hbx_sz Hbx_c Hbbuf_sz Hbbuf_c Hbcap_sz Hbcap_c Hblen_sz Hblen_c Hbcond_sz Hbcond_c
      HbnC_sz HbnC_c Hbnbuf_sz Hbnbuf_c Hbi_sz Hbi_c Hbsrc_sz Hbsrc_c Hbdst_sz Hbdst_c Hbval_sz Hbval_c
      Hbelem_sz Hbelem_c Hbnl_sz Hbnl_c
  · iapply (PL.Iris.pointsToSlice_singleton ⟨retBlock, 0⟩ (.own 1) _).mpr $$ Hret_c

private theorem vecPush_wrapReturnData (xs_out : List Int) :
    LLBCSharp.wrapReturnData (E := EmptyE) vecPushSig.toSymbolicStub ((), fun _ => .ret xs_out) =
      (LLBCSharp.DataVal.lit .unit,
        [@LLBCSharp.wrapBackClosure EmptyE [] [LLBCSharp.DataTy.adt "IntVec" (.list .int)] (fun _ => .ret xs_out)]) := by
  unfold LLBCSharp.wrapReturnData
  split
  · dsimp only [LLBCSharp.toDataVal]; erw [cast_eq]; rfl
  · rename_i hneg; exact False.elim (hneg rfl)

private theorem vecPush_externFnBodySound_post {hlc : HasLC} {E : CoPset}
    {GF : BundledGFunctors} [LLBC.Iris.LLBCGS hlc GF] [HasMagicSpecs GF EmptyE]
    {lp : LinkedProg EmptyE}
    (hadt : LLBC.Iris.LLBCGS.adtEnv (hlc := hlc) (GF := GF) = intVecAdtEnv)
    {γt : LLBC.ThreadId}
    {i : FunSpecIdx (hlc := hlc) (GF := GF) (Eff := EmptyE) lp.toSymbolicProg}
    (hfd : i.fd = vecPushSig.toSymbolicStub)
    {ℓ_pl : LLBC.Loan} {a : PL.Addr} {xs_in : List Int} {x_arg : Int}
    {v_in_llbc : LLBC.Val} {ptrs_out : List PL.BlockId}
    (hsp_out : vecStackProp (xs_in ++ [x_arg]) ptrs_out)
    (hv_eq : i.arg_llbcs = [.borrowMut ℓ_pl v_in_llbc, .lit (.int x_arg)])
    (hshr_nil : i.shrArgs = []) :
    ⊢@{IProp GF}
      (ℓ_pl ↦addr a) -∗
      (a ↦slice [vecStackCell0 ptrs_out, vecStackCell1 ptrs_out, .lit (.int ((xs_in ++ [x_arg]).length : Int))]) -∗
      vecHeap 1 (xs_in ++ [x_arg]) ptrs_out -∗
      (|={E}=> i.Ψ_itree (.lit .unit,
        [@LLBCSharp.wrapBackClosure EmptyE [] [LLBCSharp.DataTy.adt "IntVec" (.list .int)] (fun _ => .ret (xs_in ++ [x_arg]))])) ={E}=∗
      funSpecPost γt E i (.val [.lit .unit]) := by
  iintro #Haddr Ha_sl Hheap Hwp
  iapply (extern_post_mut_0 (ρ := 0) (.lit .unit) (.lit .unit)
    (LLBCSharp.wrapBackClosure [] [LLBCSharp.DataTy.adt "IntVec" (.list .int)]
      (fun _ => .ret (xs_in ++ [x_arg])))
    (by simp [hfd, vecPushSig, LLBC.FunSig.toSymbolicStub])
    (by simp [hfd, vecPushSig, LLBC.FunSig.toSymbolicStub, LLBCSharp.FunDecl.hasMutSignature,
      LLBCSharp.Ty.hasMutBorrows, LLBCSharp.toSymbolicTy])
    (by simp [hfd, vecPushSig, LLBC.FunSig.toSymbolicStub, LLBCSharp.toSymbolicTy, LLBCSharp.Ty.sizeof]; try decide)
    rfl rfl
    (by simp [hfd, vecPushSig, LLBC.FunSig.toSymbolicStub, LLBCSharp.toSymbolicTy,
      LLBC.Val.sizeof, LLBCSharp.Ty.sizeof]; try decide)
    (by simp only [hfd, vecPushSig, LLBC.FunSig.toSymbolicStub, LLBCSharp.toSymbolicTy]
        exact TyMatchesLLBC.plain rfl (.unit))
    (by simp [hfd, vecPushSig, LLBC.FunSig.toSymbolicStub, LLBCSharp.toSymbolicTy]; rfl)) $$ [] Hwp [Ha_sl Hheap]
  · unfold LLBC.Iris.ownVal LLBC.Iris.HasValConcretizes LLBC.Iris.ownValCellsNoAddr
    isplit <;> ipureintro <;> trivial
  · rw [hfd, hv_eq, hshr_nil]
    dsimp only [vecPushSig, LLBC.FunSig.toSymbolicStub, LLBCSharp.toSymbolicTy,
      LLBCSharp.IrisWP.llbcLoansAt, LLBCSharp.IrisWP.shrTokAt,
      List.map, List.zip_cons_cons, List.zip_nil_left, List.flatMap, List.flatten, List.filter, List.append]
    simp only [beq_self_eq_true, ↓reduceIte, Bool.not_false]
    rw [show ([(ℓ_pl, LLBCSharp.Ty.adt intVecSpec)].append ([] : List (LLBC.Loan × LLBCSharp.Ty))) =
      [(ℓ_pl, LLBCSharp.Ty.adt intVecSpec)] from rfl]
    iapply (vecPopBack_concreteAbsInterpG hadt (xs_in ++ [x_arg]) ptrs_out hsp_out) $$ Haddr Ha_sl Hheap

private theorem vecPush_externFnBodySound_nil {hlc : HasLC} {st : Stuckness} {E : CoPset}
    {GF : BundledGFunctors} [LLBC.Iris.LLBCGS hlc GF] [HasMagicSpecs GF EmptyE]
    {lp : LinkedProg EmptyE}
    (hadt : LLBC.Iris.LLBCGS.adtEnv (hlc := hlc) (GF := GF) = intVecAdtEnv)
    {γt : LLBC.ThreadId}
    {i : FunSpecIdx (hlc := hlc) (GF := GF) (Eff := EmptyE) lp.toSymbolicProg}
    (hfd : i.fd = vecPushSig.toSymbolicStub)
    {ℓ_pl : LLBC.Loan} {a : PL.Addr}
    {xs : List Int} {x_arg : Int} {v_in_llbc : LLBC.Val}
    (hsp : vecStackProp xs [])
    (hv_eq : i.arg_llbcs = [.borrowMut ℓ_pl v_in_llbc, .lit (.int x_arg)])
    (hshr_nil : i.shrArgs = [])
    {calleeEnv : PL.Iris.VarEnv}
    {b_v b_x b_buf b_cap b_len b_cond b_newCap b_newBuf b_i b_srcPtr b_dstPtr b_val b_elemPtr b_newLen retBlock : PL.BlockId}
    (hv : calleeEnv "v" = some b_v) (hx : calleeEnv "x" = some b_x)
    (hbuf : calleeEnv "buf" = some b_buf) (hcap : calleeEnv "cap" = some b_cap)
    (hlen : calleeEnv "len" = some b_len) (hcond : calleeEnv "cond" = some b_cond)
    (hnbuf : calleeEnv "new_buf" = some b_newBuf) (helem : calleeEnv "elem_ptr" = some b_elemPtr)
    (hnl : calleeEnv "new_len" = some b_newLen) (hret : calleeEnv "ret" = some retBlock) :
    ⊢@{IProp GF}
      (ℓ_pl ↦addr a) -∗
      (retBlock ↦sz 1) -∗ (⟨retBlock, 0⟩ ↦slice [.bot]) -∗
      PL.Iris.ownBlocks
        [(b_v, [.ptr a]), (b_x, [.lit (.int x_arg)]), (b_buf, [.bot]), (b_cap, [.bot]),
         (b_len, [.bot]), (b_cond, [.bot]), (b_newCap, [.bot]), (b_newBuf, [.bot]),
         (b_i, [.bot]), (b_srcPtr, [.bot]), (b_dstPtr, [.bot]), (b_val, [.bot]),
         (b_elemPtr, [.bot]), (b_newLen, [.bot])] -∗
      (a ↦slice [vecStackCell0 [], vecStackCell1 [], .lit (.int (xs.length : Int))]) -∗
      (|={E}=> i.Ψ_itree (.lit .unit,
        [@LLBCSharp.wrapBackClosure EmptyE [] [LLBCSharp.DataTy.adt "IntVec" (.list .int)] (fun _ => .ret (xs ++ [x_arg]))])) -∗
      WP (PL.Iris.Expr.callWrap
          [b_v, b_x, b_buf, b_cap, b_len, b_cond, b_newCap, b_newBuf, b_i, b_srcPtr, b_dstPtr, b_val, b_elemPtr, b_newLen]
          retBlock 1 (PL.Iris.toRuntimeStmt calleeEnv vecPushPLDecl.body)) @ st ; E {{ funSpecPost γt E i }} := by
  rcases hsp with rfl
  iintro #Haddr Hret_sz Hret_sl Hown Ha_sl Hwp
  irevert Ha_sl; dsimp only [vecStackCell0, vecStackCell1, List.length]; iintro Ha_sl
  iapply _root_.Iris.wp_fupd
  iapply (wp_vecPush_pl_body_nil hv hx hbuf hcap hlen hcond hnbuf helem hnl hret)
    $$ Hret_sz Hret_sl Hown Ha_sl
  iintro %bi_new Hbi_new_sz Hslot Ha_back
  iapply _root_.Iris.BI.later_intro
  ihave Hbi_elems : ⟨bi_new, 0⟩ ↦slice vecCells ([] ++ [x_arg]) $$ [Hslot]
  · dsimp only [List.nil_append, vecCells, List.map]
    iapply (PL.Iris.pointsToSlice_singleton ⟨bi_new, 0⟩ (.own 1) _).mpr $$ Hslot
  ihave Hspare' : ∃ spare, ⌜spare.length = 1 - (([] : List Int) ++ [x_arg]).length⌝ ∗
      (⟨bi_new, (([] : List Int) ++ [x_arg]).length⟩ ↦slice spare) $$ []
  · iexists []; isplitl []; · ipureintro; simp
    · rw [PL.Iris.pointsToSlice_nil]; ipureintro; trivial
  have hsp_out : vecStackProp ([] ++ [x_arg]) [bi_new, 1] := ⟨Nat.le_refl 1, by simp⟩
  ihave Hheap' : vecHeap 1 ([] ++ [x_arg]) [bi_new, 1] $$ [Hbi_new_sz Hbi_elems Hspare']
  · iapply (vecHeap_buf 1 ([] ++ [x_arg]) bi_new 1 (Nat.le_refl 1) (by simp)) $$ Hbi_new_sz Hbi_elems Hspare'
  ihave Ha_back' : (a ↦slice [vecStackCell0 [bi_new, 1], vecStackCell1 [bi_new, 1], .lit (.int ((([] : List Int) ++ [x_arg]).length : Int))]) $$ [Ha_back]
  · dsimp only [vecStackCell0, vecStackCell1, List.nil_append, List.length]; iexact Ha_back
  iapply (vecPush_externFnBodySound_post hadt hfd hsp_out hv_eq hshr_nil) $$ Haddr Ha_back' Hheap' Hwp

private theorem vecPush_externFnBodySound_buf {hlc : HasLC} {st : Stuckness} {E : CoPset}
    {GF : BundledGFunctors} [LLBC.Iris.LLBCGS hlc GF] [HasMagicSpecs GF EmptyE]
    {lp : LinkedProg EmptyE}
    (hadt : LLBC.Iris.LLBCGS.adtEnv (hlc := hlc) (GF := GF) = intVecAdtEnv)
    {γt : LLBC.ThreadId}
    {i : FunSpecIdx (hlc := hlc) (GF := GF) (Eff := EmptyE) lp.toSymbolicProg}
    (hfd : i.fd = vecPushSig.toSymbolicStub)
    {ℓ_pl : LLBC.Loan} {a : PL.Addr}
    {xs : List Int} {x_arg : Int} {bi cap : PL.BlockId} {v_in_llbc : LLBC.Val}
    (hsp : vecStackProp xs [bi, cap])
    (hv_eq : i.arg_llbcs = [.borrowMut ℓ_pl v_in_llbc, .lit (.int x_arg)])
    (hshr_nil : i.shrArgs = [])
    {calleeEnv : PL.Iris.VarEnv}
    {b_v b_x b_buf b_cap b_len b_cond b_newCap b_newBuf b_i b_srcPtr b_dstPtr b_val b_elemPtr b_newLen retBlock : PL.BlockId}
    (hv : calleeEnv "v" = some b_v) (hx : calleeEnv "x" = some b_x)
    (hbuf : calleeEnv "buf" = some b_buf) (hcap : calleeEnv "cap" = some b_cap)
    (hlen : calleeEnv "len" = some b_len) (hcond : calleeEnv "cond" = some b_cond)
    (hnC : calleeEnv "new_cap" = some b_newCap) (hnbuf : calleeEnv "new_buf" = some b_newBuf)
    (hi : calleeEnv "i" = some b_i) (hsrc : calleeEnv "src_ptr" = some b_srcPtr)
    (hdst : calleeEnv "dst_ptr" = some b_dstPtr) (hval : calleeEnv "val" = some b_val)
    (helem : calleeEnv "elem_ptr" = some b_elemPtr) (hnl : calleeEnv "new_len" = some b_newLen)
    (hret : calleeEnv "ret" = some retBlock) :
    ⊢@{IProp GF}
      (ℓ_pl ↦addr a) -∗
      (retBlock ↦sz 1) -∗ (⟨retBlock, 0⟩ ↦slice [.bot]) -∗
      PL.Iris.ownBlocks
        [(b_v, [.ptr a]), (b_x, [.lit (.int x_arg)]), (b_buf, [.bot]), (b_cap, [.bot]),
         (b_len, [.bot]), (b_cond, [.bot]), (b_newCap, [.bot]), (b_newBuf, [.bot]),
         (b_i, [.bot]), (b_srcPtr, [.bot]), (b_dstPtr, [.bot]), (b_val, [.bot]),
         (b_elemPtr, [.bot]), (b_newLen, [.bot])] -∗
      (a ↦slice [vecStackCell0 [bi, cap], vecStackCell1 [bi, cap], .lit (.int (xs.length : Int))]) -∗
      vecHeap 1 xs [bi, cap] -∗
      (|={E}=> i.Ψ_itree (.lit .unit,
        [@LLBCSharp.wrapBackClosure EmptyE [] [LLBCSharp.DataTy.adt "IntVec" (.list .int)] (fun _ => .ret (xs ++ [x_arg]))])) -∗
      WP (PL.Iris.Expr.callWrap
          [b_v, b_x, b_buf, b_cap, b_len, b_cond, b_newCap, b_newBuf, b_i, b_srcPtr, b_dstPtr, b_val, b_elemPtr, b_newLen]
          retBlock 1 (PL.Iris.toRuntimeStmt calleeEnv vecPushPLDecl.body)) @ st ; E {{ funSpecPost γt E i }} := by
  rcases hsp with ⟨hcap_pos, hlen_le⟩
  iintro #Haddr Hret_sz Hret_sl Hown Ha_sl Hheap Hwp
  irevert Ha_sl; dsimp only [vecStackCell0, vecStackCell1]; iintro Ha_sl
  irevert Hheap; unfold vecHeap
  iintro ⟨_, Hbi_sz, Hbi_elems, %spare, %hspare, Hbi_spare⟩
  by_cases heq : xs.length = cap
  · iapply _root_.Iris.wp_fupd
    iapply (wp_vecPush_pl_body_grow hcap_pos heq hv hx hbuf hcap hlen hcond hnC hnbuf hi hsrc hdst hval helem hnl hret)
      $$ Hret_sz Hret_sl Hown Ha_sl Hbi_sz Hbi_elems
    iintro %bi_new Hbi_new_sz Hnew_pre Hnew_slot Hnew_spare Ha_back
    iapply _root_.Iris.BI.later_intro
    ihave Hbi_elems' : ⟨bi_new, 0⟩ ↦slice vecCells (xs ++ [x_arg]) $$ [Hnew_pre Hnew_slot]
    · rw [show vecCells (xs ++ [x_arg]) = vecCells xs ++ [.lit (.int x_arg)] by simp [vecCells]]
      iapply (PL.Iris.pointsToSlice_append ⟨bi_new, 0⟩ (.own 1)
        (vecCells xs) [.lit (.int x_arg)]).mpr
      isplitl [Hnew_pre]; · iexact Hnew_pre
      · rw [show (⟨bi_new, 0⟩ : PL.Addr).shift (vecCells xs).length =
            ⟨bi_new, xs.length⟩ by simp [PL.Addr.shift, vecCells_length]]
        iapply (PL.Iris.pointsToSlice_singleton ⟨bi_new, xs.length⟩ (.own 1) _).mpr $$ Hnew_slot
    ihave Hspare' : ∃ spare', ⌜spare'.length = 2 * cap - (xs ++ [x_arg]).length⌝ ∗
        (⟨bi_new, (xs ++ [x_arg]).length⟩ ↦slice spare') $$ [Hnew_spare]
    · iexists (List.replicate (2 * cap - (xs.length + 1)) PL.Cell.bot)
      isplitl []; · ipureintro; simp [List.length_replicate]
      · rw [show (xs ++ [x_arg]).length = xs.length + 1 by simp]; iexact Hnew_spare
    have hcap2 : 1 ≤ 2 * cap := Nat.le_trans hcap_pos (Nat.le_mul_of_pos_left cap (by decide))
    have hlen2 : (xs ++ [x_arg]).length ≤ 2 * cap := by
      rw [List.length_append, List.length_singleton, heq]
      calc cap + 1 ≤ cap + cap := Nat.add_le_add_left hcap_pos cap
        _ = 2 * cap := (Nat.two_mul cap).symm
    have hsp_out : vecStackProp (xs ++ [x_arg]) [bi_new, 2 * cap] := ⟨hcap2, hlen2⟩
    ihave Hheap' : vecHeap 1 (xs ++ [x_arg]) [bi_new, 2 * cap] $$ [Hbi_new_sz Hbi_elems' Hspare']
    · iapply (vecHeap_buf 1 (xs ++ [x_arg]) bi_new (2 * cap) hcap2 hlen2)
        $$ Hbi_new_sz Hbi_elems' Hspare'
    ihave Ha_back' : (a ↦slice [vecStackCell0 [bi_new, 2 * cap], vecStackCell1 [bi_new, 2 * cap],
        .lit (.int ((xs ++ [x_arg]).length : Int))]) $$ [Ha_back]
    · dsimp only [vecStackCell0, vecStackCell1]; rw [show (xs ++ [x_arg]).length = xs.length + 1 by simp]; iexact Ha_back
    iapply (vecPush_externFnBodySound_post hadt hfd hsp_out hv_eq hshr_nil) $$ Haddr Ha_back' Hheap' Hwp
  · have hlt : xs.length < cap := Nat.lt_of_le_of_ne hlen_le heq
    cases spare with
    | nil =>
      simp at hspare
      exact absurd (Nat.le_antisymm hlen_le (Nat.sub_eq_zero_iff_le.mp hspare.symm)) heq
    | cons c_slot spare' =>
      have hcons := PL.Iris.pointsToSlice_cons (GF := GF) ⟨bi, xs.length⟩ (.own 1) c_slot spare'
      irevert Hbi_spare; rw [hcons]; iintro ⟨Hslot, Hbi_spare'⟩
      iapply _root_.Iris.wp_fupd
      iapply (wp_vecPush_pl_body_spare hlt hv hx hbuf hcap hlen hcond helem hnl hret)
        $$ Hret_sz Hret_sl Hown Ha_sl Hslot
      iintro Hslot Ha_back
      iapply _root_.Iris.BI.later_intro
      ihave Hbi_elems' : ⟨bi, 0⟩ ↦slice vecCells (xs ++ [x_arg]) $$ [Hbi_elems Hslot]
      · rw [show vecCells (xs ++ [x_arg]) = vecCells xs ++ [.lit (.int x_arg)] by simp [vecCells]]
        iapply (PL.Iris.pointsToSlice_append ⟨bi, 0⟩ (.own 1)
          (vecCells xs) [.lit (.int x_arg)]).mpr
        isplitl [Hbi_elems]; · iexact Hbi_elems
        · rw [show (⟨bi, 0⟩ : PL.Addr).shift (vecCells xs).length =
              ⟨bi, xs.length⟩ by simp [PL.Addr.shift, vecCells_length]]
          iapply (PL.Iris.pointsToSlice_singleton ⟨bi, xs.length⟩ (.own 1) _).mpr $$ Hslot
      ihave Hspare' : ∃ spare'', ⌜spare''.length = cap - (xs ++ [x_arg]).length⌝ ∗
          (⟨bi, (xs ++ [x_arg]).length⟩ ↦slice spare'') $$ [Hbi_spare']
      · iexists spare'
        isplitl []
        · ipureintro
          simp only [List.length_cons] at hspare
          rw [List.length_append, List.length_singleton, ← Nat.sub_sub, ← hspare, Nat.add_sub_cancel]
        · rw [show (xs ++ [x_arg]).length = xs.length + 1 by simp,
              show (⟨bi, xs.length + 1⟩ : PL.Addr) = (⟨bi, xs.length⟩ : PL.Addr).shift 1 from rfl]
          iexact Hbi_spare'
      have hlen' : (xs ++ [x_arg]).length ≤ cap := by
        rw [List.length_append, List.length_singleton]; exact hlt
      have hsp_out : vecStackProp (xs ++ [x_arg]) [bi, cap] := ⟨hcap_pos, hlen'⟩
      ihave Hheap' : vecHeap 1 (xs ++ [x_arg]) [bi, cap] $$ [Hbi_sz Hbi_elems' Hspare']
      · iapply (vecHeap_buf 1 (xs ++ [x_arg]) bi cap hcap_pos hlen')
          $$ Hbi_sz Hbi_elems' Hspare'
      ihave Ha_back' : (a ↦slice [vecStackCell0 [bi, cap], vecStackCell1 [bi, cap],
          .lit (.int ((xs ++ [x_arg]).length : Int))]) $$ [Ha_back]
      · dsimp only [vecStackCell0, vecStackCell1]; rw [show (xs ++ [x_arg]).length = xs.length + 1 by simp]; iexact Ha_back
      iapply (vecPush_externFnBodySound_post hadt hfd hsp_out hv_eq hshr_nil) $$ Haddr Ha_back' Hheap' Hwp

theorem vecPush_externFnBodySound {hlc : HasLC} {st : Stuckness}
    {GF : BundledGFunctors} [instBase : LLBC.Iris.LLBCBaseGS hlc GF]
    {lp : LinkedProg EmptyE}
    (hadt : lp.adtEnv (hlc := hlc) (GF := GF) = intVecAdtEnv)
    (hfind : lp.fnEnv "vec_push" = some vecPushExtern.fSem) :
    ExternFnBodySound st (fun _ => MagicSpecs.empty (hlc := hlc) (GF := GF)) lp vecPushExtern := by
  refine externFnBodySound_binary_mut_plain (hlc := hlc) (st := st) (GF := GF)
    (MSpecs := fun _ => MagicSpecs.empty) (ef := vecPushExtern) (fLean := vecPushFn) hfind (hbody := ?_)
  intro instGS γt E hsub i hi_fn hfd xs x_arg ℓ_pl v_in_llbc a vs_x v_x
    hvs_eq hv_eq hhvs_eq hshr_nil hp_in hp_x
    calleeEnv b_v b_x localBlocks' retBlock hlb hlu
  letI := instGS
  let instPLGS : PL.Iris.PLGS hlc GF := instGS.toLLBCBaseGS.toPLGS
  let instInv : _root_.Iris.InvGS_gen hlc GF := instGS.toLLBCBaseGS.toPLGS.invGS
  letI : HasMagicSpecs GF EmptyE := { mspecs := @MagicSpecs.empty hlc GF instBase.toPLGS.invGS EmptyE }
  have hpl_eq : instPLGS = instBase.toPLGS := rfl
  have hinv_eq : instInv = instBase.toPLGS.invGS := rfl
  change List Int at xs
  change Int at x_arg
  rcases localBlocks' with _ | ⟨b_buf, _ | ⟨b_cap, _ | ⟨b_len, _ | ⟨b_cond, _ | ⟨b_newCap, _ |
    ⟨b_newBuf, _ | ⟨b_i, _ | ⟨b_srcPtr, _ | ⟨b_dstPtr, _ | ⟨b_val, _ | ⟨b_elemPtr, _ | ⟨b_newLen, _ | _⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩ <;> try cases hlb
  have hv : calleeEnv "v" = some b_v := by simpa [vecPushExtern, ExternFun.ofFnLean, vecPushPLDecl, PL.lookupVarBlock] using hlu "v"
  have hx : calleeEnv "x" = some b_x := by simpa [vecPushExtern, ExternFun.ofFnLean, vecPushPLDecl, PL.lookupVarBlock] using hlu "x"
  have hbuf : calleeEnv "buf" = some b_buf := by simpa [vecPushExtern, ExternFun.ofFnLean, vecPushPLDecl, PL.lookupVarBlock] using hlu "buf"
  have hcap : calleeEnv "cap" = some b_cap := by simpa [vecPushExtern, ExternFun.ofFnLean, vecPushPLDecl, PL.lookupVarBlock] using hlu "cap"
  have hlen : calleeEnv "len" = some b_len := by simpa [vecPushExtern, ExternFun.ofFnLean, vecPushPLDecl, PL.lookupVarBlock] using hlu "len"
  have hcond : calleeEnv "cond" = some b_cond := by simpa [vecPushExtern, ExternFun.ofFnLean, vecPushPLDecl, PL.lookupVarBlock] using hlu "cond"
  have hnC : calleeEnv "new_cap" = some b_newCap := by simpa [vecPushExtern, ExternFun.ofFnLean, vecPushPLDecl, PL.lookupVarBlock] using hlu "new_cap"
  have hnbuf : calleeEnv "new_buf" = some b_newBuf := by simpa [vecPushExtern, ExternFun.ofFnLean, vecPushPLDecl, PL.lookupVarBlock] using hlu "new_buf"
  have hi : calleeEnv "i" = some b_i := by simpa [vecPushExtern, ExternFun.ofFnLean, vecPushPLDecl, PL.lookupVarBlock] using hlu "i"
  have hsrc : calleeEnv "src_ptr" = some b_srcPtr := by simpa [vecPushExtern, ExternFun.ofFnLean, vecPushPLDecl, PL.lookupVarBlock] using hlu "src_ptr"
  have hdst : calleeEnv "dst_ptr" = some b_dstPtr := by simpa [vecPushExtern, ExternFun.ofFnLean, vecPushPLDecl, PL.lookupVarBlock] using hlu "dst_ptr"
  have hval : calleeEnv "val" = some b_val := by simpa [vecPushExtern, ExternFun.ofFnLean, vecPushPLDecl, PL.lookupVarBlock] using hlu "val"
  have helem : calleeEnv "elem_ptr" = some b_elemPtr := by simpa [vecPushExtern, ExternFun.ofFnLean, vecPushPLDecl, PL.lookupVarBlock] using hlu "elem_ptr"
  have hnl : calleeEnv "new_len" = some b_newLen := by simpa [vecPushExtern, ExternFun.ofFnLean, vecPushPLDecl, PL.lookupVarBlock] using hlu "new_len"
  have hret : calleeEnv "ret" = some retBlock := by simpa [vecPushExtern, ExternFun.ofFnLean, vecPushPLDecl, PL.lookupVarBlock] using hlu "ret"
  cases hp_x
  have hbase_eq : instGS.toLLBCBaseGS.toLLBCBaseGpreS = instBase.toLLBCBaseGpreS := rfl
  iintro _ _ #Haddr Hcells_v Hown_x Hwp Hret_sz Hret_sl Hb_v_sz Hb_v_sl Hb_x_sz Hb_x_sl Hlocs
  ihave #Haddr : (@LLBC.Iris.loanAddrTok hlc GF
      (inferInstance : LLBC.Iris.LLBCGS hlc GF).toLLBCBaseGS.toLLBCBaseGpreS ℓ_pl a) $$ []
  · iapply (addr_base_cast instBase.toLLBCBaseGpreS _ hbase_eq.symm) $$ Haddr
  irevert Hown_x; unfold LLBC.Iris.ownVal
  dsimp only [LLBC.Iris.HasValConcretizes, LLBC.Iris.ownValCellsNoAddr, PL.compileLit]
  iintro ⟨%hvs_x, _⟩; subst hvs_x
  ihave Hpl :
      ((retBlock ↦sz 1) ∗ (⟨retBlock, 0⟩ ↦slice [.bot]) ∗
       PL.Iris.ownBlocks
         [(b_v, [.ptr a]), (b_x, [.lit (.int x_arg)]), (b_buf, [.bot]), (b_cap, [.bot]),
          (b_len, [.bot]), (b_cond, [.bot]), (b_newCap, [.bot]), (b_newBuf, [.bot]),
          (b_i, [.bot]), (b_srcPtr, [.bot]), (b_dstPtr, [.bot]), (b_val, [.bot]),
          (b_elemPtr, [.bot]), (b_newLen, [.bot])]) $$
      [Hret_sz Hret_sl Hb_v_sz Hb_v_sl Hb_x_sz Hb_x_sl Hlocs]
  · rw [hpl_eq, show vecPushExtern.plDecl.retSz = 1 from rfl]
    dsimp only [vecPushExtern, ExternFun.ofFnLean, vecPushPLDecl, List.zipWith, List.map, List.replicate,
      PL.compileLit]
    simp only [PL.Iris.ownBlocks_cons, PL.Iris.ownBlocks_nil, List.zip_cons_cons, List.zip_nil_left,
      List.length_singleton]
    iframe Hret_sz Hret_sl Hb_v_sz Hb_v_sl Hb_x_sz Hb_x_sl Hlocs
  icases Hpl with ⟨Hret_sz, Hret_sl, Hown⟩
  irevert Hwp
  dsimp only [vecPushFn, wpPureWith]
  try erw [cast_eq]
  erw [wpWith_ret, vecPush_wrapReturnData]
  iintro Hwp
  ihave Hwp : (|={E}=> i.Ψ_itree (.lit .unit,
      [@LLBCSharp.wrapBackClosure EmptyE [] [LLBCSharp.DataTy.adt "IntVec" (.list .int)]
        (fun _ => .ret (xs ++ [x_arg]))])) $$ [Hwp]
  · iapply (fupd_inv_cast _ _ hinv_eq.symm) $$ Hwp
  dsimp only [vecPushExtern, ExternFun.ofFnLean]
  rw [show vecPushPLDecl.retSz = 1 from rfl]
  icases (ownValCells_intVec_elim (hlc := hlc) (GF := GF) hadt hp_in) $$ Hcells_v
    with ⟨%ptrs, %hsp, Ha_sl, Hheap⟩
  iapply LLBC.Iris.lwp_of_wp
  cases ptrs with
  | nil =>
    iapply (vecPush_externFnBodySound_nil (b_newCap := b_newCap) (b_i := b_i)
        (b_srcPtr := b_srcPtr) (b_dstPtr := b_dstPtr) (b_val := b_val)
        hadt hfd hsp hv_eq hshr_nil hv hx hbuf hcap hlen hcond hnbuf helem hnl hret)
      $$ Haddr Hret_sz Hret_sl Hown Ha_sl Hwp
  | cons bi tl =>
    cases tl with
    | nil => cases hsp
    | cons cap tl2 =>
      cases tl2 with
      | nil =>
        iapply (vecPush_externFnBodySound_buf hadt hfd hsp hv_eq hshr_nil
            hv hx hbuf hcap hlen hcond hnC hnbuf hi hsrc hdst hval helem hnl hret)
          $$ Haddr Hret_sz Hret_sl Hown Ha_sl Hheap Hwp
      | cons _ _ => cases hsp

private theorem vecCells_zipper {hlc : HasLC} {GF : BundledGFunctors} [PL.Iris.PLGS hlc GF]
    (dq : DFrac) (bi : PL.BlockId) :
    ∀ (xs : List Int) (off k : Nat) (hk : k < xs.length),
      (⟨bi, off⟩ ↦slice{dq} vecCells xs : IProp GF) ⊢
        (⟨bi, off + k⟩ ↦cell{dq} .lit (.int (xs[k]'hk))) ∗
        (∀ x' : Int,
          (⟨bi, off + k⟩ ↦cell{dq} .lit (.int x')) -∗
            (⟨bi, off⟩ ↦slice{dq} vecCells (xs.set k x'))) := by
  intro xs
  induction xs with
  | nil => intro _ _ hk; cases hk
  | cons y ys ih =>
    intro off k hk
    cases k with
    | zero =>
      dsimp only [vecCells, List.map, List.getElem_cons_zero, List.set_cons_zero]
      rw [PL.Iris.pointsToSlice_cons]
      iintro ⟨H0, Hrest⟩
      rw [Nat.add_zero]
      isplitl [H0]; · iexact H0
      · iintro %x' H0'
        rw [PL.Iris.pointsToSlice_cons]
        isplitl [H0']; · iexact H0'
        · iexact Hrest
    | succ k' =>
      have hk' : k' < ys.length := Nat.lt_of_succ_lt_succ hk
      have hcells : vecCells (y :: ys) =
          PL.Cell.lit (.int y) :: vecCells ys := rfl
      rw [hcells, List.getElem_cons_succ, PL.Iris.pointsToSlice_cons]
      iintro ⟨H0, Hrest⟩
      irevert Hrest
      rw [show (⟨bi, off⟩ : PL.Addr).shift 1 = ⟨bi, off + 1⟩ from rfl]
      iintro Hrest
      icases (ih (off + 1) k' hk') $$ Hrest with ⟨Hk, Hclose⟩
      rw [show off + (k' + 1) = off + 1 + k' by omega]
      isplitl [Hk]; · iexact Hk
      · iintro %x' Hk'
        rw [List.set_cons_succ,
          show vecCells (y :: ys.set k' x') =
            PL.Cell.lit (.int y) :: vecCells (ys.set k' x') from rfl,
          PL.Iris.pointsToSlice_cons]
        isplitl [H0]; · iexact H0
        · rw [show (⟨bi, off⟩ : PL.Addr).shift 1 = ⟨bi, off + 1⟩ from rfl]
          iapply Hclose $$ Hk'

theorem wp_vecIndexBody_neg {hlc : HasLC} {st : Stuckness} {E : CoPset}
    {GF : BundledGFunctors} [PL.Iris.PLGS hlc GF]
    {calleeEnv : PL.Iris.VarEnv} {b_v b_idx b_cond b_len b_buf retBlock : PL.BlockId}
    {a : PL.Addr} {idx : Int} (hneg : idx < 0)
    {Φ : PL.Iris.RtVal → IProp GF}
    (hidx : calleeEnv "idx" = some b_idx) (hcond : calleeEnv "cond" = some b_cond) :
    ⊢@{IProp GF}
      (retBlock ↦sz 1) -∗ (⟨retBlock, 0⟩ ↦slice [.bot]) -∗
      PL.Iris.ownBlocks
        [(b_v, [.ptr a]), (b_idx, [.lit (.int idx)]),
         (b_cond, [.bot]), (b_len, [.bot]), (b_buf, [.bot])] -∗
      ▷ Φ (.eff .panic) -∗
      WP (PL.Iris.Expr.callWrap [b_v, b_idx, b_cond, b_len, b_buf] retBlock 1
          (PL.Iris.toRuntimeStmt calleeEnv vecIndexBodyPL)) @ st ; E {{ Φ }} := by
  simp only [PL.Iris.ownBlocks_cons, PL.Iris.ownBlocks_nil, List.length]
  iintro _ _ ⟨_, _, _, Hbidx_sl, _, Hbcond_sl, _, _, _, _, _⟩ HΦ
  dsimp only [vecIndexBodyPL, PL.Iris.toRuntimeStmt, PL.Iris.toRuntimeRval,
    PL.Iris.toRuntimeOperand, PL.Iris.toRuntimePlace]
  rw [hidx, hcond]; dsimp only
  pl_steps
  try dsimp only [PL.Iris.evalBinOp]
  simp only [show idx ≤ (-1 : Int) from by omega, ↓reduceIte]
  pl_steps
  iapply PL.Iris.wp_callWrap_panic $$ HΦ

theorem wp_vecIndexBody_oob {hlc : HasLC} {st : Stuckness} {E : CoPset}
    {GF : BundledGFunctors} [PL.Iris.PLGS hlc GF]
    {calleeEnv : PL.Iris.VarEnv} {b_v b_idx b_cond b_len b_buf retBlock : PL.BlockId}
    {a : PL.Addr} {q : Qp} {len_xs : Nat} {idx : Int}
    (hnonneg : 0 ≤ idx) (hoob : (len_xs : Int) ≤ idx)
    {Φ : PL.Iris.RtVal → IProp GF}
    (hv : calleeEnv "v" = some b_v) (hidx : calleeEnv "idx" = some b_idx)
    (hcond : calleeEnv "cond" = some b_cond) (hlen : calleeEnv "len" = some b_len) :
    ⊢@{IProp GF}
      (retBlock ↦sz 1) -∗ (⟨retBlock, 0⟩ ↦slice [.bot]) -∗
      PL.Iris.ownBlocks
        [(b_v, [.ptr a]), (b_idx, [.lit (.int idx)]),
         (b_cond, [.bot]), (b_len, [.bot]), (b_buf, [.bot])] -∗
      (a.shift 2 ↦cell{.own q} .lit (.int (len_xs : Int))) -∗
      ▷ Φ (.eff .panic) -∗
      WP (PL.Iris.Expr.callWrap [b_v, b_idx, b_cond, b_len, b_buf] retBlock 1
          (PL.Iris.toRuntimeStmt calleeEnv vecIndexBodyPL)) @ st ; E {{ Φ }} := by
  simp only [PL.Iris.ownBlocks_cons, PL.Iris.ownBlocks_nil, List.length]
  iintro _ _ ⟨_, Hbv_sl, _, Hbidx_sl, _, Hbcond_sl, _, Hblen_sl, _, _, _⟩ Ha2 HΦ
  dsimp only [vecIndexBodyPL, PL.Iris.toRuntimeStmt, PL.Iris.toRuntimeRval,
    PL.Iris.toRuntimeOperand, PL.Iris.toRuntimePlace]
  rw [hv, hidx, hcond, hlen]; dsimp only
  pl_steps
  try dsimp only [PL.Iris.evalBinOp]
  simp only [show ¬(idx ≤ (-1 : Int)) from by omega, ↓reduceIte]
  pl_steps
  try dsimp only [PL.Iris.evalBinOp]
  simp only [hoob, ↓reduceIte]
  pl_steps
  iapply PL.Iris.wp_callWrap_panic $$ HΦ

theorem wp_vecIndexBody_ok {hlc : HasLC} {st : Stuckness} {E : CoPset}
    {GF : BundledGFunctors} [PL.Iris.PLGS hlc GF]
    {calleeEnv : PL.Iris.VarEnv} {b_v b_idx b_cond b_len b_buf retBlock bi : PL.BlockId}
    {a : PL.Addr} {q : Qp} {len_xs : Nat} {idx : Int}
    (hnonneg : 0 ≤ idx) (hlt : idx < (len_xs : Int))
    {Φ : PL.Iris.RtVal → IProp GF}
    (hv : calleeEnv "v" = some b_v) (hidx : calleeEnv "idx" = some b_idx)
    (hcond : calleeEnv "cond" = some b_cond) (hlen : calleeEnv "len" = some b_len)
    (hbuf : calleeEnv "buf" = some b_buf) (hret : calleeEnv "ret" = some retBlock) :
    ⊢@{IProp GF}
      (retBlock ↦sz 1) -∗ (⟨retBlock, 0⟩ ↦slice [.bot]) -∗
      PL.Iris.ownBlocks
        [(b_v, [.ptr a]), (b_idx, [.lit (.int idx)]),
         (b_cond, [.bot]), (b_len, [.bot]), (b_buf, [.bot])] -∗
      (a ↦cell{.own q} .ptr ⟨bi, 0⟩) -∗
      (a.shift 2 ↦cell{.own q} .lit (.int (len_xs : Int))) -∗
      ((a ↦cell{.own q} .ptr ⟨bi, 0⟩) -∗
        (a.shift 2 ↦cell{.own q} .lit (.int (len_xs : Int))) -∗
        ▷ Φ (.val [.ptr ⟨bi, idx.toNat⟩])) -∗
      WP (PL.Iris.Expr.callWrap [b_v, b_idx, b_cond, b_len, b_buf] retBlock 1
          (PL.Iris.toRuntimeStmt calleeEnv vecIndexBodyPL)) @ st ; E {{ Φ }} := by
  simp only [PL.Iris.ownBlocks_cons, PL.Iris.ownBlocks_nil, List.length]
  iintro Hret_sz Hret_sl ⟨Hbv_sz, Hbv_sl, Hbidx_sz, Hbidx_sl, Hbcond_sz, Hbcond_sl,
    Hblen_sz, Hblen_sl, Hbbuf_sz, Hbbuf_sl, _⟩ Ha0 Ha2 HΦ
  dsimp only [vecIndexBodyPL, PL.Iris.toRuntimeStmt, PL.Iris.toRuntimeRval,
    PL.Iris.toRuntimeOperand, PL.Iris.toRuntimePlace]
  rw [hv, hidx, hcond, hlen, hbuf, hret]; dsimp only
  pl_steps
  try dsimp only [PL.Iris.evalBinOp]
  simp only [show ¬(idx ≤ (-1 : Int)) from by omega, ↓reduceIte]
  pl_steps
  try dsimp only [PL.Iris.evalBinOp]
  simp only [show ¬((len_xs : Int) ≤ idx) from by omega, ↓reduceIte]
  pl_steps
  try rw [PL.Addr.shift_zero]
  pl_steps
  rw [show (⟨bi, 0⟩ : PL.Addr).shift idx.toNat = ⟨bi, idx.toNat⟩ by simp [PL.Addr.shift]]
  pl_steps
  iapply HΦ $$ Ha0 Ha2

private theorem vecIndexBack_restore {hlc : HasLC}
    {GF : BundledGFunctors} [LLBC.Iris.LLBCGS hlc GF]
    (hadt : LLBC.Iris.LLBCGS.adtEnv (hlc := hlc) (GF := GF) = intVecAdtEnv)
    {γt : LLBC.ThreadId}
    {ℓ_pl ℓ_out : LLBC.Loan} {F : PosFrac} {q : Qp}
    {a : PL.Addr} {bi cap : PL.BlockId} {xs : List Int} {k : Nat} (hk : k < xs.length)
    (hcap : 1 ≤ cap) (hlen : xs.length ≤ cap) :
    ⊢@{IProp GF}
      (ℓ_pl ↦addr a) -∗
      (LLBC.Iris.shrLoanTok γt ℓ_pl q
          (.adtShr intVecSpec (LLBC.toModelVal (.list .int) xs) (LLBC.toModelVal (.list .nat) [bi, cap])) -∗
        shrLoanTokFrac γt ℓ_pl F.toShrFrac
          (.adtShr intVecSpec (LLBC.toModelVal (.list .int) xs) (LLBC.toModelVal (.list .nat) [bi, cap]))) -∗
      (ℓ_out ↦addr ⟨bi, k⟩) -∗
      (⟨bi, k⟩ ↦cell{.own q.half} .lit (.int (xs[k]'hk))) -∗
      (a ↦slice{.own q} [vecStackCell0 [bi, cap], vecStackCell1 [bi, cap], .lit (.int (xs.length : Int))]) -∗
      (bi ↦sz{.own q} cap) -∗
      (∀ x' : Int, (⟨bi, k⟩ ↦cell{.own q} .lit (.int x')) -∗
        (⟨bi, 0⟩ ↦slice{.own q} vecCells (xs.set k x'))) -∗
      (∃ spare, ⌜spare.length = cap - xs.length⌝ ∗ (⟨bi, xs.length⟩ ↦slice{.own q} spare)) -∗
      rawShrTokBag γt [(ℓ_out, (PosFrac.const q.half).toShrFrac, .lit (.int (xs[k]'hk)))] -∗
      rawShrTokBag γt [(ℓ_pl, F.toShrFrac,
        .adtShr intVecSpec (LLBC.toModelVal (.list .int) xs) (LLBC.toModelVal (.list .nat) [bi, cap]))] := by
  iintro #Haddr Hrem #Haddr_out Hcell_2 Ha_sl Hbi_sz Hclose Hbi_spare Hshr_in
  irevert Hshr_in
  unfold rawShrTokBag rawShrTok
  iintro ⟨⟨%a_out, Htok_out, #Haddr_out'⟩, _⟩
  irevert Htok_out
  rw [PosFrac.const_toShrFrac, (shrLoanTokFrac_const_equiv γt ℓ_out q.half (.lit (.int (xs[k]'hk)))).to_eq]
  unfold LLBC.Iris.shrLoanTok
  iintro ⟨%a_out2, #Haddr_out2, Hcell_out⟩
  icases (LLBC.Iris.loanAddrTok_agree_wand) $$ Haddr_out Haddr_out2 with %ha_eq; subst ha_eq
  irevert Hcell_out; rw [LLBC.Iris.shrValCells.eq_def]; dsimp only [PL.compileLit]; iintro Hcell_1
  ihave Hcell_q : ⟨bi, k⟩ ↦cell{.own q} .lit (.int (xs[k]'hk)) $$ [Hcell_1 Hcell_2]
  · have hcell_split := @Iris.Fractional.fractional _ _ _
      (PL.Iris.instFractionalPointsToCell (GF := GF) ⟨bi, k⟩ (.lit (.int (xs[k]'hk)))) q.half q.half
    rw [Qp.half_add_half q] at hcell_split
    iapply hcell_split.mpr
    isplitl [Hcell_1]; · iexact Hcell_1
    · iexact Hcell_2
  ihave Hbi_elems : ⟨bi, 0⟩ ↦slice{.own q} vecCells xs $$ [Hcell_q Hclose]
  · ihave Htmp : ⟨bi, 0⟩ ↦slice{.own q} vecCells (xs.set k (xs[k]'hk)) $$ [Hcell_q Hclose]
    · iapply Hclose $$ Hcell_q
    · irevert Htmp; rw [List.set_getElem_self hk]; iintro Htmp; iexact Htmp
  ihave Hheap : vecHeap q xs [bi, cap] $$ [Hbi_sz Hbi_elems Hbi_spare]
  · iapply (vecHeap_buf q xs bi cap hcap hlen) $$ Hbi_sz Hbi_elems Hbi_spare
  dsimp only [rawShrTokBag, rawShrTok]
  isplitl [Hrem Ha_sl Hheap]
  · iexists a
    isplitl [Hrem Ha_sl Hheap]
    · iapply Hrem; iexists a; iframe Haddr
      iapply (shrValCells_intVec_intro hadt (show vecStackProp xs [bi, cap] from ⟨hcap, hlen⟩)) $$ Ha_sl Hheap
    · iexact Haddr
  · ipureintro; trivial

private theorem vecIndexBack_concreteAbsInterpG {hlc : HasLC} {E : CoPset}
    {GF : BundledGFunctors} [LLBC.Iris.LLBCGS hlc GF] [HasMagicSpecs GF EmptyE]
    (hadt : LLBC.Iris.LLBCGS.adtEnv (hlc := hlc) (GF := GF) = intVecAdtEnv)
    {γt : LLBC.ThreadId}
    {ℓ_pl ℓ_out : LLBC.Loan} {F : PosFrac} {q : Qp}
    {a : PL.Addr} {bi cap : PL.BlockId} {xs : List Int} {k : Nat} (hk : k < xs.length)
    (hcap : 1 ≤ cap) (hlen : xs.length ≤ cap) :
    ⊢@{IProp GF}
      (ℓ_pl ↦addr a) -∗
      (LLBC.Iris.shrLoanTok γt ℓ_pl q
          (.adtShr intVecSpec (LLBC.toModelVal (.list .int) xs) (LLBC.toModelVal (.list .nat) [bi, cap])) -∗
        shrLoanTokFrac γt ℓ_pl F.toShrFrac
          (.adtShr intVecSpec (LLBC.toModelVal (.list .int) xs) (LLBC.toModelVal (.list .nat) [bi, cap]))) -∗
      (ℓ_out ↦addr ⟨bi, k⟩) -∗
      (⟨bi, k⟩ ↦cell{.own q.half} .lit (.int (xs[k]'hk))) -∗
      (a ↦slice{.own q} [vecStackCell0 [bi, cap], vecStackCell1 [bi, cap], .lit (.int (xs.length : Int))]) -∗
      (bi ↦sz{.own q} cap) -∗
      (∀ x' : Int, (⟨bi, k⟩ ↦cell{.own q} .lit (.int x')) -∗
        (⟨bi, 0⟩ ↦slice{.own q} vecCells (xs.set k x'))) -∗
      (∃ spare, ⌜spare.length = cap - xs.length⌝ ∗ (⟨bi, xs.length⟩ ↦slice{.own q} spare)) -∗
      ConcreteAbsInterpG (Eff := EmptyE) γt E [] []
        [(ℓ_out, (PosFrac.const q.half).toShrFrac, .lit (.int (xs[k]'hk)))]
        [(ℓ_pl, F.toShrFrac,
          .adtShr intVecSpec (LLBC.toModelVal (.list .int) xs) (LLBC.toModelVal (.list .nat) [bi, cap]))]
        unitBackITree Bool.true := by
  iintro #Haddr Hrem #Haddr_out Hcell_2 Ha_sl Hbi_sz Hclose Hbi_spare
  dsimp only [ConcreteAbsInterpG]
  isplit
  · iintro _ Hshr_in; imodintro
    iapply (vecIndexBack_restore hadt hk hcap hlen) $$ Haddr Hrem Haddr_out Hcell_2 Ha_sl Hbi_sz Hclose Hbi_spare Hshr_in
  · iintro %loanHVs %Φ_panic %Ψ %hlen_l Hwp_b _ Hshr_in
    have hnil_l : loanHVs = [] := List.eq_nil_of_length_eq_zero hlen_l
    subst hnil_l
    irevert Hwp_b; dsimp only [unitBackITree, wpMWith]; rw [wpWith_ret]; iintro Hwp_b
    imod Hwp_b; imodintro
    iexists []; isplitl []; · ipureintro; rfl
    iframe Hwp_b
    isplitl []; · rw [absMutBorrowOutputs.eq_def]; dsimp only; ipureintro; trivial
    · iapply (vecIndexBack_restore hadt hk hcap hlen) $$ Haddr Hrem Haddr_out Hcell_2 Ha_sl Hbi_sz Hclose Hbi_spare Hshr_in

private theorem vecIndex_wrapReturnData (r : Int) :
    LLBCSharp.wrapReturnData (E := EmptyE) vecIndexSig.toSymbolicStub r =
      (LLBCSharp.DataVal.lit (.int r), ([] : List (LLBCSharp.BackClosure EmptyE))) := by
  unfold LLBCSharp.wrapReturnData
  split
  · rename_i hpos; cases hpos
  · dsimp only [LLBCSharp.toDataVal]; erw [cast_eq]; rfl

private theorem vecIndex_externFnBodySound_ok {hlc : HasLC} {st : Stuckness} {E : CoPset}
    {GF : BundledGFunctors} [LLBC.Iris.LLBCGS hlc GF] [HasMagicSpecs GF EmptyE]
    {lp : LinkedProg EmptyE}
    (hadt : LLBC.Iris.LLBCGS.adtEnv (hlc := hlc) (GF := GF) = intVecAdtEnv)
    {γt : LLBC.ThreadId}
    {i : FunSpecIdx (hlc := hlc) (GF := GF) (Eff := EmptyE) lp.toSymbolicProg}
    (hfd : i.fd = vecIndexSig.toSymbolicStub)
    {ℓ_pl : LLBC.Loan} {F : PosFrac} {q : Qp} {a : PL.Addr}
    {xs : List Int} {idx : Int} {bi cap : PL.BlockId}
    (hnonneg : 0 ≤ idx) (hlt : idx.toNat < xs.length)
    (hsp : vecStackProp xs [bi, cap])
    (hv_eq : i.arg_llbcs = [.borrowShr ℓ_pl, .lit (.int idx)])
    (hshr_eq : i.shrArgs =
      [(0, ℓ_pl, F, .adtShr intVecSpec (LLBC.toModelVal (.list .int) xs) (LLBC.toModelVal (.list .nat) [bi, cap]))])
    {calleeEnv : PL.Iris.VarEnv} {b_v b_idx b_cond b_len b_buf retBlock : PL.BlockId}
    (hv : calleeEnv "v" = some b_v) (hidx : calleeEnv "idx" = some b_idx)
    (hcond : calleeEnv "cond" = some b_cond) (hlen : calleeEnv "len" = some b_len)
    (hbuf : calleeEnv "buf" = some b_buf) (hret : calleeEnv "ret" = some retBlock) :
    ⊢@{IProp GF}
      (ℓ_pl ↦addr a) -∗
      (LLBC.Iris.shrLoanTok γt ℓ_pl q
          (.adtShr intVecSpec (LLBC.toModelVal (.list .int) xs) (LLBC.toModelVal (.list .nat) [bi, cap])) -∗
        shrLoanTokFrac γt ℓ_pl F.toShrFrac
          (.adtShr intVecSpec (LLBC.toModelVal (.list .int) xs) (LLBC.toModelVal (.list .nat) [bi, cap]))) -∗
      (retBlock ↦sz 1) -∗ (⟨retBlock, 0⟩ ↦slice [.bot]) -∗
      PL.Iris.ownBlocks
        [(b_v, [.ptr a]), (b_idx, [.lit (.int idx)]),
         (b_cond, [.bot]), (b_len, [.bot]), (b_buf, [.bot])] -∗
      (a ↦slice{.own q} [vecStackCell0 [bi, cap], vecStackCell1 [bi, cap], .lit (.int (xs.length : Int))]) -∗
      vecHeap q xs [bi, cap] -∗
      (|={E}=> i.Ψ_itree (.lit (.int (xs[idx.toNat]'hlt)), [])) -∗
      WP (PL.Iris.Expr.callWrap [b_v, b_idx, b_cond, b_len, b_buf] retBlock 1
          (PL.Iris.toRuntimeStmt calleeEnv vecIndexBodyPL)) @ st ; E {{ funSpecPost γt E i }} := by
  rcases hsp with ⟨hcap_pos, hlen_le⟩
  iintro #Haddr Hrem Hret_sz Hret_sl Hown Ha_sl Hheap Hwp
  irevert Ha_sl; dsimp only [vecStackCell0, vecStackCell1]; iintro Ha_sl
  icases (pointsToSlice_triple_elim a (.own q) (.ptr ⟨bi, 0⟩) (.lit (.int (cap : Int)))
    (.lit (.int (xs.length : Int)))) $$ Ha_sl with ⟨Ha0, Ha1, Ha2⟩
  iapply _root_.Iris.wp_fupd
  iapply (wp_vecIndexBody_ok hnonneg (by omega) hv hidx hcond hlen hbuf hret)
    $$ Hret_sz Hret_sl Hown Ha0 Ha2
  iintro Ha0 Ha2
  iapply _root_.Iris.BI.later_intro
  ihave Ha_sl : a ↦slice{.own q} [vecStackCell0 [bi, cap], vecStackCell1 [bi, cap], .lit (.int (xs.length : Int))]
      $$ [Ha0 Ha1 Ha2]
  · dsimp only [vecStackCell0, vecStackCell1]
    iapply pointsToSlice_triple_intro; iframe Ha0 Ha1 Ha2
  irevert Hheap; unfold vecHeap
  iintro ⟨_, Hbi_sz, Hbi_elems, Hbi_spare⟩
  icases (vecCells_zipper (.own q) bi xs 0 idx.toNat hlt) $$ Hbi_elems with ⟨Hcell_q, Hclose⟩
  have hcell_split := @Iris.Fractional.fractional _ _ _
    (PL.Iris.instFractionalPointsToCell (GF := GF) ⟨bi, idx.toNat⟩ (.lit (.int (xs[idx.toNat]'hlt)))) q.half q.half
  rw [Qp.half_add_half q] at hcell_split
  irevert Hcell_q; rw [Nat.zero_add]; iintro Hcell_q
  icases hcell_split.mp $$ Hcell_q with ⟨Hcell_1, Hcell_2⟩
  imod (LLBC.Iris.loanAddrTok_alloc ⟨bi, idx.toNat⟩) with ⟨%ℓ_out, #Haddr_out⟩
  imodintro
  unfold funSpecPost; dsimp only [LLBCSharp.FunDecl.hasMutSignature, LLBCSharp.Ty.hasMutBorrows]; rw [hfd]
  dsimp only [vecIndexSig, LLBC.FunSig.toSymbolicStub, LLBCSharp.toSymbolicTy,
    LLBCSharp.FunDecl.hasMutSignature, LLBCSharp.Ty.hasMutBorrows, List.any, List.map]
  iexists (.borrowShr ℓ_out), (.lit (.int (xs[idx.toNat]'hlt))), [],
    [(0, ℓ_out, PosFrac.const q.half, .lit (.int (xs[idx.toNat]'hlt)))]
  isplitl []
  · ipureintro; refine ⟨rfl, rfl, rfl, rfl, TyMatchesLLBC.shr rfl, rfl, ?_⟩
    exact List.Forall₂.cons ⟨rfl, rfl, ShrPlainValTy.int _, rfl⟩ .nil
  isplitl []
  · unfold LLBC.Iris.ownVal
    dsimp only [LLBC.Iris.HasValConcretizes, LLBC.Iris.ownValCellsNoAddr]
    isplit
    · iexists ⟨bi, idx.toNat⟩
      isplitl []; · iexact Haddr_out
      · ipureintro; rfl
    · ipureintro; trivial
  isplitl [Hcell_1]
  · dsimp only [List.map]; unfold rawShrTokBag rawShrTok
    isplitl [Hcell_1]
    · iexists ⟨bi, idx.toNat⟩; isplitl [Hcell_1]
      · rw [PosFrac.const_toShrFrac, (shrLoanTokFrac_const_equiv γt ℓ_out q.half (.lit (.int (xs[idx.toNat]'hlt)))).to_eq]
        unfold LLBC.Iris.shrLoanTok
        iexists ⟨bi, idx.toNat⟩; isplitl []; · iexact Haddr_out
        · rw [LLBC.Iris.shrValCells.eq_def]; dsimp only [PL.compileLit]; iexact Hcell_1
      · iexact Haddr_out
    · unfold rawShrTokBag; ipureintro; trivial
  simp only [Bool.or_false, Bool.false_eq_true, ↓reduceIte]
  iframe Hwp
  rw [hv_eq, hshr_eq]; simp only [Bool.not_false, List.zip_cons_cons, List.zip_nil_left]
  iapply BI.BigSepL.bigSepL_singleton.mpr
  rw [show LLBCSharp.IrisWP.llbcLoansAt 0 (LLBCSharp.Ty.ref 0 LLBCSharp.Ty.int) (.borrowShr ℓ_out) = [] from rfl,
      show List.flatMap (fun q : (String × LLBCSharp.Ty) × LLBC.Val => LLBCSharp.IrisWP.llbcLoansAt 0 q.1.2 q.2)
        [(("v", LLBCSharp.Ty.ref 0 (LLBCSharp.Ty.adt intVecSpec)), .borrowShr ℓ_pl),
         (("idx", LLBCSharp.Ty.int), .lit (.int idx))] = [] from rfl,
      show LLBCSharp.IrisWP.shrTokAt 0 [(0, ℓ_out, PosFrac.const q.half, .lit (.int (xs[idx.toNat]'hlt)))] =
        [(ℓ_out, (PosFrac.const q.half).toShrFrac, .lit (.int (xs[idx.toNat]'hlt)))] from rfl,
      show LLBCSharp.IrisWP.shrTokAt 0
          [(0, ℓ_pl, F, .adtShr intVecSpec (LLBC.toModelVal (.list .int) xs) (LLBC.toModelVal (.list .nat) [bi, cap]))] =
        [(ℓ_pl, F.toShrFrac,
          .adtShr intVecSpec (LLBC.toModelVal (.list .int) xs) (LLBC.toModelVal (.list .nat) [bi, cap]))] from rfl]
  iapply (vecIndexBack_concreteAbsInterpG hadt hlt hcap_pos hlen_le)
    $$ Haddr Hrem Haddr_out Hcell_2 Ha_sl Hbi_sz Hclose Hbi_spare

theorem vecIndex_externFnBodySound {hlc : HasLC} {st : Stuckness}
    {GF : BundledGFunctors} [instBase : LLBC.Iris.LLBCBaseGS hlc GF]
    {lp : LinkedProg EmptyE}
    (hadt : lp.adtEnv (hlc := hlc) (GF := GF) = intVecAdtEnv)
    (hfind : lp.fnEnv "vec_index" = some vecIndexExtern.fSem) :
    ExternFnBodySound st (fun _ => MagicSpecs.empty (hlc := hlc) (GF := GF)) lp vecIndexExtern := by
  refine externFnBodySound_binary_shr_plain (hlc := hlc) (st := st) (GF := GF)
    (MSpecs := fun _ => MagicSpecs.empty) (ef := vecIndexExtern) (fLean := vecIndexFn) hfind (hbody := ?_)
  intro instGS γt E hsub i hi_fn hfd xs idx ℓ_pl F_in q v_in a vs_idx v_idx
    hvs_eq hv_eq hhvs_eq hshr_eq hown_in hsz_in hp_idx
    calleeEnv b_v b_idx localBlocks' retBlock hlb hlu
  letI := instGS
  let instPLGS : PL.Iris.PLGS hlc GF := instGS.toLLBCBaseGS.toPLGS
  let instInv : _root_.Iris.InvGS_gen hlc GF := instGS.toLLBCBaseGS.toPLGS.invGS
  letI : HasMagicSpecs GF EmptyE := { mspecs := @MagicSpecs.empty hlc GF instBase.toPLGS.invGS EmptyE }
  have hpl_eq : instPLGS = instBase.toPLGS := rfl
  have hinv_eq : instInv = instBase.toPLGS.invGS := rfl
  change List Int at xs
  change Int at idx
  rcases localBlocks' with _ | ⟨b_cond, _ | ⟨b_len, _ | ⟨b_buf, _ | _⟩⟩⟩ <;> try cases hlb
  have hv : calleeEnv "v" = some b_v := by simpa [vecIndexExtern, ExternFun.ofFnLean, vecIndexPLDecl, PL.lookupVarBlock] using hlu "v"
  have hidx : calleeEnv "idx" = some b_idx := by simpa [vecIndexExtern, ExternFun.ofFnLean, vecIndexPLDecl, PL.lookupVarBlock] using hlu "idx"
  have hcond : calleeEnv "cond" = some b_cond := by simpa [vecIndexExtern, ExternFun.ofFnLean, vecIndexPLDecl, PL.lookupVarBlock] using hlu "cond"
  have hlen : calleeEnv "len" = some b_len := by simpa [vecIndexExtern, ExternFun.ofFnLean, vecIndexPLDecl, PL.lookupVarBlock] using hlu "len"
  have hbuf : calleeEnv "buf" = some b_buf := by simpa [vecIndexExtern, ExternFun.ofFnLean, vecIndexPLDecl, PL.lookupVarBlock] using hlu "buf"
  have hret : calleeEnv "ret" = some retBlock := by simpa [vecIndexExtern, ExternFun.ofFnLean, vecIndexPLDecl, PL.lookupVarBlock] using hlu "ret"
  cases hp_idx
  have hbase_eq : instGS.toLLBCBaseGS.toLLBCBaseGpreS = instBase.toLLBCBaseGpreS := rfl
  iintro _ _ #Haddr Hshr_cells Hrem Hown_x Hwp Hret_sz Hret_sl Hb_v_sz Hb_v_sl Hb_idx_sz Hb_idx_sl Hlocs
  ihave #Haddr : (@LLBC.Iris.loanAddrTok hlc GF
      (inferInstance : LLBC.Iris.LLBCGS hlc GF).toLLBCBaseGS.toLLBCBaseGpreS ℓ_pl a) $$ []
  · iapply (addr_base_cast instBase.toLLBCBaseGpreS _ hbase_eq.symm) $$ Haddr
  irevert Hown_x; unfold LLBC.Iris.ownVal
  dsimp only [LLBC.Iris.HasValConcretizes, LLBC.Iris.ownValCellsNoAddr, PL.compileLit]
  iintro ⟨%hvs_x, _⟩; subst hvs_x
  ihave Hpl :
      ((retBlock ↦sz 1) ∗ (⟨retBlock, 0⟩ ↦slice [.bot]) ∗
       PL.Iris.ownBlocks
         [(b_v, [.ptr a]), (b_idx, [.lit (.int idx)]),
          (b_cond, [.bot]), (b_len, [.bot]), (b_buf, [.bot])]) $$
      [Hret_sz Hret_sl Hb_v_sz Hb_v_sl Hb_idx_sz Hb_idx_sl Hlocs]
  · rw [hpl_eq, show vecIndexExtern.plDecl.retSz = 1 from rfl]
    dsimp only [vecIndexExtern, ExternFun.ofFnLean, vecIndexPLDecl, List.zipWith, List.map, List.replicate,
      PL.compileLit]
    simp only [PL.Iris.ownBlocks_cons, PL.Iris.ownBlocks_nil, List.zip_cons_cons, List.zip_nil_left,
      List.length_singleton]
    iframe Hret_sz Hret_sl Hb_v_sz Hb_v_sl Hb_idx_sz Hb_idx_sl Hlocs
  icases Hpl with ⟨Hret_sz, Hret_sl, Hown⟩
  dsimp only [vecIndexExtern, ExternFun.ofFnLean, vecIndexPLDecl]
  iapply LLBC.Iris.lwp_of_wp
  by_cases hneg : idx < 0
  · irevert Hwp
    dsimp only [vecIndexFn]; erw [cast_eq]
    simp only [hneg, ↓reduceIte]; erw [ITree.Iris.wpWith_panic]; iintro Hwp
    iapply (wp_vecIndexBody_neg hneg hidx hcond) $$ Hret_sz Hret_sl Hown [Hwp]
    iapply _root_.Iris.BI.later_intro; unfold funSpecPost; dsimp only
    iapply (fupd_inv_cast _ _ hinv_eq.symm) $$ Hwp
  · have hnonneg : 0 ≤ idx := by omega
    icases (shrValCells_intVec_elim (hlc := hlc) (GF := GF) hadt hown_in) $$ Hshr_cells
      with ⟨%ptrs, ⟨%hv_in_eq, %hsp⟩, Ha_sl, Hheap⟩
    subst hv_in_eq
    by_cases hlt : idx.toNat < xs.length
    · cases ptrs with
      | nil => rcases hsp with rfl; cases hlt
      | cons bi tl =>
        cases tl with
        | nil => cases hsp
        | cons cap tl2 =>
          cases tl2 with
          | nil =>
            irevert Hwp
            dsimp only [vecIndexFn]; erw [cast_eq]
            simp only [hneg, ↓reduceIte, List.getElem?_eq_getElem hlt]
            erw [wpWith_ret, vecIndex_wrapReturnData]
            iintro Hwp
            ihave Hwp : (|={E}=> i.Ψ_itree (.lit (.int (xs[idx.toNat]'hlt)), [])) $$ [Hwp]
            · iapply (fupd_inv_cast _ _ hinv_eq.symm) $$ Hwp
            iapply (vecIndex_externFnBodySound_ok (γt := γt) (q := q) hadt hfd hnonneg hlt hsp hv_eq hshr_eq
                hv hidx hcond hlen hbuf hret)
              $$ Haddr Hrem Hret_sz Hret_sl Hown Ha_sl Hheap Hwp
          | cons _ _ => cases hsp
    · have hoob : (xs.length : Int) ≤ idx := by omega
      have hoob_nat : xs.length ≤ idx.toNat := by omega
      have hnone : xs[idx.toNat]? = none := List.getElem?_eq_none hoob_nat
      irevert Hwp
      dsimp only [vecIndexFn]; erw [cast_eq]
      simp only [hneg, ↓reduceIte, hnone]; erw [ITree.Iris.wpWith_panic]; iintro Hwp
      icases (pointsToSlice_triple_elim a (.own q) (vecStackCell0 ptrs) (vecStackCell1 ptrs)
        (.lit (.int (xs.length : Int)))) $$ Ha_sl with ⟨Ha0, Ha1, Ha2⟩
      iapply (wp_vecIndexBody_oob hnonneg hoob hv hidx hcond hlen) $$ Hret_sz Hret_sl Hown Ha2 [Hwp]
      iapply _root_.Iris.BI.later_intro; unfold funSpecPost; dsimp only
      iapply (fupd_inv_cast _ _ hinv_eq.symm) $$ Hwp

private theorem vecIndexMut_wrapReturnData (r : Int) (xs : List Int) (k : Nat) :
    LLBCSharp.wrapReturnData (E := EmptyE) vecIndexMutSig.toSymbolicStub (r, fun x' => .ret (xs.set k x')) =
      (LLBCSharp.DataVal.lit (.int r),
        [@LLBCSharp.wrapBackClosure EmptyE [LLBCSharp.DataTy.int] [LLBCSharp.DataTy.adt "IntVec" (.list .int)]
          (fun x' => .ret (xs.set k x'))]) := by
  unfold LLBCSharp.wrapReturnData
  split
  · dsimp only [LLBCSharp.toDataVal]; erw [cast_eq]; rfl
  · rename_i hneg; exact False.elim (hneg rfl)

private theorem vecIndexMutBack_concreteAbsInterpG {hlc : HasLC} {E : CoPset}
    {GF : BundledGFunctors} [LLBC.Iris.LLBCGS hlc GF] [HasMagicSpecs GF EmptyE]
    (hadt : LLBC.Iris.LLBCGS.adtEnv (hlc := hlc) (GF := GF) = intVecAdtEnv)
    {γt : LLBC.ThreadId}
    {ℓ_pl ℓ_out : LLBC.Loan} {a : PL.Addr}
    {bi cap : PL.BlockId} (hcap : 1 ≤ cap)
    {xs : List Int} {k : Nat} (hlen : xs.length ≤ cap) :
    ⊢@{IProp GF}
      (ℓ_pl ↦addr a) -∗
      (ℓ_out ↦addr ⟨bi, k⟩) -∗
      (a ↦slice [vecStackCell0 [bi, cap], vecStackCell1 [bi, cap], .lit (.int (xs.length : Int))]) -∗
      (bi ↦sz cap) -∗
      (∀ x' : Int, (⟨bi, k⟩ ↦cell .lit (.int x')) -∗
        (⟨bi, 0⟩ ↦slice vecCells (xs.set k x'))) -∗
      (∃ spare, ⌜spare.length = cap - xs.length⌝ ∗ (⟨bi, xs.length⟩ ↦slice spare)) -∗
      ConcreteAbsInterpG (Eff := EmptyE) γt E
        [(ℓ_out, LLBCSharp.Ty.int)] [(ℓ_pl, LLBCSharp.Ty.adt intVecSpec)] [] []
        (LLBCSharp.wrapBackClosure [LLBCSharp.DataTy.int] [LLBCSharp.DataTy.adt "IntVec" (.list .int)]
          (fun x' => .ret (xs.set k x')))
        Bool.true := by
  iintro #Haddr #Haddr_out Ha_sl Hbi_sz Hclose Hbi_spare
  dsimp only [ConcreteAbsInterpG]
  isplit
  · iintro _ Hraw; imodintro; iexact Hraw
  iintro %loanHVs %Φ_panic %Ψ %hlen_l Hwp_b Hloan_in _
  rcases loanHVs with _ | ⟨hv_in, _ | _⟩ <;> try cases hlen_l
  irevert Hloan_in; rw [absMutLoanInputs.eq_def]; dsimp only
  iintro ⟨⟨%v_in, Htok_in, %hown⟩, _⟩
  cases hown with | int x' =>
  have hb_eq : LLBCSharp.wrapBackClosure (E := EmptyE) [LLBCSharp.DataTy.int] [LLBCSharp.DataTy.adt "IntVec" (.list .int)]
      (fun y => .ret (xs.set k y)) [LLBCSharp.DataVal.lit (.int x')] =
      ITree.ret (E := BaseE ⊕ₑ EmptyE) [.adt "IntVec" (LLBC.toModelVal (.list .int) (xs.set k x'))] := by
    change LLBCSharp.wrapBackClosure (E := EmptyE) [LLBCSharp.DataTy.int] [LLBCSharp.DataTy.adt "IntVec" (.list .int)]
        (fun y => .ret (xs.set k y)) (LLBCSharp.toDataTupleD [LLBCSharp.DataTy.int] x') = _
    rw [LLBCSharp.wrapBackClosure_toDataTupleD, ITree.bind_ret]; rfl
  irevert Hwp_b; dsimp only [wpMWith]; rw [hb_eq, wpWith_ret]; iintro HΨ
  imod HΨ
  irevert Htok_in; unfold LLBC.Iris.mutLoanTok; dsimp only [id]
  iintro ⟨%a_r, #Haddr_r, Hcells_r⟩
  icases (LLBC.Iris.loanAddrTok_agree_wand) $$ Haddr_out Haddr_r with %ha_eq; subst ha_eq
  irevert Hcells_r
  rw [LLBC.Iris.ownValCells.eq_def]
  dsimp only [PL.compileLit]
  iintro Hcell'
  ihave Hbi_elems' : ⟨bi, 0⟩ ↦slice vecCells (xs.set k x') $$ [Hclose Hcell']
  · iapply Hclose $$ Hcell'
  have hlen' : (xs.set k x').length ≤ cap := by rw [List.length_set]; exact hlen
  ihave Hspare' : ∃ spare', ⌜spare'.length = cap - (xs.set k x').length⌝ ∗
      (⟨bi, (xs.set k x').length⟩ ↦slice spare') $$ [Hbi_spare]
  · rw [List.length_set]; iexact Hbi_spare
  have hsp_out : vecStackProp (xs.set k x') [bi, cap] := ⟨hcap, hlen'⟩
  ihave Hheap' : vecHeap 1 (xs.set k x') [bi, cap] $$ [Hbi_sz Hbi_elems' Hspare']
  · iapply (vecHeap_buf 1 (xs.set k x') bi cap hcap hlen') $$ Hbi_sz Hbi_elems' Hspare'
  imodintro
  iexists [.adt "IntVec" (LLBC.toModelVal (.list .int) (xs.set k x'))]
  isplitl []; · ipureintro; rfl
  iframe HΨ
  rw [absMutBorrowOutputs.eq_def]; dsimp only
  isplitl [Ha_sl Hheap']
  · let v_out : LLBC.Val :=
      .adt intVecSpec (LLBC.toModelVal (.list .int) (xs.set k x'))
        (LLBC.toModelVal (.list .nat) [bi, cap])
        [vecStackCell0 [bi, cap], vecStackCell1 [bi, cap], .lit (.int ((xs.set k x').length : Int))]
    isplitl [Ha_sl Hheap']
    · iexists v_out
      isplitl [Ha_sl Hheap']
      · dsimp only [id, LLBC.Iris.mutLoanTok]
        iexists a
        iframe Haddr
        ihave Ha_sl' : (a ↦slice [vecStackCell0 [bi, cap], vecStackCell1 [bi, cap],
            .lit (.int ((xs.set k x').length : Int))]) $$ [Ha_sl]
        · rw [List.length_set]; iexact Ha_sl
        iapply (ownValCells_intVec_intro hadt hsp_out) $$ Ha_sl' Hheap'
      · ipureintro; exact OwnPlainValTy.adt (LLBC.toModelVal_hasTy _ _) rfl
    · rw [absMutBorrowOutputs.eq_def]; dsimp only; ipureintro; trivial
  · unfold rawShrTokBag; ipureintro; trivial

private theorem vecIndexMut_externFnBodySound_ok {hlc : HasLC} {st : Stuckness} {E : CoPset}
    {GF : BundledGFunctors} [LLBC.Iris.LLBCGS hlc GF] [HasMagicSpecs GF EmptyE]
    {lp : LinkedProg EmptyE}
    (hadt : LLBC.Iris.LLBCGS.adtEnv (hlc := hlc) (GF := GF) = intVecAdtEnv)
    {γt : LLBC.ThreadId}
    {i : FunSpecIdx (hlc := hlc) (GF := GF) (Eff := EmptyE) lp.toSymbolicProg}
    (hfd : i.fd = vecIndexMutSig.toSymbolicStub)
    {ℓ_pl : LLBC.Loan} {a : PL.Addr}
    {xs : List Int} {idx : Int} {bi cap : PL.BlockId} {v_in_llbc : LLBC.Val}
    (hnonneg : 0 ≤ idx) (hlt : idx.toNat < xs.length)
    (hsp : vecStackProp xs [bi, cap])
    (hv_eq : i.arg_llbcs = [.borrowMut ℓ_pl v_in_llbc, .lit (.int idx)])
    (hshr_nil : i.shrArgs = [])
    {calleeEnv : PL.Iris.VarEnv} {b_v b_idx b_cond b_len b_buf retBlock : PL.BlockId}
    (hv : calleeEnv "v" = some b_v) (hidx : calleeEnv "idx" = some b_idx)
    (hcond : calleeEnv "cond" = some b_cond) (hlen : calleeEnv "len" = some b_len)
    (hbuf : calleeEnv "buf" = some b_buf) (hret : calleeEnv "ret" = some retBlock) :
    ⊢@{IProp GF}
      (ℓ_pl ↦addr a) -∗
      (retBlock ↦sz 1) -∗ (⟨retBlock, 0⟩ ↦slice [.bot]) -∗
      PL.Iris.ownBlocks
        [(b_v, [.ptr a]), (b_idx, [.lit (.int idx)]),
         (b_cond, [.bot]), (b_len, [.bot]), (b_buf, [.bot])] -∗
      (a ↦slice [vecStackCell0 [bi, cap], vecStackCell1 [bi, cap], .lit (.int (xs.length : Int))]) -∗
      vecHeap 1 xs [bi, cap] -∗
      (|={E}=> i.Ψ_itree (.lit (.int (xs[idx.toNat]'hlt)),
        [@LLBCSharp.wrapBackClosure EmptyE [LLBCSharp.DataTy.int] [LLBCSharp.DataTy.adt "IntVec" (.list .int)]
          (fun x' => .ret (xs.set idx.toNat x'))])) -∗
      WP (PL.Iris.Expr.callWrap [b_v, b_idx, b_cond, b_len, b_buf] retBlock 1
          (PL.Iris.toRuntimeStmt calleeEnv vecIndexBodyPL)) @ st ; E {{ funSpecPost γt E i }} := by
  rcases hsp with ⟨hcap_pos, hlen_le⟩
  iintro #Haddr Hret_sz Hret_sl Hown Ha_sl Hheap Hwp
  irevert Ha_sl; dsimp only [vecStackCell0, vecStackCell1]; iintro Ha_sl
  icases (pointsToSlice_triple_elim a (.own 1) (.ptr ⟨bi, 0⟩) (.lit (.int (cap : Int)))
    (.lit (.int (xs.length : Int)))) $$ Ha_sl with ⟨Ha0, Ha1, Ha2⟩
  iapply _root_.Iris.wp_fupd
  iapply (wp_vecIndexBody_ok hnonneg (by omega) hv hidx hcond hlen hbuf hret)
    $$ Hret_sz Hret_sl Hown Ha0 Ha2
  iintro Ha0 Ha2
  iapply _root_.Iris.BI.later_intro
  ihave Ha_sl : a ↦slice [vecStackCell0 [bi, cap], vecStackCell1 [bi, cap], .lit (.int (xs.length : Int))]
      $$ [Ha0 Ha1 Ha2]
  · dsimp only [vecStackCell0, vecStackCell1]
    iapply pointsToSlice_triple_intro; iframe Ha0 Ha1 Ha2
  irevert Hheap; unfold vecHeap
  iintro ⟨_, Hbi_sz, Hbi_elems, Hbi_spare⟩
  icases (vecCells_zipper (.own 1) bi xs 0 idx.toNat hlt) $$ Hbi_elems with ⟨Hcell, Hclose⟩
  irevert Hcell; rw [Nat.zero_add]; iintro Hcell
  imod (LLBC.Iris.loanAddrTok_alloc ⟨bi, idx.toNat⟩) with ⟨%ℓ_out, #Haddr_out⟩
  imodintro
  iapply (extern_post_mut_0 (ρ := 0)
    (.borrowMut ℓ_out (.lit (.int (xs[idx.toNat]'hlt))))
    (.lit (.int (xs[idx.toNat]'hlt)))
    (LLBCSharp.wrapBackClosure [LLBCSharp.DataTy.int] [LLBCSharp.DataTy.adt "IntVec" (.list .int)]
      (fun x' => .ret (xs.set idx.toNat x')))
    (by simp [hfd, vecIndexMutSig, LLBC.FunSig.toSymbolicStub])
    (by simp [hfd, vecIndexMutSig, LLBC.FunSig.toSymbolicStub, LLBCSharp.FunDecl.hasMutSignature,
      LLBCSharp.Ty.hasMutBorrows, LLBCSharp.toSymbolicTy])
    (by simp [hfd, vecIndexMutSig, LLBC.FunSig.toSymbolicStub, LLBCSharp.toSymbolicTy, LLBCSharp.Ty.sizeof]; try decide)
    rfl rfl
    (by simp [hfd, vecIndexMutSig, LLBC.FunSig.toSymbolicStub, LLBCSharp.toSymbolicTy,
      LLBC.Val.sizeof, LLBCSharp.Ty.sizeof]; try decide)
    (by simp only [hfd, vecIndexMutSig, LLBC.FunSig.toSymbolicStub, LLBCSharp.toSymbolicTy]
        exact TyMatchesLLBC.mut rfl (OwnPlainValTy.int _))
    (by simp [hfd, vecIndexMutSig, LLBC.FunSig.toSymbolicStub, LLBCSharp.toSymbolicTy]; rfl)) $$ [Hcell] Hwp [Ha_sl Hbi_sz Hclose Hbi_spare]
  · unfold LLBC.Iris.ownVal
    dsimp only [LLBC.Iris.HasValConcretizes, LLBC.Iris.ownValCellsNoAddr]
    isplit
    · iexists ⟨bi, idx.toNat⟩; isplitl []; · iexact Haddr_out
      · ipureintro; rfl
    · iexists ⟨bi, idx.toNat⟩; isplitl []; · iexact Haddr_out
      · rw [LLBC.Iris.ownValCells.eq_def]; dsimp only [PL.compileLit]; iexact Hcell
  · rw [hfd, hv_eq, hshr_nil]
    dsimp only [vecIndexMutSig, LLBC.FunSig.toSymbolicStub, LLBCSharp.toSymbolicTy,
      LLBCSharp.IrisWP.llbcLoansAt, LLBCSharp.IrisWP.shrTokAt,
      List.map, List.zip_cons_cons, List.zip_nil_left, List.flatMap, List.flatten, List.filter, List.append]
    simp only [beq_self_eq_true, ↓reduceIte, Bool.not_false]
    rw [show ([(ℓ_pl, LLBCSharp.Ty.adt intVecSpec)].append ([] : List (LLBC.Loan × LLBCSharp.Ty))) =
      [(ℓ_pl, LLBCSharp.Ty.adt intVecSpec)] from rfl]
    iapply (vecIndexMutBack_concreteAbsInterpG hadt hcap_pos hlen_le)
      $$ Haddr Haddr_out Ha_sl Hbi_sz Hclose Hbi_spare

theorem vecIndexMut_externFnBodySound {hlc : HasLC} {st : Stuckness}
    {GF : BundledGFunctors} [instBase : LLBC.Iris.LLBCBaseGS hlc GF]
    {lp : LinkedProg EmptyE}
    (hadt : lp.adtEnv (hlc := hlc) (GF := GF) = intVecAdtEnv)
    (hfind : lp.fnEnv "vec_index_mut" = some vecIndexMutExtern.fSem) :
    ExternFnBodySound st (fun _ => MagicSpecs.empty (hlc := hlc) (GF := GF)) lp vecIndexMutExtern := by
  refine externFnBodySound_binary_mut_plain (hlc := hlc) (st := st) (GF := GF)
    (MSpecs := fun _ => MagicSpecs.empty) (ef := vecIndexMutExtern) (fLean := vecIndexMutFn) hfind (hbody := ?_)
  intro instGS γt E hsub i hi_fn hfd xs idx ℓ_pl v_in_llbc a vs_idx v_idx
    hvs_eq hv_eq hhvs_eq hshr_nil hp_in hp_idx
    calleeEnv b_v b_idx localBlocks' retBlock hlb hlu
  letI := instGS
  let instPLGS : PL.Iris.PLGS hlc GF := instGS.toLLBCBaseGS.toPLGS
  let instInv : _root_.Iris.InvGS_gen hlc GF := instGS.toLLBCBaseGS.toPLGS.invGS
  letI : HasMagicSpecs GF EmptyE := { mspecs := @MagicSpecs.empty hlc GF instBase.toPLGS.invGS EmptyE }
  have hpl_eq : instPLGS = instBase.toPLGS := rfl
  have hinv_eq : instInv = instBase.toPLGS.invGS := rfl
  change List Int at xs
  change Int at idx
  rcases localBlocks' with _ | ⟨b_cond, _ | ⟨b_len, _ | ⟨b_buf, _ | _⟩⟩⟩ <;> try cases hlb
  have hv : calleeEnv "v" = some b_v := by simpa [vecIndexMutExtern, ExternFun.ofFnLean, vecIndexMutPLDecl, PL.lookupVarBlock] using hlu "v"
  have hidx : calleeEnv "idx" = some b_idx := by simpa [vecIndexMutExtern, ExternFun.ofFnLean, vecIndexMutPLDecl, PL.lookupVarBlock] using hlu "idx"
  have hcond : calleeEnv "cond" = some b_cond := by simpa [vecIndexMutExtern, ExternFun.ofFnLean, vecIndexMutPLDecl, PL.lookupVarBlock] using hlu "cond"
  have hlen : calleeEnv "len" = some b_len := by simpa [vecIndexMutExtern, ExternFun.ofFnLean, vecIndexMutPLDecl, PL.lookupVarBlock] using hlu "len"
  have hbuf : calleeEnv "buf" = some b_buf := by simpa [vecIndexMutExtern, ExternFun.ofFnLean, vecIndexMutPLDecl, PL.lookupVarBlock] using hlu "buf"
  have hret : calleeEnv "ret" = some retBlock := by simpa [vecIndexMutExtern, ExternFun.ofFnLean, vecIndexMutPLDecl, PL.lookupVarBlock] using hlu "ret"
  cases hp_idx
  have hbase_eq : instGS.toLLBCBaseGS.toLLBCBaseGpreS = instBase.toLLBCBaseGpreS := rfl
  iintro _ _ #Haddr Hcells_v Hown_x Hwp Hret_sz Hret_sl Hb_v_sz Hb_v_sl Hb_idx_sz Hb_idx_sl Hlocs
  ihave #Haddr : (@LLBC.Iris.loanAddrTok hlc GF
      (inferInstance : LLBC.Iris.LLBCGS hlc GF).toLLBCBaseGS.toLLBCBaseGpreS ℓ_pl a) $$ []
  · iapply (addr_base_cast instBase.toLLBCBaseGpreS _ hbase_eq.symm) $$ Haddr
  irevert Hown_x; unfold LLBC.Iris.ownVal
  dsimp only [LLBC.Iris.HasValConcretizes, LLBC.Iris.ownValCellsNoAddr, PL.compileLit]
  iintro ⟨%hvs_x, _⟩; subst hvs_x
  ihave Hpl :
      ((retBlock ↦sz 1) ∗ (⟨retBlock, 0⟩ ↦slice [.bot]) ∗
       PL.Iris.ownBlocks
         [(b_v, [.ptr a]), (b_idx, [.lit (.int idx)]),
          (b_cond, [.bot]), (b_len, [.bot]), (b_buf, [.bot])]) $$
      [Hret_sz Hret_sl Hb_v_sz Hb_v_sl Hb_idx_sz Hb_idx_sl Hlocs]
  · rw [hpl_eq, show vecIndexMutExtern.plDecl.retSz = 1 from rfl]
    dsimp only [vecIndexMutExtern, ExternFun.ofFnLean, vecIndexMutPLDecl, List.zipWith, List.map, List.replicate,
      PL.compileLit]
    simp only [PL.Iris.ownBlocks_cons, PL.Iris.ownBlocks_nil, List.zip_cons_cons, List.zip_nil_left,
      List.length_singleton]
    iframe Hret_sz Hret_sl Hb_v_sz Hb_v_sl Hb_idx_sz Hb_idx_sl Hlocs
  icases Hpl with ⟨Hret_sz, Hret_sl, Hown⟩
  dsimp only [vecIndexMutExtern, ExternFun.ofFnLean, vecIndexMutPLDecl]
  iapply LLBC.Iris.lwp_of_wp
  by_cases hneg : idx < 0
  · irevert Hwp
    dsimp only [vecIndexMutFn]; erw [cast_eq]
    simp only [hneg, ↓reduceIte]; erw [ITree.Iris.wpWith_panic]; iintro Hwp
    iapply (wp_vecIndexBody_neg hneg hidx hcond) $$ Hret_sz Hret_sl Hown [Hwp]
    iapply _root_.Iris.BI.later_intro; unfold funSpecPost; dsimp only
    iapply (fupd_inv_cast _ _ hinv_eq.symm) $$ Hwp
  · have hnonneg : 0 ≤ idx := by omega
    icases (ownValCells_intVec_elim (hlc := hlc) (GF := GF) hadt hp_in) $$ Hcells_v
      with ⟨%ptrs, %hsp, Ha_sl, Hheap⟩
    by_cases hlt : idx.toNat < xs.length
    · cases ptrs with
      | nil => rcases hsp with rfl; cases hlt
      | cons bi tl =>
        cases tl with
        | nil => cases hsp
        | cons cap tl2 =>
          cases tl2 with
          | nil =>
            irevert Hwp
            dsimp only [vecIndexMutFn]; erw [cast_eq]
            simp only [hneg, ↓reduceIte, List.getElem?_eq_getElem hlt]
            erw [wpWith_ret, vecIndexMut_wrapReturnData]
            iintro Hwp
            ihave Hwp : (|={E}=> i.Ψ_itree (.lit (.int (xs[idx.toNat]'hlt)),
                [@LLBCSharp.wrapBackClosure EmptyE [LLBCSharp.DataTy.int] [LLBCSharp.DataTy.adt "IntVec" (.list .int)]
                  (fun x' => .ret (xs.set idx.toNat x'))])) $$ [Hwp]
            · iapply (fupd_inv_cast _ _ hinv_eq.symm) $$ Hwp
            iapply (vecIndexMut_externFnBodySound_ok hadt hfd hnonneg hlt hsp hv_eq hshr_nil
                hv hidx hcond hlen hbuf hret)
              $$ Haddr Hret_sz Hret_sl Hown Ha_sl Hheap Hwp
          | cons _ _ => cases hsp
    · have hoob : (xs.length : Int) ≤ idx := by omega
      have hoob_nat : xs.length ≤ idx.toNat := by omega
      have hnone : xs[idx.toNat]? = none := List.getElem?_eq_none hoob_nat
      irevert Hwp
      dsimp only [vecIndexMutFn]; erw [cast_eq]
      simp only [hneg, ↓reduceIte, hnone]; erw [ITree.Iris.wpWith_panic]; iintro Hwp
      icases (pointsToSlice_triple_elim a (.own 1) (vecStackCell0 ptrs) (vecStackCell1 ptrs)
        (.lit (.int (xs.length : Int)))) $$ Ha_sl with ⟨Ha0, Ha1, Ha2⟩
      iapply (wp_vecIndexBody_oob hnonneg hoob hv hidx hcond hlen) $$ Hret_sz Hret_sl Hown Ha2 [Hwp]
      iapply _root_.Iris.BI.later_intro; unfold funSpecPost; dsimp only
      iapply (fupd_inv_cast _ _ hinv_eq.symm) $$ Hwp

end Soundness

section HighLevelWPs

theorem vecIndexFn_neg {xs : List Int} {idx : Int} (h : idx < 0) :
    vecIndexFn (xs, idx) = ITree.panic := by
  simp [vecIndexFn, h]

theorem vecIndexFn_oob {xs : List Int} {idx : Int} (hnonneg : 0 ≤ idx)
    (hoob : (xs.length : Int) ≤ idx) :
    vecIndexFn (xs, idx) = ITree.panic := by
  have hnone : xs[idx.toNat]? = none := List.getElem?_eq_none (by omega)
  simp [vecIndexFn, show ¬(idx < 0) by omega, hnone]

theorem vecIndexFn_neg_one (xs : List Int) :
    vecIndexFn (xs, -1) = ITree.panic :=
  vecIndexFn_neg (by decide)

theorem vecIndexFn_len (xs : List Int) :
    vecIndexFn (xs, (xs.length : Int)) = ITree.panic :=
  vecIndexFn_oob (by omega) (Int.le_refl _)

theorem vecIndexMutFn_neg {xs : List Int} {idx : Int} (h : idx < 0) :
    vecIndexMutFn (xs, idx) = ITree.panic := by
  simp [vecIndexMutFn, h]

theorem vecIndexMutFn_oob {xs : List Int} {idx : Int} (hnonneg : 0 ≤ idx)
    (hoob : (xs.length : Int) ≤ idx) :
    vecIndexMutFn (xs, idx) = ITree.panic := by
  have hnone : xs[idx.toNat]? = none := List.getElem?_eq_none (by omega)
  simp [vecIndexMutFn, show ¬(idx < 0) by omega, hnone]

theorem vecIndexMutFn_neg_one (xs : List Int) :
    vecIndexMutFn (xs, -1) = ITree.panic :=
  vecIndexMutFn_neg (by decide)

theorem vecIndexMutFn_len (xs : List Int) :
    vecIndexMutFn (xs, (xs.length : Int)) = ITree.panic :=
  vecIndexMutFn_oob (by omega) (Int.le_refl _)

theorem wp_bump_at {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF]
    (xs : List Int) (idx delta : Int) (hnonneg : 0 ≤ idx) (hlt : idx.toNat < xs.length)
    (Φ : Unit × (Unit → ITree (BaseE ⊕ₑ EmptyE) (List Int)) → IProp GF) :
    ▷ Φ ((), fun _ => .ret (xs.set idx.toNat (xs[idx.toNat]'hlt + delta))) ⊢
      ITree.Iris.wpPure ⊤ (bump_at (xs, idx, delta)) Φ := by
  dsimp only [bump_at, vecIndexMutFn]
  simp only [show ¬(idx < 0) by omega, ↓reduceIte, List.getElem?_eq_getElem hlt]
  rw [ITree.bind_ret, ITree.bind_ret, ITree.Iris.wpPure_later, ITree.Iris.wpPure_ret]
  iintro HΦ; imodintro; iintro !>; imodintro; iexact HΦ

theorem wp_sum_pop_all {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF]
    (xs : List Int) (Φ : Int × (Unit → ITree (BaseE ⊕ₑ EmptyE) (List Int)) → IProp GF) :
    (∀ back : Unit → ITree (BaseE ⊕ₑ EmptyE) (List Int),
        ITree.Iris.wpPure ⊤ (back ()) (fun ys => iprop(⌜ys = []⌝)) -∗ Φ (xs.sum, back)) ⊢
      ITree.Iris.wpPure ⊤ (sum_pop_all xs) Φ := by
  unfold sum_pop_all ITree.Iris.wpPure
  iintro HΦ
  iapply ITree.Iris.wp_bind
  let I : (Int × List Int × Int × List Int) × (List Int → ITree (BaseE ⊕ₑ EmptyE) (List Int)) → IProp GF :=
    fun aClean => iprop(⌜aClean.1.1 + aClean.1.2.1.sum = xs.sum⌝ ∗
      □ ∀ y : List Int, ITree.Iris.wpPure ⊤ (aClean.2 y) (fun z => iprop(⌜z = y⌝)))
  let Φ_loop :
      (Int × (Unit ⊕ Int) × Unit × List Int × Int × Unit) ×
        (List Int → ITree (BaseE ⊕ₑ EmptyE) (List Int)) ×
        (Unit → ITree (BaseE ⊕ₑ EmptyE) (List Int)) → IProp GF :=
    fun bClean => iprop(⌜bClean.1.1 = xs.sum⌝ ∗
      (□ ∀ y : List Int, ITree.Iris.wpPure ⊤ (bClean.2.1 y) (fun z => iprop(⌜z = y⌝))) ∗
      ITree.Iris.wpPure ⊤ (bClean.2.2 ()) (fun ys => iprop(⌜ys = []⌝)))
  iapply (ITree.Iris.wp_wand (Φ₁ := Φ_loop)) $$ [HΦ]
  · iintro %bClean ⟨%hsum_b, #Hb1, Hb2⟩
    dsimp only
    iapply ITree.Iris.wp_bind
    iapply (ITree.Iris.wp_wand (Φ₁ := fun ys => iprop(⌜ys = []⌝))) $$ [HΦ] Hb2
    · iintro %ys %hys; subst ys
      rw [ITree.Iris.wp_ret]; imodintro
      rw [hsum_b]; iapply HΦ
      iapply ITree.Iris.wp_bind
      iapply (ITree.Iris.wp_wand (Φ₁ := fun z => iprop(⌜z = []⌝)))
      · iintro %z %hz; subst z; rw [ITree.Iris.wp_ret]; imodintro; ipureintro; rfl
      · iapply Hb1
  · iapply (ITree.Iris.wp_loop_invariant I)
    · iintro !> %aClean ⟨%hsum, #Hback⟩
      rw [ITree.Iris.wp_later]; imodintro; iintro !>
      by_cases hnil : aClean.1.2.1 = []
      · simp only [vecPopFn, hnil, ↓reduceDIte, ITree.bind_ret, ITree.Iris.wp_ret]
        imodintro
        rw [hnil, List.sum_nil, Int.add_zero] at hsum
        isplitl []; · ipureintro; exact hsum
        isplitl []
        · iintro !> %y; iapply ITree.Iris.wp_bind
          iapply (ITree.Iris.wp_wand (Φ₁ := fun z => iprop(⌜z = y⌝)))
          · iintro %z %hz; subst z; rw [ITree.Iris.wp_ret]; imodintro; ipureintro; rfl
          · iapply Hback
        · rw [ITree.Iris.wpPure_ret]; imodintro; ipureintro; rfl
      · simp only [vecPopFn, hnil, ↓reduceDIte, ITree.bind_ret, ITree.Iris.wp_ret]
        imodintro; iintro !>
        have hsum_split : (aClean.1.2.1.dropLast ++ [aClean.1.2.1.getLast hnil]).sum = aClean.1.2.1.sum :=
          congrArg List.sum (list_dropLast_append_getLast _ hnil)
        rw [List.sum_append, List.sum_singleton] at hsum_split
        isplitl []; · dsimp only; ipureintro; omega
        · iintro !> %y; iapply ITree.Iris.wp_bind
          iapply (ITree.Iris.wp_wand (Φ₁ := fun z => iprop(⌜z = y⌝)))
          · iintro %z %hz; subst z; rw [ITree.Iris.wp_ret]; imodintro; ipureintro; rfl
          · iapply Hback
    · isplitl []; · ipureintro; simp
      · iintro !> %y; rw [ITree.Iris.wpPure_ret]; imodintro; ipureintro; rfl

theorem wp_main {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF] :
    ⊢@{IProp GF} ITree.Iris.wpPure ⊤ (main ()) (fun r => iprop(⌜r = ()⌝)) := by
  dsimp only [main, vecNewFn, vecPushFn, vecPopFn, vecIndexFn]
  simp only [ITree.bind_ret]
  repeat (rw [ITree.Iris.wpPure_later]; imodintro; iintro !>)
  rw [show ([] : List Int) ++ [10] ++ [20] ++ [12] ++ [5] = [10, 20, 12, 5] from rfl]
  simp only [show ([10, 20, 12, 5] : List Int) ≠ [] by decide, ↓reduceDIte, ITree.bind_ret]
  rw [show ([10, 20, 12, 5] : List Int).dropLast = [10, 20, 12] from rfl]
  simp only [show ¬((0 : Int) < 0) by decide, show ¬((2 : Int) < 0) by decide, ↓reduceIte,
    show (([10, 20, 12] : List Int)[Int.toNat 0]?) = some 10 from rfl,
    show (([10, 20, 12] : List Int)[Int.toNat 2]?) = some 12 from rfl,
    ITree.bind_ret, show (10 : Int) + 12 = 22 from rfl]
  repeat (rw [ITree.Iris.wpPure_later]; imodintro; iintro !>)
  dsimp only [ITree.Iris.wpPure]
  iapply ITree.Iris.wp_bind
  iapply wp_bump_at (hnonneg := by decide) (hlt := by decide)
  iintro !>
  dsimp only
  rw [ITree.bind_ret]
  repeat (rw [ITree.Iris.wp_later]; imodintro; iintro !>)
  simp only [show Int.toNat 1 = 1 from rfl, List.getElem_cons_succ, List.getElem_cons_zero, List.set]
  rw [show (20 : Int) + 100 = 120 from rfl]
  simp only [show ¬((1 : Int) < 0) by decide,
    show (([10, 120, 12] : List Int)[1]?) = some 120 from rfl,
    ↓reduceIte, ITree.bind_ret]
  repeat (rw [ITree.Iris.wp_later]; imodintro; iintro !>)
  iapply ITree.Iris.wp_bind
  iapply (wp_sum_pop_all [10, 120, 12])
  iintro %back Hback
  dsimp only
  rw [show ([10, 120, 12] : List Int).sum = 142 from rfl]
  simp only [↓reduceIte]
  repeat (rw [ITree.Iris.wp_later]; imodintro; iintro !>)
  iapply ITree.Iris.wp_bind
  iapply (ITree.Iris.wp_wand (Φ₁ := fun ys => iprop(⌜ys = []⌝))) $$ [] Hback
  iintro %ys %hys; subst ys
  repeat (rw [ITree.Iris.wp_later]; imodintro; iintro !>)
  dsimp only [vecLenFn, vecFreeFn]
  rw [ITree.bind_ret]
  simp only [List.length_nil, show ((0 : Nat) : Int) = 0 from rfl, ↓reduceIte, ITree.bind_ret]
  repeat (rw [ITree.Iris.wp_later]; imodintro; iintro !>)
  rw [ITree.Iris.wp_ret]; imodintro; ipureintro; first | rfl | trivial

end HighLevelWPs

section Adequacy

theorem sumPopAll_borrowChecksSem :
    LLBCSharp.BorrowChecksSem linkedProg.toSymbolicProg linkedProg.fnEnv
      (LLBCSharp.toSymbolicFunDecl sumPopAllDecl)
      (LLBCSharp.wrapFnToSem (LLBCSharp.toSymbolicFunDecl sumPopAllDecl) sum_pop_all) := by
  refine (sum_pop_all_borrow_checks.congr_fnEnv_called ?_).to_borrowChecksSem
  intro fn hmem
  have hcf : (LLBCSharp.toSymbolicFunDecl sumPopAllDecl).body.calledFuns = ["vec_pop"] := by decide
  rw [hcf] at hmem
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with rfl
  rfl

theorem bumpAt_borrowChecksSem :
    LLBCSharp.BorrowChecksSem linkedProg.toSymbolicProg linkedProg.fnEnv
      (LLBCSharp.toSymbolicFunDecl bumpAtDecl)
      (LLBCSharp.wrapFnToSem (LLBCSharp.toSymbolicFunDecl bumpAtDecl) bump_at) := by
  refine (bump_at_borrow_checks.congr_fnEnv_called ?_).to_borrowChecksSem
  intro fn hmem
  have hcf : (LLBCSharp.toSymbolicFunDecl bumpAtDecl).body.calledFuns = ["vec_index_mut"] := by decide
  rw [hcf] at hmem
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with rfl
  rfl

theorem main_borrowChecksSem :
    LLBCSharp.BorrowChecksSem linkedProg.toSymbolicProg linkedProg.fnEnv
      (LLBCSharp.toSymbolicFunDecl mainDecl)
      (LLBCSharp.wrapFnToSem (LLBCSharp.toSymbolicFunDecl mainDecl) main) := by
  refine (main_borrow_checks.congr_fnEnv_called ?_).to_borrowChecksSem
  intro fn hmem
  have hcf : (LLBCSharp.toSymbolicFunDecl mainDecl).body.calledFuns =
      ["vec_new", "vec_push", "vec_push", "vec_push", "vec_push", "vec_pop",
       "vec_index", "vec_index", "bump_at", "vec_index", "sum_pop_all", "vec_len", "vec_free"] := by decide
  rw [hcf] at hmem
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

theorem safe_borrowChecksSem :
    ∀ fd ∈ linkedProg.safeFuns,
      ∃ f_sem, linkedProg.fnEnv fd.name = some f_sem ∧
        LLBCSharp.BorrowChecksSem linkedProg.toSymbolicProg linkedProg.fnEnv
          (LLBCSharp.toSymbolicFunDecl fd) f_sem := by
  intro fd hfd
  simp only [linkedProg, safeFuns, List.mem_cons, List.not_mem_nil, or_false] at hfd
  rcases hfd with rfl | rfl | rfl
  · exact ⟨_, rfl, sumPopAll_borrowChecksSem⟩
  · exact ⟨_, rfl, bumpAt_borrowChecksSem⟩
  · exact ⟨_, rfl, main_borrowChecksSem⟩

theorem main_adequate :
    _root_.Iris.ProgramLogic.adequate .NotStuck (PL.Iris.Expr.call "main" [])
      (initPLProgRtState linkedProg.toPLProg) (fun v _ => v = .val [.lit .unit]) := by
  refine pl_adequate_unit_of_linked_pure_itree_wp (lp := linkedProg)
    (by decide) ?_ safe_borrowChecksSem ?_ (sig := mainDecl.sig) rfl (by rfl) (by rfl) main
    (f_sem := LLBCSharp.wrapFnToSem (LLBCSharp.toSymbolicFunDecl mainDecl) main) rfl
    (wrapFnToSem_nil_unit_eq (fd := LLBCSharp.toSymbolicFunDecl mainDecl) (f_main := main) rfl rfl rfl (HEq.rfl))
    wp_main
  · intro ef hef
    simp only [linkedProg, externFuns, List.mem_cons, List.not_mem_nil, or_false] at hef
    rcases hef with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact vecNew_wellFormed
    · exact vecLen_wellFormed
    · exact vecPush_wellFormed
    · exact vecPop_wellFormed
    · exact vecIndex_wellFormed
    · exact vecIndexMut_wellFormed
    · exact vecFree_wellFormed
  · intro _ ef hef
    simp only [linkedProg, externFuns, List.mem_cons, List.not_mem_nil, or_false] at hef
    rcases hef with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact vecNew_externFnBodySound rfl rfl
    · exact vecLen_externFnBodySound rfl rfl
    · exact vecPush_externFnBodySound rfl rfl
    · exact vecPop_externFnBodySound rfl rfl
    · exact vecIndex_externFnBodySound rfl rfl
    · exact vecIndexMut_externFnBodySound rfl rfl
    · exact vecFree_externFnBodySound rfl rfl

end Adequacy

private def externSigToStr (s : FunSig) : String :=
  s!"fn {s.name}({", ".intercalate (s.params.map fun p => s!"{p.1} : {p.2}")}) -> {s.retTy}"

def example_unsafe_extern_int_vec : IO Unit := do
  IO.println "=== unsafe_extern_int_vec ==="
  let externStr := "\n".intercalate (linkedProg.externFuns.map fun ef => externSigToStr ef.sig)
  IO.println s!"LLBC:\n{externStr}\n\n{safeFuns.toStr}\n"
  IO.println s!"Linked PL:\n{linkedProg.toPLProg.toStr}\n"

end LeanDev.LLBC.UnsafeExternIntVec
