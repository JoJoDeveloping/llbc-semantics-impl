import LeanDev.Examples.Lib.BoxLeakVal
import LeanDev.Examples.Lib.MemSwap
import LeanDev.Examples.Lib.Cell
import LeanDev.Examples.NormITreeLhs
import LeanDev.Examples.Utils.BorrowCheck
import LeanDev.Examples.Utils.BorrowCheckDag
import LeanDev.Examples.Utils.EvalStmt
import LeanDev.Examples.Utils.ReorgAndStateRel
import LeanDev.Examples.Utils.Ergonomics
import LeanDev.LinkedProgNestedLift

/-!
# Concrete Safe `Box::leak` Callers (`Examples/GenericSafeBoxLeakCallers.lean`)

Stage 4 concrete `SafeFunDecl`s (`leak_and_swap_int`, `leak_and_swap_cell`) matching
`substGFunDecl` of `leakAndSwapGenDecl`, together with closed main callers
(`main_leak_and_swap_int`, `main_leak_and_swap_cell`) and `BorrowChecksSafeNested`
derivations compiled via `synthesizeFunSemITree?` + `borrowChecksSafeNested_of_flat_compiled`,
plus concrete `ExternFunNested` tables (`boxLeakCellExterns`, `boxLeakIntExterns`) with
`WellFormed` and `ExternFnBodySoundNested` proofs.
-/

namespace LeanDev.LLBC.GenericSafeBoxLeakCallers

open LeanDev
open LeanDev.ITree LeanDev.ITree.Iris
open LeanDev.LLBC Ergonomics
open LeanDev.LLBCSharp
open LeanDev.LLBC.BoxLeakValLib
open LeanDev.LLBC.MemSwapLib
open LeanDev.LLBC.CellLib
open LeanDev.UnsafeAutomation
open _root_.Iris _root_.Iris.BI _root_.Iris.ProofMode

private abbrev noPol : LLBCSharp.State → LLBCSharp.Stmt → Option (List ReorgStep) := fun _ _ => none

private theorem borrowChecksSafeNested_of_synthSome {E : Effect}
    {prog : LLBCSharp.Prog} {fnEnv : FnEnv E} {fd : LLBCSharp.FunDecl} {fuel : Nat}
    (hsome : (synthesizeFunSemITree? noPol prog fnEnv fd fuel).isSome = true) :
    BorrowChecksSafeNested prog fnEnv fd
      ((synthesizeFunSemITree? noPol prog fnEnv fd fuel).get hsome) :=
  borrowChecksSafeNested_of_flat_compiled
    (borrowChecksSem_of_synthesizeFunSemITree? (Option.some_get hsome).symm)

/-! ## Section 1: Concrete `leak_and_swap` `SafeFunDecl`s (`Int` and `Cell<Int>`) -/

/-- Concrete `SafeFunDecl` matching `substGFunDecl (fun _ => τ) leakAndSwapGenDecl`
    (`fn leak_and_swap<'0>(x : τ, y : τ) -> &'0 mut τ`). -/
def leakAndSwapSafeDeclOf (τ : LLBC.Ty) : SafeFunDecl :=
  let rTy : LLBC.Ty := .refMut 0 τ
  let rbTy : LLBC.Ty := .refMut 1 τ
  let r2Ty : LLBC.Ty := .refMut 2 τ
  { decl :=
      { name := "leak_and_swap"
        regions := [0]
        params := [("x", τ), ("y", τ)]
        locals := [("r1", rTy), ("y_loc", τ), ("r1_rb", rbTy), ("r2", r2Ty), ("u", .unit)]
        retVar := "ret"
        retTy := rTy
        body :=
          .seq (.call (.var "r1" rTy) "box_leak_val" [.move (.var "x" τ)])
            (.seq (.assign (.var "y_loc" τ) (.op (.move (.var "y" τ))))
              (.seq (.assign (.var "r1_rb" rbTy) (.mutBorrow (.deref (.var "r1" rTy))))
                (.seq (.assign (.var "r2" r2Ty) (.mutBorrow (.var "y_loc" τ)))
                  (.seq (.call (.var "u" .unit) "mem_swap"
                      [.move (.var "r1_rb" rbTy), .move (.var "r2" r2Ty)])
                    (.seq (.assign (.var "ret" rTy) (.op (.move (.var "r1" rTy)))) .ret)))))
        outlives := [] } }

def leakAndSwapIntSafeDecl : SafeFunDecl := leakAndSwapSafeDeclOf .int
def leakAndSwapCellIntSafeDecl : SafeFunDecl := leakAndSwapSafeDeclOf (.adt (cellSpec .int))

abbrev leakAndSwapIntDecl : LLBC.FunDecl := leakAndSwapIntSafeDecl.decl
abbrev leakAndSwapCellIntDecl : LLBC.FunDecl := leakAndSwapCellIntSafeDecl.decl

theorem leakAndSwapIntSafeDecl_wf :
    funDeclNestedSigWF leakAndSwapIntSafeDecl.toSymbolicFunDecl = true := by decide

theorem leakAndSwapCellIntSafeDecl_wf :
    funDeclNestedSigWF leakAndSwapCellIntSafeDecl.toSymbolicFunDecl = true := by decide

/-! ## Section 2: Concrete Closed Callers (`main_leak_and_swap_int`, `main_leak_and_swap_cell`) -/

def mainLeakAndSwapIntDecl : LLBC.FunDecl :=
  let (r, v, cond, ret) :=
    (Var.of "r" (.refMut 0 .int), Var.of "v" .int, Var.of "cond" .bool, Var.of "ret" .int)
  { name := "main_leak_and_swap_int"
    regions := [0]
    params := []
    locals := [r.decl, v.decl, cond.decl]
    retVar := ret
    retTy := .int
    body := seq
      [ call r "leak_and_swap" [i 10, i 42]
      , v.assign_to r.deref.copied
      , cond.assign_to (v.copied.eq (i 42))
      , assert_ cond.copied
      , ret.assign_to (i 0)
      , .ret ] }

private abbrev cellIntTy : LLBC.Ty := .adt (cellSpec .int)

def mainLeakAndSwapCellDecl : LLBC.FunDecl :=
  let (c1, c2, r) := (Var.of "c1" cellIntTy, Var.of "c2" cellIntTy, Var.of "r" (.refMut 0 cellIntTy))
  let (rc, v, cond, ret) := (Var.of "rc" (.ref 1 cellIntTy), Var.of "v" .int, Var.of "cond" .bool, Var.of "ret" .int)
  { name := "main_leak_and_swap_cell"
    regions := [0, 1]
    params := []
    locals := [c1.decl, c2.decl, r.decl, rc.decl, v.decl, cond.decl]
    retVar := ret
    retTy := .int
    body := seq
      [ call c1 "cell_new" [i 10]
      , call c2 "cell_new" [i 42]
      , call r "leak_and_swap" [c1.moved, c2.moved]
      , rc.assign_to (r.deref.borrowed Shr)
      , call v "cell_get" [rc.moved]
      , cond.assign_to (v.copied.eq (i 42))
      , assert_ cond.copied
      , ret.assign_to (i 0)
      , .ret ] }

theorem mainLeakAndSwapIntDecl_wf :
    funDeclNestedSigWF (SafeFunDecl.ofDecl mainLeakAndSwapIntDecl).toSymbolicFunDecl = true := by decide

theorem mainLeakAndSwapCellDecl_wf :
    funDeclNestedSigWF (SafeFunDecl.ofDecl mainLeakAndSwapCellDecl).toSymbolicFunDecl = true := by decide

/-! ## Section 3: Concrete Extern Tables (`boxLeakIntExterns`, `boxLeakCellExterns`) -/

def boxLeakExternsOf (τ : LLBC.Ty) : List (ExternFunNested SpecE) :=
  [ (boxLeakValExternOf τ "box_leak_val").toNested
  , (memSwapExternOf τ "mem_swap").toNested ]

def boxLeakIntExterns : List (ExternFunNested SpecE) :=
  boxLeakExternsOf .int

def boxLeakCellExterns : List (ExternFunNested SpecE) :=
  boxLeakExternsOf cellIntTy ++
  [ (cellNewExternOf .int "cell_new").toNested
  , (cellGetExternOf .int rfl "cell_get").toNested ]

theorem boxLeakIntExterns_wf : ∀ ef ∈ boxLeakIntExterns, ef.WellFormed := by
  intro ef hef
  simp only [boxLeakIntExterns, boxLeakExternsOf, List.mem_cons, List.not_mem_nil, or_false] at hef
  rcases hef with rfl | rfl
  · exact ExternFun.toNested_wellFormed (boxLeakValExternOf_wellFormed .int "box_leak_val")
      (boxLeakValExternOf_isFlatWF .int rfl "box_leak_val")
  · exact ExternFun.toNested_wellFormed (memSwapExternOf_wellFormed .int "mem_swap") (by decide)

theorem boxLeakCellExterns_wf : ∀ ef ∈ boxLeakCellExterns, ef.WellFormed := by
  intro ef hef
  simp only [boxLeakCellExterns, boxLeakExternsOf, List.cons_append, List.nil_append,
    List.mem_cons, List.not_mem_nil, or_false] at hef
  rcases hef with rfl | rfl | rfl | rfl
  · exact ExternFun.toNested_wellFormed (boxLeakValExternOf_wellFormed cellIntTy "box_leak_val")
      (boxLeakValExternOf_isFlatWF cellIntTy rfl "box_leak_val")
  · exact ExternFun.toNested_wellFormed (memSwapExternOf_wellFormed cellIntTy "mem_swap") (by decide)
  · exact ExternFun.toNested_wellFormed (cellNew_wellFormed .int "cell_new") (by decide)
  · exact ExternFun.toNested_wellFormed (cellGet_wellFormed .int rfl "cell_get") (by decide)

theorem boxLeakIntExterns_sound {hlc : HasLC} {st : _root_.Iris.Stuckness}
    {GF : BundledGFunctors} [LLBC.Iris.LLBCBaseGS hlc GF]
    {lp : LinkedProgNested SpecE}
    (hsub : ∀ ef ∈ boxLeakIntExterns, ef ∈ lp.externFuns)
    (hnd : (lp.allSigs.map (·.name)).Nodup)
    (MSpecs : LLBC.ThreadId → MagicSpecs GF SpecE) :
    ∀ ef ∈ boxLeakIntExterns,
      let _ : LLBC.Iris.LLBCGS hlc GF := lpNestedGS lp
      @ExternFnBodySoundNested hlc st GF _ SpecE MSpecs lp ef := by
  intro ef hef
  have hmem_lp : ef ∈ lp.externFuns := hsub ef hef
  simp only [boxLeakIntExterns, boxLeakExternsOf, List.mem_cons, List.not_mem_nil, or_false] at hef
  rcases hef with rfl | rfl
  · refine externFnBodySound_toNested_leaf_of_mem
      (boxLeakValExternOf_isFlatWF .int rfl "box_leak_val") hnd hmem_lp ?_
    exact boxLeakValExternOf_externFnBodySound MSpecs .int rfl rfl
  · refine externFnBodySound_toNested_leaf_of_mem (by decide) hnd hmem_lp ?_
    exact memSwapExternOf_externFnBodySound MSpecs .int rfl rfl

theorem boxLeakCellExterns_sound {hlc : HasLC} {st : _root_.Iris.Stuckness}
    {GF : BundledGFunctors} [LLBC.Iris.LLBCBaseGS hlc GF] [CellGpreS GF]
    {lp : LinkedProgNested SpecE}
    (hsub : ∀ ef ∈ boxLeakCellExterns, ef ∈ lp.externFuns)
    (hnd : (lp.allSigs.map (·.name)).Nodup)
    (hadt : HasCellAdtEnv (lp.adtEnv (hlc := hlc) (GF := GF)))
    {MSpecs : LLBC.ThreadId → MagicSpecs GF SpecE}
    (hm :
      let _ : LLBC.Iris.LLBCGS hlc GF := lpNestedGS lp
      HasCellMagicSpecs (hlc := hlc) (GF := GF) MSpecs) :
    ∀ ef ∈ boxLeakCellExterns,
      let _ : LLBC.Iris.LLBCGS hlc GF := lpNestedGS lp
      @ExternFnBodySoundNested hlc st GF _ SpecE MSpecs lp ef := by
  intro ef hef
  have hmem_lp : ef ∈ lp.externFuns := hsub ef hef
  simp only [boxLeakCellExterns, boxLeakExternsOf, List.cons_append, List.nil_append,
    List.mem_cons, List.not_mem_nil, or_false] at hef
  rcases hef with rfl | rfl | rfl | rfl
  · refine externFnBodySound_toNested_leaf_of_mem
      (boxLeakValExternOf_isFlatWF cellIntTy rfl "box_leak_val") hnd hmem_lp ?_
    exact boxLeakValExternOf_externFnBodySound MSpecs cellIntTy rfl rfl
  · refine externFnBodySound_toNested_leaf_of_mem (by decide) hnd hmem_lp ?_
    exact memSwapExternOf_externFnBodySound MSpecs cellIntTy rfl rfl
  · refine externFnBodySound_toNested_leaf_of_mem (by decide) hnd hmem_lp ?_
    exact cellNew_externFnBodySound .int rfl rfl hadt hm
  · refine externFnBodySound_toNested_leaf_of_mem (by decide) hnd hmem_lp ?_
    exact cellGet_externFnBodySound .int rfl rfl rfl hadt hm

/-! ## Section 4: `synthesizeFunSemITree?` & `BorrowChecksSafeNested` for Callers -/

def mainLeakAndSwapIntProg : LLBCSharp.Prog :=
  SafeProg.toSymbolicProg [leakAndSwapIntSafeDecl, SafeFunDecl.ofDecl mainLeakAndSwapIntDecl] ++
    boxLeakIntExterns.map (·.toSymbolicStub)

def mainLeakAndSwapIntSem {E : Effect} (fnEnv : FnEnv E) : FnSem E :=
  (synthesizeFunSemITree? noPol mainLeakAndSwapIntProg fnEnv (toSymbolicFunDecl mainLeakAndSwapIntDecl) 200).get rfl

theorem mainLeakAndSwapInt_borrowChecksSafeNested {E : Effect} (fnEnv : FnEnv E) :
    BorrowChecksSafeNested mainLeakAndSwapIntProg fnEnv (toSymbolicFunDecl mainLeakAndSwapIntDecl)
      (mainLeakAndSwapIntSem fnEnv) :=
  borrowChecksSafeNested_of_synthSome rfl

def mainLeakAndSwapCellProg : LLBCSharp.Prog :=
  SafeProg.toSymbolicProg [leakAndSwapCellIntSafeDecl, SafeFunDecl.ofDecl mainLeakAndSwapCellDecl] ++
    boxLeakCellExterns.map (·.toSymbolicStub)

def mainLeakAndSwapCellSem {E : Effect} (fnEnv : FnEnv E) : FnSem E :=
  (synthesizeFunSemITree? noPol mainLeakAndSwapCellProg fnEnv (toSymbolicFunDecl mainLeakAndSwapCellDecl) 200).get rfl

theorem mainLeakAndSwapCell_borrowChecksSafeNested {E : Effect} (fnEnv : FnEnv E) :
    BorrowChecksSafeNested mainLeakAndSwapCellProg fnEnv (toSymbolicFunDecl mainLeakAndSwapCellDecl)
      (mainLeakAndSwapCellSem fnEnv) :=
  borrowChecksSafeNested_of_synthSome rfl

end LeanDev.LLBC.GenericSafeBoxLeakCallers
