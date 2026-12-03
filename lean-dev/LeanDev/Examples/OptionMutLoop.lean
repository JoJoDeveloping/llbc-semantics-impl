import LeanDev.Examples.Utils

namespace LeanDev.LLBC.OptionMutLoop
open LeanDev.LLBC Ergonomics

/-!
## Example: Branch Join & Loop over `Either<&'0 mut Int, ()>` (Stage 1a Flagship)
Demonstrates joining and looping over a sum type carrying a mutable borrow (`Val.symB`),
expanding `symB` via `expandSymSum`, mutating the inner `&mut int`, transitioning `Left → Right(())`
mid-loop, and closing the loop fixpoint via `StateRelITree.substSymB` (`LIMITATIONS.md §2.1`).
-/

/-- `Either<&'ρ mut int, ()>`: `Left p` carries `&'ρ mut int`, `Right ()` carries `()`. -/
abbrev OptionMutInt (ρ : RegionVar := 0) : Ty := .sum (.refMut ρ .int) .unit

def B_BR    : TypedVar := Var.of "b" .bool
def X_BR    : TypedVar := Var.of "x" (.refMut 0 .int)
def PX_BR   : TypedVar := Var.of "px" (.refMut 0 .int)
def OPT_BR  : TypedVar := Var.of "opt" (OptionMutInt 0)
def P_BR    : TypedVar := Var.of "p" (.refMut 0 .int)
def RET_BR  : TypedVar := Var.of "ret" .int

def optionMutBranchDecl : FunDecl := {
  name := "option_mut_branch"
  regions := [0]
  params := [B_BR.decl, X_BR.decl]
  locals := [PX_BR.decl, OPT_BR.decl, P_BR.decl]
  retVar := RET_BR
  retTy := .int
  body := seq [
    ifthen B_BR.copied
      (seq [
        PX_BR.assign_to (X_BR.deref.borrowed Mut),
        OPT_BR.assign_to (l PX_BR.moved .unit)
      ])
      (OPT_BR.assign_to (r u (.refMut 0 .int))),
    matchon OPT_BR
      (seq [
        P_BR.assign_to (OPT_BR.field Left).moved,
        P_BR.deref.assign_to (P_BR.deref.copied.add (i 10))
      ])
      skip,
    RET_BR.assign_to X_BR.deref.copied,
    ret
  ]
}

def INIT_LP  : TypedVar := Var.of "init_some" .bool
def N_LP     : TypedVar := Var.of "n" .int
def X_LP     : TypedVar := Var.of "x" .int
def PX_LP    : TypedVar := Var.of "px" (.refMut 0 .int)
def OPT_LP   : TypedVar := Var.of "opt" (OptionMutInt 0)
def C_LP     : TypedVar := Var.of "c" .int
def COND1_LP : TypedVar := Var.of "cond1" .bool
def COND2_LP : TypedVar := Var.of "cond2" .bool
def P_LP     : TypedVar := Var.of "p" (.refMut 0 .int)
def TMP_LP   : TypedVar := Var.of "tmp" (.refMut 0 .int)
def RET_LP   : TypedVar := Var.of "ret" .int

def optionMutLoopDecl : FunDecl := {
  name := "option_mut_loop"
  regions := []
  params := [INIT_LP.decl, N_LP.decl]
  locals := [X_LP.decl, PX_LP.decl, OPT_LP.decl, C_LP.decl,
             COND1_LP.decl, COND2_LP.decl, P_LP.decl, TMP_LP.decl]
  retVar := RET_LP
  retTy := .int
  body := seq [
    X_LP.assign_to (i 0),
    ifthen INIT_LP.copied
      (seq [
        PX_LP.assign_to (X_LP.borrowed Mut),
        OPT_LP.assign_to (l PX_LP.moved .unit)
      ])
      (OPT_LP.assign_to (r u (.refMut 0 .int))),
    C_LP.assign_to (i 0),
    looping (seq [
      COND1_LP.assign_to (C_LP.copied.eq N_LP.copied),
      ifthen COND1_LP.copied
        (break_n 0)
        (seq [
          matchon OPT_LP
            (seq [
              P_LP.assign_to (OPT_LP.field Left).moved,
              P_LP.deref.assign_to (P_LP.deref.copied.add (i 1)),
              COND2_LP.assign_to (C_LP.copied.eq (i 1)),
              ifthen COND2_LP.copied
                (OPT_LP.assign_to (r u (.refMut 0 .int)))
                (seq [
                  TMP_LP.assign_to (P_LP.deref.borrowed Mut),
                  OPT_LP.assign_to (l TMP_LP.moved .unit)
                ])
            ])
            (OPT_LP.assign_to (r u (.refMut 0 .int))),
          C_LP.assign_to (C_LP.copied.add (i 1)),
          continue_n 0
        ])
    ]),
    RET_LP.assign_to X_LP.copied,
    ret
  ]
}

def A_MAIN   : TypedVar := Var.of "a" .int
def B_MAIN   : TypedVar := Var.of "b" .int
def PA_MAIN  : TypedVar := Var.of "pa" (.refMut 0 .int)
def PB_MAIN  : TypedVar := Var.of "pb" (.refMut 0 .int)
def RA_MAIN  : TypedVar := Var.of "ra" .int
def RB_MAIN  : TypedVar := Var.of "rb" .int
def L1_MAIN  : TypedVar := Var.of "l1" .int
def L2_MAIN  : TypedVar := Var.of "l2" .int
def C1_MAIN  : TypedVar := Var.of "c1" .bool
def C2_MAIN  : TypedVar := Var.of "c2" .bool
def C3_MAIN  : TypedVar := Var.of "c3" .bool
def C4_MAIN  : TypedVar := Var.of "c4" .bool
def RET_MAIN : TypedVar := Var.of "ret" .unit

def mainDecl : FunDecl := {
  name := "main"
  regions := [0]
  params := []
  locals := [A_MAIN.decl, B_MAIN.decl, PA_MAIN.decl, PB_MAIN.decl,
             RA_MAIN.decl, RB_MAIN.decl, L1_MAIN.decl, L2_MAIN.decl,
             C1_MAIN.decl, C2_MAIN.decl, C3_MAIN.decl, C4_MAIN.decl]
  retVar := RET_MAIN
  retTy := .unit
  body := seq [
    A_MAIN.assign_to (i 5),
    B_MAIN.assign_to (i 5),
    PA_MAIN.assign_to (A_MAIN.borrowed Mut),
    call RA_MAIN "option_mut_branch" [b true, PA_MAIN.moved],
    PB_MAIN.assign_to (B_MAIN.borrowed Mut),
    call RB_MAIN "option_mut_branch" [b false, PB_MAIN.moved],
    C1_MAIN.assign_to (RA_MAIN.copied.eq (i 15)),
    assert_ C1_MAIN.copied,
    C2_MAIN.assign_to (RB_MAIN.copied.eq (i 5)),
    assert_ C2_MAIN.copied,
    call L1_MAIN "option_mut_loop" [b true, i 4],
    call L2_MAIN "option_mut_loop" [b false, i 4],
    C3_MAIN.assign_to (L1_MAIN.copied.eq (i 2)),
    assert_ C3_MAIN.copied,
    C4_MAIN.assign_to (L2_MAIN.copied.eq (i 0)),
    assert_ C4_MAIN.copied,
    RET_MAIN.assign_to u,
    ret
  ]
}

def prog : Prog := [optionMutBranchDecl, optionMutLoopDecl, mainDecl]

#compile_llbc_prog prog

section WPSpecs

open LeanDev.ITree
open LeanDev.ITree.Iris
open _root_.Iris _root_.Iris.BI _root_.Iris.ProofMode

theorem wp_option_mut_branch {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF]
    (b : Bool) (x : Int) :
    ⊢@{IProp GF} wpPure ⊤ (option_mut_branch (b, x)) (fun r =>
      iprop(⌜r.1 = (if b then x + 10 else x)⌝ ∗
        wpPure ⊤ (r.2 ()) (fun x' => iprop(⌜x' = (if b then x + 10 else x)⌝)))) := by
  cases b <;> dsimp only [option_mut_branch, LLBCSharp.toSymbolicTy, LLBCSharp.eraseTy]
  · erw [wpPure_ret]
    imodintro
    isplitl []
    · ipureintro; rfl
    · erw [wpPure_ret]
      wp_pures
  · erw [wpPure_ret]
    imodintro
    isplitl []
    · ipureintro; rfl
    · erw [wpPure_ret]
      wp_pures

theorem wp_option_mut_loop_four {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF]
    (init_some : Bool) :
    ⊢@{IProp GF} wpPure ⊤ (option_mut_loop (init_some, 4))
      (fun r => iprop(⌜r = (if init_some then 2 else 0)⌝)) := by
  cases init_some <;>
    dsimp only [option_mut_loop, LLBCSharp.toSymbolicTy, LLBCSharp.eraseTy, LLBCSharp.toSymbolicVarTy] <;>
    wp_bind
  · erw [ITree.loop_unfold]; wp_bind; simp only [show ¬((0 : Int) = 4) from by decide, ↓reduceIte, Int.reduceAdd]; wp_pures; wp_step_later
    erw [ITree.loop_unfold]; wp_bind; simp only [show ¬((1 : Int) = 4) from by decide, ↓reduceIte, Int.reduceAdd]; wp_pures; wp_step_later
    erw [ITree.loop_unfold]; wp_bind; simp only [show ¬((2 : Int) = 4) from by decide, ↓reduceIte, Int.reduceAdd]; wp_pures; wp_step_later
    erw [ITree.loop_unfold]; wp_bind; simp only [show ¬((3 : Int) = 4) from by decide, ↓reduceIte, Int.reduceAdd]; wp_pures; wp_step_later
    erw [ITree.loop_unfold]; wp_bind; simp only [↓reduceIte]; wp_pures
  · erw [ITree.loop_unfold]; wp_bind; simp only [show ¬((0 : Int) = 4) from by decide, show ¬((0 : Int) = 1) from by decide, ↓reduceIte, Int.reduceAdd]; wp_pures; wp_step_later
    erw [ITree.loop_unfold]; wp_bind; simp only [show ¬((1 : Int) = 4) from by decide, ↓reduceIte, Int.reduceAdd]; wp_pures; wp_step_later
    erw [ITree.loop_unfold]; wp_bind; simp only [show ¬((2 : Int) = 4) from by decide, ↓reduceIte, Int.reduceAdd]; wp_pures; wp_step_later
    erw [ITree.loop_unfold]; wp_bind; simp only [show ¬((3 : Int) = 4) from by decide, ↓reduceIte, Int.reduceAdd]; wp_pures; wp_step_later
    erw [ITree.loop_unfold]; wp_bind; simp only [↓reduceIte]; wp_pures

theorem wp_main {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF] :
    ⊢@{IProp GF} wpPure ⊤ (main ()) (fun r => iprop(⌜r = ()⌝)) := by
  dsimp only [main, LLBCSharp.toSymbolicFunDecl, optionMutBranchDecl,
    LLBCSharp.toSymbolicTy, LLBCSharp.eraseTy, LLBCSharp.EraseBackTuple,
    LLBCSharp.EraseTupleD, LLBCSharp.EraseBackClosure, LLBCSharp.Ty.mutBorrowDataTysAt,
    LLBCSharp.FunDecl.backOutDataTysAt]
  wp_step_later
  wp_bind
  ihave Hra := wp_option_mut_branch (GF := GF) true 5
  iapply LeanDev.ITree.Iris.wp_wand $$ [] Hra
  iintro %ra ⟨%hra, Hra_back⟩
  simp only [↓reduceIte, Int.reduceAdd] at hra
  wp_step_later
  wp_bind
  ihave Hrb := wp_option_mut_branch (GF := GF) false 5
  iapply LeanDev.ITree.Iris.wp_wand $$ [Hra_back] Hrb
  iintro %rb ⟨%hrb, Hrb_back⟩
  simp only [Bool.false_eq_true, ↓reduceIte] at hrb
  rw [hra, hrb]
  simp only [↓reduceIte]
  wp_step_later
  wp_bind
  ihave Hl1 := wp_option_mut_loop_four (GF := GF) true
  iapply LeanDev.ITree.Iris.wp_wand $$ [Hra_back Hrb_back] Hl1
  iintro %l1 %hl1
  simp only [↓reduceIte] at hl1
  subst hl1
  wp_step_later
  wp_bind
  ihave Hl2 := wp_option_mut_loop_four (GF := GF) false
  iapply LeanDev.ITree.Iris.wp_wand $$ [Hra_back Hrb_back] Hl2
  iintro %l2 %hl2
  simp only [Bool.false_eq_true, ↓reduceIte] at hl2
  subst hl2
  simp only [↓reduceIte]
  wp_bind
  iapply LeanDev.ITree.Iris.wp_wand $$ [Hrb_back] Hra_back
  iintro %_ %_
  wp_bind
  iapply LeanDev.ITree.Iris.wp_wand $$ [] Hrb_back
  iintro %_ %_
  wp_pures

/-- End-to-end Iris adequacy for `main` in compiled `PL`. -/
theorem main_adequate :
    _root_.Iris.ProgramLogic.adequate .NotStuck
      (PL.Iris.Expr.call "main" [])
      (initPLRtState prog)
      (fun v _ => v = .val [.lit .unit]) :=
  pl_adequate_unit_of_itree_wp (fd := mainDecl) main prog_borrow_checks (by simp [prog])
    ⟨_, prog_fnEnv_main, rfl⟩ (fun [_] => wp_main)

end WPSpecs

def example_option_mut_loop : IO Unit := printExample "option_mut_loop" prog

def runExample : IO Unit := example_option_mut_loop

end LeanDev.LLBC.OptionMutLoop
