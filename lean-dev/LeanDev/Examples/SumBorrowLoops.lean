import LeanDev.Examples.Utils

namespace LeanDev.LLBC.SumBorrowLoops
open LeanDev.LLBC Ergonomics

/-!
## Flagship Sum-Borrow Loop Verification Suite (`PLAN_SUM_BORROW_LOOPS.md §3`)

End-to-end `#compile_llbc_prog` borrow-checking, concrete `ITree` `wpPure` proofs, and closed
`PL.Iris` `.NotStuck` adequacy theorems covering all three borrow-bearing sum loop patterns:
1. `LocalOptionMut`: Pattern A concrete `Left(&mut x)` entry without pre-loop `if/else`,
   regionless `brk 0` teardown, and early `break` clean `.symB` drop on `Stmt.ret`.
2. `ParamOptionMut`: Pattern A `'0` parameter borrows (`step_option_mut<'0>`) with early `break`
   while `opt` is `.symB` and post-loop `match opt` mutation.
3. `OptionShr`: Pattern B shared-borrow `Either<&'a Int, ()>` loops (both local and `'0` param)
   reading via `copy` and `move` projections.
4. `EitherTwoMut`: Pattern C two-variant `Either<&'a mut Int, &'b mut Int>` loops in both
   single-region (`[0]`) and distinct-region (`[0, 1]`) configurations.
-/

abbrev checkEq (c : TypedVar) (lhs rhs : Operand) : Stmt :=
  seq [c.assign_to (lhs.eq rhs), assert_ c.copied]

private abbrev OptionMutInt (ρ : RegionVar := 0) : Ty := .sum (.refMut ρ .int) .unit
private abbrev C      : TypedVar := Var.of "c" .int
private abbrev N      : TypedVar := Var.of "n" .int
private abbrev A      : TypedVar := Var.of "a" .int
private abbrev B      : TypedVar := Var.of "b" .int
private abbrev COND   : TypedVar := Var.of "cond" .bool
private abbrev RET_V  : TypedVar := Var.of "ret" .int
private abbrev RETU_V : TypedVar := Var.of "ret" .unit
private abbrev CHK    : TypedVar := Var.of "chk" .bool
private abbrev R1     : TypedVar := Var.of "r1" .int
private abbrev R2     : TypedVar := Var.of "r2" .int
private abbrev R3     : TypedVar := Var.of "r3" .int
private abbrev R4     : TypedVar := Var.of "r4" .int

/-! ### 1. Pattern A — Local Concrete-Entry + Early-`break` Clean Drop -/
namespace LocalOptionMut

def X   : TypedVar := Var.of "x" .int
def Y   : TypedVar := Var.of "y" .int
def PX  : TypedVar := Var.of "px" (.refMut 0 .int)
def PY  : TypedVar := Var.of "py" (.refMut 0 .int)
def OPT : TypedVar := Var.of "opt" (OptionMutInt 0)
def P   : TypedVar := Var.of "p" (.refMut 0 .int)

def localOptionMutLoopDecl : FunDecl := {
  name := "local_option_mut_loop", regions := [], params := []
  locals := [X.decl, Y.decl, PX.decl, PY.decl, OPT.decl, P.decl, C.decl, COND.decl]
  retVar := RET_V, retTy := .int
  body := seq [
    X.assign_to (i 1), Y.assign_to (i 2), PX.assign_to (X.borrowed Mut),
    OPT.assign_to (l PX.moved .unit), C.assign_to (i 0),
    looping (seq [
      matchon OPT
        (seq [
          P.assign_to (OPT.field Left).moved,
          P.deref.assign_to (P.deref.copied.add (i 10)),
          COND.assign_to (C.copied.eq (i 0)),
          ifthen COND.copied (seq [PY.assign_to (Y.borrowed Mut), OPT.assign_to (l PY.moved .unit)])
            (OPT.assign_to (r u (.refMut 0 .int))),
          C.assign_to (C.copied.add (i 1)), continue_n 0
        ])
        (break_n 0)
    ]),
    RET_V.assign_to (X.copied.add Y.copied), ret
  ]
}

def localOptionMutEarlyDropDecl : FunDecl := {
  name := "local_option_mut_early_drop", regions := [], params := [N.decl]
  locals := [X.decl, Y.decl, PX.decl, PY.decl, OPT.decl, P.decl, C.decl, COND.decl]
  retVar := RET_V, retTy := .int
  body := seq [
    X.assign_to (i 10), Y.assign_to (i 20), PX.assign_to (X.borrowed Mut),
    OPT.assign_to (l PX.moved .unit), C.assign_to (i 0),
    looping (seq [
      COND.assign_to (C.copied.eq N.copied),
      ifthen COND.copied (break_n 0)
        (seq [
          matchon OPT
            (seq [
              P.assign_to (OPT.field Left).moved,
              P.deref.assign_to (P.deref.copied.add (i 1)),
              COND.assign_to (C.copied.eq (i 0)),
              ifthen COND.copied (seq [PY.assign_to (Y.borrowed Mut), OPT.assign_to (l PY.moved .unit)])
                (OPT.assign_to (r u (.refMut 0 .int)))
            ])
            (OPT.assign_to (r u (.refMut 0 .int))),
          C.assign_to (C.copied.add (i 1)), continue_n 0
        ])
    ]),
    RET_V.assign_to C.copied, ret
  ]
}

def mainDecl : FunDecl := {
  name := "main", regions := [], params := []
  locals := [R1.decl, R2.decl, R3.decl, R4.decl, CHK.decl]
  retVar := RETU_V, retTy := .unit
  body := seq [
    call R1 "local_option_mut_loop" [], checkEq CHK R1.copied (i 23),
    call R2 "local_option_mut_early_drop" [i 0], checkEq CHK R2.copied (i 0),
    call R3 "local_option_mut_early_drop" [i 1], checkEq CHK R3.copied (i 1),
    call R4 "local_option_mut_early_drop" [i 3], checkEq CHK R4.copied (i 3),
    RETU_V.assign_to u, ret
  ]
}

def prog : Prog := [localOptionMutLoopDecl, localOptionMutEarlyDropDecl, mainDecl]
#compile_llbc_prog prog

section WPSpecs
open LeanDev.ITree LeanDev.ITree.Iris _root_.Iris _root_.Iris.BI _root_.Iris.ProofMode

theorem wp_local_option_mut_loop {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF] :
    ⊢@{IProp GF} wpPure ⊤ (local_option_mut_loop ()) (fun r => iprop(⌜r = 23⌝)) := by
  dsimp only [local_option_mut_loop, LLBCSharp.toSymbolicTy, LLBCSharp.eraseTy, LLBCSharp.toSymbolicVarTy]
  wp_bind
  erw [ITree.loop_unfold]; wp_bind; simp only [↓reduceIte, Int.reduceAdd]; wp_pures; wp_step_later
  erw [ITree.loop_unfold]; wp_bind; simp only [show ¬((1 : Int) = 0) from by decide, ↓reduceIte, Int.reduceAdd]; wp_pures; wp_step_later
  erw [ITree.loop_unfold]; wp_pures

theorem wp_local_option_mut_early_drop_0 {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF] :
    ⊢@{IProp GF} wpPure ⊤ (local_option_mut_early_drop 0) (fun r => iprop(⌜r = 0⌝)) := by
  dsimp only [local_option_mut_early_drop, LLBCSharp.toSymbolicTy, LLBCSharp.eraseTy, LLBCSharp.toSymbolicVarTy]
  wp_bind; erw [ITree.loop_unfold]; wp_bind; simp only [↓reduceIte]; wp_pures

theorem wp_local_option_mut_early_drop_1 {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF] :
    ⊢@{IProp GF} wpPure ⊤ (local_option_mut_early_drop 1) (fun r => iprop(⌜r = 1⌝)) := by
  dsimp only [local_option_mut_early_drop, LLBCSharp.toSymbolicTy, LLBCSharp.eraseTy, LLBCSharp.toSymbolicVarTy]
  wp_bind
  erw [ITree.loop_unfold]; wp_bind; simp only [show ¬((0 : Int) = 1) from by decide, ↓reduceIte, Int.reduceAdd]; wp_pures; wp_step_later
  erw [ITree.loop_unfold]; wp_bind; simp only [↓reduceIte]; wp_pures

theorem wp_local_option_mut_early_drop_3 {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF] :
    ⊢@{IProp GF} wpPure ⊤ (local_option_mut_early_drop 3) (fun r => iprop(⌜r = 3⌝)) := by
  dsimp only [local_option_mut_early_drop, LLBCSharp.toSymbolicTy, LLBCSharp.eraseTy, LLBCSharp.toSymbolicVarTy]
  wp_bind
  erw [ITree.loop_unfold]; wp_bind; simp only [show ¬((0 : Int) = 3) from by decide, ↓reduceIte, Int.reduceAdd]; wp_pures; wp_step_later
  erw [ITree.loop_unfold]; wp_bind; simp only [show ¬((1 : Int) = 3) from by decide, show ¬((1 : Int) = 0) from by decide, ↓reduceIte, Int.reduceAdd]; wp_pures; wp_step_later
  erw [ITree.loop_unfold]; wp_bind; simp only [show ¬((2 : Int) = 3) from by decide, ↓reduceIte, Int.reduceAdd]; wp_pures; wp_step_later
  erw [ITree.loop_unfold]; wp_bind; simp only [↓reduceIte]; wp_pures

theorem wp_main {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF] :
    ⊢@{IProp GF} wpPure ⊤ (main ()) (fun r => iprop(⌜r = ()⌝)) := by
  dsimp only [main]
  wp_step_later; wp_bind; ihave H1 := wp_local_option_mut_loop (GF := GF)
  iapply LeanDev.ITree.Iris.wp_wand $$ [] H1; iintro %r1 %hr1; subst hr1; simp only [↓reduceIte]
  wp_step_later; wp_bind; ihave H2 := wp_local_option_mut_early_drop_0 (GF := GF)
  iapply LeanDev.ITree.Iris.wp_wand $$ [] H2; iintro %r2 %hr2; subst hr2; simp only [↓reduceIte]
  wp_step_later; wp_bind; ihave H3 := wp_local_option_mut_early_drop_1 (GF := GF)
  iapply LeanDev.ITree.Iris.wp_wand $$ [] H3; iintro %r3 %hr3; subst hr3; simp only [↓reduceIte]
  wp_step_later; wp_bind; ihave H4 := wp_local_option_mut_early_drop_3 (GF := GF)
  iapply LeanDev.ITree.Iris.wp_wand $$ [] H4; iintro %r4 %hr4; subst hr4; simp only [↓reduceIte]; wp_pures

theorem main_adequate :
    _root_.Iris.ProgramLogic.adequate .NotStuck (PL.Iris.Expr.call "main" [])
      (initPLRtState prog) (fun v _ => v = .val [.lit .unit]) :=
  pl_adequate_unit_of_itree_wp (fd := mainDecl) main prog_borrow_checks (by simp [prog])
    ⟨_, prog_fnEnv_main, rfl⟩ (fun [_] => wp_main)

end WPSpecs
end LocalOptionMut

/-! ### 2. Pattern A — `'0` Parameter Borrows + Post-Loop `match opt` After Early `break` -/
namespace ParamOptionMut

def X   : TypedVar := Var.of "x" (.refMut 0 .int)
def Y   : TypedVar := Var.of "y" (.refMut 0 .int)
def PX  : TypedVar := Var.of "px" (.refMut 0 .int)
def PY  : TypedVar := Var.of "py" (.refMut 0 .int)
def OPT : TypedVar := Var.of "opt" (OptionMutInt 0)
def P   : TypedVar := Var.of "p" (.refMut 0 .int)
def PA  : TypedVar := Var.of "pa" (.refMut 0 .int)
def PB  : TypedVar := Var.of "pb" (.refMut 0 .int)

def stepOptionMutDecl : FunDecl := {
  name := "step_option_mut", regions := [0], params := [N.decl, X.decl, Y.decl]
  locals := [PX.decl, PY.decl, OPT.decl, P.decl, C.decl, COND.decl]
  retVar := RET_V, retTy := .int
  body := seq [
    PX.assign_to (X.deref.borrowed Mut), OPT.assign_to (l PX.moved .unit), C.assign_to (i 0),
    looping (seq [
      COND.assign_to (C.copied.eq N.copied),
      ifthen COND.copied (break_n 0) skip,
      matchon OPT
        (seq [
          P.assign_to (OPT.field Left).moved,
          P.deref.assign_to (P.deref.copied.add (i 10)),
          COND.assign_to (C.copied.eq (i 0)),
          ifthen COND.copied (seq [PY.assign_to (Y.deref.borrowed Mut), OPT.assign_to (l PY.moved .unit)])
            (OPT.assign_to (r u (.refMut 0 .int)))
        ])
        (OPT.assign_to (r u (.refMut 0 .int))),
      C.assign_to (C.copied.add (i 1)), continue_n 0
    ]),
    matchon OPT (seq [P.assign_to (OPT.field Left).moved, P.deref.assign_to (P.deref.copied.add (i 100))]) skip,
    RET_V.assign_to C.copied, ret
  ]
}

def mainDecl : FunDecl := {
  name := "main", regions := [], params := []
  locals := [A.decl, B.decl, PA.decl, PB.decl, R1.decl, R2.decl, R3.decl, CHK.decl]
  retVar := RETU_V, retTy := .unit
  body := seq [
    A.assign_to (i 1), B.assign_to (i 2), PA.assign_to (A.borrowed Mut), PB.assign_to (B.borrowed Mut),
    call R1 "step_option_mut" [i 0, PA.moved, PB.moved],
    checkEq CHK R1.copied (i 0), checkEq CHK A.copied (i 101), checkEq CHK B.copied (i 2),
    PA.assign_to (A.borrowed Mut), PB.assign_to (B.borrowed Mut),
    call R2 "step_option_mut" [i 1, PA.moved, PB.moved],
    checkEq CHK R2.copied (i 1), checkEq CHK A.copied (i 111), checkEq CHK B.copied (i 102),
    PA.assign_to (A.borrowed Mut), PB.assign_to (B.borrowed Mut),
    call R3 "step_option_mut" [i 3, PA.moved, PB.moved],
    checkEq CHK R3.copied (i 3), checkEq CHK A.copied (i 121), checkEq CHK B.copied (i 112),
    RETU_V.assign_to u, ret
  ]
}

def prog : Prog := [stepOptionMutDecl, mainDecl]
#compile_llbc_prog prog

section WPSpecs
open LeanDev.ITree LeanDev.ITree.Iris
open _root_.Iris _root_.Iris.BI _root_.Iris.ProofMode

private theorem wp_step_option_mut_0 {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF]
    (x y : Int) :
    ⊢@{IProp GF} wpPure ⊤ (step_option_mut (0, x, y)) (fun r => iprop(⌜r.1 = 0⌝ ∗
      wpPure ⊤ (r.2 ()) (fun b => iprop(⌜b = (x + 100, y)⌝)))) := by
  dsimp only [step_option_mut, stepOptionMutDecl, LLBCSharp.toSymbolicFunDecl, LLBCSharp.toSymbolicTy,
    LLBCSharp.eraseTy, LLBCSharp.EraseBackTuple, LLBCSharp.EraseTupleD, LLBCSharp.EraseBackClosure,
    LLBCSharp.Ty.mutBorrowDataTysAt, LLBCSharp.FunDecl.backOutDataTysAt, LLBCSharp.toSymbolicVarTy, N, X, Y]
  wp_bind; erw [ITree.loop_unfold]; simp only [↓reduceIte]; wp_pures
  imodintro; isplitl []
  · ipureintro; trivial
  · wp_pures

private theorem wp_step_option_mut_1 {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF]
    (x y : Int) :
    ⊢@{IProp GF} wpPure ⊤ (step_option_mut (1, x, y)) (fun r => iprop(⌜r.1 = 1⌝ ∗
      wpPure ⊤ (r.2 ()) (fun b => iprop(⌜b = (x + 10, y + 100)⌝)))) := by
  dsimp only [step_option_mut, stepOptionMutDecl, LLBCSharp.toSymbolicFunDecl, LLBCSharp.toSymbolicTy,
    LLBCSharp.eraseTy, LLBCSharp.EraseBackTuple, LLBCSharp.EraseTupleD, LLBCSharp.EraseBackClosure,
    LLBCSharp.Ty.mutBorrowDataTysAt, LLBCSharp.FunDecl.backOutDataTysAt, LLBCSharp.toSymbolicVarTy, N, X, Y]
  wp_bind
  erw [ITree.loop_unfold]; simp only [show ¬((0 : Int) = 1) from by decide, ↓reduceIte, Int.reduceAdd]; wp_pures; wp_step_later
  erw [ITree.loop_unfold]; simp only [↓reduceIte]; wp_pures
  imodintro; isplitl []
  · ipureintro; trivial
  · wp_pures

private theorem wp_step_option_mut_3 {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF]
    (x y : Int) :
    ⊢@{IProp GF} wpPure ⊤ (step_option_mut (3, x, y)) (fun r => iprop(⌜r.1 = 3⌝ ∗
      wpPure ⊤ (r.2 ()) (fun b => iprop(⌜b = (x + 10, y + 10)⌝)))) := by
  dsimp only [step_option_mut, stepOptionMutDecl, LLBCSharp.toSymbolicFunDecl, LLBCSharp.toSymbolicTy,
    LLBCSharp.eraseTy, LLBCSharp.EraseBackTuple, LLBCSharp.EraseTupleD, LLBCSharp.EraseBackClosure,
    LLBCSharp.Ty.mutBorrowDataTysAt, LLBCSharp.FunDecl.backOutDataTysAt, LLBCSharp.toSymbolicVarTy, N, X, Y]
  wp_bind
  erw [ITree.loop_unfold]; simp only [show ¬((0 : Int) = 3) from by decide, ↓reduceIte, Int.reduceAdd]; wp_pures; wp_step_later
  erw [ITree.loop_unfold]; simp only [show ¬((1 : Int) = 3) from by decide, show ¬((1 : Int) = 0) from by decide, ↓reduceIte, Int.reduceAdd]; wp_pures; wp_step_later
  erw [ITree.loop_unfold]; simp only [show ¬((2 : Int) = 3) from by decide, ↓reduceIte, Int.reduceAdd]; wp_pures; wp_step_later
  erw [ITree.loop_unfold]; simp only [↓reduceIte]; wp_pures
  imodintro; isplitl []
  · ipureintro; trivial
  · wp_pures

theorem wp_main {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF] :
    ⊢@{IProp GF} wpPure ⊤ (main ()) (fun r => iprop(⌜r = ()⌝)) := by
  dsimp only [main, stepOptionMutDecl, LLBCSharp.FunDecl.params, LLBCSharp.FunDecl.regions,
    LLBCSharp.FunDecl.retTy, LLBCSharp.toSymbolicFunDecl, LLBCSharp.toSymbolicTy,
    LLBCSharp.eraseTy, LLBCSharp.EraseBackTuple, LLBCSharp.EraseTupleD,
    LLBCSharp.EraseBackClosure, LLBCSharp.Ty.mutBorrowDataTysAt,
    LLBCSharp.FunDecl.backOutDataTysAt, LLBCSharp.Ty.directMutDataTysAt,
    LLBCSharp.Ty.projMutDataTysAt, LLBCSharp.eraseTyData, LLBCSharp.eraseDataTy,
    LLBCSharp.toSymbolicVarTy, List.map, List.flatMap, List.append, List.flatten,
    Prod.snd, TypedVar.decl, Var.of, N, X, Y, A, B, PA, PB, R1, R2, R3, CHK, RETU_V]
  wp_step_later; wp_bind
  ihave H1 := wp_step_option_mut_0 (GF := GF) 1 2
  iapply LeanDev.ITree.Iris.wp_wand $$ [] H1; iintro %r1 ⟨%hr1, H1_back⟩
  rw [hr1]; simp only [↓reduceIte]
  wp_bind; iapply LeanDev.ITree.Iris.wp_wand $$ [] H1_back; iintro %b1 %hb1
  have hb1' : b1 = (101, 2) := by rw [hb1]; decide
  rw [hb1']; simp only [↓reduceIte]
  wp_step_later; wp_bind
  ihave H2 := wp_step_option_mut_1 (GF := GF) 101 2
  iapply LeanDev.ITree.Iris.wp_wand $$ [] H2; iintro %r2 ⟨%hr2, H2_back⟩
  rw [hr2]; simp only [↓reduceIte]
  wp_bind; iapply LeanDev.ITree.Iris.wp_wand $$ [] H2_back; iintro %b2 %hb2
  have hb2' : b2 = (111, 102) := by rw [hb2]; decide
  rw [hb2']; simp only [↓reduceIte]
  wp_step_later; wp_bind
  ihave H3 := wp_step_option_mut_3 (GF := GF) 111 102
  iapply LeanDev.ITree.Iris.wp_wand $$ [] H3; iintro %r3 ⟨%hr3, H3_back⟩
  rw [hr3]; simp only [↓reduceIte]
  wp_bind; iapply LeanDev.ITree.Iris.wp_wand $$ [] H3_back; iintro %b3 %hb3
  have hb3' : b3 = (121, 112) := by rw [hb3]; decide
  rw [hb3']; simp only [↓reduceIte]; wp_pures

theorem main_adequate :
    _root_.Iris.ProgramLogic.adequate .NotStuck
      (PL.Iris.Expr.call "main" [])
      (initPLRtState prog)
      (fun v _ => v = .val [.lit .unit]) :=
  pl_adequate_unit_of_itree_wp (fd := mainDecl) main prog_borrow_checks (by simp [prog])
    ⟨_, prog_fnEnv_main, rfl⟩ (fun [_] => wp_main)

end WPSpecs
end ParamOptionMut

/-! ### 3. Pattern B — Shared-Borrow `Either<&'a Int, ()>` Loop -/
namespace OptionShr

abbrev OptionShrInt (ρ : RegionVar := 0) : Ty := .sum (.ref ρ .int) .unit

def X   : TypedVar := Var.of "x" .int
def Y   : TypedVar := Var.of "y" .int
def RX  : TypedVar := Var.of "rx" (.ref 0 .int)
def RY  : TypedVar := Var.of "ry" (.ref 0 .int)
def OPT : TypedVar := Var.of "opt" (OptionShrInt 0)
def P   : TypedVar := Var.of "p" (.ref 0 .int)
def SUM : TypedVar := Var.of "sum" .int
def TMP : TypedVar := Var.of "tmp" .int
def XP  : TypedVar := Var.of "xp" (.ref 0 .int)
def YP  : TypedVar := Var.of "yp" (.ref 0 .int)

def localOptionShrLoopDecl : FunDecl := {
  name := "local_option_shr_loop", regions := [], params := []
  locals := [X.decl, Y.decl, RX.decl, RY.decl, OPT.decl, P.decl, C.decl, SUM.decl, TMP.decl, COND.decl]
  retVar := RET_V, retTy := .int
  body := seq [
    X.assign_to (i 10), Y.assign_to (i 20), RX.assign_to (X.borrowed Shr),
    OPT.assign_to (l RX.moved .unit), C.assign_to (i 0), SUM.assign_to (i 0),
    looping (seq [
      matchon OPT
        (seq [
          SUM.assign_to (SUM.copied.add (.copy (.deref (.proj OPT.toPlace Left)))),
          COND.assign_to (C.copied.eq (i 0)),
          ifthen COND.copied (seq [RY.assign_to (Y.borrowed Shr), OPT.assign_to (l RY.moved .unit)])
            (OPT.assign_to (r u (.ref 0 .int))),
          C.assign_to (C.copied.add (i 1)), continue_n 0
        ])
        (break_n 0)
    ]),
    TMP.assign_to (X.copied.add Y.copied), RET_V.assign_to (SUM.copied.add TMP.copied), ret
  ]
}

def paramOptionShrLoopDecl : FunDecl := {
  name := "param_option_shr_loop", regions := [0], params := [XP.decl, YP.decl]
  locals := [RX.decl, RY.decl, OPT.decl, P.decl, C.decl, SUM.decl, TMP.decl, COND.decl]
  retVar := RET_V, retTy := .int
  body := seq [
    RX.assign_to (XP.deref.borrowed Shr), OPT.assign_to (l RX.moved .unit),
    C.assign_to (i 0), SUM.assign_to (i 0),
    looping (seq [
      matchon OPT
        (seq [
          P.assign_to (OPT.field Left).moved, SUM.assign_to (SUM.copied.add P.deref.copied),
          COND.assign_to (C.copied.eq (i 0)),
          ifthen COND.copied (seq [RY.assign_to (YP.deref.borrowed Shr), OPT.assign_to (l RY.moved .unit)])
            (OPT.assign_to (r u (.ref 0 .int))),
          C.assign_to (C.copied.add (i 1)), continue_n 0
        ])
        (break_n 0)
    ]),
    TMP.assign_to (XP.deref.copied.add YP.deref.copied), RET_V.assign_to (SUM.copied.add TMP.copied), ret
  ]
}

def mainDecl : FunDecl := {
  name := "main", regions := [], params := []
  locals := [X.decl, Y.decl, RX.decl, RY.decl, R1.decl, R2.decl, CHK.decl]
  retVar := RETU_V, retTy := .unit
  body := seq [
    call R1 "local_option_shr_loop" [], checkEq CHK R1.copied (i 60),
    X.assign_to (i 3), Y.assign_to (i 7), RX.assign_to (X.borrowed Shr), RY.assign_to (Y.borrowed Shr),
    call R2 "param_option_shr_loop" [RX.moved, RY.moved], checkEq CHK R2.copied (i 20),
    RETU_V.assign_to u, ret
  ]
}

def prog : Prog := [localOptionShrLoopDecl, paramOptionShrLoopDecl, mainDecl]
#compile_llbc_prog prog

section WPSpecs
open LeanDev.ITree LeanDev.ITree.Iris
open _root_.Iris _root_.Iris.BI _root_.Iris.ProofMode

theorem wp_local_option_shr_loop {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF] :
    ⊢@{IProp GF} wpPure ⊤ (local_option_shr_loop ()) (fun r => iprop(⌜r = 60⌝)) := by
  dsimp only [local_option_shr_loop, LLBCSharp.toSymbolicTy, LLBCSharp.eraseTy,
    LLBCSharp.toSymbolicVarTy]
  simp only [bind_assoc, bind_ret]; rw [wpPure_bind_eq]
  erw [ITree.loop_unfold]; rw [wpPure_bind_eq]; simp only [↓reduceIte, Int.reduceAdd]; wp_pures; wp_step_later
  erw [ITree.loop_unfold]
  simp only [LLBCSharp.collectHelperOutTable, LLBCSharp.RegionAbs.outSlotData,
    LLBCSharp.RegionAbs.borrowsMutData, LLBCSharp.RegionAbs.projBorrowsData, LLBCSharp.RegionAbs.inSlotData,
    LLBCSharp.Ty.distinctRegions, LLBCSharp.Ty.allRegions,
    LLBCSharp.cancelProjOutTable, LLBCSharp.Val.substSym, LLBCSharp.Val.mkSym,
    LLBCSharp.Val.ty, LLBCSharp.wrapBackExpandRef, LLBCSharp.wrapBackExpandSumLeft,
    LLBCSharp.RegionAbs.expandSymSumLeft, LLBCSharp.RegionAbs.expandSymSumRight,
    LLBCSharp.RegionAbs.expandSymRef,
    List.flatMap, List.map, List.filterMap, List.zip, List.take, List.drop,
    List.set, List.findSome?, List.append, BEq.beq, decide_eq_true_eq, ↓reduceIte, bind_ret]
  try rw [wpPure_bind_eq]
  simp only [show ¬((1 : Int) = 0) from by decide, ↓reduceIte, Int.reduceAdd]; wp_pures; wp_step_later
  erw [ITree.loop_unfold]; simp only [bind_ret]; try rw [wpPure_bind_eq]
  wp_pures

theorem wp_param_option_shr_loop {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF]
    (x y : Int) :
    ⊢@{IProp GF} wpPure ⊤ (param_option_shr_loop (x, y))
      (fun r => iprop(⌜r = (x + y) + (x + y)⌝)) := by
  dsimp only [param_option_shr_loop, LLBCSharp.toSymbolicTy, LLBCSharp.eraseTy,
    LLBCSharp.toSymbolicVarTy]
  wp_bind
  erw [ITree.loop_unfold]; wp_bind; simp only [↓reduceIte, Int.reduceAdd]; wp_pures; wp_step_later
  erw [ITree.loop_unfold]; wp_bind; simp only [show ¬((1 : Int) = 0) from by decide, ↓reduceIte, Int.reduceAdd]; wp_pures; wp_step_later
  erw [ITree.loop_unfold]; wp_pures

theorem wp_main {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF] :
    ⊢@{IProp GF} wpPure ⊤ (main ()) (fun r => iprop(⌜r = ()⌝)) := by
  dsimp only [main]
  wp_step_later; wp_bind
  ihave H1 := wp_local_option_shr_loop (GF := GF)
  iapply LeanDev.ITree.Iris.wp_wand $$ [] H1; iintro %r1 %hr1; subst hr1; simp only [↓reduceIte]
  wp_step_later; wp_bind
  ihave H2 := wp_param_option_shr_loop (GF := GF) 3 7
  iapply LeanDev.ITree.Iris.wp_wand $$ [] H2; iintro %r2 %hr2; subst hr2
  simp only [Int.reduceAdd, ↓reduceIte]
  wp_pures

theorem main_adequate :
    _root_.Iris.ProgramLogic.adequate .NotStuck
      (PL.Iris.Expr.call "main" [])
      (initPLRtState prog)
      (fun v _ => v = .val [.lit .unit]) :=
  pl_adequate_unit_of_itree_wp (fd := mainDecl) main prog_borrow_checks (by simp [prog])
    ⟨_, prog_fnEnv_main, rfl⟩ (fun [_] => wp_main)

end WPSpecs
end OptionShr

/-! ### 4. Pattern C — Two-Variant `Either<&'a mut Int, &'b mut Int>` Loops -/
namespace EitherTwoMut

abbrev EitherMutInt (ρ₀ ρ₁ : RegionVar) : Ty := .sum (.refMut ρ₀ .int) (.refMut ρ₁ .int)

def K    : TypedVar := Var.of "k" .int
def X0   : TypedVar := Var.of "x" (.refMut 0 .int)
def Y0   : TypedVar := Var.of "y" (.refMut 0 .int)
def Y1   : TypedVar := Var.of "y" (.refMut 1 .int)
def PX0  : TypedVar := Var.of "px" (.refMut 0 .int)
def PY0  : TypedVar := Var.of "py" (.refMut 0 .int)
def PY1  : TypedVar := Var.of "py1" (.refMut 1 .int)
def OPT0 : TypedVar := Var.of "opt" (EitherMutInt 0 0)
def OPT1 : TypedVar := Var.of "opt" (EitherMutInt 0 1)
def P0   : TypedVar := Var.of "p" (.refMut 0 .int)
def Q0   : TypedVar := Var.of "q" (.refMut 0 .int)
def Q1   : TypedVar := Var.of "q" (.refMut 1 .int)

def eitherSameRegDecl : FunDecl := {
  name := "either_same_reg", regions := [0], params := [K.decl, X0.decl, Y0.decl]
  locals := [PX0.decl, PY0.decl, OPT0.decl, P0.decl, Q0.decl, C.decl, COND.decl]
  retVar := RET_V, retTy := .int
  body := seq [
    PX0.assign_to (X0.deref.borrowed Mut), OPT0.assign_to (l PX0.moved (.refMut 0 .int)), C.assign_to (i 0),
    looping (seq [
      COND.assign_to (C.copied.eq K.copied),
      ifthen COND.copied (break_n 0)
        (seq [
          matchon OPT0
            (seq [P0.assign_to (OPT0.field Left).moved, P0.deref.assign_to (P0.deref.copied.add (i 10)),
              PY0.assign_to (Y0.deref.borrowed Mut), OPT0.assign_to (r PY0.moved (.refMut 0 .int))])
            (seq [Q0.assign_to (OPT0.field Right).moved, Q0.deref.assign_to (Q0.deref.copied.add (i 100)),
              PX0.assign_to (X0.deref.borrowed Mut), OPT0.assign_to (l PX0.moved (.refMut 0 .int))]),
          C.assign_to (C.copied.add (i 1)), continue_n 0
        ])
    ]),
    RET_V.assign_to C.copied, ret
  ]
}

def eitherDiffRegDecl : FunDecl := {
  name := "either_diff_reg", regions := [0, 1], params := [K.decl, X0.decl, Y1.decl]
  locals := [PX0.decl, PY1.decl, OPT1.decl, P0.decl, Q1.decl, C.decl, COND.decl]
  retVar := RET_V, retTy := .int
  body := seq [
    PX0.assign_to (X0.deref.borrowed Mut), OPT1.assign_to (l PX0.moved (.refMut 1 .int)), C.assign_to (i 0),
    looping (seq [
      COND.assign_to (C.copied.eq K.copied),
      ifthen COND.copied (break_n 0)
        (seq [
          matchon OPT1
            (seq [P0.assign_to (OPT1.field Left).moved, P0.deref.assign_to (P0.deref.copied.add (i 10)),
              PY1.assign_to (Y1.deref.borrowed Mut), OPT1.assign_to (r PY1.moved (.refMut 0 .int))])
            (seq [Q1.assign_to (OPT1.field Right).moved, Q1.deref.assign_to (Q1.deref.copied.add (i 100)),
              PX0.assign_to (X0.deref.borrowed Mut), OPT1.assign_to (l PX0.moved (.refMut 1 .int))]),
          C.assign_to (C.copied.add (i 1)), continue_n 0
        ])
    ]),
    RET_V.assign_to C.copied, ret
  ]
}

def mainDecl : FunDecl := {
  name := "main", regions := [], params := []
  locals := [A.decl, B.decl, PX0.decl, PY0.decl, PY1.decl, R1.decl, R2.decl, CHK.decl]
  retVar := RETU_V, retTy := .unit
  body := seq [
    A.assign_to (i 1), B.assign_to (i 2), PX0.assign_to (A.borrowed Mut), PY0.assign_to (B.borrowed Mut),
    call R1 "either_same_reg" [i 3, PX0.moved, PY0.moved],
    checkEq CHK R1.copied (i 3), checkEq CHK A.copied (i 21), checkEq CHK B.copied (i 102),
    PX0.assign_to (A.borrowed Mut), PY1.assign_to (B.borrowed Mut),
    call R2 "either_diff_reg" [i 3, PX0.moved, PY1.moved],
    checkEq CHK R2.copied (i 3), checkEq CHK A.copied (i 41), checkEq CHK B.copied (i 202),
    RETU_V.assign_to u, ret
  ]
}

def prog : Prog := [eitherSameRegDecl, eitherDiffRegDecl, mainDecl]
#compile_llbc_prog prog

section WPSpecs
open LeanDev.ITree LeanDev.ITree.Iris
open _root_.Iris _root_.Iris.BI _root_.Iris.ProofMode

theorem wp_either_same_reg_3 {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF]
    (x y : Int) :
    ⊢@{IProp GF} wpPure ⊤ (either_same_reg (3, x, y)) (fun r =>
      iprop(⌜r.1 = 3⌝ ∗ wpPure ⊤ (r.2 ()) (fun res => iprop(⌜res = (x + 20, y + 100)⌝)))) := by
  dsimp only [either_same_reg, LLBCSharp.toSymbolicTy, LLBCSharp.eraseTy,
    LLBCSharp.toSymbolicVarTy, K, Y0]
  wp_bind
  erw [ITree.loop_unfold]; simp only [show ¬((0 : Int) = 3) from by decide, ↓reduceIte, Int.reduceAdd]; wp_pures; wp_step_later
  erw [ITree.loop_unfold]; simp only [show ¬((1 : Int) = 3) from by decide, ↓reduceIte, Int.reduceAdd]; wp_pures; wp_step_later
  erw [ITree.loop_unfold]; simp only [show ¬((2 : Int) = 3) from by decide, ↓reduceIte, Int.reduceAdd]; wp_pures; wp_step_later
  erw [ITree.loop_unfold]; simp only [↓reduceIte]; wp_pures
  imodintro; isplitl []
  · ipureintro; trivial
  · wp_pures; imodintro; ipureintro; simp only [Int.add_assoc, Int.reduceAdd]

theorem wp_either_diff_reg_3 {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF]
    (x y : Int) :
    ⊢@{IProp GF} wpPure ⊤ (either_diff_reg (3, x, y)) (fun r =>
      iprop(⌜r.1 = 3⌝ ∗
        wpPure ⊤ (r.2.1 ()) (fun rx => iprop(⌜rx = x + 20⌝)) ∗
        wpPure ⊤ (r.2.2 ()) (fun ry => iprop(⌜ry = y + 100⌝)))) := by
  dsimp only [either_diff_reg, LLBCSharp.toSymbolicTy, LLBCSharp.eraseTy,
    LLBCSharp.toSymbolicVarTy, K, Y1]
  wp_bind
  erw [ITree.loop_unfold]; simp only [show ¬((0 : Int) = 3) from by decide, ↓reduceIte, Int.reduceAdd]; wp_pures; wp_step_later
  erw [ITree.loop_unfold]; simp only [show ¬((1 : Int) = 3) from by decide, ↓reduceIte, Int.reduceAdd]; wp_pures; wp_step_later
  erw [ITree.loop_unfold]; simp only [show ¬((2 : Int) = 3) from by decide, ↓reduceIte, Int.reduceAdd]; wp_pures; wp_step_later
  erw [ITree.loop_unfold]; simp only [↓reduceIte]; wp_pures
  imodintro; isplitl []
  · ipureintro; trivial
  · isplitl [] <;> (wp_pures; try (ipureintro; omega))

theorem wp_main {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF] :
    ⊢@{IProp GF} wpPure ⊤ (main ()) (fun r => iprop(⌜r = ()⌝)) := by
  dsimp only [main, eitherSameRegDecl, eitherDiffRegDecl, LLBCSharp.FunDecl.params,
    LLBCSharp.FunDecl.regions, LLBCSharp.FunDecl.retTy, LLBCSharp.toSymbolicFunDecl,
    LLBCSharp.toSymbolicTy, LLBCSharp.eraseTy, LLBCSharp.EraseBackTuple,
    LLBCSharp.EraseTupleD, LLBCSharp.EraseBackClosure, LLBCSharp.Ty.mutBorrowDataTysAt,
    LLBCSharp.FunDecl.backOutDataTysAt, LLBCSharp.Ty.directMutDataTysAt,
    LLBCSharp.Ty.projMutDataTysAt, LLBCSharp.eraseTyData, LLBCSharp.eraseDataTy,
    LLBCSharp.toSymbolicVarTy, List.map, List.flatMap, List.append, List.flatten,
    Prod.snd, TypedVar.decl, Var.of, K, X0, Y0, Y1, R1, R2, A, B, PX0, PY0, PY1, CHK, RETU_V]
  wp_step_later; wp_bind
  ihave H1 := wp_either_same_reg_3 (GF := GF) 1 2
  iapply LeanDev.ITree.Iris.wp_wand $$ [] H1; iintro %r1 ⟨%hr1, H1_back⟩
  rw [hr1]; simp only [↓reduceIte]
  wp_bind; iapply LeanDev.ITree.Iris.wp_wand $$ [] H1_back; iintro %b1 %hb1
  rcases b1 with ⟨a1, b1'⟩
  have h1a : a1 = 21 := by obtain ⟨h, _⟩ := Prod.mk.inj hb1; omega
  have h1b : b1' = 102 := by obtain ⟨_, h⟩ := Prod.mk.inj hb1; omega
  rw [h1a, h1b]; simp only [↓reduceIte]
  wp_step_later; wp_bind
  ihave H2 := wp_either_diff_reg_3 (GF := GF) 21 102
  iapply LeanDev.ITree.Iris.wp_wand $$ [] H2; iintro %r2 ⟨%hr2, H2_back1, H2_back2⟩
  rw [hr2]; simp only [↓reduceIte]
  wp_bind; iapply LeanDev.ITree.Iris.wp_wand $$ [H2_back2] H2_back1; iintro %a2 %ha2
  rw [ha2]; simp only [Int.reduceAdd, ↓reduceIte]
  wp_bind; iapply LeanDev.ITree.Iris.wp_wand $$ [] H2_back2; iintro %b2 %hb2
  rw [hb2]; simp only [↓reduceIte]
  wp_pures

theorem main_adequate :
    _root_.Iris.ProgramLogic.adequate .NotStuck
      (PL.Iris.Expr.call "main" [])
      (initPLRtState prog)
      (fun v _ => v = .val [.lit .unit]) :=
  pl_adequate_unit_of_itree_wp (fd := mainDecl) main prog_borrow_checks (by simp [prog])
    ⟨_, prog_fnEnv_main, rfl⟩ (fun [_] => wp_main)

end WPSpecs
end EitherTwoMut

export LocalOptionMut (main_adequate)
alias main_local_option_mut_loop_adequate := LocalOptionMut.main_adequate
alias main_param_option_mut_early_break_adequate := ParamOptionMut.main_adequate
alias main_option_shr_loop_adequate := OptionShr.main_adequate
alias main_either_two_mut_loop_adequate := EitherTwoMut.main_adequate

def example_sum_borrow_loops : IO Unit := do
  printExample "sum_borrow_local_option_mut" LocalOptionMut.prog
  printExample "sum_borrow_param_option_mut" ParamOptionMut.prog
  printExample "sum_borrow_option_shr" OptionShr.prog
  printExample "sum_borrow_either_two_mut" EitherTwoMut.prog

end LeanDev.LLBC.SumBorrowLoops
