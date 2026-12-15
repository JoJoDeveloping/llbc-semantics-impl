import LeanDev.Examples.Lib.MemSwapBorrow
import LeanDev.Examples.NormITreeLhs
import LeanDev.Examples.Utils.Ergonomics
import LeanDev.Elab.CompileLLBC
import LeanDev.LinkedProgNestedLift

/-!
# Borrow-Bearing `core::mem::swap<&'2 mut Int>` Closed Caller (`Examples/GenericSafeCallersMemSwapBorrow.lean`)

Stage 3b-2 closed caller exercising `MemSwapLib.memSwapBorrowExternOf (.refMut 2 .int)`
directly at a borrow-bearing element type (`T = &'2 mut Int`):
1. `memSwapMutIntExtern` & `memSwapMutIntExterns`: `ExternFunNested` packaging `mem_swap`
   at `τ = .refMut 2 .int` (with `remSlotTys := [(2, [.int, .int])]`), together with
   `memSwapMutIntExtern_wellFormedDag` and `memSwapMutIntExtern_sound`.
2. `mainMemSwapMutIntDecl`: closed program
   `let mut x = 10; let mut y = 20; let mut bx = &mut x; let mut by = &mut y;
    let r1 = &mut bx; let r2 = &mut by; mem_swap(move r1, move r2);
    *bx = 99; *by = 42; return y - x`
   returning `57` (`y = 99`, `x = 42`, proving both pointers swapped and both prophecies
   resolve back to `y` and `x`).
3. `mainMemSwapMutIntSem` & `mainMemSwapMutInt_borrowChecksSafeNested`: synthesized via
   `synthesizeFunSemITree?` against `memSwapMutIntExtern.toSymbolicStub`, plus
   `mainMemSwapMutInt_wp_spec` verifying the functional return value `57`.
-/

namespace LeanDev.LLBC.GenericSafeMemSwapBorrow

open LeanDev
open LeanDev.ITree LeanDev.ITree.Iris
open LeanDev.LLBC Ergonomics
open LeanDev.LLBCSharp
open LeanDev.LLBC.MemSwapLib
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

/-! ## Section 1: Concrete `mem_swap<&'2 mut Int>` Extern Wrapper -/

/-- `ExternFunNested` instance for `core::mem::swap<&'2 mut Int>`. -/
abbrev memSwapMutIntExtern {Eff : Effect} : ExternFunNested Eff :=
  memSwapBorrowExternOf (.refMut 2 .int) "mem_swap"

/-- Extern table containing `mem_swap<&'2 mut Int>`. -/
abbrev memSwapMutIntExterns {Eff : Effect} : List (ExternFunNested Eff) :=
  [memSwapMutIntExtern]

theorem memSwapMutIntExtern_wellFormedDag {Eff : Effect} :
    (memSwapMutIntExtern (Eff := Eff)).plDecl.MatchesLLBCSig (memSwapMutIntExtern (Eff := Eff)).sig ∧
      (memSwapMutIntExtern (Eff := Eff)).sig.regions.Nodup ∧
      funDeclDagSigWF (memSwapMutIntExtern (Eff := Eff)).toSymbolicStub = Bool.true :=
  memSwapBorrowExternOf_wellFormedDag_refMut (b := 2) (τ_in := .int)
    (by decide) (by decide) rfl rfl "mem_swap"

theorem memSwapMutIntExtern_sound {hlc : HasLC} {st : _root_.Iris.Stuckness}
    {GF : BundledGFunctors} [LLBC.Iris.LLBCBaseGS hlc GF]
    {Eff : Effect} (MSpecs : LLBC.ThreadId → MagicSpecs GF Eff)
    {lp : LinkedProgNested Eff}
    (hfind : lp.fnEnv "mem_swap" = some (memSwapMutIntExtern (Eff := Eff)).fSem) :
    let _ : LLBC.Iris.LLBCGS hlc GF := lpNestedGS lp
    ExternFnBodySoundNested st (GF := GF) MSpecs lp memSwapMutIntExtern :=
  memSwapBorrowExternOf_externFnBodySound_refMutInt MSpecs 2 (by decide) (by decide) hfind

/-! ## Section 2: Closed Caller `mainMemSwapMutIntDecl` & Borrow Checking -/

/-- Closed caller testing `core::mem::swap<&'0 mut Int>`:
    swaps two `&'0 mut Int` pointers `bx`, `by` pointing to `x = 10`, `y = 20`,
    writes `*bx = 99`, `*by = 42`, and returns `y - x = 57`. -/
def mainMemSwapMutIntDecl : LLBC.FunDecl :=
  let (x, y) := (Var.of "x" .int, Var.of "y" .int)
  let (bx, p_by) := (Var.of "bx" (.refMut 0 .int), Var.of "by" (.refMut 0 .int))
  let (r1, r2) := (Var.of "r1" (.refMut 1 (.refMut 0 .int)), Var.of "r2" (.refMut 2 (.refMut 0 .int)))
  let (u, cond, ret) := (Var.of "u" .unit, Var.of "cond" .bool, Var.of "ret" .int)
  { name := "main_mem_swap_mut_int"
    regions := [0, 1, 2]
    params := []
    locals := [x.decl, y.decl, bx.decl, p_by.decl, r1.decl, r2.decl, u.decl, cond.decl]
    retVar := ret
    retTy := .int
    body := seq
      [ x.assign_to (i 10)
      , y.assign_to (i 20)
      , bx.assign_to (x.borrowed Mut)
      , p_by.assign_to (y.borrowed Mut)
      , r1.assign_to (bx.borrowed Mut)
      , r2.assign_to (p_by.borrowed Mut)
      , call u "mem_swap" [r1.moved, r2.moved]
      , bx.deref.assign_to (i 99)
      , p_by.deref.assign_to (i 42)
      , cond.assign_to (y.copied.eq (i 99))
      , assert_ cond.copied
      , cond.assign_to (x.copied.eq (i 42))
      , assert_ cond.copied
      , ret.assign_to (y.copied.sub x.copied)
      , .ret ] }

theorem mainMemSwapMutIntDecl_wf :
    funDeclNestedSigWF (SafeFunDecl.ofDecl mainMemSwapMutIntDecl).toSymbolicFunDecl = true := by decide

def mainMemSwapMutIntProg : LLBCSharp.Prog :=
  [ (SafeFunDecl.ofDecl mainMemSwapMutIntDecl).toSymbolicFunDecl,
    (memSwapMutIntExtern (Eff := EmptyE)).toSymbolicStub ]

def mainMemSwapMutIntSem {E : Effect} (fnEnv : FnEnv E) : FnSem E :=
  (synthesizeFunSemITree? noPol mainMemSwapMutIntProg fnEnv
    (SafeFunDecl.ofDecl mainMemSwapMutIntDecl).toSymbolicFunDecl 200).get rfl

theorem mainMemSwapMutInt_borrowChecksSafeNested {E : Effect} (fnEnv : FnEnv E) :
    BorrowChecksSafeNested mainMemSwapMutIntProg fnEnv
      (SafeFunDecl.ofDecl mainMemSwapMutIntDecl).toSymbolicFunDecl
      (mainMemSwapMutIntSem fnEnv) :=
  borrowChecksSafeNested_of_synthSome rfl

/-! ## Section 3: Functional `wpPure` Verification (`ret = 57`) -/

private def mainMemSwapMutIntFnEnv : FnEnv EmptyE := fun name =>
  if name == "mem_swap" then some (memSwapMutIntExtern (Eff := EmptyE)).fSem else none

theorem mainMemSwapMutInt_wp_spec [_root_.Iris.InvGS_gen .hasLC LLBC.Iris.LLBCS] :
    ⊢@{IProp LLBC.Iris.LLBCS}
      wpPure ⊤ (mainMemSwapMutIntSem mainMemSwapMutIntFnEnv [])
        (fun r => iprop(⌜r = .inl (.lit (.int 57), [])⌝)) := by
  istart
  unfold wpPure mainMemSwapMutIntSem
  dsimp only [Option.get]
  conv => arg 2; arg 3; norm_itree_lhs
  conv => arg 2; arg 3; simp only [memSwapBorrowSem]; norm_itree_lhs
  wp_step_later
  wp_val

end LeanDev.LLBC.GenericSafeMemSwapBorrow
