import LeanDev.Elab.CompileLLBC
import LeanDev.Examples.Utils.Ergonomics
import LeanDev.Examples.Lib.VecMutRef

/-!
# Safe `VecMutRef<'a, Int>` Clients & `ITree` `wpPure` Verification (`VecMutRefClients`)

Safe `LLBC` clients calling the `VecMutRef<'a, Int>` library (`VecMutRefLib`), compiled and
borrow-checked via `#compile_llbc` (`EmptyE`) and verified with `wpPure`:
1. `forget_vec_mut_ref<'a>(v : VecMutRef<'a, Int>) -> ()`: drops/forgets `v` (`hForget` with real `mv`).
2. `main_push_mutate_free() -> Int`: pushes `&mut x` (`10`) and `&mut y` (`100`) (capacity `0 → 1 → 2`),
   mutates `*get_mut(v, 0) += 32` and `*get_mut(v, 1) += 5`, frees `v`, asserts `x == 42 ∧ y == 105`,
   returns `x + y = 147`.
3. `main_push_mutate_forget() -> Int`: pushes `&mut x` (`10`), mutates `*get_mut(v, 0) += 32`,
   forgets `v` via `forget_vec_mut_ref`, asserts `x == 42`, returns `x = 42`.
-/

namespace LeanDev.LLBC.VecMutRefClients

open LeanDev
open LeanDev.ITree
open LeanDev.ITree.Iris
open LeanDev.LLBC Ergonomics
open LeanDev.LLBCSharp
open LeanDev.LLBC.VecMutRefLib
open _root_.Iris _root_.Iris.BI _root_.Iris.ProofMode

/-! ## Section 1: Extern Signatures, Stubs, & Safe Client Declarations -/

section Declarations

def rA : RegionVar := 0
def rB : RegionVar := 1

def vecMutRefExternSigs : List LLBC.FunSig :=
  [vecMutRefNewSig, vecMutRefPushSig, vecMutRefGetMutSig, vecMutRefFreeSig]

def vecMutRefExternStubs : LLBCSharp.Prog :=
  [vecMutRefNewStub, vecMutRefPushStub, vecMutRefGetMutStub, vecMutRefFreeStub]

def vecMutRefExternFnEnv : LLBCSharp.FnEnv EmptyE :=
  LLBCSharp.buildFnEnv
    [ ("vec_mut_ref_new", vecMutRefNewSem),
      ("vec_mut_ref_push", vecMutRefPushSem),
      ("vec_mut_ref_get_mut", vecMutRefGetMutSem),
      ("vec_mut_ref_free", vecMutRefFreeSem) ]
    (fun _ => none)

private def V_FGT   : TypedVar := Var.of "v" (.adt (vecMutRefSpec rA))
private def RET_FGT : TypedVar := Var.of "ret" .unit

/-- Safe helper dropping/forgetting `v : VecMutRef<'a, Int>` without calling `vec_mut_ref_free`. -/
def forgetVecMutRefDecl : LLBC.FunDecl :=
  { name := "forget_vec_mut_ref"
    regions := [rA]
    params := [V_FGT.decl]
    locals := []
    retVar := RET_FGT
    retTy := .unit
    body := seq [
      RET_FGT.assign_to u,
      ret
    ] }

private def X_C     : TypedVar := Var.of "x" .int
private def Y_C     : TypedVar := Var.of "y" .int
private def V_C     : TypedVar := Var.of "v" (.adt (vecMutRefSpec rA))
private def RX_C    : TypedVar := Var.of "rx" (.refMut rA .int)
private def RY_C    : TypedVar := Var.of "ry" (.refMut rA .int)
private def MV_C    : TypedVar := Var.of "mv" (.refMut rB (.adt (vecMutRefSpec rA)))
private def E0_C    : TypedVar := Var.of "e0" (.refMut rB .int)
private def E1_C    : TypedVar := Var.of "e1" (.refMut rB .int)
private def T0_C    : TypedVar := Var.of "t0" .int
private def T1_C    : TypedVar := Var.of "t1" .int
private def U_C     : TypedVar := Var.of "_u" .unit
private def C1_C    : TypedVar := Var.of "c1" .bool
private def C2_C    : TypedVar := Var.of "c2" .bool
private def RET_C   : TypedVar := Var.of "ret" .int

/-- Client 1: pushes `&mut x` (`10`) and `&mut y` (`100`), mutates both through `get_mut`,
    frees `v`, asserts `x == 42` and `y == 105`, and returns `x + y = 147`. -/
def mainPushMutateFreeDecl : LLBC.FunDecl :=
  { name := "main_push_mutate_free"
    regions := [rB, rA]
    params := []
    locals := [X_C.decl, Y_C.decl, V_C.decl, RX_C.decl, RY_C.decl, MV_C.decl,
      E0_C.decl, E1_C.decl, T0_C.decl, T1_C.decl, U_C.decl, C1_C.decl, C2_C.decl]
    retVar := RET_C
    retTy := .int
    body := seq [
      X_C.assign_to (i 10),
      Y_C.assign_to (i 100),
      call V_C "vec_mut_ref_new" [],
      RX_C.assign_to (X_C.borrowed Mut),
      MV_C.assign_to (V_C.borrowed Mut),
      call U_C "vec_mut_ref_push" [MV_C.moved, RX_C.moved],
      RY_C.assign_to (Y_C.borrowed Mut),
      MV_C.assign_to (V_C.borrowed Mut),
      call U_C "vec_mut_ref_push" [MV_C.moved, RY_C.moved],
      MV_C.assign_to (V_C.borrowed Mut),
      call E0_C "vec_mut_ref_get_mut" [MV_C.moved, i 0],
      T0_C.assign_to (.op (.copy E0_C.deref)),
      E0_C.deref.assign_to (T0_C.copied.add (i 32)),
      MV_C.assign_to (V_C.borrowed Mut),
      call E1_C "vec_mut_ref_get_mut" [MV_C.moved, i 1],
      T1_C.assign_to (.op (.copy E1_C.deref)),
      E1_C.deref.assign_to (T1_C.copied.add (i 5)),
      call U_C "vec_mut_ref_free" [V_C.moved],
      C1_C.assign_to (X_C.copied.eq (i 42)),
      assert_ C1_C.copied,
      C2_C.assign_to (Y_C.copied.eq (i 105)),
      assert_ C2_C.copied,
      RET_C.assign_to (X_C.copied.add Y_C.copied),
      ret
    ] }

/-- Client 2: pushes `&mut x` (`10`), mutates `*get_mut(v, 0) += 32`, forgets `v` via
    `forget_vec_mut_ref`, asserts `x == 42`, and returns `x = 42`. -/
def mainPushMutateForgetDecl : LLBC.FunDecl :=
  { name := "main_push_mutate_forget"
    regions := [rB, rA]
    params := []
    locals := [X_C.decl, V_C.decl, RX_C.decl, MV_C.decl, E0_C.decl, T0_C.decl, U_C.decl, C1_C.decl]
    retVar := RET_C
    retTy := .int
    body := seq [
      X_C.assign_to (i 10),
      call V_C "vec_mut_ref_new" [],
      RX_C.assign_to (X_C.borrowed Mut),
      MV_C.assign_to (V_C.borrowed Mut),
      call U_C "vec_mut_ref_push" [MV_C.moved, RX_C.moved],
      MV_C.assign_to (V_C.borrowed Mut),
      call E0_C "vec_mut_ref_get_mut" [MV_C.moved, i 0],
      T0_C.assign_to (.op (.copy E0_C.deref)),
      E0_C.deref.assign_to (T0_C.copied.add (i 32)),
      call U_C "forget_vec_mut_ref" [V_C.moved],
      C1_C.assign_to (X_C.copied.eq (i 42)),
      assert_ C1_C.copied,
      RET_C.assign_to X_C.copied,
      ret
    ] }

def vecMutRefProg : LLBCSharp.SafeProg :=
  [ LLBCSharp.SafeFunDecl.ofDecl forgetVecMutRefDecl,
    LLBCSharp.SafeFunDecl.ofDecl mainPushMutateFreeDecl,
    LLBCSharp.SafeFunDecl.ofDecl mainPushMutateForgetDecl ]

def vecMutRefSymProg : LLBCSharp.Prog :=
  vecMutRefProg.toSymbolicProg ++ vecMutRefExternStubs

end Declarations

/-! ## Section 2: `#compile_llbc` Translation & Borrow-Checking Certificates -/

#compile_llbc (eff := EmptyE)
  (fnEnv := vecMutRefExternFnEnv)
  vecMutRefSymProg
  (LLBCSharp.toSymbolicFunDecl forgetVecMutRefDecl)

def vecMutRefClientFnEnv : LLBCSharp.FnEnv EmptyE :=
  LLBCSharp.buildFnEnv
    [ ("forget_vec_mut_ref",
        LLBCSharp.wrapFnToSem (LLBCSharp.toSymbolicFunDecl forgetVecMutRefDecl) forget_vec_mut_ref) ]
    vecMutRefExternFnEnv

#compile_llbc (eff := EmptyE)
  (fnEnv := vecMutRefClientFnEnv)
  vecMutRefSymProg
  (LLBCSharp.toSymbolicFunDecl mainPushMutateFreeDecl)

#compile_llbc (eff := EmptyE)
  (fnEnv := vecMutRefClientFnEnv)
  vecMutRefSymProg
  (LLBCSharp.toSymbolicFunDecl mainPushMutateForgetDecl)

def vecMutRefSafeFnEnv : LLBCSharp.FnEnv EmptyE :=
  LLBCSharp.buildFnEnv
    [ ("forget_vec_mut_ref",
        LLBCSharp.wrapFnToSem (LLBCSharp.toSymbolicFunDecl forgetVecMutRefDecl) forget_vec_mut_ref),
      ("main_push_mutate_free",
        LLBCSharp.wrapFnToSem (LLBCSharp.toSymbolicFunDecl mainPushMutateFreeDecl) main_push_mutate_free),
      ("main_push_mutate_forget",
        LLBCSharp.wrapFnToSem (LLBCSharp.toSymbolicFunDecl mainPushMutateForgetDecl) main_push_mutate_forget) ]
    (fun _ => none)

/-! ## Section 3: `ITree` `wpPure` Functional Correctness Proofs -/

section ClientWPs

theorem wp_main_push_mutate_free {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF] :
    ⊢@{IProp GF} wpPure ⊤ (main_push_mutate_free ()) (fun r => iprop(⌜r = 147⌝)) := by
  dsimp only [main_push_mutate_free, vecMutRefNewFn, vecMutRefNewCore,
    vecMutRefPushFn, vecMutRefPushCore, vecMutRefGetMutFn, vecMutRefGetMutCore,
    vecMutRefFreeFn, vecMutRefFreeCore]
  wp_step_later
  simp only [show ¬((0 : Int) < 0) from by decide, show ¬((1 : Int) < 0) from by decide,
    show (10 : Int) + 32 = 42 from rfl, show (100 : Int) + 5 = 105 from rfl,
    show (42 : Int) + 105 = 147 from rfl, ↓reduceIte]
  repeat wp_step_later
  erw [wpPure_ret]; ipureintro; rfl

theorem wp_main_push_mutate_forget {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF] :
    ⊢@{IProp GF} wpPure ⊤ (main_push_mutate_forget ()) (fun r => iprop(⌜r = 42⌝)) := by
  dsimp only [main_push_mutate_forget, forget_vec_mut_ref, vecMutRefNewFn, vecMutRefNewCore,
    vecMutRefPushFn, vecMutRefPushCore, vecMutRefGetMutFn, vecMutRefGetMutCore]
  wp_step_later
  simp only [show ¬((0 : Int) < 0) from by decide, show (10 : Int) + 32 = 42 from rfl, ↓reduceIte]
  repeat wp_step_later
  erw [wpPure_ret]; ipureintro; rfl

end ClientWPs

end LeanDev.LLBC.VecMutRefClients
