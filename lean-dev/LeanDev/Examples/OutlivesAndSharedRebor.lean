import LeanDev.Examples.Utils

/-!
# Nested Shared Borrows & Shared Reborrowing (`OutlivesAndSharedRebor`)

End-to-end LLBC# elaboration and `PL.Iris` `.NotStuck` adequacy for nested shared references
(`ProjOutput.sharedUnfold`, `InitExtern.sharedUnfold`, recursive `Val.expandShrLoans`,
and `absEndSharedLoanDrop`):
1. `rebor_shr<'b, 'a>(x : &'b (&'a Int)) -> &'a Int` + `main_rebor_shr` (`42`)
2. `rebor_shr3<'c, 'b, 'a>(x : &'c (&'b (&'a Int))) -> &'a Int` + `main_rebor_shr3` (`42`)
3. `rebor_shr_pair<'b, 'a, 'c>(x : &'b (&'a Int, &'c Int)) -> &'a Int` + `main_rebor_shr_pair` (`42`)
-/

namespace LeanDev.Examples.OutlivesAndSharedRebor

open LeanDev
open LeanDev.ITree
open LeanDev.ITree.Iris
open LeanDev.LLBC Ergonomics
open _root_.Iris _root_.Iris.BI _root_.Iris.ProofMode

/-! ## Section 1: `rebor_shr<'b, 'a>` & `main_rebor_shr` -/

section ReborShr

def rB : RegionVar := 0
def rA : RegionVar := 1
def rC : RegionVar := 2

def X_RS   : TypedVar := Var.of "x" (.ref rB (.ref rA .int))
def RET_RS : TypedVar := Var.of "ret" (.ref rA .int)

def reborShrDecl : LLBC.FunDecl :=
  { name := "rebor_shr"
    regions := [rB, rA]
    params := [X_RS.decl]
    locals := []
    retVar := RET_RS
    retTy := .ref rA .int
    body := seq [
      RET_RS.assign_to X_RS.deref.copied,
      ret
    ] }

def Z_MRS   : TypedVar := Var.of "z" .int
def W_MRS   : TypedVar := Var.of "w" .int
def RA_MRS  : TypedVar := Var.of "r_a" (.ref rA .int)
def RB_MRS  : TypedVar := Var.of "r_b" (.ref rB (.ref rA .int))
def RET_REF : TypedVar := Var.of "ret_ref" (.ref rA .int)
def RES_MRS : TypedVar := Var.of "res" .int
def C1_MRS  : TypedVar := Var.of "c1" .bool
def C2_MRS  : TypedVar := Var.of "c2" .bool
def RET_MRS : TypedVar := Var.of "ret" .int

def mainReborShrDecl : LLBC.FunDecl :=
  { name := "main_rebor_shr"
    regions := [rB, rA]
    params := []
    locals := [Z_MRS.decl, W_MRS.decl, RA_MRS.decl, RB_MRS.decl, RET_REF.decl,
      RES_MRS.decl, C1_MRS.decl, C2_MRS.decl]
    retVar := RET_MRS
    retTy := .int
    body := seq [
      Z_MRS.assign_to (i 42),
      W_MRS.assign_to (i 7),
      RA_MRS.assign_to (Z_MRS.borrowed Shr),
      RB_MRS.assign_to (RA_MRS.borrowed Shr),
      call RET_REF "rebor_shr" [RB_MRS.moved],
      RA_MRS.assign_to (W_MRS.borrowed Shr),
      RES_MRS.assign_to RET_REF.deref.copied,
      Z_MRS.assign_to (i 99),
      C1_MRS.assign_to (RES_MRS.copied.eq (i 42)),
      assert_ C1_MRS.copied,
      C2_MRS.assign_to (Z_MRS.copied.eq (i 99)),
      assert_ C2_MRS.copied,
      RET_MRS.assign_to RES_MRS.copied,
      ret
    ] }

def reborShrProg : LLBC.Prog := [reborShrDecl, mainReborShrDecl]

#compile_llbc_prog reborShrProg

theorem wp_rebor_shr {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF] (x : Int) :
    ⊢@{IProp GF} wpPure ⊤ (rebor_shr x) (fun r => iprop(⌜r = x⌝)) := by
  dsimp only [rebor_shr]
  erw [wpPure_ret]
  wp_pures

theorem wp_main_rebor_shr {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF] :
    ⊢@{IProp GF} wpPure ⊤ (main_rebor_shr ()) (fun r => iprop(⌜r = 42⌝)) := by
  dsimp only [main_rebor_shr]
  wp_step_later
  wp_bind
  iapply (wpWith_wand (Φ₁ := fun r => iprop(⌜r = 42⌝)))
  · iintro %r %hr
    subst hr
    simp only [↓reduceIte]
    erw [wpPure_ret]
    wp_pures
  · iapply (wp_rebor_shr 42)

theorem main_rebor_shr_adequate :
    _root_.Iris.ProgramLogic.adequate .NotStuck
      (PL.Iris.Expr.call "main_rebor_shr" [])
      (LLBCSharp.initPLRtState reborShrProg)
      (fun v _ => v = .val [.lit (.int 42)]) :=
  LLBCSharp.pl_adequate_int_of_itree_wp (fd := mainReborShrDecl) 42 main_rebor_shr
    reborShrProg_borrow_checks (by simp [reborShrProg])
    ⟨_, reborShrProg_fnEnv_main_rebor_shr, rfl⟩ (fun [_] => wp_main_rebor_shr)

end ReborShr

/-! ## Section 2: `rebor_shr3<'c, 'b, 'a>` & `main_rebor_shr3` -/

section ReborShr3

def X_RS3   : TypedVar := Var.of "x" (.ref rC (.ref rB (.ref rA .int)))
def TMP_RS3 : TypedVar := Var.of "tmp" (.ref rB (.ref rA .int))
def RET_RS3 : TypedVar := Var.of "ret" (.ref rA .int)

def reborShr3Decl : LLBC.FunDecl :=
  { name := "rebor_shr3"
    regions := [rC, rB, rA]
    params := [X_RS3.decl]
    locals := [TMP_RS3.decl]
    retVar := RET_RS3
    retTy := .ref rA .int
    body := seq [
      TMP_RS3.assign_to X_RS3.deref.copied,
      RET_RS3.assign_to TMP_RS3.deref.copied,
      ret
    ] }

def Z_MRS3    : TypedVar := Var.of "z" .int
def W_MRS3    : TypedVar := Var.of "w" .int
def RA_MRS3   : TypedVar := Var.of "r_a" (.ref rA .int)
def RB_MRS3   : TypedVar := Var.of "r_b" (.ref rB (.ref rA .int))
def RC_MRS3   : TypedVar := Var.of "r_c" (.ref rC (.ref rB (.ref rA .int)))
def RET_REF3  : TypedVar := Var.of "ret_ref" (.ref rA .int)
def RES_MRS3  : TypedVar := Var.of "res" .int
def C1_MRS3   : TypedVar := Var.of "c1" .bool
def C2_MRS3   : TypedVar := Var.of "c2" .bool
def RET_MRS3  : TypedVar := Var.of "ret" .int

def mainReborShr3Decl : LLBC.FunDecl :=
  { name := "main_rebor_shr3"
    regions := [rC, rB, rA]
    params := []
    locals := [Z_MRS3.decl, W_MRS3.decl, RA_MRS3.decl, RB_MRS3.decl, RC_MRS3.decl,
      RET_REF3.decl, RES_MRS3.decl, C1_MRS3.decl, C2_MRS3.decl]
    retVar := RET_MRS3
    retTy := .int
    body := seq [
      Z_MRS3.assign_to (i 42),
      W_MRS3.assign_to (i 7),
      RA_MRS3.assign_to (Z_MRS3.borrowed Shr),
      RB_MRS3.assign_to (RA_MRS3.borrowed Shr),
      RC_MRS3.assign_to (RB_MRS3.borrowed Shr),
      call RET_REF3 "rebor_shr3" [RC_MRS3.moved],
      RB_MRS3.assign_to (RA_MRS3.borrowed Shr),
      RA_MRS3.assign_to (W_MRS3.borrowed Shr),
      RES_MRS3.assign_to RET_REF3.deref.copied,
      Z_MRS3.assign_to (i 99),
      C1_MRS3.assign_to (RES_MRS3.copied.eq (i 42)),
      assert_ C1_MRS3.copied,
      C2_MRS3.assign_to (Z_MRS3.copied.eq (i 99)),
      assert_ C2_MRS3.copied,
      RET_MRS3.assign_to RES_MRS3.copied,
      ret
    ] }

def reborShr3Prog : LLBC.Prog := [reborShr3Decl, mainReborShr3Decl]

#compile_llbc_prog reborShr3Prog

theorem wp_rebor_shr3 {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF] (x : Int) :
    ⊢@{IProp GF} wpPure ⊤ (rebor_shr3 x) (fun r => iprop(⌜r = x⌝)) := by
  dsimp only [rebor_shr3]
  erw [wpPure_ret]
  wp_pures

theorem wp_main_rebor_shr3 {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF] :
    ⊢@{IProp GF} wpPure ⊤ (main_rebor_shr3 ()) (fun r => iprop(⌜r = 42⌝)) := by
  dsimp only [main_rebor_shr3]
  wp_step_later
  wp_bind
  iapply (wpWith_wand (Φ₁ := fun r => iprop(⌜r = 42⌝)))
  · iintro %r %hr
    subst hr
    simp only [↓reduceIte]
    erw [wpPure_ret]
    wp_pures
  · iapply (wp_rebor_shr3 42)

theorem main_rebor_shr3_adequate :
    _root_.Iris.ProgramLogic.adequate .NotStuck
      (PL.Iris.Expr.call "main_rebor_shr3" [])
      (LLBCSharp.initPLRtState reborShr3Prog)
      (fun v _ => v = .val [.lit (.int 42)]) :=
  LLBCSharp.pl_adequate_int_of_itree_wp (fd := mainReborShr3Decl) 42 main_rebor_shr3
    reborShr3Prog_borrow_checks (by simp [reborShr3Prog])
    ⟨_, reborShr3Prog_fnEnv_main_rebor_shr3, rfl⟩ (fun [_] => wp_main_rebor_shr3)

end ReborShr3

/-! ## Section 3: `rebor_shr_pair<'b, 'a, 'c>` & `main_rebor_shr_pair` -/

section ReborShrPair

def PairShrT : Ty := .pair (.ref rA .int) (.ref rC .int)

def X_RSP   : TypedVar := Var.of "x" (.ref rB PairShrT)
def RET_RSP : TypedVar := Var.of "ret" (.ref rA .int)

def reborShrPairDecl : LLBC.FunDecl :=
  { name := "rebor_shr_pair"
    regions := [rB, rA, rC]
    params := [X_RSP.decl]
    locals := []
    retVar := RET_RSP
    retTy := .ref rA .int
    body := seq [
      RET_RSP.assign_to (X_RSP.deref.field Fst).copied,
      ret
    ] }

def Z1_MRSP   : TypedVar := Var.of "z1" .int
def Z2_MRSP   : TypedVar := Var.of "z2" .int
def W_MRSP    : TypedVar := Var.of "w" .int
def P1_MRSP   : TypedVar := Var.of "p1" (.ref rA .int)
def P2_MRSP   : TypedVar := Var.of "p2" (.ref rC .int)
def PAIR_MRSP : TypedVar := Var.of "pr" PairShrT
def RB_MRSP   : TypedVar := Var.of "r_b" (.ref rB PairShrT)
def RET_REFP  : TypedVar := Var.of "ret_ref" (.ref rA .int)
def RES_MRSP  : TypedVar := Var.of "res" .int
def C1_MRSP   : TypedVar := Var.of "c1" .bool
def C2_MRSP   : TypedVar := Var.of "c2" .bool
def RET_MRSP  : TypedVar := Var.of "ret" .int

def mainReborShrPairDecl : LLBC.FunDecl :=
  { name := "main_rebor_shr_pair"
    regions := [rB, rA, rC]
    params := []
    locals := [Z1_MRSP.decl, Z2_MRSP.decl, W_MRSP.decl, P1_MRSP.decl, P2_MRSP.decl,
      PAIR_MRSP.decl, RB_MRSP.decl, RET_REFP.decl, RES_MRSP.decl, C1_MRSP.decl, C2_MRSP.decl]
    retVar := RET_MRSP
    retTy := .int
    body := seq [
      Z1_MRSP.assign_to (i 42),
      Z2_MRSP.assign_to (i 10),
      W_MRSP.assign_to (i 7),
      P1_MRSP.assign_to (Z1_MRSP.borrowed Shr),
      P2_MRSP.assign_to (Z2_MRSP.borrowed Shr),
      PAIR_MRSP.assign_to (p P1_MRSP.moved P2_MRSP.moved),
      RB_MRSP.assign_to (PAIR_MRSP.borrowed Shr),
      call RET_REFP "rebor_shr_pair" [RB_MRSP.moved],
      P1_MRSP.assign_to (W_MRSP.borrowed Shr),
      P2_MRSP.assign_to (W_MRSP.borrowed Shr),
      PAIR_MRSP.assign_to (p P1_MRSP.moved P2_MRSP.moved),
      Z2_MRSP.assign_to (i 88),
      RES_MRSP.assign_to RET_REFP.deref.copied,
      Z1_MRSP.assign_to (i 99),
      C1_MRSP.assign_to (RES_MRSP.copied.eq (i 42)),
      assert_ C1_MRSP.copied,
      C2_MRSP.assign_to (Z1_MRSP.copied.eq (i 99)),
      assert_ C2_MRSP.copied,
      RET_MRSP.assign_to RES_MRSP.copied,
      ret
    ] }

def reborShrPairProg : LLBC.Prog := [reborShrPairDecl, mainReborShrPairDecl]

#compile_llbc_prog reborShrPairProg

theorem wp_rebor_shr_pair {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF] (x y : Int) :
    ⊢@{IProp GF} wpPure ⊤ (rebor_shr_pair (x, y)) (fun r => iprop(⌜r = x⌝)) := by
  dsimp only [rebor_shr_pair]
  erw [wpPure_ret]
  wp_pures

theorem wp_main_rebor_shr_pair {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF] :
    ⊢@{IProp GF} wpPure ⊤ (main_rebor_shr_pair ()) (fun r => iprop(⌜r = 42⌝)) := by
  dsimp only [main_rebor_shr_pair]
  wp_step_later
  wp_bind
  iapply (wpWith_wand (Φ₁ := fun r => iprop(⌜r = 42⌝)))
  · iintro %r %hr
    subst hr
    simp only [↓reduceIte]
    erw [wpPure_ret]
    wp_pures
  · iapply (wp_rebor_shr_pair 42 10)

theorem main_rebor_shr_pair_adequate :
    _root_.Iris.ProgramLogic.adequate .NotStuck
      (PL.Iris.Expr.call "main_rebor_shr_pair" [])
      (LLBCSharp.initPLRtState reborShrPairProg)
      (fun v _ => v = .val [.lit (.int 42)]) :=
  LLBCSharp.pl_adequate_int_of_itree_wp (fd := mainReborShrPairDecl) 42 main_rebor_shr_pair
    reborShrPairProg_borrow_checks (by simp [reborShrPairProg])
    ⟨_, reborShrPairProg_fnEnv_main_rebor_shr_pair, rfl⟩ (fun [_] => wp_main_rebor_shr_pair)

end ReborShrPair

end LeanDev.Examples.OutlivesAndSharedRebor
