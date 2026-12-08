import LeanDev.Examples.Lib.RefCellSound
import LeanDev.Elab.CompileLLBC
import LeanDev.UnsafeAutomation

/-!
# `RefCell<T>` End-to-End `PL` Adequacy Example

Imports the reusable `RefCell<T>` library from `LeanDev.Examples.Lib.RefCellSound`
(`LeanDev.LLBC.RefCellLib`) and verifies an end-to-end safe `LLBC` `RefCell<Int>` client
exercising mutation (`10 -> 42`), nested re-entrant `with_borrow` (`42 + 42 = 84`), sequential
`with_borrow`, and `into_inner` (`refcell_client_adequate == 178`).
-/

namespace LeanDev.LLBC.UnsafeRefCellAndRc

open LeanDev
open LeanDev.ITree LeanDev.ITree.Iris
open LeanDev.LLBC Ergonomics
open LeanDev.LLBCSharp
open LeanDev.LLBCSharp.IrisWP
open LeanDev.LLBC.UnsafeCellLib hiding toLLBCTy_toSymbolicTy
open LeanDev.LLBC.RefCellLib
open LeanDev.UnsafeAutomation
open _root_.Iris _root_.Iris.BI _root_.Iris.ProofMode

/-!
## Safe `LLBC` `RefCell<Int>` Client & End-to-End `PL` Adequacy
-/

section RefCellExample

open LeanDev.LLBC.Ergonomics

abbrev refcellIntTy : LLBC.Ty := .adt (refCellSpec .int)

/-! ### Safe `LLBC` Client & Non-Escaping Callbacks -/

def cbMutX : TypedVar := Var.of "x" (.refMut 0 .int)
def cbMutEnv : TypedVar := Var.of "env" .unit
def cbMutOld : TypedVar := Var.of "old" .int
def cbMutRet : TypedVar := Var.of "ret" .int

/-- `fn cb_mut<'0>(x : &'0 mut Int, _env : ()) -> Int` (`emitBack := false`):
    reads `*x`, overwrites `*x := 42`, and returns the previous value. -/
def cbMutDecl : LLBC.FunDecl :=
  { name := "cb_mut"
    regions := [0]
    params := [cbMutX.decl, cbMutEnv.decl]
    locals := [cbMutOld.decl]
    retVar := cbMutRet
    retTy := .int
    body := seq [
      cbMutOld.assign_to cbMutX.deref.copied,
      cbMutX.deref.assign_to (i 42),
      cbMutRet.assign_to cbMutOld.copied,
      ret
    ] }

def cbInnerX : TypedVar := Var.of "x" (.ref 0 .int)
def cbInnerEnv : TypedVar := Var.of "env" .int
def cbInnerV : TypedVar := Var.of "v" .int
def cbInnerRet : TypedVar := Var.of "ret" .int

/-- `fn cb_inner<'0>(x : &'0 Int, env : Int) -> Int` (`emitBack := false`):
    reads `*x` and returns `env + *x`. -/
def cbInnerDecl : LLBC.FunDecl :=
  { name := "cb_inner"
    regions := [0]
    params := [cbInnerX.decl, cbInnerEnv.decl]
    locals := [cbInnerV.decl]
    retVar := cbInnerRet
    retTy := .int
    body := seq [
      cbInnerV.assign_to cbInnerX.deref.copied,
      cbInnerRet.assign_to (cbInnerEnv.copied.add cbInnerV.copied),
      ret
    ] }

def cbOuterX : TypedVar := Var.of "x" (.ref 0 .int)
def cbOuterEnv : TypedVar := Var.of "env" (.ref 1 refcellIntTy)
def cbOuterA : TypedVar := Var.of "a" .int
def cbOuterRet : TypedVar := Var.of "ret" .int

/-- `fn cb_outer<'0, '1>(x : &'0 Int, env : &'1 RefCell<Int>) -> Int` (`emitBack := false`):
    reads `a := *x`, then invokes nested `refcell_with_borrow_inner(move env, copy a)`
    while the outer immutable borrow is still active. -/
def cbOuterDecl : LLBC.FunDecl :=
  { name := "cb_outer"
    regions := [0, 1]
    params := [cbOuterX.decl, cbOuterEnv.decl]
    locals := [cbOuterA.decl]
    retVar := cbOuterRet
    retTy := .int
    body := seq [
      cbOuterA.assign_to cbOuterX.deref.copied,
      call cbOuterRet "refcell_with_borrow_inner" [cbOuterEnv.moved, cbOuterA.copied],
      ret
    ] }

def mainRC : TypedVar := Var.of "rc" refcellIntTy
def mainRMut : TypedVar := Var.of "r_mut" (.ref 0 refcellIntTy)
def mainOld : TypedVar := Var.of "old" .int
def mainROuter : TypedVar := Var.of "r_outer" (.ref 1 refcellIntTy)
def mainREnv : TypedVar := Var.of "r_env" (.ref 2 refcellIntTy)
def mainNested : TypedVar := Var.of "nested" .int
def mainRSeq : TypedVar := Var.of "r_seq" (.ref 3 refcellIntTy)
def mainSeqRes : TypedVar := Var.of "seq_res" .int
def mainFin : TypedVar := Var.of "fin" .int
def mainT1 : TypedVar := Var.of "t1" .int
def mainT2 : TypedVar := Var.of "t2" .int
def mainRet : TypedVar := Var.of "ret" .int

/-- `fn main_refcell() -> Int`: exercises `refcell_new(10)`, `refcell_with_borrow_mut` (`10 -> 42`),
    nested re-entrant `refcell_with_borrow_nested(&rc, &rc)` (`42 + 42 = 84`),
    sequential `refcell_with_borrow_inner(&rc, 0)` (`0 + 42 = 42`), and `refcell_into_inner` (`42`),
    summing to `10 + 84 + 42 + 42 = 178`. -/
def mainRefcellDecl : LLBC.FunDecl :=
  { name := "main_refcell"
    regions := [0, 1, 2, 3]
    params := []
    locals :=
      [mainRC.decl, mainRMut.decl, mainOld.decl, mainROuter.decl, mainREnv.decl,
       mainNested.decl, mainRSeq.decl, mainSeqRes.decl, mainFin.decl, mainT1.decl, mainT2.decl]
    retVar := mainRet
    retTy := .int
    body := seq [
      call mainRC "refcell_new" [i 10],
      mainRMut.assign_to (mainRC.borrowed Shr),
      call mainOld "refcell_with_borrow_mut" [mainRMut.moved, u],
      mainROuter.assign_to (mainRC.borrowed Shr),
      mainREnv.assign_to (mainRC.borrowed Shr),
      call mainNested "refcell_with_borrow_nested" [mainROuter.moved, mainREnv.moved],
      mainRSeq.assign_to (mainRC.borrowed Shr),
      call mainSeqRes "refcell_with_borrow_inner" [mainRSeq.moved, i 0],
      call mainFin "refcell_into_inner" [mainRC.moved],
      mainT1.assign_to (mainOld.copied.add mainNested.copied),
      mainT2.assign_to (mainT1.copied.add mainSeqRes.copied),
      mainRet.assign_to (mainT2.copied.add mainFin.copied),
      ret
    ] }

def safeFuns : LLBC.Prog := [cbMutDecl, cbInnerDecl, cbOuterDecl, mainRefcellDecl]

def externSigs : List LLBC.FunSig :=
  [refcellNewSigOf .int "refcell_new",
   refcellIntoInnerSigOf .int "refcell_into_inner",
   refcellWithBorrowMutSigOf .int .unit .int [] "refcell_with_borrow_mut",
   refcellWithBorrowSigOf .int .int .int [] "refcell_with_borrow_inner",
   refcellWithBorrowSigOf .int (.ref 1 refcellIntTy) .int [1] "refcell_with_borrow_nested"]

def symProg : LLBCSharp.Prog :=
  LLBCSharp.toSymbolicProg safeFuns ++ externSigs.map LLBC.FunSig.toSymbolicStub

def emptyFnEnv : LLBCSharp.FnEnv SpecE := LLBCSharp.buildFnEnv [] (fun _ => none)

#compile_llbc (eff := SpecE) (fnEnv := emptyFnEnv)
  symProg (LLBCSharp.toSymbolicFunDecl cbMutDecl)

#compile_llbc (eff := SpecE) (fnEnv := emptyFnEnv)
  symProg (LLBCSharp.toSymbolicFunDecl cbInnerDecl)

abbrev cbMutSem : LLBCSharp.FnSem SpecE :=
  LLBCSharp.wrapFnToSem (LLBCSharp.toSymbolicFunDecl cbMutDecl) cb_mut

abbrev cbInnerSem : LLBCSharp.FnSem SpecE :=
  LLBCSharp.wrapFnToSem (LLBCSharp.toSymbolicFunDecl cbInnerDecl) cb_inner

abbrev refcellNewExt : ExternFun SpecE :=
  refcellNewExternOf .int "refcell_new"

abbrev refcellIntoInnerExt : ExternFun SpecE :=
  refcellIntoInnerExternOf .int "refcell_into_inner"

abbrev refcellWithBorrowMutExt : ExternFun SpecE :=
  refcellWithBorrowMutExternOf .int .unit .int [] rfl rfl
    cbMutSem "refcell_with_borrow_mut" "cb_mut"

abbrev refcellWithBorrowInnerExt : ExternFun SpecE :=
  refcellWithBorrowExternOf .int .int .int [] rfl rfl
    cbInnerSem "refcell_with_borrow_inner" "cb_inner"

def cbOuterFnEnv : LLBCSharp.FnEnv SpecE :=
  LLBCSharp.buildFnEnv [("refcell_with_borrow_inner", refcellWithBorrowInnerExt.fSem)]
    (fun _ => none)

#compile_llbc (eff := SpecE) (fnEnv := cbOuterFnEnv)
  symProg (LLBCSharp.toSymbolicFunDecl cbOuterDecl)

abbrev cbOuterSem : LLBCSharp.FnSem SpecE :=
  LLBCSharp.wrapFnToSem (LLBCSharp.toSymbolicFunDecl cbOuterDecl) cb_outer

abbrev refcellWithBorrowNestedExt : ExternFun SpecE :=
  refcellWithBorrowExternOf .int (.ref 1 refcellIntTy) .int [1] rfl rfl
    cbOuterSem "refcell_with_borrow_nested" "cb_outer"

def externFuns : List (ExternFun SpecE) :=
  [refcellNewExt, refcellIntoInnerExt, refcellWithBorrowMutExt,
   refcellWithBorrowInnerExt, refcellWithBorrowNestedExt]

def externFnEnv : LLBCSharp.FnEnv SpecE :=
  LLBCSharp.buildFnEnv
    [("refcell_new", refcellNewExt.fSem),
     ("refcell_into_inner", refcellIntoInnerExt.fSem),
     ("refcell_with_borrow_mut", refcellWithBorrowMutExt.fSem),
     ("refcell_with_borrow_inner", refcellWithBorrowInnerExt.fSem),
     ("refcell_with_borrow_nested", refcellWithBorrowNestedExt.fSem)]
    (fun _ => none)

#compile_llbc (eff := SpecE) (fnEnv := externFnEnv)
  symProg (LLBCSharp.toSymbolicFunDecl mainRefcellDecl)

noncomputable def linkedProg : LinkedProg SpecE where
  externFuns := externFuns
  safeFuns := safeFuns
  safeFnEnv := LLBCSharp.buildFnEnv
    [("cb_mut", cbMutSem),
     ("cb_inner", cbInnerSem),
     ("cb_outer", cbOuterSem),
     ("main_refcell", LLBCSharp.wrapFnToSem (LLBCSharp.toSymbolicFunDecl mainRefcellDecl) main_refcell)]
    (fun _ => none)
  adtEnv := refCellAdtEnvOrEmpty
  adtEnv_wf := refCellAdtEnvOrEmpty_wf

theorem linkedProg_toSymbolicProg_eq : linkedProg.toSymbolicProg = symProg := rfl

/-! ### Borrow-Checking & Extern Well-Formedness / Soundness for `linkedProg` -/

theorem cbMut_borrowChecksSem :
    LLBCSharp.BorrowChecksSem linkedProg.toSymbolicProg linkedProg.fnEnv
      (LLBCSharp.toSymbolicFunDecl cbMutDecl) cbMutSem := by
  rw [linkedProg_toSymbolicProg_eq]
  prove_borrow_checks cb_mut_borrow_checks

theorem cbInner_borrowChecksSem :
    LLBCSharp.BorrowChecksSem linkedProg.toSymbolicProg linkedProg.fnEnv
      (LLBCSharp.toSymbolicFunDecl cbInnerDecl) cbInnerSem := by
  rw [linkedProg_toSymbolicProg_eq]
  prove_borrow_checks cb_inner_borrow_checks

theorem cbOuter_borrowChecksSem :
    LLBCSharp.BorrowChecksSem linkedProg.toSymbolicProg linkedProg.fnEnv
      (LLBCSharp.toSymbolicFunDecl cbOuterDecl) cbOuterSem := by
  rw [linkedProg_toSymbolicProg_eq]
  prove_borrow_checks cb_outer_borrow_checks

theorem mainRefcell_borrowChecksSem :
    LLBCSharp.BorrowChecksSem linkedProg.toSymbolicProg linkedProg.fnEnv
      (LLBCSharp.toSymbolicFunDecl mainRefcellDecl)
      (LLBCSharp.wrapFnToSem (LLBCSharp.toSymbolicFunDecl mainRefcellDecl) main_refcell) := by
  rw [linkedProg_toSymbolicProg_eq]
  prove_borrow_checks main_refcell_borrow_checks

theorem safe_borrowChecksSem :
    ∀ fd ∈ linkedProg.safeFuns, ∃ f_sem, linkedProg.fnEnv fd.name = some f_sem ∧
      LLBCSharp.BorrowChecksSem linkedProg.toSymbolicProg linkedProg.fnEnv
        (LLBCSharp.toSymbolicFunDecl fd) f_sem := by
  intro fd hfd
  simp only [linkedProg, safeFuns, List.mem_cons, List.not_mem_nil, _root_.or_false] at hfd
  rcases hfd with rfl | rfl | rfl | rfl
  · exact ⟨cbMutSem, rfl, cbMut_borrowChecksSem⟩
  · exact ⟨cbInnerSem, rfl, cbInner_borrowChecksSem⟩
  · exact ⟨cbOuterSem, rfl, cbOuter_borrowChecksSem⟩
  · exact ⟨_, rfl, mainRefcell_borrowChecksSem⟩

theorem linkedProg_extern_wf : ∀ ef ∈ linkedProg.externFuns, ef.WellFormed := by
  extern_mem_cases
  · exact refcellNew_wellFormed .int "refcell_new"
  · exact refcellIntoInner_wellFormed .int "refcell_into_inner"
  · exact refcellWithBorrowMut_wellFormed .int .unit .int [] rfl rfl
      cbMutSem "refcell_with_borrow_mut" "cb_mut" (by decide)
  · exact refcellWithBorrow_wellFormed .int .int .int [] rfl rfl
      cbInnerSem "refcell_with_borrow_inner" "cb_inner" (by decide)
  · exact refcellWithBorrow_wellFormed .int (.ref 1 refcellIntTy) .int [1] rfl rfl
      cbOuterSem "refcell_with_borrow_nested" "cb_outer" (by decide)

theorem linkedProg_extern_sound {hlc : HasLC} {st : Stuckness}
    {GF : BundledGFunctors} [LLBC.Iris.LLBCBaseGS hlc GF] [RefCellRcGpreS GF]
    (hrc : @HasRefCellAdtEnv hlc GF _ _ (linkedProg.adtEnv (hlc := hlc) (GF := GF)))
    {MSpecs : LLBC.ThreadId → MagicSpecs GF SpecE}
    (hm : @HasRefcellMagicSpecs hlc GF (linkedProgGS linkedProg)
      (PL.Iris.PLGS.invGS (hlc := hlc) (GF := GF)) _ MSpecs) :
    ∀ ef ∈ linkedProg.externFuns, ExternFnBodySound st MSpecs linkedProg ef := by
  let _ : LLBC.Iris.LLBCGS hlc GF := linkedProgGS linkedProg
  extern_mem_cases
  · exact refcellNew_externFnBodySound .int rfl rfl hrc hm
  · exact refcellIntoInner_externFnBodySound .int rfl rfl hrc hm
  · exact refcellWithBorrowMut_externFnBodySound .int .unit .int []
      rfl rfl rfl rfl rfl (by decide) rfl rfl rfl rfl rfl rfl rfl rfl rfl hrc hm
  · exact refcellWithBorrow_externFnBodySound .int .int .int []
      rfl rfl rfl rfl rfl (by decide) rfl rfl rfl rfl rfl rfl rfl rfl rfl hrc hm
  · exact refcellWithBorrow_externFnBodySound .int (.ref 1 refcellIntTy) .int [1]
      rfl rfl rfl rfl rfl (by decide) rfl rfl rfl rfl rfl rfl rfl rfl rfl hrc hm

/-! ### `ITree` WP Proofs & Closed `PL` Adequacy -/

theorem wp_main_refcell {hlc : HasLC} {GF : BundledGFunctors} [LLBC.Iris.LLBCGS hlc GF]
    [_root_.Iris.InvGS_gen hlc GF] [RefCellRcGpreS GF]
    {γt : LLBC.ThreadId} {MSpec : MagicSpecs GF SpecE}
    (hin : RefcellMagicSpecsIn γt MSpec) :
    ⊢@{IProp GF}
      wp MSpec ⊤ (main_refcell ()) (fun r => iprop(⌜r = 178⌝)) := by
  dsimp only [main_refcell, toSymbolicTy, toDataVal, eraseTyData, eraseDataTy, dataToEraseTy]
  -- 1. `rc := refcell_new(10)`
  wp_apply (wp_refcell_new_trigger hin .int (10 : Int))
  iintro %rcid Hmod10
  -- 2. `old := refcell_with_borrow_mut(&rc, ())` (`10 -> 42`)
  wp_apply (wp_refcell_mut_enter_trigger hin .int .int rcid (10 : Int)) $$ Hmod10
  iintro %opt_mut %hmut
  replace hmut : opt_mut = some 10 := hmut
  subst opt_mut
  wp_apply (wp_refcell_mut_exit_trigger hin .int rcid (42 : Int))
  iintro %_u1 Hmod42
  -- 3. Nested `borrow_enter` (0 -> 1 -> 2 -> 1 -> 0)
  wp_apply (wp_refcell_borrow_enter_trigger hin .int .int rcid 0 1 (42 : Int)) $$ Hmod42
  iintro %opt_b1 ⟨%hb1, Hmod_d1⟩
  replace hb1 : opt_b1 = some (0, 42) := hb1
  subst opt_b1
  wp_apply (wp_refcell_borrow_enter_trigger hin .int .int rcid 1 2 (42 : Int)) $$ Hmod_d1
  iintro %opt_b2 ⟨%hb2, Hmod_d2⟩
  replace hb2 : opt_b2 = some (1, 42) := hb2
  subst opt_b2
  wp_apply (wp_refcell_borrow_exit_trigger hin .int rcid 1 2 (42 : Int)) $$ Hmod_d2
  iintro %_u2 Hmod_d1'
  wp_apply (wp_refcell_borrow_exit_trigger hin .int rcid 0 1 (42 : Int)) $$ Hmod_d1'
  iintro %_u3 Hmod42'
  -- 4. Sequential `borrow_enter` (0 -> 1 -> 0)
  wp_apply (wp_refcell_borrow_enter_trigger hin .int .int rcid 0 1 (42 : Int)) $$ Hmod42'
  iintro %opt_b3 ⟨%hb3, Hmod_seq⟩
  replace hb3 : opt_b3 = some (0, 42) := hb3
  subst opt_b3
  wp_apply (wp_refcell_borrow_exit_trigger hin .int rcid 0 1 (42 : Int)) $$ Hmod_seq
  iintro %_u4 Hmod42''
  -- 5. `fin := refcell_into_inner(move rc)`
  wp_apply (wp_refcell_into_inner_trigger hin .int .int rcid (42 : Int)) $$ Hmod42''
  iintro %fin_v %hfin
  replace hfin : fin_v = 42 := hfin
  subst fin_v
  itree_steps

/-! ### Closed End-to-End `PL` Adequacy -/

/-- Closed end-to-end Iris `.NotStuck` `PL` adequacy for `main_refcell`:
    runs `refcell_new(10)`, `refcell_with_borrow_mut` (`10 -> 42`), nested re-entrant
    `refcell_with_borrow_nested(&rc, &rc)`, sequential `refcell_with_borrow_inner(&rc, 0)`,
    and `refcell_into_inner`, terminating with `Int` value `178`. -/
theorem refcell_client_adequate :
    _root_.Iris.ProgramLogic.adequate .NotStuck
      (PL.Iris.Expr.call "main_refcell" [])
      (initPLProgRtState linkedProg.toPLProg)
      (fun v _ => v = .val [.lit (.int 178)]) :=
  pl_adequate_int_of_linkedProg_wp_gen' (GF := RefCellRcS)
    (by decide) linkedProg_extern_wf safe_borrowChecksSem
    (fun [LLBC.Iris.LLBCBaseGS .hasLC RefCellRcS] γt =>
      let _ : RefCellRcGpreS RefCellRcS := Classical.choice ⟨instRefCellRcGpreS_RefCellRcS⟩
      @refcellMagicSpecs _ _ (linkedProgGS linkedProg) _ _ γt)
    (fun [LLBC.Iris.LLBCBaseGS .hasLC RefCellRcS] =>
      let hRC : Nonempty (RefCellRcGpreS RefCellRcS) := ⟨instRefCellRcGpreS_RefCellRcS⟩
      letI : RefCellRcGpreS RefCellRcS := Classical.choice hRC
      letI : LLBC.Iris.LLBCGS .hasLC RefCellRcS := linkedProgGS linkedProg
      linkedProg_extern_sound (refCellAdtEnvOrEmpty_hasRefCellAdtEnv hRC)
        (@hasRefcellMagicSpecs_self .hasLC RefCellRcS (linkedProgGS linkedProg) _ _))
    178 (sig := mainRefcellDecl.sig) rfl rfl rfl main_refcell
    (f_sem := wrapFnToSem (LLBCSharp.toSymbolicFunDecl mainRefcellDecl) main_refcell) rfl
    (wrapFnToSem_nil_int_eq (fd := mainRefcellDecl))
    (fun [LLBC.Iris.LLBCBaseGS .hasLC RefCellRcS] γt =>
      let _ : RefCellRcGpreS RefCellRcS := Classical.choice ⟨instRefCellRcGpreS_RefCellRcS⟩
      @wp_main_refcell _ _ (linkedProgGS linkedProg) _ _ _ _
        (@refcellMagicSpecsIn_self .hasLC RefCellRcS (linkedProgGS linkedProg) _ _ γt))

private def externSigToStr (sig : LLBC.FunSig) : String :=
  let regionsStr :=
    if sig.regions.isEmpty then ""
    else s!"<{String.intercalate ", " (sig.regions.map fun ρ => s!"'{ρ}")}>"
  let paramsStr := String.intercalate ", " (sig.params.map fun (x, τ) => s!"{x} : {τ}")
  s!"extern fn {sig.name}{regionsStr}({paramsStr}) -> {sig.retTy};"

/-- Runner printing the safe `LLBC` `RefCell<Int>` example and its compiled `PL` program. -/
def example_unsafe_refcell_and_rc : IO Unit := do
  IO.println "=== unsafe_refcell ==="
  let extStr := String.intercalate "\n" (externSigs.map externSigToStr)
  let plProg := PL.compileProg safeFuns ++ externFuns.map (·.plDecl)
  IO.println s!"RefCell LLBC:\n{extStr}\n\n{Prog.toStr safeFuns}\n"
  IO.println s!"RefCell Linked PL:\n{PL.Prog.toStr plProg}\n"

end RefCellExample

end LeanDev.LLBC.UnsafeRefCellAndRc
