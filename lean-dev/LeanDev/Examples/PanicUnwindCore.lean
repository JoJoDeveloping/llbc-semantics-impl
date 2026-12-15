import LeanDev.Examples.Lib.PanicUnwind
import LeanDev.AdequacyNested
import LeanDev.Elab.CompileLLBC
import LeanDev.LinkedProgNestedAdequacy
import LeanDev.UnsafeAutomation
import LeanDev.Examples.Utils.Ergonomics

/-!
# Flagship `panic` / `catch_unwind` & `abort` Case Studies (`LeanDev/Examples/PanicUnwindCore.lean`)

Wave W6b (`PLAN_PANIC_UNWIND.md` §6.1.1–§6.1.4, §6.1.7): end-to-end
`_root_.Iris.ProgramLogic.adequate .NotStuck` proofs for compiled `LLBC` programs linked with
`catchUnwindExtern`, `catchUnwindFlatRetExtern`, and `abortExtern` (negative §6.1.9 rejection
theorems live in `LeanDev/Examples/PanicUnwindReject.lean`).
-/

namespace LeanDev.LLBC.PanicUnwind

open LeanDev LeanDev.ITree LeanDev.ITree.Iris LeanDev.LLBC Ergonomics
open LeanDev.LLBCSharp LeanDev.LLBCSharp.IrisWP LeanDev.LLBC.PanicUnwindLib
open LeanDev.UnsafeAutomation _root_.Iris _root_.Iris.BI _root_.Iris.ProofMode

/-! ## Section 1: `cs1_multi_frame_mut_unwind` (§6.1.1 — Multi-Frame Tier-3 Unwind Propagation) -/

section CS1MultiFrameMutUnwind

private def CS1_LEAF_P   : TypedVar := Var.of "p" (.refMut 0 .int)
private def CS1_LEAF_RET : TypedVar := Var.of "ret" .unit

/-- Innermost frame `leaf<'0>(p: &'0 mut Int) -> ()`: writes `*p = 42` and panics. -/
def leafDecl : LLBC.FunDecl :=
  { name := "leaf", regions := [0], params := [CS1_LEAF_P.decl], locals := [],
    retVar := CS1_LEAF_RET, retTy := .unit, body := seq [CS1_LEAF_P.deref.assign_to (i 42), panic] }

private def CS1_MID_R   : TypedVar := Var.of "r" (.refMut 0 .int)
private def CS1_MID_TMP : TypedVar := Var.of "tmp" (.refMut 0 .int)
private def CS1_MID_U   : TypedVar := Var.of "u" .unit
private def CS1_MID_RET : TypedVar := Var.of "ret" .unit

/-- Intermediate frame `mid<'0>(r: &'0 mut Int) -> ()`: calls `leaf(&mut *r)`. -/
def midDecl : LLBC.FunDecl :=
  { name := "mid", regions := [0], params := [CS1_MID_R.decl],
    locals := [CS1_MID_TMP.decl, CS1_MID_U.decl], retVar := CS1_MID_RET, retTy := .unit,
    body := seq [CS1_MID_TMP.assign_to (CS1_MID_R.deref.borrowed Mut),
                 call CS1_MID_U "leaf" [CS1_MID_TMP.moved], CS1_MID_RET.assign_to u, ret] }

private def CS1_X   : TypedVar := Var.of "x" .int
private def CS1_R   : TypedVar := Var.of "r" (.refMut 0 .int)
private def CS1_RES : TypedVar := Var.of "res" (.sum .unit .unit)
private def CS1_RET : TypedVar := Var.of "ret" .int

/-- Entry point `main_cs1() -> Int`: `x = 10`, catches `mid(&mut x)` (`Err(())`), returns `x + 1 = 43`. -/
def mainCs1Decl : LLBC.FunDecl :=
  { name := "main_cs1", regions := [], params := [],
    locals := [CS1_X.decl, CS1_R.decl, CS1_RES.decl], retVar := CS1_RET, retTy := .int,
    body := seq [CS1_X.assign_to (i 10), CS1_R.assign_to (CS1_X.borrowed Mut),
                 call CS1_RES "catch_unwind" [CS1_R.moved], matchon CS1_RES.toPlace panic skip,
                 CS1_X.assign_to (CS1_X.copied.add (i 1)), CS1_RET.assign_to CS1_X.copied, ret] }

def cs1SymProg : LLBCSharp.Prog :=
  (LLBCSharp.SafeProg.inferOfProg [leafDecl, midDecl, mainCs1Decl]).toSymbolicProg ++
    [ExternFunNested.stubOfSig (catchUnwindSig midDecl.sig "catch_unwind")]

#compile_llbc (eff := EmptyE) cs1SymProg (LLBCSharp.SafeFunDecl.ofDecl leafDecl)

private abbrev leafSymDecl := (LLBCSharp.SafeFunDecl.ofDecl leafDecl).toSymbolicFunDecl
private abbrev midSymDecl  := (LLBCSharp.SafeFunDecl.ofDecl midDecl).toSymbolicFunDecl
private abbrev main1SymDecl := (LLBCSharp.SafeFunDecl.ofDecl mainCs1Decl).toSymbolicFunDecl

def cs1MidBaseFnEnv : LLBCSharp.FnEnv EmptyE :=
  LLBCSharp.buildFnEnv [("leaf", LLBCSharp.wrapFnToSemPanic leafSymDecl leaf)] fun _ => none

#compile_llbc (eff := EmptyE) (fnEnv := cs1MidBaseFnEnv) cs1SymProg (LLBCSharp.SafeFunDecl.ofDecl midDecl)

def cs1ExternFuns : List (ExternFunNested EmptyE) :=
  [catchUnwindExtern midDecl.sig (LLBCSharp.wrapFnToSemPanic midSymDecl mid) "catch_unwind"]

theorem cs1ExternFuns_wf : ∀ ef ∈ cs1ExternFuns, ef.WellFormed := by
  intro ef hef; simp only [cs1ExternFuns, List.mem_cons, List.not_mem_nil, _root_.or_false] at hef
  subst hef; exact catchUnwindExtern_wf _ "catch_unwind"

def cs1MainBaseFnEnv : LLBCSharp.FnEnv EmptyE :=
  LLBCSharp.buildFnEnv
    [("leaf", LLBCSharp.wrapFnToSemPanic leafSymDecl leaf),
     ("mid", LLBCSharp.wrapFnToSemPanic midSymDecl mid),
     ("catch_unwind", catchUnwindSem (LLBCSharp.wrapFnToSemPanic midSymDecl mid))]
    fun _ => none

#compile_llbc (eff := EmptyE) (fnEnv := cs1MainBaseFnEnv) cs1SymProg (LLBCSharp.SafeFunDecl.ofDecl mainCs1Decl)

def cs1LinkedProg : LinkedProgNested EmptyE :=
  { externFuns := cs1ExternFuns
    safeFuns := [leafDecl, midDecl, mainCs1Decl].map LLBCSharp.SafeFunDecl.ofDecl
    safeFnEnv := LLBCSharp.buildFnEnv
      [("leaf", LLBCSharp.wrapFnToSemPanic leafSymDecl leaf),
       ("mid", LLBCSharp.wrapFnToSemPanic midSymDecl mid),
       ("main_cs1", LLBCSharp.wrapFnToSem main1SymDecl main_cs1)]
      fun _ => none }

private theorem cs1LinkedProg_bc :
    ∀ fd ∈ cs1LinkedProg.safeFuns, ∃ f_sem, cs1LinkedProg.fnEnv fd.decl.name = some f_sem ∧
      BorrowChecksSafeNested cs1LinkedProg.toSymbolicProg cs1LinkedProg.fnEnv fd.toSymbolicFunDecl f_sem := by
  intro fd hfd; simp only [cs1LinkedProg, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, _root_.or_false] at hfd
  rcases hfd with rfl | rfl | rfl
  · exact ⟨_, rfl, .inl (BorrowChecksITreePanic.to_borrowChecksSem
      (BorrowChecksITreePanic.congr_fnEnv_called (fun _ hfn => by cases hfn) leaf_borrow_checks))⟩
  · exact ⟨_, rfl, .inl (BorrowChecksITreePanic.to_borrowChecksSem
      (BorrowChecksITreePanic.congr_fnEnv_called (fun _ hfn => by
        rcases List.mem_singleton.mp hfn with rfl; rfl) mid_borrow_checks))⟩
  · exact ⟨_, rfl, .inl (BorrowChecksITree.to_borrowChecksSem
      (BorrowChecksITree.congr_fnEnv_called (fun _ hfn => by
        rcases List.mem_singleton.mp hfn with rfl; rfl) main_cs1_borrow_checks))⟩

private theorem wp_main_cs1 {hlc : HasLC} {GF : BundledGFunctors} [_root_.Iris.InvGS_gen hlc GF] :
    ⊢@{IProp GF} wp (MagicSpecs.empty (hlc := hlc) (GF := GF)) ⊤ (main_cs1 ()) (fun r => iprop(⌜r = 43⌝)) := by
  unfold LeanDev.ITree.Iris.wp; dsimp only [main_cs1, mid, leaf, catchUnwindSem]; itree_steps

/-- **Case Study 1 (§6.1.1)**: Multi-frame mutable-borrow unwind (`main_cs1 → catch_unwind → mid → leaf`), returning `43`. -/
theorem cs1_multi_frame_mut_unwind_adequate :
    _root_.Iris.ProgramLogic.adequate .NotStuck (PL.Iris.Expr.call "main_cs1" [])
      (initPLProgRtState cs1LinkedProg.toPLProg) (fun v _ => v = .val [.lit (.int 43)]) := by
  refine LLBC.pl_adequate_lit_of_linkedProgNested_wp
    (GF := LLBC.Iris.LLBCS) (lp := cs1LinkedProg) (by decide) cs1ExternFuns_wf (by decide) cs1LinkedProg_bc
    (sig := mainCs1Decl.sig) (.int 43) rfl rfl rfl (f_sem := LLBCSharp.wrapFnToSem main1SymDecl main_cs1)
    rfl (fun [_] _γt => ?_)
  imodintro; iexists (fun _ => MagicSpecs.empty); isplitl []
  · ipureintro; intro ef hef
    simp only [cs1LinkedProg, cs1ExternFuns, List.mem_cons, List.not_mem_nil, _root_.or_false] at hef; subst hef
    exact catchUnwindExtern_sound_of_mem .NotStuck (fun _ => MagicSpecs.empty) cs1LinkedProg
      (cbFd := midSymDecl) _ "catch_unwind" (by decide) (by simp [cs1LinkedProg, cs1ExternFuns]) rfl rfl rfl
  · change ⊢ wp MagicSpecs.empty ⊤ (LLBCSharp.wrapFnToSem (LLBCSharp.toSymbolicFunDecl mainCs1Decl) main_cs1 []) _
    rw [wrapFnToSem_nil_int_eq (fd := mainCs1Decl) (f_lean := main_cs1) (f_main := main_cs1)]
    iapply (wp_bind_catchUnwind_lit_of_wp .int 43 MagicSpecs.empty ⊤ (main_cs1 ()) (by intro _; rfl))
    iapply wp_main_cs1

end CS1MultiFrameMutUnwind

/-! ## Section 2: `cs2_nested_mut_unwind` (§6.1.2 — Stage 1b Depth-2 Nested Mutable Borrow Unwind) -/

section CS2NestedMutUnwind

private def CS2_NWP_PP  : TypedVar := Var.of "pp" (.refMut 1 (.refMut 0 .int))
private def CS2_NWP_RET : TypedVar := Var.of "ret" .unit

/-- Stage 1b depth-2 nested mutable borrow callback `nested_write_panic<'0, '1>(pp: &'1 mut &'0 mut Int)`: `**pp = 77; panic`. -/
def nestedWritePanicDecl : LLBC.FunDecl :=
  { name := "nested_write_panic", regions := [0, 1], params := [CS2_NWP_PP.decl], locals := [],
    retVar := CS2_NWP_RET, retTy := .unit,
    body := seq [(Place.deref CS2_NWP_PP.deref).assign_to (i 77), panic] }

private def CS2_A   : TypedVar := Var.of "a" .int
private def CS2_B   : TypedVar := Var.of "b" .int
private def CS2_P   : TypedVar := Var.of "p" (.refMut 0 .int)
private def CS2_PP  : TypedVar := Var.of "pp" (.refMut 1 (.refMut 0 .int))
private def CS2_RES : TypedVar := Var.of "res" (.sum .unit .unit)
private def CS2_C   : TypedVar := Var.of "c" .bool
private def CS2_RET : TypedVar := Var.of "ret" .int

/-- Entry point `main_cs2() -> Int`: outer `'1` ends at `catch_unwind`; inner `p` mutates `*p += 3`, asserting `a == 80 ∧ b == 20`. -/
def mainCs2Decl : LLBC.FunDecl :=
  { name := "main_cs2", regions := [], params := [],
    locals := [CS2_A.decl, CS2_B.decl, CS2_P.decl, CS2_PP.decl, CS2_RES.decl, CS2_C.decl],
    retVar := CS2_RET, retTy := .int,
    body := seq [
      CS2_A.assign_to (i 10), CS2_B.assign_to (i 20),
      CS2_P.assign_to (CS2_A.borrowed Mut), CS2_PP.assign_to (CS2_P.borrowed Mut),
      call CS2_RES "catch_unwind" [CS2_PP.moved], matchon CS2_RES.toPlace panic skip,
      CS2_P.deref.assign_to (CS2_P.deref.copied.add (i 3)),
      CS2_C.assign_to (CS2_A.copied.eq (i 80)), assert_ CS2_C.copied,
      CS2_C.assign_to (CS2_B.copied.eq (i 20)), assert_ CS2_C.copied,
      CS2_RET.assign_to CS2_A.copied, ret ] }

def cs2SymProg : LLBCSharp.Prog :=
  (LLBCSharp.SafeProg.inferOfProg [nestedWritePanicDecl, mainCs2Decl]).toSymbolicProg ++
    [ExternFunNested.stubOfSig (catchUnwindSig nestedWritePanicDecl.sig "catch_unwind")]

#compile_llbc (eff := EmptyE) cs2SymProg (LLBCSharp.SafeFunDecl.ofDecl nestedWritePanicDecl)

private abbrev nwpSymDecl   := (LLBCSharp.SafeFunDecl.ofDecl nestedWritePanicDecl).toSymbolicFunDecl
private abbrev main2SymDecl := (LLBCSharp.SafeFunDecl.ofDecl mainCs2Decl).toSymbolicFunDecl

def cs2ExternFuns : List (ExternFunNested EmptyE) :=
  [catchUnwindExtern nestedWritePanicDecl.sig (LLBCSharp.wrapFnToSemPanicNested nwpSymDecl nested_write_panic) "catch_unwind"]

theorem cs2ExternFuns_wf : ∀ ef ∈ cs2ExternFuns, ef.WellFormed := by
  intro ef hef; simp only [cs2ExternFuns, List.mem_cons, List.not_mem_nil, _root_.or_false] at hef
  subst hef; exact catchUnwindExtern_wf _ "catch_unwind"

def cs2MainBaseFnEnv : LLBCSharp.FnEnv EmptyE :=
  LLBCSharp.buildFnEnv
    [("nested_write_panic", LLBCSharp.wrapFnToSemPanicNested nwpSymDecl nested_write_panic),
     ("catch_unwind", catchUnwindSem (LLBCSharp.wrapFnToSemPanicNested nwpSymDecl nested_write_panic))]
    fun _ => none

#compile_llbc (eff := EmptyE) (fnEnv := cs2MainBaseFnEnv) cs2SymProg (LLBCSharp.SafeFunDecl.ofDecl mainCs2Decl)

def cs2LinkedProg : LinkedProgNested EmptyE :=
  { externFuns := cs2ExternFuns
    safeFuns := [nestedWritePanicDecl, mainCs2Decl].map LLBCSharp.SafeFunDecl.ofDecl
    safeFnEnv := LLBCSharp.buildFnEnv
      [("nested_write_panic", LLBCSharp.wrapFnToSemPanicNested nwpSymDecl nested_write_panic),
       ("main_cs2", LLBCSharp.wrapFnToSem main2SymDecl main_cs2)]
      fun _ => none }

private theorem cs2LinkedProg_bc :
    ∀ fd ∈ cs2LinkedProg.safeFuns, ∃ f_sem, cs2LinkedProg.fnEnv fd.decl.name = some f_sem ∧
      BorrowChecksSafeNested cs2LinkedProg.toSymbolicProg cs2LinkedProg.fnEnv fd.toSymbolicFunDecl f_sem := by
  intro fd hfd; simp only [cs2LinkedProg, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, _root_.or_false] at hfd
  rcases hfd with rfl | rfl
  · exact ⟨_, rfl, .inr (.inl (BorrowChecksITreePanicNested.to_borrowChecksSemNested
      (BorrowChecksITreePanicNested.congr_fnEnv_called (fun _ hfn => by cases hfn) nested_write_panic_borrow_checks)))⟩
  · exact ⟨_, rfl, .inl (BorrowChecksITree.to_borrowChecksSem
      (BorrowChecksITree.congr_fnEnv_called (fun _ hfn => by
        rcases List.mem_singleton.mp hfn with rfl; rfl) main_cs2_borrow_checks))⟩

private theorem wp_main_cs2 {hlc : HasLC} {GF : BundledGFunctors} [_root_.Iris.InvGS_gen hlc GF] :
    ⊢@{IProp GF} wp (MagicSpecs.empty (hlc := hlc) (GF := GF)) ⊤ (main_cs2 ()) (fun r => iprop(⌜r = 80⌝)) := by
  unfold LeanDev.ITree.Iris.wp; dsimp only [main_cs2, nested_write_panic, catchUnwindSem]; itree_steps; ipureintro; rfl

/-- **Case Study 2 (§6.1.2)**: Stage 1b depth-2 nested mutable-borrow unwind (`nested_write_panic`), returning `80`. -/
theorem cs2_nested_mut_unwind_adequate :
    _root_.Iris.ProgramLogic.adequate .NotStuck (PL.Iris.Expr.call "main_cs2" [])
      (initPLProgRtState cs2LinkedProg.toPLProg) (fun v _ => v = .val [.lit (.int 80)]) := by
  refine LLBC.pl_adequate_lit_of_linkedProgNested_wp
    (GF := LLBC.Iris.LLBCS) (lp := cs2LinkedProg) (by decide) cs2ExternFuns_wf (by decide) cs2LinkedProg_bc
    (sig := mainCs2Decl.sig) (.int 80) rfl rfl rfl (f_sem := LLBCSharp.wrapFnToSem main2SymDecl main_cs2)
    rfl (fun [_] _γt => ?_)
  imodintro; iexists (fun _ => MagicSpecs.empty); isplitl []
  · ipureintro; intro ef hef
    simp only [cs2LinkedProg, cs2ExternFuns, List.mem_cons, List.not_mem_nil, _root_.or_false] at hef; subst hef
    exact catchUnwindExtern_sound_of_mem .NotStuck (fun _ => MagicSpecs.empty) cs2LinkedProg
      (cbFd := nwpSymDecl) _ "catch_unwind" (by decide) (by simp [cs2LinkedProg, cs2ExternFuns]) rfl rfl rfl
  · change ⊢ wp MagicSpecs.empty ⊤ (LLBCSharp.wrapFnToSem (LLBCSharp.toSymbolicFunDecl mainCs2Decl) main_cs2 []) _
    rw [wrapFnToSem_nil_int_eq (fd := mainCs2Decl) (f_lean := main_cs2) (f_main := main_cs2)]
    iapply (wp_bind_catchUnwind_lit_of_wp .int 80 MagicSpecs.empty ⊤ (main_cs2 ()) (by intro _; rfl))
    iapply wp_main_cs2

end CS2NestedMutUnwind

/-! ## Section 3: `cs3_dag_outlives_retarget_unwind` (§6.1.3 — Stage 2b Region-DAG Retarget Across Panic) -/

section CS3DagOutlivesRetargetUnwind

private def CS3_RIN_ENV : TypedVar := Var.of "env" (.pair (.refMut 0 .int) (.refMut 2 (.refMut 1 .int)))
private def CS3_RIN_X   : TypedVar := Var.of "x" (.refMut 0 .int)
private def CS3_RIN_PP  : TypedVar := Var.of "pp" (.refMut 2 (.refMut 1 .int))
private def CS3_RIN_RET : TypedVar := Var.of "ret" .unit

/-- Stage 2b DAG callback `rebor_into_nested<'0, '1, '2>(env: (&'0 mut Int, &'2 mut &'1 mut Int)) where '0 : '1`. -/
def reborIntoNestedDecl : LLBC.FunDecl :=
  { name := "rebor_into_nested", regions := [0, 1, 2], params := [CS3_RIN_ENV.decl],
    locals := [CS3_RIN_X.decl, CS3_RIN_PP.decl], retVar := CS3_RIN_RET, retTy := .unit, outlives := [(0, 1)],
    body := seq [
      CS3_RIN_X.assign_to (CS3_RIN_ENV.field Fst).moved, CS3_RIN_PP.assign_to (CS3_RIN_ENV.field Snd).moved,
      CS3_RIN_PP.deref.assign_to (CS3_RIN_X.deref.borrowed Mut),
      (Place.deref CS3_RIN_PP.deref).assign_to (i 99), panic ] }

private def CS3_A   : TypedVar := Var.of "a" .int
private def CS3_B   : TypedVar := Var.of "b" .int
private def CS3_R   : TypedVar := Var.of "r" (.refMut 1 .int)
private def CS3_RA  : TypedVar := Var.of "ra" (.refMut 0 .int)
private def CS3_PP  : TypedVar := Var.of "pp" (.refMut 2 (.refMut 1 .int))
private def CS3_ENV : TypedVar := Var.of "env" (.pair (.refMut 0 .int) (.refMut 2 (.refMut 1 .int)))
private def CS3_RES : TypedVar := Var.of "res" (.sum .unit .unit)
private def CS3_C   : TypedVar := Var.of "c" .bool
private def CS3_RET : TypedVar := Var.of "ret" .int

/-- Entry point `main_cs3() -> Int`: `r` starts on `b`, is retargeted to `a` across panic, asserts `a == 100 ∧ b == 20`. -/
def mainCs3Decl : LLBC.FunDecl :=
  { name := "main_cs3", regions := [], params := [],
    locals := [CS3_A.decl, CS3_B.decl, CS3_R.decl, CS3_RA.decl, CS3_PP.decl, CS3_ENV.decl, CS3_RES.decl, CS3_C.decl],
    retVar := CS3_RET, retTy := .int,
    body := seq [
      CS3_A.assign_to (i 10), CS3_B.assign_to (i 20),
      CS3_R.assign_to (CS3_B.borrowed Mut), CS3_RA.assign_to (CS3_A.borrowed Mut),
      CS3_PP.assign_to (CS3_R.borrowed Mut), CS3_ENV.assign_to (p CS3_RA.moved CS3_PP.moved),
      call CS3_RES "catch_unwind" [CS3_ENV.moved], matchon CS3_RES.toPlace panic skip,
      CS3_R.deref.assign_to (CS3_R.deref.copied.add (i 1)),
      CS3_C.assign_to (CS3_A.copied.eq (i 100)), assert_ CS3_C.copied,
      CS3_C.assign_to (CS3_B.copied.eq (i 20)), assert_ CS3_C.copied,
      CS3_RET.assign_to CS3_A.copied, ret ] }

def cs3SymProg : LLBCSharp.Prog :=
  (LLBCSharp.SafeProg.inferOfProg [reborIntoNestedDecl, mainCs3Decl]).toSymbolicProg ++
    [ExternFunNested.stubOfSig (catchUnwindSig reborIntoNestedDecl.sig "catch_unwind")]

#compile_llbc (eff := EmptyE) cs3SymProg (LLBCSharp.SafeFunDecl.ofDecl reborIntoNestedDecl)

private abbrev rinSymDecl   := (LLBCSharp.SafeFunDecl.ofDecl reborIntoNestedDecl).toSymbolicFunDecl
private abbrev main3SymDecl := (LLBCSharp.SafeFunDecl.ofDecl mainCs3Decl).toSymbolicFunDecl

def cs3ExternFuns : List (ExternFunNested EmptyE) :=
  [catchUnwindExtern reborIntoNestedDecl.sig (LLBCSharp.wrapFnToSemPanicDag rinSymDecl rebor_into_nested) "catch_unwind"]

theorem cs3ExternFuns_wfDag : ∀ ef ∈ cs3ExternFuns, ef.WellFormedDag := by
  intro ef hef; simp only [cs3ExternFuns, List.mem_cons, List.not_mem_nil, _root_.or_false] at hef
  subst hef; exact catchUnwindExtern_wfDag _ "catch_unwind"

def cs3MainBaseFnEnv : LLBCSharp.FnEnv EmptyE :=
  LLBCSharp.buildFnEnv
    [("rebor_into_nested", LLBCSharp.wrapFnToSemPanicDag rinSymDecl rebor_into_nested),
     ("catch_unwind", catchUnwindSem (LLBCSharp.wrapFnToSemPanicDag rinSymDecl rebor_into_nested))]
    fun _ => none

#compile_llbc (eff := EmptyE) (fnEnv := cs3MainBaseFnEnv) cs3SymProg (LLBCSharp.SafeFunDecl.ofDecl mainCs3Decl)

def cs3LinkedProg : LinkedProgNested EmptyE :=
  { externFuns := cs3ExternFuns
    safeFuns := [reborIntoNestedDecl, mainCs3Decl].map LLBCSharp.SafeFunDecl.ofDecl
    safeFnEnv := LLBCSharp.buildFnEnv
      [("rebor_into_nested", LLBCSharp.wrapFnToSemPanicDag rinSymDecl rebor_into_nested),
       ("main_cs3", LLBCSharp.wrapFnToSem main3SymDecl main_cs3)]
      fun _ => none }

private theorem cs3LinkedProg_bc :
    ∀ fd ∈ cs3LinkedProg.safeFuns, ∃ f_sem, cs3LinkedProg.fnEnv fd.decl.name = some f_sem ∧
      BorrowChecksSafeNested cs3LinkedProg.toSymbolicProg cs3LinkedProg.fnEnv fd.toSymbolicFunDecl f_sem := by
  intro fd hfd; simp only [cs3LinkedProg, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, _root_.or_false] at hfd
  rcases hfd with rfl | rfl
  · exact ⟨_, rfl, .inr (.inr ⟨rfl, BorrowChecksITreePanicDag.to_borrowChecksSemDag
      (BorrowChecksITreePanicDag.congr_fnEnv_called (fun _ hfn => by cases hfn) rebor_into_nested_borrow_checks)⟩)⟩
  · exact ⟨_, rfl, .inl (BorrowChecksITree.to_borrowChecksSem
      (BorrowChecksITree.congr_fnEnv_called (fun _ hfn => by
        rcases List.mem_singleton.mp hfn with rfl; rfl) main_cs3_borrow_checks))⟩

private theorem wp_main_cs3 {hlc : HasLC} {GF : BundledGFunctors} [_root_.Iris.InvGS_gen hlc GF] :
    ⊢@{IProp GF} wp (MagicSpecs.empty (hlc := hlc) (GF := GF)) ⊤ (main_cs3 ()) (fun r => iprop(⌜r = 100⌝)) := by
  unfold LeanDev.ITree.Iris.wp; dsimp only [main_cs3, rebor_into_nested, catchUnwindSem]; itree_steps; ipureintro; rfl

/-- **Case Study 3 (§6.1.3)**: Stage 2b DAG adequacy for `rebor_into_nested` (`'0 : '1`), returning `100`. -/
theorem cs3_dag_outlives_retarget_unwind_adequate :
    _root_.Iris.ProgramLogic.adequate .NotStuck (PL.Iris.Expr.call "main_cs3" [])
      (initPLProgRtState cs3LinkedProg.toPLProg) (fun v _ => v = .val [.lit (.int 100)]) := by
  refine LLBC.pl_adequate_lit_of_linkedProgDag_wp
    (GF := LLBC.Iris.LLBCS) (lp := cs3LinkedProg) (by decide) cs3ExternFuns_wfDag (by decide) cs3LinkedProg_bc
    (sig := mainCs3Decl.sig) (.int 100) rfl rfl rfl (f_sem := LLBCSharp.wrapFnToSem main3SymDecl main_cs3)
    rfl (fun [_] _γt => ?_)
  imodintro; iexists (fun _ => MagicSpecs.empty); isplitl []
  · ipureintro; intro ef hef
    simp only [cs3LinkedProg, cs3ExternFuns, List.mem_cons, List.not_mem_nil, _root_.or_false] at hef; subst hef
    exact catchUnwindExtern_sound_of_mem .NotStuck (fun _ => MagicSpecs.empty) cs3LinkedProg
      (cbFd := rinSymDecl) _ "catch_unwind" (by decide) (by simp [cs3LinkedProg, cs3ExternFuns]) rfl rfl rfl
  · change ⊢ wp MagicSpecs.empty ⊤ (LLBCSharp.wrapFnToSem (LLBCSharp.toSymbolicFunDecl mainCs3Decl) main_cs3 []) _
    rw [wrapFnToSem_nil_int_eq (fd := mainCs3Decl) (f_lean := main_cs3) (f_main := main_cs3)]
    iapply (wp_bind_catchUnwind_lit_of_wp .int 100 MagicSpecs.empty ⊤ (main_cs3 ()) (by intro _; rfl))
    iapply wp_main_cs3

end CS3DagOutlivesRetargetUnwind

/-! ## Section 4: `cs4_catch_unwind_mut_ret` (§6.1.4 — Stage 1a Regime B `Result<&'0 mut Int, ()>`) -/

section CS4CatchUnwindMutRet

private def CS4_MMR_ENV : TypedVar := Var.of "env" (.pair .bool (.refMut 0 .int))
private def CS4_MMR_C   : TypedVar := Var.of "c" .bool
private def CS4_MMR_X   : TypedVar := Var.of "x" (.refMut 0 .int)
private def CS4_MMR_RET : TypedVar := Var.of "ret" (.refMut 0 .int)

/-- Stage 1a Regime B callback `maybe_mut_ret<'0>(env: (Bool, &'0 mut Int)) -> &'0 mut Int`. -/
def maybeMutRetDecl : LLBC.FunDecl :=
  { name := "maybe_mut_ret", regions := [0], params := [CS4_MMR_ENV.decl],
    locals := [CS4_MMR_C.decl, CS4_MMR_X.decl], retVar := CS4_MMR_RET, retTy := .refMut 0 .int,
    body := seq [
      CS4_MMR_C.assign_to (CS4_MMR_ENV.field Fst).copied, CS4_MMR_X.assign_to (CS4_MMR_ENV.field Snd).moved,
      ifthen CS4_MMR_C.copied
        (seq [CS4_MMR_X.deref.assign_to (i 55), panic])
        (seq [CS4_MMR_RET.assign_to (CS4_MMR_X.deref.borrowed Mut), ret]) ] }

private def CS4_X1   : TypedVar := Var.of "x1" .int
private def CS4_R1   : TypedVar := Var.of "r1" (.refMut 0 .int)
private def CS4_ENV1 : TypedVar := Var.of "env1" (.pair .bool (.refMut 0 .int))
private def CS4_RES1 : TypedVar := Var.of "res1" (.sum (.refMut 0 .int) .unit)
private def CS4_P1   : TypedVar := Var.of "p1" (.refMut 0 .int)
private def CS4_X2   : TypedVar := Var.of "x2" .int
private def CS4_R2   : TypedVar := Var.of "r2" (.refMut 0 .int)
private def CS4_ENV2 : TypedVar := Var.of "env2" (.pair .bool (.refMut 0 .int))
private def CS4_RES2 : TypedVar := Var.of "res2" (.sum (.refMut 0 .int) .unit)
private def CS4_CHK  : TypedVar := Var.of "chk" .bool
private def CS4_RET  : TypedVar := Var.of "ret" .int

/-- Entry point `main_cs4() -> Int`: tests both `Ok(p1)` (`x1 == 17`) and `Err(())` (`x2 == 55`), returning `72`. -/
def mainCs4Decl : LLBC.FunDecl :=
  { name := "main_cs4", regions := [], params := [],
    locals := [CS4_X1.decl, CS4_R1.decl, CS4_ENV1.decl, CS4_RES1.decl, CS4_P1.decl,
               CS4_X2.decl, CS4_R2.decl, CS4_ENV2.decl, CS4_RES2.decl, CS4_CHK.decl],
    retVar := CS4_RET, retTy := .int,
    body := seq [
      CS4_X1.assign_to (i 10), CS4_R1.assign_to (CS4_X1.borrowed Mut), CS4_ENV1.assign_to (p (b false) CS4_R1.moved),
      call CS4_RES1 "catch_unwind" [CS4_ENV1.moved],
      matchon CS4_RES1.toPlace
        (seq [CS4_P1.assign_to (CS4_RES1.field Left).moved, CS4_P1.deref.assign_to (CS4_P1.deref.copied.add (i 7))])
        panic,
      CS4_CHK.assign_to (CS4_X1.copied.eq (i 17)), assert_ CS4_CHK.copied,
      CS4_X2.assign_to (i 20), CS4_R2.assign_to (CS4_X2.borrowed Mut), CS4_ENV2.assign_to (p (b true) CS4_R2.moved),
      call CS4_RES2 "catch_unwind" [CS4_ENV2.moved], matchon CS4_RES2.toPlace panic skip,
      CS4_CHK.assign_to (CS4_X2.copied.eq (i 55)), assert_ CS4_CHK.copied,
      CS4_RET.assign_to (CS4_X1.copied.add CS4_X2.copied), ret ] }

def cs4SymProg : LLBCSharp.Prog :=
  (LLBCSharp.SafeProg.inferOfProg [maybeMutRetDecl, mainCs4Decl]).toSymbolicProg ++
    [ExternFunNested.stubOfSig (catchUnwindSig maybeMutRetDecl.sig "catch_unwind")]

#compile_llbc (eff := EmptyE) cs4SymProg (LLBCSharp.SafeFunDecl.ofDecl maybeMutRetDecl)

private abbrev mmrSymDecl   := (LLBCSharp.SafeFunDecl.ofDecl maybeMutRetDecl).toSymbolicFunDecl
private abbrev main4SymDecl := (LLBCSharp.SafeFunDecl.ofDecl mainCs4Decl).toSymbolicFunDecl

def cs4ExternFuns : List (ExternFunNested EmptyE) :=
  [catchUnwindFlatRetExtern maybeMutRetDecl.sig (LLBCSharp.wrapFnToSemPanic mmrSymDecl maybe_mut_ret) "catch_unwind"]

theorem cs4ExternFuns_wf : ∀ ef ∈ cs4ExternFuns, ef.WellFormed := by
  intro ef hef; simp only [cs4ExternFuns, List.mem_cons, List.not_mem_nil, _root_.or_false] at hef
  subst hef; exact catchUnwindFlatRetExtern_wf _ "catch_unwind"

def cs4MainBaseFnEnv : LLBCSharp.FnEnv EmptyE :=
  LLBCSharp.buildFnEnv
    [("maybe_mut_ret", LLBCSharp.wrapFnToSemPanic mmrSymDecl maybe_mut_ret),
     ("catch_unwind", (catchUnwindFlatRetExtern (Eff := EmptyE) maybeMutRetDecl.sig
       (LLBCSharp.wrapFnToSemPanic mmrSymDecl maybe_mut_ret) "catch_unwind").fSem)]
    fun _ => none

#compile_llbc (eff := EmptyE) (fnEnv := cs4MainBaseFnEnv) cs4SymProg (LLBCSharp.SafeFunDecl.ofDecl mainCs4Decl)

def cs4LinkedProg : LinkedProgNested EmptyE :=
  { externFuns := cs4ExternFuns
    safeFuns := [maybeMutRetDecl, mainCs4Decl].map LLBCSharp.SafeFunDecl.ofDecl
    safeFnEnv := LLBCSharp.buildFnEnv
      [("maybe_mut_ret", LLBCSharp.wrapFnToSemPanic mmrSymDecl maybe_mut_ret),
       ("main_cs4", LLBCSharp.wrapFnToSem main4SymDecl main_cs4)]
      fun _ => none }

private theorem cs4LinkedProg_bc :
    ∀ fd ∈ cs4LinkedProg.safeFuns, ∃ f_sem, cs4LinkedProg.fnEnv fd.decl.name = some f_sem ∧
      BorrowChecksSafeNested cs4LinkedProg.toSymbolicProg cs4LinkedProg.fnEnv fd.toSymbolicFunDecl f_sem := by
  intro fd hfd; simp only [cs4LinkedProg, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, _root_.or_false] at hfd
  rcases hfd with rfl | rfl
  · exact ⟨_, rfl, .inl (BorrowChecksITreePanic.to_borrowChecksSem
      (BorrowChecksITreePanic.congr_fnEnv_called (fun _ hfn => by cases hfn) maybe_mut_ret_borrow_checks))⟩
  · exact ⟨_, rfl, .inl (BorrowChecksITree.to_borrowChecksSem
      (BorrowChecksITree.congr_fnEnv_called (fun fn hfn => by
        rw [show main4SymDecl.body.calledFuns = ["catch_unwind", "catch_unwind"] from rfl] at hfn
        simp only [List.mem_cons, List.not_mem_nil, _root_.or_false] at hfn
        rcases hfn with rfl | rfl <;> rfl) main_cs4_borrow_checks))⟩

private theorem wp_main_cs4 {hlc : HasLC} {GF : BundledGFunctors} [_root_.Iris.InvGS_gen hlc GF] :
    ⊢@{IProp GF} wp (MagicSpecs.empty (hlc := hlc) (GF := GF)) ⊤ (main_cs4 ()) (fun r => iprop(⌜r = 72⌝)) := by
  unfold LeanDev.ITree.Iris.wp
  dsimp only [main_cs4, maybe_mut_ret, catchUnwindFlatRetExtern, ExternFun.toNested,
    catchUnwindFlatRetExternFlat, catchUnwindFlatRetSem]
  itree_steps; ipureintro; rfl

/-- **Case Study 4 (§6.1.4)**: Stage 1a Regime B `catchUnwindFlatRetExtern` (`Result<&'0 mut Int, ()>`), returning `17 + 55 = 72`. -/
theorem cs4_catch_unwind_mut_ret_adequate :
    _root_.Iris.ProgramLogic.adequate .NotStuck (PL.Iris.Expr.call "main_cs4" [])
      (initPLProgRtState cs4LinkedProg.toPLProg) (fun v _ => v = .val [.lit (.int 72)]) := by
  refine LLBC.pl_adequate_lit_of_linkedProgNested_wp
    (GF := LLBC.Iris.LLBCS) (lp := cs4LinkedProg) (by decide) cs4ExternFuns_wf (by decide) cs4LinkedProg_bc
    (sig := mainCs4Decl.sig) (.int 72) rfl rfl rfl (f_sem := LLBCSharp.wrapFnToSem main4SymDecl main_cs4)
    rfl (fun [_] _γt => ?_)
  imodintro; iexists (fun _ => MagicSpecs.empty); isplitl []
  · ipureintro; intro ef hef
    simp only [cs4LinkedProg, cs4ExternFuns, List.mem_cons, List.not_mem_nil, _root_.or_false] at hef; subst hef
    exact catchUnwindFlatRetExtern_sound_of_mem .NotStuck (fun _ => MagicSpecs.empty) cs4LinkedProg
      (cbFd := mmrSymDecl) _ "catch_unwind" (by decide) (by simp [cs4LinkedProg, cs4ExternFuns]) rfl rfl rfl
  · change ⊢ wp MagicSpecs.empty ⊤ (LLBCSharp.wrapFnToSem (LLBCSharp.toSymbolicFunDecl mainCs4Decl) main_cs4 []) _
    rw [wrapFnToSem_nil_int_eq (fd := mainCs4Decl) (f_lean := main_cs4) (f_main := main_cs4)]
    iapply (wp_bind_catchUnwind_lit_of_wp .int 72 MagicSpecs.empty ⊤ (main_cs4 ()) (by intro _; rfl))
    iapply wp_main_cs4

end CS4CatchUnwindMutRet

/-! ## Section 5: `cs7_abort_bypasses_catch_unwind` (§6.1.7 — `abort` Bypasses `catch_unwind`) -/

section CS7AbortBypassesCatchUnwind

private def CS7_ACB_ENV : TypedVar := Var.of "env" .unit
private def CS7_ACB_U   : TypedVar := Var.of "u" .unit
private def CS7_ACB_RET : TypedVar := Var.of "ret" .unit

/-- Callback `abort_cb(env: ()) -> ()`: invokes `abort()` (`abortExtern`). -/
def abortCbDecl : LLBC.FunDecl :=
  { name := "abort_cb", regions := [], params := [CS7_ACB_ENV.decl], locals := [CS7_ACB_U.decl],
    retVar := CS7_ACB_RET, retTy := .unit, body := seq [call CS7_ACB_U "abort" [], CS7_ACB_RET.assign_to u, ret] }

private def CS7_RES : TypedVar := Var.of "res" (.sum .unit .unit)
private def CS7_RET : TypedVar := Var.of "ret" .int

/-- Entry point `main_cs7() -> Int`: wraps `abort_cb(())` inside `catch_unwind` (would return `999` if caught). -/
def mainCs7Decl : LLBC.FunDecl :=
  { name := "main_cs7", regions := [], params := [], locals := [CS7_RES.decl],
    retVar := CS7_RET, retTy := .int, body := seq [call CS7_RES "catch_unwind" [u], CS7_RET.assign_to (i 999), ret] }

def cs7SymProg : LLBCSharp.Prog :=
  (LLBCSharp.SafeProg.inferOfProg [abortCbDecl, mainCs7Decl]).toSymbolicProg ++
    [ExternFunNested.stubOfSig (abortSig .unit "abort"),
     ExternFunNested.stubOfSig (catchUnwindSig abortCbDecl.sig "catch_unwind")]

def cs7AbortBaseFnEnv : LLBCSharp.FnEnv EmptyE :=
  LLBCSharp.buildFnEnv [("abort", abortSem)] fun _ => none

#compile_llbc (eff := EmptyE) (fnEnv := cs7AbortBaseFnEnv) cs7SymProg (LLBCSharp.SafeFunDecl.ofDecl abortCbDecl)

private abbrev acbSymDecl   := (LLBCSharp.SafeFunDecl.ofDecl abortCbDecl).toSymbolicFunDecl
private abbrev main7SymDecl := (LLBCSharp.SafeFunDecl.ofDecl mainCs7Decl).toSymbolicFunDecl

def cs7ExternFuns : List (ExternFunNested EmptyE) :=
  [abortExtern (Eff := EmptyE) .unit "abort",
   catchUnwindExtern abortCbDecl.sig (LLBCSharp.wrapFnToSem acbSymDecl abort_cb) "catch_unwind"]

theorem cs7ExternFuns_wf : ∀ ef ∈ cs7ExternFuns, ef.WellFormed := by
  intro ef hef; simp only [cs7ExternFuns, List.mem_cons, List.not_mem_nil, _root_.or_false] at hef
  rcases hef with rfl | rfl
  · exact abortExtern_wf .unit "abort"
  · exact catchUnwindExtern_wf _ "catch_unwind"

def cs7MainBaseFnEnv : LLBCSharp.FnEnv EmptyE :=
  LLBCSharp.buildFnEnv
    [("abort", abortSem), ("abort_cb", LLBCSharp.wrapFnToSem acbSymDecl abort_cb),
     ("catch_unwind", catchUnwindSem (LLBCSharp.wrapFnToSem acbSymDecl abort_cb))]
    fun _ => none

#compile_llbc (eff := EmptyE) (fnEnv := cs7MainBaseFnEnv) cs7SymProg (LLBCSharp.SafeFunDecl.ofDecl mainCs7Decl)

def cs7LinkedProg : LinkedProgNested EmptyE :=
  { externFuns := cs7ExternFuns
    safeFuns := [abortCbDecl, mainCs7Decl].map LLBCSharp.SafeFunDecl.ofDecl
    safeFnEnv := LLBCSharp.buildFnEnv
      [("abort_cb", LLBCSharp.wrapFnToSem acbSymDecl abort_cb),
       ("main_cs7", LLBCSharp.wrapFnToSem main7SymDecl main_cs7)]
      fun _ => none }

private theorem cs7LinkedProg_bc :
    ∀ fd ∈ cs7LinkedProg.safeFuns, ∃ f_sem, cs7LinkedProg.fnEnv fd.decl.name = some f_sem ∧
      BorrowChecksSafeNested cs7LinkedProg.toSymbolicProg cs7LinkedProg.fnEnv fd.toSymbolicFunDecl f_sem := by
  intro fd hfd; simp only [cs7LinkedProg, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, _root_.or_false] at hfd
  rcases hfd with rfl | rfl
  · exact ⟨_, rfl, .inl (BorrowChecksITree.to_borrowChecksSem
      (BorrowChecksITree.congr_fnEnv_called (fun _ hfn => by
        rcases List.mem_singleton.mp hfn with rfl; rfl) abort_cb_borrow_checks))⟩
  · exact ⟨_, rfl, .inl (BorrowChecksITree.to_borrowChecksSem
      (BorrowChecksITree.congr_fnEnv_called (fun _ hfn => by
        rcases List.mem_singleton.mp hfn with rfl; rfl) main_cs7_borrow_checks))⟩

theorem cs7_main_isSome : (cs7LinkedProg.fnEnv "main_cs7").isSome = Bool.true := rfl

private theorem cs7_main_tree_eq :
    (cs7LinkedProg.fnEnv "main_cs7").get cs7_main_isSome [] = ITree.later (ITree.later ITree.abort) := by
  have hfn : (cs7LinkedProg.fnEnv "main_cs7").get cs7_main_isSome =
      LLBCSharp.wrapFnToSem (LLBCSharp.toSymbolicFunDecl mainCs7Decl) main_cs7 := rfl
  rw [hfn, wrapFnToSem_nil_int_eq (fd := mainCs7Decl) (f_lean := main_cs7) (f_main := main_cs7)]
  have hm : main_cs7 () = ITree.later (ITree.later ITree.abort) := rfl
  rw [hm]; simp only [ITree.catchUnwind_later, ITree.catchUnwind_abort, ITree.bind_later, ITree.bind_abort]

private theorem wpWithAbort_main_cs7 {hlc : HasLC} {GF : BundledGFunctors} [_root_.Iris.InvGS_gen hlc GF] :
    ⊢@{IProp GF} LeanDev.ITree.Iris.wpWithAbort
      (MagicSpecs.empty (hlc := hlc) (GF := GF)) ⊤ iprop(False) iprop(True)
      ((cs7LinkedProg.fnEnv "main_cs7").get cs7_main_isSome []) (fun _ => iprop(False)) := by
  rw [cs7_main_tree_eq]; itree_steps

/-- **Case Study 7 — Positive (§6.1.7)**: `abort()` inside `catch_unwind` terminates at `v = .eff .abort`. -/
theorem cs7_abort_bypasses_catch_unwind_adequate :
    _root_.Iris.ProgramLogic.adequate .NotStuck (PL.Iris.Expr.call "main_cs7" [])
      (initPLProgRtState cs7LinkedProg.toPLProg) (fun v _ => v = .eff .abort) := by
  refine LLBC.pl_adequate_abort_of_linkedProgNested_wp
    (GF := LLBC.Iris.LLBCS) (lp := cs7LinkedProg) (by decide) cs7ExternFuns_wf (by decide) cs7LinkedProg_bc
    (sig := mainCs7Decl.sig) rfl rfl rfl (f_sem := LLBCSharp.wrapFnToSem main7SymDecl main_cs7)
    rfl (fun [_] _γt => ?_)
  imodintro; iexists (fun _ => MagicSpecs.empty); isplitl []
  · ipureintro; intro ef hef
    simp only [cs7LinkedProg, cs7ExternFuns, List.mem_cons, List.not_mem_nil, _root_.or_false] at hef
    rcases hef with rfl | rfl
    · exact abortExtern_sound_of_mem .NotStuck (fun _ => MagicSpecs.empty) cs7LinkedProg
        .unit "abort" (by decide) (by simp [cs7LinkedProg, cs7ExternFuns])
    · exact catchUnwindExtern_sound_of_mem .NotStuck (fun _ => MagicSpecs.empty) cs7LinkedProg
        (cbFd := acbSymDecl) _ "catch_unwind" (by decide) (by simp [cs7LinkedProg, cs7ExternFuns]) rfl rfl rfl
  · change ⊢ LeanDev.ITree.Iris.wpWithAbort MagicSpecs.empty ⊤ iprop(False) iprop(True)
        ((cs7LinkedProg.fnEnv "main_cs7").get cs7_main_isSome []) (fun _ => iprop(False))
    iapply wpWithAbort_main_cs7

/-- Exact `ITree.Iris.wp` (`Φ_abort = False`) reduction for `main_cs7`. -/
theorem cs7_wp_no_abort_eq {hlc : HasLC} {GF : BundledGFunctors} [_root_.Iris.InvGS_gen hlc GF]
    (Φ : LLBCSharp.FnOutcome EmptyE → IProp GF) :
    LeanDev.ITree.Iris.wp (MagicSpecs.empty (hlc := hlc) (GF := GF)) ⊤
      ((cs7LinkedProg.fnEnv "main_cs7").get cs7_main_isSome []) Φ =
      iprop(|={⊤}=> ▷ |={⊤}=> ▷ |={⊤}=> False) := by
  rw [cs7_main_tree_eq]
  change LeanDev.ITree.Iris.wpWithFail MagicSpecs.empty ⊤ .none (ITree.later (ITree.later ITree.abort)) Φ = _
  rw [wpWithFail_later, wpWithFail_later, wpWithFail_abort]; rfl

/-- Spending `£ 2` collapses `wp` of `main_cs7` (`Φ_abort = False`) to `|={⊤}=> False`. -/
theorem cs7_wp_no_abort_fupd_false {GF : BundledGFunctors} [_root_.Iris.InvGS_gen .hasLC GF]
    (Φ : LLBCSharp.FnOutcome EmptyE → IProp GF) :
    £ 2 ∗ LeanDev.ITree.Iris.wp (MagicSpecs.empty (hlc := .hasLC) (GF := GF)) ⊤
      ((cs7LinkedProg.fnEnv "main_cs7").get cs7_main_isSome []) Φ ⊢ iprop(|={⊤}=> False) := by
  rw [cs7_wp_no_abort_eq Φ, show (2 : Nat) = 1 + 1 from rfl]
  iintro ⟨Hlc, Hwp⟩; icases lc_split.mp $$ Hlc with ⟨Hlc1, Hlc2⟩
  imod Hwp; ihave H1 := BIFUpdLaterCredits.lc_fupd_elim_later $$ Hlc1 Hwp; imod H1 with Hwp
  imod Hwp; ihave H2 := BIFUpdLaterCredits.lc_fupd_elim_later $$ Hlc2 Hwp; imod H2 with Hwp
  iexact Hwp

/-- **Case Study 7 — Negative (§6.1.7)**: Under `Φ_abort = False`, no closed `wp` proof exists for `main_cs7`. -/
theorem cs7_wp_no_abort_false {GF : BundledGFunctors} [_root_.Iris.InvGpreS GF] :
    ¬ (∀ [_inst : _root_.Iris.InvGS_gen .hasLC GF],
        ⊢@{IProp GF} LeanDev.ITree.Iris.wp (MagicSpecs.empty (hlc := .hasLC) (GF := GF)) ⊤
          ((cs7LinkedProg.fnEnv "main_cs7").get cs7_main_isSome []) (fun _ => iprop(True))) := by
  intro h
  have hpure : ⊢@{IProp GF} iprop(⌜False⌝) := by
    refine _root_.Iris.fupd_soundness .hasLC (GF := GF) 2 (E1 := ⊤) (E2 := ⊤) (P := iprop(⌜False⌝)) (fun inst => ?_)
    letI := inst; iintro Hlc; ihave Hwp := @h inst
    ihave Hfalse := cs7_wp_no_abort_fupd_false (GF := GF) (fun _ => iprop(True)) $$ [Hlc Hwp]
    · iframe Hlc Hwp
    imod Hfalse; iexfalso; iexact Hfalse
  exact UPred.pure_soundness hpure

end CS7AbortBypassesCatchUnwind


/-! ## Section 6: Summary Runner -/

/-- Summary banner for all Wave W6b core `panic` / `catch_unwind` & `abort` case studies. -/
def runCoreInfo : String :=
  "PanicUnwindCore: cs1_multi_frame_mut_unwind (43), cs2_nested_mut_unwind (80), " ++
  "cs3_dag_outlives_retarget_unwind (100), cs4_catch_unwind_mut_ret (72), and " ++
  "cs7_abort_bypasses_catch_unwind (.eff .abort + negative wp) verified!"

/-- IO runner printing the verified Wave W6b core case studies cleanly. -/
def runPanicUnwindCore : IO Unit :=
  IO.println runCoreInfo

end LeanDev.LLBC.PanicUnwind
