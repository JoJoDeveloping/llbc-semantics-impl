import LeanDev.Examples.NestedMutSwap
import LeanDev.AdequacyNested
import LeanDev.LinkedProgNested
import LeanDev.Examples.Lib.BoxLeakMutNested

/-!
# End-to-End Stage 1b + Stage 2a `PL.Iris` `.NotStuck` Adequacy for `NestedMutSwap`

Links and proves unconditional end-to-end `PL.Iris` `.NotStuck` adequacy for all 10 compiled
entry points in `LeanDev/Examples/NestedMutSwap.lean`, directly on
`initPLProgRtState (PL.compileProg NestedMutSwap.*Prog)` for all 8 pure-safe entry points
via `AdequacyNested`:
1. `main_swap_inner` (`11`)
2. `main_rebor_pair_set` (`120`)
3. `main_rebor_pair_swap` (`32`)
4. `main_join_nested_mut c` (`20`, for all `c : Bool`)
5. `main_get_unchanged` (`20`) and `main_get_replaced` (`12`)
6. `main_leak` (`11`) and `main_leak_direct` (`10`) linked via `LinkedProgNested SpecE` against
   the real low-level `PL` external `boxLeakMutExternNested` and `boxLeakMutExternNested_sound`
7. `main_id_nested` (`40`)
8. `main_rebor_pair_swap_tuple` (`32`).
-/

namespace LeanDev.LLBC.NestedMutSwap.Adequacy

open LeanDev
open LeanDev.ITree
open LeanDev.ITree.Iris
open LeanDev.LLBC
open LeanDev.LLBC.NestedMutSwap
open LeanDev.LLBCSharp
open LeanDev.LLBCSharp.IrisWP
open _root_.Iris _root_.Iris.BI _root_.Iris.ProofMode

/-! ## 1. `swap_inner` + `main_swap_inner` (`11`) -/

/-- Unconditional Stage 1b end-to-end `PL.Iris` `.NotStuck` adequacy for `main_swap_inner` (`11`). -/
theorem main_swap_inner_adequate :
    _root_.Iris.ProgramLogic.adequate .NotStuck
      (PL.Iris.Expr.call mainSwapInnerDecl.name [])
      (initPLProgRtState (PL.compileProg swapInnerProg))
      (fun v _ => v = .val [.lit (.int 11)]) :=
  pl_adequate_int_of_llbc_nested_itree_wp (fd := mainSwapInnerDecl) 11 main_swap_inner
    swapInnerProg_borrow_checks (by simp [swapInnerProg])
    swapInnerProg_fnEnv_main_swap_inner rfl
    (fun [_] => wp_main_swap_inner)

/-! ## 2. `rebor_pair_set` + `main_rebor_pair_set` (`120`) -/

/-- Unconditional Stage 1b end-to-end `PL.Iris` `.NotStuck` adequacy for `main_rebor_pair_set` (`120`). -/
theorem main_rebor_pair_set_adequate :
    _root_.Iris.ProgramLogic.adequate .NotStuck
      (PL.Iris.Expr.call mainReborPairSetDecl.name [])
      (initPLProgRtState (PL.compileProg reborPairSetProg))
      (fun v _ => v = .val [.lit (.int 120)]) :=
  pl_adequate_int_of_llbc_nested_itree_wp (fd := mainReborPairSetDecl) 120 main_rebor_pair_set
    reborPairSetProg_borrow_checks (by simp [reborPairSetProg])
    reborPairSetProg_fnEnv_main_rebor_pair_set rfl
    (fun [_] => wp_main_rebor_pair_set)

/-! ## 3. `rebor_pair_swap` + `main_rebor_pair_swap` (`32`) -/

/-- Unconditional Stage 2a end-to-end `PL.Iris` `.NotStuck` adequacy for `main_rebor_pair_swap` (`32`). -/
theorem main_rebor_pair_swap_adequate :
    _root_.Iris.ProgramLogic.adequate .NotStuck
      (PL.Iris.Expr.call mainReborPairSwapDecl.name [])
      (initPLProgRtState (PL.compileProg reborPairSwapProg))
      (fun v _ => v = .val [.lit (.int 32)]) :=
  pl_adequate_int_of_llbc_nested_itree_wp (fd := mainReborPairSwapDecl) 32 main_rebor_pair_swap
    reborPairSwapProg_borrow_checks (by simp [reborPairSwapProg])
    reborPairSwapProg_fnEnv_main_rebor_pair_swap rfl
    (fun [_] => wp_main_rebor_pair_swap)

/-! ## 4. `join_nested_mut_deref` + `join_nested_mut_replace` + `main_join_nested_mut` (`20`) -/

/-- Unconditional Stage 1a flat end-to-end `PL.Iris` `.NotStuck` adequacy for
    `main_join_nested_mut c` (`20`). -/
theorem main_join_nested_mut_adequate (c : Bool) :
    _root_.Iris.ProgramLogic.adequate .NotStuck
      (PL.Iris.Expr.call mainJoinNestedMutDecl.name [PL.Iris.Expr.val (.val [PL.Cell.lit (PL.compileLit (.bool c))])])
      (initPLProgRtState (PL.compileProg joinNestedMutProg))
      (fun v _ => v = .val [.lit (.int 20)]) :=
  pl_adequate_int_boolArg_of_llbc_flat_itree_wp (fd := mainJoinNestedMutDecl) c 20 main_join_nested_mut
    joinNestedMutProg_borrow_checks (by simp [joinNestedMutProg])
    joinNestedMutProg_fnEnv_main_join_nested_mut
    (by cases c <;> rfl)
    (fun [_] => wp_main_join_nested_mut c)

/-! ## 5. `get` + `main_get_unchanged` (`20`) & `main_get_replaced` (`12`) -/

/-- Unconditional Stage 2a end-to-end `PL.Iris` `.NotStuck` adequacy for `main_get_unchanged` (`20`). -/
theorem main_get_unchanged_adequate :
    _root_.Iris.ProgramLogic.adequate .NotStuck
      (PL.Iris.Expr.call mainGetUnchangedDecl.name [])
      (initPLProgRtState (PL.compileProg getProg))
      (fun v _ => v = .val [.lit (.int 20)]) :=
  pl_adequate_int_of_llbc_nested_itree_wp (fd := mainGetUnchangedDecl) 20 main_get_unchanged
    getProg_borrow_checks (by simp [getProg])
    getProg_fnEnv_main_get_unchanged rfl
    (fun [_] => wp_main_get_unchanged)

/-- Unconditional Stage 2a end-to-end `PL.Iris` `.NotStuck` adequacy for `main_get_replaced` (`12`). -/
theorem main_get_replaced_adequate :
    _root_.Iris.ProgramLogic.adequate .NotStuck
      (PL.Iris.Expr.call mainGetReplacedDecl.name [])
      (initPLProgRtState (PL.compileProg getProg))
      (fun v _ => v = .val [.lit (.int 12)]) :=
  pl_adequate_int_of_llbc_nested_itree_wp (fd := mainGetReplacedDecl) 12 main_get_replaced
    getProg_borrow_checks (by simp [getProg])
    getProg_fnEnv_main_get_replaced rfl
    (fun [_] => wp_main_get_replaced)

/-! ## 6. `box_leak_mut` Linked Adequacy (`main_leak` = `11`, `main_leak_direct` = `10`) -/

/-- Combined Stage 1b `LinkedProgNested SpecE` linking `main_leak` and `main_leak_direct`
    against the verified `PL` external `boxLeakMutExternNested SpecE`. -/
def boxLeakLinkedProg : LinkedProgNested SpecE :=
  { externFuns := [boxLeakMutExternNested SpecE]
    safeFuns := [LLBCSharp.SafeFunDecl.ofDecl mainLeakDecl, LLBCSharp.SafeFunDecl.ofDecl mainLeakDirectDecl]
    safeFnEnv := buildFnEnv
      [ ("main_leak", wrapFnToSem (toSymbolicFunDecl mainLeakDecl) main_leak)
      , ("main_leak_direct", wrapFnToSem (toSymbolicFunDecl mainLeakDirectDecl) main_leak_direct) ]
      (fun _ => none) }

theorem boxLeakLinkedProg_wellFormed : boxLeakLinkedProg.WellFormed := by
  refine ⟨by decide, fun ef hef => ?_, by decide⟩
  simp only [boxLeakLinkedProg, List.mem_singleton] at hef
  subst hef
  exact boxLeakMutExternNested_wellFormed

private theorem boxLeakLinkedProg_borrow_checks :
    ∀ fd ∈ boxLeakLinkedProg.safeFuns, ∃ f_sem, boxLeakLinkedProg.fnEnv fd.decl.name = some f_sem ∧
      BorrowChecksSafeNested boxLeakLinkedProg.toSymbolicProg boxLeakLinkedProg.fnEnv
        fd.toSymbolicFunDecl f_sem := by
  intro fd hfd
  have hsym : boxLeakLinkedProg.toSymbolicProg = leakSymProg := rfl
  have hcf1 : ∀ fn ∈ (toSymbolicFunDecl mainLeakDecl).body.calledFuns, fn = "box_leak_mut" := by decide
  have hcf2 : ∀ fn ∈ (toSymbolicFunDecl mainLeakDirectDecl).body.calledFuns, fn = "box_leak_mut" := by decide
  have hcall1 : ∀ fn ∈ (toSymbolicFunDecl mainLeakDecl).body.calledFuns,
      boxLeakLinkedProg.fnEnv fn = boxLeakExternEnv fn := fun fn h => by rw [hcf1 fn h]; rfl
  have hcall2 : ∀ fn ∈ (toSymbolicFunDecl mainLeakDirectDecl).body.calledFuns,
      boxLeakLinkedProg.fnEnv fn = boxLeakExternEnv fn := fun fn h => by rw [hcf2 fn h]; rfl
  rcases List.mem_cons.mp hfd with rfl | hfd2
  · refine ⟨wrapFnToSem (toSymbolicFunDecl mainLeakDecl) main_leak, rfl, .inl ?_⟩
    rw [hsym]
    exact main_leak_borrow_checks.congr_fnEnv_called hcall1
  · have hfd_eq : fd = LLBCSharp.SafeFunDecl.ofDecl mainLeakDirectDecl := by simpa using hfd2
    subst hfd_eq
    refine ⟨wrapFnToSem (toSymbolicFunDecl mainLeakDirectDecl) main_leak_direct, rfl, .inl ?_⟩
    rw [hsym]
    exact main_leak_direct_borrow_checks.congr_fnEnv_called hcall2

private theorem boxLeakLinkedProg_safeFnBodySound :
    ∀ [LLBC.Iris.LLBCBaseGS .hasLC LLBC.Iris.LLBCS],
      SafeFnBodySoundNestedProp .NotStuck LLBC.Iris.LLBCS boxLeakLinkedProg
        (fun _ => MagicSpecs.empty (hlc := .hasLC) (GF := LLBC.Iris.LLBCS)) := by
  intro _inst
  refine safeFnBodySoundNestedProp_of_stage1b _
    boxLeakLinkedProg_wellFormed.2.1
    (by decide)
    boxLeakLinkedProg_borrow_checks

/-- Unconditional Stage 1b end-to-end `PL.Iris` `.NotStuck` adequacy for `main_leak` (`11`). -/
theorem main_leak_adequate :
    _root_.Iris.ProgramLogic.adequate .NotStuck
      (PL.Iris.Expr.call mainLeakDecl.name [])
      (initPLProgRtState boxLeakLinkedProg.toPLProg)
      (fun v _ => v = .val [.lit (.int 11)]) :=
  pl_adequate_int_of_linkedProgNested_itree_wp
    boxLeakLinkedProg_wellFormed.1 boxLeakLinkedProg_wellFormed.2.1
    boxLeakLinkedProg_borrow_checks
    (fun _ => MagicSpecs.empty (hlc := .hasLC) (GF := LLBC.Iris.LLBCS))
    boxLeakLinkedProg_safeFnBodySound
    (fun ef hef => by
      simp only [boxLeakLinkedProg, List.mem_singleton] at hef
      subst hef
      exact boxLeakMutExternNested_sound _ boxLeakLinkedProg rfl)
    11 (sig := mainLeakDecl.sig) (by decide) rfl rfl main_leak
    (by rfl) rfl
    (fun [inst : LLBC.Iris.LLBCBaseGS .hasLC LLBC.Iris.LLBCS] _ =>
      letI : HasMagicSpecs LLBC.Iris.LLBCS SpecE :=
        { mspecs := MagicSpecs.empty (hlc := .hasLC) (GF := LLBC.Iris.LLBCS) }
      wp_main_leak)

/-- Unconditional Stage 1b end-to-end `PL.Iris` `.NotStuck` adequacy for `main_leak_direct` (`10`). -/
theorem main_leak_direct_adequate :
    _root_.Iris.ProgramLogic.adequate .NotStuck
      (PL.Iris.Expr.call mainLeakDirectDecl.name [])
      (initPLProgRtState boxLeakLinkedProg.toPLProg)
      (fun v _ => v = .val [.lit (.int 10)]) :=
  pl_adequate_int_of_linkedProgNested_itree_wp
    boxLeakLinkedProg_wellFormed.1 boxLeakLinkedProg_wellFormed.2.1
    boxLeakLinkedProg_borrow_checks
    (fun _ => MagicSpecs.empty (hlc := .hasLC) (GF := LLBC.Iris.LLBCS))
    boxLeakLinkedProg_safeFnBodySound
    (fun ef hef => by
      simp only [boxLeakLinkedProg, List.mem_singleton] at hef
      subst hef
      exact boxLeakMutExternNested_sound _ boxLeakLinkedProg rfl)
    10 (sig := mainLeakDirectDecl.sig) (by decide) rfl rfl main_leak_direct
    (by rfl) rfl
    (fun [inst : LLBC.Iris.LLBCBaseGS .hasLC LLBC.Iris.LLBCS] _ =>
      letI : HasMagicSpecs LLBC.Iris.LLBCS SpecE :=
        { mspecs := MagicSpecs.empty (hlc := .hasLC) (GF := LLBC.Iris.LLBCS) }
      wp_main_leak_direct)

/-! ## 7. `id_nested` + `main_id_nested` (`40`) -/

/-- Unconditional Stage 1b end-to-end `PL.Iris` `.NotStuck` adequacy for `main_id_nested` (`40`). -/
theorem main_id_nested_adequate :
    _root_.Iris.ProgramLogic.adequate .NotStuck
      (PL.Iris.Expr.call mainIdNestedDecl.name [])
      (initPLProgRtState (PL.compileProg idNestedProg))
      (fun v _ => v = .val [.lit (.int 40)]) :=
  pl_adequate_int_of_llbc_nested_itree_wp (fd := mainIdNestedDecl) 40 main_id_nested
    idNestedProg_borrow_checks (by simp [idNestedProg])
    idNestedProg_fnEnv_main_id_nested rfl
    (fun [_] => wp_main_id_nested)

/-! ## 8. `rebor_pair_swap_tuple` + `main_rebor_pair_swap_tuple` (`32`) -/

/-- Unconditional Stage 1b end-to-end `PL.Iris` `.NotStuck` adequacy for `main_rebor_pair_swap_tuple` (`32`). -/
theorem main_rebor_pair_swap_tuple_adequate :
    _root_.Iris.ProgramLogic.adequate .NotStuck
      (PL.Iris.Expr.call mainReborPairSwapTupleDecl.name [])
      (initPLProgRtState (PL.compileProg reborPairSwapTupleProg))
      (fun v _ => v = .val [.lit (.int 32)]) :=
  pl_adequate_int_of_llbc_nested_itree_wp (fd := mainReborPairSwapTupleDecl) 32 main_rebor_pair_swap_tuple
    reborPairSwapTupleProg_borrow_checks (by simp [reborPairSwapTupleProg])
    reborPairSwapTupleProg_fnEnv_main_rebor_pair_swap_tuple rfl
    (fun [_] => wp_main_rebor_pair_swap_tuple)

end LeanDev.LLBC.NestedMutSwap.Adequacy
