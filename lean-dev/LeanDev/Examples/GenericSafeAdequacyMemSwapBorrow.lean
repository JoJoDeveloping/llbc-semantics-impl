import LeanDev.Examples.GenericSafeCallersMemSwapBorrow
import LeanDev.LinkedProgNestedAdequacy

/-!
# Closed End-to-End `PL.Iris` Adequacy for `core::mem::swap<&'2 mut Int>` (`Examples/GenericSafeAdequacyMemSwapBorrow.lean`)

Stage 3b-2 end-to-end closed, unconditional `_root_.Iris.ProgramLogic.adequate .NotStuck`
theorem (`mem_swap_mut_int_adequate`) for `main_mem_swap_mut_int` linked against the
borrow-bearing external `core::mem::swap<&'2 mut Int>` (`memSwapMutIntExtern`), returning
`.val [.lit (.int 57)]` via `pl_adequate_lit_of_linkedProgDag_wp` and
`ExternFunNested.WellFormedDag`.
-/

namespace LeanDev.LLBC.GenericSafeMemSwapBorrow

open LeanDev
open LeanDev.ITree LeanDev.ITree.Iris
open LeanDev.LLBC
open LeanDev.LLBCSharp
open _root_.Iris _root_.Iris.BI _root_.Iris.ProofMode

private theorem borrowChecksSafeNested_congr_fnEnv {E : Effect}
    {prog : LLBCSharp.Prog} {fnEnv₀ fnEnv₁ : FnEnv E} {fd : LLBCSharp.FunDecl}
    {fSem : FnSem E}
    (h : ∀ fn ∈ fd.body.calledFuns, fnEnv₁ fn = fnEnv₀ fn)
    (hbc : BorrowChecksSafeNested prog fnEnv₀ fd fSem) :
    BorrowChecksSafeNested prog fnEnv₁ fd fSem := by
  have h' : ∀ fn, fd.body.callsFun? fn = true → fnEnv₁ fn = fnEnv₀ fn :=
    fun fn hc => h fn (fd.body.callsFun?_mem_calledFuns fn hc)
  rcases hbc with hflat | hnest | ⟨hnot1b, hdag⟩
  · exact .inl (BorrowChecksSem.congr_fnEnv h' hflat)
  · exact .inr (.inl (BorrowChecksSemNested.congr_fnEnv h' hnest))
  · exact .inr (.inr ⟨hnot1b, BorrowChecksSemDag.congr_fnEnv h' hdag⟩)

private def memSwapMutIntBaseEnv : FnEnv EmptyE := fun name =>
  if name == "mem_swap" then some (memSwapMutIntExtern (Eff := EmptyE)).fSem else none

/-- Linked program pairing `main_mem_swap_mut_int` with borrow-bearing `mem_swap<&'2 mut Int>`. -/
def mainMemSwapMutIntLinkedProg : LinkedProgNested EmptyE :=
  { externFuns := memSwapMutIntExterns
    safeFuns := [SafeFunDecl.ofDecl mainMemSwapMutIntDecl]
    safeFnEnv := fun nm =>
      if nm == "main_mem_swap_mut_int" then some (mainMemSwapMutIntSem memSwapMutIntBaseEnv)
      else none }

/-- Closed, unconditional end-to-end Iris `.NotStuck` adequacy theorem for
    `main_mem_swap_mut_int` exercising `core::mem::swap<&'2 mut Int>`, returning `57`. -/
theorem mem_swap_mut_int_adequate :
    _root_.Iris.ProgramLogic.adequate .NotStuck
      (PL.Iris.Expr.call "main_mem_swap_mut_int" [])
      (initPLProgRtState mainMemSwapMutIntLinkedProg.toPLProg)
      (fun v _ => v = .val [.lit (.int 57)]) := by
  have hnodup : (mainMemSwapMutIntLinkedProg.allSigs.map (·.name)).Nodup := by
    simp [mainMemSwapMutIntLinkedProg, LinkedProgNested.allSigs, LLBC.FunDecl.sig,
      mainMemSwapMutIntDecl, memSwapMutIntExterns, memSwapMutIntExtern,
      MemSwapLib.memSwapBorrowExternOf, MemSwapLib.memSwapBorrowSigOf]
  have hext_wf : ∀ ef ∈ mainMemSwapMutIntLinkedProg.externFuns, ef.WellFormedDag := by
    intro ef hef
    simp only [mainMemSwapMutIntLinkedProg, memSwapMutIntExterns, List.mem_singleton] at hef
    subst hef
    exact memSwapMutIntExtern_wellFormedDag
  have hsafe_wf : ∀ fd ∈ mainMemSwapMutIntLinkedProg.safeFuns,
      funDeclDagSigWF fd.toSymbolicFunDecl = Bool.true := by
    intro fd hfd
    simp only [mainMemSwapMutIntLinkedProg, List.mem_singleton] at hfd
    subst hfd
    exact funDeclDagSigWF_of_nestedSigWF mainMemSwapMutIntDecl_wf
  have hbc : ∀ fd ∈ mainMemSwapMutIntLinkedProg.safeFuns,
      ∃ f_sem, mainMemSwapMutIntLinkedProg.fnEnv fd.decl.name = some f_sem ∧
        BorrowChecksSafeNested mainMemSwapMutIntLinkedProg.toSymbolicProg
          mainMemSwapMutIntLinkedProg.fnEnv fd.toSymbolicFunDecl f_sem := by
    intro fd hfd
    simp only [mainMemSwapMutIntLinkedProg, List.mem_singleton] at hfd
    subst hfd
    refine ⟨mainMemSwapMutIntSem memSwapMutIntBaseEnv, ?_, ?_⟩
    · rfl
    · have hprog : mainMemSwapMutIntLinkedProg.toSymbolicProg = mainMemSwapMutIntProg := rfl
      rw [hprog]
      refine borrowChecksSafeNested_congr_fnEnv (fun fn hfn => ?_)
        (mainMemSwapMutInt_borrowChecksSafeNested memSwapMutIntBaseEnv)
      have hcf : (SafeFunDecl.ofDecl mainMemSwapMutIntDecl).toSymbolicFunDecl.body.calledFuns =
          ["mem_swap"] := rfl
      rw [hcf] at hfn
      simp only [List.mem_singleton] at hfn
      subst hfn
      rfl
  refine pl_adequate_lit_of_linkedProgDag_wp (GF := LLBC.Iris.LLBCS)
    (lp := mainMemSwapMutIntLinkedProg) hnodup hext_wf hsafe_wf hbc (.int 57)
    (sig := mainMemSwapMutIntDecl.sig) rfl rfl rfl
    (f_sem := mainMemSwapMutIntSem memSwapMutIntBaseEnv) rfl (fun [_] _ => ?_) rfl
  imodintro
  iexists (fun _ => MagicSpecs.empty)
  isplitl []
  · ipureintro
    intro ef hef
    simp only [mainMemSwapMutIntLinkedProg, memSwapMutIntExterns, List.mem_singleton] at hef
    subst hef
    exact memSwapMutIntExtern_sound (fun _ => MagicSpecs.empty) rfl
  · iapply (wpWith_wand (MSpecs := MagicSpecs.empty) (M := ⊤) (Φ_panic := iprop(False))
      (Φ₁ := fun r => iprop(⌜r = (.lit (.int 57), [])⌝)))
    · iintro %r %hr
      ipureintro
      exact congrArg Prod.fst hr
    · exact mainMemSwapMutInt_wp_spec

end LeanDev.LLBC.GenericSafeMemSwapBorrow
