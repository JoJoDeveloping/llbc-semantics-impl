import LeanDev.Examples.Lib.MemSwapShrBorrow
import LeanDev.Examples.NormITreeLhs
import LeanDev.Examples.Utils.Ergonomics
import LeanDev.Elab.CompileLLBC
import LeanDev.LinkedProgNestedAdequacy

/-!
# Closed End-to-End `PL.Iris` Adequacy for `core::mem::swap<&'2 Int>` (`Examples/GenericSafeAdequacyMemSwapShr.lean`)

Stage 3b-2 end-to-end closed, unconditional `_root_.Iris.ProgramLogic.adequate .NotStuck`
theorem (`mem_swap_shr_int_adequate`) for `main_mem_swap_shr_int` linked against the
shared-borrow-bearing external `core::mem::swap<&'2 Int>` (`memSwapShrIntExtern`),
returning `.val [.lit (.int 57)]` via `pl_adequate_lit_of_linkedProgDag_wp` and
`ExternFunNested.WellFormedDag`.
-/

namespace LeanDev.LLBC.GenericSafeMemSwapShr

open LeanDev
open LeanDev.ITree LeanDev.ITree.Iris
open LeanDev.LLBC
open LeanDev.LLBCSharp
open LeanDev.LLBC.Ergonomics
open LeanDev.LLBC.MemSwapLib
open LeanDev.LLBC.NormITreeLhs
open _root_.Iris _root_.Iris.BI _root_.Iris.ProofMode

/-! ## 1. External Packager (`core::mem::swap<&'2 Int>`) -/

def memSwapShrIntExtern {Eff : Effect} : ExternFunNested Eff :=
  memSwapBorrowExternOf (Eff := Eff) (.ref 2 .int) "mem_swap"

def memSwapShrIntExterns {Eff : Effect} : List (ExternFunNested Eff) :=
  [memSwapShrIntExtern]

theorem memSwapShrIntExtern_wellFormedDag {Eff : Effect} :
    (memSwapShrIntExtern (Eff := Eff)).WellFormedDag :=
  memSwapBorrowExternOf_wellFormedDag_refInt 2 (by decide) (by decide) "mem_swap"

theorem memSwapShrIntExtern_sound {hlc : HasLC} (st : Stuckness)
    {GF : BundledGFunctors} [LLBC.Iris.LLBCBaseGS hlc GF]
    {Eff : Effect} (MSpecs : ThreadId → MagicSpecs GF Eff)
    {lp : LinkedProgNested Eff}
    (hfind : lp.fnEnv "mem_swap" = some (memSwapShrIntExtern (Eff := Eff)).fSem) :
    ExternFnBodySoundNested (hlc := hlc) (GF := GF) st MSpecs lp
      (memSwapShrIntExtern (Eff := Eff)) :=
  memSwapBorrowExternOf_externFnBodySound_refInt st MSpecs (b := 2) (by decide) (by decide) hfind

/-! ## 2. Safe Caller `main_mem_swap_shr_int` & Compilation -/

private abbrev noPol : LLBCSharp.State → LLBCSharp.Stmt → Option (List ReorgStep) := fun _ _ => none

private theorem borrowChecksSafeNested_of_synthSome {E : Effect}
    {prog : LLBCSharp.Prog} {fnEnv : FnEnv E} {fd : LLBCSharp.FunDecl} {fuel : Nat}
    (hsome : (synthesizeFunSemITree? noPol prog fnEnv fd fuel).isSome = true) :
    BorrowChecksSafeNested prog fnEnv fd
      ((synthesizeFunSemITree? noPol prog fnEnv fd fuel).get hsome) :=
  borrowChecksSafeNested_of_flat_compiled
    (borrowChecksSem_of_synthesizeFunSemITree? (Option.some_get hsome).symm)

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

def mainMemSwapShrIntDecl : LLBC.FunDecl :=
  let a := Var.of "a" .int
  let b := Var.of "b" .int
  let ra := Var.of "ra" (.ref 0 .int)
  let rb := Var.of "rb" (.ref 0 .int)
  let r1 := Var.of "r1" (.refMut 1 (.ref 0 .int))
  let r2 := Var.of "r2" (.refMut 2 (.ref 0 .int))
  let u := Var.of "u" .unit
  let v1 := Var.of "v1" .int
  let v2 := Var.of "v2" .int
  let c1 := Var.of "c1" .bool
  let c2 := Var.of "c2" .bool
  let r := Var.of "ret" .int
  { name := "main_mem_swap_shr_int"
    regions := []
    params := []
    retTy := .int
    locals := [a.decl, b.decl, ra.decl, rb.decl, r1.decl, r2.decl,
               u.decl, v1.decl, v2.decl, c1.decl, c2.decl]
    retVar := r.name
    body := seq
      [ a.assign_to (i 10)
      , b.assign_to (i 67)
      , ra.assign_to (a.borrowed Shr)
      , rb.assign_to (b.borrowed Shr)
      , r1.assign_to (ra.borrowed Mut)
      , r2.assign_to (rb.borrowed Mut)
      , call u.toPlace "mem_swap" [r1.moved, r2.moved]
      , v1.assign_to ra.deref.copied
      , c1.assign_to (v1.copied.eq (i 67))
      , assert_ c1.copied
      , v2.assign_to rb.deref.copied
      , c2.assign_to (v2.copied.eq (i 10))
      , assert_ c2.copied
      , r.assign_to (v1.copied.sub v2.copied)
      , ret
      ] }

theorem mainMemSwapShrIntDecl_wf :
    funDeclNestedSigWF (LLBCSharp.toSymbolicFunDecl mainMemSwapShrIntDecl) = Bool.true := by
  decide

def mainMemSwapShrIntProg : LLBCSharp.Prog :=
  [LLBCSharp.toSymbolicFunDecl mainMemSwapShrIntDecl,
   (memSwapShrIntExtern (Eff := EmptyE)).toSymbolicStub]

def mainMemSwapShrIntSem {E : Effect} (fnEnv : FnEnv E) : FnSem E :=
  (synthesizeFunSemITree? noPol mainMemSwapShrIntProg fnEnv
    (LLBCSharp.toSymbolicFunDecl mainMemSwapShrIntDecl) 200).get rfl

theorem mainMemSwapShrInt_borrowChecksSafeNested {E : Effect} (fnEnv : FnEnv E) :
    BorrowChecksSafeNested mainMemSwapShrIntProg fnEnv
      (LLBCSharp.toSymbolicFunDecl mainMemSwapShrIntDecl) (mainMemSwapShrIntSem fnEnv) :=
  borrowChecksSafeNested_of_synthSome rfl

/-! ## 3. ITree WP Specification & Closed Adequacy -/

private def memSwapShrIntBaseEnv : FnEnv EmptyE := fun name =>
  if name == "mem_swap" then some (memSwapShrIntExtern (Eff := EmptyE)).fSem else none

theorem mainMemSwapShrInt_wp_spec
    [_root_.Iris.InvGS_gen .hasLC LLBC.Iris.LLBCS] :
    ⊢@{IProp LLBC.Iris.LLBCS}
      wpPure ⊤ (mainMemSwapShrIntSem memSwapShrIntBaseEnv [])
        (fun r => iprop(⌜r = (.lit (.int 57), [])⌝)) := by
  istart
  unfold mainMemSwapShrIntSem
  dsimp only [wpPure]
  conv => arg 2; arg 3; congr; · (dsimp only [Option.get]; whnf)
  conv => arg 2; arg 3; norm_itree_lhs
  simp only [memSwapShrIntExtern, memSwapBorrowExternOf, memSwapBorrowSem]
  conv => arg 2; arg 3; norm_itree_lhs
  wp_step_later
  wp_val

/-- Linked program pairing `main_mem_swap_shr_int` with shared-borrow `mem_swap<&'2 Int>`. -/
def mainMemSwapShrIntLinkedProg : LinkedProgNested EmptyE :=
  { externFuns := memSwapShrIntExterns
    safeFuns := [SafeFunDecl.ofDecl mainMemSwapShrIntDecl]
    safeFnEnv := fun nm =>
      if nm == "main_mem_swap_shr_int" then some (mainMemSwapShrIntSem memSwapShrIntBaseEnv)
      else none }

/-- Closed, unconditional end-to-end Iris `.NotStuck` adequacy theorem for
    `main_mem_swap_shr_int` exercising `core::mem::swap<&'2 Int>`, returning `57`. -/
theorem mem_swap_shr_int_adequate :
    _root_.Iris.ProgramLogic.adequate .NotStuck
      (PL.Iris.Expr.call "main_mem_swap_shr_int" [])
      (initPLProgRtState mainMemSwapShrIntLinkedProg.toPLProg)
      (fun v _ => v = .val [.lit (.int 57)]) := by
  have hnodup : (mainMemSwapShrIntLinkedProg.allSigs.map (·.name)).Nodup := by
    simp [mainMemSwapShrIntLinkedProg, LinkedProgNested.allSigs, LLBC.FunDecl.sig,
      mainMemSwapShrIntDecl, memSwapShrIntExterns, memSwapShrIntExtern,
      MemSwapLib.memSwapBorrowExternOf, MemSwapLib.memSwapBorrowSigOf]
  have hext_wf : ∀ ef ∈ mainMemSwapShrIntLinkedProg.externFuns, ef.WellFormedDag := by
    intro ef hef
    simp only [mainMemSwapShrIntLinkedProg, memSwapShrIntExterns, List.mem_singleton] at hef
    subst hef
    exact memSwapShrIntExtern_wellFormedDag
  have hsafe_wf : ∀ fd ∈ mainMemSwapShrIntLinkedProg.safeFuns,
      funDeclDagSigWF fd.toSymbolicFunDecl = Bool.true := by
    intro fd hfd
    simp only [mainMemSwapShrIntLinkedProg, List.mem_singleton] at hfd
    subst hfd
    exact funDeclDagSigWF_of_nestedSigWF mainMemSwapShrIntDecl_wf
  have hbc : ∀ fd ∈ mainMemSwapShrIntLinkedProg.safeFuns,
      ∃ f_sem, mainMemSwapShrIntLinkedProg.fnEnv fd.decl.name = some f_sem ∧
        BorrowChecksSafeNested mainMemSwapShrIntLinkedProg.toSymbolicProg
          mainMemSwapShrIntLinkedProg.fnEnv fd.toSymbolicFunDecl f_sem := by
    intro fd hfd
    simp only [mainMemSwapShrIntLinkedProg, List.mem_singleton] at hfd
    subst hfd
    refine ⟨mainMemSwapShrIntSem memSwapShrIntBaseEnv, ?_, ?_⟩
    · rfl
    · have hprog : mainMemSwapShrIntLinkedProg.toSymbolicProg = mainMemSwapShrIntProg := rfl
      rw [hprog]
      refine borrowChecksSafeNested_congr_fnEnv (fun fn hfn => ?_)
        (mainMemSwapShrInt_borrowChecksSafeNested memSwapShrIntBaseEnv)
      have hcf : (SafeFunDecl.ofDecl mainMemSwapShrIntDecl).toSymbolicFunDecl.body.calledFuns =
          ["mem_swap"] := rfl
      rw [hcf] at hfn
      simp only [List.mem_singleton] at hfn
      subst hfn
      rfl
  refine pl_adequate_lit_of_linkedProgDag_wp (GF := LLBC.Iris.LLBCS)
    (lp := mainMemSwapShrIntLinkedProg) hnodup hext_wf hsafe_wf hbc (.int 57)
    (sig := mainMemSwapShrIntDecl.sig) rfl rfl rfl
    (f_sem := mainMemSwapShrIntSem memSwapShrIntBaseEnv) rfl (fun [_] _ => ?_) rfl
  imodintro
  iexists (fun _ => MagicSpecs.empty)
  isplitl []
  · ipureintro
    intro ef hef
    simp only [mainMemSwapShrIntLinkedProg, memSwapShrIntExterns, List.mem_singleton] at hef
    subst hef
    exact memSwapShrIntExtern_sound .NotStuck (fun _ => MagicSpecs.empty) rfl
  · iapply (wpWith_wand (MSpecs := MagicSpecs.empty) (M := ⊤) (Φ_panic := iprop(False))
      (Φ₁ := fun r => iprop(⌜r = (.lit (.int 57), [])⌝)))
    · iintro %r %hr
      ipureintro
      exact congrArg Prod.fst hr
    · exact mainMemSwapShrInt_wp_spec

end LeanDev.LLBC.GenericSafeMemSwapShr
