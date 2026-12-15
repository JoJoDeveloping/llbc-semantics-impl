import LeanDev.Examples.GenericSafeExterns
import LeanDev.Examples.Utils.BorrowCheck
import LeanDev.Examples.Utils.BorrowCheckDag
import LeanDev.Examples.Utils.EvalStmt
import LeanDev.Examples.Utils.ReorgAndStateRel

/-!
# Concrete Safe Callers for `Mutex<Int>`, `MutexGuard<'2, Int>`, & `swap_via_guards` (`Examples/GenericSafeCallersMutex.lean`)

Provides computable parametric `FnSem` definitions, `BorrowChecksSem` / `BorrowChecksSafeNested`
proofs (quantified over arbitrary `fnEnv : FnEnv E`, with zero `SubstTop.lean` dependency), and
`congr_prog` / `congr_fnEnv` transport helpers for all 8 `Mutex<Int>`, `MutexGuard<'2, Int>`, and
`swap_via_guards` concrete callers in `Examples/GenericSafeExterns.lean`:
1. `mainIdMutexDecl` (`id<Mutex<Int>>`)
2. `mainIdMutexGuardDecl` (`id<MutexGuard<'2, Int>>`)
3. `mainSwapMutexDecl` (`swap<'0, Mutex<Int>>`)
4. `mainChooseMutexDecl` (`choose<'0, Mutex<Int>>`)
5. `mainFMut2MutexDecl` (`f_mut2<'0, '1, Mutex<Int>>`)
6. `mainSwapViaGuardsIntDecl` (`swap_via_guards<'0, Int>`)
7. `mainSwapViaGuardsCellDecl` (`swap_via_guards<'0, Cell<Int>>`)
8. `mainSwapViaGuardsMutexDecl` (`swap_via_guards<'0, Mutex<Int>>`)
-/

namespace LeanDev.LLBC.GenericSafeCallersMutex

open LeanDev
open LeanDev.ITree
open LeanDev.LLBCSharp
open LeanDev.LLBC.GenericSafeExterns

private abbrev noPol : LLBCSharp.State → LLBCSharp.Stmt → Option (List LLBCSharp.ReorgStep) :=
  fun _ _ => none

private theorem borrowChecksSem_of_synthSome {E : Effect}
    {prog : LLBCSharp.Prog} {fnEnv : LLBCSharp.FnEnv E} {fd : LLBCSharp.FunDecl} {fuel : Nat}
    (hsome : (synthesizeFunSemITree? noPol prog fnEnv fd fuel).isSome = true) :
    BorrowChecksSem prog fnEnv fd
      ((synthesizeFunSemITree? noPol prog fnEnv fd fuel).get hsome) :=
  borrowChecksSem_of_synthesizeFunSemITree? (Option.some_get hsome).symm

mutual
private theorem symEvalStmtITree_congr_prog {E : Effect} {prog₀ prog₁ : LLBCSharp.Prog}
    {fnEnv : FnEnv E} {Ω : LLBCSharp.State} {s : LLBCSharp.Stmt}
    {S : List (Outcome × LLBCSharp.State)} {R : Type}
    {K : List (ContITree E R)} {k : ContITree E R}
    (hcongr : ∀ fn, s.callsFun? fn = Bool.true → prog₁.findFun? fn = prog₀.findFun? fn)
    (heval : SymEvalStmtITree prog₀ fnEnv Ω s S K k) :
    SymEvalStmtITree prog₁ fnEnv Ω s S K k :=
  match heval with
  | .reorg hreorg heval' => .reorg hreorg (symEvalStmtITree_congr_prog hcongr heval')
  | .skip Ω k => .skip Ω k
  | .seq heval₀ hcont =>
    .seq
      (symEvalStmtITree_congr_prog (fun fn hc => hcongr fn (by simp [Stmt.callsFun?, hc])) heval₀)
      (symEvalContITree_congr_prog (fun fn hc => hcongr fn (by simp [Stmt.callsFun?, hc])) hcont)
  | .ifTrue hcond heval' htys =>
    .ifTrue hcond
      (symEvalStmtITree_congr_prog (fun fn hc => hcongr fn (by simp [Stmt.callsFun?, hc])) heval')
      htys
  | .ifFalse hcond heval' htys =>
    .ifFalse hcond
      (symEvalStmtITree_congr_prog (fun fn hc => hcongr fn (by simp [Stmt.callsFun?, hc])) heval')
      htys
  | .ifSymbolic hcond hsym heval₀ heval₁ htys =>
    .ifSymbolic hcond hsym
      (symEvalStmtITree_congr_prog (fun fn hc => hcongr fn (by simp [Stmt.callsFun?, hc])) heval₀)
      (symEvalStmtITree_congr_prog (fun fn hc => hcongr fn (by simp [Stmt.callsFun?, hc])) heval₁)
      htys
  | .matchSum hread hbranch heval' =>
    .matchSum hread hbranch
      (symEvalStmtITree_congr_prog (fun fn hc => hcongr fn (by
        rcases hbranch with ⟨_, _, _, rfl⟩ | ⟨_, _, _, rfl⟩ <;> simp [Stmt.callsFun?, hc])) heval')
  | .matchSymbolic hread hsym hfresh₀ hfresh₁ heval₀ heval₁ =>
    .matchSymbolic hread hsym hfresh₀ hfresh₁
      (symEvalStmtITree_congr_prog (fun fn hc => hcongr fn (by simp [Stmt.callsFun?, hc])) heval₀)
      (symEvalStmtITree_congr_prog (fun fn hc => hcongr fn (by simp [Stmt.callsFun?, hc])) heval₁)
  | .expandSymSum hlook hf₀ hf₁ hupd₀ hupd₁ huniq heval₀ heval₁ habsShr =>
    .expandSymSum hlook hf₀ hf₁ hupd₀ hupd₁ huniq
      (symEvalStmtITree_congr_prog hcongr heval₀)
      (symEvalStmtITree_congr_prog hcongr heval₁) habsShr
  | .output hread hcopy => .output hread hcopy
  | .assign hrv hres hlook hover hupd hfresh hszp hszv htyrv htyv htyp htyb =>
    .assign hrv hres hlook hover hupd hfresh hszp hszv htyrv htyv htyp htyb
  | .ret Ω k => .ret Ω k
  | .panic Ω k => .panic Ω k
  | .abort Ω => .abort Ω
  | .brk Ω i k => .brk Ω i k
  | .cont Ω i k => .cont Ω i k
  | .loop hbody hcont =>
    .loop
      (symEvalStmtITree_congr_prog (fun fn hc => hcongr fn (by simpa [Stmt.callsFun?] using hc)) hbody)
      (symEvalLoopContITree_congr_prog (fun fn hc => hcongr fn (by simpa [Stmt.callsFun?] using hc)) hcont)
  | .callSymbolic (fnName := fnName) hfd hargs hinst habs hres hlook hover hupd hfresh hszp hszv htya hrr htyo htyp htyb hchild hnoPureShr houtlives =>
    .callSymbolic ((hcongr fnName (by simp [Stmt.callsFun?])).symm ▸ hfd)
      hargs hinst habs hres hlook hover hupd hfresh hszp hszv htya hrr htyo htyp htyb hchild hnoPureShr houtlives
  | .callSymbolicDag (fnName := fnName) hfd hargs hinst habs hres hlook hover hupd hfresh hszp hszv htya hrr htyo htyp htyb hchild hedge hnoPureShr =>
    .callSymbolicDag ((hcongr fnName (by simp [Stmt.callsFun?])).symm ▸ hfd)
      hargs hinst habs hres hlook hover hupd hfresh hszp hszv htya hrr htyo htyp htyb hchild hedge hnoPureShr
  | .callSymbolicWithPanic (fnName := fnName) hfd hargs hinst habs hres hlook hover hupd hfresh hszp hszv htya hrr htyo htyp htyb hchild hnoPureShr houtlives hinst_p hchild_p hnoPureShr_p hunw =>
    .callSymbolicWithPanic ((hcongr fnName (by simp [Stmt.callsFun?])).symm ▸ hfd)
      hargs hinst habs hres hlook hover hupd hfresh hszp hszv htya hrr htyo htyp htyb hchild hnoPureShr houtlives hinst_p hchild_p hnoPureShr_p
      (symEvalStmtITree_congr_prog (fun fn hc => hcongr fn (by simp [Stmt.callsFun?, hc])) hunw)
  | .callSymbolicDagWithPanic (fnName := fnName) hfd hargs hinst habs hres hlook hover hupd hfresh hszp hszv htya hrr htyo htyp htyb hchild hedge hnoPureShr hinst_p hchild_p hedge_p hnoPureShr_p hunw =>
    .callSymbolicDagWithPanic ((hcongr fnName (by simp [Stmt.callsFun?])).symm ▸ hfd)
      hargs hinst habs hres hlook hover hupd hfresh hszp hszv htya hrr htyo htyp htyb hchild hedge hnoPureShr hinst_p hchild_p hedge_p hnoPureShr_p
      (symEvalStmtITree_congr_prog (fun fn hc => hcongr fn (by simp [Stmt.callsFun?, hc])) hunw)
  | .join heval' hlen₀ hlen hjoin hback =>
    .join (symEvalStmtITree_congr_prog hcongr heval') hlen₀ hlen hjoin hback
  | .loopFixpoint hinit hbody hlen hinv hexit hcont =>
    .loopFixpoint hinit
      (symEvalStmtITree_congr_prog (fun fn hc => hcongr fn (by simpa [Stmt.callsFun?] using hc)) hbody)
      hlen hinv hexit
      (symEvalLoopContITree_congr_prog (fun fn hc => hcongr fn (by simpa [Stmt.callsFun?] using hc)) hcont)
  | .postReorg heval' hlen₀ hlen hreorg hback =>
    .postReorg (symEvalStmtITree_congr_prog hcongr heval') hlen₀ hlen hreorg hback
  | .congr heval' heq => .congr (symEvalStmtITree_congr_prog hcongr heval') heq
termination_by structural heval

private theorem symEvalContITree_congr_prog {E : Effect} {prog₀ prog₁ : LLBCSharp.Prog}
    {fnEnv : FnEnv E} {S₀ S : List (Outcome × LLBCSharp.State)} {s₁ : LLBCSharp.Stmt}
    {R : Type} {K K₀ : List (ContITree E R)}
    (hcongr : ∀ fn, s₁.callsFun? fn = Bool.true → prog₁.findFun? fn = prog₀.findFun? fn)
    (hcont : SymEvalContITree prog₀ fnEnv S₀ s₁ S K K₀) :
    SymEvalContITree prog₁ fnEnv S₀ s₁ S K K₀ :=
  match hcont with
  | .nil s₁ => .nil s₁
  | .consUnit heval₁ hrest =>
    .consUnit (symEvalStmtITree_congr_prog hcongr heval₁) (symEvalContITree_congr_prog hcongr hrest)
  | .consNonUnit hr hrest => .consNonUnit hr (symEvalContITree_congr_prog hcongr hrest)
termination_by structural hcont

private theorem symEvalLoopContITree_congr_prog {E : Effect} {prog₀ prog₁ : LLBCSharp.Prog}
    {fnEnv : FnEnv E} {S_exit S : List (Outcome × LLBCSharp.State)} {s : LLBCSharp.Stmt}
    {R : Type} {K K_exit : List (ContITree E R)}
    (hcongr : ∀ fn, s.callsFun? fn = Bool.true → prog₁.findFun? fn = prog₀.findFun? fn)
    (hcont : SymEvalLoopContITree prog₀ fnEnv S_exit s S K K_exit) :
    SymEvalLoopContITree prog₁ fnEnv S_exit s S K K_exit :=
  match hcont with
  | .nil s => .nil s
  | .consBreakInner hrest => .consBreakInner (symEvalLoopContITree_congr_prog hcongr hrest)
  | .consBreakOuter hrest => .consBreakOuter (symEvalLoopContITree_congr_prog hcongr hrest)
  | .consContinueInner hloop hrest =>
    .consContinueInner
      (symEvalStmtITree_congr_prog (fun fn hc => hcongr fn (by simpa [Stmt.callsFun?] using hc)) hloop)
      (symEvalLoopContITree_congr_prog hcongr hrest)
  | .consContinueOuter hrest => .consContinueOuter (symEvalLoopContITree_congr_prog hcongr hrest)
  | .consPanic hrest => .consPanic (symEvalLoopContITree_congr_prog hcongr hrest)
  | .consReturn hrest => .consReturn (symEvalLoopContITree_congr_prog hcongr hrest)
termination_by structural hcont
end

theorem borrowChecksSem_congr_prog {E : Effect} {prog₀ prog₁ : LLBCSharp.Prog}
    {fnEnv : FnEnv E} {fd : LLBCSharp.FunDecl} {fnSem : FnSem E}
    (hcongr : ∀ fn ∈ fd.body.calledFuns, prog₁.findFun? fn = prog₀.findFun? fn)
    (h : BorrowChecksSem prog₀ fnEnv fd fnSem) :
    BorrowChecksSem prog₁ fnEnv fd fnSem := by
  rcases h with ⟨absIds, A_ext, paramVals, Ω₀, S, K, e_body, hinit, heval, hrest⟩
  exact ⟨absIds, A_ext, paramVals, Ω₀, S, K, e_body, hinit,
    symEvalStmtITree_congr_prog (fun fn hc => hcongr fn (fd.body.callsFun?_mem_calledFuns fn hc)) heval,
    hrest⟩

theorem borrowChecksSafeNested_of_flat_congr {E : Effect} {prog₀ prog₁ : LLBCSharp.Prog}
    {fnEnv₀ fnEnv₁ : FnEnv E} {fd : LLBCSharp.FunDecl} {fnSem : FnSem E}
    (hprog : ∀ fn ∈ fd.body.calledFuns, prog₁.findFun? fn = prog₀.findFun? fn)
    (hfn : ∀ fn ∈ fd.body.calledFuns, fnEnv₁ fn = fnEnv₀ fn)
    (h : BorrowChecksSem prog₀ fnEnv₀ fd fnSem) :
    BorrowChecksSafeNested prog₁ fnEnv₁ fd fnSem :=
  borrowChecksSafeNested_of_flat_compiled
    (BorrowChecksSem.congr_fnEnv (fun fn hc => hfn fn (fd.body.callsFun?_mem_calledFuns fn hc))
      (borrowChecksSem_congr_prog hprog h))

/-! ## Section 1: `Mutex<Int>` & `MutexGuard<'2, Int>` Callers (5) -/

private def mgIntStubs : List LLBCSharp.FunDecl :=
  (mgExternFunsOf .int rfl).map (·.toSymbolicStub)

def mainIdMutexProg : LLBCSharp.Prog :=
  SafeProg.toSymbolicProg [idMutexIntSafeDecl, SafeFunDecl.ofDecl mainIdMutexDecl] ++ mgIntStubs

def mainIdMutexSem {E : Effect} (fnEnv : FnEnv E) : FnSem E :=
  (synthesizeFunSemITree? noPol mainIdMutexProg fnEnv (toSymbolicFunDecl mainIdMutexDecl) 200).get rfl

theorem mainIdMutex_borrowChecksSem {E : Effect} (fnEnv : FnEnv E) :
    BorrowChecksSem mainIdMutexProg fnEnv (toSymbolicFunDecl mainIdMutexDecl) (mainIdMutexSem fnEnv) :=
  borrowChecksSem_of_synthSome rfl

theorem mainIdMutex_borrowChecksSafeNested {E : Effect} (fnEnv : FnEnv E) :
    BorrowChecksSafeNested mainIdMutexProg fnEnv (toSymbolicFunDecl mainIdMutexDecl) (mainIdMutexSem fnEnv) :=
  borrowChecksSafeNested_of_flat_compiled (mainIdMutex_borrowChecksSem fnEnv)

def mainIdMutexGuardProg : LLBCSharp.Prog :=
  SafeProg.toSymbolicProg [idMutexGuardIntSafeDecl, SafeFunDecl.ofDecl mainIdMutexGuardDecl] ++ mgIntStubs

def mainIdMutexGuardSem {E : Effect} (fnEnv : FnEnv E) : FnSem E :=
  (synthesizeFunSemITree? noPol mainIdMutexGuardProg fnEnv (toSymbolicFunDecl mainIdMutexGuardDecl) 200).get rfl

theorem mainIdMutexGuard_borrowChecksSem {E : Effect} (fnEnv : FnEnv E) :
    BorrowChecksSem mainIdMutexGuardProg fnEnv (toSymbolicFunDecl mainIdMutexGuardDecl) (mainIdMutexGuardSem fnEnv) :=
  borrowChecksSem_of_synthSome rfl

theorem mainIdMutexGuard_borrowChecksSafeNested {E : Effect} (fnEnv : FnEnv E) :
    BorrowChecksSafeNested mainIdMutexGuardProg fnEnv (toSymbolicFunDecl mainIdMutexGuardDecl) (mainIdMutexGuardSem fnEnv) :=
  borrowChecksSafeNested_of_flat_compiled (mainIdMutexGuard_borrowChecksSem fnEnv)

def mainSwapMutexProg : LLBCSharp.Prog :=
  SafeProg.toSymbolicProg [swapMutexIntSafeDecl, SafeFunDecl.ofDecl mainSwapMutexDecl] ++ mgIntStubs

def mainSwapMutexSem {E : Effect} (fnEnv : FnEnv E) : FnSem E :=
  (synthesizeFunSemITree? noPol mainSwapMutexProg fnEnv (toSymbolicFunDecl mainSwapMutexDecl) 200).get rfl

theorem mainSwapMutex_borrowChecksSem {E : Effect} (fnEnv : FnEnv E) :
    BorrowChecksSem mainSwapMutexProg fnEnv (toSymbolicFunDecl mainSwapMutexDecl) (mainSwapMutexSem fnEnv) :=
  borrowChecksSem_of_synthSome rfl

theorem mainSwapMutex_borrowChecksSafeNested {E : Effect} (fnEnv : FnEnv E) :
    BorrowChecksSafeNested mainSwapMutexProg fnEnv (toSymbolicFunDecl mainSwapMutexDecl) (mainSwapMutexSem fnEnv) :=
  borrowChecksSafeNested_of_flat_compiled (mainSwapMutex_borrowChecksSem fnEnv)

def mainChooseMutexProg : LLBCSharp.Prog :=
  SafeProg.toSymbolicProg [chooseMutexIntSafeDecl, SafeFunDecl.ofDecl mainChooseMutexDecl] ++ mgIntStubs

def mainChooseMutexSem {E : Effect} (fnEnv : FnEnv E) : FnSem E :=
  (synthesizeFunSemITree? noPol mainChooseMutexProg fnEnv (toSymbolicFunDecl mainChooseMutexDecl) 200).get rfl

theorem mainChooseMutex_borrowChecksSem {E : Effect} (fnEnv : FnEnv E) :
    BorrowChecksSem mainChooseMutexProg fnEnv (toSymbolicFunDecl mainChooseMutexDecl) (mainChooseMutexSem fnEnv) :=
  borrowChecksSem_of_synthSome rfl

theorem mainChooseMutex_borrowChecksSafeNested {E : Effect} (fnEnv : FnEnv E) :
    BorrowChecksSafeNested mainChooseMutexProg fnEnv (toSymbolicFunDecl mainChooseMutexDecl) (mainChooseMutexSem fnEnv) :=
  borrowChecksSafeNested_of_flat_compiled (mainChooseMutex_borrowChecksSem fnEnv)

def mainFMut2MutexProg : LLBCSharp.Prog :=
  SafeProg.toSymbolicProg [fMut2MutexIntSafeDecl, SafeFunDecl.ofDecl mainFMut2MutexDecl] ++ mgIntStubs

def mainFMut2MutexSem {E : Effect} (fnEnv : FnEnv E) : FnSem E :=
  (synthesizeFunSemITree? noPol mainFMut2MutexProg fnEnv (toSymbolicFunDecl mainFMut2MutexDecl) 200).get rfl

theorem mainFMut2Mutex_borrowChecksSem {E : Effect} (fnEnv : FnEnv E) :
    BorrowChecksSem mainFMut2MutexProg fnEnv (toSymbolicFunDecl mainFMut2MutexDecl) (mainFMut2MutexSem fnEnv) :=
  borrowChecksSem_of_synthSome rfl

theorem mainFMut2Mutex_borrowChecksSafeNested {E : Effect} (fnEnv : FnEnv E) :
    BorrowChecksSafeNested mainFMut2MutexProg fnEnv (toSymbolicFunDecl mainFMut2MutexDecl) (mainFMut2MutexSem fnEnv) :=
  borrowChecksSafeNested_of_flat_compiled (mainFMut2Mutex_borrowChecksSem fnEnv)

/-! ## Section 2: `swap_via_guards` Callers (`Int`, `Cell<Int>`, `Mutex<Int>`) (3) -/

private def svgIntStubs : List LLBCSharp.FunDecl :=
  (swapViaGuardsExternsOf .int rfl).map (·.toSymbolicStub)

def mainSwapViaGuardsIntProg : LLBCSharp.Prog :=
  SafeProg.toSymbolicProg [swapViaGuardsIntSafeDecl, SafeFunDecl.ofDecl mainSwapViaGuardsIntDecl] ++ svgIntStubs

def mainSwapViaGuardsIntSem {E : Effect} (fnEnv : FnEnv E) : FnSem E :=
  (synthesizeFunSemITree? noPol mainSwapViaGuardsIntProg fnEnv (toSymbolicFunDecl mainSwapViaGuardsIntDecl) 200).get rfl

theorem mainSwapViaGuardsInt_borrowChecksSem {E : Effect} (fnEnv : FnEnv E) :
    BorrowChecksSem mainSwapViaGuardsIntProg fnEnv (toSymbolicFunDecl mainSwapViaGuardsIntDecl) (mainSwapViaGuardsIntSem fnEnv) :=
  borrowChecksSem_of_synthSome rfl

theorem mainSwapViaGuardsInt_borrowChecksSafeNested {E : Effect} (fnEnv : FnEnv E) :
    BorrowChecksSafeNested mainSwapViaGuardsIntProg fnEnv (toSymbolicFunDecl mainSwapViaGuardsIntDecl) (mainSwapViaGuardsIntSem fnEnv) :=
  borrowChecksSafeNested_of_flat_compiled (mainSwapViaGuardsInt_borrowChecksSem fnEnv)

private def svgCellStubs : List LLBCSharp.FunDecl :=
  swapViaGuardsCellExterns.map (·.toSymbolicStub)

def mainSwapViaGuardsCellProg : LLBCSharp.Prog :=
  SafeProg.toSymbolicProg [swapViaGuardsCellIntSafeDecl, SafeFunDecl.ofDecl mainSwapViaGuardsCellDecl] ++ svgCellStubs

def mainSwapViaGuardsCellSem {E : Effect} (fnEnv : FnEnv E) : FnSem E :=
  (synthesizeFunSemITree? noPol mainSwapViaGuardsCellProg fnEnv (toSymbolicFunDecl mainSwapViaGuardsCellDecl) 200).get rfl

theorem mainSwapViaGuardsCell_borrowChecksSem {E : Effect} (fnEnv : FnEnv E) :
    BorrowChecksSem mainSwapViaGuardsCellProg fnEnv (toSymbolicFunDecl mainSwapViaGuardsCellDecl) (mainSwapViaGuardsCellSem fnEnv) :=
  borrowChecksSem_of_synthSome rfl

theorem mainSwapViaGuardsCell_borrowChecksSafeNested {E : Effect} (fnEnv : FnEnv E) :
    BorrowChecksSafeNested mainSwapViaGuardsCellProg fnEnv (toSymbolicFunDecl mainSwapViaGuardsCellDecl) (mainSwapViaGuardsCellSem fnEnv) :=
  borrowChecksSafeNested_of_flat_compiled (mainSwapViaGuardsCell_borrowChecksSem fnEnv)

private def svgMutexStubs : List LLBCSharp.FunDecl :=
  swapViaGuardsMutexExterns.map (·.toSymbolicStub)

def mainSwapViaGuardsMutexProg : LLBCSharp.Prog :=
  SafeProg.toSymbolicProg [swapViaGuardsMutexIntSafeDecl, SafeFunDecl.ofDecl mainSwapViaGuardsMutexDecl] ++ svgMutexStubs

def mainSwapViaGuardsMutexSem {E : Effect} (fnEnv : FnEnv E) : FnSem E :=
  (synthesizeFunSemITree? noPol mainSwapViaGuardsMutexProg fnEnv (toSymbolicFunDecl mainSwapViaGuardsMutexDecl) 200).get rfl

theorem mainSwapViaGuardsMutex_borrowChecksSem {E : Effect} (fnEnv : FnEnv E) :
    BorrowChecksSem mainSwapViaGuardsMutexProg fnEnv (toSymbolicFunDecl mainSwapViaGuardsMutexDecl) (mainSwapViaGuardsMutexSem fnEnv) :=
  borrowChecksSem_of_synthSome rfl

theorem mainSwapViaGuardsMutex_borrowChecksSafeNested {E : Effect} (fnEnv : FnEnv E) :
    BorrowChecksSafeNested mainSwapViaGuardsMutexProg fnEnv (toSymbolicFunDecl mainSwapViaGuardsMutexDecl) (mainSwapViaGuardsMutexSem fnEnv) :=
  borrowChecksSafeNested_of_flat_compiled (mainSwapViaGuardsMutex_borrowChecksSem fnEnv)

end LeanDev.LLBC.GenericSafeCallersMutex
