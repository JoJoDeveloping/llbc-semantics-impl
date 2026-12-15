import LeanDev.LLBCSharp.Basic.SemanticsITree

/-!
# Pure `FnEnv` Congruence Lemmas for `SymEvalStmtITree` & `BorrowChecks*` (`LLBCSharp/Basic/CongrFnEnv.lean`)

Pure syntax and semantics lemmas proving that `SymEvalStmtITree` and
`BorrowChecks{Sem,ITree}{,Nested,Dag}` depend on `fnEnv` only along `s.callsFun?` /
`fd.body.calledFuns`, without pulling in `Lean.Meta` or `#compile_llbc` elaboration modules.
-/

namespace LeanDev.LLBCSharp

open LeanDev.ITree (Effect)

def Stmt.callsFun? (target : FunName) : Stmt → Bool
  | .call _ fnName _ onUnwind => (fnName == target) || onUnwind.callsFun? target
  | .seq s₀ s₁ | .ite _ s₀ s₁ | .matchSum _ s₀ s₁ => s₀.callsFun? target || s₁.callsFun? target
  | .loop body => body.callsFun? target
  | _ => Bool.false

def Stmt.calledFuns : Stmt → List FunName
  | .call _ fnName _ onUnwind => fnName :: onUnwind.calledFuns
  | .seq s₀ s₁ | .ite _ s₀ s₁ | .matchSum _ s₀ s₁ => s₀.calledFuns ++ s₁.calledFuns
  | .loop body => body.calledFuns
  | _ => []

theorem Stmt.callsFun?_mem_calledFuns (s : Stmt) (fn : FunName)
    (h : s.callsFun? fn = Bool.true) : fn ∈ s.calledFuns := by
  induction s with
  | skip | assign _ _ | output _ | ret | panic | abort | brk _ | cont _ => simp [callsFun?] at h
  | callUnwind _ fnName _ onUnwind ih =>
    simp only [callsFun?, calledFuns, Bool.or_eq_true, beq_iff_eq, List.mem_cons] at h ⊢
    rcases h with rfl | h_unw
    · exact .inl rfl
    · exact .inr (ih h_unw)
  | seq _ _ ih₀ ih₁ | ite _ _ _ ih₀ ih₁ | matchSum _ _ _ ih₀ ih₁ =>
    simp only [callsFun?, Bool.or_eq_true] at h
    rcases h with h₀ | h₁
    · exact List.mem_append_left _ (ih₀ h₀)
    · exact List.mem_append_right _ (ih₁ h₁)
  | loop body ih => exact ih h

mutual

theorem SymEvalStmtITree.congr_fnEnv {E : Effect} {prog : Prog} {fnEnv₀ fnEnv₁ : FnEnv E}
    {Ω : State} {s : Stmt} {S : List (Outcome × State)} {R : Type}
    {K : List (ContITree E R)} {k : ContITree E R}
    (hcongr : ∀ fn, s.callsFun? fn = Bool.true → fnEnv₁ fn = fnEnv₀ fn)
    (heval : SymEvalStmtITree prog fnEnv₀ Ω s S K k) :
    SymEvalStmtITree prog fnEnv₁ Ω s S K k :=
  match heval with
  | .reorg hreorg heval' => .reorg hreorg (heval'.congr_fnEnv hcongr)
  | .skip Ω k => .skip Ω k
  | .seq heval₀ hcont =>
    .seq
      (heval₀.congr_fnEnv (fun fn hc => hcongr fn (by simp [Stmt.callsFun?, hc])))
      (hcont.congr_fnEnv (fun fn hc => hcongr fn (by simp [Stmt.callsFun?, hc])))
  | .ifTrue hcond heval' htys =>
    .ifTrue hcond (heval'.congr_fnEnv (fun fn hc => hcongr fn (by simp [Stmt.callsFun?, hc]))) htys
  | .ifFalse hcond heval' htys =>
    .ifFalse hcond (heval'.congr_fnEnv (fun fn hc => hcongr fn (by simp [Stmt.callsFun?, hc]))) htys
  | .ifSymbolic hcond hsym heval₀ heval₁ htys =>
    .ifSymbolic hcond hsym
      (heval₀.congr_fnEnv (fun fn hc => hcongr fn (by simp [Stmt.callsFun?, hc])))
      (heval₁.congr_fnEnv (fun fn hc => hcongr fn (by simp [Stmt.callsFun?, hc]))) htys
  | .matchSum hread hbranch heval' =>
    .matchSum hread hbranch (heval'.congr_fnEnv (fun fn hc => hcongr fn (by
      rcases hbranch with ⟨_, _, _, rfl⟩ | ⟨_, _, _, rfl⟩ <;> simp [Stmt.callsFun?, hc])))
  | .matchSymbolic hread hsym hfresh₀ hfresh₁ heval₀ heval₁ =>
    .matchSymbolic hread hsym hfresh₀ hfresh₁
      (heval₀.congr_fnEnv (fun fn hc => hcongr fn (by simp [Stmt.callsFun?, hc])))
      (heval₁.congr_fnEnv (fun fn hc => hcongr fn (by simp [Stmt.callsFun?, hc])))
  | .expandSymSum hlook hf₀ hf₁ hupd₀ hupd₁ huniq heval₀ heval₁ habsShr =>
    .expandSymSum hlook hf₀ hf₁ hupd₀ hupd₁ huniq
      (heval₀.congr_fnEnv hcongr) (heval₁.congr_fnEnv hcongr) habsShr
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
      (hbody.congr_fnEnv (fun fn hc => hcongr fn (by simpa [Stmt.callsFun?] using hc)))
      (hcont.congr_fnEnv (fun fn hc => hcongr fn (by simpa [Stmt.callsFun?] using hc)))
  | .callSymbolic (fnName := fnName) hfd hargs hinst habs hres hlook hover hupd hfresh hszp hszv htya hrr htyo htyp htyb hchild hnoPureShr houtlives =>
    .congr
      (.callSymbolic hfd hargs hinst habs hres hlook hover hupd hfresh hszp hszv htya hrr htyo htyp htyb hchild hnoPureShr houtlives)
      (fun ρ => by simp only [applyCallSymbolicITree, hcongr fnName (by simp [Stmt.callsFun?])])
  | .callSymbolicDag (fnName := fnName) hfd hargs hinst habs hres hlook hover hupd hfresh hszp hszv htya hrr htyo htyp htyb hchild hedge hnoPureShr =>
    .congr
      (.callSymbolicDag hfd hargs hinst habs hres hlook hover hupd hfresh hszp hszv htya hrr htyo htyp htyb hchild hedge hnoPureShr)
      (fun ρ => by simp only [applyCallSymbolicDagITree, hcongr fnName (by simp [Stmt.callsFun?])])
  | .callSymbolicWithPanic (fnName := fnName) hfd hargs hinst habs hres hlook hover hupd hfresh hszp hszv htya hrr htyo htyp htyb hchild hnoPureShr houtlives hinst_p hchild_p hnoPureShr_p hunw =>
    .congr
      (.callSymbolicWithPanic hfd hargs hinst habs hres hlook hover hupd hfresh hszp hszv htya hrr htyo htyp htyb hchild hnoPureShr houtlives hinst_p hchild_p hnoPureShr_p
        (hunw.congr_fnEnv (fun fn hc => hcongr fn (by simp [Stmt.callsFun?, hc]))))
      (fun ρ => by simp only [applyCallSymbolicWithPanicITree, hcongr fnName (by simp [Stmt.callsFun?])])
  | .callSymbolicDagWithPanic (fnName := fnName) hfd hargs hinst habs hres hlook hover hupd hfresh hszp hszv htya hrr htyo htyp htyb hchild hedge hnoPureShr hinst_p hchild_p hedge_p hnoPureShr_p hunw =>
    .congr
      (.callSymbolicDagWithPanic hfd hargs hinst habs hres hlook hover hupd hfresh hszp hszv htya hrr htyo htyp htyb hchild hedge hnoPureShr hinst_p hchild_p hedge_p hnoPureShr_p
        (hunw.congr_fnEnv (fun fn hc => hcongr fn (by simp [Stmt.callsFun?, hc]))))
      (fun ρ => by simp only [applyCallSymbolicDagWithPanicITree, hcongr fnName (by simp [Stmt.callsFun?])])
  | .join heval' hlen₀ hlen hjoin hback => .join (heval'.congr_fnEnv hcongr) hlen₀ hlen hjoin hback
  | .loopFixpoint hinit hbody hlen hinv hexit hcont =>
    .loopFixpoint hinit
      (hbody.congr_fnEnv (fun fn hc => hcongr fn (by simpa [Stmt.callsFun?] using hc)))
      hlen hinv hexit
      (hcont.congr_fnEnv (fun fn hc => hcongr fn (by simpa [Stmt.callsFun?] using hc)))
  | .postReorg heval' hlen₀ hlen hreorg hback => .postReorg (heval'.congr_fnEnv hcongr) hlen₀ hlen hreorg hback
  | .congr heval' heq => .congr (heval'.congr_fnEnv hcongr) heq
termination_by structural heval

theorem SymEvalContITree.congr_fnEnv {E : Effect} {prog : Prog} {fnEnv₀ fnEnv₁ : FnEnv E}
    {S₀ S : List (Outcome × State)} {s₁ : Stmt} {R : Type} {K K₀ : List (ContITree E R)}
    (hcongr : ∀ fn, s₁.callsFun? fn = Bool.true → fnEnv₁ fn = fnEnv₀ fn)
    (hcont : SymEvalContITree prog fnEnv₀ S₀ s₁ S K K₀) :
    SymEvalContITree prog fnEnv₁ S₀ s₁ S K K₀ :=
  match hcont with
  | .nil s₁ => .nil s₁
  | .consUnit heval₁ hrest => .consUnit (heval₁.congr_fnEnv hcongr) (hrest.congr_fnEnv hcongr)
  | .consNonUnit hr hrest => .consNonUnit hr (hrest.congr_fnEnv hcongr)
termination_by structural hcont

theorem SymEvalLoopContITree.congr_fnEnv {E : Effect} {prog : Prog} {fnEnv₀ fnEnv₁ : FnEnv E}
    {S_exit S : List (Outcome × State)} {s : Stmt} {R : Type} {K K_exit : List (ContITree E R)}
    (hcongr : ∀ fn, s.callsFun? fn = Bool.true → fnEnv₁ fn = fnEnv₀ fn)
    (hcont : SymEvalLoopContITree prog fnEnv₀ S_exit s S K K_exit) :
    SymEvalLoopContITree prog fnEnv₁ S_exit s S K K_exit :=
  match hcont with
  | .nil s => .nil s
  | .consBreakInner hrest => .consBreakInner (hrest.congr_fnEnv hcongr)
  | .consBreakOuter hrest => .consBreakOuter (hrest.congr_fnEnv hcongr)
  | .consContinueInner hloop hrest =>
    .consContinueInner
      (hloop.congr_fnEnv (fun fn hc => hcongr fn (by simpa [Stmt.callsFun?] using hc)))
      (hrest.congr_fnEnv hcongr)
  | .consContinueOuter hrest => .consContinueOuter (hrest.congr_fnEnv hcongr)
  | .consPanic hrest => .consPanic (hrest.congr_fnEnv hcongr)
  | .consReturn hrest => .consReturn (hrest.congr_fnEnv hcongr)
termination_by structural hcont

end

theorem BorrowChecksSem.congr_fnEnv {E : Effect} {prog : Prog} {fnEnv₀ fnEnv₁ : FnEnv E}
    {fd : FunDecl} {fnSem : FnSem E}
    (hcongr : ∀ fn, fd.body.callsFun? fn = Bool.true → fnEnv₁ fn = fnEnv₀ fn)
    (h : BorrowChecksSem prog fnEnv₀ fd fnSem) :
    BorrowChecksSem prog fnEnv₁ fd fnSem := by
  rcases h with ⟨absIds, A_ext, paramVals, Ω₀, S, K, e_body, hinit, heval, hrest⟩
  exact ⟨absIds, A_ext, paramVals, Ω₀, S, K, e_body, hinit, heval.congr_fnEnv hcongr, hrest⟩

theorem BorrowChecksITree.congr_fnEnv {E : Effect} {prog : Prog} {fnEnv₀ fnEnv₁ : FnEnv E}
    {fd : FunDecl} {f_lean : FnLean E fd}
    (hcongr : ∀ fn, fd.body.callsFun? fn = Bool.true → fnEnv₁ fn = fnEnv₀ fn)
    (h : BorrowChecksITree prog fnEnv₀ fd f_lean) :
    BorrowChecksITree prog fnEnv₁ fd f_lean :=
  BorrowChecksSem.congr_fnEnv hcongr h

theorem BorrowChecksITree.congr_fnEnv_called {E : Effect} {prog : Prog} {fnEnv₀ fnEnv₁ : FnEnv E}
    {fd : FunDecl} {f_lean : FnLean E fd}
    (h : ∀ fn ∈ fd.body.calledFuns, fnEnv₁ fn = fnEnv₀ fn)
    (hbc : BorrowChecksITree prog fnEnv₀ fd f_lean) :
    BorrowChecksITree prog fnEnv₁ fd f_lean :=
  hbc.congr_fnEnv (fun fn hc => h fn (fd.body.callsFun?_mem_calledFuns fn hc))

theorem BorrowChecksITree.to_borrowChecksSem {E : Effect} {prog : Prog} {fnEnv : FnEnv E}
    {fd : FunDecl} {f_lean : FnLean E fd}
    (h : BorrowChecksITree prog fnEnv fd f_lean) :
    BorrowChecksSem prog fnEnv fd (wrapFnToSem fd f_lean) :=
  h

theorem BorrowChecksSemNested.congr_fnEnv {E : Effect} {prog : Prog} {fnEnv₀ fnEnv₁ : FnEnv E}
    {fd : FunDecl} {fnSem : FnSem E}
    (hcongr : ∀ fn, fd.body.callsFun? fn = Bool.true → fnEnv₁ fn = fnEnv₀ fn)
    (h : BorrowChecksSemNested prog fnEnv₀ fd fnSem) :
    BorrowChecksSemNested prog fnEnv₁ fd fnSem := by
  rcases h with ⟨absIds, A_ext, paramVals, Ω₀, S, K, e_body, hinit, heval, hrest⟩
  exact ⟨absIds, A_ext, paramVals, Ω₀, S, K, e_body, hinit, heval.congr_fnEnv hcongr, hrest⟩

theorem BorrowChecksITreeNested.congr_fnEnv {E : Effect} {prog : Prog} {fnEnv₀ fnEnv₁ : FnEnv E}
    {fd : FunDecl} {f_lean : FnLeanNested E fd}
    (hcongr : ∀ fn, fd.body.callsFun? fn = Bool.true → fnEnv₁ fn = fnEnv₀ fn)
    (h : BorrowChecksITreeNested prog fnEnv₀ fd f_lean) :
    BorrowChecksITreeNested prog fnEnv₁ fd f_lean :=
  BorrowChecksSemNested.congr_fnEnv hcongr h

theorem BorrowChecksITreeNested.congr_fnEnv_called {E : Effect} {prog : Prog} {fnEnv₀ fnEnv₁ : FnEnv E}
    {fd : FunDecl} {f_lean : FnLeanNested E fd}
    (h : ∀ fn ∈ fd.body.calledFuns, fnEnv₁ fn = fnEnv₀ fn)
    (hbc : BorrowChecksITreeNested prog fnEnv₀ fd f_lean) :
    BorrowChecksITreeNested prog fnEnv₁ fd f_lean :=
  hbc.congr_fnEnv (fun fn hc => h fn (fd.body.callsFun?_mem_calledFuns fn hc))

theorem BorrowChecksITreeNested.to_borrowChecksSemNested {E : Effect} {prog : Prog} {fnEnv : FnEnv E}
    {fd : FunDecl} {f_lean : FnLeanNested E fd}
    (h : BorrowChecksITreeNested prog fnEnv fd f_lean) :
    BorrowChecksSemNested prog fnEnv fd (wrapFnToSemNested fd f_lean) :=
  h

theorem BorrowChecksSemDag.congr_fnEnv {E : Effect} {prog : Prog} {fnEnv₀ fnEnv₁ : FnEnv E}
    {fd : FunDecl} {fnSem : FnSem E}
    (hcongr : ∀ fn, fd.body.callsFun? fn = Bool.true → fnEnv₁ fn = fnEnv₀ fn)
    (h : BorrowChecksSemDag prog fnEnv₀ fd fnSem) :
    BorrowChecksSemDag prog fnEnv₁ fd fnSem := by
  rcases h with ⟨absIds, A_ext, paramVals, Ω₀, S, K, e_body, hinit, heval, hrest⟩
  exact ⟨absIds, A_ext, paramVals, Ω₀, S, K, e_body, hinit, heval.congr_fnEnv hcongr, hrest⟩

theorem BorrowChecksITreeDag.congr_fnEnv {E : Effect} {prog : Prog} {fnEnv₀ fnEnv₁ : FnEnv E}
    {fd : FunDecl} {f_lean : FnLeanDag E fd}
    (hcongr : ∀ fn, fd.body.callsFun? fn = Bool.true → fnEnv₁ fn = fnEnv₀ fn)
    (h : BorrowChecksITreeDag prog fnEnv₀ fd f_lean) :
    BorrowChecksITreeDag prog fnEnv₁ fd f_lean :=
  BorrowChecksSemDag.congr_fnEnv hcongr h

theorem BorrowChecksITreeDag.congr_fnEnv_called {E : Effect} {prog : Prog} {fnEnv₀ fnEnv₁ : FnEnv E}
    {fd : FunDecl} {f_lean : FnLeanDag E fd}
    (h : ∀ fn ∈ fd.body.calledFuns, fnEnv₁ fn = fnEnv₀ fn)
    (hbc : BorrowChecksITreeDag prog fnEnv₀ fd f_lean) :
    BorrowChecksITreeDag prog fnEnv₁ fd f_lean :=
  hbc.congr_fnEnv (fun fn hc => h fn (fd.body.callsFun?_mem_calledFuns fn hc))

theorem BorrowChecksITreeDag.to_borrowChecksSemDag {E : Effect} {prog : Prog} {fnEnv : FnEnv E}
    {fd : FunDecl} {f_lean : FnLeanDag E fd}
    (h : BorrowChecksITreeDag prog fnEnv fd f_lean) :
    BorrowChecksSemDag prog fnEnv fd (wrapFnToSemDag fd f_lean) :=
  h

theorem BorrowChecksITreePanic.congr_fnEnv {E : Effect} {prog : Prog} {fnEnv₀ fnEnv₁ : FnEnv E}
    {fd : FunDecl} {f_lean : FnLeanPanic E fd}
    (hcongr : ∀ fn, fd.body.callsFun? fn = Bool.true → fnEnv₁ fn = fnEnv₀ fn)
    (h : BorrowChecksITreePanic prog fnEnv₀ fd f_lean) :
    BorrowChecksITreePanic prog fnEnv₁ fd f_lean :=
  BorrowChecksSem.congr_fnEnv hcongr h

theorem BorrowChecksITreePanic.congr_fnEnv_called {E : Effect} {prog : Prog} {fnEnv₀ fnEnv₁ : FnEnv E}
    {fd : FunDecl} {f_lean : FnLeanPanic E fd}
    (h : ∀ fn ∈ fd.body.calledFuns, fnEnv₁ fn = fnEnv₀ fn)
    (hbc : BorrowChecksITreePanic prog fnEnv₀ fd f_lean) :
    BorrowChecksITreePanic prog fnEnv₁ fd f_lean :=
  hbc.congr_fnEnv (fun fn hc => h fn (fd.body.callsFun?_mem_calledFuns fn hc))

theorem BorrowChecksITreePanic.to_borrowChecksSem {E : Effect} {prog : Prog} {fnEnv : FnEnv E}
    {fd : FunDecl} {f_lean : FnLeanPanic E fd}
    (h : BorrowChecksITreePanic prog fnEnv fd f_lean) :
    BorrowChecksSem prog fnEnv fd (wrapFnToSemPanic fd f_lean) :=
  h

theorem BorrowChecksITreePanicNested.congr_fnEnv {E : Effect} {prog : Prog} {fnEnv₀ fnEnv₁ : FnEnv E}
    {fd : FunDecl} {f_lean : FnLeanPanicNested E fd}
    (hcongr : ∀ fn, fd.body.callsFun? fn = Bool.true → fnEnv₁ fn = fnEnv₀ fn)
    (h : BorrowChecksITreePanicNested prog fnEnv₀ fd f_lean) :
    BorrowChecksITreePanicNested prog fnEnv₁ fd f_lean :=
  BorrowChecksSemNested.congr_fnEnv hcongr h

theorem BorrowChecksITreePanicNested.congr_fnEnv_called {E : Effect} {prog : Prog}
    {fnEnv₀ fnEnv₁ : FnEnv E} {fd : FunDecl} {f_lean : FnLeanPanicNested E fd}
    (h : ∀ fn ∈ fd.body.calledFuns, fnEnv₁ fn = fnEnv₀ fn)
    (hbc : BorrowChecksITreePanicNested prog fnEnv₀ fd f_lean) :
    BorrowChecksITreePanicNested prog fnEnv₁ fd f_lean :=
  hbc.congr_fnEnv (fun fn hc => h fn (fd.body.callsFun?_mem_calledFuns fn hc))

theorem BorrowChecksITreePanicNested.to_borrowChecksSemNested {E : Effect} {prog : Prog}
    {fnEnv : FnEnv E} {fd : FunDecl} {f_lean : FnLeanPanicNested E fd}
    (h : BorrowChecksITreePanicNested prog fnEnv fd f_lean) :
    BorrowChecksSemNested prog fnEnv fd (wrapFnToSemPanicNested fd f_lean) :=
  h

theorem BorrowChecksITreePanicDag.congr_fnEnv {E : Effect} {prog : Prog} {fnEnv₀ fnEnv₁ : FnEnv E}
    {fd : FunDecl} {f_lean : FnLeanPanicDag E fd}
    (hcongr : ∀ fn, fd.body.callsFun? fn = Bool.true → fnEnv₁ fn = fnEnv₀ fn)
    (h : BorrowChecksITreePanicDag prog fnEnv₀ fd f_lean) :
    BorrowChecksITreePanicDag prog fnEnv₁ fd f_lean :=
  BorrowChecksSemDag.congr_fnEnv hcongr h

theorem BorrowChecksITreePanicDag.congr_fnEnv_called {E : Effect} {prog : Prog}
    {fnEnv₀ fnEnv₁ : FnEnv E} {fd : FunDecl} {f_lean : FnLeanPanicDag E fd}
    (h : ∀ fn ∈ fd.body.calledFuns, fnEnv₁ fn = fnEnv₀ fn)
    (hbc : BorrowChecksITreePanicDag prog fnEnv₀ fd f_lean) :
    BorrowChecksITreePanicDag prog fnEnv₁ fd f_lean :=
  hbc.congr_fnEnv (fun fn hc => h fn (fd.body.callsFun?_mem_calledFuns fn hc))

theorem BorrowChecksITreePanicDag.to_borrowChecksSemDag {E : Effect} {prog : Prog}
    {fnEnv : FnEnv E} {fd : FunDecl} {f_lean : FnLeanPanicDag E fd}
    (h : BorrowChecksITreePanicDag prog fnEnv fd f_lean) :
    BorrowChecksSemDag prog fnEnv fd (wrapFnToSemPanicDag fd f_lean) :=
  h

end LeanDev.LLBCSharp
