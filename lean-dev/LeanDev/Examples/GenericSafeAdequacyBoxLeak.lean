import LeanDev.Examples.GenericSafeBoxLeakCallers
import LeanDev.Examples.NormITreeLhs
import LeanDev.UnsafeAutomation
import LeanDev.ITree.Iris.Tactics

/-!
# Parametric End-to-End `PL.Iris` Adequacy for Generic `Box::leak` Callers (`Examples/GenericSafeAdequacyBoxLeak.lean`)

Stage 4 end-to-end `_root_.Iris.ProgramLogic.adequate .NotStuck` return-value theorems
for both concrete closed callers in `Examples/GenericSafeBoxLeakCallers.lean`:
1. `mainLeakAndSwapInt_adequate` (`main_leak_and_swap_int` returning `0`)
2. `mainLeakAndSwapCell_adequate` (`main_leak_and_swap_cell` returning `0`)

Each theorem is parameterized over `f_sem_las : FnSem SpecE`, its `BorrowChecksSafeNested`
proof, and a tau/bind-insensitive `ITree.Iris.wp` functional specification.
-/

namespace LeanDev.LLBC.GenericSafeAdequacyBoxLeak

open LeanDev
open LeanDev.ITree LeanDev.ITree.Iris
open LeanDev.LLBC
open LeanDev.LLBCSharp
open LeanDev.LLBC.CellLib
open LeanDev.LLBC.UnsafeCellLib
open LeanDev.LLBC.GenericSafeBoxLeakCallers
open _root_.Iris _root_.Iris.BI _root_.Iris.ProofMode

/-! ## Section 1: Shared `SpecE` Linked-Program & Adequacy Wrapper -/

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

private def boxLeakBaseEnv (exts : List (ExternFunNested SpecE))
    (calleeName : String) (f_sem_callee : FnSem SpecE) : FnEnv SpecE :=
  fun nm =>
    match exts.find? (·.sig.name == nm) with
    | some ef => some ef.fSem
    | none => if nm == calleeName then some f_sem_callee else none

private noncomputable def boxLeakCallerLinkedProg
    (exts : List (ExternFunNested SpecE))
    (adtEnv : ∀ {hlc : HasLC} {GF : BundledGFunctors} [LLBC.Iris.LLBCBaseGS hlc GF],
      LLBC.Iris.SemAdtEnv hlc GF)
    (adtEnv_wf : ∀ {hlc : HasLC} {GF : BundledGFunctors} [LLBC.Iris.LLBCBaseGS hlc GF],
      LLBC.Iris.WellFormedSemAdtEnv (adtEnv (hlc := hlc) (GF := GF)))
    (callee : SafeFunDecl) (mainFd : LLBC.FunDecl)
    (f_sem_callee : FnSem SpecE) (f_sem_main : FnSem SpecE) : LinkedProgNested SpecE :=
  { externFuns := exts
    safeFuns := [callee, SafeFunDecl.ofDecl mainFd]
    safeFnEnv := fun nm =>
      if nm == callee.decl.name then some f_sem_callee
      else if nm == mainFd.name then some f_sem_main
      else none
    adtEnv := adtEnv
    adtEnv_wf := adtEnv_wf }

private theorem boxLeakCallerLinkedProg_safe_wf
    {exts : List (ExternFunNested SpecE)}
    {adtEnv : ∀ {hlc : HasLC} {GF : BundledGFunctors} [LLBC.Iris.LLBCBaseGS hlc GF],
      LLBC.Iris.SemAdtEnv hlc GF}
    {adtEnv_wf : ∀ {hlc : HasLC} {GF : BundledGFunctors} [LLBC.Iris.LLBCBaseGS hlc GF],
      LLBC.Iris.WellFormedSemAdtEnv (adtEnv (hlc := hlc) (GF := GF))}
    {callee : SafeFunDecl} {mainFd : LLBC.FunDecl}
    {f_sem_callee f_sem_main : FnSem SpecE}
    (hc : funDeclNestedSigWF callee.toSymbolicFunDecl = true)
    (hm : funDeclNestedSigWF (SafeFunDecl.ofDecl mainFd).toSymbolicFunDecl = true) :
    ∀ fd ∈ (boxLeakCallerLinkedProg exts adtEnv adtEnv_wf callee mainFd f_sem_callee f_sem_main).safeFuns,
      funDeclNestedSigWF fd.toSymbolicFunDecl = true := by
  intro fd hfd
  simp only [boxLeakCallerLinkedProg, List.mem_cons, List.not_mem_nil, or_false] at hfd
  rcases hfd with rfl | rfl <;> assumption

private theorem list_find?_eq_none_of_not_mem_map
    {α : Type _} {p : α → Bool} {l : List α} {name : String}
    {getName : α → String}
    (hp : ∀ a, p a = true → getName a = name)
    (hnot : name ∉ l.map getName) :
    l.find? p = none := by
  induction l with
  | nil => rfl
  | cons a tl ih =>
    simp only [List.map_cons, List.mem_cons, not_or] at hnot
    cases hpa : p a with
    | false =>
      simp only [List.find?, hpa]
      exact ih hnot.2
    | true =>
      exact False.elim (hnot.1 (hp a hpa).symm)

private theorem boxLeakCaller_adequate_of_wp
    {GF : BundledGFunctors} [LLBC.Iris.LLBCBaseGpreS .hasLC GF]
    (exts : List (ExternFunNested SpecE))
    (adtEnv : ∀ {hlc : HasLC} {GF' : BundledGFunctors} [LLBC.Iris.LLBCBaseGS hlc GF'],
      LLBC.Iris.SemAdtEnv hlc GF')
    (adtEnv_wf : ∀ {hlc : HasLC} {GF' : BundledGFunctors} [LLBC.Iris.LLBCBaseGS hlc GF'],
      LLBC.Iris.WellFormedSemAdtEnv (adtEnv (hlc := hlc) (GF' := GF')))
    (callee : SafeFunDecl) (mainFd : LLBC.FunDecl)
    (f_sem_callee : FnSem SpecE)
    (mainSem : FnEnv SpecE → FnSem SpecE)
    (n : Int)
    (hext_wf : ∀ ef ∈ exts, ef.WellFormed)
    (hcallee_wf : funDeclNestedSigWF callee.toSymbolicFunDecl = true)
    (hmain_wf : funDeclNestedSigWF (SafeFunDecl.ofDecl mainFd).toSymbolicFunDecl = true)
    (hnd_names : ([callee.decl.name, mainFd.name] ++ exts.map (·.sig.name)).Nodup)
    (hne : callee.decl.name ≠ mainFd.name)
    (hno_rec : mainFd.name ∉ (SafeFunDecl.ofDecl mainFd).toSymbolicFunDecl.body.calledFuns)
    (hbc_callee :
      let baseEnv := boxLeakBaseEnv exts callee.decl.name f_sem_callee
      let lp := boxLeakCallerLinkedProg exts adtEnv adtEnv_wf callee mainFd f_sem_callee (mainSem baseEnv)
      BorrowChecksSafeNested lp.toSymbolicProg lp.fnEnv callee.toSymbolicFunDecl f_sem_callee)
    (hbc_main :
      let baseEnv := boxLeakBaseEnv exts callee.decl.name f_sem_callee
      let lp := boxLeakCallerLinkedProg exts adtEnv adtEnv_wf callee mainFd f_sem_callee (mainSem baseEnv)
      BorrowChecksSafeNested lp.toSymbolicProg baseEnv (SafeFunDecl.ofDecl mainFd).toSymbolicFunDecl (mainSem baseEnv))
    (hparams : mainFd.sig.params = [] := by rfl)
    (hnb : (toSymbolicTy mainFd.sig.retTy).hasBorrows = false := by rfl)
    (hout : mainFd.sig.outlives = [] := by rfl)
    (Hinit : ∀ [LLBC.Iris.LLBCBaseGS .hasLC GF] (γt : LLBC.ThreadId),
      let baseEnv := boxLeakBaseEnv exts callee.decl.name f_sem_callee
      let lp := boxLeakCallerLinkedProg exts adtEnv adtEnv_wf callee mainFd f_sem_callee (mainSem baseEnv)
      let _ : LLBC.Iris.LLBCGS .hasLC GF := lpNestedGS lp;
      ⊢@{IProp GF} |={⊤}=>
        ∃ (MSpecs : LLBC.ThreadId → MagicSpecs GF SpecE),
          ⌜∀ ef ∈ lp.externFuns, ExternFnBodySoundNested .NotStuck MSpecs lp ef⌝ ∗
          ITree.Iris.wp (MSpecs γt) ⊤ (mainSem baseEnv []) (fun r => iprop(⌜r.1 = .lit (.int n)⌝))) :
    let baseEnv := boxLeakBaseEnv exts callee.decl.name f_sem_callee
    let lp := boxLeakCallerLinkedProg exts adtEnv adtEnv_wf callee mainFd f_sem_callee (mainSem baseEnv)
    _root_.Iris.ProgramLogic.adequate .NotStuck
      (PL.Iris.Expr.call mainFd.name [])
      (initPLProgRtState lp.toPLProg)
      (fun v _ => v = .val [.lit (.int n)]) := by
  intro baseEnv lp
  have hnd_all : (lp.allSigs.map (·.name)).Nodup := by
    simpa [lp, boxLeakCallerLinkedProg, LinkedProgNested.allSigs, LLBC.FunDecl.sig, Function.comp_def]
      using hnd_names
  have hnd_sigs := hnd_names
  have hcallee_not_ext : callee.decl.name ∉ exts.map (·.sig.name) := by
    intro hmem
    simp only [List.cons_append, List.nil_append, List.nodup_cons, List.mem_cons] at hnd_sigs
    exact hnd_sigs.1 (Or.inr hmem)
  have hmain_not_ext : mainFd.name ∉ exts.map (·.sig.name) := by
    intro hmem
    simp only [List.cons_append, List.nil_append, List.nodup_cons, List.mem_cons] at hnd_sigs
    exact hnd_sigs.2.1 hmem
  have hfind_callee_none : exts.find? (·.sig.name == callee.decl.name) = none :=
    list_find?_eq_none_of_not_mem_map (fun _ h => beq_iff_eq.mp h) hcallee_not_ext
  have hfind_main_none : exts.find? (·.sig.name == mainFd.name) = none :=
    list_find?_eq_none_of_not_mem_map (fun _ h => beq_iff_eq.mp h) hmain_not_ext
  have hbc : ∀ fd ∈ lp.safeFuns, ∃ f_sem, lp.fnEnv fd.decl.name = some f_sem ∧
      BorrowChecksSafeNested lp.toSymbolicProg lp.fnEnv fd.toSymbolicFunDecl f_sem := by
    intro fd hfd
    simp only [lp, boxLeakCallerLinkedProg, List.mem_cons, List.not_mem_nil, _root_.or_false] at hfd
    rcases hfd with rfl | rfl
    · exact ⟨f_sem_callee, by simp [lp, boxLeakCallerLinkedProg, LinkedProgNested.fnEnv, hfind_callee_none], hbc_callee⟩
    · refine ⟨mainSem baseEnv, by simp [lp, boxLeakCallerLinkedProg, LinkedProgNested.fnEnv, hfind_main_none, hne.symm], ?_⟩
      refine borrowChecksSafeNested_congr_fnEnv (fun fn hmem => ?_) hbc_main
      have hfn_ne : fn ≠ mainFd.name := fun heq => hno_rec (heq ▸ hmem)
      simp only [lp, boxLeakCallerLinkedProg, LinkedProgNested.fnEnv, baseEnv, boxLeakBaseEnv]
      cases hfind : exts.find? (·.sig.name == fn) with
      | none => simp [hfn_ne]
      | some _ => rfl
  refine pl_adequate_lit_of_linkedProgNested_wp_gen (GF := GF) (lp := lp)
    hnd_all hext_wf hbc (.int n)
    (sig := mainFd.sig)
    (by simp [lp, LinkedProgNested.findSig?, boxLeakCallerLinkedProg, LinkedProgNested.allSigs,
      LLBC.FunDecl.sig, beq_false_of_ne hne])
    hparams hnb (f_sem := mainSem baseEnv)
    (by simp [lp, boxLeakCallerLinkedProg, LinkedProgNested.fnEnv, hfind_main_none, hne.symm])
    (fun [_] γt => ?_) hout
  let _ : LLBC.Iris.LLBCGS .hasLC GF := lpNestedGS lp
  have hsafe : ∀ (MSpecs : LLBC.ThreadId → MagicSpecs GF SpecE),
      SafeFnBodySoundNestedProp .NotStuck GF lp MSpecs :=
    fun MSpecs => safeFnBodySoundNestedProp_of_stage1b MSpecs hext_wf
      (boxLeakCallerLinkedProg_safe_wf hcallee_wf hmain_wf) hbc
  istart
  imod (Hinit γt) with ⟨%MSpecs, %hext, Hwp⟩
  imodintro
  iexists MSpecs
  isplitl []
  · ipureintro; exact ⟨hsafe MSpecs, hext⟩
  · iexact Hwp

/-! ## Section 2: `mainLeakAndSwapInt_adequate` (`Int`) -/

noncomputable def mainLeakAndSwapIntLinkedProg (f_sem_las : FnSem SpecE) : LinkedProgNested SpecE :=
  let baseEnv := boxLeakBaseEnv boxLeakIntExterns "leak_and_swap" f_sem_las
  boxLeakCallerLinkedProg boxLeakIntExterns
    (fun {_ _ _} => LLBC.Iris.SemAdtEnv.empty)
    (fun {_ _ _} => LLBC.Iris.WellFormedSemAdtEnv.empty)
    leakAndSwapIntSafeDecl mainLeakAndSwapIntDecl f_sem_las (mainLeakAndSwapIntSem baseEnv)

theorem mainLeakAndSwapInt_adequate (f_sem_las : FnSem SpecE)
    (hbc_las : BorrowChecksSafeNested (mainLeakAndSwapIntLinkedProg f_sem_las).toSymbolicProg
      (mainLeakAndSwapIntLinkedProg f_sem_las).fnEnv leakAndSwapIntSafeDecl.toSymbolicFunDecl f_sem_las)
    (hwp_las : ∀ [_root_.Iris.InvGS_gen .hasLC LLBC.Iris.LLBCS] (MSpec : MagicSpecs LLBC.Iris.LLBCS SpecE)
      (vx vy : Int),
      ⊢@{IProp LLBC.Iris.LLBCS}
        ITree.Iris.wp MSpec ⊤ (f_sem_las [.lit (.int vx), .lit (.int vy)]) (fun r => iprop(
          ⌜r.1 = .lit (.int vy)⌝ ∗
          ∃ back, ⌜r.2 = [back]⌝ ∗
            (∀ w : Int, ITree.Iris.wp MSpec ⊤ (back [.lit (.int w)])
              (fun outs => iprop(⌜outs = []⌝)))))) :
    _root_.Iris.ProgramLogic.adequate .NotStuck
      (PL.Iris.Expr.call "main_leak_and_swap_int" [])
      (initPLProgRtState (mainLeakAndSwapIntLinkedProg f_sem_las).toPLProg)
      (fun v _ => v = .val [.lit (.int 0)]) := by
  refine boxLeakCaller_adequate_of_wp (GF := LLBC.Iris.LLBCS) boxLeakIntExterns
    (fun {_ _ _} => LLBC.Iris.SemAdtEnv.empty)
    (fun {_ _ _} => LLBC.Iris.WellFormedSemAdtEnv.empty)
    leakAndSwapIntSafeDecl mainLeakAndSwapIntDecl f_sem_las mainLeakAndSwapIntSem 0
    boxLeakIntExterns_wf leakAndSwapIntSafeDecl_wf mainLeakAndSwapIntDecl_wf
    (by decide) (by decide) (by decide) hbc_las
    (mainLeakAndSwapInt_borrowChecksSafeNested _)
    (Hinit := fun [_] γt => ?_)
  imodintro
  iexists (fun _ => MagicSpecs.empty)
  isplitl []
  · ipureintro
    exact boxLeakIntExterns_sound (fun _ h => h)
      (by
        simpa [boxLeakCallerLinkedProg, LinkedProgNested.allSigs, LLBC.FunDecl.sig, Function.comp_def] using
          (by decide :
            ([leakAndSwapIntSafeDecl.decl.name, mainLeakAndSwapIntDecl.name] ++
              boxLeakIntExterns.map (·.sig.name)).Nodup)) _
  · istart
    unfold mainLeakAndSwapIntSem
    conv => arg 2; arg 3; congr; · cbv
    dsimp only [Option.get]
    conv => arg 2; arg 3; norm_itree_lhs
    wp_step_later
    wp_bind
    iapply (wpWith_wand (MSpecs := MagicSpecs.empty) (M := ⊤) (Φ_panic := iprop(False))
      (Φ₁ := fun r => iprop(⌜r.1 = .lit (.int 42)⌝ ∗
        ∃ back, ⌜r.2 = [back]⌝ ∗
          (∀ w : Int, ITree.Iris.wp MagicSpecs.empty ⊤ (back [.lit (.int w)])
            (fun outs => iprop(⌜outs = []⌝))))))
    · iintro %res ⟨%hres, %back, %hbacks, Hback⟩
      rcases res with ⟨rv, bs⟩
      dsimp only at hres hbacks
      subst hres; subst hbacks
      conv => arg 2; arg 3; norm_itree_lhs
      try wp_val
      wp_bind
      ispecialize Hback $$ %(42 : Int)
      iapply (wpWith_wand (MSpecs := MagicSpecs.empty) (M := ⊤) (Φ_panic := iprop(False))
        (Φ₁ := fun outs => iprop(⌜outs = []⌝))) $$ [] Hback
      iintro %outs %houts
      subst houts
      conv => arg 2; arg 3; norm_itree_lhs
      try wp_val
    · iapply (hwp_las MagicSpecs.empty 10 42)

/-! ## Section 3: `mainLeakAndSwapCell_adequate` (`Cell<Int>`) -/

private theorem cellNew_int_fSem_eq (n : Int) (name : String) :
    wrapFnToSem (cellNewSigOf .int name).toSymbolicStub (cellNewFnOf .int name) [.lit (.int n)] =
      ITree.bind (SpecE.call "cell" "new" [.lit (.int n)]
        (.data (.adt "Cell" .nat)) (some (1, .bot .int)))
        (fun cid => ITree.ret (.adt "Cell" (.nat cid), [])) := rfl

private theorem wp_cellNew_int_fSem {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] [_root_.Iris.InvGS_gen hlc GF] [CellGpreS GF]
    {MSpec : MagicSpecs GF SpecE} {γt : LLBC.ThreadId}
    (hc : CellMagicSpecsIn γt MSpec) {M : CoPset} {Φ_panic : IProp GF}
    (n : Int) (name : String)
    (Q : LLBC.DataVal × List (LLBCSharp.BackClosure SpecE) → IProp GF) :
    ⊢@{IProp GF}
      (∀ cid : Nat, cellModel cid (.lit (.int n)) -∗ Q (.adt "Cell" (.nat cid), [])) -∗
      wpWith MSpec M Φ_panic
        (wrapFnToSem (cellNewSigOf .int name).toSymbolicStub (cellNewFnOf .int name) [.lit (.int n)]) Q := by
  iintro HQ
  rw [cellNew_int_fSem_eq, wpWith_bind_eq]
  have h1 := wp_cell_new_trigger (hlc := hlc) (GF := GF) hc (M := M) (Φ_panic := Φ_panic) .int n
  dsimp only [toSymbolicTy, toDataVal] at h1
  rw [SpecE.call]
  ihave H1 := h1
  iapply (wpWith_wand (MSpecs := MSpec) (M := M)) $$ [HQ] H1
  iintro %cid Hmod
  rw [wpWith_ret]; imodintro
  iapply HQ $$ Hmod

private theorem cellGet_int_fSem_eq (hnb : (toSymbolicTy .int).hasBorrows = Bool.false)
    (cid : Nat) (name : String) :
    wrapFnToSem (cellGetSigOf .int name).toSymbolicStub (cellGetFnOf .int hnb name) [.adt "Cell" (.nat cid)] =
      ITree.bind (ITree.bind (SpecE.call "cell" "get" [.adt "Cell" (.nat cid)]
        (.data .int) (some (1, .bot .int))) (fun z => .ret (dataToEraseTy .int z)))
        (fun res => ITree.ret (.lit (.int res), [])) := rfl

private theorem wp_cellGet_int_fSem {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] [_root_.Iris.InvGS_gen hlc GF] [CellGpreS GF]
    {MSpec : MagicSpecs GF SpecE} {γt : LLBC.ThreadId}
    (hc : CellMagicSpecsIn γt MSpec) {M : CoPset} {Φ_panic : IProp GF}
    (hnb : (toSymbolicTy .int).hasBorrows = Bool.false)
    (cid : Nat) (n : Int) (name : String)
    (Q : LLBC.DataVal × List (LLBCSharp.BackClosure SpecE) → IProp GF) :
    ⊢@{IProp GF}
      cellModel cid (.lit (.int n)) -∗
      (cellModel cid (.lit (.int n)) -∗ Q (.lit (.int n), [])) -∗
      wpWith MSpec M Φ_panic
        (wrapFnToSem (cellGetSigOf .int name).toSymbolicStub (cellGetFnOf .int hnb name) [.adt "Cell" (.nat cid)]) Q := by
  iintro Hmod HQ
  rw [cellGet_int_fSem_eq hnb, wpWith_bind_eq, wpWith_bind_eq]
  have h1 := wp_cell_get_trigger (hlc := hlc) (GF := GF) hc (M := M) (Φ_panic := Φ_panic)
    .int .int cid n
  dsimp only [toSymbolicTy, eraseTyData, toDataVal, fromDataValD] at h1
  rw [SpecE.call]
  ihave H1 := h1 $$ Hmod
  iapply (wpWith_wand (MSpecs := MSpec) (M := M)) $$ [HQ] H1
  iintro %z ⟨%hz, Hmod'⟩
  rw [hz]
  simp only [dataToEraseTy, ofDataValD, Option.getD]
  rw [wpWith_ret]; imodintro
  rw [wpWith_ret]; imodintro
  iapply HQ $$ Hmod'

noncomputable def mainLeakAndSwapCellLinkedProg (f_sem_las : FnSem SpecE) : LinkedProgNested SpecE :=
  let baseEnv := boxLeakBaseEnv boxLeakCellExterns "leak_and_swap" f_sem_las
  boxLeakCallerLinkedProg boxLeakCellExterns
    (fun {_ _ _} => cellAdtEnvOrEmpty)
    (fun {_ _ _} => cellAdtEnvOrEmpty_wf)
    leakAndSwapCellIntSafeDecl mainLeakAndSwapCellDecl f_sem_las (mainLeakAndSwapCellSem baseEnv)

theorem mainLeakAndSwapCell_adequate (f_sem_las : FnSem SpecE)
    (hbc_las : BorrowChecksSafeNested (mainLeakAndSwapCellLinkedProg f_sem_las).toSymbolicProg
      (mainLeakAndSwapCellLinkedProg f_sem_las).fnEnv leakAndSwapCellIntSafeDecl.toSymbolicFunDecl f_sem_las)
    (hwp_las : ∀ [_root_.Iris.InvGS_gen .hasLC CellS] (MSpec : MagicSpecs CellS SpecE)
      (cid₁ cid₂ : Nat),
      ⊢@{IProp CellS}
        ITree.Iris.wp MSpec ⊤
          (f_sem_las [.adt "Cell" (.nat cid₁), .adt "Cell" (.nat cid₂)]) (fun r => iprop(
          ⌜r.1 = .adt "Cell" (.nat cid₂)⌝ ∗
          ∃ back, ⌜r.2 = [back]⌝ ∗
            (∀ w : Nat, ITree.Iris.wp MSpec ⊤ (back [.adt "Cell" (.nat w)])
              (fun outs => iprop(⌜outs = []⌝)))))) :
    _root_.Iris.ProgramLogic.adequate .NotStuck
      (PL.Iris.Expr.call "main_leak_and_swap_cell" [])
      (initPLProgRtState (mainLeakAndSwapCellLinkedProg f_sem_las).toPLProg)
      (fun v _ => v = .val [.lit (.int 0)]) := by
  refine boxLeakCaller_adequate_of_wp (GF := CellS) boxLeakCellExterns
    (fun {_ _ _} => cellAdtEnvOrEmpty)
    (fun {_ _ _} => cellAdtEnvOrEmpty_wf)
    leakAndSwapCellIntSafeDecl mainLeakAndSwapCellDecl f_sem_las mainLeakAndSwapCellSem 0
    boxLeakCellExterns_wf leakAndSwapCellIntSafeDecl_wf mainLeakAndSwapCellDecl_wf
    (by decide) (by decide) (by decide) hbc_las
    (mainLeakAndSwapCell_borrowChecksSafeNested _)
    (Hinit := fun [_] γt => ?_)
  let lp := mainLeakAndSwapCellLinkedProg f_sem_las
  let _ : LLBC.Iris.LLBCGS .hasLC CellS := lpNestedGS lp
  let hCell : Nonempty (CellGpreS CellS) := ⟨instCellGpreS_CellS⟩
  letI : CellGpreS CellS := Classical.choice hCell
  let MSpecs : LLBC.ThreadId → MagicSpecs CellS SpecE := fun t => cellMagicSpecs t
  have hnd_lp : (lp.allSigs.map (·.name)).Nodup := by
    simpa [lp, mainLeakAndSwapCellLinkedProg, boxLeakCallerLinkedProg, LinkedProgNested.allSigs,
      LLBC.FunDecl.sig, Function.comp_def] using
      (by decide :
        ([leakAndSwapCellIntSafeDecl.decl.name, mainLeakAndSwapCellDecl.name] ++
          boxLeakCellExterns.map (·.sig.name)).Nodup)
  have hadt : HasCellAdtEnv (hlc := .hasLC) (GF := CellS)
      (lp.adtEnv (hlc := .hasLC) (GF := CellS)) :=
    cellAdtEnvOrEmpty_hasCellAdtEnv hCell
  have hext : ∀ ef ∈ lp.externFuns,
      @ExternFnBodySoundNested .hasLC .NotStuck CellS _ SpecE MSpecs lp ef :=
    boxLeakCellExterns_sound (GF := CellS) (fun _ h => h) hnd_lp hadt
      (fun t => hasCellMagicSpecs_self t)
  imodintro
  iexists MSpecs
  isplitl []
  · ipureintro; exact hext
  · istart
    unfold mainLeakAndSwapCellSem
    conv => arg 2; arg 3; congr; · cbv
    dsimp only [Option.get, ITree.Iris.wp, MSpecs]
    step_wp_itree
    rw [wpWith_later]; imodintro; inext
    rw [wpWith_bind_eq]
    iapply (wp_cellNew_int_fSem (cellMagicSpecsIn_self γt) 10 "cell_new" (M := ⊤) (Φ_panic := iprop(False)))
    iintro %cid₁ Hmod₁
    step_wp_itree
    rw [wpWith_later]; imodintro; inext
    rw [wpWith_bind_eq]
    iapply (wp_cellNew_int_fSem (cellMagicSpecsIn_self γt) 42 "cell_new" (M := ⊤) (Φ_panic := iprop(False)))
    iintro %cid₂ Hmod₂
    step_wp_itree
    rw [wpWith_later]; imodintro; inext
    rw [wpWith_bind_eq]
    iapply (wpWith_wand (MSpecs := cellMagicSpecs γt) (M := ⊤) (Φ_panic := iprop(False))
      (Φ₁ := fun r => iprop(⌜r.1 = .adt "Cell" (.nat cid₂)⌝ ∗
        ∃ back, ⌜r.2 = [back]⌝ ∗
          (∀ w : Nat, ITree.Iris.wp (cellMagicSpecs γt) ⊤ (back [.adt "Cell" (.nat w)])
            (fun outs => iprop(⌜outs = []⌝)))))) $$ [Hmod₁ Hmod₂]
    · iintro %res ⟨%hres, %back, %hbacks, Hback⟩
      rcases res with ⟨rv, bs⟩
      dsimp only at hres hbacks
      subst hres; subst hbacks
      step_wp_itree
      rw [wpWith_later]; imodintro; inext
      rw [wpWith_bind_eq]
      iapply (wp_cellGet_int_fSem (cellMagicSpecsIn_self γt) rfl cid₂ 42 "cell_get" (M := ⊤) (Φ_panic := iprop(False)))
        $$ Hmod₂
      iintro Hmod₂'
      step_wp_itree
      rw [wpWith_bind_eq]
      ispecialize Hback $$ %cid₂
      iapply (wpWith_wand (MSpecs := cellMagicSpecs γt) (M := ⊤) (Φ_panic := iprop(False))
        (Φ₁ := fun outs => iprop(⌜outs = []⌝))) $$ [] Hback
      iintro %outs %houts
      subst houts
      step_wp_itree
    · iapply (hwp_las (cellMagicSpecs γt) cid₁ cid₂)

end LeanDev.LLBC.GenericSafeAdequacyBoxLeak
