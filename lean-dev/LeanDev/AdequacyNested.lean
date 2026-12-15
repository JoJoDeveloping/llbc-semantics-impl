/-
  Signature-Inferred Nested / DAG Adequacy & Extern Companions (`AdequacyNested`).

  Provides `ExternFunNested.inferOf` plus whole-program `LLBC.Prog` Iris `.NotStuck` adequacy
  and `ProgFnSpecsNested` wrappers consuming `#compile_llbc_prog` outputs directly over
  `SafeProg.inferOfProg prog` / `LLBCSharp.toSymbolicProg prog`.
-/
import LeanDev.LinkedProgNested
import LeanDev.Translation.InferRemSlots
import LeanDev.Adequacy
import LeanDev.LinkedProgNestedAdequacy

namespace LeanDev

section

open _root_.Iris _root_.Iris.BI _root_.Iris.ProofMode
open LeanDev.ITree (Effect ITree BaseE EmptyE)
open LeanDev.ITree.Iris (MagicSpecs HasMagicSpecs wpPure wpPureWithAbort wpWithAbort
  wpMWithFail wpWithAbort_bind_eq wpWithAbort_catchUnwind_eq wpWithAbort_ret wpWithAbort_wand_fupd)
open LeanDev.LLBCSharp.IrisWP

/-! ## 1. `ExternFunNested` Constructors -/

/-- Build an `ExternFunNested Eff` from `(sig, plDecl, fSem)` (residual slots are inferred
    automatically from `sig` in `ExternFunNested.toSymbolicStub`). -/
abbrev ExternFunNested.inferOf {Eff : Effect} (sig : LLBC.FunSig) (plDecl : PL.FunDecl)
    (fSem : LLBCSharp.FnSem Eff) : ExternFunNested Eff :=
  { sig := sig, plDecl := plDecl, fSem := fSem }

@[simp] theorem ExternFunNested.inferOf_sig {Eff : Effect} (sig : LLBC.FunSig)
    (plDecl : PL.FunDecl) (fSem : LLBCSharp.FnSem Eff) :
    (ExternFunNested.inferOf sig plDecl fSem).sig = sig := rfl
@[simp] theorem ExternFunNested.inferOf_plDecl {Eff : Effect} (sig : LLBC.FunSig)
    (plDecl : PL.FunDecl) (fSem : LLBCSharp.FnSem Eff) :
    (ExternFunNested.inferOf sig plDecl fSem).plDecl = plDecl := rfl
@[simp] theorem ExternFunNested.inferOf_fSem {Eff : Effect} (sig : LLBC.FunSig)
    (plDecl : PL.FunDecl) (fSem : LLBCSharp.FnSem Eff) :
    (ExternFunNested.inferOf sig plDecl fSem).fSem = fSem := rfl

/-! ## 2. Pure Borrow-Checking & Soundness Bridges for `LLBC.Prog` -/

private abbrev ofDeclProg (prog : LLBC.Prog) : LLBCSharp.SafeProg :=
  prog.map (fun d => LLBCSharp.SafeFunDecl.ofDecl d)

private abbrev pureSafeLp (sprog : LLBCSharp.SafeProg) (fnEnv : LLBCSharp.FnEnv EmptyE) :
    LinkedProgNested EmptyE :=
  { externFuns := [], safeFuns := sprog, safeFnEnv := fnEnv }

private theorem nodup_inferOfProg {prog : LLBC.Prog}
    (hnodup : (prog.map LLBC.FunDecl.name).Nodup) :
    ((LLBCSharp.SafeProg.inferOfProg prog).map fun s => s.decl.name).Nodup := by
  simpa [LLBCSharp.SafeProg.inferOfProg, LLBCSharp.SafeFunDecl.inferOfDecl,
    List.map_map, Function.comp_def] using hnodup

private theorem borrowChecksSafeNested_of_llbc_dag_core {Eff : Effect} {prog : LLBC.Prog}
    {fnEnv : LLBCSharp.FnEnv Eff}
    (hbc : ∀ d ∈ (LLBCSharp.SafeProg.inferOfProg prog).toSymbolicProg, ∃ f_sem,
      fnEnv d.name = some f_sem ∧
      (LLBCSharp.BorrowChecksSem (LLBCSharp.SafeProg.inferOfProg prog).toSymbolicProg fnEnv d f_sem ∨
       LLBCSharp.BorrowChecksSemNested (LLBCSharp.SafeProg.inferOfProg prog).toSymbolicProg fnEnv d f_sem ∨
       (d.isNested2SigBool = Bool.false ∧
        LLBCSharp.BorrowChecksSemDag (LLBCSharp.SafeProg.inferOfProg prog).toSymbolicProg fnEnv d f_sem))) :
    ∀ d ∈ LLBCSharp.SafeProg.inferOfProg prog, ∃ f_sem, fnEnv d.decl.name = some f_sem ∧
      BorrowChecksSafeNested (LLBCSharp.SafeProg.inferOfProg prog).toSymbolicProg fnEnv
        d.toSymbolicFunDecl f_sem := by
  intro d hd
  obtain ⟨f_sem, hfind, h1 | h2 | ⟨hnot1b, h3⟩⟩ := hbc d.toSymbolicFunDecl (List.mem_map_of_mem hd)
  · exact ⟨f_sem, hfind, borrowChecksSafeNested_of_flat_compiled h1⟩
  · exact ⟨f_sem, hfind, borrowChecksSafeNested_of_nested_compiled h2⟩
  · exact ⟨f_sem, hfind, borrowChecksSafeNested_of_dag_compiled hnot1b h3⟩

private theorem borrowChecksSafeNested_of_llbc_nested_prog {Eff : Effect} {prog : LLBC.Prog}
    {fnEnv : LLBCSharp.FnEnv Eff}
    (hbc : ∀ d ∈ (LLBCSharp.SafeProg.inferOfProg prog).toSymbolicProg, ∃ f_sem,
      fnEnv d.name = some f_sem ∧
      LLBCSharp.BorrowChecksSemNested (LLBCSharp.SafeProg.inferOfProg prog).toSymbolicProg
        fnEnv d f_sem) :
    ∀ d ∈ LLBCSharp.SafeProg.inferOfProg prog, ∃ f_sem, fnEnv d.decl.name = some f_sem ∧
      BorrowChecksSafeNested (LLBCSharp.SafeProg.inferOfProg prog).toSymbolicProg fnEnv
        d.toSymbolicFunDecl f_sem := by
  intro d hd
  obtain ⟨f_sem, hfind, h⟩ := hbc d.toSymbolicFunDecl (List.mem_map_of_mem hd)
  exact ⟨f_sem, hfind, borrowChecksSafeNested_of_nested_compiled h⟩

private theorem safeFnBodySound_of_safeProg_dag
    {sprog : LLBCSharp.SafeProg} {fnEnv : LLBCSharp.FnEnv EmptyE}
    (hsig : ∀ d ∈ sprog, funDeclDagSigWF d.toSymbolicFunDecl = Bool.true)
    (hbc : ∀ d ∈ sprog, ∃ f_sem, fnEnv d.decl.name = some f_sem ∧
      BorrowChecksSafeNested sprog.toSymbolicProg fnEnv d.toSymbolicFunDecl f_sem) :
    ∀ [LLBC.Iris.LLBCBaseGS .hasLC LLBC.Iris.LLBCS],
      SafeFnBodySoundNestedProp .NotStuck LLBC.Iris.LLBCS (pureSafeLp sprog fnEnv)
        (fun _ => MagicSpecs.empty (hlc := .hasLC) (GF := LLBC.Iris.LLBCS)) := by
  intro _inst
  refine safeFnBodySoundNestedProp_of_dag _ (fun _ h => nomatch h) hsig fun d hd => ?_
  have hsym : (pureSafeLp sprog fnEnv).toSymbolicProg = sprog.toSymbolicProg := by
    simp [LinkedProgNested.toSymbolicProg]
  rw [hsym]; exact hbc d hd

private theorem safeFnBodySound_of_safeProg_stage1b
    {sprog : LLBCSharp.SafeProg} {fnEnv : LLBCSharp.FnEnv EmptyE}
    (hsig : ∀ d ∈ sprog, funDeclNestedSigWF d.toSymbolicFunDecl = Bool.true)
    (hbc : ∀ d ∈ sprog, ∃ f_sem, fnEnv d.decl.name = some f_sem ∧
      BorrowChecksSafeNested sprog.toSymbolicProg fnEnv d.toSymbolicFunDecl f_sem) :
    ∀ [LLBC.Iris.LLBCBaseGS .hasLC LLBC.Iris.LLBCS],
      SafeFnBodySoundNestedProp .NotStuck LLBC.Iris.LLBCS (pureSafeLp sprog fnEnv)
        (fun _ => MagicSpecs.empty (hlc := .hasLC) (GF := LLBC.Iris.LLBCS)) := by
  intro _inst
  refine safeFnBodySoundNestedProp_of_stage1b _ (fun _ h => nomatch h) hsig fun d hd => ?_
  have hsym : (pureSafeLp sprog fnEnv).toSymbolicProg = sprog.toSymbolicProg := by
    simp [LinkedProgNested.toSymbolicProg]
  rw [hsym]; exact hbc d hd

/-! ## 3. Whole-Program `LLBC.Prog` Adequacy & `ProgFnSpecsNested` Wrappers -/

/-- Whole-program `LLBC.Prog` Stage 2b DAG `.NotStuck` adequacy consuming `#compile_llbc_prog`'s
    `BorrowChecksSem ∨ BorrowChecksSemNested ∨ (isNested2SigBool = false ∧ BorrowChecksSemDag)`
    directly over `(SafeProg.inferOfProg prog).toSymbolicProg` (allowing mixed Stage 1a + 1b + 2b
    declarations in a single `LLBC.Prog`). -/
theorem pl_adequate_int_of_llbc_dag_itree_wp
    {prog : LLBC.Prog} {fnEnv : LLBCSharp.FnEnv EmptyE} {fd : LLBC.FunDecl} (n : Int)
    (f_main : Unit → ITree (BaseE ⊕ₑ EmptyE) Int)
    (hbc : ∀ d ∈ (LLBCSharp.SafeProg.inferOfProg prog).toSymbolicProg, ∃ f_sem,
      fnEnv d.name = some f_sem ∧
      (LLBCSharp.BorrowChecksSem (LLBCSharp.SafeProg.inferOfProg prog).toSymbolicProg fnEnv d f_sem ∨
       LLBCSharp.BorrowChecksSemNested (LLBCSharp.SafeProg.inferOfProg prog).toSymbolicProg fnEnv d f_sem ∨
       (d.isNested2SigBool = Bool.false ∧
        LLBCSharp.BorrowChecksSemDag (LLBCSharp.SafeProg.inferOfProg prog).toSymbolicProg fnEnv d f_sem)))
    (hmem : fd ∈ prog) {f_sem : LLBCSharp.FnSem EmptyE} (hfind_sem : fnEnv fd.name = some f_sem)
    {k_ret : Int ⊕ PUnit → ITree (BaseE ⊕ₑ EmptyE) (LLBCSharp.FnOutcome EmptyE)}
    (hsem_eq : f_sem [] = ITree.bind (f_main ()).catchUnwind k_ret)
    (hwp : ∀ [_root_.Iris.InvGS_gen .hasLC LLBC.Iris.LLBCS],
      ⊢@{IProp LLBC.Iris.LLBCS} wpPure ⊤ (f_main ()) (fun r => iprop(⌜r = n⌝)))
    (hnodup : (prog.map LLBC.FunDecl.name).Nodup := by decide)
    (hsig : ∀ d ∈ LLBCSharp.SafeProg.inferOfProg prog,
      funDeclDagSigWF d.toSymbolicFunDecl = Bool.true := by decide)
    (hparams : fd.params = [] := by rfl) (hret : fd.retTy = .int := by rfl)
    (hout : fd.outlives = [] := by rfl)
    (hk_inl : ∀ m, k_ret (.inl m) = .ret (.inl (.lit (.int m), [])) := by intro _; rfl) :
    _root_.Iris.ProgramLogic.adequate .NotStuck (PL.Iris.Expr.call fd.name [])
      (initPLProgRtState (PL.compileProg prog)) (fun v _ => v = .val [.lit (.int n)]) := by
  have hbc_safe := borrowChecksSafeNested_of_llbc_dag_core hbc
  rw [← LLBCSharp.SafeProg.toLLBCProg_inferOfProg prog]
  exact pl_adequate_int_of_borrowChecksNested_itree_wp
    (prog := LLBCSharp.SafeProg.inferOfProg prog) (fd := LLBCSharp.SafeFunDecl.inferOfDecl fd)
    n f_main (nodup_inferOfProg hnodup) hbc_safe (safeFnBodySound_of_safeProg_dag hsig hbc_safe)
    (List.mem_map_of_mem hmem) hparams hret hfind_sem hsem_eq hwp hout hk_inl

/-- Unwind- and abort-tolerant Stage 2b DAG `LLBC.Prog` `.NotStuck` adequacy for a plain-returning
    0-parameter entry point `fd` (`allowUnwind`, `allowAbort`, `φ`). -/
theorem pl_safe_allow_unwind_abort_of_llbc_dag_itree_wp
    {prog : LLBC.Prog} {fnEnv : LLBCSharp.FnEnv EmptyE} {fd : LLBC.FunDecl}
    (allowUnwind allowAbort : Prop)
    {α : Type} (toDv : α → LLBCSharp.DataVal) (φ : α → Prop)
    (f_main : Unit → ITree (BaseE ⊕ₑ EmptyE) α)
    (hbc : ∀ d ∈ (LLBCSharp.SafeProg.inferOfProg prog).toSymbolicProg, ∃ f_sem,
      fnEnv d.name = some f_sem ∧
      (LLBCSharp.BorrowChecksSem (LLBCSharp.SafeProg.inferOfProg prog).toSymbolicProg fnEnv d f_sem ∨
       LLBCSharp.BorrowChecksSemNested (LLBCSharp.SafeProg.inferOfProg prog).toSymbolicProg fnEnv d f_sem ∨
       (d.isNested2SigBool = Bool.false ∧
        LLBCSharp.BorrowChecksSemDag (LLBCSharp.SafeProg.inferOfProg prog).toSymbolicProg fnEnv d f_sem)))
    (hmem : fd ∈ prog) {f_sem : LLBCSharp.FnSem EmptyE} (hfind_sem : fnEnv fd.name = some f_sem)
    {k_ret : α ⊕ PUnit → ITree (BaseE ⊕ₑ EmptyE) (LLBCSharp.FnOutcome EmptyE)}
    (hsem_eq : f_sem [] = ITree.bind (f_main ()).catchUnwind k_ret)
    (hwp : ∀ [_root_.Iris.InvGS_gen .hasLC LLBC.Iris.LLBCS],
      ⊢@{IProp LLBC.Iris.LLBCS}
        wpPureWithAbort ⊤ iprop(⌜allowUnwind⌝) iprop(⌜allowAbort⌝) (f_main ())
          (fun x => iprop(⌜φ x⌝)))
    (hnodup : (prog.map LLBC.FunDecl.name).Nodup := by decide)
    (hsig : ∀ d ∈ LLBCSharp.SafeProg.inferOfProg prog,
      funDeclDagSigWF d.toSymbolicFunDecl = Bool.true := by decide)
    (hparams : fd.params = [] := by rfl)
    (hnb : (LLBCSharp.toSymbolicTy fd.retTy).hasBorrows = Bool.false := by rfl)
    (hout : fd.outlives = [] := by rfl)
    (hk_inl : ∀ x, k_ret (.inl x) = .ret (.inl (toDv x, [])) := by intro _; rfl)
    (hk_inr : k_ret (.inr ()) = .ret (.inr []) := by rfl) :
    _root_.Iris.ProgramLogic.adequate .NotStuck (PL.Iris.Expr.call fd.name [])
      (initPLProgRtState (PL.compileProg prog))
      (fun v _ => PLCallPostITreePlainSig fd.sig (fun dv => ∃ x, dv = toDv x ∧ φ x) v ∨
        (allowUnwind ∧ v = .eff .panic) ∨
        (allowAbort ∧ v = .eff .abort)) := by
  let sprog := LLBCSharp.SafeProg.inferOfProg prog
  let lp := pureSafeLp sprog fnEnv
  have hbc_safe := borrowChecksSafeNested_of_llbc_dag_core hbc
  have hnodup_s := nodup_inferOfProg hnodup
  have hnodup_lp : (lp.allSigs.map (·.name)).Nodup := by
    simpa [lp, LinkedProgNested.allSigs, List.map_map, Function.comp_def] using hnodup_s
  have hfind_sig : lp.findSig? fd.sig.name = some fd.sig := by
    simp only [LinkedProgNested.findSig?, LinkedProgNested.allSigs, lp, sprog,
      LLBCSharp.SafeProg.inferOfProg, List.map_nil, List.append_nil, List.map_map, Function.comp_def]
    dsimp only [LLBCSharp.SafeFunDecl.inferOfDecl, LLBC.FunDecl.sig_name]
    clear hnodup_lp hnodup_s hbc_safe hbc hsig hfind_sem hsem_eq hwp hparams hnb hout hk_inl hk_inr lp sprog
    induction prog with
    | nil => cases hmem
    | cons d ds ih =>
      simp only [List.map_cons, List.nodup_cons, List.find?_cons, LLBC.FunDecl.sig_name] at hnodup ⊢
      rcases List.mem_cons.mp hmem with rfl | htl
      · simp
      · have hne : d.name ≠ fd.name := fun heq => hnodup.1 (heq ▸ List.mem_map_of_mem htl)
        simp only [beq_false_of_ne hne]; exact ih htl hnodup.2
  have hbc_lp : ∀ d ∈ lp.safeFuns, ∃ f_s, lp.fnEnv d.decl.name = some f_s ∧
      BorrowChecksSafeNested lp.toSymbolicProg lp.fnEnv d.toSymbolicFunDecl f_s := by
    have hsym_eq : lp.toSymbolicProg = sprog.toSymbolicProg := by
      simp [lp, LinkedProgNested.toSymbolicProg]
    rw [show lp.fnEnv = fnEnv from rfl, hsym_eq]; exact hbc_safe
  rw [← LLBCSharp.SafeProg.toLLBCProg_inferOfProg prog,
    show initPLProgRtState (PL.compileProg sprog.toLLBCProg) = initPLProgRtState lp.toPLProg by
      simp [lp, LinkedProgNested.toPLProg]]
  refine LLBC.pl_safe_allow_unwind_abort_of_linkedProgDag_wp (GF := LLBC.Iris.LLBCS)
    (lp := lp) hnodup_lp (fun _ h => nomatch h) hsig hbc_lp
    (sig := fd.sig) hfind_sig hparams hnb (f_sem := f_sem) hfind_sem
    allowUnwind allowAbort (fun dv => ∃ x, dv = toDv x ∧ φ x)
    (fun [instBase : LLBC.Iris.LLBCBaseGS .hasLC LLBC.Iris.LLBCS] _ => ?_) hout
  imodintro
  iexists (fun _ => MagicSpecs.empty (hlc := .hasLC) (GF := LLBC.Iris.LLBCS))
  isplitl []
  · ipureintro; intro _ h; nomatch h
  · dsimp only
    rw [hsem_eq, wpWithAbort_bind_eq, wpWithAbort_catchUnwind_eq]
    have hwp₀ := @hwp instBase.invGS
    dsimp only [wpPureWithAbort] at hwp₀
    ihave Hwp₀ := hwp₀
    iapply (wpWithAbort_wand_fupd (MSpecs := MagicSpecs.empty) (M := ⊤)) $$ [] [] [] Hwp₀
    · iintro %hu
      rw [hk_inr, wpWithAbort_ret]
      imodintro; imodintro; ipureintro; exact hu
    · iintro %ha; imodintro; ipureintro; exact ha
    · iintro %x %hx
      rw [hk_inl x, wpWithAbort_ret]
      imodintro; imodintro; ipureintro; exact ⟨x, rfl, hx⟩

/-- Specialization proving `.eff .abort` termination for an `int`-returning entry point in a
    Stage 2b DAG `LLBC.Prog` (`allowUnwind = False`, `allowAbort = True`, `φ := fun _ => False`). -/
theorem pl_adequate_abort_int_of_llbc_dag_itree_wp
    {prog : LLBC.Prog} {fnEnv : LLBCSharp.FnEnv EmptyE} {fd : LLBC.FunDecl}
    (f_main : Unit → ITree (BaseE ⊕ₑ EmptyE) Int)
    (hbc : ∀ d ∈ (LLBCSharp.SafeProg.inferOfProg prog).toSymbolicProg, ∃ f_sem,
      fnEnv d.name = some f_sem ∧
      (LLBCSharp.BorrowChecksSem (LLBCSharp.SafeProg.inferOfProg prog).toSymbolicProg fnEnv d f_sem ∨
       LLBCSharp.BorrowChecksSemNested (LLBCSharp.SafeProg.inferOfProg prog).toSymbolicProg fnEnv d f_sem ∨
       (d.isNested2SigBool = Bool.false ∧
        LLBCSharp.BorrowChecksSemDag (LLBCSharp.SafeProg.inferOfProg prog).toSymbolicProg fnEnv d f_sem)))
    (hmem : fd ∈ prog) {f_sem : LLBCSharp.FnSem EmptyE} (hfind_sem : fnEnv fd.name = some f_sem)
    {k_ret : Int ⊕ PUnit → ITree (BaseE ⊕ₑ EmptyE) (LLBCSharp.FnOutcome EmptyE)}
    (hsem_eq : f_sem [] = ITree.bind (f_main ()).catchUnwind k_ret)
    (hwp : ∀ [_root_.Iris.InvGS_gen .hasLC LLBC.Iris.LLBCS],
      ⊢@{IProp LLBC.Iris.LLBCS}
        wpPureWithAbort ⊤ iprop(False) iprop(True) (f_main ()) (fun _ => iprop(False)))
    (hnodup : (prog.map LLBC.FunDecl.name).Nodup := by decide)
    (hsig : ∀ d ∈ LLBCSharp.SafeProg.inferOfProg prog,
      funDeclDagSigWF d.toSymbolicFunDecl = Bool.true := by decide)
    (hparams : fd.params = [] := by rfl) (hret : fd.retTy = .int := by rfl)
    (hout : fd.outlives = [] := by rfl)
    (hk_inl : ∀ m, k_ret (.inl m) = .ret (.inl (.lit (.int m), [])) := by intro _; rfl)
    (hk_inr : k_ret (.inr ()) = .ret (.inr []) := by rfl) :
    _root_.Iris.ProgramLogic.adequate .NotStuck (PL.Iris.Expr.call fd.name [])
      (initPLProgRtState (PL.compileProg prog)) (fun v _ => v = .eff .abort) := by
  have had := pl_safe_allow_unwind_abort_of_llbc_dag_itree_wp
    False True (fun m => .lit (.int m)) (fun _ => False) f_main hbc hmem hfind_sem hsem_eq
    (by
      intro inst
      have h := @hwp inst
      dsimp only [wpPureWithAbort] at h ⊢
      ihave Hwp₀ := h
      iapply (wpWithAbort_wand_fupd (MSpecs := MagicSpecs.empty) (M := ⊤)) $$ [] [] [] Hwp₀
      · iintro Hfalse; iexfalso; iexact Hfalse
      · iintro _; imodintro; ipureintro; trivial
      · iintro %_ Hfalse; iexfalso; iexact Hfalse)
    hnodup hsig hparams (by simp [hret, LLBCSharp.toSymbolicTy, LLBCSharp.Ty.hasBorrows]) hout
    hk_inl hk_inr
  exact adequate_mono had fun v _ h => by
    rcases h with ⟨_, _, _, _, _, _, _, _, _, hf⟩ | ⟨hf, _⟩ | ⟨_, hv⟩
    · exact False.elim hf
    · exact False.elim hf
    · exact hv

/-- Specialization proving `.eff .abort` termination for a `()`-returning entry point in a
    Stage 2b DAG `LLBC.Prog` (`allowUnwind = False`, `allowAbort = True`, `φ := fun _ => False`). -/
theorem pl_adequate_abort_unit_of_llbc_dag_itree_wp
    {prog : LLBC.Prog} {fnEnv : LLBCSharp.FnEnv EmptyE} {fd : LLBC.FunDecl}
    (f_main : Unit → ITree (BaseE ⊕ₑ EmptyE) Unit)
    (hbc : ∀ d ∈ (LLBCSharp.SafeProg.inferOfProg prog).toSymbolicProg, ∃ f_sem,
      fnEnv d.name = some f_sem ∧
      (LLBCSharp.BorrowChecksSem (LLBCSharp.SafeProg.inferOfProg prog).toSymbolicProg fnEnv d f_sem ∨
       LLBCSharp.BorrowChecksSemNested (LLBCSharp.SafeProg.inferOfProg prog).toSymbolicProg fnEnv d f_sem ∨
       (d.isNested2SigBool = Bool.false ∧
        LLBCSharp.BorrowChecksSemDag (LLBCSharp.SafeProg.inferOfProg prog).toSymbolicProg fnEnv d f_sem)))
    (hmem : fd ∈ prog) {f_sem : LLBCSharp.FnSem EmptyE} (hfind_sem : fnEnv fd.name = some f_sem)
    {k_ret : Unit ⊕ PUnit → ITree (BaseE ⊕ₑ EmptyE) (LLBCSharp.FnOutcome EmptyE)}
    (hsem_eq : f_sem [] = ITree.bind (f_main ()).catchUnwind k_ret)
    (hwp : ∀ [_root_.Iris.InvGS_gen .hasLC LLBC.Iris.LLBCS],
      ⊢@{IProp LLBC.Iris.LLBCS}
        wpPureWithAbort ⊤ iprop(False) iprop(True) (f_main ()) (fun _ => iprop(False)))
    (hnodup : (prog.map LLBC.FunDecl.name).Nodup := by decide)
    (hsig : ∀ d ∈ LLBCSharp.SafeProg.inferOfProg prog,
      funDeclDagSigWF d.toSymbolicFunDecl = Bool.true := by decide)
    (hparams : fd.params = [] := by rfl) (hret : fd.retTy = .unit := by rfl)
    (hout : fd.outlives = [] := by rfl)
    (hk_inl : ∀ u, k_ret (.inl u) = .ret (.inl (.lit .unit, [])) := by intro _; rfl)
    (hk_inr : k_ret (.inr ()) = .ret (.inr []) := by rfl) :
    _root_.Iris.ProgramLogic.adequate .NotStuck (PL.Iris.Expr.call fd.name [])
      (initPLProgRtState (PL.compileProg prog)) (fun v _ => v = .eff .abort) := by
  have had := pl_safe_allow_unwind_abort_of_llbc_dag_itree_wp
    False True (fun _ => .lit .unit) (fun _ => False) f_main hbc hmem hfind_sem hsem_eq
    (by
      intro inst
      have h := @hwp inst
      dsimp only [wpPureWithAbort] at h ⊢
      ihave Hwp₀ := h
      iapply (wpWithAbort_wand_fupd (MSpecs := MagicSpecs.empty) (M := ⊤)) $$ [] [] [] Hwp₀
      · iintro Hfalse; iexfalso; iexact Hfalse
      · iintro _; imodintro; ipureintro; trivial
      · iintro %_ Hfalse; iexfalso; iexact Hfalse)
    hnodup hsig hparams (by simp [hret, LLBCSharp.toSymbolicTy, LLBCSharp.Ty.hasBorrows]) hout
    hk_inl hk_inr
  exact adequate_mono had fun v _ h => by
    rcases h with ⟨_, _, _, _, _, _, _, _, _, hf⟩ | ⟨hf, _⟩ | ⟨_, hv⟩
    · exact False.elim hf
    · exact False.elim hf
    · exact hv

/-- Whole-program `LLBC.Prog` Stage 1b Nested `.NotStuck` adequacy consuming
    `BorrowChecksSemNested` over `(SafeProg.inferOfProg prog).toSymbolicProg`. -/
theorem pl_adequate_int_of_llbc_nested_itree_wp
    {prog : LLBC.Prog} {fnEnv : LLBCSharp.FnEnv EmptyE} {fd : LLBC.FunDecl} (n : Int)
    (f_main : Unit → ITree (BaseE ⊕ₑ EmptyE) Int)
    (hbc : ∀ d ∈ (LLBCSharp.SafeProg.inferOfProg prog).toSymbolicProg, ∃ f_sem,
      fnEnv d.name = some f_sem ∧
      LLBCSharp.BorrowChecksSemNested (LLBCSharp.SafeProg.inferOfProg prog).toSymbolicProg
        fnEnv d f_sem)
    (hmem : fd ∈ prog) {f_sem : LLBCSharp.FnSem EmptyE} (hfind_sem : fnEnv fd.name = some f_sem)
    {k_ret : Int ⊕ PUnit → ITree (BaseE ⊕ₑ EmptyE) (LLBCSharp.FnOutcome EmptyE)}
    (hsem_eq : f_sem [] = ITree.bind (f_main ()).catchUnwind k_ret)
    (hwp : ∀ [_root_.Iris.InvGS_gen .hasLC LLBC.Iris.LLBCS],
      ⊢@{IProp LLBC.Iris.LLBCS} wpPure ⊤ (f_main ()) (fun r => iprop(⌜r = n⌝)))
    (hnodup : (prog.map LLBC.FunDecl.name).Nodup := by decide)
    (hsig : ∀ d ∈ LLBCSharp.SafeProg.inferOfProg prog,
      funDeclNestedSigWF d.toSymbolicFunDecl = Bool.true := by decide)
    (hparams : fd.params = [] := by rfl) (hret : fd.retTy = .int := by rfl)
    (hout : fd.outlives = [] := by rfl)
    (hk_inl : ∀ m, k_ret (.inl m) = .ret (.inl (.lit (.int m), [])) := by intro _; rfl) :
    _root_.Iris.ProgramLogic.adequate .NotStuck (PL.Iris.Expr.call fd.name [])
      (initPLProgRtState (PL.compileProg prog)) (fun v _ => v = .val [.lit (.int n)]) := by
  have hbc_safe := borrowChecksSafeNested_of_llbc_nested_prog hbc
  rw [← LLBCSharp.SafeProg.toLLBCProg_inferOfProg prog]
  exact pl_adequate_int_of_borrowChecksNested_itree_wp
    (prog := LLBCSharp.SafeProg.inferOfProg prog) (fd := LLBCSharp.SafeFunDecl.inferOfDecl fd)
    n f_main (nodup_inferOfProg hnodup) hbc_safe (safeFnBodySound_of_safeProg_stage1b hsig hbc_safe)
    (List.mem_map_of_mem hmem) hparams hret hfind_sem hsem_eq hwp hout hk_inl

/-- Whole-program `LLBC.Prog` Stage 1a flat `.NotStuck` adequacy matching `initPLProgRtState`. -/
theorem pl_adequate_int_of_llbc_flat_itree_wp
    {prog : LLBC.Prog} {fnEnv : LLBCSharp.FnEnv EmptyE} {fd : LLBC.FunDecl} (n : Int)
    (f_main : Unit → ITree (BaseE ⊕ₑ EmptyE) Int)
    (hbc : ∀ d ∈ LLBCSharp.toSymbolicProg prog, ∃ f_sem,
      fnEnv d.name = some f_sem ∧
      LLBCSharp.BorrowChecksSem (LLBCSharp.toSymbolicProg prog) fnEnv d f_sem)
    (hmem : fd ∈ prog) {f_sem : LLBCSharp.FnSem EmptyE} (hfind_sem : fnEnv fd.name = some f_sem)
    {k_ret : Int ⊕ PUnit → ITree (BaseE ⊕ₑ EmptyE) (LLBCSharp.FnOutcome EmptyE)}
    (hsem_eq : f_sem [] = ITree.bind (f_main ()).catchUnwind k_ret)
    (hwp : ∀ [_root_.Iris.InvGS_gen .hasLC LLBC.Iris.LLBCS],
      ⊢@{IProp LLBC.Iris.LLBCS} wpPure ⊤ (f_main ()) (fun r => iprop(⌜r = n⌝)))
    (hnodup : (prog.map LLBC.FunDecl.name).Nodup := by decide)
    (hparams : fd.params = [] := by rfl) (hret : fd.retTy = .int := by rfl)
    (hk_inl : ∀ m, k_ret (.inl m) = .ret (.inl (.lit (.int m), [])) := by intro _; rfl)
    (hk_inr : k_ret (.inr ()) = .ret (.inr []) := by rfl) :
    _root_.Iris.ProgramLogic.adequate .NotStuck (PL.Iris.Expr.call fd.name [])
      (initPLProgRtState (PL.compileProg prog)) (fun v _ => v = .val [.lit (.int n)]) :=
  pl_adequate_int_of_itree_wp n f_main hbc hmem
    ⟨f_sem, hfind_sem, hsem_eq.trans (by
      congr 1; funext s; rcases s with m | ⟨⟩
      · exact hk_inl m
      · exact hk_inr)⟩
    hwp hnodup hparams hret

private theorem findSafe?_of_mem_nodup {prog : LLBCSharp.SafeProg}
    (hnodup : (prog.map fun s => s.decl.name).Nodup) {fd : LLBCSharp.SafeFunDecl} (hmem : fd ∈ prog) :
    prog.find? (fun s => s.decl.name == fd.decl.name) = some fd := by
  induction prog with
  | nil => cases hmem
  | cons d ds ih =>
    simp only [List.map_cons, List.nodup_cons] at hnodup
    rcases List.mem_cons.mp hmem with rfl | htl
    · simp
    · have hne : d.decl.name ≠ fd.decl.name := fun heq => hnodup.1 (heq ▸ List.mem_map_of_mem htl)
      simp only [List.find?_cons, beq_false_of_ne hne]; exact ih hnodup.2 htl

private theorem boolArg_flat_lwp
    {γt : LLBC.ThreadId} {prog : LLBC.Prog} {fnEnv : LLBCSharp.FnEnv EmptyE}
    {fd : LLBC.FunDecl} (c : Bool) (n : Int)
    (f_main : Bool → ITree (BaseE ⊕ₑ EmptyE) Int)
    (hfd_sym : (pureSafeLp (ofDeclProg prog) fnEnv).toSymbolicProg.findFun? fd.name =
      some (LLBCSharp.SafeFunDecl.ofDecl fd).toSymbolicFunDecl)
    (hflat : (LLBCSharp.toSymbolicFunDecl fd).isStage1aFlatSig = Bool.true)
    (hnoMut : (LLBCSharp.toSymbolicFunDecl fd).hasNonStaticMutSignature = Bool.false)
    (hparams : fd.params = [("c", .bool)]) (hret : fd.retTy = .int)
    {f_sem : LLBCSharp.FnSem EmptyE} (hfind_sem : fnEnv fd.name = some f_sem)
    {k_ret : Int ⊕ PUnit → ITree (BaseE ⊕ₑ EmptyE) (LLBCSharp.FnOutcome EmptyE)}
    (hsem_eq : f_sem [.lit (.bool c)] = ITree.bind (f_main c).catchUnwind k_ret)
    (hk_inl : ∀ m, k_ret (.inl m) = .ret (.inl (.lit (.int m), [])))
    (hwp : ∀ [_root_.Iris.InvGS_gen .hasLC LLBC.Iris.LLBCS],
      ⊢@{IProp LLBC.Iris.LLBCS} wpPure ⊤ (f_main c) (fun r => iprop(⌜r = n⌝)))
    [inst : _root_.Iris.InvGS_gen .hasLC LLBC.Iris.LLBCS] (γfn γsz γcell : _) :
    let _ : LLBC.Iris.LLBCBaseGS .hasLC LLBC.Iris.LLBCS :=
      { toLLBCBaseGpreS := inferInstance, invGS := inst,
        fnName := γfn, sizeName := γsz, cellName := γcell };
    let lp := pureSafeLp (ofDeclProg prog) fnEnv;
    let _ : LLBC.Iris.LLBCGS .hasLC LLBC.Iris.LLBCS := lpNestedGS lp;
    let instM : HasMagicSpecs LLBC.Iris.LLBCS EmptyE :=
      { mspecs := MagicSpecs.empty (hlc := .hasLC) (GF := LLBC.Iris.LLBCS) };
    ⊢@{IProp LLBC.Iris.LLBCS}
      (□ @ProgFnSpecsNested .hasLC LLBC.Iris.LLBCS _ EmptyE instM γt .NotStuck ⊤
          lp.toSymbolicProg lp.fnEnv) -∗
      LLBC.Iris.LWP γt
        (PL.Iris.Expr.call fd.name [PL.Iris.Expr.val (.val [PL.Cell.lit (PL.compileLit (.bool c))])])
        .NotStuck ⊤ (fun w => iprop(⌜w = .val [.lit (.int n)]⌝)) := by
  let instBase : LLBC.Iris.LLBCBaseGS .hasLC LLBC.Iris.LLBCS :=
    { toLLBCBaseGpreS := inferInstance, invGS := inst,
      fnName := γfn, sizeName := γsz, cellName := γcell }
  let lp := pureSafeLp (ofDeclProg prog) fnEnv
  letI : LLBC.Iris.LLBCGS .hasLC LLBC.Iris.LLBCS := lpNestedGS lp
  let instM : HasMagicSpecs LLBC.Iris.LLBCS EmptyE :=
    { mspecs := MagicSpecs.empty (hlc := .hasLC) (GF := LLBC.Iris.LLBCS) }
  let sfd := LLBCSharp.SafeFunDecl.ofDecl fd
  let idx : FunSpecIdxNested (hlc := .hasLC) (GF := LLBC.Iris.LLBCS) (Eff := EmptyE)
      lp.toSymbolicProg :=
    { fnName := fd.name, fd := sfd.toSymbolicFunDecl, hfd := hfd_sym,
      arg_pls := [[PL.Cell.lit (PL.compileLit (.bool c))]], arg_llbcs := [.lit (.bool c)],
      arg_hvs := [.lit (.bool c)], shrArgs := [],
      hlen_pls := by simp [sfd, LLBCSharp.SafeFunDecl.toSymbolicFunDecl, hparams],
      Φ_fail := ⟨iprop(False), iprop(False)⟩,
      Ψ_itree := fun r => iprop(⌜Sum.casesOn r (fun ret => ret.1 = .lit (.int n)) (fun _ => False)⌝) }
  have hparam_sym : idx.fd.params = [("c", .bool)] := by
    simp [idx, sfd, LLBCSharp.SafeFunDecl.toSymbolicFunDecl, LLBCSharp.toSymbolicFunDecl,
      LLBCSharp.toSymbolicVarTy, hparams, LLBCSharp.toSymbolicTy]
  have hret_sym : idx.fd.retTy = .int := by
    simp [idx, sfd, LLBCSharp.SafeFunDecl.toSymbolicFunDecl, LLBCSharp.toSymbolicFunDecl,
      hret, LLBCSharp.toSymbolicTy]
  have hflat_sym : idx.fd.isStage1aFlatSig = Bool.true := by
    simpa [idx, sfd, LLBCSharp.SafeFunDecl.toSymbolicFunDecl, LLBCSharp.toSymbolicFunDecl,
      LLBCSharp.FunDecl.isStage1aFlatSig, LLBCSharp.FunDecl.nestedInnerRegionsDag] using hflat
  have hnoMut_sym : idx.fd.hasNonStaticMutSignature = Bool.false := by
    simpa [idx, sfd, LLBCSharp.SafeFunDecl.toSymbolicFunDecl, LLBCSharp.toSymbolicFunDecl,
      LLBCSharp.FunDecl.hasNonStaticMutSignature] using hnoMut
  iintro #Hall
  ihave Hpre : @funSpecPreNested .hasLC LLBC.Iris.LLBCS _ EmptyE instM γt ⊤
      lp.toSymbolicProg lp.fnEnv idx $$ []
  · unfold funSpecPreNested; rw [hflat_sym]; simp only [↓reduceIte]
    iexists f_sem
    isplitl []
    · ipureintro; rw [hparam_sym]
      exact ⟨hfind_sem, rfl, rfl, trivial, .cons (.plain rfl (.bool c)) .nil, .nil⟩
    isplitl []
    · dsimp only [idx]; simp only [List.zip_cons_cons, List.zip_nil_left]
      iapply _root_.Iris.BI.BigSepL.bigSepL_cons.mpr
      isplitr
      · isplit; · ipureintro; rfl
        unfold LLBC.Iris.ownVal LLBC.Iris.ownValCellsNoAddr
        isplit
        · iapply (LLBC.Iris.hasValConcretizes_iff_plain (τ := LLBC.Ty.bool) (v := .lit (.bool c))
            (vs := [PL.Cell.lit (PL.compileLit (.bool c))]) (.bool c)).mpr
          ipureintro; rfl
        · ipureintro; trivial
      · iapply _root_.Iris.BI.BigSepL.bigSepL_nil.mpr; ipureintro; trivial
    isplitl []
    · dsimp only [idx, List.map, rawShrTokBag]; ipureintro; trivial
    · dsimp only [idx, wpMWithFail, LeanDev.ITree.Iris.wpWithFail]
      iapply later_intro
      rw [hsem_eq, wpWithAbort_bind_eq, wpWithAbort_catchUnwind_eq]
      have hwp₀ := @hwp inst
      dsimp only [wpPure, LeanDev.ITree.Iris.wp, LeanDev.ITree.Iris.wpWith] at hwp₀
      ihave Hwp₀ := hwp₀
      iapply (wpWithAbort_wand_fupd (MSpecs := instM.mspecs) (M := ⊤)) $$ [] [] [] Hwp₀
      · iintro Hfalse; iexfalso; iexact Hfalse
      · iintro Hfalse; iexfalso; iexact Hfalse
      · iintro %m %hm; subst hm
        rw [hk_inl m, wpWithAbort_ret]
        imodintro; imodintro; ipureintro; rfl
  iapply LLBC.Iris.lwp_fupd
  iapply (LLBC.Iris.lwp_mono
      (Φ := @funSpecPostNested .hasLC LLBC.Iris.LLBCS _ EmptyE instM γt ⊤ lp.toSymbolicProg idx))
  · intro w; cases w with
    | val vs_ret =>
      unfold funSpecPostNested; rw [hflat_sym, hnoMut_sym]; dsimp only [idx]; rw [hret_sym]
      simp only [↓reduceIte]
      iintro ⟨%v_ret_llbc, %hv_ret, %backHVs, %_, ⟨%_, %_, %_, %_, %htm, %_, %_⟩, Hown, _, Hfupd, _⟩
      unfold LLBC.Iris.ownVal; icases Hown with ⟨Hvc, _⟩
      have hp : OwnPlainValTy .int v_ret_llbc hv_ret := htm.inv_plain rfl
      icases (LLBC.Iris.hasValConcretizes_iff_plain (OwnPlainValTy.to_llbc.mp hp)).mp $$ Hvc with %hvc
      imod Hfupd with %hret_eq; imodintro; ipureintro
      have hpv := hp.to_ownPlainVal; rw [hret_eq] at hpv
      cases hpv with
      | lit _ => dsimp only [LLBC.PlainValConcretizes] at hvc; subst hvc; rfl
    | eff eff =>
      cases eff with
      | panic =>
        unfold funSpecPostNested; rw [hflat_sym, hnoMut_sym]; dsimp only [idx]
        simp only [↓reduceIte]
        iintro ⟨%_, %_, Hfupd, _⟩
        imod Hfupd with %hfalse; exact False.elim hfalse
      | abort =>
        unfold funSpecPostNested; dsimp only [idx]
        iintro Hfupd; imod Hfupd with Hfalse; iexfalso; iexact Hfalse
      | ret | brk _ | cont _ => unfold funSpecPostNested; iintro Hfalse; icases Hfalse with ⟨⟩
  · rw [show PL.Iris.Expr.call fd.name [PL.Iris.Expr.val (.val [PL.Cell.lit (PL.compileLit (.bool c))])] =
        PL.Iris.Expr.call (funSpecFnNested idx) (PL.Iris.EctxItem.valExprs (funSpecArgsNested idx)) from rfl]
    irevert Hall; unfold ProgFnSpecsNested LLBC.Iris.LAllFnSpecs; iintro Hall
    iapply Hall $$ %idx Hpre

/-- Whole-program `LLBC.Prog` 1-`Bool`-argument `.NotStuck` adequacy consuming
    `BorrowChecksSem (LLBCSharp.toSymbolicProg prog)` (for flat-signature programs such as
    `joinNestedMutProg` and `eitherMutProg`). -/
theorem pl_adequate_int_boolArg_of_llbc_flat_itree_wp
    {prog : LLBC.Prog} {fnEnv : LLBCSharp.FnEnv EmptyE} {fd : LLBC.FunDecl} (c : Bool) (n : Int)
    (f_main : Bool → ITree (BaseE ⊕ₑ EmptyE) Int)
    (hbc : ∀ d ∈ LLBCSharp.toSymbolicProg prog, ∃ f_sem,
      fnEnv d.name = some f_sem ∧ LLBCSharp.BorrowChecksSem (LLBCSharp.toSymbolicProg prog) fnEnv d f_sem)
    (hmem : fd ∈ prog) {f_sem : LLBCSharp.FnSem EmptyE} (hfind_sem : fnEnv fd.name = some f_sem)
    {k_ret : Int ⊕ PUnit → ITree (BaseE ⊕ₑ EmptyE) (LLBCSharp.FnOutcome EmptyE)}
    (hsem_eq : f_sem [.lit (.bool c)] = ITree.bind (f_main c).catchUnwind k_ret)
    (hwp : ∀ [_root_.Iris.InvGS_gen .hasLC LLBC.Iris.LLBCS],
      ⊢@{IProp LLBC.Iris.LLBCS} wpPure ⊤ (f_main c) (fun r => iprop(⌜r = n⌝)))
    (hnodup : (prog.map LLBC.FunDecl.name).Nodup := by decide)
    (hsig : ∀ d ∈ prog.map fun decl => LLBCSharp.SafeFunDecl.ofDecl decl,
      funDeclNestedSigWF d.toSymbolicFunDecl = Bool.true := by decide)
    (hflat : (LLBCSharp.toSymbolicFunDecl fd).isStage1aFlatSig = Bool.true := by decide)
    (hnoMut : (LLBCSharp.toSymbolicFunDecl fd).hasNonStaticMutSignature = Bool.false := by decide)
    (hparams : fd.params = [("c", .bool)] := by rfl) (hret : fd.retTy = .int := by rfl)
    (hsym_sprog : LLBCSharp.SafeProg.toSymbolicProg (prog.map LLBCSharp.SafeFunDecl.ofDecl) =
      LLBCSharp.toSymbolicProg prog := by rfl)
    (hk_inl : ∀ m, k_ret (.inl m) = .ret (.inl (.lit (.int m), [])) := by intro _; rfl) :
    _root_.Iris.ProgramLogic.adequate .NotStuck
      (PL.Iris.Expr.call fd.name [PL.Iris.Expr.val (.val [PL.Cell.lit (PL.compileLit (.bool c))])])
      (initPLProgRtState (PL.compileProg prog)) (fun v _ => v = .val [.lit (.int n)]) := by
  let sprog := ofDeclProg prog
  let lp := pureSafeLp sprog fnEnv
  have hllbc_sprog : sprog.toLLBCProg = prog := by
    simp [sprog, ofDeclProg, LLBCSharp.SafeProg.toLLBCProg, LLBCSharp.SafeFunDecl.ofDecl, Function.comp_def]
  have hnodup_s : (sprog.map fun s => s.decl.name).Nodup := by
    simpa [sprog, ofDeclProg, LLBCSharp.SafeFunDecl.ofDecl, List.map_map, Function.comp_def] using hnodup
  have hnodup_lp : (lp.allSigs.map (·.name)).Nodup := by
    simpa [lp, LinkedProgNested.allSigs, List.map_map, Function.comp_def] using hnodup_s
  have hnd_pl : (lp.toPLProg.map PL.FunDecl.name).Nodup := by
    have hmap : (PL.compileProg prog).map PL.FunDecl.name = prog.map LLBC.FunDecl.name := by
      simp [PL.compileProg, List.map_map, Function.comp_def, PL.compileFunDecl]
    simpa [lp, LinkedProgNested.toPLProg, hllbc_sprog, hmap] using hnodup
  have hpl_eq : lp.toPLProg = PL.compileProg prog := by
    simp [lp, LinkedProgNested.toPLProg, hllbc_sprog]
  have hbc_safe : ∀ d ∈ sprog, ∃ f_s, fnEnv d.decl.name = some f_s ∧
      BorrowChecksSafeNested sprog.toSymbolicProg fnEnv d.toSymbolicFunDecl f_s := by
    intro d hd
    have hmem_sym : d.toSymbolicFunDecl ∈ LLBCSharp.toSymbolicProg prog := by
      rw [← hsym_sprog]; exact List.mem_map_of_mem hd
    obtain ⟨f_s, hf, hb⟩ := hbc d.toSymbolicFunDecl hmem_sym
    exact ⟨f_s, hf, .inl (hsym_sprog ▸ hb)⟩
  rw [← hpl_eq]
  refine _root_.Iris.ProgramLogic.wp_adequacy (GF := LLBC.Iris.LLBCS) .NotStuck
    (PL.Iris.Expr.call fd.name [PL.Iris.Expr.val (.val [PL.Cell.lit (PL.compileLit (.bool c))])])
    (initPLProgRtState lp.toPLProg) (fun v => v = .val [.lit (.int n)]) ?_
  intro inst κs
  imod PL.Iris.plGhost_init_empty_names (GF := LLBC.Iris.LLBCS) (PL.Iris.Prog.toFnEnv lp.toPLProg)
    with ⟨%γfn, %γsz, %γcell, Hσ, Hfns⟩
  let instBase : LLBC.Iris.LLBCBaseGS .hasLC LLBC.Iris.LLBCS :=
    { toLLBCBaseGpreS := inferInstance, invGS := inst, fnName := γfn, sizeName := γsz, cellName := γcell }
  letI : LLBC.Iris.LLBCGS .hasLC LLBC.Iris.LLBCS := lpNestedGS lp
  let instM : HasMagicSpecs LLBC.Iris.LLBCS EmptyE :=
    { mspecs := MagicSpecs.empty (hlc := .hasLC) (GF := LLBC.Iris.LLBCS) }
  imod LLBC.Iris.llbcThread_alloc_empty (hlc := .hasLC) (GF := LLBC.Iris.LLBCS) with ⟨%γt, Hth⟩
  ihave #Hprog : LLBC.Iris.ownPLProg lp.toPLProg $$ [Hfns]
  · iapply (LLBC.Iris.ownPLProg_of_toFnEnv lp.toPLProg hnd_pl); iexact Hfns
  have hbc_lp : ∀ d ∈ lp.safeFuns, ∃ f_s, lp.fnEnv d.decl.name = some f_s ∧
      BorrowChecksSafeNested lp.toSymbolicProg lp.fnEnv d.toSymbolicFunDecl f_s := by
    have hsym_eq : lp.toSymbolicProg = sprog.toSymbolicProg := by
      simp [lp, LinkedProgNested.toSymbolicProg]
    rw [show lp.fnEnv = fnEnv from rfl, hsym_eq]; exact hbc_safe
  have hsafe_sound := @safeFnBodySound_of_safeProg_stage1b sprog fnEnv hsig hbc_safe instBase
  ihave #Hall := linkedProgNested_fnSpecs_sound (γt := γt) (st := .NotStuck)
    (E := ⊤) (GF := LLBC.Iris.LLBCS) (instM := instM) CoPset.subseteq_top
    hnodup_lp (fun _ h => nomatch h) hbc_lp hsafe_sound (fun _ h => nomatch h) $$ Hprog
  have hfd_sym : lp.toSymbolicProg.findFun? fd.name =
      some (LLBCSharp.SafeFunDecl.ofDecl fd).toSymbolicFunDecl := by
    have hfind_raw : sprog.find? (fun s => s.decl.name == fd.name) =
        some (LLBCSharp.SafeFunDecl.ofDecl fd) :=
      findSafe?_of_mem_nodup hnodup_s (List.mem_map_of_mem hmem)
    have hs : sprog.toSymbolicProg.findFun? fd.name =
        some (LLBCSharp.SafeFunDecl.ofDecl fd).toSymbolicFunDecl := by
      rw [LLBCSharp.SafeProg.toSymbolicProg_findFun?, hfind_raw]; rfl
    simp only [lp, LinkedProgNested.toSymbolicProg, LLBCSharp.Prog.findFun?] at hs ⊢
    rw [List.find?_append, hs]; rfl
  ihave Hwp_l := boolArg_flat_lwp c n f_main hfd_sym hflat hnoMut hparams hret
    hfind_sem hsem_eq hk_inl hwp γfn γsz γcell $$ Hall
  ihave Hwp' : WP (PL.Iris.Expr.call fd.name [PL.Iris.Expr.val (.val [PL.Cell.lit (PL.compileLit (.bool c))])])
      @ Stuckness.NotStuck; ⊤ {{ w, LLBC.Iris.LLBCThread γt ∗ ⌜w = PL.Iris.RtVal.val [.lit (.int n)]⌝ }} $$ [Hwp_l Hth]
  · irevert Hwp_l; unfold LLBC.Iris.LWP; iintro Hwp_l; iapply Hwp_l $$ Hth
  imodintro; iexists (fun σ _ => PL.Iris.PLStateInterp σ), (fun _ => iprop(True))
  simp only []; iframe Hσ; iapply _root_.Iris.wp_wand $$ Hwp'; iintro %v ⟨_, %hv⟩; ipureintro; exact hv

/-- Soundness of `ProgFnSpecsNested` for all callees in a Stage 2b DAG `LLBC.Prog` under
    signature-inferred `SafeProg.inferOfProg prog` (allowing mixed Stage 1a + 1b + 2b
    declarations in a single `LLBC.Prog`). -/
theorem progFnSpecsNested_sound_of_llbc_dag
    {prog : LLBC.Prog} {fnEnv : LLBCSharp.FnEnv EmptyE}
    (hbc : ∀ d ∈ (LLBCSharp.SafeProg.inferOfProg prog).toSymbolicProg, ∃ f_sem,
      fnEnv d.name = some f_sem ∧
      (LLBCSharp.BorrowChecksSem (LLBCSharp.SafeProg.inferOfProg prog).toSymbolicProg fnEnv d f_sem ∨
       LLBCSharp.BorrowChecksSemNested (LLBCSharp.SafeProg.inferOfProg prog).toSymbolicProg fnEnv d f_sem ∨
       (d.isNested2SigBool = Bool.false ∧
        LLBCSharp.BorrowChecksSemDag (LLBCSharp.SafeProg.inferOfProg prog).toSymbolicProg fnEnv d f_sem)))
    {hlc : HasLC} {γt : LLBC.ThreadId} {st : _root_.Iris.Stuckness} {E : CoPset} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCBaseGS hlc GF] (hsub : ↑LLBC.Iris.syncN ⊆ E) [instM : HasMagicSpecs GF EmptyE]
    (hnodup : (prog.map LLBC.FunDecl.name).Nodup := by decide)
    (hsig : ∀ d ∈ LLBCSharp.SafeProg.inferOfProg prog,
      funDeclDagSigWF d.toSymbolicFunDecl = Bool.true := by decide) :
    let lp := pureSafeLp (LLBCSharp.SafeProg.inferOfProg prog) fnEnv;
    let _ : LLBC.Iris.LLBCGS hlc GF := lpNestedGS lp;
    ⊢@{IProp GF}
      LLBC.Iris.ownPLProg lp.toPLProg -∗
      □ @ProgFnSpecsNested hlc GF _ EmptyE
          { mspecs := instM.mspecs, pureShr := instM.pureShr } γt st E
          lp.toSymbolicProg lp.fnEnv := by
  let lp := pureSafeLp (LLBCSharp.SafeProg.inferOfProg prog) fnEnv
  have hnodup_lp : (lp.allSigs.map (·.name)).Nodup := by
    simpa [lp, LinkedProgNested.allSigs, List.map_map, Function.comp_def] using
      nodup_inferOfProg hnodup
  have hbc_lp : ∀ d ∈ lp.safeFuns, ∃ f_s, lp.fnEnv d.decl.name = some f_s ∧
      BorrowChecksSafeNested lp.toSymbolicProg lp.fnEnv d.toSymbolicFunDecl f_s := by
    intro d hd
    have hsym : lp.toSymbolicProg = (LLBCSharp.SafeProg.inferOfProg prog).toSymbolicProg := by
      simp [lp, LinkedProgNested.toSymbolicProg]
    rw [hsym]; exact borrowChecksSafeNested_of_llbc_dag_core hbc d hd
  have hsafe : SafeFnBodySoundNestedProp st GF lp (fun _ => instM.mspecs) :=
    safeFnBodySoundNestedProp_of_dag (fun _ => instM.mspecs) (fun _ h => nomatch h) hsig hbc_lp
  exact linkedProgNested_fnSpecs_sound hsub hnodup_lp (fun _ h => nomatch h) hbc_lp hsafe
    (fun _ h => nomatch h)

end

end LeanDev
