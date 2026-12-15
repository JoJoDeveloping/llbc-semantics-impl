import LeanDev.LinkedProgNested
import LeanDev.LLBCSharp.Basic.CongrFnEnv

/-!
# Wrapper Adequacy Theorems for `LinkedProgNested` (`LeanDev/LinkedProgNestedAdequacy.lean`)

Discharges `SafeFnBodySoundNestedProp` internally via
`safeFnBodySoundNestedProp_of_stage1b` (Stage 1b) and
`safeFnBodySoundNestedProp_of_dag` (Stage 2b DAG), so callers of
`pl_safe_of_linkedProg{Nested,Dag}_wp` and
`pl_adequate_lit_of_linkedProg{Nested,Dag}_wp` only need to prove `hext_wf`,
decidable `hsafe_wf`, `hbc`, and `ExternFnBodySoundNested` + `wpWith` inside `Hinit`.
-/

namespace LeanDev.LLBC

open LeanDev
open _root_.Iris _root_.Iris.Std _root_.Iris.Algebra _root_.Iris.BI
open _root_.Iris.ProofMode

private theorem safeBodyNested_to_gen_Hinit
    {GF : BundledGFunctors} [LeanDev.LLBC.Iris.LLBCBaseGS .hasLC GF]
    {Eff : LeanDev.ITree.Effect} {lp : LinkedProgNested Eff}
    {P : (ThreadId → LeanDev.ITree.Iris.MagicSpecs GF Eff) → IProp GF}
    (hsafe_sound : ∀ (MSpecs : ThreadId → LeanDev.ITree.Iris.MagicSpecs GF Eff),
      SafeFnBodySoundNestedProp .NotStuck GF lp MSpecs)
    (Hinit :
      ⊢@{IProp GF} |={⊤}=>
        ∃ (MSpecs : ThreadId → LeanDev.ITree.Iris.MagicSpecs GF Eff),
          ⌜∀ ef ∈ lp.externFuns, ExternFnBodySoundNested .NotStuck MSpecs lp ef⌝ ∗
          P MSpecs) :
    ⊢@{IProp GF} |={⊤}=>
      ∃ (MSpecs : ThreadId → LeanDev.ITree.Iris.MagicSpecs GF Eff),
        ⌜SafeFnBodySoundNestedProp .NotStuck GF lp MSpecs ∧
          ∀ ef ∈ lp.externFuns, ExternFnBodySoundNested .NotStuck MSpecs lp ef⌝ ∗
        P MSpecs := by
  imod Hinit with ⟨%MSpecs, %hext_sound, HP⟩
  imodintro
  iexists MSpecs
  isplitr [HP]
  · ipureintro
    exact ⟨hsafe_sound MSpecs, hext_sound⟩
  · iexact HP

/-! ## 1. General Custom-`GF` Adequacy (Stage 1b & Stage 2b DAG) -/

/-- Stage 1b `.NotStuck` adequacy for `LinkedProgNested`: discharges `SafeFnBodySoundNestedProp`
    internally via `safeFnBodySoundNestedProp_of_stage1b` under `hext_wf`, `hsafe_wf`, and `hbc`. -/
theorem pl_safe_of_linkedProgNested_wp
    {GF : BundledGFunctors} [LeanDev.LLBC.Iris.LLBCBaseGpreS .hasLC GF]
    {Eff : LeanDev.ITree.Effect} {lp : LinkedProgNested Eff}
    (hnodup : (lp.allSigs.map (·.name)).Nodup)
    (hext_wf : ∀ ef ∈ lp.externFuns, ef.WellFormed)
    (hsafe_wf : ∀ fd ∈ lp.safeFuns, funDeclNestedSigWF fd.toSymbolicFunDecl = Bool.true := by decide)
    (hbc : ∀ fd ∈ lp.safeFuns, ∃ f_sem, lp.fnEnv fd.decl.name = some f_sem ∧
      BorrowChecksSafeNested lp.toSymbolicProg lp.fnEnv fd.toSymbolicFunDecl f_sem)
    {sig : FunSig} (hfind_sig : lp.findSig? sig.name = some sig) (hparams : sig.params = [])
    (hws : !(LeanDev.LLBCSharp.nestedInnerRegionsOf sig.regions []
        (LeanDev.LLBCSharp.toSymbolicTy sig.retTy)).isEmpty = Bool.true →
      LeanDev.LLBCSharp.wellShapedNested2Sig sig.regions []
        (LeanDev.LLBCSharp.toSymbolicTy sig.retTy) = Bool.true := by decide)
    (hout : sig.outlives = [] := by rfl)
    {f_sem : LeanDev.LLBCSharp.FnSem Eff} (hfind_sem : lp.fnEnv sig.name = some f_sem)
    (φ_unwind φ_abort : Prop)
    (φ_panic : LeanDev.LLBCSharp.FnPanicData Eff → Prop)
    (φ : LeanDev.LLBCSharp.FnRetData Eff → Prop)
    (Hinit : ∀ [LeanDev.LLBC.Iris.LLBCBaseGS .hasLC GF] (γt : ThreadId),
      let _ : LeanDev.LLBC.Iris.LLBCGS .hasLC GF := lpNestedGS lp;
      ⊢@{IProp GF} |={⊤}=>
        ∃ (MSpecs : ThreadId → LeanDev.ITree.Iris.MagicSpecs GF Eff),
          ⌜∀ ef ∈ lp.externFuns, ExternFnBodySoundNested .NotStuck MSpecs lp ef⌝ ∗
          LeanDev.ITree.Iris.wpWithAbort (MSpecs γt) ⊤ iprop(⌜φ_unwind⌝) iprop(⌜φ_abort⌝)
            (f_sem []) (fun r => iprop(⌜Sum.casesOn r φ φ_panic⌝))) :
    _root_.Iris.ProgramLogic.adequate .NotStuck (LeanDev.PL.Iris.Expr.call sig.name [])
      (initPLProgRtState lp.toPLProg)
      (fun v _ => PLCallPostITreeNestedSig sig φ_abort φ_panic φ v) :=
  pl_safe_of_linkedProgNested_wp_gen (GF := GF) hnodup hext_wf hbc hfind_sig hparams
    hws hout hfind_sem φ_unwind φ_abort φ_panic φ
    fun [inst : LeanDev.LLBC.Iris.LLBCBaseGS .hasLC GF] γt =>
      safeBodyNested_to_gen_Hinit
        (fun MSpecs => safeFnBodySoundNestedProp_of_stage1b MSpecs hext_wf hsafe_wf hbc)
        (@Hinit inst γt)

/-- Stage 2b DAG `.NotStuck` adequacy for `LinkedProgNested`: discharges `SafeFnBodySoundNestedProp`
    internally via `safeFnBodySoundNestedProp_of_dag` under `hext_wf`
    (`ExternFunNested.WellFormedDag`), `hsafe_wf`, and `hbc`. -/
theorem pl_safe_of_linkedProgDag_wp
    {GF : BundledGFunctors} [LeanDev.LLBC.Iris.LLBCBaseGpreS .hasLC GF]
    {Eff : LeanDev.ITree.Effect} {lp : LinkedProgNested Eff}
    (hnodup : (lp.allSigs.map (·.name)).Nodup)
    (hext_wf : ∀ ef ∈ lp.externFuns, ef.WellFormedDag)
    (hsafe_wf : ∀ fd ∈ lp.safeFuns, funDeclDagSigWF fd.toSymbolicFunDecl = Bool.true := by decide)
    (hbc : ∀ fd ∈ lp.safeFuns, ∃ f_sem, lp.fnEnv fd.decl.name = some f_sem ∧
      BorrowChecksSafeNested lp.toSymbolicProg lp.fnEnv fd.toSymbolicFunDecl f_sem)
    {sig : FunSig} (hfind_sig : lp.findSig? sig.name = some sig) (hparams : sig.params = [])
    (hws : !(LeanDev.LLBCSharp.nestedInnerRegionsOf sig.regions []
        (LeanDev.LLBCSharp.toSymbolicTy sig.retTy)).isEmpty = Bool.true →
      LeanDev.LLBCSharp.wellShapedNested2Sig sig.regions []
        (LeanDev.LLBCSharp.toSymbolicTy sig.retTy) = Bool.true := by decide)
    (hout : sig.outlives = [] := by rfl)
    {f_sem : LeanDev.LLBCSharp.FnSem Eff} (hfind_sem : lp.fnEnv sig.name = some f_sem)
    (φ_unwind φ_abort : Prop)
    (φ_panic : LeanDev.LLBCSharp.FnPanicData Eff → Prop)
    (φ : LeanDev.LLBCSharp.FnRetData Eff → Prop)
    (Hinit : ∀ [LeanDev.LLBC.Iris.LLBCBaseGS .hasLC GF] (γt : ThreadId),
      let _ : LeanDev.LLBC.Iris.LLBCGS .hasLC GF := lpNestedGS lp;
      ⊢@{IProp GF} |={⊤}=>
        ∃ (MSpecs : ThreadId → LeanDev.ITree.Iris.MagicSpecs GF Eff),
          ⌜∀ ef ∈ lp.externFuns, ExternFnBodySoundNested .NotStuck MSpecs lp ef⌝ ∗
          LeanDev.ITree.Iris.wpWithAbort (MSpecs γt) ⊤ iprop(⌜φ_unwind⌝) iprop(⌜φ_abort⌝)
            (f_sem []) (fun r => iprop(⌜Sum.casesOn r φ φ_panic⌝))) :
    _root_.Iris.ProgramLogic.adequate .NotStuck (LeanDev.PL.Iris.Expr.call sig.name [])
      (initPLProgRtState lp.toPLProg)
      (fun v _ => PLCallPostITreeNestedSig sig φ_abort φ_panic φ v) :=
  pl_safe_of_linkedProgDag_wp_gen (GF := GF) hnodup hext_wf hbc hfind_sig hparams
    hws hout hfind_sem φ_unwind φ_abort φ_panic φ
    fun [inst : LeanDev.LLBC.Iris.LLBCBaseGS .hasLC GF] γt =>
      safeBodyNested_to_gen_Hinit
        (fun MSpecs => safeFnBodySoundNestedProp_of_dag MSpecs hext_wf hsafe_wf hbc)
        (@Hinit inst γt)

/-! ## 1b. Unwind- & Abort-Tolerant Specializations (`pl_safe_allow_unwind_abort` & `pl_adequate_abort`) -/

/-- Unwind- and abort-tolerant plain-return Stage 1b `.NotStuck` adequacy discharging
    `SafeFnBodySoundNestedProp` internally. -/
theorem pl_safe_allow_unwind_abort_of_linkedProgNested_wp
    {GF : BundledGFunctors} [LeanDev.LLBC.Iris.LLBCBaseGpreS .hasLC GF]
    {Eff : LeanDev.ITree.Effect} {lp : LinkedProgNested Eff}
    (hnodup : (lp.allSigs.map (·.name)).Nodup)
    (hext_wf : ∀ ef ∈ lp.externFuns, ef.WellFormed)
    (hsafe_wf : ∀ fd ∈ lp.safeFuns, funDeclNestedSigWF fd.toSymbolicFunDecl = Bool.true := by decide)
    (hbc : ∀ fd ∈ lp.safeFuns, ∃ f_sem, lp.fnEnv fd.decl.name = some f_sem ∧
      BorrowChecksSafeNested lp.toSymbolicProg lp.fnEnv fd.toSymbolicFunDecl f_sem)
    {sig : FunSig} (hfind_sig : lp.findSig? sig.name = some sig)
    (hparams : sig.params = [] := by rfl)
    (hnb : (LeanDev.LLBCSharp.toSymbolicTy sig.retTy).hasBorrows = Bool.false := by rfl)
    {f_sem : LeanDev.LLBCSharp.FnSem Eff} (hfind_sem : lp.fnEnv sig.name = some f_sem)
    (allowUnwind allowAbort : Prop)
    (φ : LeanDev.LLBCSharp.DataVal → Prop)
    (Hinit : ∀ [LeanDev.LLBC.Iris.LLBCBaseGS .hasLC GF] (γt : ThreadId),
      let _ : LeanDev.LLBC.Iris.LLBCGS .hasLC GF := lpNestedGS lp;
      ⊢@{IProp GF} |={⊤}=>
        ∃ (MSpecs : ThreadId → LeanDev.ITree.Iris.MagicSpecs GF Eff),
          ⌜∀ ef ∈ lp.externFuns, ExternFnBodySoundNested .NotStuck MSpecs lp ef⌝ ∗
          LeanDev.ITree.Iris.wpWithAbort (MSpecs γt) ⊤ iprop(⌜allowUnwind⌝) iprop(⌜allowAbort⌝)
            (f_sem [])
            (fun r => iprop(⌜Sum.casesOn r (fun ret => φ ret.1) (fun _ => allowUnwind)⌝)))
    (hout : sig.outlives = [] := by rfl) :
    _root_.Iris.ProgramLogic.adequate .NotStuck (LeanDev.PL.Iris.Expr.call sig.name [])
      (initPLProgRtState lp.toPLProg)
      (fun v _ => PLCallPostITreePlainSig sig φ v ∨ (allowUnwind ∧ v = .eff .panic) ∨
        (allowAbort ∧ v = .eff .abort)) :=
  pl_safe_allow_unwind_abort_of_linkedProgNested_wp_gen (GF := GF) hnodup hext_wf hbc hfind_sig
    hparams hnb hfind_sem allowUnwind allowAbort φ
    (fun [inst : LeanDev.LLBC.Iris.LLBCBaseGS .hasLC GF] γt =>
      safeBodyNested_to_gen_Hinit
        (fun MSpecs => safeFnBodySoundNestedProp_of_stage1b MSpecs hext_wf hsafe_wf hbc)
        (@Hinit inst γt))
    hout

/-- Unwind- and abort-tolerant plain-return Stage 2b DAG `.NotStuck` adequacy discharging
    `SafeFnBodySoundNestedProp` internally. -/
theorem pl_safe_allow_unwind_abort_of_linkedProgDag_wp
    {GF : BundledGFunctors} [LeanDev.LLBC.Iris.LLBCBaseGpreS .hasLC GF]
    {Eff : LeanDev.ITree.Effect} {lp : LinkedProgNested Eff}
    (hnodup : (lp.allSigs.map (·.name)).Nodup)
    (hext_wf : ∀ ef ∈ lp.externFuns, ef.WellFormedDag)
    (hsafe_wf : ∀ fd ∈ lp.safeFuns, funDeclDagSigWF fd.toSymbolicFunDecl = Bool.true := by decide)
    (hbc : ∀ fd ∈ lp.safeFuns, ∃ f_sem, lp.fnEnv fd.decl.name = some f_sem ∧
      BorrowChecksSafeNested lp.toSymbolicProg lp.fnEnv fd.toSymbolicFunDecl f_sem)
    {sig : FunSig} (hfind_sig : lp.findSig? sig.name = some sig)
    (hparams : sig.params = [] := by rfl)
    (hnb : (LeanDev.LLBCSharp.toSymbolicTy sig.retTy).hasBorrows = Bool.false := by rfl)
    {f_sem : LeanDev.LLBCSharp.FnSem Eff} (hfind_sem : lp.fnEnv sig.name = some f_sem)
    (allowUnwind allowAbort : Prop)
    (φ : LeanDev.LLBCSharp.DataVal → Prop)
    (Hinit : ∀ [LeanDev.LLBC.Iris.LLBCBaseGS .hasLC GF] (γt : ThreadId),
      let _ : LeanDev.LLBC.Iris.LLBCGS .hasLC GF := lpNestedGS lp;
      ⊢@{IProp GF} |={⊤}=>
        ∃ (MSpecs : ThreadId → LeanDev.ITree.Iris.MagicSpecs GF Eff),
          ⌜∀ ef ∈ lp.externFuns, ExternFnBodySoundNested .NotStuck MSpecs lp ef⌝ ∗
          LeanDev.ITree.Iris.wpWithAbort (MSpecs γt) ⊤ iprop(⌜allowUnwind⌝) iprop(⌜allowAbort⌝)
            (f_sem [])
            (fun r => iprop(⌜Sum.casesOn r (fun ret => φ ret.1) (fun _ => allowUnwind)⌝)))
    (hout : sig.outlives = [] := by rfl) :
    _root_.Iris.ProgramLogic.adequate .NotStuck (LeanDev.PL.Iris.Expr.call sig.name [])
      (initPLProgRtState lp.toPLProg)
      (fun v _ => PLCallPostITreePlainSig sig φ v ∨ (allowUnwind ∧ v = .eff .panic) ∨
        (allowAbort ∧ v = .eff .abort)) :=
  pl_safe_allow_unwind_abort_of_linkedProgDag_wp_gen (GF := GF) hnodup hext_wf hbc hfind_sig
    hparams hnb hfind_sem allowUnwind allowAbort φ
    (fun [inst : LeanDev.LLBC.Iris.LLBCBaseGS .hasLC GF] γt =>
      safeBodyNested_to_gen_Hinit
        (fun MSpecs => safeFnBodySoundNestedProp_of_dag MSpecs hext_wf hsafe_wf hbc)
        (@Hinit inst γt))
    hout

/-- Stage 1b `.NotStuck` adequacy proving termination at `.eff .abort`
    (`allowUnwind = False`, `allowAbort = True`, `φ := fun _ => False`). -/
theorem pl_adequate_abort_of_linkedProgNested_wp
    {GF : BundledGFunctors} [LeanDev.LLBC.Iris.LLBCBaseGpreS .hasLC GF]
    {Eff : LeanDev.ITree.Effect} {lp : LinkedProgNested Eff}
    (hnodup : (lp.allSigs.map (·.name)).Nodup)
    (hext_wf : ∀ ef ∈ lp.externFuns, ef.WellFormed)
    (hsafe_wf : ∀ fd ∈ lp.safeFuns, funDeclNestedSigWF fd.toSymbolicFunDecl = Bool.true := by decide)
    (hbc : ∀ fd ∈ lp.safeFuns, ∃ f_sem, lp.fnEnv fd.decl.name = some f_sem ∧
      BorrowChecksSafeNested lp.toSymbolicProg lp.fnEnv fd.toSymbolicFunDecl f_sem)
    {sig : FunSig} (hfind_sig : lp.findSig? sig.name = some sig)
    (hparams : sig.params = [] := by rfl)
    (hnb : (LeanDev.LLBCSharp.toSymbolicTy sig.retTy).hasBorrows = Bool.false := by rfl)
    {f_sem : LeanDev.LLBCSharp.FnSem Eff} (hfind_sem : lp.fnEnv sig.name = some f_sem)
    (Hinit : ∀ [LeanDev.LLBC.Iris.LLBCBaseGS .hasLC GF] (γt : ThreadId),
      let _ : LeanDev.LLBC.Iris.LLBCGS .hasLC GF := lpNestedGS lp;
      ⊢@{IProp GF} |={⊤}=>
        ∃ (MSpecs : ThreadId → LeanDev.ITree.Iris.MagicSpecs GF Eff),
          ⌜∀ ef ∈ lp.externFuns, ExternFnBodySoundNested .NotStuck MSpecs lp ef⌝ ∗
          LeanDev.ITree.Iris.wpWithAbort (MSpecs γt) ⊤ iprop(False) iprop(True)
            (f_sem []) (fun _ => iprop(False)))
    (hout : sig.outlives = [] := by rfl) :
    _root_.Iris.ProgramLogic.adequate .NotStuck (LeanDev.PL.Iris.Expr.call sig.name [])
      (initPLProgRtState lp.toPLProg) (fun v _ => v = .eff .abort) :=
  pl_adequate_abort_of_linkedProgNested_wp_gen (GF := GF) hnodup hext_wf hbc hfind_sig
    hparams hnb hfind_sem
    (fun [inst : LeanDev.LLBC.Iris.LLBCBaseGS .hasLC GF] γt =>
      safeBodyNested_to_gen_Hinit
        (fun MSpecs => safeFnBodySoundNestedProp_of_stage1b MSpecs hext_wf hsafe_wf hbc)
        (@Hinit inst γt))
    hout

/-- Stage 2b DAG `.NotStuck` adequacy proving termination at `.eff .abort`
    (`allowUnwind = False`, `allowAbort = True`, `φ := fun _ => False`). -/
theorem pl_adequate_abort_of_linkedProgDag_wp
    {GF : BundledGFunctors} [LeanDev.LLBC.Iris.LLBCBaseGpreS .hasLC GF]
    {Eff : LeanDev.ITree.Effect} {lp : LinkedProgNested Eff}
    (hnodup : (lp.allSigs.map (·.name)).Nodup)
    (hext_wf : ∀ ef ∈ lp.externFuns, ef.WellFormedDag)
    (hsafe_wf : ∀ fd ∈ lp.safeFuns, funDeclDagSigWF fd.toSymbolicFunDecl = Bool.true := by decide)
    (hbc : ∀ fd ∈ lp.safeFuns, ∃ f_sem, lp.fnEnv fd.decl.name = some f_sem ∧
      BorrowChecksSafeNested lp.toSymbolicProg lp.fnEnv fd.toSymbolicFunDecl f_sem)
    {sig : FunSig} (hfind_sig : lp.findSig? sig.name = some sig)
    (hparams : sig.params = [] := by rfl)
    (hnb : (LeanDev.LLBCSharp.toSymbolicTy sig.retTy).hasBorrows = Bool.false := by rfl)
    {f_sem : LeanDev.LLBCSharp.FnSem Eff} (hfind_sem : lp.fnEnv sig.name = some f_sem)
    (Hinit : ∀ [LeanDev.LLBC.Iris.LLBCBaseGS .hasLC GF] (γt : ThreadId),
      let _ : LeanDev.LLBC.Iris.LLBCGS .hasLC GF := lpNestedGS lp;
      ⊢@{IProp GF} |={⊤}=>
        ∃ (MSpecs : ThreadId → LeanDev.ITree.Iris.MagicSpecs GF Eff),
          ⌜∀ ef ∈ lp.externFuns, ExternFnBodySoundNested .NotStuck MSpecs lp ef⌝ ∗
          LeanDev.ITree.Iris.wpWithAbort (MSpecs γt) ⊤ iprop(False) iprop(True)
            (f_sem []) (fun _ => iprop(False)))
    (hout : sig.outlives = [] := by rfl) :
    _root_.Iris.ProgramLogic.adequate .NotStuck (LeanDev.PL.Iris.Expr.call sig.name [])
      (initPLProgRtState lp.toPLProg) (fun v _ => v = .eff .abort) :=
  pl_adequate_abort_of_linkedProgDag_wp_gen (GF := GF) hnodup hext_wf hbc hfind_sig
    hparams hnb hfind_sem
    (fun [inst : LeanDev.LLBC.Iris.LLBCBaseGS .hasLC GF] γt =>
      safeBodyNested_to_gen_Hinit
        (fun MSpecs => safeFnBodySoundNestedProp_of_dag MSpecs hext_wf hsafe_wf hbc)
        (@Hinit inst γt))
    hout

/-! ## 2. Plain-Return & Concrete-Literal Specializations -/

/-- Plain-return Stage 1b `.NotStuck` adequacy discharging `SafeFnBodySoundNestedProp` internally. -/
theorem pl_safe_of_linkedProgNested_wp_plain
    {GF : BundledGFunctors} [LeanDev.LLBC.Iris.LLBCBaseGpreS .hasLC GF]
    {Eff : LeanDev.ITree.Effect} {lp : LinkedProgNested Eff}
    (hnodup : (lp.allSigs.map (·.name)).Nodup)
    (hext_wf : ∀ ef ∈ lp.externFuns, ef.WellFormed)
    (hsafe_wf : ∀ fd ∈ lp.safeFuns, funDeclNestedSigWF fd.toSymbolicFunDecl = Bool.true := by decide)
    (hbc : ∀ fd ∈ lp.safeFuns, ∃ f_sem, lp.fnEnv fd.decl.name = some f_sem ∧
      BorrowChecksSafeNested lp.toSymbolicProg lp.fnEnv fd.toSymbolicFunDecl f_sem)
    {sig : FunSig} (hfind_sig : lp.findSig? sig.name = some sig)
    (hparams : sig.params = [] := by rfl)
    (hnb : (LeanDev.LLBCSharp.toSymbolicTy sig.retTy).hasBorrows = Bool.false := by rfl)
    {f_sem : LeanDev.LLBCSharp.FnSem Eff} (hfind_sem : lp.fnEnv sig.name = some f_sem)
    (φ : LeanDev.LLBCSharp.DataVal → Prop)
    (Hinit : ∀ [LeanDev.LLBC.Iris.LLBCBaseGS .hasLC GF] (γt : ThreadId),
      let _ : LeanDev.LLBC.Iris.LLBCGS .hasLC GF := lpNestedGS lp;
      ⊢@{IProp GF} |={⊤}=>
        ∃ (MSpecs : ThreadId → LeanDev.ITree.Iris.MagicSpecs GF Eff),
          ⌜∀ ef ∈ lp.externFuns, ExternFnBodySoundNested .NotStuck MSpecs lp ef⌝ ∗
          LeanDev.ITree.Iris.wp (MSpecs γt) ⊤ (f_sem [])
            (fun r => iprop(⌜Sum.casesOn r (fun ret => φ ret.1) (fun _ => False)⌝)))
    (hout : sig.outlives = [] := by rfl) :
    _root_.Iris.ProgramLogic.adequate .NotStuck (LeanDev.PL.Iris.Expr.call sig.name [])
      (initPLProgRtState lp.toPLProg) (fun v _ => PLCallPostITreePlainSig sig φ v) :=
  pl_safe_of_linkedProgNested_wp_plain_gen (GF := GF) hnodup hext_wf hbc hfind_sig
    hparams hnb hfind_sem φ
    (fun [inst : LeanDev.LLBC.Iris.LLBCBaseGS .hasLC GF] γt =>
      safeBodyNested_to_gen_Hinit
        (fun MSpecs => safeFnBodySoundNestedProp_of_stage1b MSpecs hext_wf hsafe_wf hbc)
        (@Hinit inst γt))
    hout

/-- Plain-return Stage 2b DAG `.NotStuck` adequacy discharging `SafeFnBodySoundNestedProp` internally
    under `ExternFunNested.WellFormedDag`. -/
theorem pl_safe_of_linkedProgDag_wp_plain
    {GF : BundledGFunctors} [LeanDev.LLBC.Iris.LLBCBaseGpreS .hasLC GF]
    {Eff : LeanDev.ITree.Effect} {lp : LinkedProgNested Eff}
    (hnodup : (lp.allSigs.map (·.name)).Nodup)
    (hext_wf : ∀ ef ∈ lp.externFuns, ef.WellFormedDag)
    (hsafe_wf : ∀ fd ∈ lp.safeFuns, funDeclDagSigWF fd.toSymbolicFunDecl = Bool.true := by decide)
    (hbc : ∀ fd ∈ lp.safeFuns, ∃ f_sem, lp.fnEnv fd.decl.name = some f_sem ∧
      BorrowChecksSafeNested lp.toSymbolicProg lp.fnEnv fd.toSymbolicFunDecl f_sem)
    {sig : FunSig} (hfind_sig : lp.findSig? sig.name = some sig)
    (hparams : sig.params = [] := by rfl)
    (hnb : (LeanDev.LLBCSharp.toSymbolicTy sig.retTy).hasBorrows = Bool.false := by rfl)
    {f_sem : LeanDev.LLBCSharp.FnSem Eff} (hfind_sem : lp.fnEnv sig.name = some f_sem)
    (φ : LeanDev.LLBCSharp.DataVal → Prop)
    (Hinit : ∀ [LeanDev.LLBC.Iris.LLBCBaseGS .hasLC GF] (γt : ThreadId),
      let _ : LeanDev.LLBC.Iris.LLBCGS .hasLC GF := lpNestedGS lp;
      ⊢@{IProp GF} |={⊤}=>
        ∃ (MSpecs : ThreadId → LeanDev.ITree.Iris.MagicSpecs GF Eff),
          ⌜∀ ef ∈ lp.externFuns, ExternFnBodySoundNested .NotStuck MSpecs lp ef⌝ ∗
          LeanDev.ITree.Iris.wp (MSpecs γt) ⊤ (f_sem [])
            (fun r => iprop(⌜Sum.casesOn r (fun ret => φ ret.1) (fun _ => False)⌝)))
    (hout : sig.outlives = [] := by rfl) :
    _root_.Iris.ProgramLogic.adequate .NotStuck (LeanDev.PL.Iris.Expr.call sig.name [])
      (initPLProgRtState lp.toPLProg) (fun v _ => PLCallPostITreePlainSig sig φ v) :=
  pl_safe_of_linkedProgDag_wp_plain_gen (GF := GF) hnodup hext_wf hbc hfind_sig
    hparams hnb hfind_sem φ
    (fun [inst : LeanDev.LLBC.Iris.LLBCBaseGS .hasLC GF] γt =>
      safeBodyNested_to_gen_Hinit
        (fun MSpecs => safeFnBodySoundNestedProp_of_dag MSpecs hext_wf hsafe_wf hbc)
        (@Hinit inst γt))
    hout

/-- Concrete-literal Stage 1b `.NotStuck` adequacy discharging `SafeFnBodySoundNestedProp` internally. -/
theorem pl_adequate_lit_of_linkedProgNested_wp
    {GF : BundledGFunctors} [LeanDev.LLBC.Iris.LLBCBaseGpreS .hasLC GF]
    {Eff : LeanDev.ITree.Effect} {lp : LinkedProgNested Eff}
    (hnodup : (lp.allSigs.map (·.name)).Nodup)
    (hext_wf : ∀ ef ∈ lp.externFuns, ef.WellFormed)
    (hsafe_wf : ∀ fd ∈ lp.safeFuns, funDeclNestedSigWF fd.toSymbolicFunDecl = Bool.true := by decide)
    (hbc : ∀ fd ∈ lp.safeFuns, ∃ f_sem, lp.fnEnv fd.decl.name = some f_sem ∧
      BorrowChecksSafeNested lp.toSymbolicProg lp.fnEnv fd.toSymbolicFunDecl f_sem)
    {sig : FunSig} (l : Lit) (hfind_sig : lp.findSig? sig.name = some sig)
    (hparams : sig.params = [] := by rfl)
    (hnb : (LeanDev.LLBCSharp.toSymbolicTy sig.retTy).hasBorrows = Bool.false := by rfl)
    {f_sem : LeanDev.LLBCSharp.FnSem Eff} (hfind_sem : lp.fnEnv sig.name = some f_sem)
    (Hinit : ∀ [LeanDev.LLBC.Iris.LLBCBaseGS .hasLC GF] (γt : ThreadId),
      let _ : LeanDev.LLBC.Iris.LLBCGS .hasLC GF := lpNestedGS lp;
      ⊢@{IProp GF} |={⊤}=>
        ∃ (MSpecs : ThreadId → LeanDev.ITree.Iris.MagicSpecs GF Eff),
          ⌜∀ ef ∈ lp.externFuns, ExternFnBodySoundNested .NotStuck MSpecs lp ef⌝ ∗
          LeanDev.ITree.Iris.wp (MSpecs γt) ⊤ (f_sem [])
            (fun r => iprop(⌜Sum.casesOn r (fun ret => ret.1 = .lit l) (fun _ => False)⌝)))
    (hout : sig.outlives = [] := by rfl) :
    _root_.Iris.ProgramLogic.adequate .NotStuck
      (LeanDev.PL.Iris.Expr.call sig.name [])
      (initPLProgRtState lp.toPLProg)
      (fun v _ => v = .val [.lit (LeanDev.PL.compileLit l)]) :=
  pl_adequate_lit_of_linkedProgNested_wp_gen (GF := GF) hnodup hext_wf hbc l hfind_sig
    hparams hnb hfind_sem
    (fun [inst : LeanDev.LLBC.Iris.LLBCBaseGS .hasLC GF] γt =>
      safeBodyNested_to_gen_Hinit
        (fun MSpecs => safeFnBodySoundNestedProp_of_stage1b MSpecs hext_wf hsafe_wf hbc)
        (@Hinit inst γt))
    hout

/-- Concrete-literal Stage 2b DAG `.NotStuck` adequacy discharging `SafeFnBodySoundNestedProp` internally
    under `ExternFunNested.WellFormedDag`. -/
theorem pl_adequate_lit_of_linkedProgDag_wp
    {GF : BundledGFunctors} [LeanDev.LLBC.Iris.LLBCBaseGpreS .hasLC GF]
    {Eff : LeanDev.ITree.Effect} {lp : LinkedProgNested Eff}
    (hnodup : (lp.allSigs.map (·.name)).Nodup)
    (hext_wf : ∀ ef ∈ lp.externFuns, ef.WellFormedDag)
    (hsafe_wf : ∀ fd ∈ lp.safeFuns, funDeclDagSigWF fd.toSymbolicFunDecl = Bool.true := by decide)
    (hbc : ∀ fd ∈ lp.safeFuns, ∃ f_sem, lp.fnEnv fd.decl.name = some f_sem ∧
      BorrowChecksSafeNested lp.toSymbolicProg lp.fnEnv fd.toSymbolicFunDecl f_sem)
    {sig : FunSig} (l : Lit) (hfind_sig : lp.findSig? sig.name = some sig)
    (hparams : sig.params = [] := by rfl)
    (hnb : (LeanDev.LLBCSharp.toSymbolicTy sig.retTy).hasBorrows = Bool.false := by rfl)
    {f_sem : LeanDev.LLBCSharp.FnSem Eff} (hfind_sem : lp.fnEnv sig.name = some f_sem)
    (Hinit : ∀ [LeanDev.LLBC.Iris.LLBCBaseGS .hasLC GF] (γt : ThreadId),
      let _ : LeanDev.LLBC.Iris.LLBCGS .hasLC GF := lpNestedGS lp;
      ⊢@{IProp GF} |={⊤}=>
        ∃ (MSpecs : ThreadId → LeanDev.ITree.Iris.MagicSpecs GF Eff),
          ⌜∀ ef ∈ lp.externFuns, ExternFnBodySoundNested .NotStuck MSpecs lp ef⌝ ∗
          LeanDev.ITree.Iris.wp (MSpecs γt) ⊤ (f_sem [])
            (fun r => iprop(⌜Sum.casesOn r (fun ret => ret.1 = .lit l) (fun _ => False)⌝)))
    (hout : sig.outlives = [] := by rfl) :
    _root_.Iris.ProgramLogic.adequate .NotStuck
      (LeanDev.PL.Iris.Expr.call sig.name [])
      (initPLProgRtState lp.toPLProg)
      (fun v _ => v = .val [.lit (LeanDev.PL.compileLit l)]) :=
  pl_adequate_lit_of_linkedProgDag_wp_gen (GF := GF) hnodup hext_wf hbc l hfind_sig
    hparams hnb hfind_sem
    (fun [inst : LeanDev.LLBC.Iris.LLBCBaseGS .hasLC GF] γt =>
      safeBodyNested_to_gen_Hinit
        (fun MSpecs => safeFnBodySoundNestedProp_of_dag MSpecs hext_wf hsafe_wf hbc)
        (@Hinit inst γt))
    hout

/-- Congruence of `BorrowChecksSafeNested` along `fnEnv` agreement on `fd.body.calledFuns`. -/
theorem _root_.LeanDev.BorrowChecksSafeNested.congr_fnEnv {Eff : LeanDev.ITree.Effect}
    {prog : LeanDev.LLBCSharp.Prog} {fnEnv₀ fnEnv₁ : LeanDev.LLBCSharp.FnEnv Eff}
    {fd : LeanDev.LLBCSharp.FunDecl} {fSem : LeanDev.LLBCSharp.FnSem Eff}
    (h : ∀ fn ∈ fd.body.calledFuns, fnEnv₁ fn = fnEnv₀ fn)
    (hbc : BorrowChecksSafeNested prog fnEnv₀ fd fSem) :
    BorrowChecksSafeNested prog fnEnv₁ fd fSem := by
  have h' : ∀ fn, fd.body.callsFun? fn = Bool.true → fnEnv₁ fn = fnEnv₀ fn :=
    fun fn hc => h fn (fd.body.callsFun?_mem_calledFuns fn hc)
  rcases hbc with hflat | hnest | ⟨hnot1b, hdag⟩
  · exact .inl (LeanDev.LLBCSharp.BorrowChecksSem.congr_fnEnv h' hflat)
  · exact .inr (.inl (LeanDev.LLBCSharp.BorrowChecksSemNested.congr_fnEnv h' hnest))
  · exact .inr (.inr ⟨hnot1b, LeanDev.LLBCSharp.BorrowChecksSemDag.congr_fnEnv h' hdag⟩)

end LeanDev.LLBC
