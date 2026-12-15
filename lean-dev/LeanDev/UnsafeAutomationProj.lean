/-
  Stage 1a Projector, Open-`SemAdtEnv`, Arity-Generic `ExternFnBodySound`, `SpecE`, and `PL`
  Heap Automation Helpers (`LeanDev/UnsafeAutomationProj.lean`).

  Clean companion module to `UnsafeAutomation.lean` (keeping `UnsafeAutomation.lean` untouched)
  plus `LeanDev.Examples.Lib.GhostKit`. Provides:
  1. `SemAdtEnv` & `SemAdtEntry` constructors (`semAdtEnvOfHandlers`, `semAdtEnvOfNamed`,
     `mkSimpleAdtEntry` with automatic affine `hProjTy`/`hForget`/`hForgetVal`).
  2. Stage 1a `ConcreteAbsInterpProjG` & `funSpecPost` projector/panic/abort combinators
     (`concreteAbsInterpProjG_empty_unit`, `concreteAbsInterpProjG_of_recover_shr`,
      `concreteAbsInterpProjG_of_emit_proj`, `concreteAbsInterpProjG_shr_single`,
      `extern_post_proj_single`, `extern_post_abort`, `extern_post_panic_plain`,
      `extern_post_panic_shr_0`, `extern_post_panic_proj_single`, `extern_post_panic_mut_0`).
  3. Arity-generic `ExternFnBodySound` entry & callback helpers
     (`externFnBodySound_of_fnLean_{0,1,2,3}`, `externFnBodySound_of_fnLeanPanic_{0,1,2,3}`,
      `extern_sound_start`, `extern_callback_step`, `extern_callback_onUnwind_step`,
      `cast_eraseTuple_eq`, `magicSpecs_of_gs_eq`, `wpWith_specE_hoare_call`,
      `wpWithAbort_specE_hoare_call`, `wpWithFail_specE_hoare_call`).
  4. Shared `ContSpec` & `MagicSpecs.ofDomainsFix` domain-dispatch helpers.
  5. Centralized `toSymbolicTy`, `hasMutSignature`, & `symEvalStmtITree_congr_noCalls` simp pack.
  6. Compact `PL` heap, `List.replicate`, `evalBinOp`, `later`, `onUnwind`, & `callWrap`/`ownBlocks` helpers.
  7. Centralized `LLBC.Ty` / `toSymbolicTy` / `DataVal` codec helpers (`toLLBCTy_toSymbolicTy`,
     `hasBorrows_toSymbolicTy`, `sizeof_toSymbolicTy`, `isSync_toSymbolicTy`, `isSend_toSymbolicTy`,
     `tyMatchesLLBC_to_ownPlainValTy`, `tyMatchesLLBC_to_ownPlainValTyLLBC`,
     `modelValHasTy_exists_raw`, `ownPlainValTyLLBC_exists_raw`).
  8. Shared `ITree.Iris` conditional, `BackClosure`, & `Int` `DataVal` loop helpers
     (`wpWith_ite_true`, `wpWith_ite_false`, `wpWithAbort_ite_true`, `wpWithAbort_ite_false`,
      `wpWithFail_ite_true`, `wpWithFail_ite_false`, `exists_ret_bind`,
      `exists_ret_partialApplyChildOut`, `exists_ret_wrapBackClosure`,
      `exists_ret_wrapBackResolvePendingLoan`, `exists_ret_ite_wrapNestedMainBack`,
      `int_eq_of_toDataValD_eq`, `dataValHasTy_toDataVal_int`).
  9. Canonical `LinkedProg` → `LLBCGS` adapter (`lpLLBCGS`).
-/
import LeanDev.UnsafeAutomation
import LeanDev.Examples.Lib.GhostKit

namespace LeanDev.UnsafeAutomation

open LeanDev
open LeanDev.ITree LeanDev.ITree.Iris
open LeanDev.LLBC
open LeanDev.LLBCSharp
open LeanDev.LLBCSharp.IrisWP
open _root_.Iris _root_.Iris.Std _root_.Iris.BI _root_.Iris.ProofMode _root_.Iris.ProgramLogic

/-! ## 1. Open `SemAdtEnv` & `SemAdtEntry` Constructors -/

section OpenSemAdtHelpers

variable {hlc : HasLC} {GF : BundledGFunctors} [LLBC.Iris.LLBCBaseGS hlc GF]

/-- Build an open `LLBC.Iris.SemAdtEnv` from a partial handler, falling back to `SemAdtEntry.empty`. -/
def semAdtEnvOfHandlers
    (handlers : (s : LLBC.AdtSpec) → List (LLBC.Ty × LLBC.Iris.SemTyInterp hlc GF) →
      Option (LLBC.Iris.SemAdtEntry hlc GF s)) :
    LLBC.Iris.SemAdtEnv hlc GF :=
  fun s args => (handlers s args).getD (LLBC.Iris.SemAdtEntry.empty s)

theorem semAdtEnvOfHandlers_wf
    (handlers : (s : LLBC.AdtSpec) → List (LLBC.Ty × LLBC.Iris.SemTyInterp hlc GF) →
      Option (LLBC.Iris.SemAdtEntry hlc GF s)) :
    LLBC.Iris.WellFormedSemAdtEnv (semAdtEnvOfHandlers (hlc := hlc) (GF := GF) handlers) :=
  LLBC.Iris.WellFormedSemAdtEnv.ofEntries _

theorem semAdtEnvOfHandlers_eq_some
    {handlers : (s : LLBC.AdtSpec) → List (LLBC.Ty × LLBC.Iris.SemTyInterp hlc GF) →
      Option (LLBC.Iris.SemAdtEntry hlc GF s)}
    {s : LLBC.AdtSpec} {args : List (LLBC.Ty × LLBC.Iris.SemTyInterp hlc GF)}
    {e : LLBC.Iris.SemAdtEntry hlc GF s}
    (h : handlers s args = some e) :
    semAdtEnvOfHandlers handlers s args = e := by
  simp [semAdtEnvOfHandlers, h]

/-- Build an open `LLBC.Iris.SemAdtEnv` from an association list keyed by `LLBC.AdtName`. -/
def semAdtEnvOfNamed
    (entries : List (LLBC.AdtName ×
      ((s : LLBC.AdtSpec) → List (LLBC.Ty × LLBC.Iris.SemTyInterp hlc GF) →
        Option (LLBC.Iris.SemAdtEntry hlc GF s)))) :
    LLBC.Iris.SemAdtEnv hlc GF :=
  semAdtEnvOfHandlers fun s args =>
    (entries.find? fun p => p.1 == s.name).bind fun p => p.2 s args

theorem semAdtEnvOfNamed_wf
    (entries : List (LLBC.AdtName ×
      ((s : LLBC.AdtSpec) → List (LLBC.Ty × LLBC.Iris.SemTyInterp hlc GF) →
        Option (LLBC.Iris.SemAdtEntry hlc GF s)))) :
    LLBC.Iris.WellFormedSemAdtEnv (semAdtEnvOfNamed (hlc := hlc) (GF := GF) entries) :=
  semAdtEnvOfHandlers_wf _

@[simp] theorem semAdtEnvOfNamed_nil (s : LLBC.AdtSpec)
    (args : List (LLBC.Ty × LLBC.Iris.SemTyInterp hlc GF)) :
    semAdtEnvOfNamed (hlc := hlc) (GF := GF) [] s args = LLBC.Iris.SemAdtEntry.empty s := rfl

theorem semAdtEnvOfNamed_cons_eq
    {name : LLBC.AdtName}
    {handler : (s : LLBC.AdtSpec) → List (LLBC.Ty × LLBC.Iris.SemTyInterp hlc GF) →
      Option (LLBC.Iris.SemAdtEntry hlc GF s)}
    {rest : List (LLBC.AdtName ×
      ((s : LLBC.AdtSpec) → List (LLBC.Ty × LLBC.Iris.SemTyInterp hlc GF) →
        Option (LLBC.Iris.SemAdtEntry hlc GF s)))}
    {s : LLBC.AdtSpec} {args : List (LLBC.Ty × LLBC.Iris.SemTyInterp hlc GF)}
    (hname : s.name = name) :
    semAdtEnvOfNamed ((name, handler) :: rest) s args =
      (handler s args).getD (LLBC.Iris.SemAdtEntry.empty s) := by
  simp [semAdtEnvOfNamed, semAdtEnvOfHandlers, List.find?, hname]

theorem semAdtEnvOfNamed_cons_ne
    {name : LLBC.AdtName}
    {handler : (s : LLBC.AdtSpec) → List (LLBC.Ty × LLBC.Iris.SemTyInterp hlc GF) →
      Option (LLBC.Iris.SemAdtEntry hlc GF s)}
    {rest : List (LLBC.AdtName ×
      ((s : LLBC.AdtSpec) → List (LLBC.Ty × LLBC.Iris.SemTyInterp hlc GF) →
        Option (LLBC.Iris.SemAdtEntry hlc GF s)))}
    {s : LLBC.AdtSpec} {args : List (LLBC.Ty × LLBC.Iris.SemTyInterp hlc GF)}
    (hne : name ≠ s.name) :
    semAdtEnvOfNamed ((name, handler) :: rest) s args =
      semAdtEnvOfNamed rest s args := by
  have hbeq : (name == s.name) = Bool.false := beq_false_of_ne hne
  simp [semAdtEnvOfNamed, semAdtEnvOfHandlers, List.find?, hbeq]

/-- Construct a `LLBC.Iris.SemAdtEntry` for a region-free ADT (`s.regionArgs = []`) with
    `adtProj := False` and automatic affine `hProjTy`, `hForget`, and `hForgetVal`. -/
def mkSimpleAdtEntry (s : LLBC.AdtSpec) (hno_reg : s.regionArgs = [])
    (adtOwn : LLBC.ThreadId → LLBC.ModelVal → LLBC.ModelVal → PL.PLVal → IProp GF)
    (adtShr : LLBC.ThreadId → _root_.Iris.Qp → PL.Addr → LLBC.ModelVal → LLBC.ModelVal → IProp GF)
    (timeless_own : ∀ γt mv aux vs, BI.Timeless (adtOwn γt mv aux vs))
    (fractional_shr : ∀ γt a mv aux, Fractional (fun q => adtShr γt q a mv aux))
    (share : ∀ {E : CoPset} {γt : LLBC.ThreadId} {a : PL.Addr} {mv ownAux : LLBC.ModelVal}
      {vs : PL.PLVal},
      vs.length = s.sizeof →
      ⊢ (a ↦slice vs) ∗ adtOwn γt mv ownAux vs ={E}=∗ ∃ shrAux, adtShr γt 1 a mv shrAux)
    (unshare : ∀ {E : CoPset} {γt : LLBC.ThreadId} {a : PL.Addr} {mv shrAux : LLBC.ModelVal},
      ↑LLBC.Iris.syncN ⊆ E →
      ⊢ adtShr γt 1 a mv shrAux ={E}=∗
        ∃ ownAux' vs', ⌜vs'.length = s.sizeof⌝ ∗ (a ↦slice vs') ∗ adtOwn γt mv ownAux' vs')
    (hSend : s.flags.isSend = Bool.true →
      ∀ mv aux vs γt γt', LLBC.ModelValHasTy mv s.model →
        (adtOwn γt mv aux vs ⊢ adtOwn γt' mv aux vs))
    (hSync : s.flags.isSync = Bool.true →
      ∀ mv aux q a γt γt', LLBC.ModelValHasTy mv s.model →
        (adtShr γt q a mv aux ⊢ adtShr γt' q a mv aux)) :
    LLBC.Iris.SemAdtEntry hlc GF s where
  adtOwn := adtOwn
  adtShr := adtShr
  timeless_own := timeless_own
  fractional_shr := fractional_shr
  share := share
  unshare := unshare
  hSend := hSend
  hSync := hSync
  shareKeyed := fun h => absurd hno_reg h
  unshareKeyed := fun h => absurd hno_reg h
  adtProj := fun _ _ _ _ => iprop(False)
  hProjSend := fun _ _ _ _ _ _ => BI.entails_refl
  hProjTy := fun _ _ _ _ => by iintro H; iexfalso; iexact H
  forgetBackVal := LLBC.adtForgetBackVal s
  hForget := by
    intro _ _ _ _ _ _
    iintro _
    rw [hno_reg, List.length_nil, List.range_zero]
    imodintro
    istop
    exact BI.BigSepL.bigSepL_nil_intro
  hForgetVal := fun _ _ => rfl

end OpenSemAdtHelpers

/-! ## 2. Stage 1a Projector & `funSpecPost` Combinators -/

section Stage1aProjectorCombinators

variable {hlc : HasLC} {GF : BundledGFunctors} [LLBC.Iris.LLBCGS hlc GF]
variable {Eff : LeanDev.ITree.Effect} [HasMagicSpecs GF Eff]

/-- Discharge a completely empty single-region `ConcreteAbsInterpProjG` (`unitBackITree`,
    all input/output loan/projector/shr lists empty). -/
theorem concreteAbsInterpProjG_empty_unit
    {γt : LLBC.ThreadId} {E : CoPset} {r : LLBCSharp.RegionVar} :
    ⊢@{IProp GF}
      ConcreteAbsInterpProjG (Eff := Eff) γt E r [] [] [] [] [] [] [] [] unitBackITree Bool.true := by
  unfold ConcreteAbsInterpProjG
  isplit
  · iintro %_ ⟨Hbag, Hproj⟩
    imodintro
    isplitl [Hbag]; · iexact Hbag
    · iexact Hproj
  · iintro %loanHVs %Φ_fail %Ψ %hlen_lh Hwp ⟨Hloans, Hpmut, Hbag, Hproj⟩
    iclear Hloans Hpmut
    have hnil : loanHVs = [] := List.eq_nil_of_length_eq_zero (by simpa using hlen_lh)
    subst hnil
    irevert Hwp
    dsimp only [unitBackITree, wpMWithFail, wpWithFail]
    rw [wpWithAbort_ret]
    iintro Hfupd_Ψ
    imod Hfupd_Ψ with HΨ
    imodintro
    iexists []
    isplitl []; · ipureintro; rfl
    iframe HΨ
    isplitl []; · unfold concreteAbsMutOutputs; dsimp only [List.length, List.take]; itrivial
    isplitl []; · unfold concreteProjMut; dsimp only [List.length, List.drop]; ipureintro; trivial
    isplitl [Hbag]; · iexact Hbag
    · iexact Hproj

/-- Discharge `ConcreteAbsInterpProjG` for a borrow-creating `emitBack := false` extern
    (`loansIn = []`, `projMutIn = []`, `borrowsOut = []`, `projMutOut = []`, `projShrOut = []`)
    from a single `Hrecover` step recovering `rawShrTokBag γt shrOut` from `Res ∗ rawShrTokBag γt shrIn ∗ concreteProjShr γt r projShrIn`. -/
theorem concreteAbsInterpProjG_of_recover_shr
    {γt : LLBC.ThreadId} {E : CoPset} {r : LLBCSharp.RegionVar}
    {projShrIn : List (LLBCSharp.Ty × LLBC.Val)}
    {shrIn shrOut : List (LLBC.Loan × ShrFrac × LLBC.Val)}
    (Res : IProp GF)
    (Hrecover : Res ∗ rawShrTokBag γt shrIn ∗ concreteProjShr γt r projShrIn ⊢
      |={E}=> rawShrTokBag γt shrOut) :
    Res ⊢
      ConcreteAbsInterpProjG (Eff := Eff) γt E r
        [] [] projShrIn [] [] [] shrIn shrOut unitBackITree Bool.true := by
  iintro Hres
  unfold ConcreteAbsInterpProjG
  isplit
  · iintro %_ ⟨Hbag, Hconc⟩
    ihave Hout : (|={E}=> rawShrTokBag γt shrOut) $$ [Hres Hbag Hconc]
    · iapply Hrecover; iframe Hres Hbag Hconc
    imod Hout with Hout
    imodintro
    isplitl [Hout]; · iexact Hout
    · unfold concreteProjShr; ipureintro; trivial
  · iintro %loanHVs %Φ_fail %Ψ %hlen_lh Hwp ⟨_, _, Hbag, Hconc⟩
    have hnil : loanHVs = [] := List.eq_nil_of_length_eq_zero (by simpa using hlen_lh)
    subst hnil
    irevert Hwp
    dsimp only [unitBackITree, wpMWithFail, wpWithFail]
    rw [wpWithAbort_ret]
    iintro Hfupd_Ψ
    imod Hfupd_Ψ with HΨ
    ihave Hout : (|={E}=> rawShrTokBag γt shrOut) $$ [Hres Hbag Hconc]
    · iapply Hrecover; iframe Hres Hbag Hconc
    imod Hout with Hout
    imodintro
    iexists []
    isplitl []; · ipureintro; rfl
    iframe HΨ Hout
    isplitl []; · unfold concreteAbsMutOutputs; dsimp only [List.length, List.take]; itrivial
    isplitl []; · unfold concreteProjMut; dsimp only [List.length, List.drop]; ipureintro; trivial
    · unfold concreteProjShr; ipureintro; trivial

/-- Discharge `ConcreteAbsInterpProjG` for a guard-consuming `emitBack := false` extern
    (`loansIn = []`, `projMutIn = []`, `projShrIn = []`, `borrowsOut = []`, `projMutOut = []`)
    emitting `concreteProjShr γt r projShrOut` from `Res` while passing `rawShrTokBag γt shrIn` through. -/
theorem concreteAbsInterpProjG_of_emit_proj
    {γt : LLBC.ThreadId} {E : CoPset} {r : LLBCSharp.RegionVar}
    {projShrOut : List (LLBCSharp.Ty × LLBC.Val)}
    {shrIn : List (LLBC.Loan × ShrFrac × LLBC.Val)}
    (Res : IProp GF)
    (Hemit : Res ⊢ concreteProjShr γt r projShrOut) :
    Res ⊢
      ConcreteAbsInterpProjG (Eff := Eff) γt E r
        [] [] [] [] [] projShrOut shrIn shrIn unitBackITree Bool.true := by
  iintro Hres
  unfold ConcreteAbsInterpProjG
  isplit
  · iintro %_ ⟨Hbag, _⟩
    imodintro
    isplitl [Hbag]; · iexact Hbag
    · iapply Hemit; iexact Hres
  · iintro %loanHVs %Φ_fail %Ψ %hlen_lh Hwp ⟨_, _, Hbag, _⟩
    have hnil : loanHVs = [] := List.eq_nil_of_length_eq_zero (by simpa using hlen_lh)
    subst hnil
    irevert Hwp
    dsimp only [unitBackITree, wpMWithFail, wpWithFail]
    rw [wpWithAbort_ret]
    iintro Hfupd_Ψ
    imod Hfupd_Ψ with HΨ
    imodintro
    iexists []
    isplitl []; · ipureintro; rfl
    iframe HΨ Hbag
    isplitl []; · unfold concreteAbsMutOutputs; dsimp only [List.length, List.take]; itrivial
    isplitl []; · unfold concreteProjMut; dsimp only [List.length, List.drop]; ipureintro; trivial
    · iapply Hemit; iexact Hres

/-- Discharge `ConcreteAbsInterpProjG` for a shared reborrow `emitBack := false` region
    (`loansIn = []`, `projMutIn = []`, `projShrIn = []`, `borrowsOut = []`, `projMutOut = []`,
     `projShrOut = []`) transforming `rawShrTokBag γt shrIn` into `rawShrTokBag γt shrOut`. -/
theorem concreteAbsInterpProjG_shr_single
    {γt : LLBC.ThreadId} {E : CoPset} {r : LLBCSharp.RegionVar}
    {shrIn shrOut : List (LLBC.Loan × ShrFrac × LLBC.Val)}
    (Res : IProp GF)
    (Hreclaim : Res ∗ rawShrTokBag γt shrIn ⊢ |={E}=> rawShrTokBag γt shrOut) :
    Res ⊢
      ConcreteAbsInterpProjG (Eff := Eff) γt E r
        [] [] [] [] [] [] shrIn shrOut unitBackITree Bool.true := by
  refine (concreteAbsInterpProjG_of_recover_shr (Eff := Eff) (γt := γt) (E := E) (r := r)
    (projShrIn := []) (shrIn := shrIn) (shrOut := shrOut) Res ?_)
  iintro ⟨Hres, Hbag, _⟩
  iapply Hreclaim
  iframe Hres Hbag

/-- Discharge `funSpecPost γt E i (.val vs_ret)` for single-region (`regions = [ρ]`,
    `hasMutSignature = Bool.false`, `hasProjSig = Bool.true`) externs with empty `shrRets`. -/
theorem extern_post_proj_single {prog : LLBCSharp.Prog}
    {γt : LLBC.ThreadId} {E : CoPset}
    {i : FunSpecIdx (hlc := hlc) (GF := GF) (Eff := Eff) prog}
    {vs_ret : PL.PLVal} {ρ : LLBCSharp.RegionVar}
    (v_ret_llbc : LLBC.Val) (hv_ret : DataVal)
    (hregs : i.fd.regions = [ρ])
    (hno_mut : i.fd.hasMutSignature = Bool.false)
    (hproj : i.fd.hasProjSig = Bool.true)
    (hlen_vs : vs_ret.length = i.fd.retTy.sizeof)
    (his_llbc : v_ret_llbc.isLLBC = Bool.true)
    (hno_loan : v_ret_llbc.hasOuterLoan = Bool.false)
    (hlen_v : v_ret_llbc.sizeof = i.fd.retTy.sizeof)
    (htm : TyMatchesLLBC i.fd.retTy v_ret_llbc hv_ret)
    (hshr_empty : llbcShrLeaves i.fd.retTy v_ret_llbc hv_ret = [] := by rfl) :
    LLBC.Iris.ownVal γt v_ret_llbc vs_ret -∗
    (|={E}=> i.Ψ_itree (.inl (hv_ret, []))) -∗
    ConcreteAbsInterpProjG (Eff := Eff) γt E ρ
      (llbcLoansAt ρ i.fd.retTy v_ret_llbc)
      (llbcMutProjSlotsAt ρ i.fd.retTy v_ret_llbc)
      (adtShrSlotsAt ρ i.fd.retTy v_ret_llbc)
      (llbcBorrowsOutListAt ρ i.fd.params i.arg_llbcs)
      ((i.fd.params.zip i.arg_llbcs).flatMap fun q => llbcMutProjSlotsAt ρ q.1.2 q.2)
      ((i.fd.params.zip i.arg_llbcs).flatMap fun q => adtShrSlotsAt ρ q.1.2 q.2)
      (shrTokAt ρ []) (shrTokAt ρ i.shrArgs) unitBackITree (!i.fd.emitBack) -∗
    funSpecPost γt E i (.val vs_ret) := by
  iintro Hown HΨ Habs
  have _hno_ns : i.fd.hasNonStaticMutSignature = Bool.false :=
    hasNonStaticMutSignature_false_of_hasMutSignature_false hno_mut
  iapply (extern_post_plain v_ret_llbc hv_ret hno_mut hlen_vs his_llbc hno_loan hlen_v htm hshr_empty)
    $$ Hown HΨ
  rw [hregs]
  dsimp only [List.map, List.zip, List.zipWith]
  simp only [hproj, ↓reduceIte]
  iapply BI.BigSepL.bigSepL_singleton.mpr
  iexact Habs

/-- Discharge `funSpecPost γt E i (.eff .abort)` from `|={E}=> i.Φ_fail.onAbort`. -/
theorem extern_post_abort {prog : LLBCSharp.Prog}
    {γt : LLBC.ThreadId} {E : CoPset}
    {i : FunSpecIdx (hlc := hlc) (GF := GF) (Eff := Eff) prog} :
    (|={E}=> i.Φ_fail.onAbort) ⊢ funSpecPost γt E i (.eff .abort) :=
  BI.entails_refl

/-- Discharge `funSpecPost γt E i (.eff .panic)` for non-mutable-signature externs
    (`i.fd.hasMutSignature = Bool.false`, Tier 1). -/
theorem extern_post_panic_plain {prog : LLBCSharp.Prog}
    {γt : LLBC.ThreadId} {E : CoPset}
    {i : FunSpecIdx (hlc := hlc) (GF := GF) (Eff := Eff) prog}
    (hno_mut : i.fd.hasMutSignature = Bool.false) :
    (|={E}=> i.Ψ_itree (.inr [])) -∗
    ([∗list] p ∈ i.fd.regions.zip (i.fd.regions.map fun _ => unitBackITree),
      if i.fd.hasProjSig then
        ConcreteAbsInterpProjG (Eff := Eff) γt E p.1
          [] [] []
          (llbcBorrowsOutListAt p.1 i.fd.params i.arg_llbcs)
          ((i.fd.params.zip i.arg_llbcs).flatMap fun q => llbcMutProjSlotsAt p.1 q.1.2 q.2)
          ((i.fd.params.zip i.arg_llbcs).flatMap fun q => adtShrSlotsAt p.1 q.1.2 q.2)
          [] (shrTokAt p.1 i.shrArgs) p.2 (!i.fd.emitBack)
      else
        ConcreteAbsInterpG (Eff := Eff) γt E
          []
          ((i.fd.params.zip i.arg_llbcs).flatMap fun q => llbcLoansAt p.1 q.1.2 q.2)
          [] (shrTokAt p.1 i.shrArgs) p.2 (!i.fd.emitBack)) -∗
    funSpecPost γt E i (.eff .panic) := by
  iintro HΨ Hregs
  have hno_ns : i.fd.hasNonStaticMutSignature = Bool.false :=
    hasNonStaticMutSignature_false_of_hasMutSignature_false hno_mut
  unfold funSpecPost
  dsimp only
  simp only [hno_ns, Bool.false_eq_true, ↓reduceIte]
  iexists []
  isplitl []; · ipureintro; rfl
  iframe HΨ Hregs

/-- Discharge `funSpecPost γt E i (.eff .panic)` for single-region (`regions = [ρ]`),
    shared-borrow (`hasMutSignature = Bool.false`, `hasProjSig = Bool.false`) Tier-1 externs. -/
theorem extern_post_panic_shr_0 {prog : LLBCSharp.Prog}
    {γt : LLBC.ThreadId} {E : CoPset}
    {i : FunSpecIdx (hlc := hlc) (GF := GF) (Eff := Eff) prog}
    {ρ : LLBCSharp.RegionVar}
    (hregs : i.fd.regions = [ρ])
    (hno_mut : i.fd.hasMutSignature = Bool.false)
    (hno_proj : i.fd.hasProjSig = Bool.false := by rfl) :
    (|={E}=> i.Ψ_itree (.inr [])) -∗
    ConcreteAbsInterpG (Eff := Eff) γt E
      []
      ((i.fd.params.zip i.arg_llbcs).flatMap fun q => llbcLoansAt ρ q.1.2 q.2)
      [] (shrTokAt ρ i.shrArgs) unitBackITree (!i.fd.emitBack) -∗
    funSpecPost γt E i (.eff .panic) := by
  iintro HΨ Habs
  iapply (extern_post_panic_plain hno_mut) $$ HΨ
  rw [hregs]
  dsimp only [List.map, List.zip, List.zipWith]
  simp only [hno_proj, Bool.false_eq_true, ↓reduceIte]
  iapply BI.BigSepL.bigSepL_singleton.mpr
  iexact Habs

/-- Discharge `funSpecPost γt E i (.eff .panic)` for single-region (`regions = [ρ]`),
    projector-signature (`hasMutSignature = Bool.false`, `hasProjSig = Bool.true`) Tier-1 externs. -/
theorem extern_post_panic_proj_single {prog : LLBCSharp.Prog}
    {γt : LLBC.ThreadId} {E : CoPset}
    {i : FunSpecIdx (hlc := hlc) (GF := GF) (Eff := Eff) prog}
    {ρ : LLBCSharp.RegionVar}
    (hregs : i.fd.regions = [ρ])
    (hno_mut : i.fd.hasMutSignature = Bool.false)
    (hproj : i.fd.hasProjSig = Bool.true) :
    (|={E}=> i.Ψ_itree (.inr [])) -∗
    ConcreteAbsInterpProjG (Eff := Eff) γt E ρ
      [] [] []
      (llbcBorrowsOutListAt ρ i.fd.params i.arg_llbcs)
      ((i.fd.params.zip i.arg_llbcs).flatMap fun q => llbcMutProjSlotsAt ρ q.1.2 q.2)
      ((i.fd.params.zip i.arg_llbcs).flatMap fun q => adtShrSlotsAt ρ q.1.2 q.2)
      [] (shrTokAt ρ i.shrArgs) unitBackITree (!i.fd.emitBack) -∗
    funSpecPost γt E i (.eff .panic) := by
  iintro HΨ Habs
  iapply (extern_post_panic_plain hno_mut) $$ HΨ
  rw [hregs]
  dsimp only [List.map, List.zip, List.zipWith]
  simp only [hproj, ↓reduceIte]
  iapply BI.BigSepL.bigSepL_singleton.mpr
  iexact Habs

/-- Discharge `funSpecPost γt E i (.eff .panic)` for single-region (`regions = [ρ]`),
    mutable-borrow (`hasNonStaticMutSignature = Bool.true`, `hasProjSig = Bool.false`) Tier-3 externs. -/
theorem extern_post_panic_mut_0 {prog : LLBCSharp.Prog}
    {γt : LLBC.ThreadId} {E : CoPset}
    {i : FunSpecIdx (hlc := hlc) (GF := GF) (Eff := Eff) prog}
    {ρ : LLBCSharp.RegionVar}
    (v_panic_back : BackClosure Eff)
    (hregs : i.fd.regions = [ρ])
    (hmut : i.fd.hasNonStaticMutSignature = Bool.true)
    (hno_proj : i.fd.hasProjSig = Bool.false := by rfl) :
    (|={E}=> i.Ψ_itree (.inr [v_panic_back])) -∗
    ConcreteAbsInterpG (Eff := Eff) γt E
      []
      ((i.fd.params.zip i.arg_llbcs).flatMap fun q => llbcLoansAt ρ q.1.2 q.2)
      [] (shrTokAt ρ i.shrArgs) v_panic_back (!i.fd.emitBack) -∗
    funSpecPost γt E i (.eff .panic) := by
  iintro HΨ Habs
  unfold funSpecPost
  dsimp only
  simp only [hmut, ↓reduceIte]
  iexists [v_panic_back]
  isplitl []; · ipureintro; simp [hregs]
  iframe HΨ
  rw [hregs]
  dsimp only [List.zip, List.zipWith]
  simp only [hno_proj, Bool.false_eq_true, ↓reduceIte]
  iapply BI.BigSepL.bigSepL_singleton.mpr
  iexact Habs

end Stage1aProjectorCombinators

/-! ## 3. Arity-Generic `ExternFnBodySound` & `SpecE` Domain Helpers -/

section ExternAndSpecEHelpers

theorem cast_eraseTuple_eq {τs₁ τs₂ : List LLBCSharp.Ty}
    (h : τs₁ = τs₂) (args : LLBCSharp.EraseTuple τs₁) :
    args = cast (congrArg LLBCSharp.EraseTuple h).symm (cast (congrArg LLBCSharp.EraseTuple h) args) := by
  subst h; rfl

theorem cast_eraseTuple_unit_eq {τs : List LLBCSharp.Ty}
    (h : τs = []) (args : LLBCSharp.EraseTuple τs) :
    args = cast (congrArg LLBCSharp.EraseTuple h).symm () := by
  subst h; cases args; rfl

theorem toDataTuple_cast_1 {ts : List LLBCSharp.Ty} {τ₀ : LLBCSharp.Ty}
    (h : ts = [τ₀]) (x₀ : LLBCSharp.eraseTy τ₀) :
    LLBCSharp.toDataTuple ts (cast (congrArg LLBCSharp.EraseTuple h).symm x₀) =
      [LLBCSharp.toDataVal τ₀ x₀] := by
  subst h; rfl

theorem toDataTuple_cast_2 {ts : List LLBCSharp.Ty} {τ₀ τ₁ : LLBCSharp.Ty}
    (h : ts = [τ₀, τ₁]) (x : LLBCSharp.eraseTy τ₀ × LLBCSharp.eraseTy τ₁) :
    LLBCSharp.toDataTuple ts (cast (congrArg LLBCSharp.EraseTuple h).symm x) =
      [LLBCSharp.toDataVal τ₀ x.1, LLBCSharp.toDataVal τ₁ x.2] := by
  subst h; rfl

theorem toDataTuple_cast_3 {ts : List LLBCSharp.Ty} {τ₀ τ₁ τ₂ : LLBCSharp.Ty}
    (h : ts = [τ₀, τ₁, τ₂])
    (x : LLBCSharp.eraseTy τ₀ × LLBCSharp.eraseTy τ₁ × LLBCSharp.eraseTy τ₂) :
    LLBCSharp.toDataTuple ts (cast (congrArg LLBCSharp.EraseTuple h).symm x) =
      [LLBCSharp.toDataVal τ₀ x.1, LLBCSharp.toDataVal τ₁ x.2.1, LLBCSharp.toDataVal τ₂ x.2.2] := by
  subst h; rfl

/-- Generic `ExternFnBodySound` entry helper for 0-argument `ExternFun`s. -/
theorem externFnBodySound_of_fnLean_0 {hlc : HasLC} {st : Stuckness}
    {GF : BundledGFunctors} [LLBC.Iris.LLBCBaseGS hlc GF] {Eff : LeanDev.ITree.Effect}
    {lp : LinkedProg Eff} {MSpecs : LLBC.ThreadId → MagicSpecs GF Eff}
    {ef : ExternFun Eff} {fLean : LLBCSharp.FnLean Eff ef.sig.toSymbolicStub}
    (hfind_sem : lp.fnEnv ef.sig.name = some ef.fSem)
    (hsem : ef.fSem = LLBCSharp.wrapFnToSem ef.sig.toSymbolicStub fLean := by rfl)
    (hparam : ef.sig.params = [] := by rfl)
    (hpl_params : ef.plDecl.params = [] := by rfl)
    (hbody :
      let _ : LLBC.Iris.LLBCGS hlc GF := linkedProgGS lp;
      ∀ (γt : LLBC.ThreadId) (E : CoPset), ↑LLBC.Iris.syncN ⊆ E →
        ∀ (i : FunSpecIdx (hlc := hlc) (GF := GF) (Eff := Eff) lp.toSymbolicProg),
          i.fnName = ef.sig.name →
          i.fd = ef.sig.toSymbolicStub →
          i.arg_pls = [] →
          i.arg_llbcs = [] →
          i.arg_hvs = [] →
          i.shrArgs = [] →
          ∀ (calleeEnv : PL.Iris.VarEnv) (localBlocks' : List PL.BlockId) (retBlock : PL.BlockId),
            localBlocks'.length = ef.plDecl.locals.length →
            (∀ y, calleeEnv y = PL.lookupVarBlock
              ((ef.plDecl.retVar, retBlock) :: (ef.plDecl.locals.map Prod.fst).zip localBlocks') y) →
            ⊢@{IProp GF}
              LLBC.Iris.ownPLProg lp.toPLProg -∗
              □ (∀ (γt' : LLBC.ThreadId) (E' : CoPset), ⌜↑LLBC.Iris.syncN ⊆ E'⌝ -∗
                  @ProgFnSpecs hlc γt' st E' GF _ Eff { mspecs := MSpecs γt' }
                    lp.toSymbolicProg lp.fnEnv) -∗
              wpWithFail (MSpecs γt) E (ef.fnLeanFailPost i.Φ_fail i.Ψ_itree)
                (fLean (cast (by simp [LLBC.FunSig.toSymbolicStub, hparam]) ()))
                (fun res => i.Ψ_itree (.inl (LLBCSharp.wrapReturnData ef.sig.toSymbolicStub res))) -∗
              (retBlock ↦sz ef.plDecl.retSz) -∗
              (⟨retBlock, 0⟩ ↦slice (List.replicate ef.plDecl.retSz .bot)) -∗
              PL.Iris.ownBlocks (localBlocks'.zip (ef.plDecl.locals.map (fun p => List.replicate p.2 .bot))) -∗
              LLBC.Iris.LWP γt
                (PL.Iris.Expr.callWrap localBlocks' retBlock ef.plDecl.retSz
                  (PL.Iris.toRuntimeStmt calleeEnv ef.plDecl.body))
                st E (@funSpecPost hlc γt E GF _ Eff { mspecs := MSpecs γt }
                  lp.toSymbolicProg i)) :
    ExternFnBodySound st MSpecs lp ef := by
  refine externFnBodySound_of_fnLean hfind_sem hsem ?_
  intro instGS γt E hsub i hi_fn hi_fd args hl_llbc hl_hvs hargs_eq htm hshr
  letI : LLBC.Iris.LLBCGS hlc GF := instGS
  have hlen_pls : i.arg_pls.length = 0 := by
    have h := i.hlen_pls; rw [hi_fd] at h
    simpa [LLBC.FunSig.toSymbolicStub, hparam] using h
  have hvs_in : i.arg_pls = [] := List.eq_nil_of_length_eq_zero hlen_pls
  have hv_in_llbc : i.arg_llbcs = [] := List.eq_nil_of_length_eq_zero (by simpa [hparam] using hl_llbc)
  have hhvs_nil : i.arg_hvs = [] := List.eq_nil_of_length_eq_zero (by simpa [hparam] using hl_hvs)
  have hshr_nil : i.shrArgs = [] := by
    rw [hv_in_llbc, hhvs_nil] at hshr
    simpa [LLBC.FunSig.toSymbolicStub, hparam] using hshr
  have h_tys : ef.sig.toSymbolicStub.params.map Prod.snd = [] := by
    simp [LLBC.FunSig.toSymbolicStub, hparam]
  have hargs_cast : args = cast (congrArg LLBCSharp.EraseTuple h_tys).symm () :=
    cast_eraseTuple_unit_eq h_tys args
  iintro #Hprog #Hall _ _ Hwp
  iintro %calleeEnv %paramBlocks %localBlocks' %retBlock ⟨%hlen_pb, %hlen_lb, %henv⟩ Hret_sz Hret_sl Hblocks
  have hpb_nil : paramBlocks = [] := List.eq_nil_of_length_eq_zero (by simpa [hvs_in] using hlen_pb)
  subst hpb_nil
  have henv' : ∀ y, calleeEnv y = PL.lookupVarBlock
      ((ef.plDecl.retVar, retBlock) :: (ef.plDecl.locals.map Prod.fst).zip localBlocks') y := by
    intro y; simpa [hpl_params] using henv y
  have hwp_cast :
      fLean args = fLean (cast (by simp [LLBC.FunSig.toSymbolicStub, hparam]) ()) := by
    rw [hargs_cast]
  irevert Hwp; rw [hwp_cast]; iintro Hwp
  irevert Hblocks
  rw [hvs_in]
  dsimp only [List.zip, List.zipWith_nil_left, List.nil_append]
  iintro Hblocks
  iapply (hbody γt E hsub i hi_fn hi_fd hvs_in hv_in_llbc hhvs_nil hshr_nil
    calleeEnv localBlocks' retBlock hlen_lb henv')
    $$ Hprog Hall Hwp Hret_sz Hret_sl
  dsimp only [List.zip]
  iexact Hblocks

/-- Generic `ExternFnBodySound` entry helper for 1-argument `ExternFun`s (including region-carrying
    types like `RefMut<'ρ, T>` where `τ_in.hasBorrows = true`), unpacking `arg_pls`, `arg_llbcs`,
    `arg_hvs`, `shrArgs`, and `calleeEnv`. -/
theorem externFnBodySound_of_fnLean_1 {hlc : HasLC} {st : Stuckness}
    {GF : BundledGFunctors} [LLBC.Iris.LLBCBaseGS hlc GF] {Eff : LeanDev.ITree.Effect}
    {lp : LinkedProg Eff} {MSpecs : LLBC.ThreadId → MagicSpecs GF Eff}
    {ef : ExternFun Eff} {fLean : LLBCSharp.FnLean Eff ef.sig.toSymbolicStub}
    {p_name : LLBC.Var} {τ_in : LLBC.Ty} {pl_p : PL.Var}
    (hfind_sem : lp.fnEnv ef.sig.name = some ef.fSem)
    (hsem : ef.fSem = LLBCSharp.wrapFnToSem ef.sig.toSymbolicStub fLean := by rfl)
    (hparam : ef.sig.params = [(p_name, τ_in)] := by rfl)
    (hpl_params : ef.plDecl.params = [pl_p] := by rfl)
    (hbody :
      let _ : LLBC.Iris.LLBCGS hlc GF := linkedProgGS lp;
      ∀ (γt : LLBC.ThreadId) (E : CoPset), ↑LLBC.Iris.syncN ⊆ E →
        ∀ (i : FunSpecIdx (hlc := hlc) (GF := GF) (Eff := Eff) lp.toSymbolicProg),
          i.fnName = ef.sig.name →
          i.fd = ef.sig.toSymbolicStub →
          ∀ (x : LLBCSharp.eraseTy (LLBCSharp.toSymbolicTy τ_in))
            (vs_in : PL.PLVal) (v_in_llbc : LLBC.Val),
            i.arg_pls = [vs_in] →
            i.arg_llbcs = [v_in_llbc] →
            i.arg_hvs = [LLBCSharp.toDataVal (LLBCSharp.toSymbolicTy τ_in) x] →
            TyMatchesLLBC (LLBCSharp.toSymbolicTy τ_in) v_in_llbc
              (LLBCSharp.toDataVal (LLBCSharp.toSymbolicTy τ_in) x) →
            ShrTokMatch i.shrArgs
              (llbcShrLeaves (LLBCSharp.toSymbolicTy τ_in) v_in_llbc
                (LLBCSharp.toDataVal (LLBCSharp.toSymbolicTy τ_in) x)) →
            ∀ (calleeEnv : PL.Iris.VarEnv) (b_p : PL.BlockId)
              (localBlocks' : List PL.BlockId) (retBlock : PL.BlockId),
              localBlocks'.length = ef.plDecl.locals.length →
              (∀ y, calleeEnv y = PL.lookupVarBlock
                ((pl_p, b_p) :: (ef.plDecl.retVar, retBlock) ::
                  (ef.plDecl.locals.map Prod.fst).zip localBlocks') y) →
              ⊢@{IProp GF}
                LLBC.Iris.ownPLProg lp.toPLProg -∗
                □ (∀ (γt' : LLBC.ThreadId) (E' : CoPset), ⌜↑LLBC.Iris.syncN ⊆ E'⌝ -∗
                    @ProgFnSpecs hlc γt' st E' GF _ Eff { mspecs := MSpecs γt' }
                      lp.toSymbolicProg lp.fnEnv) -∗
                (⌜v_in_llbc.isLLBC = Bool.true⌝ ∗ LLBC.Iris.ownVal γt v_in_llbc vs_in) -∗
                rawShrTokBag γt (i.shrArgs.map fun q => (q.2.1, q.2.2.1.toShrFrac, q.2.2.2)) -∗
                wpWithFail (MSpecs γt) E (ef.fnLeanFailPost i.Φ_fail i.Ψ_itree)
                  (fLean (cast (by simp [LLBC.FunSig.toSymbolicStub, hparam]) x))
                  (fun res => i.Ψ_itree (.inl (LLBCSharp.wrapReturnData ef.sig.toSymbolicStub res))) -∗
                (retBlock ↦sz ef.plDecl.retSz) -∗
                (⟨retBlock, 0⟩ ↦slice (List.replicate ef.plDecl.retSz .bot)) -∗
                (b_p ↦sz vs_in.length) -∗
                (⟨b_p, 0⟩ ↦slice vs_in) -∗
                PL.Iris.ownBlocks (localBlocks'.zip (ef.plDecl.locals.map (fun p => List.replicate p.2 .bot))) -∗
                LLBC.Iris.LWP γt
                  (PL.Iris.Expr.callWrap (b_p :: localBlocks') retBlock ef.plDecl.retSz
                    (PL.Iris.toRuntimeStmt calleeEnv ef.plDecl.body))
                  st E (@funSpecPost hlc γt E GF _ Eff { mspecs := MSpecs γt }
                    lp.toSymbolicProg i)) :
    ExternFnBodySound st MSpecs lp ef := by
  refine externFnBodySound_of_fnLean hfind_sem hsem ?_
  intro instGS γt E hsub i hi_fn hi_fd args hl_llbc hl_hvs hargs_eq htm hshr
  letI : LLBC.Iris.LLBCGS hlc GF := instGS
  have hlen_pls : i.arg_pls.length = 1 := by
    have h := i.hlen_pls
    rw [hi_fd] at h
    simpa [LLBC.FunSig.toSymbolicStub, hparam] using h
  obtain ⟨vs_in, hvs_in⟩ := list_exists_1_of_len_eq hlen_pls
  obtain ⟨v_in_llbc, hv_in_llbc⟩ := list_exists_1_of_len_eq (by simpa [hparam] using hl_llbc)
  have h_tys : ef.sig.toSymbolicStub.params.map Prod.snd = [LLBCSharp.toSymbolicTy τ_in] := by
    simp [LLBC.FunSig.toSymbolicStub, hparam]
  let x : LLBCSharp.eraseTy (LLBCSharp.toSymbolicTy τ_in) :=
    cast (congrArg LLBCSharp.EraseTuple h_tys) args
  have hargs_cast : args = cast (congrArg LLBCSharp.EraseTuple h_tys).symm x :=
    cast_eraseTuple_eq h_tys args
  have hhvs_eq : i.arg_hvs = [LLBCSharp.toDataVal (LLBCSharp.toSymbolicTy τ_in) x] := by
    rw [hargs_eq, hargs_cast]
    have hx : ∀ (ts : List LLBCSharp.Ty) (hts : ts = [LLBCSharp.toSymbolicTy τ_in])
        (x' : LLBCSharp.eraseTy (LLBCSharp.toSymbolicTy τ_in)),
        LLBCSharp.toDataTuple ts (cast (congrArg LLBCSharp.EraseTuple hts).symm x') =
          [LLBCSharp.toDataVal (LLBCSharp.toSymbolicTy τ_in) x'] := by
      intro ts hts x'; subst hts; rfl
    exact hx _ h_tys x
  rw [hv_in_llbc, hhvs_eq] at htm hshr
  simp only [LLBC.FunSig.toSymbolicStub, hparam, List.map, List.zip_cons_cons,
    List.zip_nil_left, List.flatMap_cons, List.flatMap_nil, List.append_nil] at htm hshr
  cases htm with
  | cons htm₀ _ =>
    dsimp only at htm₀
    iintro #Hprog #Hall Hargs Hbag Hwp
    iintro %calleeEnv %paramBlocks %localBlocks' %retBlock ⟨%hlen_pb, %hlen_lb, %henv⟩ Hret_sz Hret_sl Hblocks
    obtain ⟨b_p, rfl⟩ := list_exists_1_of_len_eq (by simpa [hvs_in] using hlen_pb)
    have hblocks_zip :
        ([b_p].zip [vs_in]) ++ localBlocks'.zip (ef.plDecl.locals.map (fun p => List.replicate p.2 .bot)) =
        (b_p, vs_in) :: localBlocks'.zip (ef.plDecl.locals.map (fun p => List.replicate p.2 .bot)) := rfl
    irevert Hblocks
    rw [hvs_in, hblocks_zip, PL.Iris.ownBlocks_cons]
    iintro ⟨Hbp_sz, Hbp_sl, Hloc_blocks⟩
    have henv' : ∀ y, calleeEnv y = PL.lookupVarBlock
        ((pl_p, b_p) :: (ef.plDecl.retVar, retBlock) ::
          (ef.plDecl.locals.map Prod.fst).zip localBlocks') y := by
      intro y
      simpa [hpl_params] using henv y
    have hwp_cast :
        fLean args =
        fLean (cast (by simp [LLBC.FunSig.toSymbolicStub, hparam]) x) := by
      rw [hargs_cast]
    irevert Hwp
    rw [hwp_cast]
    iintro Hwp
    irevert Hargs
    rw [hv_in_llbc]
    dsimp only [List.zip, List.zipWith]
    iintro Hargs
    ihave Harg_single : ⌜v_in_llbc.isLLBC = Bool.true⌝ ∗ LLBC.Iris.ownVal γt v_in_llbc vs_in $$ [Hargs]
    · iapply (BI.BigSepL.bigSepL_singleton (Φ := fun (_ : Nat) (p : PL.PLVal × LLBC.Val) =>
          iprop(⌜p.2.isLLBC = Bool.true⌝ ∗ LLBC.Iris.ownVal γt p.2 p.1))
          (x := (vs_in, v_in_llbc))).mp
      iexact Hargs
    dsimp only [List.cons_append, List.nil_append]
    iapply (hbody γt E hsub i hi_fn hi_fd x vs_in v_in_llbc hvs_in hv_in_llbc hhvs_eq htm₀ hshr
      calleeEnv b_p localBlocks' retBlock hlen_lb henv')
      $$ Hprog Hall Harg_single Hbag Hwp Hret_sz Hret_sl Hbp_sz Hbp_sl
    dsimp only [List.zip]
    iexact Hloc_blocks

/-- Transport a `LLBC.Iris.LLBCGS` equality across a `MagicSpecs` domain-spec predicate. -/
theorem magicSpecs_of_gs_eq {hlc : HasLC} {GF : BundledGFunctors}
    {inst₁ inst₂ : LLBC.Iris.LLBCGS hlc GF} (h : inst₁ = inst₂)
    (P : LLBC.Iris.LLBCGS hlc GF → Prop) :
    P inst₁ → P inst₂ := by
  subst h; exact id

/-- Generic `SpecE` domain-spec unpacking lemma: given a `MagicSpecs` handler `MSpecs γt`
    that embeds `MagicSpecs.ofHoare tbl` on `c = { domain := dom, op, args, extra, ret }` and
    `tbl c = some spec`, unpacks `wpWith (MSpecs γt) M Φ_panic (SpecE.call dom op args ret extra) Φ`
    into `|={M}=> ∃ i, spec.Pre i ∗ (∀ x, spec.Post i x -∗ |={M}=> Φ x)`. -/
theorem wpWith_specE_hoare_call {hlc : HasLC} {GF : BundledGFunctors}
    [_root_.Iris.InvGS_gen hlc GF]
    {MSpecs : LLBC.ThreadId → MagicSpecs GF SpecE} {γt : LLBC.ThreadId}
    (tbl : ∀ c : SpecCall, Option (HoareMagicSpec GF SpecE c))
    {M : CoPset} {Φ_panic : IProp GF}
    (dom op : String) (args : List DataVal) (ret : SpecRetShape)
    (extra : Option (_root_.Iris.Qp × LLBC.Val) := none)
    (Φ : ret.TypeOf → IProp GF)
    (hrun :
      (MSpecs γt).run { domain := dom, op := op, args := args, extra := extra, ret := ret } M Φ ⊢
        |={M}=> (MagicSpecs.ofHoare (E := SpecE) tbl).run
          ({ domain := dom, op := op, args := args, extra := extra, ret := ret } : SpecCall) M Φ)
    (spec : HoareMagicSpec GF SpecE
      { domain := dom, op := op, args := args, extra := extra, ret := ret })
    (hspec : tbl { domain := dom, op := op, args := args, extra := extra, ret := ret } = some spec) :
    wpWith (MSpecs γt) M Φ_panic (SpecE.call dom op args ret extra) Φ ⊢
      |={M}=> ∃ i : spec.Idx, spec.Pre i ∗
        (∀ x : ret.TypeOf, spec.Post i x -∗ |={M}=> Φ x) := by
  simp only [MagicSpecs.wpWith_specE_call]
  refine hrun.trans ?_
  simp only [MagicSpecs.ofHoare, hspec, fupd_idem_eq]
  exact BI.entails_refl

/-- `wpWithAbort` counterpart to `wpWith_specE_hoare_call`. -/
theorem wpWithAbort_specE_hoare_call {hlc : HasLC} {GF : BundledGFunctors}
    [_root_.Iris.InvGS_gen hlc GF]
    {MSpecs : LLBC.ThreadId → MagicSpecs GF SpecE} {γt : LLBC.ThreadId}
    (tbl : ∀ c : SpecCall, Option (HoareMagicSpec GF SpecE c))
    {M : CoPset} {Φ_unwind Φ_abort : IProp GF}
    (dom op : String) (args : List DataVal) (ret : SpecRetShape)
    (extra : Option (_root_.Iris.Qp × LLBC.Val) := none)
    (Φ : ret.TypeOf → IProp GF)
    (hrun :
      (MSpecs γt).run { domain := dom, op := op, args := args, extra := extra, ret := ret } M Φ ⊢
        |={M}=> (MagicSpecs.ofHoare (E := SpecE) tbl).run
          ({ domain := dom, op := op, args := args, extra := extra, ret := ret } : SpecCall) M Φ)
    (spec : HoareMagicSpec GF SpecE
      { domain := dom, op := op, args := args, extra := extra, ret := ret })
    (hspec : tbl { domain := dom, op := op, args := args, extra := extra, ret := ret } = some spec) :
    wpWithAbort (MSpecs γt) M Φ_unwind Φ_abort (SpecE.call dom op args ret extra) Φ ⊢
      |={M}=> ∃ i : spec.Idx, spec.Pre i ∗
        (∀ x : ret.TypeOf, spec.Post i x -∗ |={M}=> Φ x) := by
  simp only [wpWithAbort_specE_call]
  refine hrun.trans ?_
  simp only [MagicSpecs.ofHoare, hspec, fupd_idem_eq]
  exact BI.entails_refl

/-- `wpWithFail` counterpart to `wpWith_specE_hoare_call`. -/
theorem wpWithFail_specE_hoare_call {hlc : HasLC} {GF : BundledGFunctors}
    [_root_.Iris.InvGS_gen hlc GF]
    {MSpecs : LLBC.ThreadId → MagicSpecs GF SpecE} {γt : LLBC.ThreadId}
    (tbl : ∀ c : SpecCall, Option (HoareMagicSpec GF SpecE c))
    {M : CoPset} {Φ_fail : FailPost GF}
    (dom op : String) (args : List DataVal) (ret : SpecRetShape)
    (extra : Option (_root_.Iris.Qp × LLBC.Val) := none)
    (Φ : ret.TypeOf → IProp GF)
    (hrun :
      (MSpecs γt).run { domain := dom, op := op, args := args, extra := extra, ret := ret } M Φ ⊢
        |={M}=> (MagicSpecs.ofHoare (E := SpecE) tbl).run
          ({ domain := dom, op := op, args := args, extra := extra, ret := ret } : SpecCall) M Φ)
    (spec : HoareMagicSpec GF SpecE
      { domain := dom, op := op, args := args, extra := extra, ret := ret })
    (hspec : tbl { domain := dom, op := op, args := args, extra := extra, ret := ret } = some spec) :
    wpWithFail (MSpecs γt) M Φ_fail (SpecE.call dom op args ret extra) Φ ⊢
      |={M}=> ∃ i : spec.Idx, spec.Pre i ∗
        (∀ x : ret.TypeOf, spec.Post i x -∗ |={M}=> Φ x) :=
  wpWithAbort_specE_hoare_call tbl dom op args ret extra Φ hrun spec hspec

/-- Generic `ExternFnBodySound` entry helper for 2-argument `ExternFun`s (unrestricted
    `hasBorrows`, including `&'a mut T`, `RefMut<'ρ, T>`, `Arc<T>`, `Mutex<T>`). -/
theorem externFnBodySound_of_fnLean_2 {hlc : HasLC} {st : Stuckness}
    {GF : BundledGFunctors} [LLBC.Iris.LLBCBaseGS hlc GF] {Eff : LeanDev.ITree.Effect}
    {lp : LinkedProg Eff} {MSpecs : LLBC.ThreadId → MagicSpecs GF Eff}
    {ef : ExternFun Eff} {fLean : LLBCSharp.FnLean Eff ef.sig.toSymbolicStub}
    {p₀ p₁ : LLBC.Var} {τ₀ τ₁ : LLBC.Ty} {pl_p₀ pl_p₁ : PL.Var}
    (hfind_sem : lp.fnEnv ef.sig.name = some ef.fSem)
    (hsem : ef.fSem = LLBCSharp.wrapFnToSem ef.sig.toSymbolicStub fLean := by rfl)
    (hparam : ef.sig.params = [(p₀, τ₀), (p₁, τ₁)] := by rfl)
    (hpl_params : ef.plDecl.params = [pl_p₀, pl_p₁] := by rfl)
    (hbody :
      let _ : LLBC.Iris.LLBCGS hlc GF := linkedProgGS lp;
      ∀ (γt : LLBC.ThreadId) (E : CoPset), ↑LLBC.Iris.syncN ⊆ E →
        ∀ (i : FunSpecIdx (hlc := hlc) (GF := GF) (Eff := Eff) lp.toSymbolicProg),
          i.fnName = ef.sig.name →
          i.fd = ef.sig.toSymbolicStub →
          ∀ (x₀ : LLBCSharp.eraseTy (LLBCSharp.toSymbolicTy τ₀))
            (x₁ : LLBCSharp.eraseTy (LLBCSharp.toSymbolicTy τ₁))
            (vs₀ vs₁ : PL.PLVal) (v₀_llbc v₁_llbc : LLBC.Val),
            i.arg_pls = [vs₀, vs₁] →
            i.arg_llbcs = [v₀_llbc, v₁_llbc] →
            i.arg_hvs = [LLBCSharp.toDataVal (LLBCSharp.toSymbolicTy τ₀) x₀,
              LLBCSharp.toDataVal (LLBCSharp.toSymbolicTy τ₁) x₁] →
            TyMatchesLLBC (LLBCSharp.toSymbolicTy τ₀) v₀_llbc
              (LLBCSharp.toDataVal (LLBCSharp.toSymbolicTy τ₀) x₀) →
            TyMatchesLLBC (LLBCSharp.toSymbolicTy τ₁) v₁_llbc
              (LLBCSharp.toDataVal (LLBCSharp.toSymbolicTy τ₁) x₁) →
            ShrTokMatch i.shrArgs
              (llbcShrLeaves (LLBCSharp.toSymbolicTy τ₀) v₀_llbc
                  (LLBCSharp.toDataVal (LLBCSharp.toSymbolicTy τ₀) x₀) ++
                llbcShrLeaves (LLBCSharp.toSymbolicTy τ₁) v₁_llbc
                  (LLBCSharp.toDataVal (LLBCSharp.toSymbolicTy τ₁) x₁)) →
            ∀ (calleeEnv : PL.Iris.VarEnv) (b₀ b₁ : PL.BlockId)
              (localBlocks' : List PL.BlockId) (retBlock : PL.BlockId),
              localBlocks'.length = ef.plDecl.locals.length →
              (∀ y, calleeEnv y = PL.lookupVarBlock
                ((pl_p₀, b₀) :: (pl_p₁, b₁) :: (ef.plDecl.retVar, retBlock) ::
                  (ef.plDecl.locals.map Prod.fst).zip localBlocks') y) →
              ⊢@{IProp GF}
                LLBC.Iris.ownPLProg lp.toPLProg -∗
                □ (∀ (γt' : LLBC.ThreadId) (E' : CoPset), ⌜↑LLBC.Iris.syncN ⊆ E'⌝ -∗
                    @ProgFnSpecs hlc γt' st E' GF _ Eff { mspecs := MSpecs γt' }
                      lp.toSymbolicProg lp.fnEnv) -∗
                (⌜v₀_llbc.isLLBC = Bool.true⌝ ∗ LLBC.Iris.ownVal γt v₀_llbc vs₀) -∗
                (⌜v₁_llbc.isLLBC = Bool.true⌝ ∗ LLBC.Iris.ownVal γt v₁_llbc vs₁) -∗
                rawShrTokBag γt (i.shrArgs.map fun q => (q.2.1, q.2.2.1.toShrFrac, q.2.2.2)) -∗
                wpWithFail (MSpecs γt) E (ef.fnLeanFailPost i.Φ_fail i.Ψ_itree)
                  (fLean (cast (by simp [LLBC.FunSig.toSymbolicStub, hparam]) (x₀, x₁)))
                  (fun res => i.Ψ_itree (.inl (LLBCSharp.wrapReturnData ef.sig.toSymbolicStub res))) -∗
                (retBlock ↦sz ef.plDecl.retSz) -∗
                (⟨retBlock, 0⟩ ↦slice (List.replicate ef.plDecl.retSz .bot)) -∗
                (b₀ ↦sz vs₀.length) -∗ (⟨b₀, 0⟩ ↦slice vs₀) -∗
                (b₁ ↦sz vs₁.length) -∗ (⟨b₁, 0⟩ ↦slice vs₁) -∗
                PL.Iris.ownBlocks (localBlocks'.zip (ef.plDecl.locals.map (fun p => List.replicate p.2 .bot))) -∗
                LLBC.Iris.LWP γt
                  (PL.Iris.Expr.callWrap (b₀ :: b₁ :: localBlocks') retBlock ef.plDecl.retSz
                    (PL.Iris.toRuntimeStmt calleeEnv ef.plDecl.body))
                  st E (@funSpecPost hlc γt E GF _ Eff { mspecs := MSpecs γt }
                    lp.toSymbolicProg i)) :
    ExternFnBodySound st MSpecs lp ef := by
  refine externFnBodySound_of_fnLean hfind_sem hsem ?_
  intro instGS γt E hsub i hi_fn hi_fd args hl_llbc hl_hvs hargs_eq htm hshr
  letI : LLBC.Iris.LLBCGS hlc GF := instGS
  have hlen_pls : i.arg_pls.length = 2 := by
    have h := i.hlen_pls; rw [hi_fd] at h
    simpa [LLBC.FunSig.toSymbolicStub, hparam] using h
  obtain ⟨vs₀, vs₁, hvs_in⟩ := list_exists_2_of_len_eq hlen_pls
  obtain ⟨v₀_llbc, v₁_llbc, hv_in_llbc⟩ := list_exists_2_of_len_eq (by simpa [hparam] using hl_llbc)
  have h_tys : ef.sig.toSymbolicStub.params.map Prod.snd =
      [LLBCSharp.toSymbolicTy τ₀, LLBCSharp.toSymbolicTy τ₁] := by
    simp [LLBC.FunSig.toSymbolicStub, hparam]
  let x : LLBCSharp.eraseTy (LLBCSharp.toSymbolicTy τ₀) ×
      LLBCSharp.eraseTy (LLBCSharp.toSymbolicTy τ₁) :=
    cast (congrArg LLBCSharp.EraseTuple h_tys) args
  have hargs_cast : args = cast (congrArg LLBCSharp.EraseTuple h_tys).symm x :=
    cast_eraseTuple_eq h_tys args
  have hhvs_eq : i.arg_hvs =
      [LLBCSharp.toDataVal (LLBCSharp.toSymbolicTy τ₀) x.1,
       LLBCSharp.toDataVal (LLBCSharp.toSymbolicTy τ₁) x.2] := by
    rw [hargs_eq, hargs_cast]
    exact toDataTuple_cast_2 h_tys x
  rw [hv_in_llbc, hhvs_eq] at htm hshr
  simp only [LLBC.FunSig.toSymbolicStub, hparam, List.map, List.zip_cons_cons,
    List.zip_nil_left, List.flatMap_cons, List.flatMap_nil, List.append_nil] at htm hshr
  cases htm with
  | cons htm₀ htm_rest =>
    cases htm_rest with
    | cons htm₁ _ =>
      dsimp only at htm₀ htm₁
      iintro #Hprog #Hall Hargs Hbag Hwp
      iintro %calleeEnv %paramBlocks %localBlocks' %retBlock ⟨%hlen_pb, %hlen_lb, %henv⟩ Hret_sz Hret_sl Hblocks
      obtain ⟨b₀, b₁, rfl⟩ := list_exists_2_of_len_eq (by simpa [hvs_in] using hlen_pb)
      have hblocks_zip :
          ([b₀, b₁].zip [vs₀, vs₁]) ++ localBlocks'.zip (ef.plDecl.locals.map (fun p => List.replicate p.2 .bot)) =
          (b₀, vs₀) :: (b₁, vs₁) :: localBlocks'.zip (ef.plDecl.locals.map (fun p => List.replicate p.2 .bot)) := rfl
      irevert Hblocks
      rw [hvs_in, hblocks_zip, PL.Iris.ownBlocks_cons, PL.Iris.ownBlocks_cons]
      iintro ⟨Hb0_sz, Hb0_sl, Hb1_sz, Hb1_sl, Hloc_blocks⟩
      have henv' : ∀ y, calleeEnv y = PL.lookupVarBlock
          ((pl_p₀, b₀) :: (pl_p₁, b₁) :: (ef.plDecl.retVar, retBlock) ::
            (ef.plDecl.locals.map Prod.fst).zip localBlocks') y := by
        intro y; simpa [hpl_params] using henv y
      have hwp_cast :
          fLean args =
          fLean (cast (by simp [LLBC.FunSig.toSymbolicStub, hparam]) (x.1, x.2)) := by
        rw [hargs_cast]
      irevert Hwp; rw [hwp_cast]; iintro Hwp
      irevert Hargs; rw [hv_in_llbc]
      simp only [List.zip_cons_cons, List.zip_nil_left,
        BI.BigSepL.bigSepL_cons.to_eq, BI.BigSepL.bigSepL_nil.to_eq]
      iintro ⟨Harg0, Harg1, -⟩
      dsimp only [List.cons_append, List.nil_append]
      iapply (hbody γt E hsub i hi_fn hi_fd x.1 x.2 vs₀ vs₁ v₀_llbc v₁_llbc hvs_in hv_in_llbc hhvs_eq
        htm₀ htm₁ hshr calleeEnv b₀ b₁ localBlocks' retBlock hlen_lb henv')
        $$ Hprog Hall Harg0 Harg1 Hbag Hwp Hret_sz Hret_sl Hb0_sz Hb0_sl Hb1_sz Hb1_sl
      dsimp only [List.zip]; iexact Hloc_blocks

/-- Generic `ExternFnBodySound` entry helper for 3-argument `ExternFun`s (unrestricted `hasBorrows`). -/
theorem externFnBodySound_of_fnLean_3 {hlc : HasLC} {st : Stuckness}
    {GF : BundledGFunctors} [LLBC.Iris.LLBCBaseGS hlc GF] {Eff : LeanDev.ITree.Effect}
    {lp : LinkedProg Eff} {MSpecs : LLBC.ThreadId → MagicSpecs GF Eff}
    {ef : ExternFun Eff} {fLean : LLBCSharp.FnLean Eff ef.sig.toSymbolicStub}
    {p₀ p₁ p₂ : LLBC.Var} {τ₀ τ₁ τ₂ : LLBC.Ty} {pl_p₀ pl_p₁ pl_p₂ : PL.Var}
    (hfind_sem : lp.fnEnv ef.sig.name = some ef.fSem)
    (hsem : ef.fSem = LLBCSharp.wrapFnToSem ef.sig.toSymbolicStub fLean := by rfl)
    (hparam : ef.sig.params = [(p₀, τ₀), (p₁, τ₁), (p₂, τ₂)] := by rfl)
    (hpl_params : ef.plDecl.params = [pl_p₀, pl_p₁, pl_p₂] := by rfl)
    (hbody :
      let _ : LLBC.Iris.LLBCGS hlc GF := linkedProgGS lp;
      ∀ (γt : LLBC.ThreadId) (E : CoPset), ↑LLBC.Iris.syncN ⊆ E →
        ∀ (i : FunSpecIdx (hlc := hlc) (GF := GF) (Eff := Eff) lp.toSymbolicProg),
          i.fnName = ef.sig.name →
          i.fd = ef.sig.toSymbolicStub →
          ∀ (x₀ : LLBCSharp.eraseTy (LLBCSharp.toSymbolicTy τ₀))
            (x₁ : LLBCSharp.eraseTy (LLBCSharp.toSymbolicTy τ₁))
            (x₂ : LLBCSharp.eraseTy (LLBCSharp.toSymbolicTy τ₂))
            (vs₀ vs₁ vs₂ : PL.PLVal) (v₀_llbc v₁_llbc v₂_llbc : LLBC.Val),
            i.arg_pls = [vs₀, vs₁, vs₂] →
            i.arg_llbcs = [v₀_llbc, v₁_llbc, v₂_llbc] →
            i.arg_hvs = [LLBCSharp.toDataVal (LLBCSharp.toSymbolicTy τ₀) x₀,
              LLBCSharp.toDataVal (LLBCSharp.toSymbolicTy τ₁) x₁,
              LLBCSharp.toDataVal (LLBCSharp.toSymbolicTy τ₂) x₂] →
            TyMatchesLLBC (LLBCSharp.toSymbolicTy τ₀) v₀_llbc
              (LLBCSharp.toDataVal (LLBCSharp.toSymbolicTy τ₀) x₀) →
            TyMatchesLLBC (LLBCSharp.toSymbolicTy τ₁) v₁_llbc
              (LLBCSharp.toDataVal (LLBCSharp.toSymbolicTy τ₁) x₁) →
            TyMatchesLLBC (LLBCSharp.toSymbolicTy τ₂) v₂_llbc
              (LLBCSharp.toDataVal (LLBCSharp.toSymbolicTy τ₂) x₂) →
            ShrTokMatch i.shrArgs
              (llbcShrLeaves (LLBCSharp.toSymbolicTy τ₀) v₀_llbc
                  (LLBCSharp.toDataVal (LLBCSharp.toSymbolicTy τ₀) x₀) ++
                llbcShrLeaves (LLBCSharp.toSymbolicTy τ₁) v₁_llbc
                  (LLBCSharp.toDataVal (LLBCSharp.toSymbolicTy τ₁) x₁) ++
                llbcShrLeaves (LLBCSharp.toSymbolicTy τ₂) v₂_llbc
                  (LLBCSharp.toDataVal (LLBCSharp.toSymbolicTy τ₂) x₂)) →
            ∀ (calleeEnv : PL.Iris.VarEnv) (b₀ b₁ b₂ : PL.BlockId)
              (localBlocks' : List PL.BlockId) (retBlock : PL.BlockId),
              localBlocks'.length = ef.plDecl.locals.length →
              (∀ y, calleeEnv y = PL.lookupVarBlock
                ((pl_p₀, b₀) :: (pl_p₁, b₁) :: (pl_p₂, b₂) :: (ef.plDecl.retVar, retBlock) ::
                  (ef.plDecl.locals.map Prod.fst).zip localBlocks') y) →
              ⊢@{IProp GF}
                LLBC.Iris.ownPLProg lp.toPLProg -∗
                □ (∀ (γt' : LLBC.ThreadId) (E' : CoPset), ⌜↑LLBC.Iris.syncN ⊆ E'⌝ -∗
                    @ProgFnSpecs hlc γt' st E' GF _ Eff { mspecs := MSpecs γt' }
                      lp.toSymbolicProg lp.fnEnv) -∗
                (⌜v₀_llbc.isLLBC = Bool.true⌝ ∗ LLBC.Iris.ownVal γt v₀_llbc vs₀) -∗
                (⌜v₁_llbc.isLLBC = Bool.true⌝ ∗ LLBC.Iris.ownVal γt v₁_llbc vs₁) -∗
                (⌜v₂_llbc.isLLBC = Bool.true⌝ ∗ LLBC.Iris.ownVal γt v₂_llbc vs₂) -∗
                rawShrTokBag γt (i.shrArgs.map fun q => (q.2.1, q.2.2.1.toShrFrac, q.2.2.2)) -∗
                wpWithFail (MSpecs γt) E (ef.fnLeanFailPost i.Φ_fail i.Ψ_itree)
                  (fLean (cast (by simp [LLBC.FunSig.toSymbolicStub, hparam]) (x₀, x₁, x₂)))
                  (fun res => i.Ψ_itree (.inl (LLBCSharp.wrapReturnData ef.sig.toSymbolicStub res))) -∗
                (retBlock ↦sz ef.plDecl.retSz) -∗
                (⟨retBlock, 0⟩ ↦slice (List.replicate ef.plDecl.retSz .bot)) -∗
                (b₀ ↦sz vs₀.length) -∗ (⟨b₀, 0⟩ ↦slice vs₀) -∗
                (b₁ ↦sz vs₁.length) -∗ (⟨b₁, 0⟩ ↦slice vs₁) -∗
                (b₂ ↦sz vs₂.length) -∗ (⟨b₂, 0⟩ ↦slice vs₂) -∗
                PL.Iris.ownBlocks (localBlocks'.zip (ef.plDecl.locals.map (fun p => List.replicate p.2 .bot))) -∗
                LLBC.Iris.LWP γt
                  (PL.Iris.Expr.callWrap (b₀ :: b₁ :: b₂ :: localBlocks') retBlock ef.plDecl.retSz
                    (PL.Iris.toRuntimeStmt calleeEnv ef.plDecl.body))
                  st E (@funSpecPost hlc γt E GF _ Eff { mspecs := MSpecs γt }
                    lp.toSymbolicProg i)) :
    ExternFnBodySound st MSpecs lp ef := by
  refine externFnBodySound_of_fnLean hfind_sem hsem ?_
  intro instGS γt E hsub i hi_fn hi_fd args hl_llbc hl_hvs hargs_eq htm hshr
  letI : LLBC.Iris.LLBCGS hlc GF := instGS
  have hlen_pls : i.arg_pls.length = 3 := by
    have h := i.hlen_pls; rw [hi_fd] at h
    simpa [LLBC.FunSig.toSymbolicStub, hparam] using h
  obtain ⟨vs₀, vs₁, vs₂, hvs_in⟩ := list_exists_3_of_len_eq hlen_pls
  obtain ⟨v₀_llbc, v₁_llbc, v₂_llbc, hv_in_llbc⟩ :=
    list_exists_3_of_len_eq (by simpa [hparam] using hl_llbc)
  have h_tys : ef.sig.toSymbolicStub.params.map Prod.snd =
      [LLBCSharp.toSymbolicTy τ₀, LLBCSharp.toSymbolicTy τ₁, LLBCSharp.toSymbolicTy τ₂] := by
    simp [LLBC.FunSig.toSymbolicStub, hparam]
  let x : LLBCSharp.eraseTy (LLBCSharp.toSymbolicTy τ₀) ×
      LLBCSharp.eraseTy (LLBCSharp.toSymbolicTy τ₁) ×
      LLBCSharp.eraseTy (LLBCSharp.toSymbolicTy τ₂) :=
    cast (congrArg LLBCSharp.EraseTuple h_tys) args
  have hargs_cast : args = cast (congrArg LLBCSharp.EraseTuple h_tys).symm x :=
    cast_eraseTuple_eq h_tys args
  have hhvs_eq : i.arg_hvs =
      [LLBCSharp.toDataVal (LLBCSharp.toSymbolicTy τ₀) x.1,
       LLBCSharp.toDataVal (LLBCSharp.toSymbolicTy τ₁) x.2.1,
       LLBCSharp.toDataVal (LLBCSharp.toSymbolicTy τ₂) x.2.2] := by
    rw [hargs_eq, hargs_cast]
    exact toDataTuple_cast_3 h_tys x
  rw [hv_in_llbc, hhvs_eq] at htm hshr
  simp only [LLBC.FunSig.toSymbolicStub, hparam, List.map, List.zip_cons_cons,
    List.zip_nil_left, List.flatMap_cons, List.flatMap_nil, List.append_nil] at htm hshr
  cases htm with
  | cons htm₀ htm_rest =>
    cases htm_rest with
    | cons htm₁ htm_rest₂ =>
      cases htm_rest₂ with
      | cons htm₂ _ =>
        dsimp only at htm₀ htm₁ htm₂
        iintro #Hprog #Hall Hargs Hbag Hwp
        iintro %calleeEnv %paramBlocks %localBlocks' %retBlock ⟨%hlen_pb, %hlen_lb, %henv⟩ Hret_sz Hret_sl Hblocks
        obtain ⟨b₀, b₁, b₂, rfl⟩ := list_exists_3_of_len_eq (by simpa [hvs_in] using hlen_pb)
        have hblocks_zip :
            ([b₀, b₁, b₂].zip [vs₀, vs₁, vs₂]) ++
              localBlocks'.zip (ef.plDecl.locals.map (fun p => List.replicate p.2 .bot)) =
            (b₀, vs₀) :: (b₁, vs₁) :: (b₂, vs₂) ::
              localBlocks'.zip (ef.plDecl.locals.map (fun p => List.replicate p.2 .bot)) := rfl
        irevert Hblocks
        rw [hvs_in, hblocks_zip, PL.Iris.ownBlocks_cons, PL.Iris.ownBlocks_cons, PL.Iris.ownBlocks_cons]
        iintro ⟨Hb0_sz, Hb0_sl, Hb1_sz, Hb1_sl, Hb2_sz, Hb2_sl, Hloc_blocks⟩
        have henv' : ∀ y, calleeEnv y = PL.lookupVarBlock
            ((pl_p₀, b₀) :: (pl_p₁, b₁) :: (pl_p₂, b₂) :: (ef.plDecl.retVar, retBlock) ::
              (ef.plDecl.locals.map Prod.fst).zip localBlocks') y := by
          intro y; simpa [hpl_params] using henv y
        have hwp_cast :
            fLean args =
            fLean (cast (by simp [LLBC.FunSig.toSymbolicStub, hparam]) (x.1, x.2.1, x.2.2)) := by
          rw [hargs_cast]
        irevert Hwp; rw [hwp_cast]; iintro Hwp
        irevert Hargs; rw [hv_in_llbc]
        simp only [List.zip_cons_cons, List.zip_nil_left,
          BI.BigSepL.bigSepL_cons.to_eq, BI.BigSepL.bigSepL_nil.to_eq]
        iintro ⟨Harg0, Harg1, Harg2, -⟩
        dsimp only [List.cons_append, List.nil_append]
        have hshr' : ShrTokMatch i.shrArgs
            (llbcShrLeaves (LLBCSharp.toSymbolicTy τ₀) v₀_llbc
                (LLBCSharp.toDataVal (LLBCSharp.toSymbolicTy τ₀) x.1) ++
              llbcShrLeaves (LLBCSharp.toSymbolicTy τ₁) v₁_llbc
                (LLBCSharp.toDataVal (LLBCSharp.toSymbolicTy τ₁) x.2.1) ++
              llbcShrLeaves (LLBCSharp.toSymbolicTy τ₂) v₂_llbc
                (LLBCSharp.toDataVal (LLBCSharp.toSymbolicTy τ₂) x.2.2)) := by
          simpa [List.append_assoc] using hshr
        iapply (hbody γt E hsub i hi_fn hi_fd x.1 x.2.1 x.2.2 vs₀ vs₁ vs₂ v₀_llbc v₁_llbc v₂_llbc
          hvs_in hv_in_llbc hhvs_eq htm₀ htm₁ htm₂ hshr' calleeEnv b₀ b₁ b₂ localBlocks' retBlock
          hlen_lb henv')
          $$ Hprog Hall Harg0 Harg1 Harg2 Hbag Hwp Hret_sz Hret_sl
            Hb0_sz Hb0_sl Hb1_sz Hb1_sl Hb2_sz Hb2_sl
        dsimp only [List.zip]; iexact Hloc_blocks

/-- Tier-3 panicking mutable-borrow `ExternFnBodySound` entry helper for 0-argument `ExternFun`s. -/
theorem externFnBodySound_of_fnLeanPanic_0 {hlc : HasLC} {st : Stuckness}
    {GF : BundledGFunctors} [LLBC.Iris.LLBCBaseGS hlc GF] {Eff : LeanDev.ITree.Effect}
    {lp : LinkedProg Eff} {MSpecs : LLBC.ThreadId → MagicSpecs GF Eff}
    {ef : ExternFun Eff} {fLean : LLBCSharp.FnLeanPanic Eff ef.sig.toSymbolicStub}
    (hfind_sem : lp.fnEnv ef.sig.name = some ef.fSem)
    (hsem : ef.fSem = LLBCSharp.wrapFnToSemPanic ef.sig.toSymbolicStub fLean := by rfl)
    (hparam : ef.sig.params = [] := by rfl)
    (hpl_params : ef.plDecl.params = [] := by rfl)
    (hbody :
      let _ : LLBC.Iris.LLBCGS hlc GF := linkedProgGS lp;
      ∀ (γt : LLBC.ThreadId) (E : CoPset), ↑LLBC.Iris.syncN ⊆ E →
        ∀ (i : FunSpecIdx (hlc := hlc) (GF := GF) (Eff := Eff) lp.toSymbolicProg),
          i.fnName = ef.sig.name →
          i.fd = ef.sig.toSymbolicStub →
          i.arg_pls = [] →
          i.arg_llbcs = [] →
          i.arg_hvs = [] →
          i.shrArgs = [] →
          ∀ (calleeEnv : PL.Iris.VarEnv) (localBlocks' : List PL.BlockId) (retBlock : PL.BlockId),
            localBlocks'.length = ef.plDecl.locals.length →
            (∀ y, calleeEnv y = PL.lookupVarBlock
              ((ef.plDecl.retVar, retBlock) :: (ef.plDecl.locals.map Prod.fst).zip localBlocks') y) →
            ⊢@{IProp GF}
              LLBC.Iris.ownPLProg lp.toPLProg -∗
              □ (∀ (γt' : LLBC.ThreadId) (E' : CoPset), ⌜↑LLBC.Iris.syncN ⊆ E'⌝ -∗
                  @ProgFnSpecs hlc γt' st E' GF _ Eff { mspecs := MSpecs γt' }
                    lp.toSymbolicProg lp.fnEnv) -∗
              wpWithFail (MSpecs γt) E i.Φ_fail
                (fLean (cast (by simp [LLBC.FunSig.toSymbolicStub, hparam]) ()))
                (fun s => Sum.casesOn s
                  (fun res => i.Ψ_itree (.inl (LLBCSharp.wrapReturnData ef.sig.toSymbolicStub res)))
                  (fun pbs => i.Ψ_itree (.inr (LLBCSharp.wrapPanicReturnData ef.sig.toSymbolicStub pbs)))) -∗
              (retBlock ↦sz ef.plDecl.retSz) -∗
              (⟨retBlock, 0⟩ ↦slice (List.replicate ef.plDecl.retSz .bot)) -∗
              PL.Iris.ownBlocks (localBlocks'.zip (ef.plDecl.locals.map (fun p => List.replicate p.2 .bot))) -∗
              LLBC.Iris.LWP γt
                (PL.Iris.Expr.callWrap localBlocks' retBlock ef.plDecl.retSz
                  (PL.Iris.toRuntimeStmt calleeEnv ef.plDecl.body))
                st E (@funSpecPost hlc γt E GF _ Eff { mspecs := MSpecs γt }
                  lp.toSymbolicProg i)) :
    ExternFnBodySound st MSpecs lp ef := by
  refine externFnBodySound_of_fnLeanPanic hfind_sem hsem ?_
  intro instGS γt E hsub i hi_fn hi_fd args hl_llbc hl_hvs hargs_eq htm hshr
  letI : LLBC.Iris.LLBCGS hlc GF := instGS
  have hlen_pls : i.arg_pls.length = 0 := by
    have h := i.hlen_pls; rw [hi_fd] at h
    simpa [LLBC.FunSig.toSymbolicStub, hparam] using h
  have hvs_in : i.arg_pls = [] := List.eq_nil_of_length_eq_zero hlen_pls
  have hv_in_llbc : i.arg_llbcs = [] := List.eq_nil_of_length_eq_zero (by simpa [hparam] using hl_llbc)
  have hhvs_nil : i.arg_hvs = [] := List.eq_nil_of_length_eq_zero (by simpa [hparam] using hl_hvs)
  have hshr_nil : i.shrArgs = [] := by
    rw [hv_in_llbc, hhvs_nil] at hshr
    simpa [LLBC.FunSig.toSymbolicStub, hparam] using hshr
  have h_tys : ef.sig.toSymbolicStub.params.map Prod.snd = [] := by
    simp [LLBC.FunSig.toSymbolicStub, hparam]
  have hargs_cast : args = cast (congrArg LLBCSharp.EraseTuple h_tys).symm () :=
    cast_eraseTuple_unit_eq h_tys args
  iintro #Hprog #Hall _ _ Hwp
  iintro %calleeEnv %paramBlocks %localBlocks' %retBlock ⟨%hlen_pb, %hlen_lb, %henv⟩ Hret_sz Hret_sl Hblocks
  have hpb_nil : paramBlocks = [] := List.eq_nil_of_length_eq_zero (by simpa [hvs_in] using hlen_pb)
  subst hpb_nil
  have henv' : ∀ y, calleeEnv y = PL.lookupVarBlock
      ((ef.plDecl.retVar, retBlock) :: (ef.plDecl.locals.map Prod.fst).zip localBlocks') y := by
    intro y; simpa [hpl_params] using henv y
  have hwp_cast :
      fLean args = fLean (cast (by simp [LLBC.FunSig.toSymbolicStub, hparam]) ()) := by
    rw [hargs_cast]
  irevert Hwp; rw [hwp_cast]; iintro Hwp
  irevert Hblocks
  rw [hvs_in]
  dsimp only [List.zip, List.zipWith_nil_left, List.nil_append]
  iintro Hblocks
  iapply (hbody γt E hsub i hi_fn hi_fd hvs_in hv_in_llbc hhvs_nil hshr_nil
    calleeEnv localBlocks' retBlock hlen_lb henv')
    $$ Hprog Hall Hwp Hret_sz Hret_sl
  dsimp only [List.zip]
  iexact Hblocks

/-- Tier-3 panicking mutable-borrow `ExternFnBodySound` entry helper for 1-argument `ExternFun`s. -/
theorem externFnBodySound_of_fnLeanPanic_1 {hlc : HasLC} {st : Stuckness}
    {GF : BundledGFunctors} [LLBC.Iris.LLBCBaseGS hlc GF] {Eff : LeanDev.ITree.Effect}
    {lp : LinkedProg Eff} {MSpecs : LLBC.ThreadId → MagicSpecs GF Eff}
    {ef : ExternFun Eff} {fLean : LLBCSharp.FnLeanPanic Eff ef.sig.toSymbolicStub}
    {p_name : LLBC.Var} {τ_in : LLBC.Ty} {pl_p : PL.Var}
    (hfind_sem : lp.fnEnv ef.sig.name = some ef.fSem)
    (hsem : ef.fSem = LLBCSharp.wrapFnToSemPanic ef.sig.toSymbolicStub fLean := by rfl)
    (hparam : ef.sig.params = [(p_name, τ_in)] := by rfl)
    (hpl_params : ef.plDecl.params = [pl_p] := by rfl)
    (hbody :
      let _ : LLBC.Iris.LLBCGS hlc GF := linkedProgGS lp;
      ∀ (γt : LLBC.ThreadId) (E : CoPset), ↑LLBC.Iris.syncN ⊆ E →
        ∀ (i : FunSpecIdx (hlc := hlc) (GF := GF) (Eff := Eff) lp.toSymbolicProg),
          i.fnName = ef.sig.name →
          i.fd = ef.sig.toSymbolicStub →
          ∀ (x : LLBCSharp.eraseTy (LLBCSharp.toSymbolicTy τ_in))
            (vs_in : PL.PLVal) (v_in_llbc : LLBC.Val),
            i.arg_pls = [vs_in] →
            i.arg_llbcs = [v_in_llbc] →
            i.arg_hvs = [LLBCSharp.toDataVal (LLBCSharp.toSymbolicTy τ_in) x] →
            TyMatchesLLBC (LLBCSharp.toSymbolicTy τ_in) v_in_llbc
              (LLBCSharp.toDataVal (LLBCSharp.toSymbolicTy τ_in) x) →
            ShrTokMatch i.shrArgs
              (llbcShrLeaves (LLBCSharp.toSymbolicTy τ_in) v_in_llbc
                (LLBCSharp.toDataVal (LLBCSharp.toSymbolicTy τ_in) x)) →
            ∀ (calleeEnv : PL.Iris.VarEnv) (b_p : PL.BlockId)
              (localBlocks' : List PL.BlockId) (retBlock : PL.BlockId),
              localBlocks'.length = ef.plDecl.locals.length →
              (∀ y, calleeEnv y = PL.lookupVarBlock
                ((pl_p, b_p) :: (ef.plDecl.retVar, retBlock) ::
                  (ef.plDecl.locals.map Prod.fst).zip localBlocks') y) →
              ⊢@{IProp GF}
                LLBC.Iris.ownPLProg lp.toPLProg -∗
                □ (∀ (γt' : LLBC.ThreadId) (E' : CoPset), ⌜↑LLBC.Iris.syncN ⊆ E'⌝ -∗
                    @ProgFnSpecs hlc γt' st E' GF _ Eff { mspecs := MSpecs γt' }
                      lp.toSymbolicProg lp.fnEnv) -∗
                (⌜v_in_llbc.isLLBC = Bool.true⌝ ∗ LLBC.Iris.ownVal γt v_in_llbc vs_in) -∗
                rawShrTokBag γt (i.shrArgs.map fun q => (q.2.1, q.2.2.1.toShrFrac, q.2.2.2)) -∗
                wpWithFail (MSpecs γt) E i.Φ_fail
                  (fLean (cast (by simp [LLBC.FunSig.toSymbolicStub, hparam]) x))
                  (fun s => Sum.casesOn s
                    (fun res => i.Ψ_itree (.inl (LLBCSharp.wrapReturnData ef.sig.toSymbolicStub res)))
                    (fun pbs => i.Ψ_itree (.inr (LLBCSharp.wrapPanicReturnData ef.sig.toSymbolicStub pbs)))) -∗
                (retBlock ↦sz ef.plDecl.retSz) -∗
                (⟨retBlock, 0⟩ ↦slice (List.replicate ef.plDecl.retSz .bot)) -∗
                (b_p ↦sz vs_in.length) -∗
                (⟨b_p, 0⟩ ↦slice vs_in) -∗
                PL.Iris.ownBlocks (localBlocks'.zip (ef.plDecl.locals.map (fun p => List.replicate p.2 .bot))) -∗
                LLBC.Iris.LWP γt
                  (PL.Iris.Expr.callWrap (b_p :: localBlocks') retBlock ef.plDecl.retSz
                    (PL.Iris.toRuntimeStmt calleeEnv ef.plDecl.body))
                  st E (@funSpecPost hlc γt E GF _ Eff { mspecs := MSpecs γt }
                    lp.toSymbolicProg i)) :
    ExternFnBodySound st MSpecs lp ef := by
  refine externFnBodySound_of_fnLeanPanic hfind_sem hsem ?_
  intro instGS γt E hsub i hi_fn hi_fd args hl_llbc hl_hvs hargs_eq htm hshr
  letI : LLBC.Iris.LLBCGS hlc GF := instGS
  have hlen_pls : i.arg_pls.length = 1 := by
    have h := i.hlen_pls; rw [hi_fd] at h
    simpa [LLBC.FunSig.toSymbolicStub, hparam] using h
  obtain ⟨vs_in, hvs_in⟩ := list_exists_1_of_len_eq hlen_pls
  obtain ⟨v_in_llbc, hv_in_llbc⟩ := list_exists_1_of_len_eq (by simpa [hparam] using hl_llbc)
  have h_tys : ef.sig.toSymbolicStub.params.map Prod.snd = [LLBCSharp.toSymbolicTy τ_in] := by
    simp [LLBC.FunSig.toSymbolicStub, hparam]
  let x : LLBCSharp.eraseTy (LLBCSharp.toSymbolicTy τ_in) :=
    cast (congrArg LLBCSharp.EraseTuple h_tys) args
  have hargs_cast : args = cast (congrArg LLBCSharp.EraseTuple h_tys).symm x :=
    cast_eraseTuple_eq h_tys args
  have hhvs_eq : i.arg_hvs = [LLBCSharp.toDataVal (LLBCSharp.toSymbolicTy τ_in) x] := by
    rw [hargs_eq, hargs_cast]
    exact toDataTuple_cast_1 h_tys x
  rw [hv_in_llbc, hhvs_eq] at htm hshr
  simp only [LLBC.FunSig.toSymbolicStub, hparam, List.map, List.zip_cons_cons,
    List.zip_nil_left, List.flatMap_cons, List.flatMap_nil, List.append_nil] at htm hshr
  cases htm with
  | cons htm₀ _ =>
    dsimp only at htm₀
    iintro #Hprog #Hall Hargs Hbag Hwp
    iintro %calleeEnv %paramBlocks %localBlocks' %retBlock ⟨%hlen_pb, %hlen_lb, %henv⟩ Hret_sz Hret_sl Hblocks
    obtain ⟨b_p, rfl⟩ := list_exists_1_of_len_eq (by simpa [hvs_in] using hlen_pb)
    have hblocks_zip :
        ([b_p].zip [vs_in]) ++ localBlocks'.zip (ef.plDecl.locals.map (fun p => List.replicate p.2 .bot)) =
        (b_p, vs_in) :: localBlocks'.zip (ef.plDecl.locals.map (fun p => List.replicate p.2 .bot)) := rfl
    irevert Hblocks
    rw [hvs_in, hblocks_zip, PL.Iris.ownBlocks_cons]
    iintro ⟨Hbp_sz, Hbp_sl, Hloc_blocks⟩
    have henv' : ∀ y, calleeEnv y = PL.lookupVarBlock
        ((pl_p, b_p) :: (ef.plDecl.retVar, retBlock) ::
          (ef.plDecl.locals.map Prod.fst).zip localBlocks') y := by
      intro y; simpa [hpl_params] using henv y
    have hwp_cast :
        fLean args =
        fLean (cast (by simp [LLBC.FunSig.toSymbolicStub, hparam]) x) := by
      rw [hargs_cast]
    irevert Hwp; rw [hwp_cast]; iintro Hwp
    irevert Hargs; rw [hv_in_llbc]
    dsimp only [List.zip, List.zipWith]
    iintro Hargs
    ihave Harg_single : ⌜v_in_llbc.isLLBC = Bool.true⌝ ∗ LLBC.Iris.ownVal γt v_in_llbc vs_in $$ [Hargs]
    · iapply (BI.BigSepL.bigSepL_singleton (Φ := fun (_ : Nat) (p : PL.PLVal × LLBC.Val) =>
          iprop(⌜p.2.isLLBC = Bool.true⌝ ∗ LLBC.Iris.ownVal γt p.2 p.1))
          (x := (vs_in, v_in_llbc))).mp
      iexact Hargs
    dsimp only [List.cons_append, List.nil_append]
    iapply (hbody γt E hsub i hi_fn hi_fd x vs_in v_in_llbc hvs_in hv_in_llbc hhvs_eq htm₀ hshr
      calleeEnv b_p localBlocks' retBlock hlen_lb henv')
      $$ Hprog Hall Harg_single Hbag Hwp Hret_sz Hret_sl Hbp_sz Hbp_sl
    dsimp only [List.zip]
    iexact Hloc_blocks

/-- Tier-3 panicking mutable-borrow `ExternFnBodySound` entry helper for 2-argument `ExternFun`s
    (such as `vec_index_mut<'0>` and `list_index_mut<'0>`). -/
theorem externFnBodySound_of_fnLeanPanic_2 {hlc : HasLC} {st : Stuckness}
    {GF : BundledGFunctors} [LLBC.Iris.LLBCBaseGS hlc GF] {Eff : LeanDev.ITree.Effect}
    {lp : LinkedProg Eff} {MSpecs : LLBC.ThreadId → MagicSpecs GF Eff}
    {ef : ExternFun Eff} {fLean : LLBCSharp.FnLeanPanic Eff ef.sig.toSymbolicStub}
    {p₀ p₁ : LLBC.Var} {τ₀ τ₁ : LLBC.Ty} {pl_p₀ pl_p₁ : PL.Var}
    (hfind_sem : lp.fnEnv ef.sig.name = some ef.fSem)
    (hsem : ef.fSem = LLBCSharp.wrapFnToSemPanic ef.sig.toSymbolicStub fLean := by rfl)
    (hparam : ef.sig.params = [(p₀, τ₀), (p₁, τ₁)] := by rfl)
    (hpl_params : ef.plDecl.params = [pl_p₀, pl_p₁] := by rfl)
    (hbody :
      let _ : LLBC.Iris.LLBCGS hlc GF := linkedProgGS lp;
      ∀ (γt : LLBC.ThreadId) (E : CoPset), ↑LLBC.Iris.syncN ⊆ E →
        ∀ (i : FunSpecIdx (hlc := hlc) (GF := GF) (Eff := Eff) lp.toSymbolicProg),
          i.fnName = ef.sig.name →
          i.fd = ef.sig.toSymbolicStub →
          ∀ (x₀ : LLBCSharp.eraseTy (LLBCSharp.toSymbolicTy τ₀))
            (x₁ : LLBCSharp.eraseTy (LLBCSharp.toSymbolicTy τ₁))
            (vs₀ vs₁ : PL.PLVal) (v₀_llbc v₁_llbc : LLBC.Val),
            i.arg_pls = [vs₀, vs₁] →
            i.arg_llbcs = [v₀_llbc, v₁_llbc] →
            i.arg_hvs = [LLBCSharp.toDataVal (LLBCSharp.toSymbolicTy τ₀) x₀,
              LLBCSharp.toDataVal (LLBCSharp.toSymbolicTy τ₁) x₁] →
            TyMatchesLLBC (LLBCSharp.toSymbolicTy τ₀) v₀_llbc
              (LLBCSharp.toDataVal (LLBCSharp.toSymbolicTy τ₀) x₀) →
            TyMatchesLLBC (LLBCSharp.toSymbolicTy τ₁) v₁_llbc
              (LLBCSharp.toDataVal (LLBCSharp.toSymbolicTy τ₁) x₁) →
            ShrTokMatch i.shrArgs
              (llbcShrLeaves (LLBCSharp.toSymbolicTy τ₀) v₀_llbc
                  (LLBCSharp.toDataVal (LLBCSharp.toSymbolicTy τ₀) x₀) ++
                llbcShrLeaves (LLBCSharp.toSymbolicTy τ₁) v₁_llbc
                  (LLBCSharp.toDataVal (LLBCSharp.toSymbolicTy τ₁) x₁)) →
            ∀ (calleeEnv : PL.Iris.VarEnv) (b₀ b₁ : PL.BlockId)
              (localBlocks' : List PL.BlockId) (retBlock : PL.BlockId),
              localBlocks'.length = ef.plDecl.locals.length →
              (∀ y, calleeEnv y = PL.lookupVarBlock
                ((pl_p₀, b₀) :: (pl_p₁, b₁) :: (ef.plDecl.retVar, retBlock) ::
                  (ef.plDecl.locals.map Prod.fst).zip localBlocks') y) →
              ⊢@{IProp GF}
                LLBC.Iris.ownPLProg lp.toPLProg -∗
                □ (∀ (γt' : LLBC.ThreadId) (E' : CoPset), ⌜↑LLBC.Iris.syncN ⊆ E'⌝ -∗
                    @ProgFnSpecs hlc γt' st E' GF _ Eff { mspecs := MSpecs γt' }
                      lp.toSymbolicProg lp.fnEnv) -∗
                (⌜v₀_llbc.isLLBC = Bool.true⌝ ∗ LLBC.Iris.ownVal γt v₀_llbc vs₀) -∗
                (⌜v₁_llbc.isLLBC = Bool.true⌝ ∗ LLBC.Iris.ownVal γt v₁_llbc vs₁) -∗
                rawShrTokBag γt (i.shrArgs.map fun q => (q.2.1, q.2.2.1.toShrFrac, q.2.2.2)) -∗
                wpWithFail (MSpecs γt) E i.Φ_fail
                  (fLean (cast (by simp [LLBC.FunSig.toSymbolicStub, hparam]) (x₀, x₁)))
                  (fun s => Sum.casesOn s
                    (fun res => i.Ψ_itree (.inl (LLBCSharp.wrapReturnData ef.sig.toSymbolicStub res)))
                    (fun pbs => i.Ψ_itree (.inr (LLBCSharp.wrapPanicReturnData ef.sig.toSymbolicStub pbs)))) -∗
                (retBlock ↦sz ef.plDecl.retSz) -∗
                (⟨retBlock, 0⟩ ↦slice (List.replicate ef.plDecl.retSz .bot)) -∗
                (b₀ ↦sz vs₀.length) -∗ (⟨b₀, 0⟩ ↦slice vs₀) -∗
                (b₁ ↦sz vs₁.length) -∗ (⟨b₁, 0⟩ ↦slice vs₁) -∗
                PL.Iris.ownBlocks (localBlocks'.zip (ef.plDecl.locals.map (fun p => List.replicate p.2 .bot))) -∗
                LLBC.Iris.LWP γt
                  (PL.Iris.Expr.callWrap (b₀ :: b₁ :: localBlocks') retBlock ef.plDecl.retSz
                    (PL.Iris.toRuntimeStmt calleeEnv ef.plDecl.body))
                  st E (@funSpecPost hlc γt E GF _ Eff { mspecs := MSpecs γt }
                    lp.toSymbolicProg i)) :
    ExternFnBodySound st MSpecs lp ef := by
  refine externFnBodySound_of_fnLeanPanic hfind_sem hsem ?_
  intro instGS γt E hsub i hi_fn hi_fd args hl_llbc hl_hvs hargs_eq htm hshr
  letI : LLBC.Iris.LLBCGS hlc GF := instGS
  have hlen_pls : i.arg_pls.length = 2 := by
    have h := i.hlen_pls; rw [hi_fd] at h
    simpa [LLBC.FunSig.toSymbolicStub, hparam] using h
  obtain ⟨vs₀, vs₁, hvs_in⟩ := list_exists_2_of_len_eq hlen_pls
  obtain ⟨v₀_llbc, v₁_llbc, hv_in_llbc⟩ := list_exists_2_of_len_eq (by simpa [hparam] using hl_llbc)
  have h_tys : ef.sig.toSymbolicStub.params.map Prod.snd =
      [LLBCSharp.toSymbolicTy τ₀, LLBCSharp.toSymbolicTy τ₁] := by
    simp [LLBC.FunSig.toSymbolicStub, hparam]
  let x : LLBCSharp.eraseTy (LLBCSharp.toSymbolicTy τ₀) ×
      LLBCSharp.eraseTy (LLBCSharp.toSymbolicTy τ₁) :=
    cast (congrArg LLBCSharp.EraseTuple h_tys) args
  have hargs_cast : args = cast (congrArg LLBCSharp.EraseTuple h_tys).symm x :=
    cast_eraseTuple_eq h_tys args
  have hhvs_eq : i.arg_hvs =
      [LLBCSharp.toDataVal (LLBCSharp.toSymbolicTy τ₀) x.1,
       LLBCSharp.toDataVal (LLBCSharp.toSymbolicTy τ₁) x.2] := by
    rw [hargs_eq, hargs_cast]
    exact toDataTuple_cast_2 h_tys x
  rw [hv_in_llbc, hhvs_eq] at htm hshr
  simp only [LLBC.FunSig.toSymbolicStub, hparam, List.map, List.zip_cons_cons,
    List.zip_nil_left, List.flatMap_cons, List.flatMap_nil, List.append_nil] at htm hshr
  cases htm with
  | cons htm₀ htm_rest =>
    cases htm_rest with
    | cons htm₁ _ =>
      dsimp only at htm₀ htm₁
      iintro #Hprog #Hall Hargs Hbag Hwp
      iintro %calleeEnv %paramBlocks %localBlocks' %retBlock ⟨%hlen_pb, %hlen_lb, %henv⟩ Hret_sz Hret_sl Hblocks
      obtain ⟨b₀, b₁, rfl⟩ := list_exists_2_of_len_eq (by simpa [hvs_in] using hlen_pb)
      have hblocks_zip :
          ([b₀, b₁].zip [vs₀, vs₁]) ++ localBlocks'.zip (ef.plDecl.locals.map (fun p => List.replicate p.2 .bot)) =
          (b₀, vs₀) :: (b₁, vs₁) :: localBlocks'.zip (ef.plDecl.locals.map (fun p => List.replicate p.2 .bot)) := rfl
      irevert Hblocks
      rw [hvs_in, hblocks_zip, PL.Iris.ownBlocks_cons, PL.Iris.ownBlocks_cons]
      iintro ⟨Hb0_sz, Hb0_sl, Hb1_sz, Hb1_sl, Hloc_blocks⟩
      have henv' : ∀ y, calleeEnv y = PL.lookupVarBlock
          ((pl_p₀, b₀) :: (pl_p₁, b₁) :: (ef.plDecl.retVar, retBlock) ::
            (ef.plDecl.locals.map Prod.fst).zip localBlocks') y := by
        intro y; simpa [hpl_params] using henv y
      have hwp_cast :
          fLean args =
          fLean (cast (by simp [LLBC.FunSig.toSymbolicStub, hparam]) (x.1, x.2)) := by
        rw [hargs_cast]
      irevert Hwp; rw [hwp_cast]; iintro Hwp
      irevert Hargs; rw [hv_in_llbc]
      simp only [List.zip_cons_cons, List.zip_nil_left,
        BI.BigSepL.bigSepL_cons.to_eq, BI.BigSepL.bigSepL_nil.to_eq]
      iintro ⟨Harg0, Harg1, -⟩
      dsimp only [List.cons_append, List.nil_append]
      iapply (hbody γt E hsub i hi_fn hi_fd x.1 x.2 vs₀ vs₁ v₀_llbc v₁_llbc hvs_in hv_in_llbc hhvs_eq
        htm₀ htm₁ hshr calleeEnv b₀ b₁ localBlocks' retBlock hlen_lb henv')
        $$ Hprog Hall Harg0 Harg1 Hbag Hwp Hret_sz Hret_sl Hb0_sz Hb0_sl Hb1_sz Hb1_sl
      dsimp only [List.zip]; iexact Hloc_blocks

/-- Tier-3 panicking mutable-borrow `ExternFnBodySound` entry helper for 3-argument `ExternFun`s. -/
theorem externFnBodySound_of_fnLeanPanic_3 {hlc : HasLC} {st : Stuckness}
    {GF : BundledGFunctors} [LLBC.Iris.LLBCBaseGS hlc GF] {Eff : LeanDev.ITree.Effect}
    {lp : LinkedProg Eff} {MSpecs : LLBC.ThreadId → MagicSpecs GF Eff}
    {ef : ExternFun Eff} {fLean : LLBCSharp.FnLeanPanic Eff ef.sig.toSymbolicStub}
    {p₀ p₁ p₂ : LLBC.Var} {τ₀ τ₁ τ₂ : LLBC.Ty} {pl_p₀ pl_p₁ pl_p₂ : PL.Var}
    (hfind_sem : lp.fnEnv ef.sig.name = some ef.fSem)
    (hsem : ef.fSem = LLBCSharp.wrapFnToSemPanic ef.sig.toSymbolicStub fLean := by rfl)
    (hparam : ef.sig.params = [(p₀, τ₀), (p₁, τ₁), (p₂, τ₂)] := by rfl)
    (hpl_params : ef.plDecl.params = [pl_p₀, pl_p₁, pl_p₂] := by rfl)
    (hbody :
      let _ : LLBC.Iris.LLBCGS hlc GF := linkedProgGS lp;
      ∀ (γt : LLBC.ThreadId) (E : CoPset), ↑LLBC.Iris.syncN ⊆ E →
        ∀ (i : FunSpecIdx (hlc := hlc) (GF := GF) (Eff := Eff) lp.toSymbolicProg),
          i.fnName = ef.sig.name →
          i.fd = ef.sig.toSymbolicStub →
          ∀ (x₀ : LLBCSharp.eraseTy (LLBCSharp.toSymbolicTy τ₀))
            (x₁ : LLBCSharp.eraseTy (LLBCSharp.toSymbolicTy τ₁))
            (x₂ : LLBCSharp.eraseTy (LLBCSharp.toSymbolicTy τ₂))
            (vs₀ vs₁ vs₂ : PL.PLVal) (v₀_llbc v₁_llbc v₂_llbc : LLBC.Val),
            i.arg_pls = [vs₀, vs₁, vs₂] →
            i.arg_llbcs = [v₀_llbc, v₁_llbc, v₂_llbc] →
            i.arg_hvs = [LLBCSharp.toDataVal (LLBCSharp.toSymbolicTy τ₀) x₀,
              LLBCSharp.toDataVal (LLBCSharp.toSymbolicTy τ₁) x₁,
              LLBCSharp.toDataVal (LLBCSharp.toSymbolicTy τ₂) x₂] →
            TyMatchesLLBC (LLBCSharp.toSymbolicTy τ₀) v₀_llbc
              (LLBCSharp.toDataVal (LLBCSharp.toSymbolicTy τ₀) x₀) →
            TyMatchesLLBC (LLBCSharp.toSymbolicTy τ₁) v₁_llbc
              (LLBCSharp.toDataVal (LLBCSharp.toSymbolicTy τ₁) x₁) →
            TyMatchesLLBC (LLBCSharp.toSymbolicTy τ₂) v₂_llbc
              (LLBCSharp.toDataVal (LLBCSharp.toSymbolicTy τ₂) x₂) →
            ShrTokMatch i.shrArgs
              (llbcShrLeaves (LLBCSharp.toSymbolicTy τ₀) v₀_llbc
                  (LLBCSharp.toDataVal (LLBCSharp.toSymbolicTy τ₀) x₀) ++
                llbcShrLeaves (LLBCSharp.toSymbolicTy τ₁) v₁_llbc
                  (LLBCSharp.toDataVal (LLBCSharp.toSymbolicTy τ₁) x₁) ++
                llbcShrLeaves (LLBCSharp.toSymbolicTy τ₂) v₂_llbc
                  (LLBCSharp.toDataVal (LLBCSharp.toSymbolicTy τ₂) x₂)) →
            ∀ (calleeEnv : PL.Iris.VarEnv) (b₀ b₁ b₂ : PL.BlockId)
              (localBlocks' : List PL.BlockId) (retBlock : PL.BlockId),
              localBlocks'.length = ef.plDecl.locals.length →
              (∀ y, calleeEnv y = PL.lookupVarBlock
                ((pl_p₀, b₀) :: (pl_p₁, b₁) :: (pl_p₂, b₂) :: (ef.plDecl.retVar, retBlock) ::
                  (ef.plDecl.locals.map Prod.fst).zip localBlocks') y) →
              ⊢@{IProp GF}
                LLBC.Iris.ownPLProg lp.toPLProg -∗
                □ (∀ (γt' : LLBC.ThreadId) (E' : CoPset), ⌜↑LLBC.Iris.syncN ⊆ E'⌝ -∗
                    @ProgFnSpecs hlc γt' st E' GF _ Eff { mspecs := MSpecs γt' }
                      lp.toSymbolicProg lp.fnEnv) -∗
                (⌜v₀_llbc.isLLBC = Bool.true⌝ ∗ LLBC.Iris.ownVal γt v₀_llbc vs₀) -∗
                (⌜v₁_llbc.isLLBC = Bool.true⌝ ∗ LLBC.Iris.ownVal γt v₁_llbc vs₁) -∗
                (⌜v₂_llbc.isLLBC = Bool.true⌝ ∗ LLBC.Iris.ownVal γt v₂_llbc vs₂) -∗
                rawShrTokBag γt (i.shrArgs.map fun q => (q.2.1, q.2.2.1.toShrFrac, q.2.2.2)) -∗
                wpWithFail (MSpecs γt) E i.Φ_fail
                  (fLean (cast (by simp [LLBC.FunSig.toSymbolicStub, hparam]) (x₀, x₁, x₂)))
                  (fun s => Sum.casesOn s
                    (fun res => i.Ψ_itree (.inl (LLBCSharp.wrapReturnData ef.sig.toSymbolicStub res)))
                    (fun pbs => i.Ψ_itree (.inr (LLBCSharp.wrapPanicReturnData ef.sig.toSymbolicStub pbs)))) -∗
                (retBlock ↦sz ef.plDecl.retSz) -∗
                (⟨retBlock, 0⟩ ↦slice (List.replicate ef.plDecl.retSz .bot)) -∗
                (b₀ ↦sz vs₀.length) -∗ (⟨b₀, 0⟩ ↦slice vs₀) -∗
                (b₁ ↦sz vs₁.length) -∗ (⟨b₁, 0⟩ ↦slice vs₁) -∗
                (b₂ ↦sz vs₂.length) -∗ (⟨b₂, 0⟩ ↦slice vs₂) -∗
                PL.Iris.ownBlocks (localBlocks'.zip (ef.plDecl.locals.map (fun p => List.replicate p.2 .bot))) -∗
                LLBC.Iris.LWP γt
                  (PL.Iris.Expr.callWrap (b₀ :: b₁ :: b₂ :: localBlocks') retBlock ef.plDecl.retSz
                    (PL.Iris.toRuntimeStmt calleeEnv ef.plDecl.body))
                  st E (@funSpecPost hlc γt E GF _ Eff { mspecs := MSpecs γt }
                    lp.toSymbolicProg i)) :
    ExternFnBodySound st MSpecs lp ef := by
  refine externFnBodySound_of_fnLeanPanic hfind_sem hsem ?_
  intro instGS γt E hsub i hi_fn hi_fd args hl_llbc hl_hvs hargs_eq htm hshr
  letI : LLBC.Iris.LLBCGS hlc GF := instGS
  have hlen_pls : i.arg_pls.length = 3 := by
    have h := i.hlen_pls; rw [hi_fd] at h
    simpa [LLBC.FunSig.toSymbolicStub, hparam] using h
  obtain ⟨vs₀, vs₁, vs₂, hvs_in⟩ := list_exists_3_of_len_eq hlen_pls
  obtain ⟨v₀_llbc, v₁_llbc, v₂_llbc, hv_in_llbc⟩ :=
    list_exists_3_of_len_eq (by simpa [hparam] using hl_llbc)
  have h_tys : ef.sig.toSymbolicStub.params.map Prod.snd =
      [LLBCSharp.toSymbolicTy τ₀, LLBCSharp.toSymbolicTy τ₁, LLBCSharp.toSymbolicTy τ₂] := by
    simp [LLBC.FunSig.toSymbolicStub, hparam]
  let x : LLBCSharp.eraseTy (LLBCSharp.toSymbolicTy τ₀) ×
      LLBCSharp.eraseTy (LLBCSharp.toSymbolicTy τ₁) ×
      LLBCSharp.eraseTy (LLBCSharp.toSymbolicTy τ₂) :=
    cast (congrArg LLBCSharp.EraseTuple h_tys) args
  have hargs_cast : args = cast (congrArg LLBCSharp.EraseTuple h_tys).symm x :=
    cast_eraseTuple_eq h_tys args
  have hhvs_eq : i.arg_hvs =
      [LLBCSharp.toDataVal (LLBCSharp.toSymbolicTy τ₀) x.1,
       LLBCSharp.toDataVal (LLBCSharp.toSymbolicTy τ₁) x.2.1,
       LLBCSharp.toDataVal (LLBCSharp.toSymbolicTy τ₂) x.2.2] := by
    rw [hargs_eq, hargs_cast]
    exact toDataTuple_cast_3 h_tys x
  rw [hv_in_llbc, hhvs_eq] at htm hshr
  simp only [LLBC.FunSig.toSymbolicStub, hparam, List.map, List.zip_cons_cons,
    List.zip_nil_left, List.flatMap_cons, List.flatMap_nil, List.append_nil] at htm hshr
  cases htm with
  | cons htm₀ htm_rest =>
    cases htm_rest with
    | cons htm₁ htm_rest₂ =>
      cases htm_rest₂ with
      | cons htm₂ _ =>
        dsimp only at htm₀ htm₁ htm₂
        iintro #Hprog #Hall Hargs Hbag Hwp
        iintro %calleeEnv %paramBlocks %localBlocks' %retBlock ⟨%hlen_pb, %hlen_lb, %henv⟩ Hret_sz Hret_sl Hblocks
        obtain ⟨b₀, b₁, b₂, rfl⟩ := list_exists_3_of_len_eq (by simpa [hvs_in] using hlen_pb)
        have hblocks_zip :
            ([b₀, b₁, b₂].zip [vs₀, vs₁, vs₂]) ++
              localBlocks'.zip (ef.plDecl.locals.map (fun p => List.replicate p.2 .bot)) =
            (b₀, vs₀) :: (b₁, vs₁) :: (b₂, vs₂) ::
              localBlocks'.zip (ef.plDecl.locals.map (fun p => List.replicate p.2 .bot)) := rfl
        irevert Hblocks
        rw [hvs_in, hblocks_zip, PL.Iris.ownBlocks_cons, PL.Iris.ownBlocks_cons, PL.Iris.ownBlocks_cons]
        iintro ⟨Hb0_sz, Hb0_sl, Hb1_sz, Hb1_sl, Hb2_sz, Hb2_sl, Hloc_blocks⟩
        have henv' : ∀ y, calleeEnv y = PL.lookupVarBlock
            ((pl_p₀, b₀) :: (pl_p₁, b₁) :: (pl_p₂, b₂) :: (ef.plDecl.retVar, retBlock) ::
              (ef.plDecl.locals.map Prod.fst).zip localBlocks') y := by
          intro y; simpa [hpl_params] using henv y
        have hwp_cast :
            fLean args =
            fLean (cast (by simp [LLBC.FunSig.toSymbolicStub, hparam]) (x.1, x.2.1, x.2.2)) := by
          rw [hargs_cast]
        irevert Hwp; rw [hwp_cast]; iintro Hwp
        irevert Hargs; rw [hv_in_llbc]
        simp only [List.zip_cons_cons, List.zip_nil_left,
          BI.BigSepL.bigSepL_cons.to_eq, BI.BigSepL.bigSepL_nil.to_eq]
        iintro ⟨Harg0, Harg1, Harg2, -⟩
        dsimp only [List.cons_append, List.nil_append]
        have hshr' : ShrTokMatch i.shrArgs
            (llbcShrLeaves (LLBCSharp.toSymbolicTy τ₀) v₀_llbc
                (LLBCSharp.toDataVal (LLBCSharp.toSymbolicTy τ₀) x.1) ++
              llbcShrLeaves (LLBCSharp.toSymbolicTy τ₁) v₁_llbc
                (LLBCSharp.toDataVal (LLBCSharp.toSymbolicTy τ₁) x.2.1) ++
              llbcShrLeaves (LLBCSharp.toSymbolicTy τ₂) v₂_llbc
                (LLBCSharp.toDataVal (LLBCSharp.toSymbolicTy τ₂) x.2.2)) := by
          simpa [List.append_assoc] using hshr
        iapply (hbody γt E hsub i hi_fn hi_fd x.1 x.2.1 x.2.2 vs₀ vs₁ vs₂ v₀_llbc v₁_llbc v₂_llbc
          hvs_in hv_in_llbc hhvs_eq htm₀ htm₁ htm₂ hshr' calleeEnv b₀ b₁ b₂ localBlocks' retBlock
          hlen_lb henv')
          $$ Hprog Hall Harg0 Harg1 Harg2 Hbag Hwp Hret_sz Hret_sl
            Hb0_sz Hb0_sl Hb1_sz Hb1_sl Hb2_sz Hb2_sl
        dsimp only [List.zip]; iexact Hloc_blocks

/-- Unfold `LLBC.Iris.LWP` over `Expr.callWrap` and bind the inner `e` via `wp_bind_fillItem`. -/
theorem extern_sound_start {hlc : HasLC} {GF : BundledGFunctors} [LLBC.Iris.LLBCGS hlc GF]
    {γt : LLBC.ThreadId} {st : Stuckness} {E : CoPset} {Φ : PL.Iris.RtVal → IProp GF}
    {lbs : List PL.BlockId} {retBlock : PL.BlockId} {retSz : Nat} {e : PL.Iris.Expr} :
    (LLBC.Iris.LLBCThread γt -∗
      WP e @ st; E {{ w,
        WP (PL.Iris.Expr.callWrap lbs retBlock retSz (.val w)) @ st; E
          {{ v, LLBC.Iris.LLBCThread γt ∗ Φ v }} }}) ⊢
    LLBC.Iris.LWP γt (PL.Iris.Expr.callWrap lbs retBlock retSz e) st E Φ := by
  unfold LLBC.Iris.LWP
  iintro H Hth
  rw [← show (PL.Iris.EctxItem.callWrap lbs retBlock retSz).fillItem e =
      PL.Iris.Expr.callWrap lbs retBlock retSz e from rfl]
  iapply (PL.Iris.wp_bind_fillItem (.callWrap lbs retBlock retSz) e)
  dsimp only [PL.Iris.EctxItem.fillItem]
  iapply H $$ Hth

/-- Invoke a higher-order callback `cb_idx : FunSpecIdx prog` from ambient `#Hall : □ (∀ γt' E', ...)`
    and `Hpre : funSpecPre γt E fnEnv cb_idx`, returning `WP PL.Iris.Expr.call ... {{ w, LLBCThread γt ∗ funSpecPost ... w }}`. -/
theorem extern_callback_step {hlc : HasLC} {GF : BundledGFunctors} [LLBC.Iris.LLBCGS hlc GF]
    {Eff : LeanDev.ITree.Effect} [HasMagicSpecs GF Eff]
    {prog : LLBCSharp.Prog} {fnEnv : LLBCSharp.FnEnv Eff}
    {γt : LLBC.ThreadId} {st : Stuckness} {E : CoPset}
    (hsub : ↑LLBC.Iris.syncN ⊆ E)
    (cb_idx : FunSpecIdx (hlc := hlc) (GF := GF) (Eff := Eff) prog) :
    (□ ∀ (γt' : LLBC.ThreadId) (E' : CoPset), ⌜↑LLBC.Iris.syncN ⊆ E'⌝ -∗
        ProgFnSpecs γt' st E' prog fnEnv) -∗
    LLBC.Iris.LLBCThread γt -∗
    funSpecPre γt E fnEnv cb_idx -∗
    WP (PL.Iris.Expr.call cb_idx.fnName (PL.Iris.EctxItem.valExprs cb_idx.arg_pls)) @ st; E
      {{ w, LLBC.Iris.LLBCThread γt ∗ funSpecPost γt E cb_idx w }} := by
  iintro #Hall Hth Hpre
  ihave H1 := (_root_.Iris.BI.forall_elim γt) $$ Hall
  ihave H2 := (_root_.Iris.BI.forall_elim E) $$ H1
  ihave Hspecs : ProgFnSpecs γt st E prog fnEnv $$ [H2]
  · iapply H2; ipureintro; exact hsub
  iunfold ProgFnSpecs at Hspecs
  iunfold LLBC.Iris.LAllFnSpecs at Hspecs
  ihave Hcb := (_root_.Iris.BI.forall_elim cb_idx) $$ Hspecs
  ihave Hlwp := Hcb $$ Hpre
  unfold LLBC.Iris.LWP
  dsimp only [funSpecFn, funSpecArgs]
  iapply Hlwp $$ Hth

/-- Invoke a higher-order callback `cb_idx : FunSpecIdx prog` wrapped inside
    `PL.Iris.Expr.onUnwind (PL.Iris.Expr.call ...) e_unwind` (for `MutexScope`, `RefCellSound`,
    and `catchUnwindExtern`), handing the continuation `funSpecPost γt E cb_idx w` at
    `PL.Iris.Expr.onUnwind (.val w) e_unwind`. -/
theorem extern_callback_onUnwind_step {hlc : HasLC} {GF : BundledGFunctors} [LLBC.Iris.LLBCGS hlc GF]
    {Eff : LeanDev.ITree.Effect} [HasMagicSpecs GF Eff]
    {prog : LLBCSharp.Prog} {fnEnv : LLBCSharp.FnEnv Eff}
    {γt : LLBC.ThreadId} {st : Stuckness} {E : CoPset} {Φ : PL.Iris.RtVal → IProp GF}
    {e_unwind : PL.Iris.Expr}
    (hsub : ↑LLBC.Iris.syncN ⊆ E)
    (cb_idx : FunSpecIdx (hlc := hlc) (GF := GF) (Eff := Eff) prog) :
    (□ ∀ (γt' : LLBC.ThreadId) (E' : CoPset), ⌜↑LLBC.Iris.syncN ⊆ E'⌝ -∗
        ProgFnSpecs γt' st E' prog fnEnv) -∗
    LLBC.Iris.LLBCThread γt -∗
    funSpecPre γt E fnEnv cb_idx -∗
    (∀ w, LLBC.Iris.LLBCThread γt -∗ funSpecPost γt E cb_idx w -∗
      WP (PL.Iris.Expr.onUnwind (.val w) e_unwind) @ st; E {{ Φ }}) -∗
    WP (PL.Iris.Expr.onUnwind
        (PL.Iris.Expr.call cb_idx.fnName (PL.Iris.EctxItem.valExprs cb_idx.arg_pls))
        e_unwind) @ st; E {{ Φ }} := by
  iintro #Hall Hth Hpre Hcont
  rw [← show (PL.Iris.EctxItem.onUnwind e_unwind).fillItem
      (PL.Iris.Expr.call cb_idx.fnName (PL.Iris.EctxItem.valExprs cb_idx.arg_pls)) =
      PL.Iris.Expr.onUnwind
        (PL.Iris.Expr.call cb_idx.fnName (PL.Iris.EctxItem.valExprs cb_idx.arg_pls))
        e_unwind from rfl]
  iapply (PL.Iris.wp_bind_fillItem (.onUnwind e_unwind)
    (PL.Iris.Expr.call cb_idx.fnName (PL.Iris.EctxItem.valExprs cb_idx.arg_pls)))
  dsimp only [PL.Iris.EctxItem.fillItem]
  ihave Hcb := extern_callback_step hsub cb_idx $$ Hall Hth Hpre
  iapply _root_.Iris.wp_wand $$ Hcb
  iintro %w ⟨Hth, Hpost⟩
  iapply Hcont $$ Hth Hpost

end ExternAndSpecEHelpers

/-! ## 4. Shared `ContSpec` & `MagicSpecs.ofDomainsFix` Domain-Dispatch Helpers -/

section SpecEContHelpers

variable {hlc : _root_.Iris.HasLC} {GF : _root_.Iris.BundledGFunctors} [_root_.Iris.InvGS_gen hlc GF]

/-- Per-call `MagicSpecs` record for a single `i : E.I`, avoiding repeated pattern-matching
    across `ne`/`wand_fupd`/`fupd_absorb`/`mask_mono`. -/
structure ContSpec (GF : BundledGFunctors) [InvGS_gen hlc GF]
    (E : LeanDev.ITree.Effect.{0}) (i : E.I) where
  run : CoPset → (E.O i → IProp GF) → IProp GF
  ne : ∀ M n {Ψ₁ Ψ₂}, (∀ o, Ψ₁ o ≡{n}≡ Ψ₂ o) → run M Ψ₁ ≡{n}≡ run M Ψ₂
  wand_fupd : ∀ M Ψ₁ Ψ₂, ⊢ (∀ o, Ψ₁ o ={M}=∗ Ψ₂ o) -∗ run M Ψ₁ ={M}=∗ run M Ψ₂
  fupd_absorb : ∀ M Ψ, iprop(|={M}=> run M Ψ) ⊢ run M Ψ
  mask_mono : ∀ {M₁ M₂}, M₁ ⊆ M₂ → ∀ Ψ, run M₁ Ψ ⊢ run M₂ Ψ

/-- Empty failing `ContSpec` (`|={M}=> False`). -/
def contSpecEmpty {E : LeanDev.ITree.Effect.{0}} (i : E.I) : ContSpec GF E i where
  run M _ := iprop(|={M}=> False)
  ne _ _ _ := fun _ => .rfl
  wand_fupd _ _ _ :=
    BI.wand_intro (BI.sep_elim_right.trans (BI.wand_intro (BI.sep_elim_right.trans fupd_intro)))
  fupd_absorb M _ := by rw [fupd_idem_eq]
  mask_mono hsub _ := fupd_mask_mono hsub

/-- Assemble a `MagicSpecs GF E` from a dependent table of `ContSpec`s. -/
def magicSpecsOfCont {E : LeanDev.ITree.Effect.{0}} (tbl : ∀ i : E.I, ContSpec GF E i) :
    MagicSpecs GF E where
  run i M Ψ := (tbl i).run M Ψ
  ne i M n _ _ h := (tbl i).ne M n h
  wand_fupd i M Ψ₁ Ψ₂ := (tbl i).wand_fupd M Ψ₁ Ψ₂
  fupd_absorb i M Ψ := (tbl i).fupd_absorb M Ψ
  mask_mono i _ _ hsub Ψ := (tbl i).mask_mono hsub Ψ

@[simp] theorem magicSpecsOfCont_run {E : LeanDev.ITree.Effect.{0}}
    (tbl : ∀ i : E.I, ContSpec GF E i) (i : E.I) (M : CoPset) (Ψ : E.O i → IProp GF) :
    (magicSpecsOfCont (GF := GF) tbl).run i M Ψ = (tbl i).run M Ψ := rfl

/-- Guard a `ContSpec` by a decidable predicate `p`. -/
def condContSpec {E : LeanDev.ITree.Effect.{0}} {i : E.I} (p : Prop) [Decidable p]
    (cs : ContSpec GF E i) : ContSpec GF E i where
  run M Ψ := if p then cs.run M Ψ else iprop(|={M}=> False)
  ne M n {Ψ₁ Ψ₂} hΨ := by
    by_cases hp : p
    · simp only [hp, ↓reduceIte]; exact cs.ne M n hΨ
    · simp only [hp, ↓reduceIte]; exact .rfl
  wand_fupd M Ψ₁ Ψ₂ := by
    by_cases hp : p
    · simp only [hp, ↓reduceIte]; exact cs.wand_fupd M Ψ₁ Ψ₂
    · simp only [hp, ↓reduceIte]; exact (contSpecEmpty i).wand_fupd M Ψ₁ Ψ₂
  fupd_absorb M Ψ := by
    by_cases hp : p
    · simp only [hp, ↓reduceIte]; exact cs.fupd_absorb M Ψ
    · simp only [hp, ↓reduceIte]; exact (contSpecEmpty i).fupd_absorb M Ψ
  mask_mono {_ _} hsub Ψ := by
    by_cases hp : p
    · simp only [hp, ↓reduceIte]; exact cs.mask_mono hsub Ψ
    · simp only [hp, ↓reduceIte]; exact (contSpecEmpty i).mask_mono hsub Ψ

/-- Pattern-match on an `Option α` inside a `ContSpec`. -/
def optContSpec {E : LeanDev.ITree.Effect.{0}} {i : E.I} {α : Type _} (o : Option α)
    (cs : α → ContSpec GF E i) : ContSpec GF E i where
  run M Ψ := match o with | some a => (cs a).run M Ψ | none => iprop(|={M}=> False)
  ne M n {Ψ₁ Ψ₂} hΨ := by
    cases o with
    | none => exact .rfl
    | some a => exact (cs a).ne M n hΨ
  wand_fupd M Ψ₁ Ψ₂ := by
    cases o with
    | none => exact (contSpecEmpty i).wand_fupd M Ψ₁ Ψ₂
    | some a => exact (cs a).wand_fupd M Ψ₁ Ψ₂
  fupd_absorb M Ψ := by
    cases o with
    | none => exact (contSpecEmpty i).fupd_absorb M Ψ
    | some a => exact (cs a).fupd_absorb M Ψ
  mask_mono {_ _} hsub Ψ := by
    cases o with
    | none => exact (contSpecEmpty i).mask_mono hsub Ψ
    | some a => exact (cs a).mask_mono hsub Ψ

@[simp] theorem condContSpec_run {E : LeanDev.ITree.Effect.{0}} {i : E.I} (p : Prop) [Decidable p]
    (cs : ContSpec GF E i) (M : CoPset) (Ψ : E.O i → IProp GF) :
    (condContSpec p cs).run M Ψ = if p then cs.run M Ψ else iprop(|={M}=> False) := rfl

@[simp] theorem optContSpec_run {E : LeanDev.ITree.Effect.{0}} {i : E.I} {α : Type _}
    (o : Option α) (cs : α → ContSpec GF E i) (M : CoPset) (Ψ : E.O i → IProp GF) :
    (optContSpec o cs).run M Ψ =
      match o with | some a => (cs a).run M Ψ | none => iprop(|={M}=> False) := rfl

/-- Lift a `HoareMagicSpec GF E i` directly into a `ContSpec GF E i`. -/
def hoareToContSpec {E : LeanDev.ITree.Effect.{0}} {i : E.I} (s : HoareMagicSpec GF E i) :
    ContSpec GF E i where
  run M Ψ := iprop(|={M}=> ∃ idx : s.Idx, s.Pre idx ∗ (∀ o, s.Post idx o ={M}=∗ Ψ o))
  ne _ _ _ _ hΨ :=
    BIFUpdate.ne.ne (BI.exists_ne fun _ => BI.sep_ne.ne .rfl
      (BI.forall_ne fun o => BI.wand_ne.ne .rfl (BIFUpdate.ne.ne (hΨ o))))
  wand_fupd M Ψ₁ Ψ₂ := by
    iintro Hw H
    imod H
    icases H with ⟨%idx, HPre, HPost⟩
    imodintro
    imodintro
    iexists idx
    isplitl [HPre]
    · iexact HPre
    · iintro %o HPo
      ihave Ho := HPost $$ %o HPo
      imod Ho
      iapply Hw $$ Ho
  fupd_absorb _ _ := by rw [fupd_idem_eq]
  mask_mono hsub _ :=
    (fupd_mask_mono hsub).trans (fupd_mono (BI.exists_mono fun _ =>
      BI.sep_mono_right (BI.forall_mono fun _ => BI.wand_mono_right (fupd_mask_mono hsub))))

@[simp] theorem hoareToContSpec_run {E : LeanDev.ITree.Effect.{0}} {i : E.I}
    (s : HoareMagicSpec GF E i) (M : CoPset) (Ψ : E.O i → IProp GF) :
    (hoareToContSpec (GF := GF) s).run M Ψ =
      iprop(|={M}=> ∃ idx : s.Idx, s.Pre idx ∗ (∀ o, s.Post idx o ={M}=∗ Ψ o)) := rfl

theorem magicSpecs_or_elim_left {E : LeanDev.ITree.Effect.{0}}
    (ms₁ ms₂ : MagicSpecs GF E) (i : E.I) (M : CoPset) (Ψ : E.O i → IProp GF)
    (hempty : ms₂.run i M Ψ ⊢ iprop(|={M}=> False)) :
    (MagicSpecs.or ms₁ ms₂).run i M Ψ ⊢ ms₁.run i M Ψ := by
  simp only [MagicSpecs.or_run]
  iintro H
  iapply ms₁.fupd_absorb
  imod H with (H1 | H2)
  · imodintro; iexact H1
  · ihave H2' : (|={M}=> False) $$ [H2]
    · iapply hempty $$ H2
    imod H2' with Hf
    iexfalso; iexact Hf

theorem magicSpecs_or_elim_right {E : LeanDev.ITree.Effect.{0}}
    (ms₁ ms₂ : MagicSpecs GF E) (i : E.I) (M : CoPset) (Ψ : E.O i → IProp GF)
    (hempty : ms₁.run i M Ψ ⊢ iprop(|={M}=> False)) :
    (MagicSpecs.or ms₁ ms₂).run i M Ψ ⊢ ms₂.run i M Ψ := by
  simp only [MagicSpecs.or_run]
  iintro H
  iapply ms₂.fupd_absorb
  imod H with (H1 | H2)
  · ihave H1' : (|={M}=> False) $$ [H1]
    · iapply hempty $$ H1
    imod H1' with Hf
    iexfalso; iexact Hf
  · imodintro; iexact H2

/-- Extract a base domain's `MagicSpecs` from `MagicSpecs.ofDomainsFix base extra γt`
    when `extra` is empty on `c.domain`. -/
theorem ofDomainsFix_base_only
    (base : LLBC.ThreadId → String → MagicSpecs GF SpecE)
    (extra : ThreadMagicSpecs GF SpecE → LLBC.ThreadId → String → MagicSpecs GF SpecE)
    [_root_.Iris.OFE.Contractive extra] (γt : LLBC.ThreadId)
    (c : SpecCall) (M : CoPset) (Ψ : c.ret.TypeOf → IProp GF)
    (hempty : (extra (MagicSpecs.ofDomainsFix base extra) γt c.domain).run c M Ψ ⊢ iprop(|={M}=> False)) :
    (MagicSpecs.ofDomainsFix base extra γt).run c M Ψ ⊢ (base γt c.domain).run c M Ψ := by
  rw [MagicSpecs.ofDomainsFix_unfold, MagicSpecs.ofDomains_run]
  exact magicSpecs_or_elim_left (base γt c.domain) (extra (MagicSpecs.ofDomainsFix base extra) γt c.domain)
    c M Ψ hempty

/-- Extract an extra domain's `MagicSpecs` from `MagicSpecs.ofDomainsFix base extra γt`
    when `base` is empty on `c.domain`. -/
theorem ofDomainsFix_extra_only
    (base : LLBC.ThreadId → String → MagicSpecs GF SpecE)
    (extra : ThreadMagicSpecs GF SpecE → LLBC.ThreadId → String → MagicSpecs GF SpecE)
    [_root_.Iris.OFE.Contractive extra] (γt : LLBC.ThreadId)
    (c : SpecCall) (M : CoPset) (Ψ : c.ret.TypeOf → IProp GF)
    (hempty : (base γt c.domain).run c M Ψ ⊢ iprop(|={M}=> False)) :
    (MagicSpecs.ofDomainsFix base extra γt).run c M Ψ ⊢
      (extra (MagicSpecs.ofDomainsFix base extra) γt c.domain).run c M Ψ := by
  rw [MagicSpecs.ofDomainsFix_unfold, MagicSpecs.ofDomains_run]
  exact magicSpecs_or_elim_right (base γt c.domain) (extra (MagicSpecs.ofDomainsFix base extra) γt c.domain)
    c M Ψ hempty

end SpecEContHelpers

/-! ## 5. Centralized `toSymbolicTy`, `hasMutSignature`, & `SymEvalStmtITree` Simp Pack -/

section SymbolicTyAndSymEvalHelpers

@[simp] theorem toSymbolicTy_hasBorrows_eq (τ : LLBC.Ty) :
    (LLBCSharp.toSymbolicTy τ).hasBorrows = τ.hasBorrows := by
  induction τ <;> simp [LLBCSharp.toSymbolicTy, LLBCSharp.Ty.hasBorrows, LLBC.Ty.hasBorrows, *]

@[simp] theorem toSymbolicTy_hasBorrows_adt (s : LLBC.AdtSpec) :
    (LLBCSharp.toSymbolicTy (.adt s)).hasBorrows = s.hasBorrows := rfl

@[simp] theorem toSymbolicTy_hasMutBorrowsIn_adt (R : List LLBCSharp.RegionVar) (s : LLBC.AdtSpec) :
    (LLBCSharp.toSymbolicTy (.adt s)).hasMutBorrowsIn R = s.hasMutBorrowsIn R := rfl

@[simp] theorem toSymbolicTy_hasMutBorrows_adt (s : LLBC.AdtSpec) :
    (LLBCSharp.toSymbolicTy (.adt s)).hasMutBorrows = s.hasMutBorrowsIn s.allRegions := rfl

@[simp] theorem toSymbolicTy_hasNonStaticMutBorrows_adt (s : LLBC.AdtSpec) :
    (LLBCSharp.toSymbolicTy (.adt s)).hasNonStaticMutBorrows =
      s.hasMutBorrowsIn (s.allRegions.filter (· != LLBCSharp.staticRegion)) := rfl

theorem toSymbolicFunDecl_hasMutSignature_false_of_all (fd : LLBC.FunDecl)
    (hp : ∀ p ∈ fd.params, (LLBCSharp.toSymbolicTy p.2).hasNonStaticMutBorrows = Bool.false)
    (hr : (LLBCSharp.toSymbolicTy fd.retTy).hasNonStaticMutBorrows = Bool.false) :
    (LLBCSharp.toSymbolicFunDecl fd).hasNonStaticMutSignature = Bool.false := by
  rw [LLBCSharp.FunDecl.hasNonStaticMutSignature_eq_false_iff]
  refine ⟨rfl, ?_, hr⟩
  rw [List.any_eq_false]
  intro q hq
  simp only [LLBCSharp.toSymbolicFunDecl, List.mem_map] at hq
  rcases hq with ⟨p, hp_mem, rfl⟩
  simp [LLBCSharp.toSymbolicVarTy, hp p hp_mem]

alias toSymbolicFunDecl_hasNonStaticMutSignature_false_of_all :=
  toSymbolicFunDecl_hasMutSignature_false_of_all

theorem toSymbolicStub_hasMutSignature_false_of_all (sig : LLBC.FunSig)
    (he : sig.emitBack = Bool.false)
    (hp : ∀ p ∈ sig.params, (LLBCSharp.toSymbolicTy p.2).hasNonStaticMutBorrows = Bool.false)
    (hr : (LLBCSharp.toSymbolicTy sig.retTy).hasNonStaticMutBorrows = Bool.false) :
    sig.toSymbolicStub.hasNonStaticMutSignature = Bool.false := by
  rw [LLBCSharp.FunDecl.hasNonStaticMutSignature_eq_false_iff]
  refine ⟨he, ?_, hr⟩
  rw [List.any_eq_false]
  intro q hq
  simp only [LLBC.FunSig.toSymbolicStub, List.mem_map] at hq
  rcases hq with ⟨p, hp_mem, rfl⟩
  simp [hp p hp_mem]

alias toSymbolicStub_hasNonStaticMutSignature_false_of_all :=
  toSymbolicStub_hasMutSignature_false_of_all

mutual

theorem symEvalStmtITree_congr_noCalls {E : LeanDev.ITree.Effect} {prog₀ prog₁ : LLBCSharp.Prog}
    {fnEnv₀ fnEnv₁ : LLBCSharp.FnEnv E} {Ω : LLBCSharp.State} {s : LLBCSharp.Stmt}
    {S : List (LLBCSharp.Outcome × LLBCSharp.State)} {R : Type}
    {K : List (LLBCSharp.ContITree E R)} {k : LLBCSharp.ContITree E R}
    (hno : ∀ fn, s.callsFun? fn = Bool.false)
    (heval : LLBCSharp.SymEvalStmtITree prog₀ fnEnv₀ Ω s S K k) :
    LLBCSharp.SymEvalStmtITree prog₁ fnEnv₁ Ω s S K k :=
  match heval with
  | .reorg hreorg heval' => .reorg hreorg (symEvalStmtITree_congr_noCalls hno heval')
  | .skip Ω k => .skip Ω k
  | .seq heval₀ hcont =>
    .seq
      (symEvalStmtITree_congr_noCalls (fun fn => by
        have h := hno fn; simp only [LLBCSharp.Stmt.callsFun?, Bool.or_eq_false_iff] at h; exact h.1) heval₀)
      (symEvalContITree_congr_noCalls (fun fn => by
        have h := hno fn; simp only [LLBCSharp.Stmt.callsFun?, Bool.or_eq_false_iff] at h; exact h.2) hcont)
  | .ifTrue hcond heval' htys =>
    .ifTrue hcond (symEvalStmtITree_congr_noCalls (fun fn => by
      have h := hno fn; simp only [LLBCSharp.Stmt.callsFun?, Bool.or_eq_false_iff] at h; exact h.1) heval') htys
  | .ifFalse hcond heval' htys =>
    .ifFalse hcond (symEvalStmtITree_congr_noCalls (fun fn => by
      have h := hno fn; simp only [LLBCSharp.Stmt.callsFun?, Bool.or_eq_false_iff] at h; exact h.2) heval') htys
  | .ifSymbolic hcond hsym heval₀ heval₁ htys =>
    .ifSymbolic hcond hsym
      (symEvalStmtITree_congr_noCalls (fun fn => by
        have h := hno fn; simp only [LLBCSharp.Stmt.callsFun?, Bool.or_eq_false_iff] at h; exact h.1) heval₀)
      (symEvalStmtITree_congr_noCalls (fun fn => by
        have h := hno fn; simp only [LLBCSharp.Stmt.callsFun?, Bool.or_eq_false_iff] at h; exact h.2) heval₁) htys
  | .matchSum hread hbranch heval' =>
    .matchSum hread hbranch (symEvalStmtITree_congr_noCalls (fun fn => by
      have h := hno fn
      rcases hbranch with ⟨_, _, _, rfl⟩ | ⟨_, _, _, rfl⟩ <;>
        simp only [LLBCSharp.Stmt.callsFun?, Bool.or_eq_false_iff] at h
      · exact h.1
      · exact h.2) heval')
  | .matchSymbolic hread hsym hfresh₀ hfresh₁ heval₀ heval₁ =>
    .matchSymbolic hread hsym hfresh₀ hfresh₁
      (symEvalStmtITree_congr_noCalls (fun fn => by
        have h := hno fn; simp only [LLBCSharp.Stmt.callsFun?, Bool.or_eq_false_iff] at h; exact h.1) heval₀)
      (symEvalStmtITree_congr_noCalls (fun fn => by
        have h := hno fn; simp only [LLBCSharp.Stmt.callsFun?, Bool.or_eq_false_iff] at h; exact h.2) heval₁)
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
      (symEvalStmtITree_congr_noCalls (fun fn => by simpa [LLBCSharp.Stmt.callsFun?] using hno fn) hbody)
      (symEvalLoopContITree_congr_noCalls (fun fn => by simpa [LLBCSharp.Stmt.callsFun?] using hno fn) hcont)
  | .callSymbolic (fnName := fnName) .. => by
    have h := hno fnName
    simp [LLBCSharp.Stmt.callsFun?] at h
  | .callSymbolicDag (fnName := fnName) .. => by
    have h := hno fnName
    simp [LLBCSharp.Stmt.callsFun?] at h
  | .callSymbolicWithPanic (fnName := fnName) .. => by
    have h := hno fnName
    simp [LLBCSharp.Stmt.callsFun?] at h
  | .callSymbolicDagWithPanic (fnName := fnName) .. => by
    have h := hno fnName
    simp [LLBCSharp.Stmt.callsFun?] at h
  | .expandSymSum hlook hfresh₀ hfresh₁ hupd₀ hupd₁ huniq heval₀ heval₁ habsShr =>
    .expandSymSum hlook hfresh₀ hfresh₁ hupd₀ hupd₁ huniq
      (symEvalStmtITree_congr_noCalls hno heval₀)
      (symEvalStmtITree_congr_noCalls hno heval₁) habsShr
  | .join heval' hlen₀ hlen hjoin hback =>
    .join (symEvalStmtITree_congr_noCalls hno heval') hlen₀ hlen hjoin hback
  | .loopFixpoint hinit hbody hlen hinv hexit hcont =>
    .loopFixpoint hinit
      (symEvalStmtITree_congr_noCalls (fun fn => by simpa [LLBCSharp.Stmt.callsFun?] using hno fn) hbody)
      hlen hinv hexit
      (symEvalLoopContITree_congr_noCalls (fun fn => by simpa [LLBCSharp.Stmt.callsFun?] using hno fn) hcont)
  | .postReorg heval' hlen₀ hlen hreorg hback =>
    .postReorg (symEvalStmtITree_congr_noCalls hno heval') hlen₀ hlen hreorg hback
  | .congr heval' heq => .congr (symEvalStmtITree_congr_noCalls hno heval') heq
termination_by structural heval

theorem symEvalContITree_congr_noCalls {E : LeanDev.ITree.Effect} {prog₀ prog₁ : LLBCSharp.Prog}
    {fnEnv₀ fnEnv₁ : LLBCSharp.FnEnv E} {S₀ S : List (LLBCSharp.Outcome × LLBCSharp.State)}
    {s₁ : LLBCSharp.Stmt} {R : Type} {K K₀ : List (LLBCSharp.ContITree E R)}
    (hno : ∀ fn, s₁.callsFun? fn = Bool.false)
    (hcont : LLBCSharp.SymEvalContITree prog₀ fnEnv₀ S₀ s₁ S K K₀) :
    LLBCSharp.SymEvalContITree prog₁ fnEnv₁ S₀ s₁ S K K₀ :=
  match hcont with
  | .nil s₁ => .nil s₁
  | .consUnit heval₁ hrest =>
    .consUnit (symEvalStmtITree_congr_noCalls hno heval₁) (symEvalContITree_congr_noCalls hno hrest)
  | .consNonUnit hr hrest => .consNonUnit hr (symEvalContITree_congr_noCalls hno hrest)
termination_by structural hcont

theorem symEvalLoopContITree_congr_noCalls {E : LeanDev.ITree.Effect} {prog₀ prog₁ : LLBCSharp.Prog}
    {fnEnv₀ fnEnv₁ : LLBCSharp.FnEnv E} {S_exit S : List (LLBCSharp.Outcome × LLBCSharp.State)}
    {s : LLBCSharp.Stmt} {R : Type} {K K_exit : List (LLBCSharp.ContITree E R)}
    (hno : ∀ fn, s.callsFun? fn = Bool.false)
    (hcont : LLBCSharp.SymEvalLoopContITree prog₀ fnEnv₀ S_exit s S K K_exit) :
    LLBCSharp.SymEvalLoopContITree prog₁ fnEnv₁ S_exit s S K K_exit :=
  match hcont with
  | .nil s => .nil s
  | .consBreakInner hrest => .consBreakInner (symEvalLoopContITree_congr_noCalls hno hrest)
  | .consBreakOuter hrest => .consBreakOuter (symEvalLoopContITree_congr_noCalls hno hrest)
  | .consContinueInner hloop hrest =>
    .consContinueInner
      (symEvalStmtITree_congr_noCalls (fun fn => by simpa [LLBCSharp.Stmt.callsFun?] using hno fn) hloop)
      (symEvalLoopContITree_congr_noCalls hno hrest)
  | .consContinueOuter hrest => .consContinueOuter (symEvalLoopContITree_congr_noCalls hno hrest)
  | .consPanic hrest => .consPanic (symEvalLoopContITree_congr_noCalls hno hrest)
  | .consReturn hrest => .consReturn (symEvalLoopContITree_congr_noCalls hno hrest)
termination_by structural hcont

end

theorem borrowChecksSem_congr_prog_noCalls {E : LeanDev.ITree.Effect} {prog₀ prog₁ : LLBCSharp.Prog}
    {fnEnv₀ fnEnv₁ : LLBCSharp.FnEnv E} {fd : LLBCSharp.FunDecl} {fnSem : LLBCSharp.FnSem E}
    (hno : fd.body.calledFuns = [])
    (_hnosh : fd.params.any (fun (_, τ) => τ.hasShrBorrows) = Bool.false)
    (h : LLBCSharp.BorrowChecksSem prog₀ fnEnv₀ fd fnSem) :
    LLBCSharp.BorrowChecksSem prog₁ fnEnv₁ fd fnSem := by
  have hnc : ∀ fn, fd.body.callsFun? fn = Bool.false := by
    intro fn
    cases hc : fd.body.callsFun? fn
    · rfl
    · have hm := LLBCSharp.Stmt.callsFun?_mem_calledFuns _ fn hc
      rw [hno] at hm; cases hm
  rcases h with ⟨absIds, A_ext, paramVals, Ω₀, S, K, e_body, hinit, heval, hrest⟩
  exact ⟨absIds, A_ext, paramVals, Ω₀, S, K, e_body, hinit,
    symEvalStmtITree_congr_noCalls hnc heval, hrest⟩

end SymbolicTyAndSymEvalHelpers

/-! ## 4. Compact `PL` Heap, `List.replicate`, & `ownBlocks` Helpers -/

section PLHeapHelpers

variable {hlc : HasLC} {GF : BundledGFunctors} [PL.Iris.PLGS hlc GF]

@[simp] theorem pl_addr_shift_zero (a : PL.Addr) : a.shift 0 = a :=
  PL.Addr.shift_zero a

theorem pl_addr_shift_shift (a : PL.Addr) (k₁ k₂ : Nat) :
    (a.shift k₁).shift k₂ = a.shift (k₁ + k₂) :=
  PL.Addr.shift_shift a k₁ k₂

theorem ownSlice_singleton_iff (a : PL.Addr) (dq : _root_.Iris.DFrac) (c : PL.Cell) :
    (a ↦slice{dq} [c]) ⊣⊢@{IProp GF} (a ↦cell{dq} c) :=
  PL.Iris.pointsToSlice_singleton a dq c

theorem list_replicate_one_add {α : Type _} (sz : Nat) (x : α) :
    List.replicate (1 + sz) x = x :: List.replicate sz x := by
  rw [Nat.add_comm]; rfl

theorem list_replicate_succ_cons {α : Type _} (sz : Nat) (x : α) :
    List.replicate (sz + 1) x = x :: List.replicate sz x := rfl

theorem ownBlocks_singleton (b : PL.BlockId) (vs : PL.PLVal) :
    PL.Iris.ownBlocks [(b, vs)] ⊣⊢@{IProp GF} (b ↦sz vs.length) ∗ (⟨b, 0⟩ ↦slice vs) := by
  rw [PL.Iris.ownBlocks_cons, PL.Iris.ownBlocks_nil]
  refine ⟨?_, ?_⟩
  · iintro ⟨Hsz, Hsl, _⟩; iframe Hsz Hsl
  · iintro ⟨Hsz, Hsl⟩; iframe Hsz Hsl

theorem ownBlocks_pair (b₁ b₂ : PL.BlockId) (vs₁ vs₂ : PL.PLVal) :
    PL.Iris.ownBlocks [(b₁, vs₁), (b₂, vs₂)] ⊣⊢@{IProp GF}
      (b₁ ↦sz vs₁.length) ∗ (⟨b₁, 0⟩ ↦slice vs₁) ∗
      (b₂ ↦sz vs₂.length) ∗ (⟨b₂, 0⟩ ↦slice vs₂) := by
  rw [PL.Iris.ownBlocks_cons, PL.Iris.ownBlocks_cons, PL.Iris.ownBlocks_nil]
  refine ⟨?_, ?_⟩
  · iintro ⟨Hsz1, Hsl1, Hsz2, Hsl2, _⟩; iframe Hsz1 Hsl1 Hsz2 Hsl2
  · iintro ⟨Hsz1, Hsl1, Hsz2, Hsl2⟩; iframe Hsz1 Hsl1 Hsz2 Hsl2

theorem later_strip {P : IProp GF} : P ⊢ ▷ P :=
  _root_.Iris.BI.later_intro

theorem later_wand_mono {P Q : IProp GF} : (P -∗ Q) ⊢ ▷ P -∗ ▷ Q := by
  iintro Hw HP !>
  iapply Hw $$ HP

@[simp] theorem pl_val_int_eq (n : Int) : PL.PLVal.int n = [.lit (.int n)] := rfl

@[simp] theorem evalBinOp_add_int (n₀ n₁ : Int) :
    PL.Iris.evalBinOp .add n₀ n₁ = [.lit (.int (n₀ + n₁))] := rfl

@[simp] theorem evalBinOp_sub_int (n₀ n₁ : Int) :
    PL.Iris.evalBinOp .sub n₀ n₁ = [.lit (.int (n₀ - n₁))] := rfl

@[simp] theorem evalBinOp_mul_int (n₀ n₁ : Int) :
    PL.Iris.evalBinOp .mul n₀ n₁ = [.lit (.int (n₀ * n₁))] := rfl

@[simp] theorem evalBinOp_le_int (n₀ n₁ : Int) :
    PL.Iris.evalBinOp .le n₀ n₁ = [.lit (.int (if n₀ ≤ n₁ then 1 else 0))] := rfl

@[simp] theorem evalBinOp_eq_int (n₀ n₁ : Int) :
    PL.Iris.evalBinOp .eq n₀ n₁ = [.lit (.int (if n₀ = n₁ then 1 else 0))] := rfl

theorem wp_callWrap_bind {s : Stuckness} {E : CoPset} {Φ : PL.Iris.RtVal → IProp GF}
    {lbs : List PL.BlockId} {retBlock : PL.BlockId} {retSz : Nat} {e : PL.Iris.Expr} :
    WP e @ s; E {{ w,
      WP (PL.Iris.Expr.callWrap lbs retBlock retSz (.val w)) @ s; E {{ Φ }} }} ⊢
      WP (PL.Iris.Expr.callWrap lbs retBlock retSz e) @ s; E {{ Φ }} :=
  PL.Iris.wp_bind_fillItem (.callWrap lbs retBlock retSz) e

theorem wp_onUnwind_bind {s : Stuckness} {E : CoPset} {Φ : PL.Iris.RtVal → IProp GF}
    {e e_unwind : PL.Iris.Expr} :
    WP e @ s; E {{ w,
      WP (PL.Iris.Expr.onUnwind (.val w) e_unwind) @ s; E {{ Φ }} }} ⊢
      WP (PL.Iris.Expr.onUnwind e e_unwind) @ s; E {{ Φ }} :=
  PL.Iris.wp_bind_fillItem (.onUnwind e_unwind) e

theorem ownBlocks_nil_iff :
    (PL.Iris.ownBlocks [] : IProp GF) ⊣⊢ iprop(True) := by
  rw [PL.Iris.ownBlocks_nil]
  exact .rfl

theorem ownBlocks_append_iff (bvs₁ bvs₂ : List (PL.BlockId × PL.PLVal)) :
    (PL.Iris.ownBlocks (bvs₁ ++ bvs₂) : IProp GF) ⊣⊢ PL.Iris.ownBlocks bvs₁ ∗ PL.Iris.ownBlocks bvs₂ :=
  PL.Iris.ownBlocks_append bvs₁ bvs₂

end PLHeapHelpers

section LLBCPLHelpers

variable {hlc : HasLC} {GF : BundledGFunctors} [LLBC.Iris.LLBCGS hlc GF]

theorem lwp_callWrap_bind
    {γt : LLBC.ThreadId} {s : Stuckness} {E : CoPset} {Φ : PL.Iris.RtVal → IProp GF}
    {lbs : List PL.BlockId} {retBlock : PL.BlockId} {retSz : Nat} {e : PL.Iris.Expr} :
    (LLBC.Iris.LLBCThread γt -∗
      WP e @ s; E {{ w,
        WP (PL.Iris.Expr.callWrap lbs retBlock retSz (.val w)) @ s; E
          {{ v, LLBC.Iris.LLBCThread γt ∗ Φ v }} }}) ⊢
    LLBC.Iris.LWP γt (PL.Iris.Expr.callWrap lbs retBlock retSz e) s E Φ :=
  extern_sound_start

theorem lwp_callWrap_ret
    {γt : LLBC.ThreadId} {s : Stuckness} {E : CoPset} {Φ : PL.Iris.RtVal → IProp GF}
    (bvs : List (PL.BlockId × PL.PLVal)) {localBlocks : List PL.BlockId}
    {retBlock : PL.BlockId} {retSz : Nat} {v_ret : PL.PLVal}
    (hlocals : bvs.map Prod.fst = localBlocks)
    (hlen : v_ret.length = retSz) :
    PL.Iris.ownBlocks bvs -∗
    (retBlock ↦sz retSz) -∗
    (⟨retBlock, 0⟩ ↦slice v_ret) -∗
    ▷ Φ (.val v_ret) -∗
    LLBC.Iris.LWP γt (PL.Iris.Expr.callWrap localBlocks retBlock retSz (.val (.eff .ret))) s E Φ := by
  unfold LLBC.Iris.LWP
  iintro Hbvs Hret_sz Hret_sl HΦ Hth
  iapply (PL.Iris.wp_callWrap_ret bvs hlocals hlen) $$ Hbvs Hret_sz Hret_sl
  iintro !>
  iframe Hth HΦ

theorem lwp_callWrap_panic
    {γt : LLBC.ThreadId} {s : Stuckness} {E : CoPset} {Φ : PL.Iris.RtVal → IProp GF}
    {localBlocks : List PL.BlockId} {retBlock : PL.BlockId} {retSz : Nat} :
    ▷ Φ (.eff .panic) ⊢
      LLBC.Iris.LWP γt (PL.Iris.Expr.callWrap localBlocks retBlock retSz (.val (.eff .panic))) s E Φ :=
  LLBC.Iris.lwp_callWrap_panic

theorem lwp_callWrap_abort
    {γt : LLBC.ThreadId} {s : Stuckness} {E : CoPset} {Φ : PL.Iris.RtVal → IProp GF}
    {localBlocks : List PL.BlockId} {retBlock : PL.BlockId} {retSz : Nat} :
    ▷ Φ (.eff .abort) ⊢
      LLBC.Iris.LWP γt (PL.Iris.Expr.callWrap localBlocks retBlock retSz (.val (.eff .abort))) s E Φ :=
  LLBC.Iris.lwp_callWrap_abort

end LLBCPLHelpers

/-! ## 7. Centralized `LLBC.Ty` / `toSymbolicTy` / `DataVal` Codec Helpers -/

section LLBCCodecHelpers

theorem toLLBCTy_toSymbolicTy :
    ∀ (τ : LLBC.Ty), LLBCSharp.IrisWP.toLLBCTy (LLBCSharp.toSymbolicTy τ) = τ
  | .bool => rfl
  | .int => rfl
  | .unit => rfl
  | .pair τ₀ τ₁ => by
      simp only [LLBCSharp.toSymbolicTy, LLBCSharp.IrisWP.toLLBCTy, toLLBCTy_toSymbolicTy τ₀,
        toLLBCTy_toSymbolicTy τ₁]
  | .sum τ₀ τ₁ => by
      simp only [LLBCSharp.toSymbolicTy, LLBCSharp.IrisWP.toLLBCTy, toLLBCTy_toSymbolicTy τ₀,
        toLLBCTy_toSymbolicTy τ₁]
  | .ref _ τ => by
      simp only [LLBCSharp.toSymbolicTy, LLBCSharp.IrisWP.toLLBCTy, toLLBCTy_toSymbolicTy τ]
  | .refMut _ τ => by
      simp only [LLBCSharp.toSymbolicTy, LLBCSharp.IrisWP.toLLBCTy, toLLBCTy_toSymbolicTy τ]
  | .rawPtr τ => by
      simp only [LLBCSharp.toSymbolicTy, LLBCSharp.IrisWP.toLLBCTy, toLLBCTy_toSymbolicTy τ]
  | .unsafeCell τ => by
      simp only [LLBCSharp.toSymbolicTy, LLBCSharp.IrisWP.toLLBCTy, toLLBCTy_toSymbolicTy τ]
  | .adt _ => rfl

theorem hasBorrows_toSymbolicTy (τ : LLBC.Ty) :
    (LLBCSharp.toSymbolicTy τ).hasBorrows = τ.hasBorrows :=
  toSymbolicTy_hasBorrows_eq τ

theorem sizeof_toSymbolicTy :
    ∀ (τ : LLBC.Ty), (LLBCSharp.toSymbolicTy τ).sizeof = τ.sizeof
  | .bool => rfl
  | .int => rfl
  | .unit => rfl
  | .pair τ₀ τ₁ => by
      simp only [LLBCSharp.toSymbolicTy, LLBCSharp.Ty.sizeof, LLBC.Ty.sizeof,
        sizeof_toSymbolicTy τ₀, sizeof_toSymbolicTy τ₁]
  | .sum τ₀ τ₁ => by
      simp only [LLBCSharp.toSymbolicTy, LLBCSharp.Ty.sizeof, LLBC.Ty.sizeof,
        sizeof_toSymbolicTy τ₀, sizeof_toSymbolicTy τ₁]
  | .ref _ _ => rfl
  | .refMut _ _ => rfl
  | .rawPtr _ => rfl
  | .unsafeCell τ => by
      simp only [LLBCSharp.toSymbolicTy, LLBCSharp.Ty.sizeof, LLBC.Ty.sizeof,
        sizeof_toSymbolicTy τ]
  | .adt _ => rfl

theorem isSync_toSymbolicTy :
    ∀ (τ : LLBC.Ty), (LLBCSharp.toSymbolicTy τ).isSync = τ.isSync
  | .bool => rfl
  | .int => rfl
  | .unit => rfl
  | .rawPtr _ => rfl
  | .unsafeCell _ => rfl
  | .adt _ => rfl
  | .pair τ₀ τ₁ => by
      simp only [LLBCSharp.toSymbolicTy, LLBCSharp.Ty.isSync, LLBC.Ty.isSync,
        isSync_toSymbolicTy τ₀, isSync_toSymbolicTy τ₁]
  | .sum τ₀ τ₁ => by
      simp only [LLBCSharp.toSymbolicTy, LLBCSharp.Ty.isSync, LLBC.Ty.isSync,
        isSync_toSymbolicTy τ₀, isSync_toSymbolicTy τ₁]
  | .ref _ τ => by
      simp only [LLBCSharp.toSymbolicTy, LLBCSharp.Ty.isSync, LLBC.Ty.isSync,
        isSync_toSymbolicTy τ]
  | .refMut _ τ => by
      simp only [LLBCSharp.toSymbolicTy, LLBCSharp.Ty.isSync, LLBC.Ty.isSync,
        isSync_toSymbolicTy τ]

theorem isSend_toSymbolicTy :
    ∀ (τ : LLBC.Ty), (LLBCSharp.toSymbolicTy τ).isSend = τ.isSend
  | .bool => rfl
  | .int => rfl
  | .unit => rfl
  | .rawPtr _ => rfl
  | .unsafeCell τ => by
      simp only [LLBCSharp.toSymbolicTy, LLBCSharp.Ty.isSend, LLBC.Ty.isSend,
        isSend_toSymbolicTy τ]
  | .adt _ => rfl
  | .pair τ₀ τ₁ => by
      simp only [LLBCSharp.toSymbolicTy, LLBCSharp.Ty.isSend, LLBC.Ty.isSend,
        isSend_toSymbolicTy τ₀, isSend_toSymbolicTy τ₁]
  | .sum τ₀ τ₁ => by
      simp only [LLBCSharp.toSymbolicTy, LLBCSharp.Ty.isSend, LLBC.Ty.isSend,
        isSend_toSymbolicTy τ₀, isSend_toSymbolicTy τ₁]
  | .ref _ τ => by
      simp only [LLBCSharp.toSymbolicTy, LLBCSharp.Ty.isSend, LLBC.Ty.isSend,
        isSync_toSymbolicTy τ]
  | .refMut _ τ => by
      simp only [LLBCSharp.toSymbolicTy, LLBCSharp.Ty.isSend, LLBC.Ty.isSend,
        isSend_toSymbolicTy τ]

theorem tyMatchesLLBC_to_ownPlainValTy
    {τ : LLBCSharp.Ty} {v : LLBC.Val} {hv : LLBC.DataVal}
    (hnb : τ.hasBorrows = Bool.false)
    (h : LLBCSharp.IrisWP.TyMatchesLLBC τ v hv) :
    LLBCSharp.IrisWP.OwnPlainValTy τ v hv :=
  LLBCSharp.IrisWP.TyMatchesLLBC.inv_plain hnb h

theorem tyMatchesLLBC_to_ownPlainValTyLLBC
    {τ : LLBC.Ty} {v : LLBC.Val} {hv : LLBC.DataVal}
    (hnb : τ.hasBorrows = Bool.false)
    (htm : LLBCSharp.IrisWP.TyMatchesLLBC (LLBCSharp.toSymbolicTy τ) v hv) :
    LLBC.OwnPlainValTyLLBC τ v hv := by
  have hnb_sym : (LLBCSharp.toSymbolicTy τ).hasBorrows = Bool.false :=
    (hasBorrows_toSymbolicTy τ).trans hnb
  have hown := tyMatchesLLBC_to_ownPlainValTy hnb_sym htm
  have hll := LLBCSharp.IrisWP.OwnPlainValTy.to_llbc.mp hown
  rwa [toLLBCTy_toSymbolicTy τ] at hll

theorem modelValHasTy_exists_raw :
    ∀ {mv : LLBC.ModelVal} {m : LLBC.ModelTy},
      LLBC.ModelValHasTy mv m →
      ∃ r : m.LeanTy, LLBC.toModelVal m r = mv
  | _, _, .unit => ⟨(), rfl⟩
  | _, _, .nat n => ⟨n, rfl⟩
  | _, _, .int n => ⟨n, rfl⟩
  | _, _, .bool b => ⟨b, rfl⟩
  | _, _, .prod h₀ h₁ =>
      let ⟨r₀, hr₀⟩ := modelValHasTy_exists_raw h₀
      let ⟨r₁, hr₁⟩ := modelValHasTy_exists_raw h₁
      ⟨(r₀, r₁), by simp [LLBC.toModelVal, hr₀, hr₁]⟩
  | _, _, .inl h₀ =>
      let ⟨r₀, hr₀⟩ := modelValHasTy_exists_raw h₀
      ⟨.inl r₀, by simp [LLBC.toModelVal, hr₀]⟩
  | _, _, .inr h₁ =>
      let ⟨r₁, hr₁⟩ := modelValHasTy_exists_raw h₁
      ⟨.inr r₁, by simp [LLBC.toModelVal, hr₁]⟩
  | _, _, .listNil => ⟨[], rfl⟩
  | _, _, .listCons hd tl =>
      let ⟨r, hr⟩ := modelValHasTy_exists_raw hd
      let ⟨rs, hrs⟩ := modelValHasTy_exists_raw tl
      ⟨r :: rs, by simpa [LLBC.toModelVal, hr] using hrs⟩

theorem ownPlainValTyLLBC_exists_raw :
    ∀ {τ : LLBC.Ty} {v : LLBC.Val} {hv : LLBC.DataVal},
      LLBC.OwnPlainValTyLLBC τ v hv →
      ∃ r : LLBC.eraseDataTy (LLBC.eraseTyDataLLBC τ),
        LLBC.toDataValD (LLBC.eraseTyDataLLBC τ) r = hv
  | _, _, _, .bool b => ⟨b, rfl⟩
  | _, _, _, .int n => ⟨n, rfl⟩
  | _, _, _, .unit => ⟨(), rfl⟩
  | _, _, _, .rawPtr bi off _ => ⟨⟨bi, off⟩, rfl⟩
  | _, _, _, .unsafeCell (cid := cid) _ => ⟨cid, rfl⟩
  | _, _, _, .adt hmv _ =>
      let ⟨r, hr⟩ := modelValHasTy_exists_raw hmv
      ⟨r, by simp [LLBC.toDataValD, hr]⟩
  | _, _, _, .pair h₀ h₁ =>
      let ⟨r₀, hr₀⟩ := ownPlainValTyLLBC_exists_raw h₀
      let ⟨r₁, hr₁⟩ := ownPlainValTyLLBC_exists_raw h₁
      ⟨(r₀, r₁), by simp [LLBC.toDataValD, hr₀, hr₁]⟩
  | _, _, _, .left h _ =>
      let ⟨r, hr⟩ := ownPlainValTyLLBC_exists_raw h
      ⟨.inl r, by simp [LLBC.toDataValD, hr]⟩
  | _, _, _, .right h _ =>
      let ⟨r, hr⟩ := ownPlainValTyLLBC_exists_raw h
      ⟨.inr r, by simp [LLBC.toDataValD, hr]⟩

end LLBCCodecHelpers

/-! ## 8. Shared `ITree.Iris` Conditional, `BackClosure`, & `Int` `DataVal` Loop Helpers -/

section ITreeLoopHelpers

theorem wpWith_ite_true {hlc : HasLC} {GF : BundledGFunctors} [_root_.Iris.InvGS_gen hlc GF]
    {E : LeanDev.ITree.Effect} {R : Type} {MSpecs : MagicSpecs GF E} {M : CoPset}
    {Φ_panic : IProp GF} {c : Prop} {inst : Decidable c}
    {t e : LeanDev.ITree.ITree (LeanDev.ITree.BaseE ⊕ₑ E) R} {Φ : R → IProp GF}
    (hc : c) :
    wpWith MSpecs M Φ_panic t Φ ⊢ wpWith MSpecs M Φ_panic (@ite _ c inst t e) Φ := by
  cases inst with
  | isTrue _ => exact _root_.Iris.BI.entails_refl
  | isFalse hnc => exact absurd hc hnc

theorem wpWith_ite_false {hlc : HasLC} {GF : BundledGFunctors} [_root_.Iris.InvGS_gen hlc GF]
    {E : LeanDev.ITree.Effect} {R : Type} {MSpecs : MagicSpecs GF E} {M : CoPset}
    {Φ_panic : IProp GF} {c : Prop} {inst : Decidable c}
    {t e : LeanDev.ITree.ITree (LeanDev.ITree.BaseE ⊕ₑ E) R} {Φ : R → IProp GF}
    (hc : ¬ c) :
    wpWith MSpecs M Φ_panic e Φ ⊢ wpWith MSpecs M Φ_panic (@ite _ c inst t e) Φ := by
  cases inst with
  | isTrue hc' => exact absurd hc' hc
  | isFalse _ => exact _root_.Iris.BI.entails_refl

theorem wpWithAbort_ite_true {hlc : HasLC} {GF : BundledGFunctors} [_root_.Iris.InvGS_gen hlc GF]
    {E : LeanDev.ITree.Effect} {R : Type} {MSpecs : MagicSpecs GF E} {M : CoPset}
    {Φ_unwind Φ_abort : IProp GF} {c : Prop} {inst : Decidable c}
    {t e : LeanDev.ITree.ITree (LeanDev.ITree.BaseE ⊕ₑ E) R} {Φ : R → IProp GF}
    (hc : c) :
    wpWithAbort MSpecs M Φ_unwind Φ_abort t Φ ⊢
      wpWithAbort MSpecs M Φ_unwind Φ_abort (@ite _ c inst t e) Φ := by
  cases inst with
  | isTrue _ => exact _root_.Iris.BI.entails_refl
  | isFalse hnc => exact absurd hc hnc

theorem wpWithAbort_ite_false {hlc : HasLC} {GF : BundledGFunctors} [_root_.Iris.InvGS_gen hlc GF]
    {E : LeanDev.ITree.Effect} {R : Type} {MSpecs : MagicSpecs GF E} {M : CoPset}
    {Φ_unwind Φ_abort : IProp GF} {c : Prop} {inst : Decidable c}
    {t e : LeanDev.ITree.ITree (LeanDev.ITree.BaseE ⊕ₑ E) R} {Φ : R → IProp GF}
    (hc : ¬ c) :
    wpWithAbort MSpecs M Φ_unwind Φ_abort e Φ ⊢
      wpWithAbort MSpecs M Φ_unwind Φ_abort (@ite _ c inst t e) Φ := by
  cases inst with
  | isTrue hc' => exact absurd hc' hc
  | isFalse _ => exact _root_.Iris.BI.entails_refl

theorem wpWithFail_ite_true {hlc : HasLC} {GF : BundledGFunctors} [_root_.Iris.InvGS_gen hlc GF]
    {E : LeanDev.ITree.Effect} {R : Type} {MSpecs : MagicSpecs GF E} {M : CoPset}
    {Φ_fail : FailPost GF} {c : Prop} {inst : Decidable c}
    {t e : LeanDev.ITree.ITree (LeanDev.ITree.BaseE ⊕ₑ E) R} {Φ : R → IProp GF}
    (hc : c) :
    wpWithFail MSpecs M Φ_fail t Φ ⊢
      wpWithFail MSpecs M Φ_fail (@ite _ c inst t e) Φ :=
  wpWithAbort_ite_true hc

theorem wpWithFail_ite_false {hlc : HasLC} {GF : BundledGFunctors} [_root_.Iris.InvGS_gen hlc GF]
    {E : LeanDev.ITree.Effect} {R : Type} {MSpecs : MagicSpecs GF E} {M : CoPset}
    {Φ_fail : FailPost GF} {c : Prop} {inst : Decidable c}
    {t e : LeanDev.ITree.ITree (LeanDev.ITree.BaseE ⊕ₑ E) R} {Φ : R → IProp GF}
    (hc : ¬ c) :
    wpWithFail MSpecs M Φ_fail e Φ ⊢
      wpWithFail MSpecs M Φ_fail (@ite _ c inst t e) Φ :=
  wpWithAbort_ite_false hc

theorem exists_ret_bind {E : LeanDev.ITree.Effect} {A B : Type}
    {t : LeanDev.ITree.ITree (LeanDev.ITree.BaseE ⊕ₑ E) A}
    {k : A → LeanDev.ITree.ITree (LeanDev.ITree.BaseE ⊕ₑ E) B}
    (ht : ∃ a, t = LeanDev.ITree.ITree.ret a)
    (hk : ∀ a, ∃ b, k a = LeanDev.ITree.ITree.ret b) :
    ∃ b, LeanDev.ITree.ITree.bind t k = LeanDev.ITree.ITree.ret b := by
  obtain ⟨a, rfl⟩ := ht
  rw [LeanDev.ITree.bind_ret]
  exact hk a

theorem exists_ret_partialApplyChildOut {E : LeanDev.ITree.Effect}
    {prodId consId : LLBCSharp.AbsId} {childOuts : List LLBCSharp.DataVal}
    {origSlots remSlots : List (LLBCSharp.SlotKey × LLBCSharp.DataTy)}
    {remInputs : List LLBCSharp.DataVal}
    {parentBack : LLBCSharp.BackClosure E}
    (h : ∀ ys, ∃ vs, parentBack ys = LeanDev.ITree.ITree.ret vs) :
    ∃ vs, LLBCSharp.BackClosure.partialApplyChildOut prodId consId childOuts origSlots remSlots
        parentBack remInputs = LeanDev.ITree.ITree.ret vs :=
  h _

theorem exists_ret_wrapBackClosure {E : LeanDev.ITree.Effect}
    {inTys outTys : List LLBCSharp.DataTy}
    {b : LLBCSharp.EraseBackClosure E inTys outTys}
    {inVals : List LLBCSharp.DataVal}
    (hb : ∀ x, ∃ y, b x = LeanDev.ITree.ITree.ret y) :
    ∃ vs, LLBCSharp.wrapBackClosure inTys outTys b inVals = LeanDev.ITree.ITree.ret vs := by
  obtain ⟨y, hy⟩ := hb (LLBCSharp.fromDataTupleD inTys inVals)
  refine ⟨LLBCSharp.toDataTupleD outTys y, ?_⟩
  unfold LLBCSharp.wrapBackClosure
  rw [hy]
  exact LeanDev.ITree.bind_ret _ _

theorem exists_ret_wrapBackResolvePendingLoan {E : LeanDev.ITree.Effect}
    {ℓ : LLBC.Loan} {σ_new : LLBCSharp.SymId} {A_old : LLBCSharp.RegionAbs}
    {childTys : LLBCSharp.AbsId → LLBCSharp.AbsId → List LLBCSharp.DataTy}
    {backB : LLBCSharp.BackClosure E} {remVals : List LLBCSharp.DataVal}
    (h : ∀ zs, ∃ vs, backB zs = LeanDev.ITree.ITree.ret vs) :
    ∃ vs, LLBCSharp.wrapBackResolvePendingLoan ℓ σ_new A_old childTys backB remVals =
      LeanDev.ITree.ITree.ret vs :=
  h _

theorem exists_ret_ite_wrapNestedMainBack {E : LeanDev.ITree.Effect}
    {c : Prop} [Decidable c] {srcTys tgtTys : List LLBCSharp.DataTy}
    {b : LLBCSharp.BackClosure E} {inVals : List LLBCSharp.DataVal}
    (hb : ∃ vs, b inVals = LeanDev.ITree.ITree.ret vs) :
    ∃ vs, (if c then b else LLBCSharp.wrapNestedMainBack srcTys tgtTys b) inVals =
      LeanDev.ITree.ITree.ret vs := by
  by_cases hc : c
  · simpa [hc] using hb
  · obtain ⟨vs, hvs⟩ := hb
    exact ⟨LLBCSharp.flattenDataValsToTys srcTys tgtTys vs,
      by simp [hc, LLBCSharp.wrapNestedMainBack, hvs, LeanDev.ITree.bind_ret]⟩

theorem int_eq_of_toDataValD_eq
    {zd : LLBCSharp.eraseDataTy (LLBCSharp.eraseTyData (LLBCSharp.toSymbolicTy .int))}
    {n : Int}
    (h : LLBCSharp.toDataValD (LLBCSharp.eraseTyData (LLBCSharp.toSymbolicTy .int)) zd =
         LLBCSharp.toDataVal (LLBCSharp.toSymbolicTy .int) n) :
    zd = (show LLBCSharp.eraseTy (LLBCSharp.toSymbolicTy .int) from n) := by
  dsimp only [LLBCSharp.toSymbolicTy, LLBCSharp.toDataVal, LLBCSharp.toDataValD,
    LLBCSharp.eraseTyData] at h
  injection h with h1; injection h1

theorem dataValHasTy_toDataVal_int (n : Int) :
    LLBCSharp.DataValHasTy (LLBCSharp.toDataVal (LLBCSharp.toSymbolicTy .int) n)
      (LLBCSharp.eraseTyData (LLBCSharp.toSymbolicTy .int)) := by
  simp [LLBCSharp.toSymbolicTy, LLBCSharp.toDataVal]
  constructor

end ITreeLoopHelpers

/-! ## 9. Canonical `LinkedProg` → `LLBCGS` Helper -/

/-- Canonical `LLBCGS` induced by a `LinkedProg`. Defeq to `LinkedProg.lpGS`. -/
@[reducible] def lpLLBCGS {hlc : HasLC} {GF : BundledGFunctors}
    [base : LLBC.Iris.LLBCBaseGS hlc GF] {Eff : LeanDev.ITree.Effect} (lp : LinkedProg Eff) :
    LLBC.Iris.LLBCGS hlc GF where
  toLLBCBaseGS := base
  adtEnv := lp.adtEnv
  adtEnv_wf := lp.adtEnv_wf

end LeanDev.UnsafeAutomation
