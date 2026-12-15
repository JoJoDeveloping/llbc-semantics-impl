import LeanDev.LLBC.Extern
import LeanDev.LLBCSharp.Extern
import LeanDev.LLBCSharp.IrisWP.Stage1bSound
import LeanDev.PL.Compilation
import LeanDev.LinkedProg
import LeanDev.Translation.InferRemSlots

/-!
# Stage 1b Nested Safe + Unsafe Program Linking & Adequacy (`LeanDev/LinkedProgNested.lean`)

Stage 1b companion to `LeanDev/LinkedProg.lean` and `LeanDev/Adequacy.lean` over
`StmtSoundNested.ProgFnSpecsNested` and `FnSoundNested.funSpecPreBodyNested`:
1. `ExternFunNested`, `LinkedProgNested`, `LinkedProgNested.WellFormed` (including decidable
   `funDeclNestedSigWF` region-closure, `wellShapedNested2Sig`, and `!hasSelfNestedMut`), and
   `ExternFnBodySoundNested`.
2. `BorrowChecksSafeNested` (covering both `BorrowChecksSem` and `BorrowChecksSemNested`),
   `SafeFnBodySoundNestedProp`, `safeFnBodySoundNestedProp_of_stage1b` (with per-body `instBody`
   `pureShr`/`hnoEmit` specialization), plus whole-program Löb fixpoints
   `linkedProgNested_fnSpecs_quant_sound` and `linkedProgNested_fnSpecs_sound`.
3. Closed entry-point transfers (`linkedProgNested_itree_wpWith_to_pl_wp`,
   `linkedProgNested_itree_wpWith_to_pl_wp_plain`) and end-to-end `PL.Iris` `.NotStuck` adequacy
   (`pl_safe_of_linkedProgNested_wp_gen`, `pl_safe_of_linkedProgNested_wp_plain_gen`,
   `pl_adequate_int_of_linkedProgNested_itree_wp`, `pl_adequate_unit_of_linkedProgNested_itree_wp`,
   `pl_adequate_int_of_borrowChecksNested_itree_wp`, and `EmptyE` pure variants).
-/

namespace LeanDev

open _root_.Iris _root_.Iris.Std _root_.Iris.Algebra _root_.Iris.BI
open _root_.Iris.ProofMode

/-! ## 1. `ExternFunNested` & `LinkedProgNested` -/

/-- Specification, `ITree` semantic stub (`fSem : LLBCSharp.FnSem Eff`), and low-level `PL`
    implementation (`plDecl`) of a Stage 1b/2b external (`PL`-verified) function.
    Residual borrow slots are inferred purely from `sig` in `toSymbolicStub`. -/
structure ExternFunNested (Eff : LeanDev.ITree.Effect) where
  sig    : LLBC.FunSig
  plDecl : PL.FunDecl
  fSem   : LLBCSharp.FnSem Eff

/-- Symbolic declaration stub for a Stage 1b/2b `LLBC.FunSig` with signature-inferred
    residual slots. -/
abbrev ExternFunNested.stubOfSig (sig : LLBC.FunSig) : LLBCSharp.FunDecl :=
  { sig.toSymbolicStub with
    remSlotTys := (LLBCSharp.inferRemSlotTysFunSig sig).map (fun (ρ, tys) => (ρ, tys.map LLBCSharp.toSymbolicTy))
    remEdgeSlotTys := (LLBCSharp.inferRemEdgeSlotTysFunSig sig).map (fun (e, tys) => (e, tys.map LLBCSharp.toSymbolicTy)) }

/-- Symbolic declaration stub for a Stage 1b/2b external function with signature-inferred
    residual slots. -/
def ExternFunNested.toSymbolicStub {Eff : LeanDev.ITree.Effect} (ef : ExternFunNested Eff) :
    LLBCSharp.FunDecl :=
  ExternFunNested.stubOfSig ef.sig

@[simp] theorem ExternFunNested.toSymbolicStub_name {Eff : LeanDev.ITree.Effect}
    (ef : ExternFunNested Eff) : ef.toSymbolicStub.name = ef.sig.name := rfl
@[simp] theorem ExternFunNested.toSymbolicStub_regions {Eff : LeanDev.ITree.Effect}
    (ef : ExternFunNested Eff) : ef.toSymbolicStub.regions = ef.sig.regions := rfl
@[simp] theorem ExternFunNested.toSymbolicStub_params {Eff : LeanDev.ITree.Effect}
    (ef : ExternFunNested Eff) :
    ef.toSymbolicStub.params = ef.sig.params.map (fun (x, τ) => (x, LLBCSharp.toSymbolicTy τ)) := rfl
@[simp] theorem ExternFunNested.toSymbolicStub_retTy {Eff : LeanDev.ITree.Effect}
    (ef : ExternFunNested Eff) :
    ef.toSymbolicStub.retTy = LLBCSharp.toSymbolicTy ef.sig.retTy := rfl
@[simp] theorem ExternFunNested.toSymbolicStub_emitBack {Eff : LeanDev.ITree.Effect}
    (ef : ExternFunNested Eff) : ef.toSymbolicStub.emitBack = ef.sig.emitBack := rfl

/-- Build an `ExternFunNested Eff` directly from a Stage 1b nested Lean model
    `fLean : LLBCSharp.FnLeanNested Eff sig.toSymbolicStub` when `sig` has empty inferred
    residual slots (`ExternFunNested.stubOfSig sig = sig.toSymbolicStub`). -/
def ExternFunNested.ofFnLeanNested {Eff : LeanDev.ITree.Effect} (sig : LLBC.FunSig)
    (plDecl : PL.FunDecl) (fLean : LLBCSharp.FnLeanNested Eff sig.toSymbolicStub)
    (_hstub : ExternFunNested.stubOfSig sig = sig.toSymbolicStub := by rfl) :
    ExternFunNested Eff :=
  { sig := sig
    plDecl := plDecl
    fSem := LLBCSharp.wrapFnToSemNested sig.toSymbolicStub fLean }

@[simp] theorem ExternFunNested.ofFnLeanNested_sig {Eff : LeanDev.ITree.Effect} (sig : LLBC.FunSig)
    (plDecl : PL.FunDecl) (fLean : LLBCSharp.FnLeanNested Eff sig.toSymbolicStub)
    (hstub : ExternFunNested.stubOfSig sig = sig.toSymbolicStub) :
    (ExternFunNested.ofFnLeanNested sig plDecl fLean hstub).sig = sig := rfl
@[simp] theorem ExternFunNested.ofFnLeanNested_plDecl {Eff : LeanDev.ITree.Effect} (sig : LLBC.FunSig)
    (plDecl : PL.FunDecl) (fLean : LLBCSharp.FnLeanNested Eff sig.toSymbolicStub)
    (hstub : ExternFunNested.stubOfSig sig = sig.toSymbolicStub) :
    (ExternFunNested.ofFnLeanNested sig plDecl fLean hstub).plDecl = plDecl := rfl
@[simp] theorem ExternFunNested.ofFnLeanNested_fSem {Eff : LeanDev.ITree.Effect} (sig : LLBC.FunSig)
    (plDecl : PL.FunDecl) (fLean : LLBCSharp.FnLeanNested Eff sig.toSymbolicStub)
    (hstub : ExternFunNested.stubOfSig sig = sig.toSymbolicStub) :
    (ExternFunNested.ofFnLeanNested sig plDecl fLean hstub).fSem =
      LLBCSharp.wrapFnToSemNested sig.toSymbolicStub fLean := rfl

/-- Build a Tier-3 panicking `ExternFunNested Eff` from
    `fLean : LLBCSharp.FnLeanPanicNested Eff sig.toSymbolicStub` when `sig` has empty inferred
    residual slots. -/
def ExternFunNested.ofFnLeanPanicNested {Eff : LeanDev.ITree.Effect} (sig : LLBC.FunSig)
    (plDecl : PL.FunDecl) (fLean : LLBCSharp.FnLeanPanicNested Eff sig.toSymbolicStub)
    (_hstub : ExternFunNested.stubOfSig sig = sig.toSymbolicStub := by rfl) :
    ExternFunNested Eff :=
  { sig := sig
    plDecl := plDecl
    fSem := LLBCSharp.wrapFnToSemPanicNested sig.toSymbolicStub fLean }

@[simp] theorem ExternFunNested.ofFnLeanPanicNested_sig {Eff : LeanDev.ITree.Effect}
    (sig : LLBC.FunSig) (plDecl : PL.FunDecl)
    (fLean : LLBCSharp.FnLeanPanicNested Eff sig.toSymbolicStub)
    (hstub : ExternFunNested.stubOfSig sig = sig.toSymbolicStub) :
    (ExternFunNested.ofFnLeanPanicNested sig plDecl fLean hstub).sig = sig := rfl
@[simp] theorem ExternFunNested.ofFnLeanPanicNested_plDecl {Eff : LeanDev.ITree.Effect}
    (sig : LLBC.FunSig) (plDecl : PL.FunDecl)
    (fLean : LLBCSharp.FnLeanPanicNested Eff sig.toSymbolicStub)
    (hstub : ExternFunNested.stubOfSig sig = sig.toSymbolicStub) :
    (ExternFunNested.ofFnLeanPanicNested sig plDecl fLean hstub).plDecl = plDecl := rfl
@[simp] theorem ExternFunNested.ofFnLeanPanicNested_fSem {Eff : LeanDev.ITree.Effect}
    (sig : LLBC.FunSig) (plDecl : PL.FunDecl)
    (fLean : LLBCSharp.FnLeanPanicNested Eff sig.toSymbolicStub)
    (hstub : ExternFunNested.stubOfSig sig = sig.toSymbolicStub) :
    (ExternFunNested.ofFnLeanPanicNested sig plDecl fLean hstub).fSem =
      LLBCSharp.wrapFnToSemPanicNested sig.toSymbolicStub fLean := rfl

/-- Build an `ExternFunNested Eff` from a Stage 1b `FnLeanNested` typed directly over
    `ExternFunNested.stubOfSig sig` (supports non-empty inferred `remSlotTys`). -/
def ExternFunNested.inferOfFnLeanNested {Eff : LeanDev.ITree.Effect} (sig : LLBC.FunSig)
    (plDecl : PL.FunDecl)
    (fLean : LLBCSharp.FnLeanNested Eff (ExternFunNested.stubOfSig sig)) :
    ExternFunNested Eff :=
  { sig := sig
    plDecl := plDecl
    fSem := LLBCSharp.wrapFnToSemNested (ExternFunNested.stubOfSig sig) fLean }

@[simp] theorem ExternFunNested.inferOfFnLeanNested_sig {Eff : LeanDev.ITree.Effect}
    (sig : LLBC.FunSig) (plDecl : PL.FunDecl)
    (fLean : LLBCSharp.FnLeanNested Eff (ExternFunNested.stubOfSig sig)) :
    (ExternFunNested.inferOfFnLeanNested sig plDecl fLean).sig = sig := rfl
@[simp] theorem ExternFunNested.inferOfFnLeanNested_plDecl {Eff : LeanDev.ITree.Effect}
    (sig : LLBC.FunSig) (plDecl : PL.FunDecl)
    (fLean : LLBCSharp.FnLeanNested Eff (ExternFunNested.stubOfSig sig)) :
    (ExternFunNested.inferOfFnLeanNested sig plDecl fLean).plDecl = plDecl := rfl
@[simp] theorem ExternFunNested.inferOfFnLeanNested_fSem {Eff : LeanDev.ITree.Effect}
    (sig : LLBC.FunSig) (plDecl : PL.FunDecl)
    (fLean : LLBCSharp.FnLeanNested Eff (ExternFunNested.stubOfSig sig)) :
    (ExternFunNested.inferOfFnLeanNested sig plDecl fLean).fSem =
      LLBCSharp.wrapFnToSemNested (ExternFunNested.stubOfSig sig) fLean := rfl

/-- Build a Tier-3 panicking `ExternFunNested Eff` from a Stage 1b `FnLeanPanicNested` typed
    directly over `ExternFunNested.stubOfSig sig` (supports non-empty inferred `remSlotTys`,
    such as `vec_mut_ref_get_mut`). -/
def ExternFunNested.inferOfFnLeanPanicNested {Eff : LeanDev.ITree.Effect} (sig : LLBC.FunSig)
    (plDecl : PL.FunDecl)
    (fLean : LLBCSharp.FnLeanPanicNested Eff (ExternFunNested.stubOfSig sig)) :
    ExternFunNested Eff :=
  { sig := sig
    plDecl := plDecl
    fSem := LLBCSharp.wrapFnToSemPanicNested (ExternFunNested.stubOfSig sig) fLean }

@[simp] theorem ExternFunNested.inferOfFnLeanPanicNested_sig {Eff : LeanDev.ITree.Effect}
    (sig : LLBC.FunSig) (plDecl : PL.FunDecl)
    (fLean : LLBCSharp.FnLeanPanicNested Eff (ExternFunNested.stubOfSig sig)) :
    (ExternFunNested.inferOfFnLeanPanicNested sig plDecl fLean).sig = sig := rfl
@[simp] theorem ExternFunNested.inferOfFnLeanPanicNested_plDecl {Eff : LeanDev.ITree.Effect}
    (sig : LLBC.FunSig) (plDecl : PL.FunDecl)
    (fLean : LLBCSharp.FnLeanPanicNested Eff (ExternFunNested.stubOfSig sig)) :
    (ExternFunNested.inferOfFnLeanPanicNested sig plDecl fLean).plDecl = plDecl := rfl
@[simp] theorem ExternFunNested.inferOfFnLeanPanicNested_fSem {Eff : LeanDev.ITree.Effect}
    (sig : LLBC.FunSig) (plDecl : PL.FunDecl)
    (fLean : LLBCSharp.FnLeanPanicNested Eff (ExternFunNested.stubOfSig sig)) :
    (ExternFunNested.inferOfFnLeanPanicNested sig plDecl fLean).fSem =
      LLBCSharp.wrapFnToSemPanicNested (ExternFunNested.stubOfSig sig) fLean := rfl

/-- Build a Stage 2b DAG `ExternFunNested Eff` from a `FnLeanDag` typed over
    `ExternFunNested.stubOfSig sig`. -/
def ExternFunNested.inferOfFnLeanDag {Eff : LeanDev.ITree.Effect} (sig : LLBC.FunSig)
    (plDecl : PL.FunDecl)
    (fLean : LLBCSharp.FnLeanDag Eff (ExternFunNested.stubOfSig sig)) :
    ExternFunNested Eff :=
  { sig := sig
    plDecl := plDecl
    fSem := LLBCSharp.wrapFnToSemDag (ExternFunNested.stubOfSig sig) fLean }

@[simp] theorem ExternFunNested.inferOfFnLeanDag_sig {Eff : LeanDev.ITree.Effect}
    (sig : LLBC.FunSig) (plDecl : PL.FunDecl)
    (fLean : LLBCSharp.FnLeanDag Eff (ExternFunNested.stubOfSig sig)) :
    (ExternFunNested.inferOfFnLeanDag sig plDecl fLean).sig = sig := rfl
@[simp] theorem ExternFunNested.inferOfFnLeanDag_plDecl {Eff : LeanDev.ITree.Effect}
    (sig : LLBC.FunSig) (plDecl : PL.FunDecl)
    (fLean : LLBCSharp.FnLeanDag Eff (ExternFunNested.stubOfSig sig)) :
    (ExternFunNested.inferOfFnLeanDag sig plDecl fLean).plDecl = plDecl := rfl
@[simp] theorem ExternFunNested.inferOfFnLeanDag_fSem {Eff : LeanDev.ITree.Effect}
    (sig : LLBC.FunSig) (plDecl : PL.FunDecl)
    (fLean : LLBCSharp.FnLeanDag Eff (ExternFunNested.stubOfSig sig)) :
    (ExternFunNested.inferOfFnLeanDag sig plDecl fLean).fSem =
      LLBCSharp.wrapFnToSemDag (ExternFunNested.stubOfSig sig) fLean := rfl

/-- Build a Tier-3 panicking Stage 2b DAG `ExternFunNested Eff` from a `FnLeanPanicDag` typed
    over `ExternFunNested.stubOfSig sig`. -/
def ExternFunNested.inferOfFnLeanPanicDag {Eff : LeanDev.ITree.Effect} (sig : LLBC.FunSig)
    (plDecl : PL.FunDecl)
    (fLean : LLBCSharp.FnLeanPanicDag Eff (ExternFunNested.stubOfSig sig)) :
    ExternFunNested Eff :=
  { sig := sig
    plDecl := plDecl
    fSem := LLBCSharp.wrapFnToSemPanicDag (ExternFunNested.stubOfSig sig) fLean }

@[simp] theorem ExternFunNested.inferOfFnLeanPanicDag_sig {Eff : LeanDev.ITree.Effect}
    (sig : LLBC.FunSig) (plDecl : PL.FunDecl)
    (fLean : LLBCSharp.FnLeanPanicDag Eff (ExternFunNested.stubOfSig sig)) :
    (ExternFunNested.inferOfFnLeanPanicDag sig plDecl fLean).sig = sig := rfl
@[simp] theorem ExternFunNested.inferOfFnLeanPanicDag_plDecl {Eff : LeanDev.ITree.Effect}
    (sig : LLBC.FunSig) (plDecl : PL.FunDecl)
    (fLean : LLBCSharp.FnLeanPanicDag Eff (ExternFunNested.stubOfSig sig)) :
    (ExternFunNested.inferOfFnLeanPanicDag sig plDecl fLean).plDecl = plDecl := rfl
@[simp] theorem ExternFunNested.inferOfFnLeanPanicDag_fSem {Eff : LeanDev.ITree.Effect}
    (sig : LLBC.FunSig) (plDecl : PL.FunDecl)
    (fLean : LLBCSharp.FnLeanPanicDag Eff (ExternFunNested.stubOfSig sig)) :
    (ExternFunNested.inferOfFnLeanPanicDag sig plDecl fLean).fSem =
      LLBCSharp.wrapFnToSemPanicDag (ExternFunNested.stubOfSig sig) fLean := rfl

/-- Decidable Stage 1b signature well-formedness check for symbolic/external declarations:
    `regionsStaticWF`, `wellShapedNested2Sig`, `!hasSelfNestedMut`,
    `(nestedInnerRegionsOf ≠ [] → params.all noRefInRef)`, and
    `(nestedInnerRegionsOf = [] → remSlotTys = [] ∧ remEdgeSlotTys = [])`. -/
def funDeclNestedSigWF (fd : LLBCSharp.FunDecl) : Bool :=
  fd.regionsStaticWF &&
  LLBCSharp.wellShapedNested2Sig fd.regions (fd.params.map Prod.snd) fd.retTy &&
  !LLBCSharp.hasSelfNestedMut fd.params fd.retTy &&
  ((LLBCSharp.nestedInnerRegionsOf fd.regions (fd.params.map Prod.snd) fd.retTy).isEmpty ||
    (fd.params.map Prod.snd).all LLBCSharp.Ty.noRefInRef) &&
  (!(LLBCSharp.nestedInnerRegionsOf fd.regions (fd.params.map Prod.snd) fd.retTy).isEmpty ||
    (fd.remSlotTys.isEmpty && fd.remEdgeSlotTys.isEmpty))

/-- Decidable Stage 2b DAG signature well-formedness check for symbolic declarations
    (`regionsStaticWF`, `!hasSelfNestedMut`, `noRefInRef` for nested-inner / DAG-inner regions,
    and flat-`remSlotTys`/`remEdgeSlotTys` guard, without requiring `wellShapedNested2Sig`). -/
def funDeclDagSigWF (fd : LLBCSharp.FunDecl) : Bool :=
  fd.regionsStaticWF &&
  !LLBCSharp.hasSelfNestedMut fd.params fd.retTy &&
  ((LLBCSharp.nestedInnerRegionsOf fd.regions (fd.params.map Prod.snd) fd.retTy).isEmpty ||
    (fd.params.map Prod.snd).all LLBCSharp.Ty.noRefInRef) &&
  (fd.nestedInnerRegionsDag.isEmpty ||
    (fd.params.map Prod.snd).all LLBCSharp.Ty.noRefInRef) &&
  (!((LLBCSharp.nestedInnerRegionsOf fd.regions (fd.params.map Prod.snd) fd.retTy).isEmpty &&
      fd.outlives.isEmpty) ||
    (fd.remSlotTys.isEmpty && fd.remEdgeSlotTys.isEmpty))

/-- Structural well-formedness: `PL` signature match (`MatchesLLBCSig`), duplicate-free regions,
    and `funDeclNestedSigWF`. -/
def ExternFunNested.WellFormed {Eff : LeanDev.ITree.Effect} (ef : ExternFunNested Eff) : Prop :=
  ef.plDecl.MatchesLLBCSig ef.sig ∧ ef.sig.regions.Nodup ∧
  funDeclNestedSigWF ef.toSymbolicStub = Bool.true

/-- Stage 2b DAG structural well-formedness for external functions: `PL` signature match
    (`MatchesLLBCSig`), duplicate-free regions, and `funDeclDagSigWF` (supporting general
    DAG / outlives / borrow-bearing extern signatures without requiring `wellShapedNested2Sig`). -/
def ExternFunNested.WellFormedDag {Eff : LeanDev.ITree.Effect} (ef : ExternFunNested Eff) : Prop :=
  ef.plDecl.MatchesLLBCSig ef.sig ∧
  ef.sig.regions.Nodup ∧
  funDeclDagSigWF ef.toSymbolicStub = Bool.true

private theorem funDeclNestedSigWF_spec {fd : LLBCSharp.FunDecl}
    (h : funDeclNestedSigWF fd = Bool.true) :
    fd.regionsStaticWF = Bool.true ∧
    LLBCSharp.wellShapedNested2Sig fd.regions (fd.params.map Prod.snd) fd.retTy = Bool.true ∧
    LLBCSharp.hasSelfNestedMut fd.params fd.retTy = Bool.false ∧
    (LLBCSharp.nestedInnerRegionsOf fd.regions (fd.params.map Prod.snd) fd.retTy ≠ [] →
      (fd.params.map Prod.snd).all LLBCSharp.Ty.noRefInRef = Bool.true) ∧
    (LLBCSharp.nestedInnerRegionsOf fd.regions (fd.params.map Prod.snd) fd.retTy = [] →
      fd.remSlotTys = [] ∧ fd.remEdgeSlotTys = []) := by
  simp only [funDeclNestedSigWF, Bool.and_eq_true, Bool.not_eq_true',
    Bool.or_eq_true, List.isEmpty_iff, List.all_eq_true] at h
  refine ⟨h.1.1.1.1, h.1.1.1.2, h.1.1.2, fun hne => ?_, fun hempty => ?_⟩
  · rcases h.1.2 with hempty | hnr
    · exact absurd hempty hne
    · rw [List.all_eq_true]
      exact hnr
  · rcases h.2 with hne | ⟨hrem, hrem_edge⟩
    · simp [hempty] at hne
    · exact ⟨hrem, hrem_edge⟩

private theorem funDeclDagSigWF_spec {fd : LLBCSharp.FunDecl}
    (h : funDeclDagSigWF fd = Bool.true) :
    fd.regionsStaticWF = Bool.true ∧
    LLBCSharp.hasSelfNestedMut fd.params fd.retTy = Bool.false ∧
    (LLBCSharp.nestedInnerRegionsOf fd.regions (fd.params.map Prod.snd) fd.retTy ≠ [] →
      (fd.params.map Prod.snd).all LLBCSharp.Ty.noRefInRef = Bool.true) ∧
    (fd.nestedInnerRegionsDag ≠ [] →
      (fd.params.map Prod.snd).all LLBCSharp.Ty.noRefInRef = Bool.true) ∧
    (LLBCSharp.nestedInnerRegionsOf fd.regions (fd.params.map Prod.snd) fd.retTy = [] →
      fd.outlives = [] →
      fd.remSlotTys = [] ∧ fd.remEdgeSlotTys = []) := by
  simp only [funDeclDagSigWF, Bool.and_eq_true, Bool.not_eq_true',
    Bool.or_eq_true, List.isEmpty_iff, List.all_eq_true] at h
  refine ⟨h.1.1.1.1, h.1.1.1.2, fun hne => ?_, fun hne => ?_, fun hempty hout => ?_⟩
  · rcases h.1.1.2 with hempty | hnr
    · exact absurd hempty hne
    · rw [List.all_eq_true]; exact hnr
  · rcases h.1.2 with hempty | hnr
    · exact absurd hempty hne
    · rw [List.all_eq_true]; exact hnr
  · rcases h.2 with hne | ⟨hrem, hrem_edge⟩
    · simp [hempty, hout] at hne
    · exact ⟨hrem, hrem_edge⟩

private theorem nestedInnerRegionsDag_eq_nil_of_nestedInnerRegionsOf_nil
    {fd : LLBCSharp.FunDecl}
    (hwf : fd.regionsStaticWF = Bool.true)
    (hself : LLBCSharp.hasSelfNestedMut fd.params fd.retTy = Bool.false)
    (hempty : LLBCSharp.nestedInnerRegionsOf fd.regions (fd.params.map Prod.snd) fd.retTy = []) :
    fd.nestedInnerRegionsDag = [] := by
  have hni : fd.nestedInnerRegions = [] := by
    change fd.regions.filter (fun ρ => LLBCSharp.isNestedInnerRegion fd.params fd.retTy ρ) = []
    rw [← LLBCSharp.IrisWP.nestedInnerRegionsOf_eq]
    exact hempty
  exact LLBCSharp.IrisWP.nestedInnerRegionsDag_eq_nil_of_nestedInnerRegions_nil hni hwf hself

/-- Every Stage 1b `funDeclNestedSigWF` signature also satisfies Stage 2b `funDeclDagSigWF`. -/
theorem funDeclDagSigWF_of_nestedSigWF {fd : LLBCSharp.FunDecl}
    (h : funDeclNestedSigWF fd = Bool.true) :
    funDeclDagSigWF fd = Bool.true := by
  obtain ⟨hwf, _, hself, hnr, hrem⟩ := funDeclNestedSigWF_spec h
  simp only [funDeclDagSigWF, Bool.and_eq_true, Bool.not_eq_true',
    Bool.or_eq_true, List.isEmpty_iff, List.all_eq_true]
  refine ⟨⟨⟨⟨hwf, hself⟩, ?_⟩, ?_⟩, ?_⟩
  · by_cases hempty :
        LLBCSharp.nestedInnerRegionsOf fd.regions (fd.params.map Prod.snd) fd.retTy = []
    · exact .inl hempty
    · exact .inr (List.all_eq_true.mp (hnr hempty))
  · by_cases hempty :
        LLBCSharp.nestedInnerRegionsOf fd.regions (fd.params.map Prod.snd) fd.retTy = []
    · exact .inl (nestedInnerRegionsDag_eq_nil_of_nestedInnerRegionsOf_nil hwf hself hempty)
    · exact .inr (List.all_eq_true.mp (hnr hempty))
  · by_cases hempty :
        LLBCSharp.nestedInnerRegionsOf fd.regions (fd.params.map Prod.snd) fd.retTy = []
    · exact .inr (hrem hempty)
    · exact .inl (Bool.and_eq_false_iff.mpr
        (.inl (Bool.eq_false_iff.mpr fun h0 => hempty (List.isEmpty_iff.mp h0))))

/-- Every Stage 1b `ExternFunNested.WellFormed` external function also satisfies
    Stage 2b `ExternFunNested.WellFormedDag`. -/
theorem ExternFunNested.WellFormed.to_wellFormedDag {Eff : LeanDev.ITree.Effect}
    {ef : ExternFunNested Eff} (h : ef.WellFormed) : ef.WellFormedDag :=
  ⟨h.1, h.2.1, funDeclDagSigWF_of_nestedSigWF h.2.2⟩

/-- Stage 1b linked program combining borrow-checked safe `LLBC` functions (`safeFuns` with
    `safeFnEnv`), external `PL` functions (`externFuns`), and semantic ADT env `adtEnv`. -/
structure LinkedProgNested (Eff : LeanDev.ITree.Effect) where
  externFuns : List (ExternFunNested Eff)
  safeFuns   : LLBCSharp.SafeProg
  safeFnEnv  : LLBCSharp.FnEnv Eff
  adtEnv     : ∀ {hlc : _root_.Iris.HasLC} {GF : _root_.Iris.BundledGFunctors}
    [LLBC.Iris.LLBCBaseGS hlc GF], LLBC.Iris.SemAdtEnv hlc GF :=
    fun {_ _ _} => LLBC.Iris.SemAdtEnv.empty
  adtEnv_wf  : ∀ {hlc : _root_.Iris.HasLC} {GF : _root_.Iris.BundledGFunctors}
    [LLBC.Iris.LLBCBaseGS hlc GF],
    LLBC.Iris.WellFormedSemAdtEnv (adtEnv (hlc := hlc) (GF := GF)) :=
    by intro _ _ _; exact LLBC.Iris.WellFormedSemAdtEnv.empty

namespace LinkedProgNested

def toSymbolicProg {Eff : LeanDev.ITree.Effect} (lp : LinkedProgNested Eff) : LLBCSharp.Prog :=
  lp.safeFuns.toSymbolicProg ++ lp.externFuns.map (·.toSymbolicStub)

def toPLProg {Eff : LeanDev.ITree.Effect} (lp : LinkedProgNested Eff) : PL.Prog :=
  PL.compileProg lp.safeFuns.toLLBCProg ++ lp.externFuns.map (·.plDecl)

def allSigs {Eff : LeanDev.ITree.Effect} (lp : LinkedProgNested Eff) : List LLBC.FunSig :=
  (lp.safeFuns.map fun s => s.decl.sig) ++ lp.externFuns.map (·.sig)

def findSig? {Eff : LeanDev.ITree.Effect} (lp : LinkedProgNested Eff) (fn : LLBC.FunName) :
    Option LLBC.FunSig := lp.allSigs.find? (·.name == fn)

/-- Combined ITree function environment mapping external functions to `ef.fSem` and falling back
    to `lp.safeFnEnv` for safe (and remaining) names. -/
def fnEnv {Eff : LeanDev.ITree.Effect} (lp : LinkedProgNested Eff) : LLBCSharp.FnEnv Eff :=
  fun nm => match lp.externFuns.find? (·.sig.name == nm) with
    | some ef => some ef.fSem
    | none    => lp.safeFnEnv nm

/-- Structural well-formedness: duplicate-free function names, well-formed external decls,
    and `funDeclNestedSigWF` for all safe functions. -/
def WellFormed {Eff : LeanDev.ITree.Effect} (lp : LinkedProgNested Eff) : Prop :=
  (lp.allSigs.map (·.name)).Nodup ∧ (∀ ef ∈ lp.externFuns, ef.WellFormed) ∧
  (∀ fd ∈ lp.safeFuns, funDeclNestedSigWF fd.toSymbolicFunDecl = Bool.true)

end LinkedProgNested

/-! ## 2. Pure Lookup, `Nodup`, & `fnEnv` Helpers -/

private theorem not_mem_of_nodup_append_left {α : Type _} {xs ys : List α} {a : α}
    (hnd : (xs ++ ys).Nodup) (hy : a ∈ ys) : a ∉ xs := by
  intro hx
  induction xs with
  | nil => cases hx
  | cons x xs ih =>
    simp only [List.cons_append, List.nodup_cons, List.mem_append] at hnd
    rcases List.mem_cons.mp hx with rfl | hxt
    · exact hnd.1 (.inr hy)
    · exact ih hnd.2 hxt

private theorem find?_none_of_not_mem_map {α β : Type _} [BEq β] [LawfulBEq β]
    {xs : List α} {f : α → β} {k : β} (hnot : k ∉ xs.map f) :
    xs.find? (fun a => f a == k) = none := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.map_cons, List.mem_cons, not_or] at hnot
    simp only [List.find?_cons, beq_false_of_ne (Ne.symm hnot.1)]
    exact ih hnot.2

private theorem allSigs_map_name {Eff : LeanDev.ITree.Effect} (lp : LinkedProgNested Eff) :
    lp.allSigs.map (·.name) =
      lp.safeFuns.map (fun s => s.decl.name) ++ lp.externFuns.map (fun ef => ef.sig.name) := by
  simp [LinkedProgNested.allSigs, List.map_append, List.map_map, Function.comp_def]

private theorem toPLProg_nodup {Eff : LeanDev.ITree.Effect} (lp : LinkedProgNested Eff)
    (hnodup : (lp.allSigs.map (·.name)).Nodup)
    (hext : ∀ ef ∈ lp.externFuns, ef.plDecl.name = ef.sig.name) :
    (lp.toPLProg.map PL.FunDecl.name).Nodup := by
  have h1 : lp.toPLProg.map PL.FunDecl.name =
      lp.safeFuns.map (fun s => s.decl.name) ++ lp.externFuns.map (fun ef => ef.plDecl.name) := by
    simp [LinkedProgNested.toPLProg, LLBCSharp.SafeProg.toLLBCProg, PL.compileProg,
      List.map_append, List.map_map, Function.comp_def, PL.compileFunDecl]
  rw [h1, List.map_congr_left (fun ef hef => hext ef hef)]
  rwa [← allSigs_map_name]

private theorem find_externFun_stub {Eff : LeanDev.ITree.Effect} {efs : List (ExternFunNested Eff)}
    {fn : LLBC.FunName} {fd : LLBCSharp.FunDecl}
    (hfind : (efs.map (·.toSymbolicStub)).find? (fun d => d.name == fn) = some fd) :
    ∃ ef ∈ efs, ef.sig.name = fn ∧ fd = ef.toSymbolicStub := by
  induction efs with
  | nil => simp at hfind
  | cons ef rest ih =>
    simp only [List.map_cons, List.find?_cons, ExternFunNested.toSymbolicStub_name] at hfind
    cases heq : ef.sig.name == fn
    · rw [heq] at hfind; obtain ⟨ef', hm', hnm, hfd⟩ := ih hfind
      exact ⟨ef', List.mem_cons_of_mem _ hm', hnm, hfd⟩
    · rw [heq] at hfind; cases hfind
      exact ⟨ef, List.mem_cons_self .., beq_iff_eq.mp heq, rfl⟩

private theorem find?_extern_of_mem {Eff : LeanDev.ITree.Effect} {efs : List (ExternFunNested Eff)}
    {ef : ExternFunNested Eff} (hnd : (efs.map (fun e => e.sig.name)).Nodup) (hmem : ef ∈ efs) :
    efs.find? (fun e => e.sig.name == ef.sig.name) = some ef := by
  induction efs with
  | nil => nomatch hmem
  | cons hd tl ih =>
    simp only [List.map_cons, List.nodup_cons, List.find?_cons] at hnd ⊢
    rcases List.mem_cons.mp hmem with rfl | htl
    · simp
    · have hne : hd.sig.name ≠ ef.sig.name := fun heq => hnd.1 (heq ▸ List.mem_map_of_mem htl)
      simp [beq_false_of_ne hne, ih hnd.2 htl]

theorem LinkedProgNested.fnEnv_extern {Eff : LeanDev.ITree.Effect} (lp : LinkedProgNested Eff)
    (hnd : (lp.externFuns.map (fun e => e.sig.name)).Nodup)
    {ef : ExternFunNested Eff} (hmem : ef ∈ lp.externFuns) :
    lp.fnEnv ef.sig.name = some ef.fSem := by
  simp [LinkedProgNested.fnEnv, find?_extern_of_mem hnd hmem]

@[simp] theorem LinkedProgNested.fnEnv_safe_of_not_extern {Eff : LeanDev.ITree.Effect}
    (lp : LinkedProgNested Eff) {nm : LLBC.FunName}
    (hnot : nm ∉ lp.externFuns.map (fun e => e.sig.name)) :
    lp.fnEnv nm = lp.safeFnEnv nm := by
  simp [LinkedProgNested.fnEnv, find?_none_of_not_mem_map hnot]

theorem LinkedProgNested.fnEnv_safe {Eff : LeanDev.ITree.Effect} (lp : LinkedProgNested Eff)
    (hnodup : (lp.allSigs.map (·.name)).Nodup)
    {fd : LLBCSharp.SafeFunDecl} (hmem : fd ∈ lp.safeFuns) :
    lp.fnEnv fd.decl.name = lp.safeFnEnv fd.decl.name := by
  have hnd_all := hnodup; rw [allSigs_map_name] at hnd_all
  exact lp.fnEnv_safe_of_not_extern fun hbad =>
    (not_mem_of_nodup_append_left hnd_all hbad) (List.mem_map_of_mem hmem)

private theorem mem_toPLProg_of_safe {Eff : LeanDev.ITree.Effect} (lp : LinkedProgNested Eff)
    {fd : LLBCSharp.SafeFunDecl} (hmem : fd ∈ lp.safeFuns) : PL.compileFunDecl fd.decl ∈ lp.toPLProg :=
  List.mem_append_left _ (List.mem_map_of_mem (List.mem_map_of_mem hmem))

private theorem mem_toPLProg_of_extern {Eff : LeanDev.ITree.Effect} (lp : LinkedProgNested Eff)
    {ef : ExternFunNested Eff} (hmem : ef ∈ lp.externFuns) : ef.plDecl ∈ lp.toPLProg :=
  List.mem_append_right _ (List.mem_map_of_mem hmem)

@[reducible]
def lpNestedGS {hlc : HasLC} {GF : BundledGFunctors} [base : LLBC.Iris.LLBCBaseGS hlc GF]
    {Eff : LeanDev.ITree.Effect} (lp : LinkedProgNested Eff) : LLBC.Iris.LLBCGS hlc GF where
  toLLBCBaseGS := base
  adtEnv := lp.adtEnv
  adtEnv_wf := lp.adtEnv_wf

/-! ## 3. Stage 1b External & Safe Body Contracts -/

/-- Stage 1b `PL`-level external body verification obligation matching `LLBC.Iris.lwp_call_invoke`,
    `FnSoundNested.funSpecPreBodyNested`, and `StmtSoundNested.funSpecPostNested`. -/
def ExternFnBodySoundNested {hlc : HasLC} (st : Stuckness) {GF : BundledGFunctors}
    [LLBC.Iris.LLBCBaseGS hlc GF] {Eff : LeanDev.ITree.Effect}
    (MSpecs : LLBC.ThreadId → LeanDev.ITree.Iris.MagicSpecs GF Eff)
    (lp : LinkedProgNested Eff) (ef : ExternFunNested Eff) : Prop :=
  let _ : LLBC.Iris.LLBCGS hlc GF := lpNestedGS lp;
  ∀ (γt : LLBC.ThreadId) (E : CoPset), ↑LLBC.Iris.syncN ⊆ E →
    ∀ (i : LLBCSharp.IrisWP.FunSpecIdxNested (hlc := hlc) (GF := GF) (Eff := Eff) lp.toSymbolicProg),
      i.fnName = ef.sig.name →
      i.fd = ef.toSymbolicStub →
      ⊢@{IProp GF}
        LLBC.Iris.ownPLProg lp.toPLProg -∗
        □ (∀ (γt' : LLBC.ThreadId) (E' : CoPset), ⌜↑LLBC.Iris.syncN ⊆ E'⌝ -∗
            @LLBCSharp.IrisWP.ProgFnSpecsNested hlc GF _ Eff { mspecs := MSpecs γt' }
              γt' st E' lp.toSymbolicProg lp.fnEnv) -∗
        @LLBCSharp.IrisWP.funSpecPreBodyNested hlc γt E GF _ Eff { mspecs := MSpecs γt }
          lp.toSymbolicProg lp.fnEnv i -∗
        ∀ (calleeEnv : PL.Iris.VarEnv) (paramBlocks localBlocks' : List PL.BlockId) (retBlock : PL.BlockId),
          ⌜paramBlocks.length = i.arg_pls.length ∧
            localBlocks'.length = ef.plDecl.locals.length ∧
            (∀ x, calleeEnv x =
              PL.lookupVarBlock
                (ef.plDecl.params.zip paramBlocks ++
                  (ef.plDecl.retVar, retBlock) ::
                    (ef.plDecl.locals.map Prod.fst).zip localBlocks') x)⌝ -∗
          (retBlock ↦sz ef.plDecl.retSz) -∗
          (⟨retBlock, 0⟩ ↦slice (List.replicate ef.plDecl.retSz .bot)) -∗
          PL.Iris.ownBlocks (paramBlocks.zip i.arg_pls ++
            localBlocks'.zip (ef.plDecl.locals.map (fun p => List.replicate p.2 .bot))) -∗
          LLBC.Iris.LWP γt
            (PL.Iris.Expr.callWrap (paramBlocks ++ localBlocks') retBlock ef.plDecl.retSz
              (PL.Iris.toRuntimeStmt calleeEnv ef.plDecl.body))
            st E (@LLBCSharp.IrisWP.funSpecPostNested hlc GF _ Eff { mspecs := MSpecs γt }
              γt E lp.toSymbolicProg i)

/-- Unified safe borrow-checking predicate covering Stage 1a `BorrowChecksSem`,
    Stage 1b `BorrowChecksSemNested`, and Stage 2b general DAG `BorrowChecksSemDag` safe functions. -/
def BorrowChecksSafeNested {Eff : LeanDev.ITree.Effect}
    (prog : LLBCSharp.Prog) (fnEnv : LLBCSharp.FnEnv Eff) (fd : LLBCSharp.FunDecl)
    (fSem : LLBCSharp.FnSem Eff) : Prop :=
  LLBCSharp.BorrowChecksSem prog fnEnv fd fSem ∨
  LLBCSharp.BorrowChecksSemNested prog fnEnv fd fSem ∨
  (fd.isStage1bNested2Sig = Bool.false ∧ LLBCSharp.BorrowChecksSemDag prog fnEnv fd fSem)

theorem borrowChecksSafeNested_of_flat_compiled {Eff : LeanDev.ITree.Effect}
    {prog : LLBCSharp.Prog} {fnEnv : LLBCSharp.FnEnv Eff} {fd : LLBCSharp.FunDecl}
    {fSem : LLBCSharp.FnSem Eff}
    (h : LLBCSharp.BorrowChecksSem prog fnEnv fd fSem) :
    BorrowChecksSafeNested prog fnEnv fd fSem :=
  .inl h

theorem borrowChecksSafeNested_of_nested_compiled {Eff : LeanDev.ITree.Effect}
    {prog : LLBCSharp.Prog} {fnEnv : LLBCSharp.FnEnv Eff} {fd : LLBCSharp.FunDecl}
    {fSem : LLBCSharp.FnSem Eff}
    (h : LLBCSharp.BorrowChecksSemNested prog fnEnv fd fSem) :
    BorrowChecksSafeNested prog fnEnv fd fSem :=
  .inr (.inl h)

theorem borrowChecksSafeNested_of_dag_compiled {Eff : LeanDev.ITree.Effect}
    {prog : LLBCSharp.Prog} {fnEnv : LLBCSharp.FnEnv Eff} {fd : LLBCSharp.FunDecl}
    {fSem : LLBCSharp.FnSem Eff}
    (hnot1b : fd.isStage1bNested2Sig = Bool.false := by decide)
    (h : LLBCSharp.BorrowChecksSemDag prog fnEnv fd fSem) :
    BorrowChecksSafeNested prog fnEnv fd fSem :=
  .inr (.inr ⟨hnot1b, h⟩)

private theorem BorrowChecksSafeNested.nodup_regions {Eff : LeanDev.ITree.Effect}
    {prog : LLBCSharp.Prog} {fnEnv : LLBCSharp.FnEnv Eff} {fd : LLBCSharp.FunDecl}
    {fSem : LLBCSharp.FnSem Eff}
    (h : BorrowChecksSafeNested prog fnEnv fd fSem) :
    fd.regions.Nodup := by
  rcases h with ⟨_, _, _, _, _, _, _, hinit, _⟩ | ⟨_, _, _, _, _, _, _, hinit, _⟩ |
      ⟨_, _, _, _, _, _, _, _, hinit, _⟩
  · exact LLBCSharp.IrisWP.InitSym.nodup_regions hinit
  · exact LLBCSharp.IrisWP.InitSym.nodup_regions hinit
  · exact LLBCSharp.InitSymDag.nodup_regions hinit

private theorem BorrowChecksSafeNested.nodup_plCompileFunDecl {Eff : LeanDev.ITree.Effect}
    {prog : LLBCSharp.Prog} {fnEnv : LLBCSharp.FnEnv Eff} {fd : LLBCSharp.SafeFunDecl}
    {fSem : LLBCSharp.FnSem Eff}
    (h : BorrowChecksSafeNested prog fnEnv fd.toSymbolicFunDecl fSem) :
    ((PL.compileFunDecl fd.decl).params ++
      (PL.compileFunDecl fd.decl).retVar :: (PL.compileFunDecl fd.decl).locals.map Prod.fst).Nodup := by
  have hnd_vars : (fd.toSymbolicFunDecl.retVar ::
      (fd.toSymbolicFunDecl.params.map Prod.fst ++ fd.toSymbolicFunDecl.locals.map Prod.fst)).Nodup := by
    rcases h with ⟨_, _, _, _, _, _, _, hinit, _⟩ | ⟨_, _, _, _, _, _, _, hinit, _⟩ |
        ⟨_, _, _, _, _, _, _, _, hinit, _⟩
    · cases hinit with
      | mk _ _ _ _ _ _ _ hnd _ _ _ _ => exact hnd
      | mkNested _ _ _ _ _ _ _ _ _ _ hnd => exact hnd
    · cases hinit with
      | mk _ _ _ _ _ _ _ hnd _ _ _ _ => exact hnd
      | mkNested _ _ _ _ _ _ _ _ _ _ hnd => exact hnd
    · exact LLBCSharp.InitSymDag.nodup_vars hinit
  have hperm := (List.Perm.nodup_iff List.perm_middle.symm).mp hnd_vars
  simpa [PL.compileFunDecl, PL.compileVarDecl, LLBCSharp.SafeFunDecl.toSymbolicFunDecl,
    LLBCSharp.toSymbolicFunDecl, LLBCSharp.toSymbolicVarTy, List.map_map, Function.comp_def] using hperm

/-- Hook for safe-function body soundness against `ProgFnSpecsNested`, `funSpecPreBodyNested`, and
    `funSpecPostNested` (satisfied identically by Stage 1a non-nested and Stage 1b nested bodies). -/
def SafeFnBodySoundNestedProp {hlc : HasLC} (st : Stuckness) (GF : BundledGFunctors)
    [LLBC.Iris.LLBCBaseGS hlc GF] {Eff : LeanDev.ITree.Effect}
    (lp : LinkedProgNested Eff) (MSpecs : LLBC.ThreadId → LeanDev.ITree.Iris.MagicSpecs GF Eff) :
    Prop :=
  let _ : LLBC.Iris.LLBCGS hlc GF := lpNestedGS lp;
  ∀ (γt : LLBC.ThreadId) (E : CoPset), ↑LLBC.Iris.syncN ⊆ E →
    (∀ fn fd_s, lp.toSymbolicProg.findFun? fn = some fd_s → fd_s.regions.Nodup) →
    ∀ {fd : LLBCSharp.SafeFunDecl} {f_sem : LLBCSharp.FnSem Eff}
      {i : LLBCSharp.IrisWP.FunSpecIdxNested (hlc := hlc) (GF := GF) (Eff := Eff) lp.toSymbolicProg},
      fd ∈ lp.safeFuns →
      i.fd = fd.toSymbolicFunDecl →
      lp.fnEnv i.fnName = some f_sem →
      BorrowChecksSafeNested lp.toSymbolicProg lp.fnEnv fd.toSymbolicFunDecl f_sem →
      ⊢@{IProp GF}
        □ @LLBCSharp.IrisWP.ProgFnSpecsNested hlc GF _ Eff { mspecs := MSpecs γt }
            γt st E lp.toSymbolicProg lp.fnEnv -∗
        @LLBCSharp.IrisWP.funSpecPreBodyNested hlc γt E GF _ Eff { mspecs := MSpecs γt }
            lp.toSymbolicProg lp.fnEnv i -∗
        ∀ (calleeEnv : PL.Iris.VarEnv) (paramBlocks localBlocks' : List PL.BlockId) (retBlock : PL.BlockId),
          ⌜paramBlocks.length = i.arg_pls.length ∧
            localBlocks'.length = (PL.compileFunDecl fd.decl).locals.length ∧
            (∀ x, calleeEnv x =
              PL.lookupVarBlock
                ((PL.compileFunDecl fd.decl).params.zip paramBlocks ++
                  ((PL.compileFunDecl fd.decl).retVar, retBlock) ::
                    ((PL.compileFunDecl fd.decl).locals.map Prod.fst).zip localBlocks') x)⌝ -∗
          (retBlock ↦sz fd.decl.retTy.sizeof) -∗
          (⟨retBlock, 0⟩ ↦slice (List.replicate fd.decl.retTy.sizeof .bot)) -∗
          PL.Iris.ownBlocks (paramBlocks.zip i.arg_pls ++
            localBlocks'.zip ((PL.compileFunDecl fd.decl).locals.map (fun p => List.replicate p.2 .bot))) -∗
          LLBC.Iris.LWP γt
            (PL.Iris.Expr.callWrap (paramBlocks ++ localBlocks') retBlock fd.decl.retTy.sizeof
              (PL.Iris.toRuntimeStmt calleeEnv (PL.compileFunDecl fd.decl).body))
            st E (@LLBCSharp.IrisWP.funSpecPostNested hlc GF _ Eff { mspecs := MSpecs γt }
              γt E lp.toSymbolicProg i)

/-! ## 4. Whole-Program Mutual Fixpoint (`linkedProgNested_fnSpecs_quant_sound` & `linkedProgNested_fnSpecs_sound`) -/

private theorem findFun?_safe_of_find?_symbolic {safeFuns : LLBCSharp.SafeProg} {fn : LLBC.FunName}
    {fd_s : LLBCSharp.FunDecl}
    (hfind : safeFuns.toSymbolicProg.findFun? fn = some fd_s) :
    ∃ fd ∈ safeFuns, safeFuns.find? (fun s => s.decl.name == fn) = some fd ∧ fd_s = fd.toSymbolicFunDecl := by
  rw [LLBCSharp.SafeProg.toSymbolicProg_findFun?] at hfind
  match hsf : safeFuns.find? (fun s => s.decl.name == fn) with
  | none => simp [hsf] at hfind
  | some fd =>
    simp only [hsf, Option.map_some, Option.some.injEq] at hfind
    exact ⟨fd, List.mem_of_find?_eq_some hsf, hsf, hfind.symm⟩

private theorem lwp_pl_call_invoke_env {hlc : HasLC} {GF : BundledGFunctors} [LLBC.Iris.LLBCGS hlc GF]
    {γt : LLBC.ThreadId} {fnName : PL.FunName} {plFd : PL.FunDecl} {argVals : List PL.PLVal}
    {s : Stuckness} {E : CoPset} {Φ : PL.Iris.RtVal → IProp GF}
    (hlen : plFd.params.length = argVals.length)
    (hnodup : (plFd.params ++ plFd.retVar :: plFd.locals.map Prod.fst).Nodup) :
    (fnName ↦fn plFd) -∗
    ▷ (∀ (calleeEnv : PL.Iris.VarEnv) (paramBlocks localBlocks' : List PL.BlockId) (retBlock : PL.BlockId),
        ⌜paramBlocks.length = argVals.length ∧ localBlocks'.length = plFd.locals.length ∧
          (∀ x, calleeEnv x = PL.lookupVarBlock
            (plFd.params.zip paramBlocks ++ (plFd.retVar, retBlock) ::
              (plFd.locals.map Prod.fst).zip localBlocks') x)⌝ -∗
        (retBlock ↦sz plFd.retSz) -∗ (⟨retBlock, 0⟩ ↦slice (List.replicate plFd.retSz .bot)) -∗
        PL.Iris.ownBlocks (paramBlocks.zip argVals ++
          localBlocks'.zip (plFd.locals.map (fun p => List.replicate p.2 .bot))) -∗
        LLBC.Iris.LWP γt (PL.Iris.Expr.callWrap (paramBlocks ++ localBlocks') retBlock plFd.retSz
            (PL.Iris.toRuntimeStmt calleeEnv plFd.body)) s E Φ) -∗
    LLBC.Iris.LWP γt (PL.Iris.Expr.call fnName (PL.Iris.EctxItem.valExprs argVals)) s E Φ := by
  unfold LLBC.Iris.LWP
  iintro #Hfn Hbody Hth
  iapply _root_.Iris.ProgramLogic.wp_lift_step rfl
  iintro %σ₁ %ns %obs %obs' %nt Hσ
  icases PL.Iris.plStateInterp_fn_lookup $$ Hσ Hfn with %hfd
  obtain ⟨calleeEnv, heap', localBlocks, retBlock, hinit⟩ :=
    PL.Iris.initCallFrame_isSome_of_nodup σ₁.heap plFd argVals hlen hnodup
  have Hred : _root_.Iris.ProgramLogic.BaseStep.Reducible
      (PL.Iris.Expr.call fnName (PL.Iris.EctxItem.valExprs argVals), σ₁) :=
    ⟨[], .callWrap localBlocks retBlock plFd.retSz (PL.Iris.toRuntimeStmt calleeEnv plFd.body),
      { σ₁ with heap := heap' }, [], .callS rfl hfd hinit⟩
  iapply fupd_mask_intro Std.LawfulSet.empty_subset; iintro Hclose
  isplit
  · ipureintro; cases s with
    | NotStuck => exact _root_.Iris.ProgramLogic.EctxLanguage.primStep_reducible_of_baseStep_reducible Hred
    | MaybeStuck => trivial
  iintro !> %e₂ %σ₂ %efs %hprim _
  have hstep := _root_.Iris.ProgramLogic.EctxLanguage.baseStep_of_primStep_of_baseStep_reducible Hred hprim
  obtain ⟨rfl, rfl, rfl, rfl⟩ := (PL.Iris.HeadStep.callS rfl hfd hinit).deterministic hstep
  imod Hclose with -
  imod PL.Iris.plStateInterp_initCallFrame hinit $$ Hσ
    with ⟨%paramBlocks, %localBlocks', %hinfo, Hσ', Hret_sz, Hret_sl, Hbvs⟩
  rcases hinfo with ⟨rfl, hlen_p, hlen_l⟩
  have henv := LLBC.Iris.initCallFrame_calleeEnv hinit hlen_p
  imodintro; simp only [List.length_nil, Nat.add_zero, Algebra.BigOpL.bigOpL_nil]
  iframe Hσ'; iapply sep_emp.mpr
  iapply Hbody $$ %calleeEnv %paramBlocks %localBlocks' %retBlock
    %(⟨hlen_p, hlen_l, henv⟩) Hret_sz Hret_sl Hbvs Hth

private theorem progFnSpecsNested_congr_mspecs {hlc : HasLC} {st : Stuckness} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] {Eff : LeanDev.ITree.Effect}
    (inst₁ inst₂ : LeanDev.ITree.Iris.HasMagicSpecs GF Eff)
    (hm : inst₁.mspecs = inst₂.mspecs) (γt : LLBC.ThreadId) (E : CoPset)
    (prog : LLBCSharp.Prog) (fnEnv : LLBCSharp.FnEnv Eff) :
    @LLBCSharp.IrisWP.ProgFnSpecsNested hlc GF _ Eff inst₁ γt st E prog fnEnv =
    @LLBCSharp.IrisWP.ProgFnSpecsNested hlc GF _ Eff inst₂ γt st E prog fnEnv := by
  cases inst₁ with | mk ms₁ p₁ =>
  cases inst₂ with | mk ms₂ p₂ =>
  dsimp only at hm; subst hm
  unfold LLBCSharp.IrisWP.ProgFnSpecsNested
  congr 2

/-- Thread- and mask-quantified Stage 2b DAG whole-program Löb fixpoint combining safe functions
    (via `SafeFnBodySoundNestedProp`) and externally verified `PL` functions (`ExternFnBodySoundNested`)
    under `ExternFunNested.WellFormedDag`. -/
theorem linkedProgNested_fnSpecs_quant_sound_dag {hlc : HasLC} {st : Stuckness}
    {GF : BundledGFunctors} [LLBC.Iris.LLBCBaseGS hlc GF]
    {Eff : LeanDev.ITree.Effect} {lp : LinkedProgNested Eff}
    (MSpecs : LLBC.ThreadId → LeanDev.ITree.Iris.MagicSpecs GF Eff)
    (_hnodup : (lp.allSigs.map (·.name)).Nodup)
    (hext_wf : ∀ ef ∈ lp.externFuns, ef.WellFormedDag)
    (hbc : ∀ fd ∈ lp.safeFuns, ∃ f_sem, lp.fnEnv fd.decl.name = some f_sem ∧
      BorrowChecksSafeNested lp.toSymbolicProg lp.fnEnv fd.toSymbolicFunDecl f_sem)
    (hsafe_sound : SafeFnBodySoundNestedProp st GF lp MSpecs)
    (hext_sound : ∀ ef ∈ lp.externFuns, ExternFnBodySoundNested st MSpecs lp ef) :
    let _ : LLBC.Iris.LLBCGS hlc GF := lpNestedGS lp;
    ⊢@{IProp GF}
      LLBC.Iris.ownPLProg lp.toPLProg -∗
      □ (∀ (γt : LLBC.ThreadId) (E : CoPset), ⌜↑LLBC.Iris.syncN ⊆ E⌝ -∗
        @LLBCSharp.IrisWP.ProgFnSpecsNested hlc GF _ Eff { mspecs := MSpecs γt }
          γt st E lp.toSymbolicProg lp.fnEnv) := by
  letI : LLBC.Iris.LLBCGS hlc GF := lpNestedGS lp
  have hregions : ∀ fn fd_s, lp.toSymbolicProg.findFun? fn = some fd_s → fd_s.regions.Nodup := by
    intro fn fd_s hf
    simp only [LinkedProgNested.toSymbolicProg, LLBCSharp.Prog.findFun?, List.find?_append] at hf
    cases hsafe : lp.safeFuns.toSymbolicProg.find? (fun d => d.name == fn) with
    | some fd_sym =>
      rw [hsafe, Option.some_or] at hf; cases hf
      obtain ⟨fd, hmem, _, rfl⟩ := findFun?_safe_of_find?_symbolic hsafe
      obtain ⟨f_sem, _, hbc_fd⟩ := hbc fd hmem
      exact hbc_fd.nodup_regions
    | none =>
      rw [hsafe, Option.none_or] at hf
      obtain ⟨ef, hef_mem, _, rfl⟩ := find_externFun_stub hf
      exact (hext_wf ef hef_mem).2.1
  iintro #Hprog
  iloeb as IH
  iintro !> %γt %E %hsub
  letI : LeanDev.ITree.Iris.HasMagicSpecs GF Eff := { mspecs := MSpecs γt }
  unfold LLBCSharp.IrisWP.ProgFnSpecsNested LLBC.Iris.LAllFnSpecs
  iintro %i Hpre
  have hi_find := i.hfd
  simp only [LinkedProgNested.toSymbolicProg, LLBCSharp.Prog.findFun?, List.find?_append] at hi_find
  cases hsafe : lp.safeFuns.toSymbolicProg.find? (fun d => d.name == i.fnName) with
  | some fd_sym =>
    rw [hsafe, Option.some_or] at hi_find; cases hi_find
    obtain ⟨fd, hmem, _, hi_fd⟩ := findFun?_safe_of_find?_symbolic hsafe
    obtain ⟨f_sem, hfind_sem_fd, hbc_fd⟩ := hbc fd hmem
    have hi_nm : i.fd.name = i.fnName :=
      beq_iff_eq.mp (by simpa using List.find?_some i.hfd)
    have hnm : i.fnName = fd.decl.name := by rw [← hi_nm, hi_fd]; rfl
    have hp_len : (PL.compileFunDecl fd.decl).params.length = i.arg_pls.length := by
      have h1 : (PL.compileFunDecl fd.decl).params.length =
          fd.toSymbolicFunDecl.params.length := by
        simp [PL.compileFunDecl, LLBCSharp.SafeFunDecl.toSymbolicFunDecl, LLBCSharp.toSymbolicFunDecl]
      exact h1.trans (hi_fd ▸ i.hlen_pls.symm)
    have hnd_pl := hbc_fd.nodup_plCompileFunDecl
    ihave #Hfn := LLBC.Iris.ownPLProg_lookup lp.toPLProg (mem_toPLProg_of_safe lp hmem) $$ Hprog
    have hfn_name : (PL.compileFunDecl fd.decl).name = i.fnName := hnm.symm
    have Hfn_rw : ((PL.compileFunDecl fd.decl).name ↦fn PL.compileFunDecl fd.decl) ⊢@{IProp GF}
        (i.fnName ↦llbc_fn fd.decl) := by rw [hfn_name]; exact .rfl
    ihave #Hfn' : (i.fnName ↦llbc_fn fd.decl) $$ []
    · iapply Hfn_rw; iexact Hfn
    dsimp only [LLBCSharp.IrisWP.funSpecFnNested, LLBCSharp.IrisWP.funSpecArgsNested]
    iapply (LLBC.Iris.lwp_call_invoke hp_len hnd_pl) $$ Hfn'
    unfold LLBCSharp.IrisWP.funSpecPreNested
    icases Hpre with ⟨%f_sem', %hmeta, Hargs, Htoks, Hwp⟩
    iintro !> %calleeEnv %paramBlocks %localBlocks' %retBlock %hframe Hret_sz Hret_sl Hblocks
    ihave #IH_γt : □ LLBCSharp.IrisWP.ProgFnSpecsNested γt st E lp.toSymbolicProg lp.fnEnv $$ []
    · iintro !>; unfold LLBCSharp.IrisWP.ProgFnSpecsNested LLBC.Iris.LAllFnSpecs
      iintro %j Hpre_j; dsimp only [LLBCSharp.IrisWP.funSpecFnNested, LLBCSharp.IrisWP.funSpecArgsNested]
      iapply IH $$ %γt %E [//] %j
      irevert Hpre_j; unfold LLBCSharp.IrisWP.funSpecPreNested; iintro $
    have hsound := hsafe_sound γt E hsub hregions hmem hi_fd (hnm.symm ▸ hfind_sem_fd) hbc_fd
    rw [show LLBC.Iris.toRuntimeStmt calleeEnv fd.decl.body =
        PL.Iris.toRuntimeStmt calleeEnv (PL.compileFunDecl fd.decl).body from rfl]
    iapply hsound $$ IH_γt [Hargs Htoks Hwp] %calleeEnv %paramBlocks %localBlocks' %retBlock
      %hframe Hret_sz Hret_sl Hblocks
    unfold LLBCSharp.IrisWP.funSpecPreBodyNested
    iexists f_sem'; isplit; · ipureintro; exact hmeta
    isplitl [Hargs]; · iexact Hargs
    isplitl [Htoks]; · iexact Htoks
    iexact Hwp
  | none =>
    rw [hsafe, Option.none_or] at hi_find
    obtain ⟨ef, hef_mem, hfn_eq, hi_fd⟩ := find_externFun_stub hi_find
    have hpl_match := (hext_wf ef hef_mem).1
    have hp_len : ef.plDecl.params.length = i.arg_pls.length := by
      have hps : ef.toSymbolicStub.params.length = ef.sig.params.length := by
        simp [ExternFunNested.toSymbolicStub]
      exact hpl_match.2.1.trans (hps.symm.trans (hi_fd ▸ i.hlen_pls.symm))
    ihave #Hfn := LLBC.Iris.ownPLProg_lookup lp.toPLProg (mem_toPLProg_of_extern lp hef_mem) $$ Hprog
    have hfn_name : ef.plDecl.name = i.fnName := hpl_match.1.trans hfn_eq
    ihave #Hfn' : (i.fnName ↦fn ef.plDecl) $$ []
    · rw [← hfn_name]; iexact Hfn
    dsimp only [LLBCSharp.IrisWP.funSpecFnNested, LLBCSharp.IrisWP.funSpecArgsNested]
    iapply (lwp_pl_call_invoke_env hp_len hpl_match.2.2.2) $$ Hfn'
    unfold LLBCSharp.IrisWP.funSpecPreNested
    icases Hpre with ⟨%f_sem', %hmeta, Hargs, Htoks, Hwp⟩
    iintro !> %calleeEnv %paramBlocks %localBlocks' %retBlock %hframe Hret_sz Hret_sl Hblocks
    have hext := hext_sound ef hef_mem γt E hsub i hfn_eq.symm hi_fd
    iapply hext $$ Hprog [] [Hargs Htoks Hwp] %calleeEnv %paramBlocks %localBlocks' %retBlock
      %hframe Hret_sz Hret_sl Hblocks
    · iintro !> %γt' %E' %hsub'; unfold LLBCSharp.IrisWP.ProgFnSpecsNested LLBC.Iris.LAllFnSpecs
      iintro %j Hpre_j; dsimp only [LLBCSharp.IrisWP.funSpecFnNested, LLBCSharp.IrisWP.funSpecArgsNested]
      iapply IH $$ %γt' %E' [//] %j
      irevert Hpre_j; unfold LLBCSharp.IrisWP.funSpecPreNested; iintro $
    unfold LLBCSharp.IrisWP.funSpecPreBodyNested
    iexists f_sem'; isplit; · ipureintro; exact hmeta
    isplitl [Hargs]; · iexact Hargs
    isplitl [Htoks]; · iexact Htoks
    iexact Hwp

/-- Thread- and mask-quantified Stage 1b whole-program Löb fixpoint combining safe functions
    (via `SafeFnBodySoundNestedProp`, covering both `BorrowChecksSem` and `BorrowChecksSemNested`)
    and externally verified `PL` functions (`ExternFnBodySoundNested`). -/
theorem linkedProgNested_fnSpecs_quant_sound {hlc : HasLC} {st : Stuckness}
    {GF : BundledGFunctors} [LLBC.Iris.LLBCBaseGS hlc GF]
    {Eff : LeanDev.ITree.Effect} {lp : LinkedProgNested Eff}
    (MSpecs : LLBC.ThreadId → LeanDev.ITree.Iris.MagicSpecs GF Eff)
    (hnodup : (lp.allSigs.map (·.name)).Nodup)
    (hext_wf : ∀ ef ∈ lp.externFuns, ef.WellFormed)
    (hbc : ∀ fd ∈ lp.safeFuns, ∃ f_sem, lp.fnEnv fd.decl.name = some f_sem ∧
      BorrowChecksSafeNested lp.toSymbolicProg lp.fnEnv fd.toSymbolicFunDecl f_sem)
    (hsafe_sound : SafeFnBodySoundNestedProp st GF lp MSpecs)
    (hext_sound : ∀ ef ∈ lp.externFuns, ExternFnBodySoundNested st MSpecs lp ef) :
    let _ : LLBC.Iris.LLBCGS hlc GF := lpNestedGS lp;
    ⊢@{IProp GF}
      LLBC.Iris.ownPLProg lp.toPLProg -∗
      □ (∀ (γt : LLBC.ThreadId) (E : CoPset), ⌜↑LLBC.Iris.syncN ⊆ E⌝ -∗
        @LLBCSharp.IrisWP.ProgFnSpecsNested hlc GF _ Eff { mspecs := MSpecs γt }
          γt st E lp.toSymbolicProg lp.fnEnv) :=
  linkedProgNested_fnSpecs_quant_sound_dag MSpecs hnodup
    (fun ef h => (hext_wf ef h).to_wellFormedDag) hbc hsafe_sound hext_sound

/-- Fixed-`(γt, E, MSpecs)` specialization of `linkedProgNested_fnSpecs_quant_sound_dag`. -/
theorem linkedProgNested_fnSpecs_sound_dag {hlc : HasLC} {γt : LLBC.ThreadId} {st : Stuckness}
    {E : CoPset} {GF : BundledGFunctors} [LLBC.Iris.LLBCBaseGS hlc GF]
    (hsub : ↑LLBC.Iris.syncN ⊆ E)
    {Eff : LeanDev.ITree.Effect} {lp : LinkedProgNested Eff}
    [instM : LeanDev.ITree.Iris.HasMagicSpecs GF Eff]
    (hnodup : (lp.allSigs.map (·.name)).Nodup)
    (hext_wf : ∀ ef ∈ lp.externFuns, ef.WellFormedDag)
    (hbc : ∀ fd ∈ lp.safeFuns, ∃ f_sem, lp.fnEnv fd.decl.name = some f_sem ∧
      BorrowChecksSafeNested lp.toSymbolicProg lp.fnEnv fd.toSymbolicFunDecl f_sem)
    (hsafe_sound : SafeFnBodySoundNestedProp st GF lp (fun _ => instM.mspecs))
    (hext_sound : ∀ ef ∈ lp.externFuns, ExternFnBodySoundNested st (fun _ => instM.mspecs) lp ef) :
    let _ : LLBC.Iris.LLBCGS hlc GF := lpNestedGS lp;
    ⊢@{IProp GF}
      LLBC.Iris.ownPLProg lp.toPLProg -∗
      □ @LLBCSharp.IrisWP.ProgFnSpecsNested hlc GF _ Eff
          { mspecs := instM.mspecs, pureShr := instM.pureShr } γt st E lp.toSymbolicProg lp.fnEnv := by
  letI : LLBC.Iris.LLBCGS hlc GF := lpNestedGS lp
  iintro #Hprog
  ihave #Hq := linkedProgNested_fnSpecs_quant_sound_dag (st := st) (fun _ => instM.mspecs)
    hnodup hext_wf hbc hsafe_sound hext_sound $$ Hprog
  iintro !>
  rw [progFnSpecsNested_congr_mspecs { mspecs := instM.mspecs, pureShr := instM.pureShr }
    { mspecs := instM.mspecs } rfl]
  iapply Hq $$ %γt %E %hsub

/-- Fixed-`(γt, E, MSpecs)` specialization of `linkedProgNested_fnSpecs_quant_sound`. -/
theorem linkedProgNested_fnSpecs_sound {hlc : HasLC} {γt : LLBC.ThreadId} {st : Stuckness}
    {E : CoPset} {GF : BundledGFunctors} [LLBC.Iris.LLBCBaseGS hlc GF]
    (hsub : ↑LLBC.Iris.syncN ⊆ E)
    {Eff : LeanDev.ITree.Effect} {lp : LinkedProgNested Eff}
    [instM : LeanDev.ITree.Iris.HasMagicSpecs GF Eff]
    (hnodup : (lp.allSigs.map (·.name)).Nodup)
    (hext_wf : ∀ ef ∈ lp.externFuns, ef.WellFormed)
    (hbc : ∀ fd ∈ lp.safeFuns, ∃ f_sem, lp.fnEnv fd.decl.name = some f_sem ∧
      BorrowChecksSafeNested lp.toSymbolicProg lp.fnEnv fd.toSymbolicFunDecl f_sem)
    (hsafe_sound : SafeFnBodySoundNestedProp st GF lp (fun _ => instM.mspecs))
    (hext_sound : ∀ ef ∈ lp.externFuns, ExternFnBodySoundNested st (fun _ => instM.mspecs) lp ef) :
    let _ : LLBC.Iris.LLBCGS hlc GF := lpNestedGS lp;
    ⊢@{IProp GF}
      LLBC.Iris.ownPLProg lp.toPLProg -∗
      □ @LLBCSharp.IrisWP.ProgFnSpecsNested hlc GF _ Eff
          { mspecs := instM.mspecs, pureShr := instM.pureShr } γt st E lp.toSymbolicProg lp.fnEnv :=
  linkedProgNested_fnSpecs_sound_dag hsub hnodup
    (fun ef h => (hext_wf ef h).to_wellFormedDag) hbc hsafe_sound hext_sound

/-! ## 4b. `Stage1bSound` Discharge of `SafeFnBodySoundNestedProp` -/

private theorem flat_hasNestedMut_of_sig {fd : LLBCSharp.FunDecl}
    (hwf : fd.regionsStaticWF = Bool.true)
    (hself : LLBCSharp.hasSelfNestedMut fd.params fd.retTy = Bool.false)
    (hne : LLBCSharp.nestedInnerRegionsOf fd.regions (fd.params.map Prod.snd) fd.retTy = []) :
    (fd.params.map Prod.snd).all (fun τ => !τ.hasNestedMut) = Bool.true ∧
    fd.retTy.hasNestedMut = Bool.false := by
  have hni : fd.nestedInnerRegions = [] := by
    change fd.regions.filter (fun ρ => LLBCSharp.isNestedInnerRegion fd.params fd.retTy ρ) = []
    rw [← LLBCSharp.IrisWP.nestedInnerRegionsOf_eq]
    exact hne
  obtain ⟨hnn_p, hnn_r⟩ :=
    LLBCSharp.IrisWP.hasNestedMut_eq_false_of_nestedInnerRegions_nil hni hwf hself
  refine ⟨?_, hnn_r⟩
  rw [List.all_eq_true]
  intro τ hτ
  obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hτ
  simp [hnn_p p hp]

private theorem BorrowChecksSafeNested.sig_facts {Eff : LeanDev.ITree.Effect}
    {prog : LLBCSharp.Prog} {fnEnv : LLBCSharp.FnEnv Eff}
    {fd : LLBCSharp.FunDecl} {fSem : LLBCSharp.FnSem Eff}
    (h : BorrowChecksSafeNested prog fnEnv fd fSem) :
    fd.regions.Nodup ∧
    fd.regionsStaticWF = Bool.true ∧
    LLBCSharp.hasSelfNestedMut fd.params fd.retTy = Bool.false := by
  rcases h with ⟨_, _, _, _, _, _, _, hinit, _, _, hwf, _, _, _⟩ |
      ⟨_, _, _, _, _, _, _, hinit, _, _, hwf, _, _⟩ |
      ⟨_, _, _, _, _, _, _, _, hinit, _, _, hwf, _, _⟩
  · exact ⟨LLBCSharp.IrisWP.InitSym.nodup_regions hinit, hwf, hinit.hasSelfNestedMut_false⟩
  · exact ⟨LLBCSharp.IrisWP.InitSym.nodup_regions hinit, hwf, hinit.hasSelfNestedMut_false⟩
  · exact ⟨LLBCSharp.InitSymDag.nodup_regions hinit, hwf,
      LLBCSharp.InitSymDag.hasSelfNestedMut_false hinit⟩

private theorem nestedBackInDataTysList_eq_map_of_flat (fd : LLBCSharp.FunDecl)
    (hnested : fd.nestedInnerRegions = []) :
    fd.nestedBackInDataTysList = fd.regions.map (fun ρ => fd.retTy.mutBorrowDataTysAt ρ) := by
  have hfilt : fd.regions.filter (fun ρ => LLBCSharp.isNestedInnerRegion fd.params fd.retTy ρ) = [] :=
    hnested
  have hfalse : ∀ ρ ∈ fd.regions, LLBCSharp.isNestedInnerRegion fd.params fd.retTy ρ = Bool.false := by
    intro ρ hρ
    cases h : LLBCSharp.isNestedInnerRegion fd.params fd.retTy ρ with
    | false => rfl
    | true =>
      have hm : ρ ∈ fd.regions.filter (fun r => LLBCSharp.isNestedInnerRegion fd.params fd.retTy r) :=
        List.mem_filter.mpr ⟨hρ, h⟩
      rw [hfilt] at hm
      cases hm
  dsimp only [LLBCSharp.FunDecl.nestedBackInDataTysList]
  have go : ∀ rs : List LLBCSharp.RegionVar,
      (∀ ρ ∈ rs, LLBCSharp.isNestedInnerRegion fd.params fd.retTy ρ = Bool.false) →
      (rs.flatMap fun ρ =>
        if LLBCSharp.isNestedInnerRegion fd.params fd.retTy ρ then
          [fd.pipeInDataTysAt ρ, fd.mainInDataTysAt ρ]
        else
          [fd.retTy.mutBorrowDataTysAt ρ]) =
      rs.map (fun ρ => fd.retTy.mutBorrowDataTysAt ρ) := by
    intro rs hrs
    induction rs with
    | nil => rfl
    | cons r rs ih =>
      simp only [List.flatMap_cons, List.map_cons,
        hrs r List.mem_cons_self, Bool.false_eq_true, ↓reduceIte,
        List.cons_append, List.nil_append]
      exact congrArg (List.cons _) (ih fun ρ hρ => hrs ρ (List.mem_cons_of_mem _ hρ))
  exact go fd.regions hfalse

private theorem finalContNestedITree_eq_finalContITree_of_flat {E : LeanDev.ITree.Effect}
    (fd : LLBCSharp.FunDecl) (absIds : List LLBCSharp.AbsId) (Ω₁ : LLBCSharp.State)
    (hnested : fd.nestedInnerRegions = []) :
    LLBCSharp.finalContNestedITree (E := E) fd absIds Ω₁ = LLBCSharp.finalContITree fd absIds := by
  funext ρ
  have hempty : fd.nestedInnerRegions.isEmpty = Bool.true := by simp [hnested]
  have hnorm : ∀ backs : List (LLBCSharp.BackClosure E),
      LLBCSharp.normalizeFinalBacksNested fd backs = LLBCSharp.normalizeFinalBacks fd backs := by
    intro backs
    dsimp only [LLBCSharp.normalizeFinalBacksNested, LLBCSharp.normalizeFinalBacks]
    rw [nestedBackInDataTysList_eq_map_of_flat fd hnested, List.length_map]
    have hzip : ∀ (rs : List LLBCSharp.RegionVar) (bs : List (LLBCSharp.BackClosure E)),
        ((rs.map fun r => fd.retTy.mutBorrowDataTysAt r).zip bs).map
          (fun (inTys, b) => LLBCSharp.normalizeBackIn inTys b) =
        (rs.zip bs).map (fun (r, b) => LLBCSharp.normalizeBackIn (fd.retTy.mutBorrowDataTysAt r) b) := by
      intro rs bs
      induction rs generalizing bs with
      | nil => rfl
      | cons r rs ih =>
        cases bs with
        | nil => rfl
        | cons b bs =>
          simp only [List.map_cons, List.zip_cons_cons, ih bs]
    split
    · exact hzip fd.regions backs
    · rfl
  simp only [LLBCSharp.finalContNestedITree, LLBCSharp.finalContITree,
    LLBCSharp.adaptFinalBacksNested, hempty, ↓reduceIte, hnorm]

private theorem nestedBackInDataTysPanicList_eq_map_of_flat (fd : LLBCSharp.FunDecl)
    (hnested : fd.nestedInnerRegions = []) :
    fd.nestedBackInDataTysPanicList = fd.regions.map (fun _ => []) := by
  have hfilt : fd.regions.filter (fun ρ => LLBCSharp.isNestedInnerRegion fd.params fd.retTy ρ) = [] :=
    hnested
  have hfalse : ∀ ρ ∈ fd.regions, LLBCSharp.isNestedInnerRegion fd.params fd.retTy ρ = Bool.false := by
    intro ρ hρ
    cases h : LLBCSharp.isNestedInnerRegion fd.params fd.retTy ρ with
    | false => rfl
    | true =>
      have hm : ρ ∈ fd.regions.filter (fun r => LLBCSharp.isNestedInnerRegion fd.params fd.retTy r) :=
        List.mem_filter.mpr ⟨hρ, h⟩
      rw [hfilt] at hm
      cases hm
  dsimp only [LLBCSharp.FunDecl.nestedBackInDataTysPanicList]
  have go : ∀ rs : List LLBCSharp.RegionVar,
      (∀ ρ ∈ rs, LLBCSharp.isNestedInnerRegion fd.params fd.retTy ρ = Bool.false) →
      (rs.flatMap fun ρ =>
        if LLBCSharp.isNestedInnerRegion fd.params fd.retTy ρ then
          [fd.pipeInDataTysPanicAt ρ, fd.mainInDataTysPanicAt ρ]
        else
          [[]]) =
      rs.map (fun _ => []) := by
    intro rs hrs
    induction rs with
    | nil => rfl
    | cons r rs ih =>
      simp only [List.flatMap_cons, List.map_cons,
        hrs r List.mem_cons_self, Bool.false_eq_true, ↓reduceIte,
        List.cons_append, List.nil_append]
      exact congrArg (List.cons _) (ih fun ρ hρ => hrs ρ (List.mem_cons_of_mem _ hρ))
  exact go fd.regions hfalse

private theorem finalContNestedPanicITree_eq_finalContPanicITree_of_flat {E : LeanDev.ITree.Effect}
    (fd : LLBCSharp.FunDecl) (absIds : List LLBCSharp.AbsId) (Ω₁_p : LLBCSharp.State)
    (hnested : fd.nestedInnerRegions = []) :
    LLBCSharp.finalContNestedPanicITree (E := E) fd absIds Ω₁_p =
      LLBCSharp.finalContPanicITree fd absIds := by
  funext ρ
  have hempty : fd.nestedInnerRegions.isEmpty = Bool.true := by simp [hnested]
  have hnorm : ∀ backs : List (LLBCSharp.BackClosure E),
      LLBCSharp.normalizeFinalBacksNestedPanic fd backs =
        LLBCSharp.normalizeFinalBacksPanic fd backs := by
    intro backs
    dsimp only [LLBCSharp.normalizeFinalBacksNestedPanic, LLBCSharp.normalizeFinalBacksPanic]
    rw [nestedBackInDataTysPanicList_eq_map_of_flat fd hnested, List.length_map]
    have hzip : ∀ (rs : List LLBCSharp.RegionVar) (bs : List (LLBCSharp.BackClosure E)),
        bs.length = rs.length →
        ((rs.map fun _ => ([] : List LLBCSharp.DataTy)).zip bs).map
          (fun (inTys, b) => LLBCSharp.normalizeBackIn inTys b) =
        bs.map (LLBCSharp.normalizeBackIn []) := by
      intro rs bs hlen
      induction rs generalizing bs with
      | nil => cases bs <;> simp at hlen ⊢
      | cons r rs ih =>
        cases bs with
        | nil => simp at hlen
        | cons b bs =>
          simp only [List.map_cons, List.zip_cons_cons, ih bs (Nat.succ.inj hlen)]
    split
    · next hlen => exact hzip fd.regions backs hlen
    · rfl
  simp only [LLBCSharp.finalContNestedPanicITree, LLBCSharp.finalContPanicITree,
    LLBCSharp.adaptFinalBacksNestedPanic, hempty, ↓reduceIte, hnorm]

private theorem borrowChecksSemNested_to_borrowChecksSem_of_flat {Eff : LeanDev.ITree.Effect}
    {prog : LLBCSharp.Prog} {fnEnv : LLBCSharp.FnEnv Eff}
    {fd : LLBCSharp.FunDecl} {fSem : LLBCSharp.FnSem Eff}
    (hnested : fd.nestedInnerRegions = [])
    (h : LLBCSharp.BorrowChecksSemNested prog fnEnv fd fSem) :
    LLBCSharp.BorrowChecksSem prog fnEnv fd fSem := by
  rcases h with ⟨absIds, A_ext, paramVals, Ω₀, S, K, e_body, hinit, heval, hlen,
    hwf, hsem_eq, hexit⟩
  have hΩ₀_ids : (Ω₀.abs.filter (!·.isStatic)).map LLBCSharp.RegionAbs.absId = absIds := by
    cases hinit with
    | mk hlenAbs _ _ _ _ _ hA_in _ _ _ _ _ _ hnoStaticReg _ =>
      have go : ∀ (xs : List LLBCSharp.AbsId) (ys : List LLBCSharp.RegionVar)
          (f : LLBCSharp.AbsId × LLBCSharp.RegionVar → LLBCSharp.RegionAbs),
          (∀ p, (f p).absId = p.1) → (∀ p, (f p).regions = [p.2]) →
          (∀ ρ ∈ ys, ρ ≠ LLBCSharp.staticRegion) → xs.length = ys.length →
          (((xs.zip ys).map f).filter (!·.isStatic)).map LLBCSharp.RegionAbs.absId = xs := by
        intro xs ys f hf hr hns hl
        rw [List.filter_eq_self.mpr fun A hA => by
          obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hA
          rw [LLBCSharp.IrisWP.isStatic_false_of_regions_singleton_ne (hr p)
            (hns p.2 (List.of_mem_zip hp).2)]
          rfl]
        induction xs generalizing ys with
        | nil => cases ys <;> simp at hl ⊢
        | cons x xs ih =>
          cases ys with
          | nil => simp at hl
          | cons y ys =>
            simp only [List.zip_cons_cons, List.map_cons, hf, List.cons.injEq, true_and]
            exact ih ys (fun ρ hρ => hns ρ (List.mem_cons_of_mem _ hρ)) (by simpa using hl)
      rw [LLBCSharp.FunDecl.initSymState_abs, hA_in, List.filter_append,
        LLBCSharp.IrisWP.mkStaticOutAbs_filter_not_isStatic, List.append_nil]
      exact go absIds fd.regions _ (fun _ => rfl) (fun _ => rfl)
        (fun _ hρ => LLBCSharp.IrisWP.ne_staticRegion_of_mem_regions hnoStaticReg hρ) hlenAbs
    | mkNested hne => exact absurd hnested hne
  refine ⟨absIds, A_ext, paramVals, Ω₀, S, K, e_body, hinit, heval, hlen, hwf, hsem_eq,
    fun idx hi => ?_, hnested⟩
  rcases hexit idx hi with ⟨Ω', Ω₁_p, hs, hfin_p, hrel_p⟩ | ⟨Ω', Ω₁, hs, hfin, hrel⟩
  · refine .inl ⟨Ω', Ω₁_p, hs, hfin_p, ?_⟩
    rw [hΩ₀_ids, finalContNestedPanicITree_eq_finalContPanicITree_of_flat fd absIds Ω₁_p hnested] at hrel_p
    exact hrel_p
  · refine .inr ⟨Ω', Ω₁, hs, hfin, ?_⟩
    rw [hΩ₀_ids, finalContNestedITree_eq_finalContITree_of_flat fd absIds Ω₁ hnested] at hrel
    exact hrel

private theorem linkedProgNested_progWF_core {Eff : LeanDev.ITree.Effect} {lp : LinkedProgNested Eff}
    (hext_wf : ∀ ef ∈ lp.externFuns, ef.WellFormedDag)
    (hbc : ∀ fd ∈ lp.safeFuns, ∃ f_sem, lp.fnEnv fd.decl.name = some f_sem ∧
      BorrowChecksSafeNested lp.toSymbolicProg lp.fnEnv fd.toSymbolicFunDecl f_sem)
    (hsafe_nr : ∀ fd ∈ lp.safeFuns,
      (LLBCSharp.nestedInnerRegionsOf fd.toSymbolicFunDecl.regions
          (fd.toSymbolicFunDecl.params.map Prod.snd) fd.toSymbolicFunDecl.retTy ≠ [] →
        (fd.toSymbolicFunDecl.params.map Prod.snd).all LLBCSharp.Ty.noRefInRef = Bool.true) ∧
      (fd.toSymbolicFunDecl.nestedInnerRegionsDag ≠ [] →
        (fd.toSymbolicFunDecl.params.map Prod.snd).all LLBCSharp.Ty.noRefInRef = Bool.true)) :
    ∀ (fn : LLBCSharp.FunName) (fd_s : LLBCSharp.FunDecl),
      lp.toSymbolicProg.findFun? fn = some fd_s →
      fd_s.regions.Nodup ∧
      (∀ p ∈ fd_s.params, ∀ ρ ∈ p.2.nonStaticRegions, ρ ∈ fd_s.regions) ∧
      (∀ ρ ∈ fd_s.retTy.nonStaticRegions, ρ ∈ fd_s.regions) ∧
      (LLBCSharp.nestedInnerRegionsOf fd_s.regions (fd_s.params.map Prod.snd) fd_s.retTy = [] →
        (fd_s.params.map Prod.snd).all (fun τ => !τ.hasNestedMut) = Bool.true ∧
        fd_s.retTy.hasNestedMut = Bool.false) ∧
      (LLBCSharp.nestedInnerRegionsOf fd_s.regions (fd_s.params.map Prod.snd) fd_s.retTy ≠ [] →
        (fd_s.params.map Prod.snd).all LLBCSharp.Ty.noRefInRef = Bool.true) ∧
      (fd_s.nestedInnerRegionsDag ≠ [] →
        (fd_s.params.map Prod.snd).all LLBCSharp.Ty.noRefInRef = Bool.true) := by
  intro fn fd_s hf
  simp only [LinkedProgNested.toSymbolicProg, LLBCSharp.Prog.findFun?, List.find?_append] at hf
  cases hsafe : lp.safeFuns.toSymbolicProg.find? (fun d => d.name == fn) with
  | some fd_sym =>
    rw [hsafe, Option.some_or] at hf; cases hf
    obtain ⟨fd, hmem, _, rfl⟩ := findFun?_safe_of_find?_symbolic hsafe
    obtain ⟨_, _, hbc_fd⟩ := hbc fd hmem
    obtain ⟨hnd, hwf, hself⟩ := hbc_fd.sig_facts
    obtain ⟨hnr, hnr_dag⟩ := hsafe_nr fd hmem
    exact ⟨hnd,
      LLBCSharp.FunDecl.regionsStaticWF_params_nonStaticRegions hwf,
      LLBCSharp.FunDecl.regionsStaticWF_ret_nonStaticRegions hwf,
      flat_hasNestedMut_of_sig hwf hself, hnr, hnr_dag⟩
  | none =>
    rw [hsafe, Option.none_or] at hf
    obtain ⟨ef, hef_mem, _, rfl⟩ := find_externFun_stub hf
    obtain ⟨_, hnd, hsig⟩ := hext_wf ef hef_mem
    obtain ⟨hwf, hself, hnr, hnr_dag, _⟩ := funDeclDagSigWF_spec hsig
    exact ⟨by simpa [ExternFunNested.toSymbolicStub] using hnd,
      LLBCSharp.FunDecl.regionsStaticWF_params_nonStaticRegions hwf,
      LLBCSharp.FunDecl.regionsStaticWF_ret_nonStaticRegions hwf,
      flat_hasNestedMut_of_sig hwf hself, hnr, hnr_dag⟩

private theorem linkedProgNested_progWF {Eff : LeanDev.ITree.Effect} {lp : LinkedProgNested Eff}
    (hext_wf : ∀ ef ∈ lp.externFuns, ef.WellFormed)
    (hsafe_sig : ∀ fd ∈ lp.safeFuns, funDeclNestedSigWF fd.toSymbolicFunDecl = Bool.true)
    (hbc : ∀ fd ∈ lp.safeFuns, ∃ f_sem, lp.fnEnv fd.decl.name = some f_sem ∧
      BorrowChecksSafeNested lp.toSymbolicProg lp.fnEnv fd.toSymbolicFunDecl f_sem) :
    ∀ (fn : LLBCSharp.FunName) (fd_s : LLBCSharp.FunDecl),
      lp.toSymbolicProg.findFun? fn = some fd_s →
      fd_s.regions.Nodup ∧
      (∀ p ∈ fd_s.params, ∀ ρ ∈ p.2.nonStaticRegions, ρ ∈ fd_s.regions) ∧
      (∀ ρ ∈ fd_s.retTy.nonStaticRegions, ρ ∈ fd_s.regions) ∧
      (LLBCSharp.nestedInnerRegionsOf fd_s.regions (fd_s.params.map Prod.snd) fd_s.retTy = [] →
        (fd_s.params.map Prod.snd).all (fun τ => !τ.hasNestedMut) = Bool.true ∧
        fd_s.retTy.hasNestedMut = Bool.false) ∧
      (LLBCSharp.nestedInnerRegionsOf fd_s.regions (fd_s.params.map Prod.snd) fd_s.retTy ≠ [] →
        (fd_s.params.map Prod.snd).all LLBCSharp.Ty.noRefInRef = Bool.true) ∧
      (fd_s.nestedInnerRegionsDag ≠ [] →
        (fd_s.params.map Prod.snd).all LLBCSharp.Ty.noRefInRef = Bool.true) := by
  refine linkedProgNested_progWF_core (fun ef h => (hext_wf ef h).to_wellFormedDag) hbc (fun fd hmem => ?_)
  obtain ⟨hwf, _, hself, hnr, _⟩ := funDeclNestedSigWF_spec (hsafe_sig fd hmem)
  refine ⟨hnr, fun hne => ?_⟩
  by_cases hempty :
      LLBCSharp.nestedInnerRegionsOf fd.toSymbolicFunDecl.regions
        (fd.toSymbolicFunDecl.params.map Prod.snd) fd.toSymbolicFunDecl.retTy = []
  · exact absurd (nestedInnerRegionsDag_eq_nil_of_nestedInnerRegionsOf_nil hwf hself hempty) hne
  · exact hnr hempty

private theorem linkedProgNested_dagProgWF {Eff : LeanDev.ITree.Effect} {lp : LinkedProgNested Eff}
    (hext_wf : ∀ ef ∈ lp.externFuns, ef.WellFormedDag)
    (hsafe_sig : ∀ fd ∈ lp.safeFuns, funDeclDagSigWF fd.toSymbolicFunDecl = Bool.true)
    (hbc : ∀ fd ∈ lp.safeFuns, ∃ f_sem, lp.fnEnv fd.decl.name = some f_sem ∧
      BorrowChecksSafeNested lp.toSymbolicProg lp.fnEnv fd.toSymbolicFunDecl f_sem) :
    ∀ (fn : LLBCSharp.FunName) (fd_s : LLBCSharp.FunDecl),
      lp.toSymbolicProg.findFun? fn = some fd_s →
      fd_s.regions.Nodup ∧
      (∀ p ∈ fd_s.params, ∀ ρ ∈ p.2.nonStaticRegions, ρ ∈ fd_s.regions) ∧
      (∀ ρ ∈ fd_s.retTy.nonStaticRegions, ρ ∈ fd_s.regions) ∧
      (LLBCSharp.nestedInnerRegionsOf fd_s.regions (fd_s.params.map Prod.snd) fd_s.retTy = [] →
        (fd_s.params.map Prod.snd).all (fun τ => !τ.hasNestedMut) = Bool.true ∧
        fd_s.retTy.hasNestedMut = Bool.false) ∧
      (LLBCSharp.nestedInnerRegionsOf fd_s.regions (fd_s.params.map Prod.snd) fd_s.retTy ≠ [] →
        (fd_s.params.map Prod.snd).all LLBCSharp.Ty.noRefInRef = Bool.true) ∧
      (fd_s.nestedInnerRegionsDag ≠ [] →
        (fd_s.params.map Prod.snd).all LLBCSharp.Ty.noRefInRef = Bool.true) := by
  refine linkedProgNested_progWF_core hext_wf hbc (fun fd hmem => ?_)
  obtain ⟨_, _, hnr, hnr_dag, _⟩ := funDeclDagSigWF_spec (hsafe_sig fd hmem)
  exact ⟨hnr, hnr_dag⟩

private theorem safeFnBodySoundNestedProp_core {hlc : HasLC} {st : Stuckness}
    {GF : BundledGFunctors} [LLBC.Iris.LLBCBaseGS hlc GF]
    {Eff : LeanDev.ITree.Effect} {lp : LinkedProgNested Eff}
    (MSpecs : LLBC.ThreadId → LeanDev.ITree.Iris.MagicSpecs GF Eff)
    (hprog_wf : ∀ (fn : LLBCSharp.FunName) (fd_s : LLBCSharp.FunDecl),
      lp.toSymbolicProg.findFun? fn = some fd_s →
      fd_s.regions.Nodup ∧
      (∀ p ∈ fd_s.params, ∀ ρ ∈ p.2.nonStaticRegions, ρ ∈ fd_s.regions) ∧
      (∀ ρ ∈ fd_s.retTy.nonStaticRegions, ρ ∈ fd_s.regions) ∧
      (LLBCSharp.nestedInnerRegionsOf fd_s.regions (fd_s.params.map Prod.snd) fd_s.retTy = [] →
        (fd_s.params.map Prod.snd).all (fun τ => !τ.hasNestedMut) = Bool.true ∧
        fd_s.retTy.hasNestedMut = Bool.false) ∧
      (LLBCSharp.nestedInnerRegionsOf fd_s.regions (fd_s.params.map Prod.snd) fd_s.retTy ≠ [] →
        (fd_s.params.map Prod.snd).all LLBCSharp.Ty.noRefInRef = Bool.true) ∧
      (fd_s.nestedInnerRegionsDag ≠ [] →
        (fd_s.params.map Prod.snd).all LLBCSharp.Ty.noRefInRef = Bool.true))
    (hflat_rem : ∀ fd ∈ lp.safeFuns,
      LLBCSharp.nestedInnerRegionsOf fd.toSymbolicFunDecl.regions
          (fd.toSymbolicFunDecl.params.map Prod.snd) fd.toSymbolicFunDecl.retTy = [] →
        fd.toSymbolicFunDecl.outlives = [] →
        fd.toSymbolicFunDecl.remSlotTys = [] ∧ fd.toSymbolicFunDecl.remEdgeSlotTys = []) :
    SafeFnBodySoundNestedProp st GF lp MSpecs := by
  letI : LLBC.Iris.LLBCGS hlc GF := lpNestedGS lp
  intro γt E hsub hregions fd f_sem i hmem hi_fd hfind_sem hbc_fd
  let instOrig : LeanDev.ITree.Iris.HasMagicSpecs GF Eff := { mspecs := MSpecs γt }
  let instBody : LeanDev.ITree.Iris.HasMagicSpecs GF Eff :=
    { mspecs := MSpecs γt
      pureShr := Bool.true }
  rw [LLBCSharp.IrisWP.progFnSpecsNested_congr_mspecs instOrig instBody rfl,
    LLBCSharp.IrisWP.funSpecPreBodyNested_congr_mspecs instOrig instBody rfl,
    show @LLBCSharp.IrisWP.funSpecPostNested hlc GF _ Eff instOrig γt E lp.toSymbolicProg i =
        @LLBCSharp.IrisWP.funSpecPostNested hlc GF _ Eff instBody γt E lp.toSymbolicProg i from
      funext fun w => LLBCSharp.IrisWP.funSpecPostNested_congr_mspecs instOrig instBody rfl γt E i w]
  letI : LeanDev.ITree.Iris.HasMagicSpecs GF Eff := instBody
  have runFlat :
      fd.toSymbolicFunDecl.nestedInnerRegions = [] →
      fd.toSymbolicFunDecl.outlives = [] →
      LLBCSharp.BorrowChecksSem lp.toSymbolicProg lp.fnEnv fd.toSymbolicFunDecl f_sem →
      ⊢@{IProp GF}
        □ LLBCSharp.IrisWP.ProgFnSpecsNested γt st E lp.toSymbolicProg lp.fnEnv -∗
        LLBCSharp.IrisWP.funSpecPreBodyNested γt E lp.fnEnv i -∗
        ∀ (calleeEnv : PL.Iris.VarEnv) (paramBlocks localBlocks' : List PL.BlockId) (retBlock : PL.BlockId),
          ⌜paramBlocks.length = i.arg_pls.length ∧
            localBlocks'.length = (PL.compileFunDecl fd.decl).locals.length ∧
            ∀ x : PL.Var, calleeEnv x = PL.lookupVarBlock
              ((PL.compileFunDecl fd.decl).params.zip paramBlocks ++
                ((PL.compileFunDecl fd.decl).retVar, retBlock) ::
                  ((PL.compileFunDecl fd.decl).locals.map Prod.fst).zip localBlocks') x⌝ -∗
          (retBlock ↦sz fd.decl.retTy.sizeof) -∗
          (⟨retBlock, 0⟩ ↦slice List.replicate fd.decl.retTy.sizeof PL.Cell.bot) -∗
          PL.Iris.ownBlocks (paramBlocks.zip i.arg_pls ++
            localBlocks'.zip ((PL.compileFunDecl fd.decl).locals.map fun p => List.replicate p.2 PL.Cell.bot)) -∗
          LLBC.Iris.LWP γt
            (PL.Iris.Expr.callWrap (paramBlocks ++ localBlocks') retBlock fd.decl.retTy.sizeof
              (PL.Iris.toRuntimeStmt calleeEnv (PL.compileFunDecl fd.decl).body))
            st E (LLBCSharp.IrisWP.funSpecPostNested γt E i) := by
    intro hflat hout hbc_flat
    obtain ⟨hrem_nil_sym, hrem_edge_nil_sym⟩ :=
      hflat_rem fd hmem (by rw [LLBCSharp.IrisWP.nestedInnerRegionsOf_eq]; exact hflat) hout
    have hsym_eq : fd.toSymbolicFunDecl = LLBCSharp.toSymbolicFunDecl fd.decl := by
      dsimp only [LLBCSharp.SafeFunDecl.toSymbolicFunDecl] at hrem_nil_sym hrem_edge_nil_sym ⊢
      rw [hrem_nil_sym, hrem_edge_nil_sym]; rfl
    have hi_fd' := hi_fd
    rw [hsym_eq] at hi_fd' hflat hbc_flat
    exact LLBCSharp.IrisWP.fn_body_sound_sym_flat_in_nested hsub
      (LLBCSharp.IrisWP.stage1b_stateRel_inv GF Eff)
      (LLBCSharp.IrisWP.stage1b_stmt_inv GF Eff lp.toSymbolicProg hprog_wf)
      hregions hi_fd' hfind_sem hflat hbc_flat (.inr rfl)
  rcases hbc_fd with hsem | hnest | ⟨hnot1b, hdag⟩
  · have hflat : fd.toSymbolicFunDecl.nestedInnerRegions = [] := by
      obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, hflat⟩ := hsem
      exact hflat
    have hout : fd.toSymbolicFunDecl.outlives = [] := by
      obtain ⟨_, _, _, _, _, _, _, hinit, _⟩ := hsem
      exact LLBCSharp.IrisWP.InitSym.outlives_eq_nil hinit
    exact runFlat hflat hout hsem
  · by_cases hflat : fd.toSymbolicFunDecl.nestedInnerRegions = []
    · have hout : fd.toSymbolicFunDecl.outlives = [] := by
        obtain ⟨_, _, _, _, _, _, _, hinit, _⟩ := hnest
        exact LLBCSharp.IrisWP.InitSym.outlives_eq_nil hinit
      exact runFlat hflat hout (borrowChecksSemNested_to_borrowChecksSem_of_flat hflat hnest)
    · exact LLBCSharp.IrisWP.stage1b_fn_body_sound_sym_nested hsub
        hprog_wf hi_fd hfind_sem hflat hnest rfl
  · exact LLBCSharp.IrisWP.stage1b_fn_body_sound_sym_dag hsub
      hprog_wf hi_fd hfind_sem hnot1b hdag rfl

/-- Stage 1b discharge of `SafeFnBodySoundNestedProp` via `Stage1bSound`
    (`stage1b_stateRel_inv`, `stage1b_stmt_inv`, `fn_body_sound_sym_flat_in_nested`,
    `stage1b_fn_body_sound_sym_nested`, `stage1b_fn_body_sound_sym_dag`) using per-function
    `instBody` (`pureShr := Bool.true`), under `hext_wf`, decidable `hsafe_sig`
    (`funDeclNestedSigWF`, checked by `decide`), and `hbc` (`BorrowChecksSafeNested`). -/
theorem safeFnBodySoundNestedProp_of_stage1b {hlc : HasLC} {st : Stuckness}
    {GF : BundledGFunctors} [LLBC.Iris.LLBCBaseGS hlc GF]
    {Eff : LeanDev.ITree.Effect} {lp : LinkedProgNested Eff}
    (MSpecs : LLBC.ThreadId → LeanDev.ITree.Iris.MagicSpecs GF Eff)
    (hext_wf : ∀ ef ∈ lp.externFuns, ef.WellFormed)
    (hsafe_sig : ∀ fd ∈ lp.safeFuns, funDeclNestedSigWF fd.toSymbolicFunDecl = Bool.true := by decide)
    (hbc : ∀ fd ∈ lp.safeFuns, ∃ f_sem, lp.fnEnv fd.decl.name = some f_sem ∧
      BorrowChecksSafeNested lp.toSymbolicProg lp.fnEnv fd.toSymbolicFunDecl f_sem) :
    SafeFnBodySoundNestedProp st GF lp MSpecs :=
  safeFnBodySoundNestedProp_core MSpecs (linkedProgNested_progWF hext_wf hsafe_sig hbc)
    (fun fd hmem hempty _ => (funDeclNestedSigWF_spec (hsafe_sig fd hmem)).2.2.2.2 hempty)

/-- Stage 2b DAG discharge of `SafeFnBodySoundNestedProp` via `Stage1bSound`
    using per-function `instBody` (`pureShr := Bool.true`), under `hext_wf`
    (`ExternFunNested.WellFormedDag`), decidable `hsafe_sig` (`funDeclDagSigWF`, checked by
    `decide`), and `hbc` (`BorrowChecksSafeNested`). -/
theorem safeFnBodySoundNestedProp_of_dag {hlc : HasLC} {st : Stuckness}
    {GF : BundledGFunctors} [LLBC.Iris.LLBCBaseGS hlc GF]
    {Eff : LeanDev.ITree.Effect} {lp : LinkedProgNested Eff}
    (MSpecs : LLBC.ThreadId → LeanDev.ITree.Iris.MagicSpecs GF Eff)
    (hext_wf : ∀ ef ∈ lp.externFuns, ef.WellFormedDag)
    (hsafe_sig : ∀ fd ∈ lp.safeFuns, funDeclDagSigWF fd.toSymbolicFunDecl = Bool.true := by decide)
    (hbc : ∀ fd ∈ lp.safeFuns, ∃ f_sem, lp.fnEnv fd.decl.name = some f_sem ∧
      BorrowChecksSafeNested lp.toSymbolicProg lp.fnEnv fd.toSymbolicFunDecl f_sem) :
    SafeFnBodySoundNestedProp st GF lp MSpecs :=
  safeFnBodySoundNestedProp_core MSpecs (linkedProgNested_dagProgWF hext_wf hsafe_sig hbc)
    (fun fd hmem hempty hout => (funDeclDagSigWF_spec (hsafe_sig fd hmem)).2.2.2.2 hempty hout)

/-! ## 5. Closed Entry-Point Transfer & Plain-Return Specialization -/

private theorem findSafe?_of_mem_of_nodup {prog : LLBCSharp.SafeProg}
    (hnodup : (prog.map fun s => s.decl.name).Nodup) {fd : LLBCSharp.SafeFunDecl} (hmem : fd ∈ prog) :
    prog.find? (fun s => s.decl.name == fd.decl.name) = some fd := by
  induction prog with
  | nil => cases hmem
  | cons d ds ih =>
    simp only [List.map_cons, List.nodup_cons] at hnodup
    rcases List.mem_cons.mp hmem with rfl | htl
    · simp
    · have hne : d.decl.name ≠ fd.decl.name := fun heq => hnodup.1 (heq ▸ List.mem_map_of_mem htl)
      simp only [List.find?_cons, beq_false_of_ne hne]
      exact ih hnodup.2 htl

private theorem findSig?_cases {Eff : LeanDev.ITree.Effect} {lp : LinkedProgNested Eff}
    {fn : LLBC.FunName} {sig : LLBC.FunSig}
    (hnodup : (lp.allSigs.map (·.name)).Nodup)
    (hfind : lp.findSig? fn = some sig) :
    sig.name = fn ∧
    ((∃ fd ∈ lp.safeFuns, lp.safeFuns.find? (fun s => s.decl.name == fn) = some fd ∧ fd.decl.sig = sig) ∨
     (∃ ef ∈ lp.externFuns, ef.sig = sig)) := by
  have hmem := List.mem_of_find?_eq_some hfind
  have hnm : sig.name = fn := beq_iff_eq.mp (by simpa using List.find?_some hfind)
  refine ⟨hnm, ?_⟩
  simp only [LinkedProgNested.allSigs, List.mem_append, List.mem_map] at hmem
  rcases hmem with ⟨fd, hfd_mem, rfl⟩ | ⟨ef, hef_mem, rfl⟩
  · have hnd_safe : (lp.safeFuns.map fun s => s.decl.name).Nodup := by
      rw [allSigs_map_name] at hnodup
      exact (List.nodup_append.mp hnodup).1
    exact .inl ⟨fd, hfd_mem, hnm ▸ findSafe?_of_mem_of_nodup hnd_safe hfd_mem, rfl⟩
  · exact .inr ⟨ef, hef_mem, rfl⟩

private theorem findFun?_toSymbolicProg_of_safe {Eff : LeanDev.ITree.Effect}
    {lp : LinkedProgNested Eff} {fn : LLBC.FunName} {fd : LLBCSharp.SafeFunDecl}
    (hfind : lp.safeFuns.find? (fun s => s.decl.name == fn) = some fd) :
    lp.toSymbolicProg.findFun? fn = some fd.toSymbolicFunDecl := by
  simp only [LinkedProgNested.toSymbolicProg, LLBCSharp.Prog.findFun?, List.find?_append]
  have hs : lp.safeFuns.toSymbolicProg.findFun? fn = some fd.toSymbolicFunDecl := by
    rw [LLBCSharp.SafeProg.toSymbolicProg_findFun?, hfind]; rfl
  change (lp.safeFuns.toSymbolicProg.findFun? fn).or _ = _
  rw [hs]; rfl

private theorem findFun?_toSymbolicProg_of_extern {Eff : LeanDev.ITree.Effect}
    {lp : LinkedProgNested Eff} (hnodup : (lp.allSigs.map (·.name)).Nodup)
    {ef : ExternFunNested Eff} (hmem : ef ∈ lp.externFuns) :
    lp.toSymbolicProg.findFun? ef.sig.name = some ef.toSymbolicStub := by
  have hnd_all := hnodup
  rw [allSigs_map_name] at hnd_all
  have hnot_safe : ef.sig.name ∉ lp.safeFuns.map (fun s => s.decl.name) :=
    not_mem_of_nodup_append_left hnd_all (List.mem_map_of_mem hmem)
  have hsafe_none :
      lp.safeFuns.toSymbolicProg.find? (fun d => d.name == ef.sig.name) = none := by
    refine find?_none_of_not_mem_map (f := LLBCSharp.FunDecl.name) ?_
    simpa [LLBCSharp.SafeProg.toSymbolicProg, List.map_map, Function.comp_def,
      LLBCSharp.SafeFunDecl.toSymbolicFunDecl_name] using hnot_safe
  simp only [LinkedProgNested.toSymbolicProg, LLBCSharp.Prog.findFun?, List.find?_append,
    hsafe_none, Option.none_or]
  have go : ∀ {efs : List (ExternFunNested Eff)},
      (efs.map (fun e => e.sig.name)).Nodup → ef ∈ efs →
      (efs.map (·.toSymbolicStub)).find? (fun d => d.name == ef.sig.name) =
        some ef.toSymbolicStub := by
    intro efs hnd hm; induction efs with
    | nil => nomatch hm
    | cons hd tl ih =>
      simp only [List.map_cons, List.nodup_cons] at hnd
      simp only [List.map_cons, List.find?_cons, ExternFunNested.toSymbolicStub_name]
      rcases List.mem_cons.mp hm with rfl | htl
      · simp
      · have hne : hd.sig.name ≠ ef.sig.name := fun heq => hnd.1 (heq ▸ List.mem_map_of_mem htl)
        simp [beq_false_of_ne hne, ih hnd.2 htl]
  exact go (List.nodup_append.mp hnd_all).2.1 hmem

private theorem toLLBCTy_toSymbolicTy_eq (t : LLBC.Ty) :
    LLBCSharp.IrisWP.toLLBCTy (LLBCSharp.toSymbolicTy t) = t := by
  induction t <;> simp_all [LLBCSharp.toSymbolicTy, LLBCSharp.IrisWP.toLLBCTy]

private theorem collectNestedOuterRegions_eq_nil_of_hasBorrows_false :
    ∀ {τ : LLBCSharp.Ty} (ρ : LLBCSharp.RegionVar),
      τ.hasBorrows = Bool.false → τ.collectNestedOuterRegions ρ = [] := by
  intro τ ρ hnb
  induction τ with
  | bool | int | unit | rawPtr _ => rfl
  | unsafeCell τ ih =>
    simp [LLBCSharp.Ty.hasBorrows] at hnb
    simp [LLBCSharp.Ty.collectNestedOuterRegions, ih hnb]
  | adt _ => rfl
  | pair τ₀ τ₁ ih₀ ih₁ =>
    simp [LLBCSharp.Ty.hasBorrows] at hnb
    simp [LLBCSharp.Ty.collectNestedOuterRegions, ih₀ hnb.1, ih₁ hnb.2]
  | sum τ₀ τ₁ ih₀ ih₁ =>
    simp [LLBCSharp.Ty.hasBorrows] at hnb
    simp [LLBCSharp.Ty.collectNestedOuterRegions, ih₀ hnb.1, ih₁ hnb.2]
  | ref _ _ => simp [LLBCSharp.Ty.hasBorrows] at hnb
  | refMut _ _ => simp [LLBCSharp.Ty.hasBorrows] at hnb

private theorem nestedInnerRegionsOf_nil_of_hasBorrows_false
    (regions : List LLBCSharp.RegionVar) {retTy : LLBCSharp.Ty}
    (hnb : retTy.hasBorrows = Bool.false) :
    LLBCSharp.nestedInnerRegionsOf regions [] retTy = [] := by
  simp only [LLBCSharp.nestedInnerRegionsOf, List.map_nil]
  induction regions with
  | nil => rfl
  | cons ρ rs ih =>
    have houter : LLBCSharp.outerRegionsOfInner [] retTy ρ = [] := by
      simp [LLBCSharp.outerRegionsOfInner, collectNestedOuterRegions_eq_nil_of_hasBorrows_false ρ hnb]
    have his : LLBCSharp.isNestedInnerRegion [] retTy ρ = Bool.false := by
      simp [LLBCSharp.isNestedInnerRegion, houter]
    simp [List.filter, his, ih]

/-- Expected backward-closure count for a Stage 1b `sig` (matching `funSpecPostNested`). -/
abbrev expectedBackCountNested (sig : LLBC.FunSig) : Nat :=
  let nestedInner := LLBCSharp.nestedInnerRegionsOf sig.regions []
    (LLBCSharp.toSymbolicTy sig.retTy)
  if sig.emitBack || (LLBCSharp.toSymbolicTy sig.retTy).hasNonStaticMutBorrows then
    if nestedInner.isEmpty then sig.regions.length else sig.regions.length + nestedInner.length
  else 0

/-- Closed entry-point `ITree` `wpWithFail` to `PL` `LWP γt` transfer for any 0-arg function `sig`
    (safe or external) in a `LinkedProgNested Eff` under `ExternFunNested.WellFormedDag`. -/
theorem linkedProgNested_itree_wpWith_to_pl_wp_dag {hlc : HasLC} {γt : LLBC.ThreadId} {st : Stuckness}
    {E : CoPset} {GF : BundledGFunctors} [LLBC.Iris.LLBCBaseGS hlc GF] {Eff : LeanDev.ITree.Effect}
    {MSpecs : LLBC.ThreadId → LeanDev.ITree.Iris.MagicSpecs GF Eff}
    (hsub : ↑LLBC.Iris.syncN ⊆ E)
    {lp : LinkedProgNested Eff}
    (hnodup : (lp.allSigs.map (·.name)).Nodup)
    (hext_wf : ∀ ef ∈ lp.externFuns, ef.WellFormedDag)
    (hbc : ∀ fd ∈ lp.safeFuns, ∃ f_sem, lp.fnEnv fd.decl.name = some f_sem ∧
      BorrowChecksSafeNested lp.toSymbolicProg lp.fnEnv fd.toSymbolicFunDecl f_sem)
    (hsafe_sound : SafeFnBodySoundNestedProp st GF lp MSpecs)
    (hext_sound : ∀ ef ∈ lp.externFuns, ExternFnBodySoundNested st MSpecs lp ef)
    {sig : LLBC.FunSig} (hfind_sig : lp.findSig? sig.name = some sig)
    (hparams : sig.params = [])
    (hws : !(LLBCSharp.nestedInnerRegionsOf sig.regions []
        (LLBCSharp.toSymbolicTy sig.retTy)).isEmpty = Bool.true →
      LLBCSharp.wellShapedNested2Sig sig.regions []
        (LLBCSharp.toSymbolicTy sig.retTy) = Bool.true)
    (hout : sig.outlives = [] := by rfl)
    {f_sem : LLBCSharp.FnSem Eff} (hfind_sem : lp.fnEnv sig.name = some f_sem)
    (Φ_fail : LeanDev.ITree.Iris.FailPost GF) (Ψ : LLBCSharp.FnOutcome Eff → IProp GF) :
    let _ : LLBC.Iris.LLBCGS hlc GF := lpNestedGS lp;
    ⊢@{IProp GF}
      LLBC.Iris.ownPLProg lp.toPLProg -∗
      LeanDev.ITree.Iris.wpWithFail (MSpecs γt) E Φ_fail (f_sem []) Ψ -∗
      LLBC.Iris.LWP γt (PL.Iris.Expr.call sig.name []) st E (fun w => iprop(
        (⌜w = .eff .abort⌝ ∗ Φ_fail.onAbort) ∨
        (∃ panicBacks : List (LLBCSharp.BackClosure Eff),
          ⌜w = .eff .panic ∧ panicBacks.length = expectedBackCountNested sig⌝ ∗
          Ψ (.inr (if sig.emitBack || (LLBCSharp.toSymbolicTy sig.retTy).hasNonStaticMutBorrows
                   then panicBacks else []))) ∨
        (∃ (vs_ret : PL.PLVal) (v_ret_llbc : LLBC.Val) (hv_ret : LLBCSharp.DataVal)
            (backHVs : List (LLBCSharp.BackClosure Eff)),
          ⌜w = .val vs_ret ∧ vs_ret.length = sig.retTy.sizeof ∧
            LLBCSharp.IrisWP.TyMatchesLLBC (LLBCSharp.toSymbolicTy sig.retTy) v_ret_llbc hv_ret ∧
            backHVs.length = expectedBackCountNested sig⌝ ∗
          LLBC.Iris.HasValConcretizes v_ret_llbc vs_ret ∗
          Ψ (.inl (hv_ret,
            if sig.emitBack || (LLBCSharp.toSymbolicTy sig.retTy).hasNonStaticMutBorrows
            then backHVs else []))))) := by
  letI instLLBC : LLBC.Iris.LLBCGS hlc GF := lpNestedGS lp
  let instM : LeanDev.ITree.Iris.HasMagicSpecs GF Eff :=
    @LeanDev.ITree.Iris.HasMagicSpecs.mk hlc GF (PL.Iris.PLGS.invGS (hlc := hlc) (GF := GF)) Eff
      (MSpecs γt) Bool.true
  have hret_sz : (LLBCSharp.toSymbolicTy sig.retTy).sizeof = sig.retTy.sizeof := by
    have := LLBCSharp.IrisWP.sizeof_toLLBCTy (LLBCSharp.toSymbolicTy sig.retTy)
    rw [toLLBCTy_toSymbolicTy_eq sig.retTy] at this
    exact this.symm
  obtain ⟨_, hcases⟩ := findSig?_cases hnodup hfind_sig
  have hex_sym : ∃ fd_sym : LLBCSharp.FunDecl,
      lp.toSymbolicProg.findFun? sig.name = some fd_sym ∧
      fd_sym.params = [] ∧
      fd_sym.regions = sig.regions ∧
      fd_sym.retTy = LLBCSharp.toSymbolicTy sig.retTy ∧
      fd_sym.emitBack = sig.emitBack ∧
      fd_sym.outlives = sig.outlives ∧
      (LLBCSharp.nestedInnerRegionsOf sig.regions []
          (LLBCSharp.toSymbolicTy sig.retTy) = [] →
        fd_sym.isStage1aFlatSig = Bool.true) := by
    rcases hcases with ⟨fd, hfd_mem, hfind_safe, hsig_eq⟩ | ⟨ef, hef_mem, hef_eq⟩
    · have h1 : fd.decl.params = [] := by simpa using (congrArg LLBC.FunSig.params hsig_eq).trans hparams
      have h2 : fd.decl.regions = sig.regions := by simpa using congrArg LLBC.FunSig.regions hsig_eq
      have h3 : fd.decl.retTy = sig.retTy := by simpa using congrArg LLBC.FunSig.retTy hsig_eq
      have h4 : fd.decl.outlives = sig.outlives := by simpa using congrArg LLBC.FunSig.outlives hsig_eq
      have hp_sym : fd.toSymbolicFunDecl.params = [] := by
        simp [LLBCSharp.SafeFunDecl.toSymbolicFunDecl_params, h1]
      have hr_sym : fd.toSymbolicFunDecl.regions = sig.regions := by
        simp [LLBCSharp.SafeFunDecl.toSymbolicFunDecl_regions, h2]
      have hrt_sym : fd.toSymbolicFunDecl.retTy = LLBCSharp.toSymbolicTy sig.retTy := by
        simp [LLBCSharp.SafeFunDecl.toSymbolicFunDecl_retTy, h3]
      have hout_sym : fd.toSymbolicFunDecl.outlives = sig.outlives := by
        simpa [LLBCSharp.SafeFunDecl.toSymbolicFunDecl, LLBCSharp.toSymbolicFunDecl] using h4
      refine ⟨fd.toSymbolicFunDecl, findFun?_toSymbolicProg_of_safe hfind_safe,
        hp_sym, hr_sym, hrt_sym,
        by simpa [LLBCSharp.SafeFunDecl.toSymbolicFunDecl, LLBCSharp.toSymbolicFunDecl] using
          congrArg LLBC.FunSig.emitBack hsig_eq,
        hout_sym, fun hempty => ?_⟩
      obtain ⟨_, _, hbc_fd⟩ := hbc fd hfd_mem
      obtain ⟨_, hwf, hself⟩ := hbc_fd.sig_facts
      have hni : fd.toSymbolicFunDecl.nestedInnerRegions = [] := by
        change fd.toSymbolicFunDecl.regions.filter
          (fun ρ => LLBCSharp.isNestedInnerRegion fd.toSymbolicFunDecl.params fd.toSymbolicFunDecl.retTy ρ) = []
        rw [← LLBCSharp.IrisWP.nestedInnerRegionsOf_eq, hp_sym, hr_sym, hrt_sym]
        exact hempty
      exact LLBCSharp.IrisWP.isStage1aFlatSig_of_nestedInnerRegions_nil
        hni hwf hself (hout_sym.trans hout)
    · rw [← hef_eq] at hparams ⊢
      have hp_sym : ef.toSymbolicStub.params = [] := by
        simp [ExternFunNested.toSymbolicStub, hparams]
      have hout_sym : ef.toSymbolicStub.outlives = ef.sig.outlives := rfl
      refine ⟨ef.toSymbolicStub, findFun?_toSymbolicProg_of_extern hnodup hef_mem,
        hp_sym, rfl, rfl, rfl, hout_sym, fun hempty => ?_⟩
      obtain ⟨_, _, hsig_wf⟩ := hext_wf ef hef_mem
      obtain ⟨hwf, hself, _, _, _⟩ := funDeclDagSigWF_spec hsig_wf
      have hni : ef.toSymbolicStub.nestedInnerRegions = [] := by
        change ef.toSymbolicStub.regions.filter
          (fun ρ => LLBCSharp.isNestedInnerRegion ef.toSymbolicStub.params ef.toSymbolicStub.retTy ρ) = []
        rw [← LLBCSharp.IrisWP.nestedInnerRegionsOf_eq, hp_sym]
        exact hempty
      exact LLBCSharp.IrisWP.isStage1aFlatSig_of_nestedInnerRegions_nil
        hni hwf hself (by simpa [hout_sym, ← hef_eq] using hout)
  obtain ⟨fd_sym, hfd_sym, hfd_params, hfd_regions, hfd_retTy, hfd_emitBack,
    hfd_outlives, hfd_flat_of_nil⟩ := hex_sym
  let idx : LLBCSharp.IrisWP.FunSpecIdxNested (hlc := hlc) (GF := GF) (Eff := Eff) lp.toSymbolicProg :=
    { fnName := sig.name
      fd := fd_sym
      hfd := hfd_sym
      arg_pls := []
      arg_llbcs := []
      arg_hvs := []
      shrArgs := []
      hlen_pls := by simp [hfd_params]
      Φ_fail := Φ_fail
      Ψ_itree := Ψ }
  iintro #Hprog Hwp
  ihave #Hall_q := linkedProgNested_fnSpecs_quant_sound_dag (st := st) MSpecs hnodup hext_wf hbc
    hsafe_sound hext_sound $$ Hprog
  ihave Hpre : @LLBCSharp.IrisWP.funSpecPreNested hlc GF _ Eff instM γt E
      lp.toSymbolicProg lp.fnEnv idx $$ [Hwp]
  · unfold LLBCSharp.IrisWP.funSpecPreNested
    iexists f_sem
    isplitl []
    · ipureintro; dsimp only [idx]
      by_cases hne :
          (LLBCSharp.nestedInnerRegionsOf sig.regions []
            (LLBCSharp.toSymbolicTy sig.retTy)).isEmpty = Bool.true
      · have hfl : fd_sym.isStage1aFlatSig = Bool.true :=
          hfd_flat_of_nil (List.isEmpty_iff.mp hne)
        simp only [hfl, ↓reduceIte, hfd_params, List.zip_nil_left, List.flatMap_nil]
        exact ⟨hfind_sem, rfl, rfl, trivial, .nil, .nil⟩
      · have hne_f : (LLBCSharp.nestedInnerRegionsOf sig.regions []
            (LLBCSharp.toSymbolicTy sig.retTy)).isEmpty = Bool.false := Bool.eq_false_iff.mpr hne
        have hws_sig : LLBCSharp.wellShapedNested2Sig sig.regions []
            (LLBCSharp.toSymbolicTy sig.retTy) = Bool.true :=
          hws (by simp [hne_f])
        have hn2 : fd_sym.isStage1bNested2Sig = Bool.true := by
          refine LLBCSharp.IrisWP.isStage1bNested2Sig_of_ws2_outlives_empty fd_sym ?_ ?_ (hfd_outlives.trans hout)
          · simpa [hfd_params, hfd_regions, hfd_retTy] using hne_f
          · simpa [hfd_params, hfd_regions, hfd_retTy] using hws_sig
        have hfl_f : fd_sym.isStage1aFlatSig = Bool.false :=
          LLBCSharp.FunDecl.isStage1aFlatSig_false_of_isStage1bNested2Sig hn2
        simp only [hfl_f, Bool.false_eq_true, ↓reduceIte, hn2, hfd_params, hfd_regions, hfd_retTy,
          List.zip_nil_left, List.flatMap_nil, List.map_nil]
        exact ⟨hfind_sem, rfl, rfl, hws_sig, .nil, .nil⟩
    isplitl []
    · dsimp only [idx]; simp only [List.zip_nil_left]
      iapply BI.BigSepL.bigSepL_nil.mpr; ipureintro; trivial
    isplitl []
    · dsimp only [idx, List.map, LLBCSharp.IrisWP.rawShrTokBag]; ipureintro; trivial
    · dsimp only [idx, LeanDev.ITree.Iris.wpMWithFail]; iapply BI.later_intro; iexact Hwp
  iapply LLBC.Iris.lwp_fupd
  iapply (LLBC.Iris.lwp_mono
      (Φ := @LLBCSharp.IrisWP.funSpecPostNested hlc GF _ Eff instM γt E lp.toSymbolicProg idx))
  · intro w; cases w with
    | val vs_ret =>
      unfold LLBCSharp.IrisWP.funSpecPostNested LLBCSharp.FunDecl.hasNonStaticMutSignature
      dsimp only [idx, expectedBackCountNested]
      by_cases hne :
          (LLBCSharp.nestedInnerRegionsOf sig.regions []
            (LLBCSharp.toSymbolicTy sig.retTy)).isEmpty = Bool.true
      · have hfl : fd_sym.isStage1aFlatSig = Bool.true :=
          hfd_flat_of_nil (List.isEmpty_iff.mp hne)
        simp only [hfl, ↓reduceIte, hfd_params, hfd_regions, hfd_retTy, hfd_emitBack,
          List.any_nil, Bool.or_false, hne]
        iintro ⟨%v_ret_llbc, %hv_ret, %backHVs, %_, ⟨%hlen_vs, %_, %_, %_, %htm, %hlen_b, %_⟩, Hown, _, Hfupd, _⟩
        imod Hfupd; imodintro; iright; iright; iexists vs_ret, v_ret_llbc, hv_ret, backHVs
        isplitl []; · ipureintro; exact ⟨rfl, hlen_vs.trans hret_sz, htm, hlen_b⟩
        · unfold LLBC.Iris.ownVal; icases Hown with ⟨Hvc, _⟩; iframe Hvc Hfupd
      · have hne_f : (LLBCSharp.nestedInnerRegionsOf sig.regions []
            (LLBCSharp.toSymbolicTy sig.retTy)).isEmpty = Bool.false := Bool.eq_false_iff.mpr hne
        have hws_sig : LLBCSharp.wellShapedNested2Sig sig.regions []
            (LLBCSharp.toSymbolicTy sig.retTy) = Bool.true :=
          hws (by simp [hne_f])
        have hn2 : fd_sym.isStage1bNested2Sig = Bool.true := by
          refine LLBCSharp.IrisWP.isStage1bNested2Sig_of_ws2_outlives_empty fd_sym ?_ ?_ (hfd_outlives.trans hout)
          · simpa [hfd_params, hfd_regions, hfd_retTy] using hne_f
          · simpa [hfd_params, hfd_regions, hfd_retTy] using hws_sig
        have hfl_f : fd_sym.isStage1aFlatSig = Bool.false :=
          LLBCSharp.FunDecl.isStage1aFlatSig_false_of_isStage1bNested2Sig hn2
        simp only [hfl_f, Bool.false_eq_true, ↓reduceIte, hn2, hfd_params, hfd_regions, hfd_retTy,
          hfd_emitBack, List.map_nil, List.any_nil, Bool.or_false, hne_f]
        iintro ⟨%v_ret_llbc, %hv_ret, %backHVs, %_, %_, %_, %_, %_, %_, %_,
          ⟨%hlen_vs, %_, %_, %_, %htm, %hlen_b, %_, %_, %_, %_⟩, Hown, _, Hfupd, _⟩
        imod Hfupd; imodintro; iright; iright; iexists vs_ret, v_ret_llbc, hv_ret, backHVs
        isplitl []; · ipureintro; exact ⟨rfl, hlen_vs.trans hret_sz, htm, hlen_b⟩
        · unfold LLBC.Iris.ownVal; icases Hown with ⟨Hvc, _⟩; iframe Hvc Hfupd
    | eff eff =>
      cases eff with
      | panic =>
        unfold LLBCSharp.IrisWP.funSpecPostNested LLBCSharp.FunDecl.hasNonStaticMutSignature
        dsimp only [idx, expectedBackCountNested]
        by_cases hne :
            (LLBCSharp.nestedInnerRegionsOf sig.regions []
              (LLBCSharp.toSymbolicTy sig.retTy)).isEmpty = Bool.true
        · have hfl : fd_sym.isStage1aFlatSig = Bool.true :=
            hfd_flat_of_nil (List.isEmpty_iff.mp hne)
          simp only [hfl, ↓reduceIte, hfd_params, hfd_regions, hfd_retTy, hfd_emitBack,
            List.any_nil, Bool.or_false, hne]
          iintro ⟨%panicBacks, %hlen_p, Hfupd, _⟩
          imod Hfupd; imodintro; iright; ileft; iexists panicBacks
          isplitl []; · ipureintro; exact ⟨trivial, hlen_p⟩
          · iexact Hfupd
        · have hne_f : (LLBCSharp.nestedInnerRegionsOf sig.regions []
              (LLBCSharp.toSymbolicTy sig.retTy)).isEmpty = Bool.false := Bool.eq_false_iff.mpr hne
          have hws_sig : LLBCSharp.wellShapedNested2Sig sig.regions []
              (LLBCSharp.toSymbolicTy sig.retTy) = Bool.true :=
            hws (by simp [hne_f])
          have hn2 : fd_sym.isStage1bNested2Sig = Bool.true := by
            refine LLBCSharp.IrisWP.isStage1bNested2Sig_of_ws2_outlives_empty fd_sym ?_ ?_ (hfd_outlives.trans hout)
            · simpa [hfd_params, hfd_regions, hfd_retTy] using hne_f
            · simpa [hfd_params, hfd_regions, hfd_retTy] using hws_sig
          have hfl_f : fd_sym.isStage1aFlatSig = Bool.false :=
            LLBCSharp.FunDecl.isStage1aFlatSig_false_of_isStage1bNested2Sig hn2
          simp only [hfl_f, Bool.false_eq_true, ↓reduceIte, hn2, hfd_params, hfd_regions, hfd_retTy,
            hfd_emitBack, List.map_nil, List.any_nil, Bool.or_false, hne_f]
          iintro ⟨%panicBacks, %_, %_, %_, %_, %_, %_, ⟨%hlen_p, %_, %_, %_⟩, Hfupd, _⟩
          imod Hfupd; imodintro; iright; ileft; iexists panicBacks
          isplitl []; · ipureintro; exact ⟨trivial, hlen_p⟩
          · iexact Hfupd
      | abort =>
        unfold LLBCSharp.IrisWP.funSpecPostNested; dsimp only [idx]
        iintro Hfupd; imod Hfupd; imodintro; ileft
        isplitl []; · ipureintro; rfl
        · iexact Hfupd
      | ret | brk _ | cont _ =>
        unfold LLBCSharp.IrisWP.funSpecPostNested; iintro Hfalse; icases Hfalse with ⟨⟩
  · rw [show (PL.Iris.Expr.call sig.name []) =
        PL.Iris.Expr.call (LLBCSharp.IrisWP.funSpecFnNested idx)
          (PL.Iris.EctxItem.valExprs (LLBCSharp.IrisWP.funSpecArgsNested idx)) from rfl]
    ihave Hall := Hall_q $$ %γt %E [//]
    irevert Hall; unfold LLBCSharp.IrisWP.ProgFnSpecsNested LLBC.Iris.LAllFnSpecs; iintro Hall
    iapply Hall $$ %idx Hpre

/-- Closed entry-point `ITree` `wpWithFail` to `PL` `LWP γt` transfer for any 0-arg function `sig`
    (safe or external) in a `LinkedProgNested Eff`. -/
theorem linkedProgNested_itree_wpWith_to_pl_wp {hlc : HasLC} {γt : LLBC.ThreadId} {st : Stuckness}
    {E : CoPset} {GF : BundledGFunctors} [LLBC.Iris.LLBCBaseGS hlc GF] {Eff : LeanDev.ITree.Effect}
    {MSpecs : LLBC.ThreadId → LeanDev.ITree.Iris.MagicSpecs GF Eff}
    (hsub : ↑LLBC.Iris.syncN ⊆ E)
    {lp : LinkedProgNested Eff}
    (hnodup : (lp.allSigs.map (·.name)).Nodup)
    (hext_wf : ∀ ef ∈ lp.externFuns, ef.WellFormed)
    (hbc : ∀ fd ∈ lp.safeFuns, ∃ f_sem, lp.fnEnv fd.decl.name = some f_sem ∧
      BorrowChecksSafeNested lp.toSymbolicProg lp.fnEnv fd.toSymbolicFunDecl f_sem)
    (hsafe_sound : SafeFnBodySoundNestedProp st GF lp MSpecs)
    (hext_sound : ∀ ef ∈ lp.externFuns, ExternFnBodySoundNested st MSpecs lp ef)
    {sig : LLBC.FunSig} (hfind_sig : lp.findSig? sig.name = some sig)
    (hparams : sig.params = [])
    (hws : !(LLBCSharp.nestedInnerRegionsOf sig.regions []
        (LLBCSharp.toSymbolicTy sig.retTy)).isEmpty = Bool.true →
      LLBCSharp.wellShapedNested2Sig sig.regions []
        (LLBCSharp.toSymbolicTy sig.retTy) = Bool.true)
    (hout : sig.outlives = [] := by rfl)
    {f_sem : LLBCSharp.FnSem Eff} (hfind_sem : lp.fnEnv sig.name = some f_sem)
    (Φ_fail : LeanDev.ITree.Iris.FailPost GF) (Ψ : LLBCSharp.FnOutcome Eff → IProp GF) :
    let _ : LLBC.Iris.LLBCGS hlc GF := lpNestedGS lp;
    ⊢@{IProp GF}
      LLBC.Iris.ownPLProg lp.toPLProg -∗
      LeanDev.ITree.Iris.wpWithFail (MSpecs γt) E Φ_fail (f_sem []) Ψ -∗
      LLBC.Iris.LWP γt (PL.Iris.Expr.call sig.name []) st E (fun w => iprop(
        (⌜w = .eff .abort⌝ ∗ Φ_fail.onAbort) ∨
        (∃ panicBacks : List (LLBCSharp.BackClosure Eff),
          ⌜w = .eff .panic ∧ panicBacks.length = expectedBackCountNested sig⌝ ∗
          Ψ (.inr (if sig.emitBack || (LLBCSharp.toSymbolicTy sig.retTy).hasNonStaticMutBorrows
                   then panicBacks else []))) ∨
        (∃ (vs_ret : PL.PLVal) (v_ret_llbc : LLBC.Val) (hv_ret : LLBCSharp.DataVal)
            (backHVs : List (LLBCSharp.BackClosure Eff)),
          ⌜w = .val vs_ret ∧ vs_ret.length = sig.retTy.sizeof ∧
            LLBCSharp.IrisWP.TyMatchesLLBC (LLBCSharp.toSymbolicTy sig.retTy) v_ret_llbc hv_ret ∧
            backHVs.length = expectedBackCountNested sig⌝ ∗
          LLBC.Iris.HasValConcretizes v_ret_llbc vs_ret ∗
          Ψ (.inl (hv_ret,
            if sig.emitBack || (LLBCSharp.toSymbolicTy sig.retTy).hasNonStaticMutBorrows
            then backHVs else []))))) :=
  linkedProgNested_itree_wpWith_to_pl_wp_dag hsub hnodup
    (fun ef h => (hext_wf ef h).to_wellFormedDag) hbc hsafe_sound hext_sound
    hfind_sig hparams hws hout hfind_sem Φ_fail Ψ

/-- Unwind- and abort-tolerant plain-return `LWP` transfer under `ExternFunNested.WellFormedDag`. -/
theorem linkedProgNested_itree_wpWithFail_to_pl_wp_plain_dag {hlc : HasLC} {γt : LLBC.ThreadId}
    {st : Stuckness} {E : CoPset} {GF : BundledGFunctors} [LLBC.Iris.LLBCBaseGS hlc GF]
    {Eff : LeanDev.ITree.Effect} {MSpecs : LLBC.ThreadId → LeanDev.ITree.Iris.MagicSpecs GF Eff}
    (hsub : ↑LLBC.Iris.syncN ⊆ E)
    {lp : LinkedProgNested Eff}
    (hnodup : (lp.allSigs.map (·.name)).Nodup)
    (hext_wf : ∀ ef ∈ lp.externFuns, ef.WellFormedDag)
    (hbc : ∀ fd ∈ lp.safeFuns, ∃ f_sem, lp.fnEnv fd.decl.name = some f_sem ∧
      BorrowChecksSafeNested lp.toSymbolicProg lp.fnEnv fd.toSymbolicFunDecl f_sem)
    (hsafe_sound : SafeFnBodySoundNestedProp st GF lp MSpecs)
    (hext_sound : ∀ ef ∈ lp.externFuns, ExternFnBodySoundNested st MSpecs lp ef)
    {sig : LLBC.FunSig} (hfind_sig : lp.findSig? sig.name = some sig)
    (hparams : sig.params = [])
    (hnb : (LLBCSharp.toSymbolicTy sig.retTy).hasBorrows = Bool.false)
    {f_sem : LLBCSharp.FnSem Eff} (hfind_sem : lp.fnEnv sig.name = some f_sem)
    (allowUnwind allowAbort : Prop)
    (φ : LLBCSharp.DataVal → Prop)
    (hout : sig.outlives = [] := by rfl) :
    let _ : LLBC.Iris.LLBCGS hlc GF := lpNestedGS lp;
    ⊢@{IProp GF}
      LLBC.Iris.ownPLProg lp.toPLProg -∗
      LeanDev.ITree.Iris.wpWithAbort (MSpecs γt) E iprop(⌜allowUnwind⌝) iprop(⌜allowAbort⌝)
        (f_sem [])
        (fun r => iprop(⌜Sum.casesOn r (fun ret => φ ret.1) (fun _ => allowUnwind)⌝)) -∗
      LLBC.Iris.LWP γt (PL.Iris.Expr.call sig.name []) st E (fun w => iprop(
        ⌜(∃ (vs_ret : PL.PLVal) (v_ret_llbc : LLBC.Val) (hv_ret : LLBCSharp.DataVal),
            w = .val vs_ret ∧ vs_ret.length = sig.retTy.sizeof ∧
            LLBCSharp.IrisWP.OwnPlainValTy (LLBCSharp.toSymbolicTy sig.retTy) v_ret_llbc hv_ret ∧
            LLBC.PlainValConcretizes v_ret_llbc vs_ret ∧
            φ hv_ret) ∨
          (allowUnwind ∧ w = .eff .panic) ∨
          (allowAbort ∧ w = .eff .abort)⌝)) := by
  letI : LLBC.Iris.LLBCGS hlc GF := lpNestedGS lp
  have hws_plain :
      !(LLBCSharp.nestedInnerRegionsOf sig.regions []
          (LLBCSharp.toSymbolicTy sig.retTy)).isEmpty = Bool.true →
        LLBCSharp.wellShapedNested2Sig sig.regions []
          (LLBCSharp.toSymbolicTy sig.retTy) = Bool.true := by
    intro hne
    rw [nestedInnerRegionsOf_nil_of_hasBorrows_false sig.regions hnb] at hne
    simp at hne
  iintro #Hprog Hwp
  ihave Hwp_e := linkedProgNested_itree_wpWith_to_pl_wp_dag (γt := γt) (st := st) (MSpecs := MSpecs)
    hsub hnodup hext_wf hbc hsafe_sound hext_sound hfind_sig hparams hws_plain hout hfind_sem
    ⟨iprop(⌜allowUnwind⌝), iprop(⌜allowAbort⌝)⟩
    (fun r => iprop(⌜Sum.casesOn r (fun ret => φ ret.1) (fun _ => allowUnwind)⌝)) $$ Hprog Hwp
  iapply (LLBC.Iris.lwp_mono (fun w => by
    iintro (⟨%hw, %ha⟩ | ⟨%_, ⟨%hw, _⟩, %hu⟩ |
      ⟨%vs_ret, %v_ret_llbc, %hv_ret, %backHVs, ⟨%hw, %hlen, %htm, _⟩, Hvc, %hφ⟩)
    · ipureintro; exact .inr (.inr ⟨ha, hw⟩)
    · ipureintro; exact .inr (.inl ⟨hu, hw⟩)
    · have hp := htm.inv_plain hnb
      icases (LLBC.Iris.hasValConcretizes_iff_plain
        (LLBCSharp.IrisWP.OwnPlainValTy.to_llbc.mp hp)).mp $$ Hvc with %hvc
      ipureintro; exact .inl ⟨vs_ret, v_ret_llbc, hv_ret, hw, hlen, hp, hvc, hφ⟩)) $$ Hwp_e

/-- Unwind- and abort-tolerant plain-return `LWP` transfer under `ExternFunNested.WellFormed`. -/
theorem linkedProgNested_itree_wpWithFail_to_pl_wp_plain {hlc : HasLC} {γt : LLBC.ThreadId}
    {st : Stuckness} {E : CoPset} {GF : BundledGFunctors} [LLBC.Iris.LLBCBaseGS hlc GF]
    {Eff : LeanDev.ITree.Effect} {MSpecs : LLBC.ThreadId → LeanDev.ITree.Iris.MagicSpecs GF Eff}
    (hsub : ↑LLBC.Iris.syncN ⊆ E)
    {lp : LinkedProgNested Eff}
    (hnodup : (lp.allSigs.map (·.name)).Nodup)
    (hext_wf : ∀ ef ∈ lp.externFuns, ef.WellFormed)
    (hbc : ∀ fd ∈ lp.safeFuns, ∃ f_sem, lp.fnEnv fd.decl.name = some f_sem ∧
      BorrowChecksSafeNested lp.toSymbolicProg lp.fnEnv fd.toSymbolicFunDecl f_sem)
    (hsafe_sound : SafeFnBodySoundNestedProp st GF lp MSpecs)
    (hext_sound : ∀ ef ∈ lp.externFuns, ExternFnBodySoundNested st MSpecs lp ef)
    {sig : LLBC.FunSig} (hfind_sig : lp.findSig? sig.name = some sig)
    (hparams : sig.params = [])
    (hnb : (LLBCSharp.toSymbolicTy sig.retTy).hasBorrows = Bool.false)
    {f_sem : LLBCSharp.FnSem Eff} (hfind_sem : lp.fnEnv sig.name = some f_sem)
    (allowUnwind allowAbort : Prop)
    (φ : LLBCSharp.DataVal → Prop)
    (hout : sig.outlives = [] := by rfl) :
    let _ : LLBC.Iris.LLBCGS hlc GF := lpNestedGS lp;
    ⊢@{IProp GF}
      LLBC.Iris.ownPLProg lp.toPLProg -∗
      LeanDev.ITree.Iris.wpWithAbort (MSpecs γt) E iprop(⌜allowUnwind⌝) iprop(⌜allowAbort⌝)
        (f_sem [])
        (fun r => iprop(⌜Sum.casesOn r (fun ret => φ ret.1) (fun _ => allowUnwind)⌝)) -∗
      LLBC.Iris.LWP γt (PL.Iris.Expr.call sig.name []) st E (fun w => iprop(
        ⌜(∃ (vs_ret : PL.PLVal) (v_ret_llbc : LLBC.Val) (hv_ret : LLBCSharp.DataVal),
            w = .val vs_ret ∧ vs_ret.length = sig.retTy.sizeof ∧
            LLBCSharp.IrisWP.OwnPlainValTy (LLBCSharp.toSymbolicTy sig.retTy) v_ret_llbc hv_ret ∧
            LLBC.PlainValConcretizes v_ret_llbc vs_ret ∧
            φ hv_ret) ∨
          (allowUnwind ∧ w = .eff .panic) ∨
          (allowAbort ∧ w = .eff .abort)⌝)) :=
  linkedProgNested_itree_wpWithFail_to_pl_wp_plain_dag hsub hnodup
    (fun ef h => (hext_wf ef h).to_wellFormedDag) hbc hsafe_sound hext_sound
    hfind_sig hparams hnb hfind_sem allowUnwind allowAbort φ hout

/-- Plain-return specialization of `linkedProgNested_itree_wpWith_to_pl_wp_dag` under panic-free
    `ITree` `wp`, producing pure `LLBC.PlainValConcretizes v_ret_llbc vs_ret`. -/
theorem linkedProgNested_itree_wpWith_to_pl_wp_plain_dag {hlc : HasLC} {γt : LLBC.ThreadId}
    {st : Stuckness} {E : CoPset} {GF : BundledGFunctors} [LLBC.Iris.LLBCBaseGS hlc GF]
    {Eff : LeanDev.ITree.Effect} {MSpecs : LLBC.ThreadId → LeanDev.ITree.Iris.MagicSpecs GF Eff}
    (hsub : ↑LLBC.Iris.syncN ⊆ E)
    {lp : LinkedProgNested Eff}
    (hnodup : (lp.allSigs.map (·.name)).Nodup)
    (hext_wf : ∀ ef ∈ lp.externFuns, ef.WellFormedDag)
    (hbc : ∀ fd ∈ lp.safeFuns, ∃ f_sem, lp.fnEnv fd.decl.name = some f_sem ∧
      BorrowChecksSafeNested lp.toSymbolicProg lp.fnEnv fd.toSymbolicFunDecl f_sem)
    (hsafe_sound : SafeFnBodySoundNestedProp st GF lp MSpecs)
    (hext_sound : ∀ ef ∈ lp.externFuns, ExternFnBodySoundNested st MSpecs lp ef)
    {sig : LLBC.FunSig} (hfind_sig : lp.findSig? sig.name = some sig)
    (hparams : sig.params = [])
    (hnb : (LLBCSharp.toSymbolicTy sig.retTy).hasBorrows = Bool.false)
    {f_sem : LLBCSharp.FnSem Eff} (hfind_sem : lp.fnEnv sig.name = some f_sem)
    (φ : LLBCSharp.DataVal → Prop)
    (hout : sig.outlives = [] := by rfl) :
    let _ : LLBC.Iris.LLBCGS hlc GF := lpNestedGS lp;
    ⊢@{IProp GF}
      LLBC.Iris.ownPLProg lp.toPLProg -∗
      LeanDev.ITree.Iris.wp (MSpecs γt) E (f_sem [])
        (fun r => iprop(⌜Sum.casesOn r (fun ret => φ ret.1) (fun _ => False)⌝)) -∗
      LLBC.Iris.LWP γt (PL.Iris.Expr.call sig.name []) st E (fun w => iprop(
        ⌜∃ (vs_ret : PL.PLVal) (v_ret_llbc : LLBC.Val) (hv_ret : LLBCSharp.DataVal),
          w = .val vs_ret ∧ vs_ret.length = sig.retTy.sizeof ∧
          LLBCSharp.IrisWP.OwnPlainValTy (LLBCSharp.toSymbolicTy sig.retTy) v_ret_llbc hv_ret ∧
          LLBC.PlainValConcretizes v_ret_llbc vs_ret ∧
          φ hv_ret⌝)) := by
  letI : LLBC.Iris.LLBCGS hlc GF := lpNestedGS lp
  have hws_plain :
      !(LLBCSharp.nestedInnerRegionsOf sig.regions []
          (LLBCSharp.toSymbolicTy sig.retTy)).isEmpty = Bool.true →
        LLBCSharp.wellShapedNested2Sig sig.regions []
          (LLBCSharp.toSymbolicTy sig.retTy) = Bool.true := by
    intro hne
    rw [nestedInnerRegionsOf_nil_of_hasBorrows_false sig.regions hnb] at hne
    simp at hne
  iintro #Hprog Hwp
  ihave Hwp_e := linkedProgNested_itree_wpWith_to_pl_wp_dag (γt := γt) (st := st) (MSpecs := MSpecs)
    hsub hnodup hext_wf hbc hsafe_sound hext_sound hfind_sig hparams hws_plain hout hfind_sem
    ⟨iprop(False), iprop(False)⟩
    (fun r => iprop(⌜Sum.casesOn r (fun ret => φ ret.1) (fun _ => False)⌝)) $$ Hprog Hwp
  iapply (LLBC.Iris.lwp_mono (fun w => by
    iintro (⟨_, Hfalse⟩ | ⟨%_, _, %hfalse⟩ |
      ⟨%vs_ret, %v_ret_llbc, %hv_ret, %backHVs, ⟨%hw, %hlen, %htm, _⟩, Hvc, %hφ⟩)
    · iexfalso; iexact Hfalse
    · exact False.elim hfalse
    · have hp := htm.inv_plain hnb
      icases (LLBC.Iris.hasValConcretizes_iff_plain
        (LLBCSharp.IrisWP.OwnPlainValTy.to_llbc.mp hp)).mp $$ Hvc with %hvc
      ipureintro; exact ⟨vs_ret, v_ret_llbc, hv_ret, hw, hlen, hp, hvc, hφ⟩)) $$ Hwp_e

/-- Plain-return specialization of `linkedProgNested_itree_wpWith_to_pl_wp` under panic-free
    `ITree` `wp`, producing pure `LLBC.PlainValConcretizes v_ret_llbc vs_ret`. -/
theorem linkedProgNested_itree_wpWith_to_pl_wp_plain {hlc : HasLC} {γt : LLBC.ThreadId}
    {st : Stuckness} {E : CoPset} {GF : BundledGFunctors} [LLBC.Iris.LLBCBaseGS hlc GF]
    {Eff : LeanDev.ITree.Effect} {MSpecs : LLBC.ThreadId → LeanDev.ITree.Iris.MagicSpecs GF Eff}
    (hsub : ↑LLBC.Iris.syncN ⊆ E)
    {lp : LinkedProgNested Eff}
    (hnodup : (lp.allSigs.map (·.name)).Nodup)
    (hext_wf : ∀ ef ∈ lp.externFuns, ef.WellFormed)
    (hbc : ∀ fd ∈ lp.safeFuns, ∃ f_sem, lp.fnEnv fd.decl.name = some f_sem ∧
      BorrowChecksSafeNested lp.toSymbolicProg lp.fnEnv fd.toSymbolicFunDecl f_sem)
    (hsafe_sound : SafeFnBodySoundNestedProp st GF lp MSpecs)
    (hext_sound : ∀ ef ∈ lp.externFuns, ExternFnBodySoundNested st MSpecs lp ef)
    {sig : LLBC.FunSig} (hfind_sig : lp.findSig? sig.name = some sig)
    (hparams : sig.params = [])
    (hnb : (LLBCSharp.toSymbolicTy sig.retTy).hasBorrows = Bool.false)
    {f_sem : LLBCSharp.FnSem Eff} (hfind_sem : lp.fnEnv sig.name = some f_sem)
    (φ : LLBCSharp.DataVal → Prop)
    (hout : sig.outlives = [] := by rfl) :
    let _ : LLBC.Iris.LLBCGS hlc GF := lpNestedGS lp;
    ⊢@{IProp GF}
      LLBC.Iris.ownPLProg lp.toPLProg -∗
      LeanDev.ITree.Iris.wp (MSpecs γt) E (f_sem [])
        (fun r => iprop(⌜Sum.casesOn r (fun ret => φ ret.1) (fun _ => False)⌝)) -∗
      LLBC.Iris.LWP γt (PL.Iris.Expr.call sig.name []) st E (fun w => iprop(
        ⌜∃ (vs_ret : PL.PLVal) (v_ret_llbc : LLBC.Val) (hv_ret : LLBCSharp.DataVal),
          w = .val vs_ret ∧ vs_ret.length = sig.retTy.sizeof ∧
          LLBCSharp.IrisWP.OwnPlainValTy (LLBCSharp.toSymbolicTy sig.retTy) v_ret_llbc hv_ret ∧
          LLBC.PlainValConcretizes v_ret_llbc vs_ret ∧
          φ hv_ret⌝)) :=
  linkedProgNested_itree_wpWith_to_pl_wp_plain_dag hsub hnodup
    (fun ef h => (hext_wf ef h).to_wellFormedDag) hbc hsafe_sound hext_sound
    hfind_sig hparams hnb hfind_sem φ hout

/-! ## 6. End-to-End `PL` `.NotStuck` Adequacy for `LinkedProgNested` -/

abbrev PLCallPostITreeNestedSig {Eff : LeanDev.ITree.Effect} (sig : LLBC.FunSig)
    (φ_abort : Prop) (φ_panic : LLBCSharp.FnPanicData Eff → Prop)
    (φ : LLBCSharp.FnRetData Eff → Prop) : PL.Iris.RtVal → Prop := fun w =>
  (w = .eff .abort ∧ φ_abort) ∨
  (∃ panicBacks : List (LLBCSharp.BackClosure Eff),
    w = .eff .panic ∧ panicBacks.length = expectedBackCountNested sig ∧
    φ_panic (if sig.emitBack || (LLBCSharp.toSymbolicTy sig.retTy).hasNonStaticMutBorrows
             then panicBacks else [])) ∨
  ∃ (vs_ret : PL.PLVal) (v_ret_llbc : LLBC.Val) (hv_ret : LLBCSharp.DataVal)
      (backHVs : List (LLBCSharp.BackClosure Eff)),
    w = .val vs_ret ∧ vs_ret.length = sig.retTy.sizeof ∧
    LLBCSharp.IrisWP.TyMatchesLLBC (LLBCSharp.toSymbolicTy sig.retTy) v_ret_llbc hv_ret ∧
    backHVs.length = expectedBackCountNested sig ∧
    φ (hv_ret,
      if sig.emitBack || (LLBCSharp.toSymbolicTy sig.retTy).hasNonStaticMutBorrows
      then backHVs else [])

private theorem adequate_mono {s : _root_.Iris.Stuckness}
    {e₁ : PL.Iris.Expr} {σ₁ : PL.Iris.RtState} {φ ψ : PL.Iris.RtVal → PL.Iris.RtState → Prop}
    (had : _root_.Iris.ProgramLogic.adequate s e₁ σ₁ φ)
    (himp : ∀ v σ, φ v σ → ψ v σ) :
    _root_.Iris.ProgramLogic.adequate s e₁ σ₁ ψ where
  adequate_result t₂ σ₂ v₂ hs := himp v₂ σ₂ (had.adequate_result t₂ σ₂ v₂ hs)
  adequate_not_stuck := had.adequate_not_stuck

private theorem plCallPostPlain_eq_lit {τ : LLBC.Ty} {l : LLBC.Lit} {w : PL.Iris.RtVal}
    {vs_ret : PL.PLVal} {v_ret_llbc : LLBC.Val} {hv_ret : LLBCSharp.DataVal}
    (hw : w = .val vs_ret)
    (hp : LLBCSharp.IrisWP.OwnPlainValTy (LLBCSharp.toSymbolicTy τ) v_ret_llbc hv_ret)
    (hvc : LLBC.PlainValConcretizes v_ret_llbc vs_ret)
    (hlit : hv_ret = .lit l) :
    w = .val [.lit (PL.compileLit l)] := by
  subst hw hlit
  have hpv := hp.to_ownPlainVal
  cases hpv with
  | lit _ =>
    dsimp only [LLBC.PlainValConcretizes] at hvc
    subst hvc
    rfl

private theorem pl_adequacy_lwp
    {GF : BundledGFunctors} [LLBC.Iris.LLBCBaseGpreS .hasLC GF]
    {Eff : LeanDev.ITree.Effect} {lp : LinkedProgNested Eff}
    (hnodup : (lp.allSigs.map (·.name)).Nodup)
    (hext_wf : ∀ ef ∈ lp.externFuns, ef.WellFormedDag)
    (e : PL.Iris.Expr) (φ : PL.Iris.RtVal → Prop)
    (Hwp : ∀ [LLBC.Iris.LLBCBaseGS .hasLC GF] (γt : LLBC.ThreadId),
      let _ : LLBC.Iris.LLBCGS .hasLC GF := lpNestedGS lp;
      ⊢@{IProp GF} LLBC.Iris.ownPLProg lp.toPLProg -∗
        LLBC.Iris.LWP γt e .NotStuck ⊤ (fun v => iprop(⌜φ v⌝))) :
    _root_.Iris.ProgramLogic.adequate .NotStuck e
      (initPLProgRtState lp.toPLProg) (fun v _ => φ v) := by
  have hnd_pl := toPLProg_nodup lp hnodup (fun ef he => (hext_wf ef he).1.1)
  refine _root_.Iris.ProgramLogic.wp_adequacy (GF := GF) .NotStuck e
    (initPLProgRtState lp.toPLProg) φ ?_
  intro inst κs
  imod PL.Iris.plGhost_init_empty_names (GF := GF) (PL.Iris.Prog.toFnEnv lp.toPLProg)
    with ⟨%γfn, %γsz, %γcell, Hσ, Hfns⟩
  let instBase : LLBC.Iris.LLBCBaseGS .hasLC GF :=
    { toLLBCBaseGpreS := inferInstance
      invGS := inst
      fnName := γfn
      sizeName := γsz
      cellName := γcell }
  letI instLLBC : LLBC.Iris.LLBCGS .hasLC GF := lpNestedGS lp
  imod LLBC.Iris.llbcThread_alloc_empty (hlc := .hasLC) (GF := GF) with ⟨%γt, Hth⟩
  ihave #Hprog : LLBC.Iris.ownPLProg lp.toPLProg $$ [Hfns]
  · iapply (LLBC.Iris.ownPLProg_of_toFnEnv lp.toPLProg hnd_pl); iexact Hfns
  ihave Hwp_l : LLBC.Iris.LWP γt e .NotStuck ⊤ (fun v => iprop(⌜φ v⌝)) $$ [Hprog]
  · iapply (@Hwp instBase γt) $$ Hprog
  ihave Hwp' : WP e @ Stuckness.NotStuck; ⊤ {{ v, LLBC.Iris.LLBCThread γt ∗ ⌜φ v⌝ }} $$ [Hwp_l Hth]
  · irevert Hwp_l; unfold LLBC.Iris.LWP; iintro Hwp_l; iapply Hwp_l $$ Hth
  imodintro
  iexists (fun σ _ => PL.Iris.PLStateInterp σ), (fun _ => iprop(True))
  simp only []; iframe Hσ
  iapply wp_wand $$ Hwp'
  iintro %v ⟨_, %hφ⟩; ipureintro; exact hφ

/-- General custom-`GF` `.NotStuck` adequacy for `LinkedProgNested` under `ExternFunNested.WellFormedDag`:
    supports allocating custom ghost invariants inside `|={⊤}=>` before choosing
    `MSpecs : LLBC.ThreadId → MagicSpecs GF Eff`. -/
theorem pl_safe_of_linkedProgDag_wp_gen
    {GF : BundledGFunctors} [LLBC.Iris.LLBCBaseGpreS .hasLC GF]
    {Eff : LeanDev.ITree.Effect} {lp : LinkedProgNested Eff}
    (hnodup : (lp.allSigs.map (·.name)).Nodup) (hext_wf : ∀ ef ∈ lp.externFuns, ef.WellFormedDag)
    (hbc : ∀ fd ∈ lp.safeFuns, ∃ f_sem, lp.fnEnv fd.decl.name = some f_sem ∧
      BorrowChecksSafeNested lp.toSymbolicProg lp.fnEnv fd.toSymbolicFunDecl f_sem)
    {sig : LLBC.FunSig} (hfind_sig : lp.findSig? sig.name = some sig) (hparams : sig.params = [])
    (hws : !(LLBCSharp.nestedInnerRegionsOf sig.regions []
        (LLBCSharp.toSymbolicTy sig.retTy)).isEmpty = Bool.true →
      LLBCSharp.wellShapedNested2Sig sig.regions []
        (LLBCSharp.toSymbolicTy sig.retTy) = Bool.true := by decide)
    (hout : sig.outlives = [] := by rfl)
    {f_sem : LLBCSharp.FnSem Eff} (hfind_sem : lp.fnEnv sig.name = some f_sem)
    (φ_unwind φ_abort : Prop)
    (φ_panic : LLBCSharp.FnPanicData Eff → Prop)
    (φ : LLBCSharp.FnRetData Eff → Prop)
    (Hinit : ∀ [LLBC.Iris.LLBCBaseGS .hasLC GF] (γt : LLBC.ThreadId),
      let _ : LLBC.Iris.LLBCGS .hasLC GF := lpNestedGS lp;
      ⊢@{IProp GF} |={⊤}=>
        ∃ (MSpecs : LLBC.ThreadId → LeanDev.ITree.Iris.MagicSpecs GF Eff),
          ⌜SafeFnBodySoundNestedProp .NotStuck GF lp MSpecs ∧
            ∀ ef ∈ lp.externFuns, ExternFnBodySoundNested .NotStuck MSpecs lp ef⌝ ∗
          LeanDev.ITree.Iris.wpWithAbort (MSpecs γt) ⊤ iprop(⌜φ_unwind⌝) iprop(⌜φ_abort⌝) (f_sem [])
            (fun r => iprop(⌜Sum.casesOn r φ φ_panic⌝))) :
    _root_.Iris.ProgramLogic.adequate .NotStuck (PL.Iris.Expr.call sig.name [])
      (initPLProgRtState lp.toPLProg)
      (fun v _ => PLCallPostITreeNestedSig sig φ_abort φ_panic φ v) := by
  refine pl_adequacy_lwp hnodup hext_wf (PL.Iris.Expr.call sig.name [])
    (PLCallPostITreeNestedSig sig φ_abort φ_panic φ) (fun [LLBC.Iris.LLBCBaseGS .hasLC GF] γt => ?_)
  letI : LLBC.Iris.LLBCGS .hasLC GF := lpNestedGS lp
  iintro #Hprog; iapply LLBC.Iris.LUpd_lwp; unfold LLBC.Iris.LUpd; iintro Hth
  imod (@Hinit inferInstance γt) with ⟨%MSpecs, ⟨%hsafe_sound, %hext_sound⟩, Hwp_h⟩
  imodintro; iframe Hth
  ihave Hwp_e := linkedProgNested_itree_wpWith_to_pl_wp_dag (γt := γt) (st := .NotStuck) (E := ⊤)
    CoPset.subseteq_top hnodup hext_wf hbc hsafe_sound hext_sound
    hfind_sig hparams hws hout hfind_sem ⟨iprop(⌜φ_unwind⌝), iprop(⌜φ_abort⌝)⟩
    (fun r => iprop(⌜Sum.casesOn r φ φ_panic⌝)) $$ Hprog Hwp_h
  iapply (LLBC.Iris.lwp_mono (fun w => by
    iintro (⟨%hw, %ha⟩ | ⟨%panicBacks, ⟨%hw, %hlen_p⟩, %hp⟩ |
      ⟨%vs_ret, %v_ret_llbc, %hv_ret, %backHVs, ⟨%hw, %hlen, %htm, %hlen_b⟩, _, %hφ⟩)
    · ipureintro; exact .inl ⟨hw, ha⟩
    · ipureintro; exact .inr (.inl ⟨panicBacks, hw, hlen_p, hp⟩)
    · ipureintro; exact .inr (.inr ⟨vs_ret, v_ret_llbc, hv_ret, backHVs, hw, hlen, htm, hlen_b, hφ⟩))) $$ Hwp_e

/-- General custom-`GF` `.NotStuck` adequacy for `LinkedProgNested`: supports allocating custom ghost
    invariants inside `|={⊤}=>` before choosing `MSpecs : LLBC.ThreadId → MagicSpecs GF Eff`. -/
theorem pl_safe_of_linkedProgNested_wp_gen
    {GF : BundledGFunctors} [LLBC.Iris.LLBCBaseGpreS .hasLC GF]
    {Eff : LeanDev.ITree.Effect} {lp : LinkedProgNested Eff}
    (hnodup : (lp.allSigs.map (·.name)).Nodup) (hext_wf : ∀ ef ∈ lp.externFuns, ef.WellFormed)
    (hbc : ∀ fd ∈ lp.safeFuns, ∃ f_sem, lp.fnEnv fd.decl.name = some f_sem ∧
      BorrowChecksSafeNested lp.toSymbolicProg lp.fnEnv fd.toSymbolicFunDecl f_sem)
    {sig : LLBC.FunSig} (hfind_sig : lp.findSig? sig.name = some sig) (hparams : sig.params = [])
    (hws : !(LLBCSharp.nestedInnerRegionsOf sig.regions []
        (LLBCSharp.toSymbolicTy sig.retTy)).isEmpty = Bool.true →
      LLBCSharp.wellShapedNested2Sig sig.regions []
        (LLBCSharp.toSymbolicTy sig.retTy) = Bool.true := by decide)
    (hout : sig.outlives = [] := by rfl)
    {f_sem : LLBCSharp.FnSem Eff} (hfind_sem : lp.fnEnv sig.name = some f_sem)
    (φ_unwind φ_abort : Prop)
    (φ_panic : LLBCSharp.FnPanicData Eff → Prop)
    (φ : LLBCSharp.FnRetData Eff → Prop)
    (Hinit : ∀ [LLBC.Iris.LLBCBaseGS .hasLC GF] (γt : LLBC.ThreadId),
      let _ : LLBC.Iris.LLBCGS .hasLC GF := lpNestedGS lp;
      ⊢@{IProp GF} |={⊤}=>
        ∃ (MSpecs : LLBC.ThreadId → LeanDev.ITree.Iris.MagicSpecs GF Eff),
          ⌜SafeFnBodySoundNestedProp .NotStuck GF lp MSpecs ∧
            ∀ ef ∈ lp.externFuns, ExternFnBodySoundNested .NotStuck MSpecs lp ef⌝ ∗
          LeanDev.ITree.Iris.wpWithAbort (MSpecs γt) ⊤ iprop(⌜φ_unwind⌝) iprop(⌜φ_abort⌝) (f_sem [])
            (fun r => iprop(⌜Sum.casesOn r φ φ_panic⌝))) :
    _root_.Iris.ProgramLogic.adequate .NotStuck (PL.Iris.Expr.call sig.name [])
      (initPLProgRtState lp.toPLProg)
      (fun v _ => PLCallPostITreeNestedSig sig φ_abort φ_panic φ v) :=
  pl_safe_of_linkedProgDag_wp_gen hnodup (fun ef h => (hext_wf ef h).to_wellFormedDag) hbc
    hfind_sig hparams hws hout hfind_sem φ_unwind φ_abort φ_panic φ Hinit

/-- Unwind- and abort-tolerant plain-return adequacy for `LinkedProgNested` under arbitrary `GF`
    and `ExternFunNested.WellFormedDag`. -/
theorem pl_safe_allow_unwind_abort_of_linkedProgDag_wp_gen
    {GF : BundledGFunctors} [LLBC.Iris.LLBCBaseGpreS .hasLC GF]
    {Eff : LeanDev.ITree.Effect} {lp : LinkedProgNested Eff}
    (hnodup : (lp.allSigs.map (·.name)).Nodup) (hext_wf : ∀ ef ∈ lp.externFuns, ef.WellFormedDag)
    (hbc : ∀ fd ∈ lp.safeFuns, ∃ f_sem, lp.fnEnv fd.decl.name = some f_sem ∧
      BorrowChecksSafeNested lp.toSymbolicProg lp.fnEnv fd.toSymbolicFunDecl f_sem)
    {sig : LLBC.FunSig} (hfind_sig : lp.findSig? sig.name = some sig)
    (hparams : sig.params = [] := by rfl)
    (hnb : (LLBCSharp.toSymbolicTy sig.retTy).hasBorrows = Bool.false := by rfl)
    {f_sem : LLBCSharp.FnSem Eff} (hfind_sem : lp.fnEnv sig.name = some f_sem)
    (allowUnwind allowAbort : Prop)
    (φ : LLBCSharp.DataVal → Prop)
    (Hinit : ∀ [LLBC.Iris.LLBCBaseGS .hasLC GF] (γt : LLBC.ThreadId),
      let _ : LLBC.Iris.LLBCGS .hasLC GF := lpNestedGS lp;
      ⊢@{IProp GF} |={⊤}=>
        ∃ (MSpecs : LLBC.ThreadId → LeanDev.ITree.Iris.MagicSpecs GF Eff),
          ⌜SafeFnBodySoundNestedProp .NotStuck GF lp MSpecs ∧
            ∀ ef ∈ lp.externFuns, ExternFnBodySoundNested .NotStuck MSpecs lp ef⌝ ∗
          LeanDev.ITree.Iris.wpWithAbort (MSpecs γt) ⊤ iprop(⌜allowUnwind⌝) iprop(⌜allowAbort⌝)
            (f_sem [])
            (fun r => iprop(⌜Sum.casesOn r (fun ret => φ ret.1) (fun _ => allowUnwind)⌝)))
    (hout : sig.outlives = [] := by rfl) :
    _root_.Iris.ProgramLogic.adequate .NotStuck (PL.Iris.Expr.call sig.name [])
      (initPLProgRtState lp.toPLProg)
      (fun v _ => PLCallPostITreePlainSig sig φ v ∨ (allowUnwind ∧ v = .eff .panic) ∨
        (allowAbort ∧ v = .eff .abort)) := by
  refine pl_adequacy_lwp hnodup hext_wf (PL.Iris.Expr.call sig.name [])
    (fun v => PLCallPostITreePlainSig sig φ v ∨ (allowUnwind ∧ v = .eff .panic) ∨
      (allowAbort ∧ v = .eff .abort))
    (fun [LLBC.Iris.LLBCBaseGS .hasLC GF] γt => ?_)
  letI : LLBC.Iris.LLBCGS .hasLC GF := lpNestedGS lp
  iintro #Hprog; iapply LLBC.Iris.LUpd_lwp; unfold LLBC.Iris.LUpd; iintro Hth
  imod (@Hinit inferInstance γt) with ⟨%MSpecs, ⟨%hsafe_sound, %hext_sound⟩, Hwp_h⟩
  imodintro; iframe Hth
  iapply linkedProgNested_itree_wpWithFail_to_pl_wp_plain_dag (γt := γt) (st := .NotStuck) (E := ⊤)
    CoPset.subseteq_top hnodup hext_wf hbc hsafe_sound hext_sound
    hfind_sig hparams hnb hfind_sem allowUnwind allowAbort φ hout $$ Hprog Hwp_h

/-- Unwind- and abort-tolerant plain-return adequacy for `LinkedProgNested` under arbitrary `GF`. -/
theorem pl_safe_allow_unwind_abort_of_linkedProgNested_wp_gen
    {GF : BundledGFunctors} [LLBC.Iris.LLBCBaseGpreS .hasLC GF]
    {Eff : LeanDev.ITree.Effect} {lp : LinkedProgNested Eff}
    (hnodup : (lp.allSigs.map (·.name)).Nodup) (hext_wf : ∀ ef ∈ lp.externFuns, ef.WellFormed)
    (hbc : ∀ fd ∈ lp.safeFuns, ∃ f_sem, lp.fnEnv fd.decl.name = some f_sem ∧
      BorrowChecksSafeNested lp.toSymbolicProg lp.fnEnv fd.toSymbolicFunDecl f_sem)
    {sig : LLBC.FunSig} (hfind_sig : lp.findSig? sig.name = some sig)
    (hparams : sig.params = [] := by rfl)
    (hnb : (LLBCSharp.toSymbolicTy sig.retTy).hasBorrows = Bool.false := by rfl)
    {f_sem : LLBCSharp.FnSem Eff} (hfind_sem : lp.fnEnv sig.name = some f_sem)
    (allowUnwind allowAbort : Prop)
    (φ : LLBCSharp.DataVal → Prop)
    (Hinit : ∀ [LLBC.Iris.LLBCBaseGS .hasLC GF] (γt : LLBC.ThreadId),
      let _ : LLBC.Iris.LLBCGS .hasLC GF := lpNestedGS lp;
      ⊢@{IProp GF} |={⊤}=>
        ∃ (MSpecs : LLBC.ThreadId → LeanDev.ITree.Iris.MagicSpecs GF Eff),
          ⌜SafeFnBodySoundNestedProp .NotStuck GF lp MSpecs ∧
            ∀ ef ∈ lp.externFuns, ExternFnBodySoundNested .NotStuck MSpecs lp ef⌝ ∗
          LeanDev.ITree.Iris.wpWithAbort (MSpecs γt) ⊤ iprop(⌜allowUnwind⌝) iprop(⌜allowAbort⌝)
            (f_sem [])
            (fun r => iprop(⌜Sum.casesOn r (fun ret => φ ret.1) (fun _ => allowUnwind)⌝)))
    (hout : sig.outlives = [] := by rfl) :
    _root_.Iris.ProgramLogic.adequate .NotStuck (PL.Iris.Expr.call sig.name [])
      (initPLProgRtState lp.toPLProg)
      (fun v _ => PLCallPostITreePlainSig sig φ v ∨ (allowUnwind ∧ v = .eff .panic) ∨
        (allowAbort ∧ v = .eff .abort)) :=
  pl_safe_allow_unwind_abort_of_linkedProgDag_wp_gen hnodup
    (fun ef h => (hext_wf ef h).to_wellFormedDag) hbc
    hfind_sig hparams hnb hfind_sem allowUnwind allowAbort φ Hinit hout

/-- Specialization proving termination at `.eff .abort` under `ExternFunNested.WellFormedDag`. -/
theorem pl_adequate_abort_of_linkedProgDag_wp_gen
    {GF : BundledGFunctors} [LLBC.Iris.LLBCBaseGpreS .hasLC GF]
    {Eff : LeanDev.ITree.Effect} {lp : LinkedProgNested Eff}
    (hnodup : (lp.allSigs.map (·.name)).Nodup) (hext_wf : ∀ ef ∈ lp.externFuns, ef.WellFormedDag)
    (hbc : ∀ fd ∈ lp.safeFuns, ∃ f_sem, lp.fnEnv fd.decl.name = some f_sem ∧
      BorrowChecksSafeNested lp.toSymbolicProg lp.fnEnv fd.toSymbolicFunDecl f_sem)
    {sig : LLBC.FunSig} (hfind_sig : lp.findSig? sig.name = some sig)
    (hparams : sig.params = [] := by rfl)
    (hnb : (LLBCSharp.toSymbolicTy sig.retTy).hasBorrows = Bool.false := by rfl)
    {f_sem : LLBCSharp.FnSem Eff} (hfind_sem : lp.fnEnv sig.name = some f_sem)
    (Hinit : ∀ [LLBC.Iris.LLBCBaseGS .hasLC GF] (γt : LLBC.ThreadId),
      let _ : LLBC.Iris.LLBCGS .hasLC GF := lpNestedGS lp;
      ⊢@{IProp GF} |={⊤}=>
        ∃ (MSpecs : LLBC.ThreadId → LeanDev.ITree.Iris.MagicSpecs GF Eff),
          ⌜SafeFnBodySoundNestedProp .NotStuck GF lp MSpecs ∧
            ∀ ef ∈ lp.externFuns, ExternFnBodySoundNested .NotStuck MSpecs lp ef⌝ ∗
          LeanDev.ITree.Iris.wpWithAbort (MSpecs γt) ⊤ iprop(False) iprop(True)
            (f_sem []) (fun _ => iprop(False)))
    (hout : sig.outlives = [] := by rfl) :
    _root_.Iris.ProgramLogic.adequate .NotStuck (PL.Iris.Expr.call sig.name [])
      (initPLProgRtState lp.toPLProg) (fun v _ => v = .eff .abort) := by
  have had := pl_safe_allow_unwind_abort_of_linkedProgDag_wp_gen (GF := GF)
    hnodup hext_wf hbc hfind_sig hparams hnb hfind_sem False True (fun _ => False)
    (fun [inst : LLBC.Iris.LLBCBaseGS .hasLC GF] γt => by
      imod (@Hinit inst γt) with ⟨%MSpecs, %hsound, Hwp⟩
      imodintro; iexists MSpecs
      isplitl []; · ipureintro; exact hsound
      iapply (LeanDev.ITree.Iris.wpWithAbort_wand_fupd (MSpecs := MSpecs γt) (M := ⊤)) $$ [] [] [] Hwp
      · iintro Hfalse; iexfalso; iexact Hfalse
      · iintro _; imodintro; ipureintro; trivial
      · iintro %_ Hfalse; iexfalso; iexact Hfalse)
    hout
  exact adequate_mono had fun v _ h => by
    rcases h with ⟨_, _, _, _, _, _, _, hf⟩ | ⟨hf, _⟩ | ⟨_, hv⟩
    · exact False.elim hf
    · exact False.elim hf
    · exact hv

/-- Specialization proving termination at `.eff .abort` under `ExternFunNested.WellFormed`. -/
theorem pl_adequate_abort_of_linkedProgNested_wp_gen
    {GF : BundledGFunctors} [LLBC.Iris.LLBCBaseGpreS .hasLC GF]
    {Eff : LeanDev.ITree.Effect} {lp : LinkedProgNested Eff}
    (hnodup : (lp.allSigs.map (·.name)).Nodup) (hext_wf : ∀ ef ∈ lp.externFuns, ef.WellFormed)
    (hbc : ∀ fd ∈ lp.safeFuns, ∃ f_sem, lp.fnEnv fd.decl.name = some f_sem ∧
      BorrowChecksSafeNested lp.toSymbolicProg lp.fnEnv fd.toSymbolicFunDecl f_sem)
    {sig : LLBC.FunSig} (hfind_sig : lp.findSig? sig.name = some sig)
    (hparams : sig.params = [] := by rfl)
    (hnb : (LLBCSharp.toSymbolicTy sig.retTy).hasBorrows = Bool.false := by rfl)
    {f_sem : LLBCSharp.FnSem Eff} (hfind_sem : lp.fnEnv sig.name = some f_sem)
    (Hinit : ∀ [LLBC.Iris.LLBCBaseGS .hasLC GF] (γt : LLBC.ThreadId),
      let _ : LLBC.Iris.LLBCGS .hasLC GF := lpNestedGS lp;
      ⊢@{IProp GF} |={⊤}=>
        ∃ (MSpecs : LLBC.ThreadId → LeanDev.ITree.Iris.MagicSpecs GF Eff),
          ⌜SafeFnBodySoundNestedProp .NotStuck GF lp MSpecs ∧
            ∀ ef ∈ lp.externFuns, ExternFnBodySoundNested .NotStuck MSpecs lp ef⌝ ∗
          LeanDev.ITree.Iris.wpWithAbort (MSpecs γt) ⊤ iprop(False) iprop(True)
            (f_sem []) (fun _ => iprop(False)))
    (hout : sig.outlives = [] := by rfl) :
    _root_.Iris.ProgramLogic.adequate .NotStuck (PL.Iris.Expr.call sig.name [])
      (initPLProgRtState lp.toPLProg) (fun v _ => v = .eff .abort) :=
  pl_adequate_abort_of_linkedProgDag_wp_gen (GF := GF) hnodup
    (fun ef h => (hext_wf ef h).to_wellFormedDag) hbc hfind_sig hparams hnb hfind_sem Hinit hout

/-- Plain-return specialization of `pl_safe_of_linkedProgDag_wp_gen`. -/
theorem pl_safe_of_linkedProgDag_wp_plain_gen
    {GF : BundledGFunctors} [LLBC.Iris.LLBCBaseGpreS .hasLC GF]
    {Eff : LeanDev.ITree.Effect} {lp : LinkedProgNested Eff}
    (hnodup : (lp.allSigs.map (·.name)).Nodup) (hext_wf : ∀ ef ∈ lp.externFuns, ef.WellFormedDag)
    (hbc : ∀ fd ∈ lp.safeFuns, ∃ f_sem, lp.fnEnv fd.decl.name = some f_sem ∧
      BorrowChecksSafeNested lp.toSymbolicProg lp.fnEnv fd.toSymbolicFunDecl f_sem)
    {sig : LLBC.FunSig} (hfind_sig : lp.findSig? sig.name = some sig)
    (hparams : sig.params = [] := by rfl)
    (hnb : (LLBCSharp.toSymbolicTy sig.retTy).hasBorrows = Bool.false := by rfl)
    {f_sem : LLBCSharp.FnSem Eff} (hfind_sem : lp.fnEnv sig.name = some f_sem)
    (φ : LLBCSharp.DataVal → Prop)
    (Hinit : ∀ [LLBC.Iris.LLBCBaseGS .hasLC GF] (γt : LLBC.ThreadId),
      let _ : LLBC.Iris.LLBCGS .hasLC GF := lpNestedGS lp;
      ⊢@{IProp GF} |={⊤}=>
        ∃ (MSpecs : LLBC.ThreadId → LeanDev.ITree.Iris.MagicSpecs GF Eff),
          ⌜SafeFnBodySoundNestedProp .NotStuck GF lp MSpecs ∧
            ∀ ef ∈ lp.externFuns, ExternFnBodySoundNested .NotStuck MSpecs lp ef⌝ ∗
          LeanDev.ITree.Iris.wp (MSpecs γt) ⊤ (f_sem [])
            (fun r => iprop(⌜Sum.casesOn r (fun ret => φ ret.1) (fun _ => False)⌝)))
    (hout : sig.outlives = [] := by rfl) :
    _root_.Iris.ProgramLogic.adequate .NotStuck (PL.Iris.Expr.call sig.name [])
      (initPLProgRtState lp.toPLProg) (fun v _ => PLCallPostITreePlainSig sig φ v) := by
  refine pl_adequacy_lwp hnodup hext_wf (PL.Iris.Expr.call sig.name [])
    (PLCallPostITreePlainSig sig φ) (fun [LLBC.Iris.LLBCBaseGS .hasLC GF] γt => ?_)
  letI : LLBC.Iris.LLBCGS .hasLC GF := lpNestedGS lp
  iintro #Hprog; iapply LLBC.Iris.LUpd_lwp; unfold LLBC.Iris.LUpd; iintro Hth
  imod (@Hinit inferInstance γt) with ⟨%MSpecs, ⟨%hsafe_sound, %hext_sound⟩, Hwp_h⟩
  imodintro; iframe Hth
  iapply linkedProgNested_itree_wpWith_to_pl_wp_plain_dag (γt := γt) (st := .NotStuck) (E := ⊤)
    CoPset.subseteq_top hnodup hext_wf hbc hsafe_sound hext_sound
    hfind_sig hparams hnb hfind_sem φ hout $$ Hprog Hwp_h

/-- Plain-return specialization of `pl_safe_of_linkedProgNested_wp_gen`. -/
theorem pl_safe_of_linkedProgNested_wp_plain_gen
    {GF : BundledGFunctors} [LLBC.Iris.LLBCBaseGpreS .hasLC GF]
    {Eff : LeanDev.ITree.Effect} {lp : LinkedProgNested Eff}
    (hnodup : (lp.allSigs.map (·.name)).Nodup) (hext_wf : ∀ ef ∈ lp.externFuns, ef.WellFormed)
    (hbc : ∀ fd ∈ lp.safeFuns, ∃ f_sem, lp.fnEnv fd.decl.name = some f_sem ∧
      BorrowChecksSafeNested lp.toSymbolicProg lp.fnEnv fd.toSymbolicFunDecl f_sem)
    {sig : LLBC.FunSig} (hfind_sig : lp.findSig? sig.name = some sig)
    (hparams : sig.params = [] := by rfl)
    (hnb : (LLBCSharp.toSymbolicTy sig.retTy).hasBorrows = Bool.false := by rfl)
    {f_sem : LLBCSharp.FnSem Eff} (hfind_sem : lp.fnEnv sig.name = some f_sem)
    (φ : LLBCSharp.DataVal → Prop)
    (Hinit : ∀ [LLBC.Iris.LLBCBaseGS .hasLC GF] (γt : LLBC.ThreadId),
      let _ : LLBC.Iris.LLBCGS .hasLC GF := lpNestedGS lp;
      ⊢@{IProp GF} |={⊤}=>
        ∃ (MSpecs : LLBC.ThreadId → LeanDev.ITree.Iris.MagicSpecs GF Eff),
          ⌜SafeFnBodySoundNestedProp .NotStuck GF lp MSpecs ∧
            ∀ ef ∈ lp.externFuns, ExternFnBodySoundNested .NotStuck MSpecs lp ef⌝ ∗
          LeanDev.ITree.Iris.wp (MSpecs γt) ⊤ (f_sem [])
            (fun r => iprop(⌜Sum.casesOn r (fun ret => φ ret.1) (fun _ => False)⌝)))
    (hout : sig.outlives = [] := by rfl) :
    _root_.Iris.ProgramLogic.adequate .NotStuck (PL.Iris.Expr.call sig.name [])
      (initPLProgRtState lp.toPLProg) (fun v _ => PLCallPostITreePlainSig sig φ v) :=
  pl_safe_of_linkedProgDag_wp_plain_gen hnodup (fun ef h => (hext_wf ef h).to_wellFormedDag) hbc
    hfind_sig hparams hnb hfind_sem φ Hinit hout

/-- Concrete-literal Iris `.NotStuck` adequacy for `LinkedProgNested` under arbitrary `GF`
    and `ExternFunNested.WellFormedDag`. -/
theorem pl_adequate_lit_of_linkedProgDag_wp_gen
    {GF : BundledGFunctors} [LLBC.Iris.LLBCBaseGpreS .hasLC GF]
    {Eff : LeanDev.ITree.Effect} {lp : LinkedProgNested Eff}
    (hnodup : (lp.allSigs.map (·.name)).Nodup) (hext_wf : ∀ ef ∈ lp.externFuns, ef.WellFormedDag)
    (hbc : ∀ fd ∈ lp.safeFuns, ∃ f_sem, lp.fnEnv fd.decl.name = some f_sem ∧
      BorrowChecksSafeNested lp.toSymbolicProg lp.fnEnv fd.toSymbolicFunDecl f_sem)
    {sig : LLBC.FunSig} (l : LLBC.Lit) (hfind_sig : lp.findSig? sig.name = some sig)
    (hparams : sig.params = [] := by rfl)
    (hnb : (LLBCSharp.toSymbolicTy sig.retTy).hasBorrows = Bool.false := by rfl)
    {f_sem : LLBCSharp.FnSem Eff} (hfind_sem : lp.fnEnv sig.name = some f_sem)
    (Hinit : ∀ [LLBC.Iris.LLBCBaseGS .hasLC GF] (γt : LLBC.ThreadId),
      let _ : LLBC.Iris.LLBCGS .hasLC GF := lpNestedGS lp;
      ⊢@{IProp GF} |={⊤}=>
        ∃ (MSpecs : LLBC.ThreadId → LeanDev.ITree.Iris.MagicSpecs GF Eff),
          ⌜SafeFnBodySoundNestedProp .NotStuck GF lp MSpecs ∧
            ∀ ef ∈ lp.externFuns, ExternFnBodySoundNested .NotStuck MSpecs lp ef⌝ ∗
          LeanDev.ITree.Iris.wp (MSpecs γt) ⊤ (f_sem [])
            (fun r => iprop(⌜Sum.casesOn r (fun ret => ret.1 = .lit l) (fun _ => False)⌝)))
    (hout : sig.outlives = [] := by rfl) :
    _root_.Iris.ProgramLogic.adequate .NotStuck
      (PL.Iris.Expr.call sig.name [])
      (initPLProgRtState lp.toPLProg)
      (fun v _ => v = .val [.lit (PL.compileLit l)]) := by
  have had := pl_safe_of_linkedProgDag_wp_plain_gen (GF := GF) hnodup hext_wf hbc
    hfind_sig hparams hnb hfind_sem (fun hv => hv = .lit l) Hinit hout
  exact adequate_mono had fun v _ ⟨vs_ret, v_ret_llbc, hv_ret, hw, _, hp, hvc, hφ⟩ =>
    plCallPostPlain_eq_lit hw hp hvc hφ

/-- Concrete-literal Iris `.NotStuck` adequacy for `LinkedProgNested` under arbitrary `GF`. -/
theorem pl_adequate_lit_of_linkedProgNested_wp_gen
    {GF : BundledGFunctors} [LLBC.Iris.LLBCBaseGpreS .hasLC GF]
    {Eff : LeanDev.ITree.Effect} {lp : LinkedProgNested Eff}
    (hnodup : (lp.allSigs.map (·.name)).Nodup) (hext_wf : ∀ ef ∈ lp.externFuns, ef.WellFormed)
    (hbc : ∀ fd ∈ lp.safeFuns, ∃ f_sem, lp.fnEnv fd.decl.name = some f_sem ∧
      BorrowChecksSafeNested lp.toSymbolicProg lp.fnEnv fd.toSymbolicFunDecl f_sem)
    {sig : LLBC.FunSig} (l : LLBC.Lit) (hfind_sig : lp.findSig? sig.name = some sig)
    (hparams : sig.params = [] := by rfl)
    (hnb : (LLBCSharp.toSymbolicTy sig.retTy).hasBorrows = Bool.false := by rfl)
    {f_sem : LLBCSharp.FnSem Eff} (hfind_sem : lp.fnEnv sig.name = some f_sem)
    (Hinit : ∀ [LLBC.Iris.LLBCBaseGS .hasLC GF] (γt : LLBC.ThreadId),
      let _ : LLBC.Iris.LLBCGS .hasLC GF := lpNestedGS lp;
      ⊢@{IProp GF} |={⊤}=>
        ∃ (MSpecs : LLBC.ThreadId → LeanDev.ITree.Iris.MagicSpecs GF Eff),
          ⌜SafeFnBodySoundNestedProp .NotStuck GF lp MSpecs ∧
            ∀ ef ∈ lp.externFuns, ExternFnBodySoundNested .NotStuck MSpecs lp ef⌝ ∗
          LeanDev.ITree.Iris.wp (MSpecs γt) ⊤ (f_sem [])
            (fun r => iprop(⌜Sum.casesOn r (fun ret => ret.1 = .lit l) (fun _ => False)⌝)))
    (hout : sig.outlives = [] := by rfl) :
    _root_.Iris.ProgramLogic.adequate .NotStuck
      (PL.Iris.Expr.call sig.name [])
      (initPLProgRtState lp.toPLProg)
      (fun v _ => v = .val [.lit (PL.compileLit l)]) :=
  pl_adequate_lit_of_linkedProgDag_wp_gen (GF := GF) hnodup
    (fun ef h => (hext_wf ef h).to_wellFormedDag) hbc l hfind_sig hparams hnb hfind_sem Hinit hout

private theorem pl_adequate_type_lit_of_linkedProgNested_itree_wp
    {Eff : LeanDev.ITree.Effect} {lp : LinkedProgNested Eff}
    (hnodup : (lp.allSigs.map (·.name)).Nodup)
    (hext_wf : ∀ ef ∈ lp.externFuns, ef.WellFormed)
    (hbc : ∀ fd ∈ lp.safeFuns, ∃ f_sem, lp.fnEnv fd.decl.name = some f_sem ∧
      BorrowChecksSafeNested lp.toSymbolicProg lp.fnEnv fd.toSymbolicFunDecl f_sem)
    (MSpecs : ∀ [LLBC.Iris.LLBCBaseGS .hasLC LLBC.Iris.LLBCS],
      let _ : LLBC.Iris.LLBCGS .hasLC LLBC.Iris.LLBCS := lpNestedGS lp;
      LLBC.ThreadId → LeanDev.ITree.Iris.MagicSpecs LLBC.Iris.LLBCS Eff)
    (hsafe_sound : ∀ [inst : LLBC.Iris.LLBCBaseGS .hasLC LLBC.Iris.LLBCS],
      SafeFnBodySoundNestedProp .NotStuck LLBC.Iris.LLBCS lp (@MSpecs inst))
    (hext_sound : ∀ [inst : LLBC.Iris.LLBCBaseGS .hasLC LLBC.Iris.LLBCS],
      ∀ ef ∈ lp.externFuns, ExternFnBodySoundNested .NotStuck (@MSpecs inst) lp ef)
    {sig : LLBC.FunSig} {α : Type} (toLit : α → LLBC.Lit) (a : α)
    (hfind_sig : lp.findSig? sig.name = some sig)
    (hparams : sig.params = [])
    (hnb : (LLBCSharp.toSymbolicTy sig.retTy).hasBorrows = Bool.false)
    (f_main : Unit → LeanDev.ITree.ITree (LeanDev.ITree.BaseE ⊕ₑ Eff) α)
    {f_sem : LLBCSharp.FnSem Eff} (hfind_sem : lp.fnEnv sig.name = some f_sem)
    {k_ret : α ⊕ PUnit → LeanDev.ITree.ITree (LeanDev.ITree.BaseE ⊕ₑ Eff) (LLBCSharp.FnOutcome Eff)}
    (hsem_eq : f_sem [] = LeanDev.ITree.ITree.bind (f_main ()).catchUnwind k_ret)
    (hwp : ∀ [inst : LLBC.Iris.LLBCBaseGS .hasLC LLBC.Iris.LLBCS] (γt : LLBC.ThreadId),
      let _ : LLBC.Iris.LLBCGS .hasLC LLBC.Iris.LLBCS := lpNestedGS lp;
      ⊢@{IProp LLBC.Iris.LLBCS}
        LeanDev.ITree.Iris.wp ((@MSpecs inst) γt) ⊤ (f_main ()) (fun r => iprop(⌜r = a⌝)))
    (hout : sig.outlives = [] := by rfl)
    (hk_inl : ∀ x, k_ret (.inl x) = .ret (.inl (.lit (toLit x), []))) :
    _root_.Iris.ProgramLogic.adequate .NotStuck
      (PL.Iris.Expr.call sig.name []) (initPLProgRtState lp.toPLProg)
      (fun v _ => v = .val [.lit (PL.compileLit (toLit a))]) := by
  refine pl_adequate_lit_of_linkedProgNested_wp_gen (GF := LLBC.Iris.LLBCS)
    hnodup hext_wf hbc (toLit a) hfind_sig hparams hnb hfind_sem
    (fun [inst : LLBC.Iris.LLBCBaseGS .hasLC LLBC.Iris.LLBCS] γt => ?_) hout
  imodintro; iexists (@MSpecs inst)
  isplitl []
  · ipureintro; exact ⟨@hsafe_sound inst, @hext_sound inst⟩
  · dsimp only [LeanDev.ITree.Iris.wp, LeanDev.ITree.Iris.wpWith]
    rw [hsem_eq, LeanDev.ITree.Iris.wpWithAbort_bind_eq, LeanDev.ITree.Iris.wpWithAbort_catchUnwind_eq]
    ihave Hwp_f : LeanDev.ITree.Iris.wp ((@MSpecs inst) γt) ⊤ (f_main ()) (fun r => iprop(⌜r = a⌝)) $$ []
    · iapply (@hwp inst γt)
    iapply (LeanDev.ITree.Iris.wpWithAbort_wand_fupd (MSpecs := (@MSpecs inst) γt) (M := ⊤)) $$ [] [] [] Hwp_f
    · iintro Hfalse; iexfalso; iexact Hfalse
    · iintro Hfalse; iexfalso; iexact Hfalse
    · iintro %x %hx; subst hx
      rw [hk_inl x, LeanDev.ITree.Iris.wpWithAbort_ret]
      imodintro; imodintro; ipureintro; rfl

/-- End-to-end `LLBCS` `.NotStuck` adequacy for an `int`-returning entry point in `LinkedProgNested Eff`. -/
theorem pl_adequate_int_of_linkedProgNested_itree_wp {Eff : LeanDev.ITree.Effect} {lp : LinkedProgNested Eff}
    (hnodup : (lp.allSigs.map (·.name)).Nodup) (hext_wf : ∀ ef ∈ lp.externFuns, ef.WellFormed)
    (hbc : ∀ fd ∈ lp.safeFuns, ∃ f_sem, lp.fnEnv fd.decl.name = some f_sem ∧
      BorrowChecksSafeNested lp.toSymbolicProg lp.fnEnv fd.toSymbolicFunDecl f_sem)
    (MSpecs : ∀ [LLBC.Iris.LLBCBaseGS .hasLC LLBC.Iris.LLBCS],
      let _ : LLBC.Iris.LLBCGS .hasLC LLBC.Iris.LLBCS := lpNestedGS lp;
      LLBC.ThreadId → LeanDev.ITree.Iris.MagicSpecs LLBC.Iris.LLBCS Eff)
    (hsafe_sound : ∀ [inst : LLBC.Iris.LLBCBaseGS .hasLC LLBC.Iris.LLBCS],
      SafeFnBodySoundNestedProp .NotStuck LLBC.Iris.LLBCS lp (@MSpecs inst))
    (hext_sound : ∀ [inst : LLBC.Iris.LLBCBaseGS .hasLC LLBC.Iris.LLBCS],
      ∀ ef ∈ lp.externFuns, ExternFnBodySoundNested .NotStuck (@MSpecs inst) lp ef)
    {sig : LLBC.FunSig} (n : Int) (hfind_sig : lp.findSig? sig.name = some sig)
    (hparams : sig.params = [] := by rfl) (hnb : (LLBCSharp.toSymbolicTy sig.retTy).hasBorrows = Bool.false := by rfl)
    (f_main : Unit → LeanDev.ITree.ITree (LeanDev.ITree.BaseE ⊕ₑ Eff) Int)
    {f_sem : LLBCSharp.FnSem Eff} (hfind_sem : lp.fnEnv sig.name = some f_sem)
    {k_ret : Int ⊕ PUnit → LeanDev.ITree.ITree (LeanDev.ITree.BaseE ⊕ₑ Eff) (LLBCSharp.FnOutcome Eff)}
    (hsem_eq : f_sem [] = LeanDev.ITree.ITree.bind (f_main ()).catchUnwind k_ret)
    (hwp : ∀ [inst : LLBC.Iris.LLBCBaseGS .hasLC LLBC.Iris.LLBCS] (γt : LLBC.ThreadId),
      let _ : LLBC.Iris.LLBCGS .hasLC LLBC.Iris.LLBCS := lpNestedGS lp;
      ⊢@{IProp LLBC.Iris.LLBCS} LeanDev.ITree.Iris.wp ((@MSpecs inst) γt) ⊤ (f_main ()) (fun r => iprop(⌜r = n⌝)))
    (hout : sig.outlives = [] := by rfl)
    (hk_inl : ∀ m, k_ret (.inl m) = .ret (.inl (.lit (.int m), [])) := by intro _; rfl) :
    _root_.Iris.ProgramLogic.adequate .NotStuck (PL.Iris.Expr.call sig.name [])
      (initPLProgRtState lp.toPLProg) (fun v _ => v = .val [.lit (.int n)]) :=
  pl_adequate_type_lit_of_linkedProgNested_itree_wp hnodup hext_wf hbc MSpecs hsafe_sound hext_sound
    .int n hfind_sig hparams hnb f_main hfind_sem hsem_eq hwp hout hk_inl

/-- End-to-end `LLBCS` `.NotStuck` adequacy for a `()`-returning entry point in `LinkedProgNested Eff`. -/
theorem pl_adequate_unit_of_linkedProgNested_itree_wp {Eff : LeanDev.ITree.Effect} {lp : LinkedProgNested Eff}
    (hnodup : (lp.allSigs.map (·.name)).Nodup) (hext_wf : ∀ ef ∈ lp.externFuns, ef.WellFormed)
    (hbc : ∀ fd ∈ lp.safeFuns, ∃ f_sem, lp.fnEnv fd.decl.name = some f_sem ∧
      BorrowChecksSafeNested lp.toSymbolicProg lp.fnEnv fd.toSymbolicFunDecl f_sem)
    (MSpecs : ∀ [LLBC.Iris.LLBCBaseGS .hasLC LLBC.Iris.LLBCS],
      let _ : LLBC.Iris.LLBCGS .hasLC LLBC.Iris.LLBCS := lpNestedGS lp;
      LLBC.ThreadId → LeanDev.ITree.Iris.MagicSpecs LLBC.Iris.LLBCS Eff)
    (hsafe_sound : ∀ [inst : LLBC.Iris.LLBCBaseGS .hasLC LLBC.Iris.LLBCS],
      SafeFnBodySoundNestedProp .NotStuck LLBC.Iris.LLBCS lp (@MSpecs inst))
    (hext_sound : ∀ [inst : LLBC.Iris.LLBCBaseGS .hasLC LLBC.Iris.LLBCS],
      ∀ ef ∈ lp.externFuns, ExternFnBodySoundNested .NotStuck (@MSpecs inst) lp ef)
    {sig : LLBC.FunSig} (hfind_sig : lp.findSig? sig.name = some sig)
    (hparams : sig.params = [] := by rfl) (hnb : (LLBCSharp.toSymbolicTy sig.retTy).hasBorrows = Bool.false := by rfl)
    (f_main : Unit → LeanDev.ITree.ITree (LeanDev.ITree.BaseE ⊕ₑ Eff) Unit)
    {f_sem : LLBCSharp.FnSem Eff} (hfind_sem : lp.fnEnv sig.name = some f_sem)
    {k_ret : Unit ⊕ PUnit → LeanDev.ITree.ITree (LeanDev.ITree.BaseE ⊕ₑ Eff) (LLBCSharp.FnOutcome Eff)}
    (hsem_eq : f_sem [] = LeanDev.ITree.ITree.bind (f_main ()).catchUnwind k_ret)
    (hwp : ∀ [inst : LLBC.Iris.LLBCBaseGS .hasLC LLBC.Iris.LLBCS] (γt : LLBC.ThreadId),
      let _ : LLBC.Iris.LLBCGS .hasLC LLBC.Iris.LLBCS := lpNestedGS lp;
      ⊢@{IProp LLBC.Iris.LLBCS} LeanDev.ITree.Iris.wp ((@MSpecs inst) γt) ⊤ (f_main ()) (fun r => iprop(⌜r = ()⌝)))
    (hout : sig.outlives = [] := by rfl)
    (hk_inl : ∀ u, k_ret (.inl u) = .ret (.inl (.lit .unit, [])) := by intro _; rfl) :
    _root_.Iris.ProgramLogic.adequate .NotStuck (PL.Iris.Expr.call sig.name [])
      (initPLProgRtState lp.toPLProg) (fun v _ => v = .val [.lit .unit]) :=
  pl_adequate_type_lit_of_linkedProgNested_itree_wp hnodup hext_wf hbc MSpecs hsafe_sound hext_sound
    (fun (_ : Unit) => LLBC.Lit.unit) () hfind_sig hparams hnb f_main hfind_sem hsem_eq hwp hout hk_inl

/-- Magic-free `LLBCS` (`Eff := EmptyE`) `.NotStuck` adequacy for an `int`-returning entry point. -/
theorem pl_adequate_int_of_linkedProgNested_pure_itree_wp {lp : LinkedProgNested LeanDev.ITree.EmptyE}
    (hnodup : (lp.allSigs.map (·.name)).Nodup) (hext_wf : ∀ ef ∈ lp.externFuns, ef.WellFormed)
    (hbc : ∀ fd ∈ lp.safeFuns, ∃ f_sem, lp.fnEnv fd.decl.name = some f_sem ∧
      BorrowChecksSafeNested lp.toSymbolicProg lp.fnEnv fd.toSymbolicFunDecl f_sem)
    (hsafe_sound : ∀ [LLBC.Iris.LLBCBaseGS .hasLC LLBC.Iris.LLBCS], SafeFnBodySoundNestedProp .NotStuck LLBC.Iris.LLBCS lp
      (fun _ => LeanDev.ITree.Iris.MagicSpecs.empty (hlc := .hasLC) (GF := LLBC.Iris.LLBCS)))
    (hext_sound : ∀ [LLBC.Iris.LLBCBaseGS .hasLC LLBC.Iris.LLBCS], ∀ ef ∈ lp.externFuns, ExternFnBodySoundNested .NotStuck
      (fun _ => LeanDev.ITree.Iris.MagicSpecs.empty (hlc := .hasLC) (GF := LLBC.Iris.LLBCS)) lp ef)
    {sig : LLBC.FunSig} (n : Int) (hfind_sig : lp.findSig? sig.name = some sig)
    (hparams : sig.params = [] := by rfl) (hnb : (LLBCSharp.toSymbolicTy sig.retTy).hasBorrows = Bool.false := by rfl)
    (f_main : Unit → LeanDev.ITree.ITree (LeanDev.ITree.BaseE ⊕ₑ LeanDev.ITree.EmptyE) Int)
    {f_sem : LLBCSharp.FnSem LeanDev.ITree.EmptyE} (hfind_sem : lp.fnEnv sig.name = some f_sem)
    {k_ret : Int ⊕ PUnit → LeanDev.ITree.ITree (LeanDev.ITree.BaseE ⊕ₑ LeanDev.ITree.EmptyE)
      (LLBCSharp.FnOutcome LeanDev.ITree.EmptyE)}
    (hsem_eq : f_sem [] = LeanDev.ITree.ITree.bind (f_main ()).catchUnwind k_ret)
    (hwp : ∀ [_root_.Iris.InvGS_gen .hasLC LLBC.Iris.LLBCS],
      ⊢@{IProp LLBC.Iris.LLBCS} LeanDev.ITree.Iris.wpPure ⊤ (f_main ()) (fun r => iprop(⌜r = n⌝)))
    (hout : sig.outlives = [] := by rfl)
    (hk_inl : ∀ m, k_ret (.inl m) = .ret (.inl (.lit (.int m), [])) := by intro _; rfl) :
    _root_.Iris.ProgramLogic.adequate .NotStuck (PL.Iris.Expr.call sig.name [])
      (initPLProgRtState lp.toPLProg) (fun v _ => v = .val [.lit (.int n)]) :=
  pl_adequate_int_of_linkedProgNested_itree_wp hnodup hext_wf hbc
    (fun [_] _ => LeanDev.ITree.Iris.MagicSpecs.empty (hlc := .hasLC) (GF := LLBC.Iris.LLBCS))
    hsafe_sound hext_sound n hfind_sig hparams hnb f_main hfind_sem hsem_eq (fun [_] _ => hwp) hout hk_inl

/-- Magic-free `LLBCS` (`Eff := EmptyE`) `.NotStuck` adequacy for a `()`-returning entry point. -/
theorem pl_adequate_unit_of_linkedProgNested_pure_itree_wp {lp : LinkedProgNested LeanDev.ITree.EmptyE}
    (hnodup : (lp.allSigs.map (·.name)).Nodup) (hext_wf : ∀ ef ∈ lp.externFuns, ef.WellFormed)
    (hbc : ∀ fd ∈ lp.safeFuns, ∃ f_sem, lp.fnEnv fd.decl.name = some f_sem ∧
      BorrowChecksSafeNested lp.toSymbolicProg lp.fnEnv fd.toSymbolicFunDecl f_sem)
    (hsafe_sound : ∀ [LLBC.Iris.LLBCBaseGS .hasLC LLBC.Iris.LLBCS], SafeFnBodySoundNestedProp .NotStuck LLBC.Iris.LLBCS lp
      (fun _ => LeanDev.ITree.Iris.MagicSpecs.empty (hlc := .hasLC) (GF := LLBC.Iris.LLBCS)))
    (hext_sound : ∀ [LLBC.Iris.LLBCBaseGS .hasLC LLBC.Iris.LLBCS], ∀ ef ∈ lp.externFuns, ExternFnBodySoundNested .NotStuck
      (fun _ => LeanDev.ITree.Iris.MagicSpecs.empty (hlc := .hasLC) (GF := LLBC.Iris.LLBCS)) lp ef)
    {sig : LLBC.FunSig} (hfind_sig : lp.findSig? sig.name = some sig)
    (hparams : sig.params = [] := by rfl) (hnb : (LLBCSharp.toSymbolicTy sig.retTy).hasBorrows = Bool.false := by rfl)
    (f_main : Unit → LeanDev.ITree.ITree (LeanDev.ITree.BaseE ⊕ₑ LeanDev.ITree.EmptyE) Unit)
    {f_sem : LLBCSharp.FnSem LeanDev.ITree.EmptyE} (hfind_sem : lp.fnEnv sig.name = some f_sem)
    {k_ret : Unit ⊕ PUnit → LeanDev.ITree.ITree (LeanDev.ITree.BaseE ⊕ₑ LeanDev.ITree.EmptyE)
      (LLBCSharp.FnOutcome LeanDev.ITree.EmptyE)}
    (hsem_eq : f_sem [] = LeanDev.ITree.ITree.bind (f_main ()).catchUnwind k_ret)
    (hwp : ∀ [_root_.Iris.InvGS_gen .hasLC LLBC.Iris.LLBCS],
      ⊢@{IProp LLBC.Iris.LLBCS} LeanDev.ITree.Iris.wpPure ⊤ (f_main ()) (fun r => iprop(⌜r = ()⌝)))
    (hout : sig.outlives = [] := by rfl)
    (hk_inl : ∀ u, k_ret (.inl u) = .ret (.inl (.lit .unit, [])) := by intro _; rfl) :
    _root_.Iris.ProgramLogic.adequate .NotStuck (PL.Iris.Expr.call sig.name [])
      (initPLProgRtState lp.toPLProg) (fun v _ => v = .val [.lit .unit]) :=
  pl_adequate_unit_of_linkedProgNested_itree_wp hnodup hext_wf hbc
    (fun [_] _ => LeanDev.ITree.Iris.MagicSpecs.empty (hlc := .hasLC) (GF := LLBC.Iris.LLBCS))
    hsafe_sound hext_sound hfind_sig hparams hnb f_main hfind_sem hsem_eq (fun [_] _ => hwp) hout hk_inl

/-- Pure-safe (`externFuns = []`) Stage 1b `.NotStuck` adequacy for an `int`-returning entry point. -/
theorem pl_adequate_int_of_borrowChecksNested_itree_wp
    {prog : LLBCSharp.SafeProg} {fnEnv : LLBCSharp.FnEnv LeanDev.ITree.EmptyE}
    {fd : LLBCSharp.SafeFunDecl} (n : Int)
    (f_main : Unit → LeanDev.ITree.ITree (LeanDev.ITree.BaseE ⊕ₑ LeanDev.ITree.EmptyE) Int)
    (hnodup : (prog.map fun s => s.decl.name).Nodup)
    (hbc : ∀ d ∈ prog, ∃ f_sem, fnEnv d.decl.name = some f_sem ∧
      BorrowChecksSafeNested prog.toSymbolicProg fnEnv d.toSymbolicFunDecl f_sem)
    (hsafe_sound :
      let lp : LinkedProgNested LeanDev.ITree.EmptyE := { externFuns := [], safeFuns := prog, safeFnEnv := fnEnv };
      ∀ [LLBC.Iris.LLBCBaseGS .hasLC LLBC.Iris.LLBCS], SafeFnBodySoundNestedProp .NotStuck LLBC.Iris.LLBCS lp
        (fun _ => LeanDev.ITree.Iris.MagicSpecs.empty (hlc := .hasLC) (GF := LLBC.Iris.LLBCS)))
    (hmem : fd ∈ prog) (hparams : fd.decl.params = [] := by rfl) (hret : fd.decl.retTy = .int := by rfl)
    {f_sem : LLBCSharp.FnSem LeanDev.ITree.EmptyE} (hfind_sem : fnEnv fd.decl.name = some f_sem)
    {k_ret : Int ⊕ PUnit → LeanDev.ITree.ITree (LeanDev.ITree.BaseE ⊕ₑ LeanDev.ITree.EmptyE)
      (LLBCSharp.FnOutcome LeanDev.ITree.EmptyE)}
    (hsem_eq : f_sem [] = LeanDev.ITree.ITree.bind (f_main ()).catchUnwind k_ret)
    (hwp : ∀ [_root_.Iris.InvGS_gen .hasLC LLBC.Iris.LLBCS],
      ⊢@{IProp LLBC.Iris.LLBCS} LeanDev.ITree.Iris.wpPure ⊤ (f_main ()) (fun r => iprop(⌜r = n⌝)))
    (hout : fd.decl.outlives = [] := by rfl)
    (hk_inl : ∀ m, k_ret (.inl m) = .ret (.inl (.lit (.int m), [])) := by intro _; rfl) :
    _root_.Iris.ProgramLogic.adequate .NotStuck (PL.Iris.Expr.call fd.decl.name [])
      (initPLProgRtState (PL.compileProg prog.toLLBCProg)) (fun v _ => v = .val [.lit (.int n)]) := by
  let lp : LinkedProgNested LeanDev.ITree.EmptyE := { externFuns := [], safeFuns := prog, safeFnEnv := fnEnv }
  have hnodup_lp : (lp.allSigs.map (·.name)).Nodup := by simpa [lp, allSigs_map_name] using hnodup
  have hfind_sig : lp.findSig? fd.decl.sig.name = some fd.decl.sig := by
    simp only [LinkedProgNested.findSig?, LinkedProgNested.allSigs, lp]
    clear hnodup_lp hbc hsafe_sound hfind_sem hsem_eq hwp hparams hret hout
    induction prog with
    | nil => cases hmem
    | cons d ds ih =>
      simp only [List.map_cons, List.nodup_cons, List.cons_append, List.find?_cons, LLBC.FunDecl.sig_name] at hnodup ⊢
      rcases List.mem_cons.mp hmem with rfl | htl
      · simp
      · have hne : d.decl.name ≠ fd.decl.name := fun heq => hnodup.1 (heq ▸ List.mem_map_of_mem htl)
        simp only [beq_false_of_ne hne]; exact ih hnodup.2 htl
  have hbc_lp : ∀ d ∈ lp.safeFuns, ∃ f_s, lp.fnEnv d.decl.name = some f_s ∧
      BorrowChecksSafeNested lp.toSymbolicProg lp.fnEnv d.toSymbolicFunDecl f_s := by
    have hfn_eq : lp.fnEnv = fnEnv := rfl
    have hsym_eq : lp.toSymbolicProg = prog.toSymbolicProg := by simp [lp, LinkedProgNested.toSymbolicProg]
    rw [hfn_eq, hsym_eq]; exact hbc
  rw [show initPLProgRtState (PL.compileProg prog.toLLBCProg) = initPLProgRtState lp.toPLProg by
    simp [lp, LinkedProgNested.toPLProg]]
  exact pl_adequate_int_of_linkedProgNested_pure_itree_wp hnodup_lp (fun _ h => nomatch h) hbc_lp
    hsafe_sound (fun _ h => nomatch h) n hfind_sig hparams
    (by simp [hret, LLBCSharp.toSymbolicTy, LLBCSharp.Ty.hasBorrows]) f_main hfind_sem hsem_eq hwp hout hk_inl

end LeanDev
