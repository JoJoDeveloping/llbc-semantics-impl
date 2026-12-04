import LeanDev.LLBCSharp.IrisWP.OwnStateShrSpineBase
import LeanDev.LLBCSharp.IrisWP.OwnStateNested

/-!
# Shared-Spine Residuals for Nested Shared-Borrow-Free Projectors (`OwnStateNestedShrSpine`)

Provides `projShrAtom` / `absProjShrInputs` / `absProjShrOutputs` introduction lemmas built on top of
`OwnStateShrSpineBase` (`ShrSpineOK`, `ProjResShr_of_noShr_spine`) and `OwnStateNested`.
-/

namespace LeanDev.LLBCSharp.IrisWP

open _root_.Iris _root_.Iris.Std _root_.Iris.Algebra _root_.Iris.BI
open _root_.Iris.ProofMode
open LeanDev.LLBC.Iris

/-! ## Section 1: `projShrAtom` & `absProjShrInputs`/`absProjShrOutputs` Introduction -/

theorem projShrAtom_intro_noShr {hlc : HasLC} {GF : BundledGFunctors} [LLBC.Iris.LLBCGS hlc GF]
    {γt : LLBC.ThreadId} {S_sym : SymCtx} {σ : LLBCSharp.SymId}
    {sr : SymReal} {τ : LLBCSharp.Ty} {R : List LLBCSharp.RegionVar}
    (hS : S_sym σ = some sr)
    (hno : τ.hasShrBorrows = Bool.false)
    (hsp : ShrSpineOK τ sr.lv = Bool.true) :
    ⊢@{IProp GF} projShrAtom γt S_sym σ τ R := by
  dsimp only [projShrAtom]
  rw [hS]
  exact ProjResShr_of_noShr_spine γt R sr.shrOrig hno hsp

theorem absProjShrInputs_links_intro {hlc : HasLC} {GF : BundledGFunctors} [LLBC.Iris.LLBCGS hlc GF]
    {γt : LLBC.ThreadId} {S_sym : SymCtx} {ps : List LLBCSharp.AbsProj}
    (h : ∀ σ τ R, LLBCSharp.AbsProj.projLoans σ τ R ∈ ps →
      ∃ sr, S_sym σ = some sr ∧ τ.hasShrBorrows = Bool.false ∧ ShrSpineOK τ sr.lv = Bool.true) :
    ⊢@{IProp GF} absProjShrInputs γt S_sym ps := by
  induction ps with
  | nil => dsimp only [absProjShrInputs]; ipureintro; trivial
  | cons p ps ih =>
    have htl : ∀ σ τ R, LLBCSharp.AbsProj.projLoans σ τ R ∈ ps →
        ∃ sr, S_sym σ = some sr ∧ τ.hasShrBorrows = Bool.false ∧ ShrSpineOK τ sr.lv = Bool.true :=
      fun σ τ R hm => h σ τ R (List.mem_cons_of_mem _ hm)
    cases p with
    | projLoans σ τ R =>
      obtain ⟨sr, hS, hno, hsp⟩ := h σ τ R (.head _)
      dsimp only [absProjShrInputs]
      isplitl []
      · iapply (projShrAtom_intro_noShr hS hno hsp)
      · exact ih htl
    | projBorrows _ _ _ | pendingProjLoans _ _ _ | pendingProjBorrows _ _ _ | keyPres _ _ _ =>
      dsimp only [absProjShrInputs]
      exact ih htl

theorem absProjShrOutputs_links_intro {hlc : HasLC} {GF : BundledGFunctors} [LLBC.Iris.LLBCGS hlc GF]
    {γt : LLBC.ThreadId} {S_sym : SymCtx} {ps : List LLBCSharp.AbsProj}
    (h : ∀ σ τ R, LLBCSharp.AbsProj.projBorrows σ τ R ∈ ps →
      ∃ sr, S_sym σ = some sr ∧ τ.hasShrBorrows = Bool.false ∧ ShrSpineOK τ sr.lv = Bool.true) :
    ⊢@{IProp GF} absProjShrOutputs γt S_sym ps := by
  induction ps with
  | nil => dsimp only [absProjShrOutputs]; ipureintro; trivial
  | cons p ps ih =>
    have htl : ∀ σ τ R, LLBCSharp.AbsProj.projBorrows σ τ R ∈ ps →
        ∃ sr, S_sym σ = some sr ∧ τ.hasShrBorrows = Bool.false ∧ ShrSpineOK τ sr.lv = Bool.true :=
      fun σ τ R hm => h σ τ R (List.mem_cons_of_mem _ hm)
    cases p with
    | projBorrows σ τ R =>
      obtain ⟨sr, hS, hno, hsp⟩ := h σ τ R (.head _)
      dsimp only [absProjShrOutputs]
      isplitl []
      · iapply (projShrAtom_intro_noShr hS hno hsp)
      · exact ih htl
    | projLoans _ _ _ | pendingProjLoans _ _ _ | pendingProjBorrows _ _ _ | keyPres _ _ _ =>
      dsimp only [absProjShrOutputs]
      exact ih htl

theorem absProjShrInputs_symProjLinks_intro {hlc : HasLC} {GF : BundledGFunctors} [LLBC.Iris.LLBCGS hlc GF]
    {γt : LLBC.ThreadId} {S_sym : SymCtx} {r : LLBCSharp.RegionVar}
    {ls : List LLBCSharp.InternalLink}
    (h : ∀ σ τ, LLBCSharp.InternalLink.symProj σ τ ∈ ls →
      ∃ sr, S_sym σ = some sr ∧ τ.hasShrBorrows = Bool.false ∧ ShrSpineOK τ sr.lv = Bool.true) :
    ⊢@{IProp GF} absProjShrInputs γt S_sym (ls.flatMap (LLBCSharp.InternalLink.mainProjs r)) := by
  refine absProjShrInputs_links_intro fun σ τ R hm => ?_
  obtain ⟨l, hl, hlp⟩ := List.mem_flatMap.mp hm
  cases l with
  | symProj σ' τ' =>
    simp only [LLBCSharp.InternalLink.mainProjs, List.mem_singleton] at hlp
    cases hlp
    exact h σ τ hl
  | mutLoan _ _ | pendingMut _ _ =>
    simp [LLBCSharp.InternalLink.mainProjs] at hlp

end LeanDev.LLBCSharp.IrisWP
