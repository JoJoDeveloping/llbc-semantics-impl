import LeanDev.LLBCSharp.IrisWP.FnSoundNestedTop

/-!
# Stage 1b Function-Exit Structural Helpers (`FnSoundNestedGuards`)

Proves `wellShapedNested2Sig_outer_le1` and `sortedMutThenSymProj_of_mutBeforeSymProj`
from `wellShapedNested2Sig` and `InternalLink.mutBeforeSymProj`.
-/

namespace LeanDev.LLBCSharp.IrisWP

open LeanDev.LLBCSharp

/-! ## Structural & Link-Ordering Helpers -/

theorem wellShapedNested2Sig_outer_le1 {regions : List RegionVar} {paramTys : List Ty} {retTy : Ty}
    {paramKP : List (Nat × List RegionVar)}
    (hws2 : wellShapedNested2Sig regions paramTys retTy paramKP = Bool.true) :
    ∀ ρ ∈ nestedInnerRegionsOf regions paramTys retTy,
      (outerRegionsOfInnerTys paramTys retTy ρ).length ≤ 1 := by
  by_cases hne : nestedInnerRegionsOf regions paramTys retTy = []
  · intro ρ hρ; rw [hne] at hρ; cases hρ
  · have hne_f : (nestedInnerRegionsOf regions paramTys retTy).isEmpty = Bool.false :=
      List.isEmpty_eq_false_iff.mpr hne
    dsimp only [wellShapedNested2Sig] at hws2
    rw [hne_f] at hws2
    simp only [Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, List.all_eq_true] at hws2
    intro ρ hρ
    exact decide_eq_true_eq.mp (hws2.1.2 ρ hρ).2

theorem sortedMutThenSymProj_of_mutBeforeSymProj :
    ∀ {ls : List InternalLink}, InternalLink.mutBeforeSymProj ls = Bool.true →
      sortedMutThenSymProj ls ∧
      ∀ l ∈ ls, (∃ ℓ τ, l = .mutLoan ℓ τ ∧ τ.hasBorrows = Bool.false) ∨ ∃ σ τ, l = .symProj σ τ
  | [], _ => ⟨trivial, fun _ hm => False.elim (List.not_mem_nil hm)⟩
  | .mutLoan ℓ τ :: rest, h => by
    simp only [InternalLink.mutBeforeSymProj, Bool.and_eq_true, Bool.not_eq_true'] at h
    obtain ⟨hsort, hmem⟩ := sortedMutThenSymProj_of_mutBeforeSymProj h.2
    refine ⟨⟨h.1, hsort⟩, fun l hl => ?_⟩
    rcases List.mem_cons.mp hl with rfl | htl
    · exact .inl ⟨ℓ, τ, rfl, h.1⟩
    · exact hmem l htl
  | .symProj σ τ :: rest, h => by
    simp only [InternalLink.mutBeforeSymProj, Bool.and_eq_true, List.all_eq_true] at h
    have hrest : ∀ l ∈ rest, ∃ σ' τ', l = .symProj σ' τ' := fun l hl => by
      have h' := h.2 l hl
      cases l with
      | symProj σ' τ' => exact ⟨σ', τ', rfl⟩
      | mutLoan _ _ | pendingMut _ _ => simp at h'
    refine ⟨hrest, fun l hl => ?_⟩
    rcases List.mem_cons.mp hl with rfl | htl
    · exact .inr ⟨σ, τ, rfl⟩
    · exact .inr (hrest l htl)
  | .pendingMut _ _ :: _, h => by
    simp [InternalLink.mutBeforeSymProj] at h

end LeanDev.LLBCSharp.IrisWP
