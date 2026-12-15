/-
Copyright (c) 2026 Aeneas-Unsafe Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import LeanDev.LLBCSharp.IrisWP.StateRelSoundNestedLift3
import LeanDev.LLBCSharp.IrisWP.OwnValSplitProj

/-!
# Stage 1b Soundness for `splitProjLoans` and `splitProjBorrows`

Companion module proving Stage 1b nested soundness of:
- `StateRelITree.splitProjLoans` (`stateRel_splitProjLoans_nested_sound`)
- `StateRelITree.splitProjBorrows` (`stateRel_splitProjBorrows_nested_sound`)
with respect to `NestedReorgBaseWF` and `OwnStateNestedBaseFrameAt`.
-/

namespace LeanDev.LLBCSharp.IrisWP

open _root_.Iris _root_.Iris.Std _root_.Iris.Algebra _root_.Iris.BI
open _root_.Iris.ProofMode
open LeanDev.LLBC.Iris
open LLBCSharp

/-! ## Section 1: Pure `containsSymBInVals`, `StateProjWF`, and `NestedReorgBaseWF` Preservation -/

section SplitProjWF

theorem valContainsSymB_iris_eq (σ : SymId) (v : Val) :
    IrisWP.valContainsSymB σ v = State.valContainsSymB σ v := by
  induction v with
  | symB _ _ => rfl
  | lit _ | rawPtr _ _ _ | bot _ | loanMut _ _ | borrowShr _ _ | borrowRes _ _
  | sym _ _ | ignored _ => rfl
  | left _ _ ih | right _ _ ih | borrowMut _ _ ih | loanShr _ _ ih => exact ih
  | pair _ _ ih₀ ih₁ => simp [IrisWP.valContainsSymB, State.valContainsSymB, ih₀, ih₁]

theorem containsSymBInVals_iff_mem_stateValSymBs {Ω : State} {σ : SymId} :
    Ω.containsSymBInVals σ ↔ σ ∈ stateValSymBs Ω := by
  rw [mem_stateValSymBs_iff]
  simp only [State.containsSymBInVals, List.any_eq_true, valContainsSymB_iris_eq]

theorem containsSymBInVals_of_stateContainsSymBWithTy {Ω : State} {σ : SymId} {τ : Ty}
    (h : stateContainsSymBWithTy Ω σ τ) : Ω.containsSymBInVals σ := by
  rcases h with ⟨id, v, hg, hc⟩ | ⟨A, hA, v, hv, hc⟩
  · have hc' := valContainsSymB_of_valContainsSymBWithTy hc
    rw [valContainsSymB_iris_eq] at hc'
    exact .inl ⟨id, v, hg, hc'⟩
  · have hc' := valContainsSymB_of_valContainsSymBWithTy hc
    rw [valContainsSymB_iris_eq] at hc'
    exact .inr ⟨A, hA, List.any_eq_true.mpr ⟨v, hv, hc'⟩⟩

theorem stateSymBType_false_of_not_containsSymBInVals {Ω : State} {σ : SymId} {τ : Ty}
    (hnot : ¬ Ω.containsSymBInVals σ) : ¬ StateSymBType Ω σ τ :=
  fun hst => hnot (containsSymBInVals_of_stateContainsSymBWithTy hst)

private theorem mem_abs_eq_of_allUniqueAbs_list {As : List RegionAbs}
    (hall : (As.map RegionAbs.absId).Nodup)
    {A B : RegionAbs} (hA : A ∈ As) (hB : B ∈ As) (hid : A.absId = B.absId) : A = B := by
  induction As with
  | nil => cases hA
  | cons C rest ih =>
    simp only [List.map_cons, List.nodup_cons, List.mem_map] at hall
    rcases List.mem_cons.mp hA with rfl | hA' <;> rcases List.mem_cons.mp hB with rfl | hB'
    · rfl
    · exact absurd ⟨B, hB', hid.symm⟩ hall.1
    · exact absurd ⟨A, hA', hid⟩ hall.1
    · exact ih hall.2 hA' hB'

private theorem mem_abs_eq_of_allUniqueAbs {Ω : State} (hall : Ω.AllUniqueAbs)
    {A B : RegionAbs} (hA : A ∈ Ω.abs) (hB : B ∈ Ω.abs) (hid : A.absId = B.absId) : A = B :=
  mem_abs_eq_of_allUniqueAbs_list hall hA hB hid

private theorem nodup_replace_mid {α : Type _} {pre suf mid mid' : List α}
    (hnd : (pre ++ mid ++ suf).Nodup)
    (hnd' : mid'.Nodup)
    (hfresh : ∀ x ∈ mid', x ∉ pre ++ suf) :
    (pre ++ mid' ++ suf).Nodup := by
  have hnd_ps : (pre ++ suf).Nodup := by
    rw [List.append_assoc] at hnd
    have h1 := List.nodup_append.mp hnd
    have h2 := List.nodup_append.mp h1.2.1
    refine List.nodup_append.mpr ⟨h1.1, h2.2.1, fun a ha b hb heq => ?_⟩
    exact h1.2.2 a ha b (List.mem_append.mpr (.inr hb)) heq
  have hp : (pre ++ mid' ++ suf).Perm (mid' ++ (pre ++ suf)) :=
    (List.Perm.append List.perm_append_comm (.refl _)).trans (by simp [List.append_assoc])
  rw [hp.nodup_iff]
  exact List.nodup_append.mpr ⟨hnd', hnd_ps, fun a ha b hb heq => hfresh a ha (heq ▸ hb)⟩

private theorem regions_ne_of_freshGlobal {R : List RegionVar} {σ : SymId} {ps : List AbsProj}
    (hne : R ≠ [])
    (hfresh : ∀ r ∈ R, ∀ p ∈ ps, p.isProjLoans = Bool.true → p.symId = σ → r ∉ p.regions) :
    ∀ p ∈ ps, p.isProjLoans = Bool.true → p.symId = σ → p.regions ≠ R := by
  intro p hp hpl hsym heq
  cases R with
  | nil => exact hne rfl
  | cons r rs =>
    have hnot := hfresh r List.mem_cons_self p hp hpl hsym
    rw [heq] at hnot
    exact hnot List.mem_cons_self

private theorem projRegions_ne_of_nodup_ne {R₁ R₂ : List RegionVar}
    (hne₁ : R₁ ≠ []) (hnd : (R₁ ++ R₂).Nodup) : R₁ ≠ R₂ := by
  cases R₁ with
  | nil => exact absurd rfl hne₁
  | cons r rs =>
    intro heq
    have h1 := List.nodup_append.mp hnd
    exact h1.2.2 r List.mem_cons_self r (heq ▸ List.mem_cons_self) rfl

private theorem projLoansData_mem_proj {ps : List AbsProj} {x : SlotKey × DataTy}
    (hx : x ∈ ps.filterMap AbsProj.projLoansSlotData?) :
    ∃ σ τ R dty, .projLoans σ τ R ∈ ps ∧ giveBackDataTy? R τ = some dty ∧ x = (.symProj σ R, dty) := by
  obtain ⟨p, hp, hmap⟩ := List.mem_filterMap.mp hx
  cases p with
  | projLoans σ τ R =>
    simp only [AbsProj.projLoansSlotData?, Option.map_eq_some_iff] at hmap
    obtain ⟨dty, hgb, rfl⟩ := hmap
    exact ⟨σ, τ, R, dty, hp, hgb, rfl⟩
  | projBorrows _ _ _ | pendingProjLoans _ _ _ | pendingProjBorrows _ _ _ =>
    simp only [AbsProj.projLoansSlotData?] at hmap; cases hmap

private theorem projBorrowsData_mem_proj {ps : List AbsProj} {x : SlotKey × DataTy}
    (hx : x ∈ ps.filterMap AbsProj.projBorrowsSlotData?) :
    ∃ σ τ R dty, .projBorrows σ τ R ∈ ps ∧ giveBackDataTy? R τ = some dty ∧ x = (.symProj σ R, dty) := by
  obtain ⟨p, hp, hmap⟩ := List.mem_filterMap.mp hx
  cases p with
  | projBorrows σ τ R =>
    simp only [AbsProj.projBorrowsSlotData?, Option.map_eq_some_iff] at hmap
    obtain ⟨dty, hgb, rfl⟩ := hmap
    exact ⟨σ, τ, R, dty, hp, hgb, rfl⟩
  | projLoans _ _ _ | pendingProjLoans _ _ _ | pendingProjBorrows _ _ _ =>
    simp only [AbsProj.projBorrowsSlotData?] at hmap; cases hmap

private theorem projLoansData_split_nodup {pre suf : List AbsProj} {σ : SymId}
    {τ τ₁ τ₂ : Ty} {Rs R₁ R₂ : List RegionVar}
    (hnd : ((pre ++ [AbsProj.projLoans σ τ Rs] ++ suf).filterMap AbsProj.projLoansSlotData?).Nodup)
    (hneR : R₁ ≠ R₂)
    (hfresh : ∀ p ∈ pre ++ suf, p.isProjLoans = Bool.true → p.symId = σ → p.regions ≠ R₁ ∧ p.regions ≠ R₂) :
    ((pre ++ [AbsProj.projLoans σ τ₁ R₁, AbsProj.projLoans σ τ₂ R₂] ++ suf).filterMap AbsProj.projLoansSlotData?).Nodup := by
  rw [List.filterMap_append, List.filterMap_append] at hnd ⊢
  refine nodup_replace_mid hnd ?_ ?_
  · simp only [List.filterMap_cons, List.filterMap_nil, AbsProj.projLoansSlotData?]
    cases giveBackDataTy? R₁ τ₁ <;> cases giveBackDataTy? R₂ τ₂ <;> simp [hneR]
  · intro x hx hx_ps
    rw [← List.filterMap_append] at hx_ps
    obtain ⟨σ_p, τ_p, R_p, dty_p, hp_mem, _, rfl⟩ := projLoansData_mem_proj hx_ps
    have hneq := hfresh (.projLoans σ_p τ_p R_p) hp_mem rfl
    simp only [List.filterMap_cons, List.filterMap_nil, AbsProj.projLoansSlotData?] at hx
    cases h1 : giveBackDataTy? R₁ τ₁ <;> cases h2 : giveBackDataTy? R₂ τ₂
    · simp [h1, h2] at hx
    · simp only [h1, h2, Option.map_none, Option.map_some, List.mem_singleton, Prod.mk.injEq,
        SlotKey.symProj.injEq] at hx
      rcases hx with ⟨⟨rfl, rfl⟩, _⟩
      exact (hneq rfl).2 rfl
    · simp only [h1, h2, Option.map_none, Option.map_some, List.mem_singleton, Prod.mk.injEq,
        SlotKey.symProj.injEq] at hx
      rcases hx with ⟨⟨rfl, rfl⟩, _⟩
      exact (hneq rfl).1 rfl
    · simp only [h1, h2, Option.map_some, List.mem_cons, Prod.mk.injEq, SlotKey.symProj.injEq] at hx
      rcases hx with ⟨⟨rfl, rfl⟩, _⟩ | ⟨⟨rfl, rfl⟩, _⟩ | hx_nil
      · exact (hneq rfl).1 rfl
      · exact (hneq rfl).2 rfl
      · cases hx_nil

private theorem projBorrowsData_split_nodup {pre suf : List AbsProj} {σ : SymId}
    {τ τ₁ τ₂ : Ty} {Rs R₁ R₂ : List RegionVar}
    (hnd : ((pre ++ [AbsProj.projBorrows σ τ Rs] ++ suf).filterMap AbsProj.projBorrowsSlotData?).Nodup)
    (hneR : R₁ ≠ R₂)
    (hfresh : ∀ p ∈ pre ++ suf, p.isProjBorrows = Bool.true → p.symId = σ → p.regions ≠ R₁ ∧ p.regions ≠ R₂) :
    ((pre ++ [AbsProj.projBorrows σ τ₁ R₁, AbsProj.projBorrows σ τ₂ R₂] ++ suf).filterMap AbsProj.projBorrowsSlotData?).Nodup := by
  rw [List.filterMap_append, List.filterMap_append] at hnd ⊢
  refine nodup_replace_mid hnd ?_ ?_
  · simp only [List.filterMap_cons, List.filterMap_nil, AbsProj.projBorrowsSlotData?]
    cases giveBackDataTy? R₁ τ₁ <;> cases giveBackDataTy? R₂ τ₂ <;> simp [hneR]
  · intro x hx hx_ps
    rw [← List.filterMap_append] at hx_ps
    obtain ⟨σ_p, τ_p, R_p, dty_p, hp_mem, _, rfl⟩ := projBorrowsData_mem_proj hx_ps
    have hneq := hfresh (.projBorrows σ_p τ_p R_p) hp_mem rfl
    simp only [List.filterMap_cons, List.filterMap_nil, AbsProj.projBorrowsSlotData?] at hx
    cases h1 : giveBackDataTy? R₁ τ₁ <;> cases h2 : giveBackDataTy? R₂ τ₂
    · simp [h1, h2] at hx
    · simp only [h1, h2, Option.map_none, Option.map_some, List.mem_singleton, Prod.mk.injEq,
        SlotKey.symProj.injEq] at hx
      rcases hx with ⟨⟨rfl, rfl⟩, _⟩
      exact (hneq rfl).2 rfl
    · simp only [h1, h2, Option.map_none, Option.map_some, List.mem_singleton, Prod.mk.injEq,
        SlotKey.symProj.injEq] at hx
      rcases hx with ⟨⟨rfl, rfl⟩, _⟩
      exact (hneq rfl).1 rfl
    · simp only [h1, h2, Option.map_some, List.mem_cons, Prod.mk.injEq, SlotKey.symProj.injEq] at hx
      rcases hx with ⟨⟨rfl, rfl⟩, _⟩ | ⟨⟨rfl, rfl⟩, _⟩ | hx_nil
      · exact (hneq rfl).1 rfl
      · exact (hneq rfl).2 rfl
      · cases hx_nil

private theorem list_flatMap_congr_left {α β : Type _} {xs : List α} {f g : α → List β}
    (h : ∀ x ∈ xs, f x = g x) : xs.flatMap f = xs.flatMap g := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.flatMap_cons]
    rw [h x List.mem_cons_self, ih fun y hy => h y (List.mem_cons_of_mem x hy)]

private theorem abs_flatMap_projLoanRegions_perm {A : RegionAbs} {mid : List AbsProj}
    {pre suf : List AbsProj} {σ : SymId}
    (hprojs : A.projs = pre ++ mid ++ suf) :
    ∀ (As : List RegionAbs), (As.map RegionAbs.absId).Nodup → A ∈ As →
      (As.flatMap fun B =>
        (B.projs.filter fun p => p.isProjLoans && (p.symId == σ)).flatMap AbsProj.regions).Perm
      ((mid.filter fun p => p.isProjLoans && (p.symId == σ)).flatMap AbsProj.regions ++
        As.flatMap fun B =>
          ((if B.absId == A.absId then pre ++ suf else B.projs).filter
            fun p => p.isProjLoans && (p.symId == σ)).flatMap AbsProj.regions) := by
  intro As hnd hm
  induction As with
  | nil => cases hm
  | cons B Bs ih =>
    simp only [List.map_cons, List.nodup_cons, List.mem_map] at hnd
    simp only [List.flatMap_cons]
    by_cases hBid : B.absId = A.absId
    · have hnd_B : ((B :: Bs).map RegionAbs.absId).Nodup := List.nodup_cons.mpr ⟨by simp [hnd.1], hnd.2⟩
      have hBA := mem_abs_eq_of_allUniqueAbs_list hnd_B List.mem_cons_self hm hBid
      subst hBA
      have hBs_eq : (Bs.flatMap fun C =>
          ((if C.absId == B.absId then pre ++ suf else C.projs).filter
            fun p => p.isProjLoans && (p.symId == σ)).flatMap AbsProj.regions) =
          (Bs.flatMap fun C =>
            (C.projs.filter fun p => p.isProjLoans && (p.symId == σ)).flatMap AbsProj.regions) :=
        list_flatMap_congr_left fun C hC => by
          have hne : C.absId ≠ B.absId := fun he => hnd.1 ⟨C, hC, he⟩
          simp [hne]
      have hB_perm : ((B.projs.filter fun p => p.isProjLoans && (p.symId == σ)).flatMap AbsProj.regions).Perm
          ((mid.filter fun p => p.isProjLoans && (p.symId == σ)).flatMap AbsProj.regions ++
            ((pre ++ suf).filter fun p => p.isProjLoans && (p.symId == σ)).flatMap AbsProj.regions) := by
        rw [hprojs]
        simp only [List.filter_append, List.flatMap_append]
        exact (List.Perm.append List.perm_append_comm (.refl _)).trans (by simp [List.append_assoc])
      rw [beq_self_eq_true]
      simp only [↓reduceIte, hBs_eq]
      simpa [List.append_assoc] using hB_perm.append (.refl _)
    · have hmemA_bs : A ∈ Bs := by
        rcases List.mem_cons.mp hm with rfl | hm'
        · exact absurd rfl hBid
        · exact hm'
      simp only [beq_false_of_ne hBid, Bool.false_eq_true, ↓reduceIte]
      have ih' := ih hnd.2 hmemA_bs
      have hcomm : ((B.projs.filter fun p => p.isProjLoans && (p.symId == σ)).flatMap AbsProj.regions ++
          ((mid.filter fun p => p.isProjLoans && (p.symId == σ)).flatMap AbsProj.regions ++
            Bs.flatMap fun B =>
              ((if B.absId == A.absId then pre ++ suf else B.projs).filter
                fun p => p.isProjLoans && (p.symId == σ)).flatMap AbsProj.regions)).Perm
          ((mid.filter fun p => p.isProjLoans && (p.symId == σ)).flatMap AbsProj.regions ++
            ((B.projs.filter fun p => p.isProjLoans && (p.symId == σ)).flatMap AbsProj.regions ++
              Bs.flatMap fun B =>
                ((if B.absId == A.absId then pre ++ suf else B.projs).filter
                  fun p => p.isProjLoans && (p.symId == σ)).flatMap AbsProj.regions)) :=
        (List.perm_append_comm_assoc _ _ _).trans (List.Perm.append (.refl _) (.refl _))
      exact (List.Perm.append (.refl _) ih').trans hcomm

theorem stateProjWF_preserves_splitProjLoans {Ω : State} {A : RegionAbs} {σ : SymId}
    {τ τ₁ τ₂ : Ty} {Rs R₁ R₂ : List RegionVar} {pre suf : List AbsProj}
    (hall : Ω.AllUniqueAbs) (hproj : StateProjWF Ω)
    (hA : Ω.findAbs? A.absId = some A)
    (hprojs : A.projs = pre ++ [.projLoans σ τ Rs] ++ suf)
    (hnotValSym : ¬ Ω.containsSymBInVals σ)
    (hne₁ : R₁ ≠ []) (hne₂ : R₂ ≠ []) (hndR : (R₁ ++ R₂).Nodup)
    (hfreshGlobal : ∀ r ∈ R₁ ++ R₂, ∀ B ∈ Ω.abs,
      ∀ p ∈ if B.absId == A.absId then pre ++ suf else B.projs,
      p.isProjLoans = Bool.true → p.symId = σ → r ∉ p.regions) :
    StateProjWF (Ω.updateAbsProjs A.absId (pre ++ [.projLoans σ τ₁ R₁, .projLoans σ τ₂ R₂] ++ suf)) := by
  let projs' := pre ++ [AbsProj.projLoans σ τ₁ R₁, AbsProj.projLoans σ τ₂ R₂] ++ suf
  let A' : RegionAbs := { A with projs := projs' }
  have hmemA := List.mem_of_find?_eq_some hA
  have hsb_eq : stateValSymBs (Ω.updateAbsProjs A.absId projs') = stateValSymBs Ω :=
    stateValSymBs_updateAbsProjs Ω A.absId projs'
  have hmem_cases : ∀ {B' : RegionAbs}, B' ∈ (Ω.updateAbsProjs A.absId projs').abs →
      B' = A' ∨ (B' ∈ Ω.abs ∧ B'.absId ≠ A.absId) := by
    intro B' hB'
    obtain ⟨B, hB, rfl⟩ := List.mem_map.mp hB'
    by_cases hBid : B.absId = A.absId
    · have hBA := mem_abs_eq_of_allUniqueAbs hall hB hmemA hBid; subst hBA; simp [A']
    · simp [hBid, hB]
  have hsymB_iff : ∀ σ' τ', StateSymBType (Ω.updateAbsProjs A.absId projs') σ' τ' ↔ StateSymBType Ω σ' τ' := by
    intro σ' τ'
    simp only [StateSymBType, stateContainsSymBWithTy]
    constructor
    · rintro (⟨id, v, hg, hc⟩ | ⟨B', hB', v, hv, hc⟩)
      · exact .inl ⟨id, v, hg, hc⟩
      · rcases hmem_cases hB' with rfl | ⟨hB, _⟩
        · exact .inr ⟨A, hmemA, v, hv, hc⟩
        · exact .inr ⟨B', hB, v, hv, hc⟩
    · rintro (⟨id, v, hg, hc⟩ | ⟨B, hB, v, hv, hc⟩)
      · exact .inl ⟨id, v, hg, hc⟩
      · by_cases hBid : B.absId = A.absId
        · have hBA := mem_abs_eq_of_allUniqueAbs hall hB hmemA hBid; subst hBA
          exact .inr ⟨A', List.mem_map.mpr ⟨B, hmemA, by simp [A']⟩, v, hv, hc⟩
        · exact .inr ⟨B, List.mem_map.mpr ⟨B, hB, by simp [hBid]⟩, v, hv, hc⟩
  have hneR : R₁ ≠ R₂ := projRegions_ne_of_nodup_ne hne₁ hndR
  have hnot_in_ps : ∀ p ∈ pre ++ suf, p.isProjLoans = Bool.true → p.symId = σ →
      p.regions ≠ R₁ ∧ p.regions ≠ R₂ := by
    have hfrA : ∀ r ∈ R₁ ++ R₂, ∀ p ∈ pre ++ suf,
        p.isProjLoans = Bool.true → p.symId = σ → r ∉ p.regions := by
      intro r hr p hp
      have h := hfreshGlobal r hr A hmemA p
      simp only [beq_self_eq_true, ↓reduceIte] at h
      exact h hp
    exact fun p hp hpl hsym =>
      ⟨regions_ne_of_freshGlobal hne₁ (fun r hr => hfrA r (List.mem_append_left _ hr)) p hp hpl hsym,
       regions_ne_of_freshGlobal hne₂ (fun r hr => hfrA r (List.mem_append_right _ hr)) p hp hpl hsym⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro B' hB'
    rcases hmem_cases hB' with rfl | ⟨hB, _⟩
    · have hnd_A := hproj.inSlotNodup A hmemA
      simp only [RegionAbs.inSlotData, List.nodup_append] at hnd_A ⊢
      refine ⟨hnd_A.1, ?_, fun a ha b hb heq => ?_⟩
      · dsimp only [RegionAbs.projLoansData] at hnd_A ⊢
        have hndA' : ((pre ++ [AbsProj.projLoans σ τ Rs] ++ suf).filterMap AbsProj.projLoansSlotData?).Nodup := by
          simpa [hprojs] using hnd_A.2.1
        exact projLoansData_split_nodup hndA' hneR hnot_in_ps
      · obtain ⟨⟨ℓ, _⟩, _, hlm⟩ := List.mem_map.mp ha
        obtain ⟨_, _, _, _, _, _, rfl⟩ := projLoansData_mem_proj hb
        rw [← hlm] at heq; cases heq
    · exact hproj.inSlotNodup B' hB
  · intro B' hB'
    rcases hmem_cases hB' with rfl | ⟨hB, _⟩
    · have hnd_out := hproj.outSlotNodup A hmemA
      have hpb_eq : A'.projBorrowsData = A.projBorrowsData := by
        dsimp only [RegionAbs.projBorrowsData, A', projs']
        rw [hprojs]
        simp only [List.filterMap_append, List.filterMap_cons, List.filterMap_nil,
          AbsProj.projBorrowsSlotData?]
      simpa [RegionAbs.outSlotData, RegionAbs.borrowsMutData, A', hpb_eq] using hnd_out
    · exact hproj.outSlotNodup B' hB
  · intro B' hB' σ' τ' R' hpb hm
    rw [hsb_eq] at hm
    rcases hmem_cases hB' with rfl | ⟨hB, _⟩
    · have hp_orig : AbsProj.projBorrows σ' τ' R' ∈ A.projs := by
        simp only [A', projs', List.mem_append] at hpb
        rw [hprojs]
        rcases hpb with (h1 | h2) | h3
        · exact List.mem_append_left _ (List.mem_append_left _ h1)
        · simp only [List.mem_cons, List.not_mem_nil, _root_.or_false] at h2
          rcases h2 with h | h <;> cases h
        · exact List.mem_append_right _ h3
      exact hproj.noProjBorrowsInValSymBs A hmemA σ' τ' R' hp_orig hm
    · exact hproj.noProjBorrowsInValSymBs B' hB σ' τ' R' hpb hm
  · intro B' hB' σ' τ_sym hst τ' R' hpl
    rw [hsymB_iff] at hst
    rcases hmem_cases hB' with rfl | ⟨hB, _⟩
    · simp only [A', projs', List.mem_append] at hpl
      rcases hpl with (h1 | h2) | h3
      · exact hproj.projLoansEqUpToRegions A hmemA σ' τ_sym hst τ' R'
          (hprojs ▸ List.mem_append_left _ (List.mem_append_left _ h1))
      · simp only [List.mem_cons, List.not_mem_nil, _root_.or_false] at h2
        rcases h2 with ⟨rfl, _, _⟩ | ⟨rfl, _, _⟩ <;>
          exact absurd hst (stateSymBType_false_of_not_containsSymBInVals hnotValSym)
      · exact hproj.projLoansEqUpToRegions A hmemA σ' τ_sym hst τ' R'
          (hprojs ▸ List.mem_append_right _ h3)
    · exact hproj.projLoansEqUpToRegions B' hB σ' τ_sym hst τ' R' hpl
  · intro B' hB' σ' τ_sym hst τ' R' hpl
    rw [hsymB_iff] at hst
    rcases hmem_cases hB' with rfl | ⟨hB, _⟩
    · simp only [A', projs', List.mem_append] at hpl
      rcases hpl with (h1 | h2) | h3
      · exact hproj.projLoansRefRegionMatch A hmemA σ' τ_sym hst τ' R'
          (hprojs ▸ List.mem_append_left _ (List.mem_append_left _ h1))
      · simp only [List.mem_cons, List.not_mem_nil, _root_.or_false] at h2
        rcases h2 with ⟨rfl, _, _⟩ | ⟨rfl, _, _⟩ <;>
          exact absurd hst (stateSymBType_false_of_not_containsSymBInVals hnotValSym)
      · exact hproj.projLoansRefRegionMatch A hmemA σ' τ_sym hst τ' R'
          (hprojs ▸ List.mem_append_right _ h3)
    · exact hproj.projLoansRefRegionMatch B' hB σ' τ_sym hst τ' R' hpl
  · intro σ' τ' hst
    exact hproj.noRefInRef σ' τ' ((hsymB_iff σ' τ').mp hst)
  · intro σ'
    by_cases hσ' : σ' = σ
    · subst hσ'
      have hp_orig := abs_flatMap_projLoanRegions_perm (σ := σ') hprojs Ω.abs hall hmemA
      have hnd_rest : (Ω.abs.flatMap fun B =>
          ((if B.absId == A.absId then pre ++ suf else B.projs).filter
            fun p => p.isProjLoans && (p.symId == σ')).flatMap AbsProj.regions).Nodup := by
        have hnd_mid := hp_orig.nodup_iff.mp (hproj.projLoanRegionsNodup σ')
        exact (List.nodup_append.mp hnd_mid).2.1
      have hnd_new_map : ((Ω.updateAbsProjs A.absId projs').abs.map RegionAbs.absId).Nodup := by
        have hmap : (Ω.updateAbsProjs A.absId projs').abs.map RegionAbs.absId = Ω.abs.map RegionAbs.absId := by
          dsimp only [State.updateAbsProjs]; rw [List.map_map]
          exact List.map_congr_left fun B _ => by by_cases h : B.absId = A.absId <;> simp [h]
        exact hmap ▸ hall
      have hmem_A' : A' ∈ (Ω.updateAbsProjs A.absId projs').abs :=
        List.mem_map.mpr ⟨A, hmemA, by simp [A']⟩
      have hmap_rest : ((Ω.updateAbsProjs A.absId projs').abs.flatMap fun B =>
          ((if B.absId == A'.absId then pre ++ suf else B.projs).filter
            fun p => p.isProjLoans && (p.symId == σ')).flatMap AbsProj.regions) =
          (Ω.abs.flatMap fun B =>
            ((if B.absId == A.absId then pre ++ suf else B.projs).filter
              fun p => p.isProjLoans && (p.symId == σ')).flatMap AbsProj.regions) := by
        dsimp only [State.updateAbsProjs]
        rw [List.flatMap_map]
        exact list_flatMap_congr_left fun B _ => by
          by_cases h : B.absId = A.absId
          · simp [h, A']
          · simp [h, A']
      have hp_new := abs_flatMap_projLoanRegions_perm (A := A')
        (mid := [AbsProj.projLoans σ' τ₁ R₁, AbsProj.projLoans σ' τ₂ R₂]) (σ := σ')
        rfl (Ω.updateAbsProjs A.absId projs').abs hnd_new_map hmem_A'
      have hmid_new : (([AbsProj.projLoans σ' τ₁ R₁, AbsProj.projLoans σ' τ₂ R₂].filter
          fun p => p.isProjLoans && (p.symId == σ')).flatMap AbsProj.regions) = R₁ ++ R₂ := by
        simp [AbsProj.isProjLoans, AbsProj.symId, AbsProj.regions]
      rw [hmap_rest, hmid_new] at hp_new
      rw [hp_new.nodup_iff]
      refine List.nodup_append.mpr ⟨hndR, hnd_rest, fun r hr r' hr' heq => ?_⟩
      subst heq
      obtain ⟨B, hB, hrB⟩ := List.mem_flatMap.mp hr'
      obtain ⟨p, hp, hrp⟩ := List.mem_flatMap.mp hrB
      simp only [List.mem_filter, Bool.and_eq_true] at hp
      exact hfreshGlobal r hr B hB p hp.1 hp.2.1 (beq_iff_eq.mp hp.2.2) hrp
    · have heq_list : ((Ω.updateAbsProjs A.absId projs').abs.flatMap fun B =>
          (B.projs.filter fun p => p.isProjLoans && (p.symId == σ')).flatMap AbsProj.regions) =
          (Ω.abs.flatMap fun B =>
            (B.projs.filter fun p => p.isProjLoans && (p.symId == σ')).flatMap AbsProj.regions) := by
        dsimp only [State.updateAbsProjs]
        rw [List.flatMap_map]
        exact list_flatMap_congr_left fun B hB => by
          by_cases hBid : B.absId = A.absId
          · have hBA := mem_abs_eq_of_allUniqueAbs hall hB hmemA hBid; subst hBA
            simp only [beq_self_eq_true, ↓reduceIte]
            dsimp only [projs']
            rw [hprojs]
            have hne_beq : (σ == σ') = Bool.false := beq_false_of_ne (Ne.symm hσ')
            simp [List.filter_append, List.flatMap_append, AbsProj.isProjLoans, AbsProj.symId, hne_beq]
          · simp [hBid]
      rw [heq_list]
      exact hproj.projLoanRegionsNodup σ'

theorem stateProjWF_preserves_splitProjBorrows {Ω : State} {A : RegionAbs} {σ : SymId}
    {τ τ₁ τ₂ : Ty} {Rs R₁ R₂ : List RegionVar} {pre suf : List AbsProj}
    (hall : Ω.AllUniqueAbs) (hproj : StateProjWF Ω)
    (hA : Ω.findAbs? A.absId = some A)
    (hprojs : A.projs = pre ++ [.projBorrows σ τ Rs] ++ suf)
    (hneR : R₁ ≠ R₂)
    (hlocalFresh : ∀ p ∈ pre ++ suf,
      p.isProjBorrows = Bool.true → p.symId = σ → p.regions ≠ R₁ ∧ p.regions ≠ R₂) :
    StateProjWF (Ω.updateAbsProjs A.absId (pre ++ [.projBorrows σ τ₁ R₁, .projBorrows σ τ₂ R₂] ++ suf)) := by
  let projs' := pre ++ [AbsProj.projBorrows σ τ₁ R₁, AbsProj.projBorrows σ τ₂ R₂] ++ suf
  let A' : RegionAbs := { A with projs := projs' }
  have hmemA := List.mem_of_find?_eq_some hA
  have hsb_eq : stateValSymBs (Ω.updateAbsProjs A.absId projs') = stateValSymBs Ω :=
    stateValSymBs_updateAbsProjs Ω A.absId projs'
  have hmem_cases : ∀ {B' : RegionAbs}, B' ∈ (Ω.updateAbsProjs A.absId projs').abs →
      B' = A' ∨ (B' ∈ Ω.abs ∧ B'.absId ≠ A.absId) := by
    intro B' hB'
    obtain ⟨B, hB, rfl⟩ := List.mem_map.mp hB'
    by_cases hBid : B.absId = A.absId
    · have hBA := mem_abs_eq_of_allUniqueAbs hall hB hmemA hBid; subst hBA; simp [A']
    · simp [hBid, hB]
  have hsymB_iff : ∀ σ' τ', StateSymBType (Ω.updateAbsProjs A.absId projs') σ' τ' ↔ StateSymBType Ω σ' τ' := by
    intro σ' τ'
    simp only [StateSymBType, stateContainsSymBWithTy]
    constructor
    · rintro (⟨id, v, hg, hc⟩ | ⟨B', hB', v, hv, hc⟩)
      · exact .inl ⟨id, v, hg, hc⟩
      · rcases hmem_cases hB' with rfl | ⟨hB, _⟩
        · exact .inr ⟨A, hmemA, v, hv, hc⟩
        · exact .inr ⟨B', hB, v, hv, hc⟩
    · rintro (⟨id, v, hg, hc⟩ | ⟨B, hB, v, hv, hc⟩)
      · exact .inl ⟨id, v, hg, hc⟩
      · by_cases hBid : B.absId = A.absId
        · have hBA := mem_abs_eq_of_allUniqueAbs hall hB hmemA hBid; subst hBA
          exact .inr ⟨A', List.mem_map.mpr ⟨B, hmemA, by simp [A']⟩, v, hv, hc⟩
        · exact .inr ⟨B, List.mem_map.mpr ⟨B, hB, by simp [hBid]⟩, v, hv, hc⟩
  have hpb_orig : AbsProj.projBorrows σ τ Rs ∈ A.projs := by
    rw [hprojs]; exact List.mem_append_left _ (List.mem_append_right _ List.mem_cons_self)
  have hnot_in_valSym : σ ∉ stateValSymBs Ω :=
    hproj.noProjBorrowsInValSymBs A hmemA σ τ Rs hpb_orig
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro B' hB'
    rcases hmem_cases hB' with rfl | ⟨hB, _⟩
    · have hnd_in := hproj.inSlotNodup A hmemA
      have hpl_eq : A'.projLoansData = A.projLoansData := by
        dsimp only [RegionAbs.projLoansData, A', projs']
        rw [hprojs]
        simp only [List.filterMap_append, List.filterMap_cons, List.filterMap_nil,
          AbsProj.projLoansSlotData?]
      simpa [RegionAbs.inSlotData, RegionAbs.loansMutData, A', hpl_eq] using hnd_in
    · exact hproj.inSlotNodup B' hB
  · intro B' hB'
    rcases hmem_cases hB' with rfl | ⟨hB, _⟩
    · have hnd_A := hproj.outSlotNodup A hmemA
      simp only [RegionAbs.outSlotData, List.nodup_append] at hnd_A ⊢
      refine ⟨hnd_A.1, ?_, fun a ha b hb heq => ?_⟩
      · dsimp only [RegionAbs.projBorrowsData] at hnd_A ⊢
        have hndA' : ((pre ++ [AbsProj.projBorrows σ τ Rs] ++ suf).filterMap AbsProj.projBorrowsSlotData?).Nodup := by
          simpa [hprojs] using hnd_A.2.1
        exact projBorrowsData_split_nodup hndA' hneR hlocalFresh
      · obtain ⟨⟨ℓ, _⟩, _, hlm⟩ := List.mem_map.mp ha
        obtain ⟨_, _, _, _, _, _, rfl⟩ := projBorrowsData_mem_proj hb
        rw [← hlm] at heq; cases heq
    · exact hproj.outSlotNodup B' hB
  · intro B' hB' σ' τ' R' hpb hm
    rw [hsb_eq] at hm
    rcases hmem_cases hB' with rfl | ⟨hB, _⟩
    · simp only [A', projs', List.mem_append] at hpb
      rcases hpb with (h1 | h2) | h3
      · exact hproj.noProjBorrowsInValSymBs A hmemA σ' τ' R'
          (hprojs ▸ List.mem_append_left _ (List.mem_append_left _ h1)) hm
      · simp only [List.mem_cons, List.not_mem_nil, _root_.or_false] at h2
        rcases h2 with ⟨rfl, _, _⟩ | ⟨rfl, _, _⟩ <;> exact absurd hm hnot_in_valSym
      · exact hproj.noProjBorrowsInValSymBs A hmemA σ' τ' R'
          (hprojs ▸ List.mem_append_right _ h3) hm
    · exact hproj.noProjBorrowsInValSymBs B' hB σ' τ' R' hpb hm
  · intro B' hB' σ' τ_sym hst τ' R' hpl
    rw [hsymB_iff] at hst
    rcases hmem_cases hB' with rfl | ⟨hB, _⟩
    · have hp_orig : AbsProj.projLoans σ' τ' R' ∈ A.projs := by
        simp only [A', projs', List.mem_append] at hpl
        rw [hprojs]
        rcases hpl with (h1 | h2) | h3
        · exact List.mem_append_left _ (List.mem_append_left _ h1)
        · simp only [List.mem_cons, List.not_mem_nil, _root_.or_false] at h2
          rcases h2 with h | h <;> cases h
        · exact List.mem_append_right _ h3
      exact hproj.projLoansEqUpToRegions A hmemA σ' τ_sym hst τ' R' hp_orig
    · exact hproj.projLoansEqUpToRegions B' hB σ' τ_sym hst τ' R' hpl
  · intro B' hB' σ' τ_sym hst τ' R' hpl
    rw [hsymB_iff] at hst
    rcases hmem_cases hB' with rfl | ⟨hB, _⟩
    · have hp_orig : AbsProj.projLoans σ' τ' R' ∈ A.projs := by
        simp only [A', projs', List.mem_append] at hpl
        rw [hprojs]
        rcases hpl with (h1 | h2) | h3
        · exact List.mem_append_left _ (List.mem_append_left _ h1)
        · simp only [List.mem_cons, List.not_mem_nil, _root_.or_false] at h2
          rcases h2 with h | h <;> cases h
        · exact List.mem_append_right _ h3
      exact hproj.projLoansRefRegionMatch A hmemA σ' τ_sym hst τ' R' hp_orig
    · exact hproj.projLoansRefRegionMatch B' hB σ' τ_sym hst τ' R' hpl
  · intro σ' τ' hst
    exact hproj.noRefInRef σ' τ' ((hsymB_iff σ' τ').mp hst)
  · intro σ'
    have heq_list : ((Ω.updateAbsProjs A.absId projs').abs.flatMap fun B =>
        (B.projs.filter fun p => p.isProjLoans && (p.symId == σ')).flatMap AbsProj.regions) =
        (Ω.abs.flatMap fun B =>
          (B.projs.filter fun p => p.isProjLoans && (p.symId == σ')).flatMap AbsProj.regions) := by
      dsimp only [State.updateAbsProjs]
      rw [List.flatMap_map]
      exact list_flatMap_congr_left fun B hB => by
        by_cases hBid : B.absId = A.absId
        · have hBA := mem_abs_eq_of_allUniqueAbs hall hB hmemA hBid; subst hBA
          simp only [beq_self_eq_true, ↓reduceIte]
          dsimp only [projs']
          rw [hprojs]
          simp [List.filter_append, List.flatMap_append, AbsProj.isProjLoans]
        · simp [hBid]
    rw [heq_list]
    exact hproj.projLoanRegionsNodup σ'

private theorem absNoNestedRef_updateAbsProjs {Ω : State}
    (habs : ∀ B ∈ Ω.abs, ∀ w ∈ B.vals, absValNoNestedRef w = Bool.true)
    (absId : AbsId) (projs' : List AbsProj) :
    ∀ B ∈ (Ω.updateAbsProjs absId projs').abs, ∀ w ∈ B.vals, absValNoNestedRef w = Bool.true := by
  intro B hB w hw
  obtain ⟨B₀, hB₀, rfl⟩ := List.mem_map.mp hB
  have hw₀ : w ∈ B₀.vals := by split at hw <;> exact hw
  exact habs B₀ hB₀ w hw₀

private theorem stateSymWT_updateAbsProjs {Eff : LeanDev.ITree.Effect}
    {Ω : State} {ρ ρ' : SemEnv Eff} (absId : AbsId) (projs' : List AbsProj)
    (hwt : StateSymWT Ω ρ)
    (hρ : ∀ σ, ρ'.vars.lookup? (.sym σ) = ρ.vars.lookup? (.sym σ)) :
    StateSymWT (Ω.updateAbsProjs absId projs') ρ' := by
  intro σ τ hc
  have hc₀ : stateContainsSymWithTy Ω σ τ := by
    rcases hc with ⟨id, v, hg, hv⟩ | ⟨B, hB, w, hw, hws⟩
    · exact .inl ⟨id, v, hg, hv⟩
    · obtain ⟨B₀, hB₀, rfl⟩ := List.mem_map.mp hB
      exact .inr ⟨B₀, hB₀, w, (by split at hw <;> exact hw), hws⟩
  obtain ⟨hv, hlk, hty⟩ := hwt σ τ hc₀
  exact ⟨hv, by simpa [SemEnv.getVar, hρ σ] using hlk, hty⟩

theorem NestedReorgBaseWF.preserves_splitProjLoans {Eff : LeanDev.ITree.Effect}
    {Ω_l : State} {ρ ρ' : SemEnv Eff} {A : RegionAbs} {σ : SymId}
    {τ τ₁ τ₂ : Ty} {Rs R₁ R₂ : List RegionVar} {pre suf : List AbsProj}
    (hwf : NestedReorgBaseWF Ω_l ρ) (hA : Ω_l.findAbs? A.absId = some A)
    (huniq : Ω_l.UniqueAbsAt A.absId)
    (hprojs : A.projs = pre ++ [.projLoans σ τ Rs] ++ suf)
    (hsplit : isProjMaskSplit τ Rs τ₁ R₁ τ₂ R₂ = Bool.true)
    (hnr : τ.noRawPtrRegions = Bool.true)
    (hflat : τ.flatMut = Bool.true)
    (hnotValSym : ¬ Ω_l.containsSymBInVals σ)
    (hne₁ : R₁ ≠ []) (hne₂ : R₂ ≠ []) (hndR : (R₁ ++ R₂).Nodup)
    (hfreshGlobal : ∀ r ∈ R₁ ++ R₂, ∀ B ∈ Ω_l.abs,
      ∀ p ∈ if B.absId == A.absId then pre ++ suf else B.projs,
      p.isProjLoans = Bool.true → p.symId = σ → r ∉ p.regions)
    (hρ : ∀ σ', ρ'.vars.lookup? (.sym σ') = ρ.vars.lookup? (.sym σ')) :
    NestedReorgBaseWF (Ω_l.updateAbsProjs A.absId (pre ++ [.projLoans σ τ₁ R₁, .projLoans σ τ₂ R₂] ++ suf)) ρ' := by
  have hrel : StateRelITree (E := Eff) Ω_l
      (Ω_l.updateAbsProjs A.absId (pre ++ [.projLoans σ τ₁ R₁, .projLoans σ τ₂ R₂] ++ suf))
      (fun _ => LeanDev.ITree.ITree.ret ())
      (synthesizeSplitProjLoansITree A σ τ₁ R₁ τ₂ R₂ τ Rs pre suf (fun _ => LeanDev.ITree.ITree.ret ())) :=
    .splitProjLoans hA huniq hprojs hsplit hnr hflat hnotValSym hne₁ hne₂ hndR hfreshGlobal
  exact nestedReorgBaseWF_of_stateRel hwf hrel
    (stateSymWT_updateAbsProjs A.absId _ hwf.symWT hρ)
    (stateProjWF_preserves_splitProjLoans hwf.wf.allUniqueAbs hwf.projWF hA hprojs hnotValSym hne₁ hne₂ hndR hfreshGlobal)
    (hwf.waitsOnWF.updateAbsProjs A.absId _)
    (hrel.preserves_pendingProjWF hwf.wf.allUniqueAbs hwf.waitsOnWF hwf.pendingProjWF)
    (absNoNestedRef_updateAbsProjs hwf.absNoNestedRef A.absId _)

theorem NestedReorgBaseWF.preserves_splitProjBorrows {Eff : LeanDev.ITree.Effect}
    {Ω_l : State} {ρ ρ' : SemEnv Eff} {A : RegionAbs} {σ : SymId}
    {τ τ₁ τ₂ : Ty} {Rs R₁ R₂ : List RegionVar} {pre suf : List AbsProj}
    (hwf : NestedReorgBaseWF Ω_l ρ) (hA : Ω_l.findAbs? A.absId = some A)
    (huniq : Ω_l.UniqueAbsAt A.absId)
    (hprojs : A.projs = pre ++ [.projBorrows σ τ Rs] ++ suf)
    (hsplit : isProjMaskSplit τ Rs τ₁ R₁ τ₂ R₂ = Bool.true)
    (hnr : τ.noRawPtrRegions = Bool.true)
    (hflat : τ.flatMut = Bool.true)
    (hne₁ : R₁ ≠ []) (hne₂ : R₂ ≠ []) (hneR : R₁ ≠ R₂)
    (hlocalFresh : ∀ p ∈ pre ++ suf,
      p.isProjBorrows = Bool.true → p.symId = σ → p.regions ≠ R₁ ∧ p.regions ≠ R₂)
    (hρ : ∀ σ', ρ'.vars.lookup? (.sym σ') = ρ.vars.lookup? (.sym σ')) :
    NestedReorgBaseWF (Ω_l.updateAbsProjs A.absId (pre ++ [.projBorrows σ τ₁ R₁, .projBorrows σ τ₂ R₂] ++ suf)) ρ' := by
  have hrel : StateRelITree (E := Eff) Ω_l
      (Ω_l.updateAbsProjs A.absId (pre ++ [.projBorrows σ τ₁ R₁, .projBorrows σ τ₂ R₂] ++ suf))
      (fun _ => LeanDev.ITree.ITree.ret ())
      (synthesizeSplitProjBorrowsITree A σ τ₁ R₁ τ₂ R₂ τ Rs pre suf (fun _ => LeanDev.ITree.ITree.ret ())) :=
    .splitProjBorrows hA huniq hprojs hsplit hnr hflat hne₁ hne₂ hneR hlocalFresh
  exact nestedReorgBaseWF_of_stateRel hwf hrel
    (stateSymWT_updateAbsProjs A.absId _ hwf.symWT hρ)
    (stateProjWF_preserves_splitProjBorrows hwf.wf.allUniqueAbs hwf.projWF hA hprojs hneR hlocalFresh)
    (hwf.waitsOnWF.updateAbsProjs A.absId _)
    (hrel.preserves_pendingProjWF hwf.wf.allUniqueAbs hwf.waitsOnWF hwf.pendingProjWF)
    (absNoNestedRef_updateAbsProjs hwf.absNoNestedRef A.absId _)

end SplitProjWF

/-! ## Section 2: Projector Split/Merge, Slot-Lookup Routing, and `OwnAbsEntryNested` Lemmas -/

section SplitProjEntry

private theorem absPendingProjShrInputs_congr_mid {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] {γt : LLBC.ThreadId} {ctx : NestedResCtx GF}
    {pre suf m₀ m₁ : List AbsProj}
    (hm₀ : ∀ p ∈ m₀, p.isPending = Bool.false)
    (hm₁ : ∀ p ∈ m₁, p.isPending = Bool.false) :
    absPendingProjShrInputs (GF := GF) γt ctx (pre ++ m₀ ++ suf) =
      absPendingProjShrInputs γt ctx (pre ++ m₁ ++ suf) := by
  induction pre with
  | nil =>
    simp only [List.nil_append]
    have hkill : ∀ ms, (∀ p ∈ ms, p.isPending = Bool.false) →
        absPendingProjShrInputs (GF := GF) γt ctx (ms ++ suf) = absPendingProjShrInputs γt ctx suf := by
      intro ms hms
      induction ms with
      | nil => rfl
      | cons q qs ihq =>
        have hq := hms q List.mem_cons_self
        have ih' := ihq fun p hp => hms p (List.mem_cons_of_mem q hp)
        cases q with
        | projLoans _ _ _ | projBorrows _ _ _ => exact ih'
        | pendingProjLoans _ _ _ | pendingProjBorrows _ _ _ => cases hq
    rw [hkill m₀ hm₀, hkill m₁ hm₁]
  | cons p ps ih =>
    simp only [List.append_assoc] at ih ⊢
    cases p <;> simp [absPendingProjShrInputs, ih]

private theorem absPendingProjShrOutputs_congr_mid {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] {γt : LLBC.ThreadId} {M : CoPset} {ctx : NestedResCtx GF}
    {pre suf m₀ m₁ : List AbsProj}
    (hm₀ : ∀ p ∈ m₀, p.isPending = Bool.false)
    (hm₁ : ∀ p ∈ m₁, p.isPending = Bool.false) :
    absPendingProjShrOutputs (GF := GF) γt M ctx (pre ++ m₀ ++ suf) =
      absPendingProjShrOutputs γt M ctx (pre ++ m₁ ++ suf) := by
  induction pre with
  | nil =>
    simp only [List.nil_append]
    have hkill : ∀ ms, (∀ p ∈ ms, p.isPending = Bool.false) →
        absPendingProjShrOutputs (GF := GF) γt M ctx (ms ++ suf) = absPendingProjShrOutputs γt M ctx suf := by
      intro ms hms
      induction ms with
      | nil => rfl
      | cons q qs ihq =>
        have hq := hms q List.mem_cons_self
        have ih' := ihq fun p hp => hms p (List.mem_cons_of_mem q hp)
        cases q with
        | projLoans _ _ _ | projBorrows _ _ _ => exact ih'
        | pendingProjLoans _ _ _ | pendingProjBorrows _ _ _ => cases hq
    rw [hkill m₀ hm₀, hkill m₁ hm₁]
  | cons p ps ih =>
    simp only [List.append_assoc] at ih ⊢
    cases p <;> simp [absPendingProjShrOutputs, ih]

private theorem absPendingProjInputs_congr_mid {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] {γt : LLBC.ThreadId} {ctx : NestedResCtx GF}
    {pre suf m₀ m₁ : List AbsProj}
    (hm₀ : ∀ p ∈ m₀, p.isPending = Bool.false)
    (hm₁ : ∀ p ∈ m₁, p.isPending = Bool.false) :
    ∀ hvs : List DataVal,
      absPendingProjInputs (GF := GF) γt ctx (pre ++ m₀ ++ suf) hvs =
        absPendingProjInputs γt ctx (pre ++ m₁ ++ suf) hvs := by
  induction pre with
  | nil =>
    intro hvs
    simp only [List.nil_append]
    have hkill : ∀ ms, (∀ p ∈ ms, p.isPending = Bool.false) →
        absPendingProjInputs (GF := GF) γt ctx (ms ++ suf) hvs = absPendingProjInputs γt ctx suf hvs := by
      intro ms hms
      induction ms with
      | nil => rfl
      | cons q qs ihq =>
        have hq := hms q List.mem_cons_self
        have ih' := ihq fun p hp => hms p (List.mem_cons_of_mem q hp)
        cases q with
        | projLoans _ _ _ | projBorrows _ _ _ => exact ih'
        | pendingProjLoans _ _ _ | pendingProjBorrows _ _ _ => cases hq
    rw [hkill m₀ hm₀, hkill m₁ hm₁]
  | cons p ps ih =>
    intro hvs
    simp only [List.append_assoc] at ih ⊢
    cases p with
    | pendingProjLoans ℓ τ R =>
      dsimp only [List.cons_append, absPendingProjInputs]
      cases giveBackDataTy? R τ with
      | none => exact congrArg (iprop(pendingProjLoanShrAtom γt ctx ℓ τ R ∗ ·)) (ih hvs)
      | some _ =>
        cases hvs with
        | nil => rfl
        | cons hv hvs' => exact congrArg (iprop(pendingProjLoanAtom γt ctx ℓ τ R hv ∗ ·)) (ih hvs')
    | projLoans _ _ _ | projBorrows _ _ _ | pendingProjBorrows _ _ _ => exact ih hvs

private theorem absPendingProjOutputs_congr_mid {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] {γt : LLBC.ThreadId} {M : CoPset} {ctx : NestedResCtx GF}
    {inTable : List ((SlotKey × DataTy) × DataVal)}
    {pre suf m₀ m₁ : List AbsProj}
    (hm₀ : ∀ p ∈ m₀, p.isPending = Bool.false)
    (hm₁ : ∀ p ∈ m₁, p.isPending = Bool.false) :
    ∀ hvs : List DataVal,
      absPendingProjOutputs (GF := GF) γt M ctx inTable (pre ++ m₀ ++ suf) hvs =
        absPendingProjOutputs γt M ctx inTable (pre ++ m₁ ++ suf) hvs := by
  induction pre with
  | nil =>
    intro hvs
    simp only [List.nil_append]
    have hkill : ∀ ms, (∀ p ∈ ms, p.isPending = Bool.false) →
        absPendingProjOutputs (GF := GF) γt M ctx inTable (ms ++ suf) hvs =
          absPendingProjOutputs γt M ctx inTable suf hvs := by
      intro ms hms
      induction ms with
      | nil => rfl
      | cons q qs ihq =>
        have hq := hms q List.mem_cons_self
        have ih' := ihq fun p hp => hms p (List.mem_cons_of_mem q hp)
        cases q with
        | projLoans _ _ _ | projBorrows _ _ _ => exact ih'
        | pendingProjLoans _ _ _ | pendingProjBorrows _ _ _ => cases hq
    rw [hkill m₀ hm₀, hkill m₁ hm₁]
  | cons p ps ih =>
    intro hvs
    simp only [List.append_assoc] at ih ⊢
    cases p with
    | pendingProjBorrows ℓ τ R =>
      dsimp only [List.cons_append, absPendingProjOutputs]
      cases giveBackDataTy? R τ with
      | none => exact congrArg (iprop(pendingProjBorrowShrAtom γt M ctx ℓ τ R ∗ ·)) (ih hvs)
      | some _ =>
        cases hvs with
        | nil => rfl
        | cons hv hvs' =>
          exact congrArg (iprop(pendingProjBorrowAtom γt M ctx ℓ τ R (lookupPendingLoanInVal ctx inTable ℓ τ) hv ∗ ·)) (ih hvs')
    | projLoans _ _ _ | projBorrows _ _ _ | pendingProjLoans _ _ _ => exact ih hvs

theorem absProjShrInputs_splitProjLoans {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] {γt : LLBC.ThreadId} {S_sym : SymCtx}
    {σ : SymId} {τ τ₁ τ₂ : Ty} {Rs R₁ R₂ : List RegionVar} {pre suf : List AbsProj}
    (hsplit : isProjMaskSplit τ Rs τ₁ R₁ τ₂ R₂ = Bool.true) :
    absProjShrInputs (GF := GF) γt S_sym (pre ++ [.projLoans σ τ₁ R₁, .projLoans σ τ₂ R₂] ++ suf) ⊣⊢
      absProjShrInputs γt S_sym (pre ++ [.projLoans σ τ Rs] ++ suf) := by
  have heqv1 := absProjShrInputs_append (GF := GF) (γt := γt) (S_sym := S_sym) pre ([.projLoans σ τ₁ R₁, .projLoans σ τ₂ R₂] ++ suf)
  have heqv2 := absProjShrInputs_append (GF := GF) (γt := γt) (S_sym := S_sym) [.projLoans σ τ₁ R₁, .projLoans σ τ₂ R₂] suf
  have heqv3 := absProjShrInputs_append (GF := GF) (γt := γt) (S_sym := S_sym) pre ([.projLoans σ τ Rs] ++ suf)
  have heqv4 := absProjShrInputs_append (GF := GF) (γt := γt) (S_sym := S_sym) [.projLoans σ τ Rs] suf
  rw [List.append_assoc, List.append_assoc]
  have hmid : absProjShrInputs (GF := GF) γt S_sym [.projLoans σ τ₁ R₁, .projLoans σ τ₂ R₂] ∗
        absProjShrInputs γt S_sym suf ⊣⊢
      absProjShrInputs γt S_sym [.projLoans σ τ Rs] ∗
        absProjShrInputs γt S_sym suf := by
    refine BI.sep_congr_left ?_
    dsimp only [absProjShrInputs, projShrAtom]
    cases S_sym σ with
    | none =>
      constructor
      · dsimp only; iintro ⟨Hf, _⟩; iexfalso; iexact Hf
      · dsimp only; iintro ⟨Hf, _⟩; iexfalso; iexact Hf
    | some r =>
      have hs := (ProjResShr_split_merge (GF := GF) (γt := γt) (shr := r.shrOrig) (v_llbc := r.lv) hsplit).symm
      refine (BI.sep_congr_right BI.sep_emp).trans (hs.trans BI.sep_emp.symm)
  exact heqv1.trans ((BI.sep_congr_right heqv2).trans
    ((BI.sep_congr_right hmid).trans ((BI.sep_congr_right heqv4.symm).trans heqv3.symm)))

theorem absProjShrOutputs_splitProjBorrows {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] {γt : LLBC.ThreadId} {S_sym : SymCtx}
    {σ : SymId} {τ τ₁ τ₂ : Ty} {Rs R₁ R₂ : List RegionVar} {pre suf : List AbsProj}
    (hsplit : isProjMaskSplit τ Rs τ₁ R₁ τ₂ R₂ = Bool.true) :
    absProjShrOutputs (GF := GF) γt S_sym (pre ++ [.projBorrows σ τ₁ R₁, .projBorrows σ τ₂ R₂] ++ suf) ⊣⊢
      absProjShrOutputs γt S_sym (pre ++ [.projBorrows σ τ Rs] ++ suf) := by
  have heqv1 := absProjShrOutputs_append (GF := GF) (γt := γt) (S_sym := S_sym) pre ([.projBorrows σ τ₁ R₁, .projBorrows σ τ₂ R₂] ++ suf)
  have heqv2 := absProjShrOutputs_append (GF := GF) (γt := γt) (S_sym := S_sym) [.projBorrows σ τ₁ R₁, .projBorrows σ τ₂ R₂] suf
  have heqv3 := absProjShrOutputs_append (GF := GF) (γt := γt) (S_sym := S_sym) pre ([.projBorrows σ τ Rs] ++ suf)
  have heqv4 := absProjShrOutputs_append (GF := GF) (γt := γt) (S_sym := S_sym) [.projBorrows σ τ Rs] suf
  rw [List.append_assoc, List.append_assoc]
  have hmid : absProjShrOutputs (GF := GF) γt S_sym [.projBorrows σ τ₁ R₁, .projBorrows σ τ₂ R₂] ∗
        absProjShrOutputs γt S_sym suf ⊣⊢
      absProjShrOutputs γt S_sym [.projBorrows σ τ Rs] ∗
        absProjShrOutputs γt S_sym suf := by
    refine BI.sep_congr_left ?_
    dsimp only [absProjShrOutputs, projShrAtom]
    cases S_sym σ with
    | none =>
      constructor
      · dsimp only; iintro ⟨Hf, _⟩; iexfalso; iexact Hf
      · dsimp only; iintro ⟨Hf, _⟩; iexfalso; iexact Hf
    | some r =>
      have hs := (ProjResShr_split_merge (GF := GF) (γt := γt) (shr := r.shrOrig) (v_llbc := r.lv) hsplit).symm
      refine (BI.sep_congr_right BI.sep_emp).trans (hs.trans BI.sep_emp.symm)
  exact heqv1.trans ((BI.sep_congr_right heqv2).trans
    ((BI.sep_congr_right hmid).trans ((BI.sep_congr_right heqv4.symm).trans heqv3.symm)))

private theorem absProjMutInputs_of_false_mid {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] {γt : LLBC.ThreadId} {S_sym : SymCtx}
    {pre suf mid : List AbsProj} {hvs : List DataVal}
    (hlen : hvs.length = ((pre ++ mid ++ suf).filterMap AbsProj.projLoansSlotData?).length) :
    let preP := pre.filterMap AbsProj.projLoansSlotData?
    let midP := mid.filterMap AbsProj.projLoansSlotData?
    let hvs_pre := hvs.take preP.length
    let hvs_mid := (hvs.drop preP.length).take midP.length
    let hvs_suf := hvs.drop (preP.length + midP.length)
    absProjMutInputs (GF := GF) γt S_sym (pre ++ mid ++ suf) hvs ⊣⊢
      absProjMutInputs γt S_sym pre hvs_pre ∗
      absProjMutInputs γt S_sym mid hvs_mid ∗
      absProjMutInputs γt S_sym suf hvs_suf := by
  intro preP midP hvs_pre hvs_mid hvs_suf
  rw [List.filterMap_append, List.filterMap_append, List.length_append, List.length_append] at hlen
  have h1 : hvs_pre.length = preP.length := by
    dsimp only [hvs_pre, preP]; exact List.length_take_of_le (by omega)
  have h2 : hvs_mid.length = midP.length := by
    dsimp only [hvs_mid, preP, midP]; rw [List.length_take_of_le (by rw [List.length_drop]; omega)]
  have hvs_eq : hvs = hvs_pre ++ hvs_mid ++ hvs_suf := by
    have hs1 : hvs = hvs_pre ++ hvs.drop preP.length := (List.take_append_drop _ _).symm
    have hs2 : hvs.drop preP.length = hvs_mid ++ hvs_suf :=
      (List.take_append_drop midP.length (hvs.drop preP.length)).symm.trans
        (by simp [hvs_mid, hvs_suf, List.drop_drop])
    rw [hs1, hs2, ← List.append_assoc]
  conv => lhs; rw [hvs_eq]; simp only [List.append_assoc]
  refine (absProjMutInputs_append (GF := GF) (ps₀ := pre) (ps₁ := mid ++ suf) h1).trans ?_
  exact BI.sep_congr_right (absProjMutInputs_append (GF := GF) (ps₀ := mid) (ps₁ := suf) h2)

private theorem absProjMutOutputs_of_split {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] {γt : LLBC.ThreadId} {S_sym : SymCtx}
    {pre suf mid : List AbsProj} {hvs : List DataVal}
    (hlen : hvs.length = ((pre ++ mid ++ suf).filterMap AbsProj.projBorrowsSlotData?).length) :
    let preB := pre.filterMap AbsProj.projBorrowsSlotData?
    let midB := mid.filterMap AbsProj.projBorrowsSlotData?
    let hvs_pre := hvs.take preB.length
    let hvs_mid := (hvs.drop preB.length).take midB.length
    let hvs_suf := hvs.drop (preB.length + midB.length)
    absProjMutOutputs (GF := GF) γt S_sym (pre ++ mid ++ suf) hvs ⊣⊢
      absProjMutOutputs γt S_sym pre hvs_pre ∗
      absProjMutOutputs γt S_sym mid hvs_mid ∗
      absProjMutOutputs γt S_sym suf hvs_suf := by
  intro preB midB hvs_pre hvs_mid hvs_suf
  rw [List.filterMap_append, List.filterMap_append, List.length_append, List.length_append] at hlen
  have h1 : hvs_pre.length = preB.length := by
    dsimp only [hvs_pre, preB]; exact List.length_take_of_le (by omega)
  have h2 : hvs_mid.length = midB.length := by
    dsimp only [hvs_mid, preB, midB]; rw [List.length_take_of_le (by rw [List.length_drop]; omega)]
  have hvs_eq : hvs = hvs_pre ++ hvs_mid ++ hvs_suf := by
    have hs1 : hvs = hvs_pre ++ hvs.drop preB.length := (List.take_append_drop _ _).symm
    have hs2 : hvs.drop preB.length = hvs_mid ++ hvs_suf :=
      (List.take_append_drop midB.length (hvs.drop preB.length)).symm.trans
        (by simp [hvs_mid, hvs_suf, List.drop_drop])
    rw [hs1, hs2, ← List.append_assoc]
  conv => lhs; rw [hvs_eq]; simp only [List.append_assoc]
  refine (absProjMutOutputs_append (GF := GF) (ps₀ := pre) (ps₁ := mid ++ suf) h1).trans ?_
  exact BI.sep_congr_right (absProjMutOutputs_append (GF := GF) (ps₀ := mid) (ps₁ := suf) h2)

private theorem projResMut_none_emp {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] {γt : LLBC.ThreadId} {R : List RegionVar}
    {τ : Ty} {v_llbc : LLBC.Val} (h : giveBackDataTy? R τ = none) :
    ⊢@{IProp GF} ProjResMut (GF := GF) γt R τ v_llbc (.lit .unit) := by
  rw [ProjResMut_of_giveBackDataTy?_none h]
  ipureintro; rfl

private theorem projResMut_merge_curried {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] {γt : LLBC.ThreadId} {Rs R₁ R₂ : List RegionVar}
    {τ τ₁ τ₂ : Ty} {v_llbc : LLBC.Val} {gb₁ gb₂ : DataVal}
    (hsplit : isProjMaskSplit τ Rs τ₁ R₁ τ₂ R₂ = Bool.true)
    (hnr : τ.noRawPtrRegions = Bool.true) (hflat : τ.flatMut = Bool.true) :
    ProjResMut (GF := GF) γt R₁ τ₁ v_llbc gb₁ -∗
      ProjResMut γt R₂ τ₂ v_llbc gb₂ -∗
      ∃ gb, ⌜mergeGB R₁ R₂ τ₁ τ₂ τ gb₁ gb₂ = some gb⌝ ∗ ProjResMut γt Rs τ v_llbc gb := by
  iintro H₁ H₂
  iapply (ProjResMut_merge_flatMut (GF := GF) hsplit hnr hflat)
  isplitl [H₁]; · iexact H₁
  iexact H₂

private theorem absProjMutInputs_splitProjLoans_mid {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] {γt : LLBC.ThreadId} {S_sym : SymCtx}
    {σ : SymId} {τ τ₁ τ₂ : Ty} {Rs R₁ R₂ : List RegionVar} {hvs_mid : List DataVal}
    (hsplit : isProjMaskSplit τ Rs τ₁ R₁ τ₂ R₂ = Bool.true)
    (hnr : τ.noRawPtrRegions = Bool.true)
    (hflat : τ.flatMut = Bool.true)
    (hlen : hvs_mid.length = ([AbsProj.projLoans σ τ₁ R₁, AbsProj.projLoans σ τ₂ R₂].filterMap AbsProj.projLoansSlotData?).length) :
    let d₁ := match giveBackDataTy? R₁ τ₁ with
      | some _ => hvs_mid.headD (.lit .unit)
      | none => .lit .unit
    let d₂ := match giveBackDataTy? R₁ τ₁, giveBackDataTy? R₂ τ₂ with
      | some _, some _ => (hvs_mid.drop 1).headD (.lit .unit)
      | none, some _ => hvs_mid.headD (.lit .unit)
      | _, none => .lit .unit
    absProjMutInputs (GF := GF) γt S_sym [.projLoans σ τ₁ R₁, .projLoans σ τ₂ R₂] hvs_mid ⊢
      match giveBackDataTy? Rs τ with
      | none => ⌜hvs_mid = []⌝
      | some _ => ∃ d, ⌜mergeGB R₁ R₂ τ₁ τ₂ τ d₁ d₂ = some d⌝ ∗
          absProjMutInputs γt S_sym [.projLoans σ τ Rs] [d] := by
  intro d₁ d₂
  cases hrs : giveBackDataTy? Rs τ with
  | none =>
    have ⟨hn1, hn2⟩ := (giveBackDataTy?_none_of_isProjMaskSplit hsplit).mp hrs
    simp only [List.filterMap_cons, List.filterMap_nil, AbsProj.projLoansSlotData?, hn1, hn2,
      Option.map_none, List.length_nil] at hlen
    have hnil : hvs_mid = [] := List.eq_nil_of_length_eq_zero hlen
    subst hnil
    iintro _
    ipureintro; rfl
  | some dty =>
    have his := giveBackDataTy?_isSome_of_isProjMaskSplit hsplit
    rw [hrs] at his
    cases h1 : giveBackDataTy? R₁ τ₁ <;> cases h2 : giveBackDataTy? R₂ τ₂
    · simp [h1, h2] at his
    · simp only [List.filterMap_cons, List.filterMap_nil, AbsProj.projLoansSlotData?, h1, h2,
        Option.map_none, Option.map_some, List.length_cons, List.length_nil] at hlen
      rcases List.length_eq_one_iff.mp hlen with ⟨hv₂, rfl⟩
      dsimp only [absProjMutInputs]
      simp only [h1, h2, projMutAtom]
      cases hs : S_sym σ with
      | none => iintro ⟨Hf, _⟩; iexfalso; iexact Hf
      | some sr =>
        iintro ⟨H₂, _⟩
        have hd1 : d₁ = .lit .unit := by simp [d₁, h1]
        have hd2 : d₂ = hv₂ := by simp [d₂, h1, h2]
        rw [hd1, hd2]
        ihave H₁ := projResMut_none_emp (GF := GF) (γt := γt) (v_llbc := sr.lv) h1
        icases (projResMut_merge_curried (GF := GF) hsplit hnr hflat) $$ H₁ H₂ with ⟨%d, %hmg, Hd⟩
        iexists d
        isplitl []; · ipureintro; exact hmg
        dsimp only [absProjMutInputs]; rw [hrs]
        isplitl [Hd]; · iexact Hd
        ipureintro; trivial
    · simp only [List.filterMap_cons, List.filterMap_nil, AbsProj.projLoansSlotData?, h1, h2,
        Option.map_none, Option.map_some, List.length_cons, List.length_nil] at hlen
      rcases List.length_eq_one_iff.mp hlen with ⟨hv₁, rfl⟩
      dsimp only [absProjMutInputs]
      simp only [h1, h2, projMutAtom]
      cases hs : S_sym σ with
      | none => iintro ⟨Hf, _⟩; iexfalso; iexact Hf
      | some sr =>
        iintro ⟨H₁, _⟩
        have hd1 : d₁ = hv₁ := by simp [d₁, h1]
        have hd2 : d₂ = .lit .unit := by simp [d₂, h1, h2]
        rw [hd1, hd2]
        ihave H₂ := projResMut_none_emp (GF := GF) (γt := γt) (v_llbc := sr.lv) h2
        icases (projResMut_merge_curried (GF := GF) hsplit hnr hflat) $$ H₁ H₂ with ⟨%d, %hmg, Hd⟩
        iexists d
        isplitl []; · ipureintro; exact hmg
        dsimp only [absProjMutInputs]; rw [hrs]
        isplitl [Hd]; · iexact Hd
        ipureintro; trivial
    · simp only [List.filterMap_cons, List.filterMap_nil, AbsProj.projLoansSlotData?, h1, h2,
        Option.map_some, List.length_cons, List.length_nil] at hlen
      rcases hvs_mid with _ | ⟨hv₁, _ | ⟨hv₂, _ | _⟩⟩ <;> simp at hlen
      dsimp only [absProjMutInputs]
      simp only [h1, h2, projMutAtom]
      cases hs : S_sym σ with
      | none => iintro ⟨Hf, _⟩; iexfalso; iexact Hf
      | some sr =>
        iintro ⟨H₁, H₂, _⟩
        have hd1 : d₁ = hv₁ := by simp [d₁, h1]
        have hd2 : d₂ = hv₂ := by simp [d₂, h1, h2]
        rw [hd1, hd2]
        icases (projResMut_merge_curried (GF := GF) hsplit hnr hflat) $$ H₁ H₂ with ⟨%d, %hmg, Hd⟩
        iexists d
        isplitl []; · ipureintro; exact hmg
        dsimp only [absProjMutInputs]; rw [hrs]
        isplitl [Hd]; · iexact Hd
        ipureintro; trivial

private theorem absProjMutOutputs_splitProjBorrows_mid {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] {γt : LLBC.ThreadId} {S_sym : SymCtx}
    {σ : SymId} {τ τ₁ τ₂ : Ty} {Rs R₁ R₂ : List RegionVar} {hvs_mid : List DataVal}
    (hsplit : isProjMaskSplit τ Rs τ₁ R₁ τ₂ R₂ = Bool.true)
    (hnr : τ.noRawPtrRegions = Bool.true)
    (hflat : τ.flatMut = Bool.true)
    (hlen : hvs_mid.length = ([AbsProj.projBorrows σ τ Rs].filterMap AbsProj.projBorrowsSlotData?).length) :
    absProjMutOutputs (GF := GF) γt S_sym [.projBorrows σ τ Rs] hvs_mid ⊢
      match giveBackDataTy? Rs τ with
      | none => ⌜hvs_mid = []⌝ ∗ absProjMutOutputs γt S_sym [.projBorrows σ τ₁ R₁, .projBorrows σ τ₂ R₂] []
      | some _ =>
        ∃ d₁ d₂, ⌜splitGB R₁ R₂ τ₁ τ₂ τ (hvs_mid.headD (.lit .unit)) = some (d₁, d₂)⌝ ∗
          let hvs' := match giveBackDataTy? R₁ τ₁, giveBackDataTy? R₂ τ₂ with
            | some _, some _ => [d₁, d₂]
            | some _, none => [d₁]
            | none, some _ => [d₂]
            | none, none => []
          absProjMutOutputs γt S_sym [.projBorrows σ τ₁ R₁, .projBorrows σ τ₂ R₂] hvs' := by
  cases hrs : giveBackDataTy? Rs τ with
  | none =>
    have ⟨hn1, hn2⟩ := (giveBackDataTy?_none_of_isProjMaskSplit hsplit).mp hrs
    simp only [List.filterMap_cons, List.filterMap_nil, AbsProj.projBorrowsSlotData?, hrs,
      Option.map_none, List.length_nil] at hlen
    have hnil : hvs_mid = [] := List.eq_nil_of_length_eq_zero hlen
    subst hnil
    iintro _
    isplit; · ipureintro; rfl
    simp only [absProjMutOutputs, hn1, hn2]
    ipureintro; trivial
  | some dty =>
    simp only [List.filterMap_cons, List.filterMap_nil, AbsProj.projBorrowsSlotData?, hrs,
      Option.map_some, List.length_cons, List.length_nil] at hlen
    rcases List.length_eq_one_iff.mp hlen with ⟨d, rfl⟩
    dsimp only [absProjMutOutputs]
    simp only [hrs, projMutAtom]
    cases hs : S_sym σ with
    | none => iintro ⟨Hf, _⟩; iexfalso; iexact Hf
    | some sr =>
      iintro ⟨Hd, _⟩
      icases (ProjResMut_split_flatMut (GF := GF) (γt := γt) (v_llbc := sr.lv)
        (gb := d) hsplit hnr hflat) $$ Hd with ⟨%d₁, %d₂, %hsp, H₁, H₂⟩
      iexists d₁, d₂
      isplitl []
      · ipureintro; exact hsp
      · have his := giveBackDataTy?_isSome_of_isProjMaskSplit hsplit
        rw [hrs] at his
        cases h1 : giveBackDataTy? R₁ τ₁ <;> cases h2 : giveBackDataTy? R₂ τ₂
        · simp [h1, h2] at his
        · dsimp only [absProjMutOutputs, projMutAtom]
          isplitl [H₂]; · iexact H₂
          ipureintro; trivial
        · dsimp only [absProjMutOutputs, projMutAtom]
          isplitl [H₁]; · iexact H₁
          ipureintro; trivial
        · dsimp only [absProjMutOutputs, projMutAtom]
          isplitl [H₁]; · iexact H₁
          isplitl [H₂]; · iexact H₂
          ipureintro; trivial

private theorem map_lookupSlotDataVal_middle_skip {xs : List (SlotKey × DataTy)}
    {pfx : List ((SlotKey × DataTy) × DataVal)}
    {vs : List DataVal} {tail : List ((SlotKey × DataTy) × DataVal)}
    {extra : List ((SlotKey × DataTy) × DataVal)}
    (hextra : ∀ x ∈ xs, ∀ q ∈ extra, q.1 ≠ x)
    (hpfx : ∀ x ∈ xs, ∀ q ∈ pfx, q.1 ≠ x)
    (hnd : xs.Nodup)
    (hlen : vs.length = xs.length) :
    xs.map (lookupSlotDataVal (extra ++ pfx ++ xs.zip vs ++ tail)) = vs := by
  have h1 : xs.map (lookupSlotDataVal (extra ++ pfx ++ xs.zip vs ++ tail)) =
      xs.map (lookupSlotDataVal ((extra ++ pfx) ++ xs.zip vs ++ tail)) := by
    simp only [List.append_assoc]
  rw [h1]
  refine map_lookupSlotDataVal_pfx_zip_append (extra ++ pfx) xs vs tail ?_ hnd hlen
  intro x hx q hq
  rcases List.mem_append.mp hq with hq_ex | hq_pfx
  · exact hextra x hx q hq_ex
  · exact hpfx x hx q hq_pfx

private theorem lookupSlotDataVal_inSlotData_childOut
    (t₀ t₁ : List ((SlotKey × DataTy) × DataVal))
    (ht₀ : ∀ x ∈ t₀, ∀ pid cid i, x.1.1 ≠ .childOut pid cid i)
    (ht₁ : ∀ x ∈ t₁, ∀ pid cid i, x.1.1 ≠ .childOut pid cid i)
    (a suf : List ((SlotKey × DataTy) × DataVal)) (pid cid i : AbsId) (t : DataTy) :
    lookupSlotDataVal (a ++ t₀ ++ suf) (.childOut pid cid i, t) =
      lookupSlotDataVal (a ++ t₁ ++ suf) (.childOut pid cid i, t) := by
  have hnone : ∀ (xs : List ((SlotKey × DataTy) × DataVal)),
      (∀ x ∈ xs, ∀ pid' cid' i', x.1.1 ≠ .childOut pid' cid' i') →
      xs.findSome? (fun (q, dv) => if q == (SlotKey.childOut pid cid i, t) then some dv else none) = none := by
    intro xs hxs
    rw [List.findSome?_eq_none_iff]
    intro ⟨q, dv⟩ hmem
    by_cases hq : q = (.childOut pid cid i, t)
    · exfalso; exact (hxs (q, dv) hmem pid cid i) (congrArg Prod.fst hq)
    · simp [hq]
  simp only [lookupSlotDataVal, List.append_assoc, List.findSome?_append]
  cases a.findSome? (fun (q, dv) => if q == (SlotKey.childOut pid cid i, t) then some dv else none) with
  | some dv => rfl
  | none => simp only [hnone t₀ ht₀, hnone t₁ ht₁]

private theorem absPendingProjOutputs_congr_table_sp {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] {γt : LLBC.ThreadId} {M : CoPset}
    {ctx : NestedResCtx GF} (hctx : UniversalNestedCtxWF ctx)
    {t₀ t₁ : List ((SlotKey × DataTy) × DataVal)}
    (hlk : ∀ pid cid i dty, lookupSlotDataVal t₀ (.childOut pid cid i, dty) = lookupSlotDataVal t₁ (.childOut pid cid i, dty)) :
    ∀ ps hvs, absPendingProjOutputs (GF := GF) γt M ctx t₀ ps hvs =
      absPendingProjOutputs (GF := GF) γt M ctx t₁ ps hvs
  | [], hvs => by cases hvs <;> rfl
  | .pendingProjBorrows ℓ τ R :: ps, hvs => by
    dsimp only [absPendingProjOutputs]
    cases giveBackDataTy? R τ with
    | none => simp only [absPendingProjOutputs_congr_table_sp hctx hlk ps hvs]
    | some _ =>
      cases hvs with
      | nil => rfl
      | cons _ hvs' =>
        have hin : lookupPendingLoanInVal ctx t₀ ℓ τ = lookupPendingLoanInVal ctx t₁ ℓ τ := by
          dsimp only [lookupPendingLoanInVal]
          cases hk : ctx.loanChildSlot? ℓ with
          | none => rfl
          | some k =>
            obtain ⟨pid, cid, i, rfl⟩ := hctx.loanChildSlot_isChildOut ℓ k hk
            exact hlk pid cid i (eraseTyData τ)
        simp only [hin, absPendingProjOutputs_congr_table_sp hctx hlk ps hvs']
  | .projLoans _ _ _ :: ps, hvs | .projBorrows _ _ _ :: ps, hvs
  | .pendingProjLoans _ _ _ :: ps, hvs =>
    absPendingProjOutputs_congr_table_sp hctx hlk ps hvs

private theorem absProjShrOutputs_congr_mid_loans {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] {γt : LLBC.ThreadId} {S_sym : SymCtx}
    {pre suf m₀ m₁ : List AbsProj}
    (hm₀ : ∀ p ∈ m₀, p.isProjBorrows = Bool.false)
    (hm₁ : ∀ p ∈ m₁, p.isProjBorrows = Bool.false) :
    absProjShrOutputs (GF := GF) γt S_sym (pre ++ m₀ ++ suf) =
      absProjShrOutputs γt S_sym (pre ++ m₁ ++ suf) := by
  induction pre with
  | nil =>
    simp only [List.nil_append]
    have hkill : ∀ ms, (∀ p ∈ ms, p.isProjBorrows = Bool.false) →
        absProjShrOutputs (GF := GF) γt S_sym (ms ++ suf) = absProjShrOutputs γt S_sym suf := by
      intro ms hms
      induction ms with
      | nil => rfl
      | cons q qs ihq =>
        have hq := hms q List.mem_cons_self
        have ih' := ihq fun p hp => hms p (List.mem_cons_of_mem q hp)
        cases q with
        | projLoans _ _ _ | pendingProjLoans _ _ _ | pendingProjBorrows _ _ _ => exact ih'
        | projBorrows _ _ _ => cases hq
    rw [hkill m₀ hm₀, hkill m₁ hm₁]
  | cons p ps ih =>
    simp only [List.append_assoc] at ih ⊢
    cases p <;> simp [absProjShrOutputs, ih]

private theorem absProjShrInputs_congr_mid_borrows {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] {γt : LLBC.ThreadId} {S_sym : SymCtx}
    {pre suf m₀ m₁ : List AbsProj}
    (hm₀ : ∀ p ∈ m₀, p.isProjLoans = Bool.false)
    (hm₁ : ∀ p ∈ m₁, p.isProjLoans = Bool.false) :
    absProjShrInputs (GF := GF) γt S_sym (pre ++ m₀ ++ suf) =
      absProjShrInputs γt S_sym (pre ++ m₁ ++ suf) := by
  induction pre with
  | nil =>
    simp only [List.nil_append]
    have hkill : ∀ ms, (∀ p ∈ ms, p.isProjLoans = Bool.false) →
        absProjShrInputs (GF := GF) γt S_sym (ms ++ suf) = absProjShrInputs γt S_sym suf := by
      intro ms hms
      induction ms with
      | nil => rfl
      | cons q qs ihq =>
        have hq := hms q List.mem_cons_self
        have ih' := ihq fun p hp => hms p (List.mem_cons_of_mem q hp)
        cases q with
        | projBorrows _ _ _ | pendingProjLoans _ _ _ | pendingProjBorrows _ _ _ => exact ih'
        | projLoans _ _ _ => cases hq
    rw [hkill m₀ hm₀, hkill m₁ hm₁]
  | cons p ps ih =>
    simp only [List.append_assoc] at ih ⊢
    cases p <;> simp [absProjShrInputs, ih]

private theorem absProjMutInputs_congr_mid_borrows {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] {γt : LLBC.ThreadId} {S_sym : SymCtx}
    {pre suf m₀ m₁ : List AbsProj}
    (hm₀ : ∀ p ∈ m₀, p.isProjLoans = Bool.false)
    (hm₁ : ∀ p ∈ m₁, p.isProjLoans = Bool.false) :
    ∀ hvs : List DataVal,
      absProjMutInputs (GF := GF) γt S_sym (pre ++ m₀ ++ suf) hvs =
        absProjMutInputs γt S_sym (pre ++ m₁ ++ suf) hvs := by
  induction pre with
  | nil =>
    intro hvs
    simp only [List.nil_append]
    have hkill : ∀ ms, (∀ p ∈ ms, p.isProjLoans = Bool.false) →
        absProjMutInputs (GF := GF) γt S_sym (ms ++ suf) hvs = absProjMutInputs γt S_sym suf hvs := by
      intro ms hms
      induction ms with
      | nil => rfl
      | cons q qs ihq =>
        have hq := hms q List.mem_cons_self
        have ih' := ihq fun p hp => hms p (List.mem_cons_of_mem q hp)
        cases q with
        | projBorrows _ _ _ | pendingProjLoans _ _ _ | pendingProjBorrows _ _ _ => exact ih'
        | projLoans _ _ _ => cases hq
    rw [hkill m₀ hm₀, hkill m₁ hm₁]
  | cons p ps ih =>
    intro hvs
    simp only [List.append_assoc] at ih ⊢
    cases p with
    | projLoans σ τ R =>
      dsimp only [List.cons_append, absProjMutInputs]
      cases giveBackDataTy? R τ with
      | none => exact ih hvs
      | some _ =>
        cases hvs with
        | nil => rfl
        | cons hv hvs' => exact congrArg (iprop(projMutAtom γt S_sym σ τ R hv ∗ ·)) (ih hvs')
    | projBorrows _ _ _ | pendingProjLoans _ _ _ | pendingProjBorrows _ _ _ => exact ih hvs

private theorem absProjMutOutputs_congr_mid_loans {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] {γt : LLBC.ThreadId} {S_sym : SymCtx}
    {pre suf m₀ m₁ : List AbsProj}
    (hm₀ : ∀ p ∈ m₀, p.isProjBorrows = Bool.false)
    (hm₁ : ∀ p ∈ m₁, p.isProjBorrows = Bool.false) :
    ∀ hvs : List DataVal,
      absProjMutOutputs (GF := GF) γt S_sym (pre ++ m₀ ++ suf) hvs =
        absProjMutOutputs γt S_sym (pre ++ m₁ ++ suf) hvs := by
  induction pre with
  | nil =>
    intro hvs
    simp only [List.nil_append]
    have hkill : ∀ ms, (∀ p ∈ ms, p.isProjBorrows = Bool.false) →
        absProjMutOutputs (GF := GF) γt S_sym (ms ++ suf) hvs = absProjMutOutputs γt S_sym suf hvs := by
      intro ms hms
      induction ms with
      | nil => rfl
      | cons q qs ihq =>
        have hq := hms q List.mem_cons_self
        have ih' := ihq fun p hp => hms p (List.mem_cons_of_mem q hp)
        cases q with
        | projLoans _ _ _ | pendingProjLoans _ _ _ | pendingProjBorrows _ _ _ => exact ih'
        | projBorrows _ _ _ => cases hq
    rw [hkill m₀ hm₀, hkill m₁ hm₁]
  | cons p ps ih =>
    intro hvs
    simp only [List.append_assoc] at ih ⊢
    cases p with
    | projBorrows σ τ R =>
      dsimp only [List.cons_append, absProjMutOutputs]
      cases giveBackDataTy? R τ with
      | none => exact ih hvs
      | some _ =>
        cases hvs with
        | nil => rfl
        | cons hv hvs' => exact congrArg (iprop(projMutAtom γt S_sym σ τ R hv ∗ ·)) (ih hvs')
    | projLoans _ _ _ | pendingProjLoans _ _ _ | pendingProjBorrows _ _ _ => exact ih hvs

private theorem slot_inSlots_nodup {B : RegionAbs}
    (hnd_in : B.inSlotData.Nodup) (hnd_pend : B.pendingProjLoansData.Nodup) :
    (B.inSlotData ++ B.pendingProjLoansData).Nodup := by
  refine List.nodup_append.mpr ⟨hnd_in, hnd_pend, fun x hx y hy heq => ?_⟩
  subst heq
  obtain ⟨p, _, hp⟩ := List.mem_filterMap.mp hy
  have hy_p : ∃ ℓ R, x.1 = .pending ℓ R := by
    cases p <;> simp [AbsProj.pendingProjLoansSlotData?] at hp
    obtain ⟨_, _, rfl⟩ := hp; exact ⟨_, _, rfl⟩
  obtain ⟨ℓ, R, hx_p⟩ := hy_p
  rw [RegionAbs.inSlotData, List.mem_append] at hx
  rcases hx with hm | hpl
  · obtain ⟨⟨_, _⟩, _, hlm⟩ := List.mem_map.mp hm
    dsimp only at hlm; rw [← hlm] at hx_p; cases hx_p
  · obtain ⟨_, _, _, _, _, _, rfl⟩ := projLoansData_mem_proj hpl; cases hx_p

private theorem slot_outSlots_nodup {B : RegionAbs}
    (hnd_out : B.outSlotData.Nodup) (hnd_pend : B.pendingProjBorrowsData.Nodup) :
    (B.outSlotData ++ B.pendingProjBorrowsData).Nodup := by
  refine List.nodup_append.mpr ⟨hnd_out, hnd_pend, fun x hx y hy heq => ?_⟩
  subst heq
  obtain ⟨p, _, hp⟩ := List.mem_filterMap.mp hy
  have hy_p : ∃ ℓ R, x.1 = .pending ℓ R := by
    cases p <;> simp [AbsProj.pendingProjBorrowsSlotData?] at hp
    obtain ⟨_, _, rfl⟩ := hp; exact ⟨_, _, rfl⟩
  obtain ⟨ℓ, R, hx_p⟩ := hy_p
  rw [RegionAbs.outSlotData, List.mem_append] at hx
  rcases hx with hm | hpb
  · obtain ⟨⟨_, _⟩, _, hlm⟩ := List.mem_map.mp hm
    dsimp only at hlm; rw [← hlm] at hx_p; cases hx_p
  · obtain ⟨_, _, _, _, _, _, rfl⟩ := projBorrowsData_mem_proj hpb; cases hx_p

private theorem nodup_zip_take {α β : Type _} (xs : List α) (ys : List β) (h : xs.length ≤ ys.length) :
    xs.zip ys = xs.zip (ys.take xs.length) := by
  induction xs generalizing ys with
  | nil => rfl
  | cons x xs ih =>
    cases ys with
    | nil => simp at h
    | cons y ys =>
      simp only [List.length_cons, List.take, List.zip_cons_cons, List.cons.injEq, true_and]
      exact ih ys (by simp at h; omega)

private theorem nodup_five_blocks_lookup {a b c d e : List (SlotKey × DataTy)}
    {va vb vc vd ve : List DataVal} {tail : List ((SlotKey × DataTy) × DataVal)}
    (hnd : (a ++ b ++ c ++ d ++ e).Nodup)
    (ha : va.length = a.length) (hb : vb.length = b.length)
    (hc : vc.length = c.length) (hd : vd.length = d.length) (he : ve.length = e.length)
    {extra : List ((SlotKey × DataTy) × DataVal)}
    (hdisj : ∀ x ∈ a ++ b ++ d ++ e, ∀ q ∈ extra, q.1 ≠ x) :
    let tbl := extra ++ (a ++ b ++ c ++ d ++ e).zip (va ++ vb ++ vc ++ vd ++ ve) ++ tail
    a.map (lookupSlotDataVal tbl) = va ∧
    b.map (lookupSlotDataVal tbl) = vb ∧
    d.map (lookupSlotDataVal tbl) = vd ∧
    e.map (lookupSlotDataVal tbl) = ve := by
  intro tbl
  have hzip : (a ++ b ++ c ++ d ++ e).zip (va ++ vb ++ vc ++ vd ++ ve) =
      a.zip va ++ b.zip vb ++ c.zip vc ++ d.zip vd ++ e.zip ve := by
    simp only [List.append_assoc]
    rw [List.zip_append ha.symm, List.zip_append hb.symm, List.zip_append hc.symm, List.zip_append hd.symm]
  have hdisj_self : ∀ (xs₁ xs₂ : List (SlotKey × DataTy)) (vs₁ : List DataVal),
      vs₁.length = xs₁.length →
      (∀ x ∈ xs₁, ∀ y ∈ xs₂, x ≠ y) →
      ∀ y ∈ xs₂, ∀ q ∈ xs₁.zip vs₁, q.1 ≠ y := by
    intro xs₁ xs₂ vs₁ _ hxy y hy q hq heq
    have hq1 := (List.of_mem_zip hq).1
    exact hxy q.1 hq1 y hy heq
  have hnd_a : a.Nodup := (List.nodup_append.mp (List.nodup_append.mp (List.nodup_append.mp (List.nodup_append.mp hnd).1).1).1).1
  have hnd_b : b.Nodup := (List.nodup_append.mp (List.nodup_append.mp (List.nodup_append.mp (List.nodup_append.mp hnd).1).1).1).2.1
  have hnd_d : d.Nodup := (List.nodup_append.mp (List.nodup_append.mp hnd).1).2.1
  have hnd_e : e.Nodup := (List.nodup_append.mp hnd).2.1
  have htbl_eq : tbl = extra ++ a.zip va ++ b.zip vb ++ c.zip vc ++ d.zip vd ++ e.zip ve ++ tail := by
    dsimp only [tbl]; rw [hzip]; simp only [List.append_assoc]
  refine ⟨?_, ?_, ?_, ?_⟩
  · have h_ex : ∀ x ∈ a, ∀ q ∈ extra, q.1 ≠ x := fun x hx =>
      hdisj x (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ hx)))
    rw [htbl_eq]
    have h_eq : a.map (lookupSlotDataVal (extra ++ a.zip va ++ b.zip vb ++ c.zip vc ++ d.zip vd ++ e.zip ve ++ tail)) =
        a.map (lookupSlotDataVal (extra ++ a.zip va ++ (b.zip vb ++ c.zip vc ++ d.zip vd ++ e.zip ve ++ tail))) := by
      simp only [List.append_assoc]
    rw [h_eq]
    exact map_lookupSlotDataVal_pfx_zip_append extra a va _ h_ex hnd_a ha
  · have h_ex : ∀ x ∈ b, ∀ q ∈ extra, q.1 ≠ x := fun x hx =>
      hdisj x (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ hx)))
    have h_ab : ∀ x ∈ a, ∀ y ∈ b, x ≠ y := (List.nodup_append.mp (List.nodup_append.mp (List.nodup_append.mp (List.nodup_append.mp hnd).1).1).1).2.2
    rw [htbl_eq]
    have h_eq : b.map (lookupSlotDataVal (extra ++ a.zip va ++ b.zip vb ++ c.zip vc ++ d.zip vd ++ e.zip ve ++ tail)) =
        b.map (lookupSlotDataVal ((extra ++ a.zip va) ++ b.zip vb ++ (c.zip vc ++ d.zip vd ++ e.zip ve ++ tail))) := by
      simp only [List.append_assoc]
    rw [h_eq]
    refine map_lookupSlotDataVal_pfx_zip_append (extra ++ a.zip va) b vb _ ?_ hnd_b hb
    intro x hx q hq
    rcases List.mem_append.mp hq with hq1 | hq2
    · exact h_ex x hx q hq1
    · exact hdisj_self a b va ha h_ab x hx q hq2
  · have h_ex : ∀ x ∈ d, ∀ q ∈ extra, q.1 ≠ x := fun x hx =>
      hdisj x (List.mem_append_left _ (List.mem_append_right _ hx))
    have h_abc_d : ∀ x ∈ a ++ b ++ c, ∀ y ∈ d, x ≠ y := (List.nodup_append.mp (List.nodup_append.mp hnd).1).2.2
    rw [htbl_eq]
    have h_eq : d.map (lookupSlotDataVal (extra ++ a.zip va ++ b.zip vb ++ c.zip vc ++ d.zip vd ++ e.zip ve ++ tail)) =
        d.map (lookupSlotDataVal ((extra ++ (a.zip va ++ b.zip vb ++ c.zip vc)) ++ d.zip vd ++ (e.zip ve ++ tail))) := by
      simp only [List.append_assoc]
    rw [h_eq]
    refine map_lookupSlotDataVal_pfx_zip_append (extra ++ (a.zip va ++ b.zip vb ++ c.zip vc)) d vd _ ?_ hnd_d hd
    intro x hx q hq
    rcases List.mem_append.mp hq with hq1 | hq2
    · exact h_ex x hx q hq1
    · have hlen_abc : (va ++ vb ++ vc).length = (a ++ b ++ c).length := by
        simp only [List.length_append, ha, hb, hc]
      have hzip_abc : (a ++ b ++ c).zip (va ++ vb ++ vc) = a.zip va ++ b.zip vb ++ c.zip vc := by
        rw [List.zip_append (by simp [ha, hb]), List.zip_append ha.symm]
      rw [← hzip_abc] at hq2
      exact hdisj_self (a ++ b ++ c) d (va ++ vb ++ vc) hlen_abc h_abc_d x hx q hq2
  · have h_ex : ∀ x ∈ e, ∀ q ∈ extra, q.1 ≠ x := fun x hx =>
      hdisj x (List.mem_append_right _ hx)
    have h_abcd_e : ∀ x ∈ a ++ b ++ c ++ d, ∀ y ∈ e, x ≠ y := (List.nodup_append.mp hnd).2.2
    rw [htbl_eq]
    have h_eq : e.map (lookupSlotDataVal (extra ++ a.zip va ++ b.zip vb ++ c.zip vc ++ d.zip vd ++ e.zip ve ++ tail)) =
        e.map (lookupSlotDataVal ((extra ++ (a.zip va ++ b.zip vb ++ c.zip vc ++ d.zip vd)) ++ e.zip ve ++ tail)) := by
      simp only [List.append_assoc]
    rw [h_eq]
    refine map_lookupSlotDataVal_pfx_zip_append (extra ++ (a.zip va ++ b.zip vb ++ c.zip vc ++ d.zip vd)) e ve _ ?_ hnd_e he
    intro x hx q hq
    rcases List.mem_append.mp hq with hq1 | hq2
    · exact h_ex x hx q hq1
    · have hlen_abcd : (va ++ vb ++ vc ++ vd).length = (a ++ b ++ c ++ d).length := by
        simp only [List.length_append, ha, hb, hc, hd]
      have hzip_abcd : (a ++ b ++ c ++ d).zip (va ++ vb ++ vc ++ vd) =
          a.zip va ++ b.zip vb ++ c.zip vc ++ d.zip vd := by
        rw [List.zip_append (by simp [ha, hb, hc]), List.zip_append (by simp [ha, hb]), List.zip_append ha.symm]
      rw [← hzip_abcd] at hq2
      exact hdisj_self (a ++ b ++ c ++ d) e (va ++ vb ++ vc ++ vd) hlen_abcd h_abcd_e x hx q hq2

private theorem splitProjLoans_table_lookups
    {A : RegionAbs} {σ : SymId} {τ τ₁ τ₂ : Ty} {Rs R₁ R₂ : List RegionVar} {pre suf : List AbsProj}
    {childTys : AbsId → AbsId → List DataTy}
    (hprojs : A.projs = pre ++ [.projLoans σ τ Rs] ++ suf)
    (hnd_in_A : A.inSlotData.Nodup)
    (hnd_in_A' : ({ A with projs := pre ++ [.projLoans σ τ₁ R₁, .projLoans σ τ₂ R₂] ++ suf } : RegionAbs).inSlotData.Nodup)
    (hnd_pendIn : A.pendingProjLoansData.Nodup)
    {allIns : List DataVal}
    (hlen : allIns.length = (({ A with projs := pre ++ [.projLoans σ τ₁ R₁, .projLoans σ τ₂ R₂] ++ suf } : RegionAbs).allInSlotData childTys).length) :
    let A' : RegionAbs := { A with projs := pre ++ [.projLoans σ τ₁ R₁, .projLoans σ τ₂ R₂] ++ suf }
    let inSlots := A.inSlotData ++ A.pendingProjLoansData
    let inSlots' := A'.inSlotData ++ A'.pendingProjLoansData
    let inTable' := inSlots'.zip allIns
    let preP := pre.filterMap AbsProj.projLoansSlotData?
    let midP' := [AbsProj.projLoans σ τ₁ R₁, AbsProj.projLoans σ τ₂ R₂].filterMap AbsProj.projLoansSlotData?
    let inProj' := (allIns.drop A'.numLoansMut).take A'.projLoansData.length
    let hvs_mid := (inProj'.drop preP.length).take midP'.length
    (match giveBackDataTy? R₁ τ₁ with
      | some dty₁ => lookupSlotDataVal inTable' (.symProj σ R₁, dty₁)
      | none => .lit .unit) =
      (match giveBackDataTy? R₁ τ₁ with
        | some _ => hvs_mid.headD (.lit .unit)
        | none => .lit .unit) ∧
    (match giveBackDataTy? R₂ τ₂ with
      | some dty₂ => lookupSlotDataVal inTable' (.symProj σ R₂, dty₂)
      | none => .lit .unit) =
      (match giveBackDataTy? R₁ τ₁, giveBackDataTy? R₂ τ₂ with
        | some _, some _ => (hvs_mid.drop 1).headD (.lit .unit)
        | none, some _ => hvs_mid.headD (.lit .unit)
        | _, none => .lit .unit) ∧
    (∀ (extraIn : List ((SlotKey × DataTy) × DataVal)) (midD : List DataVal),
      (match giveBackDataTy? Rs τ with
        | none => extraIn = [] ∧ midD = []
        | some dty => ∃ d, extraIn = [((SlotKey.symProj σ Rs, dty), d)] ∧ midD = [d]) →
      let argsForA := inSlots.map (lookupSlotDataVal (extraIn ++ inTable')) ++ allIns.drop inSlots'.length
      argsForA.length = (A.allInSlotData childTys).length ∧
      argsForA.take A.numLoansMut = allIns.take A'.numLoansMut ∧
      (argsForA.drop A.numLoansMut).take A.projLoansData.length =
        inProj'.take preP.length ++ midD ++ inProj'.drop (preP.length + midP'.length) ∧
      (argsForA.drop A.numInSlots).take A.pendingProjLoansData.length =
        (allIns.drop A'.numInSlots).take A'.pendingProjLoansData.length ∧
      argsForA.drop (A.numInSlots + A.pendingProjLoansData.length) =
        allIns.drop (A'.numInSlots + A'.pendingProjLoansData.length) ∧
      (∀ pfx pid cid i dty,
        lookupSlotDataVal (pfx ++ (A'.allInSlotData childTys).zip allIns) (.childOut pid cid i, dty) =
          lookupSlotDataVal (pfx ++ (A.allInSlotData childTys).zip argsForA) (.childOut pid cid i, dty))) := by
  intro A' inSlots inSlots' inTable' preP midP' inProj' hvs_mid
  change allIns.length = (A'.allInSlotData childTys).length at hlen
  have hnumLoans_A : A.numLoansMut = A.numLoansMutI := by
    simp [RegionAbs.numLoansMut, RegionAbs.numLoansMutI, RegionAbs.loansMutI, List.length_flatMap]
  have hnumLoans_A' : A'.numLoansMut = A.numLoansMut := rfl
  have hl_len : A.numLoansMut = (A.loansMutData.map (fun (ℓ, τ) => (SlotKey.loan ℓ, τ))).length := by
    rw [List.length_map, RegionAbs.loansMutData_length, hnumLoans_A]
  have hin_A : A.numInSlots = A.inSlotData.length := by
    rw [RegionAbs.numInSlots_eq, RegionAbs.inSlotData_length, hnumLoans_A]; rfl
  have hin_A' : A'.numInSlots = A'.inSlotData.length := by
    rw [RegionAbs.numInSlots_eq, RegionAbs.inSlotData_length, hnumLoans_A', hnumLoans_A]; rfl
  have hpend_eq : A'.pendingProjLoansData = A.pendingProjLoansData := by
    dsimp only [RegionAbs.pendingProjLoansData, A']; rw [hprojs]
    simp only [List.filterMap_append, List.filterMap_cons, List.filterMap_nil,
      AbsProj.pendingProjLoansSlotData?]
  have hnd_slots' : inSlots'.Nodup :=
    slot_inSlots_nodup hnd_in_A' (hpend_eq ▸ hnd_pendIn)
  have hlen_slots' : inSlots'.length ≤ allIns.length := by
    dsimp only [inSlots']
    rw [hlen, RegionAbs.allInSlotData]
    simp only [List.length_append]
    omega
  let inDir := allIns.take inSlots'.length
  let inTail := allIns.drop inSlots'.length
  have hlen_inDir : inDir.length = inSlots'.length := List.length_take_of_le hlen_slots'
  let loans := A.loansMutData.map (fun (ℓ, τ) => (SlotKey.loan ℓ, τ))
  let sufP := suf.filterMap AbsProj.projLoansSlotData?
  let midP := [AbsProj.projLoans σ τ Rs].filterMap AbsProj.projLoansSlotData?
  let pend := A.pendingProjLoansData
  have hA_proj_eq : A.projLoansData = preP ++ midP ++ sufP := by
    dsimp only [RegionAbs.projLoansData, preP, midP, sufP]; rw [hprojs]
    simp only [List.filterMap_append]
  have hA'_proj_eq : A'.projLoansData = preP ++ midP' ++ sufP := by
    dsimp only [RegionAbs.projLoansData, A', preP, midP', sufP]
    simp only [List.filterMap_append]
  have hinSlots_eq : inSlots = loans ++ preP ++ midP ++ sufP ++ pend := by
    dsimp only [inSlots, RegionAbs.inSlotData, loans, pend]
    rw [hA_proj_eq]; simp only [List.append_assoc]
  have hloans_eq : A'.loansMutData = A.loansMutData := rfl
  have hinSlots'_eq : inSlots' = loans ++ preP ++ midP' ++ sufP ++ pend := by
    dsimp only [inSlots', RegionAbs.inSlotData, loans, pend]
    rw [hloans_eq, hpend_eq, hA'_proj_eq]; simp only [List.append_assoc]
  have h_in_A'_len : A'.inSlotData.length = A'.numLoansMut + A'.projLoansData.length := by
    rw [RegionAbs.inSlotData, List.length_append, hloans_eq, ← hl_len, hnumLoans_A']
  have h_inA'_le : A'.inSlotData.length ≤ allIns.length := by
    have : A'.inSlotData.length ≤ inSlots'.length := by simp only [inSlots', List.length_append]; omega
    omega
  let vLoans := allIns.take A.numLoansMut
  let vPre := inProj'.take preP.length
  let vSuf := inProj'.drop (preP.length + midP'.length)
  let vPend := (allIns.drop A'.numInSlots).take A'.pendingProjLoansData.length
  have h_le_loans : A.numLoansMut ≤ allIns.length := by
    rw [← hnumLoans_A']; omega
  have hvL_len : vLoans.length = loans.length := by
    dsimp only [vLoans]; rw [List.length_take_of_le h_le_loans, hl_len]
  have h_inProj'_len : inProj'.length = A'.projLoansData.length := by
    dsimp only [inProj']; rw [List.length_take_of_le (by rw [List.length_drop]; omega)]
  have hproj'_le : preP.length + midP'.length ≤ inProj'.length := by
    rw [h_inProj'_len, hA'_proj_eq, List.length_append, List.length_append]; omega
  have hvPre_len : vPre.length = preP.length := List.length_take_of_le (by omega)
  have hvmid_len : hvs_mid.length = midP'.length := by
    dsimp only [hvs_mid]; rw [List.length_take_of_le (by rw [List.length_drop]; omega)]
  have hvSuf_len : vSuf.length = sufP.length := by
    dsimp only [vSuf]; rw [List.length_drop, h_inProj'_len, hA'_proj_eq, List.length_append, List.length_append]; omega
  have hvPend_len : vPend.length = pend.length := by
    have h1 : A'.numInSlots + A'.pendingProjLoansData.length ≤ allIns.length := by
      rw [hin_A']
      dsimp only [inSlots'] at hlen_slots'
      rw [List.length_append] at hlen_slots'
      exact hlen_slots'
    dsimp only [vPend, pend]; rw [List.length_take_of_le (by rw [List.length_drop]; omega), hpend_eq]
  have hinDir_eq : inDir = vLoans ++ vPre ++ hvs_mid ++ vSuf ++ vPend := by
    have h_inProj_eq : inProj' = vPre ++ hvs_mid ++ vSuf := by
      have hs1 : inProj' = vPre ++ inProj'.drop preP.length := (List.take_append_drop _ _).symm
      have hs2 : inProj'.drop preP.length = hvs_mid ++ vSuf :=
        (List.take_append_drop midP'.length (inProj'.drop preP.length)).symm.trans
          (by simp [hvs_mid, vSuf, List.drop_drop])
      rw [hs1, hs2, ← List.append_assoc]
    have h_inA'_eq : allIns.take A'.inSlotData.length = vLoans ++ inProj' := by
      have hs1 : allIns.take A'.inSlotData.length =
          (allIns.take A'.inSlotData.length).take A'.numLoansMut ++
          (allIns.take A'.inSlotData.length).drop A'.numLoansMut :=
        (List.take_append_drop _ _).symm
      rw [List.take_take, Nat.min_eq_left (by rw [h_in_A'_len]; exact Nat.le_add_right _ _), hnumLoans_A'] at hs1
      have hs2 : (allIns.take A'.inSlotData.length).drop A'.numLoansMut = inProj' := by
        rw [List.drop_take]
        have hsub : A'.inSlotData.length - A'.numLoansMut = A'.projLoansData.length := by
          rw [h_in_A'_len]; omega
        rw [hsub]
      rw [hs1, ← hnumLoans_A', hs2]; rfl
    have hs_dir : inDir = allIns.take A'.inSlotData.length ++ vPend := by
      dsimp only [inDir]
      have hmin : A'.inSlotData.length ≤ inSlots'.length := by simp only [inSlots', List.length_append]; omega
      calc allIns.take inSlots'.length
          = (allIns.take inSlots'.length).take A'.inSlotData.length ++ (allIns.take inSlots'.length).drop A'.inSlotData.length :=
            (List.take_append_drop _ _).symm
        _ = allIns.take A'.inSlotData.length ++ vPend := by
            dsimp only [vPend]
            rw [List.take_take, Nat.min_eq_left hmin, List.drop_take, hin_A']
            have hsub : inSlots'.length - A'.inSlotData.length = A'.pendingProjLoansData.length := by
              simp only [inSlots', List.length_append]; omega
            rw [hsub]
    rw [hs_dir, h_inA'_eq, h_inProj_eq]; simp only [List.append_assoc]
  have htbl_eq : inTable' = (loans ++ preP ++ midP' ++ sufP ++ pend).zip (vLoans ++ vPre ++ hvs_mid ++ vSuf ++ vPend) := by
    dsimp only [inTable']
    rw [nodup_zip_take inSlots' allIns hlen_slots', ← hinSlots'_eq, ← hinDir_eq]
  have hnd_five : (loans ++ preP ++ midP' ++ sufP ++ pend).Nodup := hinSlots'_eq ▸ hnd_slots'
  have hzip_five : inTable' = loans.zip vLoans ++ preP.zip vPre ++ midP'.zip hvs_mid ++ sufP.zip vSuf ++ pend.zip vPend := by
    rw [htbl_eq]
    simp only [List.append_assoc]
    rw [List.zip_append hvL_len.symm, List.zip_append hvPre_len.symm,
      List.zip_append hvmid_len.symm, List.zip_append hvSuf_len.symm]
  have hlen_zip_five : (loans ++ preP ++ midP' ++ sufP ++ pend).length =
      (vLoans ++ vPre ++ hvs_mid ++ vSuf ++ vPend).length := by
    simp only [List.length_append, hvL_len, hvPre_len, hvmid_len, hvSuf_len, hvPend_len]
  have hmap_fst : (inTable'.map Prod.fst).Nodup := by
    rw [htbl_eq, List.map_fst_zip (Nat.le_of_eq hlen_zip_five)]
    exact hnd_five
  refine ⟨?_, ?_, ?_⟩
  · cases h1 : giveBackDataTy? R₁ τ₁ with
    | none => rfl
    | some dty₁ =>
      have hmid_def : midP' = (.symProj σ R₁, dty₁) ::
          [AbsProj.projLoans σ τ₂ R₂].filterMap AbsProj.projLoansSlotData? := by
        dsimp only [midP', List.filterMap_cons, AbsProj.projLoansSlotData?]
        rw [h1]; rfl
      have hvm_pos : 0 < hvs_mid.length := by rw [hvmid_len, hmid_def]; simp
      have hvm_ne : hvs_mid ≠ [] := List.ne_nil_of_length_pos hvm_pos
      obtain ⟨v, vs, hv_eq⟩ := List.exists_cons_of_ne_nil hvm_ne
      have hhd : hvs_mid.headD (.lit .unit) = v := by rw [hv_eq]; rfl
      have hmem : ((SlotKey.symProj σ R₁, dty₁), hvs_mid.headD (.lit .unit)) ∈ inTable' := by
        rw [hzip_five, hmid_def, hhd, hv_eq, List.zip_cons_cons]
        simp only [List.mem_append, List.mem_cons]
        exact .inl (.inl (.inr (.inl trivial)))
      exact lookupSlotDataVal_of_mem_nodup hmap_fst hmem
  · cases h1 : giveBackDataTy? R₁ τ₁ <;> cases h2 : giveBackDataTy? R₂ τ₂
    · rfl
    · rename_i dty₂
      have hm_eq : midP' = [(.symProj σ R₂, dty₂)] := by
        dsimp only [midP', List.filterMap_cons, List.filterMap_nil, AbsProj.projLoansSlotData?]
        rw [h1, h2]; rfl
      have hvm1 : hvs_mid.length = 1 := by rw [hvmid_len, hm_eq]; rfl
      obtain ⟨v, hv_eq⟩ := List.length_eq_one_iff.mp hvm1
      have hmem : ((SlotKey.symProj σ R₂, dty₂), v) ∈ inTable' := by
        rw [hzip_five, hm_eq, hv_eq]
        simp only [List.zip_cons_cons, List.mem_append, List.mem_cons]
        exact .inl (.inl (.inr (.inl trivial)))
      rw [hv_eq]
      exact lookupSlotDataVal_of_mem_nodup hmap_fst hmem
    · rfl
    · rename_i dty₁ dty₂
      have hm_eq : midP' = [(.symProj σ R₁, dty₁), (.symProj σ R₂, dty₂)] := by
        dsimp only [midP', List.filterMap_cons, List.filterMap_nil, AbsProj.projLoansSlotData?]
        rw [h1, h2]; rfl
      have hvm2 : hvs_mid.length = 2 := by rw [hvmid_len, hm_eq]; rfl
      have hmid_pair : ∃ v₁ v₂, hvs_mid = [v₁, v₂] := by
        rcases hvs_mid with _ | ⟨v₁, _ | ⟨v₂, _ | _⟩⟩ <;> simp at hvm2
        exact ⟨v₁, v₂, rfl⟩
      obtain ⟨v₁, v₂, hv_eq⟩ := hmid_pair
      have hmem : ((SlotKey.symProj σ R₂, dty₂), v₂) ∈ inTable' := by
        rw [hzip_five, hm_eq, hv_eq]
        simp only [List.zip_cons_cons, List.mem_append, List.mem_cons]
        exact .inl (.inl (.inr (.inr (.inl trivial))))
      rw [hv_eq]
      exact lookupSlotDataVal_of_mem_nodup hmap_fst hmem
  · intro extraIn midD hextra argsForA
    have hnd_in_parts := List.nodup_append.mp hnd_in_A
    have hnd_proj_A : A.projLoansData.Nodup := hnd_in_parts.2.1
    rw [hA_proj_eq] at hnd_proj_A
    have h_mid_disj : ∀ x ∈ loans ++ preP ++ sufP ++ pend, ∀ q ∈ extraIn, q.1 ≠ x := by
      intro x hx q hq heq
      cases hrs : giveBackDataTy? Rs τ with
      | none => rw [hrs] at hextra; rw [hextra.1] at hq; cases hq
      | some dty =>
        rw [hrs] at hextra
        obtain ⟨d, hex_eq, _⟩ := hextra
        rw [hex_eq, List.mem_singleton] at hq; subst hq
        dsimp only at heq
        have hmid_mem : (SlotKey.symProj σ Rs, dty) ∈ midP := by
          simp [midP, AbsProj.projLoansSlotData?, hrs]
        simp only [List.mem_append] at hx
        rcases hx with ((hx_l | hx_pre) | hx_suf) | hx_pend
        · obtain ⟨⟨ℓ, _⟩, _, hlm⟩ := List.mem_map.mp hx_l; dsimp only at hlm; rw [← hlm] at heq; cases heq
        · have h1 := (List.nodup_append.mp (List.nodup_append.mp hnd_proj_A).1).2.2
          exact h1 x hx_pre _ hmid_mem heq.symm
        · have h2 := (List.nodup_append.mp hnd_proj_A).2.2
          exact h2 _ (List.mem_append_right _ hmid_mem) x hx_suf heq
        · obtain ⟨p, _, hp⟩ := List.mem_filterMap.mp hx_pend
          cases p <;> simp [AbsProj.pendingProjLoansSlotData?] at hp
          obtain ⟨_, _, hp2⟩ := hp; rw [← heq] at hp2; cases hp2
    have hfour := nodup_five_blocks_lookup (tail := []) hnd_five hvL_len hvPre_len hvmid_len hvSuf_len hvPend_len h_mid_disj
    have htbl_simp : (extraIn ++ (loans ++ preP ++ midP' ++ sufP ++ pend).zip (vLoans ++ vPre ++ hvs_mid ++ vSuf ++ vPend) ++ []) =
        extraIn ++ inTable' := by
      rw [← htbl_eq, List.append_nil]
    rw [htbl_simp] at hfour
    have hmid_map : midP.map (lookupSlotDataVal (extraIn ++ inTable')) = midD := by
      cases hrs : giveBackDataTy? Rs τ with
      | none =>
        rw [hrs] at hextra
        simp [midP, AbsProj.projLoansSlotData?, hrs, hextra.2]
      | some dty =>
        rw [hrs] at hextra
        obtain ⟨d, hex_eq, hmd_eq⟩ := hextra
        simp only [midP, List.filterMap_cons, List.filterMap_nil, AbsProj.projLoansSlotData?,
          hrs, Option.map_some, List.map_cons, List.map_nil, hex_eq, hmd_eq, List.cons_append,
          List.nil_append]
        dsimp only [lookupSlotDataVal, List.findSome?_cons]; simp
    have hmap_all : inSlots.map (lookupSlotDataVal (extraIn ++ inTable')) =
        vLoans ++ vPre ++ midD ++ vSuf ++ vPend := by
      rw [hinSlots_eq]
      simp only [List.map_append, hfour.1, hfour.2.1, hmid_map, hfour.2.2.1, hfour.2.2.2]
    have hmidD_len : midD.length = midP.length := by
      cases hrs : giveBackDataTy? Rs τ <;> rw [hrs] at hextra
      · simp [midP, AbsProj.projLoansSlotData?, hrs, hextra.2]
      · obtain ⟨d, _, hmd_eq⟩ := hextra; simp [midP, AbsProj.projLoansSlotData?, hrs, hmd_eq]
    have hinSlots_len : (inSlots.map (lookupSlotDataVal (extraIn ++ inTable'))).length = inSlots.length := List.length_map ..
    have hA_in_len : A.inSlotData.length = vLoans.length + (vPre.length + midD.length + vSuf.length) := by
      rw [RegionAbs.inSlotData, List.length_append, hA_proj_eq, List.length_append, List.length_append,
        hvL_len, hvPre_len, hmidD_len, hvSuf_len]
    have h_ch_eq : A'.childOutSlotData childTys = A.childOutSlotData childTys := rfl
    have h_in_all_eq : (A.allInSlotData childTys).length = inSlots.length + (allIns.drop inSlots'.length).length := by
      have h1 : (allIns.drop inSlots'.length).length = (A'.childOutSlotData childTys).length := by
        rw [List.length_drop, hlen, RegionAbs.allInSlotData, List.length_append]
        change (inSlots'.length + (A'.childOutSlotData childTys).length) - inSlots'.length = _
        omega
      rw [RegionAbs.allInSlotData, List.length_append, h1, h_ch_eq]
    have hlen_res : argsForA.length = (A.allInSlotData childTys).length := by
      dsimp only [argsForA]; rw [List.length_append, hinSlots_len, h_in_all_eq]
    have hargs_eq : argsForA = vLoans ++ (vPre ++ midD ++ vSuf) ++ vPend ++ allIns.drop inSlots'.length := by
      dsimp only [argsForA]; rw [hmap_all]; simp only [List.append_assoc]
    have htake_mut : argsForA.take A.numLoansMut = allIns.take A'.numLoansMut := by
      rw [hargs_eq, show A.numLoansMut = vLoans.length from by simp [vLoans, List.length_take_of_le h_le_loans],
        List.append_assoc, List.append_assoc, List.take_left, hnumLoans_A']
    have hdrop_proj : (argsForA.drop A.numLoansMut).take A.projLoansData.length =
        inProj'.take preP.length ++ midD ++ inProj'.drop (preP.length + midP'.length) := by
      have hproj_len : A.projLoansData.length = (vPre ++ midD ++ vSuf).length := by
        rw [hA_proj_eq, List.length_append, List.length_append, List.length_append, List.length_append,
          hvPre_len, hmidD_len, hvSuf_len]
      rw [hargs_eq, show A.numLoansMut = vLoans.length from by simp [vLoans, List.length_take_of_le h_le_loans],
        List.append_assoc _ vPend, List.append_assoc, List.drop_left, hproj_len, List.take_left]
    have hdrop_pend : (argsForA.drop A.numInSlots).take A.pendingProjLoansData.length =
        (allIns.drop A'.numInSlots).take A'.pendingProjLoansData.length := by
      have hn_eq : A.numInSlots = (vLoans ++ (vPre ++ midD ++ vSuf)).length := by
        rw [hin_A, hA_in_len, List.length_append, List.length_append, List.length_append]
      have hp_eq : A.pendingProjLoansData.length = vPend.length := hvPend_len.symm
      rw [hargs_eq, hn_eq, List.append_assoc _ vPend, List.drop_left, hp_eq, List.take_left]
    have hdrop_tail : argsForA.drop (A.numInSlots + A.pendingProjLoansData.length) =
        allIns.drop (A'.numInSlots + A'.pendingProjLoansData.length) := by
      have h1 : A.numInSlots + A.pendingProjLoansData.length =
          (vLoans ++ (vPre ++ midD ++ vSuf) ++ vPend).length := by
        rw [hin_A, hA_in_len, ← hvPend_len]
        simp only [List.length_append, Nat.add_assoc]
      have h2 : A'.numInSlots + A'.pendingProjLoansData.length = inSlots'.length := by
        rw [hin_A']; exact (List.length_append ..).symm
      rw [hargs_eq, h1, List.drop_left, h2]
    refine ⟨hlen_res, htake_mut, hdrop_proj, hdrop_pend, hdrop_tail, fun pfx pid cid i dty => ?_⟩
    have hzipA' : (A'.allInSlotData childTys).zip allIns =
        inSlots'.zip inDir ++ (A'.childOutSlotData childTys).zip inTail := by
      have hall_eq : allIns = inDir ++ inTail := (List.take_append_drop _ _).symm
      rw [RegionAbs.allInSlotData]
      conv => lhs; arg 2; rw [hall_eq]
      exact List.zip_append hlen_inDir.symm
    have hzipA : (A.allInSlotData childTys).zip argsForA =
        inSlots.zip (inSlots.map (lookupSlotDataVal (extraIn ++ inTable'))) ++
        (A.childOutSlotData childTys).zip inTail := by
      rw [RegionAbs.allInSlotData]
      dsimp only [inSlots, argsForA]
      exact List.zip_append hinSlots_len.symm
    have hno_ch : ∀ (xs : List (SlotKey × DataTy)) (vs : List DataVal),
        (∀ x ∈ xs, ∀ pid' cid' i', x.1 ≠ .childOut pid' cid' i') →
        ∀ y ∈ xs.zip vs, ∀ pid' cid' i', y.1.1 ≠ .childOut pid' cid' i' := by
      intro xs vs hxs y hy pid' cid' i'
      exact hxs y.1 (List.of_mem_zip hy).1 pid' cid' i'
    have hno_in : ∀ (B : RegionAbs) x, x ∈ B.inSlotData ++ B.pendingProjLoansData →
        ∀ pid' cid' i', x.1 ≠ .childOut pid' cid' i' := by
      intro B x hx pid' cid' i' heq
      rw [List.mem_append, RegionAbs.inSlotData, List.mem_append] at hx
      rcases hx with (hm | hpl) | hpp
      · obtain ⟨⟨_, _⟩, _, hlm⟩ := List.mem_map.mp hm; dsimp only at hlm; rw [← hlm] at heq; cases heq
      · obtain ⟨_, _, _, _, _, _, rfl⟩ := projLoansData_mem_proj hpl; cases heq
      · obtain ⟨p, _, hp⟩ := List.mem_filterMap.mp hpp
        cases p <;> simp [AbsProj.pendingProjLoansSlotData?] at hp
        obtain ⟨_, _, hp2⟩ := hp; rw [← hp2] at heq; cases heq
    rw [hzipA', hzipA, h_ch_eq, ← List.append_assoc pfx, ← List.append_assoc pfx]
    exact lookupSlotDataVal_inSlotData_childOut _ _
      (hno_ch _ _ (hno_in A')) (hno_ch _ _ (hno_in A)) pfx _ pid cid i dty

private theorem splitProjBorrows_table_lookups
    {A : RegionAbs} {σ : SymId} {τ τ₁ τ₂ : Ty} {Rs R₁ R₂ : List RegionVar} {pre suf : List AbsProj}
    (hprojs : A.projs = pre ++ [.projBorrows σ τ Rs] ++ suf)
    (hsplit : isProjMaskSplit τ Rs τ₁ R₁ τ₂ R₂ = Bool.true)
    (hnd_out_A : A.outSlotData.Nodup)
    (hnd_out_A' : ({ A with projs := pre ++ [.projBorrows σ τ₁ R₁, .projBorrows σ τ₂ R₂] ++ suf } : RegionAbs).outSlotData.Nodup)
    (hnd_pendOut : A.pendingProjBorrowsData.Nodup)
    (hneR : R₁ ≠ R₂)
    (hlocalFresh : ∀ p ∈ pre ++ suf, p.isProjBorrows = Bool.true → p.symId = σ → p.regions ≠ R₁ ∧ p.regions ≠ R₂)
    {allOuts : List DataVal} {tailLen : Nat}
    (hlen : allOuts.length = A.allOutSlotData.length + tailLen) :
    let A' : RegionAbs := { A with projs := pre ++ [.projBorrows σ τ₁ R₁, .projBorrows σ τ₂ R₂] ++ suf }
    let outSlots := A.outSlotData ++ A.pendingProjBorrowsData
    let outSlots' := A'.outSlotData ++ A'.pendingProjBorrowsData
    let outTable := outSlots.zip allOuts
    let preB := pre.filterMap AbsProj.projBorrowsSlotData?
    let midB := [AbsProj.projBorrows σ τ Rs].filterMap AbsProj.projBorrowsSlotData?
    let outProj := (allOuts.drop A.numBorrowsMut).take A.projBorrowsData.length
    let hvs_mid := (outProj.drop preB.length).take midB.length
    (match giveBackDataTy? Rs τ with
      | some dty => lookupSlotDataVal outTable (.symProj σ Rs, dty)
      | none => .lit .unit) =
      (match giveBackDataTy? Rs τ with
        | some _ => hvs_mid.headD (.lit .unit)
        | none => .lit .unit) ∧
    (∀ (extraOut : List ((SlotKey × DataTy) × DataVal)) (midD' : List DataVal),
      (match giveBackDataTy? Rs τ with
        | none => extraOut = [] ∧ midD' = []
        | some _ => ∃ d₁ d₂,
          let t₁ := match giveBackDataTy? R₁ τ₁ with
            | some dty₁ => [((SlotKey.symProj σ R₁, dty₁), d₁)] | none => []
          let t₂ := match giveBackDataTy? R₂ τ₂ with
            | some dty₂ => [((SlotKey.symProj σ R₂, dty₂), d₂)] | none => []
          let m₁ := match giveBackDataTy? R₁ τ₁ with | some _ => [d₁] | none => []
          let m₂ := match giveBackDataTy? R₂ τ₂ with | some _ => [d₂] | none => []
          extraOut = t₁ ++ t₂ ∧ midD' = m₁ ++ m₂) →
      let outVals' := outSlots'.map (lookupSlotDataVal (extraOut ++ outTable)) ++ allOuts.drop outSlots.length
      outVals'.length = A'.allOutSlotData.length + tailLen ∧
      (outVals'.take A'.allOutSlotData.length).take A'.numBorrowsMut =
        (allOuts.take A.allOutSlotData.length).take A.numBorrowsMut ∧
      ((outVals'.take A'.allOutSlotData.length).take A'.numOutSlots).drop A'.numBorrowsMut =
        outProj.take preB.length ++ midD' ++ outProj.drop (preB.length + midB.length) ∧
      (outVals'.take A'.allOutSlotData.length).drop A'.numOutSlots =
        (allOuts.take A.allOutSlotData.length).drop A.numOutSlots ∧
      outVals'.drop A'.allOutSlotData.length = allOuts.drop A.allOutSlotData.length) := by
  intro A' outSlots outSlots' outTable preB midB outProj hvs_mid
  have hnumBor_A : A.numBorrowsMut = A.numBorrowsMutI := by
    simp [RegionAbs.numBorrowsMut, RegionAbs.numBorrowsMutI, RegionAbs.borrowsMutI, List.length_flatMap]
  have hnumBor_A' : A'.numBorrowsMut = A.numBorrowsMut := rfl
  have hb_len : A.numBorrowsMut = (A.borrowsMutData.map (fun (ℓ, τ) => (SlotKey.loan ℓ, τ))).length := by
    rw [List.length_map, RegionAbs.borrowsMutData_length, hnumBor_A]
  have hout_A : A.numOutSlots = A.outSlotData.length := by
    rw [RegionAbs.numOutSlots_eq, RegionAbs.outSlotData_length, hnumBor_A]; rfl
  have hout_A' : A'.numOutSlots = A'.outSlotData.length := by
    rw [RegionAbs.numOutSlots_eq, RegionAbs.outSlotData_length, hnumBor_A', hnumBor_A]; rfl
  have hpend_eq : A'.pendingProjBorrowsData = A.pendingProjBorrowsData := by
    dsimp only [RegionAbs.pendingProjBorrowsData, A']; rw [hprojs]
    simp only [List.filterMap_append, List.filterMap_cons, List.filterMap_nil,
      AbsProj.pendingProjBorrowsSlotData?]
  have hnd_slots : outSlots.Nodup := slot_outSlots_nodup hnd_out_A hnd_pendOut
  have hlen_slots : outSlots.length ≤ allOuts.length := by
    dsimp only [outSlots]; rw [hlen, RegionAbs.allOutSlotData]; exact Nat.le_add_right _ _
  let outDir := allOuts.take outSlots.length
  have hlen_outDir : outDir.length = outSlots.length := List.length_take_of_le hlen_slots
  let borrows := A.borrowsMutData.map (fun (ℓ, τ) => (SlotKey.loan ℓ, τ))
  let sufB := suf.filterMap AbsProj.projBorrowsSlotData?
  let midB' := [AbsProj.projBorrows σ τ₁ R₁, AbsProj.projBorrows σ τ₂ R₂].filterMap AbsProj.projBorrowsSlotData?
  let pend := A.pendingProjBorrowsData
  have hA_proj_eq : A.projBorrowsData = preB ++ midB ++ sufB := by
    dsimp only [RegionAbs.projBorrowsData, preB, midB, sufB]; rw [hprojs]
    simp only [List.filterMap_append]
  have hA'_proj_eq : A'.projBorrowsData = preB ++ midB' ++ sufB := by
    dsimp only [RegionAbs.projBorrowsData, A', preB, midB', sufB]
    simp only [List.filterMap_append]
  have houtSlots_eq : outSlots = borrows ++ preB ++ midB ++ sufB ++ pend := by
    dsimp only [outSlots, RegionAbs.outSlotData, borrows, pend]
    rw [hA_proj_eq]; simp only [List.append_assoc]
  have hbor_eq : A'.borrowsMutData = A.borrowsMutData := rfl
  have houtSlots'_eq : outSlots' = borrows ++ preB ++ midB' ++ sufB ++ pend := by
    dsimp only [outSlots', RegionAbs.outSlotData, borrows, pend]
    rw [hbor_eq, hpend_eq, hA'_proj_eq]; simp only [List.append_assoc]
  have h_out_A_len : A.outSlotData.length = A.numBorrowsMut + A.projBorrowsData.length := by
    rw [RegionAbs.outSlotData, List.length_append, ← hb_len]
  have h_outA_le : A.outSlotData.length ≤ allOuts.length := by
    have : A.outSlotData.length ≤ outSlots.length := by simp only [outSlots, List.length_append]; omega
    omega
  let vBor := allOuts.take A.numBorrowsMut
  let vPre := outProj.take preB.length
  let vSuf := outProj.drop (preB.length + midB.length)
  let vPend := (allOuts.drop A.numOutSlots).take A.pendingProjBorrowsData.length
  have h_le_bor : A.numBorrowsMut ≤ allOuts.length := by omega
  have hvB_len : vBor.length = borrows.length := by
    dsimp only [vBor]; rw [List.length_take_of_le h_le_bor, hb_len]
  have h_outProj_len : outProj.length = A.projBorrowsData.length := by
    dsimp only [outProj]; rw [List.length_take_of_le (by rw [List.length_drop]; omega)]
  have hproj_le : preB.length + midB.length ≤ outProj.length := by
    rw [h_outProj_len, hA_proj_eq, List.length_append, List.length_append]; omega
  have hvPre_len : vPre.length = preB.length := List.length_take_of_le (by omega)
  have hvmid_len : hvs_mid.length = midB.length := by
    dsimp only [hvs_mid]; rw [List.length_take_of_le (by rw [List.length_drop]; omega)]
  have hvSuf_len : vSuf.length = sufB.length := by
    dsimp only [vSuf]; rw [List.length_drop, h_outProj_len, hA_proj_eq, List.length_append, List.length_append]; omega
  have hvPend_len : vPend.length = pend.length := by
    have h1 : A.numOutSlots + A.pendingProjBorrowsData.length ≤ allOuts.length := by
      dsimp only [outSlots] at hlen_slots; rw [List.length_append] at hlen_slots
      rw [hout_A]; exact hlen_slots
    dsimp only [vPend, pend]; rw [List.length_take_of_le (by rw [List.length_drop]; omega)]
  have houtDir_eq : outDir = vBor ++ vPre ++ hvs_mid ++ vSuf ++ vPend := by
    have h_outProj_eq : outProj = vPre ++ hvs_mid ++ vSuf := by
      have hs1 : outProj = vPre ++ outProj.drop preB.length := (List.take_append_drop _ _).symm
      have hs2 : outProj.drop preB.length = hvs_mid ++ vSuf :=
        (List.take_append_drop midB.length (outProj.drop preB.length)).symm.trans
          (by simp [hvs_mid, vSuf, List.drop_drop])
      rw [hs1, hs2, ← List.append_assoc]
    have h_outA_eq : allOuts.take A.outSlotData.length = vBor ++ outProj := by
      have hs1 : allOuts.take A.outSlotData.length =
          (allOuts.take A.outSlotData.length).take A.numBorrowsMut ++
          (allOuts.take A.outSlotData.length).drop A.numBorrowsMut :=
        (List.take_append_drop _ _).symm
      rw [List.take_take, Nat.min_eq_left (by rw [h_out_A_len]; exact Nat.le_add_right _ _)] at hs1
      have hs2 : (allOuts.take A.outSlotData.length).drop A.numBorrowsMut = outProj := by
        rw [List.drop_take]
        have hsub : A.outSlotData.length - A.numBorrowsMut = A.projBorrowsData.length := by
          rw [h_out_A_len]; omega
        rw [hsub]
      rw [hs1, hs2]
    have hs_dir : outDir = allOuts.take A.outSlotData.length ++ vPend := by
      dsimp only [outDir]
      have hmin : A.outSlotData.length ≤ outSlots.length := by simp only [outSlots, List.length_append]; omega
      calc allOuts.take outSlots.length
          = (allOuts.take outSlots.length).take A.outSlotData.length ++ (allOuts.take outSlots.length).drop A.outSlotData.length :=
            (List.take_append_drop _ _).symm
        _ = allOuts.take A.outSlotData.length ++ vPend := by
            dsimp only [vPend]
            rw [List.take_take, Nat.min_eq_left hmin, List.drop_take, hout_A]
            have hsub : outSlots.length - A.outSlotData.length = A.pendingProjBorrowsData.length := by
              simp only [outSlots, List.length_append]; omega
            rw [hsub]
    rw [hs_dir, h_outA_eq, h_outProj_eq]; simp only [List.append_assoc]
  have htbl_eq : outTable = (borrows ++ preB ++ midB ++ sufB ++ pend).zip (vBor ++ vPre ++ hvs_mid ++ vSuf ++ vPend) := by
    dsimp only [outTable]
    rw [nodup_zip_take outSlots allOuts hlen_slots, ← houtSlots_eq, ← houtDir_eq]
  have hnd_five : (borrows ++ preB ++ midB ++ sufB ++ pend).Nodup := houtSlots_eq ▸ hnd_slots
  have hzip_five : outTable = borrows.zip vBor ++ preB.zip vPre ++ midB.zip hvs_mid ++ sufB.zip vSuf ++ pend.zip vPend := by
    rw [htbl_eq]
    simp only [List.append_assoc]
    rw [List.zip_append hvB_len.symm, List.zip_append hvPre_len.symm,
      List.zip_append hvmid_len.symm, List.zip_append hvSuf_len.symm]
  have hlen_zip_five : (borrows ++ preB ++ midB ++ sufB ++ pend).length =
      (vBor ++ vPre ++ hvs_mid ++ vSuf ++ vPend).length := by
    simp only [List.length_append, hvB_len, hvPre_len, hvmid_len, hvSuf_len, hvPend_len]
  have hmap_fst : (outTable.map Prod.fst).Nodup := by
    rw [htbl_eq, List.map_fst_zip (Nat.le_of_eq hlen_zip_five)]
    exact hnd_five
  refine ⟨?_, ?_⟩
  · cases hrs : giveBackDataTy? Rs τ with
    | none => rfl
    | some dty =>
      have hm_eq : midB = [(.symProj σ Rs, dty)] := by
        dsimp only [midB, List.filterMap_cons, List.filterMap_nil, AbsProj.projBorrowsSlotData?]
        rw [hrs]; rfl
      have hvm1 : hvs_mid.length = 1 := by rw [hvmid_len, hm_eq]; rfl
      obtain ⟨v, hv_eq⟩ := List.length_eq_one_iff.mp hvm1
      have hmem : ((SlotKey.symProj σ Rs, dty), v) ∈ outTable := by
        rw [hzip_five, hm_eq, hv_eq]
        simp only [List.zip_cons_cons, List.mem_append, List.mem_cons]
        exact .inl (.inl (.inr (.inl trivial)))
      rw [hv_eq]
      exact lookupSlotDataVal_of_mem_nodup hmap_fst hmem
  · intro extraOut midD' hextra outVals'
    have hnd_out_parts' := List.nodup_append.mp hnd_out_A'
    have hnd_proj_A' : A'.projBorrowsData.Nodup := hnd_out_parts'.2.1
    rw [hA'_proj_eq] at hnd_proj_A'
    have h_mid_disj : ∀ x ∈ borrows ++ preB ++ sufB ++ pend, ∀ q ∈ extraOut, q.1 ≠ x := by
      intro x hx q hq heq
      have hq_sp : ∃ r, q.1.1 = .symProj σ r ∧ (r = R₁ ∨ r = R₂) := by
        cases hrs : giveBackDataTy? Rs τ with
        | none => rw [hrs] at hextra; rw [hextra.1] at hq; cases hq
        | some _ =>
          rw [hrs] at hextra
          obtain ⟨d₁, d₂, hex_eq, _⟩ := hextra
          rw [hex_eq] at hq
          rcases List.mem_append.mp hq with hq1 | hq2
          · cases h1 : giveBackDataTy? R₁ τ₁ <;> rw [h1] at hq1
            · cases hq1
            · rw [List.mem_singleton] at hq1; subst hq1; exact ⟨R₁, rfl, .inl rfl⟩
          · cases h2 : giveBackDataTy? R₂ τ₂ <;> rw [h2] at hq2
            · cases hq2
            · rw [List.mem_singleton] at hq2; subst hq2; exact ⟨R₂, rfl, .inr rfl⟩
      obtain ⟨r, hq1, hr⟩ := hq_sp
      simp only [List.mem_append] at hx
      rcases hx with ((hx_b | hx_pre) | hx_suf) | hx_pend
      · obtain ⟨⟨ℓ, _⟩, _, hlm⟩ := List.mem_map.mp hx_b
        have : x.1 = .loan ℓ := hlm ▸ rfl
        rw [← heq, hq1] at this; cases this
      · obtain ⟨p, hp, hpf⟩ := List.mem_filterMap.mp hx_pre
        cases p with
        | projBorrows σ' τ' R' =>
          simp only [AbsProj.projBorrowsSlotData?, Option.map_eq_some_iff] at hpf
          obtain ⟨_, _, rfl⟩ := hpf
          have hσ : σ' = σ := by
            have := congrArg (fun k => k.1) heq; rw [hq1] at this; cases this; rfl
          have hr_eq : R' = r := by
            have := congrArg (fun k => k.1) heq; rw [hq1] at this; cases this; rfl
          have hfr := hlocalFresh (.projBorrows σ' τ' R') (List.mem_append_left _ hp) rfl hσ
          rcases hr with rfl | rfl
          · exact hfr.1 hr_eq
          · exact hfr.2 hr_eq
        | projLoans _ _ _ | pendingProjLoans _ _ _ | pendingProjBorrows _ _ _ =>
          simp [AbsProj.projBorrowsSlotData?] at hpf
      · obtain ⟨p, hp, hpf⟩ := List.mem_filterMap.mp hx_suf
        cases p with
        | projBorrows σ' τ' R' =>
          simp only [AbsProj.projBorrowsSlotData?, Option.map_eq_some_iff] at hpf
          obtain ⟨_, _, rfl⟩ := hpf
          have hσ : σ' = σ := by
            have := congrArg (fun k => k.1) heq; rw [hq1] at this; cases this; rfl
          have hr_eq : R' = r := by
            have := congrArg (fun k => k.1) heq; rw [hq1] at this; cases this; rfl
          have hfr := hlocalFresh (.projBorrows σ' τ' R') (List.mem_append_right _ hp) rfl hσ
          rcases hr with rfl | rfl
          · exact hfr.1 hr_eq
          · exact hfr.2 hr_eq
        | projLoans _ _ _ | pendingProjLoans _ _ _ | pendingProjBorrows _ _ _ =>
          simp [AbsProj.projBorrowsSlotData?] at hpf
      · obtain ⟨p, _, hp⟩ := List.mem_filterMap.mp hx_pend
        cases p <;> simp [AbsProj.pendingProjBorrowsSlotData?] at hp
        obtain ⟨_, _, hp2⟩ := hp
        rw [← hp2] at heq
        have heq1 := congrArg Prod.fst heq
        rw [hq1] at heq1; cases heq1
    have hfour := nodup_five_blocks_lookup (tail := []) hnd_five hvB_len hvPre_len hvmid_len hvSuf_len hvPend_len h_mid_disj
    have htbl_simp : (extraOut ++ (borrows ++ preB ++ midB ++ sufB ++ pend).zip (vBor ++ vPre ++ hvs_mid ++ vSuf ++ vPend) ++ []) =
        extraOut ++ outTable := by
      rw [← htbl_eq, List.append_nil]
    rw [htbl_simp] at hfour
    have hmid_map : midB'.map (lookupSlotDataVal (extraOut ++ outTable)) = midD' := by
      cases hrs : giveBackDataTy? Rs τ with
      | none =>
        rw [hrs] at hextra
        have hnone := (giveBackDataTy?_none_of_isProjMaskSplit hsplit).mp hrs
        simp [midB', AbsProj.projBorrowsSlotData?, hnone.1, hnone.2, hextra.2]
      | some _ =>
        rw [hrs] at hextra
        obtain ⟨d₁, d₂, hex_eq, hmd_eq⟩ := hextra
        cases h1 : giveBackDataTy? R₁ τ₁ <;> cases h2 : giveBackDataTy? R₂ τ₂
        · simp [midB', AbsProj.projBorrowsSlotData?, h1, h2, hmd_eq]
        · rename_i dty₂
          simp only [midB', List.filterMap_cons, List.filterMap_nil, AbsProj.projBorrowsSlotData?,
            h1, h2, Option.map_none, Option.map_some, List.nil_append, List.map_cons, List.map_nil,
            hex_eq, hmd_eq]
          dsimp only [lookupSlotDataVal, List.findSome?_cons]; simp
        · rename_i dty₁
          simp only [midB', List.filterMap_cons, List.filterMap_nil, AbsProj.projBorrowsSlotData?,
            h1, h2, Option.map_none, Option.map_some, List.append_nil, List.map_cons, List.map_nil,
            hex_eq, hmd_eq]
          dsimp only [lookupSlotDataVal, List.findSome?_cons]; simp
        · rename_i dty₁ dty₂
          have hne_key : (SlotKey.symProj σ R₁, dty₁) ≠ (SlotKey.symProj σ R₂, dty₂) := by
            intro he; apply hneR; cases he; rfl
          simp only [midB', List.filterMap_cons, List.filterMap_nil, AbsProj.projBorrowsSlotData?,
            h1, h2, Option.map_some, List.map_cons, List.map_nil, hex_eq, hmd_eq, List.cons_append,
            List.nil_append]
          simp [lookupSlotDataVal, hne_key]
    have hmap_all : outSlots'.map (lookupSlotDataVal (extraOut ++ outTable)) =
        vBor ++ vPre ++ midD' ++ vSuf ++ vPend := by
      rw [houtSlots'_eq]
      simp only [List.map_append, hfour.1, hfour.2.1, hmid_map, hfour.2.2.1, hfour.2.2.2]
    have hmidD'_len : midD'.length = midB'.length := by
      cases hrs : giveBackDataTy? Rs τ <;> rw [hrs] at hextra
      · have hnone := (giveBackDataTy?_none_of_isProjMaskSplit hsplit).mp hrs
        simp [midB', AbsProj.projBorrowsSlotData?, hnone.1, hnone.2, hextra.2]
      · obtain ⟨d₁, d₂, _, hmd_eq⟩ := hextra
        cases h1 : giveBackDataTy? R₁ τ₁ <;> cases h2 : giveBackDataTy? R₂ τ₂ <;>
          simp [midB', AbsProj.projBorrowsSlotData?, h1, h2, hmd_eq]
    have houtSlots'_len : (outSlots'.map (lookupSlotDataVal (extraOut ++ outTable))).length = outSlots'.length :=
      List.length_map ..
    have hA'_out_len : A'.outSlotData.length = vBor.length + (vPre.length + midD'.length + vSuf.length) := by
      rw [RegionAbs.outSlotData, List.length_append, hbor_eq, hA'_proj_eq, List.length_append, List.length_append,
        hvB_len, hvPre_len, hmidD'_len, hvSuf_len]
    have h_out_all_eq : A'.allOutSlotData.length + tailLen = outSlots'.length + (allOuts.drop outSlots.length).length := by
      have h1 : (allOuts.drop outSlots.length).length = tailLen := by
        rw [List.length_drop, hlen, RegionAbs.allOutSlotData]
        change (outSlots.length + tailLen) - outSlots.length = tailLen
        omega
      rw [RegionAbs.allOutSlotData, h1]
    have hlen_res : outVals'.length = A'.allOutSlotData.length + tailLen := by
      dsimp only [outVals']; rw [List.length_append, houtSlots'_len, h_out_all_eq]
    have hvals_eq : outVals' = vBor ++ (vPre ++ midD' ++ vSuf) ++ vPend ++ allOuts.drop outSlots.length := by
      dsimp only [outVals']; rw [hmap_all]; simp only [List.append_assoc]
    have htake_all' : outVals'.take A'.allOutSlotData.length = vBor ++ (vPre ++ midD' ++ vSuf) ++ vPend := by
      have h_all_len : A'.allOutSlotData.length = (vBor ++ (vPre ++ midD' ++ vSuf) ++ vPend).length := by
        rw [RegionAbs.allOutSlotData, List.length_append, hA'_out_len, hpend_eq, ← hvPend_len]
        simp only [List.length_append, Nat.add_assoc]
      rw [hvals_eq, h_all_len, List.take_left]
    have htake_bor : (outVals'.take A'.allOutSlotData.length).take A'.numBorrowsMut =
        (allOuts.take A.allOutSlotData.length).take A.numBorrowsMut := by
      rw [htake_all', show A'.numBorrowsMut = vBor.length from by rw [hnumBor_A', hb_len, hvB_len],
        List.append_assoc, List.append_assoc, List.take_left, List.take_take,
        Nat.min_eq_left (by rw [RegionAbs.allOutSlotData, List.length_append, h_out_A_len]; omega)]
    have hdrop_proj : ((outVals'.take A'.allOutSlotData.length).take A'.numOutSlots).drop A'.numBorrowsMut =
        outProj.take preB.length ++ midD' ++ outProj.drop (preB.length + midB.length) := by
      have hn_len : A'.numOutSlots = (vBor ++ (vPre ++ midD' ++ vSuf)).length := by
        rw [hout_A', hA'_out_len, List.length_append, List.length_append, List.length_append]
      rw [htake_all', hn_len, List.take_left,
        show A'.numBorrowsMut = vBor.length from by rw [hnumBor_A', hb_len, hvB_len], List.drop_left]
    have hdrop_pend : (outVals'.take A'.allOutSlotData.length).drop A'.numOutSlots =
        (allOuts.take A.allOutSlotData.length).drop A.numOutSlots := by
      have hn_len : A'.numOutSlots = (vBor ++ (vPre ++ midD' ++ vSuf)).length := by
        rw [hout_A', hA'_out_len, List.length_append, List.length_append, List.length_append]
      rw [htake_all', hn_len, List.drop_left, RegionAbs.allOutSlotData, List.drop_take]
      have hsub : outSlots.length - A.numOutSlots = A.pendingProjBorrowsData.length := by
        rw [hout_A]; dsimp only [outSlots]; rw [List.length_append]; omega
      rw [hsub]
    have hdrop_tail : outVals'.drop A'.allOutSlotData.length = allOuts.drop A.allOutSlotData.length := by
      have h_all_len : A'.allOutSlotData.length = (vBor ++ (vPre ++ midD' ++ vSuf) ++ vPend).length := by
        rw [RegionAbs.allOutSlotData, List.length_append, hA'_out_len, hpend_eq, ← hvPend_len]
        simp only [List.length_append, Nat.add_assoc]
      rw [hvals_eq, h_all_len, List.drop_left, RegionAbs.allOutSlotData]
    exact ⟨hlen_res, htake_bor, hdrop_proj, hdrop_pend, hdrop_tail⟩

private theorem shrSpineOK_eq_of_eqUpToRegions :
    ∀ {τ τ' : Ty}, EqUpToRegions τ τ' → ∀ v, ShrSpineOK τ v = ShrSpineOK τ' v
  | .bool, .bool, _, _ => rfl
  | .int, .int, _, _ => rfl
  | .unit, .unit, _, _ => rfl
  | .rawPtr _, .rawPtr _, _, _ => rfl
  | .unsafeCell _, .unsafeCell _, _, _ => rfl
  | .refMut _ _, .refMut _ _, _, _ => rfl
  | .ref _ _, .ref _ _, _, _ => rfl
  | .adt _, .adt _, _, _ => rfl
  | .pair _ _, .pair _ _, .pair h₀ h₁, v => by
    cases v with
    | pair v₀ v₁ =>
      simp only [ShrSpineOK, shrSpineOK_eq_of_eqUpToRegions h₀ v₀,
        shrSpineOK_eq_of_eqUpToRegions h₁ v₁]
    | _ => rfl
  | .sum _ _, .sum _ _, .sum h₀ h₁, v => by
    cases v with
    | left v₀ _ => simp only [ShrSpineOK, shrSpineOK_eq_of_eqUpToRegions h₀ v₀]
    | right v₁ _ => simp only [ShrSpineOK, shrSpineOK_eq_of_eqUpToRegions h₁ v₁]
    | _ => rfl

private theorem ownAbsEntryNested_splitProjLoans {hlc : HasLC} {GF : BundledGFunctors}
    {Eff : LeanDev.ITree.Effect} [LLBC.Iris.LLBCGS hlc GF]
    [LeanDev.ITree.Iris.HasMagicSpecs GF Eff]
    {γt : LLBC.ThreadId} {M : CoPset} {L : Loan → LLBC.Loan} {S : ShrCtx} {S_sym : SymCtx} {ρ : SemEnv Eff}
    {ctx : NestedResCtx GF} (hctx : UniversalNestedCtxWF ctx) {q_req f_out : FracMap}
    {A : RegionAbs} {σ : SymId} {τ τ₁ τ₂ : Ty} {Rs R₁ R₂ : List RegionVar} {pre suf : List AbsProj}
    {extraOuts extraIn : List (AbsId × (List DataVal → IProp GF))}
    {extraShrOuts extraShrIn : List (AbsId × IProp GF)}
    (hprojs : A.projs = pre ++ [.projLoans σ τ Rs] ++ suf)
    (hsplit : isProjMaskSplit τ Rs τ₁ R₁ τ₂ R₂ = Bool.true)
    (hnr : τ.noRawPtrRegions = Bool.true)
    (hflat : τ.flatMut = Bool.true)
    (hnd_in_A : A.inSlotData.Nodup)
    (hnd_in_A' : ({ A with projs := pre ++ [.projLoans σ τ₁ R₁, .projLoans σ τ₂ R₂] ++ suf } : RegionAbs).inSlotData.Nodup)
    (hnd_pendIn : A.pendingProjLoansData.Nodup)
    {v_back : BackClosure Eff} (hvb_look : ρ.getBack A.absId = some v_back) :
    let A' : RegionAbs := { A with projs := pre ++ [.projLoans σ τ₁ R₁, .projLoans σ τ₂ R₂] ++ suf }
    let inSlots := A.inSlotData ++ A.pendingProjLoansData
    let inSlots' := A'.inSlotData ++ A'.pendingProjLoansData
    let v_back' : BackClosure Eff := fun inVals' =>
      let inTable' := inSlots'.zip inVals'
      let d₁ : DataVal :=
        match giveBackDataTy? R₁ τ₁ with
        | some dty₁ => lookupSlotDataVal inTable' (.symProj σ R₁, dty₁)
        | none => .lit .unit
      let d₂ : DataVal :=
        match giveBackDataTy? R₂ τ₂ with
        | some dty₂ => lookupSlotDataVal inTable' (.symProj σ R₂, dty₂)
        | none => .lit .unit
      let mergeRes : Option (List ((SlotKey × DataTy) × DataVal)) :=
        match giveBackDataTy? Rs τ with
        | none => some []
        | some dty =>
          (mergeGB R₁ R₂ τ₁ τ₂ τ d₁ d₂).map fun d => [((SlotKey.symProj σ Rs, dty), d)]
      match mergeRes with
      | none => LeanDev.ITree.ITree.ub
      | some extraIn =>
        let argsForA := inSlots.map (lookupSlotDataVal (extraIn ++ inTable')) ++ inVals'.drop inSlots'.length
        v_back argsForA
    let ρ' := ρ.setBack A.absId v_back'
    OwnAbsEntryNested (GF := GF) γt M L S S_sym ρ ctx q_req f_out A extraOuts extraIn extraShrOuts extraShrIn ⊢
      OwnAbsEntryNested γt M L S S_sym ρ' ctx q_req f_out A' extraOuts extraIn extraShrOuts extraShrIn := by
  intro A' inSlots inSlots' v_back' ρ'
  have hpb_eq : A'.projBorrowsData = A.projBorrowsData := by
    dsimp only [RegionAbs.projBorrowsData, A']; rw [hprojs]
    simp only [List.filterMap_append, List.filterMap_cons, List.filterMap_nil,
      AbsProj.projBorrowsSlotData?]
  have hppb_eq : A'.pendingProjBorrowsData = A.pendingProjBorrowsData := by
    dsimp only [RegionAbs.pendingProjBorrowsData, A']; rw [hprojs]
    simp only [List.filterMap_append, List.filterMap_cons, List.filterMap_nil,
      AbsProj.pendingProjBorrowsSlotData?]
  have hppl_eq : A'.pendingProjLoansData = A.pendingProjLoansData := by
    dsimp only [RegionAbs.pendingProjLoansData, A']; rw [hprojs]
    simp only [List.filterMap_append, List.filterMap_cons, List.filterMap_nil,
      AbsProj.pendingProjLoansSlotData?]
  have hout_sd_eq : A'.outSlotData = A.outSlotData := by
    dsimp only [RegionAbs.outSlotData]; rw [hpb_eq]; rfl
  have hall_out_eq : A'.allOutSlotData = A.allOutSlotData := by
    dsimp only [RegionAbs.allOutSlotData]; rw [hout_sd_eq, hppb_eq]
  have hnumBor_eq : A'.numBorrowsMut = A.numBorrowsMut := rfl
  have hnumOut_eq : A'.numOutSlots = A.numOutSlots := by
    rw [RegionAbs.numOutSlots_eq, RegionAbs.numOutSlots_eq]
    exact congrArg (A.numBorrowsMut + ·) (congrArg List.length hpb_eq)
  have hnumLoans_A : A.numLoansMut = A.numLoansMutI := by
    simp [RegionAbs.numLoansMut, RegionAbs.numLoansMutI, RegionAbs.loansMutI, List.length_flatMap]
  have hnumLoans_A' : A'.numLoansMut = A.numLoansMut := rfl
  have hwaits_eq : A'.waitsOn = A.waitsOn := rfl
  have hmut_tys : regionAbsLoanMutTys A' = regionAbsLoanMutTys A := rfl
  have hbor_tys : regionAbsBorrowMutTys A' = regionAbsBorrowMutTys A := rfl
  have htop_eq : ∀ ℓ, A'.containsTopBorrowShrRes ℓ = A.containsTopBorrowShrRes ℓ := fun _ => rfl
  have hclshr_eq : ∀ ℓ, A'.containsLoanShr ℓ = A.containsLoanShr ℓ := fun _ => rfl
  have hnoPure_eq : A'.noPureShr = A.noPureShr := rfl
  have hisStatic : A'.isStatic = A.isStatic := rfl
  dsimp only [OwnAbsEntryNested, InterpAbsNested]
  rw [hisStatic]
  cases hsA : A.isStatic <;> simp only [Bool.false_eq_true, ↓reduceIte]
  rotate_left
  · iintro ⟨_, %v_back₀, _, _, _, %hwfA, _⟩
    exfalso; rw [((RegionAbs.staticWF_iff A).mp hwfA).1] at hprojs; simp at hprojs
  iintro ⟨#HagA, %v_back₀, %rawHeld, %appliedTable, %projShrHeld, %projMutHeld, %resHeld,
    ⟨%hvb, %hq_req, %hdisj, %hexIn⟩, Hraw, Hpsh, Hpmh, Hres, %hf_out, Hboth⟩
  have hvb_eq : v_back₀ = v_back := Option.some.inj (hvb.symm.trans hvb_look)
  subst hvb_eq
  isplitl []; · iexact HagA
  iexists v_back', rawHeld, appliedTable, projShrHeld, projMutHeld, resHeld
  isplitl []
  · ipureintro; refine ⟨by simp [A', ρ'], ?_, hdisj, hexIn⟩
    intro ℓ hq; rw [hclshr_eq]; exact hq_req ℓ hq
  iframe Hraw Hpsh Hpmh Hres
  isplitl []
  · ipureintro; intro ℓ; rw [htop_eq]; exact hf_out ℓ
  isplit
  · icases BI.and_elim_l $$ Hboth with Hrel
    iintro %hp %ls_in %hnd_ls Hshr Hraw' Hpsh' Hpsi Hpend_s Hch_s HexShrIn
    ihave Hpsi0 : absProjShrInputs (GF := GF) γt S_sym A.projs $$ [Hpsi]
    · rw [hprojs]; iapply (absProjShrInputs_splitProjLoans hsplit).mp; iexact Hpsi
    ihave Hpend_s0 : absPendingProjShrInputs (GF := GF) γt ctx A.projs $$ [Hpend_s]
    · rw [hprojs]
      rw [absPendingProjShrInputs_congr_mid (m₀ := [.projLoans σ τ Rs]) (m₁ := [.projLoans σ τ₁ R₁, .projLoans σ τ₂ R₂])
        (by intro p hp; rw [List.mem_singleton] at hp; subst hp; rfl)
        (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, _root_.or_false] at hp; rcases hp with rfl | rfl <;> rfl)]
      iexact Hpend_s
    imod Hrel $$ %hp %ls_in %hnd_ls Hshr Hraw' Hpsh' Hpsi0 Hpend_s0 Hch_s HexShrIn with
      ⟨%ls_out, %hls_out, Hshr_out, Hpso, Hpend_so, Hch_so, HexShrOut⟩
    imodintro; iexists ls_out
    isplitl []; · ipureintro; exact hls_out
    iframe Hshr_out Hch_so HexShrOut
    isplitl [Hpso]
    · rw [absProjShrOutputs_congr_mid_loans (m₀ := [.projLoans σ τ₁ R₁, .projLoans σ τ₂ R₂]) (m₁ := [.projLoans σ τ Rs])
        (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, _root_.or_false] at hp; rcases hp with rfl | rfl <;> rfl)
        (by intro p hp; rw [List.mem_singleton] at hp; subst hp; rfl)]
      rw [← hprojs]; iexact Hpso
    · rw [absPendingProjShrOutputs_congr_mid (m₀ := [.projLoans σ τ₁ R₁, .projLoans σ τ₂ R₂]) (m₁ := [.projLoans σ τ Rs])
        (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, _root_.or_false] at hp; rcases hp with rfl | rfl <;> rfl)
        (by intro p hp; rw [List.mem_singleton] at hp; subst hp; rfl)]
      rw [← hprojs]; iexact Hpend_so
  · icases BI.and_elim_r $$ Hboth with Hfun
    iintro %allIns %nestedIns %Φ_panic %Ψ %ls_in ⟨%hlen, %hnd_ls, %hcov_in⟩
      Hwp Hmut Hpmi Hpend Hch HchShr Hpmh' Hres' HexIn HexShrIn Hshr Hraw' Hpsh' Hpsi
    have hlook := splitProjLoans_table_lookups (childTys := ctx.edgeChildTys) hprojs hnd_in_A hnd_in_A' hnd_pendIn hlen
    change _ ∧ _ ∧ _ at hlook
    let inTable' := inSlots'.zip allIns
    let preP := pre.filterMap AbsProj.projLoansSlotData?
    let midP' := [AbsProj.projLoans σ τ₁ R₁, AbsProj.projLoans σ τ₂ R₂].filterMap AbsProj.projLoansSlotData?
    let inProj' := (allIns.drop A'.numLoansMut).take A'.projLoansData.length
    let hvs_mid := (inProj'.drop preP.length).take midP'.length
    let d₁ : DataVal :=
      match giveBackDataTy? R₁ τ₁ with
      | some dty₁ => lookupSlotDataVal inTable' (.symProj σ R₁, dty₁)
      | none => .lit .unit
    let d₂ : DataVal :=
      match giveBackDataTy? R₂ τ₂ with
      | some dty₂ => lookupSlotDataVal inTable' (.symProj σ R₂, dty₂)
      | none => .lit .unit
    have hd₁_eq : d₁ = match giveBackDataTy? R₁ τ₁ with
        | some _ => hvs_mid.headD (.lit .unit)
        | none => .lit .unit := hlook.1
    have hd₂_eq : d₂ = match giveBackDataTy? R₁ τ₁, giveBackDataTy? R₂ τ₂ with
        | some _, some _ => (hvs_mid.drop 1).headD (.lit .unit)
        | none, some _ => hvs_mid.headD (.lit .unit)
        | _, none => .lit .unit := hlook.2.1
    have hin_len_all : inProj'.length = (List.filterMap AbsProj.projLoansSlotData? (pre ++ [AbsProj.projLoans σ τ₁ R₁, AbsProj.projLoans σ τ₂ R₂] ++ suf)).length := by
      have h_le : A'.numLoansMut + A'.projLoansData.length ≤ allIns.length := by
        rw [hlen, RegionAbs.allInSlotData]
        have h1 : A'.inSlotData.length = A'.numLoansMut + A'.projLoansData.length := by
          rw [RegionAbs.inSlotData, List.length_append, List.length_map, RegionAbs.loansMutData_length]
        rw [← h1]; simp only [List.length_append]; omega
      dsimp only [inProj']
      rw [List.length_take_of_le (by rw [List.length_drop]; omega)]
      rfl
    have hvm_len : hvs_mid.length = midP'.length := by
      have hA'_proj_len : (pre ++ [AbsProj.projLoans σ τ₁ R₁, AbsProj.projLoans σ τ₂ R₂] ++ suf).filterMap AbsProj.projLoansSlotData?
          = preP ++ midP' ++ suf.filterMap AbsProj.projLoansSlotData? := by
        simp only [preP, midP', List.filterMap_append]
      rw [hA'_proj_len, List.length_append, List.length_append] at hin_len_all
      dsimp only [hvs_mid]; rw [List.length_take_of_le (by rw [List.length_drop]; omega)]
    have hpmi_split := absProjMutInputs_of_false_mid (GF := GF) (γt := γt) (S_sym := S_sym)
      (pre := pre) (mid := [.projLoans σ τ₁ R₁, .projLoans σ τ₂ R₂]) (suf := suf) hin_len_all
    ihave Hpmi_3 := hpmi_split.mp $$ Hpmi
    icases Hpmi_3 with ⟨Hpmi_pre, Hpmi_mid, Hpmi_suf⟩
    ihave Hpmi_res := absProjMutInputs_splitProjLoans_mid (GF := GF) hsplit hnr hflat hvm_len $$ Hpmi_mid
    cases hrs : giveBackDataTy? Rs τ with
    | none =>
      irevert Hpmi_res; dsimp only; iintro %hmid_nil
      have hextra : (match giveBackDataTy? Rs τ with
          | none => ([] : List ((SlotKey × DataTy) × DataVal)) = [] ∧ ([] : List DataVal) = []
          | some dty => ∃ d, ([] : List ((SlotKey × DataTy) × DataVal)) = [((SlotKey.symProj σ Rs, dty), d)] ∧ ([] : List DataVal) = [d]) := by
        rw [hrs]; exact ⟨rfl, rfl⟩
      obtain ⟨hlen_res, htake_mut, hdrop_proj, hdrop_pend, hdrop_tail, htable_lk⟩ :=
        hlook.2.2 [] [] hextra
      let argsForA := inSlots.map (lookupSlotDataVal ([] ++ inTable')) ++ allIns.drop inSlots'.length
      have hvb_eq' : v_back' allIns = v_back₀ argsForA := by
        dsimp only [v_back', argsForA, inSlots, inSlots', inTable']
        change (match match giveBackDataTy? Rs τ with | none => some ([] : List ((SlotKey × DataTy) × DataVal)) | some dty => (mergeGB R₁ R₂ τ₁ τ₂ τ d₁ d₂).map (fun d => [((SlotKey.symProj σ Rs, dty), d)]) with | none => _ | some extraIn => _) = _
        rw [hrs]
      irevert Hwp; rw [hvb_eq']; iintro Hwp_a
      have hA_proj_len : (inProj'.take preP.length ++ [] ++ inProj'.drop (preP.length + midP'.length)).length =
          (List.filterMap AbsProj.projLoansSlotData? (pre ++ [AbsProj.projLoans σ τ Rs] ++ suf)).length := by
        have hlen_pre : (inProj'.take preP.length).length = preP.length := by
          rw [List.length_take_of_le]; rw [hin_len_all, List.filterMap_append, List.filterMap_append]; simp [preP]
        have hlen_suf : (inProj'.drop (preP.length + midP'.length)).length = (suf.filterMap AbsProj.projLoansSlotData?).length := by
          rw [List.length_drop, hin_len_all, List.filterMap_append, List.filterMap_append]
          simp only [List.length_append]; dsimp only [preP, midP']; omega
        have hmid_zero : ([AbsProj.projLoans σ τ Rs].filterMap AbsProj.projLoansSlotData?).length = 0 := by
          simp [AbsProj.projLoansSlotData?, hrs]
        rw [List.length_append, List.length_append, hlen_pre, hlen_suf, List.length_nil,
          List.filterMap_append, List.filterMap_append, List.length_append, List.length_append, hmid_zero]
      ihave Hpmi_A : absProjMutInputs (GF := GF) γt S_sym A.projs ((argsForA.drop A.numLoansMut).take A.projLoansData.length) $$ [Hpmi_pre Hpmi_suf]
      · rw [hdrop_proj, hprojs]
        iapply (absProjMutInputs_of_false_mid (GF := GF) (γt := γt) (S_sym := S_sym)
          (pre := pre) (mid := [.projLoans σ τ Rs]) (suf := suf) hA_proj_len).mpr
        have hp_take : (inProj'.take preP.length ++ [] ++ inProj'.drop (preP.length + midP'.length)).take preP.length =
            inProj'.take preP.length := by
          have hl : (inProj'.take preP.length).length = preP.length := by
            rw [List.length_take_of_le]; rw [hin_len_all, List.filterMap_append, List.filterMap_append]; simp [preP]
          rw [List.append_assoc, List.take_append_of_le_length (Nat.le_of_eq hl.symm), List.take_of_length_le (Nat.le_of_eq hl)]
        have hs_drop : (inProj'.take preP.length ++ [] ++ inProj'.drop (preP.length + midP'.length)).drop
            (preP.length + ([AbsProj.projLoans σ τ Rs].filterMap AbsProj.projLoansSlotData?).length) =
            inProj'.drop (preP.length + midP'.length) := by
          have hl : (inProj'.take preP.length).length = preP.length := by
            rw [List.length_take_of_le]; rw [hin_len_all, List.filterMap_append, List.filterMap_append]; simp [preP]
          have hm0 : ([AbsProj.projLoans σ τ Rs].filterMap AbsProj.projLoansSlotData?).length = 0 := by
            simp [AbsProj.projLoansSlotData?, hrs]
          rw [hm0, Nat.add_zero, List.append_nil, List.drop_append,
            List.drop_of_length_le (Nat.le_of_eq hl), List.nil_append, hl, Nat.sub_self, List.drop_zero]
        have hm_mid : ((inProj'.take preP.length ++ [] ++ inProj'.drop (preP.length + midP'.length)).drop preP.length).take
            ([AbsProj.projLoans σ τ Rs].filterMap AbsProj.projLoansSlotData?).length = [] := by
          simp [AbsProj.projLoansSlotData?, hrs]
        rw [hp_take, hs_drop, hm_mid]
        isplitl [Hpmi_pre]; · iexact Hpmi_pre
        isplitl []; · simp [absProjMutInputs, hrs]; ipureintro; trivial
        iexact Hpmi_suf
      ihave Hmut' : absMutLoanInputsNested (GF := GF) γt L (regionAbsLoanMutTys A) (argsForA.take A.numLoansMut) nestedIns $$ [Hmut]
      · rw [htake_mut, ← hmut_tys]; iexact Hmut
      ihave Hpend' : absPendingProjInputs (GF := GF) γt ctx A.projs ((argsForA.drop A.numInSlots).take A.pendingProjLoansData.length) $$ [Hpend]
      · rw [hdrop_pend, hppl_eq, hprojs]
        rw [absPendingProjInputs_congr_mid (m₀ := [.projLoans σ τ Rs]) (m₁ := [.projLoans σ τ₁ R₁, .projLoans σ τ₂ R₂])
          (by intro p hp; rw [List.mem_singleton] at hp; subst hp; rfl)
          (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, _root_.or_false] at hp; rcases hp with rfl | rfl <;> rfl)]
        iexact Hpend
      ihave Hch' : absChildOutInputs (GF := GF) ctx A.absId A.waitsOn (argsForA.drop (A.numInSlots + A.pendingProjLoansData.length)) $$ [Hch]
      · rw [hdrop_tail, hppl_eq]; iexact Hch
      ihave HexIn' : extraInsEval (GF := GF) ctx A.absId extraIn (appliedTable ++ (A.allInSlotData ctx.edgeChildTys).zip argsForA) $$ [HexIn]
      · have hex_eq : extraInsEval (GF := GF) ctx A.absId extraIn (appliedTable ++ (A'.allInSlotData ctx.edgeChildTys).zip allIns) =
            extraInsEval ctx A.absId extraIn (appliedTable ++ (A.allInSlotData ctx.edgeChildTys).zip argsForA) := by
          refine extraInsEval_congr_table ctx A.absId fun p _ => ?_
          dsimp only [extractChildVals]; refine List.map_congr_left fun x hx => ?_
          obtain ⟨i, _, rfl⟩ := List.mem_mapIdx.mp hx
          exact htable_lk appliedTable p.1 A.absId i _
        rw [← hex_eq]; iexact HexIn
      ihave Hpsi' : absProjShrInputs (GF := GF) γt S_sym A.projs $$ [Hpsi]
      · rw [hprojs]; iapply (absProjShrInputs_splitProjLoans hsplit).mp; iexact Hpsi
      imod Hfun $$ %argsForA %nestedIns %Φ_panic %Ψ %ls_in %⟨hlen_res, hnd_ls, hcov_in⟩
        Hwp_a Hmut' Hpmi_A Hpend' Hch' HchShr Hpmh' Hres' HexIn' HexShrIn Hshr Hraw' Hpsh' Hpsi' with
        ⟨%allOuts, %ls_out, %⟨hlen_out, hnd_out, hcov_out⟩, HΨ, Hout, Hpmo, Hpend_out,
          HresLoan, Hrem, HremShr, Hshr_out, Hpso, Hextra, HextraShr⟩
      imodintro; iexists allOuts, ls_out
      isplitl []; · ipureintro; exact ⟨by rw [hall_out_eq]; exact hlen_out, hnd_out, hcov_out⟩
      iframe HΨ HremShr Hshr_out HextraShr
      isplitl [Hout]
      · rw [hall_out_eq, hnumBor_eq, ← hbor_tys]; iexact Hout
      isplitl [Hpmo]
      · rw [hall_out_eq, hnumOut_eq, hnumBor_eq]
        rw [absProjMutOutputs_congr_mid_loans (m₀ := [.projLoans σ τ₁ R₁, .projLoans σ τ₂ R₂]) (m₁ := [.projLoans σ τ Rs])
          (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, _root_.or_false] at hp; rcases hp with rfl | rfl <;> rfl)
          (by intro p hp; rw [List.mem_singleton] at hp; subst hp; rfl)]
        rw [← hprojs]; iexact Hpmo
      isplitl [Hpend_out]
      · rw [hall_out_eq, hnumOut_eq]
        rw [absPendingProjOutputs_congr_table_sp hctx (htable_lk appliedTable)]
        rw [absPendingProjOutputs_congr_mid (m₀ := [.projLoans σ τ₁ R₁, .projLoans σ τ₂ R₂]) (m₁ := [.projLoans σ τ Rs])
          (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, _root_.or_false] at hp; rcases hp with rfl | rfl <;> rfl)
          (by intro p hp; rw [List.mem_singleton] at hp; subst hp; rfl)]
        rw [← hprojs]; iexact Hpend_out
      isplitl [HresLoan]
      · rw [htake_mut, ← hmut_tys]; iexact HresLoan
      isplitl [Hrem]
      · rw [hall_out_eq]; iexact Hrem
      isplitl [Hpso]
      · rw [absProjShrOutputs_congr_mid_loans (m₀ := [.projLoans σ τ₁ R₁, .projLoans σ τ₂ R₂]) (m₁ := [.projLoans σ τ Rs])
          (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, _root_.or_false] at hp; rcases hp with rfl | rfl <;> rfl)
          (by intro p hp; rw [List.mem_singleton] at hp; subst hp; rfl)]
        rw [← hprojs]; iexact Hpso
      · rw [hall_out_eq]; iexact Hextra
    | some dty =>
      irevert Hpmi_res; dsimp only; iintro ⟨%d, %hmg, Hpmi_mid'⟩
      have hmg' : mergeGB R₁ R₂ τ₁ τ₂ τ d₁ d₂ = some d := by rw [hd₁_eq, hd₂_eq]; exact hmg
      have hextra : (match giveBackDataTy? Rs τ with
          | none => [((SlotKey.symProj σ Rs, dty), d)] = [] ∧ [d] = []
          | some dty' => ∃ d', [((SlotKey.symProj σ Rs, dty), d)] = [((SlotKey.symProj σ Rs, dty'), d')] ∧ [d] = [d']) := by
        rw [hrs]; exact ⟨d, rfl, rfl⟩
      obtain ⟨hlen_res, htake_mut, hdrop_proj, hdrop_pend, hdrop_tail, htable_lk⟩ :=
        hlook.2.2 [((SlotKey.symProj σ Rs, dty), d)] [d] hextra
      let argsForA := inSlots.map (lookupSlotDataVal ([((SlotKey.symProj σ Rs, dty), d)] ++ inTable')) ++ allIns.drop inSlots'.length
      have hvb_eq' : v_back' allIns = v_back₀ argsForA := by
        dsimp only [v_back', argsForA, inSlots, inSlots', inTable']
        change (match match giveBackDataTy? Rs τ with | none => some [] | some dty => (mergeGB R₁ R₂ τ₁ τ₂ τ d₁ d₂).map (fun d => [((SlotKey.symProj σ Rs, dty), d)]) with | none => _ | some extraIn => _) = _
        rw [hrs, hmg']; rfl
      irevert Hwp; rw [hvb_eq']; iintro Hwp_a
      have hA_proj_len : (inProj'.take preP.length ++ [d] ++ inProj'.drop (preP.length + midP'.length)).length =
          (List.filterMap AbsProj.projLoansSlotData? (pre ++ [AbsProj.projLoans σ τ Rs] ++ suf)).length := by
        have hlen_pre : (inProj'.take preP.length).length = preP.length := by
          rw [List.length_take_of_le]; rw [hin_len_all, List.filterMap_append, List.filterMap_append]; simp [preP]
        have hlen_suf : (inProj'.drop (preP.length + midP'.length)).length = (suf.filterMap AbsProj.projLoansSlotData?).length := by
          rw [List.length_drop, hin_len_all, List.filterMap_append, List.filterMap_append]
          simp only [List.length_append]; dsimp only [preP, midP']; omega
        have hmid_one : ([AbsProj.projLoans σ τ Rs].filterMap AbsProj.projLoansSlotData?).length = 1 := by
          simp [AbsProj.projLoansSlotData?, hrs]
        rw [List.length_append, List.length_append, hlen_pre, hlen_suf, List.length_singleton,
          List.filterMap_append, List.filterMap_append, List.length_append, List.length_append, hmid_one]
      ihave Hpmi_A : absProjMutInputs (GF := GF) γt S_sym A.projs ((argsForA.drop A.numLoansMut).take A.projLoansData.length) $$ [Hpmi_pre Hpmi_mid' Hpmi_suf]
      · rw [hdrop_proj, hprojs]
        iapply (absProjMutInputs_of_false_mid (GF := GF) (γt := γt) (S_sym := S_sym)
          (pre := pre) (mid := [.projLoans σ τ Rs]) (suf := suf) hA_proj_len).mpr
        have hl : (inProj'.take preP.length).length = preP.length := by
          rw [List.length_take_of_le]; rw [hin_len_all, List.filterMap_append, List.filterMap_append]; simp [preP]
        have hm1 : ([AbsProj.projLoans σ τ Rs].filterMap AbsProj.projLoansSlotData?).length = 1 := by
          simp [AbsProj.projLoansSlotData?, hrs]
        have hp_take : (inProj'.take preP.length ++ [d] ++ inProj'.drop (preP.length + midP'.length)).take preP.length =
            inProj'.take preP.length := by
          rw [List.append_assoc, List.take_append_of_le_length (Nat.le_of_eq hl.symm), List.take_of_length_le (Nat.le_of_eq hl)]
        have hdrop_pre : (inProj'.take preP.length ++ [d] ++ inProj'.drop (preP.length + midP'.length)).drop preP.length =
            [d] ++ inProj'.drop (preP.length + midP'.length) := by
          rw [List.append_assoc, List.drop_append,
            List.drop_of_length_le (Nat.le_of_eq hl), List.nil_append, hl, Nat.sub_self, List.drop_zero]
        have hm_mid : ((inProj'.take preP.length ++ [d] ++ inProj'.drop (preP.length + midP'.length)).drop preP.length).take
            ([AbsProj.projLoans σ τ Rs].filterMap AbsProj.projLoansSlotData?).length = [d] := by
          rw [hm1, hdrop_pre]; simp only [List.singleton_append, List.take_succ_cons, List.take_zero]
        have hs_drop : (inProj'.take preP.length ++ [d] ++ inProj'.drop (preP.length + midP'.length)).drop
            (preP.length + ([AbsProj.projLoans σ τ Rs].filterMap AbsProj.projLoansSlotData?).length) =
            inProj'.drop (preP.length + midP'.length) := by
          rw [hm1, ← List.drop_drop, hdrop_pre]; simp only [List.singleton_append, List.drop_one, List.tail_cons]
        rw [hp_take, hm_mid, hs_drop]
        isplitl [Hpmi_pre]; · iexact Hpmi_pre
        isplitl [Hpmi_mid']; · iexact Hpmi_mid'
        iexact Hpmi_suf
      ihave Hmut' : absMutLoanInputsNested (GF := GF) γt L (regionAbsLoanMutTys A) (argsForA.take A.numLoansMut) nestedIns $$ [Hmut]
      · rw [htake_mut, ← hmut_tys]; iexact Hmut
      ihave Hpend' : absPendingProjInputs (GF := GF) γt ctx A.projs ((argsForA.drop A.numInSlots).take A.pendingProjLoansData.length) $$ [Hpend]
      · rw [hdrop_pend, hppl_eq, hprojs]
        rw [absPendingProjInputs_congr_mid (m₀ := [.projLoans σ τ Rs]) (m₁ := [.projLoans σ τ₁ R₁, .projLoans σ τ₂ R₂])
          (by intro p hp; rw [List.mem_singleton] at hp; subst hp; rfl)
          (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, _root_.or_false] at hp; rcases hp with rfl | rfl <;> rfl)]
        iexact Hpend
      ihave Hch' : absChildOutInputs (GF := GF) ctx A.absId A.waitsOn (argsForA.drop (A.numInSlots + A.pendingProjLoansData.length)) $$ [Hch]
      · rw [hdrop_tail, hppl_eq]; iexact Hch
      ihave HexIn' : extraInsEval (GF := GF) ctx A.absId extraIn (appliedTable ++ (A.allInSlotData ctx.edgeChildTys).zip argsForA) $$ [HexIn]
      · have hex_eq : extraInsEval (GF := GF) ctx A.absId extraIn (appliedTable ++ (A'.allInSlotData ctx.edgeChildTys).zip allIns) =
            extraInsEval ctx A.absId extraIn (appliedTable ++ (A.allInSlotData ctx.edgeChildTys).zip argsForA) := by
          refine extraInsEval_congr_table ctx A.absId fun p _ => ?_
          dsimp only [extractChildVals]; refine List.map_congr_left fun x hx => ?_
          obtain ⟨i, _, rfl⟩ := List.mem_mapIdx.mp hx
          exact htable_lk appliedTable p.1 A.absId i _
        rw [← hex_eq]; iexact HexIn
      ihave Hpsi' : absProjShrInputs (GF := GF) γt S_sym A.projs $$ [Hpsi]
      · rw [hprojs]; iapply (absProjShrInputs_splitProjLoans hsplit).mp; iexact Hpsi
      imod Hfun $$ %argsForA %nestedIns %Φ_panic %Ψ %ls_in %⟨hlen_res, hnd_ls, hcov_in⟩
        Hwp_a Hmut' Hpmi_A Hpend' Hch' HchShr Hpmh' Hres' HexIn' HexShrIn Hshr Hraw' Hpsh' Hpsi' with
        ⟨%allOuts, %ls_out, %⟨hlen_out, hnd_out, hcov_out⟩, HΨ, Hout, Hpmo, Hpend_out,
          HresLoan, Hrem, HremShr, Hshr_out, Hpso, Hextra, HextraShr⟩
      imodintro; iexists allOuts, ls_out
      isplitl []; · ipureintro; exact ⟨by rw [hall_out_eq]; exact hlen_out, hnd_out, hcov_out⟩
      iframe HΨ HremShr Hshr_out HextraShr
      isplitl [Hout]
      · rw [hall_out_eq, hnumBor_eq, ← hbor_tys]; iexact Hout
      isplitl [Hpmo]
      · rw [hall_out_eq, hnumOut_eq, hnumBor_eq]
        rw [absProjMutOutputs_congr_mid_loans (m₀ := [.projLoans σ τ₁ R₁, .projLoans σ τ₂ R₂]) (m₁ := [.projLoans σ τ Rs])
          (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, _root_.or_false] at hp; rcases hp with rfl | rfl <;> rfl)
          (by intro p hp; rw [List.mem_singleton] at hp; subst hp; rfl)]
        rw [← hprojs]; iexact Hpmo
      isplitl [Hpend_out]
      · rw [hall_out_eq, hnumOut_eq]
        rw [absPendingProjOutputs_congr_table_sp hctx (htable_lk appliedTable)]
        rw [absPendingProjOutputs_congr_mid (m₀ := [.projLoans σ τ₁ R₁, .projLoans σ τ₂ R₂]) (m₁ := [.projLoans σ τ Rs])
          (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, _root_.or_false] at hp; rcases hp with rfl | rfl <;> rfl)
          (by intro p hp; rw [List.mem_singleton] at hp; subst hp; rfl)]
        rw [← hprojs]; iexact Hpend_out
      isplitl [HresLoan]
      · rw [htake_mut, ← hmut_tys]; iexact HresLoan
      isplitl [Hrem]
      · rw [hall_out_eq]; iexact Hrem
      isplitl [Hpso]
      · rw [absProjShrOutputs_congr_mid_loans (m₀ := [.projLoans σ τ₁ R₁, .projLoans σ τ₂ R₂]) (m₁ := [.projLoans σ τ Rs])
          (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, _root_.or_false] at hp; rcases hp with rfl | rfl <;> rfl)
          (by intro p hp; rw [List.mem_singleton] at hp; subst hp; rfl)]
        rw [← hprojs]; iexact Hpso
      · rw [hall_out_eq]; iexact Hextra

private theorem ownAbsEntryNested_splitProjBorrows {hlc : HasLC} {GF : BundledGFunctors}
    {Eff : LeanDev.ITree.Effect} [LLBC.Iris.LLBCGS hlc GF]
    [LeanDev.ITree.Iris.HasMagicSpecs GF Eff]
    {γt : LLBC.ThreadId} {M : CoPset} {L : Loan → LLBC.Loan} {S : ShrCtx} {S_sym : SymCtx} {ρ : SemEnv Eff}
    {ctx : NestedResCtx GF} {q_req f_out : FracMap}
    {A : RegionAbs} {σ : SymId} {τ τ₁ τ₂ : Ty} {Rs R₁ R₂ : List RegionVar} {pre suf : List AbsProj}
    {extraOuts extraIn : List (AbsId × (List DataVal → IProp GF))}
    {extraShrOuts extraShrIn : List (AbsId × IProp GF)}
    (hprojs : A.projs = pre ++ [.projBorrows σ τ Rs] ++ suf)
    (hsplit : isProjMaskSplit τ Rs τ₁ R₁ τ₂ R₂ = Bool.true)
    (hnr : τ.noRawPtrRegions = Bool.true)
    (hflat : τ.flatMut = Bool.true)
    (hnd_out_A : A.outSlotData.Nodup)
    (hnd_out_A' : ({ A with projs := pre ++ [.projBorrows σ τ₁ R₁, .projBorrows σ τ₂ R₂] ++ suf } : RegionAbs).outSlotData.Nodup)
    (hnd_pendOut : A.pendingProjBorrowsData.Nodup)
    (hneR : R₁ ≠ R₂)
    (hlocalFresh : ∀ p ∈ pre ++ suf, p.isProjBorrows = Bool.true → p.symId = σ → p.regions ≠ R₁ ∧ p.regions ≠ R₂)
    {v_back : BackClosure Eff} (hvb_look : ρ.getBack A.absId = some v_back) :
    let A' : RegionAbs := { A with projs := pre ++ [.projBorrows σ τ₁ R₁, .projBorrows σ τ₂ R₂] ++ suf }
    let outSlots := A.outSlotData ++ A.pendingProjBorrowsData
    let outSlots' := A'.outSlotData ++ A'.pendingProjBorrowsData
    let v_back' : BackClosure Eff := fun inVals =>
      LeanDev.ITree.ITree.bind (v_back inVals) fun outVals =>
        let outTable := outSlots.zip outVals
        let splitRes : Option (List ((SlotKey × DataTy) × DataVal)) :=
          match giveBackDataTy? Rs τ with
          | none => some []
          | some dty =>
            let d := lookupSlotDataVal outTable (.symProj σ Rs, dty)
            (splitGB R₁ R₂ τ₁ τ₂ τ d).map fun (d₁, d₂) =>
              let t₁ := match giveBackDataTy? R₁ τ₁ with
                | some dty₁ => [((SlotKey.symProj σ R₁, dty₁), d₁)]
                | none => []
              let t₂ := match giveBackDataTy? R₂ τ₂ with
                | some dty₂ => [((SlotKey.symProj σ R₂, dty₂), d₂)]
                | none => []
              t₁ ++ t₂
        match splitRes with
        | none => LeanDev.ITree.ITree.ub
        | some extraOut =>
          let outVals' := outSlots'.map (lookupSlotDataVal (extraOut ++ outTable)) ++ outVals.drop outSlots.length
          LeanDev.ITree.ITree.ret outVals'
    let ρ' := ρ.setBack A.absId v_back'
    OwnAbsEntryNested (GF := GF) γt M L S S_sym ρ ctx q_req f_out A extraOuts extraIn extraShrOuts extraShrIn ⊢
      OwnAbsEntryNested γt M L S S_sym ρ' ctx q_req f_out A' extraOuts extraIn extraShrOuts extraShrIn := by
  intro A' outSlots outSlots' v_back' ρ'
  have hpl_eq : A'.projLoansData = A.projLoansData := by
    dsimp only [RegionAbs.projLoansData, A']; rw [hprojs]
    simp only [List.filterMap_append, List.filterMap_cons, List.filterMap_nil,
      AbsProj.projLoansSlotData?]
  have hppl_eq : A'.pendingProjLoansData = A.pendingProjLoansData := by
    dsimp only [RegionAbs.pendingProjLoansData, A']; rw [hprojs]
    simp only [List.filterMap_append, List.filterMap_cons, List.filterMap_nil,
      AbsProj.pendingProjLoansSlotData?]
  have hppb_eq : A'.pendingProjBorrowsData = A.pendingProjBorrowsData := by
    dsimp only [RegionAbs.pendingProjBorrowsData, A']; rw [hprojs]
    simp only [List.filterMap_append, List.filterMap_cons, List.filterMap_nil,
      AbsProj.pendingProjBorrowsSlotData?]
  have hin_sd_eq : A'.inSlotData = A.inSlotData := by
    dsimp only [RegionAbs.inSlotData]; rw [hpl_eq]; rfl
  have hall_in_eq : A'.allInSlotData ctx.edgeChildTys = A.allInSlotData ctx.edgeChildTys := by
    dsimp only [RegionAbs.allInSlotData]; rw [hin_sd_eq, hppl_eq]; rfl
  have hnumLoans_eq : A'.numLoansMut = A.numLoansMut := rfl
  have hnumIn_eq : A'.numInSlots = A.numInSlots := by
    rw [RegionAbs.numInSlots_eq, RegionAbs.numInSlots_eq]
    exact congrArg (A.numLoansMut + ·) (congrArg List.length hpl_eq)
  have hnumBor_A : A.numBorrowsMut = A.numBorrowsMutI := by
    simp [RegionAbs.numBorrowsMut, RegionAbs.numBorrowsMutI, RegionAbs.borrowsMutI, List.length_flatMap]
  have hnumBor_A' : A'.numBorrowsMut = A.numBorrowsMut := rfl
  have hwaits_eq : A'.waitsOn = A.waitsOn := rfl
  have hmut_tys : regionAbsLoanMutTys A' = regionAbsLoanMutTys A := rfl
  have hbor_tys : regionAbsBorrowMutTys A' = regionAbsBorrowMutTys A := rfl
  have htop_eq : ∀ ℓ, A'.containsTopBorrowShrRes ℓ = A.containsTopBorrowShrRes ℓ := fun _ => rfl
  have hclshr_eq : ∀ ℓ, A'.containsLoanShr ℓ = A.containsLoanShr ℓ := fun _ => rfl
  have hnoPure_eq : A'.noPureShr = A.noPureShr := rfl
  have hisStatic : A'.isStatic = A.isStatic := rfl
  dsimp only [OwnAbsEntryNested, InterpAbsNested]
  rw [hisStatic]
  cases hsA : A.isStatic <;> simp only [Bool.false_eq_true, ↓reduceIte]
  rotate_left
  · iintro ⟨_, %v_back₀, _, _, _, %hwfA, _⟩
    exfalso; rw [((RegionAbs.staticWF_iff A).mp hwfA).1] at hprojs; simp at hprojs
  iintro ⟨#HagA, %v_back₀, %rawHeld, %appliedTable, %projShrHeld, %projMutHeld, %resHeld,
    ⟨%hvb, %hq_req, %hdisj, %hexIn⟩, Hraw, Hpsh, Hpmh, Hres, %hf_out, Hboth⟩
  have hvb_eq : v_back₀ = v_back := Option.some.inj (hvb.symm.trans hvb_look)
  subst hvb_eq
  isplitl []; · iexact HagA
  iexists v_back', rawHeld, appliedTable, projShrHeld, projMutHeld, resHeld
  isplitl []
  · ipureintro; refine ⟨by simp [A', ρ'], ?_, hdisj, hexIn⟩
    intro ℓ hq; rw [hclshr_eq]; exact hq_req ℓ hq
  iframe Hraw Hpsh Hpmh Hres
  isplitl []
  · ipureintro; intro ℓ; rw [htop_eq]; exact hf_out ℓ
  isplit
  · icases BI.and_elim_l $$ Hboth with Hrel
    iintro %hp %ls_in %hnd_ls Hshr Hraw' Hpsh' Hpsi Hpend_s Hch_s HexShrIn
    ihave Hpsi0 : absProjShrInputs (GF := GF) γt S_sym A.projs $$ [Hpsi]
    · rw [hprojs]
      rw [absProjShrInputs_congr_mid_borrows (m₀ := [.projBorrows σ τ Rs]) (m₁ := [.projBorrows σ τ₁ R₁, .projBorrows σ τ₂ R₂])
        (by intro p hp; rw [List.mem_singleton] at hp; subst hp; rfl)
        (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, _root_.or_false] at hp; rcases hp with rfl | rfl <;> rfl)]
      iexact Hpsi
    ihave Hpend_s0 : absPendingProjShrInputs (GF := GF) γt ctx A.projs $$ [Hpend_s]
    · rw [hprojs]
      rw [absPendingProjShrInputs_congr_mid (m₀ := [.projBorrows σ τ Rs]) (m₁ := [.projBorrows σ τ₁ R₁, .projBorrows σ τ₂ R₂])
        (by intro p hp; rw [List.mem_singleton] at hp; subst hp; rfl)
        (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, _root_.or_false] at hp; rcases hp with rfl | rfl <;> rfl)]
      iexact Hpend_s
    imod Hrel $$ %hp %ls_in %hnd_ls Hshr Hraw' Hpsh' Hpsi0 Hpend_s0 Hch_s HexShrIn with
      ⟨%ls_out, %hls_out, Hshr_out, Hpso, Hpend_so, Hch_so, HexShrOut⟩
    imodintro; iexists ls_out
    isplitl []; · ipureintro; exact hls_out
    iframe Hshr_out Hch_so HexShrOut
    isplitl [Hpso]
    · irevert Hpso; rw [hprojs]; iintro Hpso
      iapply (absProjShrOutputs_splitProjBorrows hsplit).mpr; iexact Hpso
    · rw [absPendingProjShrOutputs_congr_mid (m₀ := [.projBorrows σ τ₁ R₁, .projBorrows σ τ₂ R₂]) (m₁ := [.projBorrows σ τ Rs])
        (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, _root_.or_false] at hp; rcases hp with rfl | rfl <;> rfl)
        (by intro p hp; rw [List.mem_singleton] at hp; subst hp; rfl)]
      rw [← hprojs]; iexact Hpend_so
  · icases BI.and_elim_r $$ Hboth with Hfun
    iintro %allIns %nestedIns %Φ_panic %Ψ %ls_in ⟨%hlen, %hnd_ls, %hcov_in⟩
      Hwp Hmut Hpmi Hpend Hch HchShr Hpmh' Hres' HexIn HexShrIn Hshr Hraw' Hpsh' Hpsi
    let Ψ_mid : List DataVal → IProp GF := fun outVals =>
      LeanDev.ITree.Iris.wpMWithFail (E := Eff) M Φ_panic
        (let outTable := outSlots.zip outVals
         let splitRes : Option (List ((SlotKey × DataTy) × DataVal)) :=
           match giveBackDataTy? Rs τ with
           | none => some []
           | some dty =>
             let d := lookupSlotDataVal outTable (.symProj σ Rs, dty)
             (splitGB R₁ R₂ τ₁ τ₂ τ d).map fun (d₁, d₂) =>
               let t₁ := match giveBackDataTy? R₁ τ₁ with
                 | some dty₁ => [((SlotKey.symProj σ R₁, dty₁), d₁)]
                 | none => []
               let t₂ := match giveBackDataTy? R₂ τ₂ with
                 | some dty₂ => [((SlotKey.symProj σ R₂, dty₂), d₂)]
                 | none => []
               t₁ ++ t₂
         match splitRes with
         | none => LeanDev.ITree.ITree.ub
         | some extraOut =>
           let outVals' := outSlots'.map (lookupSlotDataVal (extraOut ++ outTable)) ++ outVals.drop outSlots.length
           LeanDev.ITree.ITree.ret outVals') Ψ
    irevert Hwp
    dsimp only [v_back', LeanDev.ITree.Iris.wpMWithFail]
    rw [LeanDev.ITree.Iris.wpWithFail_bind_eq]
    iintro Hwp_old
    ihave Hmut' : absMutLoanInputsNested (GF := GF) γt L (regionAbsLoanMutTys A) (allIns.take A.numLoansMut) nestedIns $$ [Hmut]
    · rw [← hmut_tys, ← hnumLoans_eq]; iexact Hmut
    ihave Hpmi' : absProjMutInputs (GF := GF) γt S_sym A.projs ((allIns.drop A.numLoansMut).take A.projLoansData.length) $$ [Hpmi]
    · rw [← hnumLoans_eq, ← hpl_eq, hprojs]
      rw [absProjMutInputs_congr_mid_borrows (m₀ := [.projBorrows σ τ Rs]) (m₁ := [.projBorrows σ τ₁ R₁, .projBorrows σ τ₂ R₂])
        (by intro p hp; rw [List.mem_singleton] at hp; subst hp; rfl)
        (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, _root_.or_false] at hp; rcases hp with rfl | rfl <;> rfl)]
      iexact Hpmi
    ihave Hpend' : absPendingProjInputs (GF := GF) γt ctx A.projs ((allIns.drop A.numInSlots).take A.pendingProjLoansData.length) $$ [Hpend]
    · rw [← hnumIn_eq, ← hppl_eq, hprojs]
      rw [absPendingProjInputs_congr_mid (m₀ := [.projBorrows σ τ Rs]) (m₁ := [.projBorrows σ τ₁ R₁, .projBorrows σ τ₂ R₂])
        (by intro p hp; rw [List.mem_singleton] at hp; subst hp; rfl)
        (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, _root_.or_false] at hp; rcases hp with rfl | rfl <;> rfl)]
      iexact Hpend
    ihave Hch' : absChildOutInputs (GF := GF) ctx A.absId A.waitsOn (allIns.drop (A.numInSlots + A.pendingProjLoansData.length)) $$ [Hch]
    · rw [← hnumIn_eq, ← hppl_eq]; iexact Hch
    ihave HexIn' : extraInsEval (GF := GF) ctx A.absId extraIn (appliedTable ++ (A.allInSlotData ctx.edgeChildTys).zip allIns) $$ [HexIn]
    · rw [← hall_in_eq]; iexact HexIn
    ihave Hpsi' : absProjShrInputs (GF := GF) γt S_sym A.projs $$ [Hpsi]
    · rw [hprojs]
      rw [absProjShrInputs_congr_mid_borrows (m₀ := [.projBorrows σ τ Rs]) (m₁ := [.projBorrows σ τ₁ R₁, .projBorrows σ τ₂ R₂])
        (by intro p hp; rw [List.mem_singleton] at hp; subst hp; rfl)
        (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, _root_.or_false] at hp; rcases hp with rfl | rfl <;> rfl)]
      iexact Hpsi
    imod Hfun $$ %allIns %nestedIns %Φ_panic %Ψ_mid %ls_in %⟨by rw [← hall_in_eq]; exact hlen, hnd_ls, hcov_in⟩
      Hwp_old Hmut' Hpmi' Hpend' Hch' HchShr Hpmh' Hres' HexIn' HexShrIn Hshr Hraw' Hpsh' Hpsi' with
      ⟨%outVals, %ls_out, ⟨%hlen_out, %hnd_out, %hcov_out⟩, HΨ_mid, Hout, Hpmo, Hpend_out,
        HresLoan, Hrem, HremShr, Hshr_out, Hpso, Hextra, HextraShr⟩
    have hlook := splitProjBorrows_table_lookups (tailLen := (ctx.childTys A.absId).length) hprojs hsplit
      hnd_out_A hnd_out_A' hnd_pendOut hneR hlocalFresh hlen_out
    change _ ∧ _ at hlook
    let outTable := outSlots.zip outVals
    let preB := pre.filterMap AbsProj.projBorrowsSlotData?
    let midB := [AbsProj.projBorrows σ τ Rs].filterMap AbsProj.projBorrowsSlotData?
    let outProj := (outVals.drop A.numBorrowsMut).take A.projBorrowsData.length
    let hvs_mid := (outProj.drop preB.length).take midB.length
    have hd_eq : (match giveBackDataTy? Rs τ with
        | some dty => lookupSlotDataVal outTable (.symProj σ Rs, dty)
        | none => .lit .unit) =
        (match giveBackDataTy? Rs τ with
        | some _ => hvs_mid.headD (.lit .unit)
        | none => .lit .unit) := hlook.1
    have hout_len_all : outProj.length = (List.filterMap AbsProj.projBorrowsSlotData? (pre ++ [AbsProj.projBorrows σ τ Rs] ++ suf)).length := by
      have h_le : A.numBorrowsMut + A.projBorrowsData.length ≤ outVals.length := by
        rw [hlen_out, RegionAbs.allOutSlotData]
        have h1 : A.outSlotData.length = A.numBorrowsMut + A.projBorrowsData.length := by
          rw [RegionAbs.outSlotData, List.length_append, List.length_map, RegionAbs.borrowsMutData_length]
        rw [← h1]; simp only [List.length_append]; omega
      dsimp only [outProj]
      rw [List.length_take_of_le (by rw [List.length_drop]; omega)]
      dsimp only [RegionAbs.projBorrowsData]; rw [hprojs]
    have hvm_len : hvs_mid.length = midB.length := by
      have hA_proj_len : (List.filterMap AbsProj.projBorrowsSlotData? (pre ++ [AbsProj.projBorrows σ τ Rs] ++ suf))
          = preB ++ midB ++ suf.filterMap AbsProj.projBorrowsSlotData? := by
        simp only [preB, midB, List.filterMap_append]
      rw [hA_proj_len, List.length_append, List.length_append] at hout_len_all
      dsimp only [hvs_mid]; rw [List.length_take_of_le (by rw [List.length_drop]; omega)]
    have hpmo_split := absProjMutOutputs_of_split (GF := GF) (γt := γt) (S_sym := S_sym)
      (pre := pre) (mid := [.projBorrows σ τ Rs]) (suf := suf) hout_len_all
    have hpmo_slice : ((outVals.take A.allOutSlotData.length).take A.numOutSlots).drop A.numBorrowsMut = outProj := by
      have h1 : A.numOutSlots ≤ A.allOutSlotData.length := by
        rw [RegionAbs.allOutSlotData, List.length_append, RegionAbs.numOutSlots_eq, RegionAbs.outSlotData_length]
        dsimp only [RegionAbs.projBorrowsData]
        omega
      rw [List.take_take, Nat.min_eq_left h1, List.drop_take]
      have h2 : A.numOutSlots - A.numBorrowsMut = A.projBorrowsData.length := by
        rw [RegionAbs.numOutSlots_eq]; dsimp only [RegionAbs.projBorrowsData]; omega
      rw [h2]
    irevert Hpmo; rw [hpmo_slice, hprojs]; iintro Hpmo
    ihave Hpmo_3 := hpmo_split.mp $$ Hpmo
    icases Hpmo_3 with ⟨Hpmo_pre, Hpmo_mid, Hpmo_suf⟩
    ihave Hpmo_res := absProjMutOutputs_splitProjBorrows_mid (GF := GF) hsplit hnr hflat hvm_len $$ Hpmo_mid
    cases hrs : giveBackDataTy? Rs τ with
    | none =>
      irevert Hpmo_res; dsimp only; iintro ⟨%hmid_nil, Hpmo_mid'⟩
      have hextra : (match giveBackDataTy? Rs τ with
          | none => ([] : List ((SlotKey × DataTy) × DataVal)) = [] ∧ ([] : List DataVal) = []
          | some _ => ∃ d₁ d₂ : DataVal,
            let t₁ := match giveBackDataTy? R₁ τ₁ with | some dty₁ => [((SlotKey.symProj σ R₁, dty₁), d₁)] | none => []
            let t₂ := match giveBackDataTy? R₂ τ₂ with | some dty₂ => [((SlotKey.symProj σ R₂, dty₂), d₂)] | none => []
            let m₁ := match giveBackDataTy? R₁ τ₁ with | some _ => [d₁] | none => []
            let m₂ := match giveBackDataTy? R₂ τ₂ with | some _ => [d₂] | none => []
            ([] : List ((SlotKey × DataTy) × DataVal)) = t₁ ++ t₂ ∧ ([] : List DataVal) = m₁ ++ m₂) := by
        rw [hrs]; exact ⟨rfl, rfl⟩
      obtain ⟨hlen_res, htake_bor, hdrop_proj, hdrop_pend, hdrop_tail⟩ := hlook.2 [] [] hextra
      let outVals' := outSlots'.map (lookupSlotDataVal ([] ++ outTable)) ++ outVals.drop outSlots.length
      irevert HΨ_mid
      dsimp only [Ψ_mid]
      rw [hrs]
      dsimp only [LeanDev.ITree.Iris.wpMWithFail]
      rw [LeanDev.ITree.Iris.wpWithFail_ret]
      iintro HΨ_mid; imod HΨ_mid with HΨ
      imodintro; iexists outVals', ls_out
      isplitl []; · ipureintro; exact ⟨hlen_res, hnd_out, hcov_out⟩
      iframe HΨ HremShr Hshr_out HextraShr
      isplitl [Hout]
      · rw [htake_bor, ← hbor_tys]; iexact Hout
      isplitl [Hpmo_pre Hpmo_mid' Hpmo_suf]
      · have hA'_proj_len : (outProj.take preB.length ++ [] ++ outProj.drop (preB.length + midB.length)).length =
            (List.filterMap AbsProj.projBorrowsSlotData? (pre ++ [AbsProj.projBorrows σ τ₁ R₁, AbsProj.projBorrows σ τ₂ R₂] ++ suf)).length := by
          have hlen_pre : (outProj.take preB.length).length = preB.length := by
            rw [List.length_take_of_le]; rw [hout_len_all, List.filterMap_append, List.filterMap_append]; simp [preB]
          have hlen_suf : (outProj.drop (preB.length + midB.length)).length = (suf.filterMap AbsProj.projBorrowsSlotData?).length := by
            rw [List.length_drop, hout_len_all, List.filterMap_append, List.filterMap_append]
            simp only [List.length_append]; dsimp only [preB, midB]; omega
          have hnone := (giveBackDataTy?_none_of_isProjMaskSplit hsplit).mp hrs
          have hm0 : ([AbsProj.projBorrows σ τ₁ R₁, AbsProj.projBorrows σ τ₂ R₂].filterMap AbsProj.projBorrowsSlotData?).length = 0 := by
            simp [AbsProj.projBorrowsSlotData?, hnone.1, hnone.2]
          rw [List.length_append, List.length_append, hlen_pre, hlen_suf, List.length_nil,
            List.filterMap_append, List.filterMap_append, List.length_append, List.length_append, hm0]
        rw [hdrop_proj]
        iapply (absProjMutOutputs_of_split (GF := GF) (γt := γt) (S_sym := S_sym)
          (pre := pre) (mid := [.projBorrows σ τ₁ R₁, .projBorrows σ τ₂ R₂]) (suf := suf) hA'_proj_len).mpr
        have hl : (outProj.take preB.length).length = preB.length := by
          rw [List.length_take_of_le]; rw [hout_len_all, List.filterMap_append, List.filterMap_append]; simp [preB]
        have hnone := (giveBackDataTy?_none_of_isProjMaskSplit hsplit).mp hrs
        have hm0 : ([AbsProj.projBorrows σ τ₁ R₁, AbsProj.projBorrows σ τ₂ R₂].filterMap AbsProj.projBorrowsSlotData?).length = 0 := by
          simp [AbsProj.projBorrowsSlotData?, hnone.1, hnone.2]
        have hp_take : (outProj.take preB.length ++ [] ++ outProj.drop (preB.length + midB.length)).take preB.length =
            outProj.take preB.length := by
          rw [List.append_assoc, List.take_append_of_le_length (Nat.le_of_eq hl.symm), List.take_of_length_le (Nat.le_of_eq hl)]
        have hm_mid : ((outProj.take preB.length ++ [] ++ outProj.drop (preB.length + midB.length)).drop preB.length).take
            ([AbsProj.projBorrows σ τ₁ R₁, AbsProj.projBorrows σ τ₂ R₂].filterMap AbsProj.projBorrowsSlotData?).length = [] := by
          rw [hm0, List.take_zero]
        have hs_drop : (outProj.take preB.length ++ [] ++ outProj.drop (preB.length + midB.length)).drop
            (preB.length + ([AbsProj.projBorrows σ τ₁ R₁, AbsProj.projBorrows σ τ₂ R₂].filterMap AbsProj.projBorrowsSlotData?).length) =
            outProj.drop (preB.length + midB.length) := by
          rw [hm0, Nat.add_zero, List.append_nil, List.drop_append,
            List.drop_of_length_le (Nat.le_of_eq hl), List.nil_append, hl, Nat.sub_self, List.drop_zero]
        rw [hp_take, hm_mid, hs_drop]
        isplitl [Hpmo_pre]; · iexact Hpmo_pre
        isplitl [Hpmo_mid']; · iexact Hpmo_mid'
        iexact Hpmo_suf
      isplitl [Hpend_out]
      · rw [hdrop_pend, hall_in_eq]
        rw [absPendingProjOutputs_congr_mid (m₀ := [.projBorrows σ τ₁ R₁, .projBorrows σ τ₂ R₂]) (m₁ := [.projBorrows σ τ Rs])
          (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, _root_.or_false] at hp; rcases hp with rfl | rfl <;> rfl)
          (by intro p hp; rw [List.mem_singleton] at hp; subst hp; rfl)]
        iexact Hpend_out
      isplitl [HresLoan]
      · rw [← hnumLoans_eq, ← hmut_tys]; iexact HresLoan
      isplitl [Hrem]
      · rw [hdrop_tail]; iexact Hrem
      isplitl [Hpso]
      · iapply (absProjShrOutputs_splitProjBorrows hsplit).mpr; iexact Hpso
      · rw [hdrop_tail]; iexact Hextra
    | some dty =>
      irevert Hpmo_res; dsimp only; iintro ⟨%d₁, %d₂, %hsp, Hpmo_mid'⟩
      have hd_lk : lookupSlotDataVal outTable (.symProj σ Rs, dty) = hvs_mid.headD (.lit .unit) := by
        have := hd_eq; rw [hrs] at this; exact this
      have hsp' : splitGB R₁ R₂ τ₁ τ₂ τ (lookupSlotDataVal outTable (.symProj σ Rs, dty)) = some (d₁, d₂) := by
        rw [hd_lk]; exact hsp
      let t₁ := match giveBackDataTy? R₁ τ₁ with | some dty₁ => [((SlotKey.symProj σ R₁, dty₁), d₁)] | none => []
      let t₂ := match giveBackDataTy? R₂ τ₂ with | some dty₂ => [((SlotKey.symProj σ R₂, dty₂), d₂)] | none => []
      let m₁ := match giveBackDataTy? R₁ τ₁ with | some _ => [d₁] | none => []
      let m₂ := match giveBackDataTy? R₂ τ₂ with | some _ => [d₂] | none => []
      have hextra : (match giveBackDataTy? Rs τ with
          | none => t₁ ++ t₂ = [] ∧ m₁ ++ m₂ = []
          | some _ => ∃ (d₁' d₂' : DataVal),
            let t₁' := match giveBackDataTy? R₁ τ₁ with | some dty₁ => [((SlotKey.symProj σ R₁, dty₁), d₁')] | none => []
            let t₂' := match giveBackDataTy? R₂ τ₂ with | some dty₂ => [((SlotKey.symProj σ R₂, dty₂), d₂')] | none => []
            let m₁' := match giveBackDataTy? R₁ τ₁ with | some _ => [d₁'] | none => []
            let m₂' := match giveBackDataTy? R₂ τ₂ with | some _ => [d₂'] | none => []
            t₁ ++ t₂ = t₁' ++ t₂' ∧ m₁ ++ m₂ = m₁' ++ m₂') := by
        rw [hrs]; exact ⟨d₁, d₂, rfl, rfl⟩
      obtain ⟨hlen_res, htake_bor, hdrop_proj, hdrop_pend, hdrop_tail⟩ := hlook.2 (t₁ ++ t₂) (m₁ ++ m₂) hextra
      let outVals' := outSlots'.map (lookupSlotDataVal ((t₁ ++ t₂) ++ outTable)) ++ outVals.drop outSlots.length
      irevert HΨ_mid
      dsimp only [Ψ_mid]
      dsimp only [outTable] at hsp'
      rw [hrs]
      dsimp only
      rw [hsp']
      dsimp only [LeanDev.ITree.Iris.wpMWithFail, Option.map]
      rw [LeanDev.ITree.Iris.wpWithFail_ret]
      iintro HΨ_mid; imod HΨ_mid with HΨ
      imodintro; iexists outVals', ls_out
      isplitl []; · ipureintro; exact ⟨hlen_res, hnd_out, hcov_out⟩
      iframe HΨ HremShr Hshr_out HextraShr
      isplitl [Hout]
      · rw [htake_bor, ← hbor_tys]; iexact Hout
      isplitl [Hpmo_pre Hpmo_mid' Hpmo_suf]
      · have hm_len : (m₁ ++ m₂).length = ([AbsProj.projBorrows σ τ₁ R₁, AbsProj.projBorrows σ τ₂ R₂].filterMap AbsProj.projBorrowsSlotData?).length := by
          cases h1 : giveBackDataTy? R₁ τ₁ <;> cases h2 : giveBackDataTy? R₂ τ₂ <;>
            simp [m₁, m₂, AbsProj.projBorrowsSlotData?, h1, h2]
        have hA'_proj_len : (outProj.take preB.length ++ (m₁ ++ m₂) ++ outProj.drop (preB.length + midB.length)).length =
            (List.filterMap AbsProj.projBorrowsSlotData? (pre ++ [AbsProj.projBorrows σ τ₁ R₁, AbsProj.projBorrows σ τ₂ R₂] ++ suf)).length := by
          have hlen_pre : (outProj.take preB.length).length = preB.length := by
            rw [List.length_take_of_le]; rw [hout_len_all, List.filterMap_append, List.filterMap_append]; simp [preB]
          have hlen_suf : (outProj.drop (preB.length + midB.length)).length = (suf.filterMap AbsProj.projBorrowsSlotData?).length := by
            rw [List.length_drop, hout_len_all, List.filterMap_append, List.filterMap_append]
            simp only [List.length_append]; dsimp only [preB, midB]; omega
          rw [List.length_append, List.length_append, hlen_pre, hlen_suf, hm_len,
            List.filterMap_append, List.filterMap_append, List.length_append, List.length_append]
        rw [hdrop_proj]
        iapply (absProjMutOutputs_of_split (GF := GF) (γt := γt) (S_sym := S_sym)
          (pre := pre) (mid := [.projBorrows σ τ₁ R₁, .projBorrows σ τ₂ R₂]) (suf := suf) hA'_proj_len).mpr
        have hl : (outProj.take preB.length).length = preB.length := by
          rw [List.length_take_of_le]; rw [hout_len_all, List.filterMap_append, List.filterMap_append]; simp [preB]
        have hp_take : (outProj.take preB.length ++ (m₁ ++ m₂) ++ outProj.drop (preB.length + midB.length)).take preB.length =
            outProj.take preB.length := by
          rw [List.append_assoc, List.take_append_of_le_length (Nat.le_of_eq hl.symm), List.take_of_length_le (Nat.le_of_eq hl)]
        have hdrop_pre : (outProj.take preB.length ++ (m₁ ++ m₂) ++ outProj.drop (preB.length + midB.length)).drop preB.length =
            (m₁ ++ m₂) ++ outProj.drop (preB.length + midB.length) := by
          rw [List.append_assoc, List.drop_append,
            List.drop_of_length_le (Nat.le_of_eq hl), List.nil_append, hl, Nat.sub_self, List.drop_zero]
        have hm_mid : ((outProj.take preB.length ++ (m₁ ++ m₂) ++ outProj.drop (preB.length + midB.length)).drop preB.length).take
            ([AbsProj.projBorrows σ τ₁ R₁, AbsProj.projBorrows σ τ₂ R₂].filterMap AbsProj.projBorrowsSlotData?).length = m₁ ++ m₂ := by
          rw [hdrop_pre, ← hm_len, List.take_left]
        have hs_drop : (outProj.take preB.length ++ (m₁ ++ m₂) ++ outProj.drop (preB.length + midB.length)).drop
            (preB.length + ([AbsProj.projBorrows σ τ₁ R₁, AbsProj.projBorrows σ τ₂ R₂].filterMap AbsProj.projBorrowsSlotData?).length) =
            outProj.drop (preB.length + midB.length) := by
          rw [← hm_len, ← List.drop_drop, hdrop_pre, List.drop_left]
        rw [hp_take, hm_mid, hs_drop]
        isplitl [Hpmo_pre]; · iexact Hpmo_pre
        isplitl [Hpmo_mid']
        · irevert Hpmo_mid'
          cases h1 : giveBackDataTy? R₁ τ₁ <;> cases h2 : giveBackDataTy? R₂ τ₂ <;>
            simp [m₁, m₂, h1, h2]
          all_goals (iintro H; iexact H)
        iexact Hpmo_suf
      isplitl [Hpend_out]
      · rw [hdrop_pend, hall_in_eq]
        rw [absPendingProjOutputs_congr_mid (m₀ := [.projBorrows σ τ₁ R₁, .projBorrows σ τ₂ R₂]) (m₁ := [.projBorrows σ τ Rs])
          (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, _root_.or_false] at hp; rcases hp with rfl | rfl <;> rfl)
          (by intro p hp; rw [List.mem_singleton] at hp; subst hp; rfl)]
        iexact Hpend_out
      isplitl [HresLoan]
      · rw [← hnumLoans_eq, ← hmut_tys]; iexact HresLoan
      isplitl [Hrem]
      · rw [hdrop_tail]; iexact Hrem
      isplitl [Hpso]
      · iapply (absProjShrOutputs_splitProjBorrows hsplit).mpr; iexact Hpso
      · rw [hdrop_tail]; iexact Hextra

end SplitProjEntry

/-! ## Section 3: Top-Level `StateRelITree` Split-Projector Soundness Theorems -/

section SplitProjTop

private theorem ownAbsListNested_updateAbsProjs_sp {hlc : HasLC} {GF : BundledGFunctors}
    {Eff : LeanDev.ITree.Effect} [LLBC.Iris.LLBCGS hlc GF]
    [LeanDev.ITree.Iris.HasMagicSpecs GF Eff]
    {γt : LLBC.ThreadId} {M : CoPset}
    {L : Loan → LLBC.Loan} {S : ShrCtx} {S_sym : SymCtx} {ρ : SemEnv Eff}
    {ctx : NestedResCtx GF} {fracsReq fracsOut : AbsId → FracMap}
    {abs : List RegionAbs} {A : RegionAbs} {projs' : List AbsProj}
    {extraOutsOf extraInOf : AbsId → List (AbsId × (List DataVal → IProp GF))}
    {extraShrOutsOf extraShrInOf : AbsId → List (AbsId × IProp GF)}
    (hnodup : (abs.map RegionAbs.absId).Nodup)
    (hmem : A ∈ abs) :
    OwnAbsListNested (GF := GF) γt M L S S_sym ρ ctx fracsReq fracsOut
        (abs.map (fun B => if B.absId == A.absId then { B with projs := projs' } else B))
        extraOutsOf extraInOf extraShrOutsOf extraShrInOf ⊣⊢
      OwnAbsEntryNested γt M L S S_sym ρ ctx (fracsReq A.absId) (fracsOut A.absId)
        { A with projs := projs' } (extraOutsOf A.absId) (extraInOf A.absId)
        (extraShrOutsOf A.absId) (extraShrInOf A.absId) ∗
      OwnAbsListNested γt M L S S_sym ρ ctx fracsReq fracsOut
        (abs.filter (fun B => B.absId != A.absId)) extraOutsOf extraInOf
        extraShrOutsOf extraShrInOf := by
  induction abs with
  | nil => cases hmem
  | cons B rest ih =>
    simp only [List.map_cons, List.nodup_cons] at hnodup
    rcases hnodup with ⟨hnot, hnodup_rest⟩
    rcases List.mem_cons.mp hmem with rfl | hmem_rest
    · have hfilt : rest.filter (fun C => C.absId != A.absId) = rest :=
        List.filter_eq_self.mpr fun C hC =>
          bne_iff_ne.mpr fun heq => hnot (List.mem_map.mpr ⟨C, hC, heq⟩)
      have hmap : rest.map (fun C => if C.absId == A.absId then { C with projs := projs' } else C) = rest :=
        (List.map_congr_left fun C hC => by
          have hne : C.absId ≠ A.absId := fun heq => hnot (List.mem_map.mpr ⟨C, hC, heq⟩)
          simp [hne]).trans (List.map_id rest)
      dsimp only [OwnAbsListNested]
      rw [List.map_cons, List.filter_cons, beq_self_eq_true, bne_self_eq_false]
      simp only [Bool.false_eq_true, ↓reduceIte]
      rw [hfilt, hmap]
      exact .rfl
    · have hne : B.absId ≠ A.absId := fun heq =>
        hnot (List.mem_map.mpr ⟨A, hmem_rest, heq.symm⟩)
      dsimp only [OwnAbsListNested] at ih ⊢
      rw [List.map_cons, List.filter_cons]
      simp only [beq_false_of_ne hne, bne_iff_ne.mpr hne, Bool.false_eq_true, ↓reduceIte]
      exact (BI.sep_congr_right (ih hnodup_rest hmem_rest)).trans BI.sep_left_comm

private theorem ownStateNestedBaseFrameAt_updateAbsProjs_sp {hlc : HasLC} {GF : BundledGFunctors}
    {Eff : LeanDev.ITree.Effect} [LLBC.Iris.LLBCGS hlc GF]
    [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] {γt : LLBC.ThreadId} {M : CoPset}
    {bMap : Var → Option PL.BlockId} {qTargets : FracMap}
    {L_ext : Loan → Option LLBC.Loan} {S_ext : ShrCtx} {ctx : NestedResCtx GF}
    {Ω_l : State} {ρ : SemEnv Eff} {A : RegionAbs} {projs' : List AbsProj} {S_sym_ext : SymCtx}
    (hmemA : A ∈ Ω_l.abs)
    (mkBack : BackClosure Eff → BackClosure Eff)
    (hpin_upd : ∀ (S_sym : SymCtx), ExtSymCtxPin S_sym_ext S_sym Ω_l →
      ExtSymCtxPin S_sym_ext S_sym (Ω_l.updateAbsProjs A.absId projs'))
    (hproj_some_upd : ∀ (S_sym : SymCtx),
      (∀ B ∈ Ω_l.abs, ∀ p ∈ B.projs, p.isPending = Bool.false →
        ∃ sr, S_sym p.symId = some sr ∧ (p.ty.hasShrBorrows = Bool.false → ShrSpineOK p.ty sr.lv = Bool.true)) →
      ∀ B ∈ (Ω_l.updateAbsProjs A.absId projs').abs, ∀ p ∈ B.projs, p.isPending = Bool.false →
        ∃ sr, S_sym p.symId = some sr ∧ (p.ty.hasShrBorrows = Bool.false → ShrSpineOK p.ty sr.lv = Bool.true))
    (hprojsLoan_sub : ∀ p ∈ A.projs, ∀ ℓ, p.containsLoan ℓ = Bool.true → p ∈ projs')
    (hentry_upd : ∀ (L : Loan → LLBC.Loan) (S : ShrCtx) (S_sym : SymCtx) (q_req f_out : FracMap)
        (extraOuts extraIn : List (AbsId × (List DataVal → IProp GF)))
        (extraShrOuts extraShrIn : List (AbsId × IProp GF)) (v_back : BackClosure Eff),
      ρ.getBack A.absId = some v_back →
      OwnAbsEntryNested (GF := GF) γt M L S S_sym ρ ctx q_req f_out A extraOuts extraIn extraShrOuts extraShrIn ⊢
        OwnAbsEntryNested γt M L S S_sym (ρ.setBack A.absId (mkBack v_back)) ctx q_req f_out
          { A with projs := projs' } extraOuts extraIn extraShrOuts extraShrIn) :
    ⊢@{IProp GF} OwnStateNestedBaseFrameAt (GF := GF) γt M bMap qTargets L_ext S_ext ctx Ω_l ρ S_sym_ext -∗
      ∃ v_back,
        ⌜ρ.getBack A.absId = some v_back⌝ ∗
        OwnStateNestedBaseFrameAt γt M bMap qTargets L_ext S_ext ctx (Ω_l.updateAbsProjs A.absId projs')
          (ρ.setBack A.absId (mkBack v_back)) S_sym_ext := by
  let A' : RegionAbs := { A with projs := projs' }
  iintro Hst
  ieval (unfold OwnStateNestedBaseFrameAt) at Hst
  icases Hst with ⟨%L, %S, %S_sym, %uMap, %fracsEnv, %loanFracsEnv, %fracsReq, %fracsOut, %f_pool, %ls_pool, %hpin, Hst⟩
  ieval (unfold OwnStateNested) at Hst
  icases Hst with ⟨%edges, ⟨⟨%hnd, %hsb_nd, %hsb_some, %hproj_some, %hls, %hcov, %hpool_res, %hshr_e, %hshr_a,
      %hqt, %hS, %hval, %hagree, %hL_ext, %hS_ext, %hdag⟩, %hedges⟩, Henv, Habs, Hpool, Hsb⟩
  icases (OwnAbsListNested.focus_abs hnd hmemA).1 $$ Habs with ⟨HA, Hrest⟩
  have hvb_ex : OwnAbsEntryNested (GF := GF) γt M L S S_sym ρ ctx (fracsReq A.absId) (fracsOut A.absId) A
        (edgesExtraOuts edges A.absId) (edgesExtraIns edges A.absId)
        (edgesExtraShrOuts edges A.absId) (edgesExtraShrIns edges A.absId) ⊢
      OwnAbsEntryNested γt M L S S_sym ρ ctx (fracsReq A.absId) (fracsOut A.absId) A
        (edgesExtraOuts edges A.absId) (edgesExtraIns edges A.absId)
        (edgesExtraShrOuts edges A.absId) (edgesExtraShrIns edges A.absId) ∗
      ⌜∃ v_back, ρ.getBack A.absId = some v_back⌝ := by
    refine (BI.and_intro .rfl ?_).trans BI.persistent_and_sep_mp
    dsimp only [OwnAbsEntryNested]
    cases A.isStatic <;> simp only [Bool.false_eq_true, ↓reduceIte]
    · iintro ⟨_, %vb, %rh, %atbl, %psh, %pmh, %resh, ⟨%hvb, _⟩, _⟩
      ipureintro; exact ⟨vb, hvb⟩
    · iintro ⟨_, %vb, %hvb, _⟩
      ipureintro; exact ⟨vb, hvb⟩
  icases hvb_ex $$ HA with ⟨HA, %⟨v_back, hvb_look⟩⟩
  let ρ' := ρ.setBack A.absId (mkBack v_back)
  have hρ_sym : ∀ σ, ρ'.vars.lookup? (.sym σ) = ρ.vars.lookup? (.sym σ) := fun _ => rfl
  have hall_A : ∀ B₀ ∈ Ω_l.abs, B₀.absId = A.absId → B₀ = A := fun B₀ hB₀ hBid =>
    mem_abs_eq_of_allUniqueAbs_list hnd hB₀ hmemA hBid
  have hnd' : ((Ω_l.updateAbsProjs A.absId projs').abs.map RegionAbs.absId).Nodup := by
    have hmap : (Ω_l.updateAbsProjs A.absId projs').abs.map RegionAbs.absId = Ω_l.abs.map RegionAbs.absId := by
      dsimp only [State.updateAbsProjs]; rw [List.map_map]
      exact List.map_congr_left fun B _ => by by_cases h : B.absId = A.absId <;> simp [h]
    exact hmap ▸ hnd
  have hsb_eq : stateValSymBs (Ω_l.updateAbsProjs A.absId projs') = stateValSymBs Ω_l :=
    stateValSymBs_updateAbsProjs Ω_l A.absId projs'
  have hfold_out : foldAbsFrac (Ω_l.updateAbsProjs A.absId projs').abs fracsOut = foldAbsFrac Ω_l.abs fracsOut := by
    dsimp only [foldAbsFrac, State.updateAbsProjs]; rw [List.foldr_map]
    congr 1; funext B; split <;> simp
  have hfind_st : ∀ ℓ, (Ω_l.updateAbsProjs A.absId projs').findSharedLoanVal? ℓ = Ω_l.findSharedLoanVal? ℓ := by
    intro ℓ; dsimp only [State.findSharedLoanVal?, State.updateAbsProjs]
    congr 1; simp only [List.findSome?_map]; funext _
    exact congrArg (fun fn => List.findSome? fn Ω_l.abs)
      (funext fun B => by dsimp only [Function.comp_def]; by_cases h : B.absId = A.absId <;> simp [h])
  have hclshr_eq : ∀ ℓ, (Ω_l.updateAbsProjs A.absId projs').containsLoanShr ℓ ↔ Ω_l.containsLoanShr ℓ := by
    intro ℓ; simp only [State.containsLoanShr, State.updateAbsProjs, RegionAbs.containsLoanShr]
    constructor <;> rintro (h | ⟨B, hB, hc⟩)
    · exact .inl h
    · obtain ⟨B₀, hB₀, rfl⟩ := List.mem_map.mp hB; exact .inr ⟨B₀, hB₀, by split at hc <;> exact hc⟩
    · exact .inl h
    · exact .inr ⟨_, List.mem_map_of_mem hB, by split <;> exact hc⟩
  have hcbor_eq : ∀ ℓ, (Ω_l.updateAbsProjs A.absId projs').containsBorrowShrRes ℓ ↔
      Ω_l.containsBorrowShrRes ℓ := by
    intro ℓ; simp only [State.containsBorrowShrRes, State.updateAbsProjs, RegionAbs.containsBorrowShrRes]
    constructor <;> rintro (h | ⟨B, hB, hc⟩)
    · exact .inl h
    · obtain ⟨B₀, hB₀, rfl⟩ := List.mem_map.mp hB; exact .inr ⟨B₀, hB₀, by split at hc <;> exact hc⟩
    · exact .inl h
    · exact .inr ⟨_, List.mem_map_of_mem hB, by split <;> exact hc⟩
  have hedges' : HandoffEdgesWF (Ω_l.updateAbsProjs A.absId projs') edges := by
    intro e he
    obtain ⟨⟨P, hP, hPid⟩, ⟨C, hC, hCid, hCw⟩⟩ := hedges e he
    refine ⟨⟨if P.absId == A.absId then { P with projs := projs' } else P,
        List.mem_map.mpr ⟨P, hP, rfl⟩, by split <;> exact hPid⟩,
      ⟨if C.absId == A.absId then { C with projs := projs' } else C,
        List.mem_map.mpr ⟨C, hC, rfl⟩, by split <;> exact hCid, by split <;> exact hCw⟩⟩
  iexists v_back
  isplitl []; · ipureintro; exact hvb_look
  unfold OwnStateNestedBaseFrameAt
  iexists L, S, S_sym, uMap, fracsEnv, loanFracsEnv, fracsReq, fracsOut, f_pool, ls_pool
  isplitl []; · ipureintro; exact hpin_upd S_sym hpin
  unfold OwnStateNested
  iexists edges
  isplitl []
  · ipureintro
    refine ⟨?_, hedges'⟩
    have henv_eq : (Ω_l.updateAbsProjs A.absId projs').env = Ω_l.env := rfl
    simp only [hfold_out, henv_eq, hsb_eq]
    refine ⟨hnd', hsb_nd, hsb_some, hproj_some_upd S_sym hproj_some, hls, hcov,
        fun ℓ hc => hpool_res ℓ ((hclshr_eq ℓ).mp hc),
        hshr_e, ?_, ?_, hS, ?_,
        (hagree.congr_env (fun σ _ => (hρ_sym σ).symm)).congr_state (fun ℓ _ _ => hfind_st ℓ) (fun ℓ _ => hfind_st ℓ),
        ?_, hS_ext,
        (fun P hP => by
          dsimp only [State.updateAbsProjs, State.updateAbs] at hP ⊢
          obtain ⟨P₀, hP₀, rfl⟩ := List.mem_map.mp hP
          have hP_id : (if P₀.absId == A.absId then { P₀ with projs := projs' } else P₀).absId = P₀.absId := by
            split <;> rfl
          have hP_e : (if P₀.absId == A.absId then { P₀ with projs := projs' } else P₀).edgeOutTys = P₀.edgeOutTys := by
            split <;> rfl
          have hP_c : (if P₀.absId == A.absId then { P₀ with projs := projs' } else P₀).consumers = P₀.consumers := by
            split <;> rfl
          obtain ⟨hc_nd, hc_iff, he_eq, hc_eq⟩ := hdag P₀ hP₀
          refine ⟨by rw [hP_id]; exact hc_nd, ?_, ?_, by rw [hP_id, hP_c]; exact hc_eq⟩
          · intro cid
            rw [hP_id, hc_iff]
            constructor
            · rintro ⟨C₀, hC₀, hCid, hCw⟩
              refine ⟨if C₀.absId == A.absId then { C₀ with projs := projs' } else C₀,
                List.mem_map_of_mem hC₀, ?_, ?_⟩
              · split <;> exact hCid
              · split <;> exact hCw
            · rintro ⟨C, hC, hCid, hCw⟩
              obtain ⟨C₀, hC₀, rfl⟩ := List.mem_map.mp hC
              refine ⟨C₀, hC₀, ?_, ?_⟩
              · split at hCid <;> exact hCid
              · split at hCw <;> exact hCw
          · intro cid
            rw [hP_id, RegionAbs.edgeOutTysFor, hP_e]
            exact he_eq cid)⟩
    · intro ℓ B hB hc
      obtain ⟨B₀, hB₀, rfl⟩ := List.mem_map.mp hB
      by_cases hBid : B₀.absId = A.absId
      · have hBA := hall_A B₀ hB₀ hBid; subst hBA
        simp only [beq_self_eq_true, ↓reduceIte] at hc ⊢; exact hshr_a ℓ B₀ hB₀ hc
      · simp only [beq_false_of_ne hBid, Bool.false_eq_true, ↓reduceIte] at hc ⊢; exact hshr_a ℓ B₀ hB₀ hc
    · intro ℓ q hq; obtain ⟨hbor, hnoc, hft⟩ := hqt ℓ q hq
      exact ⟨(hcbor_eq ℓ).mpr hbor, fun hc => hnoc ((hclshr_eq ℓ).mp hc), hft⟩
    · intro ℓ v_shr hf'
      obtain ⟨u_pl, hv_s, hSℓ, hns_u, hm⟩ := hval ℓ v_shr ((hfind_st ℓ).symm.trans hf')
      exact ⟨u_pl, hv_s, hSℓ, hns_u, hm.congr_env fun σ _ => (hρ_sym σ).symm⟩
    · intro ℓ ℓ_pl hLe
      obtain ⟨hcl, hnshr, hnmut, heqL⟩ := hL_ext ℓ ℓ_pl hLe
      refine ⟨?_, fun hc => hnshr ((hclshr_eq ℓ).mp hc), ?_, heqL⟩
      · rcases hcl with hE | ⟨B₀, hB₀, hc⟩
        · exact .inl hE
        · by_cases hBid : B₀.absId = A.absId
          · have hBA := hall_A B₀ hB₀ hBid; subst hBA
            refine .inr ⟨A', List.mem_map.mpr ⟨B₀, hB₀, by simp [A']⟩, ?_⟩
            simp only [RegionAbs.containsLoan, Bool.or_eq_true] at hc ⊢
            rcases hc with hc | hkp
            · exact .inl hc
            · right; simp only [RegionAbs.containsProjsLoan, List.any_eq_true] at hkp ⊢
              obtain ⟨p, hp, hpkp⟩ := hkp
              exact ⟨p, hprojsLoan_sub p hp ℓ hpkp, hpkp⟩
          · exact .inr ⟨B₀, List.mem_map.mpr ⟨B₀, hB₀, by simp [hBid]⟩, hc⟩
      · rintro (hE | ⟨B, hB, hc⟩)
        · exact hnmut (.inl hE)
        · obtain ⟨B₀, hB₀, rfl⟩ := List.mem_map.mp hB
          exact hnmut (.inr ⟨B₀, hB₀, by split at hc <;> exact hc⟩)
  · isplitl [Henv]
    · dsimp only [State.updateAbsProjs]
      iapply (BI.BigSepM.bigSepM_mono (M := StateF) fun {id v} _ => ?_) $$ Henv
      exact OwnIdEntry.congr_env (fun _ => rfl) fun σ _ => (hρ_sym σ).symm
    · isplitl [HA Hrest]
      · dsimp only [State.updateAbsProjs]
        iapply (ownAbsListNested_updateAbsProjs_sp (projs' := projs') hnd hmemA).mpr
        isplitl [HA]
        · iapply (hentry_upd L S S_sym (fracsReq A.absId) (fracsOut A.absId) _ _ _ _ v_back hvb_look)
          iexact HA
        · iapply (OwnAbsListNested.congr_env fun B hB => ?_) $$ Hrest
          simp only [List.mem_filter, bne_iff_ne] at hB
          simp [SemEnv.getBack, SemEnv.setBack, hB.2]
      · isplitl [Hpool]; · iexact Hpool
        · rw [hsb_eq]; iexact Hsb

theorem stateRel_splitProjLoans_nested_sound {hlc : HasLC} {GF : BundledGFunctors}
    {Eff : LeanDev.ITree.Effect} [LLBC.Iris.LLBCGS hlc GF]
    [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] {γt : LLBC.ThreadId} {M : CoPset} {R : Type}
    {bMap : Var → Option PL.BlockId} {qTargets : FracMap}
    {L_ext : Loan → Option LLBC.Loan} {S_ext : ShrCtx} {ctx : NestedResCtx GF}
    (hctx : UniversalNestedCtxWF ctx)
    {Ω_l : State} {ρ : SemEnv Eff} {A : RegionAbs} {σ : SymId}
    {τ τ₁ τ₂ : Ty} {Rs R₁ R₂ : List RegionVar} {pre suf : List AbsProj}
    {k_r : SemEnv Eff → LeanDev.ITree.ITree (LeanDev.ITree.BaseE ⊕ₑ Eff) R}
    {Φ_fail : LeanDev.ITree.Iris.FailPost GF} {Φ : R → IProp GF}
    (hwf : NestedReorgBaseWF Ω_l ρ) (hA : Ω_l.findAbs? A.absId = some A)
    (huniq : Ω_l.UniqueAbsAt A.absId)
    (hprojs : A.projs = pre ++ [.projLoans σ τ Rs] ++ suf)
    (hsplit : isProjMaskSplit τ Rs τ₁ R₁ τ₂ R₂ = Bool.true)
    (hnr : τ.noRawPtrRegions = Bool.true)
    (hflat : τ.flatMut = Bool.true)
    (hnotValSym : ¬ Ω_l.containsSymBInVals σ)
    (hne₁ : R₁ ≠ []) (hne₂ : R₂ ≠ []) (hndR : (R₁ ++ R₂).Nodup)
    (hfreshGlobal : ∀ r ∈ R₁ ++ R₂, ∀ B ∈ Ω_l.abs,
      ∀ p ∈ if B.absId == A.absId then pre ++ suf else B.projs,
      p.isProjLoans = Bool.true → p.symId = σ → r ∉ p.regions)
    {S_sym_ext : SymCtx} :
    ⊢@{IProp GF} OwnStateNestedBaseFrameAt (GF := GF) γt M bMap qTargets L_ext S_ext ctx Ω_l ρ S_sym_ext -∗
      LeanDev.ITree.Iris.wpMWithFail M Φ_fail (synthesizeSplitProjLoansITree A σ τ₁ R₁ τ₂ R₂ τ Rs pre suf k_r ρ) Φ ={M}=∗
      ∃ ρ', ⌜NestedReorgBaseWF (Ω_l.updateAbsProjs A.absId (pre ++ [.projLoans σ τ₁ R₁, .projLoans σ τ₂ R₂] ++ suf)) ρ'⌝ ∗
        OwnStateNestedBaseFrameAt γt M bMap qTargets L_ext S_ext ctx
          (Ω_l.updateAbsProjs A.absId (pre ++ [.projLoans σ τ₁ R₁, .projLoans σ τ₂ R₂] ++ suf)) ρ' S_sym_ext ∗
        LeanDev.ITree.Iris.wpMWithFail M Φ_fail (k_r ρ') Φ := by
  let projs' := pre ++ [.projLoans σ τ₁ R₁, .projLoans σ τ₂ R₂] ++ suf
  let A' : RegionAbs := { A with projs := projs' }
  let inSlots := A.inSlotData ++ A.pendingProjLoansData
  let inSlots' := A'.inSlotData ++ A'.pendingProjLoansData
  let mkBack : BackClosure Eff → BackClosure Eff := fun v_back inVals' =>
    let inTable' := inSlots'.zip inVals'
    let d₁ : DataVal :=
      match giveBackDataTy? R₁ τ₁ with
      | some dty₁ => lookupSlotDataVal inTable' (.symProj σ R₁, dty₁)
      | none => .lit .unit
    let d₂ : DataVal :=
      match giveBackDataTy? R₂ τ₂ with
      | some dty₂ => lookupSlotDataVal inTable' (.symProj σ R₂, dty₂)
      | none => .lit .unit
    let mergeRes : Option (List ((SlotKey × DataTy) × DataVal)) :=
      match giveBackDataTy? Rs τ with
      | none => some []
      | some dty =>
        (mergeGB R₁ R₂ τ₁ τ₂ τ d₁ d₂).map fun d => [((SlotKey.symProj σ Rs, dty), d)]
    match mergeRes with
    | none => LeanDev.ITree.ITree.ub
    | some extraIn =>
      let argsForA := inSlots.map (lookupSlotDataVal (extraIn ++ inTable')) ++ inVals'.drop inSlots'.length
      v_back argsForA
  have hmemA := List.mem_of_find?_eq_some hA
  have hnd_in_A : A.inSlotData.Nodup := hwf.projWF.inSlotNodup A hmemA
  have hnd_pendIn : A.pendingProjLoansData.Nodup := hwf.pendingProjSlotWF.inSlotNodup A hmemA
  have hwf'_tmpl := NestedReorgBaseWF.preserves_splitProjLoans hwf hA huniq hprojs hsplit hnr hflat
    hnotValSym hne₁ hne₂ hndR hfreshGlobal (fun _ => rfl)
  have hnd_in_A' : A'.inSlotData.Nodup := by
    have hmemA' : A' ∈ (Ω_l.updateAbsProjs A.absId projs').abs :=
      List.mem_map.mpr ⟨A, hmemA, by simp [A']⟩
    exact hwf'_tmpl.projWF.inSlotNodup A' hmemA'
  have ⟨heq₁, heq₂⟩ := isProjMaskSplit_eqUpToRegions hsplit
  iintro Hst Hwp
  have hpin_upd : ∀ S_sym, ExtSymCtxPin S_sym_ext S_sym Ω_l →
      ExtSymCtxPin S_sym_ext S_sym (Ω_l.updateAbsProjs A.absId projs') := by
    intro S_sym hpin σ' sr hs
    obtain ⟨⟨B, hB, τ', R', hp⟩, hnopl, hnv, hSs⟩ := hpin σ' sr hs
    have hne_σ : σ ≠ σ' := by
      apply hnopl A hmemA (.projLoans σ τ Rs) _ rfl
      rw [hprojs]; simp
    refine ⟨?_, ?_, ?_, hSs⟩
    · by_cases hBid : B.absId = A.absId
      · have hBA := mem_abs_eq_of_allUniqueAbs hwf.wf.allUniqueAbs hB hmemA hBid; subst hBA
        rw [hprojs] at hp
        simp only [List.mem_append, List.mem_singleton] at hp
        have hp' : AbsProj.projBorrows σ' τ' R' ∈ projs' := by
          rcases hp with (hpre | hmid) | hsuf
          · exact List.mem_append_left _ (List.mem_append_left _ hpre)
          · cases hmid
          · exact List.mem_append_right _ hsuf
        exact ⟨A', List.mem_map.mpr ⟨B, hmemA, by simp [A']⟩, τ', R', hp'⟩
      · exact ⟨B, List.mem_map.mpr ⟨B, hB, by simp [hBid]⟩, τ', R', hp⟩
    · intro C hC p hpc hpl
      obtain ⟨C₀, hC₀, rfl⟩ := List.mem_map.mp hC
      by_cases hCid : C₀.absId = A.absId
      · have hCA := mem_abs_eq_of_allUniqueAbs hwf.wf.allUniqueAbs hC₀ hmemA hCid; subst hCA
        simp only [beq_self_eq_true, ↓reduceIte] at hpc
        simp only [projs', List.mem_append, List.mem_cons, List.not_mem_nil, _root_.or_false] at hpc
        rcases hpc with (hpre | (rfl | rfl)) | hsuf
        · exact hnopl C₀ hC₀ p (by rw [hprojs]; exact List.mem_append_left _ (List.mem_append_left _ hpre)) hpl
        · exact hne_σ
        · exact hne_σ
        · exact hnopl C₀ hC₀ p (by rw [hprojs]; exact List.mem_append_right _ hsuf) hpl
      · simp only [beq_false_of_ne hCid, Bool.false_eq_true, ↓reduceIte] at hpc
        exact hnopl C₀ hC₀ p hpc hpl
    · intro hc; apply hnv
      rcases hc with hE | ⟨B, hB, hcs⟩
      · exact .inl hE
      · obtain ⟨B₀, hB₀, rfl⟩ := List.mem_map.mp hB
        exact .inr ⟨B₀, hB₀, by split at hcs <;> exact hcs⟩
  have hproj_some_upd : ∀ (S_sym : SymCtx),
      (∀ B ∈ Ω_l.abs, ∀ p ∈ B.projs, p.isPending = Bool.false →
        ∃ sr, S_sym p.symId = some sr ∧ (p.ty.hasShrBorrows = Bool.false → ShrSpineOK p.ty sr.lv = Bool.true)) →
      ∀ B ∈ (Ω_l.updateAbsProjs A.absId projs').abs, ∀ p ∈ B.projs, p.isPending = Bool.false →
        ∃ sr, S_sym p.symId = some sr ∧ (p.ty.hasShrBorrows = Bool.false → ShrSpineOK p.ty sr.lv = Bool.true) := by
    intro S_sym hps B hB p hp hnp
    obtain ⟨B₀, hB₀, rfl⟩ := List.mem_map.mp hB
    by_cases hBid : B₀.absId = A.absId
    · have hBA := mem_abs_eq_of_allUniqueAbs hwf.wf.allUniqueAbs hB₀ hmemA hBid; subst hBA
      simp only [beq_self_eq_true, ↓reduceIte] at hp
      simp only [projs', List.mem_append, List.mem_cons, List.not_mem_nil, _root_.or_false] at hp
      rcases hp with (hpre | (rfl | rfl)) | hsuf
      · exact hps B₀ hB₀ p (by rw [hprojs]; exact List.mem_append_left _ (List.mem_append_left _ hpre)) hnp
      · obtain ⟨sr, hsr, hsp⟩ := hps B₀ hB₀ (.projLoans σ τ Rs) (by rw [hprojs]; simp) rfl
        refine ⟨sr, hsr, fun hnb => ?_⟩
        dsimp only [AbsProj.ty] at hnb ⊢
        rw [shrSpineOK_eq_of_eqUpToRegions heq₁.symm]
        exact hsp (by dsimp only [AbsProj.ty]; rw [hasShrBorrows_eq_of_eqUpToRegions heq₁]; exact hnb)
      · obtain ⟨sr, hsr, hsp⟩ := hps B₀ hB₀ (.projLoans σ τ Rs) (by rw [hprojs]; simp) rfl
        refine ⟨sr, hsr, fun hnb => ?_⟩
        dsimp only [AbsProj.ty] at hnb ⊢
        rw [shrSpineOK_eq_of_eqUpToRegions heq₂.symm]
        exact hsp (by dsimp only [AbsProj.ty]; rw [hasShrBorrows_eq_of_eqUpToRegions heq₂]; exact hnb)
      · exact hps B₀ hB₀ p (by rw [hprojs]; exact List.mem_append_right _ hsuf) hnp
    · simp only [beq_false_of_ne hBid, Bool.false_eq_true, ↓reduceIte] at hp
      exact hps B₀ hB₀ p hp hnp
  have hprojsLoan_sub : ∀ p ∈ A.projs, ∀ ℓ, p.containsLoan ℓ = Bool.true → p ∈ projs' := by
    intro p hp ℓ hpl
    rw [hprojs] at hp
    simp only [List.mem_append, List.mem_singleton] at hp
    rcases hp with (hpre | rfl) | hsuf
    · exact List.mem_append_left _ (List.mem_append_left _ hpre)
    · cases hpl
    · exact List.mem_append_right _ hsuf
  have hentry_upd : ∀ (L : Loan → LLBC.Loan) (S : ShrCtx) (S_sym : SymCtx) (q_req f_out : FracMap)
      (extraOuts extraIn : List (AbsId × (List DataVal → IProp GF)))
      (extraShrOuts extraShrIn : List (AbsId × IProp GF)) (v_back : BackClosure Eff),
      ρ.getBack A.absId = some v_back →
      OwnAbsEntryNested (GF := GF) γt M L S S_sym ρ ctx q_req f_out A extraOuts extraIn extraShrOuts extraShrIn ⊢
        OwnAbsEntryNested γt M L S S_sym (ρ.setBack A.absId (mkBack v_back)) ctx q_req f_out
          A' extraOuts extraIn extraShrOuts extraShrIn := fun L S S_sym q_req f_out eO eI eSO eSI v_back hvb =>
    ownAbsEntryNested_splitProjLoans hctx hprojs hsplit hnr hflat hnd_in_A hnd_in_A' hnd_pendIn hvb
  icases (ownStateNestedBaseFrameAt_updateAbsProjs_sp hmemA mkBack hpin_upd hproj_some_upd
      hprojsLoan_sub hentry_upd) $$ Hst with ⟨%v_back, %hvb_look, Hst'⟩
  let ρ' := ρ.setBack A.absId (mkBack v_back)
  have hwf' := NestedReorgBaseWF.preserves_splitProjLoans (ρ' := ρ') hwf hA huniq hprojs hsplit hnr hflat
    hnotValSym hne₁ hne₂ hndR hfreshGlobal (fun _ => rfl)
  have hsyn_eq : synthesizeSplitProjLoansITree A σ τ₁ R₁ τ₂ R₂ τ Rs pre suf k_r ρ = k_r ρ' := by
    simp only [synthesizeSplitProjLoansITree, hvb_look]; rfl
  irevert Hwp; rw [hsyn_eq]; iintro Hwp
  imodintro; iexists ρ'
  isplitl []; · ipureintro; exact hwf'
  isplitl [Hst']; · iexact Hst'
  iexact Hwp

theorem stateRel_splitProjBorrows_nested_sound {hlc : HasLC} {GF : BundledGFunctors}
    {Eff : LeanDev.ITree.Effect} [LLBC.Iris.LLBCGS hlc GF]
    [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] {γt : LLBC.ThreadId} {M : CoPset} {R : Type}
    {bMap : Var → Option PL.BlockId} {qTargets : FracMap}
    {L_ext : Loan → Option LLBC.Loan} {S_ext : ShrCtx} {ctx : NestedResCtx GF}
    {Ω_l : State} {ρ : SemEnv Eff} {A : RegionAbs} {σ : SymId}
    {τ τ₁ τ₂ : Ty} {Rs R₁ R₂ : List RegionVar} {pre suf : List AbsProj}
    {k_r : SemEnv Eff → LeanDev.ITree.ITree (LeanDev.ITree.BaseE ⊕ₑ Eff) R}
    {Φ_fail : LeanDev.ITree.Iris.FailPost GF} {Φ : R → IProp GF}
    (hwf : NestedReorgBaseWF Ω_l ρ) (hA : Ω_l.findAbs? A.absId = some A)
    (huniq : Ω_l.UniqueAbsAt A.absId)
    (hprojs : A.projs = pre ++ [.projBorrows σ τ Rs] ++ suf)
    (hsplit : isProjMaskSplit τ Rs τ₁ R₁ τ₂ R₂ = Bool.true)
    (hnr : τ.noRawPtrRegions = Bool.true)
    (hflat : τ.flatMut = Bool.true)
    (hne₁ : R₁ ≠ []) (hne₂ : R₂ ≠ []) (hneR : R₁ ≠ R₂)
    (hlocalFresh : ∀ p ∈ pre ++ suf,
      p.isProjBorrows = Bool.true → p.symId = σ → p.regions ≠ R₁ ∧ p.regions ≠ R₂)
    {S_sym_ext : SymCtx} :
    ⊢@{IProp GF} OwnStateNestedBaseFrameAt (GF := GF) γt M bMap qTargets L_ext S_ext ctx Ω_l ρ S_sym_ext -∗
      LeanDev.ITree.Iris.wpMWithFail M Φ_fail (synthesizeSplitProjBorrowsITree A σ τ₁ R₁ τ₂ R₂ τ Rs pre suf k_r ρ) Φ ={M}=∗
      ∃ ρ', ⌜NestedReorgBaseWF (Ω_l.updateAbsProjs A.absId (pre ++ [.projBorrows σ τ₁ R₁, .projBorrows σ τ₂ R₂] ++ suf)) ρ'⌝ ∗
        OwnStateNestedBaseFrameAt γt M bMap qTargets L_ext S_ext ctx
          (Ω_l.updateAbsProjs A.absId (pre ++ [.projBorrows σ τ₁ R₁, .projBorrows σ τ₂ R₂] ++ suf)) ρ' S_sym_ext ∗
        LeanDev.ITree.Iris.wpMWithFail M Φ_fail (k_r ρ') Φ := by
  let projs' := pre ++ [.projBorrows σ τ₁ R₁, .projBorrows σ τ₂ R₂] ++ suf
  let A' : RegionAbs := { A with projs := projs' }
  let outSlots := A.outSlotData ++ A.pendingProjBorrowsData
  let outSlots' := A'.outSlotData ++ A'.pendingProjBorrowsData
  let mkBack : BackClosure Eff → BackClosure Eff := fun v_back inVals =>
    LeanDev.ITree.ITree.bind (v_back inVals) fun outVals =>
      let outTable := outSlots.zip outVals
      let splitRes : Option (List ((SlotKey × DataTy) × DataVal)) :=
        match giveBackDataTy? Rs τ with
        | none => some []
        | some dty =>
          let d := lookupSlotDataVal outTable (.symProj σ Rs, dty)
          (splitGB R₁ R₂ τ₁ τ₂ τ d).map fun (d₁, d₂) =>
            let t₁ := match giveBackDataTy? R₁ τ₁ with
              | some dty₁ => [((SlotKey.symProj σ R₁, dty₁), d₁)]
              | none => []
            let t₂ := match giveBackDataTy? R₂ τ₂ with
              | some dty₂ => [((SlotKey.symProj σ R₂, dty₂), d₂)]
              | none => []
            t₁ ++ t₂
      match splitRes with
      | none => LeanDev.ITree.ITree.ub
      | some extraOut =>
        let outVals' := outSlots'.map (lookupSlotDataVal (extraOut ++ outTable)) ++ outVals.drop outSlots.length
        LeanDev.ITree.ITree.ret outVals'
  have hmemA := List.mem_of_find?_eq_some hA
  have hnd_out_A : A.outSlotData.Nodup := hwf.projWF.outSlotNodup A hmemA
  have hnd_pendOut : A.pendingProjBorrowsData.Nodup := hwf.pendingProjSlotWF.outSlotNodup A hmemA
  have hwf'_tmpl := NestedReorgBaseWF.preserves_splitProjBorrows hwf hA huniq hprojs hsplit hnr hflat
    hne₁ hne₂ hneR hlocalFresh (fun _ => rfl)
  have hnd_out_A' : A'.outSlotData.Nodup := by
    have hmemA' : A' ∈ (Ω_l.updateAbsProjs A.absId projs').abs :=
      List.mem_map.mpr ⟨A, hmemA, by simp [A']⟩
    exact hwf'_tmpl.projWF.outSlotNodup A' hmemA'
  have ⟨heq₁, heq₂⟩ := isProjMaskSplit_eqUpToRegions hsplit
  iintro Hst Hwp
  have hpin_upd : ∀ S_sym, ExtSymCtxPin S_sym_ext S_sym Ω_l →
      ExtSymCtxPin S_sym_ext S_sym (Ω_l.updateAbsProjs A.absId projs') := by
    intro S_sym hpin σ' sr hs
    obtain ⟨⟨B, hB, τ', R', hp⟩, hnopl, hnv, hSs⟩ := hpin σ' sr hs
    refine ⟨?_, ?_, ?_, hSs⟩
    · by_cases hBid : B.absId = A.absId
      · have hBA := mem_abs_eq_of_allUniqueAbs hwf.wf.allUniqueAbs hB hmemA hBid; subst hBA
        rw [hprojs] at hp
        simp only [List.mem_append, List.mem_singleton] at hp
        rcases hp with (hpre | hmid) | hsuf
        · exact ⟨A', List.mem_map.mpr ⟨B, hmemA, by simp [A']⟩, τ', R',
            List.mem_append_left _ (List.mem_append_left _ hpre)⟩
        · cases hmid
          exact ⟨A', List.mem_map.mpr ⟨B, hmemA, by simp [A']⟩, τ₁, R₁,
            by simp [A', projs']⟩
        · exact ⟨A', List.mem_map.mpr ⟨B, hmemA, by simp [A']⟩, τ', R',
            List.mem_append_right _ hsuf⟩
      · exact ⟨B, List.mem_map.mpr ⟨B, hB, by simp [hBid]⟩, τ', R', hp⟩
    · intro C hC p hpc hpl
      obtain ⟨C₀, hC₀, rfl⟩ := List.mem_map.mp hC
      by_cases hCid : C₀.absId = A.absId
      · have hCA := mem_abs_eq_of_allUniqueAbs hwf.wf.allUniqueAbs hC₀ hmemA hCid; subst hCA
        simp only [beq_self_eq_true, ↓reduceIte] at hpc
        simp only [projs', List.mem_append, List.mem_cons, List.not_mem_nil, _root_.or_false] at hpc
        rcases hpc with (hpre | (rfl | rfl)) | hsuf
        · exact hnopl C₀ hC₀ p (by rw [hprojs]; exact List.mem_append_left _ (List.mem_append_left _ hpre)) hpl
        · cases hpl
        · cases hpl
        · exact hnopl C₀ hC₀ p (by rw [hprojs]; exact List.mem_append_right _ hsuf) hpl
      · simp only [beq_false_of_ne hCid, Bool.false_eq_true, ↓reduceIte] at hpc
        exact hnopl C₀ hC₀ p hpc hpl
    · intro hc; apply hnv
      rcases hc with hE | ⟨B, hB, hcs⟩
      · exact .inl hE
      · obtain ⟨B₀, hB₀, rfl⟩ := List.mem_map.mp hB
        exact .inr ⟨B₀, hB₀, by split at hcs <;> exact hcs⟩
  have hproj_some_upd : ∀ (S_sym : SymCtx),
      (∀ B ∈ Ω_l.abs, ∀ p ∈ B.projs, p.isPending = Bool.false →
        ∃ sr, S_sym p.symId = some sr ∧ (p.ty.hasShrBorrows = Bool.false → ShrSpineOK p.ty sr.lv = Bool.true)) →
      ∀ B ∈ (Ω_l.updateAbsProjs A.absId projs').abs, ∀ p ∈ B.projs, p.isPending = Bool.false →
        ∃ sr, S_sym p.symId = some sr ∧ (p.ty.hasShrBorrows = Bool.false → ShrSpineOK p.ty sr.lv = Bool.true) := by
    intro S_sym hps B hB p hp hnp
    obtain ⟨B₀, hB₀, rfl⟩ := List.mem_map.mp hB
    by_cases hBid : B₀.absId = A.absId
    · have hBA := mem_abs_eq_of_allUniqueAbs hwf.wf.allUniqueAbs hB₀ hmemA hBid; subst hBA
      simp only [beq_self_eq_true, ↓reduceIte] at hp
      simp only [projs', List.mem_append, List.mem_cons, List.not_mem_nil, _root_.or_false] at hp
      rcases hp with (hpre | (rfl | rfl)) | hsuf
      · exact hps B₀ hB₀ p (by rw [hprojs]; exact List.mem_append_left _ (List.mem_append_left _ hpre)) hnp
      · obtain ⟨sr, hsr, hsp⟩ := hps B₀ hB₀ (.projBorrows σ τ Rs) (by rw [hprojs]; simp) rfl
        refine ⟨sr, hsr, fun hnb => ?_⟩
        dsimp only [AbsProj.ty] at hnb ⊢
        rw [shrSpineOK_eq_of_eqUpToRegions heq₁.symm]
        exact hsp (by dsimp only [AbsProj.ty]; rw [hasShrBorrows_eq_of_eqUpToRegions heq₁]; exact hnb)
      · obtain ⟨sr, hsr, hsp⟩ := hps B₀ hB₀ (.projBorrows σ τ Rs) (by rw [hprojs]; simp) rfl
        refine ⟨sr, hsr, fun hnb => ?_⟩
        dsimp only [AbsProj.ty] at hnb ⊢
        rw [shrSpineOK_eq_of_eqUpToRegions heq₂.symm]
        exact hsp (by dsimp only [AbsProj.ty]; rw [hasShrBorrows_eq_of_eqUpToRegions heq₂]; exact hnb)
      · exact hps B₀ hB₀ p (by rw [hprojs]; exact List.mem_append_right _ hsuf) hnp
    · simp only [beq_false_of_ne hBid, Bool.false_eq_true, ↓reduceIte] at hp
      exact hps B₀ hB₀ p hp hnp
  have hprojsLoan_sub : ∀ p ∈ A.projs, ∀ ℓ, p.containsLoan ℓ = Bool.true → p ∈ projs' := by
    intro p hp ℓ hpl
    rw [hprojs] at hp
    simp only [List.mem_append, List.mem_singleton] at hp
    rcases hp with (hpre | rfl) | hsuf
    · exact List.mem_append_left _ (List.mem_append_left _ hpre)
    · cases hpl
    · exact List.mem_append_right _ hsuf
  have hentry_upd : ∀ (L : Loan → LLBC.Loan) (S : ShrCtx) (S_sym : SymCtx) (q_req f_out : FracMap)
      (extraOuts extraIn : List (AbsId × (List DataVal → IProp GF)))
      (extraShrOuts extraShrIn : List (AbsId × IProp GF)) (v_back : BackClosure Eff),
      ρ.getBack A.absId = some v_back →
      OwnAbsEntryNested (GF := GF) γt M L S S_sym ρ ctx q_req f_out A extraOuts extraIn extraShrOuts extraShrIn ⊢
        OwnAbsEntryNested γt M L S S_sym (ρ.setBack A.absId (mkBack v_back)) ctx q_req f_out
          A' extraOuts extraIn extraShrOuts extraShrIn := fun L S S_sym q_req f_out eO eI eSO eSI v_back hvb =>
    ownAbsEntryNested_splitProjBorrows hprojs hsplit hnr hflat hnd_out_A hnd_out_A' hnd_pendOut hneR hlocalFresh hvb
  icases (ownStateNestedBaseFrameAt_updateAbsProjs_sp hmemA mkBack hpin_upd hproj_some_upd
      hprojsLoan_sub hentry_upd) $$ Hst with ⟨%v_back, %hvb_look, Hst'⟩
  let ρ' := ρ.setBack A.absId (mkBack v_back)
  have hwf' := NestedReorgBaseWF.preserves_splitProjBorrows (ρ' := ρ') hwf hA huniq hprojs hsplit hnr hflat
    hne₁ hne₂ hneR hlocalFresh (fun _ => rfl)
  have hsyn_eq : synthesizeSplitProjBorrowsITree A σ τ₁ R₁ τ₂ R₂ τ Rs pre suf k_r ρ = k_r ρ' := by
    simp only [synthesizeSplitProjBorrowsITree, hvb_look]; rfl
  irevert Hwp; rw [hsyn_eq]; iintro Hwp
  imodintro; iexists ρ'
  isplitl []; · ipureintro; exact hwf'
  isplitl [Hst']; · iexact Hst'
  iexact Hwp

end SplitProjTop

end LeanDev.LLBCSharp.IrisWP
