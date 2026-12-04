/-
Copyright (c) 2026 Aeneas-Unsafe Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import LeanDev.LLBCSharp.IrisWP.StateRelSoundNestedLift2

/-!
# Stage 1b Lifting for Remaining Non-Reborrow `StateRelITree` Constructors (Part 3)

Completes the Stage 1b lifting of all remaining Stage 1a non-reborrow `StateRelITree`
constructors onto `NestedReorgBaseWF` and `OwnStateNestedBaseFrameAt`:
- `reborrowMutBorrow`, `freshSharedLoan`
- `absPermProjs` (with `hnoTail`), `substLoan` (with `hnoPending_old` + `hctx_subst`),
  `substSymB` (unconditional)
- `toAbs` (with `hctx_fresh`), `mergeAbs` (with `hnoTail` + `hnoWaiter` + `hnoCancelLoan`),
  `toSymbolicWithBorrows` (with `hctx_fresh`)
-/

namespace LeanDev.LLBCSharp.IrisWP

open _root_.Iris _root_.Iris.Std _root_.Iris.Algebra _root_.Iris.BI
open _root_.Iris.ProofMode
open LeanDev.LLBC.Iris
open LLBCSharp

/-! ## Section 1: Pure & `NestedReorgBaseWF` Preservation Helpers -/

section NestedStateRelLift3WF

private theorem stateSymWT_congr_env_nonSym_lift {Eff : LeanDev.ITree.Effect}
    {Ω : State} {ρ ρ' : SemEnv Eff}
    (hwt : StateSymWT Ω ρ)
    (hρ : ∀ σ, ρ'.vars.lookup? (.sym σ) = ρ.vars.lookup? (.sym σ)) :
    StateSymWT Ω ρ' := by
  intro σ τ hc
  obtain ⟨hv, hlk, hty⟩ := hwt σ τ hc
  exact ⟨hv, by simpa [SemEnv.getVar, hρ σ] using hlk, hty⟩

private theorem list_perm_flatMap_lift {α β : Type} (f : α → List β) {xs ys : List α}
    (hp : xs.Perm ys) : (xs.flatMap f).Perm (ys.flatMap f) := by
  induction hp with
  | nil => exact .nil
  | cons x _ ih => exact .append (.refl (f x)) ih
  | swap x y l =>
    simp only [List.flatMap_cons]
    simpa [List.append_assoc] using (List.perm_append_comm (l₁ := f y) (l₂ := f x)).append (.refl (l.flatMap f))
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂

private theorem list_mem_abs_eq_of_nodup_lift {abs : List RegionAbs} (hnd : (abs.map RegionAbs.absId).Nodup)
    {A B : RegionAbs} (hA : A ∈ abs) (hB : B ∈ abs) (hid : A.absId = B.absId) : A = B := by
  induction abs with
  | nil => cases hA
  | cons C rest ih =>
    simp only [List.map_cons, List.nodup_cons, List.mem_map] at hnd
    rcases List.mem_cons.mp hA with rfl | hA' <;> rcases List.mem_cons.mp hB with rfl | hB'
    · rfl
    · exact absurd ⟨B, hB', hid.symm⟩ hnd.1
    · exact absurd ⟨A, hA', hid⟩ hnd.1
    · exact ih hnd.2 hA' hB'

private theorem stateProjWF_preserves_absPermProjs_lift {Ω : State} {A : RegionAbs} {projs' : List AbsProj}
    (hall : Ω.AllUniqueAbs) (hproj : StateProjWF Ω)
    (hA : Ω.findAbs? A.absId = some A) (hperm : A.projs.Perm projs') :
    StateProjWF (Ω.updateAbsProjs A.absId projs') := by
  have hmemA := List.mem_of_find?_eq_some hA
  have hsb_eq : stateValSymBs (Ω.updateAbsProjs A.absId projs') = stateValSymBs Ω :=
    stateValSymBs_updateAbsProjs Ω A.absId projs'
  have hmem_cases : ∀ {B' : RegionAbs}, B' ∈ (Ω.updateAbsProjs A.absId projs').abs →
      B' = { A with projs := projs' } ∨ (B' ∈ Ω.abs ∧ B'.absId ≠ A.absId) := by
    intro B' hB'
    obtain ⟨B, hB, rfl⟩ := List.mem_map.mp hB'
    by_cases hBid : B.absId = A.absId
    · have hBA := list_mem_abs_eq_of_nodup_lift hall hB hmemA hBid; subst hBA; simp
    · simp [hBid, hB]
  have hmem_orig : ∀ {B' : RegionAbs}, B' ∈ (Ω.updateAbsProjs A.absId projs').abs →
      ∃ B ∈ Ω.abs, B'.absId = B.absId ∧ B'.vals = B.vals ∧ B.projs.Perm B'.projs := by
    intro B' hB'
    rcases hmem_cases hB' with rfl | ⟨hB, _⟩
    · exact ⟨A, hmemA, rfl, rfl, hperm⟩
    · exact ⟨B', hB, rfl, rfl, .refl _⟩
  have hany_iff : ∀ σ τ, stateContainsAnySymWithTy (Ω.updateAbsProjs A.absId projs') σ τ ↔
      stateContainsAnySymWithTy Ω σ τ := by
    intro σ τ; constructor
    · rintro (⟨id, v, hg, hc⟩ | ⟨B', hB', v, hv, hc⟩)
      · exact .inl ⟨id, v, hg, hc⟩
      · obtain ⟨B, hB, _, hveq, _⟩ := hmem_orig hB'
        exact .inr ⟨B, hB, v, hveq ▸ hv, hc⟩
    · rintro (⟨id, v, hg, hc⟩ | ⟨B, hB, v, hv, hc⟩)
      · exact .inl ⟨id, v, hg, hc⟩
      · by_cases hBid : B.absId = A.absId
        · have hBA := list_mem_abs_eq_of_nodup_lift hall hB hmemA hBid; subst hBA
          exact .inr ⟨{ B with projs := projs' }, List.mem_map.mpr ⟨B, hmemA, by simp⟩, v, hv, hc⟩
        · exact .inr ⟨B, List.mem_map.mpr ⟨B, hB, by simp [hBid]⟩, v, hv, hc⟩
  have hsymB_iff : ∀ σ τ, stateContainsSymBWithTy (Ω.updateAbsProjs A.absId projs') σ τ ↔
      stateContainsSymBWithTy Ω σ τ := by
    intro σ τ; constructor
    · rintro (⟨id, v, hg, hc⟩ | ⟨B', hB', v, hv, hc⟩)
      · exact .inl ⟨id, v, hg, hc⟩
      · obtain ⟨B, hB, _, hveq, _⟩ := hmem_orig hB'
        exact .inr ⟨B, hB, v, hveq ▸ hv, hc⟩
    · rintro (⟨id, v, hg, hc⟩ | ⟨B, hB, v, hv, hc⟩)
      · exact .inl ⟨id, v, hg, hc⟩
      · by_cases hBid : B.absId = A.absId
        · have hBA := list_mem_abs_eq_of_nodup_lift hall hB hmemA hBid; subst hBA
          exact .inr ⟨{ B with projs := projs' }, List.mem_map.mpr ⟨B, hmemA, by simp⟩, v, hv, hc⟩
        · exact .inr ⟨B, List.mem_map.mpr ⟨B, hB, by simp [hBid]⟩, v, hv, hc⟩
  have hsb_type_iff : ∀ σ τ, StateSymBType (Ω.updateAbsProjs A.absId projs') σ τ ↔ StateSymBType Ω σ τ := by
    intro σ τ; constructor
    · rintro (hv | ⟨B', hB', ℓ, hkp⟩)
      · exact .inl ((hsymB_iff σ τ).mp hv)
      · obtain ⟨B, hB, _, _, hp⟩ := hmem_orig hB'
        exact .inr ⟨B, hB, ℓ, hp.symm.subset hkp⟩
    · rintro (hv | ⟨B, hB, ℓ, hkp⟩)
      · exact .inl ((hsymB_iff σ τ).mpr hv)
      · by_cases hBid : B.absId = A.absId
        · have hBA := list_mem_abs_eq_of_nodup_lift hall hB hmemA hBid; subst hBA
          exact .inr ⟨{ B with projs := projs' }, List.mem_map.mpr ⟨B, hmemA, by simp⟩, ℓ, hperm.subset hkp⟩
        · exact .inr ⟨B, List.mem_map.mpr ⟨B, hB, by simp [hBid]⟩, ℓ, hkp⟩
  have hcnt_eq : ∀ (P : AbsProj → Bool),
      ((Ω.updateAbsProjs A.absId projs').abs.map (fun B => B.projs.countP P)).sum =
        (Ω.abs.map (fun B => B.projs.countP P)).sum := by
    intro P
    dsimp only [State.updateAbsProjs]
    rw [List.map_map]; congr 1
    exact List.map_congr_left fun B hB => by
      dsimp only [Function.comp_def]
      by_cases hBid : B.absId = A.absId
      · have hBA := list_mem_abs_eq_of_nodup_lift hall hB hmemA hBid; subst hBA
        simp [hperm.symm.countP_eq]
      · simp [hBid]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro B' hB'
    rcases hmem_cases hB' with rfl | ⟨hB, _⟩
    · have hnd := hproj.inSlotNodup A hmemA
      have hp : ({ A with projs := projs' } : RegionAbs).inSlotData.Perm A.inSlotData := by
        simp only [RegionAbs.inSlotData, RegionAbs.loansMutData, RegionAbs.projLoansData]
        exact .append (.refl _) (hperm.symm.filterMap _)
      exact hp.nodup_iff.mpr hnd
    · exact hproj.inSlotNodup B' hB
  · intro B' hB'
    rcases hmem_cases hB' with rfl | ⟨hB, _⟩
    · have hnd := hproj.outSlotNodup A hmemA
      have hp : ({ A with projs := projs' } : RegionAbs).outSlotData.Perm A.outSlotData := by
        simp only [RegionAbs.outSlotData, RegionAbs.borrowsMutData, RegionAbs.projBorrowsData]
        exact .append (.refl _) (hperm.symm.filterMap _)
      exact hp.nodup_iff.mpr hnd
    · exact hproj.outSlotNodup B' hB
  · intro B' hB' ℓ σ τ hkp hm
    obtain ⟨B, hB, _, _, hp⟩ := hmem_orig hB'
    exact hproj.noKeyPresInValSymBs B hB ℓ σ τ (hp.symm.subset hkp) (hsb_eq ▸ hm)
  · intro B' hB' ℓ σ τ hkp ⟨τ', hca⟩
    obtain ⟨B, hB, _, _, hp⟩ := hmem_orig hB'
    exact hproj.noKeyPresInValSyms B hB ℓ σ τ (hp.symm.subset hkp) ⟨τ', (hany_iff σ τ').mp hca⟩
  · intro B₁' hB₁' ℓ₁ σ τ₁ hkp₁ B₂' hB₂' ℓ₂ τ₂ hkp₂
    obtain ⟨B₁, hB₁, _, _, hp₁⟩ := hmem_orig hB₁'
    obtain ⟨B₂, hB₂, _, _, hp₂⟩ := hmem_orig hB₂'
    exact hproj.keyPresUnique B₁ hB₁ ℓ₁ σ τ₁ (hp₁.symm.subset hkp₁) B₂ hB₂ ℓ₂ τ₂ (hp₂.symm.subset hkp₂)
  · intro B₁' hB₁' ℓ₁ σ τ₁ hkp₁ B₂' hB₂' ℓ₂ τ₂ hkp₂
    obtain ⟨B₁, hB₁, hid₁, _, hp₁⟩ := hmem_orig hB₁'
    obtain ⟨B₂, hB₂, hid₂, _, hp₂⟩ := hmem_orig hB₂'
    rw [hid₁, hid₂]
    exact hproj.keyPresUniqueAbs B₁ hB₁ ℓ₁ σ τ₁ (hp₁.symm.subset hkp₁) B₂ hB₂ ℓ₂ τ₂ (hp₂.symm.subset hkp₂)
  · intro B' hB' ℓ σ τ hkp ℓ' τ' hkp'
    obtain ⟨B, hB, _, _, hp⟩ := hmem_orig hB'
    exact hproj.keyPresUniqueLoan B hB ℓ σ τ (hp.symm.subset hkp) ℓ' τ' (hp.symm.subset hkp')
  · intro B' hB' ℓ σ τ hkp
    obtain ⟨B, hB, _, _, hp⟩ := hmem_orig hB'
    rw [hcnt_eq, hcnt_eq]
    exact hproj.keyPresHasMoreProjLoans B hB ℓ σ τ (hp.symm.subset hkp)
  · intro B' hB' σ τ R hpb hm
    obtain ⟨B, hB, _, _, hp⟩ := hmem_orig hB'
    exact hproj.noProjBorrowsInValSymBs B hB σ τ R (hp.symm.subset hpb) (hsb_eq ▸ hm)
  · intro B' hB' σ τ hst τ' R hpl
    obtain ⟨B, hB, _, _, hp⟩ := hmem_orig hB'
    exact hproj.projLoansEqUpToRegions B hB σ τ ((hsb_type_iff σ τ).mp hst) τ' R (hp.symm.subset hpl)
  · intro B' hB' σ τ hst τ' R hpl
    obtain ⟨B, hB, _, _, hp⟩ := hmem_orig hB'
    exact hproj.projLoansRefRegionMatch B hB σ τ ((hsb_type_iff σ τ).mp hst) τ' R (hp.symm.subset hpl)
  · intro σ τ hst
    exact hproj.noRefInRef σ τ ((hsb_type_iff σ τ).mp hst)
  · intro σ
    have hperm_reg : ((Ω.updateAbsProjs A.absId projs').abs.flatMap fun B =>
        (B.projs.filter fun p => p.isProjLoans && (p.symId == σ)).flatMap AbsProj.regions).Perm
        (Ω.abs.flatMap fun B =>
          (B.projs.filter fun p => p.isProjLoans && (p.symId == σ)).flatMap AbsProj.regions) := by
      dsimp only [State.updateAbsProjs]
      suffices h : ∀ (As : List RegionAbs), (As.map RegionAbs.absId).Nodup → A ∈ As →
          ((As.map fun B => if B.absId == A.absId then { B with projs := projs' } else B).flatMap fun B =>
            (B.projs.filter fun p => p.isProjLoans && (p.symId == σ)).flatMap AbsProj.regions).Perm
            (As.flatMap fun B => (B.projs.filter fun p => p.isProjLoans && (p.symId == σ)).flatMap AbsProj.regions) from
        h Ω.abs hall hmemA
      intro As hndAs hmAs
      induction As with
      | nil => cases hmAs
      | cons B Bs ih =>
        simp only [List.map_cons, List.nodup_cons, List.mem_map] at hndAs
        simp only [List.map_cons, List.flatMap_cons]
        by_cases hBid : B.absId = A.absId
        · have hndB : ((B :: Bs).map RegionAbs.absId).Nodup :=
            List.nodup_cons.mpr ⟨by simpa [List.mem_map] using hndAs.1, hndAs.2⟩
          have hBA : B = A := list_mem_abs_eq_of_nodup_lift hndB List.mem_cons_self hmAs hBid
          subst hBA
          have hmap_bs : Bs.map (fun C => if C.absId == B.absId then { C with projs := projs' } else C) = Bs :=
            (List.map_congr_left fun C hC => by
              have hne : C.absId ≠ B.absId := fun heq => hndAs.1 ⟨C, hC, heq⟩
              simp [hne]).trans (List.map_id Bs)
          simp only [beq_self_eq_true, ↓reduceIte, hmap_bs]
          exact .append (list_perm_flatMap_lift AbsProj.regions (hperm.symm.filter _)) (.refl _)
        · simp only [beq_false_of_ne hBid, Bool.false_eq_true, ↓reduceIte]
          have hmemA_bs : A ∈ Bs := by
            rcases List.mem_cons.mp hmAs with rfl | hm
            · exact absurd rfl hBid
            · exact hm
          exact .append (.refl _) (ih hndAs.2 hmemA_bs)
    exact hperm_reg.nodup_iff.mpr (hproj.projLoanRegionsNodup σ)

theorem NestedReorgBaseWF.preserves_absPermProjs {Eff : LeanDev.ITree.Effect}
    {Ω_l : State} {A : RegionAbs} {projs' : List AbsProj} {ρ ρ' : SemEnv Eff}
    (hwf : NestedReorgBaseWF Ω_l ρ) (hA : Ω_l.findAbs? A.absId = some A)
    (hperm : A.projs.Perm projs') (huniqKp : AbsProj.hasUniqueKeyPresLoans A.projs = Bool.true)
    (huniq : Ω_l.UniqueAbsAt A.absId)
    (hρ : ∀ σ, ρ'.vars.lookup? (.sym σ) = ρ.vars.lookup? (.sym σ)) :
    NestedReorgBaseWF (Ω_l.updateAbsProjs A.absId projs') ρ' := by
  have hmemA := List.mem_of_find?_eq_some hA
  refine nestedReorgBaseWF_of_stateRel hwf
    (.absPermProjs (E := Eff) (k_r := fun _ => LeanDev.ITree.ITree.ret ()) hA hperm huniqKp
      ⟨hwf.pendingProjSlotWF.inSlotNodup A hmemA, hwf.pendingProjSlotWF.outSlotNodup A hmemA⟩ huniq)
    (stateSymWT_congr_env_nonSym_lift (fun σ τ hc => by
      rcases hc with ⟨id, v, hg, hv⟩ | ⟨B, hB, w, hw, hws⟩
      · exact hwf.symWT σ τ (.inl ⟨id, v, hg, hv⟩)
      · obtain ⟨B₀, hB₀, rfl⟩ := List.mem_map.mp hB
        exact hwf.symWT σ τ (.inr ⟨B₀, hB₀, w, (by split at hw <;> exact hw), hws⟩)) hρ)
    (stateProjWF_preserves_absPermProjs_lift hwf.wf.allUniqueAbs hwf.projWF hA hperm)
    (hwf.waitsOnWF.updateAbsProjs A.absId projs')
    { loan_ty := fun C hC ℓ τ R hp => by
        obtain ⟨C₀, hC₀, rfl⟩ := List.mem_map.mp hC
        by_cases hid : C₀.absId = A.absId
        · have hCA := list_mem_abs_eq_of_nodup_lift hwf.wf.allUniqueAbs hC₀ hmemA hid; subst hCA
          simp only [beq_self_eq_true, ↓reduceIte] at hp
          exact hwf.pendingProjWF.loan_ty C₀ hC₀ ℓ τ R (hperm.symm.subset hp)
        · simp only [beq_false_of_ne hid, Bool.false_eq_true, ↓reduceIte] at hp
          exact hwf.pendingProjWF.loan_ty C₀ hC₀ ℓ τ R hp
      loan_borrow := fun C hC ℓ τ R hp => by
        obtain ⟨C₀, hC₀, rfl⟩ := List.mem_map.mp hC
        have hp₀ : .pendingProjLoans ℓ τ R ∈ C₀.projs := by
          by_cases hid : C₀.absId = A.absId
          · have hCA := list_mem_abs_eq_of_nodup_lift hwf.wf.allUniqueAbs hC₀ hmemA hid; subst hCA
            simp only [beq_self_eq_true, ↓reduceIte] at hp
            exact hperm.symm.subset hp
          · simp only [beq_false_of_ne hid, Bool.false_eq_true, ↓reduceIte] at hp
            exact hp
        obtain ⟨B, hB, hbm, hw⟩ := hwf.pendingProjWF.loan_borrow C₀ hC₀ ℓ τ R hp₀
        exact ⟨if B.absId == A.absId then { B with projs := projs' } else B,
          List.mem_map.mpr ⟨B, hB, rfl⟩, by split <;> exact hbm,
          by by_cases hBidB : B.absId = A.absId <;> by_cases hBidC : C₀.absId = A.absId <;>
            simp [hBidB, hBidC] <;> first | exact hw | exact hBidB ▸ hw⟩
      borrow_ty := fun C hC ℓ τ R hp => by
        obtain ⟨C₀, hC₀, rfl⟩ := List.mem_map.mp hC
        by_cases hid : C₀.absId = A.absId
        · have hCA := list_mem_abs_eq_of_nodup_lift hwf.wf.allUniqueAbs hC₀ hmemA hid; subst hCA
          simp only [beq_self_eq_true, ↓reduceIte] at hp
          exact hwf.pendingProjWF.borrow_ty C₀ hC₀ ℓ τ R (hperm.symm.subset hp)
        · simp only [beq_false_of_ne hid, Bool.false_eq_true, ↓reduceIte] at hp
          exact hwf.pendingProjWF.borrow_ty C₀ hC₀ ℓ τ R hp
      borrow_loan := fun C hC ℓ τ R hp => by
        obtain ⟨C₀, hC₀, rfl⟩ := List.mem_map.mp hC
        have hp₀ : .pendingProjBorrows ℓ τ R ∈ C₀.projs := by
          by_cases hid : C₀.absId = A.absId
          · have hCA := list_mem_abs_eq_of_nodup_lift hwf.wf.allUniqueAbs hC₀ hmemA hid; subst hCA
            simp only [beq_self_eq_true, ↓reduceIte] at hp
            exact hperm.symm.subset hp
          · simp only [beq_false_of_ne hid, Bool.false_eq_true, ↓reduceIte] at hp
            exact hp
        rcases hwf.pendingProjWF.borrow_loan C₀ hC₀ ℓ τ R hp₀ with ⟨id, v, hg, hc⟩ | ⟨B, hB, hc⟩
        · exact .inl ⟨id, v, hg, hc⟩
        · exact .inr ⟨if B.absId == A.absId then { B with projs := projs' } else B,
            List.mem_map.mpr ⟨B, hB, rfl⟩, by split <;> exact hc⟩ }
    (fun B hB w hw => by
      obtain ⟨B₀, hB₀, rfl⟩ := List.mem_map.mp hB
      exact hwf.absNoNestedRef B₀ hB₀ w (by split at hw <;> exact hw))

private theorem val_containsSymWithTy_substLoan_lift (v : Val) (ℓ_new ℓ_old : Loan) (σ : SymId) (τ : Ty) :
    valContainsSymWithTy (v.substLoan ℓ_new ℓ_old) σ τ = valContainsSymWithTy v σ τ := by
  induction v with
  | lit _ | rawPtr _ _ _ | bot _ | ignored _ | sym _ _ | symB _ _ | loanMut _ _
  | borrowShr _ _ | borrowRes _ _ =>
    simp [Val.substLoan, valContainsSymWithTy]
  | left _ _ ih | right _ _ ih | loanShr _ _ ih | borrowMut _ _ ih =>
    simpa [Val.substLoan, valContainsSymWithTy] using ih
  | pair _ _ ih₀ ih₁ =>
    simp [Val.substLoan, valContainsSymWithTy, ih₀, ih₁]

private theorem val_containsLoanMut_substLoan_lift (v : Val) (ℓ_new ℓ_old ℓ : Loan)
    (hno : v.containsLoan ℓ_new = Bool.false) (hne : ℓ ≠ ℓ_new) (hne_old : ℓ ≠ ℓ_old) :
    (v.substLoan ℓ_new ℓ_old).containsLoanMut ℓ = v.containsLoanMut ℓ := by
  induction v with
  | lit _ | rawPtr _ _ _ | bot _ | ignored _ | sym _ _ | symB _ _
  | borrowShr _ _ | borrowRes _ _ =>
    simp [Val.substLoan, Val.containsLoanMut]
  | loanMut ℓ' _ =>
    dsimp only [Val.substLoan, Val.containsLoanMut]
    by_cases h1 : ℓ' = ℓ_old
    · subst h1; simp only [beq_self_eq_true, ↓reduceIte]
      rw [beq_false_of_ne hne, beq_false_of_ne hne_old]
    · simp [h1]
  | left _ _ ih | right _ _ ih => exact ih hno
  | loanShr _ _ ih =>
    simp only [Val.containsLoan, Bool.or_eq_false_iff] at hno
    exact ih hno.2
  | pair _ _ ih₀ ih₁ =>
    simp only [Val.containsLoan, Bool.or_eq_false_iff] at hno
    simp [Val.substLoan, Val.containsLoanMut, ih₀ hno.1, ih₁ hno.2]
  | borrowMut _ _ ih =>
    simp only [Val.containsLoan, Bool.or_eq_false_iff] at hno
    simp [Val.substLoan, Val.containsLoanMut, ih hno.2]

private theorem val_containsBorrowMut_substLoan_lift (v : Val) (ℓ_new ℓ_old ℓ : Loan)
    (hno : v.containsLoan ℓ_new = Bool.false) (hne : ℓ ≠ ℓ_new) (hne_old : ℓ ≠ ℓ_old) :
    (v.substLoan ℓ_new ℓ_old).containsBorrowMut ℓ = v.containsBorrowMut ℓ := by
  induction v with
  | lit _ | rawPtr _ _ _ | bot _ | ignored _ | sym _ _ | symB _ _
  | loanMut _ _ | borrowShr _ _ | borrowRes _ _ =>
    simp [Val.substLoan, Val.containsBorrowMut]
  | left _ _ ih | right _ _ ih => exact ih hno
  | loanShr _ _ ih =>
    simp only [Val.containsLoan, Bool.or_eq_false_iff] at hno
    exact ih hno.2
  | pair _ _ ih₀ ih₁ =>
    simp only [Val.containsLoan, Bool.or_eq_false_iff] at hno
    simp [Val.substLoan, Val.containsBorrowMut, ih₀ hno.1, ih₁ hno.2]
  | borrowMut ℓ' _ ih =>
    simp only [Val.containsLoan, Bool.or_eq_false_iff] at hno
    dsimp only [Val.substLoan, Val.containsBorrowMut]
    by_cases h1 : ℓ' = ℓ_old
    · subst h1; simp only [beq_self_eq_true, ↓reduceIte]
      rw [beq_false_of_ne hne, beq_false_of_ne hne_old, ih hno.2]
    · simp [h1, ih hno.2]

private theorem absBorrowMutPayloadOK_substLoan_lift (v : Val) (ℓ_new ℓ_old : Loan) :
    absBorrowMutPayloadOK (v.substLoan ℓ_new ℓ_old) = absBorrowMutPayloadOK v := by
  induction v <;> simp_all [Val.substLoan, absBorrowMutPayloadOK]

private theorem absValNoNestedRef_substLoan_lift (v : Val) (ℓ_new ℓ_old : Loan) :
    absValNoNestedRef (v.substLoan ℓ_new ℓ_old) = absValNoNestedRef v := by
  induction v with
  | lit _ | rawPtr _ _ _ | bot _ | ignored _ | sym _ _ | symB _ _ | loanMut _ _
  | borrowShr _ _ | borrowRes _ _ => simp [Val.substLoan, absValNoNestedRef]
  | left _ _ ih | right _ _ ih | loanShr _ _ ih =>
    simpa [Val.substLoan, absValNoNestedRef] using ih
  | pair _ _ ih₀ ih₁ => simp [Val.substLoan, absValNoNestedRef, ih₀, ih₁]
  | borrowMut _ w => simp [Val.substLoan, absValNoNestedRef, absBorrowMutPayloadOK_substLoan_lift]

theorem NestedReorgBaseWF.preserves_substLoan {Eff : LeanDev.ITree.Effect}
    {Ω_l : State} {ℓ_new ℓ_old : Loan} {ρ : SemEnv Eff}
    (hwf : NestedReorgBaseWF Ω_l ρ) (hfresh : Ω_l.FreshLoan ℓ_new) (hvalid : Ω_l.ValidSubstLoan ℓ_old) :
    NestedReorgBaseWF (Ω_l.substLoan ℓ_new ℓ_old) ρ := by
  refine nestedReorgBaseWF_of_stateRel hwf
    (.substLoan (E := Eff) (k_r := fun _ => LeanDev.ITree.ITree.ret ()) hfresh hvalid)
    (fun σ τ hc => by
      rcases hc with ⟨id, w, hid, hw⟩ | ⟨A, hA, w, hw, hws⟩
      · simp only [State.substLoan_apply, Option.map_eq_some_iff] at hid
        rcases hid with ⟨u, hu, rfl⟩
        rw [val_containsSymWithTy_substLoan_lift] at hw
        exact hwf.symWT σ τ (.inl ⟨id, u, hu, hw⟩)
      · obtain ⟨B, hB, rfl⟩ := List.mem_map.mp hA
        obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hw
        rw [val_containsSymWithTy_substLoan_lift] at hws
        exact hwf.symWT σ τ (.inr ⟨B, hB, u, hu, hws⟩))
    (StateProjWF.preserves_substLoan hwf.projWF hfresh)
    (hwf.waitsOnWF.substLoan ℓ_new ℓ_old)
    (StateRelITree.substLoan_preserves_pendingProjWF hwf.pendingProjWF)
    (fun B hB w hw => by
      obtain ⟨B₀, hB₀, rfl⟩ := List.mem_map.mp hB
      obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hw
      rw [absValNoNestedRef_substLoan_lift]
      exact hwf.absNoNestedRef B₀ hB₀ u hu)

private theorem val_containsSymWithTy_substSymB_lift {v : Val} {σ_new σ_old s : SymId} {τ : Ty}
    (hfr : v.containsSym σ_new = Bool.false) :
    valContainsSymWithTy (v.substSymB σ_new σ_old) s τ = Bool.true →
      valContainsSymWithTy v (if s == σ_new then σ_old else s) τ = Bool.true := by
  intro hcv
  induction v with
  | sym s₀ τ₀ =>
    simp only [Val.substSymB, valContainsSymWithTy, Bool.and_eq_true, beq_iff_eq] at hcv
    rcases hcv with ⟨rfl, rfl⟩
    have hne : s₀ ≠ σ_new := fun he => by subst he; simp [Val.containsSym] at hfr
    simp [hne, valContainsSymWithTy]
  | symB s₀ τ₀ =>
    simp only [Val.substSymB, valContainsSymWithTy, Bool.and_eq_true, beq_iff_eq] at hcv
    rcases hcv with ⟨hs, rfl⟩
    have hne : s₀ ≠ σ_new := fun he => by subst he; simp [Val.containsSym] at hfr
    have hinv : (if (s == σ_new) = Bool.true then σ_old else s) = s₀ := by
      rw [← hs]; by_cases hso : s₀ = σ_old <;> simp [hso, hne]
    simp only [valContainsSymWithTy, hinv]; simp
  | left _ _ ih | right _ _ ih | borrowMut _ _ ih | loanShr _ _ ih => exact ih hfr hcv
  | pair _ _ ih₀ ih₁ =>
    simp only [Val.containsSym, Bool.or_eq_false_iff] at hfr
    simp only [Val.substSymB, valContainsSymWithTy, Bool.or_eq_true] at hcv ⊢
    exact hcv.imp (ih₀ hfr.1) (ih₁ hfr.2)
  | lit _ | rawPtr _ _ _ | bot _ | loanMut _ _ | borrowShr _ _ | borrowRes _ _ | ignored _ =>
    simp [Val.substSymB, valContainsSymWithTy] at hcv

private theorem val_containsLoanMut_substSymB_lift (σ_new σ_old ℓ : Loan) (v : Val) :
    (v.substSymB σ_new σ_old).containsLoanMut ℓ = v.containsLoanMut ℓ := by
  induction v <;> simp [Val.substSymB, Val.containsLoanMut, *]

private theorem val_containsBorrowMut_substSymB_lift (σ_new σ_old ℓ : Loan) (v : Val) :
    (v.substSymB σ_new σ_old).containsBorrowMut ℓ = v.containsBorrowMut ℓ := by
  induction v <;> simp [Val.substSymB, Val.containsBorrowMut, *]

private theorem pendingProjWF_substSymB_lift {Ω : State} (hwf : Ω.PendingProjWF)
    (σ_new σ_old : SymId) : (Ω.substSymB σ_new σ_old).PendingProjWF := by
  have hp_iff : ∀ A : RegionAbs, ∀ ℓ τ R,
      (.pendingProjLoans ℓ τ R ∈ (A.substSymB σ_new σ_old).projs ↔ .pendingProjLoans ℓ τ R ∈ A.projs) ∧
      (.pendingProjBorrows ℓ τ R ∈ (A.substSymB σ_new σ_old).projs ↔ .pendingProjBorrows ℓ τ R ∈ A.projs) := by
    intro A ℓ τ R
    refine ⟨⟨fun hm => ?_, fun hm => List.mem_map.mpr ⟨_, hm, rfl⟩⟩,
            ⟨fun hm => ?_, fun hm => List.mem_map.mpr ⟨_, hm, rfl⟩⟩⟩
    · obtain ⟨p, hp, hpe⟩ := List.mem_map.mp hm
      cases p with
      | pendingProjLoans ℓ' τ' R' =>
        simp only [AbsProj.substSymB, AbsProj.pendingProjLoans.injEq] at hpe
        rcases hpe with ⟨rfl, rfl, rfl⟩; exact hp
      | _ => simp [AbsProj.substSymB] at hpe
    · obtain ⟨p, hp, hpe⟩ := List.mem_map.mp hm
      cases p with
      | pendingProjBorrows ℓ' τ' R' =>
        simp only [AbsProj.substSymB, AbsProj.pendingProjBorrows.injEq] at hpe
        rcases hpe with ⟨rfl, rfl, rfl⟩; exact hp
      | _ => simp [AbsProj.substSymB] at hpe
  refine
    { loan_ty := fun C hC ℓ τ R hp => by
        obtain ⟨C₀, hC₀, rfl⟩ := List.mem_map.mp hC
        exact hwf.loan_ty C₀ hC₀ ℓ τ R ((hp_iff C₀ ℓ τ R).1.mp hp)
      loan_borrow := fun C hC ℓ τ R hp => by
        obtain ⟨C₀, hC₀, rfl⟩ := List.mem_map.mp hC
        obtain ⟨B, hB, hbm, hw⟩ := hwf.loan_borrow C₀ hC₀ ℓ τ R ((hp_iff C₀ ℓ τ R).1.mp hp)
        exact ⟨B.substSymB σ_new σ_old, List.mem_map.mpr ⟨B, hB, rfl⟩,
          List.mem_map.mpr ⟨.borrowMut ℓ (.ignored τ), hbm, rfl⟩, hw⟩
      borrow_ty := fun C hC ℓ τ R hp => by
        obtain ⟨C₀, hC₀, rfl⟩ := List.mem_map.mp hC
        exact hwf.borrow_ty C₀ hC₀ ℓ τ R ((hp_iff C₀ ℓ τ R).2.mp hp)
      borrow_loan := fun C hC ℓ τ R hp => by
        obtain ⟨C₀, hC₀, rfl⟩ := List.mem_map.mp hC
        rcases hwf.borrow_loan C₀ hC₀ ℓ τ R ((hp_iff C₀ ℓ τ R).2.mp hp) with ⟨id, v, hg, hcm⟩ | ⟨B, hB, hcm⟩
        · exact .inl ⟨id, v.substSymB σ_new σ_old, by simp [State.substSymB_apply, hg], by
            rw [val_containsLoanMut_substSymB_lift]; exact hcm⟩
        · refine .inr ⟨B.substSymB σ_new σ_old, List.mem_map.mpr ⟨B, hB, rfl⟩, ?_⟩
          dsimp only [RegionAbs.containsLoanMut, RegionAbs.substSymB] at hcm ⊢
          simp only [List.any_eq_true, List.mem_map] at hcm ⊢
          obtain ⟨v, hv, hcmv⟩ := hcm
          exact ⟨v.substSymB σ_new σ_old, ⟨v, hv, rfl⟩, by rw [val_containsLoanMut_substSymB_lift]; exact hcmv⟩ }

private theorem absBorrowMutPayloadOK_substSymB_lift (u : Val) (σ_new σ_old : SymId)
    (hu : absBorrowMutPayloadOK u = Bool.true) :
    absBorrowMutPayloadOK (u.substSymB σ_new σ_old) = Bool.true := by
  induction u <;> simp_all [Val.substSymB, absBorrowMutPayloadOK]

private theorem absValNoNestedRef_substSymB_lift (u : Val) (σ_new σ_old : SymId)
    (hu : absValNoNestedRef u = Bool.true) :
    absValNoNestedRef (u.substSymB σ_new σ_old) = Bool.true := by
  induction u with
  | borrowMut _ w =>
    simp only [absValNoNestedRef] at hu
    simp [Val.substSymB, absValNoNestedRef, absBorrowMutPayloadOK_substSymB_lift _ _ _ hu]
  | left _ _ ih | right _ _ ih | loanShr _ _ ih =>
    simpa [Val.substSymB, absValNoNestedRef] using ih hu
  | pair _ _ ih₀ ih₁ =>
    simp only [absValNoNestedRef, Bool.and_eq_true] at hu
    simp [Val.substSymB, absValNoNestedRef, ih₀ hu.1, ih₁ hu.2]
  | _ => simp [Val.substSymB, absValNoNestedRef]

theorem NestedReorgBaseWF.preserves_substSymB_none {Eff : LeanDev.ITree.Effect}
    {Ω_l : State} {σ_new σ_old : SymId} {ρ : SemEnv Eff}
    (hwf : NestedReorgBaseWF Ω_l ρ) (hbound : Ω_l.containsSym σ_old = Bool.true)
    (hfresh : Ω_l.FreshSym σ_new) (hvals : Ω_l.hasValsSym σ_old = Bool.true)
    (hnone : ρ.getVar (.sym σ_old) = none) :
    NestedReorgBaseWF (Ω_l.substSymB σ_new σ_old) ρ := by
  refine nestedReorgBaseWF_of_stateRel hwf
    (.substSymB (E := Eff) (k_r := fun _ => LeanDev.ITree.ITree.ret ()) hbound hfresh hvals)
    (fun s τ hc => by
      have hne_s : s ≠ σ_new := by
        intro hse; subst s
        rcases hc with ⟨id, w, hg, hcw⟩ | ⟨B, hB, w, hw, hcw⟩
        · rw [State.substSymB_apply, Option.map_eq_some_iff] at hg
          obtain ⟨v, hv, rfl⟩ := hg
          have hfr : v.containsSym σ_new = Bool.false := Bool.eq_false_iff.mpr fun h => hfresh (.inl ⟨id, v, hv, h⟩)
          have hco := val_containsSymWithTy_substSymB_lift hfr hcw
          simp only [beq_self_eq_true, ↓reduceIte] at hco
          obtain ⟨_, hlk, _⟩ := hwf.symWT σ_old τ (.inl ⟨id, v, hv, hco⟩)
          have hget : ρ.getVar (.sym σ_old) = some _ := hlk
          rw [hnone] at hget; cases hget
        · obtain ⟨A, hA, rfl⟩ := List.mem_map.mp hB
          obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hw
          have hfr : v.containsSym σ_new = Bool.false := Bool.eq_false_iff.mpr fun h => hfresh (.inr ⟨A, hA, by
            simp only [RegionAbs.containsSym, RegionAbs.containsValsSym, Bool.or_eq_true, List.any_eq_true]
            exact .inl ⟨v, hv, h⟩⟩)
          have hco := val_containsSymWithTy_substSymB_lift hfr hcw
          simp only [beq_self_eq_true, ↓reduceIte] at hco
          obtain ⟨_, hlk, _⟩ := hwf.symWT σ_old τ (.inr ⟨A, hA, v, hv, hco⟩)
          have hget : ρ.getVar (.sym σ_old) = some _ := hlk
          rw [hnone] at hget; cases hget
      have hc_orig : stateContainsSymWithTy Ω_l s τ := by
        rcases hc with ⟨id, w, hg, hcw⟩ | ⟨B, hB, w, hw, hcw⟩
        · rw [State.substSymB_apply, Option.map_eq_some_iff] at hg
          obtain ⟨v, hv, rfl⟩ := hg
          have hfr : v.containsSym σ_new = Bool.false := Bool.eq_false_iff.mpr fun h => hfresh (.inl ⟨id, v, hv, h⟩)
          have hco := val_containsSymWithTy_substSymB_lift hfr hcw
          simp only [beq_false_of_ne hne_s, Bool.false_eq_true, ↓reduceIte] at hco
          exact .inl ⟨id, v, hv, hco⟩
        · obtain ⟨A, hA, rfl⟩ := List.mem_map.mp hB
          obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hw
          have hfr : v.containsSym σ_new = Bool.false := Bool.eq_false_iff.mpr fun h => hfresh (.inr ⟨A, hA, by
            simp only [RegionAbs.containsSym, RegionAbs.containsValsSym, Bool.or_eq_true, List.any_eq_true]
            exact .inl ⟨v, hv, h⟩⟩)
          have hco := val_containsSymWithTy_substSymB_lift hfr hcw
          simp only [beq_false_of_ne hne_s, Bool.false_eq_true, ↓reduceIte] at hco
          exact .inr ⟨A, hA, v, hv, hco⟩
      exact hwf.symWT s τ hc_orig)
    (hwf.projWF.preserves_substSymB hfresh)
    (hwf.waitsOnWF.substSymB σ_new σ_old)
    (pendingProjWF_substSymB_lift hwf.pendingProjWF σ_new σ_old)
    (fun B hB w hw => by
      obtain ⟨B₀, hB₀, rfl⟩ := List.mem_map.mp hB
      obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hw
      exact absValNoNestedRef_substSymB_lift _ _ _ (hwf.absNoNestedRef B₀ hB₀ u hu))

theorem NestedReorgBaseWF.preserves_substSymB {Eff : LeanDev.ITree.Effect}
    {Ω_l : State} {σ_new σ_old : SymId} {ρ : SemEnv Eff}
    (hwf : NestedReorgBaseWF Ω_l ρ) (hbound : Ω_l.containsSym σ_old = Bool.true)
    (hfresh : Ω_l.FreshSym σ_new) (hvals : Ω_l.hasValsSym σ_old = Bool.true)
    {dv : DataVal} (hdv : ρ.getVar (.sym σ_old) = some dv) :
    NestedReorgBaseWF (Ω_l.substSymB σ_new σ_old) (ρ.setVar (.sym σ_new) dv) := by
  refine nestedReorgBaseWF_of_stateRel hwf
    (.substSymB (E := Eff) (k_r := fun _ => LeanDev.ITree.ITree.ret ()) hbound hfresh hvals)
    (fun s τ hc => by
      have hc_orig : stateContainsSymWithTy Ω_l (if s == σ_new then σ_old else s) τ := by
        rcases hc with ⟨id, w, hg, hcw⟩ | ⟨B, hB, w, hw, hcw⟩
        · rw [State.substSymB_apply, Option.map_eq_some_iff] at hg
          obtain ⟨v, hv, rfl⟩ := hg
          have hfr : v.containsSym σ_new = Bool.false := Bool.eq_false_iff.mpr fun h => hfresh (.inl ⟨id, v, hv, h⟩)
          exact .inl ⟨id, v, hv, val_containsSymWithTy_substSymB_lift hfr hcw⟩
        · obtain ⟨A, hA, rfl⟩ := List.mem_map.mp hB
          obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hw
          have hfr : v.containsSym σ_new = Bool.false := Bool.eq_false_iff.mpr fun h => hfresh (.inr ⟨A, hA, by
            simp only [RegionAbs.containsSym, RegionAbs.containsValsSym, Bool.or_eq_true, List.any_eq_true]
            exact .inl ⟨v, hv, h⟩⟩)
          exact .inr ⟨A, hA, v, hv, val_containsSymWithTy_substSymB_lift hfr hcw⟩
      obtain ⟨hv, hget_orig, hty⟩ := hwf.symWT (if s == σ_new then σ_old else s) τ hc_orig
      by_cases hs : s = σ_new
      · subst hs; simp only [beq_self_eq_true, ↓reduceIte] at hget_orig
        rw [hdv] at hget_orig; cases hget_orig
        exact ⟨dv, by simp [SemEnv.getVar, SemEnv.setVar], hty⟩
      · simp only [beq_false_of_ne hs, Bool.false_eq_true, ↓reduceIte] at hget_orig
        exact ⟨hv, by simpa [SemEnv.getVar, SemEnv.setVar, VarKey.sym.injEq, hs] using hget_orig, hty⟩)
    (hwf.projWF.preserves_substSymB hfresh)
    (hwf.waitsOnWF.substSymB σ_new σ_old)
    (pendingProjWF_substSymB_lift hwf.pendingProjWF σ_new σ_old)
    (fun B hB w hw => by
      obtain ⟨B₀, hB₀, rfl⟩ := List.mem_map.mp hB
      obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hw
      exact absValNoNestedRef_substSymB_lift _ _ _ (hwf.absNoNestedRef B₀ hB₀ u hu))

private theorem noLoanMut_noBorrowMut_of_noLoansOrBorrows_lift {v : Val}
    (h : v.hasNoLoansOrBorrows = Bool.true) :
    (∀ ℓ, v.containsLoanMut ℓ = Bool.false) ∧ (∀ ℓ, v.containsBorrowMut ℓ = Bool.false) := by
  induction v with
  | lit _ | rawPtr _ _ _ | bot _ | sym _ _ | symB _ _ | ignored _ =>
    exact ⟨fun _ => rfl, fun _ => rfl⟩
  | loanMut _ _ | borrowMut _ _ | loanShr _ _ | borrowShr _ _ | borrowRes _ _ =>
    simp [Val.hasNoLoansOrBorrows] at h
  | left _ _ ih | right _ _ ih => exact ih h
  | pair _ _ ih₀ ih₁ =>
    simp only [Val.hasNoLoansOrBorrows, Bool.and_eq_true] at h
    exact ⟨fun ℓ => by simp [Val.containsLoanMut, (ih₀ h.1).1, (ih₁ h.2).1],
           fun ℓ => by simp [Val.containsBorrowMut, (ih₀ h.1).2, (ih₁ h.2).2]⟩

private theorem noLoanMut_noBorrowMut_of_isPlainVal_lift {v : Val}
    (h : v.isPlainVal = Bool.true) :
    (∀ ℓ, v.containsLoanMut ℓ = Bool.false) ∧ (∀ ℓ, v.containsBorrowMut ℓ = Bool.false) := by
  induction v with
  | lit _ | rawPtr _ _ _ | sym _ _ | symB _ _ => exact ⟨fun _ => rfl, fun _ => rfl⟩
  | bot _ | loanMut _ _ | borrowMut _ _
  | loanShr _ _ | borrowShr _ _ | borrowRes _ _ | ignored _ =>
    simp [Val.isPlainVal] at h
  | left _ _ ih | right _ _ ih => exact ih h
  | pair _ _ ih₀ ih₁ =>
    simp only [Val.isPlainVal, Bool.and_eq_true] at h
    exact ⟨fun ℓ => by simp [Val.containsLoanMut, (ih₀ h.1).1, (ih₁ h.2).1],
           fun ℓ => by simp [Val.containsBorrowMut, (ih₀ h.1).2, (ih₁ h.2).2]⟩

private theorem toAbs_basic_props_lift {v : Val} {As : List RegionAbs} (h : ToAbs v As) :
    (∀ A ∈ As, A.waitsOn = []) ∧
    (∀ A ∈ As, ∀ p ∈ A.projs, p.isPending = Bool.false) ∧
    (∀ A ∈ As, ∀ w ∈ A.vals, ∀ σ τ, valContainsSymWithTy w σ τ = Bool.true →
      valContainsSymWithTy v σ τ = Bool.true) ∧
    (∀ A ∈ As, ∀ w ∈ A.vals, ∀ σ, w.containsSym σ = Bool.true → v.containsSym σ = Bool.true) ∧
    (∀ ℓ, v.containsLoanMut ℓ = Bool.true → ∃ A ∈ As, A.containsLoanMut ℓ = Bool.true) ∧
    (∀ ℓ, v.containsBorrowMut ℓ = Bool.true → ∃ A ∈ As, A.containsBorrowMut ℓ = Bool.true) := by
  induction h with
  | @empty w hw =>
    have hno := noLoanMut_noBorrowMut_of_noLoansOrBorrows_lift hw
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro _ h; cases h
    · intro _ h; cases h
    · intro _ h; cases h
    · intro _ h; cases h
    · intro ℓ hc; rw [hno.1 ℓ] at hc; cases hc
    · intro ℓ hc; rw [hno.2 ℓ] at hc; cases hc
  | @plain absId regions w hw =>
    have hno := noLoanMut_noBorrowMut_of_isPlainVal_lift hw
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro A hA; rcases List.mem_singleton.mp hA with rfl; rfl
    · intro A hA p hp; rcases List.mem_singleton.mp hA with rfl; cases hp
    · intro A hA x hx σ τ hc; rcases List.mem_singleton.mp hA with rfl; rcases List.mem_singleton.mp hx with rfl; exact hc
    · intro A hA x hx σ hc; rcases List.mem_singleton.mp hA with rfl; rcases List.mem_singleton.mp hx with rfl; exact hc
    · intro ℓ hc; rw [hno.1 ℓ] at hc; cases hc
    · intro ℓ hc; rw [hno.2 ℓ] at hc; cases hc
  | sumLeft _ ih | sumRight _ ih =>
    obtain ⟨w, np, cs, cs1, lm, bm⟩ := ih
    exact ⟨w, np, fun A hA x hx σ τ hc => by simp [valContainsSymWithTy, cs A hA x hx σ τ hc],
      fun A hA x hx σ hc => by simp [Val.containsSym, cs1 A hA x hx σ hc],
      fun ℓ hc => lm ℓ hc, fun ℓ hc => bm ℓ hc⟩
  | pair _ _ _ ihl ihr =>
    obtain ⟨wl, npl, csl, cs1l, lml, bml⟩ := ihl
    obtain ⟨wr, npr, csr, cs1r, lmr, bmr⟩ := ihr
    refine ⟨fun A hA => (List.mem_append.mp hA).elim (wl A) (wr A),
      fun A hA => (List.mem_append.mp hA).elim (npl A) (npr A),
      fun A hA x hx σ τ hc => by
        simp only [valContainsSymWithTy, Bool.or_eq_true]
        exact (List.mem_append.mp hA).elim (fun hl => .inl (csl A hl x hx σ τ hc)) (fun hr => .inr (csr A hr x hx σ τ hc)),
      fun A hA x hx σ hc => by
        simp only [Val.containsSym, Bool.or_eq_true]
        exact (List.mem_append.mp hA).elim (fun hl => .inl (cs1l A hl x hx σ hc)) (fun hr => .inr (cs1r A hr x hx σ hc)),
      fun ℓ hc => by
        simp only [Val.containsLoanMut, Bool.or_eq_true] at hc
        rcases hc with h | h
        · obtain ⟨A, hA, ha⟩ := lml ℓ h; exact ⟨A, List.mem_append_left _ hA, ha⟩
        · obtain ⟨A, hA, ha⟩ := lmr ℓ h; exact ⟨A, List.mem_append_right _ hA, ha⟩,
      fun ℓ hc => by
        simp only [Val.containsBorrowMut, Bool.or_eq_true] at hc
        rcases hc with h | h
        · obtain ⟨A, hA, ha⟩ := bml ℓ h; exact ⟨A, List.mem_append_left _ hA, ha⟩
        · obtain ⟨A, hA, ha⟩ := bmr ℓ h; exact ⟨A, List.mem_append_right _ hA, ha⟩⟩
  | sharedBorrow absId regions ℓ τ =>
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro A hA; rcases List.mem_singleton.mp hA with rfl; rfl
    · intro A hA p hp; rcases List.mem_singleton.mp hA with rfl; cases hp
    · intro A hA x hx σ τ' hc; rcases List.mem_singleton.mp hA with rfl; rcases List.mem_singleton.mp hx with rfl; exact hc
    · intro A hA x hx σ hc; rcases List.mem_singleton.mp hA with rfl; rcases List.mem_singleton.mp hx with rfl; exact hc
    · intro ℓ' hc; simp [Val.containsLoanMut] at hc
    · intro ℓ' hc; simp [Val.containsBorrowMut] at hc
  | sharedLoan absId regions ℓ v =>
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro A hA; rcases List.mem_singleton.mp hA with rfl; rfl
    · intro A hA p hp; rcases List.mem_singleton.mp hA with rfl; cases hp
    · intro A hA x hx σ τ' hc; rcases List.mem_singleton.mp hA with rfl; rcases List.mem_singleton.mp hx with rfl; exact hc
    · intro A hA x hx σ hc; rcases List.mem_singleton.mp hA with rfl; rcases List.mem_singleton.mp hx with rfl; exact hc
    · intro ℓ' hc; exact ⟨_, List.mem_cons_self, by simp [RegionAbs.containsLoanMut, hc]⟩
    · intro ℓ' hc; exact ⟨_, List.mem_cons_self, by simp [RegionAbs.containsBorrowMut, hc]⟩
  | mutLoan absId regions ℓ τ =>
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro A hA; rcases List.mem_singleton.mp hA with rfl; rfl
    · intro A hA p hp; rcases List.mem_singleton.mp hA with rfl; cases hp
    · intro A hA x hx σ τ' hc; rcases List.mem_singleton.mp hA with rfl; rcases List.mem_singleton.mp hx with rfl; exact hc
    · intro A hA x hx σ hc; rcases List.mem_singleton.mp hA with rfl; rcases List.mem_singleton.mp hx with rfl; exact hc
    · intro ℓ' hc; exact ⟨_, List.mem_cons_self, by simp [RegionAbs.containsLoanMut, hc]⟩
    · intro ℓ' hc; simp [Val.containsBorrowMut] at hc
  | @mutBorrow ℓ₀ v₀ As₀ absId₀ reg₀ τ₀ hnb hinner _ _ _ ih =>
    obtain ⟨wi, npi, csi, cs1i, lmi, bmi⟩ := ih
    refine ⟨fun A hA => by rcases List.mem_singleton.mp hA with rfl; rfl,
      fun A hA p hp => by
        rcases List.mem_singleton.mp hA with rfl
        obtain ⟨B, hB, hpB⟩ := List.mem_flatMap.mp hp
        exact npi B hB p hpB,
      fun A hA x hx σ τ' hc => by
        rcases List.mem_singleton.mp hA with rfl
        rcases List.mem_cons.mp hx with rfl | hx_in
        · simp [valContainsSymWithTy] at hc
        · obtain ⟨B, hB, hxB⟩ := List.mem_flatMap.mp hx_in
          simp only [valContainsSymWithTy]; exact csi B hB x hxB σ τ' hc,
      fun A hA x hx σ hc => by
        rcases List.mem_singleton.mp hA with rfl
        rcases List.mem_cons.mp hx with rfl | hx_in
        · simp [Val.containsSym] at hc
        · obtain ⟨B, hB, hxB⟩ := List.mem_flatMap.mp hx_in
          simp only [Val.containsSym]; exact cs1i B hB x hxB σ hc,
      fun ℓ' hc => by
        simp only [Val.containsLoanMut] at hc
        obtain ⟨B, hB, hcm⟩ := lmi ℓ' hc
        simp only [RegionAbs.containsLoanMut, List.any_eq_true] at hcm
        obtain ⟨w, hw, hcw⟩ := hcm
        exact ⟨_, List.mem_cons_self, by
          simp only [RegionAbs.containsLoanMut, List.any_eq_true]
          exact ⟨w, List.mem_cons_of_mem _ (List.mem_flatMap.mpr ⟨B, hB, hw⟩), hcw⟩⟩,
      fun ℓ' hc => by
        simp only [Val.containsBorrowMut, Bool.or_eq_true, beq_iff_eq] at hc
        rcases hc with rfl | hc
        · exact ⟨_, List.mem_cons_self, by
            simp only [RegionAbs.containsBorrowMut, List.any_eq_true]
            exact ⟨.borrowMut ℓ' (.ignored τ₀), List.mem_cons_self, by simp [Val.containsBorrowMut]⟩⟩
        · obtain ⟨B, hB, hbm⟩ := bmi ℓ' hc
          simp only [RegionAbs.containsBorrowMut, List.any_eq_true] at hbm
          obtain ⟨w, hw, hcw⟩ := hbm
          exact ⟨_, List.mem_cons_self, by
            simp only [RegionAbs.containsBorrowMut, List.any_eq_true]
            exact ⟨w, List.mem_cons_of_mem _ (List.mem_flatMap.mpr ⟨B, hB, hw⟩), hcw⟩⟩⟩
  | symB absId regions σ τ _ _ =>
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro A hA; rcases List.mem_singleton.mp hA with rfl; rfl
    · intro A hA p hp
      rcases List.mem_singleton.mp hA with rfl
      obtain ⟨r, _, rfl⟩ := List.mem_map.mp hp; rfl
    · intro A hA x hx _ _ _; rcases List.mem_singleton.mp hA with rfl; cases hx
    · intro A hA x hx _ _; rcases List.mem_singleton.mp hA with rfl; cases hx
    · intro ℓ hc; simp [Val.containsLoanMut] at hc
    · intro ℓ hc; simp [Val.containsBorrowMut] at hc

theorem NestedReorgBaseWF.preserves_toAbs {Eff : LeanDev.ITree.Effect} {R : Type}
    {Ω_l : State} {u : Unnamed} {v : Val} {As : List RegionAbs}
    {k_r k_l : ContITree Eff R} {ρ ρ' : SemEnv Eff} (hwf : NestedReorgBaseWF Ω_l ρ)
    (hlook : Ω_l (.unnamed u) = some v)
    (hto : ToAbsITree (fun ρ => match ρ.getVar (.anon u) with
      | some dv => LeanDev.ITree.ITree.ret dv | none => LeanDev.ITree.ITree.panic) v As k_r k_l)
    (hnodup : (As.map RegionAbs.absId).Nodup) (hfresh : ∀ A ∈ As, Ω_l.FreshAbsId A.absId)
    (hnonNested : ∀ A ∈ As, A.vals.all Val.noNestedMutSlots = Bool.true)
    (hnn_as : ∀ A ∈ As, ∀ w ∈ A.vals, absValNoNestedRef w = Bool.true)
    (hρ : ∀ σ, ρ'.vars.lookup? (.sym σ) = ρ.vars.lookup? (.sym σ)) :
    NestedReorgBaseWF ((Ω_l.erase (.unnamed u)).pushAbsList As) ρ' := by
  have hbp := toAbs_basic_props_lift hto.toToAbs
  have hmem_erase : ∀ id w, (Ω_l.erase (.unnamed u)) id = some w → id ≠ .unnamed u ∧ Ω_l id = some w := by
    intro id w hg
    change Iris.Std.get? (Iris.Std.delete Ω_l.env (.unnamed u)) id = some w at hg
    rw [Iris.Std.LawfulPartialMap.get?_delete (M := StateF)] at hg
    split at hg
    · cases hg
    · exact ⟨Ne.symm ‹_›, hg⟩
  refine nestedReorgBaseWF_of_stateRel hwf
    (.toAbs (k_r := k_r) (k_l := k_l) hlook hto hnodup hfresh hnonNested)
    (stateSymWT_congr_env_nonSym_lift (fun σ τ hc => by
      rcases hc with ⟨id, w, hid, hw⟩ | ⟨A, hA, w, hw, hws⟩
      · exact hwf.symWT σ τ (.inl ⟨id, w, (hmem_erase id w hid).2, hw⟩)
      · rcases List.mem_append.mp hA with hold | hnew
        · exact hwf.symWT σ τ (.inr ⟨A, hold, w, hw, hws⟩)
        · exact hwf.symWT σ τ (.inl ⟨.unnamed u, v, hlook, hbp.2.2.1 A hnew w hw σ τ hws⟩)) hρ)
    (StateProjWF.preserves_toAbs hwf.wf.uniqueLoanMut hwf.wf.uniqueBorrowMut hwf.wf.uniqueSym
      hwf.projWF hlook hto.toToAbs hfresh)
    ((hwf.waitsOnWF.erase (.unnamed u)).pushAbsList_fresh (State.WaitsOnWF.of_all_nil hbp.1)
      (fun A hA => by rintro ⟨B, hB, he⟩; exact hfresh A hA ⟨B, hB, he⟩))
    { loan_ty := fun C hC ℓ τ R hp => by
        rcases List.mem_append.mp hC with hC₀ | hCn
        · exact hwf.pendingProjWF.loan_ty C hC₀ ℓ τ R hp
        · have hf := hbp.2.1 C hCn _ hp; cases hf
      loan_borrow := fun C hC ℓ τ R hp => by
        rcases List.mem_append.mp hC with hC₀ | hCn
        · obtain ⟨B, hB, hbm, hw⟩ := hwf.pendingProjWF.loan_borrow C hC₀ ℓ τ R hp
          exact ⟨B, List.mem_append_left _ hB, hbm, hw⟩
        · have hf := hbp.2.1 C hCn _ hp; cases hf
      borrow_ty := fun C hC ℓ τ R hp => by
        rcases List.mem_append.mp hC with hC₀ | hCn
        · exact hwf.pendingProjWF.borrow_ty C hC₀ ℓ τ R hp
        · have hf := hbp.2.1 C hCn _ hp; cases hf
      borrow_loan := fun C hC ℓ τ R hp => by
        rcases List.mem_append.mp hC with hC₀ | hCn
        · rcases hwf.pendingProjWF.borrow_loan C hC₀ ℓ τ R hp with ⟨id, w, hg, hcm⟩ | ⟨B, hB, hcm⟩
          · by_cases hid : id = .unnamed u
            · subst hid; rw [hlook] at hg; cases hg
              obtain ⟨A, hA, hcmA⟩ := hbp.2.2.2.2.1 ℓ hcm
              exact .inr ⟨A, List.mem_append_right _ hA, hcmA⟩
            · refine .inl ⟨id, w, ?_, hcm⟩
              change Iris.Std.get? (Iris.Std.delete Ω_l.env (.unnamed u)) id = some w
              rw [Iris.Std.LawfulPartialMap.get?_delete (M := StateF)]
              split
              · rename_i heq; exact absurd heq.symm hid
              · exact hg
          · exact .inr ⟨B, List.mem_append_left _ hB, hcm⟩
        · have hf := hbp.2.1 C hCn _ hp; cases hf }
    (fun A hA w hw => by
      rcases List.mem_append.mp hA with hold | hnew
      · exact hwf.absNoNestedRef A hold w hw
      · exact hnn_as A hnew w hw)

private theorem mergeAbs_vals_mem_lift {A₀ A₁ A : RegionAbs} (hm : MergeAbs A₀ A₁ A) :
    ∀ w ∈ A.vals, w ∈ A₀.vals ∨ w ∈ A₁.vals := by
  induction hm with
  | union => intro w hw; exact List.mem_append.mp hw
  | @mutCancel B₀ B₁ B _ _ p₀ s₀ p₁ s₁ hv₀ hv₁ _ ih =>
    intro w hw
    rcases ih w hw with hw₀ | hw₁
    · left; rw [hv₀]; simp only [List.mem_append] at hw₀ ⊢
      rcases hw₀ with hp | hs; exact .inl (.inl hp); exact .inr hs
    · right; rw [hv₁]; simp only [List.mem_append] at hw₁ ⊢
      rcases hw₁ with hp | hs; exact .inl (.inl hp); exact .inr hs
  | @sharedCancel B₀ B₁ B _ _ _ p₁ s₁ _ hv₁ _ ih =>
    intro w hw
    rcases ih w hw with hw₀ | hw₁
    · exact .inl hw₀
    · right; rw [hv₁]; simp only [List.mem_append] at hw₁ ⊢
      rcases hw₁ with hp | hs; exact .inl (.inl hp); exact .inr hs
  | projCancel _ _ _ _ _ ih => exact ih

theorem NestedReorgBaseWF.preserves_mergeAbs {Eff : LeanDev.ITree.Effect} {R : Type}
    {Ω_l : State} {A₀ A₁ A : RegionAbs} {k_r k_l : ContITree Eff R} {ρ ρ' : SemEnv Eff}
    (hwf : NestedReorgBaseWF Ω_l ρ)
    (hA₀ : Ω_l.findAbs? A₀.absId = some A₀) (hA₁ : Ω_l.findAbs? A₁.absId = some A₁)
    (hne : A₀.absId ≠ A₁.absId) (hm : MergeAbsITree A₀ A₁ A k_r k_l)
    (huniq₀ : Ω_l.UniqueAbsAt A₀.absId) (huniq₁ : Ω_l.UniqueAbsAt A₁.absId)
    (hfreshAbs : ((Ω_l.removeAbs A₀.absId).removeAbs A₁.absId).FreshAbsId A.absId)
    (hnoDupShr : ∀ ℓ : Loan, A₁.containsBorrowShrRes ℓ = Bool.true → A.containsBorrowShrRes ℓ = Bool.false →
      ¬ ((Ω_l.removeAbs A₀.absId).removeAbs A₁.absId).containsLoanShr ℓ)
    (hnoDupMut : ∀ ℓ : Loan, A₀.containsLoanMut ℓ = Bool.true → A.containsLoanMut ℓ = Bool.false →
      ((Ω_l.removeAbs A₀.absId).removeAbs A₁.absId).FreshLoan ℓ ∧ A.containsLoan ℓ = Bool.false)
    (hnoUncancMut : ∀ ℓ : Loan, A₀.containsLoanMut ℓ = Bool.true → A₁.containsBorrowMut ℓ = Bool.true →
      A.containsLoanMut ℓ = Bool.false)
    (hnoUncancProj : ∀ (σ : SymId) (τ₀ τ₁ : Ty) (R₀ R₁ : List RegionVar),
      AbsProj.projLoans σ τ₀ R₀ ∈ A₀.projs → AbsProj.projBorrows σ τ₁ R₁ ∈ A₁.projs →
        AbsProj.projLoans σ τ₀ R₀ ∉ A.projs ∧ AbsProj.projBorrows σ τ₁ R₁ ∉ A.projs)
    (hdisjProjBorrows : ∀ p ∈ A₀.projBorrowsData, ∀ q ∈ A₁.projBorrowsData, p.1 ≠ q.1)
    (hdisjKeyPres : RegionAbs.disjKeyPres A₀ A₁ = Bool.true)
    (huniqProjCancel : RegionAbs.uniqProjCancel A₀ A₁ = Bool.true)
    (hnoWaiter : ∀ C ∈ Ω_l.abs, C.absId ≠ A₀.absId → C.absId ≠ A₁.absId →
      A₀.absId ∉ C.waitsOn ∧ A₁.absId ∉ C.waitsOn)
    (hnoCancelBorrow : ∀ ℓ τ R, (∃ C ∈ Ω_l.abs, AbsProj.pendingProjLoans ℓ τ R ∈ C.projs) →
      (Val.borrowMut ℓ (.ignored τ) ∈ A₀.vals ∨ Val.borrowMut ℓ (.ignored τ) ∈ A₁.vals) →
      Val.borrowMut ℓ (.ignored τ) ∈ A.vals)
    (hnoCancelLoan : ∀ ℓ τ R, (∃ C ∈ Ω_l.abs, AbsProj.pendingProjBorrows ℓ τ R ∈ C.projs) →
      (A₀.containsLoanMut ℓ = Bool.true ∨ A₁.containsLoanMut ℓ = Bool.true) →
      A.containsLoanMut ℓ = Bool.true)
    (hwaits₀ : A₀.waitsOn = []) (hwaits₁ : A₁.waitsOn = [])
    (hnoPending₀ : ∀ p ∈ A₀.projs, p.isPending = Bool.false)
    (hnoPending₁ : ∀ p ∈ A₁.projs, p.isPending = Bool.false)
    (hchild₀ : A₀.childOutTys = []) (hchild₁ : A₁.childOutTys = [])
    (hρ : ∀ σ, ρ'.vars.lookup? (.sym σ) = ρ.vars.lookup? (.sym σ)) :
    NestedReorgBaseWF (((Ω_l.removeAbs A₀.absId).removeAbs A₁.absId).pushAbs A) ρ' := by
  have hm₀ := List.mem_of_find?_eq_some hA₀
  have hm₁ := List.mem_of_find?_eq_some hA₁
  exact nestedReorgBaseWF_of_stateRel hwf
    (.mergeAbs hA₀ hA₁ hne hm huniq₀ huniq₁ hfreshAbs hnoDupShr hnoDupMut hnoUncancMut
      hnoUncancProj hdisjProjBorrows hdisjKeyPres huniqProjCancel hnoWaiter
      hnoCancelBorrow hnoCancelLoan hwaits₀ hwaits₁ hnoPending₀ hnoPending₁ hchild₀ hchild₁)
    (stateSymWT_congr_env_nonSym_lift (fun σ τ hc => by
      rcases hc with ⟨id, w, hid, hw⟩ | ⟨B, hB, w, hw, hws⟩
      · exact hwf.symWT σ τ (.inl ⟨id, w, hid, hw⟩)
      · simp only [State.pushAbs, State.removeAbs, List.mem_append, List.mem_singleton, List.mem_filter] at hB
        rcases hB with hB | rfl
        · exact hwf.symWT σ τ (.inr ⟨B, hB.1.1, w, hw, hws⟩)
        · rcases mergeAbs_vals_mem_lift hm.toMergeAbs w hw with hw₀ | hw₁
          · exact hwf.symWT σ τ (.inr ⟨A₀, hm₀, w, hw₀, hws⟩)
          · exact hwf.symWT σ τ (.inr ⟨A₁, hm₁, w, hw₁, hws⟩)) hρ)
    (StateProjWF.preserves_mergeAbs hwf.wf.allUniqueAbs hwf.wf.uniqueLoanMut hwf.wf.uniqueBorrowMut
      hwf.projWF hA₀ hA₁ hne hm.toMergeAbs hdisjProjBorrows)
    (StateRelITree.mergeAbs_preserves_waitsOnWF hA₀ hA₁ hm.toMergeAbs hfreshAbs hnoWaiter hwf.waitsOnWF)
    (StateRelITree.mergeAbs_preserves_pendingProjWF hA₀ hA₁ hm.toMergeAbs huniq₀ huniq₁ hfreshAbs
      hnoWaiter hnoCancelLoan hwf.pendingProjWF hwf.waitsOnWF)
    (fun B hB w hw => by
      simp only [State.pushAbs, State.removeAbs, List.mem_append, List.mem_singleton, List.mem_filter] at hB
      rcases hB with hB | rfl
      · exact hwf.absNoNestedRef B hB.1.1 w hw
      · rcases mergeAbs_vals_mem_lift hm.toMergeAbs w hw with hw₀ | hw₁
        · exact hwf.absNoNestedRef A₀ hm₀ w hw₀
        · exact hwf.absNoNestedRef A₁ hm₁ w hw₁)

private theorem state_update_nonAbs_spec_lift {Ω Ω_mid : State} {h : Hole} {v w : Val}
    (hnotInAbs : h.insideAbs = Bool.false) (hlook : Ω.lookup h = some v) (hupd : Ω.update h w = some Ω_mid) :
    ∃ id_r v_r v_r', h.root = .id id_r ∧ Ω id_r = some v_r ∧
      v_r.lookup (holeToValHole h) = some v ∧ v_r.update (holeToValHole h) w = some v_r' ∧
      Ω_mid = Ω.set id_r v_r' := by
  have hroot_id : ∀ h' : Hole, h'.insideAbs = Bool.false → ∃ id_r, h'.root = .id id_r := by
    intro h' hn
    induction h' with
    | id id_r => exact ⟨id_r, rfl⟩
    | abs _ _ => simp [Hole.insideAbs] at hn
    | step h'' _ ih => exact ih hn
  obtain ⟨id_r, hr_eq⟩ := hroot_id h hnotInAbs
  rcases State.update_eq_root_cases hupd with ⟨id, hid, hv_eq, rfl⟩ | ⟨v_r, v_r', hlook_r, hv_upd, hrupd⟩
  · subst hid; cases hr_eq
    refine ⟨id_r, v, w, rfl, hlook, by simp [holeToValHole, Val.lookup], by simp [holeToValHole, Val.update], rfl⟩
  · simp only [Hole.ofRoot, hr_eq, State.lookup, State.update, Option.some.injEq] at hlook_r hrupd
    have hvl : v_r.lookup (holeToValHole h) = some v := by
      have hl := hlook
      rw [← ofRoot_append_holeToValHole h,
        State.lookup_append (by simpa [Hole.ofRoot, hr_eq, State.lookup] using hlook_r)] at hl
      exact hl
    exact ⟨id_r, v_r, v_r', hr_eq, hlook_r, hvl, hv_upd, hrupd.symm⟩

private theorem val_containsSymWithTy_of_lookup_lift {u v : Val} {vh : ValHole} {σ : SymId} {τ : Ty}
    (hlook : u.lookup vh = some v) (hc : valContainsSymWithTy v σ τ = Bool.true) :
    valContainsSymWithTy u σ τ = Bool.true := by
  induction vh generalizing u v with
  | here => simp [Val.lookup] at hlook; subst hlook; exact hc
  | step vh' δ ih =>
    cases δ <;> simp only [Val.lookup] at hlook <;> split at hlook <;> cases hlook
    · rename_i v₀ v₁ heq; exact ih heq (by simp [valContainsSymWithTy, hc])
    · rename_i v₀ v₁ heq; exact ih heq (by simp [valContainsSymWithTy, hc])
    · rename_i v₀ τ₁ heq; exact ih heq (by simp [valContainsSymWithTy, hc])
    · rename_i v₀ τ₀ heq; exact ih heq (by simp [valContainsSymWithTy, hc])
    · rename_i ℓ v₀ heq; exact ih heq (by simp [valContainsSymWithTy, hc])
    · rename_i ℓ v₀ heq; exact ih heq (by simp [valContainsSymWithTy, hc])

private theorem val_containsSymWithTy_of_update_lift {u w x : Val} {vh : ValHole} {σ : SymId} {τ : Ty}
    (hupd : u.update vh w = some x)
    (hc : valContainsSymWithTy x σ τ = Bool.true) :
    valContainsSymWithTy u σ τ = Bool.true ∨ valContainsSymWithTy w σ τ = Bool.true := by
  induction vh generalizing u w x with
  | here => simp [Val.update] at hupd; subst hupd; exact .inr hc
  | step vh' δ ih =>
    cases δ <;> simp only [Val.update] at hupd
    · split at hupd
      · rename_i v₀ v₁ hlook
        rcases ih hupd hc with hu | hw
        · exact .inl hu
        · simp only [valContainsSymWithTy, Bool.or_eq_true] at hw
          exact hw.elim .inr (fun h1 => .inl (val_containsSymWithTy_of_lookup_lift hlook (by simp [valContainsSymWithTy, h1])))
      · cases hupd
    · split at hupd
      · rename_i v₀ v₁ hlook
        rcases ih hupd hc with hu | hw
        · exact .inl hu
        · simp only [valContainsSymWithTy, Bool.or_eq_true] at hw
          exact hw.elim (fun h0 => .inl (val_containsSymWithTy_of_lookup_lift hlook (by simp [valContainsSymWithTy, h0]))) .inr
      · cases hupd
    · split at hupd
      · rcases ih hupd hc with hu | hw; exact .inl hu; exact .inr hw
      · cases hupd
    · split at hupd
      · rcases ih hupd hc with hu | hw; exact .inl hu; exact .inr hw
      · cases hupd
    · split at hupd
      · rcases ih hupd hc with hu | hw; exact .inl hu; exact .inr hw
      · cases hupd
    · split at hupd
      · rcases ih hupd hc with hu | hw; exact .inl hu; exact .inr hw
      · cases hupd

private theorem val_containsSym_of_lookup_lift {u v : Val} {vh : ValHole} {σ : SymId}
    (hlook : u.lookup vh = some v) (hc : v.containsSym σ = Bool.true) :
    u.containsSym σ = Bool.true := by
  induction vh generalizing u v with
  | here => simp [Val.lookup] at hlook; subst hlook; exact hc
  | step vh' δ ih =>
    cases δ <;> simp only [Val.lookup] at hlook <;> split at hlook <;> cases hlook
    · rename_i v₀ v₁ heq; exact ih heq (by simp [Val.containsSym, hc])
    · rename_i v₀ v₁ heq; exact ih heq (by simp [Val.containsSym, hc])
    · rename_i v₀ τ₁ heq; exact ih heq (by simp [Val.containsSym, hc])
    · rename_i v₀ τ₀ heq; exact ih heq (by simp [Val.containsSym, hc])
    · rename_i ℓ v₀ heq; exact ih heq (by simp [Val.containsSym, hc])
    · rename_i ℓ v₀ heq; exact ih heq (by simp [Val.containsSym, hc])

private theorem val_containsLoanMut_of_update_symB_lift {u x : Val} {vh : ValHole} {v : Val}
    {σ : SymId} {τ : Ty} {ℓ : Loan}
    (hlook : u.lookup vh = some v) (hupd : u.update vh (.symB σ τ) = some x)
    (hc : u.containsLoanMut ℓ = Bool.true) :
    x.containsLoanMut ℓ = Bool.true ∨ v.containsLoanMut ℓ = Bool.true := by
  induction u generalizing vh x with
  | lit _ | rawPtr _ _ _ | bot _ | sym _ _ | symB _ _ | loanMut _ _
  | borrowShr _ _ | borrowRes _ _ | ignored _ =>
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, vh', rfl⟩
    · simp [Val.lookup] at hlook; subst hlook; exact .inr hc
    · rw [Val.lookup_prepend] at hlook; cases δ₀ <;> cases hlook
  | pair u₀ u₁ ih₀ ih₁ =>
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, vh', rfl⟩
    · simp [Val.lookup] at hlook; subst hlook; exact .inr hc
    · rw [Val.lookup_prepend] at hlook
      rw [Val.update_prepend] at hupd
      simp only [Val.containsLoanMut, Bool.or_eq_true] at hc
      cases δ₀ with
      | fst =>
        dsimp only at hlook hupd
        cases hup : u₀.update vh' (.symB σ τ) with
        | none => rw [hup] at hupd; simp at hupd
        | some u₀' =>
          rw [hup] at hupd; simp only [Option.map_some, Option.some.injEq] at hupd; subst hupd
          rcases hc with h0 | h1
          · exact (ih₀ hlook hup h0).imp (fun h => by simp [Val.containsLoanMut, h]) id
          · exact .inl (by simp [Val.containsLoanMut, h1])
      | snd =>
        dsimp only at hlook hupd
        cases hup : u₁.update vh' (.symB σ τ) with
        | none => rw [hup] at hupd; simp at hupd
        | some u₁' =>
          rw [hup] at hupd; simp only [Option.map_some, Option.some.injEq] at hupd; subst hupd
          rcases hc with h0 | h1
          · exact .inl (by simp [Val.containsLoanMut, h0])
          · exact (ih₁ hlook hup h1).imp (fun h => by simp [Val.containsLoanMut, h]) id
      | _ => cases hlook
  | left u₀ τ₁ ih =>
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, vh', rfl⟩
    · simp [Val.lookup] at hlook; subst hlook; exact .inr hc
    · rw [Val.lookup_prepend] at hlook; rw [Val.update_prepend] at hupd
      cases δ₀ with
      | left =>
        dsimp only at hlook hupd
        cases hup : u₀.update vh' (.symB σ τ) with
        | none => rw [hup] at hupd; simp at hupd
        | some u₀' =>
          rw [hup] at hupd; simp only [Option.map_some, Option.some.injEq] at hupd; subst hupd
          exact (ih hlook hup hc).imp (fun h => by simpa [Val.containsLoanMut] using h) id
      | _ => cases hlook
  | right u₀ τ₀ ih =>
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, vh', rfl⟩
    · simp [Val.lookup] at hlook; subst hlook; exact .inr hc
    · rw [Val.lookup_prepend] at hlook; rw [Val.update_prepend] at hupd
      cases δ₀ with
      | right =>
        dsimp only at hlook hupd
        cases hup : u₀.update vh' (.symB σ τ) with
        | none => rw [hup] at hupd; simp at hupd
        | some u₀' =>
          rw [hup] at hupd; simp only [Option.map_some, Option.some.injEq] at hupd; subst hupd
          exact (ih hlook hup hc).imp (fun h => by simpa [Val.containsLoanMut] using h) id
      | _ => cases hlook
  | borrowMut ℓ' u₀ ih =>
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, vh', rfl⟩
    · simp [Val.lookup] at hlook; subst hlook; exact .inr hc
    · rw [Val.lookup_prepend] at hlook; rw [Val.update_prepend] at hupd
      cases δ₀ with
      | borrowMut =>
        dsimp only at hlook hupd
        cases hup : u₀.update vh' (.symB σ τ) with
        | none => rw [hup] at hupd; simp at hupd
        | some u₀' =>
          rw [hup] at hupd; simp only [Option.map_some, Option.some.injEq] at hupd; subst hupd
          exact (ih hlook hup hc).imp (fun h => by simpa [Val.containsLoanMut] using h) id
      | _ => cases hlook
  | loanShr ℓ' u₀ ih =>
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, vh', rfl⟩
    · simp [Val.lookup] at hlook; subst hlook; exact .inr hc
    · rw [Val.lookup_prepend] at hlook; rw [Val.update_prepend] at hupd
      cases δ₀ with
      | loanShr =>
        dsimp only at hlook hupd
        cases hup : u₀.update vh' (.symB σ τ) with
        | none => rw [hup] at hupd; simp at hupd
        | some u₀' =>
          rw [hup] at hupd; simp only [Option.map_some, Option.some.injEq] at hupd; subst hupd
          exact (ih hlook hup hc).imp (fun h => by simpa [Val.containsLoanMut] using h) id
      | _ => cases hlook

theorem NestedReorgBaseWF.preserves_toSymbolicWithBorrows {Eff : LeanDev.ITree.Effect} {_R : Type}
    {Ω_l Ω_mid : State} {h : Hole} {v : Val} {σ : SymId} {τ : Ty}
    {absId : AbsId} {regions : List RegionVar} {As : List RegionAbs}
    {f_v : SemEnv Eff → LeanDev.ITree.ITree (LeanDev.ITree.BaseE ⊕ₑ Eff) DataVal}
    {ρ : SemEnv Eff} (hwf : NestedReorgBaseWF Ω_l ρ)
    (hlook : Ω_l.lookup h = some v) (hmove : v.canMove = Bool.true)
    (hmutPlain : v.mutBorrowPayloadsPlain = Bool.true)
    (hflat : τ.flatMut = Bool.true) (hhb : τ.hasBorrows = Bool.true)
    (hnotInBor : h.insideBorrowedValue = Bool.false) (hnotInAbs : h.insideAbs = Bool.false)
    (hfreshSym : Ω_l.FreshSym σ) (hfreshAbs : Ω_l.FreshAbsId absId)
    (hupd : Ω_l.update h (.symB σ τ) = some Ω_mid) (hto : ToAbs v As)
    (he : HoleOrValITree (E := Eff) Ω_l h v f_v)
    (hsize : v.sizeof = τ.sizeof) (hty : EqUpToRegions (stateValTy Ω_l v) τ)
    (huniq : h.UniqueAbsIn Ω_l) (hnoRefInRef : τ.noRefInRef = Bool.true)
    (hnoSymB : v.hasNoSymB = Bool.true) (haddr : h.hasLLBCAddr = Bool.true)
    (hnr : τ.noRawPtrRegions = Bool.true)
    {dv : DataVal} (hdv : DataValHasTy dv (eraseTyData τ))
    (back : BackClosure Eff) :
    NestedReorgBaseWF (Ω_mid.pushAbs
      { absId := absId
        regions := regions
        vals := As.flatMap RegionAbs.vals
        projs := As.flatMap RegionAbs.projs ++ τ.distinctRegions.map (fun r => .projLoans σ τ [r]) })
      ((ρ.setVar (.sym σ) dv).setBack absId back) := by
  let A_new : RegionAbs :=
    { absId := absId
      regions := regions
      vals := As.flatMap RegionAbs.vals
      projs := As.flatMap RegionAbs.projs ++ τ.distinctRegions.map (fun r => .projLoans σ τ [r]) }
  have hbp := toAbs_basic_props_lift hto
  obtain ⟨id_r, v_r, v_r', hr_eq, hget_r, hvl_r, hup_r, heq_mid⟩ :=
    state_update_nonAbs_spec_lift hnotInAbs hlook hupd
  have hcon_sym_of : ∀ s τ', valContainsSymWithTy v s τ' = Bool.true →
      stateContainsSymWithTy Ω_l s τ' := fun s τ' hc =>
    stateContainsSymWithTy_of_lookup hlook hc
  have hv_no_σ : v.containsSym σ = Bool.false := Bool.eq_false_iff.mpr fun hc =>
    hfreshSym (.inl ⟨id_r, v_r, hget_r, val_containsSym_of_lookup_lift hvl_r hc⟩)
  refine nestedReorgBaseWF_of_stateRel hwf
    (.toSymbolicWithBorrows (R := Unit) (k_r := fun _ => LeanDev.ITree.ITree.ret ())
      hlook hmove hmutPlain hflat hhb hnotInBor hnotInAbs hfreshSym hfreshAbs
      hupd hto he hsize hty huniq hnoRefInRef hnoSymB haddr hnr)
    (fun s τ' hc => by
      by_cases hs : s = σ
      · subst hs
        have hτ_eq : τ' = τ := by
          rcases hc with ⟨id, w, hg, hcw⟩ | ⟨B, hB, w, hw, hcw⟩
          · change Ω_mid id = some w at hg
            rw [heq_mid, State.set_apply] at hg; simp only [beq_iff_eq] at hg
            split at hg
            · cases hg
              rcases val_containsSymWithTy_of_update_lift hup_r hcw with h0 | h1
              · exfalso; exact hfreshSym (.inl ⟨id_r, v_r, hget_r, containsSym_of_valContainsSymWithTy h0⟩)
              · simp only [valContainsSymWithTy, Bool.and_eq_true, beq_iff_eq] at h1; exact h1.2.symm
            · exfalso; exact hfreshSym (.inl ⟨id, w, hg, containsSym_of_valContainsSymWithTy hcw⟩)
          · simp only [State.pushAbs, heq_mid, State.set_abs, List.mem_append, List.mem_singleton] at hB
            rcases hB with hB₀ | rfl
            · exfalso; exact hfreshSym (.inr ⟨B, hB₀, by
                simp only [RegionAbs.containsSym, RegionAbs.containsValsSym, Bool.or_eq_true, List.any_eq_true]
                exact .inl ⟨w, hw, containsSym_of_valContainsSymWithTy hcw⟩⟩)
            · obtain ⟨C, hC, hwC⟩ := List.mem_flatMap.mp hw
              exfalso; have := hbp.2.2.2.1 C hC w hwC s (containsSym_of_valContainsSymWithTy hcw)
              rw [this] at hv_no_σ; cases hv_no_σ
        subst hτ_eq
        exact ⟨dv, by simp [SemEnv.getVar, SemEnv.setVar, SemEnv.setBack], hdv⟩
      · have hc_orig : stateContainsSymWithTy Ω_l s τ' := by
          rcases hc with ⟨id, w, hg, hcw⟩ | ⟨B, hB, w, hw, hcw⟩
          · change Ω_mid id = some w at hg
            rw [heq_mid, State.set_apply] at hg; simp only [beq_iff_eq] at hg
            split at hg
            · cases hg
              rcases val_containsSymWithTy_of_update_lift hup_r hcw with h0 | h1
              · exact .inl ⟨id_r, v_r, hget_r, h0⟩
              · simp only [valContainsSymWithTy, Bool.and_eq_true, beq_iff_eq] at h1; exact absurd h1.1.symm hs
            · exact .inl ⟨id, w, hg, hcw⟩
          · simp only [State.pushAbs, heq_mid, State.set_abs, List.mem_append, List.mem_singleton] at hB
            rcases hB with hB₀ | rfl
            · exact .inr ⟨B, hB₀, w, hw, hcw⟩
            · obtain ⟨C, hC, hwC⟩ := List.mem_flatMap.mp hw
              exact hcon_sym_of s τ' (hbp.2.2.1 C hC w hwC s τ' hcw)
        obtain ⟨hv, hget_orig, hty_orig⟩ := hwf.symWT s τ' hc_orig
        exact ⟨hv, by simpa [SemEnv.getVar, SemEnv.setVar, SemEnv.setBack, VarKey.sym.injEq, hs] using hget_orig, hty_orig⟩)
    (hwf.projWF.preserves_toSymbolicWithBorrows hwf.wf.allUniqueAbs hwf.wf.uniqueLoanMut
      hwf.wf.uniqueBorrowMut hwf.wf.uniqueSym hlook hnotInAbs hfreshSym hfreshAbs hupd hto hnoRefInRef)
    ((hwf.waitsOnWF.of_update hupd).pushAbs_nil (A := A_new) rfl)
    { loan_ty := fun C hC ℓ τ' R hp => by
        simp only [State.pushAbs, heq_mid, State.set_abs, List.mem_append, List.mem_singleton] at hC
        rcases hC with hC₀ | rfl
        · exact hwf.pendingProjWF.loan_ty C hC₀ ℓ τ' R hp
        · rcases List.mem_append.mp hp with hp_a | hp_r
          · obtain ⟨D, hD, hpD⟩ := List.mem_flatMap.mp hp_a
            have hf := hbp.2.1 D hD _ hpD; cases hf
          · obtain ⟨r, _, hpe⟩ := List.mem_map.mp hp_r; cases hpe
      loan_borrow := fun C hC ℓ τ' R hp => by
        simp only [State.pushAbs, heq_mid, State.set_abs, List.mem_append, List.mem_singleton] at hC
        rcases hC with hC₀ | rfl
        · obtain ⟨B, hB, hbm, hw⟩ := hwf.pendingProjWF.loan_borrow C hC₀ ℓ τ' R hp
          exact ⟨B, List.mem_append_left _ (by rw [heq_mid, State.set_abs]; exact hB), hbm, hw⟩
        · rcases List.mem_append.mp hp with hp_a | hp_r
          · obtain ⟨D, hD, hpD⟩ := List.mem_flatMap.mp hp_a
            have hf := hbp.2.1 D hD _ hpD; cases hf
          · obtain ⟨r, _, hpe⟩ := List.mem_map.mp hp_r; cases hpe
      borrow_ty := fun C hC ℓ τ' R hp => by
        simp only [State.pushAbs, heq_mid, State.set_abs, List.mem_append, List.mem_singleton] at hC
        rcases hC with hC₀ | rfl
        · exact hwf.pendingProjWF.borrow_ty C hC₀ ℓ τ' R hp
        · rcases List.mem_append.mp hp with hp_a | hp_r
          · obtain ⟨D, hD, hpD⟩ := List.mem_flatMap.mp hp_a
            have hf := hbp.2.1 D hD _ hpD; cases hf
          · obtain ⟨r, _, hpe⟩ := List.mem_map.mp hp_r; cases hpe
      borrow_loan := fun C hC ℓ τ' R hp => by
        simp only [State.pushAbs, heq_mid, State.set_abs, List.mem_append, List.mem_singleton] at hC
        rcases hC with hC₀ | rfl
        · rcases hwf.pendingProjWF.borrow_loan C hC₀ ℓ τ' R hp with ⟨id, w, hg, hcm⟩ | ⟨B, hB, hcm⟩
          · by_cases hid : id = id_r
            · subst hid; rw [hget_r] at hg; cases hg
              rcases val_containsLoanMut_of_update_symB_lift hvl_r hup_r hcm with hx | hv_cm
              · exact .inl ⟨id, v_r', by change Ω_mid id = some v_r'; rw [heq_mid, State.set_apply]; simp, hx⟩
              · obtain ⟨D, hD, hcmD⟩ := hbp.2.2.2.2.1 ℓ hv_cm
                simp only [RegionAbs.containsLoanMut, List.any_eq_true] at hcmD
                obtain ⟨z, hz, hcz⟩ := hcmD
                exact .inr ⟨A_new, List.mem_append_right _ List.mem_cons_self, by
                  simp only [A_new, RegionAbs.containsLoanMut, List.any_eq_true]
                  exact ⟨z, List.mem_flatMap.mpr ⟨D, hD, hz⟩, hcz⟩⟩
            · exact .inl ⟨id, w, by change Ω_mid id = some w; rw [heq_mid, State.set_apply]; simp [beq_false_of_ne hid, hg], hcm⟩
          · exact .inr ⟨B, List.mem_append_left _ (by rw [heq_mid, State.set_abs]; exact hB), hcm⟩
        · rcases List.mem_append.mp hp with hp_a | hp_r
          · obtain ⟨D, hD, hpD⟩ := List.mem_flatMap.mp hp_a
            have hf := hbp.2.1 D hD _ hpD; cases hf
          · obtain ⟨r, _, hpe⟩ := List.mem_map.mp hp_r; cases hpe }
    (fun B hB w hw => by
      simp only [State.pushAbs, heq_mid, State.set_abs, List.mem_append, List.mem_singleton] at hB
      rcases hB with hB₀ | rfl
      · exact hwf.absNoNestedRef B hB₀ w hw
      · obtain ⟨D, hD, hwD⟩ := List.mem_flatMap.mp hw
        have hno_outer : v.hasOuterLoan = Bool.false := by
          have haux : ∀ u : Val, u.canMove = Bool.true → u.hasOuterLoan = Bool.false := fun u hu => by
            induction u <;> simp_all [Val.canMove, Val.canTakeMutBor, Val.hasOuterLoan]
          exact haux v hmove
        have hnn_toAbs : ∀ {u : Val} {Bs : List RegionAbs}, ToAbs u Bs → u.hasOuterLoan = Bool.false →
            ∀ E ∈ Bs, ∀ x ∈ E.vals, absValNoNestedRef x = Bool.true := by
          intro u Bs hu hu_no
          induction hu with
          | empty => intro _ hE; cases hE
          | plain _ _ hpl =>
            intro E hE x hx
            rcases List.mem_singleton.mp hE with rfl
            rcases List.mem_singleton.mp hx with rfl
            exact absValNoNestedRef_of_isPlainVal hpl
          | sharedBorrow =>
            intro E hE x hx
            rcases List.mem_singleton.mp hE with rfl
            rcases List.mem_singleton.mp hx with rfl
            rfl
          | sharedLoan | mutLoan => simp [Val.hasOuterLoan] at hu_no
          | sumLeft _ ih | sumRight _ ih => exact ih (by simpa [Val.hasOuterLoan] using hu_no)
          | pair _ _ _ ihl ihr =>
            simp only [Val.hasOuterLoan, Bool.or_eq_false_iff] at hu_no
            intro E hE; rcases List.mem_append.mp hE with hl | hr
            · exact ihl hu_no.1 E hl
            · exact ihr hu_no.2 E hr
          | @mutBorrow ℓ₀ v₀ As₀ _ _ τ₀ hnb hinner _ _ _ _ =>
            have hnn_noBor : ∀ {z : Val} {Zs : List RegionAbs}, ToAbs z Zs → z.hasNoBorrowsOrBot = Bool.true →
                ∀ E ∈ Zs, ∀ x ∈ E.vals, absValNoNestedRef x = Bool.true := by
              have hnb_abs : ∀ z : Val, z.hasNoBorrowsOrBot = Bool.true → absValNoNestedRef z = Bool.true := fun z hz => by
                induction z <;> simp_all [Val.hasNoBorrowsOrBot, absValNoNestedRef]
              intro z Zs hz hzb
              induction hz with
              | empty => intro _ hE; cases hE
              | plain _ _ hpl =>
                intro E hE x hx
                rcases List.mem_singleton.mp hE with rfl
                rcases List.mem_singleton.mp hx with rfl
                exact absValNoNestedRef_of_isPlainVal hpl
              | sumLeft _ ih' | sumRight _ ih' => exact ih' hzb
              | pair _ _ _ ihl' ihr' =>
                simp only [Val.hasNoBorrowsOrBot, Bool.and_eq_true] at hzb
                intro E hE; rcases List.mem_append.mp hE with hl | hr
                · exact ihl' hzb.1 E hl
                · exact ihr' hzb.2 E hr
              | sharedLoan =>
                intro E hE x hx
                rcases List.mem_singleton.mp hE with rfl
                rcases List.mem_singleton.mp hx with rfl
                exact hnb_abs _ hzb
              | mutLoan =>
                intro E hE x hx
                rcases List.mem_singleton.mp hE with rfl
                rcases List.mem_singleton.mp hx with rfl
                rfl
              | sharedBorrow | mutBorrow | symB => cases hzb
            intro E hE x hx
            rcases List.mem_singleton.mp hE with rfl
            rcases List.mem_cons.mp hx with rfl | hx_in
            · rfl
            · obtain ⟨F, hF, hxF⟩ := List.mem_flatMap.mp hx_in
              exact hnn_noBor hinner hnb F hF x hxF
          | symB =>
            intro E hE x hx
            rcases List.mem_singleton.mp hE with rfl
            cases hx
        exact hnn_toAbs hto hno_outer D hD w hwD)

end NestedStateRelLift3WF

/-! ## Section 2: `OwnAbsEntry` ↔ `OwnAbsEntryNested` No-Tail Conversion -/

section OwnAbsEntryConversion

private theorem interpAbs_of_interpAbsNested_noTail {hlc : HasLC} {GF : BundledGFunctors}
    {Eff : LeanDev.ITree.Effect} [LLBC.Iris.LLBCGS hlc GF]
    [LeanDev.ITree.Iris.HasMagicSpecs GF Eff]
    {γt : LLBC.ThreadId} {M : CoPset} {L : Loan → LLBC.Loan} {S : ShrCtx} {S_sym : SymCtx}
    {ctx : NestedResCtx GF} {A : RegionAbs} {v_back : BackClosure Eff}
    {q_req f_out : FracMap} {rawHeld : List (LLBC.Loan × ShrFrac × LLBC.Val)}
    {appliedTable : List ((SlotKey × DataTy) × DataVal)}
    {projShrHeld projMutHeld resHeld : IProp GF}
    {extraOuts extraIn : List (AbsId × (List DataVal → IProp GF))}
    (hwaits : A.waitsOn = [])
    (hnop : ∀ p ∈ A.projs, p.isPending = Bool.false)
    (hnolm : ∀ p ∈ regionAbsLoanMutTys A, isNestedMutSlot p.2 = Bool.false)
    (hnobm : ∀ p ∈ regionAbsBorrowMutTys A, isNestedMutSlot p.2 = Bool.false)
    (hchild : ctx.childTys A.absId = [])
    (hextraIn : extraIn = []) :
    InterpAbsNested (GF := GF) γt M L S S_sym ctx A v_back q_req rawHeld appliedTable
      projShrHeld projMutHeld resHeld f_out extraOuts extraIn ⊢
    InterpAbs (GF := GF) γt M L S S_sym A v_back q_req rawHeld
      projShrHeld iprop(projMutHeld ∗ resHeld) f_out := by
  subst hextraIn
  have hpp_len : A.pendingProjLoansData.length = 0 := by
    dsimp only [RegionAbs.pendingProjLoansData]
    rw [List.length_eq_zero_iff, List.filterMap_eq_nil_iff]
    intro p hp
    have hfp := hnop p hp
    cases p <;> simp [AbsProj.isPending, AbsProj.isPendingProjLoans, AbsProj.isPendingProjBorrows] at hfp <;> rfl
  have hco_eq : A.childOutSlotData ctx.childTys = [] := by
    simp [RegionAbs.childOutSlotData, hwaits]
  have hallIn_eq : A.allInSlotData ctx.childTys = A.inSlotData := by
    simp only [RegionAbs.allInSlotData, hco_eq, List.append_nil,
      RegionAbs.pendingProjLoansData, RegionAbs.inSlotData]
    rw [List.filterMap_eq_nil_iff.mpr (fun p hp => by
      have hfp := hnop p hp
      cases p <;> simp [AbsProj.isPending, AbsProj.isPendingProjLoans, AbsProj.isPendingProjBorrows] at hfp <;> rfl),
      List.append_nil]
  have hallOut_eq : A.allOutSlotData = A.outSlotData := by
    simp only [RegionAbs.allOutSlotData, RegionAbs.pendingProjBorrowsData, RegionAbs.outSlotData]
    rw [List.filterMap_eq_nil_iff.mpr (fun p hp => by
      have hfp := hnop p hp
      cases p <;> simp [AbsProj.isPending, AbsProj.isPendingProjLoans, AbsProj.isPendingProjBorrows] at hfp <;> rfl),
      List.append_nil]
  have haps_in_emp : absPendingProjShrInputs (GF := GF) γt ctx A.projs = iprop(emp) := by
    suffices h : ∀ ps : List AbsProj, (∀ p ∈ ps, p.isPending = Bool.false) →
        absPendingProjShrInputs (GF := GF) γt ctx ps = iprop(emp) from h A.projs hnop
    intro ps hps; induction ps with
    | nil => rfl
    | cons p ps ih =>
      have hp := hps p List.mem_cons_self
      cases p with
      | pendingProjLoans _ _ _ => cases hp
      | pendingProjBorrows _ _ _ => cases hp
      | projLoans _ _ _ | projBorrows _ _ _ | keyPres _ _ _ =>
        exact ih (fun q hq => hps q (List.mem_cons_of_mem _ hq))
  have haco_shr_emp : absChildOutShrInputs ctx A.waitsOn = iprop(emp) := by
    rw [hwaits]; rfl
  have hpp_in_emp : ∀ hvs, hvs = [] → absPendingProjInputs (GF := GF) γt ctx A.projs hvs = iprop(emp) := by
    intro hvs hnil; subst hnil
    suffices h : ∀ ps : List AbsProj, (∀ p ∈ ps, p.isPending = Bool.false) →
        absPendingProjInputs (GF := GF) γt ctx ps [] = iprop(emp) from h A.projs hnop
    intro ps hps; induction ps with
    | nil => rfl
    | cons p ps ih =>
      have hp := hps p List.mem_cons_self
      cases p with
      | pendingProjLoans _ _ _ => cases hp
      | pendingProjBorrows _ _ _ => cases hp
      | projLoans _ _ _ | projBorrows _ _ _ | keyPres _ _ _ =>
        exact ih (fun q hq => hps q (List.mem_cons_of_mem _ hq))
  dsimp only [InterpAbsNested, InterpAbs]
  iintro ⟨%hfout, Hboth⟩
  isplitl []; · ipureintro; exact hfout
  isplit
  · iintro #Hp %ls_in %hpre Hbag Hraw Hpsh Hpsi
    icases BI.and_elim_l $$ Hboth with Hshr_fun
    ihave Hpp_in : absPendingProjShrInputs (GF := GF) γt ctx A.projs $$ []
    · rw [haps_in_emp]; ipureintro; trivial
    ihave Hco_in : absChildOutShrInputs ctx A.waitsOn $$ []
    · rw [haco_shr_emp]; ipureintro; trivial
    imod Hshr_fun $$ Hp %ls_in %hpre Hbag Hraw Hpsh Hpsi Hpp_in Hco_in with
      ⟨%ls_out, %hpre_o, Hbag_o, Hpso, _⟩
    imodintro; iexists ls_out; isplitl []; · ipureintro; exact hpre_o
    iframe Hbag_o Hpso
  · icases BI.and_elim_r $$ Hboth with Hfun
    iintro %loanHVs %Φ_panic %Ψ %ls_in ⟨%hlen, %hnd, %hcov⟩ Hwp Hmut Hpmi ⟨Hpmut, Hres⟩ Hbag Hraw Hpsh Hpsi
    have hallIn_len : loanHVs.length = (A.allInSlotData ctx.childTys).length := by
      rw [hallIn_eq, ← RegionAbs.numInSlots]; exact hlen
    have hmut_len : A.numLoansMut ≤ loanHVs.length := by
      rw [hlen, RegionAbs.numInSlots_eq]; exact Nat.le_add_right _ _
    have hdrop_in_eq : (loanHVs.drop A.numInSlots).take A.pendingProjLoansData.length = [] := by
      rw [hpp_len, List.take_zero]
    have hdrop_ch_eq : loanHVs.drop (A.numInSlots + A.pendingProjLoansData.length) = [] := by
      rw [hpp_len, Nat.add_zero, List.drop_eq_nil_of_le (Nat.le_of_eq hlen)]
    have hdrop_proj_eq : (loanHVs.drop A.numLoansMut).take A.projLoansData.length = loanHVs.drop A.numLoansMut := by
      apply List.take_of_length_le
      rw [List.length_drop, hlen, RegionAbs.numInSlots_eq, Nat.add_sub_cancel_left]
      dsimp only [RegionAbs.projLoansData]; exact Nat.le_refl _
    ihave Hmut' : absMutLoanInputsNested (GF := GF) γt L (regionAbsLoanMutTys A)
        (loanHVs.take A.numLoansMut) [] $$ [Hmut]
    · rw [absMutLoanInputsNested_eq_stage1a hnolm]; iexact Hmut
    ihave Hpmi' : absProjMutInputs (GF := GF) γt S_sym A.projs
        ((loanHVs.drop A.numLoansMut).take A.projLoansData.length) $$ [Hpmi]
    · rw [hdrop_proj_eq]; iexact Hpmi
    ihave Hpp' : absPendingProjInputs (GF := GF) γt ctx A.projs
        ((loanHVs.drop A.numInSlots).take A.pendingProjLoansData.length) $$ []
    · rw [hpp_in_emp _ hdrop_in_eq]; ipureintro; trivial
    ihave Hch' : absChildOutInputs ctx A.waitsOn
        (loanHVs.drop (A.numInSlots + A.pendingProjLoansData.length)) $$ []
    · rw [hdrop_ch_eq, hwaits]; dsimp only [absChildOutInputs]; ipureintro; trivial
    ihave HexIn' : extraInsEval (GF := GF) ctx []
        (appliedTable ++ (A.allInSlotData ctx.childTys).zip loanHVs) $$ []
    · rw [extraInsEval_nil]; ipureintro; trivial
    let hnil_res : List (LLBC.Val × ShrList) := []
    imod Hfun $$ %loanHVs %hnil_res %Φ_panic %Ψ %ls_in %⟨hallIn_len, hnd, hcov⟩
        Hwp Hmut' Hpmi' Hpp' Hch' Hpmut Hres HexIn' Hbag Hraw Hpsh Hpsi with
      ⟨%allOuts, %ls_out, ⟨%hlen_out, %hnd_o, %hcov_o⟩, HΨ, Hout, Hpmo, _Hppo, _Hres_n, _Hrem, Hbag_o, Hpso, _HexOut⟩
    have hallOut_len : allOuts.length = A.numOutSlots := by
      rw [hallOut_eq, hchild, List.length_nil, Nat.add_zero] at hlen_out
      exact hlen_out
    have htake_allOut : allOuts.take A.allOutSlotData.length = allOuts := by
      apply List.take_of_length_le; rw [hallOut_eq, hallOut_len]; exact Nat.le_refl _
    have htake_numOut : allOuts.take A.numOutSlots = allOuts := by
      apply List.take_of_length_le; rw [hallOut_len]; exact Nat.le_refl _
    imodintro; iexists allOuts, ls_out
    isplitl []
    · ipureintro; exact ⟨hallOut_len, hnd_o, hcov_o⟩
    iframe HΨ Hbag_o Hpso
    rw [htake_allOut, htake_numOut, absMutBorrowOutputsWithKPNested_eq_stage1a hnobm]
    iframe Hout Hpmo

private theorem ownAbsEntry_of_ownAbsEntryNested_noTail {hlc : HasLC} {GF : BundledGFunctors}
    {Eff : LeanDev.ITree.Effect} [LLBC.Iris.LLBCGS hlc GF]
    [LeanDev.ITree.Iris.HasMagicSpecs GF Eff]
    {γt : LLBC.ThreadId} {M : CoPset} {L : Loan → LLBC.Loan} {S : ShrCtx} {S_sym : SymCtx} {ρ : SemEnv Eff}
    {ctx : NestedResCtx GF} {q_req f_out : FracMap} {A : RegionAbs}
    {extraOuts extraIn : List (AbsId × (List DataVal → IProp GF))}
    (hwaits : A.waitsOn = [])
    (hnop : ∀ p ∈ A.projs, p.isPending = Bool.false)
    (hnolm : ∀ p ∈ regionAbsLoanMutTys A, isNestedMutSlot p.2 = Bool.false)
    (hnobm : ∀ p ∈ regionAbsBorrowMutTys A, isNestedMutSlot p.2 = Bool.false)
    (hchild : ctx.childTys A.absId = []) :
    OwnAbsEntryNested (GF := GF) γt M L S S_sym ρ ctx q_req f_out A extraOuts extraIn ⊢
      OwnAbsEntry γt M L S S_sym ρ q_req f_out A := by
  dsimp only [OwnAbsEntryNested, OwnAbsEntry]
  iintro ⟨#Hag, %v_back, %rawHeld, %appliedTable, %projShrHeld, %projMutHeld, %resHeld,
    ⟨%hb, %hq, _, %hexIn⟩, Hraw, Hpsh, Hpmut, Hres, Hinter⟩
  have hexIn_nil : extraIn = [] := List.eq_nil_iff_forall_not_mem.mpr fun p hp => by
    have hm := hexIn p hp; rw [hwaits] at hm; cases hm
  isplitl []; · iexact Hag
  iexists v_back, rawHeld, projShrHeld, iprop(projMutHeld ∗ resHeld)
  isplitl []; · ipureintro; exact ⟨hb, hq⟩
  iframe Hraw Hpsh
  isplitl [Hpmut Hres]; · iframe Hpmut Hres
  · iapply (interpAbs_of_interpAbsNested_noTail hwaits hnop hnolm hnobm hchild hexIn_nil) $$ Hinter

end OwnAbsEntryConversion

/-! ## Section 3: `reborrowMutBorrow` & `freshSharedLoan` Soundness (Lifted) -/

section NestedReborrowAndFreshSharedLoan

private theorem abs_map_projs_of_update_lift {Ω Ω' : State} {h : Hole} {w : Val}
    (hupd : Ω.update h w = some Ω') :
    Ω'.abs.map RegionAbs.projs = Ω.abs.map RegionAbs.projs := by
  rcases State.update_eq_root_cases hupd with ⟨i, rfl, _, rfl⟩ | ⟨v_r, v_r', _, _, hrupd⟩
  · rfl
  · cases hro : h.root with
    | id i =>
      dsimp only [Hole.ofRoot] at hrupd; rw [hro] at hrupd
      dsimp only [State.update] at hrupd
      cases hrupd; rfl
    | abs aid idx =>
      dsimp only [Hole.ofRoot] at hrupd; rw [hro] at hrupd
      dsimp only [State.update, State.updateAbsVals] at hrupd
      cases hf : Ω.findAbs? aid with
      | none => rw [hf] at hrupd; cases hrupd
      | some A =>
        rw [hf] at hrupd
        dsimp only at hrupd
        by_cases hlt : idx < A.vals.length
        · simp only [hlt, ↓reduceIte, Option.some.injEq] at hrupd; subst hrupd
          dsimp only [State.updateAbsVals]
          rw [List.map_map]
          exact List.map_congr_left fun B _ => by dsimp only [Function.comp_def]; split <;> rfl
        · simp [hlt] at hrupd

private theorem insideSharedValue_prepend_lift (δ : ValStep) (vh : ValHole) :
    (Hole.ValHole.prepend δ vh).insideSharedValue = (δ.isShared || vh.insideSharedValue) := by
  induction vh with
  | here => simp [Hole.ValHole.prepend, ValHole.insideSharedValue]
  | step vh δ' ih =>
    simp only [Hole.ValHole.prepend, ValHole.insideSharedValue, ih]
    cases δ.isShared <;> cases δ'.isShared <;> simp

private theorem val_countLoanShr_eq_of_update_eq_lift {ℓ' : Loan} :
    ∀ {vh : ValHole} {v u w v' : Val},
      v.lookup vh = some u → v.update vh w = some v' →
      w.countLoanShr ℓ' = u.countLoanShr ℓ' →
      v'.countLoanShr ℓ' = v.countLoanShr ℓ'
  | .here, _, _, _, _, hl, hu, h => by cases hl; cases hu; exact h
  | .step vh δ, v, u, w, v', hl, hu, h => by
    cases δ <;> simp only [Val.lookup] at hl <;> simp only [Val.update] at hu
    all_goals
      cases hm : v.lookup vh with
      | none => rw [hm] at hl; cases hl
      | some p =>
        rw [hm] at hl hu; cases p <;> try cases hl
        all_goals exact val_countLoanShr_eq_of_update_eq_lift hm hu (by simp [Val.countLoanShr, h])

private theorem valHasNoBorrowMutAndLoans_lookup_false_lift :
    ∀ {vh : ValHole} {v u : LLBCSharp.Val},
      v.lookup vh = some u → valHasNoBorrowMutAndLoans u = Bool.false →
      valHasNoBorrowMutAndLoans v = Bool.false
  | .here, _, _, hl, hno => by cases hl; exact hno
  | .step vh δ, v, u, hl, hno => by
    cases δ <;> simp only [Val.lookup] at hl
    all_goals
      cases hm : v.lookup vh with
      | none => rw [hm] at hl; cases hl
      | some p =>
        rw [hm] at hl; cases p <;> try cases hl
        refine valHasNoBorrowMutAndLoans_lookup_false_lift hm ?_
        all_goals try exact hno
        all_goals try rfl
        all_goals simp [valHasNoBorrowMutAndLoans, hno]

private theorem fml_ownValLoanFrac_to_ownValFrac_lift {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] {γt : LLBC.ThreadId}
    {L : Loan → LLBC.Loan} {S : ShrCtx} {S_sym : SymCtx}
    {ρ : DataEnv} {fb fl : FracMap} {v : Val} {v_llbc : LLBC.Val} {hv : DataVal} :
    OwnValLoanFrac (GF := GF) γt L S ρ fb fl v v_llbc hv S_sym ⊢ OwnValFrac γt L S ρ fb v v_llbc hv S_sym := by
  unfold OwnValFrac; iintro H; iexists fl; iexact H

private theorem not_containsBorrowShrRes_of_freshLoan_lift {Ω : State} {ℓ : Loan}
    (hf : Ω.FreshLoan ℓ) : ¬ Ω.containsBorrowShrRes ℓ := by
  rintro (⟨id, v, hg, hc⟩ | ⟨A, hA, hc⟩)
  · exact hf (.inl ⟨id, v, hg, valContainsLoan_of_containsBorrowShrRes (by rw [valContainsBorrowShrRes_eq]; exact hc)⟩)
  · exact hf (.inr ⟨A, hA, by
      simp only [RegionAbs.containsLoan, RegionAbs.containsValsLoan, Bool.or_eq_true, List.any_eq_true]
      simp only [RegionAbs.containsBorrowShrRes, List.any_eq_true] at hc
      obtain ⟨v, hv, hcv⟩ := hc
      exact .inl ⟨v, hv, valContainsLoan_of_containsBorrowShrRes (by rw [valContainsBorrowShrRes_eq]; exact hcv)⟩⟩)

private theorem llbcVal_exists_update_of_lookup_lift :
    ∀ {vh : LLBC.ValHole} {v u w : LLBC.Val},
      v.lookup vh = some u → ∃ v', v.update vh w = some v'
  | .here, _, _, w, _ => ⟨w, rfl⟩
  | .step vh δ, v, u, w, hl => by
    cases δ <;> simp only [LLBC.Val.lookup] at hl <;> simp only [LLBC.Val.update]
    all_goals
      cases hm : v.lookup vh with
      | none => rw [hm] at hl; cases hl
      | some p =>
        rw [hm] at hl; cases p <;> try cases hl
        dsimp only; exact llbcVal_exists_update_of_lookup_lift hm

private theorem hole_absId?_none_of_insideAbs_false_lift :
    ∀ {h : Hole}, h.insideAbs = Bool.false → h.absId? = none
  | .id _, _ => rfl
  | .abs _ _, h => by simp [Hole.insideAbs] at h
  | .step h' _, h => hole_absId?_none_of_insideAbs_false_lift (h := h') h

private theorem extSymCtxPin_of_update_lift {S_sym_ext S_sym : SymCtx} {Ω Ω' : State} {h : Hole} {w : Val}
    (hpin : ExtSymCtxPin S_sym_ext S_sym Ω) (hupd : Ω.update h w = some Ω')
    (hw : ∀ σ, (∃ B ∈ Ω.abs, ∃ τ R, AbsProj.projBorrows σ τ R ∈ B.projs) →
      ¬ Ω.containsValsSym σ → w.containsSym σ = Bool.false) :
    ExtSymCtxPin S_sym_ext S_sym Ω' := by
  intro σ sr hs
  obtain ⟨⟨B, hB, τ, R, hp⟩, hnopl, hnv, hS⟩ := hpin σ sr hs
  have hprojs := abs_map_projs_of_update_lift hupd
  have hex : ∃ B' ∈ Ω'.abs, ∃ τ' R', AbsProj.projBorrows σ τ' R' ∈ B'.projs := by
    have hmem_p : B.projs ∈ Ω.abs.map RegionAbs.projs := List.mem_map_of_mem hB
    rw [← hprojs] at hmem_p
    rcases List.mem_map.mp hmem_p with ⟨B', hB', hB'eq⟩
    exact ⟨B', hB', τ, R, hB'eq ▸ hp⟩
  refine ⟨hex, ?_, fun hc => ?_, hS⟩
  · intro C hC p hpc hpl
    have hmem_p : C.projs ∈ Ω'.abs.map RegionAbs.projs := List.mem_map_of_mem hC
    rw [hprojs] at hmem_p
    rcases List.mem_map.mp hmem_p with ⟨C₀, hC₀, hC₀eq⟩
    exact hnopl C₀ hC₀ p (hC₀eq ▸ hpc) hpl
  · rcases EnvStateITree.containsValsSym_of_update hupd hc with hwc | hΩc
    · exact absurd hwc (by simp [hw σ ⟨B, hB, τ, R, hp⟩ hnv])
    · exact hnv hΩc

private theorem extSymCtxPin_update_set_lift {S_sym_ext S_sym : SymCtx} {Ω Ω₁ : State}
    {h : Hole} {w₀ w₁ : Val} {id : Ident}
    (hpin : ExtSymCtxPin S_sym_ext S_sym Ω) (hupd : Ω.update h w₀ = some Ω₁)
    (hw₀ : ∀ σ, (∃ B ∈ Ω.abs, ∃ τ R, AbsProj.projBorrows σ τ R ∈ B.projs) →
      ¬ Ω.containsValsSym σ → w₀.containsSym σ = Bool.false)
    (hw₁ : ∀ σ, (∃ B ∈ Ω.abs, ∃ τ R, AbsProj.projBorrows σ τ R ∈ B.projs) →
      ¬ Ω.containsValsSym σ → w₁.containsSym σ = Bool.false) :
    ExtSymCtxPin S_sym_ext S_sym (Ω₁.set id w₁) := by
  have hpin1 := extSymCtxPin_of_update_lift hpin hupd hw₀
  intro σ sr hs
  obtain ⟨⟨B, hB, τ, R, hp⟩, hnopl, hnv1, hS⟩ := hpin1 σ sr hs
  obtain ⟨hpb0, _, hnv0, _⟩ := hpin σ sr hs
  refine ⟨⟨B, hB, τ, R, hp⟩, hnopl, fun hc => ?_, hS⟩
  rcases EnvStateITree.containsValsSym_set hc with hwc | hΩc
  · exact absurd hwc (by simp [hw₁ σ hpb0 hnv0])
  · exact hnv1 hΩc

private theorem llbcThread_pin_holeAddr_LUpd_lift {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] {γt : LLBC.ThreadId} {E : CoPset}
    {loc : LLBC.Iris.RtLoc} {dq : DFrac} {v_loc u : LLBC.Val} {vh : LLBC.ValHole}
    (hlook : v_loc.lookup vh = some u) (haddr : llbcHoleHasAddr loc vh = Bool.true)
    (hnotShr : vh.insideSharedValue = Bool.false := by rfl) :
    ⊢@{IProp GF} (loc ↦llbc[γt]{dq} v_loc) -∗
      LLBC.Iris.LUpd γt E
        iprop((loc ↦llbc[γt]{dq} v_loc) ∗ ∃ a : PL.Addr, LLBC.Iris.HasHoleAddr loc v_loc vh a) := by
  unfold LLBC.Iris.LUpd
  iintro Hpt Hth
  icases llbcThread_pin_holeAddr hlook haddr hnotShr $$ Hth Hpt with ⟨Hth, Hpt, %a, #Hha⟩
  imodintro; iframe Hth Hpt; iexists a; iexact Hha

private theorem foldEnvFrac_move_lift {Ω_l : State} {id_r : Ident} {v_r v_r' v : Val} {u : Unnamed}
    (fracsEnv : Ident → FracMap) (f_u f_ctx : FracMap)
    (hget : Ω_l id_r = some v_r) (hf_id : fracsEnv id_r = FracMap.add f_u f_ctx)
    (hfresh : (Ω_l.set id_r v_r') (.unnamed u) = none) :
    foldEnvFrac ((Ω_l.set id_r v_r').set (.unnamed u) v).env
        (fun id' => if id' == .unnamed u then f_u else if id' == id_r then f_ctx else fracsEnv id') =
      foldEnvFrac Ω_l.env fracsEnv := by
  let fracs₁ : Ident → FracMap := fun id' => if id' == id_r then f_ctx else fracsEnv id'
  let fracs' : Ident → FracMap := fun id' => if id' == .unnamed u then f_u else fracs₁ id'
  change foldEnvFrac (Iris.Std.PartialMap.insert (M := LLBCSharp.StateF) (Ω_l.set id_r v_r').env (.unnamed u) v)
    fracs' = _
  rw [foldEnvFrac_insert fracs' hfresh]
  simp only [fracs', beq_self_eq_true, ↓reduceIte]
  have hcon1 : foldEnvFrac (Ω_l.set id_r v_r').env fracs' = foldEnvFrac (Ω_l.set id_r v_r').env fracs₁ := by
    refine foldEnvFrac_congr fun id' _ hg' => ?_
    have hne : id' ≠ .unnamed u := by
      rintro rfl; have h' : (Ω_l.set id_r v_r') (.unnamed u) = some _ := hg'; rw [hfresh] at h'; cases h'
    simp [fracs', hne]
  rw [hcon1]; dsimp only [State.set]
  rw [foldEnvFrac_set_of_some fracsEnv f_ctx hget, ← FracMap.add_assoc, ← hf_id,
    ← foldEnvFrac_delete fracsEnv hget]

private theorem llbcThread_reborrowMutBorrow_bupd_lift {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] {γt : LLBC.ThreadId}
    {loc : LLBC.Iris.RtLoc} {v_loc u_llbc : LLBC.Val} {vh : LLBC.ValHole}
    {ℓ₀_pl : LLBC.Loan} {τ : Ty}
    (hlook : v_loc.lookup vh = some (.borrowMut ℓ₀_pl u_llbc))
    (hnotShr : vh.insideSharedValue = Bool.false) :
    ⊢@{IProp GF} LLBC.Iris.LLBCThread γt -∗ (loc ↦llbc[γt] v_loc) ==∗
      LLBC.Iris.LLBCThread γt ∗
      ∃ ℓ₁_pl u_anon v_loc',
        ⌜ℓ₁_pl ≠ ℓ₀_pl ∧ v_loc.update vh (.borrowMut ℓ₁_pl u_llbc) = some v_loc'⌝ ∗
        (loc ↦llbc[γt] v_loc') ∗
        (u_anon ↦anon[γt] (.borrowMut ℓ₀_pl (.loanMut ℓ₁_pl (toLLBCTy τ)))) := by
  unfold LLBC.Iris.LLBCThread LLBC.Iris.pointsToAnon LLBC.Iris.pointsToLoc
  iintro ⟨%Ω, %hwf, Hloc, Hcells, Hna⟩ Hpt
  icases ghost_map_lookup $$ Hloc Hpt with %hget
  have hisLLBC_loc : v_loc.isLLBC = Bool.true := hwf loc v_loc hget
  have hisLLBC_u : u_llbc.isLLBC = Bool.true := by
    simpa [LLBC.Val.isLLBC] using LLBC.Val.lookup_isLLBC hisLLBC_loc hlook
  have hcells_acc := LLBC.Iris.ownStateCells_insert_acc (GF := GF) (γt := γt) hget
  unfold LLBC.Iris.locCells at hcells_acc
  icases hcells_acc $$ Hcells with ⟨⟨Hsz_c, Hval_c⟩, Hclose_c⟩
  icases LLBC.Iris.ownValCellsOpt_lookup_acc vh hlook hnotShr $$ Hval_c with ⟨%a?, _, Hbor, Hclose_vh⟩
  let u_anon := Ω.freshAnon
  have hfresh_anon : Ω.get? (.anon u_anon) = none := Ω.get?_freshAnon
  have hne_loc : .anon u_anon ≠ loc := by
    rintro he
    change Ω.get? loc = some v_loc at hget
    rw [← he, hfresh_anon] at hget; cases hget
  obtain ⟨v_loc'', hupd''⟩ := llbcVal_exists_update_of_lookup_lift (w := .borrowMut ℓ₀_pl u_llbc) hlook
  cases a? with
  | none =>
    ihave Hbor' : (∃ a', (ℓ₀_pl ↦addr a') ∗ LLBC.Iris.ownValCells γt a' u_llbc) $$ [Hbor]
    · dsimp only [LLBC.Iris.ownValCellsOpt, LLBC.Iris.ownValCellsNoAddr]; iexact Hbor
    icases Hbor' with ⟨%a', #Htok₀, Hu⟩
    imod (LLBC.Iris.loanAddrTok_alloc_cofinite [ℓ₀_pl] a') with ⟨%ℓ₁_pl, %hnot_mem, #Htok₁⟩
    have hne_ℓ : ℓ₁_pl ≠ ℓ₀_pl := by simpa using hnot_mem
    obtain ⟨v_loc''', hupd'''⟩ := llbcVal_exists_update_of_lookup_lift (w := .borrowMut ℓ₁_pl u_llbc) hlook
    have hisLLBC_loc''' : v_loc'''.isLLBC = Bool.true :=
      LLBC.Val.update_isLLBC hisLLBC_loc (by simpa [LLBC.Val.isLLBC] using hisLLBC_u) hupd'''
    have hsz_eq : v_loc'''.sizeof = v_loc.sizeof := LLBC.Val.update_sizeof_eq hlook hupd''' rfl
    let w_anon' : LLBC.Val := .borrowMut ℓ₀_pl (.loanMut ℓ₁_pl (toLLBCTy τ))
    have hw_anon_llbc : w_anon'.isLLBC = Bool.true := rfl
    have hfresh_anon''' : (Ω.set loc v_loc''').get? (.anon u_anon) = none := by
      simpa [LLBC.Iris.RtStateLLBC.set_apply, hne_loc] using hfresh_anon
    imod (ghost_map_update v_loc''') $$ Hloc Hpt with ⟨Hloc₁, Hpt'⟩
    imod (ghost_map_insert (.anon u_anon) w_anon' hfresh_anon''') $$ Hloc₁ with ⟨Hloc₂, Hanon⟩
    imodintro
    isplitr [Hpt' Hanon]
    · iexists ((Ω.set loc v_loc''').set (.anon u_anon) w_anon')
      iframe Hna
      isplit; · ipureintro; exact LLBC.Iris.RtStateWF.update_loc₂ hwf hisLLBC_loc''' hw_anon_llbc
      isplitl [Hloc₂]; · dsimp only [LLBC.Iris.RtStateLLBC.set]; iexact Hloc₂
      · iapply (LLBC.Iris.ownStateCells_insert hfresh_anon''').mpr
        isplitl []
        · unfold LLBC.Iris.locCells LLBC.Iris.locSizeTok LLBC.Iris.RtLoc.toAddr? LLBC.Iris.ownValCellsOpt
            LLBC.Iris.ownValCellsNoAddr LLBC.Iris.ownValCells
          isplit; · ipureintro; trivial
          · iexists a'; iframe Htok₀ Htok₁
        · iapply Hclose_c $$ %v_loc'''
          rw [hsz_eq]; iframe Hsz_c
          iapply Hclose_vh $$ %(.borrowMut ℓ₁_pl u_llbc) %v_loc''' []
          · ipureintro; exact ⟨rfl, hupd'''⟩
          · dsimp only [LLBC.Iris.ownValCellsOpt, LLBC.Iris.ownValCellsNoAddr]; iexists a'; iframe Htok₁ Hu
    · iexists ℓ₁_pl, u_anon, v_loc'''; iframe Hpt' Hanon; ipureintro; exact ⟨hne_ℓ, hupd'''⟩
  | some a =>
    ihave Hbor' : (∃ a', (ℓ₀_pl ↦addr a') ∗ (a ↦cell .ptr a') ∗ LLBC.Iris.ownValCells γt a' u_llbc) $$ [Hbor]
    · dsimp only [LLBC.Iris.ownValCellsOpt, LLBC.Iris.ownValCells]; iexact Hbor
    icases Hbor' with ⟨%a', #Htok₀, Hptr, Hu⟩
    imod (LLBC.Iris.loanAddrTok_alloc_cofinite [ℓ₀_pl] a') with ⟨%ℓ₁_pl, %hnot_mem, #Htok₁⟩
    have hne_ℓ : ℓ₁_pl ≠ ℓ₀_pl := by simpa using hnot_mem
    obtain ⟨v_loc''', hupd'''⟩ := llbcVal_exists_update_of_lookup_lift (w := .borrowMut ℓ₁_pl u_llbc) hlook
    have hisLLBC_loc''' : v_loc'''.isLLBC = Bool.true :=
      LLBC.Val.update_isLLBC hisLLBC_loc (by simpa [LLBC.Val.isLLBC] using hisLLBC_u) hupd'''
    have hsz_eq : v_loc'''.sizeof = v_loc.sizeof := LLBC.Val.update_sizeof_eq hlook hupd''' rfl
    let w_anon' : LLBC.Val := .borrowMut ℓ₀_pl (.loanMut ℓ₁_pl (toLLBCTy τ))
    have hw_anon_llbc : w_anon'.isLLBC = Bool.true := rfl
    have hfresh_anon''' : (Ω.set loc v_loc''').get? (.anon u_anon) = none := by
      simpa [LLBC.Iris.RtStateLLBC.set_apply, hne_loc] using hfresh_anon
    imod (ghost_map_update v_loc''') $$ Hloc Hpt with ⟨Hloc₁, Hpt'⟩
    imod (ghost_map_insert (.anon u_anon) w_anon' hfresh_anon''') $$ Hloc₁ with ⟨Hloc₂, Hanon⟩
    imodintro
    isplitr [Hpt' Hanon]
    · iexists ((Ω.set loc v_loc''').set (.anon u_anon) w_anon')
      iframe Hna
      isplit; · ipureintro; exact LLBC.Iris.RtStateWF.update_loc₂ hwf hisLLBC_loc''' hw_anon_llbc
      isplitl [Hloc₂]; · dsimp only [LLBC.Iris.RtStateLLBC.set]; iexact Hloc₂
      · iapply (LLBC.Iris.ownStateCells_insert hfresh_anon''').mpr
        isplitl []
        · unfold LLBC.Iris.locCells LLBC.Iris.locSizeTok LLBC.Iris.RtLoc.toAddr? LLBC.Iris.ownValCellsOpt
            LLBC.Iris.ownValCellsNoAddr LLBC.Iris.ownValCells
          isplit; · ipureintro; trivial
          · iexists a'; iframe Htok₀ Htok₁
        · iapply Hclose_c $$ %v_loc'''
          rw [hsz_eq]; iframe Hsz_c
          iapply Hclose_vh $$ %(.borrowMut ℓ₁_pl u_llbc) %v_loc''' []
          · ipureintro; exact ⟨rfl, hupd'''⟩
          · dsimp only [LLBC.Iris.ownValCellsOpt, LLBC.Iris.ownValCells]; iexists a'; iframe Htok₁ Hptr Hu
    · iexists ℓ₁_pl, u_anon, v_loc'''; iframe Hpt' Hanon; ipureintro; exact ⟨hne_ℓ, hupd'''⟩

private theorem llbcThread_reborrowMutBorrow_lift {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] {γt : LLBC.ThreadId} {E : CoPset}
    {loc : LLBC.Iris.RtLoc} {v_loc u_llbc : LLBC.Val} {vh : LLBC.ValHole}
    {ℓ₀_pl : LLBC.Loan} {τ : Ty}
    (hlook : v_loc.lookup vh = some (.borrowMut ℓ₀_pl u_llbc))
    (hnotShr : vh.insideSharedValue = Bool.false) :
    ⊢@{IProp GF} (loc ↦llbc[γt] v_loc) -∗
      LLBC.Iris.LUpd γt E iprop(∃ ℓ₁_pl u_anon v_loc',
        ⌜ℓ₁_pl ≠ ℓ₀_pl ∧ v_loc.update vh (.borrowMut ℓ₁_pl u_llbc) = some v_loc'⌝ ∗
        (loc ↦llbc[γt] v_loc') ∗
        (u_anon ↦anon[γt] (.borrowMut ℓ₀_pl (.loanMut ℓ₁_pl (toLLBCTy τ))))) :=
  LLBC.Iris.LUpd_bupd (llbcThread_reborrowMutBorrow_bupd_lift hlook hnotShr)

private theorem state_reborrowMutBorrow_findSharedLoanVal?_lift
    {Ω_l Ω₁ : State} {h : Hole} {ℓ₀ ℓ₁ : Loan} {v : Val} {τ : Ty} {u : Unnamed}
    (hall : Ω_l.AllUniqueAbs) (hu : Ω_l.UniqueLoanShr) (hnotShr : h.insideSharedValue = Bool.false)
    (hlook : Ω_l.lookup h = some (.borrowMut ℓ₀ v)) (hupd : Ω_l.update h (.borrowMut ℓ₁ v) = some Ω₁)
    (hfreshAnon : Ω₁.get? (.unnamed u) = none) (ℓ' : Loan) :
    (Ω₁.set (.unnamed u) (.borrowMut ℓ₀ (.loanMut ℓ₁ τ))).findSharedLoanVal? ℓ' =
      Ω_l.findSharedLoanVal? ℓ' := by
  have h₁ : Ω₁.findSharedLoanVal? ℓ' = Ω_l.findSharedLoanVal? ℓ' :=
    update_preserves_findSharedLoanVal?_of_find_eq hall hu hnotShr hlook hupd
      (by simp [Val.countLoanShr]) (by simp [Val.findSharedLoan?])
  have hamo₁ := (hu ℓ').of_hole_update_le (valHoleAdditive_countLoanShr ℓ') hlook hupd
    (hall.uniqueAbsIn h) (by simp [Val.countLoanShr])
  rw [State.findSharedLoanVal?_eq_of_set_no_loanShr hamo₁
    (fun w hw => by rw [hfreshAnon] at hw; cases hw) (by simp [Val.containsLoanShr]), h₁]

private theorem ownValLoanFrac_rmb_destruct_borrowMut_lift {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] {γt : LLBC.ThreadId} {L : Loan → LLBC.Loan} {S : ShrCtx} {S_sym : SymCtx}
    {ρ : DataEnv} {fb fl : FracMap} {ℓ : Loan} {v : Val} {u_llbc : LLBC.Val} {hv : DataVal} :
    OwnValLoanFrac (GF := GF) γt L S ρ fb fl (.borrowMut ℓ v) u_llbc hv S_sym ⊢
      ∃ w_u, ⌜u_llbc = .borrowMut (L ℓ) w_u⌝ ∗ OwnValLoanFrac γt L S ρ fb fl v w_u hv S_sym := by
  dsimp only [OwnValLoanFrac]; exact .rfl

private theorem ownValLoanFrac_rmb_of_borrowMut_lift {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] {γt : LLBC.ThreadId} {L : Loan → LLBC.Loan} {S : ShrCtx} {S_sym : SymCtx}
    {ρ : DataEnv} {fb fl : FracMap} {ℓ : Loan} {v : Val} {w_u : LLBC.Val} {hv : DataVal} :
    OwnValLoanFrac (GF := GF) γt L S ρ fb fl v w_u hv S_sym ⊢
      OwnValLoanFrac γt L S ρ fb fl (.borrowMut ℓ v) (.borrowMut (L ℓ) w_u) hv S_sym := by
  dsimp only [OwnValLoanFrac]; iintro H; iexists w_u; isplitl []; · ipureintro; rfl
  iexact H

private theorem evalHolePrevData?_of_dataValLookup_lift {ρ : DataEnv} {h : Hole} {id : Ident}
    {hv_root hu : DataVal} (hna : h.insideAbs = Bool.false) (hr : h.root = .id id)
    (hρ : ρ.lookup? (identKey id) = some hv_root)
    (hlk : dataValLookup? hv_root (holeToValHole h) = some hu) :
    evalHolePrevData? ρ h = some hu := by
  induction h generalizing hu with
  | id x =>
    dsimp only [Hole.root] at hr; cases hr
    dsimp only [holeToValHole, dataValLookup?] at hlk; cases hlk
    exact hρ
  | abs _ _ => simp [Hole.insideAbs] at hna
  | step h δ ih =>
    cases δ <;>
      simp only [Hole.insideAbs, Hole.root, holeToValHole, evalHolePrevData?, dataValLookup?] at hna hr hlk ⊢
    all_goals first
      | exact ih hna hr hlk
      | (cases hprev : dataValLookup? hv_root (holeToValHole h) with
         | none => rw [hprev] at hlk; cases hlk
         | some w =>
           rw [ih hna hr hprev]; rw [hprev] at hlk
           cases w <;> simp_all [fstDataOpt, sndDataOpt, inlDataOpt, inrDataOpt])

private theorem valMatchesLLBCShr_sym_lookup_of_stripLoans_lift {L : Loan → LLBC.Loan} {S : ShrCtx}
    {ρ : DataEnv} {v : Val} {u_pl : LLBC.Val} {hu : DataVal} {S_sym : SymCtx}
    (hm : ValMatchesLLBCShr L S ρ v u_pl hu S_sym) :
    (∀ σ τ, v.stripLoans = .sym σ τ → ρ.lookup? (.sym σ) = some hu) ∧
    (∀ σ τ, v.stripLoans = .symB σ τ → ρ.lookup? (.sym σ) = some hu) ∧
    (∀ ℓ σ τ, v.stripLoans = .borrowMut ℓ (.sym σ τ) → ρ.lookup? (.sym σ) = some hu) ∧
    (∀ ℓ σ τ, v.stripLoans = .borrowMut ℓ (.symB σ τ) → ρ.lookup? (.sym σ) = some hu) := by
  induction v generalizing u_pl with
  | loanShr _ v ih => exact ih hm.2
  | sym σ₀ τ₀ =>
    exact ⟨fun σ τ h => by cases h; exact hm.1, (fun _ _ h => by cases h),
      (fun _ _ _ h => by cases h), (fun _ _ _ h => by cases h)⟩
  | symB σ₀ τ₀ =>
    rcases hm with ⟨_, hρ, _⟩
    exact ⟨(fun _ _ h => by cases h), fun σ τ h => by cases h; exact hρ,
      (fun _ _ _ h => by cases h), (fun _ _ _ h => by cases h)⟩
  | borrowMut ℓ₀ w _ =>
    rcases hm with ⟨v_in, _, hmw⟩
    cases w with
    | sym σ₀ τ₀ =>
      exact ⟨(fun _ _ h => by cases h), (fun _ _ h => by cases h),
        fun ℓ σ τ h => by cases h; exact hmw.1, (fun _ _ _ h => by cases h)⟩
    | symB σ₀ τ₀ =>
      rcases hmw with ⟨_, hρ, _⟩
      exact ⟨(fun _ _ h => by cases h), (fun _ _ h => by cases h),
        (fun _ _ _ h => by cases h), fun ℓ σ τ h => by cases h; exact hρ⟩
    | _ => exact ⟨(fun _ _ h => by cases h), (fun _ _ h => by cases h),
      (fun _ _ _ h => by cases h), (fun _ _ _ h => by cases h)⟩
  | _ => exact ⟨(fun _ _ h => by cases h), (fun _ _ h => by cases h),
    (fun _ _ _ h => by cases h), (fun _ _ _ h => by cases h)⟩

private theorem valMatchesLLBC_sym_lookup_of_stripLoans_lift {L : Loan → LLBC.Loan} {S : ShrCtx}
    {ρ : DataEnv} {v : Val} {u_pl : LLBC.Val} {hu : DataVal} {S_sym : SymCtx}
    (hm : ValMatchesLLBCOwn L S ρ v u_pl hu S_sym) :
    (∀ σ τ, v.stripLoans = .sym σ τ → ρ.lookup? (.sym σ) = some hu) ∧
    (∀ σ τ, v.stripLoans = .symB σ τ → ρ.lookup? (.sym σ) = some hu) ∧
    (∀ ℓ σ τ, v.stripLoans = .borrowMut ℓ (.sym σ τ) → ρ.lookup? (.sym σ) = some hu) ∧
    (∀ ℓ σ τ, v.stripLoans = .borrowMut ℓ (.symB σ τ) → ρ.lookup? (.sym σ) = some hu) := by
  induction v generalizing u_pl with
  | loanShr _ v _ => simpa [Val.stripLoans] using valMatchesLLBCShr_sym_lookup_of_stripLoans_lift hm.2
  | sym σ₀ τ₀ =>
    exact ⟨fun σ τ h => by cases h; exact hm.1, (fun _ _ h => by cases h),
      (fun _ _ _ h => by cases h), (fun _ _ _ h => by cases h)⟩
  | symB σ₀ τ₀ =>
    rcases hm with ⟨_, hρ, _⟩
    exact ⟨(fun _ _ h => by cases h), fun σ τ h => by cases h; exact hρ,
      (fun _ _ _ h => by cases h), (fun _ _ _ h => by cases h)⟩
  | borrowMut ℓ₀ w _ =>
    rcases hm with ⟨v_in, _, hmw⟩
    cases w with
    | sym σ₀ τ₀ =>
      exact ⟨(fun _ _ h => by cases h), (fun _ _ h => by cases h),
        fun ℓ σ τ h => by cases h; exact hmw.1, (fun _ _ _ h => by cases h)⟩
    | symB σ₀ τ₀ =>
      rcases hmw with ⟨_, hρ, _⟩
      exact ⟨(fun _ _ h => by cases h), (fun _ _ h => by cases h),
        (fun _ _ _ h => by cases h), fun ℓ σ τ h => by cases h; exact hρ⟩
    | _ => exact ⟨(fun _ _ h => by cases h), (fun _ _ h => by cases h),
      (fun _ _ _ h => by cases h), (fun _ _ _ h => by cases h)⟩
  | _ => exact ⟨(fun _ _ h => by cases h), (fun _ _ h => by cases h),
    (fun _ _ _ h => by cases h), (fun _ _ _ h => by cases h)⟩

private theorem ownValFrac_wp_holeToITreeState_eq_ret_lift {hlc : HasLC} {GF : BundledGFunctors}
    {Eff : LeanDev.ITree.Effect} [LLBC.Iris.LLBCGS hlc GF]
    {γt : LLBC.ThreadId} {L : Loan → LLBC.Loan} {S : ShrCtx} {Ω : State} {ρ : SemEnv Eff}
    {h : Hole} {id : Ident} {v : Val} {f : FracMap} {v_llbc : LLBC.Val} {hv_root hu : DataVal}
    {S_sym : SymCtx}
    {k : SemEnv Eff → LeanDev.ITree.ITree (LeanDev.ITree.BaseE ⊕ₑ Eff) DataVal}
    (hna : h.insideAbs = Bool.false) (hr : h.root = .id id)
    (hlook : Ω.lookup h = some v) (htr : holeToITreeState Ω h = some k)
    (hρ : ρ.vars.lookup? (identKey id) = some hv_root)
    (hlk : dataValLookup? hv_root (holeToValHole h) = some hu) :
    OwnValFrac (GF := GF) γt L S ρ.vars f v v_llbc hu S_sym ⊢
      ⌜k ρ = LeanDev.ITree.ITree.ret hu⌝ := by
  iintro H
  icases OwnValFrac.valMatchesLLBC $$ H with %hm
  have hsym := valMatchesLLBC_sym_lookup_of_stripLoans_lift hm
  ipureintro
  refine holeToITreeState_eq_ret htr ?_
  dsimp only [readHoleStateData?]
  rw [hlook, Option.map_some]
  cases hst : v.stripLoans with
  | sym σ τ => exact hsym.1 σ τ hst
  | symB σ τ => exact hsym.2.1 σ τ hst
  | borrowMut ℓ w =>
    cases w with
    | sym σ τ => exact hsym.2.2.1 ℓ σ τ hst
    | symB σ τ => exact hsym.2.2.2 ℓ σ τ hst
    | _ => exact evalHolePrevData?_of_dataValLookup_lift hna hr hρ hlk
  | bot τ => dsimp only [holeToITreeState] at htr; rw [hlook, Option.map_some, hst] at htr; cases htr
  | loanMut ℓ τ => dsimp only [holeToITreeState] at htr; rw [hlook, Option.map_some, hst] at htr; cases htr
  | _ => exact evalHolePrevData?_of_dataValLookup_lift hna hr hρ hlk

private theorem reborrowMutBorrow_eval_eq_ret_lift {Eff : LeanDev.ITree.Effect} {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] {γt : LLBC.ThreadId} {L : Loan → LLBC.Loan} {S : ShrCtx} {S_sym : SymCtx}
    {Ω_l : State} {ρ : SemEnv Eff}
    {h : Hole} {id_r : Ident} {ℓ₀ : Loan} {v : Val} {fb fl : FracMap}
    {u_llbc : LLBC.Val} {hv_r hu : DataVal}
    {f_v : SemEnv Eff → LeanDev.ITree.ITree (LeanDev.ITree.BaseE ⊕ₑ Eff) DataVal}
    (hnotInAbs : h.insideAbs = Bool.false) (hroot : h.root = .id id_r)
    (hlook : Ω_l.lookup h = some (.borrowMut ℓ₀ v)) (he : HoleOrValITree Ω_l h v f_v)
    (hρ_r : ρ.vars.lookup? (identKey id_r) = some hv_r)
    (hvl_hv : dataValLookup? hv_r (holeToValHole h) = some hu) :
    OwnValLoanFrac (GF := GF) γt L S ρ.vars fb fl (.borrowMut ℓ₀ v) u_llbc hu S_sym ⊢
      ⌜f_v ρ = LeanDev.ITree.ITree.ret hu⌝ := by
  cases he with
  | noneHole hnone _ =>
    obtain ⟨_, he_s⟩ := holeToITreeState_ne_none_borrowMut (E := Eff) hnotInAbs hlook
    rw [he_s] at hnone; cases hnone
  | someHole hsome =>
    exact fml_ownValLoanFrac_to_ownValFrac_lift.trans
      (ownValFrac_wp_holeToITreeState_eq_ret_lift (ρ := ρ) hnotInAbs hroot hlook hsome hρ_r hvl_hv)

private theorem ownIdEntry_elim_borrowMut_or_loan_lift {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] {γt : LLBC.ThreadId} {L : Loan → LLBC.Loan} {S : ShrCtx} {S_sym : SymCtx} {ρ : DataEnv}
    {uMap : Unnamed → Option LLBC.Unnamed} {bMap : Var → Option PL.BlockId}
    {fracs loanFracs : Ident → FracMap} {id : Ident} {v : Val}
    (hno : valHasNoBorrowMutAndLoans v = Bool.false) :
    OwnIdEntry (GF := GF) γt L S S_sym ρ uMap bMap fracs loanFracs id v ⊢
      ∃ loc v_llbc hv,
        ⌜idRtLoc? uMap bMap id = some loc ∧
         (v.isBot = Bool.false → ρ.lookup? (identKey id) = some hv)⌝ ∗
        (loc ↦llbc[γt] v_llbc) ∗ OwnValLoanFrac γt L S ρ (fracs id) (loanFracs id) v v_llbc hv S_sym := by
  iintro Hid
  icases (OwnIdEntry_equiv id v).mp $$ Hid with ⟨%v_llbc, %hv, ⟨_, %hnone, %hρ⟩, Hpt, Hvf⟩
  cases hloc : idRtLoc? uMap bMap id with
  | none => exfalso; rw [hnone hloc] at hno; cases hno
  | some loc =>
    iexists loc, v_llbc, hv
    isplitl []; · ipureintro; exact ⟨rfl, hρ⟩
    isplitl [Hpt]
    · iapply (show optPointsToLoc (GF := GF) γt (some loc) v_llbc ⊢ (loc ↦llbc[γt] v_llbc) by
        dsimp only [optPointsToLoc]; exact .rfl)
      iexact Hpt
    · iexact Hvf

private theorem holeHasLLBCAddr_spec_lift {uMap : Unnamed → Option LLBC.Unnamed} {bMap : Var → Option PL.BlockId}
    {h : Hole} {id : Ident} {v_r u : Val}
    (ha : holeHasLLBCAddr h = Bool.true) (hroot : h.root = .id id)
    (hvl : v_r.lookup (holeToValHole h) = some u)
    (hvar : match id with | .var _ => (idRtLoc? uMap bMap id).isSome = Bool.true | .unnamed _ => True)
    (hno : idRtLoc? uMap bMap id = none → valHasNoBorrowMutAndLoans v_r = Bool.true) :
    ∃ loc, idRtLoc? uMap bMap id = some loc ∧
      llbcHoleHasAddr loc (toLLBCValHole (holeToValHole h)) = Bool.true := by
  have hna := Hole.insideAbs_false_of_hasLLBCAddr ha
  suffices hh : ∀ h' : Hole, holeHasLLBCAddr h' = Bool.true → h'.insideAbs = Bool.false →
      h'.root = .id id → ∀ w, v_r.lookup (holeToValHole h') = some w →
      ∃ loc, idRtLoc? uMap bMap id = some loc ∧
        llbcHoleHasAddr loc (toLLBCValHole (holeToValHole h')) = Bool.true from
    hh h ha hna hroot u hvl
  intro h' ha' hna' hr' w hlw
  induction h' generalizing w with
  | id id' =>
    dsimp only [Hole.root] at hr'; cases hr'
    cases id with
    | var x =>
      cases hl : idRtLoc? uMap bMap (.var x) with
      | none => simp [hl] at hvar
      | some loc =>
        refine ⟨loc, rfl, ?_⟩
        dsimp only [idRtLoc?] at hl
        cases hb : bMap x with
        | none => simp [hb] at hl
        | some bi => simp [hb] at hl; subst hl; rfl
    | unnamed _ => simp [Hole.hasLLBCAddr] at ha'
  | abs _ _ => cases ha'
  | step h'' δ ih =>
    cases hm : v_r.lookup (holeToValHole h'') with
    | none => cases δ <;> simp [holeToValHole, Val.lookup, hm] at hlw
    | some p =>
      cases δ with
      | borrowMut =>
        cases hl : idRtLoc? uMap bMap id with
        | some loc => exact ⟨loc, rfl, rfl⟩
        | none =>
          simp only [holeToValHole, Val.lookup, hm] at hlw
          cases p <;> simp at hlw
          exact absurd (valHasNoBorrowMutAndLoans_lookup_false_lift hm (by rfl)) (by simp [hno hl])
      | _ => exact ih ha' hna' hr' p hm

private theorem state_reborrowMutBorrow_containsLoanShr_env_lift
    {Ω_l : State} {id_r : Ident} {v_r v_r' v : Val} {vh : ValHole}
    {ℓ₀ ℓ₁ : Loan} {τ : Ty} {u : Unnamed}
    (hget : Ω_l.get? id_r = some v_r) (hvl : v_r.lookup vh = some (.borrowMut ℓ₀ v))
    (hvu : v_r.update vh (.borrowMut ℓ₁ v) = some v_r') (ℓ' : Loan) :
    (∃ id' w', ((Ω_l.set id_r v_r').set (.unnamed u) (.borrowMut ℓ₀ (.loanMut ℓ₁ τ))).get? id' = some w' ∧
        w'.containsLoanShr ℓ' = Bool.true) →
      ∃ id' w', Ω_l.get? id' = some w' ∧ w'.containsLoanShr ℓ' = Bool.true := by
  rintro ⟨id', w', hg', hc'⟩
  simp only [State.set_apply] at hg'
  split at hg'
  · cases hg'; cases hc'
  · split at hg'
    · cases hg'
      have hcnt := val_countLoanShr_eq_of_update_eq_lift (ℓ' := ℓ') hvl hvu (by simp [Val.countLoanShr])
      have hcr : v_r.containsLoanShr ℓ' = Bool.true :=
        Val.containsLoanShr_iff_countLoanShr_pos.mpr
          (hcnt ▸ Val.containsLoanShr_iff_countLoanShr_pos.mp hc')
      exact ⟨id_r, v_r, hget, hcr⟩
    · exact ⟨id', w', hg', hc'⟩

private theorem reborrowMutBorrow_update_ownVal_lift {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] {γt : LLBC.ThreadId} {L : Loan → LLBC.Loan} {S : ShrCtx} {S_sym : SymCtx}
    {ρ : DataEnv} {fb fl : FracMap} {v_r v_r' v : Val} {vh : ValHole} {ℓ₀ ℓ₁ : Loan} {ℓ₁_pl : LLBC.Loan}
    {v_llbc v_llbc' w_u : LLBC.Val} {hv_r hu : DataVal}
    (hvl : v_r.lookup vh = some (.borrowMut ℓ₀ v))
    (hvu : v_r.update vh (.borrowMut ℓ₁ v) = some v_r')
    (hns : vh.insideSharedValue = Bool.false)
    (hnot : v_r.containsLoan ℓ₁ = Bool.false) (hne0 : ℓ₀ ≠ ℓ₁)
    (hvl_llbc : v_llbc.lookup (toLLBCValHole vh) = some (.borrowMut (L ℓ₀) w_u))
    (hvl_hv : dataValLookup? hv_r vh = some hu)
    (hupd_llbc : v_llbc.update (toLLBCValHole vh) (.borrowMut ℓ₁_pl w_u) = some v_llbc') :
    let L' := fun ℓ' => if (ℓ' == ℓ₁) = Bool.true then ℓ₁_pl else L ℓ'
    OwnValLoanFrac (GF := GF) γt L S ρ fb fl v_r v_llbc hv_r S_sym ⊢
      OwnValLoanFrac γt L' S ρ fb fl v_r' v_llbc' hv_r S_sym := by
  intro L'
  iintro Hvf_r
  ihave Hvf_r' := (OwnValLoanFrac.congr_loanMap_put_ne (ℓ_pl := ℓ₁_pl) hnot) $$ Hvf_r
  icases (OwnValLoanFrac.lookup_update_acc (L := L') hvl hns) $$ Hvf_r' with
    ⟨%u₁, %hu₁, %fb_u, %fb_ctx, %fl_u, %fl_ctx, ⟨%hl_u, %hh_u, %hfb_eq, %hfl_eq, _⟩, Hvf_u, Hclose⟩
  rw [hvl_llbc] at hl_u; cases hl_u
  rw [hvl_hv] at hh_u; cases hh_u
  have hL'0 : L' ℓ₀ = L ℓ₀ := by simp [L', hne0]
  have hL'1 : L' ℓ₁ = ℓ₁_pl := by simp [L']
  icases ownValLoanFrac_rmb_destruct_borrowMut_lift $$ Hvf_u with ⟨%w₁, %hw₁, Hvf_v⟩
  rw [← hL'0] at hw₁; cases hw₁
  ihave Hvf_new : OwnValLoanFrac (GF := GF) γt L' S ρ fb_u fl_u (.borrowMut ℓ₁ v) (.borrowMut ℓ₁_pl w_u) hu S_sym
    $$ [Hvf_v]
  · rw [← hL'1]; iapply (ownValLoanFrac_rmb_of_borrowMut_lift (L := L') (ℓ := ℓ₁)) $$ Hvf_v
  ihave Hres_ex := Hclose $$ %L' %S %ρ %(.borrowMut ℓ₁ v) %(.borrowMut ℓ₁_pl w_u) %hu %fb_u %fl_u %v_r' []
    Hvf_new
  · ipureintro; exact ⟨hvu, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩
  icases Hres_ex with ⟨%v_llbc₁, %hv_r₁, ⟨%hu_llbc₁, %hu_hv₁⟩, Hres⟩
  rw [hupd_llbc] at hu_llbc₁; cases hu_llbc₁
  rw [dataValUpdate?_self hv_r vh hvl_hv] at hu_hv₁; cases hu_hv₁
  rw [← hfb_eq, ← hfl_eq]; iexact Hres

private theorem ownIdEntry_mk_some_loc_lift {hlc : HasLC} {GF : BundledGFunctors} [LLBC.Iris.LLBCGS hlc GF]
    {γt : LLBC.ThreadId} {L : Loan → LLBC.Loan} {S : ShrCtx} {S_sym : SymCtx} {ρ : DataEnv}
    {uMap : Unnamed → Option LLBC.Unnamed} {bMap : Var → Option PL.BlockId}
    {fracs loanFracs : Ident → FracMap} {id : Ident} {v : Val} {v_llbc : LLBC.Val} {hv : DataVal}
    {loc : LLBC.Iris.RtLoc}
    (hloc : idRtLoc? uMap bMap id = some loc)
    (hρ : v.isBot = Bool.false → ρ.lookup? (identKey id) = some hv) :
    (loc ↦llbc[γt] v_llbc) -∗ OwnValLoanFrac γt L S ρ (fracs id) (loanFracs id) v v_llbc hv S_sym -∗
      OwnIdEntry (GF := GF) γt L S S_sym ρ uMap bMap fracs loanFracs id v := by
  iintro Hpt Hvf
  iapply (OwnIdEntry_equiv id v).mpr
  iexists v_llbc, hv
  isplitl []
  · ipureintro
    refine ⟨?_, fun h => (by rw [hloc] at h; cases h), hρ⟩
    cases id with
    | var _ => rw [hloc]; rfl
    | unnamed _ => trivial
  isplitl [Hpt]
  · rw [hloc]
    iapply (show (loc ↦llbc[γt] v_llbc) ⊢ optPointsToLoc (GF := GF) γt (some loc) v_llbc by
      dsimp only [optPointsToLoc]; exact .rfl)
    iexact Hpt
  · iexact Hvf

private theorem mv_containsLoanMut_of_lookup_lift {v u : Val} {vh : ValHole} {ℓ : Loan}
    (hlook : v.lookup vh = some u) (hc : u.containsLoanMut ℓ = Bool.true) :
    v.containsLoanMut ℓ = Bool.true := by
  induction v generalizing vh with
  | lit _ | rawPtr _ _ _ | bot _ | loanMut _ _ | borrowShr _ _ | borrowRes _ _ | sym _ _ | symB _ _ | ignored _ =>
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, _, rfl⟩
    · cases hlook; exact hc
    · rw [Val.lookup_prepend] at hlook; cases δ₀ <;> cases hlook
  | left z _ ih | right z _ ih | borrowMut _ z ih | loanShr _ z ih =>
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, vh', rfl⟩
    · cases hlook; exact hc
    · rw [Val.lookup_prepend] at hlook
      cases δ₀ <;> simp only [Val.lookup] at hlook <;> try contradiction
      exact ih hlook
  | pair z₀ z₁ ih₀ ih₁ =>
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, vh', rfl⟩
    · cases hlook; exact hc
    · rw [Val.lookup_prepend] at hlook
      cases δ₀ <;> simp only [Val.lookup] at hlook <;> try contradiction
      · simp [Val.containsLoanMut, ih₀ hlook]
      · simp [Val.containsLoanMut, ih₁ hlook]

private theorem val_containsLoan_of_update_lift {v_r v_r' u w : Val} {vh : ValHole} {ℓ : Loan}
    (hvl : v_r.lookup vh = some u) (hvu : v_r.update vh w = some v_r')
    (hw : w.containsLoan ℓ = u.containsLoan ℓ) :
    v_r'.containsLoan ℓ = v_r.containsLoan ℓ := by
  induction v_r generalizing vh v_r' with
  | lit _ | rawPtr _ _ _ | bot _ | loanMut _ _ | borrowShr _ _ | borrowRes _ _ | sym _ _ | symB _ _ | ignored _ =>
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, _, rfl⟩
    · cases hvl; cases hvu; exact hw
    · rw [Val.lookup_prepend] at hvl; cases δ₀ <;> cases hvl
  | left z _ ih | right z _ ih =>
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, vh', rfl⟩
    · cases hvl; cases hvu; exact hw
    · rw [Val.lookup_prepend] at hvl; rw [Val.update_prepend] at hvu
      cases δ₀ <;> simp only [Val.lookup, Option.map_eq_some_iff] at hvl hvu <;> try contradiction
      rcases hvu with ⟨z', hup, rfl⟩; simpa [Val.containsLoan] using ih hvl hup
  | borrowMut ℓ' z ih | loanShr ℓ' z ih =>
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, vh', rfl⟩
    · cases hvl; cases hvu; exact hw
    · rw [Val.lookup_prepend] at hvl; rw [Val.update_prepend] at hvu
      cases δ₀ <;> simp only [Val.lookup, Option.map_eq_some_iff] at hvl hvu <;> try contradiction
      rcases hvu with ⟨z', hup, rfl⟩; simp [Val.containsLoan, ih hvl hup]
  | pair z₀ z₁ ih₀ ih₁ =>
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, vh', rfl⟩
    · cases hvl; cases hvu; exact hw
    · rw [Val.lookup_prepend] at hvl; rw [Val.update_prepend] at hvu
      cases δ₀ <;> simp only [Val.lookup, Option.map_eq_some_iff] at hvl hvu <;> try contradiction
      · rcases hvu with ⟨z₀', hup, rfl⟩; simp [Val.containsLoan, ih₀ hvl hup]
      · rcases hvu with ⟨z₁', hup, rfl⟩; simp [Val.containsLoan, ih₁ hvl hup]

private theorem val_containsLoanMut_of_update_lift {v_r v_r' u w : Val} {vh : ValHole} {ℓ : Loan}
    (hvl : v_r.lookup vh = some u) (hvu : v_r.update vh w = some v_r')
    (hw : w.containsLoanMut ℓ = u.containsLoanMut ℓ) :
    v_r'.containsLoanMut ℓ = v_r.containsLoanMut ℓ := by
  induction v_r generalizing vh v_r' with
  | lit _ | rawPtr _ _ _ | bot _ | loanMut _ _ | borrowShr _ _ | borrowRes _ _ | sym _ _ | symB _ _ | ignored _ =>
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, _, rfl⟩
    · cases hvl; cases hvu; exact hw
    · rw [Val.lookup_prepend] at hvl; cases δ₀ <;> cases hvl
  | left z _ ih | right z _ ih | borrowMut _ z ih | loanShr _ z ih =>
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, vh', rfl⟩
    · cases hvl; cases hvu; exact hw
    · rw [Val.lookup_prepend] at hvl; rw [Val.update_prepend] at hvu
      cases δ₀ <;> simp only [Val.lookup, Option.map_eq_some_iff] at hvl hvu <;> try contradiction
      rcases hvu with ⟨z', hup, rfl⟩; simpa [Val.containsLoanMut] using ih hvl hup
  | pair z₀ z₁ ih₀ ih₁ =>
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, vh', rfl⟩
    · cases hvl; cases hvu; exact hw
    · rw [Val.lookup_prepend] at hvl; rw [Val.update_prepend] at hvu
      cases δ₀ <;> simp only [Val.lookup, Option.map_eq_some_iff] at hvl hvu <;> try contradiction
      · rcases hvu with ⟨z₀', hup, rfl⟩; simp [Val.containsLoanMut, ih₀ hvl hup]
      · rcases hvu with ⟨z₁', hup, rfl⟩; simp [Val.containsLoanMut, ih₁ hvl hup]

private theorem valAllSymBs_perm_of_update_lift {v_r v_r' u w : Val} {vh : ValHole}
    (hvl : v_r.lookup vh = some u) (hvu : v_r.update vh w = some v_r')
    (hp : (valAllSymBs w).Perm (valAllSymBs u)) :
    (valAllSymBs v_r').Perm (valAllSymBs v_r) := by
  induction v_r generalizing vh v_r' with
  | lit _ | rawPtr _ _ _ | bot _ | loanMut _ _ | borrowShr _ _ | borrowRes _ _ | sym _ _ | symB _ _ | ignored _ =>
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, _, rfl⟩
    · cases hvl; cases hvu; exact hp
    · rw [Val.lookup_prepend] at hvl; cases δ₀ <;> cases hvl
  | left z _ ih | right z _ ih | borrowMut _ z ih | loanShr _ z ih =>
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, vh', rfl⟩
    · cases hvl; cases hvu; exact hp
    · rw [Val.lookup_prepend] at hvl; rw [Val.update_prepend] at hvu
      cases δ₀ <;> simp only [Val.lookup, Option.map_eq_some_iff] at hvl hvu <;> try contradiction
      all_goals rcases hvu with ⟨z', hup, rfl⟩; simpa [valAllSymBs] using ih hvl hup
  | pair z₀ z₁ ih₀ ih₁ =>
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, vh', rfl⟩
    · cases hvl; cases hvu; exact hp
    · rw [Val.lookup_prepend] at hvl; rw [Val.update_prepend] at hvu
      cases δ₀ <;> simp only [Val.lookup, Option.map_eq_some_iff] at hvl hvu <;> try contradiction
      · rcases hvu with ⟨z₀', hup, rfl⟩; exact (ih₀ hvl hup).append_right _
      · rcases hvu with ⟨z₁', hup, rfl⟩; exact (ih₁ hvl hup).append_left _

private theorem stateValSymBs_move_perm_lift {Ω_l : State} {id_r : Ident} {v_r v_r' w : Val} {u : Unnamed}
    (hget : Ω_l id_r = some v_r) (hfresh : (Ω_l.set id_r v_r') (.unnamed u) = none)
    (hp : (valAllSymBs v_r' ++ valAllSymBs w).Perm (valAllSymBs v_r)) :
    (stateValSymBs ((Ω_l.set id_r v_r').set (.unnamed u) w)).Perm (stateValSymBs Ω_l) := by
  have h1 := stateEnvSymBs_insert (v := w) hfresh
  have h2 := stateEnvSymBs_insert_delete (env := Ω_l.env) (id := id_r) (w := v_r')
  have h3 := stateEnvSymBs_delete hget
  have henv : (stateEnvSymBs ((Ω_l.set id_r v_r').set (.unnamed u) w).env).Perm (stateEnvSymBs Ω_l.env) := by
    refine h1.trans ((h2.append_left _).trans ?_)
    rw [← List.append_assoc]
    exact ((List.perm_append_comm.append_right _).trans (hp.append_right _)).trans h3.symm
  exact henv.append_right _

private theorem val_containsSym_of_valContainsSymB_lift {σ : SymId} {v : Val}
    (h : valContainsSymB σ v = Bool.true) : v.containsSym σ = Bool.true := by
  induction v with
  | symB _ _ => simpa [valContainsSymB, Val.containsSym] using h
  | lit _ | rawPtr _ _ _ | bot _ | loanMut _ _ | borrowShr _ _ | borrowRes _ _ | sym _ _ | ignored _ =>
    simp [valContainsSymB] at h
  | left _ _ ih | right _ _ ih | borrowMut _ _ ih | loanShr _ _ ih => exact ih h
  | pair _ _ ih₀ ih₁ =>
    simp only [valContainsSymB, Bool.or_eq_true] at h
    simp only [Val.containsSym, Bool.or_eq_true]
    exact h.imp ih₀ ih₁

private theorem val_containsBorrowShrRes_of_findSharedLoan?_lift {z w : Val} {ℓ₀ ℓ : Loan}
    (hf : z.findSharedLoan? ℓ₀ = some w) (hc : w.containsBorrowShrRes ℓ = Bool.true) :
    z.containsBorrowShrRes ℓ = Bool.true := by
  induction z with
  | lit _ | rawPtr _ _ _ | bot _ | loanMut _ _ | borrowShr _ _ | borrowRes _ _ | sym _ _ | symB _ _ | ignored _ =>
    simp [Val.findSharedLoan?] at hf
  | left _ _ ih | right _ _ ih | borrowMut _ _ ih =>
    simp only [Val.findSharedLoan?] at hf; exact ih hf
  | pair z₀ z₁ ih₀ ih₁ =>
    simp only [Val.findSharedLoan?, HOrElse.hOrElse, OrElse.orElse] at hf
    cases h0 : z₀.findSharedLoan? ℓ₀ with
    | some w₀ => rw [h0] at hf; cases hf; simp [Val.containsBorrowShrRes, ih₀ h0]
    | none => rw [h0] at hf; simp [Val.containsBorrowShrRes, ih₁ hf]
  | loanShr ℓ' z ih =>
    simp only [Val.findSharedLoan?] at hf
    by_cases h' : ℓ' = ℓ₀
    · subst h'; simp at hf; subst hf; exact hc
    · simp [beq_false_of_ne h'] at hf; exact ih hf

private theorem evalVal_congr_sym_find_lift {Ω Ω' : State} {ρ ρ' : DataEnv}
    (hρ : ∀ σ, ρ'.lookup? (.sym σ) = ρ.lookup? (.sym σ))
    (hfind : ∀ ℓ, Ω'.findSharedLoanVal? ℓ = Ω.findSharedLoanVal? ℓ)
    {v : Val} {hv? : Option DataVal} (hev : EvalValData Ω ρ v hv?) :
    EvalValData Ω' ρ' v hv? := by
  induction hev with
  | lit l => exact .lit l
  | rawPtr bi off τ => exact .rawPtr bi off τ
  | sym σ τ => simpa [← hρ σ] using EvalValData.sym (Ω := Ω') (ρ := ρ') σ τ
  | symB σ τ => simpa [← hρ σ] using EvalValData.symB (Ω := Ω') (ρ := ρ') σ τ
  | pair _ _ ih₀ ih₁ => exact .pair ih₀ ih₁
  | left τ _ ih => exact .left τ ih
  | right τ _ ih => exact .right τ ih
  | borrowMut _ _ ih => exact .borrowMut _ ih
  | loanShr _ _ ih => exact .loanShr _ ih
  | borrowShr τ hfw _ ih => exact .borrowShr τ (by rw [hfind]; exact hfw) ih
  | borrowRes τ hfw _ ih => exact .borrowRes τ (by rw [hfind]; exact hfw) ih
  | bot τ => exact .bot τ
  | loanMut ℓ τ => exact .loanMut ℓ τ
  | ignored τ => exact .ignored τ

private theorem evalVal_congr_fresh_findSharedLoanVal?_lift
    {Ω Ω' : State} {ρ : DataEnv} {ℓ : Loan}
    (hfresh : Ω.FreshLoan ℓ) (hu : Ω.UniqueLoanShr)
    (hne_find : ∀ ℓ', ℓ' ≠ ℓ → Ω'.findSharedLoanVal? ℓ' = Ω.findSharedLoanVal? ℓ')
    {w : Val} {hv? : Option DataVal}
    (hc : w.containsBorrowShrRes ℓ = Bool.false) (hev : EvalValData Ω ρ w hv?) :
    EvalValData Ω' ρ w hv? := by
  induction hev with
  | lit l => exact .lit l
  | rawPtr bi off τ => exact .rawPtr bi off τ
  | sym σ τ => exact .sym σ τ
  | symB σ τ => exact .symB σ τ
  | bot τ => exact .bot τ
  | loanMut ℓ' τ => exact .loanMut ℓ' τ
  | ignored τ => exact .ignored τ
  | pair _ _ ih₀ ih₁ =>
    simp only [Val.containsBorrowShrRes, Bool.or_eq_false_iff] at hc
    exact .pair (ih₀ hc.1) (ih₁ hc.2)
  | left τ _ ih => exact .left τ (ih hc)
  | right τ _ ih => exact .right τ (ih hc)
  | borrowMut ℓ' _ ih => exact .borrowMut ℓ' (ih hc)
  | loanShr ℓ' _ ih => exact .loanShr ℓ' (ih hc)
  | @borrowShr ℓ' τ w_s _ hfind _ ih =>
    have hne : ℓ' ≠ ℓ := by rintro rfl; simp [Val.containsBorrowShrRes] at hc
    have hws_not : w_s.containsBorrowShrRes ℓ = Bool.false := by
      cases hcw : w_s.containsBorrowShrRes ℓ with
      | false => rfl
      | true =>
        exfalso
        rcases (State.findSharedLoanVal?_eq_some_iff (hu ℓ')).mp hfind with
          ⟨id, z, hid, hz⟩ | ⟨A, hA, z, hz_mem, hz⟩
        · exact hfresh (.inl ⟨id, z, hid, valContainsLoan_of_containsBorrowShrRes
            (by rw [valContainsBorrowShrRes_eq]; exact val_containsBorrowShrRes_of_findSharedLoan?_lift hz hcw)⟩)
        · exact hfresh (.inr ⟨A, hA, by
            simp only [RegionAbs.containsLoan, RegionAbs.containsValsLoan, Bool.or_eq_true, List.any_eq_true]
            exact .inl ⟨z, hz_mem, valContainsLoan_of_containsBorrowShrRes
              (by rw [valContainsBorrowShrRes_eq]; exact val_containsBorrowShrRes_of_findSharedLoan?_lift hz hcw)⟩⟩)
    exact .borrowShr τ ((hne_find ℓ' hne).trans hfind) (ih hws_not)
  | @borrowRes ℓ' τ w_s _ hfind _ ih =>
    have hne : ℓ' ≠ ℓ := by rintro rfl; simp [Val.containsBorrowShrRes] at hc
    have hws_not : w_s.containsBorrowShrRes ℓ = Bool.false := by
      cases hcw : w_s.containsBorrowShrRes ℓ with
      | false => rfl
      | true =>
        exfalso
        rcases (State.findSharedLoanVal?_eq_some_iff (hu ℓ')).mp hfind with
          ⟨id, z, hid, hz⟩ | ⟨A, hA, z, hz_mem, hz⟩
        · exact hfresh (.inl ⟨id, z, hid, valContainsLoan_of_containsBorrowShrRes
            (by rw [valContainsBorrowShrRes_eq]; exact val_containsBorrowShrRes_of_findSharedLoan?_lift hz hcw)⟩)
        · exact hfresh (.inr ⟨A, hA, by
            simp only [RegionAbs.containsLoan, RegionAbs.containsValsLoan, Bool.or_eq_true, List.any_eq_true]
            exact .inl ⟨z, hz_mem, valContainsLoan_of_containsBorrowShrRes
              (by rw [valContainsBorrowShrRes_eq]; exact val_containsBorrowShrRes_of_findSharedLoan?_lift hz hcw)⟩⟩)
    exact .borrowRes τ ((hne_find ℓ' hne).trans hfind) (ih hws_not)

theorem stateRel_reborrowMutBorrow_nested_sound {hlc : HasLC} {GF : BundledGFunctors}
    {Eff : LeanDev.ITree.Effect} [LLBC.Iris.LLBCGS hlc GF]
    [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] {γt : LLBC.ThreadId} {M : CoPset} {R : Type}
    {bMap : Var → Option PL.BlockId} {qTargets : FracMap}
    {L_ext : Loan → Option LLBC.Loan} {S_ext : ShrCtx} {ctx : NestedResCtx GF}
    {Ω_l Ω₁ : State} {ρ : SemEnv Eff} {h : Hole} {ℓ₀ ℓ₁ : Loan} {v : Val} {τ : Ty} {u : Unnamed}
    {f_v : SemEnv Eff → LeanDev.ITree.ITree (LeanDev.ITree.BaseE ⊕ₑ Eff) DataVal}
    {k_r : ContITree Eff R} {Φ_panic : IProp GF} {Φ : R → IProp GF}
    (hwf : NestedReorgBaseWF Ω_l ρ)
    (hlook : Ω_l.lookup h = some (.borrowMut ℓ₀ v)) (hfreshLoan : Ω_l.FreshLoan ℓ₁)
    (hupd : Ω_l.update h (.borrowMut ℓ₁ v) = some Ω₁) (hfreshAnon : Ω₁.get? (.unnamed u) = none)
    (he : HoleOrValITree Ω_l h v f_v) (hsize : v.sizeof = τ.sizeof)
    (huniq : h.UniqueAbsIn Ω_l) (hty : EqUpToRegions (stateValTy Ω_l v) τ)
    (hnotInAbs : h.insideAbs = Bool.false) (hnotInShr : h.insideSharedValue = Bool.false)
    {S_sym_ext : SymCtx} :
    ⊢@{IProp GF} OwnStateNestedBaseFrameAt (GF := GF) γt M bMap qTargets L_ext S_ext ctx Ω_l ρ S_sym_ext -∗
      LeanDev.ITree.Iris.wpMWith M Φ_panic
        (LeanDev.ITree.ITree.bind (f_v ρ) (fun dv => k_r (ρ.setVar (.anon u) dv))) Φ -∗
      LLBC.Iris.LUpd γt M iprop(
        ∃ ρ', ⌜NestedReorgBaseWF (Ω₁.set (.unnamed u) (.borrowMut ℓ₀ (.loanMut ℓ₁ τ))) ρ'⌝ ∗
          OwnStateNestedBaseFrameAt γt M bMap qTargets L_ext S_ext ctx
            (Ω₁.set (.unnamed u) (.borrowMut ℓ₀ (.loanMut ℓ₁ τ))) ρ' S_sym_ext ∗
          LeanDev.ITree.Iris.wpMWith M Φ_panic (k_r ρ') Φ) := by
  cases hr_eq : h.root with
  | abs a i =>
    have hin : h.insideAbs = Bool.true := by
      rw [← ofRoot_append_holeToValHole h, hr_eq, Hole.insideAbs_append]; rfl
    rw [hin] at hnotInAbs; cases hnotInAbs
  | id id_r =>
    have hlook' := hlook
    rw [State.lookup_eq_root_valLookup, hr_eq] at hlook'
    change Option.bind (Ω_l.get? id_r) (fun v_r => v_r.lookup (holeToValHole h)) = some (.borrowMut ℓ₀ v) at hlook'
    cases hg_eq : Ω_l.get? id_r with
    | none => rw [hg_eq] at hlook'; cases hlook'
    | some v_r =>
      rw [hg_eq] at hlook'
      change v_r.lookup (holeToValHole h) = some (.borrowMut ℓ₀ v) at hlook'
      have hlook_root : Ω_l.lookup (Hole.ofRoot h.root) = some v_r := by rw [hr_eq]; exact hg_eq
      obtain ⟨v_r', hvu, hupd₁⟩ := (State.update_eq_root_valUpdate_of_lookup hlook_root).mp hupd
      have hupd₁_eq : Ω₁ = Ω_l.set id_r v_r' := by
        rw [hr_eq] at hupd₁; change some (Ω_l.set id_r v_r') = some Ω₁ at hupd₁; cases hupd₁; rfl
      subst hupd₁_eq
      have hne_u : id_r ≠ .unnamed u := by rintro rfl; simp [State.set_apply] at hfreshAnon
      have hno_bor : valHasNoBorrowMutAndLoans v_r = Bool.false :=
        valHasNoBorrowMutAndLoans_lookup_false_lift hlook' rfl
      have hnb_r : v_r.isBot = Bool.false := by
        cases hvb : v_r.isBot with
        | false => rfl
        | true => cases v_r <;> simp_all [Val.isBot, valHasNoBorrowMutAndLoans]
      have hnot_ℓ₁_root : v_r.containsLoan ℓ₁ = Bool.false :=
        hfreshLoan.containsLoan_false_of_lookup hlook_root
      have hne01 : ℓ₀ ≠ ℓ₁ := fun he => by
        have hc := hfreshLoan.containsLoan_false_of_lookup hlook
        subst he; simp [Val.containsLoan] at hc
      have hvh_ns : (holeToValHole h).insideSharedValue = Bool.false := by
        simpa [holeToValHole_insideSharedValue] using hnotInShr
      iintro Hst Hwp
      ieval (unfold OwnStateNestedBaseFrameAt) at Hst
      icases Hst with ⟨%L, %S, %S_sym, %uMap, %fracsEnv, %loanFracsEnv, %fracsReq, %fracsOut, %f_pool, %ls_pool, %hpin, Hst⟩
      icases (OwnStateNested_fracs_none_lift (not_containsBorrowShrRes_of_freshLoan_lift hfreshLoan)) $$ Hst with
        ⟨Hst, ⟨%hfe_ℓ, %hfa_ℓ⟩⟩
      ieval (unfold OwnStateNested) at Hst
      icases Hst with ⟨%edges, ⟨⟨%hnd, %hsb_nd, %hsb_some, %hproj_some, %hls, %hcov, %hpool_res, %hshr_e, %hshr_a, %hqt,
          %hS, %hval, %hagree, %hL_ext, %hS_ext, %hchildTys, %hremAbs⟩, %hedges⟩, Henv, Habs, Hpool, Hsb⟩
      icases (BI.BigSepM.bigSepM_delete (M := StateF) hg_eq).1 $$ Henv with ⟨Hid_r, Hrest⟩
      icases ownIdEntry_elim_borrowMut_or_loan_lift hno_bor $$ Hid_r with
        ⟨%loc, %v_llbc, %hv_r, ⟨%hloc_some, %hρ_r⟩, Hpt, Hvf_r⟩
      icases OwnValLoanFrac.lookup_update_acc hlook' hvh_ns $$ Hvf_r with
        ⟨%u_llbc, %hu, %fb_u, %fb_ctx, %fl_u, %fl_ctx, ⟨%hvl_llbc, %hvl_hv, %hfb_id, %hfl_id, _⟩, Hvf_u, Hclose⟩
      icases ((BI.and_intro .rfl (reborrowMutBorrow_eval_eq_ret_lift hnotInAbs hr_eq hlook he (hρ_r hnb_r) hvl_hv)).trans
        BI.persistent_and_sep_mp) $$ Hvf_u with ⟨Hvf_u, %hf_ret⟩
      irevert Hwp; rw [hf_ret, LeanDev.ITree.bind_ret]; iintro Hwp'
      icases ownValLoanFrac_rmb_destruct_borrowMut_lift $$ Hvf_u with ⟨%w_u, %hu_eq, Hvf_v'⟩
      icases ((BI.and_intro .rfl OwnValLoanFrac.valMatchesLLBC).trans BI.persistent_and_sep_mp) $$ Hvf_v' with
        ⟨Hvf_v', %hm_v⟩
      subst hu_eq
      have hns_llbc : (toLLBCValHole (holeToValHole h)).insideSharedValue = Bool.false := by
        rw [toLLBCValHole_insideSharedValue, holeToValHole_insideSharedValue]; exact hnotInShr
      ihave Hrmb := (llbcThread_reborrowMutBorrow_lift (τ := τ) hvl_llbc hns_llbc) $$ Hpt
      imod Hrmb with ⟨%ℓ₁_pl, %u_anon, %v_llbc', ⟨%hne_ℓ, %hupd_llbc⟩, Hpt', Hanon⟩
      ihave Hvf_b := ownValLoanFrac_rmb_of_borrowMut_lift (L := L) (ℓ := ℓ₀) $$ Hvf_v'
      ihave Hres_b := Hclose $$ %L %S %ρ.vars %(.borrowMut ℓ₀ v) %(.borrowMut (L ℓ₀) w_u) %hu %fb_u %fl_u %v_r [] Hvf_b
      · ipureintro; exact ⟨Val.update_self_of_lookup hlook', fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩
      icases Hres_b with ⟨%v_llbc₀, %hv_r₀, ⟨%hupd_llbc₀, %hupd_hv₀⟩, Hvf_r0⟩
      rw [llbcVal_update_self_of_lookup hvl_llbc] at hupd_llbc₀; cases hupd_llbc₀
      rw [dataValUpdate?_self hv_r (holeToValHole h) hvl_hv] at hupd_hv₀; cases hupd_hv₀
      ihave Hvf_r0' : OwnValLoanFrac (GF := GF) γt L S ρ.vars (fracsEnv id_r) (loanFracsEnv id_r) v_r v_llbc hv_r S_sym $$ [Hvf_r0]
      · rw [hfb_id, hfl_id]; iexact Hvf_r0
      let L' : Loan → LLBC.Loan := fun ℓ' => if (ℓ' == ℓ₁) = Bool.true then ℓ₁_pl else L ℓ'
      let ρ' : SemEnv Eff := ρ.setVar (.anon u) hu
      have hne_key_u : identKey id_r ≠ .anon u := by
        cases id_r with
        | var _ => intro hc; cases hc
        | unnamed j => intro hc; cases hc; exact hne_u rfl
      ihave Hvf_r' := reborrowMutBorrow_update_ownVal_lift (ρ := ρ.vars) hlook' hvu hvh_ns hnot_ℓ₁_root hne01
        hvl_llbc hvl_hv hupd_llbc $$ Hvf_r0'
      have hcon_ρ' : ∀ σ, Val.containsSym σ v_r' = Bool.true →
          ρ.vars.lookup? (.sym σ) = ρ'.vars.lookup? (.sym σ) :=
        fun σ _ => by simp [ρ', SemEnv.setVar, DataEnv.lookup?_set]
      ihave Hvf_r'' := OwnValLoanFrac.congr_env hcon_ρ' $$ Hvf_r'
      let uMap' : Unnamed → Option LLBC.Unnamed := fun u' => if (u' == u) = Bool.true then some u_anon else uMap u'
      let fracs' : Ident → FracMap := fun id' => if (id' == .unnamed u) = Bool.true then FracMap.empty else fracsEnv id'
      let loanFracs' : Ident → FracMap := fun id' =>
        if (id' == .unnamed u) = Bool.true then FracMap.empty else loanFracsEnv id'
      let f_pool' : FracMap := fun ℓ' => if (ℓ' == ℓ₁) = Bool.true then none else f_pool ℓ'
      let Ω_r := (Ω_l.set id_r v_r').set (.unnamed u) (.borrowMut ℓ₀ (.loanMut ℓ₁ τ))
      have hL'_fresh : ∀ ℓ', Ω_l.containsLoan ℓ' → L' ℓ' = L ℓ' := fun ℓ' hc => by
        have hne : ℓ' ≠ ℓ₁ := fun he => hfreshLoan (he ▸ hc); simp [L', hne]
      have hL'0 : L' ℓ₀ = L ℓ₀ := by simp [L', hne01]
      have hL'1 : L' ℓ₁ = ℓ₁_pl := by simp [L']
      have huMap'_id_r : idRtLoc? uMap' bMap id_r = some loc := by
        cases id_r with
        | var _ => exact hloc_some
        | unnamed j =>
          have hju : j ≠ u := fun h => hne_u (congrArg Ident.unnamed h)
          simpa [idRtLoc?, uMap', hju] using hloc_some
      have hnb_r' : v_r'.isBot = Bool.false := val_isBot_eq_of_update hlook' hvu rfl ▸ hnb_r
      ihave Hid' : OwnIdEntry (GF := GF) γt L' S S_sym ρ'.vars uMap' bMap fracs' loanFracs' id_r v_r' $$ [Hpt' Hvf_r'']
      · iapply (ownIdEntry_mk_some_loc_lift huMap'_id_r
          (fun _ => by
            simp only [ρ', SemEnv.setVar, DataEnv.lookup?_set, hne_key_u, ↓reduceIte]
            exact hρ_r hnb_r)) $$ Hpt'
        · simp only [fracs', loanFracs', beq_false_of_ne hne_u, Bool.false_eq_true, ↓reduceIte]; iexact Hvf_r''
      ihave Hvf_u_new : OwnValLoanFrac (GF := GF) γt L' S ρ'.vars FracMap.empty FracMap.empty
          (.borrowMut ℓ₀ (.loanMut ℓ₁ τ)) (.borrowMut (L ℓ₀) (.loanMut ℓ₁_pl (toLLBCTy τ))) hu S_sym $$ []
      · rw [← hL'0]
        iapply (ownValLoanFrac_rmb_of_borrowMut_lift (L := L') (ℓ := ℓ₀))
        dsimp only [OwnValLoanFrac]; iexists toLLBCTy τ; ipureintro
        exact ⟨by rw [hL'1], sizeof_toLLBCTy τ, rfl, rfl⟩
      ihave Hw : OwnIdEntry (GF := GF) γt L' S S_sym ρ'.vars uMap' bMap fracs' loanFracs' (.unnamed u)
          (.borrowMut ℓ₀ (.loanMut ℓ₁ τ)) $$ [Hanon Hvf_u_new]
      · iapply (ownIdEntry_mk_some_loc_lift (uMap := uMap') (bMap := bMap) (fracs := fracs') (loanFracs := loanFracs')
          (id := .unnamed u) (loc := .anon u_anon) (hv := hu) (by simp [idRtLoc?, uMap'])
          (fun _ => by simp [identKey, ρ', SemEnv.setVar, DataEnv.lookup?_set])) $$ [Hanon]
        · unfold LLBC.Iris.pointsToAnon; iexact Hanon
        · simp only [fracs', loanFracs', beq_self_eq_true, ↓reduceIte]; iexact Hvf_u_new
      ihave Hpool' : shrTokBag (GF := GF) γt L' S f_pool' ls_pool $$ [Hpool]
      · iapply (shrTokBag_clear_single_congr_loanMap ℓ₁ hls hcov
          (fun ℓ' hne => by dsimp only [L']; simp [beq_false_of_ne hne])) $$ Hpool
      have hfind_st := fun ℓ' => state_reborrowMutBorrow_findSharedLoanVal?_lift (τ := τ)
        hwf.wf.allUniqueAbs hwf.uniqueLoanShr hnotInShr hlook hupd hfreshAnon ℓ'
      have hfold_eq : foldEnvFrac Ω_r.env fracs' = foldEnvFrac Ω_l.env fracsEnv := by
        have hfr_eq : fracs' = fun id' => if (id' == .unnamed u) = Bool.true then FracMap.empty
            else if (id' == id_r) = Bool.true then fracsEnv id_r else fracsEnv id' :=
          funext fun id' => by by_cases h1 : id' = .unnamed u <;> by_cases h2 : id' = id_r <;> simp [fracs', h1, h2]
        rw [hfr_eq]
        exact foldEnvFrac_move_lift fracsEnv FracMap.empty (fracsEnv id_r) hg_eq
          (FracMap.empty_add _).symm hfreshAnon
      have hfold_loan_eq : foldEnvFrac Ω_r.env loanFracs' = foldEnvFrac Ω_l.env loanFracsEnv := by
        have hfr_eq : loanFracs' = fun id' => if (id' == .unnamed u) = Bool.true then FracMap.empty
            else if (id' == id_r) = Bool.true then loanFracsEnv id_r else loanFracsEnv id' :=
          funext fun id' => by by_cases h1 : id' = .unnamed u <;> by_cases h2 : id' = id_r <;> simp [loanFracs', h1, h2]
        rw [hfr_eq]
        exact foldEnvFrac_move_lift loanFracsEnv FracMap.empty (loanFracsEnv id_r) hg_eq
          (FracMap.empty_add _).symm hfreshAnon
      have hcs_env := state_reborrowMutBorrow_containsLoanShr_env_lift (τ := τ) (u := u) hg_eq hlook' hvu
      have hclm_imp : ∀ ℓ', ℓ' ≠ ℓ₁ → Ω_r.containsLoanMut ℓ' → Ω_l.containsLoanMut ℓ' := by
        rintro ℓ' hne (⟨id', w', hg', hc'⟩ | ⟨B, hB, hcB⟩)
        · simp only [Ω_r, State.set_apply] at hg'; split at hg'
          · cases hg'; simp [Val.containsLoanMut, beq_false_of_ne hne] at hc'
          · split at hg'
            · cases hg'
              rcases containsLoanMut_of_val_update hvu hc' with hc_old | hc_w
              · exact .inl ⟨id_r, v_r, hg_eq, hc_old⟩
              · exact .inl ⟨id_r, v_r, hg_eq, mv_containsLoanMut_of_lookup_lift hlook' (by simpa [Val.containsLoanMut] using hc_w)⟩
            · exact .inl ⟨id', w', hg', hc'⟩
        · exact .inr ⟨B, hB, hcB⟩
      have hcl_mono : ∀ ℓ', ℓ' ≠ ℓ₁ → Ω_l.containsLoan ℓ' → Ω_r.containsLoan ℓ' := by
        intro ℓ' hne1 hc
        by_cases h0 : ℓ' = ℓ₀
        · subst h0; exact .inl ⟨.unnamed u, _, State.set_self _ _ _, by simp [Val.containsLoan]⟩
        · rcases hc with ⟨id₀, z₀, hg₀, hcz⟩ | ⟨B, hB, hcB⟩
          · by_cases hid : id₀ = id_r
            · subst hid; rw [hg_eq] at hg₀; cases hg₀
              refine .inl ⟨id₀, v_r', by rw [State.set_ne _ _ hne_u, State.set_self], ?_⟩
              rw [val_containsLoan_of_update_lift hlook' hvu
                (by simp [Val.containsLoan, beq_false_of_ne h0, beq_false_of_ne hne1])]
              exact hcz
            · have hnu : id₀ ≠ .unnamed u := by
                rintro rfl
                have hg1 : (Ω_l.set id_r v_r') (.unnamed u) = some z₀ := by
                  rw [State.set_ne _ _ (Ne.symm hne_u)]; exact hg₀
                rw [hfreshAnon] at hg1; cases hg1
              exact .inl ⟨id₀, z₀, by rw [State.set_ne _ _ hnu, State.set_ne _ _ hid]; exact hg₀, hcz⟩
          · exact .inr ⟨B, hB, hcB⟩
      have hq_ℓ : qTargets ℓ₁ = none := by
        cases hq : qTargets ℓ₁ with
        | none => rfl
        | some q => exact False.elim (not_containsBorrowShrRes_of_freshLoan_lift hfreshLoan (hqt ℓ₁ q hq).1)
      have h_sym_ρ' : ∀ σ, ρ'.vars.lookup? (.sym σ) = ρ.vars.lookup? (.sym σ) := by
        intro σ; simp [ρ', SemEnv.setVar, DataEnv.lookup?_set]
      have hsb_perm : (stateValSymBs Ω_r).Perm (stateValSymBs Ω_l) :=
        stateValSymBs_move_perm_lift hg_eq hfreshAnon (by
          simpa [valAllSymBs] using valAllSymBs_perm_of_update_lift hlook' hvu (.refl _))
      have h_abs_eq : Ω_r.abs = Ω_l.abs := rfl
      have hft_ne : ∀ ℓ', ℓ' ≠ ℓ₁ →
          f_pool'.add ((foldEnvFrac Ω_r.env fracs').add (foldAbsFrac Ω_r.abs fracsOut)) ℓ' =
          f_pool.add ((foldEnvFrac Ω_l.env fracsEnv).add (foldAbsFrac Ω_l.abs fracsOut)) ℓ' := fun ℓ' hne => by
        dsimp only [FracMap.add]; rw [hfold_eq, h_abs_eq]; simp [f_pool', hne]
      ihave Henv' : ([∗map] id ↦ v ∈ Ω_r.env, OwnIdEntry γt L' S S_sym ρ'.vars uMap' bMap fracs' loanFracs' id v)
          $$ [Hw Hid' Hrest]
      · rw [show Ω_r.env = Iris.Std.PartialMap.insert (M := StateF) (Ω_l.set id_r v_r').env
            (.unnamed u) (.borrowMut ℓ₀ (.loanMut ℓ₁ τ)) from rfl]
        iapply (BI.BigSepM.bigSepM_insert (M := StateF) hfreshAnon).2
        isplitl [Hw]; · iexact Hw
        dsimp only [State.set]
        iapply (BI.BigSepM.bigSepM_insert_delete (M := StateF)).2
        isplitl [Hid']; · iexact Hid'
        iapply (BI.BigSepM.bigSepM_mono fun {id' w'} hdel => ?_) $$ Hrest
        rw [Iris.Std.LawfulPartialMap.get?_delete (M := StateF)] at hdel; split at hdel
        · cases hdel
        · rename_i hne_id
          have hne_id' : id' ≠ id_r := Ne.symm hne_id
          have hnu' : id' ≠ .unnamed u := by
            rintro rfl; have hg1 : (Ω_l.set id_r v_r') (.unnamed u) = some w' := by
              rw [State.set_ne _ _ hne_id']; exact hdel
            rw [hfreshAnon] at hg1; cases hg1
          have hbw : w'.isBot = Bool.false → ρ'.vars.lookup? (identKey id') = ρ.vars.lookup? (identKey id') := by
            intro _
            have hne_k : identKey id' ≠ .anon u := by
              cases id' with
              | var _ => intro hc; cases hc
              | unnamed j => intro hc; cases hc; exact hnu' rfl
            simp [ρ', SemEnv.setVar, DataEnv.lookup?_set, hne_k]
          have h1 : OwnIdEntry (GF := GF) γt L S S_sym ρ.vars uMap bMap fracsEnv loanFracsEnv id' w' ⊢
              OwnIdEntry γt L' S S_sym ρ.vars uMap bMap fracsEnv loanFracsEnv id' w' :=
            OwnIdEntry.congr_loanMap fun ℓ' hc => hL'_fresh ℓ' (.inl ⟨id', w', hdel, hc⟩)
          have h2 : OwnIdEntry (GF := GF) γt L' S S_sym ρ.vars uMap bMap fracsEnv loanFracsEnv id' w' ⊢
              OwnIdEntry γt L' S S_sym ρ'.vars uMap bMap fracsEnv loanFracsEnv id' w' :=
            OwnIdEntry.congr_env hbw fun σ _ => (h_sym_ρ' σ).symm
          have h3 : OwnIdEntry (GF := GF) γt L' S S_sym ρ'.vars uMap bMap fracsEnv loanFracsEnv id' w' ⊢
              OwnIdEntry γt L' S S_sym ρ'.vars uMap' bMap fracsEnv loanFracsEnv id' w' :=
            OwnIdEntry.congr_uMap fun u' heq => by
              have hne_uu : u' ≠ u := by rintro rfl; exact hnu' heq
              simp [uMap', hne_uu]
          have h4 : OwnIdEntry (GF := GF) γt L' S S_sym ρ'.vars uMap' bMap fracsEnv loanFracsEnv id' w' ⊢
              OwnIdEntry γt L' S S_sym ρ'.vars uMap' bMap fracs' loanFracs' id' w' :=
            OwnIdEntry.congr_frac (by simp [fracs', hnu']) (by simp [loanFracs', hnu'])
          exact h1.trans (h2.trans (h3.trans h4))
      have hwf' := NestedReorgBaseWF.preserves_reborrowMutBorrow hwf hlook hfreshLoan hupd hfreshAnon he hsize huniq hty
        hnotInShr hnotInAbs h_sym_ρ'
      have hExt' : ExtSymCtxPin S_sym_ext S_sym Ω_r := extSymCtxPin_update_set_lift hpin hupd
        (fun σ _ hnv => Bool.eq_false_iff.mpr fun hc => hnv (EnvStateITree.containsValsSym_of_lookup hlook hc))
        (fun _ _ _ => rfl)
      ihave Hpacked := (OwnStateNested_env_repack_lift (GF := GF) (γt := γt) (M := M) (bMap := bMap)
        (qTargets := qTargets) (L_ext := L_ext) (S_ext := S_ext) (ctx := ctx)
        (L := L) (L' := L') (S := S) (S' := S) (S_sym := S_sym) (S_sym' := S_sym)
        (uMap' := uMap') (fracs' := fracs') (loanFracs' := loanFracs')
        (fracsReq := fracsReq) (fracsOut := fracsOut) (f_pool' := f_pool') (ls_pool' := ls_pool)
        (edges := edges) (Ω_l := Ω_l) (Ω_r := Ω_r) (ρ := ρ) (ρ' := ρ') (S_sym_ext := S_sym_ext)
        hwf' hExt' h_abs_eq hnd (hsb_perm.nodup_iff.mpr hsb_nd)
        (fun σ hm => hsb_some σ (hsb_perm.mem_iff.mp hm)) hproj_some hls
        (fun ℓ' hs => hcov ℓ' (by by_cases he : ℓ' = ℓ₁; subst he; simp [f_pool'] at hs; simpa [f_pool', he] using hs))
        (fun ℓ' hc' => by
          have hcl_old : Ω_l.containsLoanShr ℓ' := hc'.elim (fun hex => .inl (hcs_env ℓ' hex)) .inr
          have hne : ℓ' ≠ ℓ₁ := fun he => by
            subst he; rcases hcl_old with ⟨id', w', hg', hc0⟩ | ⟨B, hB, hc0⟩
            · exact hfreshLoan (.inl ⟨id', w', hg', Val.containsLoan_of_containsLoanShr hc0⟩)
            · exact hfreshLoan (.inr ⟨B, hB, RegionAbs.containsLoan_of_containsLoanShr hc0⟩)
          simpa [f_pool', hne] using hpool_res ℓ' hcl_old)
        (fun ℓ' hex => by
          have hne : ℓ' ≠ ℓ₁ := fun he => by
            subst he; obtain ⟨id', w', hg', hc'⟩ := hcs_env ℓ' hex
            exact hfreshLoan (.inl ⟨id', w', hg', Val.containsLoan_of_containsLoanShr hc'⟩)
          rw [hft_ne ℓ' hne, hfold_loan_eq]; exact hshr_e ℓ' (hcs_env ℓ' hex))
        (fun ℓ' B hB hc' => by
          have hne : ℓ' ≠ ℓ₁ := fun he => by
            subst he; exact hfreshLoan (.inr ⟨B, hB, RegionAbs.containsLoan_of_containsLoanShr hc'⟩)
          rw [hft_ne ℓ' hne]; exact hshr_a ℓ' B hB hc')
        (fun ℓ' q hq => by
          have hne : ℓ' ≠ ℓ₁ := fun he => by subst he; rw [hq_ℓ] at hq; cases hq
          rw [hft_ne ℓ' hne]; obtain ⟨hbor, hnoc, hft⟩ := hqt ℓ' q hq
          refine ⟨?_, fun hc => hnoc (hc.elim (fun hex => .inl (hcs_env ℓ' hex)) .inr), hft⟩
          rcases hbor with ⟨id₀, z₀, hg₀, hcz⟩ | ⟨B, hB, hcB⟩
          · by_cases hid : id₀ = id_r
            · subst hid; rw [hg_eq] at hg₀; cases hg₀
              exact .inl ⟨id₀, v_r', by rw [State.set_ne _ _ hne_u, State.set_self],
                val_containsBorrowShrRes_of_update_imp hlook' hvu id hcz⟩
            · have hnu : id₀ ≠ .unnamed u := by
                rintro rfl; have hg1 : (Ω_l.set id_r v_r') (.unnamed u) = some z₀ := by
                  rw [State.set_ne _ _ (Ne.symm hne_u)]; exact hg₀
                rw [hfreshAnon] at hg1; cases hg1
              exact .inl ⟨id₀, z₀, by rw [State.set_ne _ _ hnu, State.set_ne _ _ hid]; exact hg₀, hcz⟩
          · exact .inr ⟨B, hB, hcB⟩)
        (fun ℓ' hs => by
          by_cases h' : ℓ' = ℓ₁
          · subst h'; dsimp only [FracMap.add] at hs
            rw [hfold_eq, hfe_ℓ, h_abs_eq, hfa_ℓ] at hs; simp [f_pool', optQpAdd] at hs
          · rw [hft_ne ℓ' h'] at hs; exact hS ℓ' hs)
        (fun ℓ' v_s hfs => by
          rw [hfind_st ℓ'] at hfs
          obtain ⟨u_pl, hv_s, hs, hns, hm⟩ := hval ℓ' v_s hfs
          refine ⟨u_pl, hv_s, hs, hns, (hm.congr_loanMap fun ℓ_c hc_c => ?_).congr_env
            fun σ _ => (h_sym_ρ' σ).symm⟩
          exact (hL'_fresh ℓ_c (State.containsLoan_of_findSharedLoanVal? hfs hc_c)).symm)
        (fun ℓ' u_pl hv_s hq hs => by
          obtain ⟨w_s, hfw, hew⟩ := hagree ℓ' u_pl hv_s hq hs
          exact ⟨w_s, by rw [hfind_st ℓ']; exact hfw, evalVal_congr_sym_find_lift h_sym_ρ' hfind_st hew⟩)
        (fun ℓ' ℓ_pl hLe => by
          obtain ⟨hcl, hnshr, hnmut, hLeq⟩ := hL_ext ℓ' ℓ_pl hLe
          have hne1 : ℓ' ≠ ℓ₁ := fun he => hfreshLoan (he ▸ hcl)
          exact ⟨hcl_mono ℓ' hne1 hcl, fun hc => hnshr (hc.elim (fun hex => .inl (hcs_env ℓ' hex)) .inr),
            fun hc => hnmut (hclm_imp ℓ' hne1 hc), by rw [hL'_fresh ℓ' hcl]; exact hLeq⟩)
        hS_ext hchildTys hremAbs hedges (fun _ _ => rfl)
        (fun B hB ℓ' hc => hL'_fresh ℓ' (.inr ⟨B, hB, hc⟩)) (fun _ _ _ _ => rfl) (fun _ _ _ _ => rfl)
        (symRawShrBagOf_perm hsb_perm).mpr) $$ Henv' Habs Hpool' Hsb
      iapply LLBC.Iris.LUpd_intro
      icases Hpacked with ⟨_, Hpacked⟩
      iexists ρ'; isplitl []; · ipureintro; exact hwf'
      isplitl [Hpacked]; · iexact Hpacked
      iexact Hwp'

/-! ### `freshSharedLoan` -/

private theorem state_freshSharedLoan_findSharedLoanVal?_lift
    {Ω_l Ω_r : State} {h : Hole} {v : Val} {ℓ : Loan}
    (hall : Ω_l.AllUniqueAbs) (hu : Ω_l.UniqueLoanShr) (hu_r : Ω_r.UniqueLoanShr)
    (hnotShr : h.insideSharedValue = Bool.false) (hnotAbs : h.insideAbs = Bool.false)
    (hlook : Ω_l.lookup h = some v)
    (hupd : Ω_l.update h (.loanShr ℓ v) = some Ω_r) :
    Ω_r.findSharedLoanVal? ℓ = some v ∧
      ∀ ℓ', ℓ' ≠ ℓ → Ω_r.findSharedLoanVal? ℓ' = Ω_l.findSharedLoanVal? ℓ' := by
  refine ⟨?_, fun ℓ' hne => ?_⟩
  · have hlook_r := State.lookup_of_update hupd
    have huniq_r : h.UniqueAbsIn Ω_r := by
      unfold Hole.UniqueAbsIn; rw [hole_absId?_none_of_insideAbs_false_lift hnotAbs]; trivial
    exact State.findSharedLoanVal?_of_lookup (hu_r ℓ) hlook_r huniq_r (by simp [Val.findSharedLoan?])
  · exact update_preserves_findSharedLoanVal?_of_find_eq hall hu hnotShr hlook hupd
      (by simp [Val.countLoanShr, hne])
      (by simp [Val.findSharedLoan?, beq_false_of_ne hne.symm])

private theorem state_freshSharedLoan_containsLoanShr_env_lift
    {Ω_l : State} {id_r : Ident} {v_r v_r' v : Val} {vh : ValHole} {ℓ ℓ' : Loan}
    (hget : Ω_l.get? id_r = some v_r) (hvl : v_r.lookup vh = some v)
    (hvu : v_r.update vh (.loanShr ℓ v) = some v_r') (hne : ℓ' ≠ ℓ) :
    (∃ id' w', (Ω_l.set id_r v_r').get? id' = some w' ∧ w'.containsLoanShr ℓ' = Bool.true) →
      ∃ id' w', Ω_l.get? id' = some w' ∧ w'.containsLoanShr ℓ' = Bool.true := by
  rintro ⟨id', w', hg', hc'⟩
  simp only [State.set_apply] at hg'
  split at hg'
  · cases hg'
    have hcnt := val_countLoanShr_eq_of_update_eq_lift (ℓ' := ℓ') hvl hvu (by simp [Val.countLoanShr, hne])
    exact ⟨id_r, v_r, hget, Val.containsLoanShr_iff_countLoanShr_pos.mpr
      (hcnt ▸ Val.containsLoanShr_iff_countLoanShr_pos.mp hc')⟩
  · exact ⟨id', w', hg', hc'⟩

private theorem evalVal_of_canTakeImmBor_match_shr_lift {L : Loan → LLBC.Loan} {S : ShrCtx} {S_sym : SymCtx} {qTargets : FracMap}
    {Ω_l : State} {ρ : DataEnv} (hagree : ShrCtxLocalEvalAgree qTargets Ω_l ρ S) :
    ∀ {v : Val} {u_pl : LLBC.Val} {hu : DataVal},
      v.canTakeImmBor = Bool.true →
      (∀ ℓ', v.containsBorrowShrRes ℓ' = Bool.true → qTargets ℓ' = none) →
      ValMatchesLLBCShr L S ρ v u_pl hu S_sym → EvalValData Ω_l ρ v (some hu)
  | .lit l, _, _, _, _, hm => by rcases hm with ⟨_, rfl⟩; exact .lit l
  | .rawPtr bi off τ, _, _, _, _, hm => by rcases hm with ⟨_, rfl⟩; exact .rawPtr bi off τ
  | .sym σ τ, _, _, _, _, hm => by rw [← hm.1]; exact .sym σ τ
  | .symB σ τ, _, _, _, _, hm => by rcases hm with ⟨_, hm_eq, _⟩; rw [← hm_eq]; exact .symB σ τ
  | .left v₀ τ₁, _, _, hcan, hqv, hm => by
    rcases hm with ⟨_, _, _, _, _, rfl, hm₀⟩
    exact .left τ₁ (evalVal_of_canTakeImmBor_match_shr_lift (v := v₀) hagree hcan hqv hm₀)
  | .right v₁ τ₀, _, _, hcan, hqv, hm => by
    rcases hm with ⟨_, _, _, _, _, rfl, hm₁⟩
    exact .right τ₀ (evalVal_of_canTakeImmBor_match_shr_lift (v := v₁) hagree hcan hqv hm₁)
  | .pair v₀ v₁, _, _, hcan, hqv, hm => by
    simp only [Val.canTakeImmBor, Bool.and_eq_true] at hcan
    rcases hm with ⟨_, _, _, _, _, rfl, hm₀, hm₁⟩
    exact .pair (evalVal_of_canTakeImmBor_match_shr_lift hagree hcan.1
        (fun ℓ' hc => hqv ℓ' (by simp [Val.containsBorrowShrRes, hc])) hm₀)
      (evalVal_of_canTakeImmBor_match_shr_lift hagree hcan.2
        (fun ℓ' hc => hqv ℓ' (by simp [Val.containsBorrowShrRes, hc])) hm₁)
  | .borrowShr ℓ₀ τ₀, _, _, _, hqv, hm => by
    rcases hm with ⟨u_s, _, hs⟩
    obtain ⟨w_s, hfw, hew⟩ := hagree ℓ₀ u_s _ (hqv ℓ₀ (by simp [Val.containsBorrowShrRes])) hs
    exact .borrowShr τ₀ hfw hew
  | .borrowRes ℓ₀ τ₀, _, _, _, hqv, hm => by
    rcases hm with ⟨u_s, _, hs⟩
    obtain ⟨w_s, hfw, hew⟩ := hagree ℓ₀ u_s _ (hqv ℓ₀ (by simp [Val.containsBorrowShrRes])) hs
    exact .borrowRes τ₀ hfw hew
  | .borrowMut ℓ₀ v₀, _, _, hcan, hqv, hm => by
    rcases hm with ⟨_, _, hm₀⟩
    exact .borrowMut ℓ₀ (evalVal_of_canTakeImmBor_match_shr_lift (v := v₀) hagree hcan hqv hm₀)
  | .loanShr ℓ₀ v₀, _, _, hcan, hqv, hm =>
    .loanShr ℓ₀ (evalVal_of_canTakeImmBor_match_shr_lift (v := v₀) hagree hcan hqv hm.2)
  | .bot _, _, _, hcan, _, _ | .loanMut _ _, _, _, hcan, _, _ | .ignored _, _, _, hcan, _, _ => by
    simp [Val.canTakeImmBor] at hcan

private theorem containsBorrowShrRes_of_val_lookup_lift {v u : Val} {vh : ValHole} {ℓ : Loan}
    (hlook : v.lookup vh = some u) (hc : u.containsBorrowShrRes ℓ = Bool.true) :
    v.containsBorrowShrRes ℓ = Bool.true := by
  induction v generalizing vh with
  | lit _ | rawPtr _ _ _ | bot _ | loanMut _ _ | borrowShr _ _ | borrowRes _ _ | sym _ _ | symB _ _ | ignored _ =>
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, _, rfl⟩
    · cases hlook; exact hc
    · rw [Val.lookup_prepend] at hlook; cases δ₀ <;> cases hlook
  | left z _ ih | right z _ ih | borrowMut _ z ih | loanShr _ z ih =>
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, vh', rfl⟩
    · cases hlook; exact hc
    · rw [Val.lookup_prepend] at hlook
      cases δ₀ <;> simp only [Val.lookup] at hlook <;> try contradiction
      exact ih hlook
  | pair z₀ z₁ ih₀ ih₁ =>
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, vh', rfl⟩
    · cases hlook; exact hc
    · rw [Val.lookup_prepend] at hlook
      cases δ₀ <;> simp only [Val.lookup] at hlook <;> try contradiction
      · simp [Val.containsBorrowShrRes, ih₀ hlook]
      · simp [Val.containsBorrowShrRes, ih₁ hlook]

private theorem evalVal_of_canTakeImmBor_match_lift {L : Loan → LLBC.Loan} {S : ShrCtx} {S_sym : SymCtx} {qTargets : FracMap}
    {Ω_l : State} {ρ : DataEnv} (hagree : ShrCtxLocalEvalAgree qTargets Ω_l ρ S) :
    ∀ {v : Val} {u_pl : LLBC.Val} {hu : DataVal},
      v.canTakeImmBor = Bool.true →
      (∀ ℓ', v.containsBorrowShrRes ℓ' = Bool.true → qTargets ℓ' = none) →
      ValMatchesLLBCOwn L S ρ v u_pl hu S_sym → EvalValData Ω_l ρ v (some hu)
  | .lit l, _, _, _, _, hm => by rcases hm with ⟨_, rfl⟩; exact .lit l
  | .rawPtr bi off τ, _, _, _, _, hm => by rcases hm with ⟨_, rfl⟩; exact .rawPtr bi off τ
  | .sym σ τ, _, _, _, _, hm => by rw [← hm.1]; exact .sym σ τ
  | .symB σ τ, _, _, _, _, hm => by rcases hm with ⟨_, hm_eq, _⟩; rw [← hm_eq]; exact .symB σ τ
  | .left v₀ τ₁, _, _, hcan, hqv, hm => by
    rcases hm with ⟨_, _, _, _, _, rfl, hm₀⟩
    exact .left τ₁ (evalVal_of_canTakeImmBor_match_lift (v := v₀) hagree hcan hqv hm₀)
  | .right v₁ τ₀, _, _, hcan, hqv, hm => by
    rcases hm with ⟨_, _, _, _, _, rfl, hm₁⟩
    exact .right τ₀ (evalVal_of_canTakeImmBor_match_lift (v := v₁) hagree hcan hqv hm₁)
  | .pair v₀ v₁, _, _, hcan, hqv, hm => by
    simp only [Val.canTakeImmBor, Bool.and_eq_true] at hcan
    rcases hm with ⟨_, _, _, _, _, rfl, hm₀, hm₁⟩
    exact .pair (evalVal_of_canTakeImmBor_match_lift hagree hcan.1
        (fun ℓ' hc => hqv ℓ' (by simp [Val.containsBorrowShrRes, hc])) hm₀)
      (evalVal_of_canTakeImmBor_match_lift hagree hcan.2
        (fun ℓ' hc => hqv ℓ' (by simp [Val.containsBorrowShrRes, hc])) hm₁)
  | .borrowShr ℓ₀ τ₀, _, _, _, hqv, hm => by
    rcases hm with ⟨u_s, _, hs⟩
    obtain ⟨w_s, hfw, hew⟩ := hagree ℓ₀ u_s _ (hqv ℓ₀ (by simp [Val.containsBorrowShrRes])) hs
    exact .borrowShr τ₀ hfw hew
  | .borrowRes ℓ₀ τ₀, _, _, _, hqv, hm => by
    rcases hm with ⟨u_s, _, hs⟩
    obtain ⟨w_s, hfw, hew⟩ := hagree ℓ₀ u_s _ (hqv ℓ₀ (by simp [Val.containsBorrowShrRes])) hs
    exact .borrowRes τ₀ hfw hew
  | .borrowMut ℓ₀ v₀, _, _, hcan, hqv, hm => by
    rcases hm with ⟨_, _, hm₀⟩
    exact .borrowMut ℓ₀ (evalVal_of_canTakeImmBor_match_lift (v := v₀) hagree hcan hqv hm₀)
  | .loanShr ℓ₀ v₀, _, _, hcan, hqv, hm =>
    .loanShr ℓ₀ (evalVal_of_canTakeImmBor_match_shr_lift (v := v₀) hagree hcan hqv hm.2)
  | .bot _, _, _, hcan, _, _ | .loanMut _ _, _, _, hcan, _, _ | .ignored _, _, _, hcan, _, _ => by
    simp [Val.canTakeImmBor] at hcan

private theorem shrTokBag_deposit_fresh_single_lift {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] {γt : LLBC.ThreadId} {L L' : Loan → LLBC.Loan} {S S' : ShrCtx}
    {f_pool : FracMap} {ls_pool : List Loan} (ℓ : Loan) {ℓ_pl : LLBC.Loan} {a : PL.Addr}
    {u_pl : LLBC.Val} {hu : DataVal} {q : Qp}
    (hls : ls_pool.Nodup) (hcov : ∀ ℓ', (f_pool ℓ').isSome = Bool.true → ℓ' ∈ ls_pool)
    (hL_ℓ : L' ℓ = ℓ_pl) (hL_ne : ∀ ℓ', ℓ' ≠ ℓ → L' ℓ' = L ℓ')
    (hS_ℓ : S' ℓ = some (u_pl, hu)) (hS_ne : ∀ ℓ', ℓ' ≠ ℓ → S' ℓ' = S ℓ') :
    let f_pool' : FracMap := fun ℓ' => if (ℓ' == ℓ) = Bool.true then none else f_pool ℓ'
    shrTokBag (GF := GF) γt L S f_pool ls_pool -∗
      (ℓ_pl ↦shr[γt]{q} u_pl) -∗ (ℓ_pl ↦addr a) -∗
      shrTokBag γt L' S' ((FracMap.single ℓ (ShrFrac.const q)).add f_pool')
        (if ℓ ∈ ls_pool then ls_pool else ℓ :: ls_pool) := by
  intro f_pool'
  iintro Hpool Hshr Haddr
  ihave Hpool₁ := (shrTokBag_clear_single_congr_loanMap ℓ hls hcov hL_ne) $$ Hpool
  ihave Hpool₂ : shrTokBag (GF := GF) γt L' S' f_pool' ls_pool $$ [Hpool₁]
  · iapply (shrTokBag_congr_shrCtx fun ℓ' _ his => by
      have hne : ℓ' ≠ ℓ := by rintro rfl; simp at his
      exact (hS_ne ℓ' hne).symm) $$ Hpool₁
  ihave Hopt : optShrTok (GF := GF) γt L' S' ℓ (some (ShrFrac.const q)) $$ [Hshr Haddr]
  · dsimp only [optShrTok]; iexists a, u_pl, hu
    isplitl []; · ipureintro; exact hS_ℓ
    · rw [hL_ℓ]
      isplitl [Hshr]
      · iapply (shrLoanTokFrac_const_equiv γt ℓ_pl q u_pl).mpr; iexact Hshr
      · iexact Haddr
  have hcov' : ∀ ℓ', (f_pool' ℓ').isSome = Bool.true → ℓ' ∈ ls_pool := fun ℓ' his =>
    hcov ℓ' (by by_cases he : ℓ' = ℓ; subst he; simp [f_pool'] at his; simp [f_pool', he] at his; exact his)
  iapply (shrTokBag_deposit_single γt L' S' ℓ (ShrFrac.const q) hls hcov') $$ [Hopt Hpool₂]
  iframe Hopt Hpool₂

private theorem llbcThread_update_loanShr_payload_lift {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] {γt : LLBC.ThreadId} {E : CoPset}
    {loc : LLBC.Iris.RtLoc} {v_loc v_loc' u_own u_shr : LLBC.Val} {vh : LLBC.ValHole} {ℓ_pl : LLBC.Loan}
    (hlook : v_loc.lookup vh = some (.loanShr ℓ_pl u_own))
    (hupd : v_loc.update vh (.loanShr ℓ_pl u_shr) = some v_loc')
    (hnotShr : vh.insideSharedValue = Bool.false)
    (hrel : LLBC.ShareRel u_own u_shr) :
    ⊢@{IProp GF} (loc ↦llbc[γt] v_loc) -∗ LLBC.Iris.LUpd γt E (loc ↦llbc[γt] v_loc') := by
  have hwf_loc : v_loc.isLLBC = Bool.true → v_loc'.isLLBC = Bool.true := fun hll_loc =>
    have hll_own : u_own.isLLBC = Bool.true := by
      simpa [LLBC.Val.isLLBC] using LLBC.Val.lookup_isLLBC hll_loc hlook
    have hll_shr : u_shr.isLLBC = Bool.true := (shareRel_isLLBC_eq hrel).trans hll_own
    LLBC.Val.update_isLLBC hll_loc (by simpa [LLBC.Val.isLLBC] using hll_shr) hupd
  have Hstep :
      ⊢@{IProp GF} LLBC.Iris.locCells γt loc v_loc -∗ (emp : IProp GF) ==∗
        LLBC.Iris.locCells γt loc v_loc' ∗ emp := by
    have hsz_eq : v_loc'.sizeof = v_loc.sizeof :=
      LLBC.Val.update_sizeof_eq hlook hupd (by simpa [LLBC.Val.sizeof] using hrel.sizeof_eq)
    iintro Hc _
    ieval (unfold LLBC.Iris.locCells) at Hc
    icases Hc with ⟨Hsz, Hv_root⟩
    icases LLBC.Iris.ownValCellsOpt_lookup_acc vh hlook hnotShr $$ Hv_root with ⟨%a?, _, Hloan, Hclose_v⟩
    imodintro
    isplitl [Hsz Hloan Hclose_v]
    · unfold LLBC.Iris.locCells; rw [hsz_eq]; iframe Hsz
      iapply Hclose_v $$ %(.loanShr ℓ_pl u_shr) %v_loc' []
      · ipureintro; exact ⟨by simpa [LLBC.Val.sizeof] using hrel.sizeof_eq, hupd⟩
      · cases a? <;> (dsimp only [LLBC.Iris.ownValCellsOpt, LLBC.Iris.ownValCellsNoAddr, LLBC.Iris.ownValCells]; iexact Hloan)
    · itrivial
  unfold LLBC.Iris.LUpd
  iintro Hpt Hth
  imod (LLBC.Iris.llbcThread_update_loc_bupd (P := iprop(emp)) (Q := iprop(emp)) hwf_loc Hstep) $$
    Hth Hpt [] with ⟨Hth, Hpt', _⟩
  · itrivial
  imodintro; iframe Hth Hpt'

private theorem stateValSymBs_set_perm_lift {Ω_l : State} {id_r : Ident} {v_r v_r' : Val}
    (hget : Ω_l id_r = some v_r) (hp : (valAllSymBs v_r').Perm (valAllSymBs v_r)) :
    (stateValSymBs (Ω_l.set id_r v_r')).Perm (stateValSymBs Ω_l) :=
  ((stateEnvSymBs_insert_delete.trans (hp.append_right _)).trans (stateEnvSymBs_delete hget).symm).append_right _

private theorem valContainsSymB_of_valContainsOwnedSymB_lift {σ : SymId} :
    ∀ {v : Val}, valContainsOwnedSymB σ v = Bool.true → valContainsSymB σ v = Bool.true := by
  intro v; induction v with
  | symB _ _ => intro h; simpa [valContainsOwnedSymB, valContainsSymB] using h
  | pair a b iha ihb =>
    intro h; simp only [valContainsOwnedSymB, Bool.or_eq_true] at h
    simp only [valContainsSymB, Bool.or_eq_true]; exact h.imp iha ihb
  | left _ _ ih | right _ _ ih | borrowMut _ _ ih =>
    intro h; simpa [valContainsOwnedSymB, valContainsSymB] using ih h
  | _ => intro h; cases h

private theorem shareSymRel_shrOrig_eq_lift {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] {v : Val} {S_sym S_sym' : SymCtx}
    (hrel : ShareSymRel (LLBC.Iris.LLBCGS.adtEnv (hlc := hlc) (GF := GF)) v S_sym S_sym') :
    ∀ σ sr, S_sym σ = some sr → ∃ sr', S_sym' σ = some sr' ∧ sr'.shrOrig = sr.shrOrig := by
  intro σ sr hσ
  by_cases hc : valContainsOwnedSymB σ v = Bool.true
  · obtain ⟨_, u_shr, shr, h1, h2, _⟩ := hrel.1 σ hc
    rw [h1] at hσ; cases hσ; exact ⟨.shared u_shr shr, h2, rfl⟩
  · exact ⟨sr, (hrel.2 σ (Bool.eq_false_iff.mpr hc)).trans hσ, rfl⟩

private theorem shareSymRel_isSome_lift {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] {v : Val} {S_sym S_sym' : SymCtx}
    (hrel : ShareSymRel (LLBC.Iris.LLBCGS.adtEnv (hlc := hlc) (GF := GF)) v S_sym S_sym')
    {σ : SymId} (hs : (S_sym σ).isSome = Bool.true) :
    (S_sym' σ).isSome = Bool.true := by
  cases hσ : S_sym σ with
  | none => simp [hσ] at hs
  | some sr => obtain ⟨sr', hσ', _⟩ := shareSymRel_shrOrig_eq_lift hrel σ sr hσ; simp [hσ']

private theorem shrSpineOK_of_shareRel_lift :
    ∀ {τ : Ty} {v_own u_shr : LLBC.Val},
      LLBC.ShareRel v_own u_shr →
      ShrSpineOK τ v_own = Bool.true → ShrSpineOK τ u_shr = Bool.true
  | .bool, _, _, _, _ | .int, _, _, _, _ | .unit, _, _, _, _
  | .rawPtr _, _, _, _, _ | .unsafeCell _, _, _, _, _
  | .refMut _ _, _, _, _, _ | .adt _, _, _, _, _ => rfl
  | .ref _ _, _, _, _, hsp => by simp [ShrSpineOK] at hsp
  | .pair _ _, v_own, _, hrel, hsp => by
    cases v_own with
    | pair _ _ =>
      cases hrel with
      | pair h₀ h₁ =>
        simp only [ShrSpineOK, Bool.and_eq_true] at hsp ⊢
        exact ⟨shrSpineOK_of_shareRel_lift h₀ hsp.1, shrSpineOK_of_shareRel_lift h₁ hsp.2⟩
    | _ => simp [ShrSpineOK] at hsp
  | .sum τ₀ τ₁, v_own, _, hrel, hsp => by
    cases v_own with
    | left _ _ =>
      cases hrel with
      | left h => exact @shrSpineOK_of_shareRel_lift τ₀ _ _ h hsp
    | right _ _ =>
      cases hrel with
      | right h => exact @shrSpineOK_of_shareRel_lift τ₁ _ _ h hsp
    | _ => simp [ShrSpineOK] at hsp

private theorem shareSymRel_shrSpineOK_lift {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] {v : Val} {S_sym S_sym' : SymCtx}
    (hrel : ShareSymRel (LLBC.Iris.LLBCGS.adtEnv (hlc := hlc) (GF := GF)) v S_sym S_sym') :
    ∀ σ sr, S_sym σ = some sr →
      ∃ sr', S_sym' σ = some sr' ∧ (∀ τ, ShrSpineOK τ sr.lv = Bool.true → ShrSpineOK τ sr'.lv = Bool.true) := by
  intro σ sr hσ
  by_cases hc : valContainsOwnedSymB σ v = Bool.true
  · obtain ⟨v_own, u_shr, shr, h1, h2, hkm⟩ := hrel.1 σ hc
    rw [h1] at hσ; cases hσ
    exact ⟨.shared u_shr shr, h2, fun _ hsp => shrSpineOK_of_shareRel_lift hkm.to_shareRel hsp⟩
  · exact ⟨sr, (hrel.2 σ (Bool.eq_false_iff.mpr hc)).trans hσ, fun _ hsp => hsp⟩

private theorem shareSymRel_not_mem_eq_lift {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] {v : Val} {S_sym S_sym' : SymCtx}
    (hrel : ShareSymRel (LLBC.Iris.LLBCGS.adtEnv (hlc := hlc) (GF := GF)) v S_sym S_sym')
    {σ : SymId} (hnot : σ ∉ valAllSymBs v) : S_sym' σ = S_sym σ := by
  apply hrel.2 σ
  cases hc : valContainsOwnedSymB σ v
  · rfl
  · exact False.elim (hnot (mem_valAllSymBs_iff.mpr (valContainsSymB_of_valContainsOwnedSymB_lift hc)))

private theorem symRawShrBagOf_of_shareSymRel_lift {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] {γt : LLBC.ThreadId} {v : Val}
    {S_sym S_sym' : SymCtx}
    (hrel : ShareSymRel (LLBC.Iris.LLBCGS.adtEnv (hlc := hlc) (GF := GF)) v S_sym S_sym') :
    ∀ (xs : List SymId),
      symRawShrBagOf (GF := GF) γt S_sym xs ⊢ symRawShrBagOf γt S_sym' xs
  | [] => .rfl
  | σ :: xs => by
    dsimp only [symRawShrBagOf]
    refine BI.sep_mono ?_ (symRawShrBagOf_of_shareSymRel_lift hrel xs)
    cases hσ : S_sym σ with
    | none => exact BI.false_elim
    | some sr =>
      obtain ⟨sr', hσ', heq⟩ := shareSymRel_shrOrig_eq_lift hrel σ sr hσ
      rw [hσ']; dsimp only; rw [heq]

private theorem valContainsSymB_of_findSharedLoan?_lift {v w : Val} {ℓ : Loan} {σ : SymId}
    (hf : v.findSharedLoan? ℓ = some w) (hm : σ ∈ valAllSymBs w) : σ ∈ valAllSymBs v := by
  induction v with
  | lit _ | rawPtr _ _ _ | bot _ | loanMut _ _ | borrowShr _ _ | borrowRes _ _ | sym _ _ | symB _ _ | ignored _ =>
    simp [Val.findSharedLoan?] at hf
  | left _ _ ih | right _ _ ih | borrowMut _ _ ih =>
    simpa [valAllSymBs] using ih (by simpa [Val.findSharedLoan?] using hf)
  | loanShr _ _ ih =>
    simp only [Val.findSharedLoan?] at hf
    split at hf
    · cases hf; simpa [valAllSymBs] using hm
    · simpa [valAllSymBs] using ih hf
  | pair a b iha ihb =>
    simp only [Val.findSharedLoan?, HOrElse.hOrElse, OrElse.orElse] at hf
    cases hfa : a.findSharedLoan? ℓ with
    | some _ => rw [hfa] at hf; cases hf; simp [valAllSymBs, iha hfa]
    | none => rw [hfa] at hf; simp [valAllSymBs, ihb hf]

private theorem valContainsOwnedSymB_false_of_findSharedLoan?_lift {v w : Val} {ℓ' : Loan} {σ : SymId}
    (hlin : valSymBLinear v = Bool.true) (hf : v.findSharedLoan? ℓ' = some w)
    (hm : σ ∈ valAllSymBs w) : valContainsOwnedSymB σ v = Bool.false := by
  induction v with
  | lit _ | rawPtr _ _ _ | bot _ | loanMut _ _ | borrowShr _ _ | borrowRes _ _ | sym _ _ | symB _ _ | ignored _ =>
    simp [Val.findSharedLoan?] at hf
  | loanShr _ _ => rfl
  | left _ _ ih | right _ _ ih | borrowMut _ _ ih =>
    exact ih hlin (by simpa [Val.findSharedLoan?] using hf)
  | pair a b iha ihb =>
    have hnd := List.nodup_append.mp (of_decide_eq_true hlin)
    have hlin_a : valSymBLinear a = Bool.true := decide_eq_true hnd.1
    have hlin_b : valSymBLinear b = Bool.true := decide_eq_true hnd.2.1
    simp only [Val.findSharedLoan?, HOrElse.hOrElse, OrElse.orElse] at hf
    cases hfa : a.findSharedLoan? ℓ' with
    | some _ =>
      rw [hfa] at hf; cases hf
      have hnb : valContainsOwnedSymB σ b = Bool.false := Bool.eq_false_iff.mpr fun ho =>
        hnd.2.2 _ (valContainsSymB_of_findSharedLoan?_lift hfa hm)
          _ (mem_valAllSymBs_iff.mpr (valContainsSymB_of_valContainsOwnedSymB_lift ho)) rfl
      simp [valContainsOwnedSymB, iha hlin_a hfa, hnb]
    | none =>
      rw [hfa] at hf
      have hna : valContainsOwnedSymB σ a = Bool.false := Bool.eq_false_iff.mpr fun ho =>
        hnd.2.2 _ (mem_valAllSymBs_iff.mpr (valContainsSymB_of_valContainsOwnedSymB_lift ho))
          _ (valContainsSymB_of_findSharedLoan?_lift hf hm) rfl
      simp [valContainsOwnedSymB, hna, ihb hlin_b hf]

private theorem valContainsOwnedSymB_false_of_lookup_findSharedLoan?_lift
    {v_r v w : Val} {vh : ValHole} {ℓ' : Loan} {σ : SymId}
    (hlin : valSymBLinear v_r = Bool.true)
    (hlook : v_r.lookup vh = some v) (hns : vh.insideSharedValue = Bool.false)
    (hf : v_r.findSharedLoan? ℓ' = some w)
    (hm : σ ∈ valAllSymBs w) : valContainsOwnedSymB σ v = Bool.false := by
  induction v_r generalizing vh with
  | lit _ | rawPtr _ _ _ | bot _ | loanMut _ _ | borrowShr _ _ | borrowRes _ _ | sym _ _ | symB _ _ | ignored _ =>
    simp [Val.findSharedLoan?] at hf
  | loanShr ℓ₀ a =>
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, vh', rfl⟩
    · cases hlook; rfl
    · rw [insideSharedValue_prepend_lift] at hns
      rw [Val.lookup_prepend] at hlook
      cases δ₀ <;> simp only [Val.lookup, ValStep.isShared, Bool.true_or, Bool.false_or] at hlook hns
      all_goals try contradiction
      all_goals cases hlook
  | left a _ ih | right a _ ih | borrowMut _ a ih =>
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, vh', rfl⟩
    · cases hlook; exact valContainsOwnedSymB_false_of_findSharedLoan?_lift hlin hf hm
    · rw [insideSharedValue_prepend_lift] at hns
      rw [Val.lookup_prepend] at hlook
      cases δ₀ <;> simp only [Val.lookup, ValStep.isShared, Bool.false_or] at hlook hns <;> try contradiction
      all_goals exact ih hlin hlook hns (by simpa [Val.findSharedLoan?] using hf)
  | pair a b iha ihb =>
    have hnd := List.nodup_append.mp (of_decide_eq_true hlin)
    have hlin_a : valSymBLinear a = Bool.true := decide_eq_true hnd.1
    have hlin_b : valSymBLinear b = Bool.true := decide_eq_true hnd.2.1
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, vh', rfl⟩
    · cases hlook; exact valContainsOwnedSymB_false_of_findSharedLoan?_lift hlin hf hm
    · rw [insideSharedValue_prepend_lift] at hns
      rw [Val.lookup_prepend] at hlook
      cases δ₀ <;> simp only [Val.lookup, ValStep.isShared, Bool.false_or] at hlook hns <;> try contradiction
      · simp only [Val.findSharedLoan?, HOrElse.hOrElse, OrElse.orElse] at hf
        cases hfa : a.findSharedLoan? ℓ' with
        | some _ => rw [hfa] at hf; cases hf; exact iha hlin_a hlook hns hfa
        | none =>
          rw [hfa] at hf
          exact Bool.eq_false_iff.mpr fun ho =>
            hnd.2.2 _ (mem_valAllSymBs_iff.mpr (valContainsSymB_of_val_lookup hlook
              (valContainsSymB_of_valContainsOwnedSymB_lift ho)))
              _ (valContainsSymB_of_findSharedLoan?_lift hf hm) rfl
      · simp only [Val.findSharedLoan?, HOrElse.hOrElse, OrElse.orElse] at hf
        cases hfa : a.findSharedLoan? ℓ' with
        | some _ =>
          rw [hfa] at hf; cases hf
          exact Bool.eq_false_iff.mpr fun ho =>
            hnd.2.2 _ (valContainsSymB_of_findSharedLoan?_lift hfa hm)
              _ (mem_valAllSymBs_iff.mpr (valContainsSymB_of_val_lookup hlook
                (valContainsSymB_of_valContainsOwnedSymB_lift ho))) rfl
        | none => rw [hfa] at hf; exact ihb hlin_b hlook hns hf

theorem stateRel_freshSharedLoan_nested_sound {hlc : HasLC} {GF : BundledGFunctors}
    {Eff : LeanDev.ITree.Effect} [LLBC.Iris.LLBCGS hlc GF]
    [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] {γt : LLBC.ThreadId} {M : CoPset}
    {bMap : Var → Option PL.BlockId} {qTargets : FracMap}
    {L_ext : Loan → Option LLBC.Loan} {S_ext : ShrCtx} {ctx : NestedResCtx GF}
    {Ω_l Ω_r : State} {ρ : SemEnv Eff} {h : Hole} {v : Val} {ℓ : Loan}
    (hwf : NestedReorgBaseWF Ω_l ρ)
    (hlook : Ω_l.lookup h = some v) (hfreshLoan : Ω_l.FreshLoan ℓ)
    (hupd : Ω_l.update h (.loanShr ℓ v) = some Ω_r)
    (hnotLoanShr : ∀ ℓ₀ w, v ≠ .loanShr ℓ₀ w)
    (huniq : h.UniqueAbsIn Ω_l) (hnotStepShr : ∀ h', h ≠ .step h' .loanShr)
    (hcan : v.canTakeImmBor = Bool.true)
    (hnotInAbs : h.insideAbs = Bool.false) (hnotInShr : h.insideSharedValue = Bool.false)
    (haddr : holeHasLLBCAddr h = Bool.true) {S_sym_ext : SymCtx} :
    ⊢@{IProp GF}
      OwnStateNestedBaseFrameAt (GF := GF) γt M bMap qTargets L_ext S_ext ctx Ω_l ρ S_sym_ext -∗
      LLBC.Iris.LUpd γt M
        iprop(⌜NestedReorgBaseWF Ω_r ρ⌝ ∗
          OwnStateNestedBaseFrameAt γt M bMap qTargets L_ext S_ext ctx Ω_r ρ S_sym_ext) := by
  cases hr_eq : h.root with
  | abs _ _ =>
    have hin : h.insideAbs = Bool.true := by
      rw [← ofRoot_append_holeToValHole h, hr_eq, Hole.insideAbs_append]; rfl
    rw [hin] at hnotInAbs; cases hnotInAbs
  | id id_r =>
    have hlook' := hlook
    rw [State.lookup_eq_root_valLookup, hr_eq] at hlook'
    change Option.bind (Ω_l.get? id_r) (fun v_r => v_r.lookup (holeToValHole h)) = some v at hlook'
    cases hg_eq : Ω_l.get? id_r with
    | none => rw [hg_eq] at hlook'; cases hlook'
    | some v_r =>
      rw [hg_eq] at hlook'
      change v_r.lookup (holeToValHole h) = some v at hlook'
      have hlook_root : Ω_l.lookup (Hole.ofRoot h.root) = some v_r := by rw [hr_eq]; exact hg_eq
      obtain ⟨v_r', hvu, hupd₁⟩ := (State.update_eq_root_valUpdate_of_lookup hlook_root).mp hupd
      have hupd_eq : Ω_r = Ω_l.set id_r v_r' := by
        rw [hr_eq] at hupd₁; change some (Ω_l.set id_r v_r') = some Ω_r at hupd₁; cases hupd₁; rfl
      have hwf' := NestedReorgBaseWF.preserves_freshSharedLoan hwf hlook hfreshLoan hupd hnotLoanShr huniq hnotStepShr
        hcan hnotInShr hnotInAbs haddr
      have hnot_ℓ_root : v_r.containsLoan ℓ = Bool.false := hfreshLoan.containsLoan_false_of_lookup hlook_root
      have hnot_ℓ_v : v.containsLoan ℓ = Bool.false := hfreshLoan.containsLoan_false_of_lookup hlook
      have hnot_br_v : v.containsBorrowShrRes ℓ = Bool.false := by
        cases hcb : v.containsBorrowShrRes ℓ with
        | false => rfl
        | true => exact False.elim (by
            have := valContainsLoan_of_containsBorrowShrRes (by rw [valContainsBorrowShrRes_eq]; exact hcb)
            rw [hnot_ℓ_v] at this; cases this)
      have hvh_ns : (holeToValHole h).insideSharedValue = Bool.false := by
        simpa [holeToValHole_insideSharedValue] using hnotInShr
      have hno_br_st : ¬ Ω_l.containsBorrowShrRes ℓ := not_containsBorrowShrRes_of_freshLoan_lift hfreshLoan
      have hno_ls_env : ¬ ∃ id w, Ω_l id = some w ∧ w.containsLoanShr ℓ = Bool.true :=
        fun ⟨id, w, hg, hc⟩ => hfreshLoan (.inl ⟨id, w, hg, Val.containsLoan_of_containsLoanShr hc⟩)
      iintro Hst
      ieval (unfold OwnStateNestedBaseFrameAt) at Hst
      icases Hst with
        ⟨%L, %S, %S_sym, %uMap, %fracsEnv, %loanFracsEnv, %fracsReq, %fracsOut, %f_pool, %ls_pool, %hpin, Hst⟩
      icases (OwnStateNested_fracs_none_lift hno_br_st) $$ Hst with ⟨Hst, ⟨%hfe_ℓ, %hfa_ℓ⟩⟩
      icases (OwnStateNested_loanFracs_none_lift hno_ls_env) $$ Hst with ⟨Hst, %hfl_ℓ⟩
      ieval (unfold OwnStateNested) at Hst
      icases Hst with ⟨%edges, ⟨⟨%hnd, %hsb_nd, %hsb_some, %hproj_some, %hls, %hcov, %hpool_res, %hshr_e, %hshr_a, %hqt,
          %hS, %hval, %hagree, %hL_ext, %hS_ext, %hchildTys, %hremAbs⟩, %hedges⟩, Henv, Habs, Hpool, Hsb⟩
      icases (BI.BigSepM.bigSepM_delete (M := StateF) hg_eq).1 $$ Henv with ⟨Hid_r, Hrest⟩
      icases (OwnIdEntry_equiv id_r v_r).mp $$ Hid_r with ⟨%v_llbc, %hv_r, ⟨%hvar_ok, %hno_r, %hρ_r⟩, Hopt, Hvf_r⟩
      obtain ⟨loc, hloc_is, hha_llbc⟩ := holeHasLLBCAddr_spec_lift haddr hr_eq hlook'
        (by cases id_r <;> simp [hvar_ok]) hno_r
      have hq_v : ∀ ℓ', v.containsBorrowShrRes ℓ' = Bool.true → qTargets ℓ' = none := fun ℓ' hcb => by
        cases hq_eq : qTargets ℓ' with
        | none => rfl
        | some q =>
          exact absurd (hwf.envBorrowsHaveLoan id_r v_r ℓ' hg_eq (containsBorrowShrRes_of_val_lookup_lift hlook' hcb))
            (hqt ℓ' q hq_eq).2.1
      icases OwnValLoanFrac.lookup_update_acc hlook' hvh_ns $$ Hvf_r with
        ⟨%u_llbc, %hu, %fb_u, %fb_ctx, %fl_u, %fl_ctx, ⟨%hvl_llbc, %hvl_hv, %hfb, %hfl, _⟩, Hvf_u, Hclose⟩
      icases ((BI.and_intro .rfl OwnValLoanFrac.valMatchesLLBC).trans BI.persistent_and_sep_mp) $$ Hvf_u with
        ⟨Hvf_u, %hm_v⟩
      have hev_v : EvalValData Ω_l ρ.vars v (some hu) := evalVal_of_canTakeImmBor_match_lift hagree hcan hq_v hm_v
      ihave Hres_b := Hclose $$ %L %S %ρ.vars %v %u_llbc %hu %fb_u %fl_u %v_r [] Hvf_u
      · ipureintro; exact ⟨Val.update_self_of_lookup hlook', fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩
      icases Hres_b with ⟨%v_llbc₀, %hv_r₀, ⟨%hupd_llbc₀, %hupd_hv₀⟩, Hvf_r0⟩
      rw [llbcVal_update_self_of_lookup hvl_llbc] at hupd_llbc₀; cases hupd_llbc₀
      rw [dataValUpdate?_self hv_r (holeToValHole h) hvl_hv] at hupd_hv₀; cases hupd_hv₀
      rw [← hfb, ← hfl]
      have Hpt_eq : optPointsToLoc (GF := GF) γt (idRtLoc? uMap bMap id_r) v_llbc = (loc ↦llbc[γt] v_llbc) := by
        rw [hloc_is]; rfl
      ihave Hpt : loc ↦llbc[γt] v_llbc $$ [Hopt]
      · rw [← Hpt_eq]; iexact Hopt
      have hlin_vr : valSymBLinear v_r = Bool.true := by
        dsimp only [valSymBLinear]; apply decide_eq_true
        dsimp only [stateValSymBs] at hsb_nd
        have hdel := (List.Perm.append_right _ (stateEnvSymBs_delete hg_eq)).nodup_iff.mp hsb_nd
        exact (List.nodup_append.mp (List.nodup_append.mp hdel).1).1
      have hns_llbc : (toLLBCValHole (holeToValHole h)).insideSharedValue = Bool.false := by
        rw [toLLBCValHole_insideSharedValue, holeToValHole_insideSharedValue]; exact hnotInShr
      ihave Hpin := (llbcThread_pin_holeAddr_LUpd_lift hvl_llbc hha_llbc hns_llbc) $$ Hpt
      imod Hpin with ⟨Hpt, %a, #Hha⟩
      ihave Hcr := (reorg_create_shr_loan_keyed hvl_llbc hns_llbc) $$ Hha Hpt
      imod Hcr with ⟨%ℓ_pl, %u_shr, %v_llbc_own, ⟨%hk, %hupd_own⟩, Hpt_own, #Haddr_tok, Hshr_tok⟩
      have hrel := hk.to_shareRel
      obtain ⟨v_llbc', hupd_llbc, _⟩ :=
        LLBC.Val.update_lookup_self v_llbc (toLLBCValHole (holeToValHole h)) hvl_llbc (.loanShr ℓ_pl u_shr)
      have hvl_own := LLBC.Val.lookup_of_update hupd_own
      have hupd_mid : v_llbc_own.update (toLLBCValHole (holeToValHole h)) (.loanShr ℓ_pl u_shr) = some v_llbc' := by
        rw [LLBC.Val.update_idem hupd_own]; exact hupd_llbc
      ihave Hupd_pay := (llbcThread_update_loanShr_payload_lift hvl_own hupd_mid hns_llbc hrel) $$ Hpt_own
      imod Hupd_pay with Hpt'
      icases (OwnValLoanFrac.create_top_loanShr_at_hole_sym (ℓ_new := ℓ) hlin_vr hlook' hvu hvh_ns hvl_llbc hupd_llbc
          hnot_ℓ_root hk) $$ Haddr_tok Hshr_tok Hvf_r0 with ⟨%δ, %hu', %S_sym', ⟨%hhl', %hrel_sym⟩, Hcarved, Hvf_r'⟩
      rw [hvl_hv] at hhl'; cases hhl'
      let L' : Loan → LLBC.Loan := fun ℓ' => if ℓ' == ℓ then ℓ_pl else L ℓ'
      let S' : ShrCtx := S.put ℓ (some (u_shr.stripShrLoans, hu))
      let f_pool' : FracMap := fun ℓ' => if (ℓ' == ℓ) = Bool.true then none else f_pool ℓ'
      let f_pool'' : FracMap := (FracMap.single ℓ (ShrFrac.const δ)).add f_pool'
      let ls_pool' : List Loan := if ℓ ∈ ls_pool then ls_pool else ℓ :: ls_pool
      let loanFracsEnv' : Ident → FracMap := fun id' =>
        if id' == id_r then FracMap.add (FracMap.single ℓ (ShrFrac.const δ)) (loanFracsEnv id_r) else loanFracsEnv id'
      have hL_ℓ : L' ℓ = ℓ_pl := by simp [L']
      have hL_ne : ∀ ℓ', ℓ' ≠ ℓ → L' ℓ' = L ℓ' := fun ℓ' hne => by simp [L', hne]
      have hS_ℓ : S' ℓ = some (u_shr.stripShrLoans, hu) := ShrCtx.put_self S ℓ _
      have hS_ne : ∀ ℓ', ℓ' ≠ ℓ → S' ℓ' = S ℓ' := fun ℓ' hne => ShrCtx.put_ne S _ hne
      ihave Hpool' := (shrTokBag_deposit_fresh_single_lift (a := a) ℓ hls hcov hL_ℓ hL_ne hS_ℓ hS_ne) $$
        Hpool Hcarved Haddr_tok
      have hL'_fresh : ∀ ℓ', Ω_l.containsLoan ℓ' → L' ℓ' = L ℓ' := fun ℓ' hc =>
        hL_ne ℓ' (fun he => hfreshLoan (he ▸ hc))
      have hS'_fresh : ∀ ℓ', Ω_l.containsLoan ℓ' → S' ℓ' = S ℓ' := fun ℓ' hc =>
        hS_ne ℓ' (fun he => hfreshLoan (he ▸ hc))
      ihave Hvf_r'' : OwnValLoanFrac (GF := GF) γt L' S' ρ.vars (fracsEnv id_r) (loanFracsEnv' id_r) v_r' v_llbc' hv_r S_sym'
        $$ [Hvf_r']
      · simp only [loanFracsEnv', beq_self_eq_true, ↓reduceIte]; iexact Hvf_r'
      icases ((BI.and_intro .rfl OwnValLoanFrac.valMatchesLLBC).trans BI.persistent_and_sep_mp) $$ Hvf_r'' with
        ⟨Hvf_r'', %hm_r'⟩
      ihave Hid' : OwnIdEntry (GF := GF) γt L' S' S_sym' ρ.vars uMap bMap fracsEnv loanFracsEnv' id_r v_r' $$ [Hpt' Hvf_r'']
      · iapply (ownIdEntry_mk_some_loc_lift hloc_is
          (fun hnb => hρ_r (val_isBot_eq_of_update hlook' hvu
            (by cases hv_e : v <;> simp_all [Val.canTakeImmBor, Val.isBot]) ▸ hnb))) $$ Hpt' Hvf_r''
      have hq_ℓ : qTargets ℓ = none := by
        cases hq : qTargets ℓ with
        | none => rfl
        | some q => exact False.elim (hno_br_st (hqt ℓ q hq).1)
      have hfind_st := state_freshSharedLoan_findSharedLoanVal?_lift hwf.wf.allUniqueAbs hwf.uniqueLoanShr
        hwf'.uniqueLoanShr hnotInShr hnotInAbs hlook hupd
      have hfold_eq : foldEnvFrac Ω_r.env fracsEnv = foldEnvFrac Ω_l.env fracsEnv := by
        rw [hupd_eq]; dsimp only [State.set]
        have hfe := foldEnvFrac_set_of_some fracsEnv (fracsEnv id_r) hg_eq (w := v_r')
        rw [show (fun id' => if (id' == id_r) = Bool.true then fracsEnv id_r else fracsEnv id') = fracsEnv from
          funext fun id' => by by_cases he : id' = id_r <;> simp [he]] at hfe
        exact hfe.trans (foldEnvFrac_delete fracsEnv hg_eq).symm
      have hfl_eq : foldEnvFrac Ω_r.env loanFracsEnv' =
          FracMap.add (FracMap.single ℓ (ShrFrac.const δ)) (foldEnvFrac Ω_l.env loanFracsEnv) := by
        rw [hupd_eq]; dsimp only [State.set]
        have hfe := foldEnvFrac_set_of_some loanFracsEnv
          (FracMap.add (FracMap.single ℓ (ShrFrac.const δ)) (loanFracsEnv id_r)) hg_eq (w := v_r')
        simp only [loanFracsEnv']
        rw [hfe, foldEnvFrac_delete loanFracsEnv hg_eq, FracMap.add_assoc]
      have h_abs_eq : Ω_r.abs = Ω_l.abs := by rw [hupd_eq]; rfl
      have hft_ℓ : f_pool''.add ((foldEnvFrac Ω_r.env fracsEnv).add (foldAbsFrac Ω_r.abs fracsOut)) ℓ =
          some (ShrFrac.const δ) := by
        dsimp only [FracMap.add, f_pool'']
        rw [hfold_eq, hfe_ℓ, h_abs_eq, hfa_ℓ]
        simp [f_pool', FracMap.single, optQpAdd]
      have hfl_ℓ' : foldEnvFrac Ω_r.env loanFracsEnv' ℓ = some (ShrFrac.const δ) := by
        rw [hfl_eq]; dsimp only [FracMap.add]; rw [hfl_ℓ]; simp [FracMap.single, optQpAdd]
      have hft_ne : ∀ ℓ', ℓ' ≠ ℓ →
          f_pool''.add ((foldEnvFrac Ω_r.env fracsEnv).add (foldAbsFrac Ω_r.abs fracsOut)) ℓ' =
          f_pool.add ((foldEnvFrac Ω_l.env fracsEnv).add (foldAbsFrac Ω_l.abs fracsOut)) ℓ' := fun ℓ' hne => by
        dsimp only [FracMap.add, f_pool'']
        rw [hfold_eq, h_abs_eq]
        simp only [FracMap.single, beq_false_of_ne hne, Bool.false_eq_true, ↓reduceIte, f_pool']
        cases f_pool ℓ' <;> simp [optQpAdd]
      have hfl_ne : ∀ ℓ', ℓ' ≠ ℓ → foldEnvFrac Ω_r.env loanFracsEnv' ℓ' = foldEnvFrac Ω_l.env loanFracsEnv ℓ' :=
        fun ℓ' hne => by
          rw [hfl_eq]; dsimp only [FracMap.add]
          simp only [FracMap.single, beq_false_of_ne hne, Bool.false_eq_true, ↓reduceIte]
          cases foldEnvFrac Ω_l.env loanFracsEnv ℓ' <;> simp [optQpAdd]
      have hcs_env := fun (ℓ' : Loan) (hne : ℓ' ≠ ℓ) =>
        state_freshSharedLoan_containsLoanShr_env_lift (ℓ' := ℓ') hg_eq hlook' hvu hne
      have hcl_r_imp : ∀ ℓ', ℓ' ≠ ℓ → Ω_r.containsLoanShr ℓ' → Ω_l.containsLoanShr ℓ' := fun ℓ' hne hcl' =>
        hcl'.elim (fun hex => .inl (hcs_env ℓ' hne (hupd_eq ▸ hex))) (fun hex => .inr (by rwa [← h_abs_eq]))
      have hclm_r_imp : ∀ ℓ', Ω_r.containsLoanMut ℓ' → Ω_l.containsLoanMut ℓ' := fun ℓ' hc => by
        rw [hupd_eq] at hc
        rcases hc with ⟨id₀, z₀, hg₀, hcz⟩ | ⟨B, hB, hcB⟩
        · by_cases hid : id₀ = id_r
          · subst hid; rw [State.set_self] at hg₀; cases hg₀
            refine .inl ⟨id₀, v_r, hg_eq, ?_⟩
            rw [← val_containsLoanMut_of_update_lift hlook' hvu rfl]; exact hcz
          · exact .inl ⟨id₀, z₀, by rwa [State.set_ne _ _ hid] at hg₀, hcz⟩
        · exact .inr ⟨B, hB, hcB⟩
      have hcl_r_mono : ∀ ℓ', ℓ' ≠ ℓ → Ω_l.containsLoan ℓ' → Ω_r.containsLoan ℓ' := fun ℓ' hne hc => by
        rw [hupd_eq]
        rcases hc with ⟨id₀, z₀, hg₀, hcz⟩ | ⟨B, hB, hcB⟩
        · by_cases hid : id₀ = id_r
          · subst hid; rw [hg_eq] at hg₀; cases hg₀
            refine .inl ⟨id₀, v_r', State.set_self _ _ _, ?_⟩
            rw [val_containsLoan_of_update_lift hlook' hvu (by simp [Val.containsLoan, beq_false_of_ne hne])]
            exact hcz
          · exact .inl ⟨id₀, z₀, by rwa [State.set_ne _ _ hid], hcz⟩
        · exact .inr ⟨B, hB, hcB⟩
      have hsb_perm : (stateValSymBs Ω_r).Perm (stateValSymBs Ω_l) := by
        rw [hupd_eq]
        exact stateValSymBs_set_perm_lift hg_eq (valAllSymBs_perm_of_update_lift hlook' hvu (.refl _))
      have hno_kp_v : ∀ A ∈ Ω_l.abs, ∀ ℓ_kp σ_old τ_kp,
          AbsProj.keyPres ℓ_kp σ_old τ_kp ∈ A.projs → σ_old ∉ valAllSymBs v := by
        intro A hA ℓ_kp σ_old τ_kp hkp hmem
        apply hwf.projWF.noKeyPresInValSymBs A hA ℓ_kp σ_old τ_kp hkp
        have hc_root : valContainsSymB σ_old v_r = Bool.true :=
          valContainsSymB_of_val_lookup hlook' (mem_valAllSymBs_iff.mp hmem)
        exact mem_stateValSymBs_iff.mpr (.inl ⟨id_r, v_r, hg_eq, hc_root⟩)
      have hExt' : ExtSymCtxPin S_sym_ext S_sym' Ω_r := by
        intro σ sr hs
        obtain ⟨⟨B, hB, τ, R, hp⟩, hnopl, hnv, hS⟩ := hpin σ sr hs
        have hnot_v : σ ∉ valAllSymBs v := fun hm =>
          hnv (EnvStateITree.containsValsSym_of_lookup hlook
            (val_containsSym_of_valContainsSymB_lift (mem_valAllSymBs_iff.mp hm)))
        have hnv_r : ¬ Ω_r.containsValsSym σ := fun hc => by
          rcases EnvStateITree.containsValsSym_of_update hupd hc with hwc | hΩc
          · exact absurd hwc (by
              have hvc : v.containsSym σ = Bool.false := Bool.eq_false_iff.mpr fun h =>
                hnv (EnvStateITree.containsValsSym_of_lookup hlook h)
              simp [Val.containsSym, hvc])
          · exact hnv hΩc
        have hprojs := abs_map_projs_of_update_lift hupd
        have hex : ∃ B' ∈ Ω_r.abs, ∃ τ' R', AbsProj.projBorrows σ τ' R' ∈ B'.projs := by
          have hmem_p : B.projs ∈ Ω_l.abs.map RegionAbs.projs := List.mem_map_of_mem hB
          rw [← hprojs] at hmem_p
          rcases List.mem_map.mp hmem_p with ⟨B', hB', hB'eq⟩
          exact ⟨B', hB', τ, R, hB'eq ▸ hp⟩
        refine ⟨hex, ?_, hnv_r, (shareSymRel_not_mem_eq_lift hrel_sym hnot_v).trans hS⟩
        intro C hC p hpc hpl
        have hmem_p : C.projs ∈ Ω_r.abs.map RegionAbs.projs := List.mem_map_of_mem hC
        rw [hprojs] at hmem_p
        rcases List.mem_map.mp hmem_p with ⟨C₀, hC₀, hC₀eq⟩
        exact hnopl C₀ hC₀ p (hC₀eq ▸ hpc) hpl
      ihave Henv' : ([∗map] id ↦ v ∈ Ω_r.env, OwnIdEntry γt L' S' S_sym' ρ.vars uMap bMap fracsEnv loanFracsEnv' id v)
          $$ [Hid' Hrest]
      · rw [hupd_eq]; dsimp only [State.set]
        iapply (BI.BigSepM.bigSepM_insert_delete (M := StateF)).2
        isplitl [Hid']; · iexact Hid'
        iapply (BI.BigSepM.bigSepM_mono fun {id' w'} hdel => ?_) $$ Hrest
        rw [Iris.Std.LawfulPartialMap.get?_delete (M := StateF)] at hdel; split at hdel
        · cases hdel
        · rename_i hne_id
          have hne' : id' ≠ id_r := fun he => hne_id (by subst he; rfl)
          have hdisj_id : ∀ σ ∈ valAllSymBs w', σ ∉ valAllSymBs v := by
            intro σ hmw hmv
            have hmv_r := mem_valAllSymBs_iff.mpr (valContainsSymB_of_val_lookup hlook' (mem_valAllSymBs_iff.mp hmv))
            dsimp only [stateValSymBs] at hsb_nd
            have hdel₁ := (List.Perm.append_right _ (stateEnvSymBs_delete hg_eq)).nodup_iff.mp hsb_nd
            have hg_del : Iris.Std.PartialMap.get? (M := StateF)
                (Iris.Std.PartialMap.delete (M := StateF) Ω_l.env id_r) id' = some w' := by
              rw [Iris.Std.LawfulPartialMap.get?_delete (M := StateF)]; split
              · next heq => subst heq; exact absurd rfl hne'
              · exact hdel
            have hdel₂ := (List.Perm.append_right _ ((stateEnvSymBs_delete hg_del).append_left _)).nodup_iff.mp hdel₁
            exact (List.nodup_append.mp (List.nodup_append.mp hdel₂).1).2.2 _ hmv_r
              _ (List.mem_append.mpr (.inl hmw)) rfl
          have h_sym_id : OwnIdEntry (GF := GF) γt L' S' S_sym ρ.vars uMap bMap fracsEnv loanFracsEnv id' w' ⊢
              OwnIdEntry γt L' S' S_sym' ρ.vars uMap bMap fracsEnv loanFracsEnv id' w' := by
            iintro Hid_w
            icases (OwnIdEntry_equiv id' w').mp $$ Hid_w with ⟨%v_llbc_w, %hv_w, %hp_w, Hpt_w, Hvf_w⟩
            iapply (OwnIdEntry_equiv id' w').mpr
            iexists v_llbc_w, hv_w
            isplitl []; · ipureintro; exact hp_w
            iframe Hpt_w
            iapply (OwnValLoanFrac.congr_symCtx_of_symB (fun σ hc =>
              (shareSymRel_not_mem_eq_lift hrel_sym (hdisj_id σ (mem_valAllSymBs_iff.mpr hc))).symm)) $$ Hvf_w
          exact ((OwnIdEntry.congr_loanMap fun ℓ' hc => hL'_fresh ℓ' (.inl ⟨id', w', hdel, hc⟩)).trans
            ((OwnIdEntry.congr_shrCtx fun ℓ' hc => hS'_fresh ℓ' (.inl ⟨id', w', hdel, hc⟩)).trans
              (h_sym_id.trans (OwnIdEntry.congr_frac rfl (by simp [loanFracsEnv', hne'])))))
      ihave Habs' : OwnAbsListNested (GF := GF) γt M L S S_sym' ρ ctx fracsReq fracsOut Ω_l.abs
          (edgesExtraOuts edges) (edgesExtraIns edges) $$ [Habs]
      · iapply (OwnAbsListNested.of_shareSymRel hrel_sym hno_kp_v) $$ Habs
      ihave Hsb' : symRawShrBagOf (GF := GF) γt S_sym' (stateValSymBs Ω_l) $$ [Hsb]
      · iapply (symRawShrBagOf_of_shareSymRel_lift hrel_sym (stateValSymBs Ω_l)) $$ Hsb
      ihave Hpacked := (OwnStateNested_env_repack_lift (GF := GF) (γt := γt) (M := M) (bMap := bMap)
        (qTargets := qTargets) (L_ext := L_ext) (S_ext := S_ext) (ctx := ctx)
        (L := L) (L' := L') (S := S) (S' := S') (S_sym := S_sym') (S_sym' := S_sym')
        (uMap' := uMap) (fracs' := fracsEnv) (loanFracs' := loanFracsEnv')
        (fracsReq := fracsReq) (fracsOut := fracsOut) (f_pool' := f_pool'') (ls_pool' := ls_pool')
        (edges := edges) (Ω_l := Ω_l) (Ω_r := Ω_r) (ρ := ρ) (ρ' := ρ) (S_sym_ext := S_sym_ext)
        hwf' hExt' h_abs_eq hnd (hsb_perm.nodup_iff.mpr hsb_nd)
        (fun σ hm => shareSymRel_isSome_lift hrel_sym (hsb_some σ (hsb_perm.mem_iff.mp hm)))
        (fun A hA p hp hpd => by
          obtain ⟨sr, hsr, hsp⟩ := hproj_some A (by rwa [← h_abs_eq]) p hp hpd
          obtain ⟨sr', hsr', hsp'⟩ := shareSymRel_shrSpineOK_lift hrel_sym p.symId sr hsr
          exact ⟨sr', hsr', fun hno => hsp' p.ty (hsp hno)⟩)
        (by dsimp only [ls_pool']; by_cases hm : ℓ ∈ ls_pool <;> simp [hm, hls])
        (fun ℓ' hs => by
          by_cases he : ℓ' = ℓ
          · subst he; dsimp only [ls_pool']; by_cases hm : ℓ' ∈ ls_pool <;> simp [hm]
          · dsimp only [f_pool'', FracMap.add, FracMap.single] at hs
            simp only [beq_false_of_ne he, Bool.false_eq_true, ↓reduceIte, f_pool'] at hs
            have hm' : ℓ' ∈ ls_pool := hcov ℓ' (by cases hf : f_pool ℓ' <;> simp [hf, optQpAdd] at hs <;> simp)
            dsimp only [ls_pool']; by_cases hm : ℓ ∈ ls_pool <;> simp [hm, hm'])
        (fun ℓ' hcl' => by
          by_cases he : ℓ' = ℓ
          · subst he
            simp only [f_pool'', f_pool', FracMap.add_apply, FracMap.single_apply, beq_self_eq_true, ↓reduceIte,
              optQpAdd, ← PosFrac.const_toShrFrac]
            exact optFracIsPos_some_toShrFrac (PosFrac.const δ)
          · have hps := hpool_res ℓ' (hcl_r_imp ℓ' he hcl')
            simpa [f_pool'', f_pool', he, FracMap.single, optQpAdd] using hps)
        (fun ℓ' hex => by
          by_cases he : ℓ' = ℓ
          · subst he; rw [hft_ℓ, hfl_ℓ']
          · rw [hft_ne ℓ' he, hfl_ne ℓ' he]; exact hshr_e ℓ' (hcs_env ℓ' he (hupd_eq ▸ hex)))
        (fun ℓ' B hB hc' => by
          rw [h_abs_eq] at hB
          have hne : ℓ' ≠ ℓ := fun he => by
            subst he; exact hfreshLoan (.inr ⟨B, hB, RegionAbs.containsLoan_of_containsLoanShr hc'⟩)
          rw [hft_ne ℓ' hne]; exact hshr_a ℓ' B hB hc')
        (fun ℓ' q hq => by
          have hne : ℓ' ≠ ℓ := fun he => by subst he; rw [hq_ℓ] at hq; cases hq
          rw [hft_ne ℓ' hne]; obtain ⟨hbor, hnoc, hft⟩ := hqt ℓ' q hq
          refine ⟨?_, fun hc => hnoc (hcl_r_imp ℓ' hne hc), hft⟩
          rcases hbor with ⟨id₀, z₀, hg₀, hcz⟩ | ⟨B, hB, hcB⟩
          · rw [hupd_eq]; by_cases hid : id₀ = id_r
            · subst hid; rw [hg_eq] at hg₀; cases hg₀
              exact .inl ⟨id₀, v_r', State.set_self _ _ _,
                val_containsBorrowShrRes_of_update_imp hlook' hvu (fun hc => by simp [Val.containsBorrowShrRes, hc]) hcz⟩
            · exact .inl ⟨id₀, z₀, by rwa [State.set_ne _ _ hid], hcz⟩
          · exact .inr ⟨B, by rwa [h_abs_eq], hcB⟩)
        (fun ℓ' hs => by
          by_cases he : ℓ' = ℓ
          · subst he; simp [S', ShrCtx.put_self]
          · rw [hft_ne ℓ' he] at hs; rw [hS_ne ℓ' he]; exact hS ℓ' hs)
        (fun ℓ' v_shr hf => by
          by_cases he : ℓ' = ℓ
          · subst he; rw [hfind_st.1] at hf; cases hf
            have hv_find : v_r'.findSharedLoan? ℓ' = some v := by
              rcases (State.findSharedLoanVal?_eq_some_iff (hwf'.uniqueLoanShr ℓ')).mp hfind_st.1 with
                ⟨id₀, z₀, hg₀, hf₀⟩ | ⟨B, hB, z₀, hzm, hf₀⟩
              · rw [hupd_eq] at hg₀; by_cases hid : id₀ = id_r
                · subst hid; rw [State.set_self] at hg₀; cases hg₀; exact hf₀
                · rw [State.set_ne _ _ hid] at hg₀
                  exact absurd (hfreshLoan (.inl ⟨id₀, z₀, hg₀,
                    Val.containsLoan_of_containsLoanShr (val_containsLoanShr_of_findSharedLoan? hf₀)⟩)) id
              · rw [h_abs_eq] at hB
                exact absurd (hfreshLoan (.inr ⟨B, hB,
                  RegionAbs.containsLoan_of_containsLoanShr (List.any_eq_true.mpr ⟨z₀, hzm, val_containsLoanShr_of_findSharedLoan? hf₀⟩)⟩)) id
            obtain ⟨u_shr', hv_shr', hS', hns', hm'⟩ := hm_r'.findSharedLoan? hv_find
            rw [hS_ℓ] at hS'; cases hS'
            exact ⟨u_shr.stripShrLoans, hu, hS_ℓ, hns', hm'⟩
          · rw [hfind_st.2 ℓ' he] at hf
            obtain ⟨u_pl, hv_s, hs0, hns0, hvm0⟩ := hval ℓ' v_shr hf
            exact ⟨u_pl, hv_s, (hS_ne ℓ' he).trans hs0, hns0,
              ((hvm0.congr_loanMap fun ℓ₀ hc =>
                (hL'_fresh ℓ₀ (State.containsLoan_of_findSharedLoanVal? hf hc)).symm).congr_shrCtx
                fun ℓ₀ hc =>
                (hS'_fresh ℓ₀ (State.containsLoan_of_findSharedLoanVal? hf hc)).symm).congr_symCtx
                fun σ hc => by
                  refine (hrel_sym.2 σ ?_).symm
                  rcases (State.findSharedLoanVal?_eq_some_iff (hwf.uniqueLoanShr ℓ')).mp hf with
                    ⟨id', z', hg', hzf⟩ | ⟨B, hB, z', hzm, hzf⟩
                  · by_cases hid' : id' = id_r
                    · subst hid'; rw [hg_eq] at hg'; cases hg'
                      exact valContainsOwnedSymB_false_of_lookup_findSharedLoan?_lift hlin_vr hlook' hvh_ns hzf
                        (mem_valAllSymBs_iff.mpr hc)
                    · refine Bool.eq_false_iff.mpr fun ho => ?_
                      have hmv := mem_valAllSymBs_iff.mpr (valContainsSymB_of_val_lookup hlook'
                        (valContainsSymB_of_valContainsOwnedSymB_lift ho))
                      have hmz := valContainsSymB_of_findSharedLoan?_lift hzf (mem_valAllSymBs_iff.mpr hc)
                      dsimp only [stateValSymBs] at hsb_nd
                      have hdel₁ := (List.Perm.append_right _ (stateEnvSymBs_delete hg_eq)).nodup_iff.mp hsb_nd
                      have hg_del : Iris.Std.PartialMap.get? (M := StateF)
                          (Iris.Std.PartialMap.delete (M := StateF) Ω_l.env id_r) id' = some z' := by
                        rw [Iris.Std.LawfulPartialMap.get?_delete (M := StateF)]; split
                        · next heq => subst heq; exact absurd rfl hid'
                        · exact hg'
                      have hdel₂ := (List.Perm.append_right _ ((stateEnvSymBs_delete hg_del).append_left _)).nodup_iff.mp hdel₁
                      exact (List.nodup_append.mp (List.nodup_append.mp hdel₂).1).2.2 _ hmv _ (List.mem_append.mpr (.inl hmz)) rfl
                  · refine Bool.eq_false_iff.mpr fun ho => ?_
                    have hmv := mem_valAllSymBs_iff.mpr (valContainsSymB_of_val_lookup hlook'
                      (valContainsSymB_of_valContainsOwnedSymB_lift ho))
                    have hmz := valContainsSymB_of_findSharedLoan?_lift hzf (mem_valAllSymBs_iff.mpr hc)
                    dsimp only [stateValSymBs] at hsb_nd
                    have hdel := (List.Perm.append_right _ (stateEnvSymBs_delete hg_eq)).nodup_iff.mp hsb_nd
                    exact (List.nodup_append.mp hdel).2.2 _ (List.mem_append.mpr (.inl hmv))
                      _ (List.mem_flatMap.mpr ⟨B, hB, List.mem_flatMap.mpr ⟨z', hzm, hmz⟩⟩) rfl⟩)
        (fun ℓ' u_pl hv_s hq hs => by
          by_cases he : ℓ' = ℓ
          · subst he; rw [hS_ℓ] at hs; simp only [Option.some.injEq, Prod.mk.injEq] at hs
            obtain ⟨rfl, rfl⟩ := hs
            exact ⟨v, hfind_st.1, evalVal_congr_fresh_findSharedLoanVal?_lift hfreshLoan hwf.uniqueLoanShr
              hfind_st.2 hnot_br_v hev_v⟩
          · rw [hS_ne ℓ' he] at hs
            obtain ⟨w_s, hfw, hew⟩ := hagree ℓ' u_pl hv_s hq hs
            have hws_not : w_s.containsBorrowShrRes ℓ = Bool.false := by
              cases hcb : w_s.containsBorrowShrRes ℓ with
              | false => rfl
              | true =>
                exfalso
                rcases (State.findSharedLoanVal?_eq_some_iff (hwf.uniqueLoanShr ℓ')).mp hfw with
                  ⟨id', z', hg', hz'⟩ | ⟨B, hB, z', hz_mem, hz'⟩
                · exact hfreshLoan (.inl ⟨id', z', hg', valContainsLoan_of_containsBorrowShrRes
                    (by rw [valContainsBorrowShrRes_eq]; exact val_containsBorrowShrRes_of_findSharedLoan?_lift hz' hcb)⟩)
                · exact hfreshLoan (.inr ⟨B, hB, by
                    simp only [RegionAbs.containsLoan, RegionAbs.containsValsLoan, Bool.or_eq_true, List.any_eq_true]
                    exact .inl ⟨z', hz_mem, valContainsLoan_of_containsBorrowShrRes
                      (by rw [valContainsBorrowShrRes_eq]; exact val_containsBorrowShrRes_of_findSharedLoan?_lift hz' hcb)⟩⟩)
            exact ⟨w_s, (hfind_st.2 ℓ' he).trans hfw,
              evalVal_congr_fresh_findSharedLoanVal?_lift hfreshLoan hwf.uniqueLoanShr hfind_st.2 hws_not hew⟩)
        (fun ℓ' ℓ_pl' hLe => by
          obtain ⟨hcl, hnshr, hnmut, hLeq⟩ := hL_ext ℓ' ℓ_pl' hLe
          have hne : ℓ' ≠ ℓ := fun he => hfreshLoan (he ▸ hcl)
          exact ⟨hcl_r_mono ℓ' hne hcl, fun hc => hnshr (hcl_r_imp ℓ' hne hc),
            fun hc => hnmut (hclm_r_imp ℓ' hc), by rw [hL_ne ℓ' hne]; exact hLeq⟩)
        (fun ℓ' us hs => by
          obtain ⟨hq_some, hSℓ⟩ := hS_ext ℓ' us hs
          have hne : ℓ' ≠ ℓ := fun he => by subst he; rw [hq_ℓ] at hq_some; cases hq_some
          exact ⟨hq_some, (hS_ne ℓ' hne).trans hSℓ⟩)
        hchildTys hremAbs hedges (fun _ _ => rfl)
        (fun B hB ℓ' hc => hL'_fresh ℓ' (.inr ⟨B, hB, hc⟩))
        (fun B hB ℓ' hc => hS'_fresh ℓ' (.inr ⟨B, hB, hc⟩))
        (fun _ _ _ _ => rfl)
        (symRawShrBagOf_perm hsb_perm).mpr) $$ Henv' Habs' Hpool' Hsb'
      iapply LLBC.Iris.LUpd_intro; iexact Hpacked

end NestedReborrowAndFreshSharedLoan

/-! ## Section 4: `absPermProjs` & `substSymB` Soundness (Lifted) -/

section NestedAbsPermProjsAndSubstSymB

private theorem absMutBorrowOutputsWithKPNested_congr_projs {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] {γt : LLBC.ThreadId}
    {L : Loan → LLBC.Loan} {S_sym : SymCtx} {ctx : NestedResCtx GF} {projs₀ projs₁ : List AbsProj} :
    ∀ {slots : List (Loan × Ty)} {hvs : List DataVal},
      (∀ p ∈ slots, absProjKeyPresFor? p.1 projs₁ = absProjKeyPresFor? p.1 projs₀) →
      absMutBorrowOutputsWithKPNested (GF := GF) γt L S_sym ctx projs₀ slots hvs =
        absMutBorrowOutputsWithKPNested γt L S_sym ctx projs₁ slots hvs
  | [], [], _ => rfl
  | [], _ :: _, _ | _ :: _, [], _ => rfl
  | (ℓ, τ) :: rest, hv :: hvs, h => by
    dsimp only [absMutBorrowOutputsWithKPNested]
    rw [h (ℓ, τ) List.mem_cons_self]
    rw [absMutBorrowOutputsWithKPNested_congr_projs (slots := rest) (hvs := hvs)
      (fun p hp => h p (List.mem_cons_of_mem _ hp))]

private theorem absProj_eq_of_hasUniqueKeyPresLoans_lift
    {ps : List AbsProj} (hu : AbsProj.hasUniqueKeyPresLoans ps = Bool.true)
    {ℓ : Loan} {σ₁ : SymId} {τ₁ : Ty} {σ₂ : SymId} {τ₂ : Ty}
    (hm₁ : AbsProj.keyPres ℓ σ₁ τ₁ ∈ ps) (hm₂ : AbsProj.keyPres ℓ σ₂ τ₂ ∈ ps) :
    σ₁ = σ₂ ∧ τ₁ = τ₂ := by
  induction ps with
  | nil => cases hm₁
  | cons p rest ih =>
    cases p with
    | keyPres ℓ' σ' τ' =>
      simp only [AbsProj.hasUniqueKeyPresLoans, Bool.and_eq_true, Bool.not_eq_true',
        List.any_eq_false] at hu
      rcases List.mem_cons.mp hm₁ with h1 | h1 <;> rcases List.mem_cons.mp hm₂ with h2 | h2
      · injection h1; injection h2; exact ⟨by subst_vars; rfl, by subst_vars; rfl⟩
      · injection h1 with hℓ _ _; subst hℓ
        have hbad := hu.1 (.keyPres ℓ σ₂ τ₂) h2; simp at hbad
      · injection h2 with hℓ _ _; subst hℓ
        have hbad := hu.1 (.keyPres ℓ σ₁ τ₁) h1; simp at hbad
      · exact ih hu.2 h1 h2
    | projLoans _ _ _ | projBorrows _ _ _ | pendingProjLoans _ _ _ | pendingProjBorrows _ _ _ =>
      rcases List.mem_cons.mp hm₁ with h1 | h1
      · cases h1
      · rcases List.mem_cons.mp hm₂ with h2 | h2
        · cases h2
        · exact ih hu h1 h2

private theorem absProjKeyPresFor?_isSome_of_mem_lift {ℓ : Loan} {σ : SymId} {τ : Ty}
    {ps : List AbsProj} (h : AbsProj.keyPres ℓ σ τ ∈ ps) :
    (absProjKeyPresFor? ℓ ps).isSome = Bool.true := by
  induction ps with
  | nil => cases h
  | cons p rest ih =>
    cases p with
    | keyPres ℓ' σ' τ' =>
      dsimp only [absProjKeyPresFor?]
      rcases List.mem_cons.mp h with h1 | h1
      · cases h1; simp
      · split
        · rfl
        · exact ih h1
    | projLoans _ _ _ | projBorrows _ _ _ | pendingProjLoans _ _ _ | pendingProjBorrows _ _ _ =>
      rcases List.mem_cons.mp h with h1 | h1
      · cases h1
      · exact ih h1

private theorem absProjKeyPresFor?_perm_of_hasUniqueKeyPresLoans_lift
    {ps₀ ps₁ : List AbsProj} (hperm : ps₀.Perm ps₁)
    (huniq : AbsProj.hasUniqueKeyPresLoans ps₀ = Bool.true) (ℓ : Loan) :
    absProjKeyPresFor? ℓ ps₁ = absProjKeyPresFor? ℓ ps₀ := by
  cases h₀ : absProjKeyPresFor? ℓ ps₀ with
  | none =>
    cases h₁ : absProjKeyPresFor? ℓ ps₁ with
    | none => rfl
    | some p₁ =>
      have hm₀ := hperm.symm.subset (absProjKeyPresFor?_mem h₁)
      have hsome := absProjKeyPresFor?_isSome_of_mem_lift hm₀
      rw [h₀] at hsome; cases hsome
  | some p₀ =>
    cases h₁ : absProjKeyPresFor? ℓ ps₁ with
    | none =>
      have hm₁ := hperm.subset (absProjKeyPresFor?_mem h₀)
      have hsome := absProjKeyPresFor?_isSome_of_mem_lift hm₁
      rw [h₁] at hsome; cases hsome
    | some p₁ =>
      have hm₀ := absProjKeyPresFor?_mem h₀
      have hm₁ := hperm.symm.subset (absProjKeyPresFor?_mem h₁)
      obtain ⟨h1, h2⟩ := absProj_eq_of_hasUniqueKeyPresLoans_lift huniq hm₁ hm₀
      exact congrArg some (Prod.ext h1 h2)

private theorem absProjShrInputs_perm_lift {hlc : HasLC} {GF : BundledGFunctors} [LLBC.Iris.LLBCGS hlc GF]
    {γt : LLBC.ThreadId} {S_sym : SymCtx} {ps₀ ps₁ : List AbsProj} (hp : ps₀.Perm ps₁) :
    absProjShrInputs (GF := GF) γt S_sym ps₀ ⊢ absProjShrInputs γt S_sym ps₁ := by
  induction hp with
  | nil => exact .rfl
  | cons p _ ih =>
    cases p <;> dsimp only [absProjShrInputs]
    · exact BI.sep_mono .rfl ih
    · exact ih
    · exact ih
    · exact ih
    · exact ih
  | swap x y l =>
    cases x <;> cases y <;> dsimp only [absProjShrInputs]
    all_goals first | exact .rfl | exact (BI.sep_assoc.symm.trans ((BI.sep_congr_left BI.sep_comm).trans BI.sep_assoc)).1
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂

private theorem absProjShrOutputs_perm_lift {hlc : HasLC} {GF : BundledGFunctors} [LLBC.Iris.LLBCGS hlc GF]
    {γt : LLBC.ThreadId} {S_sym : SymCtx} {ps₀ ps₁ : List AbsProj} (hp : ps₀.Perm ps₁) :
    absProjShrOutputs (GF := GF) γt S_sym ps₀ ⊢ absProjShrOutputs γt S_sym ps₁ := by
  induction hp with
  | nil => exact .rfl
  | cons p _ ih =>
    cases p <;> dsimp only [absProjShrOutputs]
    · exact ih
    · exact BI.sep_mono .rfl ih
    · exact ih
    · exact ih
    · exact ih
  | swap x y l =>
    cases x <;> cases y <;> dsimp only [absProjShrOutputs]
    all_goals first | exact .rfl | exact (BI.sep_assoc.symm.trans ((BI.sep_congr_left BI.sep_comm).trans BI.sep_assoc)).1
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂

private def projSlotSep_lift {GF : BundledGFunctors} {α : Type}
    (atomSep : (SlotKey × DataTy × α) → DataVal → IProp GF) :
    List (SlotKey × DataTy × α) → List DataVal → IProp GF
  | [], [] => iprop(emp)
  | x :: xs, hv :: hvs => iprop(atomSep x hv ∗ projSlotSep_lift atomSep xs hvs)
  | _, _ => iprop(False)

private theorem projSlotSep_append_cons_lift {GF : BundledGFunctors} {α : Type}
    (atomSep : (SlotKey × DataTy × α) → DataVal → IProp GF)
    (pre suf : List (SlotKey × DataTy × α)) (p : SlotKey × DataTy × α)
    (hvs₁ hvs₂ : List DataVal) (hv : DataVal) (hlen : hvs₁.length = pre.length) :
    projSlotSep_lift atomSep (pre ++ p :: suf) (hvs₁ ++ hv :: hvs₂) ⊢
      atomSep p hv ∗ projSlotSep_lift atomSep (pre ++ suf) (hvs₁ ++ hvs₂) := by
  induction pre generalizing hvs₁ with
  | nil => cases hvs₁ with | nil => exact .rfl | cons _ _ => cases hlen
  | cons q pre ih =>
    cases hvs₁ with | nil => cases hlen | cons w hvs₁ =>
    simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen
    dsimp only [List.cons_append, projSlotSep_lift]
    iintro ⟨Hq, Hrest⟩
    icases (ih hvs₁ hlen) $$ Hrest with ⟨Hp, Hs⟩
    isplitl [Hp]; · iexact Hp
    · isplitl [Hq]; · iexact Hq
      · iexact Hs

private def projKeyOf_lift {α : Type} (x : SlotKey × DataTy × α) : SlotKey × DataTy := (x.1, x.2.1)

private theorem lookupSlotDataVal_proj_append_self_lift {α : Type}
    {pre suf : List (SlotKey × DataTy × α)} {p : SlotKey × DataTy × α}
    {hvs₁ hvs₂ : List DataVal} {hv : DataVal}
    (hlen : hvs₁.length = pre.length) (hnot : projKeyOf_lift p ∉ pre.map projKeyOf_lift) :
    lookupSlotDataVal (((pre ++ p :: suf).map projKeyOf_lift).zip (hvs₁ ++ hv :: hvs₂)) (projKeyOf_lift p) = hv := by
  induction pre generalizing hvs₁ with
  | nil => cases hvs₁ with | nil => simp [lookupSlotDataVal, projKeyOf_lift] | cons _ _ => cases hlen
  | cons q pre ih =>
    cases hvs₁ with | nil => cases hlen | cons w hvs₁ =>
    simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen
    simp only [List.map_cons, List.mem_cons, not_or] at hnot
    have hne : projKeyOf_lift q ≠ projKeyOf_lift p := fun h => hnot.1 h.symm
    simp only [List.cons_append, List.map_cons, List.zip_cons_cons, lookupSlotDataVal, List.findSome?_cons,
      beq_false_of_ne hne, Bool.false_eq_true, ↓reduceIte]
    exact ih hlen hnot.2

private theorem lookupSlotDataVal_proj_append_ne_lift {α : Type}
    {pre suf : List (SlotKey × DataTy × α)} {p q : SlotKey × DataTy × α}
    {hvs₁ hvs₂ : List DataVal} {hv : DataVal}
    (hlen : hvs₁.length = pre.length) (hne : projKeyOf_lift q ≠ projKeyOf_lift p) :
    lookupSlotDataVal (((pre ++ p :: suf).map projKeyOf_lift).zip (hvs₁ ++ hv :: hvs₂)) (projKeyOf_lift q) =
      lookupSlotDataVal (((pre ++ suf).map projKeyOf_lift).zip (hvs₁ ++ hvs₂)) (projKeyOf_lift q) := by
  induction pre generalizing hvs₁ with
  | nil =>
    cases hvs₁ with | nil => _ | cons _ _ => cases hlen
    simp [lookupSlotDataVal, hne.symm]
  | cons r pre ih =>
    cases hvs₁ with | nil => cases hlen | cons w hvs₁ =>
    simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen
    by_cases hqr : projKeyOf_lift r = projKeyOf_lift q
    · simp only [List.cons_append, List.map_cons, List.zip_cons_cons, lookupSlotDataVal, List.findSome?_cons,
        beq_iff_eq, hqr, ↓reduceIte]
    · have ih' := ih hlen
      simp only [List.cons_append, List.map_cons, List.zip_cons_cons, lookupSlotDataVal, List.findSome?_cons,
        beq_false_of_ne hqr, Bool.false_eq_true, ↓reduceIte] at ih' ⊢
      exact ih'

private theorem projSlotSep_perm_lift {GF : BundledGFunctors} {α : Type}
    (atomSep : (SlotKey × DataTy × α) → DataVal → IProp GF)
    {slots₁ slots₂ : List (SlotKey × DataTy × α)} {hvs : List DataVal}
    (hperm : slots₁.Perm slots₂) (hnd : (slots₂.map projKeyOf_lift).Nodup)
    (hlen : hvs.length = slots₂.length) :
    projSlotSep_lift atomSep slots₂ hvs ⊢
      projSlotSep_lift atomSep slots₁
        ((slots₁.map projKeyOf_lift).map (lookupSlotDataVal ((slots₂.map projKeyOf_lift).zip hvs))) := by
  have hsplit_mem : ∀ {β : Type} {x : β} {xs : List β}, x ∈ xs → ∃ pre suf, xs = pre ++ x :: suf := by
    intro β x xs hx; induction xs with
    | nil => cases hx
    | cons y ys ih =>
      rcases List.mem_cons.mp hx with rfl | hy
      · exact ⟨[], ys, rfl⟩
      · obtain ⟨pre, suf, rfl⟩ := ih hy; exact ⟨y :: pre, suf, rfl⟩
  have hsplit_idx : ∀ {β : Type} (k : Nat) (xs : List β), k < xs.length →
      ∃ (pre : List β) (x : β) (suf : List β), xs = pre ++ x :: suf ∧ pre.length = k := by
    intro β k; induction k with
    | zero => intro xs hk; cases xs with | nil => cases hk | cons x xs => exact ⟨[], x, xs, rfl, rfl⟩
    | succ k ih =>
      intro xs hk; cases xs with | nil => cases hk | cons y ys =>
      obtain ⟨pre, x, suf, rfl, hlen⟩ := ih ys (Nat.lt_of_succ_lt_succ hk)
      exact ⟨y :: pre, x, suf, rfl, congrArg Nat.succ hlen⟩
  induction slots₁ generalizing slots₂ hvs with
  | nil =>
    have hnil := hperm.nil_eq; subst hnil
    cases hvs with | nil => exact .rfl | cons _ _ => cases hlen
  | cons p rest ih =>
    obtain ⟨pre, suf, rfl⟩ := hsplit_mem (hperm.subset List.mem_cons_self)
    obtain ⟨hvs₁, hv, hvs₂, rfl, hlen₁⟩ := hsplit_idx pre.length hvs (by rw [hlen]; simp)
    simp only [List.map_append, List.map_cons, List.nodup_append, List.nodup_cons] at hnd
    have hnot_pre : projKeyOf_lift p ∉ pre.map projKeyOf_lift :=
      fun hm => hnd.2.2 (projKeyOf_lift p) hm (projKeyOf_lift p) List.mem_cons_self rfl
    have hperm_rest : rest.Perm (pre ++ suf) := (hperm.trans List.perm_middle).cons_inv
    have hnd_rest : ((pre ++ suf).map projKeyOf_lift).Nodup := by
      simp only [List.map_append, List.nodup_append]
      exact ⟨hnd.1, hnd.2.1.2, fun a ha b hb => hnd.2.2 a ha b (List.mem_cons_of_mem _ hb)⟩
    have hlen_rest : (hvs₁ ++ hvs₂).length = (pre ++ suf).length := by
      simp only [List.length_append, List.length_cons] at hlen ⊢; omega
    have hnd_1 : ((p :: rest).map projKeyOf_lift).Nodup :=
      (hperm.map projKeyOf_lift).nodup_iff.mpr (by
        simp only [List.map_append, List.map_cons, List.nodup_append, List.nodup_cons]; exact hnd)
    simp only [List.map_cons, List.nodup_cons] at hnd_1
    have hmap_rest : (rest.map projKeyOf_lift).map (lookupSlotDataVal (((pre ++ p :: suf).map projKeyOf_lift).zip (hvs₁ ++ hv :: hvs₂))) =
        (rest.map projKeyOf_lift).map (lookupSlotDataVal (((pre ++ suf).map projKeyOf_lift).zip (hvs₁ ++ hvs₂))) := by
      rw [List.map_map, List.map_map]
      refine List.map_congr_left fun q hq => ?_
      have hne : projKeyOf_lift q ≠ projKeyOf_lift p := fun he => hnd_1.1 (he ▸ List.mem_map_of_mem hq)
      exact lookupSlotDataVal_proj_append_ne_lift hlen₁ hne
    rw [List.map_cons, List.map_cons, lookupSlotDataVal_proj_append_self_lift hlen₁ hnot_pre, hmap_rest]
    dsimp only [projSlotSep_lift]
    refine (projSlotSep_append_cons_lift atomSep pre suf p hvs₁ hvs₂ hv hlen₁).trans ?_
    exact BI.sep_mono .rfl (ih hperm_rest hnd_rest hlen_rest)

private def projLoansTyped_lift (ps : List AbsProj) :
    List (SlotKey × DataTy × SymId × Ty × List RegionVar) :=
  ps.filterMap fun p => match p with
    | .projLoans σ τ R => (giveBackDataTy? R τ).map fun dty => (.symProj σ R, dty, σ, τ, R)
    | _ => none

private def projBorrowsTyped_lift (ps : List AbsProj) :
    List (SlotKey × DataTy × SymId × Ty × List RegionVar) :=
  ps.filterMap fun p => match p with
    | .projBorrows σ τ R => (giveBackDataTy? R τ).map fun dty => (.symProj σ R, dty, σ, τ, R)
    | _ => none

private theorem projLoansTyped_keys_lift (ps : List AbsProj) :
    (projLoansTyped_lift ps).map projKeyOf_lift = ps.filterMap AbsProj.projLoansSlotData? := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    cases p with
    | projLoans σ τ R =>
      dsimp only [projLoansTyped_lift, List.filterMap_cons, AbsProj.projLoansSlotData?]
      cases hgb : giveBackDataTy? R τ with
      | none => simp [projLoansTyped_lift] at ih ⊢; exact ih
      | some dty => simp [projLoansTyped_lift, projKeyOf_lift] at ih ⊢; exact ih
    | projBorrows _ _ _ | pendingProjLoans _ _ _ | pendingProjBorrows _ _ _ | keyPres _ _ _ => exact ih

private theorem projBorrowsTyped_keys_lift (ps : List AbsProj) :
    (projBorrowsTyped_lift ps).map projKeyOf_lift = ps.filterMap AbsProj.projBorrowsSlotData? := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    cases p with
    | projBorrows σ τ R =>
      dsimp only [projBorrowsTyped_lift, List.filterMap_cons, AbsProj.projBorrowsSlotData?]
      cases hgb : giveBackDataTy? R τ with
      | none => simp [projBorrowsTyped_lift] at ih ⊢; exact ih
      | some dty => simp [projBorrowsTyped_lift, projKeyOf_lift] at ih ⊢; exact ih
    | projLoans _ _ _ | pendingProjLoans _ _ _ | pendingProjBorrows _ _ _ | keyPres _ _ _ => exact ih

private theorem absProjMutInputs_eq_projSlotSep_lift {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] (γt : LLBC.ThreadId) (S_sym : SymCtx)
    (ps : List AbsProj) (hvs : List DataVal) :
    absProjMutInputs (GF := GF) γt S_sym ps hvs =
      projSlotSep_lift (fun x hv => projMutAtom γt S_sym x.2.2.1 x.2.2.2.1 x.2.2.2.2 hv)
        (projLoansTyped_lift ps) hvs := by
  induction ps generalizing hvs with
  | nil => cases hvs <;> rfl
  | cons p ps ih =>
    cases p with
    | projLoans σ τ R =>
      dsimp only [absProjMutInputs, projLoansTyped_lift, List.filterMap_cons]
      cases hgb : giveBackDataTy? R τ with
      | none => simp [projLoansTyped_lift] at ih ⊢; exact ih hvs
      | some dty =>
        cases hvs with
        | nil => rfl
        | cons hv hvs' => simp [projLoansTyped_lift, projSlotSep_lift, ih hvs']
    | projBorrows _ _ _ | pendingProjLoans _ _ _ | pendingProjBorrows _ _ _ | keyPres _ _ _ => exact ih hvs

private theorem absProjMutOutputs_eq_projSlotSep_lift {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] (γt : LLBC.ThreadId) (S_sym : SymCtx)
    (ps : List AbsProj) (hvs : List DataVal) :
    absProjMutOutputs (GF := GF) γt S_sym ps hvs =
      projSlotSep_lift (fun x hv => projMutAtom γt S_sym x.2.2.1 x.2.2.2.1 x.2.2.2.2 hv)
        (projBorrowsTyped_lift ps) hvs := by
  induction ps generalizing hvs with
  | nil => cases hvs <;> rfl
  | cons p ps ih =>
    cases p with
    | projBorrows σ τ R =>
      dsimp only [absProjMutOutputs, projBorrowsTyped_lift, List.filterMap_cons]
      cases hgb : giveBackDataTy? R τ with
      | none => simp [projBorrowsTyped_lift] at ih ⊢; exact ih hvs
      | some dty =>
        cases hvs with
        | nil => rfl
        | cons hv hvs' => simp [projBorrowsTyped_lift, projSlotSep_lift, ih hvs']
    | projLoans _ _ _ | pendingProjLoans _ _ _ | pendingProjBorrows _ _ _ | keyPres _ _ _ => exact ih hvs

private theorem lookupSlotDataVal_loans_proj_perm_eq_lift
    {l p₁ p₂ : List (SlotKey × DataTy)} {hvs : List DataVal}
    (hnd_l : l.Nodup)
    (hl_loan : ∀ x ∈ l, ∃ ℓ, x.1 = .loan ℓ)
    (hp₁_sp : ∀ x ∈ p₁, ∃ σ t, x.1 = .symProj σ t)
    (hlen : hvs.length = l.length + p₂.length) :
    (l ++ p₁).map (lookupSlotDataVal ((l ++ p₂).zip hvs)) =
      hvs.take l.length ++ p₁.map (lookupSlotDataVal (p₂.zip (hvs.drop l.length))) := by
  have hlen_l : l.length = (hvs.take l.length).length := by simp [hlen]
  have hzip_split : (l ++ p₂).zip hvs = l.zip (hvs.take l.length) ++ p₂.zip (hvs.drop l.length) := by
    have hz := List.zip_append (r₁ := p₂) (r₂ := hvs.drop l.length) hlen_l
    rwa [List.take_append_drop] at hz
  have hmap_l : l.map (lookupSlotDataVal (l.zip (hvs.take l.length) ++ p₂.zip (hvs.drop l.length))) =
      hvs.take l.length := by
    have hl_step : ∀ (xs : List (SlotKey × DataTy)) (vs : List DataVal) (tail : List ((SlotKey × DataTy) × DataVal)),
        xs.Nodup → vs.length = xs.length →
        xs.map (lookupSlotDataVal (xs.zip vs ++ tail)) = vs := by
      intro xs vs tail hnd hvl
      induction xs generalizing vs with
      | nil => cases vs with | nil => rfl | cons _ _ => cases hvl
      | cons x xs ih =>
        cases vs with | nil => cases hvl | cons v vs' =>
        rw [List.nodup_cons] at hnd
        have hhd : lookupSlotDataVal ((x :: xs).zip (v :: vs') ++ tail) x = v := by simp [lookupSlotDataVal]
        have htl : xs.map (lookupSlotDataVal ((x :: xs).zip (v :: vs') ++ tail)) =
            xs.map (lookupSlotDataVal (xs.zip vs' ++ tail)) :=
          List.map_congr_left fun y hy => by
            have hne : x ≠ y := fun he => hnd.1 (he ▸ hy)
            simp [lookupSlotDataVal, hne]
        rw [List.map_cons, hhd, htl, ih vs' hnd.2 (Nat.succ.inj hvl)]
    exact hl_step l (hvs.take l.length) _ hnd_l hlen_l.symm
  have hmap_p : p₁.map (lookupSlotDataVal (l.zip (hvs.take l.length) ++ p₂.zip (hvs.drop l.length))) =
      p₁.map (lookupSlotDataVal (p₂.zip (hvs.drop l.length))) := by
    refine List.map_congr_left fun x hx => ?_
    obtain ⟨σ, t, hxsp⟩ := hp₁_sp x hx
    have hnone : (l.zip (hvs.take l.length)).findSome?
        (fun e => if e.1 = x then some e.2 else none) = none := by
      rw [List.findSome?_eq_none_iff]
      intro e he
      obtain ⟨ℓ, heℓ⟩ := hl_loan e.1 (List.of_mem_zip he).1
      have hne : e.1 ≠ x := fun h => by rw [h, hxsp] at heℓ; cases heℓ
      simp [hne]
    simp only [lookupSlotDataVal, List.findSome?_append]
    have hnone' : (l.zip (hvs.take l.length)).findSome?
        (fun e => if e.1 == x then some e.2 else none) = none := by
      simpa using hnone
    rw [hnone', Option.none_or]
  rw [List.map_append, hzip_split, hmap_l, hmap_p]

private theorem lookupSlotDataVal_inSlotData_perm_childOut_lift3
    (t₀ t₁ : List ((SlotKey × DataTy) × DataVal))
    (ht₀ : ∀ x ∈ t₀, ∀ cid i, x.1.1 ≠ .childOut cid i)
    (ht₁ : ∀ x ∈ t₁, ∀ cid i, x.1.1 ≠ .childOut cid i)
    (a suf : List ((SlotKey × DataTy) × DataVal)) (cid i : AbsId) (t : DataTy) :
    lookupSlotDataVal (a ++ t₀ ++ suf) (.childOut cid i, t) =
      lookupSlotDataVal (a ++ t₁ ++ suf) (.childOut cid i, t) := by
  have hnone : ∀ (xs : List ((SlotKey × DataTy) × DataVal)),
      (∀ x ∈ xs, ∀ cid' i', x.1.1 ≠ .childOut cid' i') →
      xs.findSome? (fun (q, dv) => if q == (SlotKey.childOut cid i, t) then some dv else none) = none := by
    intro xs hxs
    rw [List.findSome?_eq_none_iff]
    intro ⟨q, dv⟩ hmem
    by_cases hq : q = (.childOut cid i, t)
    · exfalso; exact (hxs (q, dv) hmem cid i) (congrArg Prod.fst hq)
    · simp [hq]
  simp only [lookupSlotDataVal, List.append_assoc, List.findSome?_append]
  cases a.findSome? (fun (q, dv) => if q == (SlotKey.childOut cid i, t) then some dv else none) with
  | some dv => rfl
  | none => simp only [hnone t₀ ht₀, hnone t₁ ht₁]

private theorem absPendingProjOutputs_congr_table_lift3 {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] {γt : LLBC.ThreadId} {M : CoPset}
    {ctx : NestedResCtx GF} (hctx : UniversalNestedCtxWF ctx)
    {t₀ t₁ : List ((SlotKey × DataTy) × DataVal)}
    (hlk : ∀ cid i dty, lookupSlotDataVal t₀ (.childOut cid i, dty) = lookupSlotDataVal t₁ (.childOut cid i, dty)) :
    ∀ ps hvs, absPendingProjOutputs (GF := GF) γt M ctx t₀ ps hvs =
      absPendingProjOutputs (GF := GF) γt M ctx t₁ ps hvs
  | [], hvs => by cases hvs <;> rfl
  | .pendingProjBorrows ℓ τ R :: ps, hvs => by
    dsimp only [absPendingProjOutputs]
    cases hgb : giveBackDataTy? R τ with
    | none =>
      simp only [absPendingProjOutputs_congr_table_lift3 hctx hlk ps hvs]
    | some _ =>
      cases hvs with
      | nil => rfl
      | cons hv_ret hvs' =>
        have hin : lookupPendingLoanInVal ctx t₀ ℓ τ = lookupPendingLoanInVal ctx t₁ ℓ τ := by
          dsimp only [lookupPendingLoanInVal]
          cases hk : ctx.loanChildSlot? ℓ with
          | none => rfl
          | some k =>
            obtain ⟨cid, i, rfl⟩ := hctx.loanChildSlot_isChildOut ℓ k hk
            exact hlk cid i (eraseTyData τ)
        simp only [hin, absPendingProjOutputs_congr_table_lift3 hctx hlk ps hvs']
  | .projLoans _ _ _ :: ps, hvs | .projBorrows _ _ _ :: ps, hvs
  | .pendingProjLoans _ _ _ :: ps, hvs | .keyPres _ _ _ :: ps, hvs =>
    absPendingProjOutputs_congr_table_lift3 hctx hlk ps hvs

private theorem absPendingProjShrInputs_perm_lift3 {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] (γt : LLBC.ThreadId) (ctx : NestedResCtx GF)
    {ps₁ ps₂ : List AbsProj} (hp : ps₁.Perm ps₂) :
    absPendingProjShrInputs (GF := GF) γt ctx ps₁ ⊣⊢ absPendingProjShrInputs γt ctx ps₂ := by
  induction hp with
  | nil => exact .rfl
  | cons p _ ih =>
    cases p <;> simp only [absPendingProjShrInputs] <;>
      first | exact BI.sep_congr_right ih | exact ih
  | swap x y ps =>
    cases x <;> cases y <;> simp only [absPendingProjShrInputs]
    all_goals
      repeat (first | split | exact .rfl | exact BI.sep_left_comm)
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂

private theorem absPendingProjShrOutputs_perm_lift3 {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] (γt : LLBC.ThreadId) (M : CoPset) (ctx : NestedResCtx GF)
    {ps₁ ps₂ : List AbsProj} (hp : ps₁.Perm ps₂) :
    absPendingProjShrOutputs (GF := GF) γt M ctx ps₁ ⊣⊢ absPendingProjShrOutputs γt M ctx ps₂ := by
  induction hp with
  | nil => exact .rfl
  | cons p _ ih =>
    cases p <;> simp only [absPendingProjShrOutputs] <;>
      first | exact BI.sep_congr_right ih | exact ih
  | swap x y ps =>
    cases x <;> cases y <;> simp only [absPendingProjShrOutputs]
    all_goals
      repeat (first | split | exact .rfl | exact BI.sep_left_comm)
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂

private theorem list_filterMap_eq_split_some_lift3 {α β : Type _} (f : α → Option β) :
    ∀ {xs ys : List α} {p : α} {s : β},
      (p :: xs).Perm ys → f p = some s →
      (s :: xs.filterMap f).Nodup → (p :: xs).filterMap f = ys.filterMap f →
      ∃ a b, ys = a ++ p :: b ∧ (∀ z ∈ a, f z = none) := by
  intro xs ys p s hperm hf hnd heq
  induction ys generalizing xs with
  | nil => simp [hf] at heq
  | cons q ys' ih =>
    cases hfq : f q with
    | none =>
      have hmem : p ∈ q :: ys' := hperm.mem_iff.mp List.mem_cons_self
      rcases List.mem_cons.mp hmem with rfl | hmem_ys
      · rw [hf] at hfq; cases hfq
      · have hne : q ≠ p := fun h => by rw [h, hf] at hfq; cases hfq
        have hq_xs : q ∈ xs := by
          rcases List.mem_cons.mp (hperm.symm.mem_iff.mp List.mem_cons_self) with h | h
          · exact absurd h hne
          · exact h
        obtain ⟨xs₁, xs₂, rfl⟩ := List.append_of_mem hq_xs
        have hperm_sub : (p :: (xs₁ ++ xs₂)).Perm ys' := by
          have hmid : (xs₁ ++ q :: xs₂).Perm (q :: (xs₁ ++ xs₂)) := List.perm_middle
          have h1 : (p :: (xs₁ ++ q :: xs₂)).Perm (q :: (p :: (xs₁ ++ xs₂))) :=
            (List.Perm.cons p hmid).trans (.swap q p _)
          exact (h1.symm.trans hperm).cons_inv
        have hnd_sub : (s :: (xs₁ ++ xs₂).filterMap f).Nodup := by
          simpa [List.filterMap_append, hfq] using hnd
        have heq_sub : (p :: (xs₁ ++ xs₂)).filterMap f = ys'.filterMap f := by
          simpa [List.filterMap_append, hf, hfq] using heq
        obtain ⟨a, b, rfl, ha⟩ := ih hperm_sub hnd_sub heq_sub
        exact ⟨q :: a, b, rfl, fun z hz => by
          rcases List.mem_cons.mp hz with rfl | hz; exact hfq; exact ha z hz⟩
    | some s' =>
      by_cases hqp : q = p
      · subst hqp; exact ⟨[], ys', rfl, fun _ h => by cases h⟩
      · exfalso
        have hmem_ys : p ∈ ys' := by
          rcases List.mem_cons.mp (hperm.mem_iff.mp List.mem_cons_self) with h | h
          · exact absurd h.symm hqp
          · exact h
        have hs_ys : s ∈ ys'.filterMap f := List.mem_filterMap.mpr ⟨p, hmem_ys, hf⟩
        have heq_tl : xs.filterMap f = ys'.filterMap f := by
          have h1 : (p :: xs).filterMap f = s :: xs.filterMap f := by simp [hf]
          have h2 : (q :: ys').filterMap f = s' :: ys'.filterMap f := by simp [hfq]
          rw [h1, h2] at heq; exact (List.cons.inj heq).2
        rw [← heq_tl] at hs_ys
        exact (List.nodup_cons.mp hnd).1 hs_ys

private def pendingProjShrOnlyInputs_lift3 {hlc : HasLC} {GF : BundledGFunctors} [LLBC.Iris.LLBCGS hlc GF]
    (γt : LLBC.ThreadId) (ctx : NestedResCtx GF) : List AbsProj → IProp GF
  | [] => iprop(emp)
  | .pendingProjLoans ℓ τ R :: ps =>
      match giveBackDataTy? R τ with
      | none => iprop(pendingProjLoanShrAtom γt ctx ℓ τ R ∗ pendingProjShrOnlyInputs_lift3 γt ctx ps)
      | some _ => pendingProjShrOnlyInputs_lift3 γt ctx ps
  | _ :: ps => pendingProjShrOnlyInputs_lift3 γt ctx ps

private theorem absPendingProjInputs_split_none_prefix_lift3 {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] (γt : LLBC.ThreadId) (ctx : NestedResCtx GF) :
    ∀ {a l : List AbsProj} {hvs : List DataVal},
      (∀ z ∈ a, z.pendingProjLoansSlotData? = none) →
      absPendingProjInputs (GF := GF) γt ctx (a ++ l) hvs ⊣⊢
        pendingProjShrOnlyInputs_lift3 γt ctx a ∗ absPendingProjInputs γt ctx l hvs
  | [], l, hvs, _ => BI.emp_sep.symm
  | z :: a', l, hvs, ha => by
    have ha' : ∀ w ∈ a', w.pendingProjLoansSlotData? = none := fun w hw => ha w (List.mem_cons_of_mem _ hw)
    have hz := ha z List.mem_cons_self
    have ih := absPendingProjInputs_split_none_prefix_lift3 γt ctx (l := l) (hvs := hvs) ha'
    cases z with
    | pendingProjLoans ℓ τ R =>
      simp only [AbsProj.pendingProjLoansSlotData?, Option.map_eq_none_iff] at hz
      simp only [List.cons_append, absPendingProjInputs, pendingProjShrOnlyInputs_lift3, hz]
      exact (BI.sep_congr_right ih).trans BI.sep_assoc.symm
    | projLoans _ _ _ | projBorrows _ _ _ | pendingProjBorrows _ _ _ | keyPres _ _ _ =>
      exact ih

private theorem absPendingProjInputs_insert_none_lift3 {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] (γt : LLBC.ThreadId) (ctx : NestedResCtx GF)
    {p : AbsProj} (hp : p.pendingProjLoansSlotData? = none) :
    ∀ (a b : List AbsProj) (hvs : List DataVal),
      absPendingProjInputs (GF := GF) γt ctx (p :: (a ++ b)) hvs ⊣⊢
        absPendingProjInputs γt ctx (a ++ p :: b) hvs
  | [], b, hvs => .rfl
  | q :: a', b, hvs => by
    have ih := fun hvs' => absPendingProjInputs_insert_none_lift3 γt ctx hp a' b hvs'
    cases p with
    | pendingProjLoans ℓp τp Rp =>
      simp only [AbsProj.pendingProjLoansSlotData?, Option.map_eq_none_iff] at hp
      cases q with
      | pendingProjLoans ℓq τq Rq =>
        simp only [List.cons_append, absPendingProjInputs, hp]
        cases giveBackDataTy? Rq τq with
        | none =>
          have ih' : pendingProjLoanShrAtom γt ctx ℓp τp Rp ∗ absPendingProjInputs γt ctx (a' ++ b) hvs ⊣⊢
              absPendingProjInputs γt ctx (a' ++ AbsProj.pendingProjLoans ℓp τp Rp :: b) hvs := by
            simpa only [absPendingProjInputs, hp] using ih hvs
          exact BI.sep_left_comm.trans (BI.sep_congr_right ih')
        | some _ =>
          cases hvs with
          | nil =>
            refine ⟨?_, BI.false_elim⟩
            iintro ⟨_, Hf⟩; iexfalso; iexact Hf
          | cons hv hvs' =>
            have ih' : pendingProjLoanShrAtom γt ctx ℓp τp Rp ∗ absPendingProjInputs γt ctx (a' ++ b) hvs' ⊣⊢
                absPendingProjInputs γt ctx (a' ++ AbsProj.pendingProjLoans ℓp τp Rp :: b) hvs' := by
              simpa only [absPendingProjInputs, hp] using ih hvs'
            exact BI.sep_left_comm.trans (BI.sep_congr_right ih')
      | projLoans _ _ _ | projBorrows _ _ _ | pendingProjBorrows _ _ _ | keyPres _ _ _ =>
        exact ih hvs
    | projLoans _ _ _ | projBorrows _ _ _ | pendingProjBorrows _ _ _ | keyPres _ _ _ =>
      cases q with
      | pendingProjLoans ℓq τq Rq =>
        simp only [List.cons_append, absPendingProjInputs]
        cases giveBackDataTy? Rq τq with
        | none => exact BI.sep_congr_right (ih hvs)
        | some _ =>
          cases hvs with
          | nil => exact .rfl
          | cons hv hvs' => exact BI.sep_congr_right (ih hvs')
      | projLoans _ _ _ | projBorrows _ _ _ | pendingProjBorrows _ _ _ | keyPres _ _ _ =>
        exact ih hvs

private theorem absPendingProjInputs_perm_of_data_eq_lift3 {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] (γt : LLBC.ThreadId) (ctx : NestedResCtx GF) :
    ∀ {ps₁ ps₂ : List AbsProj} {hvs : List DataVal},
      ps₁.Perm ps₂ →
      (ps₁.filterMap AbsProj.pendingProjLoansSlotData?).Nodup →
      ps₁.filterMap AbsProj.pendingProjLoansSlotData? = ps₂.filterMap AbsProj.pendingProjLoansSlotData? →
      absPendingProjInputs (GF := GF) γt ctx ps₁ hvs ⊣⊢ absPendingProjInputs γt ctx ps₂ hvs
  | [], ps₂, hvs, hp, _, _ => by obtain rfl := hp.symm.eq_nil; exact .rfl
  | p :: ps, ps₂, hvs, hp, hnd, heq => by
    cases hfp : p.pendingProjLoansSlotData? with
    | none =>
      have hmem : p ∈ ps₂ := hp.mem_iff.mp List.mem_cons_self
      obtain ⟨a, b, rfl⟩ := List.append_of_mem hmem
      have hp' : ps.Perm (a ++ b) := (hp.trans List.perm_middle).cons_inv
      have hnd' : (ps.filterMap AbsProj.pendingProjLoansSlotData?).Nodup := by
        simpa [hfp] using hnd
      have heq' : ps.filterMap AbsProj.pendingProjLoansSlotData? =
          (a ++ b).filterMap AbsProj.pendingProjLoansSlotData? := by
        simpa [List.filterMap_append, hfp] using heq
      have ih := absPendingProjInputs_perm_of_data_eq_lift3 γt ctx (hvs := hvs) hp' hnd' heq'
      have hstep : absPendingProjInputs (GF := GF) γt ctx (p :: ps) hvs ⊣⊢
          absPendingProjInputs γt ctx (p :: (a ++ b)) hvs := by
        cases p with
        | pendingProjLoans ℓ τ R =>
          simp only [AbsProj.pendingProjLoansSlotData?, Option.map_eq_none_iff] at hfp
          simp only [absPendingProjInputs, hfp]; exact BI.sep_congr_right ih
        | projLoans _ _ _ | projBorrows _ _ _ | pendingProjBorrows _ _ _ | keyPres _ _ _ => exact ih
      exact hstep.trans (absPendingProjInputs_insert_none_lift3 γt ctx hfp a b hvs)
    | some s =>
      have hnd' : (s :: ps.filterMap AbsProj.pendingProjLoansSlotData?).Nodup := by
        simpa [hfp] using hnd
      obtain ⟨a, b, rfl, ha⟩ := list_filterMap_eq_split_some_lift3
        AbsProj.pendingProjLoansSlotData? hp hfp hnd' heq
      have hp' : ps.Perm (a ++ b) := (hp.trans List.perm_middle).cons_inv
      have hnd_sub : (ps.filterMap AbsProj.pendingProjLoansSlotData?).Nodup := (List.nodup_cons.mp hnd').2
      have ha_fm : a.filterMap AbsProj.pendingProjLoansSlotData? = [] := by
        rw [List.filterMap_eq_nil_iff]; exact ha
      have heq' : ps.filterMap AbsProj.pendingProjLoansSlotData? =
          (a ++ b).filterMap AbsProj.pendingProjLoansSlotData? := by
        have h1 : (p :: ps).filterMap AbsProj.pendingProjLoansSlotData? =
            s :: ps.filterMap AbsProj.pendingProjLoansSlotData? := by simp [hfp]
        have h2 : (a ++ p :: b).filterMap AbsProj.pendingProjLoansSlotData? =
            s :: b.filterMap AbsProj.pendingProjLoansSlotData? := by
          simp [List.filterMap_append, ha_fm, hfp]
        rw [h1, h2] at heq
        simpa [List.filterMap_append, ha_fm] using (List.cons.inj heq).2
      cases p with
      | projLoans _ _ _ | projBorrows _ _ _ | pendingProjBorrows _ _ _ | keyPres _ _ _ =>
        simp [AbsProj.pendingProjLoansSlotData?] at hfp
      | pendingProjLoans ℓ τ R =>
        simp only [AbsProj.pendingProjLoansSlotData?, Option.map_eq_some_iff] at hfp
        obtain ⟨_, hgb, _⟩ := hfp
        cases hvs with
        | nil =>
          simp only [absPendingProjInputs, hgb]
          have hr := (absPendingProjInputs_split_none_prefix_lift3 γt ctx (a := a) (l := AbsProj.pendingProjLoans ℓ τ R :: b) (hvs := []) ha).trans (by
            simp only [absPendingProjInputs, hgb]
            refine ⟨?_, BI.false_elim⟩
            iintro ⟨_, Hf⟩; iexfalso; iexact Hf)
          exact hr.symm
        | cons hv hvs' =>
          have ih := absPendingProjInputs_perm_of_data_eq_lift3 γt ctx (hvs := hvs') hp' hnd_sub heq'
          simp only [absPendingProjInputs, hgb]
          refine (BI.sep_congr_right (ih.trans (absPendingProjInputs_split_none_prefix_lift3 γt ctx (a := a) (l := b) (hvs := hvs') ha))).trans ?_
          refine BI.sep_left_comm.trans ?_
          simpa only [absPendingProjInputs, hgb] using
            (absPendingProjInputs_split_none_prefix_lift3 γt ctx (a := a) (l := AbsProj.pendingProjLoans ℓ τ R :: b) (hvs := hv :: hvs') ha).symm

private def pendingProjShrOnlyOutputs_lift3 {hlc : HasLC} {GF : BundledGFunctors} [LLBC.Iris.LLBCGS hlc GF]
    (γt : LLBC.ThreadId) (M : CoPset) (ctx : NestedResCtx GF) : List AbsProj → IProp GF
  | [] => iprop(emp)
  | .pendingProjBorrows ℓ τ R :: ps =>
      match giveBackDataTy? R τ with
      | none => iprop(pendingProjBorrowShrAtom γt M ctx ℓ τ R ∗ pendingProjShrOnlyOutputs_lift3 γt M ctx ps)
      | some _ => pendingProjShrOnlyOutputs_lift3 γt M ctx ps
  | _ :: ps => pendingProjShrOnlyOutputs_lift3 γt M ctx ps

private theorem absPendingProjOutputs_split_none_prefix_lift3 {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] (γt : LLBC.ThreadId) (M : CoPset) (ctx : NestedResCtx GF)
    (inTable : List ((SlotKey × DataTy) × DataVal)) :
    ∀ {a l : List AbsProj} {hvs : List DataVal},
      (∀ z ∈ a, z.pendingProjBorrowsSlotData? = none) →
      absPendingProjOutputs (GF := GF) γt M ctx inTable (a ++ l) hvs ⊣⊢
        pendingProjShrOnlyOutputs_lift3 γt M ctx a ∗ absPendingProjOutputs γt M ctx inTable l hvs
  | [], l, hvs, _ => BI.emp_sep.symm
  | z :: a', l, hvs, ha => by
    have ha' : ∀ w ∈ a', w.pendingProjBorrowsSlotData? = none := fun w hw => ha w (List.mem_cons_of_mem _ hw)
    have hz := ha z List.mem_cons_self
    have ih := absPendingProjOutputs_split_none_prefix_lift3 γt M ctx inTable (l := l) (hvs := hvs) ha'
    cases z with
    | pendingProjBorrows ℓ τ R =>
      simp only [AbsProj.pendingProjBorrowsSlotData?, Option.map_eq_none_iff] at hz
      simp only [List.cons_append, absPendingProjOutputs, pendingProjShrOnlyOutputs_lift3, hz]
      exact (BI.sep_congr_right ih).trans BI.sep_assoc.symm
    | projLoans _ _ _ | projBorrows _ _ _ | pendingProjLoans _ _ _ | keyPres _ _ _ =>
      exact ih

private theorem absPendingProjOutputs_insert_none_lift3 {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] (γt : LLBC.ThreadId) (M : CoPset) (ctx : NestedResCtx GF)
    (inTable : List ((SlotKey × DataTy) × DataVal))
    {p : AbsProj} (hp : p.pendingProjBorrowsSlotData? = none) :
    ∀ (a b : List AbsProj) (hvs : List DataVal),
      absPendingProjOutputs (GF := GF) γt M ctx inTable (p :: (a ++ b)) hvs ⊣⊢
        absPendingProjOutputs γt M ctx inTable (a ++ p :: b) hvs
  | [], b, hvs => .rfl
  | q :: a', b, hvs => by
    have ih := fun hvs' => absPendingProjOutputs_insert_none_lift3 γt M ctx inTable hp a' b hvs'
    cases p with
    | pendingProjBorrows ℓp τp Rp =>
      simp only [AbsProj.pendingProjBorrowsSlotData?, Option.map_eq_none_iff] at hp
      cases q with
      | pendingProjBorrows ℓq τq Rq =>
        simp only [List.cons_append, absPendingProjOutputs, hp]
        cases giveBackDataTy? Rq τq with
        | none =>
          have ih' : pendingProjBorrowShrAtom γt M ctx ℓp τp Rp ∗ absPendingProjOutputs γt M ctx inTable (a' ++ b) hvs ⊣⊢
              absPendingProjOutputs γt M ctx inTable (a' ++ AbsProj.pendingProjBorrows ℓp τp Rp :: b) hvs := by
            simpa only [absPendingProjOutputs, hp] using ih hvs
          exact BI.sep_left_comm.trans (BI.sep_congr_right ih')
        | some _ =>
          cases hvs with
          | nil =>
            refine ⟨?_, BI.false_elim⟩
            iintro ⟨_, Hf⟩; iexfalso; iexact Hf
          | cons hv hvs' =>
            have ih' : pendingProjBorrowShrAtom γt M ctx ℓp τp Rp ∗ absPendingProjOutputs γt M ctx inTable (a' ++ b) hvs' ⊣⊢
                absPendingProjOutputs γt M ctx inTable (a' ++ AbsProj.pendingProjBorrows ℓp τp Rp :: b) hvs' := by
              simpa only [absPendingProjOutputs, hp] using ih hvs'
            exact BI.sep_left_comm.trans (BI.sep_congr_right ih')
      | projLoans _ _ _ | projBorrows _ _ _ | pendingProjLoans _ _ _ | keyPres _ _ _ =>
        exact ih hvs
    | projLoans _ _ _ | projBorrows _ _ _ | pendingProjLoans _ _ _ | keyPres _ _ _ =>
      cases q with
      | pendingProjBorrows ℓq τq Rq =>
        simp only [List.cons_append, absPendingProjOutputs]
        cases giveBackDataTy? Rq τq with
        | none => exact BI.sep_congr_right (ih hvs)
        | some _ =>
          cases hvs with
          | nil => exact .rfl
          | cons hv hvs' => exact BI.sep_congr_right (ih hvs')
      | projLoans _ _ _ | projBorrows _ _ _ | pendingProjLoans _ _ _ | keyPres _ _ _ =>
        exact ih hvs

private theorem absPendingProjOutputs_perm_of_data_eq_lift3 {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] (γt : LLBC.ThreadId) (M : CoPset) (ctx : NestedResCtx GF)
    (inTable : List ((SlotKey × DataTy) × DataVal)) :
    ∀ {ps₁ ps₂ : List AbsProj} {hvs : List DataVal},
      ps₁.Perm ps₂ →
      (ps₁.filterMap AbsProj.pendingProjBorrowsSlotData?).Nodup →
      ps₁.filterMap AbsProj.pendingProjBorrowsSlotData? = ps₂.filterMap AbsProj.pendingProjBorrowsSlotData? →
      absPendingProjOutputs (GF := GF) γt M ctx inTable ps₁ hvs ⊣⊢
        absPendingProjOutputs γt M ctx inTable ps₂ hvs
  | [], ps₂, hvs, hp, _, _ => by obtain rfl := hp.symm.eq_nil; exact .rfl
  | p :: ps, ps₂, hvs, hp, hnd, heq => by
    cases hfp : p.pendingProjBorrowsSlotData? with
    | none =>
      have hmem : p ∈ ps₂ := hp.mem_iff.mp List.mem_cons_self
      obtain ⟨a, b, rfl⟩ := List.append_of_mem hmem
      have hp' : ps.Perm (a ++ b) := (hp.trans List.perm_middle).cons_inv
      have hnd' : (ps.filterMap AbsProj.pendingProjBorrowsSlotData?).Nodup := by
        simpa [hfp] using hnd
      have heq' : ps.filterMap AbsProj.pendingProjBorrowsSlotData? =
          (a ++ b).filterMap AbsProj.pendingProjBorrowsSlotData? := by
        simpa [List.filterMap_append, hfp] using heq
      have ih := absPendingProjOutputs_perm_of_data_eq_lift3 γt M ctx inTable (hvs := hvs) hp' hnd' heq'
      have hstep : absPendingProjOutputs (GF := GF) γt M ctx inTable (p :: ps) hvs ⊣⊢
          absPendingProjOutputs γt M ctx inTable (p :: (a ++ b)) hvs := by
        cases p with
        | pendingProjBorrows ℓ τ R =>
          simp only [AbsProj.pendingProjBorrowsSlotData?, Option.map_eq_none_iff] at hfp
          simp only [absPendingProjOutputs, hfp]; exact BI.sep_congr_right ih
        | projLoans _ _ _ | projBorrows _ _ _ | pendingProjLoans _ _ _ | keyPres _ _ _ => exact ih
      exact hstep.trans (absPendingProjOutputs_insert_none_lift3 γt M ctx inTable hfp a b hvs)
    | some s =>
      have hnd' : (s :: ps.filterMap AbsProj.pendingProjBorrowsSlotData?).Nodup := by
        simpa [hfp] using hnd
      obtain ⟨a, b, rfl, ha⟩ := list_filterMap_eq_split_some_lift3
        AbsProj.pendingProjBorrowsSlotData? hp hfp hnd' heq
      have hp' : ps.Perm (a ++ b) := (hp.trans List.perm_middle).cons_inv
      have hnd_sub : (ps.filterMap AbsProj.pendingProjBorrowsSlotData?).Nodup := (List.nodup_cons.mp hnd').2
      have ha_fm : a.filterMap AbsProj.pendingProjBorrowsSlotData? = [] := by
        rw [List.filterMap_eq_nil_iff]; exact ha
      have heq' : ps.filterMap AbsProj.pendingProjBorrowsSlotData? =
          (a ++ b).filterMap AbsProj.pendingProjBorrowsSlotData? := by
        have h1 : (p :: ps).filterMap AbsProj.pendingProjBorrowsSlotData? =
            s :: ps.filterMap AbsProj.pendingProjBorrowsSlotData? := by simp [hfp]
        have h2 : (a ++ p :: b).filterMap AbsProj.pendingProjBorrowsSlotData? =
            s :: b.filterMap AbsProj.pendingProjBorrowsSlotData? := by
          simp [List.filterMap_append, ha_fm, hfp]
        rw [h1, h2] at heq
        simpa [List.filterMap_append, ha_fm] using (List.cons.inj heq).2
      cases p with
      | projLoans _ _ _ | projBorrows _ _ _ | pendingProjLoans _ _ _ | keyPres _ _ _ =>
        simp [AbsProj.pendingProjBorrowsSlotData?] at hfp
      | pendingProjBorrows ℓ τ R =>
        simp only [AbsProj.pendingProjBorrowsSlotData?, Option.map_eq_some_iff] at hfp
        obtain ⟨_, hgb, _⟩ := hfp
        cases hvs with
        | nil =>
          simp only [absPendingProjOutputs, hgb]
          have hr := (absPendingProjOutputs_split_none_prefix_lift3 γt M ctx inTable (a := a) (l := AbsProj.pendingProjBorrows ℓ τ R :: b) (hvs := []) ha).trans (by
            simp only [absPendingProjOutputs, hgb]
            refine ⟨?_, BI.false_elim⟩
            iintro ⟨_, Hf⟩; iexfalso; iexact Hf)
          exact hr.symm
        | cons hv hvs' =>
          have ih := absPendingProjOutputs_perm_of_data_eq_lift3 γt M ctx inTable (hvs := hvs') hp' hnd_sub heq'
          simp only [absPendingProjOutputs, hgb]
          refine (BI.sep_congr_right (ih.trans (absPendingProjOutputs_split_none_prefix_lift3 γt M ctx inTable (a := a) (l := b) (hvs := hvs') ha))).trans ?_
          refine BI.sep_left_comm.trans ?_
          simpa only [absPendingProjOutputs, hgb] using
            (absPendingProjOutputs_split_none_prefix_lift3 γt M ctx inTable (a := a) (l := AbsProj.pendingProjBorrows ℓ τ R :: b) (hvs := hv :: hvs') ha).symm

private theorem list_zip_take_right_lift3 {α β : Type _} :
    ∀ (l₁ : List α) (l₂ : List β) (n : Nat), l₁.length ≤ n → l₁.zip (l₂.take n) = l₁.zip l₂
  | [], _, _, _ => rfl
  | _ :: _, [], _, _ => by simp
  | a :: l₁, b :: l₂, n + 1, hn => by
    simp only [List.take_succ_cons, List.zip_cons_cons]
    exact congrArg _ (list_zip_take_right_lift3 l₁ l₂ n (Nat.le_of_succ_le_succ hn))

private theorem lookupSlotDataVal_swap_blocks_perm_eq_lift3
    {l₁ l₂ p₁ p₂ : List (SlotKey × DataTy)} {hvs : List DataVal}
    (hperm_l : l₁.Perm l₂)
    (hdisj_l : ∀ x ∈ l₂, ∀ y ∈ p₁, x.1 ≠ y.1)
    (hlen : hvs.length = l₂.length + p₂.length) :
    (l₁ ++ p₁).map (lookupSlotDataVal ((l₂ ++ p₂).zip hvs)) =
      l₁.map (lookupSlotDataVal (l₂.zip (hvs.take l₂.length))) ++
      p₁.map (lookupSlotDataVal (p₂.zip (hvs.drop l₂.length))) := by
  have hlen_l : l₂.length = (hvs.take l₂.length).length := by simp [hlen]
  have hzip_split : (l₂ ++ p₂).zip hvs = l₂.zip (hvs.take l₂.length) ++ p₂.zip (hvs.drop l₂.length) := by
    have hz := List.zip_append (r₁ := p₂) (r₂ := hvs.drop l₂.length) hlen_l
    rwa [List.take_append_drop] at hz
  have hfind_in_l : ∀ {xs : List (SlotKey × DataTy)} {vs : List DataVal} {y : SlotKey × DataTy},
      y ∈ xs → vs.length = xs.length →
      ((xs.zip vs).findSome? (fun (e : (SlotKey × DataTy) × DataVal) => if e.1 == y then some e.2 else none)).isSome = true := by
    intro xs vs y hy hvl
    induction xs generalizing vs with
    | nil => cases hy
    | cons x xs ih =>
      cases vs with
      | nil => cases hvl
      | cons v vs' =>
        simp only [List.zip_cons_cons, List.findSome?_cons]
        split
        · rfl
        · rename_i hne
          rcases List.mem_cons.mp hy with rfl | hy'
          · simp at hne
          · exact ih hy' (Nat.succ.inj hvl)
  have hmap_l : l₁.map (lookupSlotDataVal (l₂.zip (hvs.take l₂.length) ++ p₂.zip (hvs.drop l₂.length))) =
      l₁.map (lookupSlotDataVal (l₂.zip (hvs.take l₂.length))) := by
    refine List.map_congr_left fun y hy => ?_
    have hy2 : y ∈ l₂ := hperm_l.subset hy
    have hs := hfind_in_l hy2 hlen_l.symm
    cases hf : (l₂.zip (hvs.take l₂.length)).findSome?
        (fun (e : (SlotKey × DataTy) × DataVal) => if e.1 == y then some e.2 else none) with
    | none => rw [hf] at hs; cases hs
    | some dv =>
      simp only [lookupSlotDataVal, List.findSome?_append, hf, Option.some_or]
  have hmap_p : p₁.map (lookupSlotDataVal (l₂.zip (hvs.take l₂.length) ++ p₂.zip (hvs.drop l₂.length))) =
      p₁.map (lookupSlotDataVal (p₂.zip (hvs.drop l₂.length))) := by
    refine List.map_congr_left fun y hy => ?_
    have hnone : (l₂.zip (hvs.take l₂.length)).findSome?
        (fun e => if e.1 == y then some e.2 else none) = none := by
      rw [List.findSome?_eq_none_iff]
      intro e he
      have hne : e.1 ≠ y := fun h => hdisj_l e.1 (List.of_mem_zip he).1 y hy (congrArg Prod.fst h)
      simp [hne]
    simp only [lookupSlotDataVal, List.findSome?_append, hnone, Option.none_or]
  rw [List.map_append, hzip_split, hmap_l, hmap_p]

private theorem pendingProjShrOnlyInputs_perm_lift3 {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] (γt : LLBC.ThreadId) (ctx : NestedResCtx GF)
    {ps₁ ps₂ : List AbsProj} (hp : ps₁.Perm ps₂) :
    pendingProjShrOnlyInputs_lift3 (GF := GF) γt ctx ps₁ ⊣⊢
      pendingProjShrOnlyInputs_lift3 γt ctx ps₂ := by
  induction hp with
  | nil => exact .rfl
  | cons p _ ih =>
    cases p with
    | pendingProjLoans ℓ τ R =>
      dsimp only [pendingProjShrOnlyInputs_lift3]
      cases giveBackDataTy? R τ
      · exact BI.sep_congr_right ih
      · exact ih
    | _ => exact ih
  | swap x y ps =>
    cases x <;> cases y <;> simp only [pendingProjShrOnlyInputs_lift3]
    all_goals repeat (first | split | exact .rfl | exact BI.sep_left_comm)
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂

private theorem pendingProjShrOnlyOutputs_perm_lift3 {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] (γt : LLBC.ThreadId) (M : CoPset) (ctx : NestedResCtx GF)
    {ps₁ ps₂ : List AbsProj} (hp : ps₁.Perm ps₂) :
    pendingProjShrOnlyOutputs_lift3 (GF := GF) γt M ctx ps₁ ⊣⊢
      pendingProjShrOnlyOutputs_lift3 γt M ctx ps₂ := by
  induction hp with
  | nil => exact .rfl
  | cons p _ ih =>
    cases p with
    | pendingProjBorrows ℓ τ R =>
      dsimp only [pendingProjShrOnlyOutputs_lift3]
      cases giveBackDataTy? R τ
      · exact BI.sep_congr_right ih
      · exact ih
    | _ => exact ih
  | swap x y ps =>
    cases x <;> cases y <;> simp only [pendingProjShrOnlyOutputs_lift3]
    all_goals repeat (first | split | exact .rfl | exact BI.sep_left_comm)
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂

private def pendingLoansTyped_lift3 (ps : List AbsProj) :
    List (SlotKey × DataTy × Loan × Ty × List RegionVar) :=
  ps.filterMap fun p => match p with
    | .pendingProjLoans ℓ τ R => (giveBackDataTy? R τ).map fun dty => (.pending ℓ R, dty, ℓ, τ, R)
    | _ => none

private def pendingBorrowsTyped_lift3 (ps : List AbsProj) :
    List (SlotKey × DataTy × Loan × Ty × List RegionVar) :=
  ps.filterMap fun p => match p with
    | .pendingProjBorrows ℓ τ R => (giveBackDataTy? R τ).map fun dty => (.pending ℓ R, dty, ℓ, τ, R)
    | _ => none

private theorem pendingLoansTyped_keys_lift3 (ps : List AbsProj) :
    (pendingLoansTyped_lift3 ps).map projKeyOf_lift = ps.filterMap AbsProj.pendingProjLoansSlotData? := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    cases p with
    | pendingProjLoans ℓ τ R =>
      dsimp only [pendingLoansTyped_lift3, List.filterMap_cons, AbsProj.pendingProjLoansSlotData?]
      cases giveBackDataTy? R τ <;> simp [pendingLoansTyped_lift3, projKeyOf_lift] at ih ⊢ <;> exact ih
    | _ => exact ih

private theorem pendingBorrowsTyped_keys_lift3 (ps : List AbsProj) :
    (pendingBorrowsTyped_lift3 ps).map projKeyOf_lift = ps.filterMap AbsProj.pendingProjBorrowsSlotData? := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    cases p with
    | pendingProjBorrows ℓ τ R =>
      dsimp only [pendingBorrowsTyped_lift3, List.filterMap_cons, AbsProj.pendingProjBorrowsSlotData?]
      cases giveBackDataTy? R τ <;> simp [pendingBorrowsTyped_lift3, projKeyOf_lift] at ih ⊢ <;> exact ih
    | _ => exact ih

private theorem absPendingProjInputs_eq_sep_lift3 {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] (γt : LLBC.ThreadId) (ctx : NestedResCtx GF) :
    ∀ (ps : List AbsProj) (hvs : List DataVal),
      absPendingProjInputs (GF := GF) γt ctx ps hvs ⊣⊢
        pendingProjShrOnlyInputs_lift3 γt ctx ps ∗
        projSlotSep_lift (fun x hv => pendingProjLoanAtom γt ctx x.2.2.1 x.2.2.2.1 x.2.2.2.2 hv)
          (pendingLoansTyped_lift3 ps) hvs
  | [], hvs => by
    cases hvs with
    | nil => exact BI.emp_sep.symm
    | cons _ _ =>
      dsimp only [absPendingProjInputs, pendingProjShrOnlyInputs_lift3, pendingLoansTyped_lift3,
        List.filterMap_nil, projSlotSep_lift]
      exact ⟨BI.false_elim, by iintro ⟨_, Hf⟩; iexact Hf⟩
  | p :: ps, hvs => by
    cases p with
    | pendingProjLoans ℓ τ R =>
      dsimp only [absPendingProjInputs, pendingProjShrOnlyInputs_lift3, pendingLoansTyped_lift3,
        List.filterMap_cons]
      cases hgb : giveBackDataTy? R τ with
      | none =>
        have ih := absPendingProjInputs_eq_sep_lift3 γt ctx ps hvs
        exact (BI.sep_congr_right ih).trans BI.sep_assoc.symm
      | some dty =>
        cases hvs with
        | nil =>
          simp only [Option.map_some, projSlotSep_lift]
          exact ⟨BI.false_elim, by iintro ⟨_, Hf⟩; iexact Hf⟩
        | cons hv hvs' =>
          have ih := absPendingProjInputs_eq_sep_lift3 γt ctx ps hvs'
          dsimp only [projSlotSep_lift]
          exact (BI.sep_congr_right ih).trans BI.sep_left_comm
    | projLoans _ _ _ | projBorrows _ _ _ | pendingProjBorrows _ _ _ | keyPres _ _ _ =>
      exact absPendingProjInputs_eq_sep_lift3 γt ctx ps hvs

private theorem absPendingProjOutputs_eq_sep_lift3 {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] (γt : LLBC.ThreadId) (M : CoPset) (ctx : NestedResCtx GF)
    (inTable : List ((SlotKey × DataTy) × DataVal)) :
    ∀ (ps : List AbsProj) (hvs : List DataVal),
      absPendingProjOutputs (GF := GF) γt M ctx inTable ps hvs ⊣⊢
        pendingProjShrOnlyOutputs_lift3 γt M ctx ps ∗
        projSlotSep_lift (fun x hv =>
          pendingProjBorrowAtom γt M ctx x.2.2.1 x.2.2.2.1 x.2.2.2.2
            (lookupPendingLoanInVal ctx inTable x.2.2.1 x.2.2.2.1) hv)
          (pendingBorrowsTyped_lift3 ps) hvs
  | [], hvs => by
    cases hvs with
    | nil => exact BI.emp_sep.symm
    | cons _ _ =>
      dsimp only [absPendingProjOutputs, pendingProjShrOnlyOutputs_lift3, pendingBorrowsTyped_lift3,
        List.filterMap_nil, projSlotSep_lift]
      exact ⟨BI.false_elim, by iintro ⟨_, Hf⟩; iexact Hf⟩
  | p :: ps, hvs => by
    cases p with
    | pendingProjBorrows ℓ τ R =>
      dsimp only [absPendingProjOutputs, pendingProjShrOnlyOutputs_lift3, pendingBorrowsTyped_lift3,
        List.filterMap_cons]
      cases hgb : giveBackDataTy? R τ with
      | none =>
        have ih := absPendingProjOutputs_eq_sep_lift3 γt M ctx inTable ps hvs
        exact (BI.sep_congr_right ih).trans BI.sep_assoc.symm
      | some dty =>
        cases hvs with
        | nil =>
          simp only [Option.map_some, projSlotSep_lift]
          exact ⟨BI.false_elim, by iintro ⟨_, Hf⟩; iexact Hf⟩
        | cons hv hvs' =>
          have ih := absPendingProjOutputs_eq_sep_lift3 γt M ctx inTable ps hvs'
          dsimp only [projSlotSep_lift]
          exact (BI.sep_congr_right ih).trans BI.sep_left_comm
    | projLoans _ _ _ | projBorrows _ _ _ | pendingProjLoans _ _ _ | keyPres _ _ _ =>
      exact absPendingProjOutputs_eq_sep_lift3 γt M ctx inTable ps hvs

private theorem absPendingProjInputs_perm_lift3 {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] (γt : LLBC.ThreadId) (ctx : NestedResCtx GF)
    {ps₁ ps₂ : List AbsProj} {hvs : List DataVal}
    (hp : ps₁.Perm ps₂) (hnd : (ps₂.filterMap AbsProj.pendingProjLoansSlotData?).Nodup)
    (hlen : hvs.length = (ps₂.filterMap AbsProj.pendingProjLoansSlotData?).length) :
    absPendingProjInputs (GF := GF) γt ctx ps₂ hvs ⊢
      absPendingProjInputs γt ctx ps₁
        ((ps₁.filterMap AbsProj.pendingProjLoansSlotData?).map
          (lookupSlotDataVal ((ps₂.filterMap AbsProj.pendingProjLoansSlotData?).zip hvs))) := by
  refine (absPendingProjInputs_eq_sep_lift3 γt ctx ps₂ hvs).1.trans ?_
  refine (BI.sep_mono (pendingProjShrOnlyInputs_perm_lift3 γt ctx hp.symm).1 ?_).trans
    (absPendingProjInputs_eq_sep_lift3 γt ctx ps₁ _).2
  have hp_t : (pendingLoansTyped_lift3 ps₁).Perm (pendingLoansTyped_lift3 ps₂) := hp.filterMap _
  have hnd_t : ((pendingLoansTyped_lift3 ps₂).map projKeyOf_lift).Nodup := by
    rw [pendingLoansTyped_keys_lift3]; exact hnd
  have hlen_t : hvs.length = (pendingLoansTyped_lift3 ps₂).length := by
    rw [hlen, ← pendingLoansTyped_keys_lift3, List.length_map]
  have hperm := projSlotSep_perm_lift
    (fun x hv => pendingProjLoanAtom (GF := GF) γt ctx x.2.2.1 x.2.2.2.1 x.2.2.2.2 hv)
    hp_t hnd_t hlen_t
  rwa [pendingLoansTyped_keys_lift3, pendingLoansTyped_keys_lift3] at hperm

private theorem absPendingProjOutputs_perm_lift3 {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] (γt : LLBC.ThreadId) (M : CoPset) (ctx : NestedResCtx GF)
    (inTable : List ((SlotKey × DataTy) × DataVal))
    {ps₁ ps₂ : List AbsProj} {hvs : List DataVal}
    (hp : ps₁.Perm ps₂) (hnd : (ps₂.filterMap AbsProj.pendingProjBorrowsSlotData?).Nodup)
    (hlen : hvs.length = (ps₂.filterMap AbsProj.pendingProjBorrowsSlotData?).length) :
    absPendingProjOutputs (GF := GF) γt M ctx inTable ps₂ hvs ⊢
      absPendingProjOutputs γt M ctx inTable ps₁
        ((ps₁.filterMap AbsProj.pendingProjBorrowsSlotData?).map
          (lookupSlotDataVal ((ps₂.filterMap AbsProj.pendingProjBorrowsSlotData?).zip hvs))) := by
  refine (absPendingProjOutputs_eq_sep_lift3 γt M ctx inTable ps₂ hvs).1.trans ?_
  refine (BI.sep_mono (pendingProjShrOnlyOutputs_perm_lift3 γt M ctx hp.symm).1 ?_).trans
    (absPendingProjOutputs_eq_sep_lift3 γt M ctx inTable ps₁ _).2
  have hp_t : (pendingBorrowsTyped_lift3 ps₁).Perm (pendingBorrowsTyped_lift3 ps₂) := hp.filterMap _
  have hnd_t : ((pendingBorrowsTyped_lift3 ps₂).map projKeyOf_lift).Nodup := by
    rw [pendingBorrowsTyped_keys_lift3]; exact hnd
  have hlen_t : hvs.length = (pendingBorrowsTyped_lift3 ps₂).length := by
    rw [hlen, ← pendingBorrowsTyped_keys_lift3, List.length_map]
  have hperm := projSlotSep_perm_lift
    (fun x hv => pendingProjBorrowAtom (GF := GF) γt M ctx x.2.2.1 x.2.2.2.1 x.2.2.2.2
      (lookupPendingLoanInVal ctx inTable x.2.2.1 x.2.2.2.1) hv)
    hp_t hnd_t hlen_t
  rwa [pendingBorrowsTyped_keys_lift3, pendingBorrowsTyped_keys_lift3] at hperm

private theorem ownAbsEntryNested_absPermProjs_lift {hlc : HasLC} {GF : BundledGFunctors}
    {Eff : LeanDev.ITree.Effect} [LLBC.Iris.LLBCGS hlc GF]
    [LeanDev.ITree.Iris.HasMagicSpecs GF Eff]
    {γt : LLBC.ThreadId} {M : CoPset} {L : Loan → LLBC.Loan} {S : ShrCtx} {S_sym : SymCtx} {ρ : SemEnv Eff}
    {ctx : NestedResCtx GF} (hctx : UniversalNestedCtxWF ctx) {q_req f_out : FracMap}
    {A : RegionAbs} {projs' : List AbsProj}
    {extraOuts extraIn : List (AbsId × (List DataVal → IProp GF))}
    (hperm : A.projs.Perm projs')
    (huniqKp : AbsProj.hasUniqueKeyPresLoans A.projs = Bool.true)
    (hnd_in_A : A.inSlotData.Nodup)
    (hnd_out_A : A.outSlotData.Nodup)
    (hnd_pendIn : A.pendingProjLoansData.Nodup)
    (hnd_pendOut : A.pendingProjBorrowsData.Nodup)
    {v_back : BackClosure Eff} (hvb_look : ρ.getBack A.absId = some v_back) :
    let A' : RegionAbs := { A with projs := projs' }
    let inSlots := A.inSlotData ++ A.pendingProjLoansData
    let inSlots' := A'.inSlotData ++ A'.pendingProjLoansData
    let outSlots := A.outSlotData ++ A.pendingProjBorrowsData
    let outSlots' := A'.outSlotData ++ A'.pendingProjBorrowsData
    let v_back' : BackClosure Eff := fun inVals' =>
      let inTable' := inSlots'.zip inVals'
      let argsForA := inSlots.map (lookupSlotDataVal inTable') ++ inVals'.drop inSlots'.length
      LeanDev.ITree.ITree.bind (v_back argsForA) fun outVals =>
        let outTable := outSlots.zip outVals
        LeanDev.ITree.ITree.ret (outSlots'.map (lookupSlotDataVal outTable) ++ outVals.drop outSlots.length)
    let ρ' := ρ.setBack A.absId v_back'
    OwnAbsEntryNested (GF := GF) γt M L S S_sym ρ ctx q_req f_out A extraOuts extraIn ⊢
      OwnAbsEntryNested γt M L S S_sym ρ' ctx q_req f_out A' extraOuts extraIn := by
  intro A' inSlots inSlots' outSlots outSlots' v_back' ρ'
  have hnd_in_parts := List.nodup_append.mp hnd_in_A
  have hnd_out_parts := List.nodup_append.mp hnd_out_A
  have hnd_lm_slots : (A.loansMutData.map (fun (ℓ, τ) => (SlotKey.loan ℓ, τ))).Nodup := hnd_in_parts.1
  have hnd_bm_slots : (A.borrowsMutData.map (fun (ℓ, τ) => (SlotKey.loan ℓ, τ))).Nodup := hnd_out_parts.1
  have hnd_pl_A : A.projLoansData.Nodup := hnd_in_parts.2.1
  have hnd_pb_A : A.projBorrowsData.Nodup := hnd_out_parts.2.1
  have hperm_pl : A.projLoansData.Perm A'.projLoansData := hperm.filterMap _
  have hperm_pb : A'.projBorrowsData.Perm A.projBorrowsData := hperm.symm.filterMap _
  have hperm_ppl : A.pendingProjLoansData.Perm A'.pendingProjLoansData := hperm.filterMap _
  have hperm_ppb : A'.pendingProjBorrowsData.Perm A.pendingProjBorrowsData := hperm.symm.filterMap _
  have hnd_pl_A' : A'.projLoansData.Nodup := hperm_pl.nodup_iff.mp hnd_pl_A
  have hnd_ppl_A' : A'.pendingProjLoansData.Nodup := hperm_ppl.nodup_iff.mp hnd_pendIn
  have hin_sd_len : A'.inSlotData.length = A.inSlotData.length := by
    simp only [RegionAbs.inSlotData, List.length_append, ← hperm_pl.length_eq]; rfl
  have hout_sd_len : A'.outSlotData.length = A.outSlotData.length := by
    simp only [RegionAbs.outSlotData, List.length_append, hperm_pb.length_eq]; rfl
  have hpl_sp : ∀ (B : RegionAbs) (x : SlotKey × DataTy), x ∈ B.projLoansData → ∃ σ t, x.1 = .symProj σ t := by
    intro B x hx
    obtain ⟨p, _, hp⟩ := List.mem_filterMap.mp hx
    cases p <;> simp [AbsProj.projLoansSlotData?] at hp
    obtain ⟨_, _, rfl⟩ := hp; exact ⟨_, _, rfl⟩
  have hpb_sp : ∀ (B : RegionAbs) (x : SlotKey × DataTy), x ∈ B.projBorrowsData → ∃ σ t, x.1 = .symProj σ t := by
    intro B x hx
    obtain ⟨p, _, hp⟩ := List.mem_filterMap.mp hx
    cases p <;> simp [AbsProj.projBorrowsSlotData?] at hp
    obtain ⟨_, _, rfl⟩ := hp; exact ⟨_, _, rfl⟩
  have hlm_loan : ∀ x ∈ A.loansMutData.map (fun (ℓ, τ) => (SlotKey.loan ℓ, τ)), ∃ ℓ, x.1 = .loan ℓ := by
    intro x hx; obtain ⟨⟨ℓ, _⟩, _, rfl⟩ := List.mem_map.mp hx; exact ⟨ℓ, rfl⟩
  have hbm_loan : ∀ x ∈ A.borrowsMutData.map (fun (ℓ, τ) => (SlotKey.loan ℓ, τ)), ∃ ℓ, x.1 = .loan ℓ := by
    intro x hx; obtain ⟨⟨ℓ, _⟩, _, rfl⟩ := List.mem_map.mp hx; exact ⟨ℓ, rfl⟩
  have hppl_pend : ∀ (B : RegionAbs) (x : SlotKey × DataTy), x ∈ B.pendingProjLoansData → ∃ ℓ R, x.1 = .pending ℓ R := by
    intro B x hx
    obtain ⟨p, _, hp⟩ := List.mem_filterMap.mp hx
    cases p <;> simp [AbsProj.pendingProjLoansSlotData?] at hp
    obtain ⟨_, _, rfl⟩ := hp; exact ⟨_, _, rfl⟩
  have hppb_pend : ∀ (B : RegionAbs) (x : SlotKey × DataTy), x ∈ B.pendingProjBorrowsData → ∃ ℓ R, x.1 = .pending ℓ R := by
    intro B x hx
    obtain ⟨p, _, hp⟩ := List.mem_filterMap.mp hx
    cases p <;> simp [AbsProj.pendingProjBorrowsSlotData?] at hp
    obtain ⟨_, _, rfl⟩ := hp; exact ⟨_, _, rfl⟩
  have hdisj_in_pend : ∀ (B₁ B₂ : RegionAbs) x, x ∈ B₁.inSlotData → ∀ y, y ∈ B₂.pendingProjLoansData → x.1 ≠ y.1 := by
    intro B₁ B₂ x hx y hy heq
    obtain ⟨ℓ, R, hy_p⟩ := hppl_pend B₂ y hy
    rw [RegionAbs.inSlotData, List.mem_append] at hx
    rcases hx with hm | hp
    · obtain ⟨⟨_, _⟩, _, hlm⟩ := List.mem_map.mp hm; rw [← hlm, hy_p] at heq; cases heq
    · obtain ⟨_, _, hsp⟩ := hpl_sp B₁ x hp; rw [hsp, hy_p] at heq; cases heq
  have hdisj_out_pend : ∀ (B₁ B₂ : RegionAbs) x, x ∈ B₁.outSlotData → ∀ y, y ∈ B₂.pendingProjBorrowsData → x.1 ≠ y.1 := by
    intro B₁ B₂ x hx y hy heq
    obtain ⟨ℓ, R, hy_p⟩ := hppb_pend B₂ y hy
    rw [RegionAbs.outSlotData, List.mem_append] at hx
    rcases hx with hm | hp
    · obtain ⟨⟨_, _⟩, _, hlm⟩ := List.mem_map.mp hm; rw [← hlm, hy_p] at heq; cases heq
    · obtain ⟨_, _, hsp⟩ := hpb_sp B₁ x hp; rw [hsp, hy_p] at heq; cases heq
  have hmut_len : A'.numLoansMut = A.numLoansMut := rfl
  have hbor_len : A'.numBorrowsMut = A.numBorrowsMut := rfl
  have hin_len : A'.numInSlots = A.numInSlots := by
    rw [RegionAbs.numInSlots_eq, RegionAbs.numInSlots_eq]
    exact congrArg (A.numLoansMut + ·) hperm_pl.length_eq.symm
  have hout_len : A'.numOutSlots = A.numOutSlots := by
    rw [RegionAbs.numOutSlots_eq, RegionAbs.numOutSlots_eq]
    exact congrArg (A.numBorrowsMut + ·) hperm_pb.length_eq
  have hmut_tys : regionAbsLoanMutTys A' = regionAbsLoanMutTys A := rfl
  have hbor_tys : regionAbsBorrowMutTys A' = regionAbsBorrowMutTys A := rfl
  have hkp_eq : ∀ p ∈ regionAbsBorrowMutTys A,
      absProjKeyPresFor? p.1 A.projs = absProjKeyPresFor? p.1 projs' := fun p _ =>
    (absProjKeyPresFor?_perm_of_hasUniqueKeyPresLoans_lift hperm huniqKp p.1).symm
  have hinSlots_len : inSlots'.length = inSlots.length := by
    simp only [inSlots, inSlots', List.length_append, hin_sd_len, hperm_ppl.length_eq]
  have houtSlots_len : outSlots'.length = outSlots.length := by
    simp only [outSlots, outSlots', List.length_append, hout_sd_len, hperm_ppb.length_eq]
  have hall_in_eq : (A'.allInSlotData ctx.childTys).length = (A.allInSlotData ctx.childTys).length := by
    rw [RegionAbs.allInSlotData, RegionAbs.allInSlotData]
    simp only [List.length_append, hin_sd_len, hperm_ppl.length_eq]; rfl
  have hall_out_eq : A'.allOutSlotData.length = A.allOutSlotData.length := by
    rw [RegionAbs.allOutSlotData, RegionAbs.allOutSlotData,
      @List.length_append _ A'.outSlotData,
      @List.length_append _ A.outSlotData,
      hout_sd_len, hperm_ppb.length_eq]
  have hnumLoans_eq : A.numLoansMut = A.numLoansMutI := by
    simp [RegionAbs.numLoansMut, RegionAbs.numLoansMutI, RegionAbs.loansMutI, List.length_flatMap]
  have hnumBorrows_eq : A.numBorrowsMut = A.numBorrowsMutI := by
    simp [RegionAbs.numBorrowsMut, RegionAbs.numBorrowsMutI, RegionAbs.borrowsMutI, List.length_flatMap]
  dsimp only [OwnAbsEntryNested, InterpAbsNested]
  iintro ⟨#HagA, %v_back₀, %rawHeld, %appliedTable, %projShrHeld, %projMutHeld, %resHeld,
    ⟨%hvb, %hq_req, %hdisj, %hexIn⟩, Hraw, Hpsh, Hpmh, Hres, %hf_out, Hboth⟩
  have hvb_eq : v_back₀ = v_back := Option.some.inj (hvb.symm.trans hvb_look)
  subst hvb_eq
  isplitl []; · iexact HagA
  iexists v_back', rawHeld, appliedTable, projShrHeld, projMutHeld, resHeld
  isplitl []
  · ipureintro; exact ⟨by simp [A', ρ'], hq_req, hdisj, hexIn⟩
  iframe Hraw Hpsh Hpmh Hres
  isplitl []; · ipureintro; exact hf_out
  isplit
  · icases BI.and_elim_l $$ Hboth with Hrel
    iintro %hp %ls_in %hnd_ls Hshr Hraw' Hpsh' Hpsi Hpend_s Hch_s
    ihave Hpsi0 := absProjShrInputs_perm_lift hperm.symm $$ Hpsi
    ihave Hpend_s0 := (absPendingProjShrInputs_perm_lift3 γt ctx hperm.symm).mp $$ Hpend_s
    imod Hrel $$ %hp %ls_in %hnd_ls Hshr Hraw' Hpsh' Hpsi0 Hpend_s0 Hch_s with
      ⟨%ls_out, %hls_out, Hshr_out, Hpso, Hpend_so⟩
    imodintro; iexists ls_out
    isplitl []; · ipureintro; exact hls_out
    iframe Hshr_out
    isplitl [Hpso]; · iapply (absProjShrOutputs_perm_lift hperm) $$ Hpso
    · iapply (absPendingProjShrOutputs_perm_lift3 γt M ctx hperm).mp $$ Hpend_so
  · icases BI.and_elim_r $$ Hboth with Hfun
    iintro %allIns %nestedIns %Φ_panic %Ψ %ls_in ⟨%hlen, %hnd_ls, %hcov_in⟩
      Hwp Hmut Hpmi Hpend Hch Hpmh' Hres' HexIn Hshr Hraw' Hpsh' Hpsi
    have hmutI : A'.numLoansMutI = A.numLoansMutI := rfl
    have hl_eq : A'.loansMutData = A.loansMutData := rfl
    have hb_eq : A'.borrowsMutData = A.borrowsMutData := rfl
    have hmut_len' : A'.numLoansMut = (A.loansMutData.map (fun (ℓ, τ) => (SlotKey.loan ℓ, τ))).length := by
      rw [List.length_map, RegionAbs.loansMutData_length]; rfl
    have hbor_len' : A.numBorrowsMut = (A.borrowsMutData.map (fun (ℓ, τ) => (SlotKey.loan ℓ, τ))).length := by
      rw [List.length_map, RegionAbs.borrowsMutData_length]
    have hinSlots'_le : inSlots'.length ≤ allIns.length := by
      rw [hlen, RegionAbs.allInSlotData]; simp only [inSlots', List.length_append]; omega
    let inDir := allIns.take inSlots'.length
    let inTail := allIns.drop inSlots'.length
    have hlen_dir : inDir.length = inSlots'.length := List.length_take_of_le hinSlots'_le
    let inDir_dir := inDir.take A'.inSlotData.length
    let inDir_pend := inDir.drop A'.inSlotData.length
    have hA'_in_le_inDir : A'.inSlotData.length ≤ inDir.length := by
      rw [hlen_dir]; simp only [inSlots', List.length_append]; exact Nat.le_add_right _ _
    have hlen_inDir_dir : inDir_dir.length = A'.inSlotData.length := List.length_take_of_le hA'_in_le_inDir
    have hlen_in : inDir_dir.length = (A.loansMutData.map (fun (ℓ, τ) => (SlotKey.loan ℓ, τ))).length + A'.projLoansData.length := by
      simpa [RegionAbs.inSlotData, RegionAbs.loansMutData_length, RegionAbs.numInSlots,
        RegionAbs.inSlotData_length, hmutI, A'] using hlen_inDir_dir
    have hlen_inDir_pend : inDir_pend.length = A'.pendingProjLoansData.length := by
      dsimp only [inDir_pend]; rw [List.length_drop, hlen_dir]; simp only [inSlots', List.length_append]; omega
    have hzip_inSlots : inSlots'.zip allIns = inSlots'.zip inDir :=
      (list_zip_take_right_lift3 inSlots' allIns inSlots'.length (Nat.le_refl _)).symm
    have hperm_in_A : A.inSlotData.Perm A'.inSlotData := List.Perm.append .rfl hperm_pl
    have hargs_split : inSlots.map (lookupSlotDataVal (inSlots'.zip allIns)) =
        A.inSlotData.map (lookupSlotDataVal (A'.inSlotData.zip inDir_dir)) ++
        A.pendingProjLoansData.map (lookupSlotDataVal (A'.pendingProjLoansData.zip inDir_pend)) := by
      rw [hzip_inSlots]
      exact lookupSlotDataVal_swap_blocks_perm_eq_lift3 hperm_in_A (hdisj_in_pend A' A)
        (by rw [hlen_dir]; simp only [inSlots', List.length_append])
    have hargs_dir_eq : A.inSlotData.map (lookupSlotDataVal (A'.inSlotData.zip inDir_dir)) =
        inDir_dir.take A'.numLoansMut ++ A.projLoansData.map (lookupSlotDataVal (A'.projLoansData.zip (inDir_dir.drop A'.numLoansMut))) := by
      rw [RegionAbs.inSlotData, RegionAbs.inSlotData, hl_eq,
        lookupSlotDataVal_loans_proj_perm_eq_lift hnd_lm_slots hlm_loan (hpl_sp A) hlen_in, hmut_len']
    have hlen_take_in' : (inDir_dir.take A'.numLoansMut).length = A'.numLoansMut := by
      rw [List.length_take_of_le]; rw [hlen_in, hmut_len']; exact Nat.le_add_right _ _
    have hlen_take_in : (inDir_dir.take A'.numLoansMut).length = A.numLoansMut := hlen_take_in'.trans hmut_len
    have hlen_drop_in : (inDir_dir.drop A'.numLoansMut).length = A'.projLoansData.length := by
      rw [List.length_drop, hlen_in, hmut_len']; omega
    have hin_le_inSlots' : A'.inSlotData.length ≤ inSlots'.length := by
      simp only [inSlots', List.length_append]; omega
    have hmut_le_in : A'.numLoansMut ≤ A'.inSlotData.length := by
      rw [← hlen_inDir_dir, hlen_in, ← hmut_len']; exact Nat.le_add_right _ _
    have htake_dir_mut : inDir_dir.take A'.numLoansMut = allIns.take A'.numLoansMut := by
      dsimp only [inDir_dir, inDir]
      rw [List.take_take, Nat.min_eq_left hmut_le_in,
        List.take_take, Nat.min_eq_left (Nat.le_trans hmut_le_in hin_le_inSlots')]
    have hdrop_dir_mut : inDir_dir.drop A'.numLoansMut = (allIns.drop A'.numLoansMut).take A'.projLoansData.length := by
      dsimp only [inDir_dir, inDir]
      rw [List.take_take, Nat.min_eq_left hin_le_inSlots', List.drop_take]
      have hsub : A'.inSlotData.length - A'.numLoansMut = A'.projLoansData.length := by
        rw [← hlen_inDir_dir, hlen_in, ← hmut_len']; omega
      rw [hsub]
    have hpend_dir_eq : inDir_pend = (allIns.drop A'.numInSlots).take A'.pendingProjLoansData.length := by
      have hin_A' : A'.numInSlots = A'.inSlotData.length := by
        rw [RegionAbs.numInSlots_eq, RegionAbs.inSlotData_length]
        exact congrArg (· + A'.projLoansData.length) hnumLoans_eq
      dsimp only [inDir_pend, inDir]
      rw [hin_A', List.drop_take]
      have hsub : inSlots'.length - A'.inSlotData.length = A'.pendingProjLoansData.length := by
        simp only [inSlots', List.length_append]; omega
      rw [hsub]
    let argsForA := inSlots.map (lookupSlotDataVal (inSlots'.zip allIns)) ++ inTail
    have hargs_pend_vals_len : (A.pendingProjLoansData.map (lookupSlotDataVal (A'.pendingProjLoansData.zip inDir_pend))).length =
        A.pendingProjLoansData.length := List.length_map ..
    have hargs_dir_len : (A.inSlotData.map (lookupSlotDataVal (A'.inSlotData.zip inDir_dir))).length = A.inSlotData.length :=
      List.length_map ..
    have hargs_inSlots_len : (inSlots.map (lookupSlotDataVal (inSlots'.zip allIns))).length = inSlots.length :=
      List.length_map ..
    have hargs_len : argsForA.length = (A.allInSlotData ctx.childTys).length := by
      have h1 : allIns.length = inSlots'.length + inTail.length := by
        dsimp only [inTail]; rw [List.length_drop]; omega
      rw [hlen, RegionAbs.allInSlotData] at h1
      dsimp only [argsForA]
      rw [List.length_append, hargs_inSlots_len, RegionAbs.allInSlotData]
      simp only [inSlots', inSlots, List.length_append] at h1 ⊢
      have hch_len : (A'.childOutSlotData ctx.childTys).length = (A.childOutSlotData ctx.childTys).length := by
        rw [RegionAbs.childOutSlotData_length, RegionAbs.childOutSlotData_length]
      omega
    have htake_args : argsForA.take A.numLoansMut = allIns.take A'.numLoansMut := by
      dsimp only [argsForA]; rw [hargs_split, List.append_assoc, hargs_dir_eq, List.append_assoc,
        ← htake_dir_mut, ← hlen_take_in]
      exact List.take_left
    have hdrop_args : argsForA.drop A.numLoansMut =
        A.projLoansData.map (lookupSlotDataVal (A'.projLoansData.zip (inDir_dir.drop A'.numLoansMut))) ++
        (A.pendingProjLoansData.map (lookupSlotDataVal (A'.pendingProjLoansData.zip inDir_pend)) ++ inTail) := by
      dsimp only [argsForA]; rw [hargs_split, List.append_assoc, hargs_dir_eq, List.append_assoc, ← hlen_take_in]
      exact List.drop_left
    have hdrop_args_nout : argsForA.drop A.numInSlots =
        A.pendingProjLoansData.map (lookupSlotDataVal (A'.pendingProjLoansData.zip inDir_pend)) ++ inTail := by
      have hin_A : A.numInSlots = A.inSlotData.length := by
        rw [RegionAbs.numInSlots_eq, RegionAbs.inSlotData_length, hnumLoans_eq]; rfl
      dsimp only [argsForA]; rw [hargs_split, List.append_assoc, hin_A, ← hargs_dir_len]; exact List.drop_left
    have hdrop_new_nout : allIns.drop A'.numInSlots = inDir_pend ++ inTail := by
      have hin_A' : A'.numInSlots = A'.inSlotData.length := by
        rw [RegionAbs.numInSlots_eq, RegionAbs.inSlotData_length]
        exact congrArg (· + A'.projLoansData.length) hnumLoans_eq
      dsimp only [inDir_pend, inDir]
      calc allIns.drop A'.numInSlots
          = (allIns.take inSlots'.length ++ inTail).drop A'.numInSlots := by rw [List.take_append_drop]
        _ = (allIns.take inSlots'.length).drop A'.inSlotData.length ++ inTail := by
            rw [hin_A', List.drop_append_of_le_length (by rw [hlen_dir]; simp [inSlots'])]
    have hno_ch : ∀ B : RegionAbs, ∀ ts : List DataVal, ∀ y ∈ (B.inSlotData ++ B.pendingProjLoansData).zip ts,
        ∀ cid' i', y.1.1 ≠ .childOut cid' i' := by
      intro B ts y hy cid' i' heq
      have hy1 : y.1 ∈ B.inSlotData ++ B.pendingProjLoansData := (List.of_mem_zip hy).1
      rw [List.mem_append, RegionAbs.inSlotData, List.mem_append] at hy1
      rcases hy1 with (hm | hp) | hpp
      · obtain ⟨⟨ℓ, _⟩, _, hlm⟩ := List.mem_map.mp hm; rw [← hlm] at heq; cases heq
      · obtain ⟨p', _, hp'⟩ := by
          simp only [RegionAbs.projLoansData, List.mem_filterMap] at hp; exact hp
        cases p' <;> simp only [AbsProj.projLoansSlotData?, Option.map_eq_some_iff] at hp'
        · obtain ⟨_, _, hp''⟩ := hp'; exact absurd (heq ▸ congrArg Prod.fst hp''.symm) (by simp)
        all_goals contradiction
      · obtain ⟨ℓ, R, hppl⟩ := hppl_pend B y.1 hpp
        rw [hppl] at heq; cases heq
    have htable_lk : ∀ cid i dty,
        lookupSlotDataVal (appliedTable ++ (A'.allInSlotData ctx.childTys).zip allIns) (.childOut cid i, dty) =
          lookupSlotDataVal (appliedTable ++ (A.allInSlotData ctx.childTys).zip argsForA) (.childOut cid i, dty) := by
      intro cid i dty
      have hzipA' : (A'.allInSlotData ctx.childTys).zip allIns =
          inSlots'.zip inDir ++ (A'.childOutSlotData ctx.childTys).zip inTail := by
        have hall_eq : allIns = inDir ++ inTail := (List.take_append_drop _ _).symm
        dsimp only [RegionAbs.allInSlotData, inSlots']
        calc ((A'.inSlotData ++ A'.pendingProjLoansData ++ A'.childOutSlotData ctx.childTys).zip allIns)
            = ((A'.inSlotData ++ A'.pendingProjLoansData ++ A'.childOutSlotData ctx.childTys).zip (inDir ++ inTail)) := by
              rw [← hall_eq]
          _ = (A'.inSlotData ++ A'.pendingProjLoansData).zip inDir ++ (A'.childOutSlotData ctx.childTys).zip inTail :=
              List.zip_append hlen_dir.symm
      have hzipA : (A.allInSlotData ctx.childTys).zip argsForA =
          inSlots.zip (inSlots.map (lookupSlotDataVal (inSlots'.zip allIns))) ++
          (A.childOutSlotData ctx.childTys).zip inTail := by
        dsimp only [RegionAbs.allInSlotData, inSlots, argsForA]
        exact List.zip_append hargs_inSlots_len.symm
      have hsub_eq : A'.childOutSlotData ctx.childTys = A.childOutSlotData ctx.childTys := rfl
      rw [hzipA, hzipA', hsub_eq, ← List.append_assoc appliedTable, ← List.append_assoc appliedTable]
      exact lookupSlotDataVal_inSlotData_perm_childOut_lift3
        (inSlots'.zip inDir)
        (inSlots.zip (inSlots.map (lookupSlotDataVal (inSlots'.zip allIns))))
        (hno_ch A' inDir) (hno_ch A _) appliedTable
        ((A.childOutSlotData ctx.childTys).zip inTail) cid i dty
    let Ψ_mid : List DataVal → IProp GF := fun outVals =>
      LeanDev.ITree.Iris.wpMWith (E := Eff) M Φ_panic
        (LeanDev.ITree.ITree.ret (E := LeanDev.ITree.BaseE ⊕ₑ Eff)
          (outSlots'.map (lookupSlotDataVal (outSlots.zip outVals)) ++ outVals.drop outSlots.length)) Ψ
    irevert Hwp
    dsimp only [v_back', LeanDev.ITree.Iris.wpMWith]
    rw [LeanDev.ITree.Iris.wpWith_bind_eq]
    iintro Hwp_old
    ihave Hmut' : absMutLoanInputsNested (GF := GF) γt L (regionAbsLoanMutTys A)
        (argsForA.take A.numLoansMut) nestedIns $$ [Hmut]
    · rw [htake_args, hmut_tys, hmut_len]; iexact Hmut
    ihave Hpmi' : absProjMutInputs (GF := GF) γt S_sym A.projs
        ((argsForA.drop A.numLoansMut).take A.projLoansData.length) $$ [Hpmi]
    · have hlen_pm : (A.projLoansData.map (lookupSlotDataVal (A'.projLoansData.zip (inDir_dir.drop A'.numLoansMut)))).length =
          A.projLoansData.length := List.length_map ..
      rw [hdrop_args, List.take_append_of_le_length (Nat.le_of_eq hlen_pm.symm), List.take_of_length_le (Nat.le_of_eq hlen_pm)]
      rw [absProjMutInputs_eq_projSlotSep_lift, absProjMutInputs_eq_projSlotSep_lift]
      have hp_t : (projLoansTyped_lift A.projs).Perm (projLoansTyped_lift A'.projs) := hperm.filterMap _
      have hnd_t : ((projLoansTyped_lift A'.projs).map projKeyOf_lift).Nodup := by
        rw [projLoansTyped_keys_lift]; exact hnd_pl_A'
      have hlen_t : (inDir_dir.drop A'.numLoansMut).length = (projLoansTyped_lift A'.projs).length := by
        dsimp only [RegionAbs.projLoansData] at hlen_drop_in
        rw [hlen_drop_in, ← (projLoansTyped_keys_lift A'.projs), List.length_map]
      have hperm_call := projSlotSep_perm_lift (fun x hv => projMutAtom (GF := GF) γt S_sym x.2.2.1 x.2.2.2.1 x.2.2.2.2 hv)
        hp_t hnd_t hlen_t
      rw [projLoansTyped_keys_lift, projLoansTyped_keys_lift] at hperm_call
      irevert Hpmi
      rw [show (allIns.drop A'.numLoansMut).take A'.projLoansData.length = inDir_dir.drop A'.numLoansMut from hdrop_dir_mut.symm]
      iintro Hpmi; dsimp only [RegionAbs.projLoansData]
      iapply hperm_call; iexact Hpmi
    ihave Hpend' : absPendingProjInputs (GF := GF) γt ctx A.projs
        ((argsForA.drop A.numInSlots).take A.pendingProjLoansData.length) $$ [Hpend]
    · rw [hdrop_args_nout, List.take_append_of_le_length (Nat.le_of_eq hargs_pend_vals_len.symm),
        List.take_of_length_le (Nat.le_of_eq hargs_pend_vals_len)]
      irevert Hpend
      rw [hdrop_new_nout, List.take_append_of_le_length (Nat.le_of_eq hlen_inDir_pend.symm),
        List.take_of_length_le (Nat.le_of_eq hlen_inDir_pend)]
      iintro Hpend
      dsimp only [RegionAbs.pendingProjLoansData]
      iapply (absPendingProjInputs_perm_lift3 γt ctx hperm hnd_ppl_A' hlen_inDir_pend)
      iexact Hpend
    ihave Hch' : absChildOutInputs (GF := GF) ctx A.waitsOn
        (argsForA.drop (A.numInSlots + A.pendingProjLoansData.length)) $$ [Hch]
    · have hd1 : argsForA.drop (A.numInSlots + A.pendingProjLoansData.length) = inTail := by
        rw [← List.drop_drop, hdrop_args_nout, ← hargs_pend_vals_len]; exact List.drop_left
      have hd2 : allIns.drop (A'.numInSlots + A'.pendingProjLoansData.length) = inTail := by
        rw [← List.drop_drop, hdrop_new_nout, ← hlen_inDir_pend]; exact List.drop_left
      irevert Hch; rw [hd1, hd2]; iintro H; iexact H
    ihave HexIn' : extraInsEval (GF := GF) ctx extraIn
        (appliedTable ++ (A.allInSlotData ctx.childTys).zip argsForA) $$ [HexIn]
    · have hex_eq : extraInsEval (GF := GF) ctx extraIn (appliedTable ++ (A'.allInSlotData ctx.childTys).zip allIns) =
          extraInsEval ctx extraIn (appliedTable ++ (A.allInSlotData ctx.childTys).zip argsForA) := by
        refine extraInsEval_congr_table ctx fun p _ => ?_
        dsimp only [extractChildVals]; refine List.map_congr_left fun x hx => ?_
        obtain ⟨i, _, rfl⟩ := List.mem_mapIdx.mp hx
        exact htable_lk p.1 i _
      rw [← hex_eq]; iexact HexIn
    ihave Hpsi' := absProjShrInputs_perm_lift hperm.symm $$ Hpsi
    imod Hfun $$ %argsForA %nestedIns %Φ_panic %Ψ_mid %ls_in %⟨hargs_len, hnd_ls, hcov_in⟩
        Hwp_old Hmut' Hpmi' Hpend' Hch' Hpmh' Hres' HexIn' Hshr Hraw' Hpsh' Hpsi' with
      ⟨%outVals, %ls_out, ⟨%hlen_out, %hnd_out, %hcov_out⟩, HΨ_mid, Hout, Hpmo, Hpend_out,
        HresLoan, Hrem, Hshr_out, Hpso, Hextra⟩
    have houtSlots_le : outSlots.length ≤ outVals.length := by
      rw [hlen_out, RegionAbs.allOutSlotData]; exact Nat.le_add_right _ _
    let outDir := outVals.take outSlots.length
    let outTail := outVals.drop outSlots.length
    have hlen_outDir : outDir.length = outSlots.length := List.length_take_of_le houtSlots_le
    let outDir_dir := outDir.take A.outSlotData.length
    let outDir_pend := outDir.drop A.outSlotData.length
    have hA_out_le_outDir : A.outSlotData.length ≤ outDir.length := by
      rw [hlen_outDir]; simp only [outSlots, List.length_append]; exact Nat.le_add_right _ _
    have hlen_outDir_dir : outDir_dir.length = A.outSlotData.length := List.length_take_of_le hA_out_le_outDir
    have hlen_out' : outDir_dir.length = (A.borrowsMutData.map (fun (ℓ, τ) => (SlotKey.loan ℓ, τ))).length + A.projBorrowsData.length := by
      simpa [RegionAbs.outSlotData, RegionAbs.borrowsMutData_length, RegionAbs.numOutSlots,
        RegionAbs.outSlotData_length] using hlen_outDir_dir
    have hlen_outDir_pend : outDir_pend.length = A.pendingProjBorrowsData.length := by
      dsimp only [outDir_pend]; rw [List.length_drop, hlen_outDir]; simp only [outSlots, List.length_append]; omega
    have hzip_outSlots : outSlots.zip outVals = outSlots.zip outDir :=
      (list_zip_take_right_lift3 outSlots outVals outSlots.length (Nat.le_refl _)).symm
    have hperm_out_A' : A'.outSlotData.Perm A.outSlotData := List.Perm.append .rfl hperm_pb
    have hret_split : outSlots'.map (lookupSlotDataVal (outSlots.zip outVals)) =
        A'.outSlotData.map (lookupSlotDataVal (A.outSlotData.zip outDir_dir)) ++
        A'.pendingProjBorrowsData.map (lookupSlotDataVal (A.pendingProjBorrowsData.zip outDir_pend)) := by
      rw [hzip_outSlots]
      exact lookupSlotDataVal_swap_blocks_perm_eq_lift3 hperm_out_A' (hdisj_out_pend A A')
        (by rw [hlen_outDir]; simp only [outSlots, List.length_append])
    have hret_dir_eq : A'.outSlotData.map (lookupSlotDataVal (A.outSlotData.zip outDir_dir)) =
        outDir_dir.take A.numBorrowsMut ++ A'.projBorrowsData.map (lookupSlotDataVal (A.projBorrowsData.zip (outDir_dir.drop A.numBorrowsMut))) := by
      rw [RegionAbs.outSlotData, RegionAbs.outSlotData, hb_eq,
        lookupSlotDataVal_loans_proj_perm_eq_lift hnd_bm_slots hbm_loan (hpb_sp A') hlen_out', hbor_len']
    have hlen_take_out : (outDir_dir.take A.numBorrowsMut).length = A'.numBorrowsMut := by
      rw [hbor_len, List.length_take_of_le]
      rw [hlen_out', hbor_len']; exact Nat.le_add_right _ _
    have hlen_drop_out : (outDir_dir.drop A.numBorrowsMut).length = A.projBorrowsData.length := by
      rw [List.length_drop, hlen_out', hbor_len']; omega
    have hbor_le_out : A.numBorrowsMut ≤ A.outSlotData.length := by
      rw [← hlen_outDir_dir, hlen_out', hbor_len']; exact Nat.le_add_right _ _
    have hout_le_outSlots : A.outSlotData.length ≤ outSlots.length := by
      simp only [outSlots, List.length_append]; omega
    let retVals := outSlots'.map (lookupSlotDataVal (outSlots.zip outVals)) ++ outTail
    have hret_pend_len : (A'.pendingProjBorrowsData.map (lookupSlotDataVal (A.pendingProjBorrowsData.zip outDir_pend))).length =
        A'.pendingProjBorrowsData.length := List.length_map ..
    have hret_dir_len : (A'.outSlotData.map (lookupSlotDataVal (A.outSlotData.zip outDir_dir))).length = A'.outSlotData.length :=
      List.length_map ..
    have hret_outSlots_len : (outSlots'.map (lookupSlotDataVal (outSlots.zip outVals))).length = outSlots'.length :=
      List.length_map ..
    have hret_len' : retVals.length = A'.allOutSlotData.length + (ctx.childTys A'.absId).length := by
      have h1 : outVals.length = outSlots.length + outTail.length := by
        dsimp only [outTail]; rw [List.length_drop]; omega
      rw [hlen_out, RegionAbs.allOutSlotData] at h1
      dsimp only [retVals]
      rw [List.length_append, hret_outSlots_len, RegionAbs.allOutSlotData]
      have hout_eq : outSlots.length = (A.outSlotData ++ A.pendingProjBorrowsData).length := rfl
      have hout'_eq : outSlots'.length = (A'.outSlotData ++ A'.pendingProjBorrowsData).length := rfl
      have hch_eq : (ctx.childTys A'.absId).length = (ctx.childTys A.absId).length := rfl
      omega
    have htake_all_old : outVals.take A.allOutSlotData.length = outDir := rfl
    have htake_all_new : retVals.take A'.allOutSlotData.length =
        outSlots'.map (lookupSlotDataVal (outSlots.zip outVals)) := by
      rw [RegionAbs.allOutSlotData, ← hret_outSlots_len]; exact List.take_left
    have hdrop_all_old : outVals.drop A.allOutSlotData.length = outTail := rfl
    have hdrop_all_new : retVals.drop A'.allOutSlotData.length = outTail := by
      rw [RegionAbs.allOutSlotData, ← hret_outSlots_len]; exact List.drop_left
    have hnum_out_eq_A : A.numOutSlots = A.outSlotData.length := by
      rw [RegionAbs.numOutSlots_eq, RegionAbs.outSlotData_length, hnumBorrows_eq]; rfl
    have hnum_out_eq_A' : A'.numOutSlots = A'.outSlotData.length := by
      rw [RegionAbs.numOutSlots_eq, RegionAbs.outSlotData_length]
      exact congrArg (· + A'.projBorrowsData.length) hnumBorrows_eq
    have htake_ret : (retVals.take A'.allOutSlotData.length).take A'.numBorrowsMut = outDir_dir.take A.numBorrowsMut := by
      rw [htake_all_new, hret_split, hret_dir_eq, List.append_assoc,
        List.take_append_of_le_length (by rw [hlen_take_out]; exact Nat.le_refl _),
        List.take_of_length_le (by rw [hlen_take_out]; exact Nat.le_refl _)]
    have htake_old : (outVals.take A.allOutSlotData.length).take A.numBorrowsMut = outDir_dir.take A.numBorrowsMut := by
      rw [htake_all_old]; dsimp only [outDir_dir, outDir]
      rw [List.take_take, Nat.min_eq_left (Nat.le_trans hbor_le_out hout_le_outSlots),
        List.take_take, Nat.min_eq_left hbor_le_out,
        List.take_take, Nat.min_eq_left (Nat.le_trans hbor_le_out hout_le_outSlots)]
    have hdrop_ret : ((retVals.take A'.allOutSlotData.length).take A'.numOutSlots).drop A'.numBorrowsMut =
        A'.projBorrowsData.map (lookupSlotDataVal (A.projBorrowsData.zip (outDir_dir.drop A.numBorrowsMut))) := by
      rw [htake_all_new, hret_split, hnum_out_eq_A', ← hret_dir_len, List.take_left, hret_dir_eq, ← hlen_take_out]
      exact List.drop_left
    have hdrop_old_pmo : ((outVals.take A.allOutSlotData.length).take A.numOutSlots).drop A.numBorrowsMut =
        outDir_dir.drop A.numBorrowsMut := rfl
    have hdrop_ret_pend : (retVals.take A'.allOutSlotData.length).drop A'.numOutSlots =
        A'.pendingProjBorrowsData.map (lookupSlotDataVal (A.pendingProjBorrowsData.zip outDir_pend)) := by
      rw [htake_all_new, hret_split, hnum_out_eq_A', ← hret_dir_len]; exact List.drop_left
    have hdrop_old_pend : (outVals.take A.allOutSlotData.length).drop A.numOutSlots = outDir_pend := rfl
    irevert HΨ_mid; dsimp only [Ψ_mid, LeanDev.ITree.Iris.wpMWith]
    rw [LeanDev.ITree.Iris.wpWith_ret]
    iintro HΨ_mid; imod HΨ_mid with HΨ
    imodintro; iexists retVals, ls_out
    isplitl []; · ipureintro; exact ⟨hret_len', hnd_out, hcov_out⟩
    iframe HΨ Hshr_out
    isplitl [Hout]
    · rw [htake_ret, hbor_tys, absMutBorrowOutputsWithKPNested_congr_projs hkp_eq]
      irevert Hout; rw [htake_old]; iintro Hout; iexact Hout
    isplitl [Hpmo]
    · irevert Hpmo
      rw [hdrop_old_pmo, hdrop_ret, absProjMutOutputs_eq_projSlotSep_lift, absProjMutOutputs_eq_projSlotSep_lift]
      iintro Hpmo
      have hp_b : (projBorrowsTyped_lift A'.projs).Perm (projBorrowsTyped_lift A.projs) := hperm.symm.filterMap _
      have hnd_b : ((projBorrowsTyped_lift A.projs).map projKeyOf_lift).Nodup := by
        rw [projBorrowsTyped_keys_lift]; exact hnd_pb_A
      have hlen_b : (outDir_dir.drop A.numBorrowsMut).length = (projBorrowsTyped_lift A.projs).length := by
        dsimp only [RegionAbs.projBorrowsData] at hlen_drop_out
        rw [hlen_drop_out, ← projBorrowsTyped_keys_lift A.projs, List.length_map]
      have hperm_ret := projSlotSep_perm_lift (fun x hv => projMutAtom (GF := GF) γt S_sym x.2.2.1 x.2.2.2.1 x.2.2.2.2 hv)
        hp_b hnd_b hlen_b
      rw [projBorrowsTyped_keys_lift, projBorrowsTyped_keys_lift] at hperm_ret
      dsimp only [RegionAbs.projBorrowsData]
      iapply hperm_ret; iexact Hpmo
    isplitl [Hpend_out]
    · rw [hdrop_ret_pend]
      rw [absPendingProjOutputs_congr_table_lift3 hctx htable_lk]
      irevert Hpend_out; rw [hdrop_old_pend]
      iintro Hpend_out
      dsimp only [RegionAbs.pendingProjBorrowsData]
      iapply (absPendingProjOutputs_perm_lift3 γt M ctx
        (appliedTable ++ (A.allInSlotData ctx.childTys).zip argsForA)
        hperm.symm hnd_pendOut hlen_outDir_pend)
      iexact Hpend_out
    isplitl [HresLoan]
    · irevert HresLoan; rw [htake_args, hmut_tys, hmut_len]; iintro H; iexact H
    isplitl [Hrem]
    · irevert Hrem; rw [hdrop_all_new, hdrop_all_old]; iintro H; iexact H
    isplitl [Hpso]
    · iapply (absProjShrOutputs_perm_lift hperm) $$ Hpso
    · irevert Hextra; rw [hdrop_all_new, hdrop_all_old]; iintro H; iexact H

private theorem ownAbsListNested_updateAbsProjs_lift {hlc : HasLC} {GF : BundledGFunctors}
    {Eff : LeanDev.ITree.Effect} [LLBC.Iris.LLBCGS hlc GF]
    [LeanDev.ITree.Iris.HasMagicSpecs GF Eff]
    {γt : LLBC.ThreadId} {M : CoPset}
    {L : Loan → LLBC.Loan} {S : ShrCtx} {S_sym : SymCtx} {ρ : SemEnv Eff}
    {ctx : NestedResCtx GF} {fracsReq fracsOut : AbsId → FracMap}
    {abs : List RegionAbs} {A : RegionAbs} {projs' : List AbsProj}
    {extraOutsOf extraInOf : AbsId → List (AbsId × (List DataVal → IProp GF))}
    (hnodup : (abs.map RegionAbs.absId).Nodup)
    (hmem : A ∈ abs) :
    OwnAbsListNested (GF := GF) γt M L S S_sym ρ ctx fracsReq fracsOut
        (abs.map (fun B => if B.absId == A.absId then { B with projs := projs' } else B))
        extraOutsOf extraInOf ⊣⊢
      OwnAbsEntryNested γt M L S S_sym ρ ctx (fracsReq A.absId) (fracsOut A.absId)
        { A with projs := projs' } (extraOutsOf A.absId) (extraInOf A.absId) ∗
      OwnAbsListNested γt M L S S_sym ρ ctx fracsReq fracsOut
        (abs.filter (fun B => B.absId != A.absId)) extraOutsOf extraInOf := by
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

theorem stateRel_absPermProjs_nested_sound {hlc : HasLC} {GF : BundledGFunctors}
    {Eff : LeanDev.ITree.Effect} [LLBC.Iris.LLBCGS hlc GF]
    [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] {γt : LLBC.ThreadId} {M : CoPset} {R : Type}
    {bMap : Var → Option PL.BlockId} {qTargets : FracMap}
    {L_ext : Loan → Option LLBC.Loan} {S_ext : ShrCtx} {ctx : NestedResCtx GF}
    (hctx : UniversalNestedCtxWF ctx)
    {Ω_l : State} {ρ : SemEnv Eff} {A : RegionAbs} {projs' : List AbsProj}
    {k_r : SemEnv Eff → LeanDev.ITree.ITree (LeanDev.ITree.BaseE ⊕ₑ Eff) R}
    {Φ_panic : IProp GF} {Φ : R → IProp GF}
    (hwf : NestedReorgBaseWF Ω_l ρ) (hA : Ω_l.findAbs? A.absId = some A)
    (hperm : A.projs.Perm projs') (huniqKp : AbsProj.hasUniqueKeyPresLoans A.projs = Bool.true)
    (huniq : Ω_l.UniqueAbsAt A.absId)
    {S_sym_ext : SymCtx} :
    ⊢@{IProp GF} OwnStateNestedBaseFrameAt (GF := GF) γt M bMap qTargets L_ext S_ext ctx Ω_l ρ S_sym_ext -∗
      LeanDev.ITree.Iris.wpMWith M Φ_panic (synthesizeAbsPermProjsITree A projs' k_r ρ) Φ ={M}=∗
      ∃ ρ', ⌜NestedReorgBaseWF (Ω_l.updateAbsProjs A.absId projs') ρ'⌝ ∗
        OwnStateNestedBaseFrameAt γt M bMap qTargets L_ext S_ext ctx (Ω_l.updateAbsProjs A.absId projs') ρ' S_sym_ext ∗
        LeanDev.ITree.Iris.wpMWith M Φ_panic (k_r ρ') Φ := by
  let A' : RegionAbs := { A with projs := projs' }
  have hmemA := List.mem_of_find?_eq_some hA
  have hnd_in_A : A.inSlotData.Nodup := hwf.projWF.inSlotNodup A hmemA
  have hnd_out_A : A.outSlotData.Nodup := hwf.projWF.outSlotNodup A hmemA
  have hnd_pendIn : A.pendingProjLoansData.Nodup := hwf.pendingProjSlotWF.inSlotNodup A hmemA
  have hnd_pendOut : A.pendingProjBorrowsData.Nodup := hwf.pendingProjSlotWF.outSlotNodup A hmemA
  iintro Hst Hwp
  ieval (unfold OwnStateNestedBaseFrameAt) at Hst
  icases Hst with ⟨%L, %S, %S_sym, %uMap, %fracsEnv, %loanFracsEnv, %fracsReq, %fracsOut, %f_pool, %ls_pool, %hpin, Hst⟩
  ieval (unfold OwnStateNested) at Hst
  icases Hst with ⟨%edges, ⟨⟨%hnd, %hsb_nd, %hsb_some, %hproj_some, %hls, %hcov, %hpool_res, %hshr_e, %hshr_a,
      %hqt, %hS, %hval, %hagree, %hL_ext, %hS_ext, %hchildTys, %hremAbs⟩, %hedges⟩, Henv, Habs, Hpool, Hsb⟩
  icases (OwnAbsListNested.focus_abs hnd hmemA).1 $$ Habs with ⟨HA, Hrest⟩
  have hvb_ex : OwnAbsEntryNested (GF := GF) γt M L S S_sym ρ ctx (fracsReq A.absId) (fracsOut A.absId) A
        (edgesExtraOuts edges A.absId) (edgesExtraIns edges A.absId) ⊢
      OwnAbsEntryNested γt M L S S_sym ρ ctx (fracsReq A.absId) (fracsOut A.absId) A
        (edgesExtraOuts edges A.absId) (edgesExtraIns edges A.absId) ∗
      ⌜∃ v_back, ρ.getBack A.absId = some v_back⌝ := by
    refine (BI.and_intro .rfl ?_).trans BI.persistent_and_sep_mp
    dsimp only [OwnAbsEntryNested]; iintro ⟨_, %vb, %rh, %atbl, %psh, %pmh, %resh, ⟨%hvb, _⟩, _⟩
    ipureintro; exact ⟨vb, hvb⟩
  icases hvb_ex $$ HA with ⟨HA, %⟨v_back, hvb_look⟩⟩
  let inSlots := A.inSlotData ++ A.pendingProjLoansData
  let inSlots' := A'.inSlotData ++ A'.pendingProjLoansData
  let outSlots := A.outSlotData ++ A.pendingProjBorrowsData
  let outSlots' := A'.outSlotData ++ A'.pendingProjBorrowsData
  let v_back' : BackClosure Eff := fun inVals' =>
    let inTable' := inSlots'.zip inVals'
    let argsForA := inSlots.map (lookupSlotDataVal inTable') ++ inVals'.drop inSlots'.length
    LeanDev.ITree.ITree.bind (v_back argsForA) fun outVals =>
      let outTable := outSlots.zip outVals
      LeanDev.ITree.ITree.ret (outSlots'.map (lookupSlotDataVal outTable) ++ outVals.drop outSlots.length)
  let ρ' := ρ.setBack A.absId v_back'
  have hρ_sym : ∀ σ, ρ'.vars.lookup? (.sym σ) = ρ.vars.lookup? (.sym σ) := fun _ => rfl
  have hwf' := NestedReorgBaseWF.preserves_absPermProjs hwf hA hperm huniqKp huniq hρ_sym
  have hall_A : ∀ B₀ ∈ Ω_l.abs, B₀.absId = A.absId → B₀ = A := fun B₀ hB₀ hBid =>
    list_mem_abs_eq_of_nodup_lift hnd hB₀ hmemA hBid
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
  have hpin' : ExtSymCtxPin S_sym_ext S_sym (Ω_l.updateAbsProjs A.absId projs') := by
    intro σ sr hs
    obtain ⟨⟨B, hB, τ, R, hp⟩, hnopl, hnv, hSs⟩ := hpin σ sr hs
    refine ⟨?_, ?_, ?_, hSs⟩
    · by_cases hBid : B.absId = A.absId
      · have hBA := hall_A B hB hBid; subst hBA
        exact ⟨A', List.mem_map.mpr ⟨B, hmemA, by simp [A']⟩, τ, R, hperm.subset hp⟩
      · exact ⟨B, List.mem_map.mpr ⟨B, hB, by simp [hBid]⟩, τ, R, hp⟩
    · intro C hC p hpc hpl
      obtain ⟨C₀, hC₀, rfl⟩ := List.mem_map.mp hC
      by_cases hCid : C₀.absId = A.absId
      · have hCA := hall_A C₀ hC₀ hCid; subst hCA
        simp only [beq_self_eq_true, ↓reduceIte] at hpc
        exact hnopl C₀ hC₀ p (hperm.symm.subset hpc) hpl
      · simp only [beq_false_of_ne hCid, Bool.false_eq_true, ↓reduceIte] at hpc
        exact hnopl C₀ hC₀ p hpc hpl
    · intro hc; apply hnv
      rcases hc with hE | ⟨B, hB, hcs⟩
      · exact .inl hE
      · obtain ⟨B₀, hB₀, rfl⟩ := List.mem_map.mp hB
        exact .inr ⟨B₀, hB₀, by split at hcs <;> exact hcs⟩
  have hedges' : HandoffEdgesWF (Ω_l.updateAbsProjs A.absId projs') edges := by
    intro e he
    obtain ⟨⟨P, hP, hPid⟩, ⟨C, hC, hCid, hCw⟩⟩ := hedges e he
    refine ⟨⟨if P.absId == A.absId then { P with projs := projs' } else P,
        List.mem_map.mpr ⟨P, hP, rfl⟩, by split <;> exact hPid⟩,
      ⟨if C.absId == A.absId then { C with projs := projs' } else C,
        List.mem_map.mpr ⟨C, hC, rfl⟩, by split <;> exact hCid, by split <;> exact hCw⟩⟩
  irevert Hwp
  have hsyn_eq : synthesizeAbsPermProjsITree A projs' k_r ρ = k_r ρ' := by
    simp only [synthesizeAbsPermProjsITree, hvb_look]; rfl
  rw [hsyn_eq]
  iintro Hwp
  imodintro; iexists ρ'
  isplitl []; · ipureintro; exact hwf'
  isplitr [Hwp]
  · unfold OwnStateNestedBaseFrameAt
    iexists L, S, S_sym, uMap, fracsEnv, loanFracsEnv, fracsReq, fracsOut, f_pool, ls_pool
    isplitl []; · ipureintro; exact hpin'
    unfold OwnStateNested
    iexists edges
    isplitl []
    · ipureintro
      refine ⟨?_, hedges'⟩
      have henv_eq : (Ω_l.updateAbsProjs A.absId projs').env = Ω_l.env := rfl
      simp only [hfold_out, henv_eq, hsb_eq]
      refine ⟨hnd', hsb_nd, hsb_some, ?_, hls, hcov, fun ℓ hc => hpool_res ℓ ((hclshr_eq ℓ).mp hc),
          hshr_e, ?_, ?_, hS, ?_,
          (hagree.congr_env (fun σ _ => (hρ_sym σ).symm)).congr_state (fun ℓ _ _ => hfind_st ℓ) (fun ℓ _ => hfind_st ℓ),
          ?_, hS_ext,
          (fun B hB => by
            obtain ⟨B₀, hB₀, rfl⟩ := List.mem_map.mp hB
            by_cases hBid : B₀.absId = A.absId
            · simp only [beq_iff_eq.mpr hBid, ↓reduceIte]; exact hchildTys B₀ hB₀
            · simp only [beq_false_of_ne hBid, Bool.false_eq_true, ↓reduceIte]; exact hchildTys B₀ hB₀),
          (fun B hB => by
            obtain ⟨B₀, hB₀, rfl⟩ := List.mem_map.mp hB
            have hrem_id : ∀ B_id : AbsId, ∀ (l : List RegionAbs),
                ((l.map (fun C => if C.absId == A.absId then { C with projs := projs' } else C)).filter
                  (fun C => C.absId != B_id)).countP (fun C => C.waitsOn.contains B_id) =
                (l.filter (fun C => C.absId != B_id)).countP (fun C => C.waitsOn.contains B_id) := fun B_id l => by
              induction l with
              | nil => rfl
              | cons C l ih =>
                simp only [List.map_cons, List.filter_cons]
                by_cases hC : C.absId = A.absId
                · simp only [beq_iff_eq.mpr hC, ↓reduceIte]
                  split <;> simp only [List.countP_cons, ih]
                · simp only [beq_false_of_ne hC, Bool.false_eq_true, ↓reduceIte]
                  split <;> simp only [List.countP_cons, ih]
            by_cases hBid : B₀.absId = A.absId
            · simp only [beq_iff_eq.mpr hBid, ↓reduceIte]
              rcases hremAbs B₀ hB₀ with hdup | hcnt
              · exact .inl hdup
              · right; dsimp only [State.updateAbsProjs, State.updateAbs, State.removeAbs] at hcnt ⊢
                rw [hrem_id B₀.absId Ω_l.abs]; exact hcnt
            · simp only [beq_false_of_ne hBid, Bool.false_eq_true, ↓reduceIte]
              rcases hremAbs B₀ hB₀ with hdup | hcnt
              · exact .inl hdup
              · right; dsimp only [State.updateAbsProjs, State.updateAbs, State.removeAbs] at hcnt ⊢
                rw [hrem_id B₀.absId Ω_l.abs]; exact hcnt)⟩
      · intro B hB p hp hnp
        obtain ⟨B₀, hB₀, rfl⟩ := List.mem_map.mp hB
        by_cases hBid : B₀.absId = A.absId
        · have hBA := hall_A B₀ hB₀ hBid; subst hBA
          simp only [beq_self_eq_true, ↓reduceIte] at hp
          exact hproj_some B₀ hB₀ p (hperm.symm.subset hp) hnp
        · simp only [beq_false_of_ne hBid, Bool.false_eq_true, ↓reduceIte] at hp
          exact hproj_some B₀ hB₀ p hp hnp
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
              · right; simp only [RegionAbs.containsKeyPresLoan, List.any_eq_true] at hkp ⊢
                obtain ⟨p, hp, hpkp⟩ := hkp
                exact ⟨p, hperm.subset hp, hpkp⟩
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
          iapply (ownAbsListNested_updateAbsProjs_lift (projs' := projs') hnd hmemA).mpr
          isplitl [HA]
          · iapply (ownAbsEntryNested_absPermProjs_lift hctx hperm huniqKp hnd_in_A hnd_out_A
              hnd_pendIn hnd_pendOut hvb_look); iexact HA
          · iapply (OwnAbsListNested.congr_env fun B hB => ?_) $$ Hrest
            simp only [List.mem_filter, bne_iff_ne] at hB
            simp [ρ', SemEnv.getBack, SemEnv.setBack, hB.2]
        · isplitl [Hpool]; · iexact Hpool
          · rw [hsb_eq]; iexact Hsb
  · iexact Hwp

private theorem valAllSymBs_substSymB_lift (σ_new σ_old : SymId) (v : Val) :
    valAllSymBs (v.substSymB σ_new σ_old) =
      (valAllSymBs v).map (fun s => if s == σ_old then σ_new else s) := by
  induction v <;> simp [Val.substSymB, valAllSymBs, *]

private theorem stateValSymBs_substSymB_lift (Ω : State) (σ_new σ_old : SymId) :
    (stateValSymBs (Ω.substSymB σ_new σ_old)).Perm
      ((stateValSymBs Ω).map (fun s => if s == σ_old then σ_new else s)) := by
  dsimp only [stateValSymBs, State.substSymB, stateEnvSymBs]
  rw [List.map_append]
  refine List.Perm.append ?_ ?_
  · have hperm := Iris.Std.LawfulFiniteMap.toList_map (M := LLBCSharp.StateF)
      (f := Val.substSymB σ_new σ_old) (m := Ω.env)
    have hperm_f : ((Iris.Std.FiniteMap.toList (M := LLBCSharp.StateF)
        (Iris.Std.PartialMap.map (M := LLBCSharp.StateF) (Val.substSymB σ_new σ_old) Ω.env)).flatMap
        (fun p => valAllSymBs p.2)).Perm
        (((Iris.Std.FiniteMap.toList (M := LLBCSharp.StateF) Ω.env).map
          (fun p => (p.1, p.2.substSymB σ_new σ_old))).flatMap (fun p => valAllSymBs p.2)) :=
      list_perm_flatMap_lift (fun p => valAllSymBs p.2) hperm
    refine hperm_f.trans ?_
    rw [List.flatMap_map, List.map_flatMap]
    refine List.Perm.of_eq ?_
    congr 1; funext ⟨id, v⟩
    simp [valAllSymBs_substSymB_lift]
  · rw [List.flatMap_map, List.map_flatMap]
    refine List.Perm.of_eq ?_
    congr 1; funext A
    dsimp only [Function.comp_def, RegionAbs.substSymB]
    rw [List.flatMap_map, List.map_flatMap]
    congr 1; funext v
    simp [valAllSymBs_substSymB_lift]

private theorem symRawShrBagOf_map_substSymB_lift {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] {γt : LLBC.ThreadId} {S₀ S₁ : SymCtx}
    {σ_new σ_old : LLBCSharp.SymId} {xs : List LLBCSharp.SymId}
    (h : ∀ σ ∈ xs, S₁ (if σ == σ_old then σ_new else σ) = S₀ σ) :
    symRawShrBagOf (GF := GF) γt S₀ xs ⊢
      symRawShrBagOf γt S₁ (xs.map (fun σ => if σ == σ_old then σ_new else σ)) := by
  induction xs with
  | nil => exact .rfl
  | cons σ xs ih =>
    rw [List.map_cons]
    dsimp only [symRawShrBagOf]
    rw [h σ List.mem_cons_self]
    exact BI.sep_mono .rfl (ih fun s hs => h s (List.mem_cons_of_mem _ hs))

private theorem findSharedLoan?_substSymB_lift (σ_new σ_old ℓ : Loan) (v : Val) :
    (v.substSymB σ_new σ_old).findSharedLoan? ℓ = (v.findSharedLoan? ℓ).map (Val.substSymB σ_new σ_old) := by
  induction v with
  | loanShr ℓ₀ v₀ ih =>
    dsimp only [Val.substSymB, Val.findSharedLoan?]
    split
    · rfl
    · exact ih
  | pair v₀ v₁ ih₀ ih₁ =>
    dsimp only [Val.substSymB, Val.findSharedLoan?, HOrElse.hOrElse, OrElse.orElse]
    rw [ih₀, ih₁]
    cases v₀.findSharedLoan? ℓ <;> rfl
  | left _ _ ih | right _ _ ih | borrowMut _ _ ih => exact ih
  | lit _ | rawPtr _ _ _ | bot _ | loanMut _ _ | borrowShr _ _ | borrowRes _ _
  | sym _ _ | symB _ _ | ignored _ => rfl

private theorem findSharedLoanVal?_substSymB_lift {Ω : State} {σ_new σ_old : SymId} {ℓ : Loan}
    (hu : Ω.UniqueLoanShr) (hu' : (Ω.substSymB σ_new σ_old).UniqueLoanShr) :
    (Ω.substSymB σ_new σ_old).findSharedLoanVal? ℓ =
      (Ω.findSharedLoanVal? ℓ).map (Val.substSymB σ_new σ_old) := by
  apply Option.ext; intro w
  rw [State.findSharedLoanVal?_eq_some_iff (hu' ℓ)]
  simp only [Option.map_eq_some_iff, State.findSharedLoanVal?_eq_some_iff (hu ℓ)]
  constructor
  · rintro (⟨id, z, hg, hfz⟩ | ⟨A, hA, z, hz, hfz⟩)
    · rw [State.substSymB_apply, Option.map_eq_some_iff] at hg
      rcases hg with ⟨z₀, hg₀, rfl⟩
      rw [findSharedLoan?_substSymB_lift, Option.map_eq_some_iff] at hfz
      rcases hfz with ⟨w₀, hfw₀, rfl⟩
      exact ⟨w₀, .inl ⟨id, z₀, hg₀, hfw₀⟩, rfl⟩
    · rcases List.mem_map.mp hA with ⟨A₀, hA₀, rfl⟩
      dsimp only [RegionAbs.substSymB] at hz
      rcases List.mem_map.mp hz with ⟨z₀, hz₀, rfl⟩
      rw [findSharedLoan?_substSymB_lift, Option.map_eq_some_iff] at hfz
      rcases hfz with ⟨w₀, hfw₀, rfl⟩
      exact ⟨w₀, .inr ⟨A₀, hA₀, z₀, hz₀, hfw₀⟩, rfl⟩
  · rintro ⟨w₀, (⟨id, z₀, hg₀, hfw₀⟩ | ⟨A₀, hA₀, z₀, hz₀, hfw₀⟩), rfl⟩
    · refine .inl ⟨id, z₀.substSymB σ_new σ_old, by rw [State.substSymB_apply, hg₀]; rfl, ?_⟩
      rw [findSharedLoan?_substSymB_lift, hfw₀]; rfl
    · refine .inr ⟨A₀.substSymB σ_new σ_old, List.mem_map.mpr ⟨A₀, hA₀, rfl⟩,
        z₀.substSymB σ_new σ_old, (by dsimp only [RegionAbs.substSymB]; exact List.mem_map_of_mem hz₀), ?_⟩
      rw [findSharedLoan?_substSymB_lift, hfw₀]; rfl

private theorem val_containsSym_false_of_fresh_lift {Ω : State} {σ : SymId} (hfresh : Ω.FreshSym σ)
    {id : Ident} {v : Val} (hv : Ω id = some v) : v.containsSym σ = Bool.false := by
  cases hc : v.containsSym σ
  · rfl
  · exfalso; exact hfresh (.inl ⟨id, v, hv, hc⟩)

private theorem evalValData_substSymB_lift {Ω : State} {ρ ρ' : DataEnv} {σ_new σ_old : SymId}
    (hfresh : Ω.FreshSym σ_new)
    (hu : Ω.UniqueLoanShr) (hu' : (Ω.substSymB σ_new σ_old).UniqueLoanShr)
    (hρ_ne : ∀ σ, σ ≠ σ_new → ρ'.lookup? (.sym σ) = ρ.lookup? (.sym σ))
    (hρ_some : ∀ σ dv, σ ≠ σ_new → ρ.lookup? (.sym σ) = some dv →
      ρ'.lookup? (.sym (if σ == σ_old then σ_new else σ)) = some dv) :
    ∀ {z : Val} {dv : DataVal}, z.containsSym σ_new = Bool.false →
      EvalValData Ω ρ z (some dv) →
      EvalValData (Ω.substSymB σ_new σ_old) ρ' (z.substSymB σ_new σ_old) (some dv) := by
  suffices hgen : ∀ {z : Val} {dv? : Option DataVal},
      EvalValData Ω ρ z dv? → z.containsSym σ_new = Bool.false → ∀ dv, dv? = some dv →
      EvalValData (Ω.substSymB σ_new σ_old) ρ' (z.substSymB σ_new σ_old) (some dv) by
    intro z dv hns hev; exact hgen hev hns dv rfl
  intro z dv? hev
  induction hev with
  | lit l => intro _ dv hdv; rw [← hdv]; exact .lit l
  | rawPtr bi off τ => intro _ dv hdv; rw [← hdv]; exact .rawPtr bi off τ
  | ignored τ => intro _ dv hdv; rw [← hdv]; exact .ignored τ
  | bot τ => intro _ dv hdv; cases hdv
  | loanMut ℓ τ => intro _ dv hdv; cases hdv
  | sym σ τ =>
    intro hns dv hdv
    have hne : σ ≠ σ_new := fun he => by subst he; simp [Val.containsSym] at hns
    dsimp only [Val.substSymB]
    rw [← hdv, ← hρ_ne σ hne]
    exact .sym σ τ
  | symB σ τ =>
    intro hns dv hdv
    have hne : σ ≠ σ_new := fun he => by subst he; simp [Val.containsSym] at hns
    dsimp only [Val.substSymB]
    rw [← hρ_some σ dv hne hdv]
    exact .symB (if σ == σ_old then σ_new else σ) τ
  | @pair v₀ v₁ dv₀? dv₁? _ _ ih₀ ih₁ =>
    intro hns dv hdv
    simp only [Val.containsSym, Bool.or_eq_false_iff] at hns
    cases dv₀? with
    | none => cases hdv
    | some d₀ =>
      cases dv₁? with
      | none => cases hdv
      | some d₁ =>
        dsimp only [Val.substSymB]
        rw [← hdv]
        exact .pair (ih₀ hns.1 d₀ rfl) (ih₁ hns.2 d₁ rfl)
  | @left v τ dv? _ ih =>
    intro hns dv hdv
    cases dv? with
    | none => cases hdv
    | some d =>
      dsimp only [Val.substSymB]; rw [← hdv]
      exact .left τ (ih hns d rfl)
  | @right v τ dv? _ ih =>
    intro hns dv hdv
    cases dv? with
    | none => cases hdv
    | some d =>
      dsimp only [Val.substSymB]; rw [← hdv]
      exact .right τ (ih hns d rfl)
  | borrowMut ℓ _ ih =>
    intro hns dv hdv
    exact .borrowMut ℓ (ih hns dv hdv)
  | loanShr ℓ _ ih =>
    intro hns dv hdv
    exact .loanShr ℓ (ih hns dv hdv)
  | @borrowShr ℓ τ w dv? hfind _ ih =>
    intro _ dv hdv
    have hfind' : (Ω.substSymB σ_new σ_old).findSharedLoanVal? ℓ =
        some (w.substSymB σ_new σ_old) := by
      rw [findSharedLoanVal?_substSymB_lift hu hu', hfind]; rfl
    have hns_w : w.containsSym σ_new = Bool.false := by
      cases hc : w.containsSym σ_new
      · rfl
      · exfalso; exact hfresh (EnvStateITree.containsSym_of_findSharedLoanVal? hfind hc)
    exact .borrowShr τ hfind' (ih hns_w dv hdv)
  | @borrowRes ℓ τ w dv? hfind _ ih =>
    intro _ dv hdv
    have hfind' : (Ω.substSymB σ_new σ_old).findSharedLoanVal? ℓ =
        some (w.substSymB σ_new σ_old) := by
      rw [findSharedLoanVal?_substSymB_lift hu hu', hfind]; rfl
    have hns_w : w.containsSym σ_new = Bool.false := by
      cases hc : w.containsSym σ_new
      · rfl
      · exfalso; exact hfresh (EnvStateITree.containsSym_of_findSharedLoanVal? hfind hc)
    exact .borrowRes τ hfind' (ih hns_w dv hdv)

private theorem valMatchesLLBCShr_substSymB_lift {L : Loan → LLBC.Loan} {S : ShrCtx} {ρ ρ' : DataEnv}
    {S_sym S_sym' : SymCtx} {σ_new σ_old : SymId} {v : Val} {u_pl : LLBC.Val} {hv : DataVal}
    (hns : v.containsSym σ_new = Bool.false)
    (hρ_ne : ∀ σ, σ ≠ σ_new → ρ'.lookup? (.sym σ) = ρ.lookup? (.sym σ))
    (hρ_some : ∀ σ dv, σ ≠ σ_new → ρ.lookup? (.sym σ) = some dv →
      ρ'.lookup? (.sym (if σ == σ_old then σ_new else σ)) = some dv)
    (hsym : ∀ σ, σ ≠ σ_new → valContainsSymB σ v = Bool.true →
      S_sym' (if σ == σ_old then σ_new else σ) = S_sym σ)
    (hm : ValMatchesLLBCShr L S ρ v u_pl hv S_sym) :
    ValMatchesLLBCShr L S ρ' (v.substSymB σ_new σ_old) u_pl hv S_sym' := by
  induction v generalizing u_pl hv with
  | lit _ | rawPtr _ _ _ | bot _ | loanMut _ _ | borrowShr _ _ | borrowRes _ _ | ignored _ => exact hm
  | sym σ τ =>
    have hne : σ ≠ σ_new := fun he => by subst he; simp [Val.containsSym] at hns
    dsimp only [Val.substSymB, ValMatchesLLBCShr] at hm ⊢
    rw [hρ_ne σ hne]; exact hm
  | symB σ τ =>
    have hne : σ ≠ σ_new := fun he => by subst he; simp [Val.containsSym] at hns
    rcases hm with ⟨shrOrig, hlk, hSs, hty, hmt, hsz⟩
    refine ⟨shrOrig, hρ_some σ hv hne hlk, ?_, hty, hmt, hsz⟩
    rw [hsym σ hne (by simp [valContainsSymB])]; exact hSs
  | pair _ _ ih₀ ih₁ =>
    simp only [Val.containsSym, Bool.or_eq_false_iff] at hns
    rcases hm with ⟨u₀, u₁, h₀, h₁, rfl, rfl, hm₀, hm₁⟩
    exact ⟨u₀, u₁, h₀, h₁, rfl, rfl,
      ih₀ hns.1 (fun σ hne hc => hsym σ hne (by simp [valContainsSymB, hc])) hm₀,
      ih₁ hns.2 (fun σ hne hc => hsym σ hne (by simp [valContainsSymB, hc])) hm₁⟩
  | left _ _ ih =>
    rcases hm with ⟨u₀, τ', h₀, rfl, hsz, rfl, hm₀⟩
    exact ⟨u₀, τ', h₀, rfl, hsz, rfl, ih hns hsym hm₀⟩
  | right _ _ ih =>
    rcases hm with ⟨u₀, τ', h₀, rfl, hsz, rfl, hm₀⟩
    exact ⟨u₀, τ', h₀, rfl, hsz, rfl, ih hns hsym hm₀⟩
  | borrowMut _ _ ih =>
    rcases hm with ⟨u₀, rfl, hm₀⟩
    exact ⟨u₀, rfl, ih hns hsym hm₀⟩
  | loanShr _ _ ih =>
    rcases hm with ⟨hS, hm₀⟩
    exact ⟨hS, ih hns hsym hm₀⟩

private theorem ownShrPayload_substSymB_lift {hlc : HasLC} {GF : BundledGFunctors} [LLBC.Iris.LLBCGS hlc GF]
    {γt : LLBC.ThreadId} {L : Loan → LLBC.Loan} {S : ShrCtx}
    {ρ ρ' : DataEnv} {S_sym S_sym' : SymCtx} {σ_new σ_old : SymId}
    {q_amb : PosFrac} {a : PL.Addr} {fb fl : FracMap}
    {v : Val} {v_llbc : LLBC.Val} {hv : DataVal}
    (hns : v.containsSym σ_new = Bool.false)
    (hρ_ne : ∀ σ, σ ≠ σ_new → ρ'.lookup? (.sym σ) = ρ.lookup? (.sym σ))
    (hρ_some : ∀ σ dv, σ ≠ σ_new → ρ.lookup? (.sym σ) = some dv →
      ρ'.lookup? (.sym (if σ == σ_old then σ_new else σ)) = some dv)
    (hsym : ∀ σ, σ ≠ σ_new → valContainsSymB σ v = Bool.true →
      S_sym' (if σ == σ_old then σ_new else σ) = S_sym σ) :
    OwnShrPayload (GF := GF) γt L S ρ q_amb a fb fl v v_llbc hv S_sym ⊢
      OwnShrPayload γt L S ρ' q_amb a fb fl (v.substSymB σ_new σ_old) v_llbc hv S_sym' := by
  induction v generalizing q_amb a fb fl v_llbc hv with
  | lit _ | rawPtr _ _ _ | ignored _ | bot _ | loanMut _ _ | borrowShr _ _ | borrowRes _ _ =>
    exact .rfl
  | sym σ τ =>
    have hne : σ ≠ σ_new := fun he => by subst he; simp [Val.containsSym] at hns
    dsimp only [Val.substSymB, OwnShrPayload]
    rw [hρ_ne σ hne]
  | symB σ τ =>
    have hne : σ ≠ σ_new := fun he => by subst he; simp [Val.containsSym] at hns
    dsimp only [Val.substSymB, OwnShrPayload]
    iintro ⟨%shrOrig, %⟨hlk, hSs, hty, hmt, hsz, hfb, hfl⟩, Hcells⟩
    iexists shrOrig
    isplitl []
    · ipureintro
      refine ⟨hρ_some σ hv hne hlk, ?_, hty, hmt, hsz, hfb, hfl⟩
      rw [hsym σ hne (by simp [valContainsSymB])]; exact hSs
    · iexact Hcells
  | pair v₀ v₁ ih₀ ih₁ =>
    simp only [Val.containsSym, Bool.or_eq_false_iff] at hns
    dsimp only [Val.substSymB, OwnShrPayload]
    iintro ⟨%vl₀, %vl₁, %hv₀, %hv₁, %fb₀, %fb₁, %fl₀, %fl₁, %hp, H₀, H₁⟩
    iexists vl₀, vl₁, hv₀, hv₁, fb₀, fb₁, fl₀, fl₁
    isplitl []; · ipureintro; exact hp
    · isplitl [H₀]
      · iapply (ih₀ hns.1 (fun σ hn hc => hsym σ hn (by simp [valContainsSymB, hc]))); iexact H₀
      · iapply (ih₁ hns.2 (fun σ hn hc => hsym σ hn (by simp [valContainsSymB, hc]))); iexact H₁
  | left _ _ ih =>
    dsimp only [Val.substSymB, OwnShrPayload]
    iintro ⟨%vl, %τ', %hv', %hp, Ha, Hv, Hpad⟩
    iexists vl, τ', hv'
    isplitl []; · ipureintro; exact hp
    · iframe Ha Hpad
      iapply (ih hns hsym); iexact Hv
  | right _ _ ih =>
    dsimp only [Val.substSymB, OwnShrPayload]
    iintro ⟨%vl, %τ', %hv', %hp, Ha, Hv, Hpad⟩
    iexists vl, τ', hv'
    isplitl []; · ipureintro; exact hp
    · iframe Ha Hpad
      iapply (ih hns hsym); iexact Hv
  | borrowMut ℓ _ ih =>
    dsimp only [Val.substSymB, OwnShrPayload]
    iintro ⟨%a', %vi, %hp, Haddr, Ha, Hv⟩
    iexists a', vi
    isplitl []; · ipureintro; exact hp
    · iframe Haddr Ha
      iapply (ih hns hsym); iexact Hv
  | loanShr ℓ _ ih =>
    dsimp only [Val.substSymB, OwnShrPayload]
    iintro ⟨%q_keep, %q_out, %v_in, %fli, %hp, Haddr, Hv⟩
    iexists q_keep, q_out, v_in, fli
    isplitl []; · ipureintro; exact hp
    · isplitl [Haddr]; · iexact Haddr
      · iapply (ih hns hsym); iexact Hv

private theorem ownValLoanFrac_substSymB_lift {hlc : HasLC} {GF : BundledGFunctors} [LLBC.Iris.LLBCGS hlc GF]
    {γt : LLBC.ThreadId} {L : Loan → LLBC.Loan} {S : ShrCtx}
    {ρ ρ' : DataEnv} {S_sym S_sym' : SymCtx} {σ_new σ_old : SymId}
    {fb fl : FracMap} {v : Val} {v_llbc : LLBC.Val} {hv : DataVal}
    (hns : v.containsSym σ_new = Bool.false)
    (hρ_ne : ∀ σ, σ ≠ σ_new → ρ'.lookup? (.sym σ) = ρ.lookup? (.sym σ))
    (hρ_some : ∀ σ dv, σ ≠ σ_new → ρ.lookup? (.sym σ) = some dv →
      ρ'.lookup? (.sym (if σ == σ_old then σ_new else σ)) = some dv)
    (hsym : ∀ σ, σ ≠ σ_new → valContainsSymB σ v = Bool.true →
      S_sym' (if σ == σ_old then σ_new else σ) = S_sym σ) :
    OwnValLoanFrac (GF := GF) γt L S ρ fb fl v v_llbc hv S_sym ⊢
      OwnValLoanFrac γt L S ρ' fb fl (v.substSymB σ_new σ_old) v_llbc hv S_sym' := by
  induction v generalizing fb fl v_llbc hv with
  | lit _ | rawPtr _ _ _ | ignored _ | bot _ | loanMut _ _ | borrowShr _ _ | borrowRes _ _ =>
    exact .rfl
  | sym σ τ =>
    have hne : σ ≠ σ_new := fun he => by subst he; simp [Val.containsSym] at hns
    dsimp only [Val.substSymB, OwnValLoanFrac]
    rw [hρ_ne σ hne]
  | symB σ τ =>
    have hne : σ ≠ σ_new := fun he => by subst he; simp [Val.containsSym] at hns
    dsimp only [Val.substSymB, OwnValLoanFrac]
    iintro ⟨%shrOrig, %⟨hlk, hSs, hty, hmt, hsz, hfb, hfl⟩⟩
    iexists shrOrig; ipureintro
    refine ⟨hρ_some σ hv hne hlk, ?_, hty, hmt, hsz, hfb, hfl⟩
    rw [hsym σ hne (by simp [valContainsSymB])]; exact hSs
  | pair v₀ v₁ ih₀ ih₁ =>
    simp only [Val.containsSym, Bool.or_eq_false_iff] at hns
    dsimp only [Val.substSymB, OwnValLoanFrac]
    iintro ⟨%vl₀, %vl₁, %hv₀, %hv₁, %fb₀, %fb₁, %fl₀, %fl₁, %hp, H₀, H₁⟩
    iexists vl₀, vl₁, hv₀, hv₁, fb₀, fb₁, fl₀, fl₁
    isplitl []; · ipureintro; exact hp
    · isplitl [H₀]
      · iapply (ih₀ hns.1 (fun σ hn hc => hsym σ hn (by simp [valContainsSymB, hc]))); iexact H₀
      · iapply (ih₁ hns.2 (fun σ hn hc => hsym σ hn (by simp [valContainsSymB, hc]))); iexact H₁
  | left _ _ ih =>
    dsimp only [Val.substSymB, OwnValLoanFrac]
    iintro ⟨%vl, %τ', %hv', %hp, Hv⟩
    iexists vl, τ', hv'
    isplitl []; · ipureintro; exact hp
    · iapply (ih hns hsym); iexact Hv
  | right _ _ ih =>
    dsimp only [Val.substSymB, OwnValLoanFrac]
    iintro ⟨%vl, %τ', %hv', %hp, Hv⟩
    iexists vl, τ', hv'
    isplitl []; · ipureintro; exact hp
    · iapply (ih hns hsym); iexact Hv
  | borrowMut ℓ _ ih =>
    dsimp only [Val.substSymB, OwnValLoanFrac]
    iintro ⟨%vi, %hp, Hv⟩
    iexists vi
    isplitl []; · ipureintro; exact hp
    · iapply (ih hns hsym); iexact Hv
  | loanShr ℓ v_in _ =>
    dsimp only [Val.substSymB, OwnValLoanFrac]
    iintro ⟨%qk, %qo, %a, %vi, %fli, %hp, Ha, Hv⟩
    iexists qk, qo, a, vi, fli
    isplitl []; · ipureintro; exact hp
    · isplitl [Ha]; · iexact Ha
      · iapply (ownShrPayload_substSymB_lift (v := v_in) hns hρ_ne hρ_some hsym); iexact Hv

private theorem val_containsLoan_substSymB_lift (σ_new σ_old ℓ : SymId) (v : Val) :
    (v.substSymB σ_new σ_old).containsLoan ℓ = v.containsLoan ℓ := by
  induction v <;> simp [Val.substSymB, Val.containsLoan, *]

private theorem val_containsLoanShr_substSymB_lift (σ_new σ_old ℓ : SymId) (v : Val) :
    (v.substSymB σ_new σ_old).containsLoanShr ℓ = v.containsLoanShr ℓ := by
  induction v <;> simp [Val.substSymB, Val.containsLoanShr, *]

private theorem val_containsBorrowShrRes_substSymB_lift (σ_new σ_old ℓ : SymId) (v : Val) :
    (v.substSymB σ_new σ_old).containsBorrowShrRes ℓ = v.containsBorrowShrRes ℓ := by
  induction v <;> simp [Val.substSymB, Val.containsBorrowShrRes, *]

private theorem regionAbs_containsLoanShr_substSymB_lift (σ_new σ_old ℓ : SymId) (A : RegionAbs) :
    (A.substSymB σ_new σ_old).containsLoanShr ℓ = A.containsLoanShr ℓ := by
  simp only [RegionAbs.containsLoanShr, RegionAbs.substSymB, List.any_map, Function.comp_def,
    val_containsLoanShr_substSymB_lift]

private theorem foldEnvFrac_map_substSymB_lift {env : Env} (g : Val → Val) (fracs : Ident → FracMap) :
    foldEnvFrac (Iris.Std.PartialMap.map (M := LLBCSharp.StateF) g env) fracs =
      foldEnvFrac env fracs := by
  dsimp only [foldEnvFrac]
  have hperm := Iris.Std.LawfulFiniteMap.toList_map (M := LLBCSharp.StateF) (f := g) (m := env)
  have foldr_perm : ∀ {l₁ l₂ : List (Ident × Val)}, l₁.Perm l₂ →
      List.foldr (fun p acc => FracMap.add (fracs p.1) acc) FracMap.empty l₁ =
      List.foldr (fun p acc => FracMap.add (fracs p.1) acc) FracMap.empty l₂ := by
    intro l₁ l₂ hp
    induction hp with
    | nil => rfl
    | cons _ _ ih => simp only [List.foldr_cons]; rw [ih]
    | swap x y l =>
      simp only [List.foldr_cons]
      funext ℓ; dsimp only [FracMap.add]
      rw [← optQpAdd_assoc, optQpAdd_comm (fracs y.1 ℓ) (fracs x.1 ℓ), optQpAdd_assoc]
    | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  refine (foldr_perm hperm).trans ?_
  have foldr_map : ∀ (l : List (Ident × Val)),
      List.foldr (fun p acc => FracMap.add (fracs p.1) acc) FracMap.empty
        (l.map fun kv => (kv.1, g kv.2)) =
      List.foldr (fun p acc => FracMap.add (fracs p.1) acc) FracMap.empty l := by
    intro l; induction l with
    | nil => rfl
    | cons p ps ih => simp only [List.map_cons, List.foldr_cons]; rw [ih]
  exact foldr_map _

private theorem foldAbsFrac_substSymB_lift (abs : List RegionAbs) (σ_new σ_old : SymId)
    (fracs : AbsId → FracMap) :
    foldAbsFrac (abs.map (RegionAbs.substSymB σ_new σ_old)) fracs = foldAbsFrac abs fracs := by
  induction abs with
  | nil => rfl
  | cons A abs ih => simp only [List.map_cons, foldAbsFrac_cons, RegionAbs.substSymB]; rw [ih]

private theorem list_nodup_map_substSymB_lift {xs : List SymId} {σ_new σ_old : SymId}
    (hnd : xs.Nodup) (hnot : σ_new ∉ xs) :
    (xs.map (fun s => if s == σ_old then σ_new else s)).Nodup := by
  induction xs with
  | nil => exact List.nodup_nil
  | cons x xs ih =>
    rw [List.nodup_cons] at hnd
    have hnot' : σ_new ≠ x ∧ σ_new ∉ xs := by simpa [List.mem_cons, not_or] using hnot
    rw [List.map_cons, List.nodup_cons]
    refine ⟨?_, ih hnd.2 hnot'.2⟩
    intro hm
    rcases List.mem_map.mp hm with ⟨y, hy, hy_eq⟩
    by_cases hxo : x = σ_old
    · rw [hxo] at hy_eq; simp only [beq_self_eq_true, ↓reduceIte] at hy_eq
      by_cases hyo : y = σ_old
      · exact hnd.1 (hxo ▸ hyo ▸ hy)
      · simp only [hyo, beq_iff_eq, ↓reduceIte] at hy_eq
        exact hnot'.2 (hy_eq ▸ hy)
    · simp only [hxo, beq_iff_eq, ↓reduceIte] at hy_eq
      by_cases hyo : y = σ_old
      · rw [hyo] at hy_eq; simp only [↓reduceIte] at hy_eq
        exact hnot'.1 hy_eq
      · simp only [hyo, ↓reduceIte] at hy_eq
        exact hnd.1 (hy_eq ▸ hy)

private theorem pendingProjLoansData_substSymB_lift (σ_new σ_old : SymId) (A : RegionAbs) :
    (A.substSymB σ_new σ_old).pendingProjLoansData = A.pendingProjLoansData := by
  dsimp only [RegionAbs.pendingProjLoansData, RegionAbs.substSymB]
  rw [List.filterMap_map]
  congr 1; funext p; cases p <;> rfl

private theorem pendingProjBorrowsData_substSymB_lift (σ_new σ_old : SymId) (A : RegionAbs) :
    (A.substSymB σ_new σ_old).pendingProjBorrowsData = A.pendingProjBorrowsData := by
  dsimp only [RegionAbs.pendingProjBorrowsData, RegionAbs.substSymB]
  rw [List.filterMap_map]
  congr 1; funext p; cases p <;> rfl

private theorem loansMutData_substSymB_lift (σ_new σ_old : SymId) (A : RegionAbs) :
    (A.substSymB σ_new σ_old).loansMutData = A.loansMutData := by
  have hval : ∀ v : Val, (v.substSymB σ_new σ_old).activeLoansMutData = v.activeLoansMutData := by
    intro v; induction v with
    | pair _ _ ih0 ih1 => simp [Val.substSymB, Val.activeLoansMutData, ih0, ih1]
    | left _ _ ih | right _ _ ih | borrowMut _ _ ih | loanShr _ _ ih =>
      simp [Val.substSymB, Val.activeLoansMutData, ih]
    | _ => rfl
  dsimp only [RegionAbs.loansMutData, RegionAbs.substSymB]
  rw [List.flatMap_map]
  congr 1; funext v; exact hval v

private theorem projLoansData_forall₂_substSymB_lift (σ_new σ_old : SymId) (ps : List AbsProj) :
    List.Forall₂ (fun p q => (∃ s t, p.1 = .symProj s t) ∧ (∃ s' t', q.1 = .symProj s' t'))
      ((ps.map (AbsProj.substSymB σ_new σ_old)).filterMap AbsProj.projLoansSlotData?)
      (ps.filterMap AbsProj.projLoansSlotData?) := by
  induction ps with
  | nil => exact .nil
  | cons p ps ih =>
    cases p with
    | projLoans σ τ R =>
      simp only [List.map_cons, AbsProj.substSymB, List.filterMap_cons, AbsProj.projLoansSlotData?]
      cases giveBackDataTy? R τ with
      | none => exact ih
      | some dty => exact .cons ⟨⟨_, _, rfl⟩, ⟨_, _, rfl⟩⟩ ih
    | projBorrows _ _ _ | pendingProjLoans _ _ _ | pendingProjBorrows _ _ _ | keyPres _ _ _ => exact ih

private theorem lookupSlotDataVal_forall₂_zip_nonSymProj_lift
    {t₀ : List ((SlotKey × DataTy) × DataVal)}
    {xs ys : List (SlotKey × DataTy)} {hvs : List DataVal}
    (hrel : List.Forall₂ (fun p q => p = q ∨ ((∃ s t, p.1 = .symProj s t) ∧ (∃ s' t', q.1 = .symProj s' t'))) xs ys)
    {k : SlotKey} {dt : DataTy} (hns : ∀ s t, k ≠ .symProj s t) :
    lookupSlotDataVal (t₀ ++ xs.zip hvs) (k, dt) =
      lookupSlotDataVal (t₀ ++ ys.zip hvs) (k, dt) := by
  suffices hzip : (xs.zip hvs).findSome? (fun (q, dv) => if q == (k, dt) then some dv else none) =
      (ys.zip hvs).findSome? (fun (q, dv) => if q == (k, dt) then some dv else none) by
    simp only [lookupSlotDataVal, List.findSome?_append, hzip]
  induction hrel generalizing hvs with
  | nil => rfl
  | @cons x y xs ys hxy _ ih =>
    cases hvs with
    | nil => rfl
    | cons hv hvs =>
      simp only [List.zip_cons_cons, List.findSome?_cons]
      rcases hxy with rfl | ⟨⟨sx, tx, hxp⟩, ⟨sy, ty, hyp⟩⟩
      · split
        · rfl
        · exact ih
      · have hnx : x ≠ (k, dt) := fun h => hns sx tx (by rw [← hxp, h])
        have hny : y ≠ (k, dt) := fun h => hns sy ty (by rw [← hyp, h])
        simp only [beq_false_of_ne hnx, beq_false_of_ne hny, Bool.false_eq_true, ↓reduceIte]
        exact ih

private theorem allInSlotData_forall₂_substSymB_lift (childTys : AbsId → List DataTy)
    (σ_new σ_old : SymId) (A : RegionAbs) :
    List.Forall₂ (fun p q => p = q ∨ ((∃ s t, p.1 = .symProj s t) ∧ (∃ s' t', q.1 = .symProj s' t')))
      ((A.substSymB σ_new σ_old).allInSlotData childTys)
      (A.allInSlotData childTys) := by
  have hrefl : ∀ zs : List (SlotKey × DataTy),
      List.Forall₂ (fun p q => p = q ∨ ((∃ s t, p.1 = .symProj s t) ∧ (∃ s' t', q.1 = .symProj s' t'))) zs zs := by
    intro zs; induction zs with
    | nil => exact .nil
    | cons _ _ ih => exact .cons (.inl rfl) ih
  dsimp only [RegionAbs.allInSlotData, RegionAbs.inSlotData]
  rw [loansMutData_substSymB_lift, pendingProjLoansData_substSymB_lift]
  have hco : (A.substSymB σ_new σ_old).childOutSlotData childTys = A.childOutSlotData childTys := rfl
  rw [hco]
  exact (((hrefl _).append (List.Forall₂.imp (fun {a b} h => Or.inr h)
    (projLoansData_forall₂_substSymB_lift σ_new σ_old A.projs))).append (hrefl _)).append (hrefl _)

private theorem absPendingProjInputs_substSymB_lift {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] {γt : LLBC.ThreadId} {ctx : NestedResCtx GF}
    (σ_new σ_old : SymId) (ps : List AbsProj) (hvs : List DataVal) :
    absPendingProjInputs (GF := GF) γt ctx (ps.map (AbsProj.substSymB σ_new σ_old)) hvs =
      absPendingProjInputs γt ctx ps hvs := by
  induction ps generalizing hvs with
  | nil => rfl
  | cons p ps ih =>
    rw [List.map_cons]
    cases p with
    | pendingProjLoans ℓ τ R =>
      dsimp only [AbsProj.substSymB, absPendingProjInputs]
      cases giveBackDataTy? R τ with
      | none => dsimp only; rw [ih hvs]
      | some _ => cases hvs with
        | nil => rfl
        | cons _ hvs' => dsimp only; rw [ih hvs']
    | projLoans _ _ _ | projBorrows _ _ _ | pendingProjBorrows _ _ _ | keyPres _ _ _ =>
      exact ih hvs

private theorem absPendingProjShrInputs_substSymB_lift {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] {γt : LLBC.ThreadId} {ctx : NestedResCtx GF}
    (σ_new σ_old : SymId) (ps : List AbsProj) :
    absPendingProjShrInputs (GF := GF) γt ctx (ps.map (AbsProj.substSymB σ_new σ_old)) =
      absPendingProjShrInputs γt ctx ps := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    rw [List.map_cons]
    cases p with
    | pendingProjLoans ℓ τ R =>
      dsimp only [AbsProj.substSymB, absPendingProjShrInputs]; rw [ih]
    | projLoans _ _ _ | projBorrows _ _ _ | pendingProjBorrows _ _ _ | keyPres _ _ _ =>
      exact ih

private theorem absPendingProjShrOutputs_substSymB_lift {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] {γt : LLBC.ThreadId} {M : CoPset} {ctx : NestedResCtx GF}
    (σ_new σ_old : SymId) (ps : List AbsProj) :
    absPendingProjShrOutputs (GF := GF) γt M ctx (ps.map (AbsProj.substSymB σ_new σ_old)) =
      absPendingProjShrOutputs γt M ctx ps := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    rw [List.map_cons]
    cases p with
    | pendingProjBorrows ℓ τ R =>
      dsimp only [AbsProj.substSymB, absPendingProjShrOutputs]; rw [ih]
    | projLoans _ _ _ | projBorrows _ _ _ | pendingProjLoans _ _ _ | keyPres _ _ _ =>
      exact ih

private theorem absPendingProjOutputs_substSymB_lift {hlc : HasLC} {GF : BundledGFunctors}
    [LLBC.Iris.LLBCGS hlc GF] {γt : LLBC.ThreadId} {M : CoPset} {ctx : NestedResCtx GF}
    (inTable : List ((SlotKey × DataTy) × DataVal)) (σ_new σ_old : SymId)
    (ps : List AbsProj) (hvs : List DataVal) :
    absPendingProjOutputs (GF := GF) γt M ctx inTable (ps.map (AbsProj.substSymB σ_new σ_old)) hvs =
      absPendingProjOutputs γt M ctx inTable ps hvs := by
  induction ps generalizing hvs with
  | nil => rfl
  | cons p ps ih =>
    rw [List.map_cons]
    cases p with
    | pendingProjBorrows ℓ τ R =>
      dsimp only [AbsProj.substSymB, absPendingProjOutputs]
      cases giveBackDataTy? R τ with
      | none => dsimp only; rw [ih hvs]
      | some _ => cases hvs with
        | nil => rfl
        | cons _ hvs' => dsimp only; rw [ih hvs']
    | projLoans _ _ _ | projBorrows _ _ _ | pendingProjLoans _ _ _ | keyPres _ _ _ =>
      exact ih hvs

private theorem ownAbsEntryNested_substSymB_lift {hlc : HasLC} {GF : BundledGFunctors}
    {Eff : LeanDev.ITree.Effect} [LLBC.Iris.LLBCGS hlc GF]
    [LeanDev.ITree.Iris.HasMagicSpecs GF Eff]
    {γt : LLBC.ThreadId} {M : CoPset}
    {L : Loan → LLBC.Loan} {S : ShrCtx} {S_sym S_sym' : SymCtx} {ρ : SemEnv Eff}
    {ctx : NestedResCtx GF} {q_req f_out : FracMap} {A : RegionAbs} {σ_new σ_old : SymId}
    {extraOuts extraIn : List (AbsId × (List DataVal → IProp GF))}
    (hsym_eq : ∀ σ, A.containsProjsSym σ = Bool.true →
      S_sym' (if σ == σ_old then σ_new else σ) = S_sym σ)
    (hloanChild : ∀ ℓ k, ctx.loanChildSlot? ℓ = some k → ∃ cid i, k = .childOut cid i) :
    OwnAbsEntryNested (GF := GF) γt M L S S_sym ρ ctx q_req f_out A extraOuts extraIn ⊢
      OwnAbsEntryNested γt M L S S_sym' ρ ctx q_req f_out (A.substSymB σ_new σ_old) extraOuts extraIn := by
  have hmem_sym : ∀ p ∈ A.projs, p.isPending = Bool.false →
      S_sym' (if p.symId == σ_old then σ_new else p.symId) = S_sym p.symId :=
    fun p hp hnp => hsym_eq p.symId (by
      simp only [RegionAbs.containsProjsSym, List.any_eq_true]
      exact ⟨p, hp, (AbsProj.containsSym_iff_symId_of_not_pending hnp).mpr rfl⟩)
  have hmut := regionAbsLoanMutTys_substSymB σ_new σ_old A
  have hbor := regionAbsBorrowMutTys_substSymB σ_new σ_old A
  have hmut_len : (A.substSymB σ_new σ_old).numLoansMut = A.numLoansMut := by
    rw [← regionAbsLoanMutTys_length, hmut, regionAbsLoanMutTys_length]
  have hbor_len : (A.substSymB σ_new σ_old).numBorrowsMut = A.numBorrowsMut := by
    rw [← regionAbsBorrowMutTys_length, hbor, regionAbsBorrowMutTys_length]
  have hnin := RegionAbs.numInSlots_substSymB σ_new σ_old A
  have hnout := RegionAbs.numOutSlots_substSymB σ_new σ_old A
  have hppl := pendingProjLoansData_substSymB_lift σ_new σ_old A
  have hppb := pendingProjBorrowsData_substSymB_lift σ_new σ_old A
  have hpb_len : (A.substSymB σ_new σ_old).projBorrowsData.length = A.projBorrowsData.length := by
    have hp : ∀ ps : List AbsProj,
        ((ps.map (AbsProj.substSymB σ_new σ_old)).filterMap AbsProj.projBorrowsSlotData?).length =
          (ps.filterMap AbsProj.projBorrowsSlotData?).length := by
      intro ps; induction ps with
      | nil => rfl
      | cons p ps ih =>
        cases p with
        | projBorrows σ τ R =>
          simp only [List.map_cons, AbsProj.substSymB, List.filterMap_cons, AbsProj.projBorrowsSlotData?]
          cases giveBackDataTy? R τ <;> simpa [List.filterMap_map] using ih
        | projLoans _ _ _ | pendingProjLoans _ _ _ | pendingProjBorrows _ _ _ | keyPres _ _ _ =>
          exact ih
    exact hp A.projs
  have hall_out_len : (A.substSymB σ_new σ_old).allOutSlotData.length = A.allOutSlotData.length := by
    have hb : (A.substSymB σ_new σ_old).numBorrowsMutI = A.numBorrowsMutI := hbor_len
    simp only [RegionAbs.allOutSlotData, RegionAbs.outSlotData, List.length_append, List.length_map,
      RegionAbs.borrowsMutData_length, hb, hpb_len, hppb]
  have hall_in_len : ((A.substSymB σ_new σ_old).allInSlotData ctx.childTys).length =
      (A.allInSlotData ctx.childTys).length :=
    (allInSlotData_forall₂_substSymB_lift ctx.childTys σ_new σ_old A).length_eq
  have hpl_len : (A.substSymB σ_new σ_old).projLoansData.length = A.projLoansData.length :=
    (projLoansData_forall₂_substSymB_lift σ_new σ_old A.projs).length_eq
  have hwaits : (A.substSymB σ_new σ_old).waitsOn = A.waitsOn := rfl
  have htrip : ∀ ℓ_s p ℓ, NestedShrTriple (A.substSymB σ_new σ_old).vals ℓ_s p ℓ →
      NestedShrTriple A.vals ℓ_s p ℓ := fun _ _ _ h => nestedShrTriple_substSymB σ_new σ_old h
  dsimp only [OwnAbsEntryNested, InterpAbsNested]
  iintro ⟨#Hag, %v_back, %rawHeld, %appliedTable, %projShrHeld, %projMutHeld, %resHeld,
    ⟨%hlook, %hq, %hdisj, %hexIn⟩, Hraw, Hpsh, Hpmut_h, Hres, %hfout, Hboth⟩
  isplitl []; · iapply (TriplesAddrAgree.mono htrip) $$ Hag
  iexists v_back, rawHeld, appliedTable, projShrHeld, projMutHeld, resHeld
  isplitl []
  · ipureintro; exact ⟨hlook, fun ℓ hs => by
      simpa [RegionAbs.containsLoanShr, RegionAbs.substSymB] using hq ℓ hs, hdisj, hexIn⟩
  iframe Hraw Hpsh Hpmut_h Hres
  rw [hmut, hbor, hmut_len, hbor_len, hnin, hnout, hppl, hall_out_len, hall_in_len, hpl_len, hwaits]
  isplitl []
  · ipureintro; intro ℓ; rw [regionAbs_containsBorrowShrRes_substSymB, hfout]
  isplit
  · icases BI.and_elim_l $$ Hboth with Hrel
    iintro %hp %ls_in %hnd Hshr Hraw Hpsh Hpsi' Hpend_s Hch_s
    have Hpsi_rev : absProjShrInputs (GF := GF) γt S_sym' (A.projs.map (AbsProj.substSymB σ_new σ_old)) ⊢
        absProjShrInputs γt S_sym A.projs := by
      suffices h : ∀ ps : List AbsProj,
          (∀ p ∈ ps, p.isPending = Bool.false →
            S_sym' (if p.symId == σ_old then σ_new else p.symId) = S_sym p.symId) →
          absProjShrInputs (GF := GF) γt S_sym' (ps.map (AbsProj.substSymB σ_new σ_old)) ⊢
            absProjShrInputs γt S_sym ps from
        h A.projs hmem_sym
      intro ps hm
      induction ps with
      | nil => exact .rfl
      | cons q qs ih =>
        have ih' := ih (fun p hp hnp => hm p (List.mem_cons_of_mem _ hp) hnp)
        cases q with
        | projLoans σ τ R =>
          rw [List.map_cons]; dsimp only [AbsProj.substSymB, absProjShrInputs, projShrAtom]
          have hS := hm (.projLoans σ τ R) List.mem_cons_self rfl
          dsimp only [AbsProj.symId] at hS
          by_cases hσ : σ = σ_old
          · subst hσ; simp only [beq_self_eq_true, ↓reduceIte] at hS ⊢; rw [hS]; exact BI.sep_mono .rfl ih'
          · simp only [beq_false_of_ne hσ, Bool.false_eq_true, ↓reduceIte] at hS ⊢; rw [hS]; exact BI.sep_mono .rfl ih'
        | projBorrows _ _ _ | keyPres _ _ _ | pendingProjLoans _ _ _ | pendingProjBorrows _ _ _ =>
          rw [List.map_cons]; dsimp only [AbsProj.substSymB, absProjShrInputs]; exact ih'
    irevert Hpsi' Hpend_s
    simp only [RegionAbs.substSymB]
    rw [absPendingProjShrInputs_substSymB_lift]
    iintro Hpsi' Hpend_s
    ihave Hpsi := Hpsi_rev $$ Hpsi'
    imod Hrel $$ %hp %ls_in %hnd Hshr Hraw Hpsh Hpsi Hpend_s Hch_s with ⟨%ls_out, %hls_out, Hshr_out, Hpso, Hpend_so⟩
    imodintro; iexists ls_out
    isplitl []; · ipureintro; exact hls_out
    iframe Hshr_out
    isplitr [Hpend_so]
    · iapply (absProjShrOutputs_substSymB fun σ τ R hm => hmem_sym (.projBorrows σ τ R) hm rfl) $$ Hpso
    · rw [absPendingProjShrOutputs_substSymB_lift]; iexact Hpend_so
  · icases BI.and_elim_r $$ Hboth with Hfun
    iintro %allIns %nestedIns %Φ_panic %Ψ %ls_in %hpre
      Hwp Hmut Hpmut' Hpend Hch Hpm Hres HexIn Hshr Hraw Hpsh Hpsi'
    have Hpsi_rev : absProjShrInputs (GF := GF) γt S_sym' (A.projs.map (AbsProj.substSymB σ_new σ_old)) ⊢
        absProjShrInputs γt S_sym A.projs := by
      suffices h : ∀ ps : List AbsProj,
          (∀ p ∈ ps, p.isPending = Bool.false →
            S_sym' (if p.symId == σ_old then σ_new else p.symId) = S_sym p.symId) →
          absProjShrInputs (GF := GF) γt S_sym' (ps.map (AbsProj.substSymB σ_new σ_old)) ⊢
            absProjShrInputs γt S_sym ps from
        h A.projs hmem_sym
      intro ps hm
      induction ps with
      | nil => exact .rfl
      | cons q qs ih =>
        have ih' := ih (fun p hp hnp => hm p (List.mem_cons_of_mem _ hp) hnp)
        cases q with
        | projLoans σ τ R =>
          rw [List.map_cons]; dsimp only [AbsProj.substSymB, absProjShrInputs, projShrAtom]
          have hS := hm (.projLoans σ τ R) List.mem_cons_self rfl
          dsimp only [AbsProj.symId] at hS
          by_cases hσ : σ = σ_old
          · subst hσ; simp only [beq_self_eq_true, ↓reduceIte] at hS ⊢; rw [hS]; exact BI.sep_mono .rfl ih'
          · simp only [beq_false_of_ne hσ, Bool.false_eq_true, ↓reduceIte] at hS ⊢; rw [hS]; exact BI.sep_mono .rfl ih'
        | projBorrows _ _ _ | keyPres _ _ _ | pendingProjLoans _ _ _ | pendingProjBorrows _ _ _ =>
          rw [List.map_cons]; dsimp only [AbsProj.substSymB, absProjShrInputs]; exact ih'
    have Hpmut_rev : ∀ hvs,
        absProjMutInputs (GF := GF) γt S_sym' (A.projs.map (AbsProj.substSymB σ_new σ_old)) hvs ⊢
          absProjMutInputs γt S_sym A.projs hvs := by
      intro hvs
      suffices h : ∀ (ps : List AbsProj) (hvs : List DataVal),
          (∀ p ∈ ps, p.isPending = Bool.false →
            S_sym' (if p.symId == σ_old then σ_new else p.symId) = S_sym p.symId) →
          absProjMutInputs (GF := GF) γt S_sym' (ps.map (AbsProj.substSymB σ_new σ_old)) hvs ⊢
            absProjMutInputs γt S_sym ps hvs from
        h A.projs hvs hmem_sym
      intro ps hvs hm
      induction ps generalizing hvs with
      | nil => cases hvs <;> exact .rfl
      | cons q qs ih =>
        have ih' : ∀ hvs', absProjMutInputs (GF := GF) γt S_sym' (qs.map (AbsProj.substSymB σ_new σ_old)) hvs' ⊢
            absProjMutInputs γt S_sym qs hvs' := fun hvs' =>
          ih hvs' (fun p hp hnp => hm p (List.mem_cons_of_mem _ hp) hnp)
        cases q with
        | projLoans σ τ R =>
          rw [List.map_cons]; dsimp only [AbsProj.substSymB, absProjMutInputs]
          cases giveBackDataTy? R τ with
          | none => dsimp only; exact ih' hvs
          | some _ =>
            dsimp only
            cases hvs with
            | nil => exact BI.false_elim
            | cons hv hvs' =>
              dsimp only [projMutAtom]
              have hS := hm (.projLoans σ τ R) List.mem_cons_self rfl
              dsimp only [AbsProj.symId] at hS
              by_cases hσ : σ = σ_old
              · subst hσ; simp only [beq_self_eq_true, ↓reduceIte] at hS ⊢; rw [hS]; exact BI.sep_mono .rfl (ih' hvs')
              · simp only [beq_false_of_ne hσ, Bool.false_eq_true, ↓reduceIte] at hS ⊢; rw [hS]; exact BI.sep_mono .rfl (ih' hvs')
        | projBorrows _ _ _ | keyPres _ _ _ | pendingProjLoans _ _ _ | pendingProjBorrows _ _ _ =>
          rw [List.map_cons]; dsimp only [AbsProj.substSymB, absProjMutInputs]; exact ih' hvs
    have hfor := allInSlotData_forall₂_substSymB_lift ctx.childTys σ_new σ_old A
    have hexIn_eq : extraInsEval (GF := GF) ctx extraIn
        (appliedTable ++ ((A.substSymB σ_new σ_old).allInSlotData ctx.childTys).zip allIns) =
        extraInsEval ctx extraIn (appliedTable ++ (A.allInSlotData ctx.childTys).zip allIns) := by
      refine extraInsEval_congr_table ctx fun p _ => ?_
      dsimp only [extractChildVals]
      refine List.map_congr_left fun q hq => ?_
      rcases List.mem_mapIdx.mp hq with ⟨idx, _, rfl⟩
      exact lookupSlotDataVal_forall₂_zip_nonSymProj_lift hfor fun _ _ hc => by cases hc
    irevert HexIn; rw [hexIn_eq]; iintro HexIn
    irevert Hpmut' Hpsi' Hpend
    simp only [RegionAbs.substSymB]
    rw [absPendingProjInputs_substSymB_lift]
    iintro Hpmut' Hpsi' Hpend
    ihave Hpmut := Hpmut_rev _ $$ Hpmut'
    ihave Hpsi := Hpsi_rev $$ Hpsi'
    imod Hfun $$ %allIns %nestedIns %Φ_panic %Ψ %ls_in %hpre
        Hwp Hmut Hpmut Hpend Hch Hpm Hres HexIn Hshr Hraw Hpsh Hpsi with
      ⟨%allOuts, %ls_out, %hout, HΨ, Hbm, Hpout, Hpend_out, HresLoan, Hrem, Hshr_out, Hpso, Hextra⟩
    imodintro; iexists allOuts, ls_out
    isplitl []; · ipureintro; exact hout
    iframe HΨ HresLoan Hrem Hshr_out Hextra
    isplitl [Hbm]
    · have hkp_eq : absMutBorrowOutputsWithKPNested (GF := GF) γt L S_sym ctx A.projs
            (regionAbsBorrowMutTys A) ((allOuts.take A.allOutSlotData.length).take A.numBorrowsMut) =
          absMutBorrowOutputsWithKPNested γt L S_sym' ctx (A.projs.map (AbsProj.substSymB σ_new σ_old))
            (regionAbsBorrowMutTys A) ((allOuts.take A.allOutSlotData.length).take A.numBorrowsMut) := by
        suffices h : ∀ (slots : List (Loan × Ty)) (hvs : List DataVal),
            absMutBorrowOutputsWithKPNested (GF := GF) γt L S_sym ctx A.projs slots hvs =
            absMutBorrowOutputsWithKPNested γt L S_sym' ctx (A.projs.map (AbsProj.substSymB σ_new σ_old)) slots hvs from
          h _ _
        intro slots hvs
        induction slots generalizing hvs with
        | nil => cases hvs <;> rfl
        | cons s rest ihs =>
          cases hvs with
          | nil => rfl
          | cons hv hvs' =>
            dsimp only [absMutBorrowOutputsWithKPNested]
            rw [absProjKeyPresFor?_substSymB]
            cases hlook_kp : absProjKeyPresFor? s.1 A.projs with
            | none =>
              simp only [Option.map_none]
              cases isNestedMutSlot s.2 <;> simp only [ihs hvs']
            | some pair =>
              obtain ⟨σ_k, τ_k⟩ := pair
              simp only [Option.map_some]
              have hS := hmem_sym (.keyPres s.1 σ_k τ_k) (absProjKeyPresFor?_mem hlook_kp) rfl
              dsimp only [AbsProj.symId] at hS
              by_cases hσ : σ_k = σ_old
              · subst hσ; simp only [beq_self_eq_true, ↓reduceIte] at hS ⊢; rw [hS, ihs hvs']
              · simp only [beq_false_of_ne hσ, Bool.false_eq_true, ↓reduceIte] at hS ⊢; rw [hS, ihs hvs']
      rw [← hkp_eq]; iexact Hbm
    isplitl [Hpout]
    · iapply (absProjMutOutputs_substSymB fun σ τ R hm _ => hmem_sym (.projBorrows σ τ R) hm rfl) $$ Hpout
    isplitl [Hpend_out]
    · have h_pend_eq :
          absPendingProjOutputs (GF := GF) γt M ctx
            (appliedTable ++ ((A.substSymB σ_new σ_old).allInSlotData ctx.childTys).zip allIns)
            A.projs ((allOuts.take A.allOutSlotData.length).drop A.numOutSlots) =
          absPendingProjOutputs (GF := GF) γt M ctx
            (appliedTable ++ (A.allInSlotData ctx.childTys).zip allIns)
            A.projs ((allOuts.take A.allOutSlotData.length).drop A.numOutSlots) :=
        absPendingProjOutputs_congr_inTable fun ℓ τ R k _ hk => by
          obtain ⟨cid, i, rfl⟩ := hloanChild ℓ k hk
          have hns : ∀ s t, SlotKey.childOut cid i ≠ .symProj s t := fun _ _ h => by cases h
          exact (lookupSlotDataVal_forall₂_zip_nonSymProj_lift hfor hns).symm
      dsimp only [RegionAbs.substSymB] at h_pend_eq
      rw [absPendingProjOutputs_substSymB_lift, h_pend_eq]
      iexact Hpend_out
    · iapply (absProjShrOutputs_substSymB fun σ τ R hm => hmem_sym (.projBorrows σ τ R) hm rfl) $$ Hpso

private theorem valHasNoBorrowMutAndLoans_substSymB_lift (σ_new σ_old : SymId) (v : Val) :
    valHasNoBorrowMutAndLoans (v.substSymB σ_new σ_old) = valHasNoBorrowMutAndLoans v := by
  induction v <;> simp [Val.substSymB, valHasNoBorrowMutAndLoans, *]

private theorem isBot_substSymB_lift (σ_new σ_old : SymId) (v : Val) :
    (v.substSymB σ_new σ_old).isBot = v.isBot := by
  cases v <;> rfl

theorem stateRel_substSymB_frame_nested_lift {hlc : HasLC} {GF : BundledGFunctors}
    {Eff : LeanDev.ITree.Effect} [LLBC.Iris.LLBCGS hlc GF]
    [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] {γt : LLBC.ThreadId} {M : CoPset}
    {bMap : Var → Option PL.BlockId} {qTargets : FracMap}
    {L_ext : Loan → Option LLBC.Loan} {S_ext : ShrCtx} {ctx : NestedResCtx GF} {S_sym_ext : SymCtx}
    {Ω_l : State} {ρ : SemEnv Eff} {σ_new σ_old : SymId}
    (hwf : NestedReorgBaseWF Ω_l ρ) (hbound : Ω_l.containsSym σ_old = Bool.true)
    (hfresh : Ω_l.FreshSym σ_new) (hvals : Ω_l.hasValsSym σ_old = Bool.true)
    (hloanChild : ∀ ℓ k, ctx.loanChildSlot? ℓ = some k → ∃ cid i, k = .childOut cid i) :
    OwnStateNestedBaseFrameAt (GF := GF) γt M bMap qTargets L_ext S_ext ctx Ω_l ρ S_sym_ext ⊢
      let ρ' := match ρ.getVar (.sym σ_old) with
        | some dv => ρ.setVar (.sym σ_new) dv
        | none => ρ
      iprop(⌜NestedReorgBaseWF (Ω_l.substSymB σ_new σ_old) ρ'⌝ ∗
        OwnStateNestedBaseFrameAt γt M bMap qTargets L_ext S_ext ctx
          (Ω_l.substSymB σ_new σ_old) ρ' S_sym_ext) := by
  let Ω_r := Ω_l.substSymB σ_new σ_old
  let ρ' : SemEnv Eff := match ρ.getVar (.sym σ_old) with
    | some dv => ρ.setVar (.sym σ_new) dv
    | none => ρ
  have hwf' : NestedReorgBaseWF Ω_r ρ' := by
    cases hget : ρ.getVar (.sym σ_old) with
    | none =>
      simpa [ρ', hget, Ω_r] using NestedReorgBaseWF.preserves_substSymB_none hwf hbound hfresh hvals hget
    | some dv =>
      simpa [ρ', hget, Ω_r] using NestedReorgBaseWF.preserves_substSymB hwf (by simpa using hbound) hfresh hvals hget
  have hρ_id : ∀ id, ρ'.vars.lookup? (identKey id) = ρ.vars.lookup? (identKey id) := by
    intro id; dsimp only [ρ']
    cases hget : ρ.getVar (.sym σ_old) with
    | none => rfl
    | some dv => simp [SemEnv.setVar, DataEnv.lookup?_set]
  have hρ_ne : ∀ σ, σ ≠ σ_new → ρ'.vars.lookup? (.sym σ) = ρ.vars.lookup? (.sym σ) := by
    intro σ hne; dsimp only [ρ']
    cases hget : ρ.getVar (.sym σ_old) with
    | none => rfl
    | some dv => simp [SemEnv.setVar, DataEnv.lookup?_set, hne]
  have hρ_some : ∀ σ dv, σ ≠ σ_new → ρ.vars.lookup? (.sym σ) = some dv →
      ρ'.vars.lookup? (.sym (if σ == σ_old then σ_new else σ)) = some dv := by
    intro σ dv hne hlk; dsimp only [ρ']
    by_cases hso : σ = σ_old
    · rw [hso] at hlk ⊢
      have hget : ρ.getVar (.sym σ_old) = some dv := hlk
      simp [hget, SemEnv.setVar]
    · simp only [hso, beq_iff_eq, ↓reduceIte]
      rw [← hlk]
      cases hget : ρ.getVar (.sym σ_old) with
      | none => rfl
      | some dv₀ => simp [SemEnv.setVar, DataEnv.lookup?_set, hne]
  have hρ_back : ∀ aid, ρ'.getBack aid = ρ.getBack aid := by
    intro aid; dsimp only [ρ']
    cases ρ.getVar (.sym σ_old) <;> rfl
  have hmem_valAllSymBs : ∀ {s : SymId} {v : Val}, s ∈ valAllSymBs v → valContainsSymB s v = Bool.true := by
    intro s v; induction v with
    | symB _ _ => simp [valAllSymBs, valContainsSymB]
    | pair _ _ ih0 ih1 =>
      simp only [valAllSymBs, valContainsSymB, List.mem_append, Bool.or_eq_true]
      exact fun h => h.elim (fun h0 => .inl (ih0 h0)) (fun h1 => .inr (ih1 h1))
    | left _ _ ih | right _ _ ih | borrowMut _ _ ih | loanShr _ _ ih => exact ih
    | _ => simp [valAllSymBs]
  have hσ_not_mem_sb : σ_new ∉ stateValSymBs Ω_l := by
    intro hm
    dsimp only [stateValSymBs, stateEnvSymBs] at hm
    rcases List.mem_append.mp hm with hm_env | hm_abs
    · rcases List.mem_flatMap.mp hm_env with ⟨⟨id, v⟩, hp, hs⟩
      have hget : Ω_l.get? id = some v := (Iris.Std.LawfulFiniteMap.toList_get (M := LLBCSharp.StateF)).mp hp
      exact hfresh (.inl ⟨id, v, hget, val_containsSym_of_valContainsSymB_lift (hmem_valAllSymBs hs)⟩)
    · rcases List.mem_flatMap.mp hm_abs with ⟨A, hA, hm_v⟩
      rcases List.mem_flatMap.mp hm_v with ⟨v, hv, hs⟩
      exact hfresh (.inr ⟨A, hA, by
        simp only [RegionAbs.containsSym, RegionAbs.containsValsSym, Bool.or_eq_true, List.any_eq_true]
        exact .inl ⟨v, hv, val_containsSym_of_valContainsSymB_lift (hmem_valAllSymBs hs)⟩⟩)
  iintro Hst
  ieval (unfold OwnStateNestedBaseFrameAt) at Hst
  icases Hst with ⟨%L, %S, %S_sym, %uMap, %fracsEnv, %loanFracsEnv, %fracsReq, %fracsOut, %f_pool, %ls_pool, %hpin, Hst⟩
  ieval (unfold OwnStateNested) at Hst
  icases Hst with ⟨%edges, ⟨⟨%hnd, %hsb_nd, %hsb_dom, %hproj_dom, %hls, %hcov, %hpool_res,
      %hshr_e, %hshr_a, %hqt, %hS, %hval, %hagree, %hL_ext, %hS_ext, %hchildTys, %hremAbs⟩, %hedges⟩,
    Henv, Habs, Hpool, Hsb⟩
  let S_sym' : SymCtx := fun σ => if σ == σ_new then S_sym σ_old else S_sym σ
  have hS_sym_eq : ∀ σ, σ ≠ σ_new → S_sym' (if σ == σ_old then σ_new else σ) = S_sym σ := by
    intro σ hne
    by_cases hso : σ = σ_old
    · subst hso; simp [S_sym']
    · simp [S_sym', hso, hne]
  have hsb_perm := stateValSymBs_substSymB_lift Ω_l σ_new σ_old
  have hsb_nd' : (stateValSymBs Ω_r).Nodup :=
    hsb_perm.nodup_iff.mpr (list_nodup_map_substSymB_lift hsb_nd hσ_not_mem_sb)
  have hsb_dom' : ∀ σ ∈ stateValSymBs Ω_r, (S_sym' σ).isSome = Bool.true := by
    intro σ hmem
    obtain ⟨s, hs, rfl⟩ := List.mem_map.mp (hsb_perm.mem_iff.mp hmem)
    have hne : s ≠ σ_new := fun he => hσ_not_mem_sb (he ▸ hs)
    rw [hS_sym_eq s hne]
    exact hsb_dom s hs
  have hproj_dom' : ∀ B ∈ Ω_r.abs, ∀ p ∈ B.projs, p.isPending = Bool.false →
      ∃ sr, S_sym' p.symId = some sr ∧
        (p.ty.hasShrBorrows = Bool.false → ShrSpineOK p.ty sr.lv = Bool.true) := by
    intro B hB p hp hnp
    obtain ⟨A, hA, rfl⟩ := List.mem_map.mp hB
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
    cases q with
    | pendingProjLoans _ _ _ | pendingProjBorrows _ _ _ =>
      simp [AbsProj.substSymB, AbsProj.isPending, AbsProj.isPendingProjLoans, AbsProj.isPendingProjBorrows] at hnp
    | projLoans s _ _ | projBorrows s _ _ | keyPres _ s _ =>
      have hne : s ≠ σ_new := fun he => by
        subst he
        refine hfresh (.inr ⟨A, hA, ?_⟩)
        simp only [RegionAbs.containsSym, RegionAbs.containsProjsSym, Bool.or_eq_true, List.any_eq_true]
        exact .inr ⟨_, hq, by simp [AbsProj.containsSym]⟩
      simp only [AbsProj.substSymB, AbsProj.symId, AbsProj.ty]
      rw [hS_sym_eq s hne]
      exact hproj_dom A hA _ hq rfl
  have hfold_env : foldEnvFrac Ω_r.env fracsEnv = foldEnvFrac Ω_l.env fracsEnv :=
    foldEnvFrac_map_substSymB_lift (Val.substSymB σ_new σ_old) fracsEnv
  have hfold_loan : foldEnvFrac Ω_r.env loanFracsEnv = foldEnvFrac Ω_l.env loanFracsEnv :=
    foldEnvFrac_map_substSymB_lift (Val.substSymB σ_new σ_old) loanFracsEnv
  have hfold_abs : foldAbsFrac Ω_r.abs fracsOut = foldAbsFrac Ω_l.abs fracsOut :=
    foldAbsFrac_substSymB_lift Ω_l.abs σ_new σ_old fracsOut
  have hclshr_eq : ∀ ℓ, Ω_r.containsLoanShr ℓ ↔ Ω_l.containsLoanShr ℓ := by
    intro ℓ; constructor
    · rintro (⟨id, w, hg, hc⟩ | ⟨B, hB, hc⟩)
      · rw [State.substSymB_apply, Option.map_eq_some_iff] at hg
        rcases hg with ⟨z, hg₀, rfl⟩
        exact .inl ⟨id, z, hg₀, (val_containsLoanShr_substSymB_lift σ_new σ_old ℓ z) ▸ hc⟩
      · rcases List.mem_map.mp hB with ⟨A, hA, rfl⟩
        exact .inr ⟨A, hA, (regionAbs_containsLoanShr_substSymB_lift σ_new σ_old ℓ A) ▸ hc⟩
    · rintro (⟨id, z, hg₀, hc⟩ | ⟨A, hA, hc⟩)
      · exact .inl ⟨id, z.substSymB σ_new σ_old, by rw [State.substSymB_apply, hg₀]; rfl,
          (val_containsLoanShr_substSymB_lift σ_new σ_old ℓ z).trans hc⟩
      · exact .inr ⟨A.substSymB σ_new σ_old, List.mem_map_of_mem hA,
          (regionAbs_containsLoanShr_substSymB_lift σ_new σ_old ℓ A).trans hc⟩
  have hcl_eq : ∀ ℓ, Ω_r.containsLoan ℓ ↔ Ω_l.containsLoan ℓ := by
    intro ℓ; constructor
    · rintro (⟨id, w, hg, hc⟩ | ⟨B, hB, hc⟩)
      · rw [State.substSymB_apply, Option.map_eq_some_iff] at hg
        rcases hg with ⟨z, hg₀, rfl⟩
        exact .inl ⟨id, z, hg₀, (val_containsLoan_substSymB_lift σ_new σ_old ℓ z) ▸ hc⟩
      · rcases List.mem_map.mp hB with ⟨A, hA, rfl⟩
        simp only [RegionAbs.containsLoan, RegionAbs.containsValsLoan, RegionAbs.containsKeyPresLoan,
          RegionAbs.substSymB, Bool.or_eq_true, List.any_eq_true, List.mem_map] at hc
        refine .inr ⟨A, hA, ?_⟩
        simp only [RegionAbs.containsLoan, RegionAbs.containsValsLoan, RegionAbs.containsKeyPresLoan,
          Bool.or_eq_true, List.any_eq_true]
        rcases hc with ⟨_, ⟨z, hz, rfl⟩, hc⟩ | ⟨_, ⟨p, hp, rfl⟩, hc⟩
        · exact .inl ⟨z, hz, (val_containsLoan_substSymB_lift σ_new σ_old ℓ z) ▸ hc⟩
        · refine .inr ⟨p, hp, ?_⟩
          cases p <;> simp_all [AbsProj.substSymB, AbsProj.containsLoan]
    · rintro (⟨id, z, hg₀, hc⟩ | ⟨A, hA, hc⟩)
      · exact .inl ⟨id, z.substSymB σ_new σ_old, by rw [State.substSymB_apply, hg₀]; rfl,
          (val_containsLoan_substSymB_lift σ_new σ_old ℓ z).trans hc⟩
      · refine .inr ⟨A.substSymB σ_new σ_old, List.mem_map_of_mem hA, ?_⟩
        simp only [RegionAbs.containsLoan, RegionAbs.containsValsLoan, RegionAbs.containsKeyPresLoan,
          RegionAbs.substSymB, Bool.or_eq_true, List.any_eq_true, List.mem_map] at hc ⊢
        rcases hc with ⟨z, hz, hc⟩ | ⟨p, hp, hc⟩
        · exact .inl ⟨_, ⟨z, hz, rfl⟩, (val_containsLoan_substSymB_lift σ_new σ_old ℓ z).trans hc⟩
        · refine .inr ⟨_, ⟨p, hp, rfl⟩, ?_⟩
          cases p <;> simp_all [AbsProj.substSymB, AbsProj.containsLoan]
  have hclm_eq : ∀ ℓ, Ω_r.containsLoanMut ℓ ↔ Ω_l.containsLoanMut ℓ := by
    intro ℓ; constructor
    · rintro (⟨id, w, hg, hc⟩ | ⟨B, hB, hc⟩)
      · rw [State.substSymB_apply, Option.map_eq_some_iff] at hg
        rcases hg with ⟨z, hg₀, rfl⟩
        exact .inl ⟨id, z, hg₀, (val_containsLoanMut_substSymB_lift σ_new σ_old ℓ z) ▸ hc⟩
      · rcases List.mem_map.mp hB with ⟨A, hA, rfl⟩
        simp only [RegionAbs.containsLoanMut, RegionAbs.substSymB, List.any_eq_true, List.mem_map] at hc
        rcases hc with ⟨_, ⟨z, hz, rfl⟩, hc⟩
        exact .inr ⟨A, hA, List.any_eq_true.mpr ⟨z, hz, (val_containsLoanMut_substSymB_lift σ_new σ_old ℓ z) ▸ hc⟩⟩
    · rintro (⟨id, z, hg₀, hc⟩ | ⟨A, hA, hc⟩)
      · exact .inl ⟨id, z.substSymB σ_new σ_old, by rw [State.substSymB_apply, hg₀]; rfl,
          (val_containsLoanMut_substSymB_lift σ_new σ_old ℓ z).trans hc⟩
      · refine .inr ⟨A.substSymB σ_new σ_old, List.mem_map_of_mem hA, ?_⟩
        simp only [RegionAbs.containsLoanMut, RegionAbs.substSymB, List.any_eq_true, List.mem_map] at hc ⊢
        rcases hc with ⟨z, hz, hc⟩
        exact ⟨_, ⟨z, hz, rfl⟩, (val_containsLoanMut_substSymB_lift σ_new σ_old ℓ z).trans hc⟩
  have hcb_eq : ∀ ℓ, Ω_l.containsBorrowShrRes ℓ → Ω_r.containsBorrowShrRes ℓ := by
    rintro ℓ (⟨id, z, hg₀, hc⟩ | ⟨A, hA, hc⟩)
    · exact .inl ⟨id, z.substSymB σ_new σ_old, by rw [State.substSymB_apply, hg₀]; rfl,
        (val_containsBorrowShrRes_substSymB_lift σ_new σ_old ℓ z).trans hc⟩
    · refine .inr ⟨A.substSymB σ_new σ_old, List.mem_map_of_mem hA, ?_⟩
      simp only [RegionAbs.containsBorrowShrRes, RegionAbs.substSymB, List.any_eq_true, List.mem_map] at hc ⊢
      rcases hc with ⟨z, hz, hc⟩
      exact ⟨_, ⟨z, hz, rfl⟩, (val_containsBorrowShrRes_substSymB_lift σ_new σ_old ℓ z).trans hc⟩
  have hpin' : ExtSymCtxPin S_sym_ext S_sym' Ω_r := by
    intro σ_ext sr hs
    obtain ⟨⟨A, hA, τ_A, R_A, hp⟩, hnl, hnv, hss⟩ := hpin σ_ext sr hs
    have hne_new : σ_ext ≠ σ_new := fun he => by
      subst he
      exact hfresh (.inr ⟨A, hA, by
        simp only [RegionAbs.containsSym, RegionAbs.containsProjsSym, Bool.or_eq_true, List.any_eq_true]
        exact .inr ⟨.projBorrows σ_ext τ_A R_A, hp, by simp [AbsProj.containsSym]⟩⟩)
    have hne_old : σ_ext ≠ σ_old := fun he => by
      subst he; exact hnv (State.containsValsSym_of_hasValsSym_true hvals)
    have hcs_sub : ∀ {v : Val}, (v.substSymB σ_new σ_old).containsSym σ_ext = Bool.true →
        v.containsSym σ_ext = Bool.true := fun {v} hc => by
      induction v with
      | sym _ _ => exact hc
      | symB σ' _ =>
        simp only [Val.substSymB] at hc; split at hc
        · simp only [Val.containsSym, beq_iff_eq] at hc; exact False.elim (hne_new hc)
        · exact hc
      | left _ _ ih | right _ _ ih | borrowMut _ _ ih | loanShr _ _ ih =>
        simpa [Val.substSymB, Val.containsSym] using ih (by simpa [Val.substSymB, Val.containsSym] using hc)
      | pair _ _ ihl ihr =>
        simp only [Val.substSymB, Val.containsSym, Bool.or_eq_true] at hc ⊢
        rcases hc with h | h
        · exact .inl (ihl h)
        · exact .inr (ihr h)
      | _ => simp [Val.substSymB, Val.containsSym] at hc
    refine ⟨⟨A.substSymB σ_new σ_old, List.mem_map_of_mem hA, τ_A, R_A, ?_⟩, ?_, ?_, ?_⟩
    · refine List.mem_map.mpr ⟨.projBorrows σ_ext τ_A R_A, hp, ?_⟩
      simp [AbsProj.substSymB, beq_false_of_ne hne_old]
    · intro B hB p hpB hpl heq
      rcases List.mem_map.mp hB with ⟨B₀, hB₀, rfl⟩
      rcases List.mem_map.mp hpB with ⟨p₀, hp₀, rfl⟩
      have hpl₀ : p₀.isProjLoans = Bool.true := by cases p₀ <;> exact hpl
      cases p₀ with
      | projLoans σ₀ τ₀ R₀ =>
        simp only [AbsProj.substSymB, AbsProj.symId] at heq
        split at heq
        · exact hne_new heq.symm
        · exact hnl B₀ hB₀ _ hp₀ hpl₀ heq
      | projBorrows _ _ _ | pendingProjLoans _ _ _ | pendingProjBorrows _ _ _ | keyPres _ _ _ =>
        simp [AbsProj.isProjLoans] at hpl₀
    · rintro (⟨id, w, hg, hc⟩ | ⟨B, hB, hc⟩)
      · rw [State.substSymB_apply, Option.map_eq_some_iff] at hg
        rcases hg with ⟨z, hg₀, rfl⟩
        exact hnv (.inl ⟨id, z, hg₀, hcs_sub hc⟩)
      · rcases List.mem_map.mp hB with ⟨B₀, hB₀, rfl⟩
        simp only [RegionAbs.substSymB, RegionAbs.containsValsSym, List.any_eq_true, List.mem_map] at hc
        rcases hc with ⟨_, ⟨z, hz, rfl⟩, hcz⟩
        exact hnv (.inr ⟨B₀, hB₀, List.any_eq_true.mpr ⟨z, hz, hcs_sub hcz⟩⟩)
    · simp [S_sym', hne_new, hss]
  have hedges' : HandoffEdgesWF Ω_r edges := by
    intro e he
    obtain ⟨⟨P, hP, hPid⟩, ⟨C, hC, hCid, hCw⟩⟩ := hedges e he
    exact ⟨⟨P.substSymB σ_new σ_old, List.mem_map_of_mem hP, hPid⟩,
      ⟨C.substSymB σ_new σ_old, List.mem_map_of_mem hC, hCid, hCw⟩⟩
  isplitl []; · ipureintro; exact hwf'
  unfold OwnStateNestedBaseFrameAt
  iexists L, S, S_sym', uMap, fracsEnv, loanFracsEnv, fracsReq, fracsOut, f_pool, ls_pool
  isplitl []; · ipureintro; exact hpin'
  unfold OwnStateNested
  iexists edges
  isplitl []
  · ipureintro
    refine ⟨?_, hedges'⟩
    refine ⟨?_, hsb_nd', hsb_dom', hproj_dom', hls, hcov,
      fun ℓ hc => hpool_res ℓ ((hclshr_eq ℓ).mp hc),
      ?_, ?_, ?_, fun ℓ hs => by rw [hfold_env, hfold_abs] at hs; exact hS ℓ hs, ?_, ?_, ?_, hS_ext,
      (fun B hB => by rcases List.mem_map.mp hB with ⟨B₀, hB₀, rfl⟩; exact hchildTys B₀ hB₀),
      (fun B hB => by
        rcases List.mem_map.mp hB with ⟨B₀, hB₀, rfl⟩
        rcases hremAbs B₀ hB₀ with hdup | hcnt
        · exact .inl hdup
        · right
          have hcnt_eq : ∀ (l : List RegionAbs),
              ((l.map (RegionAbs.substSymB σ_new σ_old)).filter (fun C => C.absId != B₀.absId)).countP
                (fun C => C.waitsOn.contains B₀.absId) =
              (l.filter (fun C => C.absId != B₀.absId)).countP
                (fun C => C.waitsOn.contains B₀.absId) := fun l => by
            induction l with
            | nil => rfl
            | cons C l ih =>
              simp only [List.map_cons, List.filter_cons]
              have h1 : (C.substSymB σ_new σ_old).absId = C.absId := rfl
              have h2 : (C.substSymB σ_new σ_old).waitsOn = C.waitsOn := rfl
              rw [h1]
              split <;> simp only [List.countP_cons, h2, ih]
          have hBid : (B₀.substSymB σ_new σ_old).absId = B₀.absId := rfl
          dsimp only [Ω_r, State.substSymB, State.removeAbs] at hcnt ⊢
          rw [hBid, hcnt_eq Ω_l.abs]
          exact hcnt)⟩
    · simpa [Ω_r, State.substSymB, List.map_map, Function.comp_def, RegionAbs.substSymB] using hnd
    · intro ℓ ⟨id, w, hg, hcw⟩
      rw [hfold_env, hfold_abs, hfold_loan]
      rw [State.substSymB_apply, Option.map_eq_some_iff] at hg
      rcases hg with ⟨z, hg₀, rfl⟩
      rw [val_containsLoanShr_substSymB_lift] at hcw
      exact hshr_e ℓ ⟨id, z, hg₀, hcw⟩
    · intro ℓ B hB hc
      rw [hfold_env, hfold_abs]
      rcases List.mem_map.mp hB with ⟨A, hA, rfl⟩
      rw [regionAbs_containsLoanShr_substSymB_lift] at hc
      exact hshr_a ℓ A hA hc
    · intro ℓ q hq
      obtain ⟨hbor, hnoc, hft⟩ := hqt ℓ q hq
      exact ⟨hcb_eq ℓ hbor, fun hc => hnoc ((hclshr_eq ℓ).mp hc), by rw [hfold_env, hfold_abs]; exact hft⟩
    · intro ℓ v_shr' hf'
      rw [findSharedLoanVal?_substSymB_lift hwf.uniqueLoanShr hwf'.uniqueLoanShr,
        Option.map_eq_some_iff] at hf'
      rcases hf' with ⟨v_shr, hf, rfl⟩
      obtain ⟨u_pl, hv_s, hSℓ, hns_u, hm⟩ := hval ℓ v_shr hf
      have hns_v : v_shr.containsSym σ_new = Bool.false := by
        cases hc : v_shr.containsSym σ_new
        · rfl
        · exfalso; exact hfresh (EnvStateITree.containsSym_of_findSharedLoanVal? hf hc)
      exact ⟨u_pl, hv_s, hSℓ, hns_u,
        valMatchesLLBCShr_substSymB_lift hns_v hρ_ne hρ_some (fun σ hne _ => hS_sym_eq σ hne) hm⟩
    · intro ℓ u_pl hv_s hq hs
      obtain ⟨w_s, hfw, hew⟩ := hagree ℓ u_pl hv_s hq hs
      have hns_w : w_s.containsSym σ_new = Bool.false := by
        cases hc : w_s.containsSym σ_new
        · rfl
        · exfalso; exact hfresh (EnvStateITree.containsSym_of_findSharedLoanVal? hfw hc)
      refine ⟨w_s.substSymB σ_new σ_old, ?_,
        evalValData_substSymB_lift hfresh hwf.uniqueLoanShr hwf'.uniqueLoanShr hρ_ne hρ_some hns_w hew⟩
      rw [findSharedLoanVal?_substSymB_lift hwf.uniqueLoanShr hwf'.uniqueLoanShr, hfw]; rfl
    · intro ℓ ℓ_pl hLe
      obtain ⟨hcl, hnshr, hnmut, heq⟩ := hL_ext ℓ ℓ_pl hLe
      exact ⟨(hcl_eq ℓ).mpr hcl, fun h => hnshr ((hclshr_eq ℓ).mp h), fun h => hnmut ((hclm_eq ℓ).mp h), heq⟩
  · isplitl [Henv]
    · rw [show Ω_r.env = Iris.Std.PartialMap.map (Val.substSymB σ_new σ_old) Ω_l.env from rfl,
        BI.BigSepM.bigSepM_map]
      iapply (BI.BigSepM.bigSepM_mono (M := StateF) fun {id v} hget => ?_) $$ Henv
      have hns_v : v.containsSym σ_new = Bool.false :=
        val_containsSym_false_of_fresh_lift hfresh (show Ω_l id = some v from hget)
      iintro Hid
      icases (OwnIdEntry_equiv id v).mp $$ Hid with ⟨%v_llbc, %hv, %⟨hvar, hno_r, hbot⟩, Hpt, Hov⟩
      iapply (OwnIdEntry_equiv id (v.substSymB σ_new σ_old)).mpr
      iexists v_llbc, hv
      isplitl []
      · ipureintro
        refine ⟨hvar, ?_, ?_⟩
        · intro hnone
          rw [valHasNoBorrowMutAndLoans_substSymB_lift]
          exact hno_r hnone
        · intro hnb
          rw [isBot_substSymB_lift] at hnb
          rw [hρ_id id]
          exact hbot hnb
      · iframe Hpt
        iapply (ownValLoanFrac_substSymB_lift hns_v hρ_ne hρ_some (fun σ hne _ => hS_sym_eq σ hne))
        iexact Hov
    · isplitl [Habs]
      · dsimp only [OwnAbsListNested, Ω_r, State.substSymB]; rw [BI.BigSepL.bigSepL_map]
        iapply (BI.BigSepL.bigSepL_mono (Φ := fun _ A =>
            OwnAbsEntryNested γt M L S S_sym ρ ctx (fracsReq A.absId) (fracsOut A.absId) A
              (edgesExtraOuts edges A.absId) (edgesExtraIns edges A.absId))
          (fun {_ A} hmem => ?_)) $$ Habs
        have hmemA : A ∈ Ω_l.abs := List.mem_of_getElem? hmem
        have hproj_symeq : ∀ σ, RegionAbs.containsProjsSym σ A = Bool.true →
            S_sym' (if σ == σ_old then σ_new else σ) = S_sym σ := by
          intro σ hc
          have hne : σ ≠ σ_new := fun he => by
            subst he
            exact hfresh (.inr ⟨A, hmemA, by simp [RegionAbs.containsSym, hc]⟩)
          exact hS_sym_eq σ hne
        rw [show (A.substSymB σ_new σ_old).absId = A.absId from rfl]
        iintro HA
        iapply (OwnAbsEntryNested.congr_env (A := A.substSymB σ_new σ_old) (ρ := ρ) (ρ' := ρ')
          (hρ_back A.absId))
        iapply (ownAbsEntryNested_substSymB_lift hproj_symeq hloanChild)
        iexact HA
      · isplitl [Hpool]
        · iexact Hpool
        · iapply (symRawShrBagOf_perm hsb_perm).mpr
          exact symRawShrBagOf_map_substSymB_lift fun σ hs => hS_sym_eq σ fun he => hσ_not_mem_sb (he ▸ hs)

theorem stateRel_substSymB_nested_sound {hlc : HasLC} {GF : BundledGFunctors}
    {Eff : LeanDev.ITree.Effect} [LLBC.Iris.LLBCGS hlc GF]
    [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] {γt : LLBC.ThreadId} {M : CoPset} {R : Type}
    {bMap : Var → Option PL.BlockId} {qTargets : FracMap}
    {L_ext : Loan → Option LLBC.Loan} {S_ext : ShrCtx} {ctx : NestedResCtx GF} {S_sym_ext : SymCtx}
    {Ω_l : State} {ρ : SemEnv Eff} {σ_new σ_old : SymId}
    {k_r : SemEnv Eff → LeanDev.ITree.ITree (LeanDev.ITree.BaseE ⊕ₑ Eff) R}
    {Φ_panic : IProp GF} {Φ : R → IProp GF}
    (hwf : NestedReorgBaseWF Ω_l ρ) (hbound : Ω_l.containsSym σ_old = Bool.true)
    (hfresh : Ω_l.FreshSym σ_new) (hvals : Ω_l.hasValsSym σ_old = Bool.true)
    (hloanChild : ∀ ℓ k, ctx.loanChildSlot? ℓ = some k → ∃ cid i, k = .childOut cid i) :
    ⊢@{IProp GF} OwnStateNestedBaseFrameAt (GF := GF) γt M bMap qTargets L_ext S_ext ctx Ω_l ρ S_sym_ext -∗
      LeanDev.ITree.Iris.wpMWith M Φ_panic
        (match ρ.getVar (.sym σ_old) with
          | some dv => k_r (ρ.setVar (.sym σ_new) dv)
          | none => k_r ρ) Φ -∗
      ∃ ρ', ⌜NestedReorgBaseWF (Ω_l.substSymB σ_new σ_old) ρ'⌝ ∗
        OwnStateNestedBaseFrameAt γt M bMap qTargets L_ext S_ext ctx (Ω_l.substSymB σ_new σ_old) ρ' S_sym_ext ∗
        LeanDev.ITree.Iris.wpMWith M Φ_panic (k_r ρ') Φ := by
  iintro Hst Hwp
  icases (stateRel_substSymB_frame_nested_lift hwf hbound hfresh hvals hloanChild) $$ Hst with ⟨%hwf', Hst'⟩
  iexists (match ρ.getVar (.sym σ_old) with
    | some dv => ρ.setVar (.sym σ_new) dv
    | none => ρ)
  isplitl []; · ipureintro; exact hwf'
  iframe Hst'
  irevert Hwp
  cases ρ.getVar (.sym σ_old) <;> (iintro Hwp; iexact Hwp)

end NestedAbsPermProjsAndSubstSymB

end LeanDev.LLBCSharp.IrisWP
