import LeanDev.LLBCSharp.IrisWP.FnSoundNestedMain
import LeanDev.LLBCSharp.IrisWP.StmtSoundDagFinal
import LeanDev.LLBCSharp.IrisWP.FnSoundDagFinal
import LeanDev.LLBCSharp.IrisWP.ReorgCompleteNested
import LeanDev.LLBCSharp.IrisWP.StateRelCompleteNested
import LeanDev.LLBCSharp.IrisWP.EvalAssignNestedLift2
import LeanDev.LLBCSharp.IrisWP.StmtSoundNestedCallFinal
import LeanDev.LLBCSharp.IrisWP.StmtSoundNestedCallMkNested
import LeanDev.LLBCSharp.IrisWP.StmtSoundNestedCallFront
import LeanDev.LLBCSharp.IrisWP.StmtSoundNestedCallPanic
import LeanDev.LLBCSharp.IrisWP.StmtSoundDagCallPanic
import LeanDev.LLBCSharp.IrisWP.StmtSoundNestedExpandSum
import LeanDev.LLBCSharp.IrisWP.StmtSoundNestedDriver

/-!
# Stage 1b Hook Assembly & Flat-Well-Formedness Bridge (`Stage1bSound`)

Assembles:
1. Pure syntactic proof that every flat Stage 1a function signature (`nestedInnerRegions = []`,
   declared regions covering all parameter/return regions, `hasSelfNestedMut = false`) satisfies
   `!τ.hasNestedMut` for every parameter and return type (`hasNestedMut_eq_false_of_flat_regions`).
2. Stage 1b `StmtNestedHooks` / `StateRelNestedInvProp` / `StmtNestedInvProp` /
   `stage1b_fn_body_sound_sym_{flat,nested}` assembly over `UniversalNestedCtxWF`
   (carrying no temporary `stage1bExitSigOK` restriction, under the structural `hflat_prog` /
   `hprog_wf` / `hws2_prog` well-formedness hypotheses).
-/

namespace LeanDev.LLBCSharp.IrisWP

open LeanDev.LLBCSharp

section FlatNoNestedMut

mutual
private theorem llbc_exists_containsRegion_of_hasBorrows :
    ∀ (τ : LLBC.Ty), τ.hasBorrows = Bool.true → ∃ ρ, τ.containsRegion ρ = Bool.true
  | .bool, h | .int, h | .unit, h | .rawPtr _, h => by simp [LLBC.Ty.hasBorrows] at h
  | .pair τ₀ τ₁, h | .sum τ₀ τ₁, h => by
    simp only [LLBC.Ty.hasBorrows, Bool.or_eq_true] at h
    rcases h with h₀ | h₁
    · obtain ⟨ρ, hρ⟩ := llbc_exists_containsRegion_of_hasBorrows τ₀ h₀
      exact ⟨ρ, by simp [LLBC.Ty.containsRegion, hρ]⟩
    · obtain ⟨ρ, hρ⟩ := llbc_exists_containsRegion_of_hasBorrows τ₁ h₁
      exact ⟨ρ, by simp [LLBC.Ty.containsRegion, hρ]⟩
  | .ref ρ _, _ | .refMut ρ _, _ => ⟨ρ, by simp [LLBC.Ty.containsRegion]⟩
  | .unsafeCell τ, h => by
    obtain ⟨ρ, hρ⟩ := llbc_exists_containsRegion_of_hasBorrows τ h
    exact ⟨ρ, by simp [LLBC.Ty.containsRegion, hρ]⟩
  | .adt s, h => by
    dsimp only [LLBC.Ty.hasBorrows] at h
    rw [LLBC.AdtSpec.hasBorrows_eq, Bool.or_eq_true] at h
    rcases h with hrs | hargs
    · cases hlist : s.regionArgs with
      | nil => simp [hlist] at hrs
      | cons r _ =>
        exact ⟨r, by rw [LLBC.Ty.containsRegion, LLBC.AdtSpec.containsRegion_eq, hlist]; simp⟩
    · have hsz : sizeOf s.typeArgs < 1 + sizeOf s := by
        cases s; simp only [LLBC.AdtSpec.typeArgs, LLBC.AdtSpec.mk.sizeOf_spec]; omega
      obtain ⟨ρ, hρ⟩ := llbc_tyList_exists_containsRegion_of_hasBorrows s.typeArgs hargs
      exact ⟨ρ, by rw [LLBC.Ty.containsRegion, LLBC.AdtSpec.containsRegion_eq, hρ, Bool.or_true]⟩
termination_by τ => sizeOf τ

private theorem llbc_tyList_exists_containsRegion_of_hasBorrows :
    ∀ (xs : LLBC.TyList), xs.hasBorrows = Bool.true → ∃ ρ, xs.containsRegion ρ = Bool.true
  | .nil, h => by simp [LLBC.TyList.hasBorrows] at h
  | .cons t ts, h => by
    simp only [LLBC.TyList.hasBorrows, Bool.or_eq_true] at h
    rcases h with ht | hts
    · obtain ⟨ρ, hρ⟩ := llbc_exists_containsRegion_of_hasBorrows t ht
      exact ⟨ρ, by simp [LLBC.TyList.containsRegion, hρ]⟩
    · obtain ⟨ρ, hρ⟩ := llbc_tyList_exists_containsRegion_of_hasBorrows ts hts
      exact ⟨ρ, by simp [LLBC.TyList.containsRegion, hρ]⟩
termination_by xs => sizeOf xs
end

mutual
private theorem llbc_mem_allRegions_of_containsRegion :
    ∀ (τ : LLBC.Ty) {ρ : LLBC.RegionVar}, τ.containsRegion ρ = Bool.true → ρ ∈ τ.allRegions
  | .bool, _, h | .int, _, h | .unit, _, h | .rawPtr _, _, h => by
    simp [LLBC.Ty.containsRegion] at h
  | .pair τ₀ τ₁, ρ, h | .sum τ₀ τ₁, ρ, h => by
    simp only [LLBC.Ty.containsRegion, Bool.or_eq_true] at h
    rcases h with h₀ | h₁
    · exact List.mem_append_left _ (llbc_mem_allRegions_of_containsRegion τ₀ h₀)
    · exact List.mem_append_right _ (llbc_mem_allRegions_of_containsRegion τ₁ h₁)
  | .ref ρ' τ, ρ, h | .refMut ρ' τ, ρ, h => by
    simp only [LLBC.Ty.containsRegion, Bool.or_eq_true, beq_iff_eq] at h
    rcases h with rfl | hτ
    · exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (llbc_mem_allRegions_of_containsRegion τ hτ)
  | .unsafeCell τ, ρ, h => llbc_mem_allRegions_of_containsRegion τ h
  | .adt s, ρ, h => by
    dsimp only [LLBC.Ty.containsRegion] at h
    rw [LLBC.AdtSpec.containsRegion_eq, Bool.or_eq_true] at h
    dsimp only [LLBC.Ty.allRegions]
    rw [LLBC.AdtSpec.allRegions_eq, List.mem_append]
    rcases h with hrs | hargs
    · exact .inl (List.contains_iff_mem.mp hrs)
    · have hsz : sizeOf s.typeArgs < 1 + sizeOf s := by
        cases s; simp only [LLBC.AdtSpec.typeArgs, LLBC.AdtSpec.mk.sizeOf_spec]; omega
      exact .inr (llbc_tyList_mem_allRegions_of_containsRegion s.typeArgs hargs)
termination_by τ => sizeOf τ

private theorem llbc_tyList_mem_allRegions_of_containsRegion :
    ∀ (xs : LLBC.TyList) {ρ : LLBC.RegionVar}, xs.containsRegion ρ = Bool.true → ρ ∈ xs.allRegions
  | .nil, _, h => by simp [LLBC.TyList.containsRegion] at h
  | .cons t ts, ρ, h => by
    simp only [LLBC.TyList.containsRegion, Bool.or_eq_true] at h
    rcases h with ht | hts
    · exact List.mem_append_left _ (llbc_mem_allRegions_of_containsRegion t ht)
    · exact List.mem_append_right _ (llbc_tyList_mem_allRegions_of_containsRegion ts hts)
termination_by xs => sizeOf xs
end

private theorem exists_containsRegion_of_hasBorrows :
    ∀ (τ : Ty), τ.hasBorrows = Bool.true → ∃ ρ, τ.containsRegion ρ = Bool.true
  | .bool, h | .int, h | .unit, h | .rawPtr _, h => by simp [Ty.hasBorrows] at h
  | .pair τ₀ τ₁, h | .sum τ₀ τ₁, h => by
    simp only [Ty.hasBorrows, Bool.or_eq_true] at h
    rcases h with h₀ | h₁
    · obtain ⟨ρ, hρ⟩ := exists_containsRegion_of_hasBorrows τ₀ h₀
      exact ⟨ρ, by simp [Ty.containsRegion, hρ]⟩
    · obtain ⟨ρ, hρ⟩ := exists_containsRegion_of_hasBorrows τ₁ h₁
      exact ⟨ρ, by simp [Ty.containsRegion, hρ]⟩
  | .ref ρ _, _ | .refMut ρ _, _ => ⟨ρ, by simp [Ty.containsRegion]⟩
  | .unsafeCell τ, h => by
    obtain ⟨ρ, hρ⟩ := exists_containsRegion_of_hasBorrows τ h
    exact ⟨ρ, by simp [Ty.containsRegion, hρ]⟩
  | .adt s, h => llbc_exists_containsRegion_of_hasBorrows (.adt s) h

private theorem mem_allRegions_of_containsRegion :
    ∀ (τ : Ty) {ρ : RegionVar}, τ.containsRegion ρ = Bool.true → ρ ∈ τ.allRegions
  | .bool, _, h | .int, _, h | .unit, _, h | .rawPtr _, _, h => by
    simp [Ty.containsRegion] at h
  | .pair τ₀ τ₁, ρ, h | .sum τ₀ τ₁, ρ, h => by
    simp only [Ty.containsRegion, Bool.or_eq_true] at h
    rcases h with h₀ | h₁
    · exact List.mem_append_left _ (mem_allRegions_of_containsRegion τ₀ h₀)
    · exact List.mem_append_right _ (mem_allRegions_of_containsRegion τ₁ h₁)
  | .ref ρ' τ, ρ, h | .refMut ρ' τ, ρ, h => by
    simp only [Ty.containsRegion, Bool.or_eq_true, beq_iff_eq] at h
    rcases h with rfl | hτ
    · exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (mem_allRegions_of_containsRegion τ hτ)
  | .unsafeCell τ, ρ, h => mem_allRegions_of_containsRegion τ h
  | .adt s, ρ, h => llbc_mem_allRegions_of_containsRegion (.adt s) h

private theorem eraseDups_eq_nil_iff {α : Type} [BEq α] [LawfulBEq α] (xs : List α) :
    xs.eraseDups = [] → xs = [] := by
  cases xs with
  | nil => intro _; rfl
  | cons x xs =>
    intro h
    have hmem : x ∈ (x :: xs).eraseDups := List.mem_eraseDups.mpr List.mem_cons_self
    rw [h] at hmem; cases hmem

private theorem hasNestedMut_eq_false_of_hasBorrows_false_local :
    ∀ (τ : Ty), τ.hasBorrows = Bool.false → τ.hasNestedMut = Bool.false
  | .bool, _ | .int, _ | .unit, _ | .rawPtr _, _ | .adt _, _ => rfl
  | .pair τ₀ τ₁, h | .sum τ₀ τ₁, h => by
    simp only [Ty.hasBorrows, Bool.or_eq_false_iff] at h
    simp [Ty.hasNestedMut, hasNestedMut_eq_false_of_hasBorrows_false_local τ₀ h.1,
      hasNestedMut_eq_false_of_hasBorrows_false_local τ₁ h.2]
  | .unsafeCell τ₀, h => hasNestedMut_eq_false_of_hasBorrows_false_local τ₀ h
  | .ref _ _, h | .refMut _ _, h => by simp [Ty.hasBorrows] at h

theorem hasNestedMut_eq_false_of_flat_regions (regions : List RegionVar) :
    ∀ (τ : Ty),
      τ.staticShapeOk = Bool.true →
      (∀ ρ ∈ τ.nonStaticRegions, ρ ∈ regions) →
      τ.hasSelfNestedMut = Bool.false →
      (∀ ρ ∈ regions, τ.collectNestedOuterRegions ρ = []) →
      τ.hasNestedMut = Bool.false
  | .bool, _, _, _, _ | .int, _, _, _, _ | .unit, _, _, _, _ | .rawPtr _, _, _, _, _ | .adt _, _, _, _, _ => rfl
  | .pair τ₀ τ₁, hshape, hregs, hself, hcol => by
    simp only [Ty.staticShapeOk, Bool.and_eq_true] at hshape
    simp only [Ty.hasSelfNestedMut, Bool.or_eq_false_iff] at hself
    have hregs₀ : ∀ ρ ∈ τ₀.nonStaticRegions, ρ ∈ regions := fun ρ h =>
      let ⟨ha, hne⟩ := (Ty.mem_nonStaticRegions_iff ρ τ₀).mp h
      hregs ρ ((Ty.mem_nonStaticRegions_iff ρ (.pair τ₀ τ₁)).mpr ⟨List.mem_append_left _ ha, hne⟩)
    have hregs₁ : ∀ ρ ∈ τ₁.nonStaticRegions, ρ ∈ regions := fun ρ h =>
      let ⟨ha, hne⟩ := (Ty.mem_nonStaticRegions_iff ρ τ₁).mp h
      hregs ρ ((Ty.mem_nonStaticRegions_iff ρ (.pair τ₀ τ₁)).mpr ⟨List.mem_append_right _ ha, hne⟩)
    have hcol' : ∀ ρ ∈ regions, τ₀.collectNestedOuterRegions ρ = [] ∧ τ₁.collectNestedOuterRegions ρ = [] := by
      intro ρ hρ
      have h1 := eraseDups_eq_nil_iff _ (hcol ρ hρ)
      exact List.append_eq_nil_iff.mp h1
    simp [Ty.hasNestedMut,
      hasNestedMut_eq_false_of_flat_regions regions τ₀ hshape.1 hregs₀ hself.1 (fun ρ hρ => (hcol' ρ hρ).1),
      hasNestedMut_eq_false_of_flat_regions regions τ₁ hshape.2 hregs₁ hself.2 (fun ρ hρ => (hcol' ρ hρ).2)]
  | .sum τ₀ τ₁, hshape, hregs, hself, hcol => by
    simp only [Ty.staticShapeOk, Bool.and_eq_true] at hshape
    simp only [Ty.hasSelfNestedMut, Bool.or_eq_false_iff] at hself
    have hregs₀ : ∀ ρ ∈ τ₀.nonStaticRegions, ρ ∈ regions := fun ρ h =>
      let ⟨ha, hne⟩ := (Ty.mem_nonStaticRegions_iff ρ τ₀).mp h
      hregs ρ ((Ty.mem_nonStaticRegions_iff ρ (.sum τ₀ τ₁)).mpr ⟨List.mem_append_left _ ha, hne⟩)
    have hregs₁ : ∀ ρ ∈ τ₁.nonStaticRegions, ρ ∈ regions := fun ρ h =>
      let ⟨ha, hne⟩ := (Ty.mem_nonStaticRegions_iff ρ τ₁).mp h
      hregs ρ ((Ty.mem_nonStaticRegions_iff ρ (.sum τ₀ τ₁)).mpr ⟨List.mem_append_right _ ha, hne⟩)
    have hcol' : ∀ ρ ∈ regions, τ₀.collectNestedOuterRegions ρ = [] ∧ τ₁.collectNestedOuterRegions ρ = [] := by
      intro ρ hρ
      have h1 := eraseDups_eq_nil_iff _ (hcol ρ hρ)
      exact List.append_eq_nil_iff.mp h1
    simp [Ty.hasNestedMut,
      hasNestedMut_eq_false_of_flat_regions regions τ₀ hshape.1.2 hregs₀ hself.1 (fun ρ hρ => (hcol' ρ hρ).1),
      hasNestedMut_eq_false_of_flat_regions regions τ₁ hshape.2 hregs₁ hself.2 (fun ρ hρ => (hcol' ρ hρ).2)]
  | .ref ρ' τ, hshape, hregs, hself, hcol => by
    dsimp only [Ty.staticShapeOk, Ty.hasNestedMut] at hshape ⊢
    by_cases hst : (ρ' == staticRegion) = Bool.true
    · simp only [hst, ↓reduceIte, Bool.and_eq_true, Bool.not_eq_true'] at hshape
      exact hasNestedMut_eq_false_of_hasBorrows_false_local τ hshape.1
    · simp only [Bool.eq_false_iff.mpr hst, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at hshape
      exact hasNestedMut_eq_false_of_flat_regions regions τ hshape.2
        (fun ρ h =>
          let ⟨ha, hne⟩ := (Ty.mem_nonStaticRegions_iff ρ τ).mp h
          hregs ρ ((Ty.mem_nonStaticRegions_iff ρ (.ref ρ' τ)).mpr ⟨List.mem_cons_of_mem _ ha, hne⟩))
        hself hcol
  | .unsafeCell τ, hshape, hregs, hself, hcol => by
    simp only [Ty.staticShapeOk, Bool.and_eq_true] at hshape
    exact hasNestedMut_eq_false_of_flat_regions regions τ hshape.2 hregs hself hcol
  | .refMut ρ' τ_in, hshape, hregs, hself, hcol => by
    dsimp only [Ty.staticShapeOk] at hshape
    by_cases hst : (ρ' == staticRegion) = Bool.true
    · simp only [hst, ↓reduceIte, Bool.and_eq_true, Bool.not_eq_true'] at hshape
      simp [Ty.hasNestedMut, hshape.1, hasNestedMut_eq_false_of_hasBorrows_false_local τ_in hshape.1]
    · simp only [Bool.eq_false_iff.mpr hst, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true,
        Bool.not_eq_true'] at hshape
      simp only [Ty.hasSelfNestedMut, Bool.or_eq_false_iff, Bool.and_eq_false_iff] at hself
      have hflat_sub : (τ_in.hasBorrows && τ_in.flatMut) = Bool.false := by
        by_cases hb : τ_in.hasBorrows = Bool.true
        · by_cases hf : τ_in.flatMut = Bool.true
          · exfalso
            obtain ⟨ρ, hρ_in⟩ := exists_containsRegion_of_hasBorrows τ_in hb
            have hρ_ne_st : ρ ≠ staticRegion := fun heq => by
              rw [heq, hshape.1] at hρ_in; cases hρ_in
            have hρ_reg : ρ ∈ regions := hregs ρ
              ((Ty.mem_nonStaticRegions_iff ρ (.refMut ρ' τ_in)).mpr
                ⟨List.mem_cons_of_mem _ (mem_allRegions_of_containsRegion τ_in hρ_in), hρ_ne_st⟩)
            have hne : ρ' ≠ ρ := by
              intro heq; subst heq
              rcases hself.1 with hbf | hcf
              · simp [hb] at hbf
              · simp [hρ_in] at hcf
            have hc := hcol ρ hρ_reg
            dsimp only [Ty.collectNestedOuterRegions] at hc
            have hcond : (ρ' != ρ && τ_in.hasBorrows && τ_in.flatMut && τ_in.containsRegion ρ) = Bool.true := by
              simp [hne, hb, hf, hρ_in]
            rw [hcond] at hc
            simp only [↓reduceIte] at hc
            have hmem : ρ' ∈ (ρ' :: τ_in.collectNestedOuterRegions ρ).eraseDups :=
              List.mem_eraseDups.mpr List.mem_cons_self
            rw [hc] at hmem; cases hmem
          · simp [Bool.eq_false_iff.mpr hf]
        · simp [Bool.eq_false_iff.mpr hb]
      have hcol_in : ∀ ρ ∈ regions, τ_in.collectNestedOuterRegions ρ = [] := by
        intro ρ hρ
        have hc := hcol ρ hρ
        dsimp only [Ty.collectNestedOuterRegions] at hc
        by_cases hcond : (ρ' != ρ && τ_in.hasBorrows && τ_in.flatMut && τ_in.containsRegion ρ) = Bool.true
        · rw [hcond] at hc; simp only [↓reduceIte] at hc
          have hmem : ρ' ∈ (ρ' :: τ_in.collectNestedOuterRegions ρ).eraseDups :=
            List.mem_eraseDups.mpr List.mem_cons_self
          rw [hc] at hmem; cases hmem
        · rw [Bool.eq_false_iff.mpr hcond] at hc
          simpa using hc
      have hnest_in := hasNestedMut_eq_false_of_flat_regions regions τ_in hshape.2
        (fun ρ h =>
          let ⟨ha, hne⟩ := (Ty.mem_nonStaticRegions_iff ρ τ_in).mp h
          hregs ρ ((Ty.mem_nonStaticRegions_iff ρ (.refMut ρ' τ_in)).mpr ⟨List.mem_cons_of_mem _ ha, hne⟩))
        hself.2 hcol_in
      simp [Ty.hasNestedMut, hflat_sub, hnest_in]

theorem hasNestedMut_eq_false_of_nestedInnerRegions_nil
    {fd : FunDecl}
    (hnested : fd.nestedInnerRegions = [])
    (hwf : fd.regionsStaticWF = Bool.true)
    (hself : hasSelfNestedMut fd.params fd.retTy = Bool.false) :
    (∀ p ∈ fd.params, p.2.hasNestedMut = Bool.false) ∧ fd.retTy.hasNestedMut = Bool.false := by
  have hregs_p := FunDecl.regionsStaticWF_params_nonStaticRegions hwf
  have hregs_r := FunDecl.regionsStaticWF_ret_nonStaticRegions hwf
  have hshape_p := FunDecl.regionsStaticWF_params_staticShapeOk hwf
  have hshape_r := FunDecl.regionsStaticWF_ret_staticShapeOk hwf
  have houter_nil : ∀ ρ ∈ fd.regions, outerRegionsOfInner fd.params fd.retTy ρ = [] := by
    intro ρ hρ
    have hfilt : fd.regions.filter (fun r => isNestedInnerRegion fd.params fd.retTy r) = [] := hnested
    have hnot : isNestedInnerRegion fd.params fd.retTy ρ = Bool.false := by
      cases h : isNestedInnerRegion fd.params fd.retTy ρ with
      | false => rfl
      | true =>
        have hmem : ρ ∈ fd.regions.filter (fun r => isNestedInnerRegion fd.params fd.retTy r) :=
          List.mem_filter.mpr ⟨hρ, h⟩
        rw [hfilt] at hmem; cases hmem
    dsimp only [isNestedInnerRegion] at hnot
    exact List.isEmpty_iff.mp (by simpa using hnot)
  have hcol_split : ∀ ρ ∈ fd.regions,
      (∀ p ∈ fd.params, p.2.collectNestedOuterRegions ρ = []) ∧
      fd.retTy.collectNestedOuterRegions ρ = [] := by
    intro ρ hρ
    have ho := eraseDups_eq_nil_iff _ (houter_nil ρ hρ)
    dsimp only [outerRegionsOfInner] at ho
    rw [List.append_eq_nil_iff, List.flatMap_eq_nil_iff] at ho
    exact ⟨fun p hp => ho.1 p hp, ho.2⟩
  simp only [hasSelfNestedMut, Bool.or_eq_false_iff, List.any_eq_false] at hself
  refine ⟨?_, hasNestedMut_eq_false_of_flat_regions fd.regions fd.retTy hshape_r hregs_r hself.2
    (fun ρ hρ => (hcol_split ρ hρ).2)⟩
  intro p hp
  have hself_p : p.2.hasSelfNestedMut = Bool.false := by
    cases h : p.2.hasSelfNestedMut with
    | false => rfl
    | true => exact absurd h (hself.1 p hp)
  exact hasNestedMut_eq_false_of_flat_regions fd.regions p.2 (hshape_p p hp) (hregs_p p hp) hself_p
    (fun ρ hρ => (hcol_split ρ hρ).1 p hp)

theorem wellShapedNested2Sig_of_nestedInnerRegions_nil (fd : FunDecl)
    (hnested : fd.nestedInnerRegions = []) :
    wellShapedNested2Sig fd.regions (fd.params.map Prod.snd) fd.retTy = Bool.true := by
  have hni : nestedInnerRegionsOf fd.regions (fd.params.map Prod.snd) fd.retTy = [] := by
    have hfilt : nestedInnerRegionsOf fd.regions (fd.params.map Prod.snd) fd.retTy =
        fd.regions.filter (fun ρ => isNestedInnerRegion fd.params fd.retTy ρ) := by
      dsimp only [nestedInnerRegionsOf]
      congr 1; funext ρ
      dsimp only [isNestedInnerRegion, outerRegionsOfInner]
      simp only [List.flatMap_map]
    rw [hfilt]
    exact hnested
  dsimp only [wellShapedNested2Sig]
  rw [hni]
  rfl

private theorem flatMut_of_hasNestedMut_false_of_nestedMutShapeOk :
    ∀ {τ : Ty}, τ.hasNestedMut = Bool.false → τ.nestedMutShapeOk = Bool.true →
      τ.flatMut = Bool.true
  | .bool, _, _ | .int, _, _ | .unit, _, _ | .rawPtr _, _, _ => rfl
  | .pair τ₀ τ₁, hn, hs => by
    simp only [Ty.hasNestedMut, Bool.or_eq_false_iff] at hn
    simp only [Ty.nestedMutShapeOk, Bool.and_eq_true] at hs
    simp [Ty.flatMut, flatMut_of_hasNestedMut_false_of_nestedMutShapeOk hn.1 hs.1,
      flatMut_of_hasNestedMut_false_of_nestedMutShapeOk hn.2 hs.2]
  | .sum τ₀ τ₁, hn, hs => by
    simp only [Ty.hasNestedMut, Bool.or_eq_false_iff] at hn
    simp only [Ty.nestedMutShapeOk, Bool.and_eq_true] at hs
    simp [Ty.flatMut, flatMut_of_hasNestedMut_false_of_nestedMutShapeOk hn.1 hs.1,
      flatMut_of_hasNestedMut_false_of_nestedMutShapeOk hn.2 hs.2]
  | .ref _ _, _, hs => hs
  | .unsafeCell _, _, hs => hs
  | .adt _, _, hs => hs
  | .refMut _ τ_in, hn, hs => by
    simp only [Ty.hasNestedMut, Bool.or_eq_false_iff, Bool.and_eq_false_iff] at hn
    have hfl := flatMut_of_hasNestedMut_false_of_nestedMutShapeOk hn.2 hs
    rcases hn.1 with hnb | hnf
    · simp [Ty.flatMut, hnb]
    · simp [hfl] at hnf

theorem collectNestedOuterRegionsDag_eq_nil_of_hasNestedMut_false (ρ : RegionVar) :
    ∀ {τ : Ty}, τ.hasNestedMut = Bool.false → τ.collectNestedOuterRegionsDag ρ = [] := by
  intro τ
  induction τ with
  | bool | int | unit | rawPtr _ | adt _ => intro _; rfl
  | pair τ₀ τ₁ ih₀ ih₁ =>
    intro hn
    simp only [Ty.hasNestedMut, Bool.or_eq_false_iff] at hn
    simp [Ty.collectNestedOuterRegionsDag, ih₀ hn.1, ih₁ hn.2]
  | sum τ₀ τ₁ ih₀ ih₁ =>
    intro hn
    simp only [Ty.hasNestedMut, Bool.or_eq_false_iff] at hn
    simp [Ty.collectNestedOuterRegionsDag, ih₀ hn.1, ih₁ hn.2]
  | ref _ τ ih | unsafeCell τ ih =>
    intro hn; exact ih hn
  | refMut ρ' τ_in ih =>
    intro hn
    simp only [Ty.hasNestedMut, Bool.or_eq_false_iff, Bool.and_eq_false_iff] at hn
    have hrest := ih hn.2
    have hcond : (ρ' != ρ && τ_in.hasBorrows && τ_in.nestedMutShapeOk && τ_in.containsRegion ρ) = Bool.false := by
      cases hb : τ_in.hasBorrows
      · simp
      · cases hs : τ_in.nestedMutShapeOk
        · simp
        · have hfl := flatMut_of_hasNestedMut_false_of_nestedMutShapeOk hn.2 hs
          rcases hn.1 with hnb | hnf
          · simp [hb] at hnb
          · simp [hfl] at hnf
    simp [Ty.collectNestedOuterRegionsDag, hcond, hrest]

theorem nestedInnerRegionsDagOf_eq_nil_of_hasNestedMut_false
    (regions : List RegionVar) (params : List (Var × Ty)) (retTy : Ty)
    (hp : ∀ p ∈ params, p.2.hasNestedMut = Bool.false)
    (hr : retTy.hasNestedMut = Bool.false) :
    nestedInnerRegionsDagOf regions (params.map Prod.snd) retTy = [] := by
  dsimp only [nestedInnerRegionsDagOf]
  rw [List.filter_eq_nil_iff]
  intro ρ _ htrue
  have hne : (outerRegionsOfInnerDag ((params.map Prod.snd).map fun τ => ("", τ)) retTy ρ).isEmpty = Bool.false := by
    simpa [isNestedInnerRegionDag] using htrue
  dsimp only [outerRegionsOfInnerDag] at hne
  have hfp : (((params.map Prod.snd).map fun τ => ("", τ)).flatMap
      fun x => Ty.collectNestedOuterRegionsDag ρ x.2) = [] := by
    rw [List.flatMap_eq_nil_iff]
    intro q hq
    obtain ⟨τ, hτ, rfl⟩ := List.mem_map.mp hq
    obtain ⟨p, hp_mem, rfl⟩ := List.mem_map.mp hτ
    exact collectNestedOuterRegionsDag_eq_nil_of_hasNestedMut_false ρ (hp p hp_mem)
  have hfr : retTy.collectNestedOuterRegionsDag ρ = [] :=
    collectNestedOuterRegionsDag_eq_nil_of_hasNestedMut_false ρ hr
  simp only [List.flatMap_map] at hfp hne
  rw [hfp, hfr] at hne
  cases hne

theorem nestedInnerRegionsDag_eq_nil_of_nestedInnerRegions_nil {fd : FunDecl}
    (hnested : fd.nestedInnerRegions = [])
    (hwf : fd.regionsStaticWF = Bool.true)
    (hself : hasSelfNestedMut fd.params fd.retTy = Bool.false) :
    nestedInnerRegionsDagOf fd.regions (fd.params.map Prod.snd) fd.retTy = [] := by
  obtain ⟨hp, hr⟩ := hasNestedMut_eq_false_of_nestedInnerRegions_nil hnested hwf hself
  exact nestedInnerRegionsDagOf_eq_nil_of_hasNestedMut_false fd.regions fd.params fd.retTy hp hr

theorem isStage1aFlatSig_of_nestedInnerRegions_nil {fd : FunDecl}
    (hnested : fd.nestedInnerRegions = [])
    (hwf : fd.regionsStaticWF = Bool.true)
    (hself : hasSelfNestedMut fd.params fd.retTy = Bool.false)
    (hout : fd.outlives = []) :
    fd.isStage1aFlatSig = Bool.true := by
  have hdag := nestedInnerRegionsDag_eq_nil_of_nestedInnerRegions_nil hnested hwf hself
  simp [FunDecl.isStage1aFlatSig, hdag, hout]

end FlatNoNestedMut

section Stage1bAssembly

open _root_.Iris _root_.Iris.Std _root_.Iris.Algebra _root_.Iris.BI
open _root_.Iris.ProofMode

private theorem nestedInnerRegionsOf_eq_self (regions : List RegionVar) (params : List (Var × Ty)) (retTy : Ty) :
    nestedInnerRegionsOf regions (params.map Prod.snd) retTy =
      regions.filter (fun ρ => isNestedInnerRegion params retTy ρ) := by
  dsimp only [nestedInnerRegionsOf]
  congr 1; funext ρ
  dsimp only [isNestedInnerRegion, outerRegionsOfInner]
  simp only [List.flatMap_map]

theorem funSpecPreBody_to_nested {hlc : HasLC} (γt : LLBC.ThreadId) (E : CoPset)
    {GF : BundledGFunctors} [LLBC.Iris.LLBCGS hlc GF]
    {Eff : LeanDev.ITree.Effect} [LeanDev.ITree.Iris.HasMagicSpecs GF Eff]
    {prog : Prog} (fnEnv : FnEnv Eff)
    (i : FunSpecIdx (hlc := hlc) (GF := GF) (Eff := Eff) prog)
    (hflat : i.fd.isStage1aFlatSig = Bool.true) :
    funSpecPreBody γt E fnEnv i ⊢
      funSpecPreBodyNested γt E fnEnv
        ⟨i.fnName, i.fd, i.hfd, i.arg_pls, i.arg_llbcs, i.arg_hvs, i.shrArgs,
          i.hlen_pls, i.Φ_fail, i.Ψ_itree⟩ := by
  unfold funSpecPreBody funSpecPreBodyNested
  simp only [hflat, ↓reduceIte]
  iintro ⟨%f_sem, %⟨hfn, hl1, hl2, htm, hshr⟩, Hargs, Hraw, Hwp⟩
  iexists f_sem
  isplitl []
  · ipureintro
    exact ⟨hfn, hl1, hl2, trivial, htm, hshr⟩
  · iframe Hargs Hraw Hwp

theorem stage1b_stateRel_inv {hlc : HasLC} (GF : BundledGFunctors) [LLBC.Iris.LLBCGS hlc GF]
    (Eff : LeanDev.ITree.Effect) [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] :
    StateRelNestedInvProp (hlc := hlc) GF Eff (fun ctx _ => UniversalNestedCtxWF ctx) :=
  fun {_ _ _ _ _ _ _ _ _} hsub {_ _ _ _ _ _ _} hrel hwf hctx =>
    stateRelNestedSoundProp_holds (hlc := hlc) (GF := GF) (Eff := Eff) hsub hrel hwf hctx

theorem stage1b_stmt_hooks {hlc : HasLC} (GF : BundledGFunctors) [LLBC.Iris.LLBCGS hlc GF]
    (Eff : LeanDev.ITree.Effect) [LeanDev.ITree.Iris.HasMagicSpecs GF Eff]
    (prog : Prog)
    (hprog_wf : ∀ (fn : FunName) (fd : FunDecl), prog.findFun? fn = some fd →
      fd.regions.Nodup ∧
      (∀ p ∈ fd.params, ∀ ρ ∈ p.2.nonStaticRegions, ρ ∈ fd.regions) ∧
      (∀ ρ ∈ fd.retTy.nonStaticRegions, ρ ∈ fd.regions) ∧
      (nestedInnerRegionsOf fd.regions (fd.params.map Prod.snd) fd.retTy = [] →
        (fd.params.map Prod.snd).all (fun τ => !τ.hasNestedMut) = Bool.true ∧
        fd.retTy.hasNestedMut = Bool.false) ∧
      (nestedInnerRegionsOf fd.regions (fd.params.map Prod.snd) fd.retTy ≠ [] →
        (fd.params.map Prod.snd).all Ty.noRefInRef = Bool.true) ∧
      (fd.nestedInnerRegionsDag ≠ [] →
        (fd.params.map Prod.snd).all Ty.noRefInRef = Bool.true)) :
    StmtNestedHooks (hlc := hlc) GF Eff UniversalNestedCtxWF prog where
  reorg := reorgNestedSoundProp (hlc := hlc) (GF := GF) (Eff := Eff)
  stateRel := stateRelNestedSoundProp_holds (hlc := hlc) (GF := GF) (Eff := Eff)
  assign := evalAssignNestedSoundProp_holds (GF := GF) (Eff := Eff)
  call := stmt_callSymbolic_nested_callProp_of_postHooks (GF := GF) (Eff := Eff)
    (fun hCtx_pres hCtxWF =>
      call_flat_in_nested_post_assign UniversalNestedCtxWFFront hCtx_pres hCtxWF)
    (call_nested_post_assign_hook UniversalNestedCtxWFFront)
    prog (fun fn fd hf =>
      let ⟨h1, h2, h3, h4, h5, _⟩ := hprog_wf fn fd hf
      ⟨h1, h2, h3, h4, h5⟩)
  callDagSound := stmt_callSymbolic_dag_sound GF Eff prog
    (fun fn fd hf => ⟨(hprog_wf fn fd hf).2.1,
      fun hne τ hτ => List.all_eq_true.mp ((hprog_wf fn fd hf).2.2.2.2.2 hne) τ hτ⟩)
  callWithPanic := stmt_callSymbolicNestedWithPanic_sound GF Eff prog
    (fun fn fd hf =>
      let ⟨h1, h2, h3, h4, h5, _⟩ := hprog_wf fn fd hf
      ⟨h1, h2, h3, h4, h5⟩)
  callDagWithPanic := stmt_callSymbolicDagWithPanic_sound GF Eff prog
    (fun fn fd hf => ⟨(hprog_wf fn fd hf).2.1,
      fun hne τ hτ => List.all_eq_true.mp ((hprog_wf fn fd hf).2.2.2.2.2 hne) τ hτ⟩)
  expandSum := expandSymSum_nested_sound (GF := GF) (Eff := Eff)
    (fun _ hctx ℓ₁ k₁ hk₁ => hctx.loanChildSlot_isChildOut ℓ₁ k₁ hk₁)

theorem stage1b_stmt_inv {hlc : HasLC} (GF : BundledGFunctors) [LLBC.Iris.LLBCGS hlc GF]
    (Eff : LeanDev.ITree.Effect) [LeanDev.ITree.Iris.HasMagicSpecs GF Eff]
    (prog : Prog)
    (hprog_wf : ∀ (fn : FunName) (fd : FunDecl), prog.findFun? fn = some fd →
      fd.regions.Nodup ∧
      (∀ p ∈ fd.params, ∀ ρ ∈ p.2.nonStaticRegions, ρ ∈ fd.regions) ∧
      (∀ ρ ∈ fd.retTy.nonStaticRegions, ρ ∈ fd.regions) ∧
      (nestedInnerRegionsOf fd.regions (fd.params.map Prod.snd) fd.retTy = [] →
        (fd.params.map Prod.snd).all (fun τ => !τ.hasNestedMut) = Bool.true ∧
        fd.retTy.hasNestedMut = Bool.false) ∧
      (nestedInnerRegionsOf fd.regions (fd.params.map Prod.snd) fd.retTy ≠ [] →
        (fd.params.map Prod.snd).all Ty.noRefInRef = Bool.true) ∧
      (fd.nestedInnerRegionsDag ≠ [] →
        (fd.params.map Prod.snd).all Ty.noRefInRef = Bool.true)) :
    StmtNestedInvPropDag (hlc := hlc) GF Eff (fun ctx _ => UniversalNestedCtxWF ctx) prog := by
  intro γt st E R fnEnv bMap env qTargets L_ext S_ext S_sym_ext ctx hsub hregs henv Ω s S K e heval
  ihave Hstmt := stmt_sound_nested (γt := γt) (st := st) (E := E) (GF := GF) (Eff := Eff)
    (CtxWF := UniversalNestedCtxWF) (qTargets := qTargets) (L_ext := L_ext)
    (S_ext := S_ext) (S_sym_ext := S_sym_ext) hsub hregs henv
    (stage1b_stmt_hooks GF Eff prog hprog_wf) heval
  unfold StmtNestedInvGoal
  iintro #Hspecs %ρ %Φ_fail %Ψ %hpre Hfr Hwp
  irevert Hstmt; unfold StmtGoalNested; iintro Hstmt
  rw [show (fun w => BranchNestedInvPost (fun ctx _ => UniversalNestedCtxWF ctx) γt E bMap qTargets
      L_ext S_ext S_sym_ext S K Φ_fail Ψ w) =
    (fun w => BranchPostNested UniversalNestedCtxWF γt E bMap qTargets
      L_ext S_ext S_sym_ext S K Φ_fail Ψ w) from rfl]
  iapply Hstmt $$ Hspecs %ρ %ctx %Φ_fail %Ψ %hpre Hfr Hwp

theorem stage1b_fn_body_sound_sym_flat {hlc : HasLC} {γt : LLBC.ThreadId} {st : Iris.Stuckness} {E : CoPset}
    {GF : BundledGFunctors} [LLBC.Iris.LLBCGS hlc GF]
    {Eff : LeanDev.ITree.Effect} [instM : LeanDev.ITree.Iris.HasMagicSpecs GF Eff]
    (hsub : ↑LLBC.Iris.syncN ⊆ E)
    {prog_sym : Prog} {fnEnv : FnEnv Eff}
    (hregions : ∀ fn fd_s, prog_sym.findFun? fn = some fd_s → fd_s.regions.Nodup)
    {fd : LLBC.FunDecl} {f_sem : FnSem Eff}
    {i : FunSpecIdx (hlc := hlc) (GF := GF) (Eff := Eff) prog_sym}
    (hi_fd : i.fd = toSymbolicFunDecl fd)
    (hfind_sem : fnEnv i.fnName = some f_sem)
    (hbc : BorrowChecksSem prog_sym fnEnv (toSymbolicFunDecl fd) f_sem)
    (hflat_prog : ∀ fn fd_s, prog_sym.findFun? fn = some fd_s →
      fd_s.nestedInnerRegions = [] ∧
      fd_s.regionsStaticWF = Bool.true ∧
      hasSelfNestedMut fd_s.params fd_s.retTy = Bool.false ∧
      fd_s.outlives = []) :
    ⊢@{IProp GF}
      □ ProgFnSpecs γt st E prog_sym fnEnv -∗
      funSpecPreBody γt E fnEnv i -∗
      ∀ (calleeEnv : PL.Iris.VarEnv) (paramBlocks localBlocks' : List PL.BlockId) (retBlock : PL.BlockId),
        ⌜paramBlocks.length = i.arg_pls.length ∧
          localBlocks'.length = (PL.compileFunDecl fd).locals.length ∧
          (∀ x, calleeEnv x =
            PL.lookupVarBlock
              ((PL.compileFunDecl fd).params.zip paramBlocks ++
                ((PL.compileFunDecl fd).retVar, retBlock) ::
                  ((PL.compileFunDecl fd).locals.map Prod.fst).zip localBlocks') x)⌝ -∗
        (retBlock ↦sz fd.retTy.sizeof) -∗
        (⟨retBlock, 0⟩ ↦slice (List.replicate fd.retTy.sizeof .bot)) -∗
        PL.Iris.ownBlocks (paramBlocks.zip i.arg_pls ++
          localBlocks'.zip ((PL.compileFunDecl fd).locals.map (fun p => List.replicate p.2 .bot))) -∗
        LLBC.Iris.LWP γt (PL.Iris.Expr.callWrap (paramBlocks ++ localBlocks') retBlock fd.retTy.sizeof
            (PL.Iris.toRuntimeStmt calleeEnv (PL.compileFunDecl fd).body)) st E (funSpecPost γt E i) := by
  rcases instM with ⟨ms, p₀⟩
  let instBody : LeanDev.ITree.Iris.HasMagicSpecs GF Eff :=
    { mspecs := ms
      pureShr := Bool.true }
  rw [progFnSpecs_congr_mspecs ⟨ms, p₀⟩ instBody rfl,
    funSpecPreBody_congr_mspecs ⟨ms, p₀⟩ instBody rfl,
    funSpecPost_congr_mspecs ⟨ms, p₀⟩ instBody rfl]
  letI : LeanDev.ITree.Iris.HasMagicSpecs GF Eff := instBody
  have hprog_wf : ∀ (fn : FunName) (fd_s : FunDecl), prog_sym.findFun? fn = some fd_s →
      fd_s.regions.Nodup ∧
      (∀ p ∈ fd_s.params, ∀ ρ ∈ p.2.nonStaticRegions, ρ ∈ fd_s.regions) ∧
      (∀ ρ ∈ fd_s.retTy.nonStaticRegions, ρ ∈ fd_s.regions) ∧
      (nestedInnerRegionsOf fd_s.regions (fd_s.params.map Prod.snd) fd_s.retTy = [] →
        (fd_s.params.map Prod.snd).all (fun τ => !τ.hasNestedMut) = Bool.true ∧
        fd_s.retTy.hasNestedMut = Bool.false) ∧
      (nestedInnerRegionsOf fd_s.regions (fd_s.params.map Prod.snd) fd_s.retTy ≠ [] →
        (fd_s.params.map Prod.snd).all Ty.noRefInRef = Bool.true) ∧
      (fd_s.nestedInnerRegionsDag ≠ [] →
        (fd_s.params.map Prod.snd).all Ty.noRefInRef = Bool.true) := by
    intro fn fd_s hf
    obtain ⟨hnest, hwf, hself, _hout⟩ := hflat_prog fn fd_s hf
    obtain ⟨hnn_p, hnn_r⟩ := hasNestedMut_eq_false_of_nestedInnerRegions_nil hnest hwf hself
    have hdag_nil : fd_s.nestedInnerRegionsDag = [] :=
      nestedInnerRegionsDag_eq_nil_of_nestedInnerRegions_nil hnest hwf hself
    refine ⟨hregions fn fd_s hf,
      FunDecl.regionsStaticWF_params_nonStaticRegions hwf,
      FunDecl.regionsStaticWF_ret_nonStaticRegions hwf,
      fun _ => ⟨?_, hnn_r⟩,
      fun hne => absurd (by rw [nestedInnerRegionsOf_eq_self]; exact hnest) hne,
      fun hne => absurd hdag_nil hne⟩
    rw [List.all_eq_true]
    intro τ hτ
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hτ
    simp [hnn_p p hp]
  have hnested_fd : (toSymbolicFunDecl fd).nestedInnerRegions = [] := by
    have h := (hflat_prog i.fnName i.fd i.hfd).1
    rwa [hi_fd] at h
  have hpure_or_noshr : (toSymbolicFunDecl fd).params.any (fun p => p.2.hasShrBorrows) = Bool.false ∨
      LeanDev.ITree.Iris.pureShrM GF Eff = Bool.true :=
    .inr rfl
  let i_nest : FunSpecIdxNested (hlc := hlc) (GF := GF) (Eff := Eff) prog_sym :=
    { fnName := i.fnName
      fd := i.fd
      hfd := i.hfd
      arg_pls := i.arg_pls
      arg_llbcs := i.arg_llbcs
      arg_hvs := i.arg_hvs
      shrArgs := i.shrArgs
      hlen_pls := i.hlen_pls
      Φ_fail := i.Φ_fail
      Ψ_itree := i.Ψ_itree }
  have hflat_i : i.fd.isStage1aFlatSig = Bool.true := by
    obtain ⟨hnest, hwf, hself, hout⟩ := hflat_prog i.fnName i.fd i.hfd
    exact isStage1aFlatSig_of_nestedInnerRegions_nil hnest hwf hself hout
  iintro #Hall Hpre %calleeEnv %paramBlocks %localBlocks' %retBlock Hlens Hret_sz Hret_sl Hblocks
  ihave #Hall_nest : □ ProgFnSpecsNested γt st E prog_sym fnEnv $$ []
  · iintro !>
    unfold ProgFnSpecsNested LLBC.Iris.LAllFnSpecs
    iintro %j Hpre_j
    have hflat_j : j.fd.isStage1aFlatSig = Bool.true := by
      obtain ⟨hnest, hwf, hself, hout⟩ := hflat_prog j.fnName j.fd j.hfd
      exact isStage1aFlatSig_of_nestedInnerRegions_nil hnest hwf hself hout
    let j₀ : FunSpecIdx (hlc := hlc) (GF := GF) (Eff := Eff) prog_sym :=
      ⟨j.fnName, j.fd, j.hfd, j.arg_pls, j.arg_llbcs, j.arg_hvs, j.shrArgs, j.hlen_pls, j.Φ_fail, j.Ψ_itree⟩
    have hpre_eq := funSpecPreNested_eq_funSpecPre γt E fnEnv j hflat_j
    have hpost_eq := funSpecPostNested_eq_funSpecPost γt E j hflat_j
    irevert Hpre_j; rw [hpre_eq]; iintro Hpre_j
    dsimp only [funSpecFnNested, funSpecArgsNested]
    rw [hpost_eq,
      show PL.Iris.Expr.call j.fnName (PL.Iris.EctxItem.valExprs j.arg_pls) =
        PL.Iris.Expr.call (funSpecFn j₀) (PL.Iris.EctxItem.valExprs (funSpecArgs j₀)) from rfl]
    irevert Hall; unfold ProgFnSpecs LLBC.Iris.LAllFnSpecs; iintro #Hall_u
    iapply Hall_u $$ %j₀ Hpre_j
  ihave Hpre_nest := funSpecPreBody_to_nested γt E fnEnv i hflat_i $$ Hpre
  rw [← funSpecPostNested_eq_funSpecPost γt E i_nest hflat_i]
  iapply (fn_body_sound_sym_flat_in_nested (γt := γt) (st := st) hsub
    (stage1b_stateRel_inv GF Eff)
    (stage1b_stmt_inv GF Eff prog_sym hprog_wf)
    hregions (i := i_nest) hi_fd hfind_sem hnested_fd hbc hpure_or_noshr) $$
    Hall_nest Hpre_nest %calleeEnv %paramBlocks %localBlocks' %retBlock Hlens Hret_sz Hret_sl Hblocks

theorem stage1b_fn_body_sound_sym_nested {hlc : HasLC} {γt : LLBC.ThreadId}
    {st : Iris.Stuckness} {E : CoPset} {GF : BundledGFunctors} [LLBC.Iris.LLBCGS hlc GF]
    {Eff : LeanDev.ITree.Effect} [LeanDev.ITree.Iris.HasMagicSpecs GF Eff]
    (hsub : ↑LLBC.Iris.syncN ⊆ E)
    {prog : Prog}
    (hprog_wf : ∀ (fn : FunName) (fd_s : FunDecl), prog.findFun? fn = some fd_s →
      fd_s.regions.Nodup ∧
      (∀ p ∈ fd_s.params, ∀ ρ ∈ p.2.nonStaticRegions, ρ ∈ fd_s.regions) ∧
      (∀ ρ ∈ fd_s.retTy.nonStaticRegions, ρ ∈ fd_s.regions) ∧
      (nestedInnerRegionsOf fd_s.regions (fd_s.params.map Prod.snd) fd_s.retTy = [] →
        (fd_s.params.map Prod.snd).all (fun τ => !τ.hasNestedMut) = Bool.true ∧
        fd_s.retTy.hasNestedMut = Bool.false) ∧
      (nestedInnerRegionsOf fd_s.regions (fd_s.params.map Prod.snd) fd_s.retTy ≠ [] →
        (fd_s.params.map Prod.snd).all Ty.noRefInRef = Bool.true) ∧
      (fd_s.nestedInnerRegionsDag ≠ [] →
        (fd_s.params.map Prod.snd).all Ty.noRefInRef = Bool.true))
    {fnEnv : FnEnv Eff} {fd : SafeFunDecl} {f_sem : FnSem Eff}
    {i : FunSpecIdxNested (hlc := hlc) (GF := GF) (Eff := Eff) prog}
    (hi_fd : i.fd = fd.toSymbolicFunDecl) (hfind_sem : fnEnv i.fnName = some f_sem)
    (hne : fd.toSymbolicFunDecl.nestedInnerRegions ≠ [])
    (hbc : BorrowChecksSemNested prog fnEnv fd.toSymbolicFunDecl f_sem)
    (hpure : LeanDev.ITree.Iris.pureShrM GF Eff = Bool.true) :
    ⊢@{IProp GF}
      □ ProgFnSpecsNested γt st E prog fnEnv -∗
      funSpecPreBodyNested γt E fnEnv i -∗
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
          st E (funSpecPostNested γt E i) :=
  fn_body_sound_sym_nested hsub
    (stage1b_stateRel_inv GF Eff)
    (stage1b_stmt_inv GF Eff prog hprog_wf)
    (fun fn fd' hf => (hprog_wf fn fd' hf).1)
    hi_fd hfind_sem hne hbc hpure

/-- Stage 2b soundness for general DAG functions (`BorrowChecksSemDag`),
    wrapping `FnSoundDagFinal.fn_body_sound_sym_dag` over `stage1b_stmt_hooks`. -/
theorem stage1b_fn_body_sound_sym_dag {hlc : HasLC} {γt : LLBC.ThreadId}
    {st : Iris.Stuckness} {E : CoPset} {GF : BundledGFunctors} [LLBC.Iris.LLBCGS hlc GF]
    {Eff : LeanDev.ITree.Effect} [LeanDev.ITree.Iris.HasMagicSpecs GF Eff]
    (hsub : ↑LLBC.Iris.syncN ⊆ E)
    {prog : Prog}
    (hprog_wf : ∀ (fn : FunName) (fd_s : FunDecl), prog.findFun? fn = some fd_s →
      fd_s.regions.Nodup ∧
      (∀ p ∈ fd_s.params, ∀ ρ ∈ p.2.nonStaticRegions, ρ ∈ fd_s.regions) ∧
      (∀ ρ ∈ fd_s.retTy.nonStaticRegions, ρ ∈ fd_s.regions) ∧
      (nestedInnerRegionsOf fd_s.regions (fd_s.params.map Prod.snd) fd_s.retTy = [] →
        (fd_s.params.map Prod.snd).all (fun τ => !τ.hasNestedMut) = Bool.true ∧
        fd_s.retTy.hasNestedMut = Bool.false) ∧
      (nestedInnerRegionsOf fd_s.regions (fd_s.params.map Prod.snd) fd_s.retTy ≠ [] →
        (fd_s.params.map Prod.snd).all Ty.noRefInRef = Bool.true) ∧
      (fd_s.nestedInnerRegionsDag ≠ [] →
        (fd_s.params.map Prod.snd).all Ty.noRefInRef = Bool.true))
    {fnEnv : FnEnv Eff} {fd : SafeFunDecl} {f_sem : FnSem Eff}
    {i : FunSpecIdxNested (hlc := hlc) (GF := GF) (Eff := Eff) prog}
    (hi_fd : i.fd = fd.toSymbolicFunDecl) (hfind_sem : fnEnv i.fnName = some f_sem)
    (hnot1b : fd.toSymbolicFunDecl.isStage1bNested2Sig = Bool.false)
    (hbc : BorrowChecksSemDag prog fnEnv fd.toSymbolicFunDecl f_sem)
    (hpure : LeanDev.ITree.Iris.pureShrM GF Eff = Bool.true) :
    ⊢@{IProp GF}
      □ ProgFnSpecsNested γt st E prog fnEnv -∗
      funSpecPreBodyNested γt E fnEnv i -∗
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
          st E (funSpecPostNested γt E i) :=
  fn_body_sound_sym_dag hsub (stage1b_stmt_hooks GF Eff prog hprog_wf)
    (fun fn fd' hf => (hprog_wf fn fd' hf).1) hi_fd hfind_sem hnot1b hbc hpure

end Stage1bAssembly

end LeanDev.LLBCSharp.IrisWP
