import LeanDev.LLBCSharp.Generic.SubstStateRelFanout

/-!
# Generic State Refinement & Join Simulation (Fan-Out Mode) — Main Module (`Generic/SubstStateRelFanoutMain.lean`)

Companion module to `Generic/SubstStateRelFanout.lean` completing fan-out lowering
(`expandRefMut = false`, `loanOf = fun _ => 0`):
1. `substSymBAt` lowering (`stateRelGen_substSymBAt_substFanout`, Regimes 1 & 3).
2. `MergeAbs*` fan-out lowering (`buildMergeTriplesFanout`, `MergeConcreteValidFanout`,
   `stateRelGen_mergeAbs_substFanout`, `stateRelGen_mergeAbsWaits_substFanout`,
   `stateRelGen_mergeParentChildWaits_substFanout`) covering both `fanoutCount ≤ 1`
   and pairwise-fanned (`k ≥ 2`) merges uniformly.
3. Computable `synthStateRelGenITreeFanout`, plain-`Prop` `StateRelGen.validFanout`,
   `stateRelGen_erasedAbsEmptyVals_fan`, `stateRelGen_pipePairsAdjacent_fan`,
   `stateRelGen_substFanout`, and `joinStateGen_substFanout`.
-/

namespace LeanDev.LLBCSharp.Generic

open LeanDev.LLBCSharp
open LeanDev.ITree (Effect ITree BaseE)

/-! ## Section 1: `substSymBAt` Lowering (`Regime 1` & `Regime 3`) -/

private theorem gVal_subst_containsSym_of_lookup_symB_fan (θ : TySubst)
    (σ_old : LLBCSharp.SymId) (τ : GTy) (hbor : (substGTySym θ τ).hasBorrows = true) :
    ∀ (vh : GHole) (v : GVal), GHole.lookupVal? v vh = some (.symB σ_old τ) →
      (substGValWith false (fun _ => 0) θ v).containsSym σ_old = true
  | .hole, v, hlook => by
    simp only [GHole.lookupVal?, Option.some.injEq] at hlook; subst hlook
    simp [substGValWith, hbor, LLBCSharp.Val.containsSym]
  | .pairL vh _, .pair v₀ v₁, hlook => by
    simp only [GHole.lookupVal?] at hlook
    simp [substGValWith, LLBCSharp.Val.containsSym,
      gVal_subst_containsSym_of_lookup_symB_fan θ σ_old τ hbor vh v₀ hlook]
  | .pairR _ vh, .pair v₀ v₁, hlook => by
    simp only [GHole.lookupVal?] at hlook
    simp [substGValWith, LLBCSharp.Val.containsSym,
      gVal_subst_containsSym_of_lookup_symB_fan θ σ_old τ hbor vh v₁ hlook]
  | .sumLeft vh _, .left v₀ _, hlook => by
    simp only [GHole.lookupVal?] at hlook
    simp [substGValWith, LLBCSharp.Val.containsSym,
      gVal_subst_containsSym_of_lookup_symB_fan θ σ_old τ hbor vh v₀ hlook]
  | .sumRight _ vh, .right _ v₀, hlook => by
    simp only [GHole.lookupVal?] at hlook
    simp [substGValWith, LLBCSharp.Val.containsSym,
      gVal_subst_containsSym_of_lookup_symB_fan θ σ_old τ hbor vh v₀ hlook]
  | .borrowMut _ vh, .borrowMut _ w, hlook => by
    simp only [GHole.lookupVal?] at hlook
    simp [substGValWith, LLBCSharp.Val.containsSym,
      gVal_subst_containsSym_of_lookup_symB_fan θ σ_old τ hbor vh w hlook]
  | .loanShr _ vh, .loanShr _ w, hlook => by
    simp only [GHole.lookupVal?] at hlook
    simp [substGValWith, LLBCSharp.Val.containsSym,
      gVal_subst_containsSym_of_lookup_symB_fan θ σ_old τ hbor vh w hlook]
  | .pairL _ _, .lit _, hlook | .pairL _ _, .unit, hlook | .pairL _ _, .bot _, hlook
  | .pairL _ _, .ignored _, hlook | .pairL _ _, .left _ _, hlook | .pairL _ _, .right _ _, hlook
  | .pairL _ _, .sym _ _, hlook | .pairL _ _, .symB _ _, hlook | .pairL _ _, .borrowMut _ _, hlook
  | .pairL _ _, .loanMut _ _, hlook | .pairL _ _, .borrowShr _ _, hlook | .pairL _ _, .loanShr _ _, hlook
  | .pairL _ _, .resBorrowMut _ _, hlook
  | .pairR _ _, .lit _, hlook | .pairR _ _, .unit, hlook | .pairR _ _, .bot _, hlook
  | .pairR _ _, .ignored _, hlook | .pairR _ _, .left _ _, hlook | .pairR _ _, .right _ _, hlook
  | .pairR _ _, .sym _ _, hlook | .pairR _ _, .symB _ _, hlook | .pairR _ _, .borrowMut _ _, hlook
  | .pairR _ _, .loanMut _ _, hlook | .pairR _ _, .borrowShr _ _, hlook | .pairR _ _, .loanShr _ _, hlook
  | .pairR _ _, .resBorrowMut _ _, hlook
  | .sumLeft _ _, .lit _, hlook | .sumLeft _ _, .unit, hlook | .sumLeft _ _, .bot _, hlook
  | .sumLeft _ _, .ignored _, hlook | .sumLeft _ _, .pair _ _, hlook | .sumLeft _ _, .right _ _, hlook
  | .sumLeft _ _, .sym _ _, hlook | .sumLeft _ _, .symB _ _, hlook | .sumLeft _ _, .borrowMut _ _, hlook
  | .sumLeft _ _, .loanMut _ _, hlook | .sumLeft _ _, .borrowShr _ _, hlook | .sumLeft _ _, .loanShr _ _, hlook
  | .sumLeft _ _, .resBorrowMut _ _, hlook
  | .sumRight _ _, .lit _, hlook | .sumRight _ _, .unit, hlook | .sumRight _ _, .bot _, hlook
  | .sumRight _ _, .ignored _, hlook | .sumRight _ _, .pair _ _, hlook | .sumRight _ _, .left _ _, hlook
  | .sumRight _ _, .sym _ _, hlook | .sumRight _ _, .symB _ _, hlook | .sumRight _ _, .borrowMut _ _, hlook
  | .sumRight _ _, .loanMut _ _, hlook | .sumRight _ _, .borrowShr _ _, hlook | .sumRight _ _, .loanShr _ _, hlook
  | .sumRight _ _, .resBorrowMut _ _, hlook
  | .borrowMut _ _, .lit _, hlook | .borrowMut _ _, .unit, hlook | .borrowMut _ _, .bot _, hlook
  | .borrowMut _ _, .ignored _, hlook | .borrowMut _ _, .pair _ _, hlook | .borrowMut _ _, .left _ _, hlook
  | .borrowMut _ _, .right _ _, hlook | .borrowMut _ _, .sym _ _, hlook | .borrowMut _ _, .symB _ _, hlook
  | .borrowMut _ _, .loanMut _ _, hlook | .borrowMut _ _, .borrowShr _ _, hlook | .borrowMut _ _, .loanShr _ _, hlook
  | .borrowMut _ _, .resBorrowMut _ _, hlook
  | .loanShr _ _, .lit _, hlook | .loanShr _ _, .unit, hlook | .loanShr _ _, .bot _, hlook
  | .loanShr _ _, .ignored _, hlook | .loanShr _ _, .pair _ _, hlook | .loanShr _ _, .left _ _, hlook
  | .loanShr _ _, .right _ _, hlook | .loanShr _ _, .sym _ _, hlook | .loanShr _ _, .symB _ _, hlook
  | .loanShr _ _, .borrowMut _ _, hlook | .loanShr _ _, .loanMut _ _, hlook | .loanShr _ _, .borrowShr _ _, hlook
  | .loanShr _ _, .resBorrowMut _ _, hlook
  | .inVar _ _, _, hlook | .inAbs _ _ _, _, hlook => by
    simp [GHole.lookupVal?] at hlook

theorem stateRelGen_substSymBAt_substFanout {E : Effect} {R : Type}
    {tps : List TyParamDecl} {fnRegs : List LLBC.RegionVar} {θ : TySubst}
    (hval : ValidTySubstMulti tps fnRegs θ)
    (himp_uniq : ∀ tp ∈ tps, ∀ tp' ∈ tps, tp'.id ≠ tp.id →
      tp.implicitRegion.isSome → tp'.implicitRegion ≠ tp.implicitRegion)
    {Ω_l : GState} {h : GHole} (σ_new σ_old : LLBCSharp.SymId) {τ : GTy}
    (her : ErasedAbsEmptyVals tps θ Ω_l)
    (hlook : Ω_l.lookupHole? h = some (.symB σ_old τ))
    (hnotInAbs : h.insideAbs = false)
    (hfresh : Ω_l.FreshSym σ_new)
    (hunique : (Ω_l.updateHole? h (.bot τ)).map (·.hasNoEnvOrValsSym σ_old) = some true)
    (hprojsTy : ∀ A ∈ Ω_l.abs, ∀ p ∈ A.projs, p.containsSym σ_old = true →
      A.isImplicit = true ∧ p.ty = τ ∧ ∀ r ∈ p.regions, r ∈ τ.allRegionsGen tps)
    (hnr : τ.noRawPtrRegionsStrictGen tps = true)
    (k_r : ContITree E R) :
    let Ω_c := substGStateFanout tps θ Ω_l
    let k_l : ContITree E R := if (substGTySym θ τ).hasBorrows = false then
        fun ρ => ITree.bind
          (holeOrFallbackReaderITreeFan Ω_c (substGHoleFanout h) (.sym σ_old (substGTySym θ τ)) ρ)
          (fun dv => k_r (ρ.setVar (.sym σ_new) dv))
      else fun ρ => match ρ.getVar (.sym σ_old) with
        | some dv => k_r (ρ.setVar (.sym σ_new) dv) | none => k_r ρ
    LLBCSharp.StateRelITree Ω_c (substGStateFanout tps θ (Ω_l.substSymB σ_new σ_old)) k_r k_l := by
  intro Ω_c k_l
  have hrc : h.isRootedClean = true := lookupHole?_some_isRootedClean hlook
  have hnotInAbs_c : (substGHoleFanout h).insideAbs = false := by
    rw [substGHoleFanout_insideAbs hrc]; exact hnotInAbs
  have huniq_c : (substGHoleFanout h).UniqueAbsIn Ω_c :=
    substGStateFanoutWith_uniqueAbsIn false (fun _ => 0) tps θ hrc
      (GHole.uniqueAbsIn_of_insideAbs_false Ω_l hnotInAbs)
  by_cases hb : (substGTySym θ τ).hasBorrows = false
  · have hlook_c := substGStateFanoutWith_lookupHole? false (fun _ => 0) tps θ her
      (GHole.uniqueAbsIn_of_insideAbs_false Ω_l hnotInAbs) hlook
    have hsym_c : substGValWith false (fun _ => 0) θ (.symB σ_old τ) =
        .sym σ_old (substGTySym θ τ) := by
      simp [substGValWith, hb]
    rw [hsym_c] at hlook_c
    have hupd_c := substGStateFanout_substSymB_regime1 hval himp_uniq
      σ_new σ_old her hlook hnotInAbs hunique hprojsTy hnr hb
    have hfresh_c := substGStateFanoutWith_freshSym false (fun _ => 0) tps θ hfresh
    have hkl : k_l = fun ρ => ITree.bind
        (holeOrFallbackReaderITreeFan Ω_c (substGHoleFanout h) (.sym σ_old (substGTySym θ τ)) ρ)
        (fun dv => k_r (ρ.setVar (.sym σ_new) dv)) := by
      simp [k_l, hb]
    rw [hkl]
    exact .toSymbolic hlook_c (by rfl) hfresh_c hupd_c
      (holeOrValITree_holeOrFallback_fan (E := E) hlook_c hnotInAbs_c rfl) rfl rfl huniq_c
  · have hb_t : (substGTySym θ τ).hasBorrows = true := (Bool.not_eq_false _).mp hb
    have hkl : k_l = fun ρ => match ρ.getVar (.sym σ_old) with
        | some dv => k_r (ρ.setVar (.sym σ_new) dv) | none => k_r ρ := by
      simp [k_l, hb_t]
    rw [hkl]
    rw [substGStateFanout_substSymB_regime3 tps θ σ_new σ_old hlook hnotInAbs hunique hb_t]
    dsimp only [Ω_c, substGStateFanout] at ⊢
    obtain ⟨id, vh, v₀, _, rfl, hid, hvh, _, _, _, _⟩ :=
      gState_unpack_substSymBAt_fan hlook hnotInAbs hunique
    have hlook_c : (substGStateFanoutWith false (fun _ => 0) tps θ Ω_l) id =
        some (substGValWith false (fun _ => 0) θ v₀) := by
      rw [substGStateFanoutWith_lookupIdent?, hid]; rfl
    have hcs : (substGValWith false (fun _ => 0) θ v₀).containsSym σ_old = true :=
      gVal_subst_containsSym_of_lookup_symB_fan θ σ_old τ hb_t vh v₀ hvh
    have hbound : (substGStateFanoutWith false (fun _ => 0) tps θ Ω_l).containsSym σ_old = true :=
      propext ⟨fun _ => rfl, fun _ => Or.inl ⟨id, _, hlook_c, hcs⟩⟩
    have hvals : (substGStateFanoutWith false (fun _ => 0) tps θ Ω_l).hasValsSym σ_old = true :=
      LLBCSharp.State.hasValsSym_iff_containsValsSym.mpr (Or.inl ⟨id, _, hlook_c, hcs⟩)
    have hfresh_c := substGStateFanoutWith_freshSym false (fun _ => 0) tps θ hfresh
    exact .substSymB hbound hfresh_c hvals

/-! ## Section 2: `MergeAbs*` Helpers, State Equality & Fan-Out Lowering -/

private theorem mergeAbsGen_erased_of_both_erased_fan {tps : List TyParamDecl} {θ : TySubst}
    {A₀ A₁ A : GRegionAbs} (h : MergeAbsGen A₀ A₁ A)
    (he₀ : A₀.isErased tps θ = true) (he₁ : A₁.isErased tps θ = true) :
    A.isErased tps θ = true := by
  induction h with
  | union B₀ B₁ _ _ hk _ =>
    simp only [GRegionAbs.isErased, Bool.and_eq_true, List.isEmpty_iff] at he₀ he₁ ⊢
    refine ⟨he₀.1, List.flatMap_eq_nil_iff.mpr fun r hr => ?_⟩
    rw [List.mem_eraseDups, List.mem_append] at hr
    rcases hr with hr₀ | hr₁
    · exact List.flatMap_eq_nil_iff.mp he₀.2 r hr₀
    · exact List.flatMap_eq_nil_iff.mp he₁.2 r hr₁
  | mutCancel _ _ _ _ _ ih => exact ih he₀ he₁
  | sharedCancel _ _ _ ih => exact ih he₀ he₁
  | projCancel _ _ _ _ _ _ _ ih => exact ih he₀ he₁

private theorem mergeAbsGen_not_erased_of_not_erased_fan {tps : List TyParamDecl} {θ : TySubst}
    {A₀ A₁ A : GRegionAbs} (h : MergeAbsGen A₀ A₁ A)
    (hne₀ : A₀.isErased tps θ = false) :
    A.isErased tps θ = false := by
  induction h with
  | union B₀ B₁ _ _ hk _ =>
    cases hImp : B₀.isImplicit
    · simp [GRegionAbs.isErased]
    · simp only [GRegionAbs.isErased, hImp, Bool.true_and, List.isEmpty_eq_false_iff_exists_mem] at hne₀ ⊢
      obtain ⟨c, hc⟩ := hne₀
      obtain ⟨r, hr, hcr⟩ := List.mem_flatMap.mp hc
      exact ⟨c, List.mem_flatMap.mpr ⟨r, List.mem_eraseDups.mpr (List.mem_append.mpr (Or.inl hr)), hcr⟩⟩
  | mutCancel _ _ _ _ _ ih => exact ih hne₀
  | sharedCancel _ _ _ ih => exact ih hne₀
  | projCancel _ _ _ _ _ _ _ ih => exact ih hne₀

private theorem mergeAbsGen_erasedEmptyVals_push_fan {tps : List TyParamDecl} {θ : TySubst}
    {A₀ A₁ A : GRegionAbs} (h : MergeAbsGen A₀ A₁ A)
    (h0 : A₀.isErased tps θ = true → A₀.vals = [] ∧ ∀ p ∈ A₀.projs, substGAbsProj? tps θ p = none)
    (h1 : A₁.isErased tps θ = true → A₁.vals = [] ∧ ∀ p ∈ A₁.projs, substGAbsProj? tps θ p = none) :
    A.isErased tps θ = true → A.vals = [] ∧ ∀ p ∈ A.projs, substGAbsProj? tps θ p = none := by
  induction h with
  | union B₀ B₁ _ _ hk _ =>
    intro hAe
    have hBe₀ : B₀.isErased tps θ = true := by
      simp only [GRegionAbs.isErased, Bool.and_eq_true, List.isEmpty_iff] at hAe ⊢
      refine ⟨hAe.1, List.flatMap_eq_nil_iff.mpr fun r hr =>
        List.flatMap_eq_nil_iff.mp hAe.2 r (List.mem_eraseDups.mpr (List.mem_append.mpr (Or.inl hr)))⟩
    have hBe₁ : B₁.isErased tps θ = true := by
      simp only [GRegionAbs.isErased, Bool.and_eq_true, List.isEmpty_iff, hk.1] at hAe ⊢
      refine ⟨hAe.1, List.flatMap_eq_nil_iff.mpr fun r hr =>
        List.flatMap_eq_nil_iff.mp hAe.2 r (List.mem_eraseDups.mpr (List.mem_append.mpr (Or.inr hr)))⟩
    obtain ⟨hv₀, hp₀⟩ := h0 hBe₀
    obtain ⟨hv₁, hp₁⟩ := h1 hBe₁
    refine ⟨by simp [hv₀, hv₁], fun p hp => ?_⟩
    rcases List.mem_append.mp hp with hp₀_m | hp₁_m
    · exact hp₀ p hp₀_m
    · exact hp₁ p hp₁_m
  | @mutCancel B₀ B₁ B ℓ τ τ' pre₀ suf₀ pre₁ suf₁ hvs₀ hvs₁ _ _ _ ih =>
    intro hAe
    apply ih _ _ hAe
    · intro hBe
      have hv := (h0 hBe).1; rw [hvs₀] at hv; simp at hv
    · intro hBe
      have hv := (h1 hBe).1; rw [hvs₁] at hv; simp at hv
  | @sharedCancel B₀ B₁ B ℓ τ v pre₁ suf₁ _ hvs₁ _ ih =>
    intro hAe
    apply ih h0 _ hAe
    intro hBe
    have hv := (h1 hBe).1; rw [hvs₁] at hv; simp at hv
  | @projCancel B₀ B₁ B σ τ τ' R R' pre₀ suf₀ pre₁ suf₁ hps₀ hps₁ _ _ _ _ _ ih =>
    intro hAe
    apply ih _ _ hAe
    · intro hBe
      obtain ⟨hv, hp⟩ := h0 hBe
      exact ⟨hv, fun p hpm => by
        rw [hps₀] at hp
        rcases List.mem_append.mp hpm with hpre | hsuf
        · exact hp p (List.mem_append_left _ (List.mem_append_left _ hpre))
        · exact hp p (List.mem_append_right _ hsuf)⟩
    · intro hBe
      obtain ⟨hv, hp⟩ := h1 hBe
      exact ⟨hv, fun p hpm => by
        rw [hps₁] at hp
        rcases List.mem_append.mp hpm with hpre | hsuf
        · exact hp p (List.mem_append_left _ (List.mem_append_left _ hpre))
        · exact hp p (List.mem_append_right _ hsuf)⟩

private theorem mergeAbsGen_not_waitsOn_fan {A₀ A₁ A : GRegionAbs} (h : MergeAbsGen A₀ A₁ A) :
    A₁.absId ∉ A₀.waitsOn ∧ A₀.absId ∉ A₁.waitsOn := by
  induction h with
  | union _ _ _ hw _ _ => exact ⟨hw.2, hw.1⟩
  | mutCancel _ _ _ _ _ ih | sharedCancel _ _ _ ih | projCancel _ _ _ _ _ _ _ ih => exact ih

private theorem mergeAbsGen_same_kind_fan {A₀ A₁ A : GRegionAbs} (h : MergeAbsGen A₀ A₁ A) :
    A₀.isImplicit = A₁.isImplicit ∧ A.isImplicit = A₀.isImplicit ∧
    A₀.isPipe = A₁.isPipe ∧ A.isPipe = A₀.isPipe := by
  induction h with
  | union _ _ _ _ hk _ => exact ⟨hk.1, rfl, hk.2, rfl⟩
  | mutCancel _ _ _ _ _ ih | sharedCancel _ _ _ ih | projCancel _ _ _ _ _ _ _ ih => exact ih

private theorem mergeAbsGen_regions_fan {A₀ A₁ A : GRegionAbs} (h : MergeAbsGen A₀ A₁ A) :
    A.regions = (A₀.regions ++ A₁.regions).eraseDups := by
  induction h with
  | union => rfl
  | mutCancel _ _ _ _ _ ih | sharedCancel _ _ _ ih | projCancel _ _ _ _ _ _ _ ih => exact ih

private theorem mergeAbsGen_waits_not_mem_fan {A₀ A₁ A : GRegionAbs} (h : MergeAbsGen A₀ A₁ A) :
    A₀.absId ∉ A.waitsOn ∧ A₁.absId ∉ A.waitsOn ∧ A.absId ∉ A.waitsOn := by
  induction h with
  | union B₀ B₁ absId _ _ _ =>
    simp [List.mem_filter]
  | mutCancel _ _ _ _ _ ih | sharedCancel _ _ _ ih | projCancel _ _ _ _ _ _ _ ih => exact ih

private theorem mergeAbsGen_edgeOutIds_fan {A₀ A₁ A : GRegionAbs} (h : MergeAbsGen A₀ A₁ A) :
    A.edgeOutIds = A₀.edgeOutIds ++ A₁.edgeOutIds := by
  induction h with
  | union => rfl
  | mutCancel _ _ _ _ _ ih | sharedCancel _ _ _ ih | projCancel _ _ _ _ _ _ _ ih => exact ih

private theorem list_nodup_map_rewrite_fan {α : Type} (a_new a₀ a₁ : α) [BEq α] [LawfulBEq α]
    (ws : List α) (hnd : ws.Nodup) (hne_new : a_new ∉ ws) (hno_both : ¬ (a₀ ∈ ws ∧ a₁ ∈ ws)) :
    ((ws.map (fun w => if w == a₀ then a_new else w)).map
      (fun w => if w == a₁ then a_new else w)).Nodup := by
  rw [List.map_map]
  induction ws with
  | nil => exact .nil
  | cons w ws ih =>
    simp only [List.nodup_cons] at hnd
    have ih' := ih hnd.2 (fun hm => hne_new (List.mem_cons_of_mem w hm))
      (fun ⟨h0, h1⟩ => hno_both ⟨List.mem_cons_of_mem w h0, List.mem_cons_of_mem w h1⟩)
    simp only [List.map_cons, Function.comp_def, List.nodup_cons]
    refine ⟨?_, ih'⟩
    intro hm
    rw [List.mem_map] at hm
    obtain ⟨y, hy, heq⟩ := hm
    have hyne : y ≠ w := fun h => hnd.1 (h ▸ hy)
    by_cases hy0 : y = a₀
    · have hyt : (y == a₀) = true := hy0 ▸ beq_self_eq_true y
      rw [hyt] at heq; simp only [↓reduceIte] at heq
      by_cases hw0 : w = a₀
      · exact hyne (hy0.trans hw0.symm)
      · rw [beq_false_of_ne_fan hw0] at heq; simp only [Bool.false_eq_true, ↓reduceIte] at heq
        by_cases hw1 : w = a₁
        · have hwt1 : (w == a₁) = true := hw1 ▸ beq_self_eq_true w
          rw [hwt1] at heq; simp only [↓reduceIte] at heq
          exact hno_both ⟨hy0 ▸ List.mem_cons_of_mem w hy, hw1 ▸ List.mem_cons_self⟩
        · simp only [beq_false_of_ne_fan hw1, Bool.false_eq_true, ↓reduceIte] at heq
          have hnew_y : (if a_new == a₁ then a_new else a_new) = a_new := by split <;> rfl
          rw [hnew_y] at heq; exact hne_new (heq ▸ List.mem_cons_self)
    · rw [beq_false_of_ne_fan hy0] at heq; simp only [Bool.false_eq_true, ↓reduceIte] at heq
      by_cases hy1 : y = a₁
      · have hyt1 : (y == a₁) = true := hy1 ▸ beq_self_eq_true y
        rw [hyt1] at heq; simp only [↓reduceIte] at heq
        by_cases hw0 : w = a₀
        · exact hno_both ⟨hw0 ▸ List.mem_cons_self, hy1 ▸ List.mem_cons_of_mem w hy⟩
        · by_cases hw1 : w = a₁
          · exact hyne (hy1.trans hw1.symm)
          · simp only [beq_false_of_ne_fan hw0, beq_false_of_ne_fan hw1, Bool.false_eq_true, ↓reduceIte] at heq
            exact hne_new (heq ▸ List.mem_cons_self)
      · rw [beq_false_of_ne_fan hy1] at heq; simp only [Bool.false_eq_true, ↓reduceIte] at heq
        by_cases hw0 : w = a₀
        · have hwt0 : (w == a₀) = true := hw0 ▸ beq_self_eq_true w
          rw [hwt0] at heq; simp only [↓reduceIte] at heq
          have hnew_y : (if a_new == a₁ then a_new else a_new) = a_new := by split <;> rfl
          rw [hnew_y] at heq; exact hne_new (heq.symm ▸ List.mem_cons_of_mem w hy)
        · by_cases hw1 : w = a₁
          · have hwt1 : (w == a₁) = true := hw1 ▸ beq_self_eq_true w
            rw [beq_false_of_ne_fan hw0] at heq
            simp only [Bool.false_eq_true, ↓reduceIte] at heq
            rw [hwt1] at heq; simp only [↓reduceIte] at heq
            exact hne_new (heq.symm ▸ List.mem_cons_of_mem w hy)
          · simp only [beq_false_of_ne_fan hw0, beq_false_of_ne_fan hw1, Bool.false_eq_true, ↓reduceIte] at heq
            exact hyne heq

/-- Ordered triple list `[(A₀_idx, A₁_idx, A_idx), ...]` for lowering `MergeAbsGen`. -/
def buildMergeTriplesFanout (tps : List TyParamDecl) (θ : TySubst)
    (meta_rem : List FanoutMeta) (Ω_c : LLBCSharp.State) (A₀ A₁ A_out : GRegionAbs) :
    List (LLBCSharp.RegionAbs × LLBCSharp.RegionAbs × LLBCSharp.RegionAbs) :=
  if A₀.isErased tps θ && A₁.isErased tps θ then []
  else
    let n := A₀.fanoutCount tps θ
    (List.range n).filterMap fun idx =>
      match Ω_c.findAbs? (fanoutAbsId A₀.absId idx),
            Ω_c.findAbs? (fanoutAbsId A₁.absId idx),
            (substGRegionAbsFanout? false (fun _ => 0) tps θ meta_rem A_out)[idx]? with
      | some A₀_c, some A₁_c, some A_c => some (A₀_c, A₁_c, A_c)
      | _, _, _ => none

/-- Single concrete merge state transition for `mergeAbs`, `mergeAbsWaits`, or `mergeParentChildWaits`. -/
def applyMergeStepFan (isWaits isParentChild : Bool) (S : LLBCSharp.State)
    (B₀ B₁ B : LLBCSharp.RegionAbs) : LLBCSharp.State :=
  let S_rem := (S.removeAbs B₀.absId).removeAbs B₁.absId
  if isWaits then
    ((S_rem.rewriteWaitsOnAll B.absId B₀.absId).rewriteWaitsOnAll B.absId B₁.absId).pushAbs B
  else if isParentChild then
    ((S_rem.rewriteWaitsOnAll B.absId B₀.absId).rewriteWaitsOnAll B.absId B₁.absId).pushAbs
      { B with edgeOutTys := B₀.edgeOutTys }
  else
    S_rem.pushAbs B

/-- Computable continuation fold over concrete merge triples. -/
def synthMergeFoldFan {E : Effect} {R : Type} (isWaits isParentChild : Bool) :
    LLBCSharp.State → List (LLBCSharp.RegionAbs × LLBCSharp.RegionAbs × LLBCSharp.RegionAbs) →
    ContITree E R → ContITree E R
  | _, [], k_r => k_r
  | S, (B₀, B₁, B) :: rest, k_r =>
    let k_next := synthMergeFoldFan isWaits isParentChild (applyMergeStepFan isWaits isParentChild S B₀ B₁ B) rest k_r
    if isWaits then LLBCSharp.synthesizeMergeAbsWaitsITree S B₀ B₁ B k_next
    else if isParentChild then LLBCSharp.synthesizeMergeParentChildITree S B₀ B₁ { B with edgeOutTys := B₀.edgeOutTys } k_next
    else LLBCSharp.synthesizeMergeAbsITree B₀ B₁ B k_next

/-- Plain-`Prop` single concrete merge step validity matching `LLBCSharp.StateRelITree.mergeAbs*`. -/
def SingleMergeStepValidFan (isWaits isParentChild : Bool) (S : LLBCSharp.State)
    (B₀ B₁ B : LLBCSharp.RegionAbs) : Prop :=
  let S_rem := (S.removeAbs B₀.absId).removeAbs B₁.absId
  let B_final := if isParentChild then { B with edgeOutTys := B₀.edgeOutTys } else B
  S.findAbs? B₀.absId = some B₀ ∧ S.findAbs? B₁.absId = some B₁ ∧
  B₀.absId ≠ B₁.absId ∧ LLBCSharp.MergeAbs B₀ B₁ B ∧
  S.UniqueAbsAt B₀.absId ∧ S.UniqueAbsAt B₁.absId ∧
  S_rem.FreshAbsId B.absId ∧
  (∀ ℓ, B₁.containsBorrowShrRes ℓ = true → B_final.containsBorrowShrRes ℓ = false → ¬ S_rem.containsLoanShr ℓ) ∧
  (∀ ℓ, B₀.containsLoanMut ℓ = true → B_final.containsLoanMut ℓ = false → S_rem.FreshLoan ℓ ∧ B_final.containsLoan ℓ = false) ∧
  (∀ ℓ, B₀.containsLoanMut ℓ = true → B₁.containsBorrowMut ℓ = true → B_final.containsLoanMut ℓ = false) ∧
  (∀ σ τ₀ τ₁ R₀ R₁, .projLoans σ τ₀ R₀ ∈ B₀.projs → .projBorrows σ τ₁ R₁ ∈ B₁.projs →
    .projLoans σ τ₀ R₀ ∉ B_final.projs ∧ .projBorrows σ τ₁ R₁ ∉ B_final.projs) ∧
  (∀ p ∈ B₀.projBorrowsData, ∀ q ∈ B₁.projBorrowsData, p.1 ≠ q.1) ∧
  B₀.uniqProjCancel B₁ = true ∧
  (∀ ℓ τ R, (∃ C ∈ S.abs, .pendingProjLoans ℓ τ R ∈ C.projs) →
    (.borrowMut ℓ (.ignored τ) ∈ B₀.vals ∨ .borrowMut ℓ (.ignored τ) ∈ B₁.vals) →
    .borrowMut ℓ (.ignored τ) ∈ B_final.vals) ∧
  (∀ ℓ τ R, (∃ C ∈ S.abs, .pendingProjBorrows ℓ τ R ∈ C.projs) →
    (B₀.containsLoanMut ℓ = true ∨ B₁.containsLoanMut ℓ = true) →
    B_final.containsLoanMut ℓ = true) ∧
  (isWaits = false → isParentChild = false →
    B₀.waitsOn = [] ∧ B₁.waitsOn = [] ∧ B₀.childOutTys = [] ∧ B₁.childOutTys = [] ∧
    (∀ p ∈ B₀.projs, p.isPending = false) ∧ (∀ p ∈ B₁.projs, p.isPending = false) ∧
    (∀ C ∈ S.abs, C.absId ≠ B₀.absId → C.absId ≠ B₁.absId → B₀.absId ∉ C.waitsOn ∧ B₁.absId ∉ C.waitsOn)) ∧
  (isWaits = true →
    (∀ C ∈ S.abs, C.absId ≠ B₀.absId → C.absId ≠ B₁.absId → ¬ (B₀.absId ∈ C.waitsOn ∧ B₁.absId ∈ C.waitsOn)) ∧
    (∀ w, w ∈ B₀.waitsOn → w ∉ B₁.waitsOn) ∧
    (∀ p ∈ B₀.pendingProjLoansData, ∀ q ∈ B₁.pendingProjLoansData, p.1 ≠ q.1) ∧
    (∀ p ∈ B₀.pendingProjBorrowsData, ∀ q ∈ B₁.pendingProjBorrowsData, p.1 ≠ q.1) ∧
    S.waitsReachable B₀.absId B₁.absId = false ∧ S.waitsReachable B₁.absId B₀.absId = false) ∧
  (isParentChild = true →
    B₁.absId ∈ B₀.waitsOn ∧ B₀.waitsOn.Nodup ∧
    (∀ p ∈ B₀.projs, p.isPending = false) ∧ (∀ p ∈ B₁.projs, p.isPending = false) ∧
    LLBCSharp.MergeAbs { B₀ with waitsOn := B₀.waitsOn.erase B₁.absId } B₁ B ∧
    (∀ C ∈ S.abs, C.absId ≠ B₀.absId → C.absId ≠ B₁.absId → B₁.absId ∉ C.waitsOn) ∧
    (∀ w, w ∈ B₀.waitsOn → w ≠ B₁.absId → w ∉ B₁.waitsOn) ∧
    S.waitsReachable B₁.absId B₀.absId = false)

/-- Inductive sequence validity for lowering a list of concrete merge triples. -/
def AllMergeStepsValidFan (isWaits isParentChild : Bool) :
    LLBCSharp.State → List (LLBCSharp.RegionAbs × LLBCSharp.RegionAbs × LLBCSharp.RegionAbs) → Prop
  | _, [] => True
  | S, (B₀, B₁, B) :: rest =>
    SingleMergeStepValidFan isWaits isParentChild S B₀ B₁ B ∧
    AllMergeStepsValidFan isWaits isParentChild (applyMergeStepFan isWaits isParentChild S B₀ B₁ B) rest

private theorem foldl_merge_stateRel_fan {E : Effect} {R : Type}
    (isWaits isParentChild : Bool) (hnotboth : ¬ (isWaits = true ∧ isParentChild = true)) :
    ∀ (triples : List (LLBCSharp.RegionAbs × LLBCSharp.RegionAbs × LLBCSharp.RegionAbs))
      (S : LLBCSharp.State) (k_r : ContITree E R),
      AllMergeStepsValidFan isWaits isParentChild S triples →
      LLBCSharp.StateRelITree S
        (triples.foldl (fun S' p => applyMergeStepFan isWaits isParentChild S' p.1 p.2.1 p.2.2) S)
        k_r (synthMergeFoldFan isWaits isParentChild S triples k_r)
  | [], S, k_r, _ => by
    dsimp only [List.foldl, synthMergeFoldFan]
    exact .refl S k_r
  | (B₀, B₁, B) :: rest, S, k_r, ⟨hstep, hrest⟩ => by
    dsimp only [List.foldl, synthMergeFoldFan]
    have hih := foldl_merge_stateRel_fan isWaits isParentChild hnotboth rest
      (applyMergeStepFan isWaits isParentChild S B₀ B₁ B) k_r hrest
    rcases hstep with ⟨hA₀, hA₁, hne, hmerge, huniq₀, huniq₁, hfresh,
      hnoDupShr, hnoDupMut, hnoUncancMut, hnoUncancProj, hdisjProjBorrows,
      huniqProjCancel, hnoCancelBorrow, hnoCancelLoan, hcase0, hcaseW, hcasePC⟩
    by_cases hw : isWaits = true
    · subst hw
      have hpc : isParentChild = false := Bool.eq_false_iff.mpr fun hc => hnotboth ⟨rfl, hc⟩
      subst hpc
      dsimp only [applyMergeStepFan] at hih
      obtain ⟨hnoBoth, hdisjWaits, hdisjPL, hdisjPB, hnoReach⟩ := hcaseW rfl
      let S1 := ((((S.removeAbs B₀.absId).removeAbs B₁.absId).rewriteWaitsOnAll B.absId B₀.absId).rewriteWaitsOnAll
        B.absId B₁.absId).pushAbs B
      have hsingle : LLBCSharp.StateRelITree S S1
          (synthMergeFoldFan true false S1 rest k_r)
          (LLBCSharp.synthesizeMergeAbsWaitsITree S B₀ B₁ B (synthMergeFoldFan true false S1 rest k_r)) :=
        .mergeAbsWaits hA₀ hA₁ hne hmerge huniq₀ huniq₁ hfresh
          hnoDupShr hnoDupMut hnoUncancMut hnoUncancProj
          hdisjProjBorrows huniqProjCancel hnoBoth hdisjWaits hdisjPL hdisjPB hnoReach
          hnoCancelBorrow hnoCancelLoan
      exact .trans hsingle hih
    · have hwf : isWaits = false := Bool.eq_false_iff.mpr hw
      subst hwf
      by_cases hpc : isParentChild = true
      · subst hpc
        dsimp only [applyMergeStepFan] at hih
        obtain ⟨hchild, huniqW, hnoPending₀, hnoPending₁, hmergePC, hnoOtherWaiter, hdisjWaits, hnoReach⟩ :=
          hcasePC rfl
        let S1 := ((((S.removeAbs B₀.absId).removeAbs B₁.absId).rewriteWaitsOnAll B.absId B₀.absId).rewriteWaitsOnAll
          B.absId B₁.absId).pushAbs { B with edgeOutTys := B₀.edgeOutTys }
        have hsingle : LLBCSharp.StateRelITree S S1
            (synthMergeFoldFan false true S1 rest k_r)
            (LLBCSharp.synthesizeMergeParentChildITree S B₀ B₁ { B with edgeOutTys := B₀.edgeOutTys }
              (synthMergeFoldFan false true S1 rest k_r)) :=
          .mergeParentChildWaits hA₀ hA₁ hne hchild huniqW hnoPending₀ hnoPending₁ hmergePC huniq₀ huniq₁ hfresh
            hnoDupShr hnoDupMut hnoUncancMut hnoUncancProj
            hdisjProjBorrows huniqProjCancel hnoOtherWaiter hdisjWaits hnoReach
            hnoCancelBorrow hnoCancelLoan
        exact .trans hsingle hih
      · have hpcf : isParentChild = false := Bool.eq_false_iff.mpr hpc
        subst hpcf
        dsimp only [applyMergeStepFan] at hih
        obtain ⟨hwaits₀, hwaits₁, hchild₀, hchild₁, hnoPending₀, hnoPending₁, hnoWaiter⟩ := hcase0 rfl rfl
        let S1 := ((S.removeAbs B₀.absId).removeAbs B₁.absId).pushAbs B
        have hsingle : LLBCSharp.StateRelITree S S1
            (synthMergeFoldFan false false S1 rest k_r)
            (LLBCSharp.synthesizeMergeAbsITree B₀ B₁ B (synthMergeFoldFan false false S1 rest k_r)) :=
          .mergeAbs hA₀ hA₁ hne (.mk hmerge) huniq₀ huniq₁ hfresh
            hnoDupShr hnoDupMut hnoUncancMut hnoUncancProj
            hdisjProjBorrows huniqProjCancel hnoWaiter
            hnoCancelBorrow hnoCancelLoan
            hwaits₀ hwaits₁ hnoPending₀ hnoPending₁ hchild₀ hchild₁
        exact .trans hsingle hih

private theorem list_eraseDupsBy_loop_eq_self_fan {α : Type} [BEq α] [LawfulBEq α] :
    ∀ (ys bs : List α), ys.Nodup → (∀ a ∈ ys, a ∉ bs) →
      List.eraseDupsBy.loop (· == ·) ys bs = bs.reverse ++ ys
  | [], bs, _, _ => by simp [List.eraseDupsBy.loop]
  | a :: ys, bs, hnd, hdisj => by
    simp only [List.nodup_cons] at hnd
    have hna : a ∉ bs := hdisj a List.mem_cons_self
    have hany : bs.any (a == ·) = false := Bool.eq_false_iff.mpr fun h => by
      obtain ⟨b, hbs, heq⟩ := List.any_eq_true.mp h
      rw [beq_iff_eq] at heq; subst heq; exact hna hbs
    have hdisj' : ∀ b ∈ ys, b ∉ a :: bs := fun b hb hm => by
      rcases List.mem_cons.mp hm with rfl | hbs
      · exact hnd.1 hb
      · exact hdisj b (List.mem_cons_of_mem a hb) hbs
    simp only [List.eraseDupsBy.loop, hany]
    rw [list_eraseDupsBy_loop_eq_self_fan ys (a :: bs) hnd.2 hdisj']
    simp [List.reverse_cons]

private theorem list_eraseDups_eq_self_of_nodup_fan {α : Type} [BEq α] [LawfulBEq α]
    {xs : List α} (hnd : xs.Nodup) : xs.eraseDups = xs := by
  unfold List.eraseDups List.eraseDupsBy
  simpa using list_eraseDupsBy_loop_eq_self_fan xs [] hnd (fun _ _ => List.not_mem_nil)

/-- Plain-`Prop` residual concrete validity for lowering `MergeAbsGen` in fan-out mode. -/
def MergeConcreteValidFanout (tps : List TyParamDecl) (θ : TySubst)
    (Ω_l : GState) (A₀ A₁ A_out : GRegionAbs) (isWaits isParentChild : Bool) : Prop :=
  (isWaits = true ∨ isParentChild = true → ∀ B ∈ Ω_l.abs, B.waitsOn.Nodup) ∧
  ((A₀.isErased tps θ = true ∧ A₁.isErased tps θ = true ∧
    (isWaits = true → ∀ C ∈ Ω_l.abs, C.absId ≠ A₀.absId → C.absId ≠ A₁.absId →
      ¬ (A₀.absId ∈ C.waitsOn ∧ A₁.absId ∈ C.waitsOn)) ∧
    (isParentChild = true → ∀ C ∈ Ω_l.abs, C.absId ≠ A₀.absId → C.absId ≠ A₁.absId →
      A₁.absId ∉ C.waitsOn) ∧
    ∀ B ∈ Ω_l.abs, A_out.absId ∉ B.waitsOn ∧ A_out.absId ∉ B.edgeOutIds) ∨
  (A₀.isErased tps θ = false ∧ A₁.isErased tps θ = false ∧
    (∀ B ∈ Ω_l.abs, B.absId ≠ A₀.absId → B.absId ≠ A₁.absId →
      A₀.absId ∉ B.edgeOutIds ∧ A₁.absId ∉ B.edgeOutIds ∧
      A₀.absId ∉ B.waitsOn ∧ A₁.absId ∉ B.waitsOn ∨ isWaits = true ∨ isParentChild = true) ∧
    (∀ B ∈ Ω_l.abs, B.absId ≠ A₀.absId → B.absId ≠ A₁.absId →
      isFanoutPipeMainPair A₀ B = false ∧ isFanoutPipeMainPair A₁ B = false ∧
      isFanoutPipeMainPair B A₀ = false ∧ isFanoutPipeMainPair B A₁ = false) ∧
    (∀ B ∈ Ω_l.abs, A_out.absId ∉ B.waitsOn ∧ A_out.absId ∉ B.edgeOutIds) ∧
    (isParentChild = true → A₀.absId ∉ A₀.edgeOutIds ∧ A₁.absId ∉ A₀.edgeOutIds ∧
      A_out.absId ∉ A₀.edgeOutIds) ∧
    ((A₀.fanoutCount tps θ = 1 ∧ A₁.fanoutCount tps θ = 1 ∧ A_out.fanoutCount tps θ = 1) ∨
     (A₀.isFannedOut = true ∧ A₁.isFannedOut = true ∧ A₀.regions = A₁.regions ∧
       A_out.fanoutCount tps θ = A₀.fanoutCount tps θ)) ∧
    (let Ω_c := substGStateFanout tps θ Ω_l
     let meta_rem := mkFanoutMeta tps θ (((Ω_l.removeAbs A₀.absId).removeAbs A₁.absId).abs ++ [A_out])
     let triples := buildMergeTriplesFanout tps θ meta_rem Ω_c A₀ A₁ A_out
     triples.length = A₀.fanoutCount tps θ ∧
     substGStateFanout tps θ (if isWaits || isParentChild then
       ((((Ω_l.removeAbs A₀.absId).removeAbs A₁.absId).rewriteWaitsOnAll A_out.absId A₀.absId).rewriteWaitsOnAll
         A_out.absId A₁.absId).pushAbs (if isParentChild then { A_out with edgeOutIds := A₀.edgeOutIds } else A_out)
     else (((Ω_l.removeAbs A₀.absId).removeAbs A₁.absId).pushAbs A_out)) =
       triples.foldl (fun S' p => applyMergeStepFan isWaits isParentChild S' p.1 p.2.1 p.2.2) Ω_c ∧
     AllMergeStepsValidFan isWaits isParentChild Ω_c triples)))

/-- Erased `rewriteWaitsOnAll` invariance when both source and target abstractions are absent from `mkFanoutMeta`
    and `waitsOn.Nodup`. -/
private theorem substGStateFanoutWith_rewriteWaitsOnAll_two_erased_fan (tps : List TyParamDecl) (θ : TySubst)
    {Ω : GState} {a_new a₀ a₁ : LLBCSharp.AbsId}
    (hne_new : (mkFanoutMeta tps θ Ω.abs).find? (fun e => e.1 == a_new) = none)
    (hne_0 : (mkFanoutMeta tps θ Ω.abs).find? (fun e => e.1 == a₀) = none)
    (hne_1 : (mkFanoutMeta tps θ Ω.abs).find? (fun e => e.1 == a₁) = none)
    (hnd : ∀ B ∈ Ω.abs, B.waitsOn.Nodup ∧ a_new ∉ B.waitsOn ∧ ¬ (a₀ ∈ B.waitsOn ∧ a₁ ∈ B.waitsOn)) :
    substGStateFanoutWith false (fun _ => 0) tps θ ((Ω.rewriteWaitsOnAll a_new a₀).rewriteWaitsOnAll a_new a₁) =
      substGStateFanoutWith false (fun _ => 0) tps θ Ω := by
  let f : GRegionAbs → GRegionAbs := fun B =>
    { B with waitsOn := (((B.waitsOn.map (fun w => if w == a₀ then a_new else w)).eraseDups.map
        (fun w => if w == a₁ then a_new else w)).eraseDups) }
  have hmeta : ∀ B : GRegionAbs, (f B).absId = B.absId ∧ (f B).isFannedOut = B.isFannedOut ∧
      (f B).regions = B.regions ∧ (f B).isErased tps θ = B.isErased tps θ ∧
      (f B).fanoutCount tps θ = B.fanoutCount tps θ :=
    fun _ => ⟨rfl, rfl, rfl, rfl, rfl⟩
  apply LLBCSharp.State.ext
  · intro _; rfl
  · dsimp only [substGStateFanoutWith, substGAbsListFanout, GState.rewriteWaitsOnAll]
    rw [List.map_map, show ((fun A : GRegionAbs =>
          { A with waitsOn := (A.waitsOn.map (fun w => if w == a₁ then a_new else w)).eraseDups }) ∘
          (fun A : GRegionAbs =>
          { A with waitsOn := (A.waitsOn.map (fun w => if w == a₀ then a_new else w)).eraseDups })) = f from rfl]
    rw [mkFanoutMeta_map_eq_self_rel tps θ f hmeta Ω.abs]
    rw [← List.map_id (substGAbsListFanoutAux false (fun _ => 0) tps θ (mkFanoutMeta tps θ Ω.abs) Ω.abs)]
    apply substGAbsListFanoutAux_map_rel false (fun _ => 0) tps θ (mkFanoutMeta tps θ Ω.abs) f id Ω.abs
    · intro B hB
      obtain ⟨hBnd, hBnew, hBnoBoth⟩ := hnd B hB
      have hnd1 : (B.waitsOn.map (fun w => if w == a₀ then a_new else w)).Nodup := by
        suffices ∀ (l : List LLBCSharp.AbsId), l.Nodup → a_new ∉ l →
            (l.map (fun w => if w == a₀ then a_new else w)).Nodup from
          this B.waitsOn hBnd hBnew
        intro l
        induction l with
        | nil => intro _ _; exact .nil
        | cons w ws ih =>
          intro hnd hnew
          simp only [List.nodup_cons] at hnd
          have ih' := ih hnd.2 (fun hm => hnew (List.mem_cons_of_mem w hm))
          simp only [List.map_cons, List.nodup_cons]
          refine ⟨?_, ih'⟩
          intro hm; rw [List.mem_map] at hm; obtain ⟨y, hy, hyEq⟩ := hm
          have hyne : y ≠ w := fun h => hnd.1 (h ▸ hy)
          by_cases hy0 : y = a₀ <;> by_cases hw0 : w = a₀
          · exact hyne (hy0.trans hw0.symm)
          · have hyt : (y == a₀) = true := hy0 ▸ beq_self_eq_true y
            rw [hyt, beq_false_of_ne_fan hw0] at hyEq; simp only [↓reduceIte, Bool.false_eq_true] at hyEq
            exact hnew (hyEq ▸ List.mem_cons_self)
          · have hwt : (w == a₀) = true := hw0 ▸ beq_self_eq_true w
            rw [beq_false_of_ne_fan hy0, hwt] at hyEq; simp only [Bool.false_eq_true, ↓reduceIte] at hyEq
            exact hnew (hyEq.symm ▸ List.mem_cons_of_mem w hy)
          · simp only [beq_false_of_ne_fan hy0, beq_false_of_ne_fan hw0, Bool.false_eq_true, ↓reduceIte] at hyEq
            exact hyne hyEq
      have hnd2 : ((B.waitsOn.map (fun w => if w == a₀ then a_new else w)).map
          (fun w => if w == a₁ then a_new else w)).Nodup :=
        list_nodup_map_rewrite_fan a_new a₀ a₁ B.waitsOn hBnd hBnew hBnoBoth
      have hwa_eq : ∀ idx : Nat, (((B.waitsOn.map (fun w => if w == a₀ then a_new else w)).eraseDups.map
          (fun w => if w == a₁ then a_new else w)).eraseDups).flatMap
          (mapFanoutTargetIds (mkFanoutMeta tps θ Ω.abs) B.isFannedOut B.regions idx) =
          B.waitsOn.flatMap (mapFanoutTargetIds (mkFanoutMeta tps θ Ω.abs) B.isFannedOut B.regions idx) := by
        intro idx
        rw [list_eraseDups_eq_self_of_nodup_fan hnd1, list_eraseDups_eq_self_of_nodup_fan hnd2,
          List.flatMap_map, List.flatMap_map]
        apply list_flatMap_congr_left_rel
        intro w _
        by_cases hw0 : w = a₀
        · subst hw0
          simp only [beq_self_eq_true, ↓reduceIte]
          by_cases h1 : a_new = a₁
          · subst h1; simp [hne_1, hne_0, mapFanoutTargetIds]
          · simp [beq_false_of_ne_fan h1, hne_new, hne_0, mapFanoutTargetIds]
        · rw [beq_false_of_ne_fan hw0]; simp only [Bool.false_eq_true, ↓reduceIte]
          by_cases hw1 : w = a₁
          · subst hw1
            simp only [beq_self_eq_true, ↓reduceIte]
            simp [mapFanoutTargetIds, hne_new, hne_1]
          · simp [beq_false_of_ne_fan hw1]
      change substGRegionAbsFanout? false (fun _ => 0) tps θ (mkFanoutMeta tps θ Ω.abs) (f B) =
          (substGRegionAbsFanout? false (fun _ => 0) tps θ (mkFanoutMeta tps θ Ω.abs) B).map id
      rw [List.map_id]
      dsimp only [substGRegionAbsFanout?]
      have her : (f B).isErased tps θ = B.isErased tps θ := rfl
      have hfan : (f B).isFannedOut = B.isFannedOut := rfl
      have hreg : (f B).fanoutRegions tps θ = B.fanoutRegions tps θ := rfl
      rw [her, hfan, hreg]
      cases B.isErased tps θ
      · simp only [Bool.false_eq_true, ↓reduceIte]
        have hf0 : (f B).isFannedOut = B.isFannedOut := rfl
        cases B.isFannedOut
        · simp only [Bool.false_eq_true, ↓reduceIte, List.cons.injEq, and_true]
          dsimp only [substGRegionAbsOne]
          rw [hf0]
          congr 1
          exact hwa_eq 0
        · simp only [↓reduceIte]
          apply List.map_congr_left
          rintro ⟨c, idx⟩ _
          dsimp only [substGRegionAbsOne]
          rw [hf0]
          congr 1
          exact hwa_eq idx
      · rfl
    · intro _ _ _ _; rfl

private theorem mkFanoutMeta_find?_none_of_removeAbs_fan (tps : List TyParamDecl) (θ : TySubst)
    (Ω : GState) (aid : LLBCSharp.AbsId) :
    (mkFanoutMeta tps θ (Ω.removeAbs aid).abs).find? (fun e => e.1 == aid) = none := by
  dsimp only [mkFanoutMeta, GState.removeAbs]
  rw [List.find?_eq_none]
  intro e he
  rw [List.mem_filterMap] at he
  obtain ⟨B, hB, hs⟩ := he
  have hBne : B.absId ≠ aid := by simpa [bne_iff_ne] using (List.mem_filter.mp hB).2
  split at hs
  · cases hs
  · cases hs; simp [beq_false_of_ne_fan hBne]

private theorem substGAbsListFanoutAux_append_erased_fan (expandRefMut : Bool)
    (loanOf : LLBCSharp.SymId → LLBC.Loan) (tps : List TyParamDecl) (θ : TySubst)
    (metaList : List FanoutMeta) {A : GRegionAbs} (he : A.isErased tps θ = true) :
    ∀ xs : List GRegionAbs,
      substGAbsListFanoutAux expandRefMut loanOf tps θ metaList (xs ++ [A]) =
        substGAbsListFanoutAux expandRefMut loanOf tps θ metaList xs
  | [] => by
    simp [substGAbsListFanoutAux, substGRegionAbsFanout?, he]
  | [B] => by
    dsimp only [List.cons_append, List.nil_append, substGAbsListFanoutAux]
    have hAe : substGRegionAbsFanout? expandRefMut loanOf tps θ metaList A = [] := by
      simp [substGRegionAbsFanout?, he]
    split <;> simp [hAe, interleavePairs]
  | B₁ :: B₂ :: rest => by
    have ih := substGAbsListFanoutAux_append_erased_fan expandRefMut loanOf tps θ metaList he rest
    have ih' := substGAbsListFanoutAux_append_erased_fan expandRefMut loanOf tps θ metaList he (B₂ :: rest)
    dsimp only [List.cons_append, substGAbsListFanoutAux]
    split
    · rw [ih]
    · rw [← List.cons_append (a := B₂), ih']

private theorem substGStateFanout_pushAbs_of_erased_fan (tps : List TyParamDecl) (θ : TySubst)
    (Ω : GState) {A : GRegionAbs} (he : A.isErased tps θ = true) :
    substGStateFanout tps θ (Ω.pushAbs A) = substGStateFanout tps θ Ω := by
  apply LLBCSharp.State.ext
  · intro _; rfl
  · dsimp only [substGStateFanout, substGStateFanoutWith, substGAbsListFanout, GState.pushAbs]
    have hmeta : mkFanoutMeta tps θ (Ω.abs ++ [A]) = mkFanoutMeta tps θ Ω.abs := by
      simp [mkFanoutMeta, List.filterMap_append, he]
    rw [hmeta]
    exact substGAbsListFanoutAux_append_erased_fan false (fun _ => 0) tps θ _ he Ω.abs

private theorem mkFanoutMeta_find?_none_of_freshAbsId_fan (tps : List TyParamDecl) (θ : TySubst)
    {Ω : GState} {aid : LLBCSharp.AbsId} (hf : Ω.FreshAbsId aid) :
    (mkFanoutMeta tps θ Ω.abs).find? (fun e => e.1 == aid) = none := by
  dsimp only [mkFanoutMeta]
  rw [List.find?_eq_none]
  intro e he
  rw [List.mem_filterMap] at he
  obtain ⟨B, hB, hs⟩ := he
  have hBne : B.absId ≠ aid := fun hEq => by
    have h0 := List.any_eq_false.mp hf B hB
    simp [hEq] at h0
  split at hs
  · cases hs
  · cases hs; simp [beq_false_of_ne_fan hBne]

private theorem gState_lookupAbs?_removeAbs_ne_pair_fan {Ω : GState} {a₀ a₁ : LLBCSharp.AbsId}
    {A₁ : GRegionAbs} (hA₁ : Ω.lookupAbs? a₁ = some A₁) (hne : a₀ ≠ a₁) :
    (Ω.removeAbs a₀).lookupAbs? a₁ = some A₁ :=
  gState_lookupAbs?_removeAbs_ne hA₁ hne.symm

private theorem noBridge_of_erased_fan (tps : List TyParamDecl) (θ : TySubst)
    {Ω : GState} {aid : LLBCSharp.AbsId} {A : GRegionAbs}
    (hA : Ω.lookupAbs? aid = some A) (huniq : Ω.UniqueAbsAt aid) (he : A.isErased tps θ = true) :
    ∀ B₁ ∈ Ω.abs, B₁.absId ≠ aid → B₁.isErased tps θ = false →
      ∀ B₂ ∈ Ω.abs, isFanoutPipeMainPair B₁ B₂ = true → B₂.absId ≠ aid := by
  intro B₁ _ _ hne1 B₂ hB₂ hpair heq2
  have hB₂_eq := mem_uniqueAbsAt_eq_fan hA huniq hB₂ heq2
  rw [hB₂_eq] at hpair
  simp only [isFanoutPipeMainPair, GRegionAbs.isFannedOut, Bool.and_eq_true, beq_iff_eq] at hpair
  obtain ⟨⟨⟨⟨⟨⟨hB1i, _⟩, _⟩, ⟨hAi, _⟩⟩, _⟩, hregs⟩, _⟩ := hpair
  have heq_er : B₁.isErased tps θ = A.isErased tps θ := by
    simp [GRegionAbs.isErased, hB1i, hAi, hregs]
  rw [heq_er, he] at hne1; cases hne1

private theorem state_merge_erased_eq_fan (tps : List TyParamDecl) (θ : TySubst)
    {Ω_l : GState} {A₀ A₁ A_out : GRegionAbs}
    (hA₀ : Ω_l.lookupAbs? A₀.absId = some A₀) (hA₁ : Ω_l.lookupAbs? A₁.absId = some A₁)
    (hne : A₀.absId ≠ A₁.absId) (huniq₀ : Ω_l.UniqueAbsAt A₀.absId) (huniq₁ : Ω_l.UniqueAbsAt A₁.absId)
    (he₀ : A₀.isErased tps θ = true) (he₁ : A₁.isErased tps θ = true)
    (he_out : A_out.isErased tps θ = true)
    (isWaits isParentChild : Bool)
    (hfreshAbs : ((Ω_l.removeAbs A₀.absId).removeAbs A₁.absId).FreshAbsId A_out.absId)
    (hndW : isWaits = true ∨ isParentChild = true → ∀ B ∈ Ω_l.abs, B.waitsOn.Nodup)
    (hnoBoth : isWaits = true → ∀ C ∈ Ω_l.abs, C.absId ≠ A₀.absId → C.absId ≠ A₁.absId →
      ¬ (A₀.absId ∈ C.waitsOn ∧ A₁.absId ∈ C.waitsOn))
    (hnoOtherW₁ : isParentChild = true → ∀ C ∈ Ω_l.abs, C.absId ≠ A₀.absId → C.absId ≠ A₁.absId →
      A₁.absId ∉ C.waitsOn)
    (hnoW_out : ∀ B ∈ Ω_l.abs, A_out.absId ∉ B.waitsOn)
    (hadj : PipePairsAdjacent Ω_l.abs) :
    substGStateFanout tps θ (if isWaits || isParentChild then
      ((((Ω_l.removeAbs A₀.absId).removeAbs A₁.absId).rewriteWaitsOnAll A_out.absId A₀.absId).rewriteWaitsOnAll
        A_out.absId A₁.absId).pushAbs (if isParentChild then { A_out with edgeOutIds := A₀.edgeOutIds } else A_out)
    else (((Ω_l.removeAbs A₀.absId).removeAbs A₁.absId).pushAbs A_out)) =
      substGStateFanout tps θ Ω_l := by
  have huniq₁' : (Ω_l.removeAbs A₀.absId).UniqueAbsAt A₁.absId :=
    gState_uniqueAbsAt_removeAbs A₀.absId A₁.absId huniq₁
  have hA₁' : (Ω_l.removeAbs A₀.absId).lookupAbs? A₁.absId = some A₁ :=
    gState_lookupAbs?_removeAbs_ne_pair_fan hA₁ hne
  have hadj₀ : PipePairsAdjacent (Ω_l.removeAbs A₀.absId).abs :=
    pipePairsAdjacent_filter_fan _ hadj
  have hrem₀ : substGStateFanout tps θ (Ω_l.removeAbs A₀.absId) = substGStateFanout tps θ Ω_l :=
    substGStateFanoutWith_removeAbs_of_erased false (fun _ => 0) tps θ hA₀ huniq₀ he₀
      (noBridge_of_erased_fan tps θ hA₀ huniq₀ he₀) hadj
  have hrem₁ : substGStateFanout tps θ ((Ω_l.removeAbs A₀.absId).removeAbs A₁.absId) =
      substGStateFanout tps θ (Ω_l.removeAbs A₀.absId) :=
    substGStateFanoutWith_removeAbs_of_erased false (fun _ => 0) tps θ hA₁' huniq₁' he₁
      (noBridge_of_erased_fan tps θ hA₁' huniq₁' he₁) hadj₀
  by_cases hwp : (isWaits || isParentChild) = true
  · simp only [hwp, ↓reduceIte]
    have hpush_er : (if isParentChild then { A_out with edgeOutIds := A₀.edgeOutIds } else A_out).isErased tps θ = true := by
      cases isParentChild <;> exact he_out
    rw [substGStateFanout_pushAbs_of_erased_fan tps θ _ hpush_er]
    have hwp_or : isWaits = true ∨ isParentChild = true := Bool.or_eq_true_iff.mp hwp
    have hnd_all := hndW hwp_or
    have hnone_new : (mkFanoutMeta tps θ ((Ω_l.removeAbs A₀.absId).removeAbs A₁.absId).abs).find?
        (fun e => e.1 == A_out.absId) = none :=
      mkFanoutMeta_find?_none_of_freshAbsId_fan tps θ hfreshAbs
    have hnone_a0 : (mkFanoutMeta tps θ ((Ω_l.removeAbs A₀.absId).removeAbs A₁.absId).abs).find?
        (fun e => e.1 == A₀.absId) = none := by
      dsimp only [mkFanoutMeta, GState.removeAbs]
      rw [List.find?_eq_none]; intro e he; rw [List.mem_filterMap] at he
      obtain ⟨B, hB, hs⟩ := he
      have hBne : B.absId ≠ A₀.absId := by
        simpa [bne_iff_ne] using (List.mem_filter.mp (List.mem_filter.mp hB).1).2
      split at hs
      · cases hs
      · cases hs; simp [beq_false_of_ne_fan hBne]
    have hnone_a1 : (mkFanoutMeta tps θ ((Ω_l.removeAbs A₀.absId).removeAbs A₁.absId).abs).find?
        (fun e => e.1 == A₁.absId) = none :=
      mkFanoutMeta_find?_none_of_removeAbs_fan tps θ _ A₁.absId
    have hnd_two : ∀ B ∈ ((Ω_l.removeAbs A₀.absId).removeAbs A₁.absId).abs,
        B.waitsOn.Nodup ∧ A_out.absId ∉ B.waitsOn ∧ ¬ (A₀.absId ∈ B.waitsOn ∧ A₁.absId ∈ B.waitsOn) := by
      intro B hB
      have hBm : B ∈ Ω_l.abs := (List.mem_filter.mp (List.mem_filter.mp hB).1).1
      have hBne0 : B.absId ≠ A₀.absId := by
        simpa [bne_iff_ne] using (List.mem_filter.mp (List.mem_filter.mp hB).1).2
      have hBne1 : B.absId ≠ A₁.absId := by
        simpa [bne_iff_ne] using (List.mem_filter.mp hB).2
      refine ⟨hnd_all B hBm, hnoW_out B hBm, ?_⟩
      rcases hwp_or with hw | hpc
      · exact hnoBoth hw B hBm hBne0 hBne1
      · intro ⟨_, h1⟩; exact hnoOtherW₁ hpc B hBm hBne0 hBne1 h1
    have hrew := substGStateFanoutWith_rewriteWaitsOnAll_two_erased_fan tps θ hnone_new hnone_a0 hnone_a1 hnd_two
    dsimp only [substGStateFanout] at hrem₀ hrem₁ ⊢
    rw [hrew, hrem₁, hrem₀]
  · have hwpf : (isWaits || isParentChild) = false := Bool.eq_false_iff.mpr hwp
    simp only [hwpf, Bool.false_eq_true, ↓reduceIte]
    rw [substGStateFanout_pushAbs_of_erased_fan tps θ _ he_out]
    exact hrem₁.trans hrem₀

theorem stateRelGen_mergeAbs_substFanout {E : Effect} {R : Type}
    (tps : List TyParamDecl) (θ : TySubst)
    {Ω_l : GState} {A₀ A₁ A : GRegionAbs}
    (hA₀ : Ω_l.lookupAbs? A₀.absId = some A₀) (hA₁ : Ω_l.lookupAbs? A₁.absId = some A₁)
    (hne : A₀.absId ≠ A₁.absId) (hmerge_g : MergeAbsGen A₀ A₁ A)
    (huniq₀ : Ω_l.UniqueAbsAt A₀.absId) (huniq₁ : Ω_l.UniqueAbsAt A₁.absId)
    (_hfreshAbs : ((Ω_l.removeAbs A₀.absId).removeAbs A₁.absId).FreshAbsId A.absId)
    (hadj : PipePairsAdjacent Ω_l.abs)
    (hvalid : MergeConcreteValidFanout tps θ Ω_l A₀ A₁ A false false)
    (k_r : ContITree E R) :
    let Ω_c := substGStateFanout tps θ Ω_l
    let meta_rem := mkFanoutMeta tps θ (((Ω_l.removeAbs A₀.absId).removeAbs A₁.absId).abs ++ [A])
    let triples := buildMergeTriplesFanout tps θ meta_rem Ω_c A₀ A₁ A
    LLBCSharp.StateRelITree Ω_c
      (substGStateFanout tps θ (((Ω_l.removeAbs A₀.absId).removeAbs A₁.absId).pushAbs A))
      k_r (synthMergeFoldFan false false Ω_c triples k_r) := by
  intro Ω_c meta_rem triples
  rcases hvalid with ⟨_, ⟨he₀, he₁, _, _, hnoW_out⟩ | ⟨_, _, _, _, _, _, _, _, hstate_eq, hsteps⟩⟩
  · have htr : triples = [] := by simp [triples, buildMergeTriplesFanout, he₀, he₁]
    rw [htr]; dsimp only [synthMergeFoldFan]
    have heA := mergeAbsGen_erased_of_both_erased_fan hmerge_g he₀ he₁
    have huniq₁' := gState_uniqueAbsAt_removeAbs A₀.absId A₁.absId huniq₁
    have hA₁' := gState_lookupAbs?_removeAbs_ne_pair_fan hA₁ hne
    rw [substGStateFanout_pushAbs_of_erased_fan tps θ _ heA]
    dsimp only [substGStateFanout] at ⊢
    rw [substGStateFanoutWith_removeAbs_of_erased false (fun _ => 0) tps θ hA₁' huniq₁' he₁
          (noBridge_of_erased_fan tps θ hA₁' huniq₁' he₁) (pipePairsAdjacent_filter_fan _ hadj),
        substGStateFanoutWith_removeAbs_of_erased false (fun _ => 0) tps θ hA₀ huniq₀ he₀
          (noBridge_of_erased_fan tps θ hA₀ huniq₀ he₀) hadj]
    exact .refl Ω_c k_r
  · dsimp only [Ω_c, meta_rem, triples] at hstate_eq hsteps ⊢
    simp only [Bool.or_self, Bool.false_eq_true, ↓reduceIte] at hstate_eq
    rw [hstate_eq]
    exact foldl_merge_stateRel_fan false false (by simp) triples Ω_c k_r hsteps

theorem stateRelGen_mergeAbsWaits_substFanout {E : Effect} {R : Type}
    (tps : List TyParamDecl) (θ : TySubst)
    {Ω_l : GState} {A₀ A₁ A : GRegionAbs}
    (hA₀ : Ω_l.lookupAbs? A₀.absId = some A₀) (hA₁ : Ω_l.lookupAbs? A₁.absId = some A₁)
    (hne : A₀.absId ≠ A₁.absId) (hmerge_g : MergeAbsGen A₀ A₁ A)
    (huniq₀ : Ω_l.UniqueAbsAt A₀.absId) (huniq₁ : Ω_l.UniqueAbsAt A₁.absId)
    (hfreshAbs : ((Ω_l.removeAbs A₀.absId).removeAbs A₁.absId).FreshAbsId A.absId)
    (hadj : PipePairsAdjacent Ω_l.abs)
    (hvalid : MergeConcreteValidFanout tps θ Ω_l A₀ A₁ A true false)
    (k_r : ContITree E R) :
    let Ω_c := substGStateFanout tps θ Ω_l
    let meta_rem := mkFanoutMeta tps θ (((Ω_l.removeAbs A₀.absId).removeAbs A₁.absId).abs ++ [A])
    let triples := buildMergeTriplesFanout tps θ meta_rem Ω_c A₀ A₁ A
    LLBCSharp.StateRelITree Ω_c
      (substGStateFanout tps θ
        (((((Ω_l.removeAbs A₀.absId).removeAbs A₁.absId).rewriteWaitsOnAll A.absId A₀.absId).rewriteWaitsOnAll
          A.absId A₁.absId).pushAbs A))
      k_r (synthMergeFoldFan true false Ω_c triples k_r) := by
  intro Ω_c meta_rem triples
  rcases hvalid with ⟨hndW, ⟨he₀, he₁, hnoBoth, hnoPC, hnoW_out⟩ | ⟨_, _, _, _, _, _, _, _, hstate_eq, hsteps⟩⟩
  · have htr : triples = [] := by simp [triples, buildMergeTriplesFanout, he₀, he₁]
    rw [htr]; dsimp only [synthMergeFoldFan]
    have heA := mergeAbsGen_erased_of_both_erased_fan hmerge_g he₀ he₁
    have heq := state_merge_erased_eq_fan tps θ hA₀ hA₁ hne huniq₀ huniq₁ he₀ he₁ heA true false
      hfreshAbs hndW hnoBoth hnoPC (fun B hB => (hnoW_out B hB).1) hadj
    simp only [Bool.true_or, ↓reduceIte, Bool.false_eq_true] at heq
    rw [heq]; exact .refl Ω_c k_r
  · dsimp only [Ω_c, meta_rem, triples] at hstate_eq hsteps ⊢
    simp only [Bool.true_or, ↓reduceIte, Bool.false_eq_true] at hstate_eq
    rw [hstate_eq]
    exact foldl_merge_stateRel_fan true false (by simp) triples Ω_c k_r hsteps

theorem stateRelGen_mergeParentChildWaits_substFanout {E : Effect} {R : Type}
    (tps : List TyParamDecl) (θ : TySubst)
    {Ω_l : GState} {A₀ A₁ A' : GRegionAbs}
    (hA₀ : Ω_l.lookupAbs? A₀.absId = some A₀) (hA₁ : Ω_l.lookupAbs? A₁.absId = some A₁)
    (hne : A₀.absId ≠ A₁.absId) (hmerge_g : MergeAbsGen { A₀ with waitsOn := A₀.waitsOn.erase A₁.absId } A₁ A')
    (huniq₀ : Ω_l.UniqueAbsAt A₀.absId) (huniq₁ : Ω_l.UniqueAbsAt A₁.absId)
    (hfreshAbs : ((Ω_l.removeAbs A₀.absId).removeAbs A₁.absId).FreshAbsId A'.absId)
    (hadj : PipePairsAdjacent Ω_l.abs)
    (hvalid : MergeConcreteValidFanout tps θ Ω_l A₀ A₁ A' false true)
    (k_r : ContITree E R) :
    let Ω_c := substGStateFanout tps θ Ω_l
    let meta_rem := mkFanoutMeta tps θ (((Ω_l.removeAbs A₀.absId).removeAbs A₁.absId).abs ++ [A'])
    let triples := buildMergeTriplesFanout tps θ meta_rem Ω_c A₀ A₁ A'
    LLBCSharp.StateRelITree Ω_c
      (substGStateFanout tps θ
        (((((Ω_l.removeAbs A₀.absId).removeAbs A₁.absId).rewriteWaitsOnAll A'.absId A₀.absId).rewriteWaitsOnAll
          A'.absId A₁.absId).pushAbs { A' with edgeOutIds := A₀.edgeOutIds }))
      k_r (synthMergeFoldFan false true Ω_c triples k_r) := by
  intro Ω_c meta_rem triples
  rcases hvalid with ⟨hndW, ⟨he₀, he₁, hnoBoth, hnoPC, hnoW_out⟩ | ⟨_, _, _, _, _, _, _, _, hstate_eq, hsteps⟩⟩
  · have htr : triples = [] := by simp [triples, buildMergeTriplesFanout, he₀, he₁]
    rw [htr]; dsimp only [synthMergeFoldFan]
    have he₀' : ({ A₀ with waitsOn := A₀.waitsOn.erase A₁.absId } : GRegionAbs).isErased tps θ = true := he₀
    have heA := mergeAbsGen_erased_of_both_erased_fan hmerge_g he₀' he₁
    have heq := state_merge_erased_eq_fan tps θ hA₀ hA₁ hne huniq₀ huniq₁ he₀ he₁ heA false true
      hfreshAbs hndW hnoBoth hnoPC (fun B hB => (hnoW_out B hB).1) hadj
    simp only [Bool.or_true, ↓reduceIte] at heq
    rw [heq]; exact .refl Ω_c k_r
  · dsimp only [Ω_c, meta_rem, triples] at hstate_eq hsteps ⊢
    simp only [Bool.or_true, ↓reduceIte] at hstate_eq
    rw [hstate_eq]
    exact foldl_merge_stateRel_fan false true (by simp) triples Ω_c k_r hsteps

/-! ## Section 3: Computable Synthesis, `StateRelGen.validFanout`, & Top-Level Lowering -/

/-- Computable continuation synthesis lowering every `StateRelGen` constructor in fan-out mode. -/
def synthStateRelGenITreeFanout {E : Effect} {R : Type}
    (tps : List TyParamDecl) (θ : TySubst) :
    {Ω_l Ω_r : GState} → StateRelGen tps Ω_l Ω_r → ContITree E R → ContITree E R
  | _, _, .refl _, k_r => k_r
  | _, _, .trans h₀₁ h₁₂, k_r =>
    synthStateRelGenITreeFanout tps θ h₀₁ (synthStateRelGenITreeFanout tps θ h₁₂ k_r)
  | Ω_l, _, .toSymbolic (h := h) (v := v) (σ := σ) .., k_r =>
    fun ρ => ITree.bind
      (holeOrFallbackReaderITreeFan (substGStateFanout tps θ Ω_l)
        (substGHoleFanout h) (substGValWith false (fun _ => 0) θ v) ρ)
      (fun dv => k_r (ρ.setVar (.sym σ) dv))
  | Ω_l, _, .moveValue (h := h) (v := v) (u := u) .., k_r =>
    fun ρ => ITree.bind
      (holeOrFallbackReaderITreeFan (substGStateFanout tps θ Ω_l)
        (substGHoleFanout h) (substGValWith false (fun _ => 0) θ v) ρ)
      (fun dv => k_r (ρ.setVar (.anon u) dv))
  | _, _, .toAbs (u := u) (htoAbs := htoAbs) .., k_r =>
    let m_u : SemEnv E → ITree (LeanDev.ITree.BaseE ⊕ₑ E) DataVal := fun ρ =>
      match ρ.getVar (.anon u) with | some dv => .ret dv | none => ITree.ub
    synthToAbsGenITreeFanout tps θ m_u htoAbs k_r
  | _, _, .toAbsSymB (u := u) (σ := σ) (τ := τ) (absId := absId) (regions := regions)
      (hreg := hreg) (hflat := hflat) (hforget := hforget) (hregs := hregs)
      (hnoStaticReg := hnoStaticReg) (hnoStaticTy := hnoStaticTy) .., k_r =>
    let m_u : SemEnv E → ITree (LeanDev.ITree.BaseE ⊕ₑ E) DataVal := fun ρ =>
      match ρ.getVar (.anon u) with | some dv => .ret dv | none => ITree.ub
    synthToAbsGenITreeFanout tps θ m_u
      (.symB absId regions σ τ hreg hflat hforget hregs hnoStaticReg hnoStaticTy) k_r
  | Ω_l, _, .substSymBAt h σ_new σ_old τ .., k_r =>
    let Ω_c := substGStateFanout tps θ Ω_l
    if (substGTySym θ τ).hasBorrows = false then
      fun ρ => ITree.bind
        (holeOrFallbackReaderITreeFan Ω_c (substGHoleFanout h) (.sym σ_old (substGTySym θ τ)) ρ)
        (fun dv => k_r (ρ.setVar (.sym σ_new) dv))
    else fun ρ => match ρ.getVar (.sym σ_old) with
      | some dv => k_r (ρ.setVar (.sym σ_new) dv) | none => k_r ρ
  | _, _, .substLoan .., k_r => k_r
  | Ω_l, _, .reborrowMutBorrow (h := h) (ℓ₀ := ℓ₀) (v := v) (u := u) .., k_r =>
    fun ρ => ITree.bind
      (holeOrFallbackReaderITreeFan (substGStateFanout tps θ Ω_l)
        (substGHoleFanout h) (.borrowMut ℓ₀ (substGValWith false (fun _ => 0) θ v)) ρ)
      (fun dv => k_r (ρ.setVar (.anon u) dv))
  | Ω_l, _, .mergeAbs (A₀ := A₀) (A₁ := A₁) (A := A) .., k_r =>
    let Ω_c := substGStateFanout tps θ Ω_l
    let meta_rem := mkFanoutMeta tps θ (((Ω_l.removeAbs A₀.absId).removeAbs A₁.absId).abs ++ [A])
    synthMergeFoldFan false false Ω_c (buildMergeTriplesFanout tps θ meta_rem Ω_c A₀ A₁ A) k_r
  | Ω_l, _, .mergeAbsWaits (A₀ := A₀) (A₁ := A₁) (A := A) .., k_r =>
    let Ω_c := substGStateFanout tps θ Ω_l
    let meta_rem := mkFanoutMeta tps θ (((Ω_l.removeAbs A₀.absId).removeAbs A₁.absId).abs ++ [A])
    synthMergeFoldFan true false Ω_c (buildMergeTriplesFanout tps θ meta_rem Ω_c A₀ A₁ A) k_r
  | Ω_l, _, .mergeParentChildWaits (A₀ := A₀) (A₁ := A₁) (A' := A') .., k_r =>
    let Ω_c := substGStateFanout tps θ Ω_l
    let meta_rem := mkFanoutMeta tps θ (((Ω_l.removeAbs A₀.absId).removeAbs A₁.absId).abs ++ [A'])
    synthMergeFoldFan false true Ω_c (buildMergeTriplesFanout tps θ meta_rem Ω_c A₀ A₁ A') k_r
  | Ω_l, _, .absPerm (A := A) (vals' := vals') .., k_r =>
    match (substGStateFanout tps θ Ω_l).findAbs? (fanoutAbsId A.absId 0) with
    | some A_c => LLBCSharp.synthesizeAbsPermITree A_c (vals'.map (substGValWith false (fun _ => 0) θ)) k_r
    | none => k_r
  | Ω_l, _, .absPermProjs (A := A) (projs' := projs') .., k_r =>
    if A.isErased tps θ then k_r
    else
      let Ω_c := substGStateFanout tps θ Ω_l
      if A.isFannedOut then
        (A.fanoutRegions tps θ).zipIdx.foldr (fun p k =>
          match Ω_c.findAbs? (fanoutAbsId A.absId p.2) with
          | some A_c => LLBCSharp.synthesizeAbsPermProjsITree A_c (projs'.filterMap (substGAbsProjAt? tps θ p.1)) k
          | none => k) k_r
      else
        match Ω_c.findAbs? (fanoutAbsId A.absId 0) with
        | some A_c => LLBCSharp.synthesizeAbsPermProjsITree A_c (projs'.filterMap (substGAbsProjDedup? tps θ)) k_r
        | none => k_r
  | _, _, .absClearValue .., k_r => k_r
  | _, _, .absTaintNoPureShr .., k_r => k_r
  | _, _, .dropStaticMut .., k_r => k_r
  | _, _, .dropStaticLoanMut .., k_r => k_r
  | _, _, .dropStaticShr .., k_r => k_r
  | _, _, .dropStaticLoanShr .., k_r => k_r
  | _, _, .clearStaticAbs .., k_r => k_r
  | _, _, .introEmptyAbs (absId := absId) .., k_r =>
    fun ρ => k_r (ρ.setBack (fanoutAbsId absId 0) (fun _ => .ret []))

/-- Plain-`Prop` residual concrete validity conditions for lowering `StateRelGen` in fan-out mode. -/
def StateRelGen.validFanout (tps : List TyParamDecl) (θ : TySubst) :
    {Ω_l Ω_r : GState} → StateRelGen tps Ω_l Ω_r → Prop
  | _, _, .refl _ => True
  | _, _, .trans h₀₁ h₁₂ => h₀₁.validFanout tps θ ∧ h₁₂.validFanout tps θ
  | _, _, .toSymbolic .. => True
  | _, _, .moveValue .. => True
  | Ω_l, _, .toAbs (As := As) .. =>
    (∀ A ∈ As, ∀ B ∈ Ω_l.abs, A.absId ∉ B.waitsOn ∧ A.absId ∉ B.edgeOutIds) ∧
    (∀ A ∈ As, A.isFannedOut = true → A.fanoutCount tps θ ≤ 1) ∧
    (∀ A ∈ As, A.isImplicit = true → A.isFannedOut = false →
      ∀ r ∈ A.regions, (mapRegionDedup tps θ r).length ≤ 1) ∧
    (∀ A ∈ As, A.isImplicit = true → A.regions ≠ []) ∧
    (∀ A ∈ As, ∀ σ τ R, GAbsProj.projBorrows σ τ R ∈ A.projs →
      (substGTySym θ τ).distinctRegions = A.regions.flatMap (mapRegionDedup tps θ)) ∧
    (∀ A ∈ As, ∀ σ τ R, GAbsProj.projBorrows σ τ R ∈ A.projs →
      τ.noRawPtrRegionsStrictGen tps = true) ∧
    (∀ Ac ∈ substGAbsListFanout false (fun _ => 0) tps θ As,
      Ac.vals.all LLBCSharp.Val.noNestedMutSlots = true)
  | Ω_l, _, .toAbsSymB (σ := σ) (τ := τ) (absId := absId) (regions := regions) .. =>
    let A : GRegionAbs :=
      { absId := absId, regions := regions, isImplicit := true,
        projs := regions.map (fun r => .projBorrows σ τ [r]) }
    (∀ B ∈ Ω_l.abs, absId ∉ B.waitsOn ∧ absId ∉ B.edgeOutIds) ∧
    (A.isFannedOut = true → A.fanoutCount tps θ ≤ 1) ∧
    (regions.length ≠ 1 → ∀ r ∈ regions, (mapRegionDedup tps θ r).length ≤ 1) ∧
    ((substGTySym θ τ).hasBorrows = true →
      (substGTySym θ τ).distinctRegions = regions.flatMap (mapRegionDedup tps θ)) ∧
    τ.noRawPtrRegionsStrictGen tps = true
  | _, _, .substSymBAt .. => True
  | Ω_l, _, .substLoan _ ℓ_old .. => (substGStateFanout tps θ Ω_l).ValidSubstLoan ℓ_old
  | _, _, .reborrowMutBorrow .. => True
  | Ω_l, _, .mergeAbs (A₀ := A₀) (A₁ := A₁) (A := A) .. =>
    MergeConcreteValidFanout tps θ Ω_l A₀ A₁ A false false
  | Ω_l, _, .mergeAbsWaits (A₀ := A₀) (A₁ := A₁) (A := A) .. =>
    MergeConcreteValidFanout tps θ Ω_l A₀ A₁ A true false ∧
    (A₀.isErased tps θ = false → A₁.isErased tps θ = false →
      A₀.absId ∉ A₀.waitsOn ∧ A₁.absId ∉ A₁.waitsOn ∧
      A₀.absId ∉ A₀.edgeOutIds ∧ A₁.absId ∉ A₀.edgeOutIds ∧
      A₀.absId ∉ A₁.edgeOutIds ∧ A₁.absId ∉ A₁.edgeOutIds)
  | Ω_l, _, .mergeParentChildWaits (A₀ := A₀) (A₁ := A₁) (A' := A') .. =>
    MergeConcreteValidFanout tps θ Ω_l A₀ A₁ A' false true ∧
    (A₀.isErased tps θ = false → A₁.isErased tps θ = false →
      A₀.absId ∉ A₀.waitsOn ∧ A₀.absId ∉ A₁.waitsOn ∧ A₁.absId ∉ A₁.waitsOn ∧
      A₀.absId ∉ A₁.edgeOutIds ∧ A₁.absId ∉ A₁.edgeOutIds)
  | _, _, .absPerm .. => True
  | Ω_l, _, .absPermProjs (A := A) .. =>
    ∀ idx A_c, (substGStateFanout tps θ Ω_l).findAbs? (fanoutAbsId A.absId idx) = some A_c →
      A_c.pendingProjLoansData.Nodup ∧ A_c.pendingProjBorrowsData.Nodup
  | _, _, .absClearValue .. => True
  | _, _, .absTaintNoPureShr .. => True
  | _, _, .dropStaticMut .. => True
  | _, _, .dropStaticLoanMut .. => True
  | _, _, .dropStaticShr .. => True
  | _, _, .dropStaticLoanShr .. => True
  | _, _, .clearStaticAbs .. => True
  | _, _, .introEmptyAbs .. => True

private theorem updateHole?_insideAbs_false_abs_fan {Ω Ω' : GState} {h : GHole} {w : GVal}
    (hupd : Ω.updateHole? h w = some Ω') (hna : h.insideAbs = false) :
    Ω'.abs = Ω.abs := by
  cases h with
  | inVar id vh =>
    dsimp only [GState.updateHole?] at hupd
    simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff] at hupd
    rcases hupd with ⟨_, _, _, _, rfl⟩
    rfl
  | inAbs _ _ _ => simp [GHole.insideAbs] at hna
  | _ => cases hupd

theorem stateRelGen_erasedAbsEmptyVals_fan {tps : List TyParamDecl} {θ : TySubst} :
    ∀ {Ω_l Ω_r : GState}, StateRelGen tps Ω_l Ω_r →
      ErasedAbsEmptyVals tps θ Ω_l → ErasedAbsEmptyVals tps θ Ω_r
  | _, _, .refl _, her => her
  | _, _, .trans h₀₁ h₁₂, her =>
    stateRelGen_erasedAbsEmptyVals_fan h₁₂ (stateRelGen_erasedAbsEmptyVals_fan h₀₁ her)
  | Ω_l, _, .toSymbolic (hnotInAbs := hna) (hupd := hupd) .., her => fun B hB hBer => by
    rw [updateHole?_insideAbs_false_abs_fan hupd hna] at hB
    exact her B hB hBer
  | Ω_l, _, .moveValue (hnotInAbs := hna) (hupd := hupd) .., her => fun B hB hBer => by
    dsimp only [GState.setIdent] at hB
    rw [updateHole?_insideAbs_false_abs_fan hupd hna] at hB
    exact her B hB hBer
  | Ω_l, _, .toAbs (u := u) (htoAbs := htoAbs) .., her =>
    erasedAbsEmptyVals_pushAbsList_fan (her : ErasedAbsEmptyVals tps θ (Ω_l.eraseIdent (.unnamed u)))
      (toAbsGen_erasedAbsEmptyVals_fan htoAbs)
  | Ω_l, _, .toAbsSymB (u := u) (σ := σ) (τ := τ) (absId := absId) (regions := regions) .., her => by
    refine erasedAbsEmptyVals_pushAbs_fan (her : ErasedAbsEmptyVals tps θ (Ω_l.eraseIdent (.unnamed u))) ?_
    intro hAe
    refine ⟨rfl, fun p hp => ?_⟩
    rw [List.mem_map] at hp
    rcases hp with ⟨r, hr, rfl⟩
    have hflat_nil : regions.flatMap (mapRegion tps θ) = [] := by
      simpa [GRegionAbs.isErased] using hAe
    have hr_nil : mapRegion tps θ r = [] := List.flatMap_eq_nil_iff.mp hflat_nil r hr
    simp [substGAbsProj?, hr_nil]
  | _, _, .substSymBAt _ σ_new σ_old _ .., her => erasedAbsEmptyVals_substSymB_fan σ_new σ_old her
  | _, _, .substLoan ℓ_new ℓ_old .., her => erasedAbsEmptyVals_substLoan_fan ℓ_new ℓ_old her
  | Ω_l, _, .reborrowMutBorrow (hnotInAbs := hna) (hupd := hupd) .., her => fun B hB hBer => by
    dsimp only [GState.setIdent] at hB
    rw [updateHole?_insideAbs_false_abs_fan hupd hna] at hB
    exact her B hB hBer
  | Ω_l, _, .mergeAbs (hA₀ := hA₀) (hA₁ := hA₁) (hmerge := hmerge) .., her =>
    erasedAbsEmptyVals_pushAbs_fan
      (erasedAbsEmptyVals_removeAbs_fan _ (erasedAbsEmptyVals_removeAbs_fan _ her))
      (mergeAbsGen_erasedEmptyVals_push_fan hmerge
        (her _ (List.mem_of_find?_eq_some hA₀))
        (her _ (List.mem_of_find?_eq_some hA₁)))
  | Ω_l, _, .mergeAbsWaits (hA₀ := hA₀) (hA₁ := hA₁) (hmerge := hmerge) .., her =>
    erasedAbsEmptyVals_pushAbs_fan
      (erasedAbsEmptyVals_rewriteWaitsOnAll_fan _ _
        (erasedAbsEmptyVals_rewriteWaitsOnAll_fan _ _
          (erasedAbsEmptyVals_removeAbs_fan _ (erasedAbsEmptyVals_removeAbs_fan _ her))))
      (mergeAbsGen_erasedEmptyVals_push_fan hmerge
        (her _ (List.mem_of_find?_eq_some hA₀))
        (her _ (List.mem_of_find?_eq_some hA₁)))
  | Ω_l, _, .mergeParentChildWaits (A₀ := A₀) (A₁ := A₁) (A' := A') (hA₀ := hA₀) (hA₁ := hA₁)
      (hmerge := hmerge) .., her => by
    refine erasedAbsEmptyVals_pushAbs_fan
      (erasedAbsEmptyVals_rewriteWaitsOnAll_fan _ _
        (erasedAbsEmptyVals_rewriteWaitsOnAll_fan _ _
          (erasedAbsEmptyVals_removeAbs_fan _ (erasedAbsEmptyVals_removeAbs_fan _ her))))
      ?_
    intro hAe
    have h0 := her A₀ (List.mem_of_find?_eq_some hA₀)
    have h1 := her A₁ (List.mem_of_find?_eq_some hA₁)
    exact @mergeAbsGen_erasedEmptyVals_push_fan tps θ
      { A₀ with waitsOn := A₀.waitsOn.erase A₁.absId } A₁ A' hmerge
      (fun he => h0 he) h1 (by simpa [GRegionAbs.isErased] using hAe)
  | _, _, .absPerm (hA := hA) (hperm := hperm) (huniq := huniq) .., her =>
    erasedAbsEmptyVals_updateAbsVals_perm_fan her hA huniq hperm
  | _, _, .absPermProjs (hA := hA) (hperm := hperm) (huniq := huniq) .., her =>
    erasedAbsEmptyVals_updateAbsProjs_fan her hA huniq hperm
  | Ω_l, _, .absClearValue (A := A) (v := v) (pre := pre) (suf := suf)
      (hA := hA) (hvals := hvals) (huniq := huniq) .., her => fun B hB hBer => by
    simp only [GState.updateAbsVals, List.mem_map] at hB
    rcases hB with ⟨C, hC, rfl⟩
    by_cases hEq : (C.absId == A.absId) = true
    · simp only [hEq, ↓reduceIte] at hBer ⊢
      have hCA := mem_uniqueAbsAt_eq_fan hA huniq hC (beq_iff_eq.mp hEq)
      subst hCA
      have hCer : C.isErased tps θ = true := by simpa [GRegionAbs.isErased] using hBer
      have hv_nil := (her C hC hCer).1
      rw [hvals] at hv_nil; simp at hv_nil
    · have hf : (C.absId == A.absId) = false := Bool.eq_false_iff.mpr hEq
      simp only [hf, Bool.false_eq_true, ↓reduceIte] at hBer ⊢
      exact her C hC hBer
  | _, _, .absTaintNoPureShr (A := A) .., her =>
    erasedAbsEmptyVals_updateAbsNoPureShr_fan A.absId true her
  | _, _, .dropStaticMut (hnotInAbs := hna) (hupd := hupd) .., her => fun B hB hBer => by
    rw [updateHole?_insideAbs_false_abs_fan hupd hna] at hB
    exact her B hB hBer
  | _, _, .dropStaticLoanMut (A := A) (hA := hA) (hnotImp := hnotImp) (huniq := huniq) .., her =>
    fun B hB hBer => by
      simp only [GState.updateAbsVals, List.mem_map] at hB
      rcases hB with ⟨C, hC, rfl⟩
      by_cases hEq : (C.absId == A.absId) = true
      · simp only [hEq, ↓reduceIte] at hBer
        have hCA := mem_uniqueAbsAt_eq_fan hA huniq hC (beq_iff_eq.mp hEq)
        subst hCA
        simp [GRegionAbs.isErased, hnotImp] at hBer
      · have hf : (C.absId == A.absId) = false := Bool.eq_false_iff.mpr hEq
        simp only [hf, Bool.false_eq_true, ↓reduceIte] at hBer ⊢
        exact her C hC hBer
  | _, _, .dropStaticShr (hnotInAbs := hna) (hupd := hupd) .., her => fun B hB hBer => by
    rw [updateHole?_insideAbs_false_abs_fan hupd hna] at hB
    exact her B hB hBer
  | _, _, .dropStaticLoanShr (A := A) (hA := hA) (hnotImp := hnotImp) (huniq := huniq) .., her =>
    fun B hB hBer => by
      simp only [GState.updateAbsVals, List.mem_map] at hB
      rcases hB with ⟨C, hC, rfl⟩
      by_cases hEq : (C.absId == A.absId) = true
      · simp only [hEq, ↓reduceIte] at hBer
        have hCA := mem_uniqueAbsAt_eq_fan hA huniq hC (beq_iff_eq.mp hEq)
        subst hCA
        simp [GRegionAbs.isErased, hnotImp] at hBer
      · have hf : (C.absId == A.absId) = false := Bool.eq_false_iff.mpr hEq
        simp only [hf, Bool.false_eq_true, ↓reduceIte] at hBer ⊢
        exact her C hC hBer
  | _, _, .clearStaticAbs (A := A) .., her =>
    erasedAbsEmptyVals_removeAbs_fan A.absId her
  | _, _, .introEmptyAbs .., her =>
    erasedAbsEmptyVals_pushAbs_fan her (fun _ => ⟨rfl, fun _ h => by cases h⟩)

theorem stateRelGen_pipePairsAdjacent_fan {tps : List TyParamDecl} {θ : TySubst} :
    ∀ {Ω_l Ω_r : GState} (d : StateRelGen tps Ω_l Ω_r),
      PipePairsAdjacent Ω_l.abs → d.validFanout tps θ → PipePairsAdjacent Ω_r.abs
  | _, _, .refl _, hadj, _ => hadj
  | _, _, .trans h₀₁ h₁₂, hadj, hv =>
    stateRelGen_pipePairsAdjacent_fan h₁₂ (stateRelGen_pipePairsAdjacent_fan h₀₁ hadj hv.1) hv.2
  | _, _, .toSymbolic (hnotInAbs := hna) (hupd := hupd) .., hadj, _ => by
    rw [updateHole?_insideAbs_false_abs_fan hupd hna]; exact hadj
  | _, _, .moveValue (hnotInAbs := hna) (hupd := hupd) .., hadj, _ => by
    dsimp only [GState.setIdent]
    rw [updateHole?_insideAbs_false_abs_fan hupd hna]; exact hadj
  | _, _, .toAbs (htoAbs := htoAbs) .., hadj, hv => by
    have hwe := toAbsGen_waits_edgeOut_eq_nil_fan htoAbs
    refine pipePairsAdjacent_append_right hadj ?_ ?_
    · intro i j hij B₁ B₃ h1 h3
      have hB₁ : B₁ ∈ _ := List.mem_of_getElem? h1
      simp [isFanoutPipeMainPair, (hwe B₁ hB₁).2]
    · intro B hB A hA
      simp [isFanoutPipeMainPair, (hv.1 A hA B hB).2]
  | _, _, .toAbsSymB (absId := absId) .., hadj, hv =>
    pipePairsAdjacent_pushAbs hadj (fun B hB => by simp [isFanoutPipeMainPair, (hv.1 B hB).2])
  | _, _, .substSymBAt .., hadj, _ =>
    pipePairsAdjacent_map _ (fun _ _ => rfl) hadj
  | _, _, .substLoan .., hadj, _ =>
    pipePairsAdjacent_map _ (fun _ _ => rfl) hadj
  | _, _, .reborrowMutBorrow (hnotInAbs := hna) (hupd := hupd) .., hadj, _ => by
    dsimp only [GState.setIdent]
    rw [updateHole?_insideAbs_false_abs_fan hupd hna]; exact hadj
  | Ω_l, _, .mergeAbs (A := A) .., hadj, hv => by
    refine pipePairsAdjacent_pushAbs
      (pipePairsAdjacent_filter_fan _ (pipePairsAdjacent_filter_fan _ hadj)) ?_
    intro B hB
    have hBm : B ∈ Ω_l.abs := (List.mem_filter.mp (List.mem_filter.mp hB).1).1
    rcases hv with ⟨_, ⟨_, _, _, _, hnoW_out⟩ | ⟨_, _, _, _, hnoW_out, _⟩⟩
    · simp [isFanoutPipeMainPair, (hnoW_out B hBm).2]
    · simp [isFanoutPipeMainPair, (hnoW_out B hBm).2]
  | Ω_l, _, .mergeAbsWaits (A₀ := A₀) (A₁ := A₁) (A := A) .., hadj, hv => by
    refine pipePairsAdjacent_pushAbs
      (pipePairsAdjacent_map (fun B => { B with waitsOn := (B.waitsOn.map (fun w => if w == A₁.absId then A.absId else w)).eraseDups }) (fun _ _ => rfl)
        (pipePairsAdjacent_map (fun B => { B with waitsOn := (B.waitsOn.map (fun w => if w == A₀.absId then A.absId else w)).eraseDups }) (fun _ _ => rfl)
          (pipePairsAdjacent_filter_fan _ (pipePairsAdjacent_filter_fan _ hadj)))) ?_
    intro B hB
    rw [List.mem_map] at hB; obtain ⟨B₁, hB₁, rfl⟩ := hB
    rw [List.mem_map] at hB₁; obtain ⟨B₀, hB₀, rfl⟩ := hB₁
    have hBm : B₀ ∈ Ω_l.abs := (List.mem_filter.mp (List.mem_filter.mp hB₀).1).1
    rcases hv.1 with ⟨_, ⟨_, _, _, _, hnoW_out⟩ | ⟨_, _, _, _, hnoW_out, _⟩⟩
    · simp [isFanoutPipeMainPair, (hnoW_out B₀ hBm).2]
    · simp [isFanoutPipeMainPair, (hnoW_out B₀ hBm).2]
  | Ω_l, _, .mergeParentChildWaits (A₀ := A₀) (A₁ := A₁) (A' := A') .., hadj, hv => by
    refine pipePairsAdjacent_pushAbs
      (pipePairsAdjacent_map (fun B => { B with waitsOn := (B.waitsOn.map (fun w => if w == A₁.absId then A'.absId else w)).eraseDups }) (fun _ _ => rfl)
        (pipePairsAdjacent_map (fun B => { B with waitsOn := (B.waitsOn.map (fun w => if w == A₀.absId then A'.absId else w)).eraseDups }) (fun _ _ => rfl)
          (pipePairsAdjacent_filter_fan _ (pipePairsAdjacent_filter_fan _ hadj)))) ?_
    intro B hB
    rw [List.mem_map] at hB; obtain ⟨B₁, hB₁, rfl⟩ := hB
    rw [List.mem_map] at hB₁; obtain ⟨B₀, hB₀, rfl⟩ := hB₁
    have hBm : B₀ ∈ Ω_l.abs := (List.mem_filter.mp (List.mem_filter.mp hB₀).1).1
    rcases hv.1 with ⟨_, ⟨_, _, _, _, hnoW_out⟩ | ⟨_, _, _, _, hnoW_out, _⟩⟩
    · simp [isFanoutPipeMainPair, (hnoW_out B₀ hBm).2]
    · simp [isFanoutPipeMainPair, (hnoW_out B₀ hBm).2]
  | _, _, .absPerm .., hadj, _ =>
    pipePairsAdjacent_map _ (fun A B => by
      simp [isFanoutPipeMainPair, GRegionAbs.isFannedOut]; split <;> split <;> rfl) hadj
  | _, _, .absPermProjs .., hadj, _ =>
    pipePairsAdjacent_map _ (fun A B => by
      simp [isFanoutPipeMainPair, GRegionAbs.isFannedOut]; split <;> split <;> rfl) hadj
  | _, _, .absClearValue .., hadj, _ =>
    pipePairsAdjacent_map _ (fun A B => by
      simp [isFanoutPipeMainPair, GRegionAbs.isFannedOut]; split <;> split <;> rfl) hadj
  | _, _, .absTaintNoPureShr .., hadj, _ =>
    pipePairsAdjacent_map _ (fun A B => by
      simp [isFanoutPipeMainPair, GRegionAbs.isFannedOut]; split <;> split <;> rfl) hadj
  | _, _, .dropStaticMut (hnotInAbs := hna) (hupd := hupd) .., hadj, _ => by
    rw [updateHole?_insideAbs_false_abs_fan hupd hna]; exact hadj
  | _, _, .dropStaticLoanMut .., hadj, _ =>
    pipePairsAdjacent_map _ (fun A B => by
      simp [isFanoutPipeMainPair, GRegionAbs.isFannedOut]; split <;> split <;> rfl) hadj
  | _, _, .dropStaticShr (hnotInAbs := hna) (hupd := hupd) .., hadj, _ => by
    rw [updateHole?_insideAbs_false_abs_fan hupd hna]; exact hadj
  | _, _, .dropStaticLoanShr .., hadj, _ =>
    pipePairsAdjacent_map _ (fun A B => by
      simp [isFanoutPipeMainPair, GRegionAbs.isFannedOut]; split <;> split <;> rfl) hadj
  | _, _, .clearStaticAbs .., hadj, _ =>
    pipePairsAdjacent_filter_fan _ hadj
  | _, _, .introEmptyAbs (hnoDangling := hnoDangling) .., hadj, _ =>
    pipePairsAdjacent_pushAbs hadj (fun B hB => by simp [isFanoutPipeMainPair, (hnoDangling B hB).2])

private theorem substGValWith_false_not_containsBorrowMut_imp_fan (θ : TySubst) {ℓ : LLBC.Loan} :
    ∀ {v : GVal}, (substGValWith false (fun _ => 0) θ v).containsBorrowMut ℓ = true →
      v.containsBorrowMut ℓ = true := by
  intro v h
  induction v with
  | lit l => cases l <;> simp [substGValWith, LLBCSharp.toSymbolicLit, LLBCSharp.Val.containsBorrowMut] at h
  | unit | bot _ | ignored _ | sym _ _ | loanMut _ _ | borrowShr _ _ | resBorrowMut _ _ =>
    simp [substGValWith, LLBCSharp.Val.containsBorrowMut] at h
  | borrowMut _ _ ih =>
    simp only [substGValWith, LLBCSharp.Val.containsBorrowMut, Bool.or_eq_true] at h
    simp only [GVal.containsBorrowMut, Bool.or_eq_true]
    exact h.elim Or.inl (Or.inr ∘ ih)
  | loanShr _ _ ih | left _ _ ih | right _ _ ih =>
    simp only [substGValWith, LLBCSharp.Val.containsBorrowMut] at h
    exact ih h
  | pair _ _ ih₀ ih₁ =>
    simp only [substGValWith, LLBCSharp.Val.containsBorrowMut, Bool.or_eq_true] at h
    simp only [GVal.containsBorrowMut, Bool.or_eq_true]
    exact h.elim (Or.inl ∘ ih₀) (Or.inr ∘ ih₁)
  | symB _ τ =>
    simp only [substGValWith, Bool.false_eq_true, ↓reduceIte] at h
    cases hb : (substGTySym θ τ).hasBorrows <;> simp [hb, LLBCSharp.Val.containsBorrowMut] at h

private theorem substGStateFanout_not_containsBorrowMut_fan
    (tps : List TyParamDecl) (θ : TySubst) {Ω : GState} {ℓ : LLBC.Loan}
    (hno : Ω.containsBorrowMut ℓ = false) :
    ¬ (substGStateFanout tps θ Ω).containsBorrowMut ℓ := by
  intro hc
  have h1 : Ω.containsBorrowMut ℓ = true := by
    simp only [GState.containsBorrowMut, Bool.or_eq_true, List.any_eq_true]
    rcases hc with ⟨id, v, hid, hv⟩ | ⟨Ac, hAc, hbor⟩
    · dsimp only [substGStateFanout] at hid
      rw [substGStateFanoutWith_lookupIdent?] at hid
      cases hl : Ω.lookupIdent? id with
      | none => rw [hl] at hid; cases hid
      | some vg =>
        rw [hl] at hid
        simp only [Option.map_some, Option.some.injEq] at hid
        subst hid
        have hmem_env : ∀ {xs : List (LLBCSharp.Ident × GVal)},
            xs.lookup id = some vg → (id, vg) ∈ xs := by
          intro xs h
          induction xs with
          | nil => cases h
          | cons hd tl ih =>
            rcases hd with ⟨a, b⟩
            dsimp only [List.lookup] at h
            cases hka : id == a
            · rw [hka] at h; exact List.mem_cons_of_mem _ (ih h)
            · rw [hka] at h; injection h with hb; subst hb
              rw [beq_iff_eq.mp hka]; exact List.mem_cons_self
        exact Or.inl ⟨(id, vg), hmem_env hl,
          substGValWith_false_not_containsBorrowMut_imp_fan θ hv⟩
    · dsimp only [substGStateFanout, substGStateFanoutWith] at hAc
      rw [mem_substGAbsListFanout_iff] at hAc
      obtain ⟨A, hA, hsub⟩ := hAc
      dsimp only [substGRegionAbsFanout?] at hsub
      split at hsub
      · cases hsub
      · have hex : ∃ idx regs cOpt,
            Ac = substGRegionAbsOne false (fun _ => 0) tps θ (mkFanoutMeta tps θ Ω.abs) A idx regs cOpt := by
          split at hsub
          · obtain ⟨⟨c, idx⟩, _, rfl⟩ := List.mem_map.mp hsub
            exact ⟨idx, [c], some c, rfl⟩
          · simp only [List.mem_singleton] at hsub; exact ⟨0, A.fanoutRegions tps θ, none, hsub⟩
        rcases hex with ⟨idx, regs, cOpt, rfl⟩
        simp only [LLBCSharp.RegionAbs.containsBorrowMut, List.any_eq_true,
          substGRegionAbsOne, fanoutExtraVals, Bool.false_eq_true, ↓reduceIte, List.append_nil] at hbor
        obtain ⟨v, hv_mem, hv_bor⟩ := hbor
        split at hv_mem
        · obtain ⟨vg, hvg, rfl⟩ := List.mem_map.mp hv_mem
          exact Or.inr ⟨A, hA, List.any_eq_true.mpr ⟨vg, hvg,
            substGValWith_false_not_containsBorrowMut_imp_fan θ hv_bor⟩⟩
        · cases hv_mem
  rw [hno] at h1; cases h1

theorem stateRelGen_dropStaticMut_substFanout {E : Effect} {R : Type}
    {tps : List TyParamDecl} {fnRegs : List LLBC.RegionVar} {θ : TySubst}
    (hval : ValidTySubstMulti tps fnRegs θ)
    {Ω_l Ω_r : GState} {h_bor : GHole} {ℓ : LLBC.Loan} {v_plain : GVal}
    {A : GRegionAbs} {τ : GTy}
    (her : ErasedAbsEmptyVals tps θ Ω_l)
    (hlook : Ω_l.lookupHole? h_bor = some (.borrowMut ℓ v_plain))
    (hnotInBor : h_bor.insideBorrowedValue = false)
    (hnotInAbs : h_bor.insideAbs = false)
    (hplain : v_plain.isPlain tps = true)
    (hA : A ∈ Ω_l.abs)
    (hnotImp : A.isImplicit = false)
    (hregs : A.regions = [LLBCSharp.staticRegion])
    (hnoImpStatic : tps.all (fun tp => tp.implicitRegion != some LLBCSharp.staticRegion) = true)
    (hloan : .loanMut ℓ τ ∈ A.vals)
    (hnoBor : τ.hasBorrowsOf tps = false)
    (hnr : τ.noRawPtrRegionsOf tps = true)
    (hupd : Ω_l.updateHole? h_bor (.bot (.refMut 0 v_plain.ty)) = some Ω_r)
    (k_r : ContITree E R) :
    LLBCSharp.StateRelITree (substGStateFanout tps θ Ω_l) (substGStateFanout tps θ Ω_r) k_r k_r := by
  have hclean := lookupHole?_some_isRootedClean hlook
  have huniq_b := GHole.uniqueAbsIn_of_insideAbs_false Ω_l hnotInAbs
  have hlook_c := substGStateFanoutWith_lookupHole? false (fun _ => 0) tps θ her huniq_b hlook
  dsimp only [substGValWith] at hlook_c
  have hupd_c := substGStateFanoutWith_updateHole? false (fun _ => 0) tps θ her huniq_b hupd
  have hbot : substGValWith false (fun _ => 0) θ (.bot (.refMut 0 v_plain.ty)) =
      .bot (.refMut 0 (substGValWith false (fun _ => 0) θ v_plain).ty) := by
    simp [substGValWith, substGValWith_ty_eq_of_isPlain false (fun _ => 0) θ hplain]
  rw [hbot] at hupd_c
  have hner : A.isErased tps θ = false := by simp [GRegionAbs.isErased, hnotImp]
  have hnf : A.isFannedOut = false := by simp [GRegionAbs.isFannedOut, hnotImp]
  let Ac := substGRegionAbsOne false (fun _ => 0) tps θ (mkFanoutMeta tps θ Ω_l.abs) A 0 (A.fanoutRegions tps θ) none
  have hAc_mem : Ac ∈ (substGStateFanout tps θ Ω_l).abs := by
    dsimp only [substGStateFanout, substGStateFanoutWith]
    rw [mem_substGAbsListFanout_iff]
    exact ⟨A, hA, by simp [substGRegionAbsFanout?, hner, hnf, Ac]⟩
  have hAc_st : Ac.isStatic = true := by
    simp [Ac, substGRegionAbsOne, LLBCSharp.RegionAbs.isStatic,
      fanoutRegions_static_of_noImpStatic θ hnoImpStatic hregs]
  have hloan_c : LLBCSharp.Val.loanMut ℓ (substGTySym θ τ) ∈ Ac.vals := by
    dsimp only [Ac, substGRegionAbsOne, fanoutExtraVals]
    simp only [beq_self_eq_true, ↓reduceIte]
    exact by simpa [substGValWith] using List.mem_map_of_mem (f := substGValWith false (fun _ => 0) θ) hloan
  exact .dropStaticMut hlook_c
    (by simpa [substGHoleFanout_insideBorrowedValue hclean] using hnotInBor)
    (by simpa [substGHoleFanout_insideAbs hclean] using hnotInAbs)
    (substGValWith_isPlainVal_of_isPlain false (fun _ => 0) θ hplain)
    hAc_mem hAc_st hloan_c
    (substGTySym_hasBorrows_false_multi hval hnoBor)
    (substGTySym_noRawPtrRegions_multi hval τ hnr)
    hupd_c

theorem stateRelGen_dropStaticLoanMut_substFanout {E : Effect} {R : Type}
    (tps : List TyParamDecl) (θ : TySubst)
    {Ω_l : GState} {A : GRegionAbs} {ℓ : LLBC.Loan} {τ : GTy} {pre suf : List GVal}
    (hA : Ω_l.lookupAbs? A.absId = some A)
    (hnotImp : A.isImplicit = false)
    (hregs : A.regions = [LLBCSharp.staticRegion])
    (_hprojs : A.projs = [])
    (hnoImpStatic : tps.all (fun tp => tp.implicitRegion != some LLBCSharp.staticRegion) = true)
    (hvals : A.vals = pre ++ [.loanMut ℓ τ] ++ suf)
    (hnoBor : Ω_l.containsBorrowMut ℓ = false)
    (hfreshLoan : (Ω_l.updateAbsVals A.absId (pre ++ suf)).FreshLoan ℓ)
    (huniq : Ω_l.UniqueAbsAt A.absId)
    (k_r : ContITree E R) :
    LLBCSharp.StateRelITree
      (substGStateFanout tps θ Ω_l)
      (substGStateFanout tps θ (Ω_l.updateAbsVals A.absId (pre ++ suf))) k_r k_r := by
  have hner : A.isErased tps θ = false := by simp [GRegionAbs.isErased, hnotImp]
  have hnf : A.isFannedOut = false := by simp [GRegionAbs.isFannedOut, hnotImp]
  obtain ⟨Ac, hsubA, hupd_eq⟩ :=
    substGStateFanoutWith_updateAbsVals false (fun _ => 0) tps θ hA huniq hner (pre ++ suf)
  have hAc_eq : Ac = substGRegionAbsOne false (fun _ => 0) tps θ (mkFanoutMeta tps θ Ω_l.abs) A 0
      (A.fanoutRegions tps θ) none := by
    simp only [substGRegionAbsFanout?, hner, Bool.false_eq_true, ↓reduceIte, hnf,
      List.drop_succ_cons, List.drop_nil, List.cons.injEq, and_true] at hsubA
    exact hsubA.symm
  have hdrop_nil : Ac.vals.drop (A.vals.map (substGValWith false (fun _ => 0) θ)).length = [] := by
    rw [hAc_eq]; simp [substGRegionAbsOne, fanoutExtraVals]
  rw [hdrop_nil, List.append_nil, List.map_append] at hupd_eq
  have hAc_id : Ac.absId = fanoutAbsId A.absId 0 := by rw [hAc_eq]; rfl
  have hcnt_pos := GRegionAbs.fanoutCount_pos_of_not_erased (tps := tps) (θ := θ) hner
  have hfind : (substGStateFanout tps θ Ω_l).findAbs? Ac.absId = some Ac := by
    rw [hAc_id]
    have hf := substGStateFanoutWith_findAbs?_of_not_erased false (fun _ => 0) tps θ hA huniq hner hcnt_pos
    rw [hAc_eq]
    simpa [substGStateFanout, substGRegionAbsFanout?, hner, hnf] using hf
  have hAc_st : Ac.isStatic = true := by
    rw [hAc_eq]; simp [substGRegionAbsOne, LLBCSharp.RegionAbs.isStatic,
      fanoutRegions_static_of_noImpStatic θ hnoImpStatic hregs]
  have hAc_vals : Ac.vals = pre.map (substGValWith false (fun _ => 0) θ) ++
      [.loanMut ℓ (substGTySym θ τ)] ++ suf.map (substGValWith false (fun _ => 0) θ) := by
    rw [hAc_eq]; simp [substGRegionAbsOne, fanoutExtraVals, hvals, substGValWith]
  have hfresh_c := substGStateFanoutWith_freshLoan false (fun _ => 0) tps θ (fun h => by cases h) hfreshLoan
  dsimp only [substGStateFanout] at hfind ⊢
  rw [hupd_eq, ← hAc_id] at hfresh_c ⊢
  exact .dropStaticLoanMut hfind hAc_st hAc_vals
    (substGStateFanout_not_containsBorrowMut_fan tps θ hnoBor)
    hfresh_c
    (hAc_id ▸ substGStateFanoutWith_uniqueAbsAt false (fun _ => 0) tps θ huniq 0)

theorem stateRelGen_dropStaticShr_substFanout {E : Effect} {R : Type}
    (tps : List TyParamDecl) (θ : TySubst)
    {Ω_l Ω_r : GState} {h : GHole} {ℓ_s : LLBC.Loan} {τ : GTy}
    {A : GRegionAbs}
    (her : ErasedAbsEmptyVals tps θ Ω_l)
    (hlook : Ω_l.lookupHole? h = some (.borrowShr ℓ_s τ))
    (hnotInBor : h.insideBorrowedValue = false)
    (hnotInAbs : h.insideAbs = false)
    (hA : A ∈ Ω_l.abs)
    (hnotImp : A.isImplicit = false)
    (hregs : A.regions = [LLBCSharp.staticRegion])
    (hnoImpStatic : tps.all (fun tp => tp.implicitRegion != some LLBCSharp.staticRegion) = true)
    (hloan : A.containsLoanShr ℓ_s = true)
    (hupd : Ω_l.updateHole? h (.bot (.ref 0 τ)) = some Ω_r)
    (k_r : ContITree E R) :
    LLBCSharp.StateRelITree (substGStateFanout tps θ Ω_l) (substGStateFanout tps θ Ω_r) k_r k_r := by
  have hclean := lookupHole?_some_isRootedClean hlook
  have huniq_b := GHole.uniqueAbsIn_of_insideAbs_false Ω_l hnotInAbs
  have hlook_c := substGStateFanoutWith_lookupHole? false (fun _ => 0) tps θ her huniq_b hlook
  dsimp only [substGValWith] at hlook_c
  have hupd_c := substGStateFanoutWith_updateHole? false (fun _ => 0) tps θ her huniq_b hupd
  dsimp only [substGValWith, substGTySym_ref] at hupd_c
  have hner : A.isErased tps θ = false := by simp [GRegionAbs.isErased, hnotImp]
  have hnf : A.isFannedOut = false := by simp [GRegionAbs.isFannedOut, hnotImp]
  let Ac := substGRegionAbsOne false (fun _ => 0) tps θ (mkFanoutMeta tps θ Ω_l.abs) A 0 (A.fanoutRegions tps θ) none
  have hAc_mem : Ac ∈ (substGStateFanout tps θ Ω_l).abs := by
    dsimp only [substGStateFanout, substGStateFanoutWith]
    rw [mem_substGAbsListFanout_iff]
    exact ⟨A, hA, by simp [substGRegionAbsFanout?, hner, hnf, Ac]⟩
  have hAc_st : Ac.isStatic = true := by
    simp [Ac, substGRegionAbsOne, LLBCSharp.RegionAbs.isStatic,
      fanoutRegions_static_of_noImpStatic θ hnoImpStatic hregs]
  have hloan_c : Ac.containsLoanShr ℓ_s = true := by
    dsimp only [LLBCSharp.RegionAbs.containsLoanShr, GRegionAbs.containsLoanShr,
      Ac, substGRegionAbsOne, fanoutExtraVals] at hloan ⊢
    simp only [beq_self_eq_true, Bool.false_eq_true, ↓reduceIte, List.append_nil, List.any_map]
    have hfn : ((fun v => LLBCSharp.Val.containsLoanShr ℓ_s v) ∘
        substGValWith false (fun _ => 0) θ) = GVal.containsLoanShr ℓ_s := by
      funext v
      exact substGValWith_containsLoanShr_eq false (fun _ => 0) θ ℓ_s v
    rw [hfn]
    exact hloan
  exact .dropStaticShr hlook_c
    (by simpa [substGHoleFanout_insideBorrowedValue hclean] using hnotInBor)
    (by simpa [substGHoleFanout_insideAbs hclean] using hnotInAbs)
    hAc_mem hAc_st hloan_c hupd_c

theorem stateRelGen_dropStaticLoanShr_substFanout {E : Effect} {R : Type}
    {tps : List TyParamDecl} {fnRegs : List LLBC.RegionVar} {θ : TySubst}
    (hval : ValidTySubstMulti tps fnRegs θ)
    {Ω_l : GState} {A : GRegionAbs} {ℓ : LLBC.Loan} {v : GVal} {pre suf : List GVal}
    (hA : Ω_l.lookupAbs? A.absId = some A)
    (hnotImp : A.isImplicit = false)
    (hvals : A.vals = pre ++ [.loanShr ℓ v] ++ suf)
    (hnoBor : Ω_l.containsBorrowShrRes ℓ = false)
    (hdrop : v.isShrDropVal tps = true)
    (hfreshLoan : (Ω_l.updateAbsVals A.absId (pre ++ suf)).FreshLoan ℓ)
    (huniq : Ω_l.UniqueAbsAt A.absId)
    (hborHasLoan : ∀ ℓ', v.containsBorrowShrRes ℓ' = true → Ω_l.hasLiveLoanShr ℓ' = true)
    (k_r : ContITree E R) :
    LLBCSharp.StateRelITree
      (substGStateFanout tps θ Ω_l)
      (substGStateFanout tps θ (Ω_l.updateAbsVals A.absId (pre ++ suf))) k_r k_r := by
  have hner : A.isErased tps θ = false := by simp [GRegionAbs.isErased, hnotImp]
  have hnf : A.isFannedOut = false := by simp [GRegionAbs.isFannedOut, hnotImp]
  obtain ⟨Ac, hsubA, hupd_eq⟩ :=
    substGStateFanoutWith_updateAbsVals false (fun _ => 0) tps θ hA huniq hner (pre ++ suf)
  have hAc_eq : Ac = substGRegionAbsOne false (fun _ => 0) tps θ (mkFanoutMeta tps θ Ω_l.abs) A 0
      (A.fanoutRegions tps θ) none := by
    simp only [substGRegionAbsFanout?, hner, Bool.false_eq_true, ↓reduceIte, hnf,
      List.drop_succ_cons, List.drop_nil, List.cons.injEq, and_true] at hsubA
    exact hsubA.symm
  have hdrop_nil : Ac.vals.drop (A.vals.map (substGValWith false (fun _ => 0) θ)).length = [] := by
    rw [hAc_eq]; simp [substGRegionAbsOne, fanoutExtraVals]
  rw [hdrop_nil, List.append_nil, List.map_append] at hupd_eq
  have hAc_id : Ac.absId = fanoutAbsId A.absId 0 := by rw [hAc_eq]; rfl
  have hcnt_pos := GRegionAbs.fanoutCount_pos_of_not_erased (tps := tps) (θ := θ) hner
  have hfind : (substGStateFanout tps θ Ω_l).findAbs? Ac.absId = some Ac := by
    rw [hAc_id]
    have hf := substGStateFanoutWith_findAbs?_of_not_erased false (fun _ => 0) tps θ hA huniq hner hcnt_pos
    rw [hAc_eq]
    simpa [substGStateFanout, substGRegionAbsFanout?, hner, hnf] using hf
  have hAc_vals : Ac.vals = pre.map (substGValWith false (fun _ => 0) θ) ++
      [.loanShr ℓ (substGValWith false (fun _ => 0) θ v)] ++
      suf.map (substGValWith false (fun _ => 0) θ) := by
    rw [hAc_eq]; simp [substGRegionAbsOne, fanoutExtraVals, hvals, substGValWith]
  have hfresh_c := substGStateFanoutWith_freshLoan false (fun _ => 0) tps θ (fun h => by cases h) hfreshLoan
  dsimp only [substGStateFanout] at hfind ⊢
  rw [hupd_eq, ← hAc_id] at hfresh_c ⊢
  refine .absEndSharedLoanDrop hfind hAc_vals
    (substGStateFanoutWith_not_containsBorrowShrRes false (fun _ => 0) tps θ hnoBor)
    (substGValWith_isShrDropVal_multi false (fun _ => 0) hval hdrop)
    hfresh_c
    (hAc_id ▸ substGStateFanoutWith_uniqueAbsAt false (fun _ => 0) tps θ huniq 0) ?_
  intro ℓ' hℓ'
  rw [substGValWith_containsBorrowShrRes] at hℓ'
  exact substGStateFanoutWith_containsLoanShr_of_hasLiveLoanShr false (fun _ => 0) tps θ
    (hborHasLoan ℓ' hℓ')

theorem stateRelGen_clearStaticAbs_substFanout {E : Effect} {R : Type}
    (tps : List TyParamDecl) (θ : TySubst)
    {Ω_l : GState} {A : GRegionAbs}
    (hA : Ω_l.lookupAbs? A.absId = some A)
    (hnotImp : A.isImplicit = false)
    (hempty : A.vals = [] ∧ A.projs = [])
    (hwaits : A.waitsOn = [])
    (hnoWaiter : ∀ C ∈ Ω_l.abs, A.absId ∉ C.waitsOn)
    (hnoEdgeOut : ∀ C ∈ Ω_l.abs, C.absId ≠ A.absId → A.absId ∉ C.edgeOutIds)
    (huniq : Ω_l.UniqueAbsAt A.absId)
    (hadj : PipePairsAdjacent Ω_l.abs)
    (k_r : ContITree E R) :
    LLBCSharp.StateRelITree (substGStateFanout tps θ Ω_l)
      (substGStateFanout tps θ (Ω_l.removeAbs A.absId)) k_r k_r := by
  have hner : A.isErased tps θ = false := by simp [GRegionAbs.isErased, hnotImp]
  have hnf : A.isFannedOut = false := by simp [GRegionAbs.isFannedOut, hnotImp]
  have hids : A.fanoutIds tps θ = [fanoutAbsId A.absId 0] := by
    simp [GRegionAbs.fanoutIds, GRegionAbs.fanoutCount, hner, hnf]
  have hrem := substGStateFanoutWith_removeAbs_of_not_erased false (fun _ => 0) tps θ
    hA huniq hnoEdgeOut (fun C hC _ => hnoWaiter C hC) hadj
  rw [hids, List.foldl_cons, List.foldl_nil] at hrem
  let Ac := substGRegionAbsOne false (fun _ => 0) tps θ (mkFanoutMeta tps θ Ω_l.abs) A 0
    (A.fanoutRegions tps θ) none
  have hAc_id : Ac.absId = fanoutAbsId A.absId 0 := rfl
  have hcnt_pos := GRegionAbs.fanoutCount_pos_of_not_erased (tps := tps) (θ := θ) hner
  have hfind : (substGStateFanout tps θ Ω_l).findAbs? Ac.absId = some Ac := by
    have hf := substGStateFanoutWith_findAbs?_of_not_erased false (fun _ => 0) tps θ hA huniq hner hcnt_pos
    simpa [substGStateFanout, substGRegionAbsFanout?, hner, hnf, Ac, hAc_id] using hf
  have hAc_empty : Ac.vals = [] ∧ Ac.projs = [] := by
    simp [Ac, substGRegionAbsOne, fanoutExtraVals, fanoutMappedProjs, hempty.1, hempty.2]
  have hAc_waits : Ac.waitsOn = [] := by simp [Ac, substGRegionAbsOne, hwaits]
  have hnoWaiter_c : ∀ C ∈ (substGStateFanout tps θ Ω_l).abs, Ac.absId ∉ C.waitsOn := by
    intro C hC hin
    have hself := substGStateFanoutWith_removeWaitsOnAll_eq_self false (fun _ => 0) tps θ hnoWaiter 0
    have hBc_map := congrArg LLBCSharp.State.abs hself
    dsimp only [LLBCSharp.State.removeWaitsOnAll] at hBc_map
    have hmem_map : ∀ {α : Type} {f : α → α} {xs : List α}, xs.map f = xs → ∀ x ∈ xs, f x = x := by
      intro α f xs hm x hx
      induction xs with
      | nil => cases hx
      | cons y ys ih =>
        simp only [List.map_cons, List.cons.injEq] at hm
        rcases List.mem_cons.mp hx with rfl | hy
        · exact hm.1
        · exact ih hm.2 hy
    have hCeq := hmem_map hBc_map C hC
    have hflt : C.waitsOn.filter (· != fanoutAbsId A.absId 0) = C.waitsOn :=
      congrArg LLBCSharp.RegionAbs.waitsOn hCeq
    rw [hAc_id, ← hflt, List.mem_filter] at hin
    simp at hin
  dsimp only [substGStateFanout] at hfind hnoWaiter_c ⊢
  rw [hrem, ← hAc_id]
  exact .clearAbs hfind hAc_empty hAc_waits hnoWaiter_c
    (hAc_id ▸ substGStateFanoutWith_uniqueAbsAt false (fun _ => 0) tps θ huniq 0)

theorem stateRelGen_introEmptyAbs_substFanout {E : Effect} {R : Type}
    {tps : List TyParamDecl} {fnRegs : List LLBC.RegionVar} {θ : TySubst}
    (hval : ValidTySubstMulti tps fnRegs θ)
    {Ω_l : GState} {absId : LLBCSharp.AbsId} {regions : List LLBC.RegionVar}
    (hfresh : Ω_l.FreshAbsId absId)
    (hnoDangling : ∀ C ∈ Ω_l.abs, absId ∉ C.waitsOn ∧ absId ∉ C.edgeOutIds)
    (hstaticReg : (!regions.contains LLBCSharp.staticRegion ||
      (regions == [LLBCSharp.staticRegion] &&
        tps.all (fun tp => tp.implicitRegion != some LLBCSharp.staticRegion))) = true)
    (k_r : ContITree E R) :
    LLBCSharp.StateRelITree
      (substGStateFanout tps θ Ω_l)
      (substGStateFanout tps θ (Ω_l.pushAbs { absId := absId, regions := regions, vals := [] }))
      k_r (fun ρ => k_r (ρ.setBack (fanoutAbsId absId 0) (fun _ => .ret []))) := by
  let A : GRegionAbs := { absId := absId, regions := regions, vals := [] }
  have hpush := substGStateFanoutWith_pushAbsList false (fun _ => 0) tps θ
    (Ω := Ω_l) (As := [A])
    (fun B hB C hC => by simp only [List.mem_singleton] at hC; subst hC; exact (hnoDangling B hB).1)
    (fun B hB C hC => by simp only [List.mem_singleton] at hC; subst hC; exact (hnoDangling B hB).2)
    (fun _ _ C hC hw => by simp only [List.mem_singleton] at hC; subst hC; cases hw)
    (fun _ _ C hC he => by simp only [List.mem_singleton] at hC; subst hC; cases he)
    (fun B _ C hC => by simp only [List.mem_singleton] at hC; subst hC; simp [isFanoutPipeMainPair, GRegionAbs.isFannedOut, A])
  have hsubA : substGAbsListFanout false (fun _ => 0) tps θ [A] =
      [{ absId := fanoutAbsId absId 0, regions := A.fanoutRegions tps θ, vals := [] }] := by
    simp [substGAbsListFanout, substGAbsListFanoutAux, substGRegionAbsFanout?,
      GRegionAbs.isErased, GRegionAbs.isFannedOut, substGRegionAbsOne, fanoutExtraVals,
      fanoutMappedProjs, A]
  rw [hsubA] at hpush
  dsimp only [substGStateFanout, GState.pushAbs, GState.pushAbsList,
    LLBCSharp.State.pushAbs, LLBCSharp.State.pushAbsList] at hpush ⊢
  rw [hpush]
  have hstaticReg_c : (!(A.fanoutRegions tps θ).contains LLBCSharp.staticRegion ||
      A.fanoutRegions tps θ == [LLBCSharp.staticRegion]) = true := by
    simp only [Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq] at hstaticReg ⊢
    rcases hstaticReg with hno | ⟨hregs_eq, hnoImp⟩
    · exact Or.inl (fanoutRegions_containsStatic_false (fun _ htp => hval.not_containsStatic htp) hno)
    · exact Or.inr (fanoutRegions_static_of_noImpStatic θ hnoImp hregs_eq)
  exact .introEmptyAbs (substGStateFanoutWith_freshAbsId false (fun _ => 0) tps θ hfresh 0) hstaticReg_c

theorem stateRelGen_substFanout {E : Effect} {R : Type}
    {tps : List TyParamDecl} {fnRegs : List LLBC.RegionVar} {θ : TySubst}
    (hval : ValidTySubstMulti tps fnRegs θ)
    (himp_uniq : ∀ tp ∈ tps, ∀ tp' ∈ tps, tp'.id ≠ tp.id →
      tp.implicitRegion.isSome → tp'.implicitRegion ≠ tp.implicitRegion)
    (htoAbs_cb : ∀ {v' : GVal} {As' : List GRegionAbs},
      ToAbsGen tps v' As' →
      (∀ A ∈ As', A.isImplicit = false) →
      LLBCSharp.ToAbs (substGValWith false (fun _ => 0) θ v')
        (substGAbsListFanout false (fun _ => 0) tps θ As')) :
    ∀ {Ω_l Ω_r : GState} (d : StateRelGen tps Ω_l Ω_r),
      ErasedAbsEmptyVals tps θ Ω_l →
      PipePairsAdjacent Ω_l.abs →
      d.validFanout tps θ →
      ∀ (k_r : ContITree E R),
        LLBCSharp.StateRelITree
          (substGStateFanout tps θ Ω_l)
          (substGStateFanout tps θ Ω_r)
          k_r (synthStateRelGenITreeFanout tps θ d k_r)
  | _, _, .refl _, _, _, _, k_r => .refl _ k_r
  | _, _, .trans h₀₁ h₁₂, her, hadj, hvalid, k_r =>
    .trans
      (stateRelGen_substFanout hval himp_uniq htoAbs_cb h₀₁ her hadj hvalid.1
        (synthStateRelGenITreeFanout tps θ h₁₂ k_r))
      (stateRelGen_substFanout hval himp_uniq htoAbs_cb h₁₂
        (stateRelGen_erasedAbsEmptyVals_fan h₀₁ her)
        (stateRelGen_pipePairsAdjacent_fan h₀₁ hadj hvalid.1)
        hvalid.2 k_r)
  | _, _, .toSymbolic hlook hna hplain hfresh hupd hsize hty huniq, her, _, _, k_r =>
    stateRelGen_toSymbolic_substFanout tps θ her hlook hna hplain hfresh hupd hty hsize huniq k_r
  | _, _, .moveValue hlook hnoOuter hnb hna hupd hfresh hsize hnbot hty, her, _, _, k_r =>
    stateRelGen_moveValue_substFanout tps θ her hlook hnoOuter hnb hna hupd hfresh hsize hnbot hty k_r
  | _, _, .toAbs hlook htoAbs hnodup hfresh, _, _, hvalid, k_r =>
    stateRelGen_toAbs_substFanout hval himp_uniq hlook htoAbs hnodup hfresh
      hvalid.1 htoAbs_cb hvalid.2.1 hvalid.2.2.1 hvalid.2.2.2.1 hvalid.2.2.2.2.1
      hvalid.2.2.2.2.2.1 hvalid.2.2.2.2.2.2 k_r
  | _, _, .toAbsSymB hlook hfresh hreg hflat hforget hregs hnoStaticReg hnoStaticTy, _, _, hvalid, k_r =>
    stateRelGen_toAbsSymB_substFanout hval himp_uniq hlook hfresh hreg hflat hforget hregs
      hnoStaticReg hnoStaticTy
      hvalid.1 hvalid.2.1 hvalid.2.2.1 hvalid.2.2.2.1 hvalid.2.2.2.2 k_r
  | _, _, .substSymBAt _ σ_new σ_old _ hlook hna hfresh hunique hprojsTy hnr, her, _, _, k_r =>
    stateRelGen_substSymBAt_substFanout hval himp_uniq σ_new σ_old her hlook hna hfresh hunique hprojsTy hnr k_r
  | _, _, .substLoan ℓ_new ℓ_old hfresh _, _, _, hvalid, k_r =>
    stateRelGen_substLoan_substFanout tps θ ℓ_new ℓ_old hfresh hvalid k_r
  | Ω_l, _, .reborrowMutBorrow hlook hfreshLoan hupd hfreshAnon hsize hty _ hns hna, her, _, _, k_r =>
    stateRelGen_reborrowMutBorrow_substFanout tps θ her hlook hfreshLoan hupd hfreshAnon hsize hty
      (GHole.uniqueAbsIn_of_insideAbs_false Ω_l hna) hns hna k_r
  | _, _, .mergeAbs hA₀ hA₁ hne hmerge huniq₀ huniq₁ hfreshAbs .., _, hadj, hvalid, k_r =>
    stateRelGen_mergeAbs_substFanout tps θ hA₀ hA₁ hne hmerge huniq₀ huniq₁ hfreshAbs hadj hvalid k_r
  | _, _, .mergeAbsWaits hA₀ hA₁ hne hmerge huniq₀ huniq₁ hfreshAbs .., _, hadj, hvalid, k_r =>
    stateRelGen_mergeAbsWaits_substFanout tps θ hA₀ hA₁ hne hmerge huniq₀ huniq₁ hfreshAbs hadj hvalid.1 k_r
  | _, _, .mergeParentChildWaits hA₀ hA₁ hne _ _ _ _ hmerge huniq₀ huniq₁ hfreshAbs .., _, hadj, hvalid, k_r =>
    stateRelGen_mergeParentChildWaits_substFanout tps θ hA₀ hA₁ hne hmerge huniq₀ huniq₁ hfreshAbs hadj hvalid.1 k_r
  | _, _, .absPerm hA hperm huniq, her, _, _, k_r =>
    stateRelGen_absPerm_substFanout tps θ her hA hperm huniq k_r
  | _, _, .absPermProjs hA hperm _ huniq, _, _, hvalid, k_r =>
    stateRelGen_absPermProjs_substFanout tps θ hA hperm huniq hvalid k_r
  | _, _, .absClearValue hA hclear hvals huniq, her, _, _, k_r =>
    stateRelGen_absClearValue_substFanout tps θ her hA hclear hvals huniq k_r
  | _, _, .absTaintNoPureShr hA hfalse hnoPureWaiter huniq hnotStatic, _, _, _, k_r =>
    stateRelGen_absTaintNoPureShr_substFanout tps θ (fun _ htp => hval.not_containsStatic htp)
      hA hfalse hnoPureWaiter huniq hnotStatic k_r
  | _, _, .dropStaticMut hlook hnb hna hplain hA hnotImp hregs hnoImp hloan hnoBor hnr hupd,
      her, _, _, k_r =>
    stateRelGen_dropStaticMut_substFanout hval her hlook hnb hna hplain hA hnotImp hregs
      hnoImp hloan hnoBor hnr hupd k_r
  | _, _, .dropStaticLoanMut hA hnotImp hregs hprojs hnoImp hvals hnoBor hfresh huniq,
      _, _, _, k_r =>
    stateRelGen_dropStaticLoanMut_substFanout tps θ hA hnotImp hregs hprojs hnoImp
      hvals hnoBor hfresh huniq k_r
  | _, _, .dropStaticShr hlook hnb hna hA hnotImp hregs hnoImp hloan hupd, her, _, _, k_r =>
    stateRelGen_dropStaticShr_substFanout tps θ her hlook hnb hna hA hnotImp hregs hnoImp hloan hupd k_r
  | _, _, .dropStaticLoanShr hA hnotImp _ _ _ hvals hnoBor hdrop hfresh huniq hborHasLoan,
      _, _, _, k_r =>
    stateRelGen_dropStaticLoanShr_substFanout hval hA hnotImp hvals hnoBor hdrop hfresh huniq
      hborHasLoan k_r
  | _, _, .clearStaticAbs hA hnotImp _ _ hempty hwaits hnoWaiter hnoEdgeOut huniq,
      _, hadj, _, k_r =>
    stateRelGen_clearStaticAbs_substFanout tps θ hA hnotImp hempty hwaits hnoWaiter hnoEdgeOut huniq hadj k_r
  | _, _, .introEmptyAbs hfresh hnoDangling hstaticReg, _, _, _, k_r =>
    stateRelGen_introEmptyAbs_substFanout hval hfresh hnoDangling hstaticReg k_r

def JoinStateGen.leftFan {tps : List TyParamDecl} {r : LLBCSharp.Outcome} {Ω₀ Ω₁ Ω_j : GState} :
    JoinStateGen tps (r, Ω₀) (r, Ω₁) (r, Ω_j) → StateRelGen tps Ω₀ Ω_j
  | .mk h₀ _ => h₀

def JoinStateGen.rightFan {tps : List TyParamDecl} {r : LLBCSharp.Outcome} {Ω₀ Ω₁ Ω_j : GState} :
    JoinStateGen tps (r, Ω₀) (r, Ω₁) (r, Ω_j) → StateRelGen tps Ω₁ Ω_j
  | .mk _ h₁ => h₁

theorem joinStateGen_substFanout {E : Effect} {R : Type}
    {tps : List TyParamDecl} {fnRegs : List LLBC.RegionVar} {θ : TySubst}
    (hval : ValidTySubstMulti tps fnRegs θ)
    (himp_uniq : ∀ tp ∈ tps, ∀ tp' ∈ tps, tp'.id ≠ tp.id →
      tp.implicitRegion.isSome → tp'.implicitRegion ≠ tp.implicitRegion)
    (htoAbs_cb : ∀ {v' : GVal} {As' : List GRegionAbs},
      ToAbsGen tps v' As' →
      (∀ A ∈ As', A.isImplicit = false) →
      LLBCSharp.ToAbs (substGValWith false (fun _ => 0) θ v')
        (substGAbsListFanout false (fun _ => 0) tps θ As'))
    {r : LLBCSharp.Outcome} {Ω₀ Ω₁ Ω_j : GState}
    (j : JoinStateGen tps (r, Ω₀) (r, Ω₁) (r, Ω_j))
    (her₀ : ErasedAbsEmptyVals tps θ Ω₀) (her₁ : ErasedAbsEmptyVals tps θ Ω₁)
    (hadj₀ : PipePairsAdjacent Ω₀.abs) (hadj₁ : PipePairsAdjacent Ω₁.abs)
    (hvalid₀ : j.leftFan.validFanout tps θ) (hvalid₁ : j.rightFan.validFanout tps θ)
    (k_j : ContITree E R) :
    LLBCSharp.StateRelITree (substGStateFanout tps θ Ω₀) (substGStateFanout tps θ Ω_j)
        k_j (synthStateRelGenITreeFanout tps θ j.leftFan k_j) ∧
      LLBCSharp.StateRelITree (substGStateFanout tps θ Ω₁) (substGStateFanout tps θ Ω_j)
        k_j (synthStateRelGenITreeFanout tps θ j.rightFan k_j) := by
  cases j with
  | mk h₀ h₁ =>
    exact ⟨stateRelGen_substFanout hval himp_uniq htoAbs_cb h₀ her₀ hadj₀ hvalid₀ k_j,
           stateRelGen_substFanout hval himp_uniq htoAbs_cb h₁ her₁ hadj₁ hvalid₁ k_j⟩

end LeanDev.LLBCSharp.Generic