import LeanDev.LLBCSharp.Generic.SubstGInstSigFanoutTop

/-!
# Multi-Region Fan-Out Substitution for `GInstSig` — Top Lowering (`Generic/SubstGInstSigFanoutFinal.lean`)

Stage 3b-3 Wave 2 Track 2C completion of `SubstGInstSigFanoutTop.lean`:
1. `gInstSig_erasedAbsEmptyVals_fanout`: preserves `ErasedAbsEmptyVals tps θ Ω` across `GInstSig`.
2. `gInstSig_substGStateFanout_pushAbsList`: commutes `substGStateFanout` with `Ω.pushAbsList newAbs`.
3. `buildCallAbsList_substGAbsListFanout_flat` & `buildCallAbsList_substGAbsListFanout_dag`:
   lowers `buildCallAbsList` via `substGAbsListFanout` with paired `(pipe, main)` interleaving to
   flat `(absIds_c.zip regions_c).map ...` (when `nestedInnerRegionsDagOf = []`) and
   `LLBCSharp.buildDagAbsList` (when `nestedInnerRegionsDagOf ≠ []`).
4. `gInstSig_substFanout`: lowers `GInstSig` to `LLBCSharp.InstSig.mk` (flat) /
   `LLBCSharp.InstSigDag.mk` (DAG), preserving `A.noPureShr` and `A.childOutTys = []`,
   plus `taintAllNoPureShr` floor-lifting lemmas matching `callee.hasMutSignature || !callee.isPureShrCallee`.
-/

namespace LeanDev.LLBCSharp.Generic

open LeanDev.LLBCSharp

namespace SubstGInstSigFanout

section TopLowering

/-! ## Section 1: `gInstSig_erasedAbsEmptyVals_fanout` & List/Zip Infrastructure -/

private theorem wellTypedArgDag_mono_regions {Ω : LLBCSharp.State} {R₁ R₂ : List LLBC.RegionVar}
    (hsub : ∀ r ∈ R₁, r ∈ R₂) :
    ∀ {allowAny : Bool} {v : LLBCSharp.Val} {τ : LLBCSharp.Ty},
      LLBCSharp.WellTypedArgDag Ω R₁ allowAny v τ →
      LLBCSharp.WellTypedArgDag Ω R₂ allowAny v τ := by
  intro allowAny v τ hw
  induction hw with
  | symbolic hnb hp hsz hty => exact .symbolic hnb hp hsz hty
  | pair _ _ ih₀ ih₁ => exact .pair ih₀ ih₁
  | sumLeft _ heq ih => exact .sumLeft ih heq
  | sumRight _ heq ih => exact .sumRight ih heq
  | shared hm hnb hl hp hsz hty => exact .shared (hsub _ hm) hnb hl hp hsz hty
  | sharedOpaque hm hb hf hl heq₁ heq₂ hnr hnt =>
    exact .sharedOpaque (hsub _ hm) hb hf hl heq₁ heq₂ hnr hnt
  | sharedNested hm hb hu hl _ heq ih =>
    exact .sharedNested (hsub _ hm) hb hu hl ih heq
  | «mut» hm hnb hp hsz hty => exact .mut (hsub _ hm) hnb hp hsz hty
  | mutNested hm hb hs hns _ ih => exact .mutNested (hsub _ hm) hb hs hns ih
  | symProj hb hf hr heq hh hnr hnp =>
    exact .symProj hb hf (fun r hcr => hsub r (hr r hcr)) heq hh hnr hnp
  | symProjInner hb hs hr heq hnr hnp =>
    exact .symProjInner hb hs (fun r hcr => hsub r (hr r hcr)) heq hnr hnp
  | staticShared hnb hinStatic hl hp hsz hty hnr => exact .staticShared hnb hinStatic hl hp hsz hty hnr
  | staticMut hnb hA hst hl hp hsz hty hnr => exact .staticMut hnb hA hst hl hp hsz hty hnr

private theorem wellTypedArgsDag_mono_regions {Ω : LLBCSharp.State} {R₁ R₂ : List LLBC.RegionVar}
    (hsub : ∀ r ∈ R₁, r ∈ R₂) :
    ∀ {vs : List LLBCSharp.Val} {τs : List LLBCSharp.Ty},
      LLBCSharp.WellTypedArgsDag Ω R₁ vs τs →
      LLBCSharp.WellTypedArgsDag Ω R₂ vs τs
  | _, _, .nil => .nil
  | _, _, .cons hh ht =>
    .cons (wellTypedArgDag_mono_regions hsub hh) (wellTypedArgsDag_mono_regions hsub ht)

private theorem nestedArgMutOrderOkDag_mono_regions {R₁ R₂ : List LLBC.RegionVar}
    (hsub : ∀ c ∈ R₂, c ∈ R₁) {vs : List LLBCSharp.Val} {τs : List LLBCSharp.Ty}
    (h : LLBCSharp.nestedArgMutOrderOkDag R₁ vs τs = true) :
    LLBCSharp.nestedArgMutOrderOkDag R₂ vs τs = true := by
  dsimp only [LLBCSharp.nestedArgMutOrderOkDag] at h ⊢
  rw [List.all_eq_true] at h ⊢
  exact fun c hc => h c (hsub c hc)

private theorem projInputGen_mapRegion_nil_empty {tps : List TyParamDecl} {θ : TySubst}
    {r : LLBC.RegionVar} (hnil : mapRegion tps θ r = []) :
    ∀ {v : GVal} {τ : GTy} {vs_out : List GVal} {ms ps : List GAbsProj},
      ProjInputGen tps r v τ vs_out ms ps →
      (∀ ρ ∈ τ.allExplicitRegions, ExplicitRegScoped tps θ ρ) →
      vs_out = [] ∧
      (∀ p ∈ ms, substGAbsProj? tps θ p = none) ∧
      (∀ p ∈ ps, substGAbsProj? tps θ p = none)
  | _, _, _, _, _, .ignore _, _ =>
    ⟨rfl, fun _ h => False.elim (List.not_mem_nil h), fun _ h => False.elim (List.not_mem_nil h)⟩
  | _, _, _, _, _, .pair h₀ h₁, hexp => by
    simp only [GTy.allExplicitRegions, List.mem_append] at hexp
    have r₀ := projInputGen_mapRegion_nil_empty hnil h₀ (fun ρ hρ => hexp ρ (Or.inl hρ))
    have r₁ := projInputGen_mapRegion_nil_empty hnil h₁ (fun ρ hρ => hexp ρ (Or.inr hρ))
    exact ⟨by simp [r₀.1, r₁.1],
      fun p hp => (List.mem_append.mp hp).elim (r₀.2.1 p) (r₁.2.1 p),
      fun p hp => (List.mem_append.mp hp).elim (r₀.2.2 p) (r₁.2.2 p)⟩
  | _, _, _, _, _, .sumLeft hinner _ _, hexp => by
    simp only [GTy.allExplicitRegions, List.mem_append] at hexp
    exact projInputGen_mapRegion_nil_empty hnil hinner (fun ρ hρ => hexp ρ (Or.inl hρ))
  | _, _, _, _, _, .sumRight hinner _ _, hexp => by
    simp only [GTy.allExplicitRegions, List.mem_append] at hexp
    exact projInputGen_mapRegion_nil_empty hnil hinner (fun ρ hρ => hexp ρ (Or.inr hρ))
  | _, _, _, _, _, .shared _, hexp => by
    exfalso
    have hmr := (hexp r List.mem_cons_self).mapRegion_eq
    rw [hmr] at hnil; cases hnil
  | _, _, _, _, _, .mutPlain _ _, hexp => by
    exfalso
    have hmr := (hexp r List.mem_cons_self).mapRegion_eq
    rw [hmr] at hnil; cases hnil
  | _, _, _, _, _, .mutNested (ρ' := ρ') (τ_in := τ_in) _ _ _ hinner, hexp => by
    simp only [GTy.allExplicitRegions, List.mem_cons] at hexp
    have ih := projInputGen_mapRegion_nil_empty hnil hinner (fun ρ hρ => hexp ρ (Or.inr hρ))
    have hne : r ≠ ρ' := fun heq => by
      subst heq
      have hmr := (hexp r (Or.inl rfl)).mapRegion_eq
      rw [hmr] at hnil; cases hnil
    have hbeq : (r == ρ') = false := beq_false_of_ne hne
    have hbne : (r != ρ') = true := by simp [bne, hbeq]
    refine ⟨by simp [hbeq, ih.1], fun p hp => ?_, fun p hp => ?_⟩
    · simp only [hbeq, Bool.false_eq_true, ↓reduceIte] at hp; exact ih.2.1 p hp
    · simp only [hbne, Bool.true_and] at hp
      split at hp
      · simp only [List.singleton_append, List.mem_cons] at hp
        rcases hp with rfl | hp'
        · simp [substGAbsProj?, hnil]
        · exact ih.2.2 p hp'
      · cases hp
  | _, _, _, _, _, .symProj _ _ _ _, _ =>
    ⟨rfl, fun p hp => by
        rw [List.mem_singleton] at hp; subst hp; simp [substGAbsProj?, hnil],
      fun _ h => False.elim (List.not_mem_nil h)⟩

private theorem projInputsGen_mapRegion_nil_empty {tps : List TyParamDecl} {θ : TySubst}
    {r : LLBC.RegionVar} (hnil : mapRegion tps θ r = []) :
    ∀ {vs : List GVal} {τs : List GTy} {vs_out : List GVal} {ms ps : List GAbsProj},
      ProjInputsGen tps r vs τs vs_out ms ps →
      (∀ τ ∈ τs, ∀ ρ ∈ τ.allExplicitRegions, ExplicitRegScoped tps θ ρ) →
      vs_out = [] ∧
      (∀ p ∈ ms, substGAbsProj? tps θ p = none) ∧
      (∀ p ∈ ps, substGAbsProj? tps θ p = none)
  | [], [], _, _, _, .nil, _ =>
    ⟨rfl, fun _ h => False.elim (List.not_mem_nil h), fun _ h => False.elim (List.not_mem_nil h)⟩
  | _ :: _, τ :: _, _, _, _, .cons hh ht, hexp => by
    have rh := projInputGen_mapRegion_nil_empty hnil hh (hexp τ List.mem_cons_self)
    have rt := projInputsGen_mapRegion_nil_empty hnil ht (fun τ' hτ' => hexp τ' (List.mem_cons_of_mem _ hτ'))
    exact ⟨by simp [rh.1, rt.1],
      fun p hp => (List.mem_append.mp hp).elim (rh.2.1 p) (rt.2.1 p),
      fun p hp => (List.mem_append.mp hp).elim (rh.2.2 p) (rt.2.2 p)⟩

private theorem projOutputGen_mapRegion_nil_empty {tps : List TyParamDecl} {θ : TySubst}
    {Ω : GState} {r : LLBC.RegionVar} (hnil : mapRegion tps θ r = []) :
    ∀ {τ : GTy} {v : GVal}
      {A : LLBC.RegionVar → List GVal × List GAbsProj} {P M : LLBC.RegionVar → List GAbsProj},
      ProjOutputGen tps Ω τ v A P M →
      (∀ ρ ∈ τ.allExplicitRegions, ExplicitRegScoped tps θ ρ) →
      (A r).1 = [] ∧
      (∀ p ∈ (A r).2, substGAbsProj? tps θ p = none) ∧
      (∀ p ∈ P r, substGAbsProj? tps θ p = none) ∧
      (∀ p ∈ M r, substGAbsProj? tps θ p = none)
  | _, _, _, _, _, .symbolic _ _, _ =>
    ⟨rfl, fun _ h => False.elim (List.not_mem_nil h),
      fun _ h => False.elim (List.not_mem_nil h), fun _ h => False.elim (List.not_mem_nil h)⟩
  | _, _, _, _, _, .pair h₀ h₁ _, hexp => by
    simp only [GTy.allExplicitRegions, List.mem_append] at hexp
    have r₀ := projOutputGen_mapRegion_nil_empty hnil h₀ (fun ρ hρ => hexp ρ (Or.inl hρ))
    have r₁ := projOutputGen_mapRegion_nil_empty hnil h₁ (fun ρ hρ => hexp ρ (Or.inr hρ))
    exact ⟨by simp [r₀.1, r₁.1],
      fun p hp => (List.mem_append.mp hp).elim (r₀.2.1 p) (r₁.2.1 p),
      fun p hp => (List.mem_append.mp hp).elim (r₀.2.2.1 p) (r₁.2.2.1 p),
      fun p hp => (List.mem_append.mp hp).elim (r₀.2.2.2 p) (r₁.2.2.2 p)⟩
  | _, _, _, _, _, .shared (ρ := ρ) _ _ _, hexp => by
    have hne : r ≠ ρ := fun heq => by
      subst heq; have hmr := (hexp r List.mem_cons_self).mapRegion_eq; rw [hmr] at hnil; cases hnil
    exact ⟨by simp [beq_false_of_ne hne], fun _ h => False.elim (List.not_mem_nil h),
      fun _ h => False.elim (List.not_mem_nil h), fun _ h => False.elim (List.not_mem_nil h)⟩
  | _, _, _, _, _, .mutPlain (ρ := ρ) _ _ _, hexp => by
    have hne : r ≠ ρ := fun heq => by
      subst heq; have hmr := (hexp r List.mem_cons_self).mapRegion_eq; rw [hmr] at hnil; cases hnil
    exact ⟨by simp [beq_false_of_ne hne], fun _ h => False.elim (List.not_mem_nil h),
      fun _ h => False.elim (List.not_mem_nil h), fun _ h => False.elim (List.not_mem_nil h)⟩
  | _, _, _, _, _, .mutNestedTvar (ρ := ρ) (r_tp := r_tp) _ _ _ _ _ _, hexp => by
    have hne : r ≠ ρ := fun heq => by
      subst heq; have hmr := (hexp r List.mem_cons_self).mapRegion_eq; rw [hmr] at hnil; cases hnil
    refine ⟨by simp [beq_false_of_ne hne], fun _ h => False.elim (List.not_mem_nil h), fun p hp => ?_, fun p hp => ?_⟩
    · dsimp only at hp; split at hp
      · next heq =>
        have hreq : r = r_tp := beq_iff_eq.mp heq
        subst hreq; rw [List.mem_singleton] at hp; subst hp; simp [substGAbsProj?, hnil]
      · cases hp
    · dsimp only at hp; split at hp
      · next heq =>
        have hreq : r = r_tp := beq_iff_eq.mp heq
        subst hreq; rw [List.mem_singleton] at hp; subst hp; simp [substGAbsProj?, hnil]
      · cases hp
  | _, _, _, _, _, .symProjTvar (r_tp := r_tp) _ _ _ _, _ => by
    refine ⟨rfl, fun _ h => False.elim (List.not_mem_nil h),
      fun _ h => False.elim (List.not_mem_nil h), fun p hp => ?_⟩
    dsimp only at hp; split at hp
    · next heq =>
      have hreq : r = r_tp := beq_iff_eq.mp heq
      subst hreq; rw [List.mem_singleton] at hp; subst hp; simp [substGAbsProj?, hnil]
    · cases hp
  | _, _, _, _, _, .symProjAdt (s := s) _ _ _, _ => by
    refine ⟨rfl, fun p hp => ?_,
      fun _ h => False.elim (List.not_mem_nil h), fun _ h => False.elim (List.not_mem_nil h)⟩
    dsimp only at hp; split at hp
    · rw [List.mem_singleton] at hp; subst hp; simp [substGAbsProj?, hnil]
    · cases hp

/-- Preserve `ErasedAbsEmptyVals` across generic `GInstSig` under arbitrary `θ` (fan-out safe). -/
theorem gInstSig_erasedAbsEmptyVals_fanout {tps : List TyParamDecl} {θ : TySubst}
    {sig : GFunSig} {tyInst : TyVar → GTy} {regMap : LLBC.RegionVar → LLBC.RegionVar}
    {Ω : GState} {argVals : List GVal} {retVal : GVal} {newAbs : List GRegionAbs} {Ω' : GState}
    (hsig : GInstSig tps sig tyInst regMap Ω argVals retVal newAbs Ω')
    (her : ErasedAbsEmptyVals tps θ Ω)
    (hp_exp : ∀ τ ∈ sig.params.map (fun (_, τ) => mapRegionsGTy regMap (substGTyGen tyInst τ)),
      ∀ ρ ∈ τ.allExplicitRegions, ExplicitRegScoped tps θ ρ)
    (hr_exp : ∀ ρ ∈ (mapRegionsGTy regMap (substGTyGen tyInst sig.retTy)).allExplicitRegions,
      ExplicitRegScoped tps θ ρ) :
    ErasedAbsEmptyVals tps θ Ω' := by
  cases hsig
  next paramTys retTy _ _ _ A_in_vals A_in_projs P_in A_out P_out M_out staticId
      hparamTys hretTy _ _ _ _ _ _ _ hin hout _ _ _ _ _ _ _ _ hnewAbs hΩ' _ _ _ _ _ =>
    subst hparamTys hretTy hΩ' hnewAbs
    intro B hB hBer
    simp only [GState.pushAbsList, List.mem_append] at hB
    rcases hB with hB | (hB | hB)
    · exact her B hB hBer
    · dsimp only [buildCallAbsList] at hB
      rw [List.mem_flatMap] at hB
      rcases hB with ⟨r, hr, hmem⟩
      obtain ⟨hpi⟩ := hin r hr
      have he_r : (mapRegion tps θ r).isEmpty = true := by
        split at hmem <;> simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
        · subst hmem
          dsimp only [GRegionAbs.isErased] at hBer
          simp only [Bool.and_eq_true, List.flatMap_cons, List.flatMap_nil, List.append_nil] at hBer
          exact hBer.2
        · rcases hmem with rfl | rfl <;>
          · dsimp only [GRegionAbs.isErased] at hBer
            simp only [Bool.and_eq_true, List.flatMap_cons, List.flatMap_nil, List.append_nil] at hBer
            exact hBer.2
      have hnil : mapRegion tps θ r = [] := by
        cases hmr : mapRegion tps θ r
        · rfl
        · rw [hmr] at he_r; cases he_r
      obtain ⟨hinv, hinm, hinp⟩ := projInputsGen_mapRegion_nil_empty hnil hpi hp_exp
      obtain ⟨houtv, houtm, houtp, houtm'⟩ := projOutputGen_mapRegion_nil_empty hnil hout hr_exp
      split at hmem <;> simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
      · subst hmem
        refine ⟨by simp [hinv, houtv], fun p hp => ?_⟩
        simp only [List.mem_append] at hp
        rcases hp with (h | h) | h
        · exact hinm p h
        · exact houtm p h
        · exact houtm' p h
      · rcases hmem with rfl | rfl
        · refine ⟨rfl, fun p hp => ?_⟩
          rcases List.mem_append.mp hp with h | h
          · exact hinp p h
          · exact houtp p h
        · refine ⟨by simp [hinv, houtv], fun p hp => ?_⟩
          simp only [List.mem_append] at hp
          rcases hp with (h | h) | h
          · exact hinm p h
          · exact houtm p h
          · exact houtm' p h
    · obtain ⟨_, rfl⟩ := mem_mkStaticOutGAbs hB
      simp [GRegionAbs.isErased] at hBer

private theorem find?_zip_fst_eq {α β : Type _} [BEq β] [LawfulBEq β] :
    ∀ {xs : List α} {ys : List β}, xs.length = ys.length → ys.Nodup →
      ∀ {y : β}, y ∈ ys →
        ∃ x ∈ xs, (xs.zip ys).find? (fun p => p.2 == y) = some (x, y)
  | [], [], _, _, _, hy => by cases hy
  | x :: xs, y₀ :: ys, hlen, hnd, y, hy => by
    simp only [List.length_cons, Nat.succ.injEq] at hlen
    rw [List.nodup_cons] at hnd
    rw [List.zip_cons_cons, List.find?_cons]
    by_cases heq : y₀ = y
    · subst heq; exact ⟨x, List.mem_cons_self, by simp⟩
    · have hne : (y₀ == y) = false := beq_false_of_ne heq
      have hy' : y ∈ ys := (List.mem_cons.mp hy).resolve_left (fun h => heq h.symm)
      obtain ⟨x', hx', hf'⟩ := find?_zip_fst_eq hlen hnd.2 hy'
      refine ⟨x', List.mem_cons_of_mem _ hx', ?_⟩
      simpa [hne] using hf'

private theorem find?_zip_main_some {tps : List TyParamDecl} {regions : List LLBC.RegionVar}
    {absIds mainImpIds : List LLBCSharp.AbsId}
    (hlenAbs : absIds.length = regions.length)
    (hlenImp : mainImpIds.length = (implicitRegsGen tps).length)
    (hnd_all : (regions ++ implicitRegsGen tps).Nodup)
    {r : LLBC.RegionVar} (hr : r ∈ regions ++ implicitRegsGen tps) :
    let mainPairs := absIds.zip regions ++ mainImpIds.zip (implicitRegsGen tps)
    ∃ id, (mainPairs.find? (fun p => p.2 == r)).map Prod.fst = some id ∧ id ∈ absIds ++ mainImpIds := by
  have hlen : (absIds ++ mainImpIds).length = (regions ++ implicitRegsGen tps).length := by
    simp [hlenAbs, hlenImp]
  obtain ⟨id, hmem, hfind⟩ := find?_zip_fst_eq hlen hnd_all hr
  have hzip : absIds.zip regions ++ mainImpIds.zip (implicitRegsGen tps) =
      (absIds ++ mainImpIds).zip (regions ++ implicitRegsGen tps) :=
    (List.zip_append hlenAbs).symm
  refine ⟨id, ?_, hmem⟩
  rw [hzip, hfind]
  rfl

private theorem buildCallAbsList_absIds_mem (tps : List TyParamDecl)
    (regions : List LLBC.RegionVar) (absIds pipeIds mainImpIds : List LLBCSharp.AbsId)
    (paramTys : List GTy) (retTy : GTy)
    (A_in_vals : LLBC.RegionVar → List GVal) (A_in_projs P_in : LLBC.RegionVar → List GAbsProj)
    (A_out : LLBC.RegionVar → List GVal × List GAbsProj) (P_out M_out : LLBC.RegionVar → List GAbsProj)
    (noPureShr : Bool)
    (hlenAbs : absIds.length = regions.length)
    (hlenImp : mainImpIds.length = (implicitRegsGen tps).length)
    (hnd_all : (regions ++ implicitRegsGen tps).Nodup)
    (hlenPipe : pipeIds.length = ((regions ++ implicitRegsGen tps).filter
      (fun r => !(((paramTys.flatMap (GTy.collectOuterOf r tps)) ++ retTy.collectOuterOf r tps).eraseDups).isEmpty)).length) :
    let newAbs := buildCallAbsList tps regions absIds pipeIds mainImpIds paramTys retTy
      A_in_vals A_in_projs P_in A_out P_out M_out noPureShr
    ∀ B ∈ newAbs, B.absId ∈ absIds ++ pipeIds ++ mainImpIds ∧ B.noPureShr = noPureShr := by
  intro newAbs B hB
  dsimp only [newAbs, buildCallAbsList] at hB
  rw [List.mem_flatMap] at hB
  rcases hB with ⟨r, hr, hmem⟩
  let outerOf := fun r => ((paramTys.flatMap (GTy.collectOuterOf r tps)) ++ retTy.collectOuterOf r tps).eraseDups
  let nestedRegs := (regions ++ implicitRegsGen tps).filter (fun r => !(outerOf r).isEmpty)
  let pipePairs := pipeIds.zip nestedRegs
  have hid_main :
      (((absIds.zip regions ++ mainImpIds.zip (implicitRegsGen tps)).find?
        (fun p => p.2 == r)).map Prod.fst).getD 0 ∈ absIds ++ pipeIds ++ mainImpIds := by
    obtain ⟨id, hmap, hm⟩ := find?_zip_main_some hlenAbs hlenImp hnd_all hr
    rw [hmap]
    rcases List.mem_append.mp hm with h | h
    · exact List.mem_append_left _ (List.mem_append_left _ h)
    · exact List.mem_append_right _ h
  split at hmem
  · rw [List.mem_singleton] at hmem; subst hmem; exact ⟨hid_main, rfl⟩
  · next hne =>
    have hr_nest : r ∈ nestedRegs :=
      List.mem_filter.mpr ⟨hr, by cases hb : (outerOf r).isEmpty; rfl; exact absurd hb hne⟩
    obtain ⟨idp, hidp, hfp⟩ := find?_zip_fst_eq hlenPipe (hnd_all.filter _) hr_nest
    have hid_pipe : ((pipePairs.find? (fun p => p.2 == r)).map Prod.fst).getD 0 ∈ absIds ++ pipeIds ++ mainImpIds := by
      have hmap : (pipePairs.find? (fun p => p.2 == r)).map Prod.fst = some idp := by rw [hfp]; rfl
      rw [hmap]
      exact List.mem_append_left _ (List.mem_append_right _ hidp)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with rfl | rfl
    · exact ⟨hid_pipe, rfl⟩
    · exact ⟨hid_main, rfl⟩

private theorem buildCallAbsList_waits_edges_mem (tps : List TyParamDecl)
    (regions : List LLBC.RegionVar) (absIds pipeIds mainImpIds : List LLBCSharp.AbsId)
    (paramTys : List GTy) (retTy : GTy)
    (A_in_vals : LLBC.RegionVar → List GVal) (A_in_projs P_in : LLBC.RegionVar → List GAbsProj)
    (A_out : LLBC.RegionVar → List GVal × List GAbsProj) (P_out M_out : LLBC.RegionVar → List GAbsProj)
    (noPureShr : Bool)
    (hlenAbs : absIds.length = regions.length)
    (hlenImp : mainImpIds.length = (implicitRegsGen tps).length)
    (hnd_all : (regions ++ implicitRegsGen tps).Nodup)
    (hlenPipe : pipeIds.length = ((regions ++ implicitRegsGen tps).filter
      (fun r => !(((paramTys.flatMap (GTy.collectOuterOf r tps)) ++ retTy.collectOuterOf r tps).eraseDups).isEmpty)).length)
    (houter_regs : ∀ r ∈ regions ++ implicitRegsGen tps,
      !(((paramTys.flatMap (GTy.collectOuterOf r tps)) ++ retTy.collectOuterOf r tps).eraseDups).isEmpty = true →
      ∀ ρ ∈ ((paramTys.flatMap (GTy.collectOuterOf r tps)) ++ retTy.collectOuterOf r tps).eraseDups,
        ρ ∈ regions ++ implicitRegsGen tps) :
    let newAbs := buildCallAbsList tps regions absIds pipeIds mainImpIds paramTys retTy
      A_in_vals A_in_projs P_in A_out P_out M_out noPureShr
    ∀ B ∈ newAbs, ∀ id, (id ∈ B.waitsOn ∨ id ∈ B.edgeOutIds) → id ∈ absIds ++ pipeIds ++ mainImpIds := by
  intro newAbs B hB id hid
  dsimp only [newAbs, buildCallAbsList] at hB
  rw [List.mem_flatMap] at hB
  rcases hB with ⟨r, hr, hmem⟩
  let outerOf := fun r => ((paramTys.flatMap (GTy.collectOuterOf r tps)) ++ retTy.collectOuterOf r tps).eraseDups
  let nestedRegs := (regions ++ implicitRegsGen tps).filter (fun r => !(outerOf r).isEmpty)
  let mainPairs := absIds.zip regions ++ mainImpIds.zip (implicitRegsGen tps)
  let pipePairs := pipeIds.zip nestedRegs
  split at hmem
  · rw [List.mem_singleton] at hmem; subst hmem
    rcases hid with h | h
    · cases h
    · rw [List.mem_filterMap] at h
      rcases h with ⟨r_in, hr_in, hres⟩
      have hr_in_nest := (List.mem_filter.mp hr_in).1
      obtain ⟨idp, hidp, hfp⟩ := find?_zip_fst_eq hlenPipe (hnd_all.filter _) hr_in_nest
      have hmap : (pipePairs.find? (fun p => p.2 == r_in)).map Prod.fst = some idp := by rw [hfp]; rfl
      rw [hmap] at hres
      injection hres with heq; subst heq
      exact List.mem_append_left _ (List.mem_append_right _ hidp)
  · next hne =>
    have hr_nest : r ∈ nestedRegs :=
      List.mem_filter.mpr ⟨hr, by cases hb : (outerOf r).isEmpty; rfl; exact absurd hb hne⟩
    have ho_ne : !(outerOf r).isEmpty = true := by
      cases hb : (outerOf r).isEmpty; rfl; exact absurd hb hne
    obtain ⟨idp, hidp, hfp⟩ := find?_zip_fst_eq hlenPipe (hnd_all.filter _) hr_nest
    obtain ⟨idm, hmap_m, hidm⟩ := find?_zip_main_some hlenAbs hlenImp hnd_all hr
    have hid_pipe : ((pipePairs.find? (fun p => p.2 == r)).map Prod.fst).getD 0 ∈ absIds ++ pipeIds ++ mainImpIds := by
      have hmap : (pipePairs.find? (fun p => p.2 == r)).map Prod.fst = some idp := by rw [hfp]; rfl
      rw [hmap]
      exact List.mem_append_left _ (List.mem_append_right _ hidp)
    have hid_main : ((mainPairs.find? (fun p => p.2 == r)).map Prod.fst).getD 0 ∈ absIds ++ pipeIds ++ mainImpIds := by
      dsimp only [mainPairs]; rw [hmap_m]
      rcases List.mem_append.mp hidm with h | h
      · exact List.mem_append_left _ (List.mem_append_left _ h)
      · exact List.mem_append_right _ h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with rfl | rfl
    · rcases hid with h | h
      · rw [List.mem_filterMap] at h
        rcases h with ⟨ρ, hρ, hres⟩
        have hρ_all := houter_regs r hr ho_ne ρ hρ
        obtain ⟨id_o, hmap_o, hido⟩ := find?_zip_main_some hlenAbs hlenImp hnd_all hρ_all
        rw [hmap_o] at hres
        injection hres with heq; subst heq
        rcases List.mem_append.mp hido with h' | h'
        · exact List.mem_append_left _ (List.mem_append_left _ h')
        · exact List.mem_append_right _ h'
      · rw [List.mem_singleton] at h; subst h; exact hid_main
    · rcases hid with h | h
      · rw [List.mem_singleton] at h; subst h; exact hid_pipe
      · cases h

private theorem gInstSig_substGStateFanout_pushAbsList {tps : List TyParamDecl} {θ : TySubst}
    {Ω : GState}
    (hfreshEdges : ∀ A ∈ Ω.abs, ∀ id ∈ A.waitsOn ++ A.edgeOutIds, ¬ Ω.FreshAbsId id)
    {regions : List LLBC.RegionVar} {absIds pipeIds mainImpIds : List LLBCSharp.AbsId}
    {staticId : LLBCSharp.AbsId}
    (paramTys : List GTy) (retTy : GTy)
    (A_in_vals : LLBC.RegionVar → List GVal) (A_in_projs P_in : LLBC.RegionVar → List GAbsProj)
    (A_out : LLBC.RegionVar → List GVal × List GAbsProj) (P_out M_out : LLBC.RegionVar → List GAbsProj)
    (noPureShr : Bool)
    (hlenAbs : absIds.length = regions.length)
    (hlenImp : mainImpIds.length = (implicitRegsGen tps).length)
    (hnd_all : (regions ++ implicitRegsGen tps).Nodup)
    (hlenPipe : pipeIds.length = ((regions ++ implicitRegsGen tps).filter
      (fun r => !(((paramTys.flatMap (GTy.collectOuterOf r tps)) ++ retTy.collectOuterOf r tps).eraseDups).isEmpty)).length)
    (hfreshAbs : ∀ id ∈ absIds ++ pipeIds ++ mainImpIds, Ω.FreshAbsId id)
    (hstaticFresh : Ω.FreshAbsId staticId)
    (houter_regs : ∀ r ∈ regions ++ implicitRegsGen tps,
      !(((paramTys.flatMap (GTy.collectOuterOf r tps)) ++ retTy.collectOuterOf r tps).eraseDups).isEmpty = true →
      ∀ ρ ∈ ((paramTys.flatMap (GTy.collectOuterOf r tps)) ++ retTy.collectOuterOf r tps).eraseDups,
        ρ ∈ regions ++ implicitRegsGen tps) :
    let newAbs := buildCallAbsList tps regions absIds pipeIds mainImpIds paramTys retTy
      A_in_vals A_in_projs P_in A_out P_out M_out noPureShr ++
      mkStaticOutGAbs staticId (A_out LLBCSharp.staticRegion).1
    substGStateFanout tps θ (Ω.pushAbsList newAbs) =
      (substGStateFanout tps θ Ω).pushAbsList (substGAbsListFanout false (fun _ => 0) tps θ newAbs) := by
  intro newAbs
  have hnoW₁ : ∀ B ∈ Ω.abs, ∀ A ∈ newAbs, A.absId ∉ B.waitsOn := by
    intro B hB A hA hm
    rcases List.mem_append.mp hA with hA | hA
    · have hid := (buildCallAbsList_absIds_mem tps regions absIds pipeIds mainImpIds paramTys retTy
        A_in_vals A_in_projs P_in A_out P_out M_out noPureShr hlenAbs hlenImp hnd_all hlenPipe A hA).1
      exact hfreshEdges B hB A.absId (List.mem_append_left _ hm) (hfreshAbs A.absId hid)
    · obtain ⟨_, rfl⟩ := mem_mkStaticOutGAbs hA
      exact hfreshEdges B hB staticId (List.mem_append_left _ hm) hstaticFresh
  have hnoE₁ : ∀ B ∈ Ω.abs, ∀ A ∈ newAbs, A.absId ∉ B.edgeOutIds := by
    intro B hB A hA hm
    rcases List.mem_append.mp hA with hA | hA
    · have hid := (buildCallAbsList_absIds_mem tps regions absIds pipeIds mainImpIds paramTys retTy
        A_in_vals A_in_projs P_in A_out P_out M_out noPureShr hlenAbs hlenImp hnd_all hlenPipe A hA).1
      exact hfreshEdges B hB A.absId (List.mem_append_right _ hm) (hfreshAbs A.absId hid)
    · obtain ⟨_, rfl⟩ := mem_mkStaticOutGAbs hA
      exact hfreshEdges B hB staticId (List.mem_append_right _ hm) hstaticFresh
  have hnoW₂ : ∀ B ∈ Ω.abs, ∀ A ∈ newAbs, B.absId ∉ A.waitsOn := by
    intro B hB A hA hm
    rcases List.mem_append.mp hA with hA | hA
    · have hid := buildCallAbsList_waits_edges_mem tps regions absIds pipeIds mainImpIds paramTys retTy
        A_in_vals A_in_projs P_in A_out P_out M_out noPureShr hlenAbs hlenImp hnd_all hlenPipe houter_regs
        A hA B.absId (Or.inl hm)
      have hfr := hfreshAbs B.absId hid
      dsimp only [GState.FreshAbsId, GState.hasAbsId] at hfr
      rw [List.any_eq_true.mpr ⟨B, hB, beq_self_eq_true B.absId⟩] at hfr
      cases hfr
    · obtain ⟨_, rfl⟩ := mem_mkStaticOutGAbs hA
      cases hm
  have hnoE₂ : ∀ B ∈ Ω.abs, ∀ A ∈ newAbs, B.absId ∉ A.edgeOutIds := by
    intro B hB A hA hm
    rcases List.mem_append.mp hA with hA | hA
    · have hid := buildCallAbsList_waits_edges_mem tps regions absIds pipeIds mainImpIds paramTys retTy
        A_in_vals A_in_projs P_in A_out P_out M_out noPureShr hlenAbs hlenImp hnd_all hlenPipe houter_regs
        A hA B.absId (Or.inr hm)
      have hfr := hfreshAbs B.absId hid
      dsimp only [GState.FreshAbsId, GState.hasAbsId] at hfr
      rw [List.any_eq_true.mpr ⟨B, hB, beq_self_eq_true B.absId⟩] at hfr
      cases hfr
    · obtain ⟨_, rfl⟩ := mem_mkStaticOutGAbs hA
      cases hm
  have hnoPair : ∀ B ∈ Ω.abs, ∀ A ∈ newAbs, isFanoutPipeMainPair B A = false := by
    intro B hB A hA
    by_cases hp : isFanoutPipeMainPair B A = true
    · exfalso
      simp only [isFanoutPipeMainPair, Bool.and_eq_true] at hp
      exact hnoE₁ B hB A hA (List.contains_iff_mem.mp hp.2)
    · exact Bool.eq_false_iff.mpr hp
  exact substGStateFanoutWith_pushAbsList false (fun _ => 0) tps θ hnoW₁ hnoE₁ hnoW₂ hnoE₂ hnoPair

/-! ## Section 2: Preimage, Implicit Empty-Vals, Projection Equivalence, & Fan-Out IDs -/

private theorem preimage_some_of_mem_multi {tps : List TyParamDecl} {fnRegs : List LLBC.RegionVar}
    {θ : TySubst} (hval : ValidTySubstMulti tps fnRegs θ)
    (himp_uniq : ∀ tp ∈ tps, ∀ tp' ∈ tps, tp'.id ≠ tp.id →
      tp.implicitRegion.isSome → tp'.implicitRegion ≠ tp.implicitRegion)
    (htp_uniq : ∀ tp₁ ∈ tps, ∀ tp₂ ∈ tps, tp₁.id = tp₂.id → tp₁.implicitRegion = tp₂.implicitRegion) :
    ∀ {xs : List LLBC.RegionVar},
      (∀ r ∈ xs, ScopedReg tps θ r) →
      ∀ {r c : LLBC.RegionVar}, r ∈ xs → c ∈ mapRegion tps θ r →
        xs.find? (fun r' => (mapRegion tps θ r').contains c) = some r
  | [], _, _, _, hr, _ => by cases hr
  | r₀ :: xs, hsc, r, c, hr, hc => by
    dsimp only [List.find?]
    cases hcont : (mapRegion tps θ r₀).contains c
    · have hne : r₀ ≠ r := fun heq => by
        subst heq; rw [List.contains_iff_mem.mpr hc] at hcont; cases hcont
      have hr' : r ∈ xs := (List.mem_cons.mp hr).resolve_left hne.symm
      exact preimage_some_of_mem_multi hval himp_uniq htp_uniq
        (fun x hx => hsc x (List.mem_cons_of_mem _ hx)) hr' hc
    · have hc₀ : c ∈ mapRegion tps θ r₀ := List.contains_iff_mem.mp hcont
      have hreq := mapRegion_inj_of_scoped_multi hval himp_uniq htp_uniq
        (hsc r₀ List.mem_cons_self) (hsc r hr) hc₀ hc
      rw [hreq]

private theorem projInputGen_implicit_vals_nil {tps : List TyParamDecl} {θ : TySubst}
    {r : LLBC.RegionVar} (hr_imp : ¬ ExplicitRegScoped tps θ r) :
    ∀ {v : GVal} {τ : GTy} {vs_out : List GVal} {ms ps : List GAbsProj},
      ProjInputGen tps r v τ vs_out ms ps →
      (∀ ρ ∈ τ.allExplicitRegions, ExplicitRegScoped tps θ ρ) →
      vs_out = []
  | _, _, _, _, _, .ignore _, _ => rfl
  | _, _, _, _, _, .pair h₀ h₁, hexp => by
    simp only [GTy.allExplicitRegions, List.mem_append] at hexp
    rw [projInputGen_implicit_vals_nil hr_imp h₀ (fun ρ hρ => hexp ρ (Or.inl hρ)),
      projInputGen_implicit_vals_nil hr_imp h₁ (fun ρ hρ => hexp ρ (Or.inr hρ))]
    rfl
  | _, _, _, _, _, .sumLeft hinner _ _, hexp => by
    simp only [GTy.allExplicitRegions, List.mem_append] at hexp
    exact projInputGen_implicit_vals_nil hr_imp hinner (fun ρ hρ => hexp ρ (Or.inl hρ))
  | _, _, _, _, _, .sumRight hinner _ _, hexp => by
    simp only [GTy.allExplicitRegions, List.mem_append] at hexp
    exact projInputGen_implicit_vals_nil hr_imp hinner (fun ρ hρ => hexp ρ (Or.inr hρ))
  | _, _, _, _, _, .shared _, hexp =>
    absurd (hexp r List.mem_cons_self) hr_imp
  | _, _, _, _, _, .mutPlain _ _, hexp =>
    absurd (hexp r List.mem_cons_self) hr_imp
  | _, _, _, _, _, .mutNested (ρ' := ρ') _ _ _ hinner, hexp => by
    simp only [GTy.allExplicitRegions, List.mem_cons] at hexp
    have hne : r ≠ ρ' := fun heq => hr_imp (heq ▸ hexp ρ' (Or.inl rfl))
    simp [beq_false_of_ne hne,
      projInputGen_implicit_vals_nil hr_imp hinner (fun ρ hρ => hexp ρ (Or.inr hρ))]
  | _, _, _, _, _, .symProj _ _ _ _, _ => rfl

private theorem projInputsGen_implicit_vals_nil {tps : List TyParamDecl} {θ : TySubst}
    {r : LLBC.RegionVar} (hr_imp : ¬ ExplicitRegScoped tps θ r) :
    ∀ {vs : List GVal} {τs : List GTy} {vs_out : List GVal} {ms ps : List GAbsProj},
      ProjInputsGen tps r vs τs vs_out ms ps →
      (∀ τ ∈ τs, ∀ ρ ∈ τ.allExplicitRegions, ExplicitRegScoped tps θ ρ) →
      vs_out = []
  | [], [], _, _, _, .nil, _ => rfl
  | _ :: _, τ :: _, _, _, _, .cons hh ht, hexp => by
    rw [projInputGen_implicit_vals_nil hr_imp hh (hexp τ List.mem_cons_self),
      projInputsGen_implicit_vals_nil hr_imp ht (fun τ' hτ' => hexp τ' (List.mem_cons_of_mem _ hτ'))]
    rfl

private theorem projOutputGen_implicit_vals_nil {tps : List TyParamDecl} {θ : TySubst}
    {Ω : GState} {r : LLBC.RegionVar} (hr_imp : ¬ ExplicitRegScoped tps θ r) :
    ∀ {τ : GTy} {v : GVal}
      {A : LLBC.RegionVar → List GVal × List GAbsProj} {P M : LLBC.RegionVar → List GAbsProj},
      ProjOutputGen tps Ω τ v A P M →
      (∀ ρ ∈ τ.allExplicitRegions, ExplicitRegScoped tps θ ρ) →
      (A r).1 = []
  | _, _, _, _, _, .symbolic _ _, _ => rfl
  | _, _, _, _, _, .pair h₀ h₁ _, hexp => by
    simp only [GTy.allExplicitRegions, List.mem_append] at hexp
    dsimp only
    rw [projOutputGen_implicit_vals_nil hr_imp h₀ (fun ρ hρ => hexp ρ (Or.inl hρ)),
      projOutputGen_implicit_vals_nil hr_imp h₁ (fun ρ hρ => hexp ρ (Or.inr hρ))]
    rfl
  | _, _, _, _, _, .shared (ρ := ρ) _ _ _, hexp => by
    have hne : r ≠ ρ := fun heq => hr_imp (heq ▸ hexp ρ List.mem_cons_self)
    simp [beq_false_of_ne hne]
  | _, _, _, _, _, .mutPlain (ρ := ρ) _ _ _, hexp => by
    have hne : r ≠ ρ := fun heq => hr_imp (heq ▸ hexp ρ List.mem_cons_self)
    simp [beq_false_of_ne hne]
  | _, _, _, _, _, .mutNestedTvar (ρ := ρ) _ _ _ _ _ _, hexp => by
    have hne : r ≠ ρ := fun heq => hr_imp (heq ▸ hexp ρ List.mem_cons_self)
    simp [beq_false_of_ne hne]
  | _, _, _, _, _, .symProjTvar _ _ _ _, _ => rfl
  | _, _, _, _, _, .symProjAdt _ _ _, _ => rfl

private theorem substGAbsProj?_eq_at_of_explicit {tps : List TyParamDecl} {fnRegs : List LLBC.RegionVar}
    {θ : TySubst} (hval : ValidTySubstMulti tps fnRegs θ)
    (himp : ∀ tp ∈ tps, tp.noBorrows = false → ∃ r_tp, tp.implicitRegion = some r_tp)
    (himp_none : ∀ tp ∈ tps, tp.noBorrows = true → tp.implicitRegion = none)
    (himp_uniq : ∀ tp ∈ tps, ∀ tp' ∈ tps, tp'.id ≠ tp.id →
      tp.implicitRegion.isSome → tp'.implicitRegion ≠ tp.implicitRegion)
    {r : LLBC.RegionVar} (hr_exp : ExplicitRegScoped tps θ r)
    {τ : GTy} (hsh : τ.nestedMutShapeOkGen tps = true)
    (hexp : ∀ ρ ∈ τ.allExplicitRegions, ExplicitRegScoped tps θ ρ)
    (hcon : τ.containsRegion tps r = true) :
    let mr := [r].flatMap (mapRegion tps θ)
    mr = [r] ∧ (substGTySym θ τ).containsRegion r = true := by
  have hmr : mapRegion tps θ r = [r] := hr_exp.mapRegion_eq
  refine ⟨by simp [hmr], ?_⟩
  rw [substGTySym_containsRegion_iff_multi hval himp himp_none himp_uniq hsh
    (fun ρ hρ => (hexp ρ hρ).1) r]
  exact ⟨r, hcon, by rw [hmr]; exact List.mem_cons_self⟩

private theorem projInputGen_projs_subst_eq_at {tps : List TyParamDecl} {fnRegs : List LLBC.RegionVar}
    {θ : TySubst} (hval : ValidTySubstMulti tps fnRegs θ)
    (himp : ∀ tp ∈ tps, tp.noBorrows = false → ∃ r_tp, tp.implicitRegion = some r_tp)
    (himp_none : ∀ tp ∈ tps, tp.noBorrows = true → tp.implicitRegion = none)
    (himp_uniq : ∀ tp ∈ tps, ∀ tp' ∈ tps, tp'.id ≠ tp.id →
      tp.implicitRegion.isSome → tp'.implicitRegion ≠ tp.implicitRegion)
    {r : LLBC.RegionVar} (hr_exp : ExplicitRegScoped tps θ r) :
    ∀ {v : GVal} {τ : GTy} {vs_out : List GVal} {ms ps : List GAbsProj},
      ProjInputGen tps r v τ vs_out ms ps →
      τ.nestedMutShapeOkGen tps = true →
      (∀ ρ ∈ τ.allExplicitRegions, ExplicitRegScoped tps θ ρ) →
      ms.filterMap (substGAbsProjDedup? tps θ) = ms.filterMap (substGAbsProjAt? tps θ r) ∧
      ps.filterMap (substGAbsProjDedup? tps θ) = ps.filterMap (substGAbsProjAt? tps θ r)
  | _, _, _, _, _, .ignore _, _, _ => ⟨rfl, rfl⟩
  | _, _, _, _, _, .pair h₀ h₁, hsh, hexp => by
    simp only [GTy.nestedMutShapeOkGen, Bool.and_eq_true] at hsh
    simp only [GTy.allExplicitRegions, List.mem_append] at hexp
    have r₀ := projInputGen_projs_subst_eq_at hval himp himp_none himp_uniq hr_exp h₀
      hsh.1 (fun ρ hρ => hexp ρ (Or.inl hρ))
    have r₁ := projInputGen_projs_subst_eq_at hval himp himp_none himp_uniq hr_exp h₁
      hsh.2 (fun ρ hρ => hexp ρ (Or.inr hρ))
    exact ⟨by simp [r₀.1, r₁.1], by simp [r₀.2, r₁.2]⟩
  | _, _, _, _, _, .sumLeft hinner _ _, hsh, hexp => by
    simp only [GTy.nestedMutShapeOkGen, Bool.and_eq_true] at hsh
    simp only [GTy.allExplicitRegions, List.mem_append] at hexp
    exact projInputGen_projs_subst_eq_at hval himp himp_none himp_uniq hr_exp hinner
      hsh.1 (fun ρ hρ => hexp ρ (Or.inl hρ))
  | _, _, _, _, _, .sumRight hinner _ _, hsh, hexp => by
    simp only [GTy.nestedMutShapeOkGen, Bool.and_eq_true] at hsh
    simp only [GTy.allExplicitRegions, List.mem_append] at hexp
    exact projInputGen_projs_subst_eq_at hval himp himp_none himp_uniq hr_exp hinner
      hsh.2 (fun ρ hρ => hexp ρ (Or.inr hρ))
  | _, _, _, _, _, .shared _, _, _ => ⟨rfl, rfl⟩
  | _, _, _, _, _, .mutPlain _ _, _, _ => ⟨rfl, rfl⟩
  | _, _, _, _, _, .mutNested (ℓ := ℓ) (ρ' := ρ') (τ_in := τ_in) _ hflat _ hinner, hsh, hexp => by
    dsimp only [GTy.nestedMutShapeOkGen] at hsh
    simp only [GTy.allExplicitRegions, List.mem_cons] at hexp
    have ih := projInputGen_projs_subst_eq_at hval himp himp_none himp_uniq hr_exp hinner
      hsh (fun ρ hρ => hexp ρ (Or.inr hρ))
    refine ⟨?_, ?_⟩
    · split
      · rfl
      · exact ih.1
    · split
      · next hcnd =>
        simp only [Bool.and_eq_true] at hcnd
        obtain ⟨hmr, hcr⟩ := substGAbsProj?_eq_at_of_explicit hval himp himp_none himp_uniq
          hr_exp hsh (fun ρ hρ => hexp ρ (Or.inr hρ)) hcnd.2
        simp only [List.singleton_append, List.filterMap_cons]
        have hhd : substGAbsProjDedup? tps θ (.pendingProjLoans ℓ τ_in [r]) =
            substGAbsProjAt? tps θ r (.pendingProjLoans ℓ τ_in [r]) := by
          have hmr' : mapRegion tps θ r = [r] := by simpa using hmr
          have hmrd : ([r].flatMap (mapRegionDedup tps θ)).eraseDups = [r] := by
            simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, mapRegionDedup, hmr']
            exact eraseDups_eq_self_of_nodup (nodup_eraseDups _)
          dsimp only [substGAbsProjDedup?, substGAbsProjAt?]
          rw [hmrd, hmr, hcr]; simp
        rw [hhd, ih.2]
      · rfl
  | _, _, _, _, _, .symProj (σ := σ) (τ := τ) hreg _ _ _, hsh, hexp => by
    obtain ⟨hmr, hcr⟩ := substGAbsProj?_eq_at_of_explicit hval himp himp_none himp_uniq
      hr_exp hsh hexp hreg
    refine ⟨?_, rfl⟩
    simp only [List.filterMap]
    have hhd : substGAbsProjDedup? tps θ (.projBorrows σ τ [r]) =
        substGAbsProjAt? tps θ r (.projBorrows σ τ [r]) := by
      have hmr' : mapRegion tps θ r = [r] := by simpa using hmr
      have hmrd : ([r].flatMap (mapRegionDedup tps θ)).eraseDups = [r] := by
        simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, mapRegionDedup, hmr']
        exact eraseDups_eq_self_of_nodup (nodup_eraseDups _)
      dsimp only [substGAbsProjDedup?, substGAbsProjAt?]
      rw [hmrd, hmr, hcr]; simp
    rw [hhd]

private theorem projInputsGen_projs_subst_eq_at {tps : List TyParamDecl} {fnRegs : List LLBC.RegionVar}
    {θ : TySubst} (hval : ValidTySubstMulti tps fnRegs θ)
    (himp : ∀ tp ∈ tps, tp.noBorrows = false → ∃ r_tp, tp.implicitRegion = some r_tp)
    (himp_none : ∀ tp ∈ tps, tp.noBorrows = true → tp.implicitRegion = none)
    (himp_uniq : ∀ tp ∈ tps, ∀ tp' ∈ tps, tp'.id ≠ tp.id →
      tp.implicitRegion.isSome → tp'.implicitRegion ≠ tp.implicitRegion)
    {r : LLBC.RegionVar} (hr_exp : ExplicitRegScoped tps θ r) :
    ∀ {vs : List GVal} {τs : List GTy} {vs_out : List GVal} {ms ps : List GAbsProj},
      ProjInputsGen tps r vs τs vs_out ms ps →
      (∀ τ ∈ τs, τ.nestedMutShapeOkGen tps = true) →
      (∀ τ ∈ τs, ∀ ρ ∈ τ.allExplicitRegions, ExplicitRegScoped tps θ ρ) →
      ms.filterMap (substGAbsProjDedup? tps θ) = ms.filterMap (substGAbsProjAt? tps θ r) ∧
      ps.filterMap (substGAbsProjDedup? tps θ) = ps.filterMap (substGAbsProjAt? tps θ r)
  | [], [], _, _, _, .nil, _, _ => ⟨rfl, rfl⟩
  | _ :: _, τ :: _, _, _, _, .cons hh ht, hsh, hexp => by
    have rh := projInputGen_projs_subst_eq_at hval himp himp_none himp_uniq hr_exp hh
      (hsh τ List.mem_cons_self) (hexp τ List.mem_cons_self)
    have rt := projInputsGen_projs_subst_eq_at hval himp himp_none himp_uniq hr_exp ht
      (fun τ' hτ' => hsh τ' (List.mem_cons_of_mem _ hτ'))
      (fun τ' hτ' => hexp τ' (List.mem_cons_of_mem _ hτ'))
    exact ⟨by simp [rh.1, rt.1], by simp [rh.2, rt.2]⟩

private theorem projOutputGen_projs_subst_eq_at {tps : List TyParamDecl} {fnRegs : List LLBC.RegionVar}
    {θ : TySubst} (hval : ValidTySubstMulti tps fnRegs θ)
    (himp : ∀ tp ∈ tps, tp.noBorrows = false → ∃ r_tp, tp.implicitRegion = some r_tp)
    (himp_none : ∀ tp ∈ tps, tp.noBorrows = true → tp.implicitRegion = none)
    (himp_uniq : ∀ tp ∈ tps, ∀ tp' ∈ tps, tp'.id ≠ tp.id →
      tp.implicitRegion.isSome → tp'.implicitRegion ≠ tp.implicitRegion)
    {Ω : GState} {r : LLBC.RegionVar} (hr_exp : ExplicitRegScoped tps θ r) :
    ∀ {τ : GTy} {v : GVal}
      {A : LLBC.RegionVar → List GVal × List GAbsProj} {P M : LLBC.RegionVar → List GAbsProj},
      ProjOutputGen tps Ω τ v A P M →
      τ.nestedMutShapeOkGen tps = true →
      (∀ ρ ∈ τ.allExplicitRegions, ExplicitRegScoped tps θ ρ) →
      (A r).2.filterMap (substGAbsProjDedup? tps θ) = (A r).2.filterMap (substGAbsProjAt? tps θ r) ∧
      P r = [] ∧ M r = []
  | _, _, _, _, _, .symbolic _ _, _, _ => ⟨rfl, rfl, rfl⟩
  | _, _, _, _, _, .pair h₀ h₁ _, hsh, hexp => by
    simp only [GTy.nestedMutShapeOkGen, Bool.and_eq_true] at hsh
    simp only [GTy.allExplicitRegions, List.mem_append] at hexp
    have r₀ := projOutputGen_projs_subst_eq_at hval himp himp_none himp_uniq hr_exp h₀
      hsh.1 (fun ρ hρ => hexp ρ (Or.inl hρ))
    have r₁ := projOutputGen_projs_subst_eq_at hval himp himp_none himp_uniq hr_exp h₁
      hsh.2 (fun ρ hρ => hexp ρ (Or.inr hρ))
    exact ⟨by simp [r₀.1, r₁.1], by simp [r₀.2.1, r₁.2.1], by simp [r₀.2.2, r₁.2.2]⟩
  | _, _, _, _, _, .shared _ _ _, _, _ => ⟨rfl, rfl, rfl⟩
  | _, _, _, _, _, .mutPlain _ _ _, _, _ => ⟨rfl, rfl, rfl⟩
  | _, _, _, _, _, .mutNestedTvar (tp := tp) (r_tp := r_tp) htp _ hreg _ _ _, _, _ => by
    have hne : r ≠ r_tp := fun heq => hr_exp.1 tp htp (heq ▸ hreg)
    simp [beq_false_of_ne hne]
  | _, _, _, _, _, .symProjTvar (tp := tp) (r_tp := r_tp) htp _ hreg _, _, _ => by
    have hne : r ≠ r_tp := fun heq => hr_exp.1 tp htp (heq ▸ hreg)
    simp [beq_false_of_ne hne]
  | _, _, _, _, _, .symProjAdt (σ := σ) (s := s) _ _ _, hsh, hexp => by
    refine ⟨?_, rfl, rfl⟩
    rcases s with ⟨nm, args, szm1, m, fr, se, sy, cp, rs, bms⟩
    by_cases hc : rs.contains r = true
    · have hcon : (GTy.adt (GAdtSpec.mk nm args szm1 m fr se sy cp rs bms)).containsRegion tps r = true :=
        (Bool.or_eq_true _ _).mpr (Or.inl hc)
      obtain ⟨hmr, hcr⟩ := substGAbsProj?_eq_at_of_explicit hval himp himp_none himp_uniq
        hr_exp hsh hexp hcon
      simp only [GAdtSpec.regionArgs, hc, ↓reduceIte, List.filterMap]
      have hhd : substGAbsProjDedup? tps θ (.projLoans σ (.adt (GAdtSpec.mk nm args szm1 m fr se sy cp rs bms)) [r]) =
          substGAbsProjAt? tps θ r (.projLoans σ (.adt (GAdtSpec.mk nm args szm1 m fr se sy cp rs bms)) [r]) := by
        have hmr' : mapRegion tps θ r = [r] := by simpa using hmr
        have hmrd : ([r].flatMap (mapRegionDedup tps θ)).eraseDups = [r] := by
          simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, mapRegionDedup, hmr']
          exact eraseDups_eq_self_of_nodup (nodup_eraseDups _)
        dsimp only [substGAbsProjDedup?, substGAbsProjAt?]
        rw [hmrd, hmr, hcr]; simp
      rw [hhd]
    · have hnm : r ∉ rs := fun hm => hc (List.contains_iff_mem.mpr hm)
      simp [GAdtSpec.regionArgs, hnm]

private theorem projInputGen_projBorrows_scoped_multi {tps : List TyParamDecl}
    {r : LLBC.RegionVar} {θ : TySubst} (hr : ScopedReg tps θ r) :
    ∀ {v : GVal} {τ : GTy} {vs_out : List GVal} {ms ps : List GAbsProj},
      ProjInputGen tps r v τ vs_out ms ps →
      τ.nestedMutShapeOkGen tps = true →
      (∀ ρ ∈ τ.allExplicitRegions, ExplicitRegScoped tps θ ρ) →
      (∀ r', τ.containsRegion tps r' = true → ScopedReg tps θ r') →
      ∀ σ τ' R, GAbsProj.projBorrows σ τ' R ∈ ms →
        τ'.nestedMutShapeOkGen tps = true ∧
        (∀ ρ ∈ τ'.allExplicitRegions, ExplicitRegScoped tps θ ρ) ∧
        (∀ r', τ'.containsRegion tps r' = true → ScopedReg tps θ r') ∧
        (∀ r' ∈ R, ScopedReg tps θ r') ∧ (∀ r' ∈ R, r' = r) ∧ τ'.containsRegion tps r = true
  | _, _, _, _, _, .ignore _, _, _, _, _, _, _, h => by cases h
  | _, _, _, _, _, .pair h₀ h₁, hsh, hexp, hregs, σ, τ', R, h => by
    simp only [GTy.nestedMutShapeOkGen, Bool.and_eq_true] at hsh
    simp only [GTy.allExplicitRegions, List.mem_append] at hexp
    rcases List.mem_append.mp h with hm | hm
    · exact projInputGen_projBorrows_scoped_multi hr h₀ hsh.1 (fun ρ hρ => hexp ρ (Or.inl hρ))
        (fun r' hr' => hregs r' (by simp [GTy.containsRegion, hr'])) σ τ' R hm
    · exact projInputGen_projBorrows_scoped_multi hr h₁ hsh.2 (fun ρ hρ => hexp ρ (Or.inr hρ))
        (fun r' hr' => hregs r' (by simp [GTy.containsRegion, hr'])) σ τ' R hm
  | _, _, _, _, _, .sumLeft hinner _ _, hsh, hexp, hregs, σ, τ', R, h => by
    simp only [GTy.nestedMutShapeOkGen, Bool.and_eq_true] at hsh
    simp only [GTy.allExplicitRegions, List.mem_append] at hexp
    exact projInputGen_projBorrows_scoped_multi hr hinner hsh.1 (fun ρ hρ => hexp ρ (Or.inl hρ))
      (fun r' hr' => hregs r' (by simp [GTy.containsRegion, hr'])) σ τ' R h
  | _, _, _, _, _, .sumRight hinner _ _, hsh, hexp, hregs, σ, τ', R, h => by
    simp only [GTy.nestedMutShapeOkGen, Bool.and_eq_true] at hsh
    simp only [GTy.allExplicitRegions, List.mem_append] at hexp
    exact projInputGen_projBorrows_scoped_multi hr hinner hsh.2 (fun ρ hρ => hexp ρ (Or.inr hρ))
      (fun r' hr' => hregs r' (by simp [GTy.containsRegion, hr'])) σ τ' R h
  | _, _, _, _, _, .shared _, _, _, _, _, _, _, h => by cases h
  | _, _, _, _, _, .mutPlain _ _, _, _, _, _, _, _, h => by cases h
  | _, _, _, _, _, .mutNested _ _ _ hinner, hsh, hexp, hregs, σ, τ', R, h => by
    dsimp only [GTy.nestedMutShapeOkGen] at hsh
    simp only [GTy.allExplicitRegions, List.mem_cons] at hexp
    split at h
    · cases h
    · exact projInputGen_projBorrows_scoped_multi hr hinner hsh (fun ρ hρ => hexp ρ (Or.inr hρ))
        (fun r' hr' => hregs r' (by simp [GTy.containsRegion, hr'])) σ τ' R h
  | _, _, _, _, _, .symProj hreg _ _ _, hsh, hexp, hregs, σ, τ', R, h => by
    rw [List.mem_singleton] at h
    injection h with hσ hτ hR
    subst hσ hτ hR
    refine ⟨hsh, hexp, hregs, fun r' hr' => (List.mem_singleton.mp hr') ▸ hr,
      fun r' hr' => List.mem_singleton.mp hr', hreg⟩

private theorem projInputsGen_projBorrows_scoped_multi {tps : List TyParamDecl}
    {r : LLBC.RegionVar} {θ : TySubst} (hr : ScopedReg tps θ r) :
    ∀ {vs : List GVal} {τs : List GTy} {vs_out : List GVal} {ms ps : List GAbsProj},
      ProjInputsGen tps r vs τs vs_out ms ps →
      (∀ τ ∈ τs, τ.nestedMutShapeOkGen tps = true) →
      (∀ τ ∈ τs, ∀ ρ ∈ τ.allExplicitRegions, ExplicitRegScoped tps θ ρ) →
      (∀ τ ∈ τs, ∀ r', τ.containsRegion tps r' = true → ScopedReg tps θ r') →
      ∀ σ τ' R, GAbsProj.projBorrows σ τ' R ∈ ms →
        τ'.nestedMutShapeOkGen tps = true ∧
        (∀ ρ ∈ τ'.allExplicitRegions, ExplicitRegScoped tps θ ρ) ∧
        (∀ r', τ'.containsRegion tps r' = true → ScopedReg tps θ r') ∧
        (∀ r' ∈ R, ScopedReg tps θ r') ∧ (∀ r' ∈ R, r' = r) ∧ τ'.containsRegion tps r = true
  | [], [], _, _, _, .nil, _, _, _, _, _, _, h => by cases h
  | _ :: _, τ :: _, _, _, _, .cons hh ht, hsh, hexp, hregs, σ, τ', R, h => by
    rcases List.mem_append.mp h with hm | hm
    · exact projInputGen_projBorrows_scoped_multi hr hh (hsh τ List.mem_cons_self)
        (hexp τ List.mem_cons_self) (hregs τ List.mem_cons_self) σ τ' R hm
    · exact projInputsGen_projBorrows_scoped_multi hr ht
        (fun τ₀ hτ₀ => hsh τ₀ (List.mem_cons_of_mem _ hτ₀))
        (fun τ₀ hτ₀ => hexp τ₀ (List.mem_cons_of_mem _ hτ₀))
        (fun τ₀ hτ₀ => hregs τ₀ (List.mem_cons_of_mem _ hτ₀)) σ τ' R hm

private theorem fanoutIdsList_length (f : LLBC.RegionVar → List LLBC.RegionVar)
    (idOf : LLBC.RegionVar → LLBCSharp.AbsId) :
    ∀ (xs : List LLBC.RegionVar),
      (xs.flatMap (fun r => (List.range (f r).length).map (fanoutAbsId (idOf r)))).length =
        (xs.flatMap f).length
  | [] => rfl
  | r :: xs => by
    simp only [List.flatMap_cons, List.length_append, List.length_map, List.length_range]
    exact congrArg ((f r).length + ·) (fanoutIdsList_length f idOf xs)

private theorem fanoutIdsList_nodup (f : LLBC.RegionVar → List LLBC.RegionVar)
    (idOf : LLBC.RegionVar → LLBCSharp.AbsId) :
    ∀ {xs : List LLBC.RegionVar},
      xs.Nodup →
      (∀ r₁ ∈ xs, ∀ r₂ ∈ xs, idOf r₁ = idOf r₂ → r₁ = r₂) →
      (xs.flatMap (fun r => (List.range (f r).length).map (fanoutAbsId (idOf r)))).Nodup
  | [], _, _ => List.nodup_nil
  | r :: xs, hnd, hinj => by
    simp only [List.nodup_cons] at hnd
    simp only [List.flatMap_cons, List.nodup_append]
    have ih := fanoutIdsList_nodup f idOf hnd.2
      (fun r₁ hr₁ r₂ hr₂ => hinj r₁ (List.mem_cons_of_mem _ hr₁) r₂ (List.mem_cons_of_mem _ hr₂))
    refine ⟨?_, ih, ?_⟩
    · have hnd_r : ((List.range (f r).length).map (fanoutAbsId (idOf r))).Nodup := by
        have hmap : ∀ {α β : Type} {g : α → β}, (∀ a b, g a = g b → a = b) →
            ∀ {l : List α}, l.Nodup → (l.map g).Nodup := by
          intro α β g hg l hl
          induction l with
          | nil => exact List.nodup_nil
          | cons x xs ihx =>
            simp only [List.map_cons, List.nodup_cons] at hl ⊢
            exact ⟨fun hm => by
              rw [List.mem_map] at hm; rcases hm with ⟨y, hy, hyx⟩
              exact hl.1 (hg y x hyx ▸ hy), ihx hl.2⟩
        exact hmap (fun _ _ hab => (fanoutAbsId_inj hab).2) List.nodup_range
      exact hnd_r
    · intro x hx y hy heq
      rw [List.mem_map] at hx
      rw [List.mem_flatMap] at hy
      rcases hx with ⟨i, _, rfl⟩
      rcases hy with ⟨r', hr', hy'⟩
      rw [List.mem_map] at hy'
      rcases hy' with ⟨j, _, rfl⟩
      have hid := (fanoutAbsId_inj heq).1
      have hreq := hinj r List.mem_cons_self r' (List.mem_cons_of_mem _ hr') hid
      subst hreq
      exact hnd.1 hr'

private theorem fanoutIdsList_disj (f g : LLBC.RegionVar → List LLBC.RegionVar)
    (idF idG : LLBC.RegionVar → LLBCSharp.AbsId)
    {xs ys : List LLBC.RegionVar}
    (hdisj : ∀ r₁ ∈ xs, ∀ r₂ ∈ ys, idF r₁ ≠ idG r₂) :
    ∀ a ∈ xs.flatMap (fun r => (List.range (f r).length).map (fanoutAbsId (idF r))),
      ∀ b ∈ ys.flatMap (fun r => (List.range (g r).length).map (fanoutAbsId (idG r))),
        a ≠ b := by
  intro a ha b hb heq
  rw [List.mem_flatMap] at ha hb
  rcases ha with ⟨r₁, hr₁, ha'⟩
  rcases hb with ⟨r₂, hr₂, hb'⟩
  rw [List.mem_map] at ha' hb'
  rcases ha' with ⟨i, _, rfl⟩
  rcases hb' with ⟨j, _, rfl⟩
  exact hdisj r₁ hr₁ r₂ hr₂ (fanoutAbsId_inj heq).1

private theorem lookupDagAbsId?_zip_append_left {aid : LLBCSharp.AbsId} {c : LLBC.RegionVar} :
    ∀ {xs : List LLBCSharp.AbsId} {ys : List LLBC.RegionVar} (xs' : List LLBCSharp.AbsId) (ys' : List LLBC.RegionVar),
      xs.length = ys.length →
      LLBCSharp.lookupDagAbsId? (xs.zip ys) c = some aid →
      LLBCSharp.lookupDagAbsId? ((xs ++ xs').zip (ys ++ ys')) c = some aid
  | [], [], _, _, _, h => by cases h
  | a :: xs, r :: ys, xs', ys', hlen, h => by
    simp only [List.length_cons, Nat.succ.injEq] at hlen
    rw [List.cons_append, List.cons_append, List.zip_cons_cons]
    dsimp only [LLBCSharp.lookupDagAbsId?] at h ⊢
    rw [List.zip_cons_cons, List.findSome?_cons] at h
    rw [List.findSome?_cons]
    by_cases heq : r = c
    · subst heq
      simp only [beq_self_eq_true, ↓reduceIte] at h ⊢
      exact h
    · have hne : (r == c) = false := beq_false_of_ne heq
      simp only [hne, Bool.false_eq_true, ↓reduceIte] at h ⊢
      exact lookupDagAbsId?_zip_append_left xs' ys' hlen h

private theorem lookupDagAbsId?_zip_append_right {c : LLBC.RegionVar} :
    ∀ {xs : List LLBCSharp.AbsId} {ys : List LLBC.RegionVar} (xs' : List LLBCSharp.AbsId) (ys' : List LLBC.RegionVar),
      xs.length = ys.length → c ∉ ys →
      LLBCSharp.lookupDagAbsId? ((xs ++ xs').zip (ys ++ ys')) c =
        LLBCSharp.lookupDagAbsId? (xs'.zip ys') c
  | [], [], _, _, _, _ => rfl
  | a :: xs, r :: ys, xs', ys', hlen, hnc => by
    simp only [List.length_cons, Nat.succ.injEq] at hlen
    have hne : (r == c) = false := beq_false_of_ne (fun h => hnc (h ▸ List.mem_cons_self))
    have hnc' : c ∉ ys := fun hm => hnc (List.mem_cons_of_mem _ hm)
    rw [List.cons_append, List.cons_append, List.zip_cons_cons]
    dsimp only [LLBCSharp.lookupDagAbsId?]
    rw [List.findSome?_cons]
    simp only [hne, Bool.false_eq_true, ↓reduceIte]
    exact lookupDagAbsId?_zip_append_right xs' ys' hlen hnc'

private theorem lookupDagAbsId?_range_zip (aid : LLBCSharp.AbsId) :
    ∀ (k : Nat) (cs : List LLBC.RegionVar), cs.Nodup →
      ∀ {idx : Nat} (hi : idx < cs.length),
        LLBCSharp.lookupDagAbsId?
          (((List.range cs.length).map (fun i => fanoutAbsId aid (k + i))).zip cs) cs[idx] =
          some (fanoutAbsId aid (k + idx))
  | _, [], _, _, hi => by cases hi
  | k, c₀ :: cs, hnd, 0, _ => by
    simp only [List.length_cons, List.range_succ_eq_map, List.map_cons, List.map_map,
      Function.comp_def, Nat.add_zero, List.zip_cons_cons, List.getElem_cons_zero]
    simp [LLBCSharp.lookupDagAbsId?]
  | k, c₀ :: cs, hnd, idx + 1, hi => by
    simp only [List.nodup_cons] at hnd
    have hi' : idx < cs.length := Nat.lt_of_succ_lt_succ hi
    have hne : (c₀ == cs[idx]) = false := beq_false_of_ne (fun h => hnd.1 (h ▸ List.getElem_mem hi'))
    have ih := lookupDagAbsId?_range_zip aid (k + 1) cs hnd.2 hi'
    simp only [List.length_cons, List.range_succ_eq_map, List.map_cons, List.map_map,
      Function.comp_def, Nat.add_zero, List.zip_cons_cons, List.getElem_cons_succ]
    dsimp only [LLBCSharp.lookupDagAbsId?] at ih ⊢
    rw [List.findSome?_cons]
    simp only [hne, Bool.false_eq_true, ↓reduceIte]
    have hfun : (fun i => fanoutAbsId aid (k + (i + 1))) = (fun i => fanoutAbsId aid (k + 1 + i)) := by
      funext i; rw [Nat.add_assoc, Nat.add_comm i 1, ← Nat.add_assoc]
    rw [hfun]
    simpa [Nat.add_assoc, Nat.add_comm idx 1] using ih

private theorem lookupDagAbsId?_fanout_zip (f : LLBC.RegionVar → List LLBC.RegionVar)
    (idOf : LLBC.RegionVar → LLBCSharp.AbsId) :
    ∀ {xs : List LLBC.RegionVar},
      (∀ r₁ ∈ xs, ∀ r₂ ∈ xs, ∀ c, c ∈ f r₁ → c ∈ f r₂ → r₁ = r₂) →
      (∀ r ∈ xs, (f r).Nodup) →
      ∀ {r : LLBC.RegionVar}, r ∈ xs →
        ∀ {idx : Nat} (hi : idx < (f r).length),
          LLBCSharp.lookupDagAbsId?
            ((xs.flatMap (fun r' => (List.range (f r').length).map (fanoutAbsId (idOf r')))).zip
              (xs.flatMap f)) (f r)[idx] =
            some (fanoutAbsId (idOf r) idx)
  | [], _, _, _, hr, _, _ => by cases hr
  | r₀ :: xs, hinj, hnd_f, r, hr, idx, hi => by
    have hlen₀ : ((List.range (f r₀).length).map (fanoutAbsId (idOf r₀))).length = (f r₀).length := by
      simp
    simp only [List.flatMap_cons]
    by_cases heq : r = r₀
    · subst heq
      have hhead := lookupDagAbsId?_range_zip (idOf r) 0 (f r) (hnd_f r List.mem_cons_self) hi
      simp only [Nat.zero_add] at hhead
      exact lookupDagAbsId?_zip_append_left _ _ hlen₀ hhead
    · have hr' : r ∈ xs := (List.mem_cons.mp hr).resolve_left heq
      have hnc : (f r)[idx] ∉ f r₀ := fun hm =>
        heq (hinj r hr r₀ List.mem_cons_self _ (List.getElem_mem hi) hm)
      rw [lookupDagAbsId?_zip_append_right _ _ hlen₀ hnc]
      exact lookupDagAbsId?_fanout_zip f idOf
        (fun a ha b hb => hinj a (List.mem_cons_of_mem _ ha) b (List.mem_cons_of_mem _ hb))
        (fun a ha => hnd_f a (List.mem_cons_of_mem _ ha)) hr' hi

/-! ## Section 3: `buildCallAbsList` Lowering via `substGAbsListFanout` -/

private theorem collectNestedOuterRegions_sub_dag (c : LLBC.RegionVar) :
    ∀ {τ : LLBCSharp.Ty} {ρ : LLBC.RegionVar},
      ρ ∈ τ.collectNestedOuterRegions c → ρ ∈ τ.collectNestedOuterRegionsDag c
  | τ, ρ, h => by
    induction τ generalizing ρ with
    | bool | int | unit | rawPtr _ | adt _ => cases h
    | pair a b iha ihb | sum a b iha ihb =>
      simp only [LLBCSharp.Ty.collectNestedOuterRegions, List.mem_eraseDups, List.mem_append] at h
      simp only [LLBCSharp.Ty.collectNestedOuterRegionsDag, List.mem_eraseDups, List.mem_append]
      exact h.elim (fun h' => Or.inl (iha ρ h')) (fun h' => Or.inr (ihb ρ h'))
    | ref _ a iha | unsafeCell a iha => exact iha ρ h
    | refMut ρ' τ_in ih =>
      dsimp only [LLBCSharp.Ty.collectNestedOuterRegions] at h
      dsimp only [LLBCSharp.Ty.collectNestedOuterRegionsDag]
      split at h
      · next hcond =>
        simp only [Bool.and_eq_true] at hcond
        have hcond' : ((ρ' != c && τ_in.hasBorrows) && τ_in.nestedMutShapeOk && τ_in.containsRegion c) = true := by
          simp [hcond.1.1.1, hcond.1.1.2, LLBCSharp.Ty.flatMut_imp_nestedMutShapeOk hcond.1.2, hcond.2]
        simp only [hcond', ↓reduceIte, List.mem_eraseDups, List.mem_cons] at h ⊢
        exact h.elim Or.inl (fun h' => Or.inr (ih ρ h'))
      · split
        · simp only [List.mem_eraseDups, List.mem_cons]
          exact Or.inr (ih ρ h)
        · exact ih ρ h

theorem nestedInnerRegionsDagOf_nil_imp_nestedInnerRegionsOf_nil
    {regs : List LLBC.RegionVar} {paramTys : List LLBCSharp.Ty} {retTy : LLBCSharp.Ty}
    (h : LLBCSharp.nestedInnerRegionsDagOf regs paramTys retTy = []) :
    LLBCSharp.nestedInnerRegionsOf regs paramTys retTy = [] := by
  cases hni : LLBCSharp.nestedInnerRegionsOf regs paramTys retTy with
  | nil => rfl
  | cons c _ =>
    exfalso
    have hmem : c ∈ LLBCSharp.nestedInnerRegionsOf regs paramTys retTy := by
      rw [hni]; exact List.mem_cons_self
    have hf := List.mem_filter.mp hmem
    have his : LLBCSharp.isNestedInnerRegionDag (paramTys.map (fun τ => ("", τ))) retTy c = true := by
      have his0 := hf.2
      dsimp only [LLBCSharp.isNestedInnerRegion, LLBCSharp.outerRegionsOfInner] at his0
      dsimp only [LLBCSharp.isNestedInnerRegionDag, LLBCSharp.outerRegionsOfInnerDag]
      cases hcol : ((paramTys.map (fun τ => ("", τ))).flatMap (fun p => p.2.collectNestedOuterRegionsDag c) ++
          retTy.collectNestedOuterRegionsDag c).eraseDups with
      | nil =>
        cases hcol0 : ((paramTys.map (fun τ => ("", τ))).flatMap (fun p => p.2.collectNestedOuterRegions c) ++
            retTy.collectNestedOuterRegions c).eraseDups with
        | nil => rw [hcol0] at his0; cases his0
        | cons x _ =>
          have hxm : x ∈ ((paramTys.map (fun τ => ("", τ))).flatMap (fun p => p.2.collectNestedOuterRegions c) ++
              retTy.collectNestedOuterRegions c) :=
            List.mem_eraseDups.mp (by rw [hcol0]; exact List.mem_cons_self)
          have hxm' : x ∈ ((paramTys.map (fun τ => ("", τ))).flatMap (fun p => p.2.collectNestedOuterRegionsDag c) ++
              retTy.collectNestedOuterRegionsDag c) := by
            rcases List.mem_append.mp hxm with hx | hx
            · rw [List.mem_flatMap] at hx
              rcases hx with ⟨p, hp, hpx⟩
              exact List.mem_append_left _ (List.mem_flatMap.mpr ⟨p, hp, collectNestedOuterRegions_sub_dag c hpx⟩)
            · exact List.mem_append_right _ (collectNestedOuterRegions_sub_dag c hx)
          have hm0 := List.mem_eraseDups.mpr hxm'
          rw [hcol] at hm0; cases hm0
      | cons _ _ => rfl
    have hc_dag : c ∈ LLBCSharp.nestedInnerRegionsDagOf regs paramTys retTy :=
      List.mem_filter.mpr ⟨hf.1, his⟩
    rw [h] at hc_dag; cases hc_dag

private theorem interleavePairs_map_zipIdx {α β : Type} (f g : α × Nat → β) :
    ∀ (k : Nat) (xs : List α),
      interleavePairs ((xs.zipIdx k).map f) ((xs.zipIdx k).map g) =
        (xs.zipIdx k).flatMap (fun p => [f p, g p])
  | _, [] => rfl
  | k, x :: xs => by
    simp only [List.zipIdx_cons, List.map_cons, interleavePairs, List.flatMap_cons,
      List.cons_append]
    exact congrArg (f (x, k) :: g (x, k) :: ·) (interleavePairs_map_zipIdx f g (k + 1) xs)

private theorem substGAbsListFanoutAux_cons_nonpipe (expandRefMut : Bool)
    (loanOf : LLBCSharp.SymId → LLBC.Loan) (tps : List TyParamDecl) (θ : TySubst)
    (metaList : List FanoutMeta) {A : GRegionAbs} (hnp : A.isPipe = false) (rest : List GRegionAbs) :
    substGAbsListFanoutAux expandRefMut loanOf tps θ metaList (A :: rest) =
      substGRegionAbsFanout? expandRefMut loanOf tps θ metaList A ++
        substGAbsListFanoutAux expandRefMut loanOf tps θ metaList rest := by
  cases rest with
  | nil => simp [substGAbsListFanoutAux]
  | cons B bs =>
    have hf : isFanoutPipeMainPair A B = false := by
      simp [isFanoutPipeMainPair, hnp]
    simp [substGAbsListFanoutAux, hf]

private theorem substGAbsListFanoutAux_cons_pair (expandRefMut : Bool)
    (loanOf : LLBCSharp.SymId → LLBC.Loan) (tps : List TyParamDecl) (θ : TySubst)
    (metaList : List FanoutMeta) {A₁ A₂ : GRegionAbs} (hnp₂ : A₂.isPipe = false) (rest : List GRegionAbs) :
    substGAbsListFanoutAux expandRefMut loanOf tps θ metaList (A₁ :: A₂ :: rest) =
      (if isFanoutPipeMainPair A₁ A₂ then
        interleavePairs (substGRegionAbsFanout? expandRefMut loanOf tps θ metaList A₁)
          (substGRegionAbsFanout? expandRefMut loanOf tps θ metaList A₂)
      else
        substGRegionAbsFanout? expandRefMut loanOf tps θ metaList A₁ ++
          substGRegionAbsFanout? expandRefMut loanOf tps θ metaList A₂) ++
        substGAbsListFanoutAux expandRefMut loanOf tps θ metaList rest := by
  dsimp only [substGAbsListFanoutAux]
  split
  · rfl
  · rw [substGAbsListFanoutAux_cons_nonpipe expandRefMut loanOf tps θ metaList hnp₂ rest, List.append_assoc]

private theorem substGAbsListFanoutAux_flatMap_callAbs (tps : List TyParamDecl) (θ : TySubst)
    (metaList : List FanoutMeta) (p : LLBC.RegionVar → Bool)
    (A_flat A_pipe A_main : LLBC.RegionVar → GRegionAbs)
    (hnp_f : ∀ r, (A_flat r).isPipe = false)
    (hnp : ∀ r, (A_main r).isPipe = false) :
    ∀ (xs : List LLBC.RegionVar),
      substGAbsListFanoutAux false (fun _ => 0) tps θ metaList
        (xs.flatMap fun r => if p r then [A_flat r] else [A_pipe r, A_main r]) =
      xs.flatMap fun r =>
        if p r then substGRegionAbsFanout? false (fun _ => 0) tps θ metaList (A_flat r)
        else if isFanoutPipeMainPair (A_pipe r) (A_main r) then
          interleavePairs
            (substGRegionAbsFanout? false (fun _ => 0) tps θ metaList (A_pipe r))
            (substGRegionAbsFanout? false (fun _ => 0) tps θ metaList (A_main r))
        else
          substGRegionAbsFanout? false (fun _ => 0) tps θ metaList (A_pipe r) ++
            substGRegionAbsFanout? false (fun _ => 0) tps θ metaList (A_main r)
  | [] => rfl
  | r :: xs => by
    simp only [List.flatMap_cons]
    have ih := substGAbsListFanoutAux_flatMap_callAbs tps θ metaList p A_flat A_pipe A_main hnp_f hnp xs
    cases hp : p r
    · simp only [Bool.false_eq_true, ↓reduceIte, List.cons_append]
      rw [substGAbsListFanoutAux_cons_pair false (fun _ => 0) tps θ metaList (hnp r),
        List.nil_append, ih]
    · simp only [↓reduceIte, List.singleton_append]
      rw [substGAbsListFanoutAux_cons_nonpipe false (fun _ => 0) tps θ metaList (hnp_f r), ih]

private theorem find?_mkFanoutMeta_of_nodup {tps : List TyParamDecl} {θ : TySubst} :
    ∀ {As : List GRegionAbs},
      (As.map GRegionAbs.absId).Nodup →
      ∀ {B : GRegionAbs}, B ∈ As →
        (mkFanoutMeta tps θ As).find? (fun e => e.1 == B.absId) =
          if B.isErased tps θ then none
          else some (B.absId, B.isFannedOut, B.regions, B.fanoutCount tps θ)
  | [], _, _, hB => by cases hB
  | A :: As, hnd, B, hB => by
    simp only [List.map_cons, List.nodup_cons] at hnd
    have ih := fun hB' => find?_mkFanoutMeta_of_nodup (tps := tps) (θ := θ) hnd.2 (B := B) hB'
    dsimp only [mkFanoutMeta, List.filterMap_cons]
    rcases List.mem_cons.mp hB with rfl | hB'
    · by_cases he : B.isErased tps θ = true
      · simp only [he, ↓reduceIte]
        rw [List.find?_eq_none]
        intro e he_m
        rw [List.mem_filterMap] at he_m
        rcases he_m with ⟨C, hC, hres⟩
        split at hres
        · cases hres
        · injection hres with hce; subst hce
          simp only [beq_iff_eq]
          intro hceq
          exact hnd.1 (hceq ▸ List.mem_map.mpr ⟨C, hC, rfl⟩)
      · have hef : B.isErased tps θ = false := Bool.eq_false_iff.mpr he
        simp [hef]
    · have hne : (A.absId == B.absId) = false :=
        beq_false_of_ne (fun heq => hnd.1 (heq ▸ List.mem_map.mpr ⟨B, hB', rfl⟩))
      by_cases heA : A.isErased tps θ = true
      · simp only [heA, ↓reduceIte]; exact ih hB'
      · have heAf : A.isErased tps θ = false := Bool.eq_false_iff.mpr heA
        simp only [heAf, Bool.false_eq_true, ↓reduceIte, List.find?_cons, hne]
        exact ih hB'

private theorem buildCallAbsList_absIds_nodup (tps : List TyParamDecl)
    (regions : List LLBC.RegionVar) (absIds pipeIds mainImpIds : List LLBCSharp.AbsId)
    (paramTys : List GTy) (retTy : GTy)
    (A_in_vals : LLBC.RegionVar → List GVal) (A_in_projs P_in : LLBC.RegionVar → List GAbsProj)
    (A_out : LLBC.RegionVar → List GVal × List GAbsProj) (P_out M_out : LLBC.RegionVar → List GAbsProj)
    (noPureShr : Bool)
    (hlenAbs : absIds.length = regions.length)
    (hlenImp : mainImpIds.length = (implicitRegsGen tps).length)
    (hnd_all : (regions ++ implicitRegsGen tps).Nodup)
    (hlenPipe : pipeIds.length = ((regions ++ implicitRegsGen tps).filter
      (fun r => !(((paramTys.flatMap (GTy.collectOuterOf r tps)) ++ retTy.collectOuterOf r tps).eraseDups).isEmpty)).length)
    (hnodupAbs : (absIds ++ pipeIds ++ mainImpIds).Nodup) :
    ((buildCallAbsList tps regions absIds pipeIds mainImpIds paramTys retTy
      A_in_vals A_in_projs P_in A_out P_out M_out noPureShr).map GRegionAbs.absId).Nodup := by
  let imps := implicitRegsGen tps
  let allRegs := regions ++ imps
  let outerOf := fun r => ((paramTys.flatMap (GTy.collectOuterOf r tps)) ++ retTy.collectOuterOf r tps).eraseDups
  let nestedRegs := allRegs.filter (fun r => !(outerOf r).isEmpty)
  let mainPairs := absIds.zip regions ++ mainImpIds.zip imps
  let pipePairs := pipeIds.zip nestedRegs
  let mainIdOf := fun r => ((mainPairs.find? (fun p => p.2 == r)).map Prod.fst).getD 0
  let pipeIdOf := fun r => ((pipePairs.find? (fun p => p.2 == r)).map Prod.fst).getD 0
  have hnd_main : (absIds ++ mainImpIds).Nodup := by
    rw [List.nodup_append] at hnodupAbs ⊢
    have h1 := List.nodup_append.mp hnodupAbs.1
    exact ⟨h1.1, hnodupAbs.2.1, fun a ha b hb => hnodupAbs.2.2 a (List.mem_append_left _ ha) b hb⟩
  have hnd_pipe : pipeIds.Nodup := (List.nodup_append.mp (List.nodup_append.mp hnodupAbs).1).2.1
  have hm_pair : ∀ r ∈ allRegs, (mainIdOf r, r) ∈ (absIds ++ mainImpIds).zip allRegs ∧ mainIdOf r ∈ absIds ++ mainImpIds := by
    intro r hr
    have hlen : (absIds ++ mainImpIds).length = allRegs.length := by simp [hlenAbs, hlenImp, allRegs, imps]
    obtain ⟨id, hmem, hfind⟩ := find?_zip_fst_eq hlen hnd_all hr
    have hzip : mainPairs = (absIds ++ mainImpIds).zip allRegs := (List.zip_append hlenAbs).symm
    have hmap : (mainPairs.find? (fun p => p.2 == r)).map Prod.fst = some id := by rw [hzip, hfind]; rfl
    have hid_eq : mainIdOf r = id := by dsimp only [mainIdOf]; rw [hmap]; rfl
    rw [hid_eq]; exact ⟨List.mem_of_find?_eq_some hfind, hmem⟩
  have hp_pair : ∀ r ∈ nestedRegs, (pipeIdOf r, r) ∈ pipePairs ∧ pipeIdOf r ∈ pipeIds := by
    intro r hr
    obtain ⟨id, hmem, hfind⟩ := find?_zip_fst_eq hlenPipe (hnd_all.filter _) hr
    have hmap : (pipePairs.find? (fun p => p.2 == r)).map Prod.fst = some id := by dsimp only [pipePairs]; rw [hfind]; rfl
    have hid_eq : pipeIdOf r = id := by dsimp only [pipeIdOf]; rw [hmap]; rfl
    rw [hid_eq]; exact ⟨List.mem_of_find?_eq_some hfind, hmem⟩
  have hnodup_zip_inj : ∀ {α β : Type} {xs : List α} {ys : List β}, xs.Nodup →
      ∀ {x : α} {y₁ y₂ : β}, (x, y₁) ∈ xs.zip ys → (x, y₂) ∈ xs.zip ys → y₁ = y₂ := by
    intro α β xs ys hxs
    induction xs generalizing ys with
    | nil => intro _ _ _ h1 _; cases h1
    | cons x₀ xs' ih =>
      intro x y₁ y₂ h1 h2
      cases ys with
      | nil => simp at h1
      | cons y₀ ys' =>
        simp only [List.nodup_cons] at hxs
        simp only [List.zip_cons_cons, List.mem_cons] at h1 h2
        rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
        · exact (Prod.mk.inj h1).2.trans (Prod.mk.inj h2).2.symm
        · exfalso; rw [← (Prod.mk.inj h1).1] at hxs
          exact hxs.1 (List.of_mem_zip h2).1
        · exfalso; rw [← (Prod.mk.inj h2).1] at hxs
          exact hxs.1 (List.of_mem_zip h1).1
        · exact ih hxs.2 h1 h2
  have hm_inj : ∀ r₁ ∈ allRegs, ∀ r₂ ∈ allRegs, mainIdOf r₁ = mainIdOf r₂ → r₁ = r₂ := by
    intro r₁ hr₁ r₂ hr₂ heq
    exact hnodup_zip_inj hnd_main (hm_pair r₁ hr₁).1 (heq ▸ (hm_pair r₂ hr₂).1)
  have hp_inj : ∀ r₁ ∈ nestedRegs, ∀ r₂ ∈ nestedRegs, pipeIdOf r₁ = pipeIdOf r₂ → r₁ = r₂ := by
    intro r₁ hr₁ r₂ hr₂ heq
    exact hnodup_zip_inj hnd_pipe (hp_pair r₁ hr₁).1 (heq ▸ (hp_pair r₂ hr₂).1)
  have hmp_disj : ∀ r₁ ∈ allRegs, ∀ r₂ ∈ nestedRegs, mainIdOf r₁ ≠ pipeIdOf r₂ := by
    intro r₁ hr₁ r₂ hr₂ heq
    have hm1 := (hm_pair r₁ hr₁).2
    have hp2 := (hp_pair r₂ hr₂).2
    rw [List.nodup_append] at hnodupAbs
    have h12 := (List.nodup_append.mp hnodupAbs.1).2.2
    rcases List.mem_append.mp hm1 with h1 | h1
    · exact h12 (mainIdOf r₁) h1 (pipeIdOf r₂) hp2 heq
    · exact hnodupAbs.2.2 (pipeIdOf r₂) (List.mem_append_right _ hp2) (mainIdOf r₁) h1 heq.symm
  have hstep : ∀ {xs : List LLBC.RegionVar}, xs.Nodup → (∀ r ∈ xs, r ∈ allRegs) →
      ((xs.flatMap fun r =>
        if (outerOf r).isEmpty then
          [({ absId := mainIdOf r, regions := [r], vals := A_in_vals r ++ (A_out r).1,
              projs := A_in_projs r ++ (A_out r).2 ++ M_out r, waitsOn := [],
              edgeOutIds := (nestedRegs.filter (fun r_in => (outerOf r_in).contains r)).filterMap
                (fun r_in => (pipePairs.find? (fun p => p.2 == r_in)).map Prod.fst),
              isImplicit := !(regions.contains r), isPipe := false, noPureShr := noPureShr } : GRegionAbs)]
        else
          [{ absId := pipeIdOf r, regions := [r], vals := [], projs := P_in r ++ P_out r,
              waitsOn := (outerOf r).filterMap (fun ρ => (mainPairs.find? (fun p => p.2 == ρ)).map Prod.fst),
              edgeOutIds := [mainIdOf r], isImplicit := !(regions.contains r), isPipe := true,
              noPureShr := noPureShr },
           { absId := mainIdOf r, regions := [r], vals := A_in_vals r ++ (A_out r).1,
              projs := A_in_projs r ++ (A_out r).2 ++ M_out r, waitsOn := [pipeIdOf r],
              edgeOutIds := [], isImplicit := !(regions.contains r), isPipe := false,
              noPureShr := noPureShr }]).map GRegionAbs.absId).Nodup := by
    intro xs hxs hsub
    induction xs with
    | nil => exact List.nodup_nil
    | cons r₀ xs' ih =>
      simp only [List.nodup_cons] at hxs
      have hr₀ := hsub r₀ List.mem_cons_self
      have hsub' : ∀ r ∈ xs', r ∈ allRegs := fun r hr => hsub r (List.mem_cons_of_mem _ hr)
      have ih' := ih hxs.2 hsub'
      simp only [List.flatMap_cons, List.map_append, List.nodup_append]
      have check_m : ∀ b ∈ ((xs'.flatMap (fun r =>
          if (outerOf r).isEmpty then
            [({ absId := mainIdOf r, regions := [r], vals := A_in_vals r ++ (A_out r).1,
                projs := A_in_projs r ++ (A_out r).2 ++ M_out r, waitsOn := [],
                edgeOutIds := (nestedRegs.filter (fun r_in => (outerOf r_in).contains r)).filterMap
                  (fun r_in => (pipePairs.find? (fun p => p.2 == r_in)).map Prod.fst),
                isImplicit := !(regions.contains r), isPipe := false, noPureShr := noPureShr } : GRegionAbs)]
          else
            [{ absId := pipeIdOf r, regions := [r], vals := [], projs := P_in r ++ P_out r,
                waitsOn := (outerOf r).filterMap (fun ρ => (mainPairs.find? (fun p => p.2 == ρ)).map Prod.fst),
                edgeOutIds := [mainIdOf r], isImplicit := !(regions.contains r), isPipe := true,
                noPureShr := noPureShr },
             { absId := mainIdOf r, regions := [r], vals := A_in_vals r ++ (A_out r).1,
                projs := A_in_projs r ++ (A_out r).2 ++ M_out r, waitsOn := [pipeIdOf r],
                edgeOutIds := [], isImplicit := !(regions.contains r), isPipe := false,
                noPureShr := noPureShr }])).map GRegionAbs.absId), mainIdOf r₀ ≠ b := by
        intro b hb heq
        subst heq
        rw [List.map_flatMap, List.mem_flatMap] at hb
        rcases hb with ⟨r', hr', hm'⟩
        split at hm' <;> simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hm'
        · exact hxs.1 (hm_inj r₀ hr₀ r' (hsub' r' hr') hm' ▸ hr')
        · next hne =>
          have hr'_nest : r' ∈ nestedRegs :=
            List.mem_filter.mpr ⟨hsub' r' hr', by cases hb : (outerOf r').isEmpty; rfl; exact absurd hb hne⟩
          rcases hm' with hm' | hm'
          · exact hmp_disj r₀ hr₀ r' hr'_nest hm'
          · exact hxs.1 (hm_inj r₀ hr₀ r' (hsub' r' hr') hm' ▸ hr')
      split
      · refine ⟨by simp, ih', fun a ha b hb heq => by
          rw [List.map_cons, List.map_nil, List.mem_singleton] at ha; subst ha; exact check_m b hb heq⟩
      · next hne =>
        have hr₀_nest : r₀ ∈ nestedRegs :=
          List.mem_filter.mpr ⟨hr₀, by cases hb : (outerOf r₀).isEmpty; rfl; exact absurd hb hne⟩
        refine ⟨by simp [hmp_disj r₀ hr₀ r₀ hr₀_nest |>.symm], ih', fun a ha b hb heq => by
          simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at ha
          rcases ha with rfl | rfl
          · subst heq
            rw [List.map_flatMap, List.mem_flatMap] at hb
            rcases hb with ⟨r', hr', hm'⟩
            split at hm' <;> simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hm'
            · exact hmp_disj r' (hsub' r' hr') r₀ hr₀_nest hm'.symm
            · next hne' =>
              have hr'_nest : r' ∈ nestedRegs :=
                List.mem_filter.mpr ⟨hsub' r' hr', by cases hb : (outerOf r').isEmpty; rfl; exact absurd hb hne'⟩
              rcases hm' with hm' | hm'
              · exact hxs.1 (hp_inj r₀ hr₀_nest r' hr'_nest hm' ▸ hr')
              · exact hmp_disj r' (hsub' r' hr') r₀ hr₀_nest hm'.symm
          · exact check_m b hb heq⟩
  exact hstep hnd_all (fun _ hx => hx)

private theorem filter_filterMap_const_eq_range {α β : Type} (p : α → Bool) (g : α → Option β)
    (b : Bool) :
    ∀ (k : Nat) (cs : List α) (h : Nat → β),
      (∀ i (hi : i < cs.length), p cs[i] = b) →
      (∀ i (hi : i < cs.length), g cs[i] = some (h (k + i))) →
      (cs.filter p).filterMap g = if b then (List.range cs.length).map (fun i => h (k + i)) else []
  | _, [], _, _, _ => by cases b <;> rfl
  | k, c :: cs, h, hp, hg => by
    have hc_p : p c = b := hp 0 (Nat.zero_lt_succ _)
    have hc_g : g c = some (h k) := by simpa [Nat.add_zero] using hg 0 (Nat.zero_lt_succ _)
    have ih := filter_filterMap_const_eq_range p g b (k + 1) cs h
      (fun i hi => hp (i + 1) (Nat.succ_lt_succ hi))
      (fun i hi => by
        have h' := hg (i + 1) (Nat.succ_lt_succ hi)
        simp only [List.getElem_cons_succ] at h'
        simpa [Nat.add_assoc, Nat.add_comm 1 i] using h')
    simp only [List.filter_cons, hc_p]
    cases b
    · simp only [Bool.false_eq_true, ↓reduceIte] at ih ⊢; exact ih
    · simp only [↓reduceIte, List.filterMap_cons, hc_g, List.length_cons,
        List.range_succ_eq_map, List.map_cons, List.map_map, Function.comp_def, Nat.add_zero] at ih ⊢
      refine congrArg (h k :: ·) ?_
      rw [ih]
      congr 1; funext i; exact congrArg h (by omega)

theorem buildDagAbsList_nil_nestedInner_nil_outlives
    (regions absIds pipeIds : List LLBC.RegionVar)
    (outerOf : LLBC.RegionVar → List LLBC.RegionVar)
    (pipeVals : LLBC.RegionVar → List LLBCSharp.Val) (pipeProjs : LLBC.RegionVar → List LLBCSharp.AbsProj)
    (mainVals : LLBC.RegionVar → List LLBCSharp.Val) (mainProjs : LLBC.RegionVar → List LLBCSharp.AbsProj)
    (hlen : absIds.length = regions.length) (hnd : regions.Nodup)
    (noPureShr : Bool := false) :
    LLBCSharp.buildDagAbsList regions [] absIds pipeIds outerOf []
      pipeVals pipeProjs mainVals mainProjs (fun _ => []) (fun _ _ => []) (fun _ _ => []) noPureShr =
      (absIds.zip regions).map (fun (id, ρ) =>
        { absId := id, regions := [ρ], vals := mainVals ρ, projs := mainProjs ρ,
          noPureShr := noPureShr }) := by
  induction regions generalizing absIds with
  | nil => cases absIds with | nil => rfl | cons _ _ => simp at hlen
  | cons r rs ih =>
    cases absIds with
    | nil => simp at hlen
    | cons a as =>
      simp only [List.length_cons, Nat.succ.injEq] at hlen
      simp only [List.nodup_cons] at hnd
      have hhead : (LLBCSharp.lookupDagAbsId? ((a, r) :: as.zip rs) r).getD 0 = a := by
        simp [LLBCSharp.lookupDagAbsId?]
      have hne_list : ∀ ρ ∈ rs,
          LLBCSharp.lookupDagAbsId? ((a, r) :: as.zip rs) ρ =
            LLBCSharp.lookupDagAbsId? (as.zip rs) ρ := by
        intro ρ hρ
        have hne : (r == ρ) = false := beq_false_of_ne (fun h => hnd.1 (h ▸ hρ))
        dsimp only [LLBCSharp.lookupDagAbsId?]
        rw [List.findSome?_cons]
        simp only [hne, Bool.false_eq_true, ↓reduceIte]
      have hih := ih as hlen hnd.2
      have hf_nil : ∀ l : List LLBC.RegionVar, l.filter (fun _ => false) = [] := fun l => by
        induction l with | nil => rfl | cons _ _ ihl => simp [ihl]
      simp only [LLBCSharp.buildDagAbsList, List.contains_nil, Bool.false_eq_true, ↓reduceIte,
        List.filter_nil, List.filterMap_nil, LLBCSharp.outlivesChildrenFor, List.eraseDups_nil] at hih ⊢
      simp only [hf_nil, List.filterMap_nil, List.nil_append] at hih ⊢
      rw [List.flatMap_cons, List.zip_cons_cons, List.map_cons, List.singleton_append, List.cons.injEq]
      refine ⟨?_, ?_⟩
      · dsimp only; rw [hhead]
      · rw [← hih]
        exact flatMap_congr_mem _ _ rs (fun ρ hρ => by rw [hne_list ρ hρ])

private theorem getElem_eq_of_eq_singleton {α : Type _} {l : List α} {a : α}
    (heq : l = [a]) {i : Nat} (hi : i < l.length) : l[i] = a := by
  subst heq; cases i with | zero => rfl | succ j => simp at hi

private theorem buildCallAbsList_substGAbsListFanout_dag {tps : List TyParamDecl} {fnRegs : List LLBC.RegionVar}
    {θ : TySubst} (hval : ValidTySubstMulti tps fnRegs θ)
    (himp_uniq : ∀ tp ∈ tps, ∀ tp' ∈ tps, tp'.id ≠ tp.id →
      tp.implicitRegion.isSome → tp'.implicitRegion ≠ tp.implicitRegion)
    (htp_uniq : ∀ tp₁ ∈ tps, ∀ tp₂ ∈ tps, tp₁.id = tp₂.id → tp₁.implicitRegion = tp₂.implicitRegion)
    {regions : List LLBC.RegionVar} (hreg_disj : ∀ r ∈ regions, ExplicitRegScoped tps θ r)
    (hnodupRegs : regions.Nodup) (htp_nodup : (tps.map TyParamDecl.id).Nodup)
    {absIds pipeIds mainImpIds : List LLBCSharp.AbsId}
    (hlenAbs : absIds.length = regions.length)
    (hlenImp : mainImpIds.length = (implicitRegsGen tps).length)
    (paramTys : List GTy) (retTy : GTy)
    (hlenPipe : pipeIds.length = ((regions ++ implicitRegsGen tps).filter
      (fun r => !(((paramTys.flatMap (GTy.collectOuterOf r tps)) ++ retTy.collectOuterOf r tps).eraseDups).isEmpty)).length)
    (hnodupAbs : (absIds ++ pipeIds ++ mainImpIds).Nodup)
    {A_in_vals : LLBC.RegionVar → List GVal} {A_in_projs P_in : LLBC.RegionVar → List GAbsProj}
    {A_out : LLBC.RegionVar → List GVal × List GAbsProj} {P_out M_out : LLBC.RegionVar → List GAbsProj}
    (noPureShr : Bool)
    {A_in_c A_out_c : LLBC.RegionVar → List LLBCSharp.Val × List LLBCSharp.AbsProj}
    {P_in_c P_out_c : LLBC.RegionVar → List LLBCSharp.AbsProj}
    (hA_in_imp : ∀ r ∈ implicitRegsGen tps, A_in_vals r = [])
    (hA_out_imp : ∀ r ∈ implicitRegsGen tps, (A_out r).1 = [])
    (hP_out_exp : ∀ r ∈ regions, P_out r = [] ∧ M_out r = [])
    (hA_in : ∀ r ∈ regions ++ implicitRegsGen tps, ∀ c ∈ mapRegion tps θ r,
      (A_in_c c).1 = (A_in_vals r).map (substGVal θ) ∧
      (A_in_c c).2 = (A_in_projs r).filterMap (substGAbsProjAt? tps θ c))
    (hA_in_exp : ∀ r ∈ regions,
      (A_in_projs r).filterMap (substGAbsProjDedup? tps θ) = (A_in_projs r).filterMap (substGAbsProjAt? tps θ r))
    (hP_in : ∀ r ∈ regions ++ implicitRegsGen tps, ∀ c ∈ mapRegion tps θ r,
      P_in_c c = (P_in r).filterMap (substGAbsProjAt? tps θ c))
    (hP_in_exp : ∀ r ∈ regions,
      (P_in r).filterMap (substGAbsProjDedup? tps θ) = (P_in r).filterMap (substGAbsProjAt? tps θ r))
    (hA_out : ∀ r ∈ regions ++ implicitRegsGen tps, ∀ c ∈ mapRegion tps θ r,
      (A_out_c c).1 = (A_out r).1.map (substGVal θ) ∧
      (A_out_c c).2 = (A_out r).2.filterMap (substGAbsProjAt? tps θ c) ++ (M_out r).filterMap (substGAbsProjAt? tps θ c))
    (hA_out_exp : ∀ r ∈ regions,
      (A_out r).2.filterMap (substGAbsProjDedup? tps θ) = (A_out r).2.filterMap (substGAbsProjAt? tps θ r))
    (hP_out : ∀ r ∈ regions ++ implicitRegsGen tps, ∀ c ∈ mapRegion tps θ r,
      P_out_c c = (P_out r).filterMap (substGAbsProjAt? tps θ c))
    (houter_eq : ∀ r ∈ regions ++ implicitRegsGen tps, ∀ c ∈ mapRegion tps θ r,
      LLBCSharp.outerRegionsOfInnerDagTys (paramTys.map (substGTySym θ)) (substGTySym θ retTy) c =
        ((paramTys.flatMap (GTy.collectOuterOf r tps)) ++ retTy.collectOuterOf r tps).eraseDups)
    (houter_regs : ∀ r ∈ regions ++ implicitRegsGen tps,
      !(((paramTys.flatMap (GTy.collectOuterOf r tps)) ++ retTy.collectOuterOf r tps).eraseDups).isEmpty = true →
      ∀ ρ ∈ ((paramTys.flatMap (GTy.collectOuterOf r tps)) ++ retTy.collectOuterOf r tps).eraseDups,
        ρ ∈ regions ∧ ExplicitRegScoped tps θ ρ)
    (hno_chain : ∀ r ∈ regions ++ implicitRegsGen tps,
      ∀ ρ' ∈ ((paramTys.flatMap (GTy.collectOuterOf r tps)) ++ retTy.collectOuterOf r tps).eraseDups,
        ((paramTys.flatMap (GTy.collectOuterOf ρ' tps)) ++ retTy.collectOuterOf ρ' tps).eraseDups = []) :
    let imps := implicitRegsGen tps
    let allRegs := regions ++ imps
    let outerOf := fun r => ((paramTys.flatMap (GTy.collectOuterOf r tps)) ++ retTy.collectOuterOf r tps).eraseDups
    let nestedRegs := allRegs.filter (fun r => !(outerOf r).isEmpty)
    let mainPairs := absIds.zip regions ++ mainImpIds.zip imps
    let pipePairs := pipeIds.zip nestedRegs
    let mainIdOf := fun r => ((mainPairs.find? (fun p => p.2 == r)).map Prod.fst).getD 0
    let pipeIdOf := fun r => ((pipePairs.find? (fun p => p.2 == r)).map Prod.fst).getD 0
    let regions_c := allRegs.flatMap (mapRegionDedup tps θ)
    let paramTys_c := paramTys.map (substGTySym θ)
    let retTy_c := substGTySym θ retTy
    let nestedInner_c := LLBCSharp.nestedInnerRegionsDagOf regions_c paramTys_c retTy_c
    let absIds_c := allRegs.flatMap (fun r => (List.range (mapRegionDedup tps θ r).length).map (fanoutAbsId (mainIdOf r)))
    let pipeIds_c := nestedRegs.flatMap (fun r => (List.range (mapRegionDedup tps θ r).length).map (fanoutAbsId (pipeIdOf r)))
    let newAbs := buildCallAbsList tps regions absIds pipeIds mainImpIds paramTys retTy
      A_in_vals A_in_projs P_in A_out P_out M_out noPureShr
    nestedInner_c = nestedRegs.flatMap (mapRegionDedup tps θ) ∧
    absIds_c.length = regions_c.length ∧
    pipeIds_c.length = nestedInner_c.length ∧
    (absIds_c ++ pipeIds_c).Nodup ∧
    (∀ id ∈ absIds_c ++ pipeIds_c, ∃ aid ∈ absIds ++ pipeIds ++ mainImpIds, ∃ idx, id = fanoutAbsId aid idx) ∧
    substGAbsListFanout false (fun _ => 0) tps θ newAbs =
      LLBCSharp.buildDagAbsList regions_c nestedInner_c absIds_c pipeIds_c
        (LLBCSharp.outerRegionsOfInnerDagTys paramTys_c retTy_c) []
        (fun _ => []) (fun ρ => P_in_c ρ ++ P_out_c ρ)
        (fun ρ => (A_in_c ρ).1 ++ (A_out_c ρ).1) (fun ρ => (A_in_c ρ).2 ++ (A_out_c ρ).2)
        (fun _ => []) (fun _ _ => []) (fun _ _ => []) noPureShr := by
  intro imps allRegs outerOf nestedRegs mainPairs pipePairs mainIdOf pipeIdOf regions_c
    paramTys_c retTy_c nestedInner_c absIds_c pipeIds_c newAbs
  have hnd_all := allRegs_nodup_of_scoped hnodupRegs htp_nodup himp_uniq hreg_disj
  have hall_sc : ∀ r ∈ allRegs, ScopedReg tps θ r :=
    fun r hr => scopedReg_of_mem_allRegs hreg_disj hr
  have hinj_mr : ∀ r₁ ∈ allRegs, ∀ r₂ ∈ allRegs, ∀ c,
      c ∈ mapRegion tps θ r₁ → c ∈ mapRegion tps θ r₂ → r₁ = r₂ :=
    fun r₁ hr₁ r₂ hr₂ _ hc₁ hc₂ =>
      mapRegion_inj_of_scoped_multi hval himp_uniq htp_uniq (hall_sc r₁ hr₁) (hall_sc r₂ hr₂) hc₁ hc₂
  have hinj_mr_d : ∀ r₁ ∈ allRegs, ∀ r₂ ∈ allRegs, ∀ c,
      c ∈ mapRegionDedup tps θ r₁ → c ∈ mapRegionDedup tps θ r₂ → r₁ = r₂ :=
    fun r₁ hr₁ r₂ hr₂ _ hc₁ hc₂ =>
      hinj_mr r₁ hr₁ r₂ hr₂ _ (mem_mapRegionDedup_iff.mp hc₁) (mem_mapRegionDedup_iff.mp hc₂)
  have hnd_mr : ∀ r ∈ allRegs, (mapRegionDedup tps θ r).Nodup :=
    fun r _ => mapRegionDedup_nodup_multi
  have hmr_d_eq : ∀ {r : LLBC.RegionVar}, mapRegion tps θ r = [r] → mapRegionDedup tps θ r = [r] := fun {r} h => by
    simp only [mapRegionDedup, h]
    exact eraseDups_eq_self_of_nodup (by simp)
  have hmr_d_emp : ∀ r, (mapRegionDedup tps θ r).isEmpty = (mapRegion tps θ r).isEmpty := fun r => by
    have h1 := flatMap_mapRegionDedup_eraseDups_isEmpty tps θ [r]
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil] at h1
    rw [eraseDups_eq_self_of_nodup (mapRegionDedup_nodup tps θ r)] at h1
    exact h1
  have hmr_d_fregs : ∀ r, ([r].flatMap (mapRegionDedup tps θ)).eraseDups = mapRegionDedup tps θ r := fun r => by
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
    exact eraseDups_eq_self_of_nodup mapRegionDedup_nodup_multi
  have hnd_main : (absIds ++ mainImpIds).Nodup := by
    rw [List.nodup_append] at hnodupAbs ⊢
    have h1 := List.nodup_append.mp hnodupAbs.1
    exact ⟨h1.1, hnodupAbs.2.1, fun a ha b hb => hnodupAbs.2.2 a (List.mem_append_left _ ha) b hb⟩
  have hnd_pipe : pipeIds.Nodup := (List.nodup_append.mp (List.nodup_append.mp hnodupAbs).1).2.1
  have hm_pair : ∀ r ∈ allRegs, (mainIdOf r, r) ∈ (absIds ++ mainImpIds).zip allRegs ∧ mainIdOf r ∈ absIds ++ mainImpIds := by
    intro r hr
    have hlen : (absIds ++ mainImpIds).length = allRegs.length := by simp [hlenAbs, hlenImp, allRegs, imps]
    obtain ⟨id, hmem, hfind⟩ := find?_zip_fst_eq hlen hnd_all hr
    have hzip : mainPairs = (absIds ++ mainImpIds).zip allRegs := (List.zip_append hlenAbs).symm
    have hmap : (mainPairs.find? (fun p => p.2 == r)).map Prod.fst = some id := by rw [hzip, hfind]; rfl
    have hid_eq : mainIdOf r = id := by dsimp only [mainIdOf]; rw [hmap]; rfl
    rw [hid_eq]; exact ⟨List.mem_of_find?_eq_some hfind, hmem⟩
  have hp_pair : ∀ r ∈ nestedRegs, (pipeIdOf r, r) ∈ pipePairs ∧ pipeIdOf r ∈ pipeIds := by
    intro r hr
    obtain ⟨id, hmem, hfind⟩ := find?_zip_fst_eq hlenPipe (hnd_all.filter _) hr
    have hmap : (pipePairs.find? (fun p => p.2 == r)).map Prod.fst = some id := by dsimp only [pipePairs]; rw [hfind]; rfl
    have hid_eq : pipeIdOf r = id := by dsimp only [pipeIdOf]; rw [hmap]; rfl
    rw [hid_eq]; exact ⟨List.mem_of_find?_eq_some hfind, hmem⟩
  have hnodup_zip_inj : ∀ {α β : Type} {xs : List α} {ys : List β}, xs.Nodup →
      ∀ {x : α} {y₁ y₂ : β}, (x, y₁) ∈ xs.zip ys → (x, y₂) ∈ xs.zip ys → y₁ = y₂ := by
    intro α β xs ys hxs
    induction xs generalizing ys with
    | nil => intro _ _ _ h1 _; cases h1
    | cons x₀ xs' ih =>
      intro x y₁ y₂ h1 h2
      cases ys with
      | nil => simp at h1
      | cons y₀ ys' =>
        simp only [List.nodup_cons] at hxs
        simp only [List.zip_cons_cons, List.mem_cons] at h1 h2
        rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
        · exact (Prod.mk.inj h1).2.trans (Prod.mk.inj h2).2.symm
        · exfalso; rw [← (Prod.mk.inj h1).1] at hxs; exact hxs.1 (List.of_mem_zip h2).1
        · exfalso; rw [← (Prod.mk.inj h2).1] at hxs; exact hxs.1 (List.of_mem_zip h1).1
        · exact ih hxs.2 h1 h2
  have hm_inj : ∀ r₁ ∈ allRegs, ∀ r₂ ∈ allRegs, mainIdOf r₁ = mainIdOf r₂ → r₁ = r₂ :=
    fun r₁ hr₁ r₂ hr₂ heq => hnodup_zip_inj hnd_main (hm_pair r₁ hr₁).1 (heq ▸ (hm_pair r₂ hr₂).1)
  have hp_inj : ∀ r₁ ∈ nestedRegs, ∀ r₂ ∈ nestedRegs, pipeIdOf r₁ = pipeIdOf r₂ → r₁ = r₂ :=
    fun r₁ hr₁ r₂ hr₂ heq => hnodup_zip_inj hnd_pipe (hp_pair r₁ hr₁).1 (heq ▸ (hp_pair r₂ hr₂).1)
  have hmp_disj : ∀ r₁ ∈ allRegs, ∀ r₂ ∈ nestedRegs, mainIdOf r₁ ≠ pipeIdOf r₂ := by
    intro r₁ hr₁ r₂ hr₂ heq
    have hm1 := (hm_pair r₁ hr₁).2
    have hp2 := (hp_pair r₂ hr₂).2
    rw [List.nodup_append] at hnodupAbs
    have h12 := (List.nodup_append.mp hnodupAbs.1).2.2
    rcases List.mem_append.mp hm1 with h1 | h1
    · exact h12 (mainIdOf r₁) h1 (pipeIdOf r₂) hp2 heq
    · exact hnodupAbs.2.2 (pipeIdOf r₂) (List.mem_append_right _ hp2) (mainIdOf r₁) h1 heq.symm
  have hni_eq : nestedInner_c = nestedRegs.flatMap (mapRegionDedup tps θ) := by
    dsimp only [nestedInner_c, LLBCSharp.nestedInnerRegionsDagOf, regions_c, nestedRegs]
    have hff : ∀ {α β : Type} (p : α → Bool) (f : α → List β) (xs : List α),
        (xs.filter p).flatMap f = xs.flatMap (fun x => if p x then f x else []) := by
      intro α β p f xs
      induction xs with
      | nil => rfl
      | cons x xs ih => simp only [List.filter_cons, List.flatMap_cons]; cases p x <;> simp [ih]
    rw [List.filter_flatMap, hff]
    apply flatMap_congr_mem
    intro r hr
    by_cases he : (mapRegionDedup tps θ r).isEmpty = true
    · have hnil : mapRegionDedup tps θ r = [] := by
        cases hm : mapRegionDedup tps θ r with | nil => rfl | cons _ _ => rw [hm] at he; cases he
      rw [hnil]; simp
    · have hef : (mapRegionDedup tps θ r).isEmpty = false := Bool.eq_false_iff.mpr he
      have hex_flat : ∀ c ∈ mapRegionDedup tps θ r,
          LLBCSharp.isNestedInnerRegionDag (paramTys_c.map (fun τ => ("", τ))) retTy_c c =
            !(outerOf r).isEmpty := by
        intro c hc
        have ho_eq := houter_eq r hr c (mem_mapRegionDedup_iff.mp hc)
        dsimp only [LLBCSharp.isNestedInnerRegionDag, LLBCSharp.outerRegionsOfInnerDag,
          LLBCSharp.outerRegionsOfInnerDagTys, paramTys_c, retTy_c] at ho_eq ⊢
        rw [List.flatMap_map, List.flatMap_map] at ho_eq
        rw [List.map_map, List.flatMap_map]
        dsimp only [Function.comp_def] at ho_eq ⊢
        exact congrArg (fun (xs : List LLBC.RegionVar) => !xs.isEmpty) ho_eq
      have aux : ∀ cs : List LLBC.RegionVar,
          (∀ c ∈ cs, LLBCSharp.isNestedInnerRegionDag (paramTys_c.map (fun τ => ("", τ))) retTy_c c = !(outerOf r).isEmpty) →
          cs.filter (LLBCSharp.isNestedInnerRegionDag (paramTys_c.map (fun τ => ("", τ))) retTy_c) =
            if !(outerOf r).isEmpty then cs else [] := by
        intro cs hcs
        induction cs with
        | nil => cases !(outerOf r).isEmpty <;> rfl
        | cons c cs ih =>
          have hc := hcs c List.mem_cons_self
          have ih' := ih (fun c' hc' => hcs c' (List.mem_cons_of_mem _ hc'))
          simp only [List.filter_cons, hc]
          rw [ih']
          cases !(outerOf r).isEmpty <;> simp
      exact aux _ hex_flat
  have hlen_a : absIds_c.length = regions_c.length :=
    fanoutIdsList_length (mapRegionDedup tps θ) mainIdOf allRegs
  have hlen_p : pipeIds_c.length = nestedInner_c.length := by
    rw [hni_eq]; exact fanoutIdsList_length (mapRegionDedup tps θ) pipeIdOf nestedRegs
  have hnd_a : absIds_c.Nodup := fanoutIdsList_nodup (mapRegionDedup tps θ) mainIdOf hnd_all hm_inj
  have hnd_p : pipeIds_c.Nodup := fanoutIdsList_nodup (mapRegionDedup tps θ) pipeIdOf (hnd_all.filter _) hp_inj
  have hnd_ap : (absIds_c ++ pipeIds_c).Nodup :=
    List.nodup_append.mpr ⟨hnd_a, hnd_p, fanoutIdsList_disj (mapRegionDedup tps θ) (mapRegionDedup tps θ)
      mainIdOf pipeIdOf hmp_disj⟩
  have hmem_ap : ∀ id ∈ absIds_c ++ pipeIds_c,
      ∃ aid ∈ absIds ++ pipeIds ++ mainImpIds, ∃ idx, id = fanoutAbsId aid idx := by
    intro id hid
    rcases List.mem_append.mp hid with h | h
    · rw [List.mem_flatMap] at h
      rcases h with ⟨r, hr, hm⟩; rw [List.mem_map] at hm; rcases hm with ⟨idx, _, rfl⟩
      have hm := (hm_pair r hr).2
      refine ⟨mainIdOf r, ?_, idx, rfl⟩
      rcases List.mem_append.mp hm with h1 | h1
      · exact List.mem_append_left _ (List.mem_append_left _ h1)
      · exact List.mem_append_right _ h1
    · rw [List.mem_flatMap] at h
      rcases h with ⟨r, hr, hm⟩; rw [List.mem_map] at hm; rcases hm with ⟨idx, _, rfl⟩
      exact ⟨pipeIdOf r, List.mem_append_left _ (List.mem_append_right _ (hp_pair r hr).2), idx, rfl⟩
  have hlook_main : ∀ r ∈ allRegs, ∀ idx (hi : idx < (mapRegionDedup tps θ r).length),
      LLBCSharp.lookupDagAbsId? (absIds_c.zip regions_c) (mapRegionDedup tps θ r)[idx] =
        some (fanoutAbsId (mainIdOf r) idx) :=
    fun r hr idx hi => lookupDagAbsId?_fanout_zip (mapRegionDedup tps θ) mainIdOf hinj_mr_d hnd_mr hr hi
  have hlook_pipe : ∀ r ∈ nestedRegs, ∀ idx (hi : idx < (mapRegionDedup tps θ r).length),
      LLBCSharp.lookupDagAbsId? (pipeIds_c.zip nestedInner_c) (mapRegionDedup tps θ r)[idx] =
        some (fanoutAbsId (pipeIdOf r) idx) := by
    intro r hr idx hi
    rw [hni_eq]
    exact lookupDagAbsId?_fanout_zip (mapRegionDedup tps θ) pipeIdOf
      (fun a ha b hb => hinj_mr_d a (List.mem_filter.mp ha).1 b (List.mem_filter.mp hb).1)
      (fun a ha => hnd_mr a (List.mem_filter.mp ha).1) hr hi
  refine ⟨hni_eq, hlen_a, hlen_p, hnd_ap, hmem_ap, ?_⟩
  let A_pipe_fn : LLBC.RegionVar → GRegionAbs := fun r =>
    { absId := pipeIdOf r, regions := [r], vals := [], projs := P_in r ++ P_out r,
      waitsOn := (outerOf r).filterMap (fun ρ => (mainPairs.find? (fun p => p.2 == ρ)).map Prod.fst),
      edgeOutIds := [mainIdOf r], isImplicit := !(regions.contains r), isPipe := true,
      noPureShr := noPureShr }
  let A_main_fn : LLBC.RegionVar → GRegionAbs := fun r =>
    { absId := mainIdOf r, regions := [r], vals := A_in_vals r ++ (A_out r).1,
      projs := A_in_projs r ++ (A_out r).2 ++ M_out r, waitsOn := [],
      edgeOutIds := (nestedRegs.filter (fun r_in => (outerOf r_in).contains r)).filterMap
        (fun r_in => (pipePairs.find? (fun p => p.2 == r_in)).map Prod.fst),
      isImplicit := !(regions.contains r), isPipe := false, noPureShr := noPureShr }
  let A_main_wait_fn : LLBC.RegionVar → GRegionAbs := fun r =>
    { A_main_fn r with waitsOn := [pipeIdOf r], edgeOutIds := [] }
  have hnewAbs_nd : (newAbs.map GRegionAbs.absId).Nodup :=
    buildCallAbsList_absIds_nodup tps regions absIds pipeIds mainImpIds paramTys retTy
      A_in_vals A_in_projs P_in A_out P_out M_out noPureShr hlenAbs hlenImp hnd_all hlenPipe hnodupAbs
  let metaList := mkFanoutMeta tps θ newAbs
  have hmain_vals_eq : ∀ r ∈ allRegs, A_main_fn r =
      { absId := mainIdOf r, regions := [r], vals := A_in_vals r ++ (A_out r).1,
        projs := A_in_projs r ++ (A_out r).2 ++ M_out r, waitsOn := [],
        edgeOutIds := (nestedRegs.filter (fun r_in => (outerOf r_in).contains r)).filterMap
          (fun r_in => (pipePairs.find? (fun p => p.2 == r_in)).map Prod.fst),
        isImplicit := !(regions.contains r), isPipe := false, noPureShr := noPureShr } :=
    fun _ _ => rfl
  have hfan : substGAbsListFanout false (fun _ => 0) tps θ newAbs =
      allRegs.flatMap fun r =>
        if (outerOf r).isEmpty then substGRegionAbsFanout? false (fun _ => 0) tps θ metaList (A_main_fn r)
        else if isFanoutPipeMainPair (A_pipe_fn r) (A_main_wait_fn r) then
          interleavePairs
            (substGRegionAbsFanout? false (fun _ => 0) tps θ metaList (A_pipe_fn r))
            (substGRegionAbsFanout? false (fun _ => 0) tps θ metaList (A_main_wait_fn r))
        else
          substGRegionAbsFanout? false (fun _ => 0) tps θ metaList (A_pipe_fn r) ++
            substGRegionAbsFanout? false (fun _ => 0) tps θ metaList (A_main_wait_fn r) := by
    dsimp only [substGAbsListFanout, newAbs, buildCallAbsList]
    exact substGAbsListFanoutAux_flatMap_callAbs tps θ metaList (fun r => (outerOf r).isEmpty)
      A_main_fn A_pipe_fn A_main_wait_fn (fun _ => rfl) (fun _ => rfl) allRegs
  rw [hfan]
  dsimp only [LLBCSharp.buildDagAbsList, regions_c]
  rw [flatMap_flatMap_eq]
  apply flatMap_congr_mem
  intro r hr
  have hzip_flat : ∀ {α β : Type} (f : α → Nat → List β) (g : α → List β) (k : Nat) (cs : List α),
      (∀ i (hi : i < cs.length), f cs[i] (k + i) = g cs[i]) →
      (cs.zipIdx k).flatMap (fun p => f p.1 p.2) = cs.flatMap g := by
    intro α β f g k cs hfg
    induction cs generalizing k with
    | nil => rfl
    | cons c₀ cs ih =>
      simp only [List.zipIdx_cons, List.flatMap_cons]
      have h0 : f c₀ k = g c₀ := by simpa [Nat.add_zero] using hfg 0 (Nat.zero_lt_succ _)
      have ih' := ih (k + 1) (fun i hi => by
        have h' := hfg (i + 1) (Nat.succ_lt_succ hi)
        simp only [List.getElem_cons_succ] at h'
        simpa [Nat.add_assoc, Nat.add_comm 1 i] using h')
      rw [h0, ih']
  have hmeta_clean : ∀ (id : LLBCSharp.AbsId) (f : Bool) (regs : List LLBC.RegionVar) (cnt : Nat) (e : Bool),
      (if e = true then none else some (id, f, regs, if e = true then 0 else cnt)) =
        if e = true then none else some (id, f, regs, cnt) := by
    intro _ _ _ _ e; cases e <;> rfl
  have hmeta_main : ∀ r' ∈ allRegs,
      metaList.find? (fun e => e.1 == mainIdOf r') =
        if !(regions.contains r') && (mapRegionDedup tps θ r').isEmpty then none
        else some (mainIdOf r', !(regions.contains r'), [r'],
          if !(regions.contains r') then (mapRegionDedup tps θ r').length else 1) := by
    intro r' hr'
    by_cases ho' : (outerOf r').isEmpty = true
    · have hmem : A_main_fn r' ∈ newAbs := by
        dsimp only [newAbs, buildCallAbsList, outerOf] at ho' ⊢
        refine List.mem_flatMap.mpr ⟨r', hr', ?_⟩
        simp only [ho', ↓reduceIte]
        exact List.mem_singleton.mpr rfl
      have hres := find?_mkFanoutMeta_of_nodup (tps := tps) (θ := θ) hnewAbs_nd hmem
      dsimp only [A_main_fn, GRegionAbs.isErased, GRegionAbs.isFannedOut,
        GRegionAbs.fanoutCount, GRegionAbs.fanoutRegions] at hres
      simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil,
        List.length_singleton, beq_self_eq_true, Bool.and_true] at hres
      rw [eraseDups_eq_self_of_nodup (mapRegionDedup_nodup tps θ r'), ← hmr_d_emp r'] at hres
      exact hres.trans (hmeta_clean _ _ _ _ _)
    · have hof' : (outerOf r').isEmpty = false := Bool.eq_false_iff.mpr ho'
      have hmem : A_main_wait_fn r' ∈ newAbs := by
        dsimp only [newAbs, buildCallAbsList, outerOf] at hof' ⊢
        refine List.mem_flatMap.mpr ⟨r', hr', ?_⟩
        simp only [hof', Bool.false_eq_true, ↓reduceIte]
        exact List.mem_cons_of_mem _ List.mem_cons_self
      have hres := find?_mkFanoutMeta_of_nodup (tps := tps) (θ := θ) hnewAbs_nd hmem
      dsimp only [A_main_wait_fn, A_main_fn, GRegionAbs.isErased, GRegionAbs.isFannedOut,
        GRegionAbs.fanoutCount, GRegionAbs.fanoutRegions] at hres
      simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil,
        List.length_singleton, beq_self_eq_true, Bool.and_true] at hres
      rw [eraseDups_eq_self_of_nodup (mapRegionDedup_nodup tps θ r'), ← hmr_d_emp r'] at hres
      exact hres.trans (hmeta_clean _ _ _ _ _)
  have hmeta_pipe : ∀ r' ∈ nestedRegs,
      metaList.find? (fun e => e.1 == pipeIdOf r') =
        if !(regions.contains r') && (mapRegionDedup tps θ r').isEmpty then none
        else some (pipeIdOf r', !(regions.contains r'), [r'],
          if !(regions.contains r') then (mapRegionDedup tps θ r').length else 1) := by
    intro r' hr'
    have hr'_all : r' ∈ allRegs := (List.mem_filter.mp hr').1
    have ho' : (outerOf r').isEmpty = false := by
      have hne := (List.mem_filter.mp hr').2
      cases hb : (outerOf r').isEmpty with | false => rfl | true => simp [hb] at hne
    have hmem : A_pipe_fn r' ∈ newAbs := by
      dsimp only [newAbs, buildCallAbsList, outerOf] at ho' ⊢
      refine List.mem_flatMap.mpr ⟨r', hr'_all, ?_⟩
      simp only [ho', Bool.false_eq_true, ↓reduceIte]
      exact List.mem_cons_self
    have hres := find?_mkFanoutMeta_of_nodup (tps := tps) (θ := θ) hnewAbs_nd hmem
    dsimp only [A_pipe_fn, GRegionAbs.isErased, GRegionAbs.isFannedOut,
      GRegionAbs.fanoutCount, GRegionAbs.fanoutRegions] at hres
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil,
      List.length_singleton, beq_self_eq_true, Bool.and_true] at hres
    rw [eraseDups_eq_self_of_nodup (mapRegionDedup_nodup tps θ r'), ← hmr_d_emp r'] at hres
    exact hres.trans (hmeta_clean _ _ _ _ _)
  have hvals_r : ∀ idx (hi : idx < (mapRegionDedup tps θ r).length),
      (if idx == 0 then ((A_in_vals r ++ (A_out r).1).map (substGValWith false (fun _ => 0) θ)) else []) =
        (A_in_c (mapRegionDedup tps θ r)[idx]).1 ++ (A_out_c (mapRegionDedup tps θ r)[idx]).1 := by
    intro idx hi
    have hc : (mapRegionDedup tps θ r)[idx] ∈ mapRegionDedup tps θ r := List.getElem_mem hi
    have hc' : (mapRegionDedup tps θ r)[idx] ∈ mapRegion tps θ r := mem_mapRegionDedup_iff.mp hc
    have hain := hA_in r hr (mapRegionDedup tps θ r)[idx] hc'
    have haout := hA_out r hr (mapRegionDedup tps θ r)[idx] hc'
    have hmap_eq : (A_in_vals r ++ (A_out r).1).map (substGValWith false (fun _ => 0) θ) =
        (A_in_c (mapRegionDedup tps θ r)[idx]).1 ++ (A_out_c (mapRegionDedup tps θ r)[idx]).1 := by
      have hs_eq : (substGValWith false (fun _ => 0) θ) = substGVal θ := rfl
      rw [List.map_append, hs_eq, ← hain.1, ← haout.1]
    cases hr_mem : regions.contains r
    · have hr_imp : r ∈ imps := (List.mem_append.mp hr).resolve_left (fun h => by
        rw [List.contains_iff_mem.mpr h] at hr_mem; cases hr_mem)
      rw [hain.1, haout.1, hA_in_imp r hr_imp, hA_out_imp r hr_imp]
      simp
    · have hmr := hmr_d_eq (hreg_disj r (List.contains_iff_mem.mp hr_mem)).mapRegion_eq
      have hidx0 : idx = 0 := by rw [hmr] at hi; simp only [List.length_singleton] at hi; omega
      subst hidx0
      simp only [beq_self_eq_true, ↓reduceIte]; exact hmap_eq
  have hni_contains : ∀ c ∈ mapRegionDedup tps θ r,
      nestedInner_c.contains c = !(outerOf r).isEmpty := by
    intro c hc
    rw [hni_eq]
    by_cases hr_nest : r ∈ nestedRegs
    · have hc_in : c ∈ nestedRegs.flatMap (mapRegionDedup tps θ) := List.mem_flatMap.mpr ⟨r, hr_nest, hc⟩
      have ho_ne := (List.mem_filter.mp hr_nest).2
      rw [List.contains_iff_mem.mpr hc_in, ho_ne]
    · have hnot : c ∉ nestedRegs.flatMap (mapRegionDedup tps θ) := by
        intro hm
        rw [List.mem_flatMap] at hm
        rcases hm with ⟨r', hr', hc'⟩
        exact hr_nest ((hinj_mr_d r hr r' (List.mem_filter.mp hr').1 c hc hc') ▸ hr')
      have hc_f : (nestedRegs.flatMap (mapRegionDedup tps θ)).contains c = false :=
        Bool.eq_false_iff.mpr (fun h => hnot (List.contains_iff_mem.mp h))
      have ho_emp : (!(outerOf r).isEmpty) = false := by
        cases hb : (outerOf r).isEmpty with
        | true => rfl
        | false => exfalso; exact hr_nest (List.mem_filter.mpr ⟨hr, by rw [hb]; rfl⟩)
      rw [hc_f]; exact ho_emp.symm
  by_cases ho : (outerOf r).isEmpty = true
  · simp only [ho, ↓reduceIte]
    have hmain_projs_r : ∀ idx (hi : idx < (mapRegionDedup tps θ r).length),
        fanoutMappedProjs false tps θ (if !(regions.contains r) then some (mapRegionDedup tps θ r)[idx] else none)
          (A_in_projs r ++ (A_out r).2 ++ M_out r) =
          (A_in_c (mapRegionDedup tps θ r)[idx]).2 ++ (A_out_c (mapRegionDedup tps θ r)[idx]).2 := by
      intro idx hi
      have hc : (mapRegionDedup tps θ r)[idx] ∈ mapRegionDedup tps θ r := List.getElem_mem hi
      have hc' : (mapRegionDedup tps θ r)[idx] ∈ mapRegion tps θ r := mem_mapRegionDedup_iff.mp hc
      have hain := hA_in r hr (mapRegionDedup tps θ r)[idx] hc'
      have haout := hA_out r hr (mapRegionDedup tps θ r)[idx] hc'
      cases hr_mem : regions.contains r
      · simp only [Bool.not_false, ↓reduceIte, fanoutMappedProjs, Bool.false_eq_true]
        rw [List.filterMap_append, List.filterMap_append, hain.2, haout.2, List.append_assoc]
      · have hr_in : r ∈ regions := List.contains_iff_mem.mp hr_mem
        have hmr := hmr_d_eq (hreg_disj r hr_in).mapRegion_eq
        have hc_eq : (mapRegionDedup tps θ r)[idx] = r := getElem_eq_of_eq_singleton hmr hi
        simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, fanoutMappedProjs]
        rw [List.filterMap_append, List.filterMap_append, hA_in_exp r hr_in, hA_out_exp r hr_in,
          (hP_out_exp r hr_in).2, List.filterMap_nil, List.append_nil]
        rw [hc_eq] at hain haout ⊢
        rw [hain.2, haout.2, (hP_out_exp r hr_in).2, List.filterMap_nil, List.append_nil]
    have hedge_r : ∀ idx (hi : idx < (mapRegionDedup tps θ r).length),
        ((A_main_fn r).edgeOutIds.flatMap
          (mapFanoutTargetIds metaList (A_main_fn r).isFannedOut (A_main_fn r).regions idx)).map (·, ([] : List LLBC.DataTy)) =
          (nestedInner_c.filter (fun c_in =>
            (LLBCSharp.outerRegionsOfInnerDagTys paramTys_c retTy_c c_in).contains (mapRegionDedup tps θ r)[idx])).filterMap
            (fun c_in => (LLBCSharp.lookupDagAbsId? (pipeIds_c.zip nestedInner_c) c_in).map
              (fun id_pipe => (id_pipe, ([] : List LLBC.DataTy)))) := by
      intro idx hi
      have hc : (mapRegionDedup tps θ r)[idx] ∈ mapRegionDedup tps θ r := List.getElem_mem hi
      have hc' : (mapRegionDedup tps θ r)[idx] ∈ mapRegion tps θ r := mem_mapRegionDedup_iff.mp hc
      have hlhs_step : ∀ {xs : List LLBC.RegionVar}, (∀ x ∈ xs, x ∈ nestedRegs) →
          (((xs.filter (fun r_in => (outerOf r_in).contains r)).filterMap
              (fun r_in => (pipePairs.find? (fun p => p.2 == r_in)).map Prod.fst)).flatMap
              (mapFanoutTargetIds metaList (!(regions.contains r)) [r] idx)) =
            xs.flatMap (fun r_in =>
              if (outerOf r_in).contains r then
                if !(regions.contains r) && [r] == [r_in] then
                  if idx < (if !(regions.contains r_in) then (mapRegionDedup tps θ r_in).length else 1) then
                    [fanoutAbsId (pipeIdOf r_in) idx]
                  else []
                else
                  if !(regions.contains r_in) then
                    if (mapRegionDedup tps θ r_in).isEmpty then []
                    else (List.range (mapRegionDedup tps θ r_in).length).map (fanoutAbsId (pipeIdOf r_in))
                  else if (mapRegionDedup tps θ r_in).isEmpty then [] else [fanoutAbsId (pipeIdOf r_in) 0]
              else []) := by
        intro xs hxs
        induction xs with
        | nil => rfl
        | cons r_in xs' ihxs =>
          have hr_in := hxs r_in List.mem_cons_self
          have ih' := ihxs (fun x hx => hxs x (List.mem_cons_of_mem _ hx))
          obtain ⟨idp, _, hfp⟩ := find?_zip_fst_eq hlenPipe (hnd_all.filter _) hr_in
          have hpipe_f : (pipePairs.find? (fun p => p.2 == r_in)).map Prod.fst = some (pipeIdOf r_in) := by
            dsimp only [pipeIdOf, pipePairs]; rw [hfp]; rfl
          simp only [List.filter_cons, List.flatMap_cons]
          by_cases hc_in : (outerOf r_in).contains r = true
          · simp only [hc_in, ↓reduceIte, List.filterMap_cons, hpipe_f, List.flatMap_cons]
            rw [ih']
            refine congrArg (· ++ _) ?_
            dsimp only [mapFanoutTargetIds]
            rw [hmeta_pipe r_in hr_in]
            by_cases herr : ((!regions.contains r_in && (mapRegionDedup tps θ r_in).isEmpty) = true)
            · simp only [herr, ↓reduceIte]
              simp only [Bool.and_eq_true] at herr
              rcases herr with ⟨h1, h2⟩
              have hne_rr : [r] ≠ [r_in] := fun h => by
                injection h with hr_eq; subst hr_eq
                have ho_r := (List.mem_filter.mp hr_in).2
                rw [ho] at ho_r; cases ho_r
              have hne_beq : ([r] == [r_in]) = false := beq_false_of_ne hne_rr
              simp only [hne_beq, Bool.and_false, Bool.false_eq_true, ↓reduceIte, h1, h2]
            · have herr_f : (!(regions.contains r_in) && (mapRegionDedup tps θ r_in).isEmpty) = false :=
                Bool.eq_false_iff.mpr herr
              simp only [herr_f, Bool.false_eq_true, ↓reduceIte]
              have hne_rr : ([r] == [r_in]) = false := beq_false_of_ne (fun h => by
                injection h with hr_eq; subst hr_eq
                have ho_r := (List.mem_filter.mp hr_in).2
                rw [ho] at ho_r; cases ho_r)
              simp only [hne_rr, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
              cases hr_in_reg : regions.contains r_in
              · simp only [Bool.not_false, ↓reduceIte]
                have hemp_f : (mapRegionDedup tps θ r_in).isEmpty = false := by
                  rw [hr_in_reg, Bool.not_false, Bool.true_and] at herr
                  exact Bool.eq_false_iff.mpr herr
                simp only [hemp_f, Bool.false_eq_true, ↓reduceIte]
              · have hmr_in := hmr_d_eq (hreg_disj r_in (List.contains_iff_mem.mp hr_in_reg)).mapRegion_eq
                have h01 : (0 : Nat) < 1 := Nat.zero_lt_one
                simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte,
                  hmr_in, List.isEmpty_cons, h01]
          · have hcf : (outerOf r_in).contains r = false := Bool.eq_false_iff.mpr hc_in
            simp only [hcf, Bool.false_eq_true, ↓reduceIte, List.nil_append]
            exact ih'
      have h_rhs_step :
          ((nestedRegs.flatMap (mapRegionDedup tps θ)).filter (fun c_in =>
            (LLBCSharp.outerRegionsOfInnerDagTys paramTys_c retTy_c c_in).contains (mapRegionDedup tps θ r)[idx])).filterMap
              (fun c_in => (LLBCSharp.lookupDagAbsId? (pipeIds_c.zip (nestedRegs.flatMap (mapRegionDedup tps θ))) c_in).map
                (fun id_pipe => (id_pipe, ([] : List LLBC.DataTy)))) =
          (nestedRegs.flatMap fun r_in =>
            if (outerOf r_in).contains r then
              (List.range (mapRegionDedup tps θ r_in).length).map (fun i => fanoutAbsId (pipeIdOf r_in) i)
            else []).map (·, ([] : List LLBC.DataTy)) := by
        rw [List.filter_flatMap, List.filterMap_flatMap, List.map_flatMap]
        apply flatMap_congr_mem
        intro r_in hr_in
        have hr_in_all := (List.mem_filter.mp hr_in).1
        have ho_ne_in : (!(outerOf r_in).isEmpty) = true := (List.mem_filter.mp hr_in).2
        have hp_const : ∀ i (hi' : i < (mapRegionDedup tps θ r_in).length),
            (LLBCSharp.outerRegionsOfInnerDagTys paramTys_c retTy_c (mapRegionDedup tps θ r_in)[i]).contains (mapRegionDedup tps θ r)[idx] =
              (outerOf r_in).contains r := by
          intro i hi'
          have hc_in : (mapRegionDedup tps θ r_in)[i] ∈ mapRegion tps θ r_in :=
            mem_mapRegionDedup_iff.mp (List.getElem_mem hi')
          rw [houter_eq r_in hr_in_all (mapRegionDedup tps θ r_in)[i] hc_in]
          rw [Bool.eq_iff_iff, List.contains_iff_mem, List.contains_iff_mem]
          constructor
          · intro hcm
            have hcexp := (houter_regs r_in hr_in_all ho_ne_in (mapRegionDedup tps θ r)[idx] hcm).2
            have hreq := hinj_mr (mapRegionDedup tps θ r)[idx]
              (List.mem_append_left _ (houter_regs r_in hr_in_all ho_ne_in (mapRegionDedup tps θ r)[idx] hcm).1) r hr
              (mapRegionDedup tps θ r)[idx] (by rw [hcexp.mapRegion_eq]; exact List.mem_cons_self) hc'
            rw [← hreq]; exact hcm
          · intro hrm
            have hrexp := (houter_regs r_in hr_in_all ho_ne_in r hrm).2
            have hceq : (mapRegionDedup tps θ r)[idx] = r := getElem_eq_of_eq_singleton (hmr_d_eq hrexp.mapRegion_eq) hi
            rw [hceq]; exact hrm
        have hg_const : ∀ i (hi' : i < (mapRegionDedup tps θ r_in).length),
            ((LLBCSharp.lookupDagAbsId? (pipeIds_c.zip (nestedRegs.flatMap (mapRegionDedup tps θ))) (mapRegionDedup tps θ r_in)[i]).map
              (fun id_pipe => (id_pipe, ([] : List LLBC.DataTy)))) =
              some (fanoutAbsId (pipeIdOf r_in) (0 + i), ([] : List LLBC.DataTy)) := by
          intro i hi'
          rw [← hni_eq, Nat.zero_add, hlook_pipe r_in hr_in i hi']
          rfl
        have hfm := filter_filterMap_const_eq_range
          (fun c_in => (LLBCSharp.outerRegionsOfInnerDagTys paramTys_c retTy_c c_in).contains (mapRegionDedup tps θ r)[idx])
          (fun c_in => (LLBCSharp.lookupDagAbsId? (pipeIds_c.zip (nestedRegs.flatMap (mapRegionDedup tps θ))) c_in).map
            (fun id_pipe => (id_pipe, ([] : List LLBC.DataTy))))
          ((outerOf r_in).contains r) 0 (mapRegionDedup tps θ r_in)
          (fun i => (fanoutAbsId (pipeIdOf r_in) i, ([] : List LLBC.DataTy)))
          hp_const hg_const
        rw [hfm]
        cases (outerOf r_in).contains r
        · rfl
        · simp [List.map_map, Function.comp_def]
      rw [hni_eq, h_rhs_step]
      dsimp only [A_main_fn, GRegionAbs.isFannedOut, List.length_singleton]
      simp only [beq_self_eq_true, Bool.and_true]
      rw [hlhs_step (fun x hx => hx)]
      congr 1
      apply flatMap_congr_mem
      intro r_in hr_in
      have hr_in_all := (List.mem_filter.mp hr_in).1
      have hne_rr : ([r] == [r_in]) = false := beq_false_of_ne (fun h => by
        injection h with hr_eq; subst hr_eq
        have ho_r := (List.mem_filter.mp hr_in).2
        rw [ho] at ho_r; cases ho_r)
      simp only [hne_rr, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
      cases (outerOf r_in).contains r
      · rfl
      · simp only [↓reduceIte]
        cases hr_in_reg : regions.contains r_in
        · simp only [Bool.not_false, ↓reduceIte]
          cases hemp : (mapRegionDedup tps θ r_in).isEmpty
          · simp
          · have hnil : mapRegionDedup tps θ r_in = [] := by
              cases hm : mapRegionDedup tps θ r_in with | nil => rfl | cons _ _ => rw [hm] at hemp; cases hemp
            simp [hnil]
        · have hmr_in := hmr_d_eq (hreg_disj r_in (List.contains_iff_mem.mp hr_in_reg)).mapRegion_eq
          simp [hmr_in]
    cases hr_mem : regions.contains r
    · have hr_imp : r ∈ imps := (List.mem_append.mp hr).resolve_left (fun h => by
        rw [List.contains_iff_mem.mpr h] at hr_mem; cases hr_mem)
      cases hemp : (mapRegionDedup tps θ r).isEmpty
      · have h_er : (A_main_fn r).isErased tps θ = false := by
          dsimp only [A_main_fn, GRegionAbs.isErased]
          simp only [hr_mem, List.flatMap_cons, List.flatMap_nil, List.append_nil,
            Bool.not_false, Bool.true_and]
          rw [← hmr_d_emp r]; exact hemp
        have h_fan : (A_main_fn r).isFannedOut = true := by
          dsimp only [A_main_fn, GRegionAbs.isFannedOut]
          simp only [hr_mem, Bool.not_false, List.length_singleton, beq_self_eq_true, Bool.and_true]
        have h_fregs : (A_main_fn r).fanoutRegions tps θ = mapRegionDedup tps θ r :=
          hmr_d_fregs r
        dsimp only [substGRegionAbsFanout?]
        rw [h_er, h_fan, h_fregs]
        simp only [Bool.false_eq_true, ↓reduceIte]
        have hmap_flat : ∀ {α β : Type} (f : α → β) (l : List α), l.map f = l.flatMap (fun x => [f x]) := by
          intro _ _ _ l; induction l <;> simp [*]
        rw [hmap_flat]
        refine hzip_flat
          (fun c i => [substGRegionAbsOne false (fun _ => 0) tps θ metaList (A_main_fn r) i [c] (some c)])
          (fun ρ => if nestedInner_c.contains ρ then
              [{ absId := (LLBCSharp.lookupDagAbsId? (pipeIds_c.zip nestedInner_c) ρ).getD 0
                 regions := [ρ]
                 vals := []
                 projs := P_in_c ρ ++ P_out_c ρ
                 waitsOn := ((LLBCSharp.outerRegionsOfInnerDagTys paramTys_c retTy_c ρ).filter
                   (fun ρ' => regions_c.contains ρ')).filterMap (LLBCSharp.lookupDagAbsId? (absIds_c.zip regions_c))
                 edgeOutTys := [((LLBCSharp.lookupDagAbsId? (absIds_c.zip regions_c) ρ).getD 0, [])]
                 noPureShr := noPureShr },
               { absId := (LLBCSharp.lookupDagAbsId? (absIds_c.zip regions_c) ρ).getD 0
                 regions := [ρ]
                 vals := (A_in_c ρ).1 ++ (A_out_c ρ).1
                 projs := (A_in_c ρ).2 ++ (A_out_c ρ).2
                 waitsOn := (LLBCSharp.lookupDagAbsId? (pipeIds_c.zip nestedInner_c) ρ).getD 0 ::
                   ((LLBCSharp.outlivesChildrenFor regions_c nestedInner_c
                       (LLBCSharp.outerRegionsOfInnerDagTys paramTys_c retTy_c) [] ρ).filterMap
                     (LLBCSharp.lookupDagAbsId? (absIds_c.zip regions_c)))
                 edgeOutTys :=
                   ((nestedInner_c.filter (fun r_in =>
                       (LLBCSharp.outerRegionsOfInnerDagTys paramTys_c retTy_c r_in).contains ρ)).filterMap
                     (fun r_in => (LLBCSharp.lookupDagAbsId? (pipeIds_c.zip nestedInner_c) r_in).map (·, []))) ++
                   ((regions_c.filter (fun r_long =>
                       (LLBCSharp.outlivesChildrenFor regions_c nestedInner_c
                         (LLBCSharp.outerRegionsOfInnerDagTys paramTys_c retTy_c) [] r_long).contains ρ)).filterMap
                     (fun r_long => (LLBCSharp.lookupDagAbsId? (absIds_c.zip regions_c) r_long).map (·, [])))
                 noPureShr := noPureShr }]
            else
              [{ absId := (LLBCSharp.lookupDagAbsId? (absIds_c.zip regions_c) ρ).getD 0
                 regions := [ρ]
                 vals := (A_in_c ρ).1 ++ (A_out_c ρ).1
                 projs := (A_in_c ρ).2 ++ (A_out_c ρ).2
                 waitsOn := (LLBCSharp.outlivesChildrenFor regions_c nestedInner_c
                     (LLBCSharp.outerRegionsOfInnerDagTys paramTys_c retTy_c) [] ρ).filterMap
                   (LLBCSharp.lookupDagAbsId? (absIds_c.zip regions_c))
                 edgeOutTys :=
                   ((nestedInner_c.filter (fun r_in =>
                       (LLBCSharp.outerRegionsOfInnerDagTys paramTys_c retTy_c r_in).contains ρ)).filterMap
                     (fun r_in => (LLBCSharp.lookupDagAbsId? (pipeIds_c.zip nestedInner_c) r_in).map (·, []))) ++
                   ((regions_c.filter (fun r_long =>
                       (LLBCSharp.outlivesChildrenFor regions_c nestedInner_c
                         (LLBCSharp.outerRegionsOfInnerDagTys paramTys_c retTy_c) [] r_long).contains ρ)).filterMap
                     (fun r_long => (LLBCSharp.lookupDagAbsId? (absIds_c.zip regions_c) r_long).map (·, [])))
                 noPureShr := noPureShr }])
          0 (mapRegionDedup tps θ r) (fun idx hi => ?_)
        rw [Nat.zero_add]
        have hc : (mapRegionDedup tps θ r)[idx] ∈ mapRegionDedup tps θ r := List.getElem_mem hi
        have hcn : nestedInner_c.contains (mapRegionDedup tps θ r)[idx] = false := by
          rw [hni_contains (mapRegionDedup tps θ r)[idx] hc, ho]; rfl
        have hlm := hlook_main r hr idx hi
        have hed0 := hedge_r idx hi
        have hmp0 := hmain_projs_r idx hi
        simp only [hr_mem, Bool.not_false, ↓reduceIte] at hmp0
        have hv0 := hvals_r idx hi
        dsimp only [substGRegionAbsOne]
        dsimp only [A_main_fn] at hmp0 hv0 ⊢
        simp only [hcn, Bool.false_eq_true, ↓reduceIte, LLBCSharp.outlivesChildrenFor,
          List.filterMap_nil, List.eraseDups_nil, fanoutExtraVals, List.append_nil,
          List.flatMap_nil]
        have hf_empty : regions_c.filter (fun _ => ([]: List LLBC.RegionVar).contains (mapRegionDedup tps θ r)[idx]) = [] := by
          have hl : ∀ xs : List LLBC.RegionVar,
              xs.filter (fun _ => ([]: List LLBC.RegionVar).contains (mapRegionDedup tps θ r)[idx]) = [] := fun xs => by
            induction xs with | nil => rfl | cons _ _ ihl => simp only [List.filter_cons, List.contains_nil, Bool.false_eq_true, ↓reduceIte]; exact ihl
          exact hl regions_c
        rw [hlm]; dsimp only [Option.getD]
        rw [hv0, hmp0, hed0, hf_empty, List.filterMap_nil, List.append_nil]
      · have hnil : mapRegionDedup tps θ r = [] := by
          cases hm : mapRegionDedup tps θ r with | nil => rfl | cons _ _ => rw [hm] at hemp; cases hemp
        have h_er : (A_main_fn r).isErased tps θ = true := by
          dsimp only [A_main_fn, GRegionAbs.isErased]
          simp only [hr_mem, List.flatMap_cons, List.flatMap_nil, List.append_nil,
            Bool.not_false, Bool.true_and]
          rw [← hmr_d_emp r, hnil]; rfl
        dsimp only [substGRegionAbsFanout?]
        rw [h_er, hnil]
        rfl
    · have hr_in : r ∈ regions := List.contains_iff_mem.mp hr_mem
      have hmr := hmr_d_eq (hreg_disj r hr_in).mapRegion_eq
      dsimp only [substGRegionAbsFanout?, A_main_fn]
      simp only [hr_mem, GRegionAbs.isErased, GRegionAbs.isFannedOut, GRegionAbs.fanoutRegions,
        Bool.not_true, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
      rw [hmr_d_fregs r, hmr]
      simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
      have hhi : 0 < (mapRegionDedup tps θ r).length := by rw [hmr]; exact Nat.zero_lt_one
      have hc0 : (mapRegionDedup tps θ r)[0]'hhi = r := getElem_eq_of_eq_singleton hmr hhi
      have hcn : nestedInner_c.contains r = false := by
        rw [hni_contains r (hmr ▸ List.mem_cons_self), ho]; rfl
      have hlm := hlook_main r hr 0 hhi
      rw [hc0] at hlm
      have hed0 := hedge_r 0 hhi
      dsimp only [A_main_fn, GRegionAbs.isFannedOut, List.length_singleton] at hed0
      simp only [hr_mem, Bool.not_true, beq_self_eq_true, Bool.and_true] at hed0
      rw [hc0] at hed0
      have hmp0 := hmain_projs_r 0 hhi
      simp only [hr_mem, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hmp0; rw [hc0] at hmp0
      have hv0 := hvals_r 0 hhi
      simp only [beq_self_eq_true, ↓reduceIte] at hv0
      rw [hc0] at hv0
      dsimp only [substGRegionAbsOne, A_main_fn]
      simp only [hcn, GRegionAbs.isFannedOut, List.length_singleton, beq_self_eq_true,
        Bool.and_true, Bool.false_eq_true, ↓reduceIte, LLBCSharp.outlivesChildrenFor,
        List.filterMap_nil, List.eraseDups_nil, fanoutExtraVals, List.append_nil, List.flatMap_nil]
      have hf_empty : regions_c.filter (fun _ => ([]: List LLBC.RegionVar).contains r) = [] := by
        have hl : ∀ xs : List LLBC.RegionVar,
            xs.filter (fun _ => ([]: List LLBC.RegionVar).contains r) = [] := fun xs => by
          induction xs with | nil => rfl | cons _ _ ihl => simp only [List.filter_cons, List.contains_nil, Bool.false_eq_true, ↓reduceIte]; exact ihl
        exact hl regions_c
      rw [hlm]; dsimp only [Option.getD]
      rw [hv0, hmp0, hed0, hf_empty, List.filterMap_nil, List.append_nil]
  · have hof : (outerOf r).isEmpty = false := Bool.eq_false_iff.mpr ho
    have hr_nest : r ∈ nestedRegs := List.mem_filter.mpr ⟨hr, by simp [hof]⟩
    have ho_ne : (!(outerOf r).isEmpty) = true := by simp [hof]
    simp only [hof, Bool.false_eq_true, ↓reduceIte]
    have hpipe_projs_r : ∀ idx (hi : idx < (mapRegionDedup tps θ r).length),
        fanoutMappedProjs false tps θ (if !(regions.contains r) then some (mapRegionDedup tps θ r)[idx] else none)
          (P_in r ++ P_out r) =
          P_in_c (mapRegionDedup tps θ r)[idx] ++ P_out_c (mapRegionDedup tps θ r)[idx] := by
      intro idx hi
      have hc : (mapRegionDedup tps θ r)[idx] ∈ mapRegionDedup tps θ r := List.getElem_mem hi
      have hc' : (mapRegionDedup tps θ r)[idx] ∈ mapRegion tps θ r := mem_mapRegionDedup_iff.mp hc
      cases hr_mem : regions.contains r
      · dsimp only [fanoutMappedProjs]
        simp only [Bool.not_false, ↓reduceIte, Bool.false_eq_true]
        rw [List.filterMap_append, hP_in r hr (mapRegionDedup tps θ r)[idx] hc', hP_out r hr (mapRegionDedup tps θ r)[idx] hc']
      · have hr_in : r ∈ regions := List.contains_iff_mem.mp hr_mem
        have hmr_raw := (hreg_disj r hr_in).mapRegion_eq
        have hmr := hmr_d_eq hmr_raw
        have hc_eq : (mapRegionDedup tps θ r)[idx] = r := getElem_eq_of_eq_singleton hmr hi
        dsimp only [fanoutMappedProjs]
        simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
        rw [List.filterMap_append, hP_in_exp r hr_in, (hP_out_exp r hr_in).1, List.filterMap_nil,
          List.append_nil, hc_eq, hP_in r hr r (hmr_raw ▸ List.mem_cons_self),
          hP_out r hr r (hmr_raw ▸ List.mem_cons_self), (hP_out_exp r hr_in).1, List.filterMap_nil, List.append_nil]
    have hmain_projs_r : ∀ idx (hi : idx < (mapRegionDedup tps θ r).length),
        fanoutMappedProjs false tps θ (if !(regions.contains r) then some (mapRegionDedup tps θ r)[idx] else none)
          (A_in_projs r ++ (A_out r).2 ++ M_out r) =
          (A_in_c (mapRegionDedup tps θ r)[idx]).2 ++ (A_out_c (mapRegionDedup tps θ r)[idx]).2 := by
      intro idx hi
      have hc : (mapRegionDedup tps θ r)[idx] ∈ mapRegionDedup tps θ r := List.getElem_mem hi
      have hc' : (mapRegionDedup tps θ r)[idx] ∈ mapRegion tps θ r := mem_mapRegionDedup_iff.mp hc
      have hain := hA_in r hr (mapRegionDedup tps θ r)[idx] hc'
      have haout := hA_out r hr (mapRegionDedup tps θ r)[idx] hc'
      cases hr_mem : regions.contains r
      · dsimp only [fanoutMappedProjs]
        simp only [Bool.not_false, Bool.false_eq_true, ↓reduceIte]
        rw [List.filterMap_append, List.filterMap_append, hain.2, haout.2, List.append_assoc]
      · have hr_in : r ∈ regions := List.contains_iff_mem.mp hr_mem
        have hmr := hmr_d_eq (hreg_disj r hr_in).mapRegion_eq
        have hc_eq : (mapRegionDedup tps θ r)[idx] = r := getElem_eq_of_eq_singleton hmr hi
        dsimp only [fanoutMappedProjs]
        simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
        rw [List.filterMap_append, List.filterMap_append, hA_in_exp r hr_in, hA_out_exp r hr_in,
          (hP_out_exp r hr_in).2, List.filterMap_nil, List.append_nil]
        rw [hc_eq] at hain haout ⊢
        rw [hain.2, haout.2, (hP_out_exp r hr_in).2, List.filterMap_nil, List.append_nil]
    have hpipe_waits_r : ∀ idx (hi : idx < (mapRegionDedup tps θ r).length),
        (A_pipe_fn r).waitsOn.flatMap
          (mapFanoutTargetIds metaList (A_pipe_fn r).isFannedOut (A_pipe_fn r).regions idx) =
          ((LLBCSharp.outerRegionsOfInnerDagTys paramTys_c retTy_c (mapRegionDedup tps θ r)[idx]).filter
            (fun ρ' => regions_c.contains ρ')).filterMap
            (LLBCSharp.lookupDagAbsId? (absIds_c.zip regions_c)) := by
      intro idx hi
      have hc : (mapRegionDedup tps θ r)[idx] ∈ mapRegion tps θ r :=
        mem_mapRegionDedup_iff.mp (List.getElem_mem hi)
      rw [houter_eq r hr (mapRegionDedup tps θ r)[idx] hc]
      have hstep_w : ∀ {xs : List LLBC.RegionVar}, (∀ ρ ∈ xs, ρ ∈ regions ∧ ExplicitRegScoped tps θ ρ) →
          ((xs.filterMap (fun ρ => (mainPairs.find? (fun p => p.2 == ρ)).map Prod.fst)).flatMap
            (mapFanoutTargetIds metaList (!(regions.contains r)) [r] idx)) =
          ((xs.filter (fun ρ' => regions_c.contains ρ')).filterMap
            (LLBCSharp.lookupDagAbsId? (absIds_c.zip regions_c))) := by
        intro xs hxs
        induction xs with
        | nil => rfl
        | cons ρ xs' ihxs =>
          have hρ := hxs ρ List.mem_cons_self
          have ih' := ihxs (fun x hx => hxs x (List.mem_cons_of_mem _ hx))
          have hρ_all : ρ ∈ allRegs := List.mem_append_left _ hρ.1
          obtain ⟨idm, hmap_m, _⟩ := find?_zip_main_some hlenAbs hlenImp hnd_all hρ_all
          have hρ_mr := hmr_d_eq hρ.2.mapRegion_eq
          have hρ_regc : regions_c.contains ρ = true := List.contains_iff_mem.mpr
            (List.mem_flatMap.mpr ⟨ρ, hρ_all, hρ_mr ▸ List.mem_cons_self⟩)
          have hlook_ρ : LLBCSharp.lookupDagAbsId? (absIds_c.zip regions_c) ρ =
              some (fanoutAbsId (mainIdOf ρ) 0) := by
            have h0 : 0 < (mapRegionDedup tps θ ρ).length := by rw [hρ_mr]; exact Nat.zero_lt_one
            have hl := hlook_main ρ hρ_all 0 h0
            simpa [hρ_mr] using hl
          simp only [List.filterMap_cons, List.filter_cons, hρ_regc, ↓reduceIte]
          have hmp_find : (mainPairs.find? (fun p => p.2 == ρ)).map Prod.fst = some (mainIdOf ρ) := by
            dsimp only [mainIdOf, mainPairs]; rw [hmap_m]; rfl
          rw [hmp_find]
          rw [List.flatMap_cons, hlook_ρ, ih']
          simp only [mapFanoutTargetIds]
          rw [hmeta_main ρ hρ_all]
          have hρ_in_reg : regions.contains ρ = true := List.contains_iff_mem.mpr hρ.1
          simp only [hρ_in_reg, Bool.not_true, Bool.false_eq_true, ↓reduceIte, Bool.false_and,
            hρ_mr, List.isEmpty_cons, Nat.zero_lt_one, List.singleton_append]
      dsimp only [A_pipe_fn, GRegionAbs.isFannedOut, List.length_singleton]
      simp only [beq_self_eq_true, Bool.and_true]
      exact hstep_w (houter_regs r hr ho_ne)
    have hnest_empty_r : ∀ idx (hi : idx < (mapRegionDedup tps θ r).length),
        (nestedInner_c.filter (fun c_in =>
          (LLBCSharp.outerRegionsOfInnerDagTys paramTys_c retTy_c c_in).contains (mapRegionDedup tps θ r)[idx])).filterMap
            (fun c_in => (LLBCSharp.lookupDagAbsId? (pipeIds_c.zip nestedInner_c) c_in).map
              (fun id_pipe => (id_pipe, ([] : List LLBC.DataTy)))) = [] := by
      intro idx hi
      have hc : (mapRegionDedup tps θ r)[idx] ∈ mapRegion tps θ r :=
        mem_mapRegionDedup_iff.mp (List.getElem_mem hi)
      rw [hni_eq, List.filterMap_eq_nil_iff]
      intro c_in hc_in_f
      exfalso
      have hc_in_mem := (List.mem_filter.mp hc_in_f).1
      have hcont := (List.mem_filter.mp hc_in_f).2
      rw [List.mem_flatMap] at hc_in_mem
      rcases hc_in_mem with ⟨r_in, hr_in_nest, hc_in_mr⟩
      have hr_in_all := (List.mem_filter.mp hr_in_nest).1
      have ho_ne_in := (List.mem_filter.mp hr_in_nest).2
      rw [houter_eq r_in hr_in_all c_in (mem_mapRegionDedup_iff.mp hc_in_mr), List.contains_iff_mem] at hcont
      have hcexp := (houter_regs r_in hr_in_all ho_ne_in (mapRegionDedup tps θ r)[idx] hcont).2
      have hreq := hinj_mr (mapRegionDedup tps θ r)[idx]
        (List.mem_append_left _ (houter_regs r_in hr_in_all ho_ne_in (mapRegionDedup tps θ r)[idx] hcont).1) r hr
        (mapRegionDedup tps θ r)[idx] (by rw [hcexp.mapRegion_eq]; exact List.mem_cons_self) hc
      dsimp only [outerOf] at ho_ne
      rw [← hreq] at ho_ne
      have hemp := hno_chain r_in hr_in_all (mapRegionDedup tps θ r)[idx] hcont
      rw [hemp] at ho_ne; cases ho_ne
    have hpipe_edge_r : ∀ idx (hi : idx < (mapRegionDedup tps θ r).length),
        ((A_pipe_fn r).edgeOutIds.flatMap
          (mapFanoutTargetIds metaList (A_pipe_fn r).isFannedOut (A_pipe_fn r).regions idx)).map
            (fun x => (x, ([] : List LLBC.DataTy))) =
          [(fanoutAbsId (mainIdOf r) idx, [])] := by
      intro idx hi
      dsimp only [A_pipe_fn, GRegionAbs.isFannedOut, List.length_singleton, beq_self_eq_true,
        List.flatMap_cons, List.flatMap_nil, List.append_nil]
      cases hr_mem : regions.contains r
      · simp only [Bool.not_false, beq_self_eq_true, Bool.true_and, List.flatMap_cons,
          List.flatMap_nil, List.append_nil]
        simp only [mapFanoutTargetIds]
        rw [hmeta_main r hr]
        have hemp_f : (mapRegionDedup tps θ r).isEmpty = false := by
          cases hm : mapRegionDedup tps θ r with | nil => rw [hm] at hi; cases hi | cons _ _ => rfl
        simp only [hr_mem, hemp_f, Bool.not_false, Bool.false_eq_true, beq_self_eq_true,
          ↓reduceIte, Bool.true_and, hi, List.map_cons, List.map_nil]
      · simp only [Bool.not_true, Bool.false_and, List.flatMap_cons, List.flatMap_nil,
          List.append_nil]
        simp only [mapFanoutTargetIds]
        rw [hmeta_main r hr]
        have hmr := hmr_d_eq (hreg_disj r (List.contains_iff_mem.mp hr_mem)).mapRegion_eq
        have hidx0 : idx = 0 := by rw [hmr] at hi; simp only [List.length_singleton] at hi; omega
        subst hidx0
        have h01 : (0 : Nat) < 1 := Nat.zero_lt_one
        simp only [hr_mem, Bool.not_true, Bool.false_eq_true, ↓reduceIte, Bool.false_and,
          h01, List.map_cons, List.map_nil]
    have hmain_wait_r : ∀ idx (hi : idx < (mapRegionDedup tps θ r).length),
        (A_main_wait_fn r).waitsOn.flatMap
          (mapFanoutTargetIds metaList (A_main_wait_fn r).isFannedOut (A_main_wait_fn r).regions idx) =
          [fanoutAbsId (pipeIdOf r) idx] := by
      intro idx hi
      dsimp only [A_main_wait_fn, A_main_fn, GRegionAbs.isFannedOut, List.length_singleton,
        beq_self_eq_true, List.flatMap_cons, List.flatMap_nil, List.append_nil]
      cases hr_mem : regions.contains r
      · simp only [Bool.not_false, beq_self_eq_true, Bool.true_and, List.flatMap_cons,
          List.flatMap_nil, List.append_nil]
        simp only [mapFanoutTargetIds]
        rw [hmeta_pipe r hr_nest]
        have hemp_f : (mapRegionDedup tps θ r).isEmpty = false := by
          cases hm : mapRegionDedup tps θ r with | nil => rw [hm] at hi; cases hi | cons _ _ => rfl
        simp only [hr_mem, hemp_f, Bool.not_false, Bool.false_eq_true, beq_self_eq_true,
          ↓reduceIte, Bool.true_and, hi]
      · simp only [Bool.not_true, Bool.false_and, List.flatMap_cons, List.flatMap_nil,
          List.append_nil]
        simp only [mapFanoutTargetIds]
        rw [hmeta_pipe r hr_nest]
        have hmr := hmr_d_eq (hreg_disj r (List.contains_iff_mem.mp hr_mem)).mapRegion_eq
        have hidx0 : idx = 0 := by rw [hmr] at hi; simp only [List.length_singleton] at hi; omega
        subst hidx0
        have h01 : (0 : Nat) < 1 := Nat.zero_lt_one
        simp only [hr_mem, Bool.not_true, Bool.false_eq_true, ↓reduceIte, Bool.false_and, h01]
    cases hr_mem : regions.contains r
    · have hfpair : isFanoutPipeMainPair (A_pipe_fn r) (A_main_wait_fn r) = true := by
        dsimp only [isFanoutPipeMainPair, GRegionAbs.isFannedOut, A_pipe_fn, A_main_wait_fn, A_main_fn]
        simp only [hr_mem, Bool.not_false, List.length_singleton, beq_self_eq_true, Bool.and_true,
          List.contains_cons, List.contains_nil, Bool.or_false]
      cases hemp : (mapRegionDedup tps θ r).isEmpty
      · have h_er_p : (A_pipe_fn r).isErased tps θ = false := by
          dsimp only [A_pipe_fn, GRegionAbs.isErased]
          simp only [hr_mem, List.flatMap_cons, List.flatMap_nil, List.append_nil,
            Bool.not_false, Bool.true_and]
          rw [← hmr_d_emp r]; exact hemp
        have h_er_m : (A_main_wait_fn r).isErased tps θ = false := by
          dsimp only [A_main_wait_fn, A_main_fn, GRegionAbs.isErased]
          simp only [hr_mem, List.flatMap_cons, List.flatMap_nil, List.append_nil,
            Bool.not_false, Bool.true_and]
          rw [← hmr_d_emp r]; exact hemp
        have h_fan_p : (A_pipe_fn r).isFannedOut = true := by
          dsimp only [A_pipe_fn, GRegionAbs.isFannedOut]
          simp only [hr_mem, Bool.not_false, List.length_singleton, beq_self_eq_true, Bool.and_true]
        have h_fan_m : (A_main_wait_fn r).isFannedOut = true := by
          dsimp only [A_main_wait_fn, A_main_fn, GRegionAbs.isFannedOut]
          simp only [hr_mem, Bool.not_false, List.length_singleton, beq_self_eq_true, Bool.and_true]
        have h_fregs_p : (A_pipe_fn r).fanoutRegions tps θ = mapRegionDedup tps θ r :=
          hmr_d_fregs r
        have h_fregs_m : (A_main_wait_fn r).fanoutRegions tps θ = mapRegionDedup tps θ r :=
          hmr_d_fregs r
        simp only [hfpair, ↓reduceIte, substGRegionAbsFanout?, h_er_p, h_er_m, h_fan_p, h_fan_m,
          h_fregs_p, h_fregs_m, Bool.false_eq_true]
        rw [interleavePairs_map_zipIdx]
        refine hzip_flat
          (fun c i =>
            [substGRegionAbsOne false (fun _ => 0) tps θ metaList (A_pipe_fn r) i [c] (some c),
             substGRegionAbsOne false (fun _ => 0) tps θ metaList (A_main_wait_fn r) i [c] (some c)])
          (fun ρ => if nestedInner_c.contains ρ then
              [{ absId := (LLBCSharp.lookupDagAbsId? (pipeIds_c.zip nestedInner_c) ρ).getD 0
                 regions := [ρ]
                 vals := []
                 projs := P_in_c ρ ++ P_out_c ρ
                 waitsOn := ((LLBCSharp.outerRegionsOfInnerDagTys paramTys_c retTy_c ρ).filter
                   (fun ρ' => regions_c.contains ρ')).filterMap (LLBCSharp.lookupDagAbsId? (absIds_c.zip regions_c))
                 edgeOutTys := [((LLBCSharp.lookupDagAbsId? (absIds_c.zip regions_c) ρ).getD 0, [])]
                 noPureShr := noPureShr },
               { absId := (LLBCSharp.lookupDagAbsId? (absIds_c.zip regions_c) ρ).getD 0
                 regions := [ρ]
                 vals := (A_in_c ρ).1 ++ (A_out_c ρ).1
                 projs := (A_in_c ρ).2 ++ (A_out_c ρ).2
                 waitsOn := (LLBCSharp.lookupDagAbsId? (pipeIds_c.zip nestedInner_c) ρ).getD 0 ::
                   ((LLBCSharp.outlivesChildrenFor regions_c nestedInner_c
                       (LLBCSharp.outerRegionsOfInnerDagTys paramTys_c retTy_c) [] ρ).filterMap
                     (LLBCSharp.lookupDagAbsId? (absIds_c.zip regions_c)))
                 edgeOutTys :=
                   ((nestedInner_c.filter (fun r_in =>
                       (LLBCSharp.outerRegionsOfInnerDagTys paramTys_c retTy_c r_in).contains ρ)).filterMap
                     (fun r_in => (LLBCSharp.lookupDagAbsId? (pipeIds_c.zip nestedInner_c) r_in).map (·, []))) ++
                   ((regions_c.filter (fun r_long =>
                       (LLBCSharp.outlivesChildrenFor regions_c nestedInner_c
                         (LLBCSharp.outerRegionsOfInnerDagTys paramTys_c retTy_c) [] r_long).contains ρ)).filterMap
                     (fun r_long => (LLBCSharp.lookupDagAbsId? (absIds_c.zip regions_c) r_long).map (·, [])))
                 noPureShr := noPureShr }]
            else
              [{ absId := (LLBCSharp.lookupDagAbsId? (absIds_c.zip regions_c) ρ).getD 0
                 regions := [ρ]
                 vals := (A_in_c ρ).1 ++ (A_out_c ρ).1
                 projs := (A_in_c ρ).2 ++ (A_out_c ρ).2
                 waitsOn := (LLBCSharp.outlivesChildrenFor regions_c nestedInner_c
                     (LLBCSharp.outerRegionsOfInnerDagTys paramTys_c retTy_c) [] ρ).filterMap
                   (LLBCSharp.lookupDagAbsId? (absIds_c.zip regions_c))
                 edgeOutTys :=
                   ((nestedInner_c.filter (fun r_in =>
                       (LLBCSharp.outerRegionsOfInnerDagTys paramTys_c retTy_c r_in).contains ρ)).filterMap
                     (fun r_in => (LLBCSharp.lookupDagAbsId? (pipeIds_c.zip nestedInner_c) r_in).map (·, []))) ++
                   ((regions_c.filter (fun r_long =>
                       (LLBCSharp.outlivesChildrenFor regions_c nestedInner_c
                         (LLBCSharp.outerRegionsOfInnerDagTys paramTys_c retTy_c) [] r_long).contains ρ)).filterMap
                     (fun r_long => (LLBCSharp.lookupDagAbsId? (absIds_c.zip regions_c) r_long).map (·, [])))
                 noPureShr := noPureShr }])
          0 (mapRegionDedup tps θ r) (fun idx hi => ?_)
        rw [Nat.zero_add]
        have hc : (mapRegionDedup tps θ r)[idx] ∈ mapRegionDedup tps θ r := List.getElem_mem hi
        have hcn : nestedInner_c.contains (mapRegionDedup tps θ r)[idx] = true := by
          rw [hni_contains (mapRegionDedup tps θ r)[idx] hc, ho_ne]
        have hlm := hlook_main r hr idx hi
        have hlp := hlook_pipe r hr_nest idx hi
        have hpw := hpipe_waits_r idx hi
        have hpe := hpipe_edge_r idx hi
        have hmw := hmain_wait_r idx hi
        have hne := hnest_empty_r idx hi
        have hpp := hpipe_projs_r idx hi
        have hmp := hmain_projs_r idx hi
        have hv0 := hvals_r idx hi
        simp only [hr_mem, Bool.not_false, ↓reduceIte] at hpp hmp
        dsimp only [substGRegionAbsOne, A_pipe_fn, A_main_wait_fn, A_main_fn] at hpw hpe hmw ⊢
        simp only [hcn, ↓reduceIte, LLBCSharp.outlivesChildrenFor, List.filterMap_nil,
          List.eraseDups_nil, fanoutExtraVals, Bool.false_eq_true, List.map_nil, ite_self,
          List.nil_append, List.flatMap_nil]
        have hf_empty : regions_c.filter (fun _ => ([]: List LLBC.RegionVar).contains (mapRegionDedup tps θ r)[idx]) = [] := by
          have hl : ∀ xs : List LLBC.RegionVar,
              xs.filter (fun _ => ([]: List LLBC.RegionVar).contains (mapRegionDedup tps θ r)[idx]) = [] := fun xs => by
            induction xs with | nil => rfl | cons _ _ ihl => simp only [List.filter_cons, List.contains_nil, Bool.false_eq_true, ↓reduceIte]; exact ihl
          exact hl regions_c
        rw [hlm, hlp]; dsimp only [Option.getD]
        rw [hpw, hpe, hmw, hne, hpp, hv0, hmp, hf_empty, List.filterMap_nil, List.append_nil]
        rfl
      · have hnil : mapRegionDedup tps θ r = [] := by
          cases hm : mapRegionDedup tps θ r with | nil => rfl | cons _ _ => rw [hm] at hemp; cases hemp
        have h_er_p : (A_pipe_fn r).isErased tps θ = true := by
          dsimp only [A_pipe_fn, GRegionAbs.isErased]
          simp only [hr_mem, List.flatMap_cons, List.flatMap_nil, List.append_nil,
            Bool.not_false, Bool.true_and]
          rw [← hmr_d_emp r, hnil]; rfl
        have h_er_m : (A_main_wait_fn r).isErased tps θ = true := by
          dsimp only [A_main_wait_fn, A_main_fn, GRegionAbs.isErased]
          simp only [hr_mem, List.flatMap_cons, List.flatMap_nil, List.append_nil,
            Bool.not_false, Bool.true_and]
          rw [← hmr_d_emp r, hnil]; rfl
        simp only [hfpair, ↓reduceIte, substGRegionAbsFanout?, h_er_p, h_er_m, hnil]
        rfl
    · have hr_in : r ∈ regions := List.contains_iff_mem.mp hr_mem
      have hmr := hmr_d_eq (hreg_disj r hr_in).mapRegion_eq
      have hfpair : isFanoutPipeMainPair (A_pipe_fn r) (A_main_wait_fn r) = false := by
        dsimp only [isFanoutPipeMainPair, GRegionAbs.isFannedOut, A_pipe_fn]
        simp only [hr_mem, Bool.not_true, Bool.false_and]
      have h_er_p : (A_pipe_fn r).isErased tps θ = false := by
        dsimp only [A_pipe_fn, GRegionAbs.isErased]
        simp only [hr_mem, Bool.not_true, Bool.false_and]
      have h_er_m : (A_main_wait_fn r).isErased tps θ = false := by
        dsimp only [A_main_wait_fn, A_main_fn, GRegionAbs.isErased]
        simp only [hr_mem, Bool.not_true, Bool.false_and]
      have h_fan_p : (A_pipe_fn r).isFannedOut = false := by
        dsimp only [A_pipe_fn, GRegionAbs.isFannedOut]
        simp only [hr_mem, Bool.not_true, Bool.false_and]
      have h_fan_m : (A_main_wait_fn r).isFannedOut = false := by
        dsimp only [A_main_wait_fn, A_main_fn, GRegionAbs.isFannedOut]
        simp only [hr_mem, Bool.not_true, Bool.false_and]
      have h_fregs_p : (A_pipe_fn r).fanoutRegions tps θ = [r] :=
        (hmr_d_fregs r).trans hmr
      have h_fregs_m : (A_main_wait_fn r).fanoutRegions tps θ = [r] :=
        (hmr_d_fregs r).trans hmr
      simp only [hfpair, Bool.false_eq_true, ↓reduceIte, substGRegionAbsFanout?, h_er_p, h_er_m,
        h_fan_p, h_fan_m, h_fregs_p, h_fregs_m, List.singleton_append, hmr,
        List.flatMap_cons, List.flatMap_nil, List.append_nil]
      have hhi : 0 < (mapRegionDedup tps θ r).length := by rw [hmr]; exact Nat.zero_lt_one
      have hc0 : (mapRegionDedup tps θ r)[0]'hhi = r := getElem_eq_of_eq_singleton hmr hhi
      have hcn : nestedInner_c.contains r = true := by
        rw [hni_contains r (hmr ▸ List.mem_cons_self), ho_ne]
      have hlm := hlook_main r hr 0 hhi; rw [hc0] at hlm
      have hlp := hlook_pipe r hr_nest 0 hhi; rw [hc0] at hlp
      have hpw := hpipe_waits_r 0 hhi
      dsimp only [A_pipe_fn, GRegionAbs.isFannedOut, List.length_singleton] at hpw
      simp only [hr_mem, Bool.not_true, beq_self_eq_true, Bool.and_true] at hpw
      rw [hc0] at hpw
      have hpe := hpipe_edge_r 0 hhi
      dsimp only [A_pipe_fn, GRegionAbs.isFannedOut, List.length_singleton] at hpe
      simp only [hr_mem, Bool.not_true, beq_self_eq_true, Bool.and_true] at hpe
      have hmw := hmain_wait_r 0 hhi
      dsimp only [A_main_wait_fn, A_main_fn, GRegionAbs.isFannedOut, List.length_singleton] at hmw
      simp only [hr_mem, Bool.not_true, beq_self_eq_true, Bool.and_true] at hmw
      have hne := hnest_empty_r 0 hhi; rw [hc0] at hne
      have hpp := hpipe_projs_r 0 hhi; simp only [hr_mem, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hpp; rw [hc0] at hpp
      have hmp := hmain_projs_r 0 hhi; simp only [hr_mem, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hmp; rw [hc0] at hmp
      have hv0 := hvals_r 0 hhi
      simp only [beq_self_eq_true, ↓reduceIte] at hv0
      rw [hc0] at hv0
      dsimp only [regions_c] at hlm hpw
      dsimp only [substGRegionAbsOne, A_pipe_fn, A_main_wait_fn, A_main_fn] at hpw hpe hmw ⊢
      simp only [hcn, hr_mem, GRegionAbs.isFannedOut, List.length_singleton, beq_self_eq_true,
        Bool.and_true, Bool.not_true, ↓reduceIte, LLBCSharp.outlivesChildrenFor, List.filterMap_nil,
        List.eraseDups_nil, fanoutExtraVals, Bool.false_eq_true, List.map_nil,
        List.nil_append, List.flatMap_nil]
      have hf_empty : (allRegs.flatMap (mapRegionDedup tps θ)).filter (fun _ => ([]: List LLBC.RegionVar).contains r) = [] := by
        have hl : ∀ xs : List LLBC.RegionVar,
            xs.filter (fun _ => ([]: List LLBC.RegionVar).contains r) = [] := fun xs => by
          induction xs with | nil => rfl | cons _ _ ihl => simp only [List.filter_cons, List.contains_nil, Bool.false_eq_true, ↓reduceIte]; exact ihl
        exact hl (allRegs.flatMap (mapRegionDedup tps θ))
      rw [hlm, hlp]; dsimp only [Option.getD]
      rw [hpw, hpe, hmw, hne, hpp, hv0, hmp, hf_empty, List.filterMap_nil, List.append_nil]
      rfl

private theorem buildCallAbsList_substGAbsListFanout_flat {tps : List TyParamDecl} {fnRegs : List LLBC.RegionVar}
    {θ : TySubst} (hval : ValidTySubstMulti tps fnRegs θ)
    (himp_uniq : ∀ tp ∈ tps, ∀ tp' ∈ tps, tp'.id ≠ tp.id →
      tp.implicitRegion.isSome → tp'.implicitRegion ≠ tp.implicitRegion)
    (htp_uniq : ∀ tp₁ ∈ tps, ∀ tp₂ ∈ tps, tp₁.id = tp₂.id → tp₁.implicitRegion = tp₂.implicitRegion)
    {regions : List LLBC.RegionVar} (hreg_disj : ∀ r ∈ regions, ExplicitRegScoped tps θ r)
    (hnodupRegs : regions.Nodup) (htp_nodup : (tps.map TyParamDecl.id).Nodup)
    {absIds pipeIds mainImpIds : List LLBCSharp.AbsId}
    (hlenAbs : absIds.length = regions.length)
    (hlenImp : mainImpIds.length = (implicitRegsGen tps).length)
    (paramTys : List GTy) (retTy : GTy)
    (hlenPipe : pipeIds.length = ((regions ++ implicitRegsGen tps).filter
      (fun r => !(((paramTys.flatMap (GTy.collectOuterOf r tps)) ++ retTy.collectOuterOf r tps).eraseDups).isEmpty)).length)
    (hnodupAbs : (absIds ++ pipeIds ++ mainImpIds).Nodup)
    {A_in_vals : LLBC.RegionVar → List GVal} {A_in_projs P_in : LLBC.RegionVar → List GAbsProj}
    {A_out : LLBC.RegionVar → List GVal × List GAbsProj} {P_out M_out : LLBC.RegionVar → List GAbsProj}
    (noPureShr : Bool)
    {A_in_c A_out_c : LLBC.RegionVar → List LLBCSharp.Val × List LLBCSharp.AbsProj}
    {P_in_c P_out_c : LLBC.RegionVar → List LLBCSharp.AbsProj}
    (hA_in_imp : ∀ r ∈ implicitRegsGen tps, A_in_vals r = [])
    (hA_out_imp : ∀ r ∈ implicitRegsGen tps, (A_out r).1 = [])
    (hP_out_exp : ∀ r ∈ regions, P_out r = [] ∧ M_out r = [])
    (hA_in : ∀ r ∈ regions ++ implicitRegsGen tps, ∀ c ∈ mapRegion tps θ r,
      (A_in_c c).1 = (A_in_vals r).map (substGVal θ) ∧
      (A_in_c c).2 = (A_in_projs r).filterMap (substGAbsProjAt? tps θ c))
    (hA_in_exp : ∀ r ∈ regions,
      (A_in_projs r).filterMap (substGAbsProjDedup? tps θ) = (A_in_projs r).filterMap (substGAbsProjAt? tps θ r))
    (hP_in : ∀ r ∈ regions ++ implicitRegsGen tps, ∀ c ∈ mapRegion tps θ r,
      P_in_c c = (P_in r).filterMap (substGAbsProjAt? tps θ c))
    (hP_in_exp : ∀ r ∈ regions,
      (P_in r).filterMap (substGAbsProjDedup? tps θ) = (P_in r).filterMap (substGAbsProjAt? tps θ r))
    (hA_out : ∀ r ∈ regions ++ implicitRegsGen tps, ∀ c ∈ mapRegion tps θ r,
      (A_out_c c).1 = (A_out r).1.map (substGVal θ) ∧
      (A_out_c c).2 = (A_out r).2.filterMap (substGAbsProjAt? tps θ c) ++ (M_out r).filterMap (substGAbsProjAt? tps θ c))
    (hA_out_exp : ∀ r ∈ regions,
      (A_out r).2.filterMap (substGAbsProjDedup? tps θ) = (A_out r).2.filterMap (substGAbsProjAt? tps θ r))
    (hP_out : ∀ r ∈ regions ++ implicitRegsGen tps, ∀ c ∈ mapRegion tps θ r,
      P_out_c c = (P_out r).filterMap (substGAbsProjAt? tps θ c))
    (houter_eq : ∀ r ∈ regions ++ implicitRegsGen tps, ∀ c ∈ mapRegion tps θ r,
      LLBCSharp.outerRegionsOfInnerDagTys (paramTys.map (substGTySym θ)) (substGTySym θ retTy) c =
        ((paramTys.flatMap (GTy.collectOuterOf r tps)) ++ retTy.collectOuterOf r tps).eraseDups)
    (houter_regs : ∀ r ∈ regions ++ implicitRegsGen tps,
      !(((paramTys.flatMap (GTy.collectOuterOf r tps)) ++ retTy.collectOuterOf r tps).eraseDups).isEmpty = true →
      ∀ ρ ∈ ((paramTys.flatMap (GTy.collectOuterOf r tps)) ++ retTy.collectOuterOf r tps).eraseDups,
        ρ ∈ regions ∧ ExplicitRegScoped tps θ ρ)
    (hno_chain : ∀ r ∈ regions ++ implicitRegsGen tps,
      ∀ ρ' ∈ ((paramTys.flatMap (GTy.collectOuterOf r tps)) ++ retTy.collectOuterOf r tps).eraseDups,
        ((paramTys.flatMap (GTy.collectOuterOf ρ' tps)) ++ retTy.collectOuterOf ρ' tps).eraseDups = [])
    (hni : LLBCSharp.nestedInnerRegionsDagOf
        ((regions ++ implicitRegsGen tps).flatMap (mapRegionDedup tps θ))
        (paramTys.map (substGTySym θ)) (substGTySym θ retTy) = []) :
    let imps := implicitRegsGen tps
    let allRegs := regions ++ imps
    let mainPairs := absIds.zip regions ++ mainImpIds.zip imps
    let mainIdOf := fun r => ((mainPairs.find? (fun p => p.2 == r)).map Prod.fst).getD 0
    let regions_c := allRegs.flatMap (mapRegionDedup tps θ)
    let absIds_c := allRegs.flatMap (fun r => (List.range (mapRegionDedup tps θ r).length).map (fanoutAbsId (mainIdOf r)))
    let newAbs := buildCallAbsList tps regions absIds pipeIds mainImpIds paramTys retTy
      A_in_vals A_in_projs P_in A_out P_out M_out noPureShr
    absIds_c.length = regions_c.length ∧
    absIds_c.Nodup ∧
    (∀ id ∈ absIds_c, ∃ aid ∈ absIds ++ pipeIds ++ mainImpIds, ∃ idx, id = fanoutAbsId aid idx) ∧
    substGAbsListFanout false (fun _ => 0) tps θ newAbs =
      (absIds_c.zip regions_c).map (fun (id, ρ) =>
        { absId := id
          regions := [ρ]
          vals := (A_in_c ρ).1 ++ (A_out_c ρ).1
          projs := (A_in_c ρ).2 ++ (A_out_c ρ).2
          noPureShr := noPureShr }) := by
  intro imps allRegs mainPairs mainIdOf regions_c absIds_c newAbs
  have hdag := buildCallAbsList_substGAbsListFanout_dag hval himp_uniq htp_uniq hreg_disj hnodupRegs htp_nodup
    hlenAbs hlenImp paramTys retTy hlenPipe hnodupAbs noPureShr hA_in_imp hA_out_imp hP_out_exp
    hA_in hA_in_exp hP_in hP_in_exp hA_out hA_out_exp hP_out houter_eq houter_regs hno_chain
  have hnd_all := allRegs_nodup_of_scoped hnodupRegs htp_nodup himp_uniq hreg_disj
  have hnd_reg_c := flatMap_mapRegionDedup_nodup_multi hval himp_uniq htp_uniq hnd_all
    (fun r hr => scopedReg_of_mem_allRegs hreg_disj hr)
  have hnd_a : absIds_c.Nodup := (List.nodup_append.mp hdag.2.2.2.1).1
  refine ⟨hdag.2.1, hnd_a, fun id hid => hdag.2.2.2.2.1 id (List.mem_append_left _ hid), ?_⟩
  rw [hdag.2.2.2.2.2, hni]
  exact buildDagAbsList_nil_nestedInner_nil_outlives regions_c absIds_c _
    (LLBCSharp.outerRegionsOfInnerDagTys (paramTys.map (substGTySym θ)) (substGTySym θ retTy))
    (fun _ => []) (fun ρ => P_in_c ρ ++ P_out_c ρ)
    (fun ρ => (A_in_c ρ).1 ++ (A_out_c ρ).1) (fun ρ => (A_in_c ρ).2 ++ (A_out_c ρ).2)
    hdag.2.1 hnd_reg_c noPureShr

private theorem list_eraseDups_eq_nil_iff {α : Type _} [BEq α] [LawfulBEq α] :
    ∀ {xs : List α}, xs.eraseDups = [] → xs = []
  | [], _ => rfl
  | x :: xs, h => by
    exfalso
    have hm : x ∈ (x :: xs).eraseDups := List.mem_eraseDups.mpr List.mem_cons_self
    rw [h] at hm; cases hm

private theorem collectOuterOf_imp_allExplicitRegions {r : LLBC.RegionVar} {tps : List TyParamDecl} :
    ∀ {τ : GTy} {ρ' : LLBC.RegionVar}, ρ' ∈ τ.collectOuterOf r tps → ρ' ∈ τ.allExplicitRegions
  | .bool, _, h | .int, _, h | .unit, _, h | .rawPtr _, _, h
  | .adt _, _, h | .tvar _, _, h => by cases h
  | .pair τ₀ τ₁, ρ', h | .sum τ₀ τ₁, ρ', h => by
    dsimp only [GTy.collectOuterOf] at h
    rw [List.mem_eraseDups, List.mem_append] at h
    simp only [GTy.allExplicitRegions, List.mem_append]
    exact h.elim (fun h' => Or.inl (collectOuterOf_imp_allExplicitRegions h'))
      (fun h' => Or.inr (collectOuterOf_imp_allExplicitRegions h'))
  | .ref _ τ₀, ρ', h => by
    dsimp only [GTy.collectOuterOf] at h
    dsimp only [GTy.allExplicitRegions]
    exact List.mem_cons_of_mem _ (collectOuterOf_imp_allExplicitRegions (τ := τ₀) h)
  | .unsafeCell τ₀, ρ', h => by
    dsimp only [GTy.collectOuterOf] at h
    dsimp only [GTy.allExplicitRegions]
    exact collectOuterOf_imp_allExplicitRegions (τ := τ₀) h
  | .refMut ρ₀ τ₀, ρ', h => by
    dsimp only [GTy.collectOuterOf] at h
    split at h
    · rw [List.mem_eraseDups, List.mem_cons] at h
      simp only [GTy.allExplicitRegions, List.mem_cons]
      rcases h with rfl | h'
      · exact Or.inl rfl
      · exact Or.inr (collectOuterOf_imp_allExplicitRegions h')
    · simp only [GTy.allExplicitRegions, List.mem_cons]
      exact Or.inr (collectOuterOf_imp_allExplicitRegions h)

private theorem ws2_outer_facts_multi {tps : List TyParamDecl} {fnRegs : List LLBC.RegionVar}
    {θ : TySubst} (hval : ValidTySubstMulti tps fnRegs θ)
    (himp : ∀ tp ∈ tps, tp.noBorrows = false → ∃ r_tp, tp.implicitRegion = some r_tp)
    (himp_none : ∀ tp ∈ tps, tp.noBorrows = true → tp.implicitRegion = none)
    (himp_uniq : ∀ tp ∈ tps, ∀ tp' ∈ tps, tp'.id ≠ tp.id →
      tp.implicitRegion.isSome → tp'.implicitRegion ≠ tp.implicitRegion)
    (htp_uniq : ∀ tp₁ ∈ tps, ∀ tp₂ ∈ tps, tp₁.id = tp₂.id → tp₁.implicitRegion = tp₂.implicitRegion)
    {regions : List LLBC.RegionVar} (hreg_disj : ∀ r ∈ regions, ExplicitRegScoped tps θ r)
    {paramTys : List GTy} {retTy : GTy}
    (hp_sh : ∀ τ ∈ paramTys, τ.nestedMutShapeOkGen tps = true)
    (hr_sh : retTy.nestedMutShapeOkGen tps = true)
    (hp_exp : ∀ τ ∈ paramTys, ∀ ρ ∈ τ.allExplicitRegions, ExplicitRegScoped tps θ ρ)
    (hr_exp : ∀ ρ ∈ retTy.allExplicitRegions, ExplicitRegScoped tps θ ρ)
    (hws2 : wellShapedNested2SigGen tps regions paramTys retTy = true) :
    let allRegs := regions ++ implicitRegsGen tps
    let outerOf := fun r => ((paramTys.flatMap (GTy.collectOuterOf r tps)) ++ retTy.collectOuterOf r tps).eraseDups
    (∀ r ∈ allRegs, ∀ c ∈ mapRegion tps θ r,
      LLBCSharp.outerRegionsOfInnerDagTys (paramTys.map (substGTySym θ)) (substGTySym θ retTy) c = outerOf r) ∧
    (∀ r ∈ allRegs, !(outerOf r).isEmpty = true →
      ∀ ρ ∈ outerOf r, ρ ∈ regions ∧ ExplicitRegScoped tps θ ρ) ∧
    (∀ r ∈ allRegs, ∀ ρ' ∈ outerOf r, outerOf ρ' = []) := by
  intro allRegs outerOf
  have houter_eq : ∀ r ∈ allRegs, ∀ c ∈ mapRegion tps θ r,
      LLBCSharp.outerRegionsOfInnerDagTys (paramTys.map (substGTySym θ)) (substGTySym θ retTy) c = outerOf r := by
    intro r hr c hc
    have hsc := scopedReg_of_mem_allRegs hreg_disj hr
    dsimp only [LLBCSharp.outerRegionsOfInnerDagTys, LLBCSharp.outerRegionsOfInnerDag, outerOf]
    rw [List.map_map, List.flatMap_map]
    have hpf : paramTys.flatMap (fun τ => (substGTySym θ τ).collectNestedOuterRegionsDag c) =
        paramTys.flatMap (fun τ => τ.collectOuterOf r tps) :=
      flatMap_congr_mem _ _ paramTys fun τ hτ =>
        collectNestedOuterRegionsDag_eq_collectOuterOf hval himp himp_none himp_uniq htp_uniq hsc hc
          (hp_sh τ hτ) (hp_exp τ hτ)
    have hrf := collectNestedOuterRegionsDag_eq_collectOuterOf hval himp himp_none himp_uniq htp_uniq
      hsc hc hr_sh hr_exp (τ := retTy)
    dsimp only [Function.comp_def]
    rw [hpf, hrf]
  have hws_un := hws2
  dsimp only [wellShapedNested2SigGen] at hws_un
  let nestedInner_g := allRegs.filter (fun r => !(outerOf r).isEmpty)
  change (if nestedInner_g.isEmpty then true else _) = true at hws_un
  have houter_exp : ∀ r ρ, ρ ∈ outerOf r → ExplicitRegScoped tps θ ρ := by
    intro r ρ hρ
    rw [List.mem_eraseDups, List.mem_append] at hρ
    rcases hρ with h1 | h1
    · obtain ⟨τ, hτ, hcol⟩ := List.mem_flatMap.mp h1
      exact hp_exp τ hτ ρ (collectOuterOf_imp_allExplicitRegions hcol)
    · exact hr_exp ρ (collectOuterOf_imp_allExplicitRegions h1)
  split at hws_un
  · next hni_e =>
    have hnil : ∀ r ∈ allRegs, outerOf r = [] := fun r hr =>
      Classical.byContradiction fun hne => by
        have hne_b : !(outerOf r).isEmpty = true := by
          cases ho : outerOf r with | nil => exact absurd ho hne | cons _ _ => rfl
        have hm : r ∈ allRegs.filter (fun r => !(outerOf r).isEmpty) := List.mem_filter.mpr ⟨hr, hne_b⟩
        have hni_e' : (allRegs.filter (fun r => !(outerOf r).isEmpty)).isEmpty = true := hni_e
        cases hni : allRegs.filter (fun r => !(outerOf r).isEmpty) with
        | nil => rw [hni] at hm; cases hm
        | cons _ _ => rw [hni] at hni_e'; cases hni_e'
    exact ⟨houter_eq,
      (fun r hr _ ρ hρ => by rw [hnil r hr] at hρ; cases hρ),
      (fun r hr ρ' hρ' => by rw [hnil r hr] at hρ'; cases hρ')⟩
  · simp only [Bool.and_eq_true] at hws_un
    have hinner_g := List.all_eq_true.mp hws_un.2
    have hno_chain : ∀ r ∈ allRegs, ∀ ρ' ∈ outerOf r, outerOf ρ' = [] := by
      intro r hr ρ' hρ'
      by_cases hre : (outerOf r).isEmpty = true
      · cases hro : outerOf r <;> simp_all
      · have hr_in : r ∈ nestedInner_g := List.mem_filter.mpr ⟨hr, by simp [hre]⟩
        have hgi := hinner_g r hr_in
        simp only [Bool.and_eq_true] at hgi
        have h1 := List.all_eq_true.mp hgi.1.1.1.1.1.1.1.1.1.1 ρ' hρ'
        simp only [Bool.and_eq_true, Bool.not_eq_true', List.contains_iff_mem] at h1
        exact Classical.byContradiction fun hne => by
          have hρ'_in : ρ' ∈ nestedInner_g :=
            List.mem_filter.mpr ⟨h1.1, by cases ho : outerOf ρ' <;> simp_all⟩
          rw [List.contains_iff_mem.mpr hρ'_in] at h1; cases h1.2
    have houter_regs : ∀ r ∈ allRegs, !(outerOf r).isEmpty = true →
        ∀ ρ ∈ outerOf r, ρ ∈ regions ∧ ExplicitRegScoped tps θ ρ := by
      intro r hr hne ρ hρ
      have hr_in : r ∈ nestedInner_g := List.mem_filter.mpr ⟨hr, hne⟩
      have hgi := hinner_g r hr_in
      simp only [Bool.and_eq_true] at hgi
      have h1 := List.all_eq_true.mp hgi.1.1.1.1.1.1.1.1.1.1 ρ hρ
      simp only [Bool.and_eq_true, List.contains_iff_mem] at h1
      have hexp := houter_exp r ρ hρ
      have hmem_reg : ρ ∈ regions := by
        rcases List.mem_append.mp h1.1 with hr_m | hi_m
        · exact hr_m
        · obtain ⟨tp, htp, _, himp_r⟩ := mem_implicitRegsGen_iff.mp hi_m
          exact absurd himp_r (hexp.1 tp htp)
      exact ⟨hmem_reg, hexp⟩
    exact ⟨houter_eq, houter_regs, hno_chain⟩

private theorem gInstSig_disjOut_substDagFanout {θ : TySubst}
    {argVals : List GVal} {retVal : GVal}
    {A_out : LLBC.RegionVar → List GVal × List GAbsProj}
    {P_out M_out : LLBC.RegionVar → List GAbsProj}
    {Ac : LLBC.RegionVar → List LLBCSharp.Val × List LLBCSharp.AbsProj}
    {Pc : LLBC.RegionVar → List LLBCSharp.AbsProj}
    (hloan : ∀ ℓ, (LLBCSharp.AbsMapDag.containsLoan Ac ℓ ∨ LLBCSharp.PipeProjMapDag.containsLoan Pc ℓ) →
      GAbsMap.containsLoan A_out P_out M_out ℓ)
    (hdisjOut : ∀ v ∈ argVals, ∀ ℓ,
      (retVal.containsLoan ℓ = true ∨ GAbsMap.containsLoan A_out P_out M_out ℓ) →
      v.containsLoan ℓ = false) :
    ∀ v ∈ argVals.map (substGValWith false (fun _ => 0) θ), ∀ ℓ,
      ((substGValWith false (fun _ => 0) θ retVal).containsLoan ℓ = true ∨
        LLBCSharp.AbsMapDag.containsLoan Ac ℓ ∨ LLBCSharp.PipeProjMapDag.containsLoan Pc ℓ) →
      v.containsLoan ℓ = false := by
  intro v hv ℓ hdisj
  rw [List.mem_map] at hv
  rcases hv with ⟨v₀, hv₀, rfl⟩
  rw [substGValWith_containsLoan_of_ne false (fun _ => 0) θ ℓ (fun h => by cases h)]
  apply hdisjOut v₀ hv₀ ℓ
  rcases hdisj with hret | hmap
  · rw [substGValWith_containsLoan_of_ne false (fun _ => 0) θ ℓ (fun h => by cases h)] at hret
    exact Or.inl hret
  · exact Or.inr (hloan ℓ hmap)

private theorem noBorrows_or_not_contains_imp_noNested_noNestDag (c : LLBC.RegionVar) :
    ∀ (allowAny : Bool) (τ : LLBCSharp.Ty),
      τ.hasBorrows = false ∨ τ.containsRegion c = false →
      noDirectAt c τ = true ∧ noNestedAt c τ = true ∧
      noMutAt c τ = true ∧ noShrAt c τ = true ∧
      noNestBeforeDirDag allowAny c τ = true
  | _, .bool, _ | _, .int, _ | _, .unit, _ | _, .rawPtr _, _ | _, .adt _, _
  | _, .unsafeCell _, _ => ⟨rfl, rfl, rfl, rfl, rfl⟩
  | allowAny, .pair τ₀ τ₁, h => by
    have h₀ : τ₀.hasBorrows = false ∨ τ₀.containsRegion c = false := by
      rcases h with hb | hc
      · simp only [LLBCSharp.Ty.hasBorrows, Bool.or_eq_false_iff] at hb; exact Or.inl hb.1
      · simp only [LLBCSharp.Ty.containsRegion, Bool.or_eq_false_iff] at hc; exact Or.inr hc.1
    have h₁ : τ₁.hasBorrows = false ∨ τ₁.containsRegion c = false := by
      rcases h with hb | hc
      · simp only [LLBCSharp.Ty.hasBorrows, Bool.or_eq_false_iff] at hb; exact Or.inl hb.2
      · simp only [LLBCSharp.Ty.containsRegion, Bool.or_eq_false_iff] at hc; exact Or.inr hc.2
    have r₀ := noBorrows_or_not_contains_imp_noNested_noNestDag c allowAny τ₀ h₀
    have r₁ := noBorrows_or_not_contains_imp_noNested_noNestDag c allowAny τ₁ h₁
    refine ⟨by simp [noDirectAt, r₀.1, r₁.1], by simp [noNestedAt, r₀.2.1, r₁.2.1],
      by simp [noMutAt, r₀.2.2.1, r₁.2.2.1], by simp [noShrAt, r₀.2.2.2.1, r₁.2.2.2.1], ?_⟩
    cases allowAny <;>
      simp [noNestBeforeDirDag, r₀.2.2.2.2, r₁.2.2.2.2, r₀.2.1, r₀.2.2.1, r₁.1, r₁.2.2.2.1]
  | allowAny, .sum τ₀ τ₁, h => by
    have h₀ : τ₀.hasBorrows = false ∨ τ₀.containsRegion c = false := by
      rcases h with hb | hc
      · simp only [LLBCSharp.Ty.hasBorrows, Bool.or_eq_false_iff] at hb; exact Or.inl hb.1
      · simp only [LLBCSharp.Ty.containsRegion, Bool.or_eq_false_iff] at hc; exact Or.inr hc.1
    have h₁ : τ₁.hasBorrows = false ∨ τ₁.containsRegion c = false := by
      rcases h with hb | hc
      · simp only [LLBCSharp.Ty.hasBorrows, Bool.or_eq_false_iff] at hb; exact Or.inl hb.2
      · simp only [LLBCSharp.Ty.containsRegion, Bool.or_eq_false_iff] at hc; exact Or.inr hc.2
    have r₀ := noBorrows_or_not_contains_imp_noNested_noNestDag c allowAny τ₀ h₀
    have r₁ := noBorrows_or_not_contains_imp_noNested_noNestDag c allowAny τ₁ h₁
    exact ⟨by simp [noDirectAt, r₀.1, r₁.1], by simp [noNestedAt, r₀.2.1, r₁.2.1],
      by simp [noMutAt, r₀.2.2.1, r₁.2.2.1], by simp [noShrAt, r₀.2.2.2.1, r₁.2.2.2.1],
      by simp [noNestBeforeDirDag, r₀.2.2.2.2, r₁.2.2.2.2]⟩
  | _, .ref ρ' τ_in, h => by
    rcases h with hb | hc
    · simp [LLBCSharp.Ty.hasBorrows] at hb
    · simp only [LLBCSharp.Ty.containsRegion, Bool.or_eq_false_iff] at hc
      have r_in := noBorrows_or_not_contains_imp_noNested_noNestDag c false τ_in (Or.inr hc.2)
      have hne : (c != ρ') = true := by
        rw [bne_iff_ne]; intro heq; subst heq; simp at hc
      refine ⟨by simp [noDirectAt, hne, r_in.1], rfl, rfl,
        by simp [noShrAt, hne, r_in.1], rfl⟩
  | _, .refMut ρ' τ_in, h => by
    rcases h with hb | hc
    · simp [LLBCSharp.Ty.hasBorrows] at hb
    · simp only [LLBCSharp.Ty.containsRegion, Bool.or_eq_false_iff] at hc
      have r_in := noBorrows_or_not_contains_imp_noNested_noNestDag c true τ_in (Or.inr hc.2)
      have hne : (c != ρ') = true := by
        rw [bne_iff_ne]; intro heq; subst heq; simp at hc
      refine ⟨by simp [noDirectAt, hne],
        by simp [noNestedAt, hc.2, r_in.2.1],
        by simp [noMutAt, hne, hc.2, r_in.2.2.1], rfl,
        by simp [noNestBeforeDirDag, r_in.2.2.2.2]⟩

private theorem collectNestedOuterRegionsDag_nil_imp_noNested_noNestDag (c : LLBC.RegionVar) :
    ∀ τ : LLBCSharp.Ty,
      τ.collectNestedOuterRegionsDag c = [] →
      τ.nestedMutShapeOk = true →
      τ.hasSelfNestedMut = false →
      noNestedAt c τ = true ∧ noNestBeforeDirDag false c τ = true
  | .bool, _, _, _ | .int, _, _, _ | .unit, _, _, _ | .rawPtr _, _, _, _
  | .ref _ _, _, _, _ | .unsafeCell _, _, _, _ | .adt _, _, _, _ => ⟨rfl, rfl⟩
  | .pair τ₀ τ₁, hc, hsh, hself => by
    dsimp only [LLBCSharp.Ty.collectNestedOuterRegionsDag] at hc
    have happ := List.append_eq_nil_iff.mp (list_eraseDups_eq_nil_iff hc)
    simp only [LLBCSharp.Ty.nestedMutShapeOk, Bool.and_eq_true] at hsh
    simp only [LLBCSharp.Ty.hasSelfNestedMut, Bool.or_eq_false_iff] at hself
    have r₀ := collectNestedOuterRegionsDag_nil_imp_noNested_noNestDag c τ₀ happ.1 hsh.1 hself.1
    have r₁ := collectNestedOuterRegionsDag_nil_imp_noNested_noNestDag c τ₁ happ.2 hsh.2 hself.2
    exact ⟨by simp [noNestedAt, r₀.1, r₁.1], by simp [noNestBeforeDirDag, r₀.2, r₁.2, r₀.1]⟩
  | .sum τ₀ τ₁, hc, hsh, hself => by
    dsimp only [LLBCSharp.Ty.collectNestedOuterRegionsDag] at hc
    have happ := List.append_eq_nil_iff.mp (list_eraseDups_eq_nil_iff hc)
    simp only [LLBCSharp.Ty.nestedMutShapeOk, Bool.and_eq_true] at hsh
    simp only [LLBCSharp.Ty.hasSelfNestedMut, Bool.or_eq_false_iff] at hself
    have r₀ := collectNestedOuterRegionsDag_nil_imp_noNested_noNestDag c τ₀ happ.1 hsh.1 hself.1
    have r₁ := collectNestedOuterRegionsDag_nil_imp_noNested_noNestDag c τ₁ happ.2 hsh.2 hself.2
    exact ⟨by simp [noNestedAt, r₀.1, r₁.1], by simp [noNestBeforeDirDag, r₀.2, r₁.2]⟩
  | .refMut ρ' τ_in, hc, hsh, hself => by
    dsimp only [LLBCSharp.Ty.nestedMutShapeOk] at hsh
    simp only [LLBCSharp.Ty.hasSelfNestedMut, Bool.or_eq_false_iff, Bool.and_eq_false_iff] at hself
    have hdisj : τ_in.hasBorrows = false ∨ τ_in.containsRegion c = false := by
      by_cases hrc : ρ' = c
      · subst hrc; exact hself.1
      · have hne : (ρ' != c) = true := bne_iff_ne.mpr hrc
        dsimp only [LLBCSharp.Ty.collectNestedOuterRegionsDag] at hc
        cases hcond : τ_in.hasBorrows && τ_in.nestedMutShapeOk && τ_in.containsRegion c
        · simp only [Bool.and_eq_false_iff, hsh, Bool.and_true] at hcond; exact hcond
        · exfalso
          simp only [hne, Bool.true_and, hcond, ↓reduceIte] at hc
          have hm : ρ' ∈ (ρ' :: τ_in.collectNestedOuterRegionsDag c).eraseDups :=
            List.mem_eraseDups.mpr List.mem_cons_self
          rw [hc] at hm; cases hm
    have r_in := noBorrows_or_not_contains_imp_noNested_noNestDag c true τ_in hdisj
    have htop : (ρ' != c && τ_in.hasBorrows && τ_in.nestedMutShapeOk && τ_in.containsRegion c) = false := by
      rcases hdisj with h | h <;> simp [h]
    exact ⟨by simp [noNestedAt, htop, r_in.2.1], by simp [noNestBeforeDirDag, r_in.2.2.2.2]⟩

private theorem collectNestedOuterRegionsDag_nil_imp_noNestBeforeDirDagList (c : LLBC.RegionVar) :
    ∀ {τs : List LLBCSharp.Ty},
      (∀ τ ∈ τs, τ.collectNestedOuterRegionsDag c = []) →
      (∀ τ ∈ τs, τ.nestedMutShapeOk = true) →
      (∀ τ ∈ τs, τ.hasSelfNestedMut = false) →
      noNestBeforeDirDagList c τs = true
  | [], _, _, _ => rfl
  | τ :: τs, hc, hsh, hself => by
    have r₀ := collectNestedOuterRegionsDag_nil_imp_noNested_noNestDag c τ
      (hc τ List.mem_cons_self) (hsh τ List.mem_cons_self) (hself τ List.mem_cons_self)
    have ih := collectNestedOuterRegionsDag_nil_imp_noNestBeforeDirDagList c
      (fun τ' hτ' => hc τ' (List.mem_cons_of_mem _ hτ'))
      (fun τ' hτ' => hsh τ' (List.mem_cons_of_mem _ hτ'))
      (fun τ' hτ' => hself τ' (List.mem_cons_of_mem _ hτ'))
    simp [noNestBeforeDirDagList, r₀.1, r₀.2, ih]

private theorem nestedInnerRegionsDagOf_nil_imp_collectOuter_nil
    {regions_c : List LLBC.RegionVar} {paramTys_c : List LLBCSharp.Ty} {retTy_c : LLBCSharp.Ty}
    (hni : LLBCSharp.nestedInnerRegionsDagOf regions_c paramTys_c retTy_c = []) :
    ∀ c ∈ regions_c,
      (∀ τ_c ∈ paramTys_c, τ_c.collectNestedOuterRegionsDag c = []) ∧
      retTy_c.collectNestedOuterRegionsDag c = [] := by
  intro c hc
  have hnot_mem : c ∉ LLBCSharp.nestedInnerRegionsDagOf regions_c paramTys_c retTy_c := by
    rw [hni]; exact List.not_mem_nil
  have his_false : LLBCSharp.isNestedInnerRegionDag (paramTys_c.map (fun τ => ("", τ))) retTy_c c = false := by
    cases hb : LLBCSharp.isNestedInnerRegionDag (paramTys_c.map (fun τ => ("", τ))) retTy_c c
    · rfl
    · exact absurd (List.mem_filter.mpr ⟨hc, hb⟩) hnot_mem
  dsimp only [LLBCSharp.isNestedInnerRegionDag, LLBCSharp.outerRegionsOfInnerDag] at his_false
  rw [List.flatMap_map] at his_false
  dsimp only at his_false
  have he_nil : ((paramTys_c.flatMap (LLBCSharp.Ty.collectNestedOuterRegionsDag c)) ++
      retTy_c.collectNestedOuterRegionsDag c).eraseDups = [] := by
    cases he : ((paramTys_c.flatMap (LLBCSharp.Ty.collectNestedOuterRegionsDag c)) ++
        retTy_c.collectNestedOuterRegionsDag c).eraseDups
    · rfl
    · rw [he] at his_false; cases his_false
  have happ := List.append_eq_nil_iff.mp (list_eraseDups_eq_nil_iff he_nil)
  exact ⟨fun τ_c hτ_c => List.flatMap_eq_nil_iff.mp happ.1 τ_c hτ_c, happ.2⟩

private theorem mem_substGAbsListFanout_noPureShr_childOutTys
    (expandRefMut : Bool) (loanOf : LLBCSharp.SymId → LLBC.Loan)
    (tps : List TyParamDecl) (θ : TySubst) (As : List GRegionAbs) (noPureShr : Bool)
    (hnp : ∀ B ∈ As, B.noPureShr = noPureShr) :
    ∀ A ∈ substGAbsListFanout expandRefMut loanOf tps θ As,
      A.noPureShr = noPureShr ∧ A.childOutTys = [] := by
  intro A hA
  rw [mem_substGAbsListFanout_iff] at hA
  rcases hA with ⟨B, hB, hsub⟩
  obtain ⟨idx, cOpt, regs, rfl⟩ := mem_substGRegionAbsFanout?_unpack expandRefMut loanOf tps θ _ hsub
  refine ⟨hnp B hB, ?_⟩
  dsimp only [LLBCSharp.RegionAbs.childOutTys, substGRegionAbsOne]
  rw [List.flatMap_map]
  exact List.flatMap_eq_nil_iff.mpr (fun _ _ => rfl)

private theorem snd_mem_of_mem_zip {α β : Type _} :
    ∀ {xs : List α} {ys : List β} {a : α} {b : β}, (a, b) ∈ xs.zip ys → b ∈ ys
  | [], _, _, _, h | _ :: _, [], _, _, h => by cases h
  | _ :: _, _ :: _, _, _, h => by
    rcases List.mem_cons.mp h with ⟨_, rfl⟩ | htl
    · exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (snd_mem_of_mem_zip htl)

private theorem mkStaticOutAbs_map_noPureShr (b : Bool) (staticId : LLBCSharp.AbsId)
    (vals : List LLBCSharp.Val) :
    (LLBCSharp.mkStaticOutAbs staticId vals).map
        (fun A => if b && !A.regions.contains LLBCSharp.staticRegion then { A with noPureShr := true } else A) =
      LLBCSharp.mkStaticOutAbs staticId vals := by
  cases vals <;> simp [LLBCSharp.mkStaticOutAbs]

theorem buildDagAbsList_map_noPureShr
    (regions nestedInner : List LLBC.RegionVar)
    (absIds pipeIds : List LLBCSharp.AbsId)
    (outerOf : LLBC.RegionVar → List LLBC.RegionVar)
    (outlives : List (LLBC.RegionVar × LLBC.RegionVar))
    (pipeVals : LLBC.RegionVar → List LLBCSharp.Val)
    (pipeProjs : LLBC.RegionVar → List LLBCSharp.AbsProj)
    (mainVals : LLBC.RegionVar → List LLBCSharp.Val)
    (mainProjs : LLBC.RegionVar → List LLBCSharp.AbsProj)
    (pipeChildTys : LLBC.RegionVar → List LLBCSharp.DataTy)
    (outerEdgeTys outlEdgeTys : LLBC.RegionVar → LLBC.RegionVar → List LLBCSharp.DataTy)
    (hnoStaticReg : regions.contains LLBCSharp.staticRegion = false)
    (noPureShr b : Bool) :
    (LLBCSharp.buildDagAbsList regions nestedInner absIds pipeIds outerOf outlives
      pipeVals pipeProjs mainVals mainProjs pipeChildTys outerEdgeTys outlEdgeTys noPureShr).map
        (fun A => if b && !A.regions.contains LLBCSharp.staticRegion then { A with noPureShr := true } else A) =
      LLBCSharp.buildDagAbsList regions nestedInner absIds pipeIds outerOf outlives
        pipeVals pipeProjs mainVals mainProjs pipeChildTys outerEdgeTys outlEdgeTys (b || noPureShr) := by
  cases b with
  | false => simp
  | true =>
    dsimp only [LLBCSharp.buildDagAbsList]
    rw [List.map_flatMap]
    apply flatMap_congr_mem
    intro ρ hρ
    have hne : LLBCSharp.staticRegion ≠ ρ := fun heq => by
      subst heq; rw [List.contains_iff_mem.mpr hρ] at hnoStaticReg; cases hnoStaticReg
    by_cases hmem : ρ ∈ nestedInner <;> simp [hmem, hne]

theorem instSig_mk_liftNoPureShr {Ω : LLBCSharp.State} {regions : List LLBC.RegionVar}
    {paramTys : List LLBCSharp.Ty} {argVals : List LLBCSharp.Val} {retTy : LLBCSharp.Ty}
    {A_in A_out : LLBC.RegionVar → List LLBCSharp.Val × List LLBCSharp.AbsProj}
    {absIds : List LLBCSharp.AbsId} {v_out : LLBCSharp.Val}
    {staticId : LLBCSharp.AbsId}
    (hlen : absIds.length = regions.length) (hnodupAbs : absIds.Nodup)
    (hfreshAbs : ∀ id ∈ absIds, Ω.FreshAbsId id)
    (htyped : LLBCSharp.WellTypedArgs Ω regions argVals paramTys)
    (hin : ∀ ρ ∈ regions, LLBCSharp.ProjInputs Ω ρ argVals paramTys (A_in ρ).1 (A_in ρ).2)
    (hout : LLBCSharp.ProjOutput Ω retTy v_out A_out)
    (hshrValid : ∀ v ∈ argVals, ∀ ℓ, v.containsBorrowShrRes ℓ →
      ∃ h v_shr, Ω.lookup h = some (.loanShr ℓ v_shr))
    (hdisjOut : ∀ v ∈ argVals, ∀ ℓ,
      (v_out.containsLoan ℓ = true ∨ LLBCSharp.AbsMap.containsLoan A_out ℓ) →
      v.containsLoan ℓ = false)
    (hprojPart : LLBCSharp.InstSig.projPartitionOk Ω (regions.flatMap (fun ρ => (A_in ρ).2)) = true)
    (hopaqueRet : LLBCSharp.opaqueSharedRetOk argVals paramTys retTy = true)
    (hnested : LLBCSharp.nestedInnerRegionsOf regions paramTys retTy = [])
    (hself : LLBCSharp.hasSelfNestedMutTys paramTys retTy = false)
    (hstaticDisj : staticId ∉ absIds)
    (hstaticFresh : Ω.FreshAbsId staticId)
    (hnoStaticReg : regions.contains LLBCSharp.staticRegion = false)
    (hparamShape : paramTys.all LLBCSharp.Ty.staticShapeOk = true)
    (hretShape : retTy.staticShapeOk = true)
    (noPureShr b : Bool) :
    LLBCSharp.InstSig Ω regions paramTys argVals retTy
      ((((absIds.zip regions).map (fun (id, ρ) =>
        ({ absId := id, regions := [ρ], vals := (A_in ρ).1 ++ (A_out ρ).1,
           projs := (A_in ρ).2 ++ (A_out ρ).2, noPureShr := noPureShr } : LLBCSharp.RegionAbs))) ++
        LLBCSharp.mkStaticOutAbs staticId (A_out LLBCSharp.staticRegion).1).map
        (fun A : LLBCSharp.RegionAbs => if b && !A.regions.contains LLBCSharp.staticRegion then { A with noPureShr := true } else A))
      v_out := by
  have hmk := LLBCSharp.InstSig.mk hlen hnodupAbs hfreshAbs htyped hin hout hshrValid
    hdisjOut hprojPart hopaqueRet hnested hself (b || noPureShr) staticId
    hstaticDisj hstaticFresh hnoStaticReg hparamShape hretShape
  rw [List.map_append, mkStaticOutAbs_map_noPureShr]
  cases b with
  | false =>
    simpa [Function.comp_def] using hmk
  | true =>
    rw [List.map_map]
    have hcongr : List.map ((fun A : LLBCSharp.RegionAbs =>
          if true && !A.regions.contains LLBCSharp.staticRegion then { A with noPureShr := true } else A) ∘
        (fun (id, ρ) =>
          ({ absId := id, regions := [ρ], vals := (A_in ρ).1 ++ (A_out ρ).1,
             projs := (A_in ρ).2 ++ (A_out ρ).2, noPureShr := noPureShr } : LLBCSharp.RegionAbs))) (absIds.zip regions) =
        (absIds.zip regions).map (fun (id, ρ) =>
          ({ absId := id, regions := [ρ], vals := (A_in ρ).1 ++ (A_out ρ).1,
             projs := (A_in ρ).2 ++ (A_out ρ).2, noPureShr := true } : LLBCSharp.RegionAbs)) := by
      refine List.map_congr_left fun ⟨id, ρ⟩ hp => ?_
      have hρ := snd_mem_of_mem_zip hp
      have hne : LLBCSharp.staticRegion ≠ ρ := fun heq => by
        subst heq; rw [List.contains_iff_mem.mpr hρ] at hnoStaticReg; cases hnoStaticReg
      simp [hne]
    rw [hcongr]
    simpa using hmk

theorem instSigDag_liftNoPureShr {Ω : LLBCSharp.State} {regions : List LLBC.RegionVar}
    {paramTys : List LLBCSharp.Ty} {argVals : List LLBCSharp.Val} {retTy : LLBCSharp.Ty}
    {outlives : List (LLBC.RegionVar × LLBC.RegionVar)} {As : List LLBCSharp.RegionAbs}
    {v_out : LLBCSharp.Val} (b : Bool)
    (hdag : LLBCSharp.InstSigDag Ω regions paramTys argVals retTy outlives As v_out) :
    LLBCSharp.InstSigDag Ω regions paramTys argVals retTy outlives
      (As.map (fun A => if b && !A.regions.contains LLBCSharp.staticRegion then { A with noPureShr := true } else A)) v_out := by
  cases hdag with
  | mk h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 pCT oET olET nps
      staticId hsd hsf hns hps hrs =>
    rw [List.map_append, buildDagAbsList_map_noPureShr _ _ _ _ _ _ _ _ _ _ _ _ _ hns,
      mkStaticOutAbs_map_noPureShr]
    exact LLBCSharp.InstSigDag.mk h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17
      pCT oET olET (b || nps) staticId hsd hsf hns hps hrs

private theorem substGTySym_containsRegion_in_regions_c {tps : List TyParamDecl}
    {fnRegs : List LLBC.RegionVar} {θ : TySubst} (hval : ValidTySubstMulti tps fnRegs θ)
    (himp : ∀ tp ∈ tps, tp.noBorrows = false → ∃ r_tp, tp.implicitRegion = some r_tp)
    (himp_none : ∀ tp ∈ tps, tp.noBorrows = true → tp.implicitRegion = none)
    (himp_uniq : ∀ tp ∈ tps, ∀ tp' ∈ tps, tp'.id ≠ tp.id →
      tp.implicitRegion.isSome → tp'.implicitRegion ≠ tp.implicitRegion)
    (hnoImpStatic : tps.all (fun tp => tp.implicitRegion != some LLBCSharp.staticRegion) = true)
    {allRegs : List LLBC.RegionVar} {τ : GTy}
    (hsh : τ.nestedMutShapeOkGen tps = true)
    (hexp : ∀ ρ ∈ τ.allExplicitRegions, ExplicitRegScoped tps θ ρ)
    (hregs : ∀ r, τ.containsRegion tps r = true → r = LLBCSharp.staticRegion ∨ r ∈ allRegs) :
    ∀ c, (substGTySym θ τ).containsRegion c = true →
      c = LLBCSharp.staticRegion ∨ c ∈ allRegs.flatMap (mapRegion tps θ) := by
  intro c hc
  rw [substGTySym_containsRegion_iff_multi hval himp himp_none himp_uniq hsh
    (fun r hr => (hexp r hr).1) c] at hc
  rcases hc with ⟨r, hr, hc_mr⟩
  rcases hregs r hr with rfl | hr_mem
  · rw [mapRegion_staticRegion_of_noImpStatic θ hnoImpStatic, List.mem_singleton] at hc_mr
    exact Or.inl hc_mr
  · exact Or.inr (List.mem_flatMap.mpr ⟨r, hr_mem, hc_mr⟩)

theorem tvarSymProjOk_of_flat {tps : List TyParamDecl} {θ : TySubst}
    (hflat : ∀ tp ∈ tps, tp.noBorrows = true ∨
      (LLBCSharp.toSymbolicTy (θ tp.id)).hasBorrows = false ∨
      (LLBCSharp.toSymbolicTy (θ tp.id)).isSymProjHeadDag = true) :
    ∀ τ : GTy, tvarSymProjOk tps θ τ = true
  | .bool | .int | .unit | .rawPtr _ | .adt _ => rfl
  | .pair τ₀ τ₁ | .sum τ₀ τ₁ => by
    simp [tvarSymProjOk, tvarSymProjOk_of_flat hflat τ₀, tvarSymProjOk_of_flat hflat τ₁]
  | .ref _ τ₀ | .unsafeCell τ₀ => by
    dsimp only [tvarSymProjOk]; exact tvarSymProjOk_of_flat hflat τ₀
  | .refMut _ (.tvar _) => rfl
  | .refMut _ (.pair τ₀ τ₁) | .refMut _ (.sum τ₀ τ₁) => by
    simp [tvarSymProjOk, tvarSymProjOk_of_flat hflat τ₀, tvarSymProjOk_of_flat hflat τ₁]
  | .refMut _ (.ref _ τ₀) | .refMut _ (.unsafeCell τ₀) => by
    dsimp only [tvarSymProjOk]; exact tvarSymProjOk_of_flat hflat τ₀
  | .refMut _ (.refMut ρ₀ τ₀) => by
    dsimp only [tvarSymProjOk]; exact tvarSymProjOk_of_flat hflat (.refMut ρ₀ τ₀)
  | .refMut _ .bool | .refMut _ .int | .refMut _ .unit
  | .refMut _ (.rawPtr _) | .refMut _ (.adt _) => rfl
  | .tvar α => by
    dsimp only [tvarSymProjOk]
    cases hf : tps.find? (·.id == α) with
    | none => rfl
    | some tp =>
      have hmem := List.mem_of_find?_eq_some hf
      rcases hflat tp hmem with h | h | h <;> simp [h]

private theorem gInstSig_substFanout_common {tps : List TyParamDecl} {fnRegs : List LLBC.RegionVar}
    {θ : TySubst} (hval : ValidTySubstMulti tps fnRegs θ)
    (himp : ∀ tp ∈ tps, tp.noBorrows = false → ∃ r_tp, tp.implicitRegion = some r_tp)
    (himp_none : ∀ tp ∈ tps, tp.noBorrows = true → tp.implicitRegion = none)
    (himp_uniq : ∀ tp ∈ tps, ∀ tp' ∈ tps, tp'.id ≠ tp.id →
      tp.implicitRegion.isSome → tp'.implicitRegion ≠ tp.implicitRegion)
    (htp_uniq : ∀ tp₁ ∈ tps, ∀ tp₂ ∈ tps, tp₁.id = tp₂.id → tp₁.implicitRegion = tp₂.implicitRegion)
    (hnoImpStatic : tps.all (fun tp => tp.implicitRegion != some LLBCSharp.staticRegion) = true)
    {regions : List LLBC.RegionVar} (hreg_disj : ∀ r ∈ regions, ExplicitRegScoped tps θ r)
    {Ω : GState} (her : ErasedAbsEmptyVals tps θ Ω) (huniq : ∀ aid, Ω.UniqueAbsAt aid)
    {paramTys : List GTy} {retTy : GTy} {argVals : List GVal} {retVal : GVal}
    {A_in_vals : LLBC.RegionVar → List GVal} {A_in_projs P_in : LLBC.RegionVar → List GAbsProj}
    {A_out : LLBC.RegionVar → List GVal × List GAbsProj} {P_out M_out : LLBC.RegionVar → List GAbsProj}
    (htyped : WellTypedArgsGen tps Ω (regions ++ implicitRegsGen tps) argVals paramTys)
    (hin : ∀ ρ ∈ regions ++ implicitRegsGen tps,
      Nonempty (ProjInputsGen tps ρ argVals paramTys (A_in_vals ρ) (A_in_projs ρ) (P_in ρ)))
    (hout : ProjOutputGen tps Ω retTy retVal A_out P_out M_out)
    (hdisjOut : ∀ v ∈ argVals, ∀ ℓ,
      (retVal.containsLoan ℓ = true ∨ GAbsMap.containsLoan A_out P_out M_out ℓ) → v.containsLoan ℓ = false)
    (hprojPart : projPartitionOkGen tps Ω ((regions ++ implicitRegsGen tps).flatMap A_in_projs) = true)
    (hp_nt : ∀ τ ∈ paramTys, τ.noRawPtrRegionsOf tps = true)
    (hp_sh : ∀ τ ∈ paramTys, τ.nestedMutShapeOkGen tps = true)
    (hp_exp : ∀ τ ∈ paramTys, ∀ ρ ∈ τ.allExplicitRegions, ExplicitRegScoped tps θ ρ)
    (hp_regs : ∀ τ ∈ paramTys, ∀ r, τ.containsRegion tps r = true →
      r = LLBCSharp.staticRegion ∨ r ∈ regions ++ implicitRegsGen tps)
    (hp_tv : ∀ τ ∈ paramTys, tvarSymProjOk tps θ τ = true)
    (hr_sh : retTy.nestedMutShapeOkGen tps = true)
    (hr_exp : ∀ ρ ∈ retTy.allExplicitRegions, ExplicitRegScoped tps θ ρ)
    (hr_tv : tvarSymProjOk tps θ retTy = true)
    (hself_p : ∀ τ_c ∈ paramTys.map (substGTySym θ), τ_c.hasSelfNestedMut = false)
    (habs_sc : ∀ A ∈ Ω.abs, ∀ σ τ R, GAbsProj.projLoans σ τ R ∈ A.projs →
      τ.nestedMutShapeOkGen tps = true ∧
      (∀ ρ ∈ τ.allExplicitRegions, ExplicitRegScoped tps θ ρ) ∧
      (∀ r, τ.containsRegion tps r = true → ScopedReg tps θ r) ∧
      (∀ r ∈ R, ScopedReg tps θ r) ∧ (∀ r ∈ R, τ.containsRegion tps r = true) ∧
      (A.isImplicit = true → ∀ r ∈ R, r ∈ A.regions))
    (hnbd : ∀ c ∈ LLBCSharp.nestedInnerRegionsDagOf
        ((regions ++ implicitRegsGen tps).flatMap (mapRegionDedup tps θ))
        (paramTys.map (substGTySym θ)) (substGTySym θ retTy),
      noNestBeforeDirDagList c (paramTys.map (substGTySym θ)) = true) :
    let allRegs := regions ++ implicitRegsGen tps
    let regions_c := allRegs.flatMap (mapRegionDedup tps θ)
    let paramTys_c := paramTys.map (substGTySym θ)
    let retTy_c := substGTySym θ retTy
    let argVals_c := argVals.map (substGValWith false (fun _ => 0) θ)
    let retVal_c := substGValWith false (fun _ => 0) θ retVal
    let Ωc := substGStateFanout tps θ Ω
    ∃ (A_in_c A_out_c : LLBC.RegionVar → List LLBCSharp.Val × List LLBCSharp.AbsProj)
      (A_in_dir A_in_nest : LLBC.RegionVar → List LLBCSharp.Val)
      (P_in_c P_out_c : LLBC.RegionVar → List LLBCSharp.AbsProj),
      (∀ r ∈ allRegs, ∀ c ∈ mapRegion tps θ r,
        (A_in_c c).1 = (A_in_vals r).map (substGVal θ) ∧
        (A_in_c c).2 = (A_in_projs r).filterMap (substGAbsProjAt? tps θ c)) ∧
      (∀ r ∈ allRegs, ∀ c ∈ mapRegion tps θ r,
        P_in_c c = (P_in r).filterMap (substGAbsProjAt? tps θ c)) ∧
      (∀ c ∈ regions_c, LLBCSharp.ProjInputsDag Ωc c argVals_c paramTys_c
        (A_in_dir c) (A_in_nest c) (A_in_c c).2 (P_in_c c)) ∧
      (∀ c, (A_in_c c).1 = A_in_dir c ++ A_in_nest c) ∧
      LLBCSharp.ProjOutputDag Ωc retTy_c retVal_c A_out_c P_out_c ∧
      (∀ r ∈ allRegs, ∀ c ∈ mapRegion tps θ r,
        (A_out_c c).1 = (A_out r).1.map (substGVal θ) ∧
        (A_out_c c).2 = (A_out r).2.filterMap (substGAbsProjAt? tps θ c) ++
          (M_out r).filterMap (substGAbsProjAt? tps θ c)) ∧
      (∀ r ∈ allRegs, ∀ c ∈ mapRegion tps θ r,
        P_out_c c = (P_out r).filterMap (substGAbsProjAt? tps θ c)) ∧
      ((A_out_c LLBCSharp.staticRegion).1 =
        (A_out LLBCSharp.staticRegion).1.map (substGValWith false (fun _ => 0) θ)) ∧
      (∀ v ∈ argVals_c, ∀ ℓ,
        (retVal_c.containsLoan ℓ = true ∨ LLBCSharp.AbsMapDag.containsLoan A_out_c ℓ ∨
          LLBCSharp.PipeProjMapDag.containsLoan P_out_c ℓ) → v.containsLoan ℓ = false) ∧
      LLBCSharp.InstSig.projPartitionOk Ωc (regions_c.flatMap (fun ρ => (A_in_c ρ).2)) = true := by
  intro allRegs regions_c paramTys_c retTy_c argVals_c retVal_c Ωc
  have hall_sc : ∀ r ∈ allRegs, ScopedReg tps θ r :=
    fun r hr => scopedReg_of_mem_allRegs hreg_disj hr
  let pre := fun c : LLBC.RegionVar => allRegs.find? (fun r => (mapRegion tps θ r).contains c)
  have hex_of : ∀ c : LLBC.RegionVar, ∃ p : List LLBCSharp.Val × List LLBCSharp.Val,
      ∀ r, pre c = some r →
        LLBCSharp.ProjInputsDag Ωc c argVals_c paramTys_c p.1 p.2
          ((A_in_projs r).filterMap (substGAbsProjAt? tps θ c))
          ((P_in r).filterMap (substGAbsProjAt? tps θ c)) ∧
        (noNestBeforeDirDagList c paramTys_c = true →
          p.1 ++ p.2 = (A_in_vals r).map (substGValWith false (fun _ => 0) θ)) := by
    intro c
    cases hpre : pre c with
    | none => exact ⟨([], []), fun _ h => by cases h⟩
    | some r =>
      have hr_mem : r ∈ allRegs := List.mem_of_find?_eq_some hpre
      have hc_mem : c ∈ mapRegion tps θ r :=
        List.contains_iff_mem.mp (List.find?_some (p := fun r => (mapRegion tps θ r).contains c) hpre)
      obtain ⟨hpi⟩ := hin r hr_mem
      obtain ⟨dirs, nests, hpd, heq⟩ := projInputsGen_substDagFanout hval himp himp_none himp_uniq
        htp_uniq huniq her (hall_sc r hr_mem) hc_mem hpi htyped hp_nt hp_sh hp_exp hp_tv
      exact ⟨(dirs, nests), fun r' hr' => by
        cases Option.some.inj hr'; exact ⟨hpd, heq⟩⟩
  let A_in_dir := fun c => (Classical.choose (hex_of c)).1
  let A_in_nest := fun c => (Classical.choose (hex_of c)).2
  let A_in_c : LLBC.RegionVar → List LLBCSharp.Val × List LLBCSharp.AbsProj := fun c =>
    (A_in_dir c ++ A_in_nest c,
      match pre c with | some r => (A_in_projs r).filterMap (substGAbsProjAt? tps θ c) | none => [])
  let P_in_c : LLBC.RegionVar → List LLBCSharp.AbsProj := fun c =>
    match pre c with | some r => (P_in r).filterMap (substGAbsProjAt? tps θ c) | none => []
  have hp_sh_c : ∀ τ_c ∈ paramTys_c, τ_c.nestedMutShapeOk = true := by
    intro τ_c hτ_c; obtain ⟨τ, hτ, rfl⟩ := List.mem_map.mp hτ_c
    exact substGTySym_nestedMutShapeOk_multi hval τ (hp_sh τ hτ)
  have hnbd_all : ∀ c ∈ regions_c, noNestBeforeDirDagList c paramTys_c = true := by
    intro c hc
    by_cases hcn : c ∈ LLBCSharp.nestedInnerRegionsDagOf regions_c paramTys_c retTy_c
    · exact hnbd c hcn
    · have his_f : LLBCSharp.isNestedInnerRegionDag (paramTys_c.map (fun τ => ("", τ))) retTy_c c = false := by
        cases hb : LLBCSharp.isNestedInnerRegionDag (paramTys_c.map (fun τ => ("", τ))) retTy_c c
        · rfl
        · exact absurd (List.mem_filter.mpr ⟨hc, hb⟩) hcn
      dsimp only [LLBCSharp.isNestedInnerRegionDag, LLBCSharp.outerRegionsOfInnerDag] at his_f
      rw [List.flatMap_map] at his_f; dsimp only at his_f
      have he_nil : ((paramTys_c.flatMap (LLBCSharp.Ty.collectNestedOuterRegionsDag c)) ++
          retTy_c.collectNestedOuterRegionsDag c).eraseDups = [] := by
        cases he : ((paramTys_c.flatMap (LLBCSharp.Ty.collectNestedOuterRegionsDag c)) ++
            retTy_c.collectNestedOuterRegionsDag c).eraseDups
        · rfl
        · rw [he] at his_f; cases his_f
      have happ := List.append_eq_nil_iff.mp (list_eraseDups_eq_nil_iff he_nil)
      exact collectNestedOuterRegionsDag_nil_imp_noNestBeforeDirDagList c
        (fun τ_c hτ_c => List.flatMap_eq_nil_iff.mp happ.1 τ_c hτ_c) hp_sh_c hself_p
  have hA_in : ∀ r ∈ allRegs, ∀ c ∈ mapRegion tps θ r,
      (A_in_c c).1 = (A_in_vals r).map (substGVal θ) ∧
      (A_in_c c).2 = (A_in_projs r).filterMap (substGAbsProjAt? tps θ c) := by
    intro r hr c hc
    have hpre := preimage_some_of_mem_multi hval himp_uniq htp_uniq hall_sc hr hc
    have hpre' : pre c = some r := hpre
    have hspec := (Classical.choose_spec (hex_of c)) r hpre
    have hc_reg : c ∈ regions_c := List.mem_flatMap.mpr ⟨r, hr, mem_mapRegionDedup_iff.mpr hc⟩
    have hvals := hspec.2 (hnbd_all c hc_reg)
    have hmatch_m : (match pre c with | some r => (A_in_projs r).filterMap (substGAbsProjAt? tps θ c) | none => []) =
        (A_in_projs r).filterMap (substGAbsProjAt? tps θ c) := by rw [hpre']
    refine ⟨?_, ?_⟩
    · dsimp only [A_in_c, A_in_dir, A_in_nest]
      simpa [substGVal] using hvals
    · dsimp only [A_in_c]; exact hmatch_m
  have hP_in : ∀ r ∈ allRegs, ∀ c ∈ mapRegion tps θ r,
      P_in_c c = (P_in r).filterMap (substGAbsProjAt? tps θ c) := by
    intro r hr c hc
    have hpre' : pre c = some r := preimage_some_of_mem_multi hval himp_uniq htp_uniq hall_sc hr hc
    dsimp only [P_in_c]; rw [hpre']
  have hin_dag : ∀ c ∈ regions_c,
      LLBCSharp.ProjInputsDag Ωc c argVals_c paramTys_c (A_in_dir c) (A_in_nest c) (A_in_c c).2 (P_in_c c) := by
    intro c hc
    obtain ⟨r, hr, hcr⟩ := List.mem_flatMap.mp hc
    have hpre := preimage_some_of_mem_multi hval himp_uniq htp_uniq hall_sc hr (mem_mapRegionDedup_iff.mp hcr)
    have hpre' : pre c = some r := hpre
    have hspec := (Classical.choose_spec (hex_of c)) r hpre
    have hmatch_m : (match pre c with | some r => (A_in_projs r).filterMap (substGAbsProjAt? tps θ c) | none => []) =
        (A_in_projs r).filterMap (substGAbsProjAt? tps θ c) := by rw [hpre']
    have hmatch_p : (match pre c with | some r => (P_in r).filterMap (substGAbsProjAt? tps θ c) | none => []) =
        (P_in r).filterMap (substGAbsProjAt? tps θ c) := by rw [hpre']
    dsimp only [A_in_c, P_in_c, A_in_dir, A_in_nest]
    rw [hmatch_m, hmatch_p]
    exact hspec.1
  obtain ⟨A_out_c, P_out_c, hout_c, hmatch_out, _, hloan_out⟩ :=
    projOutputGen_substDagFanout hval himp himp_none himp_uniq htp_uniq hout hr_sh hr_exp hr_tv
  have hin_sc : ∀ r ∈ allRegs, ∀ σ τ R, GAbsProj.projBorrows σ τ R ∈ A_in_projs r →
      τ.nestedMutShapeOkGen tps = true ∧
      (∀ ρ ∈ τ.allExplicitRegions, ExplicitRegScoped tps θ ρ) ∧
      (∀ r', τ.containsRegion tps r' = true → ScopedReg tps θ r') ∧
      (∀ r' ∈ R, ScopedReg tps θ r') ∧ (∀ r' ∈ R, r' = r) ∧ τ.containsRegion tps r = true := by
    intro r hr σ τ R hm
    obtain ⟨hpi⟩ := hin r hr
    exact projInputsGen_projBorrows_scoped_multi (hall_sc r hr) hpi hp_sh hp_exp
      (fun τ' hτ' r' hr' => (hp_regs τ' hτ' r' hr').elim
        (fun heq => heq ▸ scopedReg_staticRegion_multi hval hnoImpStatic) (hall_sc r')) σ τ R hm
  have hpart_c := projPartitionOkGen_substFanout hval himp himp_none himp_uniq htp_uniq
    hin_sc habs_sc (fun c => (A_in_c c).2) (fun r hr c hc => (hA_in r hr c (mem_mapRegionDedup_iff.mp hc)).2) hprojPart
  have hA_out_static : (A_out_c LLBCSharp.staticRegion).1 =
      (A_out LLBCSharp.staticRegion).1.map (substGValWith false (fun _ => 0) θ) :=
    (hmatch_out LLBCSharp.staticRegion LLBCSharp.staticRegion
      (scopedReg_staticRegion_multi hval hnoImpStatic)
      (by rw [mapRegion_staticRegion_of_noImpStatic θ hnoImpStatic]; exact List.mem_cons_self)).1
  refine ⟨A_in_c, A_out_c, A_in_dir, A_in_nest, P_in_c, P_out_c,
    hA_in, hP_in, hin_dag, (fun _ => rfl), hout_c, ?_, ?_, hA_out_static,
    gInstSig_disjOut_substDagFanout hloan_out hdisjOut, hpart_c⟩
  · intro r hr c hc
    have hm := hmatch_out r c (hall_sc r hr) hc
    exact ⟨by simpa [substGVal] using hm.1, hm.2.1⟩
  · intro r hr c hc
    exact (hmatch_out r c (hall_sc r hr) hc).2.2

private theorem flatMap_mapRegionDedup_containsStatic_false {tps : List TyParamDecl}
    {fnRegs : List LLBC.RegionVar} {θ : TySubst} (hval : ValidTySubstMulti tps fnRegs θ)
    {regions : List LLBC.RegionVar}
    (hnoStaticReg : regions.contains LLBCSharp.staticRegion = false)
    (hnoImpStatic : tps.all (fun tp => tp.implicitRegion != some LLBCSharp.staticRegion) = true) :
    ((regions ++ implicitRegsGen tps).flatMap (mapRegionDedup tps θ)).contains LLBCSharp.staticRegion = false := by
  rw [Bool.eq_false_iff]
  intro hcont
  obtain ⟨r, hr, hcr⟩ := List.mem_flatMap.mp (List.contains_iff_mem.mp hcont)
  have hmr : LLBCSharp.staticRegion ∈ mapRegion tps θ r := mem_mapRegionDedup_iff.mp hcr
  dsimp only [mapRegion] at hmr
  cases hfind : tps.find? (fun tp => tp.implicitRegion == some r) with
  | some tp =>
    rw [hfind] at hmr
    have htp : tp ∈ tps := List.mem_of_find?_eq_some hfind
    have hcs := (containsRegion_llbc_iff_mem_allRegions (LLBCSharp.toSymbolicTy (θ tp.id)) LLBCSharp.staticRegion).mpr hmr
    rw [hval.not_containsStatic htp] at hcs; cases hcs
  | none =>
    rw [hfind, List.mem_singleton] at hmr
    subst hmr
    rcases List.mem_append.mp hr with hr_reg | hr_imp
    · rw [List.contains_iff_mem.mpr hr_reg] at hnoStaticReg; cases hnoStaticReg
    · obtain ⟨tp, htp, _, himp_eq⟩ := mem_implicitRegsGen_iff.mp hr_imp
      have hne := List.all_eq_true.mp hnoImpStatic tp htp
      rw [bne_iff_ne] at hne
      exact hne himp_eq

private theorem mem_buildDagAbsList_regions
    {regions nestedInner : List LLBC.RegionVar}
    {absIds pipeIds : List LLBCSharp.AbsId}
    {outerOf : LLBC.RegionVar → List LLBC.RegionVar}
    {outlives : List (LLBC.RegionVar × LLBC.RegionVar)}
    {pipeVals : LLBC.RegionVar → List LLBCSharp.Val}
    {pipeProjs : LLBC.RegionVar → List LLBCSharp.AbsProj}
    {mainVals : LLBC.RegionVar → List LLBCSharp.Val}
    {mainProjs : LLBC.RegionVar → List LLBCSharp.AbsProj}
    {pipeChildTys : LLBC.RegionVar → List LLBCSharp.DataTy}
    {outerEdgeTys outlEdgeTys : LLBC.RegionVar → LLBC.RegionVar → List LLBCSharp.DataTy}
    {noPureShr : Bool} {A : LLBCSharp.RegionAbs}
    (hA : A ∈ LLBCSharp.buildDagAbsList regions nestedInner absIds pipeIds outerOf outlives
      pipeVals pipeProjs mainVals mainProjs pipeChildTys outerEdgeTys outlEdgeTys noPureShr) :
    ∃ ρ ∈ regions, A.regions = [ρ] := by
  dsimp only [LLBCSharp.buildDagAbsList] at hA
  rw [List.mem_flatMap] at hA
  rcases hA with ⟨ρ, hρ, hmem⟩
  by_cases hm : ρ ∈ nestedInner <;> simp [hm] at hmem
  · rcases hmem with rfl | rfl <;> exact ⟨ρ, hρ, rfl⟩
  · subst hmem; exact ⟨ρ, hρ, rfl⟩

private theorem gInstSig_substFanout_inner {tps : List TyParamDecl} {fnRegs : List LLBC.RegionVar}
    {θ : TySubst} (hval : ValidTySubstMulti tps fnRegs θ)
    (himp : ∀ tp ∈ tps, tp.noBorrows = false → ∃ r_tp, tp.implicitRegion = some r_tp)
    (himp_none : ∀ tp ∈ tps, tp.noBorrows = true → tp.implicitRegion = none)
    (himp_uniq : ∀ tp ∈ tps, ∀ tp' ∈ tps, tp'.id ≠ tp.id →
      tp.implicitRegion.isSome → tp'.implicitRegion ≠ tp.implicitRegion)
    (htp_uniq : ∀ tp₁ ∈ tps, ∀ tp₂ ∈ tps, tp₁.id = tp₂.id → tp₁.implicitRegion = tp₂.implicitRegion)
    (htp_nodup : (tps.map TyParamDecl.id).Nodup)
    (htvar_ns : ∀ tp ∈ tps, (LLBCSharp.toSymbolicTy (θ tp.id)).noNestedMutInSumDag = true)
    (htvar_deep : ∀ tp ∈ tps, (LLBCSharp.toSymbolicTy (θ tp.id)).noAdtShrRegion = true)
    {regions : List LLBC.RegionVar} (hreg_disj : ∀ r ∈ regions, ExplicitRegScoped tps θ r)
    (hnodupRegs : regions.Nodup) {Ω : GState} (her : ErasedAbsEmptyVals tps θ Ω)
    (huniq : ∀ aid, Ω.UniqueAbsAt aid) {paramTys : List GTy} {retTy : GTy}
    {absIds pipeIds mainImpIds : List LLBCSharp.AbsId}
    {staticId : LLBCSharp.AbsId}
    (hlenAbs : absIds.length = regions.length)
    (hlenPipe : pipeIds.length = ((regions ++ implicitRegsGen tps).filter
      (fun r => !(((paramTys.flatMap (GTy.collectOuterOf r tps)) ++ retTy.collectOuterOf r tps).eraseDups).isEmpty)).length)
    (hlenImp : mainImpIds.length = (implicitRegsGen tps).length)
    (hnodupAbs : (absIds ++ pipeIds ++ mainImpIds).Nodup)
    (hfreshAbs : ∀ id ∈ absIds ++ pipeIds ++ mainImpIds, Ω.FreshAbsId id)
    (hstaticId : staticId ∉ absIds ++ pipeIds ++ mainImpIds ∧ Ω.FreshAbsId staticId)
    (hnoStaticReg : regions.contains LLBCSharp.staticRegion = false)
    (hnoImpStatic : tps.all (fun tp => tp.implicitRegion != some LLBCSharp.staticRegion) = true)
    (hparamShape : paramTys.all (GTy.staticShapeOkOf tps) = true)
    (hretShape : retTy.staticShapeOkOf tps = true)
    {argVals : List GVal} {retVal : GVal}
    {A_in_vals : LLBC.RegionVar → List GVal} {A_in_projs P_in : LLBC.RegionVar → List GAbsProj}
    {A_out : LLBC.RegionVar → List GVal × List GAbsProj} {P_out M_out : LLBC.RegionVar → List GAbsProj}
    (htyped : WellTypedArgsGen tps Ω (regions ++ implicitRegsGen tps) argVals paramTys)
    (hin : ∀ ρ ∈ regions ++ implicitRegsGen tps,
      Nonempty (ProjInputsGen tps ρ argVals paramTys (A_in_vals ρ) (A_in_projs ρ) (P_in ρ)))
    (hout : ProjOutputGen tps Ω retTy retVal A_out P_out M_out)
    (hshrValid : ∀ v ∈ argVals, ∀ ℓ, v.containsBorrowShrRes ℓ = true →
      ∃ h v_shr, Ω.lookupHole? h = some (.loanShr ℓ v_shr))
    (hdisjOut : ∀ v ∈ argVals, ∀ ℓ,
      (retVal.containsLoan ℓ = true ∨ GAbsMap.containsLoan A_out P_out M_out ℓ) → v.containsLoan ℓ = false)
    (hprojPart : projPartitionOkGen tps Ω ((regions ++ implicitRegsGen tps).flatMap A_in_projs) = true)
    (hopaqueRet : opaqueSharedRetOkGen tps argVals paramTys retTy = true)
    (hself : (paramTys.all (fun τ => !τ.hasSelfNestedMutGen tps) && !retTy.hasSelfNestedMutGen tps) = true)
    (hws2 : wellShapedNested2SigGen tps regions paramTys retTy = true)
    (hord : nestedArgMutOrderOkGen tps (regions ++ implicitRegsGen tps) argVals paramTys = true)
    (hp_nt : ∀ τ ∈ paramTys, τ.noRawPtrRegionsOf tps = true)
    (hp_sh : ∀ τ ∈ paramTys, τ.nestedMutShapeOkGen tps = true)
    (hp_deep : ∀ τ ∈ paramTys, noDeepAdtShrGenAt 0 τ = true)
    (hp_exp : ∀ τ ∈ paramTys, ∀ ρ ∈ τ.allExplicitRegions, ExplicitRegScoped tps θ ρ)
    (hp_regs : ∀ τ ∈ paramTys, ∀ r, τ.containsRegion tps r = true →
      r = LLBCSharp.staticRegion ∨ r ∈ regions ++ implicitRegsGen tps)
    (hp_tv : ∀ τ ∈ paramTys, tvarSymProjOk tps θ τ = true)
    (hr_sh : retTy.nestedMutShapeOkGen tps = true)
    (hr_exp : ∀ ρ ∈ retTy.allExplicitRegions, ExplicitRegScoped tps θ ρ)
    (hr_regs : ∀ r, retTy.containsRegion tps r = true →
      r = LLBCSharp.staticRegion ∨ r ∈ regions ++ implicitRegsGen tps)
    (hr_tv : tvarSymProjOk tps θ retTy = true)
    (htvar_er : ∀ tp ∈ tps, tp.noBorrows = false → ∀ r_tp ∈ tp.implicitRegion,
      (retTy.nestedMutInnerDataTysGen tps r_tp).isEmpty = false →
      ∀ c ∈ (substGTySym θ (.tvar tp.id)).allRegions,
        LLBCSharp.giveBackDataTy? [c] (substGTySym θ (.tvar tp.id)) =
          some (LLBCSharp.eraseTyData (substGTySym θ (.tvar tp.id))))
    (habs_sc : ∀ A ∈ Ω.abs, ∀ σ τ R, GAbsProj.projLoans σ τ R ∈ A.projs →
      τ.nestedMutShapeOkGen tps = true ∧
      (∀ ρ ∈ τ.allExplicitRegions, ExplicitRegScoped tps θ ρ) ∧
      (∀ r, τ.containsRegion tps r = true → ScopedReg tps θ r) ∧
      (∀ r ∈ R, ScopedReg tps θ r) ∧ (∀ r ∈ R, τ.containsRegion tps r = true) ∧
      (A.isImplicit = true → ∀ r ∈ R, r ∈ A.regions))
    (hfreshEdges : ∀ A ∈ Ω.abs, ∀ id ∈ A.waitsOn ++ A.edgeOutIds, ¬ Ω.FreshAbsId id)
    (hnbd : ∀ c ∈ LLBCSharp.nestedInnerRegionsDagOf
        ((regions ++ implicitRegsGen tps).flatMap (mapRegionDedup tps θ))
        (paramTys.map (substGTySym θ)) (substGTySym θ retTy),
      noNestBeforeDirDagList c (paramTys.map (substGTySym θ)) = true)
    (noPureShr b : Bool) :
    let allRegs := regions ++ implicitRegsGen tps
    let regions_c := allRegs.flatMap (mapRegionDedup tps θ)
    let paramTys_c := paramTys.map (substGTySym θ)
    let retTy_c := substGTySym θ retTy
    let newAbs := buildCallAbsList tps regions absIds pipeIds mainImpIds paramTys retTy
      A_in_vals A_in_projs P_in A_out P_out M_out noPureShr ++
      mkStaticOutGAbs staticId (A_out LLBCSharp.staticRegion).1
    let baseAbs_c := substGAbsListFanout false (fun _ => 0) tps θ newAbs
    let newAbs_c := baseAbs_c.map (fun A =>
      if b && !A.regions.contains LLBCSharp.staticRegion then { A with noPureShr := true } else A)
    let argVals_c := argVals.map (substGValWith false (fun _ => 0) θ)
    let retVal_c := substGValWith false (fun _ => 0) θ retVal
    (if LLBCSharp.nestedInnerRegionsDagOf regions_c paramTys_c retTy_c = [] then
      LLBCSharp.InstSig (substGStateFanout tps θ Ω) regions_c paramTys_c argVals_c retTy_c newAbs_c retVal_c
     else
      LLBCSharp.InstSigDag (substGStateFanout tps θ Ω) regions_c paramTys_c argVals_c retTy_c [] newAbs_c retVal_c) ∧
    substGStateFanout tps θ (Ω.pushAbsList newAbs) = (substGStateFanout tps θ Ω).pushAbsList baseAbs_c ∧
    (∀ A ∈ newAbs_c, A.noPureShr = (if A.isStatic then false else (b || noPureShr)) ∧ A.childOutTys = []) := by
  intro allRegs regions_c paramTys_c retTy_c newAbs baseAbs_c newAbs_c argVals_c retVal_c
  let callAbs := buildCallAbsList tps regions absIds pipeIds mainImpIds paramTys retTy
    A_in_vals A_in_projs P_in A_out P_out M_out noPureShr
  have hself_c := hasSelfNestedMutTys_of_gen hval himp himp_none himp_uniq htp_uniq
    hp_sh hr_sh hp_exp hr_exp hself
  have hself_p : ∀ τ_c ∈ paramTys_c, τ_c.hasSelfNestedMut = false := by
    intro τ_c hτ_c
    have hs := hself_c
    dsimp only [LLBCSharp.hasSelfNestedMutTys, LLBCSharp.hasSelfNestedMut] at hs
    rw [Bool.or_eq_false_iff, List.any_eq_false] at hs
    exact Bool.eq_false_iff.mpr (hs.1 ("", τ_c) (List.mem_map.mpr ⟨τ_c, hτ_c, rfl⟩))
  obtain ⟨A_in_c, A_out_c, A_in_dir, A_in_nest, P_in_c, P_out_c,
      hA_in, hP_in, hin_dag, hA_in_vals_eq, hout_c, hA_out, hP_out, hA_out_static, hdisj_c, hpart_c⟩ :=
    gInstSig_substFanout_common hval himp himp_none himp_uniq htp_uniq hnoImpStatic hreg_disj her huniq
      htyped hin hout hdisjOut hprojPart hp_nt hp_sh hp_exp hp_regs hp_tv hr_sh hr_exp hr_tv
      hself_p habs_sc hnbd
  have hws_outer := ws2_outer_facts_multi hval himp himp_none himp_uniq htp_uniq
    hreg_disj hp_sh hr_sh hp_exp hr_exp hws2
  have hnd_all := allRegs_nodup_of_scoped hnodupRegs htp_nodup himp_uniq hreg_disj
  have hall_sc : ∀ r ∈ allRegs, ScopedReg tps θ r :=
    fun r hr => scopedReg_of_mem_allRegs hreg_disj hr
  have hnd_reg_c := flatMap_mapRegionDedup_nodup_multi hval himp_uniq htp_uniq hnd_all hall_sc
  have hnoStaticReg_c : regions_c.contains LLBCSharp.staticRegion = false :=
    flatMap_mapRegionDedup_containsStatic_false hval hnoStaticReg hnoImpStatic
  have hp_st : ∀ τ ∈ paramTys, τ.staticShapeOkOf tps = true := List.all_eq_true.mp hparamShape
  have hp_shape_c : paramTys_c.all LLBCSharp.Ty.staticShapeOk = true := by
    rw [List.all_eq_true]
    intro τ_c hτ_c
    obtain ⟨τ, hτ, rfl⟩ := List.mem_map.mp hτ_c
    exact substGTySym_staticShapeOk_multi hval (hp_st τ hτ)
  have hr_shape_c : retTy_c.staticShapeOk = true :=
    substGTySym_staticShapeOk_multi hval hretShape
  have hstaticFresh_c : (substGStateFanout tps θ Ω).FreshAbsId (fanoutAbsId staticId 0) :=
    substGStateFanoutWith_freshAbsId false (fun _ => 0) tps θ hstaticId.2 0
  have hpush := gInstSig_substGStateFanout_pushAbsList (θ := θ) (staticId := staticId)
    hfreshEdges paramTys retTy A_in_vals A_in_projs P_in A_out P_out M_out noPureShr
    hlenAbs hlenImp hnd_all hlenPipe hfreshAbs hstaticId.2
    (fun r hr hne ρ hρ => List.mem_append_left _ (hws_outer.2.1 r hr hne ρ hρ).1)
  have hbase_split : baseAbs_c =
      substGAbsListFanout false (fun _ => 0) tps θ callAbs ++
      LLBCSharp.mkStaticOutAbs (fanoutAbsId staticId 0) (A_out_c LLBCSharp.staticRegion).1 := by
    dsimp only [baseAbs_c, newAbs, callAbs]
    rw [substGAbsListFanout_append_mkStaticOutGAbs false (fun _ => 0) θ hnoImpStatic _ staticId _
      (fun B hB hm => hstaticId.1 (buildCallAbsList_waits_edges_mem tps regions absIds pipeIds mainImpIds
        paramTys retTy A_in_vals A_in_projs P_in A_out P_out M_out noPureShr hlenAbs hlenImp hnd_all hlenPipe
        (fun r hr hne ρ hρ => List.mem_append_left _ (hws_outer.2.1 r hr hne ρ hρ).1) B hB staticId (Or.inl hm)))
      (fun B hB hm => hstaticId.1 (buildCallAbsList_waits_edges_mem tps regions absIds pipeIds mainImpIds
        paramTys retTy A_in_vals A_in_projs P_in A_out P_out M_out noPureShr hlenAbs hlenImp hnd_all hlenPipe
        (fun r hr hne ρ hρ => List.mem_append_left _ (hws_outer.2.1 r hr hne ρ hρ).1) B hB staticId (Or.inr hm))),
      ← hA_out_static]
  have hA_in_imp : ∀ r ∈ implicitRegsGen tps, A_in_vals r = [] := fun r hr => by
    obtain ⟨tp, htp, _, himp_r⟩ := mem_implicitRegsGen_iff.mp hr
    obtain ⟨hpi⟩ := hin r (List.mem_append_right _ hr)
    exact projInputsGen_implicit_vals_nil (fun hx => hx.1 tp htp himp_r) hpi hp_exp
  have hA_out_imp : ∀ r ∈ implicitRegsGen tps, (A_out r).1 = [] := fun r hr => by
    obtain ⟨tp, htp, _, himp_r⟩ := mem_implicitRegsGen_iff.mp hr
    exact projOutputGen_implicit_vals_nil (fun hx => hx.1 tp htp himp_r) hout hr_exp
  have hP_out_exp : ∀ r ∈ regions, P_out r = [] ∧ M_out r = [] := fun r hr =>
    let ho := projOutputGen_projs_subst_eq_at hval himp himp_none himp_uniq (hreg_disj r hr) hout hr_sh hr_exp
    ⟨ho.2.1, ho.2.2⟩
  have hA_in_exp : ∀ r ∈ regions,
      (A_in_projs r).filterMap (substGAbsProjDedup? tps θ) = (A_in_projs r).filterMap (substGAbsProjAt? tps θ r) := by
    intro r hr; obtain ⟨hpi⟩ := hin r (List.mem_append_left _ hr)
    exact (projInputsGen_projs_subst_eq_at hval himp himp_none himp_uniq (hreg_disj r hr) hpi hp_sh hp_exp).1
  have hP_in_exp : ∀ r ∈ regions,
      (P_in r).filterMap (substGAbsProjDedup? tps θ) = (P_in r).filterMap (substGAbsProjAt? tps θ r) := by
    intro r hr; obtain ⟨hpi⟩ := hin r (List.mem_append_left _ hr)
    exact (projInputsGen_projs_subst_eq_at hval himp himp_none himp_uniq (hreg_disj r hr) hpi hp_sh hp_exp).2
  have hA_out_exp : ∀ r ∈ regions,
      (A_out r).2.filterMap (substGAbsProjDedup? tps θ) = (A_out r).2.filterMap (substGAbsProjAt? tps θ r) :=
    fun r hr => (projOutputGen_projs_subst_eq_at hval himp himp_none himp_uniq (hreg_disj r hr) hout hr_sh hr_exp).1
  have hdag_res := buildCallAbsList_substGAbsListFanout_dag hval himp_uniq htp_uniq hreg_disj
    hnodupRegs htp_nodup hlenAbs hlenImp paramTys retTy hlenPipe hnodupAbs noPureShr
    hA_in_imp hA_out_imp hP_out_exp hA_in hA_in_exp hP_in hP_in_exp hA_out hA_out_exp hP_out
    hws_outer.1 hws_outer.2.1 hws_outer.2.2
  dsimp only at hdag_res
  have hnoPure_call := mem_substGAbsListFanout_noPureShr_childOutTys false (fun _ => 0) tps θ callAbs noPureShr
    (fun B hB => (buildCallAbsList_absIds_mem tps regions absIds pipeIds mainImpIds paramTys retTy
      A_in_vals A_in_projs P_in A_out P_out M_out noPureShr hlenAbs hlenImp hnd_all hlenPipe B hB).2)
  have hnoPure : ∀ A ∈ newAbs_c, A.noPureShr = (if A.isStatic then false else (b || noPureShr)) ∧ A.childOutTys = [] := by
    intro A hA
    obtain ⟨A₀, hA₀, rfl⟩ := List.mem_map.mp hA
    rw [hbase_split, List.mem_append] at hA₀
    rcases hA₀ with hA₀ | hA₀
    · have h0 := hnoPure_call A₀ hA₀
      have hA₀_dag : A₀ ∈ _ := hdag_res.2.2.2.2.2 ▸ hA₀
      obtain ⟨ρ, hρ, hregs_eq⟩ := mem_buildDagAbsList_regions hA₀_dag
      have hne : ρ ≠ LLBCSharp.staticRegion := fun heq => by
        subst heq; rw [List.contains_iff_mem.mpr hρ] at hnoStaticReg_c; cases hnoStaticReg_c
      have hnot_cont : A₀.regions.contains LLBCSharp.staticRegion = false := by
        rw [hregs_eq]; simp [hne.symm]
      have hnot_st : A₀.isStatic = false := by
        dsimp only [LLBCSharp.RegionAbs.isStatic]; rw [hregs_eq]; simp [hne]
      cases b with
      | false => simpa [hnot_st] using h0
      | true =>
        simp only [hnot_cont, Bool.not_false, Bool.and_true, ↓reduceIte]
        have hnot_st' : ({ A₀ with noPureShr := true } : LLBCSharp.RegionAbs).isStatic = false := hnot_st
        simp only [hnot_st', Bool.false_eq_true, ↓reduceIte, Bool.true_or]
        exact ⟨trivial, h0.2⟩
    · have hst₀ : A₀.isStatic = true := LLBCSharp.isStatic_of_mem_mkStaticOutAbs hA₀
      obtain ⟨_, rfl⟩ := LLBCSharp.mem_mkStaticOutAbs hA₀
      have hcont : ([LLBCSharp.staticRegion] : List LLBC.RegionVar).contains LLBCSharp.staticRegion = true :=
        List.contains_iff_mem.mpr List.mem_cons_self
      simp only [hcont, Bool.not_true, Bool.and_false, Bool.false_eq_true, ↓reduceIte, hst₀]
      exact ⟨trivial, rfl⟩
  refine ⟨?_, hpush, hnoPure⟩
  have hshr := shrValid_substFanout her huniq hshrValid
  have hopaque_c := opaqueSharedRetOkGen_substFanout hval himp himp_none himp_uniq htp_uniq htyped
    hp_sh hp_exp (fun τ hτ r hr => (hp_regs τ hτ r hr).elim
      (fun heq => heq ▸ scopedReg_staticRegion_multi hval hnoImpStatic) (hall_sc r))
    hr_sh hr_exp (fun r hr => (hr_regs r hr).elim
      (fun heq => heq ▸ scopedReg_staticRegion_multi hval hnoImpStatic) (hall_sc r)) hopaqueRet
  have hwt_dag := wellTypedArgsDag_mono_regions
    (fun _ h => mem_flatMap_mapRegionDedup_iff.mpr h)
    (wellTypedArgsGen_substDagFanout hval himp himp_none himp_uniq her huniq
      htyped hp_sh hp_nt hp_exp hp_tv)
  by_cases hni : LLBCSharp.nestedInnerRegionsDagOf regions_c paramTys_c retTy_c = []
  · simp only [hni, ↓reduceIte]
    have hflat_res := buildCallAbsList_substGAbsListFanout_flat hval himp_uniq htp_uniq hreg_disj
      hnodupRegs htp_nodup hlenAbs hlenImp paramTys retTy hlenPipe hnodupAbs noPureShr
      hA_in_imp hA_out_imp hP_out_exp hA_in hA_in_exp hP_in hP_in_exp hA_out hA_out_exp hP_out
      hws_outer.1 hws_outer.2.1 hws_outer.2.2 hni
    dsimp only at hflat_res
    dsimp only [newAbs_c]
    rw [hbase_split, hflat_res.2.2.2]
    have hcol_nil := nestedInnerRegionsDagOf_nil_imp_collectOuter_nil hni
    have hp_shape_fn : ∀ τ_c ∈ paramTys_c, τ_c.staticShapeOk = true := List.all_eq_true.mp hp_shape_c
    have hp_regs_c : ∀ τ_c ∈ paramTys_c, ∀ c', τ_c.containsRegion c' = true →
        c' = LLBCSharp.staticRegion ∨ c' ∈ regions_c := by
      intro τ_c hτ_c c' hc'; obtain ⟨τ, hτ, rfl⟩ := List.mem_map.mp hτ_c
      exact (substGTySym_containsRegion_in_regions_c hval himp himp_none himp_uniq hnoImpStatic
        (hp_sh τ hτ) (hp_exp τ hτ) (hp_regs τ hτ) c' hc').imp_right mem_flatMap_mapRegionDedup_iff.mpr
    have hp_allregs_c : ∀ τ_c ∈ paramTys_c, ∀ c' ∈ τ_c.allRegions,
        c' = LLBCSharp.staticRegion ∨ c' ∈ regions_c := fun τ_c hτ_c c' hc' =>
      hp_regs_c τ_c hτ_c c' ((containsRegion_llbc_iff_mem_allRegions τ_c c').mpr hc')
    have hr_regs_c : ∀ c', retTy_c.containsRegion c' = true →
        c' = LLBCSharp.staticRegion ∨ c' ∈ regions_c := fun c' hc' =>
      (substGTySym_containsRegion_in_regions_c hval himp himp_none himp_uniq hnoImpStatic
        hr_sh hr_exp hr_regs c' hc').imp_right mem_flatMap_mapRegionDedup_iff.mpr
    have hout_flat := projOutputDag_to_projOutput hout_c hr_shape_c hr_regs_c (fun c hc => (hcol_nil c hc).2)
    have hin_flat : ∀ c ∈ regions_c, LLBCSharp.ProjInputs (substGStateFanout tps θ Ω) c
        argVals_c paramTys_c (A_in_c c).1 (A_in_c c).2 := by
      intro c hc
      have hpr := projInputsDag_to_projInputs (hin_dag c hc) hp_shape_fn hp_regs_c
        (fun τ_c hτ_c c' hc' => (hcol_nil c' hc').1 τ_c hτ_c)
      rw [hA_in_vals_eq c, hpr.2.1, List.append_nil]
      exact hpr.1
    have hstaticDisj_flat : fanoutAbsId staticId 0 ∉ _ := fun hmem => by
      obtain ⟨aid, haid, idx, heq⟩ := hflat_res.2.2.1 _ hmem
      exact hstaticId.1 ((fanoutAbsId_inj heq).1 ▸ haid)
    exact instSig_mk_liftNoPureShr hflat_res.1 hflat_res.2.1
      (fun id hid => by
        obtain ⟨aid, haid, idx, rfl⟩ := hflat_res.2.2.1 id hid
        exact substGStateFanoutWith_freshAbsId false (fun _ => 0) tps θ (hfreshAbs aid haid) idx)
      (wellTypedArgsDag_to_wellTypedArgs hwt_dag hp_shape_fn hp_allregs_c
        (fun τ_c hτ_c c hc => (hcol_nil c hc).1 τ_c hτ_c))
      hin_flat hout_flat.1 hshr
      (fun v hv ℓ h => hdisj_c v hv ℓ (h.elim Or.inl (fun h2 => Or.inr (Or.inl h2))))
      hpart_c hopaque_c (nestedInnerRegionsDagOf_nil_imp_nestedInnerRegionsOf_nil hni)
      hself_c hstaticDisj_flat hstaticFresh_c hnoStaticReg_c hp_shape_c hr_shape_c noPureShr b
  · have hni_f : (LLBCSharp.nestedInnerRegionsDagOf regions_c paramTys_c retTy_c = []) ↔ False :=
      iff_false_intro hni
    simp only [hni_f, ↓reduceIte]
    dsimp only [newAbs_c]
    rw [hbase_split, hdag_res.2.2.2.2.2]
    have hstaticDisj_dag : fanoutAbsId staticId 0 ∉ _ := fun hmem => by
      obtain ⟨aid, haid, idx, heq⟩ := hdag_res.2.2.2.2.1 _ hmem
      exact hstaticId.1 ((fanoutAbsId_inj heq).1 ▸ haid)
    exact instSigDag_liftNoPureShr b (LLBCSharp.InstSigDag.mk (fun h => hni h.1) hself_c hnd_reg_c
      hdag_res.2.1 hdag_res.2.2.1 hdag_res.2.2.2.1
      (fun id hid => by
        obtain ⟨aid, haid, idx, rfl⟩ := hdag_res.2.2.2.2.1 id hid
        exact substGStateFanoutWith_freshAbsId false (fun _ => 0) tps θ (hfreshAbs aid haid) idx)
      hwt_dag hin_dag (fun c _ => hA_in_vals_eq c) hout_c hshr hdisj_c hpart_c hopaque_c
      (wellShapedDagSig_subst_multi hval himp himp_none himp_uniq htp_uniq htvar_ns htvar_deep
        hnoImpStatic hreg_disj hp_sh hp_deep hr_sh hp_st hretShape hp_exp hr_exp hp_regs hr_regs htvar_er hself hws2)
      (nestedArgMutOrderOkDag_mono_regions (fun _ h => mem_flatMap_mapRegionDedup_iff.mp h)
        (nestedArgMutOrderOkDag_subst_multi hval himp himp_none himp_uniq htp_uniq hnoImpStatic hreg_disj
          htyped hp_exp hp_regs hord))
      (fun _ => []) (fun _ _ => []) (fun _ _ => []) noPureShr
      (fanoutAbsId staticId 0) hstaticDisj_dag hstaticFresh_c hnoStaticReg_c hp_shape_c hr_shape_c)

end TopLowering

end SubstGInstSigFanout

open SubstGInstSigFanout in
/-- Lower generic call judgment `GInstSig` with arbitrary region fan-out to either flat
    `LLBCSharp.InstSig` (when `nestedInnerRegionsDagOf = []`) or general-DAG `LLBCSharp.InstSigDag`
    (when `nestedInnerRegionsDagOf ≠ []`), optionally applying a boolean `noPureShr` floor `b`
    compatible with `TaintFloor.taintAllNoPureShr`. -/
theorem gInstSig_substFanout_liftNoPureShr {tps : List TyParamDecl} {fnRegs : List LLBC.RegionVar}
    {θ : TySubst} (hval : ValidTySubstMulti tps fnRegs θ)
    (himp : ∀ tp ∈ tps, tp.noBorrows = false → ∃ r_tp, tp.implicitRegion = some r_tp)
    (himp_none : ∀ tp ∈ tps, tp.noBorrows = true → tp.implicitRegion = none)
    (himp_uniq : ∀ tp ∈ tps, ∀ tp' ∈ tps, tp'.id ≠ tp.id →
      tp.implicitRegion.isSome → tp'.implicitRegion ≠ tp.implicitRegion)
    (htp_uniq : ∀ tp₁ ∈ tps, ∀ tp₂ ∈ tps, tp₁.id = tp₂.id → tp₁.implicitRegion = tp₂.implicitRegion)
    (htp_nodup : (tps.map TyParamDecl.id).Nodup)
    (htvar_ns : ∀ tp ∈ tps, (LLBCSharp.toSymbolicTy (θ tp.id)).noNestedMutInSumDag = true)
    (htvar_deep : ∀ tp ∈ tps, (LLBCSharp.toSymbolicTy (θ tp.id)).noAdtShrRegion = true)
    {sig : GFunSig} {tyInst : TyVar → GTy} {regMap : LLBC.RegionVar → LLBC.RegionVar}
    {Ω : GState} {argVals : List GVal} {retVal : GVal} {newAbs : List GRegionAbs} {Ω' : GState}
    (hsig : GInstSig tps sig tyInst regMap Ω argVals retVal newAbs Ω')
    (her : ErasedAbsEmptyVals tps θ Ω)
    (huniq : ∀ aid, Ω.UniqueAbsAt aid)
    (hreg_disj : ∀ r ∈ sig.regions.map regMap, ExplicitRegScoped tps θ r)
    (hp_nt : ∀ τ ∈ sig.params.map (fun (_, τ) => mapRegionsGTy regMap (substGTyGen tyInst τ)),
      τ.noRawPtrRegionsOf tps = true)
    (hp_sh : ∀ τ ∈ sig.params.map (fun (_, τ) => mapRegionsGTy regMap (substGTyGen tyInst τ)),
      τ.nestedMutShapeOkGen tps = true)
    (hp_deep : ∀ τ ∈ sig.params.map (fun (_, τ) => mapRegionsGTy regMap (substGTyGen tyInst τ)),
      noDeepAdtShrGenAt 0 τ = true)
    (hp_exp : ∀ τ ∈ sig.params.map (fun (_, τ) => mapRegionsGTy regMap (substGTyGen tyInst τ)),
      ∀ ρ ∈ τ.allExplicitRegions, ExplicitRegScoped tps θ ρ)
    (hp_regs : ∀ τ ∈ sig.params.map (fun (_, τ) => mapRegionsGTy regMap (substGTyGen tyInst τ)),
      ∀ r, τ.containsRegion tps r = true →
        r = LLBCSharp.staticRegion ∨ r ∈ sig.regions.map regMap ++ implicitRegsGen tps)
    (hp_tv : ∀ τ ∈ sig.params.map (fun (_, τ) => mapRegionsGTy regMap (substGTyGen tyInst τ)),
      tvarSymProjOk tps θ τ = true)
    (hr_sh : (mapRegionsGTy regMap (substGTyGen tyInst sig.retTy)).nestedMutShapeOkGen tps = true)
    (hr_exp : ∀ ρ ∈ (mapRegionsGTy regMap (substGTyGen tyInst sig.retTy)).allExplicitRegions,
      ExplicitRegScoped tps θ ρ)
    (hr_regs : ∀ r, (mapRegionsGTy regMap (substGTyGen tyInst sig.retTy)).containsRegion tps r = true →
      r = LLBCSharp.staticRegion ∨ r ∈ sig.regions.map regMap ++ implicitRegsGen tps)
    (hr_tv : tvarSymProjOk tps θ (mapRegionsGTy regMap (substGTyGen tyInst sig.retTy)) = true)
    (htvar_er : ∀ tp ∈ tps, tp.noBorrows = false → ∀ r_tp ∈ tp.implicitRegion,
      ((mapRegionsGTy regMap (substGTyGen tyInst sig.retTy)).nestedMutInnerDataTysGen tps r_tp).isEmpty = false →
      ∀ c ∈ (substGTySym θ (.tvar tp.id)).allRegions,
        LLBCSharp.giveBackDataTy? [c] (substGTySym θ (.tvar tp.id)) =
          some (LLBCSharp.eraseTyData (substGTySym θ (.tvar tp.id))))
    (habs_sc : ∀ A ∈ Ω.abs, ∀ σ τ R, GAbsProj.projLoans σ τ R ∈ A.projs →
      τ.nestedMutShapeOkGen tps = true ∧
      (∀ ρ ∈ τ.allExplicitRegions, ExplicitRegScoped tps θ ρ) ∧
      (∀ r, τ.containsRegion tps r = true → ScopedReg tps θ r) ∧
      (∀ r ∈ R, ScopedReg tps θ r) ∧ (∀ r ∈ R, τ.containsRegion tps r = true) ∧
      (A.isImplicit = true → ∀ r ∈ R, r ∈ A.regions))
    (hfreshEdges : ∀ A ∈ Ω.abs, ∀ id ∈ A.waitsOn ++ A.edgeOutIds, ¬ Ω.FreshAbsId id)
    (hnbd : ∀ c ∈ LLBCSharp.nestedInnerRegionsDagOf
        ((sig.regions.map regMap ++ implicitRegsGen tps).flatMap (mapRegionDedup tps θ))
        ((sig.params.map (fun (_, τ) => mapRegionsGTy regMap (substGTyGen tyInst τ))).map (substGTySym θ))
        (substGTySym θ (mapRegionsGTy regMap (substGTyGen tyInst sig.retTy))),
      noNestBeforeDirDagList c
        ((sig.params.map (fun (_, τ) => mapRegionsGTy regMap (substGTyGen tyInst τ))).map (substGTySym θ)) = true)
    (b : Bool) :
    let regions_c := (sig.regions.map regMap ++ implicitRegsGen tps).flatMap (mapRegionDedup tps θ)
    let paramTys_c := (sig.params.map (fun (_, τ) => mapRegionsGTy regMap (substGTyGen tyInst τ))).map (substGTySym θ)
    let retTy_c := substGTySym θ (mapRegionsGTy regMap (substGTyGen tyInst sig.retTy))
    let baseAbs_c := substGAbsListFanout false (fun _ => 0) tps θ newAbs
    let newAbs_c := baseAbs_c.map (fun A =>
      if b && !A.regions.contains LLBCSharp.staticRegion then { A with noPureShr := true } else A)
    let argVals_c := argVals.map (substGValWith false (fun _ => 0) θ)
    let retVal_c := substGValWith false (fun _ => 0) θ retVal
    (if LLBCSharp.nestedInnerRegionsDagOf regions_c paramTys_c retTy_c = [] then
      LLBCSharp.InstSig (substGStateFanout tps θ Ω) regions_c paramTys_c argVals_c retTy_c newAbs_c retVal_c
     else
      LLBCSharp.InstSigDag (substGStateFanout tps θ Ω) regions_c paramTys_c argVals_c retTy_c [] newAbs_c retVal_c) ∧
    substGStateFanout tps θ Ω' = (substGStateFanout tps θ Ω).pushAbsList baseAbs_c ∧
    (∀ A ∈ newAbs_c,
      A.noPureShr = (if A.isStatic then false else (b || !(sig.pureShrOk && !sig.emitBack))) ∧
      A.childOutTys = []) := by
  cases hsig
  next paramTys retTy absIds pipeIds mainImpIds A_in_vals A_in_projs P_in A_out P_out M_out staticId
      hparamTys hretTy hnodupRegs hlenAbs hlenPipe hlenImp hnodupAbs hfreshAbs htyped
      hin hout hshrValid hdisjOut _ hprojPart hopaqueRet hself hws2 hord hnewAbs hΩ'
      hstaticId hnoStaticReg hnoImpStatic hparamShape hretShape =>
    rw [← hparamTys] at hp_nt hp_sh hp_deep hp_exp hp_regs hp_tv hnbd ⊢
    rw [← hretTy] at hr_sh hr_exp hr_regs hr_tv htvar_er hnbd ⊢
    subst hΩ' hnewAbs
    exact gInstSig_substFanout_inner hval himp himp_none himp_uniq htp_uniq htp_nodup
      htvar_ns htvar_deep hreg_disj hnodupRegs her huniq hlenAbs hlenPipe hlenImp hnodupAbs
      hfreshAbs hstaticId hnoStaticReg.2 hnoImpStatic hparamShape hretShape
      htyped hin hout hshrValid hdisjOut hprojPart hopaqueRet hself hws2 hord
      hp_nt hp_sh hp_deep hp_exp hp_regs hp_tv hr_sh hr_exp hr_regs hr_tv htvar_er
      habs_sc hfreshEdges hnbd (!(sig.pureShrOk && !sig.emitBack)) b

open SubstGInstSigFanout in
/-- Lower generic call judgment `GInstSig` with arbitrary region fan-out directly to flat
    `LLBCSharp.InstSig` (when `nestedInnerRegionsDagOf = []`) or general-DAG `LLBCSharp.InstSigDag`
    (when `nestedInnerRegionsDagOf ≠ []`), commuting with `substGStateFanout` push and preserving
    `A.noPureShr = (if A.isStatic then false else !(sig.pureShrOk && !sig.emitBack))` and `A.childOutTys = []`. -/
theorem gInstSig_substFanout {tps : List TyParamDecl} {fnRegs : List LLBC.RegionVar}
    {θ : TySubst} (hval : ValidTySubstMulti tps fnRegs θ)
    (himp : ∀ tp ∈ tps, tp.noBorrows = false → ∃ r_tp, tp.implicitRegion = some r_tp)
    (himp_none : ∀ tp ∈ tps, tp.noBorrows = true → tp.implicitRegion = none)
    (himp_uniq : ∀ tp ∈ tps, ∀ tp' ∈ tps, tp'.id ≠ tp.id →
      tp.implicitRegion.isSome → tp'.implicitRegion ≠ tp.implicitRegion)
    (htp_uniq : ∀ tp₁ ∈ tps, ∀ tp₂ ∈ tps, tp₁.id = tp₂.id → tp₁.implicitRegion = tp₂.implicitRegion)
    (htp_nodup : (tps.map TyParamDecl.id).Nodup)
    (htvar_ns : ∀ tp ∈ tps, (LLBCSharp.toSymbolicTy (θ tp.id)).noNestedMutInSumDag = true)
    (htvar_deep : ∀ tp ∈ tps, (LLBCSharp.toSymbolicTy (θ tp.id)).noAdtShrRegion = true)
    {sig : GFunSig} {tyInst : TyVar → GTy} {regMap : LLBC.RegionVar → LLBC.RegionVar}
    {Ω : GState} {argVals : List GVal} {retVal : GVal} {newAbs : List GRegionAbs} {Ω' : GState}
    (hsig : GInstSig tps sig tyInst regMap Ω argVals retVal newAbs Ω')
    (her : ErasedAbsEmptyVals tps θ Ω)
    (huniq : ∀ aid, Ω.UniqueAbsAt aid)
    (hreg_disj : ∀ r ∈ sig.regions.map regMap, ExplicitRegScoped tps θ r)
    (hp_nt : ∀ τ ∈ sig.params.map (fun (_, τ) => mapRegionsGTy regMap (substGTyGen tyInst τ)),
      τ.noRawPtrRegionsOf tps = true)
    (hp_sh : ∀ τ ∈ sig.params.map (fun (_, τ) => mapRegionsGTy regMap (substGTyGen tyInst τ)),
      τ.nestedMutShapeOkGen tps = true)
    (hp_deep : ∀ τ ∈ sig.params.map (fun (_, τ) => mapRegionsGTy regMap (substGTyGen tyInst τ)),
      noDeepAdtShrGenAt 0 τ = true)
    (hp_exp : ∀ τ ∈ sig.params.map (fun (_, τ) => mapRegionsGTy regMap (substGTyGen tyInst τ)),
      ∀ ρ ∈ τ.allExplicitRegions, ExplicitRegScoped tps θ ρ)
    (hp_regs : ∀ τ ∈ sig.params.map (fun (_, τ) => mapRegionsGTy regMap (substGTyGen tyInst τ)),
      ∀ r, τ.containsRegion tps r = true →
        r = LLBCSharp.staticRegion ∨ r ∈ sig.regions.map regMap ++ implicitRegsGen tps)
    (hp_tv : ∀ τ ∈ sig.params.map (fun (_, τ) => mapRegionsGTy regMap (substGTyGen tyInst τ)),
      tvarSymProjOk tps θ τ = true)
    (hr_sh : (mapRegionsGTy regMap (substGTyGen tyInst sig.retTy)).nestedMutShapeOkGen tps = true)
    (hr_exp : ∀ ρ ∈ (mapRegionsGTy regMap (substGTyGen tyInst sig.retTy)).allExplicitRegions,
      ExplicitRegScoped tps θ ρ)
    (hr_regs : ∀ r, (mapRegionsGTy regMap (substGTyGen tyInst sig.retTy)).containsRegion tps r = true →
      r = LLBCSharp.staticRegion ∨ r ∈ sig.regions.map regMap ++ implicitRegsGen tps)
    (hr_tv : tvarSymProjOk tps θ (mapRegionsGTy regMap (substGTyGen tyInst sig.retTy)) = true)
    (htvar_er : ∀ tp ∈ tps, tp.noBorrows = false → ∀ r_tp ∈ tp.implicitRegion,
      ((mapRegionsGTy regMap (substGTyGen tyInst sig.retTy)).nestedMutInnerDataTysGen tps r_tp).isEmpty = false →
      ∀ c ∈ (substGTySym θ (.tvar tp.id)).allRegions,
        LLBCSharp.giveBackDataTy? [c] (substGTySym θ (.tvar tp.id)) =
          some (LLBCSharp.eraseTyData (substGTySym θ (.tvar tp.id))))
    (habs_sc : ∀ A ∈ Ω.abs, ∀ σ τ R, GAbsProj.projLoans σ τ R ∈ A.projs →
      τ.nestedMutShapeOkGen tps = true ∧
      (∀ ρ ∈ τ.allExplicitRegions, ExplicitRegScoped tps θ ρ) ∧
      (∀ r, τ.containsRegion tps r = true → ScopedReg tps θ r) ∧
      (∀ r ∈ R, ScopedReg tps θ r) ∧ (∀ r ∈ R, τ.containsRegion tps r = true) ∧
      (A.isImplicit = true → ∀ r ∈ R, r ∈ A.regions))
    (hfreshEdges : ∀ A ∈ Ω.abs, ∀ id ∈ A.waitsOn ++ A.edgeOutIds, ¬ Ω.FreshAbsId id)
    (hnbd : ∀ c ∈ LLBCSharp.nestedInnerRegionsDagOf
        ((sig.regions.map regMap ++ implicitRegsGen tps).flatMap (mapRegionDedup tps θ))
        ((sig.params.map (fun (_, τ) => mapRegionsGTy regMap (substGTyGen tyInst τ))).map (substGTySym θ))
        (substGTySym θ (mapRegionsGTy regMap (substGTyGen tyInst sig.retTy))),
      noNestBeforeDirDagList c
        ((sig.params.map (fun (_, τ) => mapRegionsGTy regMap (substGTyGen tyInst τ))).map (substGTySym θ)) = true) :
    let regions_c := (sig.regions.map regMap ++ implicitRegsGen tps).flatMap (mapRegionDedup tps θ)
    let paramTys_c := (sig.params.map (fun (_, τ) => mapRegionsGTy regMap (substGTyGen tyInst τ))).map (substGTySym θ)
    let retTy_c := substGTySym θ (mapRegionsGTy regMap (substGTyGen tyInst sig.retTy))
    let newAbs_c := substGAbsListFanout false (fun _ => 0) tps θ newAbs
    let argVals_c := argVals.map (substGValWith false (fun _ => 0) θ)
    let retVal_c := substGValWith false (fun _ => 0) θ retVal
    (if LLBCSharp.nestedInnerRegionsDagOf regions_c paramTys_c retTy_c = [] then
      LLBCSharp.InstSig (substGStateFanout tps θ Ω) regions_c paramTys_c argVals_c retTy_c newAbs_c retVal_c
     else
      LLBCSharp.InstSigDag (substGStateFanout tps θ Ω) regions_c paramTys_c argVals_c retTy_c [] newAbs_c retVal_c) ∧
    substGStateFanout tps θ Ω' = (substGStateFanout tps θ Ω).pushAbsList newAbs_c ∧
    (∀ A ∈ newAbs_c,
      A.noPureShr = (if A.isStatic then false else !(sig.pureShrOk && !sig.emitBack)) ∧
      A.childOutTys = []) := by
  have h := gInstSig_substFanout_liftNoPureShr hval himp himp_none himp_uniq htp_uniq htp_nodup
    htvar_ns htvar_deep hsig her huniq hreg_disj hp_nt hp_sh hp_deep hp_exp hp_regs hp_tv
    hr_sh hr_exp hr_regs hr_tv htvar_er habs_sc hfreshEdges hnbd false
  simpa using h

open SubstGInstSigFanout in
/-- Root-namespace alias of `SubstGInstSigFanout.gInstSig_erasedAbsEmptyVals_fanout`. -/
theorem gInstSig_erasedAbsEmptyVals_fanout {tps : List TyParamDecl} {θ : TySubst}
    {sig : GFunSig} {tyInst : TyVar → GTy} {regMap : LLBC.RegionVar → LLBC.RegionVar}
    {Ω : GState} {argVals : List GVal} {retVal : GVal} {newAbs : List GRegionAbs} {Ω' : GState}
    (hsig : GInstSig tps sig tyInst regMap Ω argVals retVal newAbs Ω')
    (her : ErasedAbsEmptyVals tps θ Ω)
    (hp_exp : ∀ τ ∈ sig.params.map (fun (_, τ) => mapRegionsGTy regMap (substGTyGen tyInst τ)),
      ∀ ρ ∈ τ.allExplicitRegions, ExplicitRegScoped tps θ ρ)
    (hr_exp : ∀ ρ ∈ (mapRegionsGTy regMap (substGTyGen tyInst sig.retTy)).allExplicitRegions,
      ExplicitRegScoped tps θ ρ) :
    ErasedAbsEmptyVals tps θ Ω' :=
  SubstGInstSigFanout.gInstSig_erasedAbsEmptyVals_fanout hsig her hp_exp hr_exp

end LeanDev.LLBCSharp.Generic
