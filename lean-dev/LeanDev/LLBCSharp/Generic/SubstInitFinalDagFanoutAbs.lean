import LeanDev.LLBCSharp.Generic.SubstInitFinalDagFanout

namespace LeanDev.LLBCSharp.Generic

open LLBCSharp

namespace SubstInitFinalDagFanout

/-! ### Section 3: `buildGenAbsList` Fan-Out Lowering to `buildDagAbsList` -/

def ExplicitProjsAtRegion (tps : List TyParamDecl) (θ : TySubst)
    (A : LLBC.RegionVar → List GVal × List GAbsProj) : Prop :=
  ∀ ρ p, p ∈ (A ρ).2 → substGAbsProj? tps θ p = substGAbsProjAt? tps θ ρ p

theorem explicitProjsAtRegion_append {tps : List TyParamDecl} {θ : TySubst}
    {A₀ A₁ : LLBC.RegionVar → List GVal × List GAbsProj}
    (h₀ : ExplicitProjsAtRegion tps θ A₀) (h₁ : ExplicitProjsAtRegion tps θ A₁) :
    ExplicitProjsAtRegion tps θ (fun r => ((A₀ r).1 ++ (A₁ r).1, (A₀ r).2 ++ (A₁ r).2)) := by
  intro ρ p hp
  rcases List.mem_append.mp hp with hp₀ | hp₁
  · exact h₀ ρ p hp₀
  · exact h₁ ρ p hp₁

theorem projOutputGen_explicitProjs {gfd : GFunDecl} {θ : TySubst}
    (hval : ValidTySubstMulti gfd.tyParams gfd.regions θ)
    (_hnd_id : (gfd.tyParams.map TyParamDecl.id).Nodup)
    (hnodupRegs : (gfd.regions ++ gfd.implicitRegions.map Prod.snd).Nodup)
    (hnone : ∀ tp ∈ gfd.tyParams, tp.noBorrows = true → tp.implicitRegion = none)
    {Ω : GState} {τ : GTy} {v : GVal}
    {A : LLBC.RegionVar → List GVal × List GAbsProj} {P M : LLBC.RegionVar → List GAbsProj}
    (h : ProjOutputGen gfd.tyParams Ω τ v A P M)
    (htvar : tvarIn gfd.tyParams τ = true)
    (hexp : explicitRegsIn gfd.regions τ = true)
    (hadt : adtTyArgsNoBorrows gfd.tyParams τ = true) :
    ExplicitProjsAtRegion gfd.tyParams θ A := by
  induction h with
  | symbolic _ _ | shared _ _ _ | mutPlain _ _ _ | mutNestedTvar _ _ _ _ _ _ | symProjTvar _ _ _ _ =>
    intro _ _ hp; cases hp
  | pair _ _ _ ih₀ ih₁ =>
    simp only [tvarIn, Bool.and_eq_true] at htvar
    simp only [explicitRegsIn, Bool.and_eq_true] at hexp
    simp only [adtTyArgsNoBorrows, Bool.and_eq_true] at hadt
    exact explicitProjsAtRegion_append
      (ih₀ htvar.1 hexp.1 hadt.1) (ih₁ htvar.2 hexp.2 hadt.2)
  | @symProjAdt s σ hbor hregs _ =>
    have htv_args : tvarInList gfd.tyParams s.typeArgs = true := by
      cases s; simp only [tvarIn] at htvar; exact htvar
    have hexp_rs : ∀ r ∈ s.regionArgs, r ∈ gfd.regions := by
      cases s
      simp only [explicitRegsIn, Bool.and_eq_true, List.all_eq_true, List.contains_iff_mem] at hexp
      exact hexp.1
    have hadt_args : adtTyArgsNoBorrowsList gfd.tyParams s.typeArgs = true := by
      cases s; simp only [adtTyArgsNoBorrows] at hadt; exact hadt
    have hargs_nb : (substGTyList θ s.typeArgs).hasBorrows = false :=
      adtTyArgsNoBorrowsList_hasBorrows hval s.typeArgs hadt_args
    let s' := substGAdtSpec θ s
    have hs'_rs : s'.regionArgs = s.regionArgs := by cases s; rfl
    have hs'_args : s'.typeArgs = substGTyList θ s.typeArgs := by cases s; rfl
    intro ρ p hp
    dsimp only at hp
    split at hp
    · next hc =>
      simp only [List.mem_singleton] at hp; subst hp
      have hm := List.contains_iff_mem.mp hc
      have hmap := mapRegion_explicit hnodupRegs hnone θ (hexp_rs ρ hm)
      have harg_cr : (substGTyList θ s.typeArgs).containsRegion ρ = false := by
        cases hc2 : (substGTyList θ s.typeArgs).containsRegion ρ
        · rfl
        · exfalso
          have hm2 := mem_allRegionsList_iff_containsRegion.mpr hc2
          rw [allRegionsList_eq_nil_of_hasBorrows_false _ hargs_nb] at hm2
          cases hm2
      have hcr : (substGTySym θ (.adt s)).containsRegion ρ = true := by
        change (LLBCSharp.Ty.adt s').containsRegion ρ = true
        simp [LLBCSharp.Ty.containsRegion, LLBC.AdtSpec.containsRegion_eq, hs'_rs, hs'_args, harg_cr, hm]
      simp [substGAbsProj?, substGAbsProjAt?, hmap, hcr]
    · cases hp

theorem projOutputGenList_explicitProjs {gfd : GFunDecl} {θ : TySubst}
    (hval : ValidTySubstMulti gfd.tyParams gfd.regions θ)
    (hnd_id : (gfd.tyParams.map TyParamDecl.id).Nodup)
    (hnodupRegs : (gfd.regions ++ gfd.implicitRegions.map Prod.snd).Nodup)
    (hnone : ∀ tp ∈ gfd.tyParams, tp.noBorrows = true → tp.implicitRegion = none)
    {Ω : GState} {τs : List GTy} {vs : List GVal}
    {A : LLBC.RegionVar → List GVal × List GAbsProj} {P M : LLBC.RegionVar → List GAbsProj}
    (h : ProjOutputGenList gfd.tyParams Ω τs vs A P M)
    (htvar : ∀ τ ∈ τs, tvarIn gfd.tyParams τ = true)
    (hexp : ∀ τ ∈ τs, explicitRegsIn gfd.regions τ = true)
    (hadt : ∀ τ ∈ τs, adtTyArgsNoBorrows gfd.tyParams τ = true) :
    ExplicitProjsAtRegion gfd.tyParams θ A := by
  induction h with
  | nil => intro _ _ hp; cases hp
  | cons hh _ _ ih =>
    exact explicitProjsAtRegion_append
      (projOutputGen_explicitProjs hval hnd_id hnodupRegs hnone hh
        (htvar _ List.mem_cons_self) (hexp _ List.mem_cons_self) (hadt _ List.mem_cons_self))
      (ih (fun τ hτ => htvar τ (List.mem_cons_of_mem _ hτ))
          (fun τ hτ => hexp τ (List.mem_cons_of_mem _ hτ))
          (fun τ hτ => hadt τ (List.mem_cons_of_mem _ hτ)))

theorem initExternGen_explicitProjs {gfd : GFunDecl} {θ : TySubst}
    (hval : ValidTySubstMulti gfd.tyParams gfd.regions θ)
    (_hnd_id : (gfd.tyParams.map TyParamDecl.id).Nodup)
    (hnodupRegs : (gfd.regions ++ gfd.implicitRegions.map Prod.snd).Nodup)
    (hnone : ∀ tp ∈ gfd.tyParams, tp.noBorrows = true → tp.implicitRegion = none)
    {Ω : GState} {τ : GTy}
    {A : LLBC.RegionVar → List GVal × List GAbsProj} {P M : LLBC.RegionVar → List GAbsProj}
    (h : InitExternGen gfd.tyParams Ω τ A P M)
    (htvar : tvarIn gfd.tyParams τ = true)
    (hexp : explicitRegsIn gfd.regions τ = true)
    (hadt : adtTyArgsNoBorrows gfd.tyParams τ = true) :
    ExplicitProjsAtRegion gfd.tyParams θ A := by
  induction h with
  | symbolic _ | shared _ _ | mutPlain _ _ | mutNestedTvar _ _ _ _ _ _ | symProjTvar _ _ _ _ =>
    intro _ _ hp; cases hp
  | pair _ _ _ _ ih₀ ih₁ =>
    simp only [tvarIn, Bool.and_eq_true] at htvar
    simp only [explicitRegsIn, Bool.and_eq_true] at hexp
    simp only [adtTyArgsNoBorrows, Bool.and_eq_true] at hadt
    exact explicitProjsAtRegion_append
      (ih₀ htvar.1 hexp.1 hadt.1) (ih₁ htvar.2 hexp.2 hadt.2)
  | @symProjAdt s σ hbor hregs _ =>
    have htv_args : tvarInList gfd.tyParams s.typeArgs = true := by
      cases s; simp only [tvarIn] at htvar; exact htvar
    have hexp_rs : ∀ r ∈ s.regionArgs, r ∈ gfd.regions := by
      cases s
      simp only [explicitRegsIn, Bool.and_eq_true, List.all_eq_true, List.contains_iff_mem] at hexp
      exact hexp.1
    have hadt_args : adtTyArgsNoBorrowsList gfd.tyParams s.typeArgs = true := by
      cases s; simp only [adtTyArgsNoBorrows] at hadt; exact hadt
    have hargs_nb : (substGTyList θ s.typeArgs).hasBorrows = false :=
      adtTyArgsNoBorrowsList_hasBorrows hval s.typeArgs hadt_args
    let s' := substGAdtSpec θ s
    have hs'_rs : s'.regionArgs = s.regionArgs := by cases s; rfl
    have hs'_args : s'.typeArgs = substGTyList θ s.typeArgs := by cases s; rfl
    intro ρ p hp
    dsimp only at hp
    split at hp
    · next hc =>
      simp only [List.mem_singleton] at hp; subst hp
      have hm := List.contains_iff_mem.mp hc
      have hmap := mapRegion_explicit hnodupRegs hnone θ (hexp_rs ρ hm)
      have harg_cr : (substGTyList θ s.typeArgs).containsRegion ρ = false := by
        cases hc2 : (substGTyList θ s.typeArgs).containsRegion ρ
        · rfl
        · exfalso
          have hm2 := mem_allRegionsList_iff_containsRegion.mpr hc2
          rw [allRegionsList_eq_nil_of_hasBorrows_false _ hargs_nb] at hm2
          cases hm2
      have hcr : (substGTySym θ (.adt s)).containsRegion ρ = true := by
        change (LLBCSharp.Ty.adt s').containsRegion ρ = true
        simp [LLBCSharp.Ty.containsRegion, LLBC.AdtSpec.containsRegion_eq, hs'_rs, hs'_args, harg_cr, hm]
      simp [substGAbsProj?, substGAbsProjAt?, hmap, hcr]
    · cases hp

theorem initExternGenList_explicitProjs {gfd : GFunDecl} {θ : TySubst}
    (hval : ValidTySubstMulti gfd.tyParams gfd.regions θ)
    (hnd_id : (gfd.tyParams.map TyParamDecl.id).Nodup)
    (hnodupRegs : (gfd.regions ++ gfd.implicitRegions.map Prod.snd).Nodup)
    (hnone : ∀ tp ∈ gfd.tyParams, tp.noBorrows = true → tp.implicitRegion = none)
    {Ω : GState} {τs : List GTy}
    {A : LLBC.RegionVar → List GVal × List GAbsProj} {P M : LLBC.RegionVar → List GAbsProj}
    (h : InitExternGenList gfd.tyParams Ω τs A P M)
    (htvar : ∀ τ ∈ τs, tvarIn gfd.tyParams τ = true)
    (hexp : ∀ τ ∈ τs, explicitRegsIn gfd.regions τ = true)
    (hadt : ∀ τ ∈ τs, adtTyArgsNoBorrows gfd.tyParams τ = true) :
    ExplicitProjsAtRegion gfd.tyParams θ A := by
  induction h with
  | nil => intro _ _ hp; cases hp
  | cons hh _ _ _ ih =>
    exact explicitProjsAtRegion_append
      (initExternGen_explicitProjs hval hnd_id hnodupRegs hnone hh
        (htvar _ List.mem_cons_self) (hexp _ List.mem_cons_self) (hadt _ List.mem_cons_self))
      (ih (fun τ hτ => htvar τ (List.mem_cons_of_mem _ hτ))
          (fun τ hτ => hexp τ (List.mem_cons_of_mem _ hτ))
          (fun τ hτ => hadt τ (List.mem_cons_of_mem _ hτ)))

mutual
private theorem gtyList_containsRegion_false_of_hasBorrowsOf_false
    (tps : List TyParamDecl) (ρ : LLBC.RegionVar)
    (hnone : ∀ tp ∈ tps, tp.noBorrows = true → tp.implicitRegion = none) :
    ∀ (args : GTyList), args.hasBorrowsOf tps = false → args.containsRegion tps ρ = false
  | .nil, _ => rfl
  | .cons τ τs, h => by
    simp only [GTyList.hasBorrowsOf, Bool.or_eq_false_iff] at h
    simp [GTyList.containsRegion,
      gty_containsRegion_false_of_hasBorrowsOf_false tps ρ hnone τ h.1,
      gtyList_containsRegion_false_of_hasBorrowsOf_false tps ρ hnone τs h.2]

private theorem gadtSpec_containsRegion_false_of_hasBorrowsOf_false
    (tps : List TyParamDecl) (ρ : LLBC.RegionVar)
    (hnone : ∀ tp ∈ tps, tp.noBorrows = true → tp.implicitRegion = none) :
    ∀ (s : GAdtSpec), s.hasBorrowsOf tps = false → s.containsRegion tps ρ = false
  | .mk _ args _ _ _ _ _ _ rs _, h => by
    simp only [GAdtSpec.hasBorrowsOf, Bool.or_eq_false_iff, Bool.not_eq_false'] at h
    have hrs : rs = [] := List.isEmpty_iff.mp h.1
    simp [GAdtSpec.containsRegion, hrs,
      gtyList_containsRegion_false_of_hasBorrowsOf_false tps ρ hnone args h.2]

private theorem gty_containsRegion_false_of_hasBorrowsOf_false
    (tps : List TyParamDecl) (ρ : LLBC.RegionVar)
    (hnone : ∀ tp ∈ tps, tp.noBorrows = true → tp.implicitRegion = none) :
    ∀ (τ : GTy), τ.hasBorrowsOf tps = false → τ.containsRegion tps ρ = false
  | .bool, _ | .int, _ | .unit, _ | .rawPtr _, _ => rfl
  | .ref _ _, h | .refMut _ _, h => by simp [GTy.hasBorrowsOf] at h
  | .unsafeCell τ, h => gty_containsRegion_false_of_hasBorrowsOf_false tps ρ hnone τ h
  | .pair τ₀ τ₁, h | .sum τ₀ τ₁, h => by
    simp only [GTy.hasBorrowsOf, Bool.or_eq_false_iff] at h
    simp [GTy.containsRegion,
      gty_containsRegion_false_of_hasBorrowsOf_false tps ρ hnone τ₀ h.1,
      gty_containsRegion_false_of_hasBorrowsOf_false tps ρ hnone τ₁ h.2]
  | .adt s, h => gadtSpec_containsRegion_false_of_hasBorrowsOf_false tps ρ hnone s h
  | .tvar α, h => by
    dsimp only [GTy.hasBorrowsOf, GTy.containsRegion] at h ⊢
    cases hf : tps.find? (·.id == α) with
    | none => rfl
    | some tp =>
      rw [hf] at h
      cases hnb : tp.noBorrows
      · simp [hnb] at h
      · simp [hnone tp (List.mem_of_find?_eq_some hf) hnb]
end

private theorem collectOuterOfImplicit_nil_of_hasBorrowsOf_false
    {tps : List TyParamDecl} {r_tp : LLBC.RegionVar} :
    ∀ {τ : GTy}, τ.hasBorrowsOf tps = false → τ.collectOuterOfImplicit r_tp tps = [] := by
  intro τ h
  induction τ with
  | bool | int | unit | rawPtr _ | adt _ | tvar _ => rfl
  | pair a b iha ihb | sum a b iha ihb =>
    simp only [GTy.hasBorrowsOf, Bool.or_eq_false_iff] at h
    simp [GTy.collectOuterOfImplicit, iha h.1, ihb h.2]
  | ref _ _ | refMut _ _ => simp [GTy.hasBorrowsOf] at h
  | unsafeCell a iha => exact iha h

private theorem collectOuterOfImplicit_subset_regions {regions : List LLBC.RegionVar}
    {tps : List TyParamDecl} {r_tp : LLBC.RegionVar}
    (hnone : ∀ tp ∈ tps, tp.noBorrows = true → tp.implicitRegion = none) :
    ∀ {τ : GTy}, explicitRegsIn regions τ = true → gtyDagShapeOk tps τ = true →
      ∀ r ∈ τ.collectOuterOfImplicit r_tp tps, r ∈ regions := by
  intro τ hexp hshape r hr
  induction τ with
  | bool | int | unit | rawPtr _ | tvar _ | adt _ => cases hr
  | ref _ τ _ | unsafeCell τ _ =>
    simp only [gtyDagShapeOk, Bool.not_eq_true'] at hshape
    dsimp only [GTy.collectOuterOfImplicit] at hr
    rw [collectOuterOfImplicit_nil_of_hasBorrowsOf_false hshape] at hr
    cases hr
  | pair τ₀ τ₁ ih₀ ih₁ =>
    simp only [explicitRegsIn, Bool.and_eq_true] at hexp
    simp only [gtyDagShapeOk, Bool.and_eq_true] at hshape
    dsimp only [GTy.collectOuterOfImplicit] at hr
    rw [List.mem_eraseDups, List.mem_append] at hr
    rcases hr with h₀ | h₁
    · exact ih₀ hexp.1 hshape.1 h₀
    · exact ih₁ hexp.2 hshape.2 h₁
  | sum τ₀ τ₁ _ _ =>
    simp only [gtyDagShapeOk, Bool.and_eq_true, Bool.not_eq_true'] at hshape
    dsimp only [GTy.collectOuterOfImplicit] at hr
    rw [collectOuterOfImplicit_nil_of_hasBorrowsOf_false hshape.1,
      collectOuterOfImplicit_nil_of_hasBorrowsOf_false hshape.2] at hr
    cases hr
  | refMut ρ τ_in ih =>
    simp only [explicitRegsIn, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq,
      List.contains_iff_mem] at hexp
    simp only [gtyDagShapeOk, Bool.and_eq_true, Bool.or_eq_true, bne_iff_ne,
      Bool.not_eq_true'] at hshape
    dsimp only [GTy.collectOuterOfImplicit] at hr
    split at hr
    · next hcond =>
      simp only [Bool.and_eq_true] at hcond
      rw [List.mem_eraseDups, List.mem_cons] at hr
      rcases hr with rfl | hrest
      · rcases hexp.1 with rfl | hmem
        · rcases hshape.1 with hne | hnb
          · exact False.elim (hne rfl)
          · rw [gty_containsRegion_false_of_hasBorrowsOf_false tps r_tp hnone τ_in hnb] at hcond
            cases hcond.2
        · exact hmem
      · exact ih hexp.2 hshape.2 hrest
    · exact ih hexp.2 hshape.2 hr

theorem outerRegionsOfImplicit_subset_regions {gfd : GFunDecl}
    (hnone : ∀ tp ∈ gfd.tyParams, tp.noBorrows = true → tp.implicitRegion = none)
    (hparamExp : ∀ p ∈ gfd.params, explicitRegsIn gfd.regions p.2 = true)
    (hretExp : explicitRegsIn gfd.regions gfd.retTy = true)
    (hparamDag : ∀ p ∈ gfd.params, gtyDagShapeOk gfd.tyParams p.2 = true)
    (hretDag : gtyDagShapeOk gfd.tyParams gfd.retTy = true)
    {r_tp r : LLBC.RegionVar} (hr : r ∈ gfd.outerRegionsOfImplicit r_tp) :
    r ∈ gfd.regions := by
  dsimp only [GFunDecl.outerRegionsOfImplicit] at hr
  rw [List.mem_eraseDups, List.mem_append] at hr
  rcases hr with hp | hret
  · rw [List.mem_flatMap] at hp
    rcases hp with ⟨p, hp_mem, hp_r⟩
    exact collectOuterOfImplicit_subset_regions hnone (hparamExp p hp_mem) (hparamDag p hp_mem) r hp_r
  · exact collectOuterOfImplicit_subset_regions hnone hretExp hretDag r hret

private theorem lookupDagAbsId?_eq_find? (pairs : List (LLBCSharp.AbsId × LLBC.RegionVar))
    (ρ : LLBC.RegionVar) :
    LLBCSharp.lookupDagAbsId? pairs ρ = (pairs.find? (fun p => p.2 == ρ)).map Prod.fst := by
  induction pairs with
  | nil => rfl
  | cons p ps ih =>
    dsimp only [LLBCSharp.lookupDagAbsId?, List.findSome?, List.find?]
    by_cases hr : (p.2 == ρ) = true
    · simp [hr]
    · have hrf : (p.2 == ρ) = false := Bool.eq_false_iff.mpr hr
      simp only [hrf]
      simpa [LLBCSharp.lookupDagAbsId?] using ih

private theorem map_zipIdx_eq_map {α β : Type} (xs : List α) (k : Nat)
    (f : α × Nat → β) (g : α → β)
    (h : ∀ p ∈ xs.zipIdx k, f p = g p.1) :
    (xs.zipIdx k).map f = xs.map g := by
  induction xs generalizing k with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.zipIdx_cons, List.map_cons]
    rw [h (x, k) List.mem_cons_self, ih (k + 1) (fun p hp => h p (List.mem_cons_of_mem _ hp))]

private theorem interleavePairs_map {α β : Type} (xs : List α) (f g : α → β) :
    interleavePairs (xs.map f) (xs.map g) = xs.flatMap (fun x => [f x, g x]) := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [interleavePairs, ih]

private theorem find?_zip_unique_fst {α β : Type} [BEq β] [LawfulBEq β]
    {ids : List α} {rs : List β} (hlen : ids.length = rs.length)
    (hnd : rs.Nodup) {i : Nat} (hi : i < rs.length) :
    ((ids.zip rs).find? (fun p => p.2 == rs[i])).map Prod.fst = some (ids[i]'(hlen ▸ hi)) := by
  induction ids generalizing rs i with
  | nil => cases rs <;> simp at hlen hi
  | cons id ids ih =>
    cases rs with
    | nil => simp at hlen
    | cons r rs =>
      simp only [List.length_cons, Nat.succ.injEq] at hlen
      rw [List.nodup_cons] at hnd
      cases i with
      | zero => simp
      | succ j =>
        have hj : j < rs.length := Nat.lt_of_succ_lt_succ hi
        have hne : (r == rs[j]) = false := beq_false_of_ne (fun h => hnd.1 (h ▸ List.getElem_mem hj))
        simp only [List.zip_cons_cons, List.find?_cons, List.getElem_cons_succ, hne]
        exact ih hlen hnd.2 hj

private theorem eraseDups_isEmpty_eq_abs (xs : List LLBC.RegionVar) :
    xs.eraseDups.isEmpty = xs.isEmpty := by
  cases h1 : xs.eraseDups with
  | nil =>
    cases h2 : xs with
    | nil => rfl
    | cons x _ =>
      have hx : x ∈ xs.eraseDups := List.mem_eraseDups.mpr (by rw [h2]; exact List.mem_cons_self)
      rw [h1] at hx; cases hx
  | cons x _ =>
    cases h2 : xs with
    | nil =>
      have hx : x ∈ xs.eraseDups := by rw [h1]; exact List.mem_cons_self
      have hx' : x ∈ xs := List.mem_eraseDups.mp hx
      rw [h2] at hx'; cases hx'
    | cons _ _ => rfl

private theorem eraseDups_eq_nil_abs {xs : List LLBC.RegionVar}
    (h : xs.eraseDups = []) : xs = [] :=
  List.isEmpty_iff.mp ((eraseDups_isEmpty_eq_abs xs).symm.trans (by rw [h]; rfl))

private theorem nodup_flatMap_regions {gfd : GFunDecl} {θ : TySubst}
    (hval : ValidTySubstMulti gfd.tyParams gfd.regions θ)
    (_hnd_id : (gfd.tyParams.map TyParamDecl.id).Nodup)
    {ps : List (TyParamDecl × LLBC.RegionVar)}
    (hps : ∀ p ∈ ps, p.1 ∈ gfd.tyParams)
    (hnd_ps : (ps.map (fun p => p.1.id)).Nodup)
    (f : TyParamDecl × LLBC.RegionVar → List LLBC.RegionVar)
    (hf : ∀ p, f p = [] ∨ f p = (LLBCSharp.toSymbolicTy (θ p.1.id)).allRegions.eraseDups) :
    (ps.flatMap f).Nodup := by
  induction ps with
  | nil => simp
  | cons p ps ih =>
    simp only [List.map_cons, List.nodup_cons] at hnd_ps
    simp only [List.flatMap_cons, List.nodup_append]
    refine ⟨?_, ih (fun q hq => hps q (List.mem_cons_of_mem _ hq)) hnd_ps.2, ?_⟩
    · rcases hf p with h0 | h1
      · rw [h0]; simp
      · rw [h1]; exact nodup_eraseDups _
    · intro c hc1 d hc2 heq
      subst heq
      rw [List.mem_flatMap] at hc2
      rcases hc2 with ⟨q, hq_mem, hq_c⟩
      have hc1' : c ∈ (LLBCSharp.toSymbolicTy (θ p.1.id)).allRegions := by
        rcases hf p with h0 | h1
        · rw [h0] at hc1; cases hc1
        · exact List.mem_eraseDups.mp (h1 ▸ hc1)
      have hq_c' : c ∈ (LLBCSharp.toSymbolicTy (θ q.1.id)).allRegions := by
        rcases hf q with h0 | h1
        · rw [h0] at hq_c; cases hq_c
        · exact List.mem_eraseDups.mp (h1 ▸ hq_c)
      have hne : p.1.id ≠ q.1.id := fun he =>
        hnd_ps.1 (he ▸ List.mem_map_of_mem (f := fun x : TyParamDecl × LLBC.RegionVar => x.1.id) hq_mem)
      exact (hval p.1 (hps p List.mem_cons_self)).2.2.2.2.2.2.2.2.2.2.1
        q.1 (hps q (List.mem_cons_of_mem _ hq_mem)) hne.symm c hc1' hq_c'

private theorem nodup_implicitRegions_tyParam_ids {gfd : GFunDecl}
    (hnd_id : (gfd.tyParams.map TyParamDecl.id).Nodup) :
    (gfd.implicitRegions.map (fun p => p.1.id)).Nodup := by
  have hsub : ∀ tps : List TyParamDecl, (tps.map TyParamDecl.id).Nodup →
      ((tps.filterMap fun tp => if tp.noBorrows then none else tp.implicitRegion.map (tp, ·)).map
        (fun p => p.1.id)).Nodup := by
    intro tps hnd
    induction tps with
    | nil => simp
    | cons tp tps ih =>
      simp only [List.map_cons, List.nodup_cons] at hnd
      dsimp only [List.filterMap_cons]
      cases hnb : tp.noBorrows <;> cases hreg : tp.implicitRegion
      all_goals
        try exact ih hnd.2
      simp only [Option.map_some, List.map_cons, Bool.false_eq_true, ↓reduceIte]
      rw [List.nodup_cons]
      refine ⟨fun hm => hnd.1 ?_, ih hnd.2⟩
      rw [List.mem_map] at hm
      rcases hm with ⟨⟨tp', r'⟩, hmem, heq⟩
      rw [List.mem_filterMap] at hmem
      rcases hmem with ⟨z, hz, hz_eq⟩
      cases hz_nb : z.noBorrows <;> cases hz_reg : z.implicitRegion <;> simp [hz_nb, hz_reg] at hz_eq
      rcases hz_eq with ⟨rfl, rfl⟩
      exact heq ▸ List.mem_map_of_mem hz
  exact hsub gfd.tyParams hnd_id

theorem fd_regions_nodup {gfd : GFunDecl} {θ : TySubst}
    (hval : ValidTySubstMulti gfd.tyParams gfd.regions θ)
    (hnd_id : (gfd.tyParams.map TyParamDecl.id).Nodup)
    (hnodupRegs : (gfd.regions ++ gfd.implicitRegions.map Prod.snd).Nodup)
    (himp_complete : ∀ tp ∈ gfd.tyParams, tp.noBorrows = false → tp.implicitRegion.isSome = true) :
    (substGFunDecl θ gfd).toSymbolicFunDecl.regions.Nodup := by
  dsimp only [substGFunDecl, LLBCSharp.SafeFunDecl.toSymbolicFunDecl, LLBCSharp.toSymbolicFunDecl]
  rw [instRegions_eq_append_flat_multi hval hnd_id himp_complete]
  rw [List.nodup_append]
  refine ⟨(List.nodup_append.mp hnodupRegs).1, ?_, ?_⟩
  · exact nodup_flatMap_regions hval hnd_id (fun p hp => (mem_implicitRegions_iff.mp hp).1)
      (nodup_implicitRegions_tyParam_ids hnd_id)
      (fun (tp, _) => (LLBCSharp.toSymbolicTy (θ tp.id)).allRegions.eraseDups) (fun _ => Or.inr rfl)
  · intro r hr1 r2 hr2 heq
    subst heq
    rw [List.mem_flatMap] at hr2
    rcases hr2 with ⟨⟨tp, r_tp⟩, hp, hrc⟩
    exact (hval tp (mem_implicitRegions_iff.mp hp).1).2.2.2.2.2.2.2.2.2.1 r
      (List.mem_eraseDups.mp hrc) hr1

theorem fanoutDagAbsIds_length (gfd : GFunDecl) (θ : TySubst)
    (hval : ValidTySubstMulti gfd.tyParams gfd.regions θ)
    (hnd_id : (gfd.tyParams.map TyParamDecl.id).Nodup)
    (_hnodupRegs : (gfd.regions ++ gfd.implicitRegions.map Prod.snd).Nodup)
    (himp_complete : ∀ tp ∈ gfd.tyParams, tp.noBorrows = false → tp.implicitRegion.isSome = true)
    {absIds mainImpIds : List LLBCSharp.AbsId}
    (hlenAbs : absIds.length = gfd.regions.length)
    (hlenImp : mainImpIds.length = gfd.implicitRegions.length) :
    (fanoutDagAbsIds gfd θ absIds mainImpIds).length =
      (substGFunDecl θ gfd).toSymbolicFunDecl.regions.length := by
  dsimp only [substGFunDecl, LLBCSharp.SafeFunDecl.toSymbolicFunDecl, LLBCSharp.toSymbolicFunDecl]
  rw [instRegions_eq_append_flat_multi hval hnd_id himp_complete]
  dsimp only [fanoutDagAbsIds]
  simp only [List.length_append, List.length_map, hlenAbs]
  congr 1
  have hzip_len : ∀ (ids : List LLBCSharp.AbsId) (ps : List (TyParamDecl × LLBC.RegionVar)),
      ids.length = ps.length →
      ((ids.zip ps).flatMap fun (mid, (tp, _)) =>
        (List.range (LLBCSharp.toSymbolicTy (θ tp.id)).allRegions.eraseDups.length).map
          (fanoutAbsId mid)).length =
      (ps.flatMap fun (tp, _) => (LLBCSharp.toSymbolicTy (θ tp.id)).allRegions.eraseDups).length := by
    intro ids ps hlen
    induction ids generalizing ps with
    | nil => cases ps <;> simp_all
    | cons id ids ih =>
      cases ps with
      | nil => simp at hlen
      | cons p ps =>
        simp only [List.length_cons, Nat.succ.injEq] at hlen
        simp only [List.zip_cons_cons, List.flatMap_cons, List.length_append,
          List.length_map, List.length_range, ih ps hlen]
  exact hzip_len mainImpIds gfd.implicitRegions hlenImp

theorem fanoutDagPipeIds_length (gfd : GFunDecl) (θ : TySubst)
    (hval : ValidTySubstMulti gfd.tyParams gfd.regions θ)
    (hnd_id : (gfd.tyParams.map TyParamDecl.id).Nodup)
    (hnodupRegs : (gfd.regions ++ gfd.implicitRegions.map Prod.snd).Nodup)
    (hnone : ∀ tp ∈ gfd.tyParams, tp.noBorrows = true → tp.implicitRegion = none)
    (himp_complete : ∀ tp ∈ gfd.tyParams, tp.noBorrows = false → tp.implicitRegion.isSome = true)
    (hnoImpStatic : gfd.tyParams.all (fun tp => tp.implicitRegion != some LLBCSharp.staticRegion) = true)
    (hparamTvars : ∀ p ∈ gfd.params, tvarIn gfd.tyParams p.2 = true)
    (hretTvars : tvarIn gfd.tyParams gfd.retTy = true)
    (hparamExp : ∀ p ∈ gfd.params, explicitRegsIn gfd.regions p.2 = true)
    (hretExp : explicitRegsIn gfd.regions gfd.retTy = true)
    (hparamAdt : ∀ p ∈ gfd.params, adtTyArgsNoBorrows gfd.tyParams p.2 = true)
    (hretAdt : adtTyArgsNoBorrows gfd.tyParams gfd.retTy = true)
    (hparamDag : ∀ p ∈ gfd.params, gtyDagShapeOk gfd.tyParams p.2 = true)
    (hretDag : gtyDagShapeOk gfd.tyParams gfd.retTy = true)
    (hexpNoNest : explicitNotNestedInMut gfd = true)
    {pipeIds : List LLBCSharp.AbsId}
    (hlenPipe : pipeIds.length = gfd.implicitRegions.length) :
    (fanoutDagPipeIds gfd θ pipeIds).length =
      (substGFunDecl θ gfd).toSymbolicFunDecl.nestedInnerRegionsDag.length := by
  rw [dagNestedInner_substGFunDecl_eq_multi hval hnd_id hnone himp_complete hnodupRegs hnoImpStatic
    hparamTvars hretTvars hparamExp hretExp hparamAdt hretAdt hparamDag hretDag hexpNoNest]
  dsimp only [fanoutDagPipeIds]
  have hzip_len : ∀ (ids : List LLBCSharp.AbsId) (ps : List (TyParamDecl × LLBC.RegionVar)),
      ids.length = ps.length →
      ((ids.zip ps).flatMap fun (pid, (tp, r_tp)) =>
        if (gfd.outerRegionsOfImplicit r_tp).isEmpty then []
        else (List.range (LLBCSharp.toSymbolicTy (θ tp.id)).allRegions.eraseDups.length).map
          (fanoutAbsId pid)).length =
      (ps.flatMap fun (tp, r_tp) =>
        if (gfd.outerRegionsOfImplicit r_tp).isEmpty then []
        else (LLBCSharp.toSymbolicTy (θ tp.id)).allRegions.eraseDups).length := by
    intro ids ps hlen
    induction ids generalizing ps with
    | nil => cases ps <;> simp_all
    | cons id ids ih =>
      cases ps with
      | nil => simp at hlen
      | cons p ps =>
        rcases p with ⟨tp, r_tp⟩
        simp only [List.length_cons, Nat.succ.injEq] at hlen
        rw [List.zip_cons_cons, List.flatMap_cons, List.length_append,
          List.flatMap_cons, List.length_append, ih ps hlen]
        dsimp only
        split <;> simp
  exact hzip_len pipeIds gfd.implicitRegions hlenPipe

private theorem lookupDagAbsId?_append_of_disj {xs₁ xs₂ : List LLBCSharp.AbsId}
    {rs₁ rs₂ : List LLBC.RegionVar} (h1 : xs₁.length = rs₁.length)
    (hdisj : ∀ r ∈ rs₁, r ∉ rs₂) (r : LLBC.RegionVar) :
    LLBCSharp.lookupDagAbsId? ((xs₁ ++ xs₂).zip (rs₁ ++ rs₂)) r =
      if r ∈ rs₁ then LLBCSharp.lookupDagAbsId? (xs₁.zip rs₁) r
      else LLBCSharp.lookupDagAbsId? (xs₂.zip rs₂) r := by
  rw [List.zip_append h1]
  induction xs₁ generalizing rs₁ with
  | nil =>
    cases rs₁ with
    | nil => simp
    | cons _ _ => simp at h1
  | cons x xs ih =>
    cases rs₁ with
    | nil => simp at h1
    | cons r₁ rs₁ =>
      simp only [List.length_cons, Nat.succ.injEq] at h1
      dsimp only [List.zip_cons_cons, List.cons_append, LLBCSharp.lookupDagAbsId?, List.findSome?]
      by_cases hr : (r₁ == r) = true
      · have hreq : r₁ = r := beq_iff_eq.mp hr
        subst hreq
        simp
      · have hrf : (r₁ == r) = false := Bool.eq_false_iff.mpr hr
        have hne : r ≠ r₁ := fun h => hr (beq_iff_eq.mpr h.symm)
        rw [hrf]
        have hih := ih h1 (fun y hy => hdisj y (List.mem_cons_of_mem _ hy))
        dsimp only [LLBCSharp.lookupDagAbsId?] at hih
        simp only [beq_iff_eq] at hih
        simp [hne, hih]

private theorem lookupDagAbsId?_flatMap_fanout {α : Type} (ids : List LLBCSharp.AbsId)
    (ps : List α) (hlen : ids.length = ps.length)
    (regsOf : α → List LLBC.RegionVar)
    (hnd : (ps.flatMap regsOf).Nodup)
    {id : LLBCSharp.AbsId} {p : α} (hmem : (id, p) ∈ ids.zip ps)
    {c : LLBC.RegionVar} {idx : Nat} (hzip : (c, idx) ∈ (regsOf p).zipIdx 0) :
    LLBCSharp.lookupDagAbsId?
      (((ids.zip ps).flatMap fun (x, q) =>
        ((List.range (regsOf q).length).map (fanoutAbsId x))).zip
        (ps.flatMap regsOf)) c =
      some (fanoutAbsId id idx) := by
  have hrange_zip : ∀ (x : LLBCSharp.AbsId) (rs : List LLBC.RegionVar) (k : Nat)
      {c : LLBC.RegionVar} {i : Nat},
      rs.Nodup → (c, i) ∈ rs.zipIdx k →
      LLBCSharp.lookupDagAbsId?
        (((List.range rs.length).map (fun j => fanoutAbsId x (k + j))).zip rs) c =
        some (fanoutAbsId x i) := by
    intro x rs k c i hnd_r hmem_r
    induction rs generalizing k with
    | nil => cases hmem_r
    | cons r rs ih =>
      rw [List.nodup_cons] at hnd_r
      rw [List.zipIdx_cons] at hmem_r
      simp only [List.length_cons, List.range_succ_eq_map, List.map_cons, Nat.add_zero,
        List.map_map, Function.comp_def, List.zip_cons_cons, LLBCSharp.lookupDagAbsId?,
        List.findSome?]
      rcases List.mem_cons.mp hmem_r with heq | hrest
      · rcases heq with ⟨rfl, rfl⟩
        simp
      · have hc_mem : c ∈ rs := by
          have hmem_fst : ∀ (zs : List LLBC.RegionVar) (m : Nat),
              (c, i) ∈ zs.zipIdx m → c ∈ zs := by
            intro zs m hm
            induction zs generalizing m with
            | nil => cases hm
            | cons z zs ihz =>
              rw [List.zipIdx_cons, List.mem_cons] at hm
              rcases hm with ⟨rfl, _⟩ | hm'
              · exact List.mem_cons_self
              · exact List.mem_cons_of_mem _ (ihz (m + 1) hm')
          exact hmem_fst rs (k + 1) hrest
        have hne : (r == c) = false := beq_false_of_ne (fun h => hnd_r.1 (h ▸ hc_mem))
        rw [hne]
        have hih := ih (k + 1) hnd_r.2 hrest
        dsimp only [LLBCSharp.lookupDagAbsId?] at hih
        simpa [Nat.add_assoc, Nat.add_comm 1] using hih
  induction ids generalizing ps with
  | nil => cases hmem
  | cons x xs ih =>
    cases ps with
    | nil => simp at hlen
    | cons q qs =>
      simp only [List.length_cons, Nat.succ.injEq] at hlen
      simp only [List.zip_cons_cons, List.flatMap_cons]
      simp only [List.flatMap_cons, List.nodup_append] at hnd
      have hlen_head : ((List.range (regsOf q).length).map (fanoutAbsId x)).length =
          (regsOf q).length := by simp
      rw [lookupDagAbsId?_append_of_disj hlen_head (fun r hr1 hr2 => hnd.2.2 r hr1 r hr2 rfl)]
      rcases List.mem_cons.mp hmem with heq | hrest
      · rcases heq with ⟨rfl, rfl⟩
        have hc_in : c ∈ regsOf p := by
          have hmem_fst : ∀ (zs : List LLBC.RegionVar) (m : Nat),
              (c, idx) ∈ zs.zipIdx m → c ∈ zs := by
            intro zs m hm
            induction zs generalizing m with
            | nil => cases hm
            | cons z zs ihz =>
              rw [List.zipIdx_cons, List.mem_cons] at hm
              rcases hm with ⟨rfl, _⟩ | hm'
              · exact List.mem_cons_self
              · exact List.mem_cons_of_mem _ (ihz (m + 1) hm')
          exact hmem_fst (regsOf p) 0 hzip
        simp only [hc_in, ↓reduceIte]
        simpa using hrange_zip id (regsOf p) 0 hnd.1 hzip
      · have hnot : c ∉ regsOf q := by
          intro hm
          have hc_in_rest : c ∈ qs.flatMap regsOf := by
            rw [List.mem_flatMap]
            have hp_qs : p ∈ qs := (List.of_mem_zip hrest).2
            have hc_p : c ∈ regsOf p := by
              have hmem_fst : ∀ (zs : List LLBC.RegionVar) (m : Nat),
                  (c, idx) ∈ zs.zipIdx m → c ∈ zs := by
                intro zs m hm'
                induction zs generalizing m with
                | nil => cases hm'
                | cons z zs ihz =>
                  rw [List.zipIdx_cons, List.mem_cons] at hm'
                  rcases hm' with ⟨rfl, _⟩ | hm''
                  · exact List.mem_cons_self
                  · exact List.mem_cons_of_mem _ (ihz (m + 1) hm'')
              exact hmem_fst (regsOf p) 0 hzip
            exact ⟨p, hp_qs, hc_p⟩
          exact hnd.2.2 c hm c hc_in_rest rfl
        simp only [hnot, ↓reduceIte]
        exact ih qs hlen hnd.2.1 hrest

private theorem find?_mkFanoutMeta_of_mem {tps : List TyParamDecl} {θ : TySubst}
    {As : List GRegionAbs} (hnd : (As.map GRegionAbs.absId).Nodup)
    {A : GRegionAbs} (hA : A ∈ As) (hner : A.isErased tps θ = false) :
    (mkFanoutMeta tps θ As).find? (fun e => e.1 == A.absId) =
      some (A.absId, A.isFannedOut, A.regions, A.fanoutCount tps θ) := by
  induction As with
  | nil => cases hA
  | cons B Bs ih =>
    simp only [List.map_cons, List.nodup_cons] at hnd
    dsimp only [mkFanoutMeta, List.filterMap_cons]
    rcases List.mem_cons.mp hA with rfl | hBs
    · simp [hner]
    · have hne : B.absId ≠ A.absId := fun h => hnd.1 (h ▸ List.mem_map_of_mem hBs)
      cases hBer : B.isErased tps θ
      · simp only [Bool.false_eq_true, ↓reduceIte, List.find?_cons, beq_false_of_ne hne]; exact ih hnd.2 hBs
      · simp only [↓reduceIte]; exact ih hnd.2 hBs

private theorem find?_mkFanoutMeta_none {tps : List TyParamDecl} {θ : TySubst}
    {As : List GRegionAbs} {tid : LLBCSharp.AbsId}
    (h : ∀ A ∈ As, A.absId = tid → A.isErased tps θ = true) :
    (mkFanoutMeta tps θ As).find? (fun e => e.1 == tid) = none := by
  induction As with
  | nil => rfl
  | cons B Bs ih =>
    dsimp only [mkFanoutMeta, List.filterMap_cons]
    have hrest := ih (fun A hA => h A (List.mem_cons_of_mem _ hA))
    by_cases heq : B.absId = tid
    · have hBer := h B List.mem_cons_self heq
      simp only [hBer, ↓reduceIte]; exact hrest
    · cases hBer : B.isErased tps θ
      · simp only [Bool.false_eq_true, ↓reduceIte, List.find?_cons, beq_false_of_ne heq]; exact hrest
      · simp only [↓reduceIte]; exact hrest

private theorem substGAbsListFanoutAux_append_not_fanned (tps : List TyParamDecl) (θ : TySubst)
    (metaList : List FanoutMeta) {xs ys : List GRegionAbs}
    (hx : ∀ A ∈ xs, A.isFannedOut = false) :
    substGAbsListFanoutAux false (fun _ => 0) tps θ metaList (xs ++ ys) =
      (xs.flatMap (substGRegionAbsFanout? false (fun _ => 0) tps θ metaList)) ++
      substGAbsListFanoutAux false (fun _ => 0) tps θ metaList ys := by
  induction xs with
  | nil => rfl
  | cons A xs ih =>
    have hA : A.isFannedOut = false := hx A List.mem_cons_self
    have ih' := ih (fun B hB => hx B (List.mem_cons_of_mem _ hB))
    cases htail : xs ++ ys with
    | nil =>
      have hxs : xs = [] := (List.append_eq_nil_iff.mp htail).1
      have hys : ys = [] := (List.append_eq_nil_iff.mp htail).2
      subst hxs; subst hys
      simp [substGAbsListFanoutAux]
    | cons B rest =>
      dsimp only [List.cons_append, List.flatMap_cons]
      have hpair : isFanoutPipeMainPair A B = false := by
        simp [isFanoutPipeMainPair, hA]
      have heq : A :: (xs ++ ys) = A :: B :: rest := congrArg (A :: ·) htail
      rw [heq]
      dsimp only [substGAbsListFanoutAux]
      rw [hpair]
      simp only [Bool.false_eq_true, ↓reduceIte]
      rw [← htail, ih', ← List.append_assoc]
      rfl

private theorem buildGenAbsList_absIds_nodup (gfd : GFunDecl)
    (absIds pipeIds mainImpIds : List LLBCSharp.AbsId)
    (A_main : LLBC.RegionVar → List GVal × List GAbsProj)
    (P_pipe M_imp : LLBC.RegionVar → List GAbsProj)
    (impLinks : LLBC.RegionVar → List GInternalLink)
    (hlenAbs : absIds.length = gfd.regions.length)
    (hlenPipe : pipeIds.length = gfd.implicitRegions.length)
    (hlenImp : mainImpIds.length = gfd.implicitRegions.length)
    (hnodupAll : (absIds ++ pipeIds ++ mainImpIds).Nodup)
    (hnodupRegs : (gfd.regions ++ gfd.implicitRegions.map Prod.snd).Nodup) :
    ((buildGenAbsList gfd absIds pipeIds mainImpIds A_main P_pipe M_imp (fun _ => []) impLinks).map
      GRegionAbs.absId).Nodup := by
  have hnd_ab := (List.nodup_append.mp hnodupAll).1
  have hnd_a := (List.nodup_append.mp hnd_ab).1
  have hnd_p := (List.nodup_append.mp hnd_ab).2.1
  have hnd_m := (List.nodup_append.mp hnodupAll).2.1
  have hdisj_ap := (List.nodup_append.mp hnd_ab).2.2
  have hdisj_abm := (List.nodup_append.mp hnodupAll).2.2
  have hnd_imp : (gfd.implicitRegions.map Prod.snd).Nodup := (List.nodup_append.mp hnodupRegs).2.1
  dsimp only [buildGenAbsList]
  rw [List.map_append, List.nodup_append]
  have hexp_ids : (absIds.zip gfd.regions).map Prod.fst = absIds :=
    List.map_fst_zip (by omega)
  have h1 : (((absIds.zip gfd.regions).map (fun (p : LLBCSharp.AbsId × LLBC.RegionVar) =>
      let imps := gfd.implicitRegions.map Prod.snd
      let pipePairs := pipeIds.zip imps
      let outEdges := (imps.filter (fun r_in =>
          (gfd.outerRegionsOfImplicit r_in).contains p.2)).filterMap fun r_in =>
        (pipePairs.find? (fun q => q.2 == r_in)).map Prod.fst
      { absId := p.1, regions := [p.2], vals := (A_main p.2).1, projs := (A_main p.2).2,
        waitsOn := [], edgeOutIds := outEdges, isImplicit := false, isPipe := false : GRegionAbs })).map
      GRegionAbs.absId) = absIds := by
    rw [List.map_map]; exact hexp_ids
  have h2_mem : ∀ (A : GRegionAbs), A ∈ ((gfd.implicitRegions.map Prod.snd).flatMap fun r_tp =>
      let mainPairs := absIds.zip gfd.regions
      let imps := gfd.implicitRegions.map Prod.snd
      let pipePairs := pipeIds.zip imps
      let impMainPairs := mainImpIds.zip imps
      let outers := (gfd.outerRegionsOfImplicit r_tp).filterMap (fun ρ =>
        (mainPairs.find? (fun p => p.2 == ρ)).map Prod.fst)
      let id_main := ((impMainPairs.find? (fun p => p.2 == r_tp)).map Prod.fst).getD 0
      if outers.isEmpty then
        [{ absId := id_main, regions := [r_tp],
           vals := (impLinks r_tp).flatMap GInternalLink.mainVals,
           projs := M_imp r_tp ++ (impLinks r_tp).flatMap (GInternalLink.mainProjs r_tp),
           waitsOn := [], edgeOutIds := [], isImplicit := true, isPipe := false : GRegionAbs }]
      else
        let id_pipe := ((pipePairs.find? (fun p => p.2 == r_tp)).map Prod.fst).getD 0
        [{ absId := id_pipe, regions := [r_tp],
           vals := (impLinks r_tp).flatMap GInternalLink.pipeVals,
           projs := P_pipe r_tp ++ (impLinks r_tp).flatMap (GInternalLink.pipeProjs r_tp),
           waitsOn := outers, edgeOutIds := [id_main], isImplicit := true, isPipe := true : GRegionAbs },
         { absId := id_main, regions := [r_tp],
           vals := (impLinks r_tp).flatMap GInternalLink.mainVals,
           projs := M_imp r_tp ++ (impLinks r_tp).flatMap (GInternalLink.mainProjs r_tp),
           waitsOn := [id_pipe], edgeOutIds := [], isImplicit := true, isPipe := false : GRegionAbs }]) →
      A.absId ∈ pipeIds ++ mainImpIds := by
    intro A hA
    rw [List.mem_flatMap] at hA
    rcases hA with ⟨r_tp, hr_tp, hA_mem⟩
    have hmain_mem : ∀ r ∈ gfd.implicitRegions.map Prod.snd,
        (((mainImpIds.zip (gfd.implicitRegions.map Prod.snd)).find? (fun p => p.2 == r)).map Prod.fst).getD 0 ∈
          mainImpIds := by
      intro r hr
      have hidx : ∃ i, (gfd.implicitRegions.map Prod.snd)[i]? = some r := List.mem_iff_getElem?.mp hr
      rcases hidx with ⟨i, hi⟩
      rcases List.getElem?_eq_some_iff.mp hi with ⟨hi_lt, hget⟩
      have hfind := find?_zip_unique_fst (by simpa using hlenImp) hnd_imp hi_lt
      rw [hget] at hfind; rw [hfind]; exact List.getElem_mem _
    have hpipe_mem : ∀ r ∈ gfd.implicitRegions.map Prod.snd,
        (((pipeIds.zip (gfd.implicitRegions.map Prod.snd)).find? (fun p => p.2 == r)).map Prod.fst).getD 0 ∈
          pipeIds := by
      intro r hr
      have hidx : ∃ i, (gfd.implicitRegions.map Prod.snd)[i]? = some r := List.mem_iff_getElem?.mp hr
      rcases hidx with ⟨i, hi⟩
      rcases List.getElem?_eq_some_iff.mp hi with ⟨hi_lt, hget⟩
      have hfind := find?_zip_unique_fst (by simpa using hlenPipe) hnd_imp hi_lt
      rw [hget] at hfind; rw [hfind]; exact List.getElem_mem _
    dsimp only at hA_mem
    split at hA_mem
    · simp only [List.mem_singleton] at hA_mem; subst hA_mem
      exact List.mem_append_right _ (hmain_mem r_tp hr_tp)
    · rcases List.mem_cons.mp hA_mem with rfl | h2
      · exact List.mem_append_left _ (hpipe_mem r_tp hr_tp)
      · simp only [List.mem_singleton] at h2; subst h2
        exact List.mem_append_right _ (hmain_mem r_tp hr_tp)
  have himp_nd : ∀ (pids mids : List LLBCSharp.AbsId) (rs : List LLBC.RegionVar),
      pids.length = rs.length → mids.length = rs.length →
      (pids ++ mids).Nodup → rs.Nodup →
      (∀ r ∈ rs, r ∈ gfd.implicitRegions.map Prod.snd) →
      ((rs.flatMap fun r_tp =>
        let mainPairs := absIds.zip gfd.regions
        let imps := gfd.implicitRegions.map Prod.snd
        let pipePairs := pipeIds.zip imps
        let impMainPairs := mainImpIds.zip imps
        let outers := (gfd.outerRegionsOfImplicit r_tp).filterMap (fun ρ =>
          (mainPairs.find? (fun p => p.2 == ρ)).map Prod.fst)
        let id_main := ((impMainPairs.find? (fun p => p.2 == r_tp)).map Prod.fst).getD 0
        if outers.isEmpty then
          [{ absId := id_main, regions := [r_tp],
             vals := (impLinks r_tp).flatMap GInternalLink.mainVals,
             projs := M_imp r_tp ++ (impLinks r_tp).flatMap (GInternalLink.mainProjs r_tp),
             waitsOn := [], edgeOutIds := [], isImplicit := true, isPipe := false }]
        else
          let id_pipe := ((pipePairs.find? (fun p => p.2 == r_tp)).map Prod.fst).getD 0
          [{ absId := id_pipe, regions := [r_tp],
             vals := (impLinks r_tp).flatMap GInternalLink.pipeVals,
             projs := P_pipe r_tp ++ (impLinks r_tp).flatMap (GInternalLink.pipeProjs r_tp),
             waitsOn := outers, edgeOutIds := [id_main], isImplicit := true, isPipe := true },
           { absId := id_main, regions := [r_tp],
             vals := (impLinks r_tp).flatMap GInternalLink.mainVals,
             projs := M_imp r_tp ++ (impLinks r_tp).flatMap (GInternalLink.mainProjs r_tp),
             waitsOn := [id_pipe], edgeOutIds := [], isImplicit := true, isPipe := false }]).map
        GRegionAbs.absId).Nodup := by
    intro pids mids rs hp hm hnd_pm hnd_rs hrs
    have hgo : ∀ (rs_sub : List LLBC.RegionVar) (imps_all : List LLBC.RegionVar)
        (pids_all mids_all : List LLBCSharp.AbsId),
        pids_all.length = imps_all.length → mids_all.length = imps_all.length →
        (pids_all ++ mids_all).Nodup → imps_all.Nodup →
        rs_sub.Nodup → (∀ r ∈ rs_sub, r ∈ imps_all) →
        ((rs_sub.flatMap fun r_tp =>
          let mainPairs := absIds.zip gfd.regions
          let pipePairs := pids_all.zip imps_all
          let impMainPairs := mids_all.zip imps_all
          let outers := (gfd.outerRegionsOfImplicit r_tp).filterMap (fun ρ =>
            (mainPairs.find? (fun p => p.2 == ρ)).map Prod.fst)
          let id_main := ((impMainPairs.find? (fun p => p.2 == r_tp)).map Prod.fst).getD 0
          if outers.isEmpty then
            [{ absId := id_main, regions := [r_tp],
               vals := (impLinks r_tp).flatMap GInternalLink.mainVals,
               projs := M_imp r_tp ++ (impLinks r_tp).flatMap (GInternalLink.mainProjs r_tp),
               waitsOn := [], edgeOutIds := [], isImplicit := true, isPipe := false }]
          else
            let id_pipe := ((pipePairs.find? (fun p => p.2 == r_tp)).map Prod.fst).getD 0
            [{ absId := id_pipe, regions := [r_tp],
               vals := (impLinks r_tp).flatMap GInternalLink.pipeVals,
               projs := P_pipe r_tp ++ (impLinks r_tp).flatMap (GInternalLink.pipeProjs r_tp),
               waitsOn := outers, edgeOutIds := [id_main], isImplicit := true, isPipe := true },
             { absId := id_main, regions := [r_tp],
               vals := (impLinks r_tp).flatMap GInternalLink.mainVals,
               projs := M_imp r_tp ++ (impLinks r_tp).flatMap (GInternalLink.mainProjs r_tp),
               waitsOn := [id_pipe], edgeOutIds := [], isImplicit := true, isPipe := false }]).map
          GRegionAbs.absId).Nodup := by
      intro rs_sub imps_all pids_all mids_all hp_a hm_a hnd_pm_a hnd_i_a hnd_sub hsub_mem
      have hfind_mem : ∀ {xs' : List LLBCSharp.AbsId} {ys' : List LLBC.RegionVar}
          (hxy' : xs'.length = ys'.length) {r' : LLBC.RegionVar},
          r' ∈ ys' → (((xs'.zip ys').find? (fun p => p.2 == r')).map Prod.fst).getD 0 ∈ xs' := by
        intro xs' ys' hxy' r' hr'
        induction xs' generalizing ys' with
        | nil => cases ys' <;> simp_all
        | cons a as iha =>
          cases ys' with
          | nil => simp at hxy'
          | cons b bs =>
            simp only [List.length_cons, Nat.succ.injEq] at hxy'
            simp only [List.zip_cons_cons, List.find?_cons]
            by_cases hb : b == r'
            · simp [hb]
            · rcases List.mem_cons.mp hr' with rfl | hbs
              · simp at hb
              · simp [hb, iha hxy' hbs]
      have hget : ∀ {xs : List LLBCSharp.AbsId} {ys : List LLBC.RegionVar}
          (hxy : xs.length = ys.length) (hy : ys.Nodup) {r₁ r₂ : LLBC.RegionVar},
          r₁ ∈ ys → r₂ ∈ ys →
          (((xs.zip ys).find? (fun p => p.2 == r₁)).map Prod.fst).getD 0 =
            (((xs.zip ys).find? (fun p => p.2 == r₂)).map Prod.fst).getD 0 →
          xs.Nodup → r₁ = r₂ := by
        intro xs ys hxy hy r₁ r₂ hr₁ hr₂ heq hxs
        induction xs generalizing ys with
        | nil => cases ys <;> simp_all
        | cons x xs ih =>
          cases ys with
          | nil => simp at hxy
          | cons y ys =>
            simp only [List.length_cons, Nat.succ.injEq] at hxy
            rw [List.nodup_cons] at hy hxs
            simp only [List.zip_cons_cons, List.find?_cons] at heq
            rcases List.mem_cons.mp hr₁ with hr1eq | hr₁' <;> rcases List.mem_cons.mp hr₂ with hr2eq | hr₂'
            · rw [hr1eq, hr2eq]
            · rw [hr1eq] at heq
              have hne : (y == r₂) = false := beq_false_of_ne (fun h => hy.1 (h ▸ hr₂'))
              rw [beq_self_eq_true, hne] at heq
              simp only [Option.map_some, Option.getD_some] at heq
              exact False.elim (hxs.1 (heq ▸ hfind_mem hxy hr₂'))
            · rw [hr2eq] at heq
              have hne : (y == r₁) = false := beq_false_of_ne (fun h => hy.1 (h ▸ hr₁'))
              rw [hne, beq_self_eq_true] at heq
              simp only [Option.map_some, Option.getD_some] at heq
              exact False.elim (hxs.1 (heq.symm ▸ hfind_mem hxy hr₁'))
            · have hne1 : (y == r₁) = false := beq_false_of_ne (fun h => hy.1 (h ▸ hr₁'))
              have hne2 : (y == r₂) = false := beq_false_of_ne (fun h => hy.1 (h ▸ hr₂'))
              rw [hne1, hne2] at heq; dsimp only at heq
              exact ih hxy hy.2 hr₁' hr₂' heq hxs.2
      induction rs_sub with
      | nil => simp
      | cons r rs ih =>
        rw [List.nodup_cons] at hnd_sub
        have hr_in := hsub_mem r List.mem_cons_self
        have hrest_in : ∀ y ∈ rs, y ∈ imps_all := fun y hy => hsub_mem y (List.mem_cons_of_mem _ hy)
        have hih := ih hnd_sub.2 hrest_in
        rw [List.flatMap_cons, List.map_append, List.nodup_append]
        refine ⟨?_, hih, ?_⟩
        · dsimp only
          split
          · simp
          · have hnd_p_a := (List.nodup_append.mp hnd_pm_a).1
            have hnd_m_a := (List.nodup_append.mp hnd_pm_a).2.1
            have hdj_pm_a := (List.nodup_append.mp hnd_pm_a).2.2
            have hp_in := hfind_mem hp_a hr_in
            have hm_in := hfind_mem hm_a hr_in
            simp only [List.map_cons, List.map_nil, List.nodup_cons, List.mem_singleton,
              List.nodup_nil, and_true, List.not_mem_nil, not_false_eq_true]
            exact fun h => hdj_pm_a _ hp_in _ hm_in h
        · intro x hx1 _ hx2 heq_x
          rw [List.mem_map] at hx2
          rcases hx2 with ⟨B, hB, rfl⟩
          rw [List.mem_flatMap] at hB
          rcases hB with ⟨r', hr', hB_mem⟩
          have hr'_neq : r ≠ r' := fun h => hnd_sub.1 (h ▸ hr')
          have hnd_p_a := (List.nodup_append.mp hnd_pm_a).1
          have hnd_m_a := (List.nodup_append.mp hnd_pm_a).2.1
          have hdj_pm_a := (List.nodup_append.mp hnd_pm_a).2.2
          have hp1 := hfind_mem hp_a hr_in
          have hm1 := hfind_mem hm_a hr_in
          have hp2 := hfind_mem hp_a (hrest_in r' hr')
          have hm2 := hfind_mem hm_a (hrest_in r' hr')
          have hx1' : x = (((pids_all.zip imps_all).find? (fun p => p.2 == r)).map Prod.fst).getD 0 ∨
              x = (((mids_all.zip imps_all).find? (fun p => p.2 == r)).map Prod.fst).getD 0 := by
            dsimp only at hx1
            split at hx1
            · rw [List.map_cons, List.map_nil, List.mem_singleton] at hx1
              exact Or.inr hx1
            · rw [List.map_cons, List.map_cons, List.map_nil, List.mem_cons, List.mem_singleton] at hx1
              exact hx1
          have hx2' : B.absId = (((pids_all.zip imps_all).find? (fun p => p.2 == r')).map Prod.fst).getD 0 ∨
              B.absId = (((mids_all.zip imps_all).find? (fun p => p.2 == r')).map Prod.fst).getD 0 := by
            dsimp only at hB_mem
            split at hB_mem
            · rw [List.mem_singleton] at hB_mem
              exact Or.inr (congrArg GRegionAbs.absId hB_mem)
            · rw [List.mem_cons, List.mem_singleton] at hB_mem
              rcases hB_mem with rfl | rfl
              · exact Or.inl rfl
              · exact Or.inr rfl
          rcases hx1' with rfl | rfl <;> rcases hx2' with h | h
          · exact hr'_neq (hget hp_a hnd_i_a hr_in (hrest_in r' hr') (heq_x.trans h) hnd_p_a)
          · exact hdj_pm_a _ hp1 _ hm2 (heq_x.trans h)
          · exact hdj_pm_a _ hp2 _ hm1 (heq_x.trans h).symm
          · exact hr'_neq (hget hm_a hnd_i_a hr_in (hrest_in r' hr') (heq_x.trans h) hnd_m_a)
    exact hgo rs (gfd.implicitRegions.map Prod.snd) pipeIds mainImpIds
      (by simpa using hlenPipe) (by simpa using hlenImp)
      (List.nodup_append.mpr ⟨hnd_p, hnd_m, fun a ha b hb =>
        hdisj_abm a (List.mem_append_right _ ha) b hb⟩)
      hnd_imp hnd_rs hrs
  refine ⟨by rw [h1]; exact hnd_a, himp_nd pipeIds mainImpIds (gfd.implicitRegions.map Prod.snd)
    (by simpa using hlenPipe) (by simpa using hlenImp)
    (List.nodup_append.mpr ⟨hnd_p, hnd_m, fun a ha b hb =>
      hdisj_abm a (List.mem_append_right _ ha) b hb⟩)
    hnd_imp (fun _ hr => hr), ?_⟩
  intro id1 hid1 id2 hid2
  rw [h1] at hid1
  rw [List.mem_map] at hid2
  rcases hid2 with ⟨A, hA, rfl⟩
  have hmem_pm := h2_mem A hA
  rcases List.mem_append.mp hmem_pm with hp | hm
  · exact hdisj_ap id1 hid1 A.absId hp
  · exact hdisj_abm id1 (List.mem_append_left _ hid1) A.absId hm

private theorem flatMap_congr_mem {α β : Type} {xs : List α} {f g : α → List β}
    (h : ∀ x ∈ xs, f x = g x) : xs.flatMap f = xs.flatMap g := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.flatMap_cons]
    rw [h x List.mem_cons_self, ih (fun y hy => h y (List.mem_cons_of_mem _ hy))]

private theorem filterMap_congr_mem {α β : Type} {xs : List α} {f g : α → Option β}
    (h : ∀ x ∈ xs, f x = g x) : xs.filterMap f = xs.filterMap g := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.filterMap_cons]
    rw [h x List.mem_cons_self, ih (fun y hy => h y (List.mem_cons_of_mem _ hy))]

private theorem buildDagAbsList_split_regions
    (regions rs₁ rs₂ nestedInner : List LLBC.RegionVar)
    (hsplit : regions = rs₁ ++ rs₂)
    (absIds pipeIds : List LLBCSharp.AbsId)
    (outerOfInner : LLBC.RegionVar → List LLBC.RegionVar)
    (outlives : List (LLBC.RegionVar × LLBC.RegionVar))
    (houtl_ch : ∀ r, LLBCSharp.outlivesChildrenFor regions nestedInner outerOfInner outlives r = [])
    (hno_nest : ∀ ρ ∈ rs₁, nestedInner.contains ρ = false)
    (pipeVals : LLBC.RegionVar → List LLBCSharp.Val)
    (pipeProjs : LLBC.RegionVar → List LLBCSharp.AbsProj)
    (mainVals : LLBC.RegionVar → List LLBCSharp.Val)
    (mainProjs : LLBC.RegionVar → List LLBCSharp.AbsProj)
    (b : Bool) :
    let mainPairs := absIds.zip regions
    let pipePairs := pipeIds.zip nestedInner
    LLBCSharp.buildDagAbsList regions nestedInner absIds pipeIds outerOfInner outlives
      pipeVals pipeProjs mainVals mainProjs (fun _ => []) (fun _ _ => []) (fun _ _ => []) b =
    (rs₁.flatMap fun ρ =>
      let id_main := (LLBCSharp.lookupDagAbsId? mainPairs ρ).getD 0
      let nestEdgesOut := (nestedInner.filter (fun r_in =>
        (outerOfInner r_in).contains ρ)).filterMap fun r_in =>
        (LLBCSharp.lookupDagAbsId? pipePairs r_in).map fun id_pipe => (id_pipe, [])
      [{ absId := id_main, regions := [ρ], vals := mainVals ρ, projs := mainProjs ρ,
         waitsOn := [], edgeOutTys := nestEdgesOut, noPureShr := b }]) ++
    (rs₂.flatMap fun ρ =>
      let id_main := (LLBCSharp.lookupDagAbsId? mainPairs ρ).getD 0
      let nestEdgesOut := (nestedInner.filter (fun r_in =>
        (outerOfInner r_in).contains ρ)).filterMap fun r_in =>
        (LLBCSharp.lookupDagAbsId? pipePairs r_in).map fun id_pipe => (id_pipe, [])
      if nestedInner.contains ρ then
        let id_pipe := (LLBCSharp.lookupDagAbsId? pipePairs ρ).getD 0
        let pipeWaits := ((outerOfInner ρ).filter (fun ρ' =>
          regions.contains ρ')).filterMap (LLBCSharp.lookupDagAbsId? mainPairs)
        [{ absId := id_pipe, regions := [ρ], vals := pipeVals ρ, projs := pipeProjs ρ,
           waitsOn := pipeWaits, edgeOutTys := [(id_main, [])], noPureShr := b },
         { absId := id_main, regions := [ρ], vals := mainVals ρ, projs := mainProjs ρ,
           waitsOn := [id_pipe], edgeOutTys := nestEdgesOut, noPureShr := b }]
      else
        [{ absId := id_main, regions := [ρ], vals := mainVals ρ, projs := mainProjs ρ,
           waitsOn := [], edgeOutTys := nestEdgesOut, noPureShr := b }]) := by
  intro mainPairs pipePairs
  have hfilt_nil : ∀ (ρ : LLBC.RegionVar),
      (regions.filter fun r_long =>
        (LLBCSharp.outlivesChildrenFor regions nestedInner outerOfInner outlives r_long).contains ρ) = [] := by
    intro ρ
    induction regions with
    | nil => rfl
    | cons r rs _ => simp [houtl_ch]
  let stepFn : LLBC.RegionVar → List LLBCSharp.RegionAbs := fun ρ =>
    let id_main := (LLBCSharp.lookupDagAbsId? mainPairs ρ).getD 0
    let nestEdgesOut := (nestedInner.filter (fun r_in =>
      (outerOfInner r_in).contains ρ)).filterMap fun r_in =>
      (LLBCSharp.lookupDagAbsId? pipePairs r_in).map fun id_pipe => (id_pipe, [])
    if nestedInner.contains ρ then
      let id_pipe := (LLBCSharp.lookupDagAbsId? pipePairs ρ).getD 0
      let pipeWaits := ((outerOfInner ρ).filter (fun ρ' =>
        regions.contains ρ')).filterMap (LLBCSharp.lookupDagAbsId? mainPairs)
      [{ absId := id_pipe, regions := [ρ], vals := pipeVals ρ, projs := pipeProjs ρ,
         waitsOn := pipeWaits, edgeOutTys := [(id_main, [])], noPureShr := b },
       { absId := id_main, regions := [ρ], vals := mainVals ρ, projs := mainProjs ρ,
         waitsOn := [id_pipe], edgeOutTys := nestEdgesOut, noPureShr := b }]
    else
      [{ absId := id_main, regions := [ρ], vals := mainVals ρ, projs := mainProjs ρ,
         waitsOn := [], edgeOutTys := nestEdgesOut, noPureShr := b }]
  have hrw :
      LLBCSharp.buildDagAbsList regions nestedInner absIds pipeIds outerOfInner outlives
        pipeVals pipeProjs mainVals mainProjs (fun _ => []) (fun _ _ => []) (fun _ _ => []) b =
      regions.flatMap stepFn := by
    dsimp only [LLBCSharp.buildDagAbsList]
    apply flatMap_congr_mem
    intro ρ _
    dsimp only [stepFn, mainPairs, pipePairs]
    simp only [houtl_ch ρ, hfilt_nil ρ, List.filterMap_nil, List.append_nil]
  rw [hrw, congrArg (fun rs => rs.flatMap stepFn) hsplit, List.flatMap_append]
  congr 1
  apply flatMap_congr_mem
  intro ρ hρ
  dsimp only [stepFn, mainPairs, pipePairs]
  simp only [hno_nest ρ hρ, Bool.false_eq_true, ↓reduceIte]

private theorem mem_interleavePairs_or {α : Type} :
    ∀ {xs ys : List α} {z : α}, z ∈ interleavePairs xs ys → z ∈ xs ∨ z ∈ ys
  | [], _, _, h => Or.inr (by simpa [interleavePairs] using h)
  | _ :: _, [], _, h => Or.inl (by simpa [interleavePairs] using h)
  | x :: xs, y :: ys, z, h => by
    dsimp only [interleavePairs] at h
    rcases List.mem_cons.mp h with rfl | h1
    · exact Or.inl List.mem_cons_self
    · rcases List.mem_cons.mp h1 with rfl | h2
      · exact Or.inr List.mem_cons_self
      · rcases mem_interleavePairs_or h2 with hxs | hys
        · exact Or.inl (List.mem_cons_of_mem _ hxs)
        · exact Or.inr (List.mem_cons_of_mem _ hys)

private theorem mem_substGRegionAbsFanout?_not_containsStatic
    (expandRefMut : Bool) (loanOf : LLBCSharp.SymId → LLBC.Loan)
    {tps : List TyParamDecl} {θ : TySubst}
    (hnc : ∀ tp ∈ tps, (LLBCSharp.toSymbolicTy (θ tp.id)).containsRegion LLBCSharp.staticRegion = false)
    (metaList : List (LLBCSharp.AbsId × Bool × List LLBC.RegionVar × Nat))
    {A : GRegionAbs} (hns : A.regions.contains LLBCSharp.staticRegion = false)
    {C : LLBCSharp.RegionAbs}
    (hC : C ∈ substGRegionAbsFanout? expandRefMut loanOf tps θ metaList A) :
    C.regions.contains LLBCSharp.staticRegion = false := by
  have hfr := fanoutRegions_containsStatic_false hnc hns
  dsimp only [substGRegionAbsFanout?] at hC
  split at hC
  · cases hC
  · split at hC
    · obtain ⟨⟨c, idx⟩, hci, rfl⟩ := List.mem_map.mp hC
      have hc_mem : c ∈ A.fanoutRegions tps θ := by
        have haux : ∀ {zs : List LLBC.RegionVar} {m : Nat}, (c, idx) ∈ zs.zipIdx m → c ∈ zs := by
          intro zs m hm
          induction zs generalizing m with
          | nil => cases hm
          | cons z zs ihz =>
            rw [List.zipIdx_cons, List.mem_cons] at hm
            rcases hm with ⟨rfl, _⟩ | hm'
            · exact List.mem_cons_self
            · exact List.mem_cons_of_mem _ (ihz hm')
        exact haux hci
      dsimp only [substGRegionAbsOne]
      rw [Bool.eq_false_iff]
      intro hm
      have hst : LLBCSharp.staticRegion = c := List.mem_singleton.mp (List.contains_iff_mem.mp hm)
      rw [← hst] at hc_mem
      exact Bool.noConfusion ((List.contains_iff_mem.mpr hc_mem).symm.trans hfr)
    · simp only [List.mem_singleton] at hC
      subst hC
      exact hfr

theorem substGAbsListFanout_not_containsStatic
    (expandRefMut : Bool) (loanOf : LLBCSharp.SymId → LLBC.Loan)
    {tps : List TyParamDecl} {θ : TySubst}
    (hnc : ∀ tp ∈ tps, (LLBCSharp.toSymbolicTy (θ tp.id)).containsRegion LLBCSharp.staticRegion = false)
    {As : List GRegionAbs}
    (hns : ∀ A ∈ As, A.regions.contains LLBCSharp.staticRegion = false) :
    ∀ C ∈ substGAbsListFanout expandRefMut loanOf tps θ As,
      C.regions.contains LLBCSharp.staticRegion = false := by
  dsimp only [substGAbsListFanout]
  let metaList := mkFanoutMeta tps θ As
  have haux : ∀ (n : Nat) (Bs : List GRegionAbs), Bs.length ≤ n →
      (∀ A ∈ Bs, A.regions.contains LLBCSharp.staticRegion = false) →
      ∀ C ∈ substGAbsListFanoutAux expandRefMut loanOf tps θ metaList Bs,
        C.regions.contains LLBCSharp.staticRegion = false := by
    intro n
    induction n with
    | zero =>
      intro Bs hlen _ C hC
      cases Bs with
      | nil => cases hC
      | cons _ _ => simp at hlen
    | succ n ih =>
      intro Bs hlen hBs C hC
      cases Bs with
      | nil => cases hC
      | cons A rest =>
        cases rest with
        | nil =>
          dsimp only [substGAbsListFanoutAux] at hC
          exact mem_substGRegionAbsFanout?_not_containsStatic expandRefMut loanOf hnc metaList
            (hBs A List.mem_cons_self) hC
        | cons B tail =>
          dsimp only [substGAbsListFanoutAux] at hC
          split at hC
          · rcases List.mem_append.mp hC with hpair | htail
            · rcases mem_interleavePairs_or hpair with hA | hB
              · exact mem_substGRegionAbsFanout?_not_containsStatic expandRefMut loanOf hnc metaList
                  (hBs A List.mem_cons_self) hA
              · exact mem_substGRegionAbsFanout?_not_containsStatic expandRefMut loanOf hnc metaList
                  (hBs B (List.mem_cons_of_mem _ List.mem_cons_self)) hB
            · exact ih tail (by simp at hlen; omega)
                (fun X hX => hBs X (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hX))) C htail
          · rcases List.mem_append.mp hC with hA | hrest
            · exact mem_substGRegionAbsFanout?_not_containsStatic expandRefMut loanOf hnc metaList
                (hBs A List.mem_cons_self) hA
            · exact ih (B :: tail) (by simp at hlen; omega)
                (fun X hX => hBs X (List.mem_cons_of_mem _ hX)) C hrest
  exact haux As.length As (Nat.le_refl _) hns

theorem buildGenAbsList_not_containsStatic {gfd : GFunDecl}
    (absIds pipeIds mainImpIds : List LLBCSharp.AbsId)
    (A_main : LLBC.RegionVar → List GVal × List GAbsProj)
    (P_pipe M_imp : LLBC.RegionVar → List GAbsProj)
    (P_vals : LLBC.RegionVar → List GVal)
    (impLinks : LLBC.RegionVar → List GInternalLink)
    (hnoStaticReg : gfd.regions.contains LLBCSharp.staticRegion = false)
    (hnoImpStatic : gfd.tyParams.all (fun tp => tp.implicitRegion != some LLBCSharp.staticRegion) = true) :
    ∀ A ∈ buildGenAbsList gfd absIds pipeIds mainImpIds A_main P_pipe M_imp P_vals impLinks,
      A.regions.contains LLBCSharp.staticRegion = false := by
  intro A hA
  dsimp only [buildGenAbsList] at hA
  rcases List.mem_append.mp hA with hexp | himp
  · obtain ⟨⟨aid, ρ⟩, hmem, rfl⟩ := List.mem_map.mp hexp
    have hρ : ρ ∈ gfd.regions := (List.of_mem_zip hmem).2
    rw [Bool.eq_false_iff]
    intro hm
    dsimp only at hm
    have hst : LLBCSharp.staticRegion = ρ := List.mem_singleton.mp (List.contains_iff_mem.mp hm)
    rw [← hst] at hρ
    exact Bool.noConfusion ((List.contains_iff_mem.mpr hρ).symm.trans hnoStaticReg)
  · obtain ⟨r_tp, hr_mem, hB⟩ := List.mem_flatMap.mp himp
    obtain ⟨tp, htp⟩ := List.mem_map.mp hr_mem
    have hp := mem_implicitRegions_iff.mp htp.1
    have hne : r_tp ≠ LLBCSharp.staticRegion := by
      intro heq
      have hall := List.all_eq_true.mp hnoImpStatic tp.1 hp.1
      rw [hp.2.2, htp.2, heq] at hall
      simp at hall
    have hregs : A.regions = [r_tp] := by
      split at hB
      · simp only [List.mem_singleton] at hB; subst hB; rfl
      · rcases List.mem_cons.mp hB with rfl | hB2
        · rfl
        · simp only [List.mem_singleton] at hB2; subst hB2; rfl
    rw [hregs, Bool.eq_false_iff]
    intro hm
    exact hne (List.mem_singleton.mp (List.contains_iff_mem.mp hm)).symm

theorem buildGenAbsList_subst_dag_fanout {gfd : GFunDecl} {θ : TySubst} (b : Bool)
    (absIds pipeIds mainImpIds : List LLBCSharp.AbsId)
    (A_main : LLBC.RegionVar → List GVal × List GAbsProj)
    (P_pipe M_imp : LLBC.RegionVar → List GAbsProj)
    (impLinks : LLBC.RegionVar → List GInternalLink)
    (hlenAbs : absIds.length = gfd.regions.length)
    (hlenPipe : pipeIds.length = gfd.implicitRegions.length)
    (hlenImp : mainImpIds.length = gfd.implicitRegions.length)
    (hnodupAll : (absIds ++ pipeIds ++ mainImpIds).Nodup)
    (hval : ValidTySubstMulti gfd.tyParams gfd.regions θ)
    (hnd_id : (gfd.tyParams.map TyParamDecl.id).Nodup)
    (hnodupRegs : (gfd.regions ++ gfd.implicitRegions.map Prod.snd).Nodup)
    (hnone : ∀ tp ∈ gfd.tyParams, tp.noBorrows = true → tp.implicitRegion = none)
    (himp_complete : ∀ tp ∈ gfd.tyParams, tp.noBorrows = false → tp.implicitRegion.isSome = true)
    (hnoStaticReg : gfd.regions.contains LLBCSharp.staticRegion = false)
    (hnoImpStatic : gfd.tyParams.all (fun tp => tp.implicitRegion != some LLBCSharp.staticRegion) = true)
    (hparamTvars : ∀ p ∈ gfd.params, tvarIn gfd.tyParams p.2 = true)
    (hretTvars : tvarIn gfd.tyParams gfd.retTy = true)
    (hparamExp : ∀ p ∈ gfd.params, explicitRegsIn gfd.regions p.2 = true)
    (hretExp : explicitRegsIn gfd.regions gfd.retTy = true)
    (hparamAdt : ∀ p ∈ gfd.params, adtTyArgsNoBorrows gfd.tyParams p.2 = true)
    (hretAdt : adtTyArgsNoBorrows gfd.tyParams gfd.retTy = true)
    (hparamDag : ∀ p ∈ gfd.params, gtyDagShapeOk gfd.tyParams p.2 = true)
    (hretDag : gtyDagShapeOk gfd.tyParams gfd.retTy = true)
    (hexpNoNest : explicitNotNestedInMut gfd = true)
    (hout : gfd.outlives = [])
    (htpOut : ∀ tp ∈ gfd.tyParams, tp.noBorrows = false → ∀ r_tp, tp.implicitRegion = some r_tp →
      (LLBCSharp.toSymbolicTy (θ tp.id)).hasBorrows = true →
      ∀ rs ∈ tp.outlivesRegions, rs ∈ gfd.outerRegionsOfImplicit r_tp)
    (hA_exp : ExplicitProjsAtRegion gfd.tyParams θ A_main)
    (hA_meta : OnlyAtRegions (LLBCSharp.staticRegion :: gfd.regions) A_main)
    (_hP_meta : ProjAtImplicit gfd.tyParams P_pipe)
    (hM_meta : ProjAtImplicit gfd.tyParams M_imp)
    (houter_links : ∀ r, ((∀ p ∈ gfd.implicitRegions, p.2 ≠ r) ∨ gfd.outerRegionsOfImplicit r = []) →
      impLinks r = [])
    (hbig_noMut : ∀ p ∈ gfd.implicitRegions,
      1 < (LLBCSharp.toSymbolicTy (θ p.1.id)).allRegions.eraseDups.length →
      ∀ l ∈ impLinks p.2, match l with | .mutLoan _ _ => False | .symProj _ _ => True)
    (himp_symProj_cr : ∀ p ∈ gfd.implicitRegions,
      ∀ c ∈ (LLBCSharp.toSymbolicTy (θ p.1.id)).allRegions,
      ∀ l ∈ impLinks p.2, match l with
        | .symProj _ τ => (substGTySym θ τ).containsRegion c = true
        | .mutLoan _ _ => True) :
    let fd := (substGFunDecl θ gfd).toSymbolicFunDecl
    (taintAllNoPureShr b { LLBCSharp.State.empty with
      abs := substGAbsListFanout false (fun _ => 0) gfd.tyParams θ
        (buildGenAbsList gfd absIds pipeIds mainImpIds A_main P_pipe M_imp (fun _ => []) impLinks) }).abs =
    LLBCSharp.buildDagAbsList fd.regions fd.nestedInnerRegionsDag
      (fanoutDagAbsIds gfd θ absIds mainImpIds) (fanoutDagPipeIds gfd θ pipeIds)
      fd.outerRegionsOfInnerDag fd.outlives
      (fun ρ => (lowerPipeLinks gfd.tyParams θ impLinks ρ).flatMap LLBCSharp.InternalLink.pipeVals)
      (fun ρ => lowerFanoutDagPipeMap gfd.tyParams θ P_pipe ρ ++
        (lowerPipeLinks gfd.tyParams θ impLinks ρ).flatMap (LLBCSharp.InternalLink.pipeProjs ρ))
      (fun ρ => (lowerFanoutAbsMap gfd.tyParams θ A_main M_imp ρ).1 ++
        (lowerPipeLinks gfd.tyParams θ impLinks ρ).flatMap LLBCSharp.InternalLink.mainVals)
      (fun ρ => (lowerFanoutAbsMap gfd.tyParams θ A_main M_imp ρ).2 ++
        (lowerPipeLinks gfd.tyParams θ impLinks ρ).flatMap (LLBCSharp.InternalLink.mainProjs ρ))
      (fun _ => []) (fun _ _ => []) (fun _ _ => []) b := by
  intro fd
  have hnd_all_abs : ((buildGenAbsList gfd absIds pipeIds mainImpIds A_main P_pipe M_imp
      (fun _ => []) impLinks).map GRegionAbs.absId).Nodup :=
    buildGenAbsList_absIds_nodup gfd absIds pipeIds mainImpIds A_main P_pipe M_imp impLinks
      hlenAbs hlenPipe hlenImp hnodupAll hnodupRegs
  have hnd_imp : (gfd.implicitRegions.map Prod.snd).Nodup := (List.nodup_append.mp hnodupRegs).2.1
  have hnd_exp : gfd.regions.Nodup := (List.nodup_append.mp hnodupRegs).1
  have hdisj_regs := (List.nodup_append.mp hnodupRegs).2.2
  have hfd_regs : fd.regions = gfd.regions ++
      gfd.implicitRegions.flatMap (fun (tp, _) => (LLBCSharp.toSymbolicTy (θ tp.id)).allRegions.eraseDups) :=
    instRegions_eq_append_flat_multi hval hnd_id himp_complete
  have hfd_nest : fd.nestedInnerRegionsDag = gfd.implicitRegions.flatMap (fun (tp, r_tp) =>
      if (gfd.outerRegionsOfImplicit r_tp).isEmpty then []
      else (LLBCSharp.toSymbolicTy (θ tp.id)).allRegions.eraseDups) :=
    dagNestedInner_substGFunDecl_eq_multi hval hnd_id hnone himp_complete hnodupRegs hnoImpStatic
      hparamTvars hretTvars hparamExp hretExp hparamAdt hretAdt hparamDag hretDag hexpNoNest
  have hfd_outl : ∀ r, LLBCSharp.outlivesChildrenFor fd.regions fd.nestedInnerRegionsDag
      fd.outerRegionsOfInnerDag fd.outlives r = [] :=
    outlivesChildrenFor_substGFunDecl_eq_nil_multi hval hnd_id hnone himp_complete hnodupRegs hnoImpStatic
      hparamTvars hretTvars hparamExp hretExp hparamAdt hretAdt hparamDag hretDag hexpNoNest hout htpOut
  have hfd_regs_nd : fd.regions.Nodup :=
    fd_regions_nodup hval hnd_id hnodupRegs himp_complete
  have hfd_nest_nd : fd.nestedInnerRegionsDag.Nodup := by
    rw [hfd_nest]
    exact nodup_flatMap_regions hval hnd_id (fun p hp => (mem_implicitRegions_iff.mp hp).1)
      (nodup_implicitRegions_tyParam_ids hnd_id)
      (fun (p : TyParamDecl × LLBC.RegionVar) =>
        if (gfd.outerRegionsOfImplicit p.2).isEmpty then []
        else (LLBCSharp.toSymbolicTy (θ p.1.id)).allRegions.eraseDups)
      (fun _ => by split <;> first | exact Or.inl rfl | exact Or.inr rfl)
  have hlen_abs : (fanoutDagAbsIds gfd θ absIds mainImpIds).length = fd.regions.length :=
    fanoutDagAbsIds_length gfd θ hval hnd_id hnodupRegs himp_complete hlenAbs hlenImp
  have hlen_pipe : (fanoutDagPipeIds gfd θ pipeIds).length = fd.nestedInnerRegionsDag.length :=
    fanoutDagPipeIds_length gfd θ hval hnd_id hnodupRegs hnone himp_complete hnoImpStatic
      hparamTvars hretTvars hparamExp hretExp hparamAdt hretAdt hparamDag hretDag hexpNoNest hlenPipe
  -- `unfold buildDagAbsList` splits over `fd.regions = gfd.regions ++ implicit_flat`
  let pipeValsDag : LLBC.RegionVar → List LLBCSharp.Val :=
    fun ρ => (lowerPipeLinks gfd.tyParams θ impLinks ρ).flatMap LLBCSharp.InternalLink.pipeVals
  let pipeProjsDag : LLBC.RegionVar → List LLBCSharp.AbsProj :=
    fun ρ => lowerFanoutDagPipeMap gfd.tyParams θ P_pipe ρ ++
      (lowerPipeLinks gfd.tyParams θ impLinks ρ).flatMap (LLBCSharp.InternalLink.pipeProjs ρ)
  let mainValsDag : LLBC.RegionVar → List LLBCSharp.Val :=
    fun ρ => (lowerFanoutAbsMap gfd.tyParams θ A_main M_imp ρ).1 ++
      (lowerPipeLinks gfd.tyParams θ impLinks ρ).flatMap LLBCSharp.InternalLink.mainVals
  let mainProjsDag : LLBC.RegionVar → List LLBCSharp.AbsProj :=
    fun ρ => (lowerFanoutAbsMap gfd.tyParams θ A_main M_imp ρ).2 ++
      (lowerPipeLinks gfd.tyParams θ impLinks ρ).flatMap (LLBCSharp.InternalLink.mainProjs ρ)
  let mainPairsDag := (fanoutDagAbsIds gfd θ absIds mainImpIds).zip fd.regions
  let pipePairsDag := (fanoutDagPipeIds gfd θ pipeIds).zip fd.nestedInnerRegionsDag
  -- Lookup lemmas for `mainPairsDag` and `pipePairsDag`
  have hmain_disj : ∀ r ∈ gfd.regions,
      r ∉ gfd.implicitRegions.flatMap (fun (tp, _) => (LLBCSharp.toSymbolicTy (θ tp.id)).allRegions.eraseDups) := by
    intro r hr hm
    rw [List.mem_flatMap] at hm
    rcases hm with ⟨⟨tp, r_tp⟩, hp, hrc⟩
    exact (hval tp (mem_implicitRegions_iff.mp hp).1).2.2.2.2.2.2.2.2.2.1 r
      (List.mem_eraseDups.mp hrc) hr
  have hfind_exp_dag : ∀ (aid : LLBCSharp.AbsId) (ρ : LLBC.RegionVar),
      (aid, ρ) ∈ absIds.zip gfd.regions →
      LLBCSharp.lookupDagAbsId? mainPairsDag ρ = some (fanoutAbsId aid 0) := by
    intro aid ρ hmem
    dsimp only [mainPairsDag, fanoutDagAbsIds]
    rw [hfd_regs]
    rw [lookupDagAbsId?_append_of_disj (by simp [hlenAbs]) hmain_disj ρ]
    have hρ_in : ρ ∈ gfd.regions := (List.of_mem_zip hmem).2
    simp only [hρ_in, ↓reduceIte, lookupDagAbsId?_eq_find?]
    have hidx : ∃ i, gfd.regions[i]? = some ρ := List.mem_iff_getElem?.mp hρ_in
    rcases hidx with ⟨i, hi⟩
    rcases List.getElem?_eq_some_iff.mp hi with ⟨hi_lt, hget_r⟩
    have haid_eq : (absIds[i]'(hlenAbs ▸ hi_lt)) = aid := by
      have hm2 : (absIds[i]'(hlenAbs ▸ hi_lt), gfd.regions[i]) ∈ absIds.zip gfd.regions := by
        rw [← List.getElem_zip (i := i)]
        exact List.getElem_mem (by simp [hlenAbs, hi_lt])
      have huniq : ∀ {xs : List LLBCSharp.AbsId} {ys : List LLBC.RegionVar},
          xs.length = ys.length → ys.Nodup →
          ∀ {a₁ a₂ : LLBCSharp.AbsId} {r : LLBC.RegionVar},
          (a₁, r) ∈ xs.zip ys → (a₂, r) ∈ xs.zip ys → a₁ = a₂ := by
        intro xs ys hxy hy a₁ a₂ r ha1 ha2
        induction xs generalizing ys with
        | nil => cases ha1
        | cons x xs ih =>
          cases ys with
          | nil => cases ha1
          | cons y ys =>
            simp only [List.length_cons, Nat.succ.injEq] at hxy
            rw [List.nodup_cons] at hy
            rcases List.mem_cons.mp ha1 with ⟨rfl, rfl⟩ | ha1' <;>
              rcases List.mem_cons.mp ha2 with ⟨h1, _⟩ | ha2'
            · rfl
            · exfalso; exact hy.1 (List.of_mem_zip ha2').2
            · exfalso; exact hy.1 (List.of_mem_zip ha1').2
            · exact ih hxy hy.2 ha1' ha2'
      exact huniq hlenAbs hnd_exp (hget_r ▸ hm2) hmem
    have hnd_e := find?_zip_unique_fst (by simpa using hlenAbs) hnd_exp hi_lt
    rw [hget_r, haid_eq] at hnd_e
    have hmap_find : ∀ (xs : List LLBCSharp.AbsId) (ys : List LLBC.RegionVar)
        (f : LLBCSharp.AbsId → LLBCSharp.AbsId) (r : LLBC.RegionVar),
        (((xs.map f).zip ys).find? (fun p => p.2 == r)).map Prod.fst =
          (((xs.zip ys).find? (fun p => p.2 == r)).map Prod.fst).map f := by
      intro xs ys f r
      induction xs generalizing ys with
      | nil => cases ys <;> rfl
      | cons x xs ih =>
        cases ys with
        | nil => rfl
        | cons y ys =>
          simp only [List.map_cons, List.zip_cons_cons, List.find?_cons]
          cases y == r <;> simp [ih ys]
    rw [hmap_find absIds gfd.regions (fun aid => fanoutAbsId aid 0) ρ, hnd_e]
    rfl
  have hfind_imp_main_dag : ∀ (mid : LLBCSharp.AbsId) (tp : TyParamDecl) (r_tp : LLBC.RegionVar),
      (mid, (tp, r_tp)) ∈ mainImpIds.zip gfd.implicitRegions →
      ∀ {c : LLBC.RegionVar} {idx : Nat},
      (c, idx) ∈ (LLBCSharp.toSymbolicTy (θ tp.id)).allRegions.eraseDups.zipIdx 0 →
      LLBCSharp.lookupDagAbsId? mainPairsDag c = some (fanoutAbsId mid idx) := by
    intro mid tp r_tp hmem c idx hzip
    dsimp only [mainPairsDag, fanoutDagAbsIds]
    rw [hfd_regs, lookupDagAbsId?_append_of_disj (by simp [hlenAbs]) hmain_disj c]
    have hc_not : c ∉ gfd.regions := by
      have hm_fst : ∀ {zs : List LLBC.RegionVar} {m : Nat}, (c, idx) ∈ zs.zipIdx m → c ∈ zs := by
        intro zs m hm
        induction zs generalizing m with
        | nil => cases hm
        | cons z zs ihz =>
          rw [List.zipIdx_cons, List.mem_cons] at hm
          rcases hm with ⟨rfl, _⟩ | hm'
          · exact List.mem_cons_self
          · exact List.mem_cons_of_mem _ (ihz hm')
      exact (hval tp (mem_implicitRegions_iff.mp (List.of_mem_zip hmem).2).1).2.2.2.2.2.2.2.2.2.1
        c (List.mem_eraseDups.mp (hm_fst hzip))
    simp only [hc_not, ↓reduceIte]
    exact lookupDagAbsId?_flatMap_fanout mainImpIds gfd.implicitRegions hlenImp
      (fun (tp', _) => (LLBCSharp.toSymbolicTy (θ tp'.id)).allRegions.eraseDups)
      (nodup_flatMap_regions hval hnd_id (fun p hp => (mem_implicitRegions_iff.mp hp).1)
        (nodup_implicitRegions_tyParam_ids hnd_id)
        (fun (tp', _) => (LLBCSharp.toSymbolicTy (θ tp'.id)).allRegions.eraseDups) (fun _ => Or.inr rfl))
      hmem hzip
  have hfind_imp_pipe_dag : ∀ (pid : LLBCSharp.AbsId) (tp : TyParamDecl) (r_tp : LLBC.RegionVar),
      (pid, (tp, r_tp)) ∈ pipeIds.zip gfd.implicitRegions →
      (gfd.outerRegionsOfImplicit r_tp).isEmpty = false →
      ∀ {c : LLBC.RegionVar} {idx : Nat},
      (c, idx) ∈ (LLBCSharp.toSymbolicTy (θ tp.id)).allRegions.eraseDups.zipIdx 0 →
      LLBCSharp.lookupDagAbsId? pipePairsDag c = some (fanoutAbsId pid idx) := by
    intro pid tp r_tp hmem hne_out c idx hzip
    dsimp only [pipePairsDag, fanoutDagPipeIds]
    rw [hfd_nest]
    have hnd_n : (gfd.implicitRegions.flatMap fun (tp', r') =>
        if (gfd.outerRegionsOfImplicit r').isEmpty then []
        else (LLBCSharp.toSymbolicTy (θ tp'.id)).allRegions.eraseDups).Nodup := hfd_nest ▸ hfd_nest_nd
    have hzip' : (c, idx) ∈ (if (gfd.outerRegionsOfImplicit r_tp).isEmpty then []
        else (LLBCSharp.toSymbolicTy (θ tp.id)).allRegions.eraseDups).zipIdx 0 := by
      simp [hne_out, hzip]
    have hmap_eq :
        ((pipeIds.zip gfd.implicitRegions).flatMap fun (pid, (tp, r_tp)) =>
          if (gfd.outerRegionsOfImplicit r_tp).isEmpty then []
          else (List.range (LLBCSharp.toSymbolicTy (θ tp.id)).allRegions.eraseDups.length).map (fanoutAbsId pid)) =
        ((pipeIds.zip gfd.implicitRegions).flatMap fun (pid, q) =>
          (List.range (if (gfd.outerRegionsOfImplicit q.2).isEmpty then []
            else (LLBCSharp.toSymbolicTy (θ q.1.id)).allRegions.eraseDups).length).map (fanoutAbsId pid)) := by
      congr 1
      funext ⟨pid, ⟨tp, r_tp⟩⟩
      dsimp only
      cases (gfd.outerRegionsOfImplicit r_tp).isEmpty <;> simp
    rw [hmap_eq]
    exact lookupDagAbsId?_flatMap_fanout pipeIds gfd.implicitRegions hlenPipe
      (fun (tp', r') => if (gfd.outerRegionsOfImplicit r').isEmpty then []
        else (LLBCSharp.toSymbolicTy (θ tp'.id)).allRegions.eraseDups)
      hnd_n hmem hzip'
  -- Now compare explicit part and implicit part!
  let A_in := buildGenAbsList gfd absIds pipeIds mainImpIds A_main P_pipe M_imp (fun _ => []) impLinks
  let metaList := mkFanoutMeta gfd.tyParams θ A_in
  let explicitAbs : List GRegionAbs := (absIds.zip gfd.regions).map fun (aid, ρ) =>
    let imps := gfd.implicitRegions.map Prod.snd
    let pipePairs := pipeIds.zip imps
    let outEdges := (imps.filter (fun r_in =>
        (gfd.outerRegionsOfImplicit r_in).contains ρ)).filterMap fun r_in =>
      (pipePairs.find? (fun (p : LLBCSharp.AbsId × LLBC.RegionVar) => p.2 == r_in)).map Prod.fst
    { absId := aid, regions := [ρ], vals := (A_main ρ).1, projs := (A_main ρ).2,
      waitsOn := [], edgeOutIds := outEdges, isImplicit := false, isPipe := false }
  let implicitAbs : List GRegionAbs := (gfd.implicitRegions.map Prod.snd).flatMap fun r_tp =>
    let mainPairs := absIds.zip gfd.regions
    let imps := gfd.implicitRegions.map Prod.snd
    let pipePairs := pipeIds.zip imps
    let impMainPairs := mainImpIds.zip imps
    let outers := (gfd.outerRegionsOfImplicit r_tp).filterMap (fun ρ =>
      (mainPairs.find? (fun p => p.2 == ρ)).map Prod.fst)
    let id_main := ((impMainPairs.find? (fun p => p.2 == r_tp)).map Prod.fst).getD 0
    if outers.isEmpty then
      [{ absId := id_main, regions := [r_tp],
         vals := (impLinks r_tp).flatMap GInternalLink.mainVals,
         projs := M_imp r_tp ++ (impLinks r_tp).flatMap (GInternalLink.mainProjs r_tp),
         waitsOn := [], edgeOutIds := [], isImplicit := true, isPipe := false }]
    else
      let id_pipe := ((pipePairs.find? (fun p => p.2 == r_tp)).map Prod.fst).getD 0
      [{ absId := id_pipe, regions := [r_tp],
         vals := (impLinks r_tp).flatMap GInternalLink.pipeVals,
         projs := P_pipe r_tp ++ (impLinks r_tp).flatMap (GInternalLink.pipeProjs r_tp),
         waitsOn := outers, edgeOutIds := [id_main], isImplicit := true, isPipe := true },
       { absId := id_main, regions := [r_tp],
         vals := (impLinks r_tp).flatMap GInternalLink.mainVals,
         projs := M_imp r_tp ++ (impLinks r_tp).flatMap (GInternalLink.mainProjs r_tp),
         waitsOn := [id_pipe], edgeOutIds := [], isImplicit := true, isPipe := false }]
  have hA_in_split : A_in = explicitAbs ++ implicitAbs := rfl
  have hexp_not_fanned : ∀ A ∈ explicitAbs, A.isFannedOut = false := by
    intro A hA
    rw [List.mem_map] at hA
    rcases hA with ⟨⟨aid, ρ⟩, _, rfl⟩
    simp [GRegionAbs.isFannedOut]
  have hsubst_split : substGAbsListFanout false (fun _ => 0) gfd.tyParams θ A_in =
      (explicitAbs.flatMap (substGRegionAbsFanout? false (fun _ => 0) gfd.tyParams θ metaList)) ++
      substGAbsListFanoutAux false (fun _ => 0) gfd.tyParams θ metaList implicitAbs := by
    dsimp only [substGAbsListFanout]
    rw [hA_in_split]
    exact substGAbsListFanoutAux_append_not_fanned gfd.tyParams θ metaList hexp_not_fanned
  -- Simplify RHS `buildDagAbsList` along `fd.regions = gfd.regions ++ implicit_flat`
  have hrhs_split : LLBCSharp.buildDagAbsList fd.regions fd.nestedInnerRegionsDag
      (fanoutDagAbsIds gfd θ absIds mainImpIds) (fanoutDagPipeIds gfd θ pipeIds)
      fd.outerRegionsOfInnerDag fd.outlives
      pipeValsDag pipeProjsDag mainValsDag mainProjsDag
      (fun _ => []) (fun _ _ => []) (fun _ _ => []) b =
      (gfd.regions.flatMap fun ρ =>
        let id_main := (LLBCSharp.lookupDagAbsId? mainPairsDag ρ).getD 0
        let nestEdgesOut := (fd.nestedInnerRegionsDag.filter (fun r_in =>
          (fd.outerRegionsOfInnerDag r_in).contains ρ)).filterMap fun r_in =>
          (LLBCSharp.lookupDagAbsId? pipePairsDag r_in).map fun id_pipe => (id_pipe, [])
        [{ absId := id_main, regions := [ρ], vals := mainValsDag ρ, projs := mainProjsDag ρ,
           waitsOn := [], edgeOutTys := nestEdgesOut, noPureShr := b }]) ++
      ((gfd.implicitRegions.flatMap (fun (tp, _) =>
        (LLBCSharp.toSymbolicTy (θ tp.id)).allRegions.eraseDups)).flatMap fun ρ =>
        let id_main := (LLBCSharp.lookupDagAbsId? mainPairsDag ρ).getD 0
        let nestEdgesOut := (fd.nestedInnerRegionsDag.filter (fun r_in =>
          (fd.outerRegionsOfInnerDag r_in).contains ρ)).filterMap fun r_in =>
          (LLBCSharp.lookupDagAbsId? pipePairsDag r_in).map fun id_pipe => (id_pipe, [])
        if fd.nestedInnerRegionsDag.contains ρ then
          let id_pipe := (LLBCSharp.lookupDagAbsId? pipePairsDag ρ).getD 0
          let pipeWaits := ((fd.outerRegionsOfInnerDag ρ).filter (fun ρ' =>
            fd.regions.contains ρ')).filterMap (LLBCSharp.lookupDagAbsId? mainPairsDag)
          [{ absId := id_pipe, regions := [ρ], vals := pipeValsDag ρ, projs := pipeProjsDag ρ,
             waitsOn := pipeWaits, edgeOutTys := [(id_main, [])], noPureShr := b },
           { absId := id_main, regions := [ρ], vals := mainValsDag ρ, projs := mainProjsDag ρ,
             waitsOn := [id_pipe], edgeOutTys := nestEdgesOut, noPureShr := b }]
        else
          [{ absId := id_main, regions := [ρ], vals := mainValsDag ρ, projs := mainProjsDag ρ,
             waitsOn := [], edgeOutTys := nestEdgesOut, noPureShr := b }]) := by
    refine buildDagAbsList_split_regions fd.regions gfd.regions
      (gfd.implicitRegions.flatMap (fun (tp, _) => (LLBCSharp.toSymbolicTy (θ tp.id)).allRegions.eraseDups))
      fd.nestedInnerRegionsDag hfd_regs
      (fanoutDagAbsIds gfd θ absIds mainImpIds) (fanoutDagPipeIds gfd θ pipeIds)
      fd.outerRegionsOfInnerDag fd.outlives hfd_outl ?_
      pipeValsDag pipeProjsDag mainValsDag mainProjsDag b
    intro ρ hρ
    rw [Bool.eq_false_iff]
    intro hm
    have hm' := List.contains_iff_mem.mp hm
    rw [hfd_nest, List.mem_flatMap] at hm'
    rcases hm' with ⟨⟨tp, r_tp⟩, hp, hrc⟩
    cases hne : (gfd.outerRegionsOfImplicit r_tp).isEmpty with
    | true => simp [hne] at hrc
    | false =>
      simp [hne] at hrc
      exact (hval tp (mem_implicitRegions_iff.mp hp).1).2.2.2.2.2.2.2.2.2.1 ρ hrc hρ
  -- Explicit-region `substGAbsProjDedup?` helper (universal when `substGAbsProjAt? = substGAbsProj?`)
  have substGAbsProjDedup?_eq_of_at : ∀ (ρ : LLBC.RegionVar) (p : GAbsProj),
      substGAbsProjAt? gfd.tyParams θ ρ p = substGAbsProj? gfd.tyParams θ p →
      substGAbsProjDedup? gfd.tyParams θ p = substGAbsProj? gfd.tyParams θ p := by
    have eraseDups_eq_singleton : ∀ (R : List LLBC.RegionVar) (ρ : LLBC.RegionVar),
        R.flatMap (mapRegion gfd.tyParams θ) = [ρ] →
        (R.flatMap (mapRegionDedup gfd.tyParams θ)).eraseDups = [ρ] := by
      intro R ρ hR
      have hmem : ∀ c, c ∈ (R.flatMap (mapRegionDedup gfd.tyParams θ)).eraseDups ↔ c = ρ := by
        intro c
        rw [List.mem_eraseDups, mem_flatMap_mapRegionDedup_iff, hR, List.mem_singleton]
      have hnd : (R.flatMap (mapRegionDedup gfd.tyParams θ)).eraseDups.Nodup := nodup_eraseDups _
      cases hs : (R.flatMap (mapRegionDedup gfd.tyParams θ)).eraseDups with
      | nil => have hρ := (hmem ρ).mpr rfl; rw [hs] at hρ; cases hρ
      | cons a tl =>
        rw [hs] at hnd
        rw [List.nodup_cons] at hnd
        have ha : a = ρ := (hmem a).mp (by rw [hs]; exact List.mem_cons_self)
        subst ha
        have htl : tl = [] := List.eq_nil_iff_forall_not_mem.mpr (fun b hb =>
          hnd.1 (((hmem b).mp (by rw [hs]; exact List.mem_cons_of_mem _ hb)) ▸ hb))
        subst htl; rfl
    intro ρ p hat
    let projRegs : LLBCSharp.AbsProj → List LLBC.RegionVar := fun
      | .projLoans _ _ rs | .projBorrows _ _ rs
      | .pendingProjLoans _ _ rs | .pendingProjBorrows _ _ rs => rs
    cases p with
    | projLoans σ τ R | projBorrows σ τ R | pendingProjLoans σ τ R | pendingProjBorrows σ τ R =>
      dsimp only [substGAbsProjAt?, substGAbsProj?, substGAbsProjDedup?] at hat ⊢
      by_cases h1 : ((R.flatMap (mapRegion gfd.tyParams θ)).contains ρ &&
          (substGTySym θ τ).containsRegion ρ) = true
      · simp only [h1, ↓reduceIte] at hat
        by_cases h2 : (R.flatMap (mapRegion gfd.tyParams θ)).isEmpty = true
        · simp [h2] at hat
        · simp only [h2, Bool.false_eq_true, ↓reduceIte] at hat
          have hR : R.flatMap (mapRegion gfd.tyParams θ) = [ρ] :=
            (congrArg projRegs (Option.some.inj hat)).symm
          have hed : (R.flatMap (mapRegionDedup gfd.tyParams θ)).eraseDups = [ρ] :=
            eraseDups_eq_singleton R ρ hR
          simp [hR, hed]
      · simp only [h1, Bool.false_eq_true, ↓reduceIte] at hat
        by_cases h2 : (R.flatMap (mapRegion gfd.tyParams θ)).isEmpty = true
        · have hed : ((R.flatMap (mapRegionDedup gfd.tyParams θ)).eraseDups).isEmpty = true := by
            rw [flatMap_mapRegionDedup_eraseDups_isEmpty]; exact h2
          simp [h2, hed]
        · simp [h2] at hat
  -- Now prove explicit equality and implicit equality!
  have htaint_map : (taintAllNoPureShr b { LLBCSharp.State.empty with
      abs := substGAbsListFanout false (fun _ => 0) gfd.tyParams θ A_in }).abs =
      (substGAbsListFanout false (fun _ => 0) gfd.tyParams θ A_in).map
        (fun A => if b then { A with noPureShr := true } else A) := by
    cases b with
    | false => simp [taintAllNoPureShr]
    | true =>
      dsimp only [taintAllNoPureShr]
      apply List.map_congr_left
      intro C hC
      have hns := substGAbsListFanout_not_containsStatic false (fun _ => 0)
        (fun _ htp => hval.not_containsStatic htp)
        (buildGenAbsList_not_containsStatic absIds pipeIds mainImpIds A_main P_pipe M_imp (fun _ => [])
          impLinks hnoStaticReg hnoImpStatic) C hC
      rw [hns]; simp
  rw [htaint_map, hsubst_split, List.map_append, hrhs_split]
  congr 1
  · -- Explicit part!
    have hexp_zip : ∀ (ids : List LLBCSharp.AbsId) (rs : List LLBC.RegionVar),
        ids.length = rs.length → (∀ p ∈ ids.zip rs, p ∈ absIds.zip gfd.regions) →
        ((ids.zip rs).flatMap fun (aid, ρ) =>
          let imps := gfd.implicitRegions.map Prod.snd
          let pipePairs := pipeIds.zip imps
          let outEdges := (imps.filter (fun r_in =>
              (gfd.outerRegionsOfImplicit r_in).contains ρ)).filterMap fun r_in =>
            (pipePairs.find? (fun p => p.2 == r_in)).map Prod.fst
          let A : GRegionAbs :=
            { absId := aid, regions := [ρ], vals := (A_main ρ).1, projs := (A_main ρ).2,
              waitsOn := [], edgeOutIds := outEdges, isImplicit := false, isPipe := false }
          (substGRegionAbsFanout? false (fun _ => 0) gfd.tyParams θ metaList A).map
            (fun C => if b then { C with noPureShr := true } else C)) =
        rs.flatMap fun ρ =>
          let id_main := (LLBCSharp.lookupDagAbsId? mainPairsDag ρ).getD 0
          let nestEdgesOut := (fd.nestedInnerRegionsDag.filter (fun r_in =>
            (fd.outerRegionsOfInnerDag r_in).contains ρ)).filterMap fun r_in =>
            (LLBCSharp.lookupDagAbsId? pipePairsDag r_in).map fun id_pipe => (id_pipe, [])
          [{ absId := id_main, regions := [ρ], vals := mainValsDag ρ, projs := mainProjsDag ρ,
             waitsOn := [], edgeOutTys := nestEdgesOut, noPureShr := b }] := by
      intro ids rs hlen hsub
      induction ids generalizing rs with
      | nil => cases rs <;> simp_all
      | cons aid ids ih =>
        cases rs with
        | nil => simp at hlen
        | cons ρ rs =>
          simp only [List.length_cons, Nat.succ.injEq] at hlen
          have hmem : (aid, ρ) ∈ absIds.zip gfd.regions := hsub (aid, ρ) List.mem_cons_self
          have hρ : ρ ∈ gfd.regions := (List.of_mem_zip hmem).2
          have hih := ih rs hlen (fun p hp => hsub p (List.mem_cons_of_mem _ hp))
          rw [List.zip_cons_cons, List.flatMap_cons, List.flatMap_cons, hih]
          congr 1
          · -- Single explicit `A` vs single `RegionAbs`
            have hlookup_main := hfind_exp_dag aid ρ hmem
            have hunmap_none : unmapRegion gfd.tyParams θ ρ = none := unmapRegion_explicit_none hval hρ
            have hmap_ρ : mapRegion gfd.tyParams θ ρ = [ρ] := mapRegion_explicit hnodupRegs hnone θ hρ
            have hlinks_nil : impLinks ρ = [] := houter_links ρ (Or.inl fun p hp hne =>
              hdisj_regs ρ hρ p.2 (List.mem_map_of_mem hp) hne.symm)
            have hvals : (A_main ρ).1.map (substGVal θ) = mainValsDag ρ := by
              simp [mainValsDag, lowerFanoutAbsMap, lowerPipeLinks, hunmap_none]
            have hprojs : (A_main ρ).2.filterMap (substGAbsProjDedup? gfd.tyParams θ) = mainProjsDag ρ := by
              have hm_nil : (M_imp ρ).filterMap (substGAbsProjAt? gfd.tyParams θ ρ) = [] :=
                unmapRegion_none_imp_proj_filterMap_nil hnodupRegs hnone hM_meta hunmap_none
              simp only [mainProjsDag, lowerFanoutAbsMap, lowerPipeLinks, hunmap_none,
                List.flatMap_nil, List.append_nil, List.filterMap_append, hm_nil]
              exact filterMap_congr_mem (fun p hp =>
                (substGAbsProjDedup?_eq_of_at ρ p (hA_exp ρ p hp).symm).trans (hA_exp ρ p hp))
            -- Edge out equivalence!
            have hedges : (((gfd.implicitRegions.map Prod.snd).filter (fun r_in =>
                (gfd.outerRegionsOfImplicit r_in).contains ρ)).filterMap (fun r_in =>
                  ((pipeIds.zip (gfd.implicitRegions.map Prod.snd)).find? (fun p => p.2 == r_in)).map Prod.fst)).flatMap
                  (mapFanoutTargetIds metaList false [ρ] 0) =
                (fd.nestedInnerRegionsDag.filter (fun r_in =>
                  (fd.outerRegionsOfInnerDag r_in).contains ρ)).filterMap fun r_in =>
                  LLBCSharp.lookupDagAbsId? pipePairsDag r_in := by
              rw [hfd_nest]
              have hgo : ∀ (pids : List LLBCSharp.AbsId) (ps : List (TyParamDecl × LLBC.RegionVar)),
                  pids.length = ps.length →
                  (∀ p ∈ pids.zip ps, p ∈ pipeIds.zip gfd.implicitRegions) →
                  (((ps.map Prod.snd).filter (fun r_in =>
                      (gfd.outerRegionsOfImplicit r_in).contains ρ)).filterMap (fun r_in =>
                        ((pipeIds.zip (gfd.implicitRegions.map Prod.snd)).find? (fun p => p.2 == r_in)).map Prod.fst)).flatMap
                      (mapFanoutTargetIds metaList false [ρ] 0) =
                  ((ps.flatMap fun (tp, r_tp) =>
                    if (gfd.outerRegionsOfImplicit r_tp).isEmpty then []
                    else (LLBCSharp.toSymbolicTy (θ tp.id)).allRegions.eraseDups).filter (fun r_in =>
                      (fd.outerRegionsOfInnerDag r_in).contains ρ)).filterMap fun r_in =>
                        LLBCSharp.lookupDagAbsId? pipePairsDag r_in := by
                intro pids ps hp_len hp_sub
                induction pids generalizing ps with
                | nil => cases ps <;> simp_all
                | cons pid pids ihp =>
                  cases ps with
                  | nil => simp at hp_len
                  | cons p ps =>
                    rcases p with ⟨tp, r_tp⟩
                    simp only [List.length_cons, Nat.succ.injEq] at hp_len
                    have hmem_p : (pid, (tp, r_tp)) ∈ pipeIds.zip gfd.implicitRegions :=
                      hp_sub (pid, (tp, r_tp)) List.mem_cons_self
                    have hp_reg := mem_implicitRegions_iff.mp (List.of_mem_zip hmem_p).2
                    have hih_p := ihp ps hp_len (fun q hq => hp_sub q (List.mem_cons_of_mem _ hq))
                    simp only [List.map_cons, List.flatMap_cons, List.filter_cons, List.filter_append]
                    have hfind_pid : ((pipeIds.zip (gfd.implicitRegions.map Prod.snd)).find?
                        (fun q => q.2 == r_tp)).map Prod.fst = some pid := by
                      have hidx : ∃ i, gfd.implicitRegions[i]? = some (tp, r_tp) :=
                        List.mem_iff_getElem?.mp (List.of_mem_zip hmem_p).2
                      rcases hidx with ⟨i, hi⟩
                      rcases List.getElem?_eq_some_iff.mp hi with ⟨hi_lt, hget⟩
                      have hpid_eq : (pipeIds[i]'(hlenPipe ▸ hi_lt)) = pid := by
                        have hm2 : (pipeIds[i]'(hlenPipe ▸ hi_lt), gfd.implicitRegions[i]) ∈
                            pipeIds.zip gfd.implicitRegions := by
                          rw [← List.getElem_zip (i := i)]
                          exact List.getElem_mem (by simp [hlenPipe, hi_lt])
                        have huniq : ∀ {xs : List LLBCSharp.AbsId} {ys : List (TyParamDecl × LLBC.RegionVar)},
                            xs.length = ys.length → (ys.map Prod.snd).Nodup →
                            ∀ {a₁ a₂ : LLBCSharp.AbsId} {y : TyParamDecl × LLBC.RegionVar},
                            (a₁, y) ∈ xs.zip ys → (a₂, y) ∈ xs.zip ys → a₁ = a₂ := by
                          intro xs ys hxy hy a₁ a₂ y ha1 ha2
                          induction xs generalizing ys with
                          | nil => cases ha1
                          | cons x xs iha =>
                            cases ys with
                            | nil => cases ha1
                            | cons z zs =>
                              simp only [List.length_cons, Nat.succ.injEq] at hxy
                              simp only [List.map_cons, List.nodup_cons] at hy
                              rcases List.mem_cons.mp ha1 with ⟨rfl, rfl⟩ | ha1' <;>
                                rcases List.mem_cons.mp ha2 with ⟨_, _⟩ | ha2'
                              · rfl
                              · exfalso; exact hy.1 (List.mem_map_of_mem (List.of_mem_zip ha2').2)
                              · exfalso; exact hy.1 (List.mem_map_of_mem (List.of_mem_zip ha1').2)
                              · exact iha hxy hy.2 ha1' ha2'
                        exact huniq hlenPipe hnd_imp (hget ▸ hm2) hmem_p
                      have hnd_f := find?_zip_unique_fst (rs := gfd.implicitRegions.map Prod.snd)
                        (by simpa using hlenPipe) hnd_imp (by simpa using hi_lt)
                      have hget_s : (gfd.implicitRegions.map Prod.snd)[i]'(by simpa using hi_lt) = r_tp := by
                        simp [hget]
                      rw [hget_s, hpid_eq] at hnd_f
                      exact hnd_f
                    by_cases hcont : (gfd.outerRegionsOfImplicit r_tp).contains ρ = true
                    · have hne_out : (gfd.outerRegionsOfImplicit r_tp).isEmpty = false := by
                        cases hemp : (gfd.outerRegionsOfImplicit r_tp) with
                        | nil => simp [hemp] at hcont
                        | cons _ _ => rfl
                      have hleft : (if (gfd.outerRegionsOfImplicit r_tp).contains ρ then [r_tp] else []) = [r_tp] := by
                        simp only [hcont, ↓reduceIte]
                      rw [hcont]
                      simp only [↓reduceIte, List.filterMap_cons]
                      rw [hfind_pid]
                      simp only [List.flatMap_cons]
                      rw [hne_out]
                      simp only [Bool.false_eq_true, ↓reduceIte, List.filterMap_append]
                      have hmap_lhs : mapFanoutTargetIds metaList false [ρ] 0 pid =
                          (List.range (LLBCSharp.toSymbolicTy (θ tp.id)).allRegions.eraseDups.length).map
                            (fanoutAbsId pid) := by
                        cases hall : (LLBCSharp.toSymbolicTy (θ tp.id)).allRegions.eraseDups with
                        | nil =>
                          have hall0 : (LLBCSharp.toSymbolicTy (θ tp.id)).allRegions = [] :=
                            eraseDups_eq_nil_abs hall
                          dsimp only [mapFanoutTargetIds]
                          have hnone_m : metaList.find? (fun e => e.1 == pid) = none := by
                            apply find?_mkFanoutMeta_none
                            intro B hB hBid
                            dsimp only [A_in, buildGenAbsList] at hB
                            rw [List.mem_append] at hB
                            rcases hB with hBe | hBi
                            · exfalso
                              rw [List.mem_map] at hBe
                              rcases hBe with ⟨⟨aid', ρ'⟩, hmem', rfl⟩
                              have haid'_in : aid' ∈ absIds := (List.of_mem_zip hmem').1
                              have hpid_in : pid ∈ pipeIds := (List.of_mem_zip hmem_p).1
                              exact (List.nodup_append.mp (List.nodup_append.mp hnodupAll).1).2.2
                                aid' haid'_in pid hpid_in hBid
                            · rw [List.mem_flatMap] at hBi
                              rcases hBi with ⟨r', hr', hB_mem⟩
                              have h_eq_r : r' = r_tp := by
                                exact Classical.byContradiction fun hne_r => by
                                  have hpipe_nd := (List.nodup_append.mp (List.nodup_append.mp hnodupAll).1).2.1
                                  have hmain_nd := (List.nodup_append.mp hnodupAll).2.1
                                  have hdj_pm := (List.nodup_append.mp hnodupAll).2.2
                                  split at hB_mem
                                  · simp only [List.mem_singleton] at hB_mem
                                    have hB_abs : B.absId = (((mainImpIds.zip (gfd.implicitRegions.map Prod.snd)).find? (fun p => p.2 == r')).map Prod.fst).getD 0 :=
                                      congrArg GRegionAbs.absId hB_mem
                                    have hm_in : B.absId ∈ mainImpIds := by
                                      rw [hB_abs]
                                      have hidx : ∃ i, (gfd.implicitRegions.map Prod.snd)[i]? = some r' :=
                                        List.mem_iff_getElem?.mp hr'
                                      rcases hidx with ⟨i, hi⟩
                                      rcases List.getElem?_eq_some_iff.mp hi with ⟨hi_lt, hget⟩
                                      have hf := find?_zip_unique_fst (by simpa using hlenImp) hnd_imp hi_lt
                                      rw [hget] at hf; rw [hf]; exact List.getElem_mem _
                                    exact hdj_pm pid (List.mem_append_right _ (List.of_mem_zip hmem_p).1)
                                      B.absId hm_in hBid.symm
                                  · rcases List.mem_cons.mp hB_mem with hB1 | hB2
                                    · have hB_abs : B.absId = (((pipeIds.zip (gfd.implicitRegions.map Prod.snd)).find? (fun p => p.2 == r')).map Prod.fst).getD 0 :=
                                        congrArg GRegionAbs.absId hB1
                                      have hidx : ∃ i, (gfd.implicitRegions.map Prod.snd)[i]? = some r' :=
                                        List.mem_iff_getElem?.mp hr'
                                      rcases hidx with ⟨i, hi⟩
                                      rcases List.getElem?_eq_some_iff.mp hi with ⟨hi_lt, hget⟩
                                      have hf := find?_zip_unique_fst (by simpa using hlenPipe) hnd_imp hi_lt
                                      rw [hget] at hf
                                      have hpid_i : pipeIds[i]'(hlenPipe ▸ (by simpa using hi_lt)) = pid := by
                                        rw [hB_abs, hf] at hBid
                                        simpa using hBid
                                      have hf' : (((pipeIds.zip (gfd.implicitRegions.map Prod.snd)).find? (fun q => q.2 == r')).map Prod.fst) = some pid := by
                                        simpa [hpid_i] using hf
                                      have huniq_p : ∀ {xs : List LLBCSharp.AbsId} {ys : List LLBC.RegionVar},
                                          xs.length = ys.length → ys.Nodup → xs.Nodup →
                                          ∀ {r₁ r₂ : LLBC.RegionVar}, r₁ ∈ ys → r₂ ∈ ys →
                                          ((xs.zip ys).find? (fun p => p.2 == r₁)).map Prod.fst = some pid →
                                          ((xs.zip ys).find? (fun p => p.2 == r₂)).map Prod.fst = some pid →
                                          r₁ = r₂ := by
                                        intro xs ys hxy hy hxs r₁ r₂ hr1 hr2 hf1 hf2
                                        induction xs generalizing ys with
                                        | nil => cases ys <;> simp_all
                                        | cons x xs iha =>
                                          cases ys with
                                          | nil => simp at hxy
                                          | cons y ys =>
                                            simp only [List.length_cons, Nat.succ.injEq] at hxy
                                            rw [List.nodup_cons] at hy hxs
                                            simp only [List.zip_cons_cons, List.find?_cons] at hf1 hf2
                                            rcases List.mem_cons.mp hr1 with hr1eq | hr1' <;>
                                              rcases List.mem_cons.mp hr2 with hr2eq | hr2'
                                            · rw [hr1eq, hr2eq]
                                            · rw [hr1eq] at hf1
                                              have hne2 : (y == r₂) = false := beq_false_of_ne (fun h => hy.1 (h ▸ hr2'))
                                              rw [beq_self_eq_true] at hf1; rw [hne2] at hf2
                                              dsimp only at hf1 hf2
                                              have h1 : x = pid := Option.some.inj hf1
                                              have hmem_xs : ∀ {xs' : List LLBCSharp.AbsId} {ys' : List LLBC.RegionVar}
                                                  (hxy' : xs'.length = ys'.length) {r' : LLBC.RegionVar},
                                                  ((xs'.zip ys').find? (fun p => p.2 == r')).map Prod.fst = some pid →
                                                  pid ∈ xs' := by
                                                intro xs' ys' hxy' r' hf'
                                                induction xs' generalizing ys' with
                                                | nil => simp at hf'
                                                | cons a as ihb =>
                                                  cases ys' with
                                                  | nil => simp at hxy'
                                                  | cons b bs =>
                                                    simp only [List.length_cons, Nat.succ.injEq] at hxy'
                                                    simp only [List.zip_cons_cons, List.find?_cons] at hf'
                                                    split at hf'
                                                    · simp only [Option.map_some, Option.some.injEq] at hf'
                                                      exact hf' ▸ List.mem_cons_self
                                                    · exact List.mem_cons_of_mem _ (ihb hxy' hf')
                                              exact False.elim (hxs.1 (h1 ▸ hmem_xs hxy hf2))
                                            · rw [hr2eq] at hf2
                                              have hne1 : (y == r₁) = false := beq_false_of_ne (fun h => hy.1 (h ▸ hr1'))
                                              rw [hne1] at hf1; rw [beq_self_eq_true] at hf2
                                              dsimp only at hf1 hf2
                                              have h2 : x = pid := Option.some.inj hf2
                                              have hmem_xs : ∀ {xs' : List LLBCSharp.AbsId} {ys' : List LLBC.RegionVar}
                                                  (hxy' : xs'.length = ys'.length) {r' : LLBC.RegionVar},
                                                  ((xs'.zip ys').find? (fun p => p.2 == r')).map Prod.fst = some pid →
                                                  pid ∈ xs' := by
                                                intro xs' ys' hxy' r' hf'
                                                induction xs' generalizing ys' with
                                                | nil => simp at hf'
                                                | cons a as ihb =>
                                                  cases ys' with
                                                  | nil => simp at hxy'
                                                  | cons b bs =>
                                                    simp only [List.length_cons, Nat.succ.injEq] at hxy'
                                                    simp only [List.zip_cons_cons, List.find?_cons] at hf'
                                                    split at hf'
                                                    · simp only [Option.map_some, Option.some.injEq] at hf'
                                                      exact hf' ▸ List.mem_cons_self
                                                    · exact List.mem_cons_of_mem _ (ihb hxy' hf')
                                              exact False.elim (hxs.1 (h2 ▸ hmem_xs hxy hf1))
                                            · have hne1 : (y == r₁) = false := beq_false_of_ne (fun h => hy.1 (h ▸ hr1'))
                                              have hne2 : (y == r₂) = false := beq_false_of_ne (fun h => hy.1 (h ▸ hr2'))
                                              rw [hne1] at hf1; rw [hne2] at hf2
                                              exact iha hxy hy.2 hxs.2 hr1' hr2' hf1 hf2
                                      exact hne_r (huniq_p (by simpa using hlenPipe) hnd_imp hpipe_nd hr'
                                        (List.mem_map_of_mem (List.of_mem_zip hmem_p).2) hf' hfind_pid)
                                    · simp only [List.mem_singleton] at hB2
                                      have hB_abs : B.absId = (((mainImpIds.zip (gfd.implicitRegions.map Prod.snd)).find? (fun p => p.2 == r')).map Prod.fst).getD 0 :=
                                        congrArg GRegionAbs.absId hB2
                                      have hm_in : B.absId ∈ mainImpIds := by
                                        rw [hB_abs]
                                        have hidx : ∃ i, (gfd.implicitRegions.map Prod.snd)[i]? = some r' :=
                                          List.mem_iff_getElem?.mp hr'
                                        rcases hidx with ⟨i, hi⟩
                                        rcases List.getElem?_eq_some_iff.mp hi with ⟨hi_lt, hget⟩
                                        have hf := find?_zip_unique_fst (by simpa using hlenImp) hnd_imp hi_lt
                                        rw [hget] at hf; rw [hf]; exact List.getElem_mem _
                                      exact hdj_pm pid (List.mem_append_right _ (List.of_mem_zip hmem_p).1)
                                        B.absId hm_in hBid.symm
                              rw [h_eq_r] at hB_mem
                              have hreg_b : B.regions = [r_tp] := by
                                split at hB_mem
                                · simp only [List.mem_singleton] at hB_mem; subst hB_mem; rfl
                                · rcases List.mem_cons.mp hB_mem with rfl | hB2
                                  · rfl
                                  · simp only [List.mem_singleton] at hB2; subst hB2; rfl
                              have himp_b : B.isImplicit = true := by
                                split at hB_mem
                                · simp only [List.mem_singleton] at hB_mem; subst hB_mem; rfl
                                · rcases List.mem_cons.mp hB_mem with rfl | hB2
                                  · rfl
                                  · simp only [List.mem_singleton] at hB2; subst hB2; rfl
                              simp [GRegionAbs.isErased, himp_b, hreg_b,
                                mapRegion_implicit hnodupRegs hnone θ hp_reg.1 hp_reg.2.2, hall0]
                          rw [hnone_m]; simp
                        | cons c₀ cs =>
                          have hAp_mem : ∃ A_pipe ∈ A_in,
                              A_pipe.absId = pid ∧ A_pipe.regions = [r_tp] ∧
                              A_pipe.isImplicit = true := by
                            let outers := (gfd.outerRegionsOfImplicit r_tp).filterMap (fun ρ' =>
                              ((absIds.zip gfd.regions).find? (fun p => p.2 == ρ')).map Prod.fst)
                            have hou_ne : outers.isEmpty = false := by
                              have hρ_mem : ρ ∈ gfd.outerRegionsOfImplicit r_tp :=
                                List.contains_iff_mem.mp hcont
                              have hidx : ∃ i, gfd.regions[i]? = some ρ := List.mem_iff_getElem?.mp hρ
                              rcases hidx with ⟨i, hi⟩
                              rcases List.getElem?_eq_some_iff.mp hi with ⟨hi_lt, hget⟩
                              have hf := find?_zip_unique_fst hlenAbs hnd_exp hi_lt
                              rw [hget] at hf
                              have hm_ou : (absIds[i]'(hlenAbs ▸ hi_lt)) ∈ outers := by
                                rw [List.mem_filterMap]
                                exact ⟨ρ, hρ_mem, hf⟩
                              cases hou : outers with
                              | nil => rw [hou] at hm_ou; cases hm_ou
                              | cons _ _ => rfl
                            let A_pipe : GRegionAbs :=
                              { absId := pid, regions := [r_tp],
                                vals := (impLinks r_tp).flatMap GInternalLink.pipeVals,
                                projs := P_pipe r_tp ++ (impLinks r_tp).flatMap (GInternalLink.pipeProjs r_tp),
                                waitsOn := outers,
                                edgeOutIds := [(((mainImpIds.zip (gfd.implicitRegions.map Prod.snd)).find?
                                  (fun p => p.2 == r_tp)).map Prod.fst).getD 0],
                                isImplicit := true, isPipe := true }
                            refine ⟨A_pipe, List.mem_append_right _ (List.mem_flatMap.mpr ⟨r_tp,
                              List.mem_map_of_mem (List.of_mem_zip hmem_p).2, ?_⟩), rfl, rfl, rfl⟩
                            · dsimp only
                              rw [hou_ne]
                              simp [A_pipe, outers, hfind_pid]
                          rcases hAp_mem with ⟨A_pipe, hAp_in, hAp_id, hAp_regs, hAp_imp⟩
                          have hne_all : (LLBCSharp.toSymbolicTy (θ tp.id)).allRegions.isEmpty = false := by
                            rw [← eraseDups_isEmpty_eq_abs, hall]; rfl
                          have hAp_ner : A_pipe.isErased gfd.tyParams θ = false := by
                            simp [GRegionAbs.isErased, hAp_imp, hAp_regs,
                              mapRegion_implicit hnodupRegs hnone θ hp_reg.1 hp_reg.2.2, hne_all]
                          have hf := find?_mkFanoutMeta_of_mem hnd_all_abs hAp_in hAp_ner
                          rw [hAp_id] at hf
                          have hfr_eq : A_pipe.fanoutRegions gfd.tyParams θ =
                              (LLBCSharp.toSymbolicTy (θ tp.id)).allRegions.eraseDups := by
                            simp only [GRegionAbs.fanoutRegions, hAp_regs, List.flatMap_singleton,
                              mapRegionDedup, mapRegion_implicit hnodupRegs hnone θ hp_reg.1 hp_reg.2.2]
                            exact eraseDups_eq_self_of_nodup (nodup_eraseDups _)
                          have hcnt : A_pipe.fanoutCount gfd.tyParams θ =
                              (LLBCSharp.toSymbolicTy (θ tp.id)).allRegions.eraseDups.length := by
                            simp [GRegionAbs.fanoutCount, hAp_ner, GRegionAbs.isFannedOut,
                              hAp_imp, hAp_regs, hfr_eq]
                          dsimp only [mapFanoutTargetIds]
                          rw [hf]
                          simp [GRegionAbs.isFannedOut, hAp_imp, hAp_regs, hcnt, hall]
                      have hfilter_rhs : ((LLBCSharp.toSymbolicTy (θ tp.id)).allRegions.eraseDups.filter (fun r_in =>
                          (fd.outerRegionsOfInnerDag r_in).contains ρ)).filterMap (fun r_in =>
                            LLBCSharp.lookupDagAbsId? pipePairsDag r_in) =
                          (List.range (LLBCSharp.toSymbolicTy (θ tp.id)).allRegions.eraseDups.length).map
                            (fanoutAbsId pid) := by
                        have hflt : (LLBCSharp.toSymbolicTy (θ tp.id)).allRegions.eraseDups.filter (fun r_in =>
                            (fd.outerRegionsOfInnerDag r_in).contains ρ) =
                            (LLBCSharp.toSymbolicTy (θ tp.id)).allRegions.eraseDups := by
                          rw [List.filter_eq_self]
                          intro c hc
                          rw [outerRegionsOfInnerDag_substGFunDecl_eq_implicit_multi hval hnd_id
                            hnodupRegs hnone hnoImpStatic hparamTvars hretTvars hparamExp hretExp hparamAdt hretAdt
                            hparamDag hretDag hp_reg.1 hp_reg.2.1 hp_reg.2.2 (List.mem_eraseDups.mp hc)]
                          exact hcont
                        rw [hflt]
                        have hzip_rng : ∀ (cs : List LLBC.RegionVar) (k : Nat),
                            (∀ (c : LLBC.RegionVar) (idx : Nat), (c, idx) ∈ cs.zipIdx k →
                              LLBCSharp.lookupDagAbsId? pipePairsDag c = some (fanoutAbsId pid idx)) →
                            cs.filterMap (LLBCSharp.lookupDagAbsId? pipePairsDag) =
                              (List.range cs.length).map (fun i => fanoutAbsId pid (k + i)) := by
                          intro cs k hlookup
                          induction cs generalizing k with
                          | nil => rfl
                          | cons c cs ihc =>
                            rw [List.filterMap_cons, hlookup c k (by rw [List.zipIdx_cons]; exact List.mem_cons_self)]
                            simp only [List.length_cons, List.range_succ_eq_map,
                              List.map_cons, Nat.add_zero, List.map_map, Function.comp_def]
                            refine congrArg (fanoutAbsId pid k :: ·) ?_
                            have hih' := ihc (k + 1) (fun c' i' hi' => hlookup c' i'
                              (by rw [List.zipIdx_cons]; exact List.mem_cons_of_mem _ hi'))
                            simpa [Nat.add_assoc, Nat.add_comm 1] using hih'
                        simpa using hzip_rng (LLBCSharp.toSymbolicTy (θ tp.id)).allRegions.eraseDups 0
                          (fun c idx hzip => hfind_imp_pipe_dag pid tp r_tp hmem_p hne_out hzip)
                      rw [hmap_lhs, hfilter_rhs, hih_p]
                    · have hcf : (gfd.outerRegionsOfImplicit r_tp).contains ρ = false :=
                        Bool.eq_false_iff.mpr hcont
                      rw [hcf]
                      simp only [Bool.false_eq_true, ↓reduceIte]
                      have hnone_rhs : (if (gfd.outerRegionsOfImplicit r_tp).isEmpty then []
                          else (LLBCSharp.toSymbolicTy (θ tp.id)).allRegions.eraseDups).filter (fun r_in =>
                            (fd.outerRegionsOfInnerDag r_in).contains ρ) = [] := by
                        split
                        · rfl
                        · rw [List.filter_eq_nil_iff]
                          intro c hc
                          rw [outerRegionsOfInnerDag_substGFunDecl_eq_implicit_multi hval hnd_id
                            hnodupRegs hnone hnoImpStatic hparamTvars hretTvars hparamExp hretExp hparamAdt hretAdt
                            hparamDag hretDag hp_reg.1 hp_reg.2.1 hp_reg.2.2 (List.mem_eraseDups.mp hc)]
                          rw [hcf]; simp
                      rw [hnone_rhs]
                      exact hih_p
              exact hgo pipeIds gfd.implicitRegions hlenPipe (fun _ h => h)
            have hed_map : ((((gfd.implicitRegions.map Prod.snd).filter (fun r_in =>
                (gfd.outerRegionsOfImplicit r_in).contains ρ)).filterMap (fun r_in =>
                  ((pipeIds.zip (gfd.implicitRegions.map Prod.snd)).find? (fun p => p.2 == r_in)).map Prod.fst)).flatMap
                  (mapFanoutTargetIds metaList false [ρ] 0)).map (·, ([] : List LLBCSharp.DataTy)) =
                (fd.nestedInnerRegionsDag.filter (fun r_in =>
                  (fd.outerRegionsOfInnerDag r_in).contains ρ)).filterMap fun r_in =>
                  (LLBCSharp.lookupDagAbsId? pipePairsDag r_in).map (·, ([] : List LLBCSharp.DataTy)) := by
              rw [hedges]
              clear hedges
              induction (fd.nestedInnerRegionsDag.filter (fun r_in =>
                  (fd.outerRegionsOfInnerDag r_in).contains ρ)) with
              | nil => rfl
              | cons r_in rs ihr =>
                simp only [List.filterMap_cons]
                cases LLBCSharp.lookupDagAbsId? pipePairsDag r_in <;> simp [ihr]
            have hmap_ρ_dedup : (mapRegionDedup gfd.tyParams θ ρ).eraseDups = [ρ] := by
              have h1 : mapRegionDedup gfd.tyParams θ ρ = [ρ] := by
                simp only [mapRegionDedup, hmap_ρ]
                exact eraseDups_eq_self_of_nodup (by simp)
              rw [h1]
              exact eraseDups_eq_self_of_nodup (by simp)
            dsimp only [substGRegionAbsFanout?, GRegionAbs.isErased, GRegionAbs.isFannedOut,
              GRegionAbs.fanoutRegions]
            simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte, List.flatMap_singleton,
              hmap_ρ, hmap_ρ_dedup, List.map_cons, List.map_nil, substGRegionAbsOne, fanoutExtraVals,
              fanoutMappedProjs, GRegionAbs.isFannedOut, beq_self_eq_true, List.flatMap_nil,
              List.append_nil]
            have hmain_id : (LLBCSharp.lookupDagAbsId? mainPairsDag ρ).getD 0 = fanoutAbsId aid 0 := by
              rw [hlookup_main]; rfl
            dsimp only [substGVal] at hvals
            rw [hmain_id, hvals, hprojs, hed_map]
            cases b <;> rfl
    rw [List.map_flatMap]
    dsimp only [explicitAbs]
    rw [List.flatMap_map]
    exact hexp_zip absIds gfd.regions hlenAbs (fun _ h => h)
  · -- Implicit part!
    have himp_zip : ∀ (pids mids : List LLBCSharp.AbsId) (ps : List (TyParamDecl × LLBC.RegionVar)),
        pids.length = ps.length → mids.length = ps.length →
        (∀ p ∈ pids.zip ps, p ∈ pipeIds.zip gfd.implicitRegions) →
        (∀ p ∈ mids.zip ps, p ∈ mainImpIds.zip gfd.implicitRegions) →
        ((substGAbsListFanoutAux false (fun _ => 0) gfd.tyParams θ metaList
          ((ps.map Prod.snd).flatMap fun r_tp =>
            let mainPairs := absIds.zip gfd.regions
            let imps := gfd.implicitRegions.map Prod.snd
            let pipePairs := pipeIds.zip imps
            let impMainPairs := mainImpIds.zip imps
            let outers := (gfd.outerRegionsOfImplicit r_tp).filterMap (fun ρ =>
              (mainPairs.find? (fun p => p.2 == ρ)).map Prod.fst)
            let id_main := ((impMainPairs.find? (fun p => p.2 == r_tp)).map Prod.fst).getD 0
            if outers.isEmpty then
              [{ absId := id_main, regions := [r_tp],
                 vals := (impLinks r_tp).flatMap GInternalLink.mainVals,
                 projs := M_imp r_tp ++ (impLinks r_tp).flatMap (GInternalLink.mainProjs r_tp),
                 waitsOn := [], edgeOutIds := [], isImplicit := true, isPipe := false }]
            else
              let id_pipe := ((pipePairs.find? (fun p => p.2 == r_tp)).map Prod.fst).getD 0
              [{ absId := id_pipe, regions := [r_tp],
                 vals := (impLinks r_tp).flatMap GInternalLink.pipeVals,
                 projs := P_pipe r_tp ++ (impLinks r_tp).flatMap (GInternalLink.pipeProjs r_tp),
                 waitsOn := outers, edgeOutIds := [id_main], isImplicit := true, isPipe := true },
               { absId := id_main, regions := [r_tp],
                 vals := (impLinks r_tp).flatMap GInternalLink.mainVals,
                 projs := M_imp r_tp ++ (impLinks r_tp).flatMap (GInternalLink.mainProjs r_tp),
                 waitsOn := [id_pipe], edgeOutIds := [], isImplicit := true, isPipe := false }])).map
            (fun A => if b then { A with noPureShr := true } else A)) =
        (ps.flatMap (fun (tp, _) => (LLBCSharp.toSymbolicTy (θ tp.id)).allRegions.eraseDups)).flatMap fun ρ =>
          let id_main := (LLBCSharp.lookupDagAbsId? mainPairsDag ρ).getD 0
          let nestEdgesOut := (fd.nestedInnerRegionsDag.filter (fun r_in =>
            (fd.outerRegionsOfInnerDag r_in).contains ρ)).filterMap fun r_in =>
            (LLBCSharp.lookupDagAbsId? pipePairsDag r_in).map fun id_pipe => (id_pipe, [])
          if fd.nestedInnerRegionsDag.contains ρ then
            let id_pipe := (LLBCSharp.lookupDagAbsId? pipePairsDag ρ).getD 0
            let pipeWaits := ((fd.outerRegionsOfInnerDag ρ).filter (fun ρ' =>
              fd.regions.contains ρ')).filterMap (LLBCSharp.lookupDagAbsId? mainPairsDag)
            [{ absId := id_pipe, regions := [ρ], vals := pipeValsDag ρ, projs := pipeProjsDag ρ,
               waitsOn := pipeWaits, edgeOutTys := [(id_main, [])], noPureShr := b },
             { absId := id_main, regions := [ρ], vals := mainValsDag ρ, projs := mainProjsDag ρ,
               waitsOn := [id_pipe], edgeOutTys := nestEdgesOut, noPureShr := b }]
          else
            [{ absId := id_main, regions := [ρ], vals := mainValsDag ρ, projs := mainProjsDag ρ,
               waitsOn := [], edgeOutTys := nestEdgesOut, noPureShr := b }] := by
      intro pids mids ps hp_len hm_len hp_sub hm_sub
      induction pids generalizing mids ps with
      | nil =>
        cases mids <;> cases ps <;> simp at hp_len hm_len
        simp [substGAbsListFanoutAux]
      | cons pid pids ihp =>
        cases mids with
        | nil => cases ps <;> simp at hp_len hm_len
        | cons mid mids =>
          cases ps with
          | nil => simp at hp_len
          | cons p ps =>
            rcases p with ⟨tp, r_tp⟩
            simp only [List.length_cons, Nat.succ.injEq] at hp_len hm_len
            have hmem_p : (pid, (tp, r_tp)) ∈ pipeIds.zip gfd.implicitRegions :=
              hp_sub (pid, (tp, r_tp)) List.mem_cons_self
            have hmem_m : (mid, (tp, r_tp)) ∈ mainImpIds.zip gfd.implicitRegions :=
              hm_sub (mid, (tp, r_tp)) List.mem_cons_self
            have hp_reg := mem_implicitRegions_iff.mp (List.of_mem_zip hmem_p).2
            have hmap_r : mapRegion gfd.tyParams θ r_tp = (LLBCSharp.toSymbolicTy (θ tp.id)).allRegions :=
              mapRegion_implicit hnodupRegs hnone θ hp_reg.1 hp_reg.2.2
            have hih := ihp mids ps hp_len hm_len
              (fun q hq => hp_sub q (List.mem_cons_of_mem _ hq))
              (fun q hq => hm_sub q (List.mem_cons_of_mem _ hq))
            -- `id_main` and `id_pipe` lookups on `impMainPairs` and `pipePairs`
            have hid_main : (((mainImpIds.zip (gfd.implicitRegions.map Prod.snd)).find?
                (fun q => q.2 == r_tp)).map Prod.fst).getD 0 = mid := by
              have hidx : ∃ i, gfd.implicitRegions[i]? = some (tp, r_tp) :=
                List.mem_iff_getElem?.mp (List.of_mem_zip hmem_m).2
              rcases hidx with ⟨i, hi⟩
              rcases List.getElem?_eq_some_iff.mp hi with ⟨hi_lt, hget⟩
              have hmid_eq : (mainImpIds[i]'(hlenImp ▸ hi_lt)) = mid := by
                have hm2 : (mainImpIds[i]'(hlenImp ▸ hi_lt), gfd.implicitRegions[i]) ∈
                    mainImpIds.zip gfd.implicitRegions := by
                  rw [← List.getElem_zip (i := i)]
                  exact List.getElem_mem (by simp [hlenImp, hi_lt])
                have huniq : ∀ {xs : List LLBCSharp.AbsId} {ys : List (TyParamDecl × LLBC.RegionVar)},
                    xs.length = ys.length → (ys.map Prod.snd).Nodup →
                    ∀ {a₁ a₂ : LLBCSharp.AbsId} {y : TyParamDecl × LLBC.RegionVar},
                    (a₁, y) ∈ xs.zip ys → (a₂, y) ∈ xs.zip ys → a₁ = a₂ := by
                  intro xs ys hxy hy a₁ a₂ y ha1 ha2
                  induction xs generalizing ys with
                  | nil => cases ha1
                  | cons x xs iha =>
                    cases ys with
                    | nil => cases ha1
                    | cons z zs =>
                      simp only [List.length_cons, Nat.succ.injEq] at hxy
                      simp only [List.map_cons, List.nodup_cons] at hy
                      rcases List.mem_cons.mp ha1 with ⟨rfl, rfl⟩ | ha1' <;>
                        rcases List.mem_cons.mp ha2 with ⟨_, _⟩ | ha2'
                      · rfl
                      · exfalso; exact hy.1 (List.mem_map_of_mem (List.of_mem_zip ha2').2)
                      · exfalso; exact hy.1 (List.mem_map_of_mem (List.of_mem_zip ha1').2)
                      · exact iha hxy hy.2 ha1' ha2'
                exact huniq hlenImp hnd_imp (hget ▸ hm2) hmem_m
              have hnd_f := find?_zip_unique_fst (rs := gfd.implicitRegions.map Prod.snd)
                (by simpa using hlenImp) hnd_imp (by simpa using hi_lt)
              have hget_s : (gfd.implicitRegions.map Prod.snd)[i]'(by simpa using hi_lt) = r_tp := by
                simp [hget]
              rw [hget_s, hmid_eq] at hnd_f
              rw [hnd_f]; rfl
            have hid_pipe : (((pipeIds.zip (gfd.implicitRegions.map Prod.snd)).find?
                (fun q => q.2 == r_tp)).map Prod.fst).getD 0 = pid := by
              have hidx : ∃ i, gfd.implicitRegions[i]? = some (tp, r_tp) :=
                List.mem_iff_getElem?.mp (List.of_mem_zip hmem_p).2
              rcases hidx with ⟨i, hi⟩
              rcases List.getElem?_eq_some_iff.mp hi with ⟨hi_lt, hget⟩
              have hpid_eq : (pipeIds[i]'(hlenPipe ▸ hi_lt)) = pid := by
                have hm2 : (pipeIds[i]'(hlenPipe ▸ hi_lt), gfd.implicitRegions[i]) ∈
                    pipeIds.zip gfd.implicitRegions := by
                  rw [← List.getElem_zip (i := i)]
                  exact List.getElem_mem (by simp [hlenPipe, hi_lt])
                have huniq : ∀ {xs : List LLBCSharp.AbsId} {ys : List (TyParamDecl × LLBC.RegionVar)},
                    xs.length = ys.length → (ys.map Prod.snd).Nodup →
                    ∀ {a₁ a₂ : LLBCSharp.AbsId} {y : TyParamDecl × LLBC.RegionVar},
                    (a₁, y) ∈ xs.zip ys → (a₂, y) ∈ xs.zip ys → a₁ = a₂ := by
                  intro xs ys hxy hy a₁ a₂ y ha1 ha2
                  induction xs generalizing ys with
                  | nil => cases ha1
                  | cons x xs iha =>
                    cases ys with
                    | nil => cases ha1
                    | cons z zs =>
                      simp only [List.length_cons, Nat.succ.injEq] at hxy
                      simp only [List.map_cons, List.nodup_cons] at hy
                      rcases List.mem_cons.mp ha1 with ⟨rfl, rfl⟩ | ha1' <;>
                        rcases List.mem_cons.mp ha2 with ⟨_, _⟩ | ha2'
                      · rfl
                      · exfalso; exact hy.1 (List.mem_map_of_mem (List.of_mem_zip ha2').2)
                      · exfalso; exact hy.1 (List.mem_map_of_mem (List.of_mem_zip ha1').2)
                      · exact iha hxy hy.2 ha1' ha2'
                exact huniq hlenPipe hnd_imp (hget ▸ hm2) hmem_p
              have hnd_f := find?_zip_unique_fst (rs := gfd.implicitRegions.map Prod.snd)
                (by simpa using hlenPipe) hnd_imp (by simpa using hi_lt)
              have hget_s : (gfd.implicitRegions.map Prod.snd)[i]'(by simpa using hi_lt) = r_tp := by
                simp [hget]
              rw [hget_s, hpid_eq] at hnd_f
              rw [hnd_f]; rfl
            -- Check whether `outers` is empty (= `(gfd.outerRegionsOfImplicit r_tp).isEmpty`)
            have houters_empty : ((gfd.outerRegionsOfImplicit r_tp).filterMap (fun ρ =>
                ((absIds.zip gfd.regions).find? (fun q => q.2 == ρ)).map Prod.fst)).isEmpty =
                (gfd.outerRegionsOfImplicit r_tp).isEmpty := by
              cases hou : gfd.outerRegionsOfImplicit r_tp with
              | nil => rfl
              | cons ρ₀ rest =>
                have hρ₀_in : ρ₀ ∈ gfd.regions := outerRegionsOfImplicit_subset_regions hnone
                  hparamExp hretExp hparamDag hretDag (by rw [hou]; exact List.mem_cons_self)
                have hidx : ∃ i, gfd.regions[i]? = some ρ₀ := List.mem_iff_getElem?.mp hρ₀_in
                rcases hidx with ⟨i, hi⟩
                rcases List.getElem?_eq_some_iff.mp hi with ⟨hi_lt, hget⟩
                have hf := find?_zip_unique_fst hlenAbs hnd_exp hi_lt
                rw [hget] at hf
                simp [hf]
            -- Step 1: common per-concrete-region `c ∈ allRegions` equalities!
            have hc_common : ∀ {c : LLBC.RegionVar} {idx : Nat},
                (c, idx) ∈ (LLBCSharp.toSymbolicTy (θ tp.id)).allRegions.eraseDups.zipIdx 0 →
                unmapRegion gfd.tyParams θ c = some (tp, r_tp) ∧
                (LLBCSharp.lookupDagAbsId? mainPairsDag c).getD 0 = fanoutAbsId mid idx ∧
                (fd.nestedInnerRegionsDag.filter (fun r_in =>
                  (fd.outerRegionsOfInnerDag r_in).contains c)).filterMap (fun r_in =>
                  (LLBCSharp.lookupDagAbsId? pipePairsDag r_in).map fun id_pipe =>
                    (id_pipe, ([] : List LLBCSharp.DataTy))) = [] ∧
                (if idx == 0 then ((impLinks r_tp).flatMap GInternalLink.mainVals).map (substGVal θ) else []) =
                  (lowerPipeLinks gfd.tyParams θ impLinks c).flatMap LLBCSharp.InternalLink.mainVals ∧
                (M_imp r_tp ++ (impLinks r_tp).flatMap (GInternalLink.mainProjs r_tp)).filterMap
                  (substGAbsProjAt? gfd.tyParams θ c) =
                  (lowerFanoutAbsMap gfd.tyParams θ A_main M_imp c).2 ++
                  (lowerPipeLinks gfd.tyParams θ impLinks c).flatMap (LLBCSharp.InternalLink.mainProjs c) ∧
                (if idx == 0 then ((impLinks r_tp).flatMap GInternalLink.pipeVals).map (substGVal θ) else []) =
                  (lowerPipeLinks gfd.tyParams θ impLinks c).flatMap LLBCSharp.InternalLink.pipeVals ∧
                (P_pipe r_tp ++ (impLinks r_tp).flatMap (GInternalLink.pipeProjs r_tp)).filterMap
                  (substGAbsProjAt? gfd.tyParams θ c) =
                  lowerFanoutDagPipeMap gfd.tyParams θ P_pipe c ++
                  (lowerPipeLinks gfd.tyParams θ impLinks c).flatMap (LLBCSharp.InternalLink.pipeProjs c) := by
              intro c idx hzip
              have hc_mem : c ∈ (LLBCSharp.toSymbolicTy (θ tp.id)).allRegions := by
                have hmem_fst : ∀ {zs : List LLBC.RegionVar} {m : Nat}, (c, idx) ∈ zs.zipIdx m → c ∈ zs := by
                  intro zs m hm
                  induction zs generalizing m with
                  | nil => cases hm
                  | cons z zs ihz =>
                    rw [List.zipIdx_cons, List.mem_cons] at hm
                    rcases hm with ⟨rfl, _⟩ | hm'
                    · exact List.mem_cons_self
                    · exact List.mem_cons_of_mem _ (ihz hm')
                exact List.mem_eraseDups.mp (hmem_fst hzip)
              have hun := unmapRegion_implicit_eq hval hnd_id hp_reg.1 hp_reg.2.1 hp_reg.2.2 hc_mem
              refine ⟨hun, by rw [hfind_imp_main_dag mid tp r_tp hmem_m hzip]; rfl, ?_, ?_, ?_, ?_, ?_⟩
              · have hc_not_fn : c ∉ gfd.regions :=
                  (hval tp hp_reg.1).2.2.2.2.2.2.2.2.2.1 c hc_mem
                have hflt_nil : fd.nestedInnerRegionsDag.filter (fun r_in =>
                    (fd.outerRegionsOfInnerDag r_in).contains c) = [] := by
                  rw [List.filter_eq_nil_iff]
                  intro r_in hr_in
                  rw [hfd_nest, List.mem_flatMap] at hr_in
                  rcases hr_in with ⟨⟨tp', r_tp'⟩, hp', hrc'⟩
                  cases hne' : (gfd.outerRegionsOfImplicit r_tp').isEmpty with
                  | true => simp [hne'] at hrc'
                  | false =>
                    simp [hne'] at hrc'
                    have hp'_reg := mem_implicitRegions_iff.mp hp'
                    rw [outerRegionsOfInnerDag_substGFunDecl_eq_implicit_multi hval hnd_id
                      hnodupRegs hnone hnoImpStatic hparamTvars hretTvars hparamExp hretExp hparamAdt hretAdt
                      hparamDag hretDag hp'_reg.1 hp'_reg.2.1 hp'_reg.2.2 hrc']
                    intro hc_out
                    exact hc_not_fn (outerRegionsOfImplicit_subset_regions hnone hparamExp hretExp
                      hparamDag hretDag (List.contains_iff_mem.mp hc_out))
                rw [hflt_nil]; rfl
              · simp only [lowerPipeLinks, hun, List.flatMap_map]
                have hgo_vals : ∀ ls : List GInternalLink,
                    (∀ l ∈ ls, l ∈ impLinks r_tp) →
                    (if idx == 0 then (ls.flatMap GInternalLink.mainVals).map (substGVal θ) else []) =
                      ls.flatMap (LLBCSharp.InternalLink.mainVals ∘ substGInternalLink θ) := by
                  intro ls hls
                  cases hid_0 : idx == 0
                  · have hidx_pos : 0 < idx := Nat.pos_of_ne_zero (fun h => by subst h; simp at hid_0)
                    have hlt_len : idx < (LLBCSharp.toSymbolicTy (θ tp.id)).allRegions.eraseDups.length := by
                      have hlt_aux : ∀ {zs : List LLBC.RegionVar} {m : Nat},
                          (c, idx) ∈ zs.zipIdx m → m ≤ idx ∧ idx < m + zs.length := by
                        intro zs m hm
                        induction zs generalizing m with
                        | nil => cases hm
                        | cons z zs ihz =>
                          rw [List.zipIdx_cons, List.mem_cons] at hm
                          rcases hm with ⟨rfl, rfl⟩ | hm'
                          · exact ⟨Nat.le_refl _, by simp⟩
                          · obtain ⟨ha, hb⟩ := ihz hm'
                            exact ⟨Nat.le_trans (Nat.le_succ _) ha, by simp; omega⟩
                      simpa using (hlt_aux hzip).2
                    have h1_lt : 1 < (LLBCSharp.toSymbolicTy (θ tp.id)).allRegions.eraseDups.length := by omega
                    induction ls with
                    | nil => rfl
                    | cons l ls ihls =>
                      have hl := hbig_noMut (tp, r_tp) (List.of_mem_zip hmem_m).2 h1_lt l
                        (hls l List.mem_cons_self)
                      cases l with
                      | mutLoan _ _ => cases hl
                      | symProj _ _ => exact ihls (fun q hq => hls q (List.mem_cons_of_mem _ hq))
                  · induction ls with
                    | nil => rfl
                    | cons l ls ihls =>
                      have htail := ihls (fun q hq => hls q (List.mem_cons_of_mem _ hq))
                      simp only [↓reduceIte] at htail
                      dsimp only [substGVal] at htail ⊢
                      cases l with
                      | mutLoan ℓ τ =>
                        simp [GInternalLink.mainVals, substGInternalLink,
                          LLBCSharp.InternalLink.mainVals, substGValWith, htail]
                      | symProj σ τ =>
                        simp [GInternalLink.mainVals, substGInternalLink,
                          LLBCSharp.InternalLink.mainVals, htail]
                exact hgo_vals (impLinks r_tp) (fun _ h => h)
              · have hA_nil : (A_main r_tp).2 = [] := by
                  have hnot : r_tp ∉ LLBCSharp.staticRegion :: gfd.regions :=
                    implicitRegion_not_in_regions_or_static hnodupRegs hnoImpStatic hp_reg.1 hp_reg.2.1 hp_reg.2.2
                  exact congrArg Prod.snd (hA_meta r_tp hnot)
                simp only [lowerFanoutAbsMap, lowerPipeLinks, hun, hA_nil, List.nil_append,
                  List.filterMap_append, List.flatMap_map]
                congr 1
                have hmap_all : (mapRegion gfd.tyParams θ r_tp).contains c = true := by
                  rw [hmap_r]; exact List.contains_iff_mem.mpr hc_mem
                have hgo_projs : ∀ ls : List GInternalLink,
                    (∀ l ∈ ls, l ∈ impLinks r_tp) →
                    ((ls.flatMap (GInternalLink.mainProjs r_tp)).filterMap (substGAbsProjAt? gfd.tyParams θ c)) =
                      ls.flatMap (fun l => LLBCSharp.InternalLink.mainProjs c (substGInternalLink θ l)) := by
                  intro ls hls
                  induction ls with
                  | nil => rfl
                  | cons l ls ihls =>
                    have htail := ihls (fun q hq => hls q (List.mem_cons_of_mem _ hq))
                    cases l with
                    | mutLoan _ _ =>
                      simpa [GInternalLink.mainProjs, substGInternalLink,
                        LLBCSharp.InternalLink.mainProjs] using htail
                    | symProj σ τ =>
                      have hcr_l := himp_symProj_cr (tp, r_tp) (List.of_mem_zip hmem_m).2 c hc_mem
                        (.symProj σ τ) (hls (.symProj σ τ) List.mem_cons_self)
                      dsimp only at hcr_l
                      simp [GInternalLink.mainProjs, substGInternalLink,
                        LLBCSharp.InternalLink.mainProjs,
                        substGAbsProjAt?_projLoans hmap_all hcr_l, htail]
                exact hgo_projs (impLinks r_tp) (fun _ h => h)
              · simp only [lowerPipeLinks, hun, List.flatMap_map]
                have hgo_pvals : ∀ ls : List GInternalLink,
                    (∀ l ∈ ls, l ∈ impLinks r_tp) →
                    (if idx == 0 then (ls.flatMap GInternalLink.pipeVals).map (substGVal θ) else []) =
                      ls.flatMap (LLBCSharp.InternalLink.pipeVals ∘ substGInternalLink θ) := by
                  intro ls hls
                  cases hid_0 : idx == 0
                  · have hidx_pos : 0 < idx := Nat.pos_of_ne_zero (fun h => by subst h; simp at hid_0)
                    have hlt_len : idx < (LLBCSharp.toSymbolicTy (θ tp.id)).allRegions.eraseDups.length := by
                      have hlt_aux : ∀ {zs : List LLBC.RegionVar} {m : Nat},
                          (c, idx) ∈ zs.zipIdx m → m ≤ idx ∧ idx < m + zs.length := by
                        intro zs m hm
                        induction zs generalizing m with
                        | nil => cases hm
                        | cons z zs ihz =>
                          rw [List.zipIdx_cons, List.mem_cons] at hm
                          rcases hm with ⟨rfl, rfl⟩ | hm'
                          · exact ⟨Nat.le_refl _, by simp⟩
                          · obtain ⟨ha, hb⟩ := ihz hm'
                            exact ⟨Nat.le_trans (Nat.le_succ _) ha, by simp; omega⟩
                      simpa using (hlt_aux hzip).2
                    have h1_lt : 1 < (LLBCSharp.toSymbolicTy (θ tp.id)).allRegions.eraseDups.length := by omega
                    induction ls with
                    | nil => rfl
                    | cons l ls ihls =>
                      have hl := hbig_noMut (tp, r_tp) (List.of_mem_zip hmem_m).2 h1_lt l
                        (hls l List.mem_cons_self)
                      cases l with
                      | mutLoan _ _ => cases hl
                      | symProj _ _ => exact ihls (fun q hq => hls q (List.mem_cons_of_mem _ hq))
                  · induction ls with
                    | nil => rfl
                    | cons l ls ihls =>
                      have htail := ihls (fun q hq => hls q (List.mem_cons_of_mem _ hq))
                      simp only [↓reduceIte] at htail
                      dsimp only [substGVal] at htail ⊢
                      cases l with
                      | mutLoan ℓ τ =>
                        simp [GInternalLink.pipeVals, substGInternalLink,
                          LLBCSharp.InternalLink.pipeVals, substGValWith, htail]
                      | symProj σ τ =>
                        simp [GInternalLink.pipeVals, substGInternalLink,
                          LLBCSharp.InternalLink.pipeVals, htail]
                exact hgo_pvals (impLinks r_tp) (fun _ h => h)
              · simp only [lowerFanoutDagPipeMap, lowerPipeLinks, hun,
                  List.filterMap_append, List.flatMap_map]
                congr 1
                have hmap_all : (mapRegion gfd.tyParams θ r_tp).contains c = true := by
                  rw [hmap_r]; exact List.contains_iff_mem.mpr hc_mem
                have hgo_pprojs : ∀ ls : List GInternalLink,
                    (∀ l ∈ ls, l ∈ impLinks r_tp) →
                    ((ls.flatMap (GInternalLink.pipeProjs r_tp)).filterMap (substGAbsProjAt? gfd.tyParams θ c)) =
                      ls.flatMap (fun l => LLBCSharp.InternalLink.pipeProjs c (substGInternalLink θ l)) := by
                  intro ls hls
                  induction ls with
                  | nil => rfl
                  | cons l ls ihls =>
                    have htail := ihls (fun q hq => hls q (List.mem_cons_of_mem _ hq))
                    cases l with
                    | mutLoan _ _ =>
                      simpa [GInternalLink.pipeProjs, substGInternalLink,
                        LLBCSharp.InternalLink.pipeProjs] using htail
                    | symProj σ τ =>
                      have hcr_l := himp_symProj_cr (tp, r_tp) (List.of_mem_zip hmem_m).2 c hc_mem
                        (.symProj σ τ) (hls (.symProj σ τ) List.mem_cons_self)
                      dsimp only at hcr_l
                      simp [GInternalLink.pipeProjs, substGInternalLink,
                        LLBCSharp.InternalLink.pipeProjs,
                        substGAbsProjAt?_projBorrows hmap_all hcr_l, htail]
                exact hgo_pprojs (impLinks r_tp) (fun _ h => h)
            -- Now branch on `allRegions = []` vs `cons`, and `isEmpty`!
            simp only [List.map_cons, List.flatMap_cons]
            rw [List.flatMap_append, hid_main]
            cases hall : (LLBCSharp.toSymbolicTy (θ tp.id)).allRegions.eraseDups with
            | nil =>
              have hall0 : (LLBCSharp.toSymbolicTy (θ tp.id)).allRegions = [] :=
                eraseDups_eq_nil_abs hall
              cases hou_empty : (gfd.outerRegionsOfImplicit r_tp).isEmpty
              · have hf_ou : ((gfd.outerRegionsOfImplicit r_tp).filterMap (fun ρ =>
                    ((absIds.zip gfd.regions).find? (fun q => q.2 == ρ)).map Prod.fst)).isEmpty = false := by
                  rw [houters_empty]; exact hou_empty
                rw [hf_ou]
                simp only [Bool.false_eq_true, ↓reduceIte, hid_pipe]
                simp only [List.flatMap_nil, List.cons_append, List.nil_append]
                have hcons_aux : ∀ (X Y : GRegionAbs) (Z : List GRegionAbs),
                    X.isErased gfd.tyParams θ = true →
                    Y.isErased gfd.tyParams θ = true →
                    Y.isPipe = false →
                    substGAbsListFanoutAux false (fun _ => 0) gfd.tyParams θ metaList (X :: Y :: Z) =
                      substGAbsListFanoutAux false (fun _ => 0) gfd.tyParams θ metaList Z := by
                  intro X Y Z hX hY hYp
                  have hX_nil : substGRegionAbsFanout? false (fun _ => 0) gfd.tyParams θ metaList X = [] := by
                    simp [substGRegionAbsFanout?, hX]
                  have hY_nil : substGRegionAbsFanout? false (fun _ => 0) gfd.tyParams θ metaList Y = [] := by
                    simp [substGRegionAbsFanout?, hY]
                  have htail1 : substGAbsListFanoutAux false (fun _ => 0) gfd.tyParams θ metaList (Y :: Z) =
                      substGAbsListFanoutAux false (fun _ => 0) gfd.tyParams θ metaList Z := by
                    cases Z with
                    | nil => simp [substGAbsListFanoutAux, hY_nil]
                    | cons W Ws =>
                      have hpair2 : isFanoutPipeMainPair Y W = false := by
                        simp [isFanoutPipeMainPair, hYp]
                      dsimp only [substGAbsListFanoutAux]
                      rw [hpair2, hY_nil]; rfl
                  dsimp only [substGAbsListFanoutAux]
                  cases isFanoutPipeMainPair X Y <;>
                    simp [hX_nil, hY_nil, htail1, interleavePairs]
                let X_abs : GRegionAbs :=
                  { absId := pid, regions := [r_tp],
                    vals := (impLinks r_tp).flatMap GInternalLink.pipeVals,
                    projs := P_pipe r_tp ++ (impLinks r_tp).flatMap (GInternalLink.pipeProjs r_tp),
                    waitsOn := (gfd.outerRegionsOfImplicit r_tp).filterMap (fun ρ =>
                      ((absIds.zip gfd.regions).find? (fun q => q.2 == ρ)).map Prod.fst),
                    edgeOutIds := [mid], isImplicit := true, isPipe := true }
                let Y_abs : GRegionAbs :=
                  { absId := mid, regions := [r_tp],
                    vals := (impLinks r_tp).flatMap GInternalLink.mainVals,
                    projs := M_imp r_tp ++ (impLinks r_tp).flatMap (GInternalLink.mainProjs r_tp),
                    waitsOn := [pid], edgeOutIds := [], isImplicit := true, isPipe := false }
                have hX_er : X_abs.isErased gfd.tyParams θ = true := by
                  simp [X_abs, GRegionAbs.isErased, hmap_r, hall0]
                have hY_er : Y_abs.isErased gfd.tyParams θ = true := by
                  simp [Y_abs, GRegionAbs.isErased, hmap_r, hall0]
                rw [hcons_aux X_abs Y_abs _ hX_er hY_er rfl]
                exact hih
              · have hf_ou : ((gfd.outerRegionsOfImplicit r_tp).filterMap (fun ρ =>
                    ((absIds.zip gfd.regions).find? (fun q => q.2 == ρ)).map Prod.fst)).isEmpty = true := by
                  rw [houters_empty]; exact hou_empty
                rw [hf_ou]
                simp only [↓reduceIte, List.flatMap_nil, List.singleton_append, List.nil_append]
                let X_abs : GRegionAbs :=
                  { absId := mid, regions := [r_tp],
                    vals := (impLinks r_tp).flatMap GInternalLink.mainVals,
                    projs := M_imp r_tp ++ (impLinks r_tp).flatMap (GInternalLink.mainProjs r_tp),
                    waitsOn := [], edgeOutIds := [], isImplicit := true, isPipe := false }
                have hX_er : X_abs.isErased gfd.tyParams θ = true := by
                  simp [X_abs, GRegionAbs.isErased, hmap_r, hall0]
                have hcons_aux : ∀ (X : GRegionAbs) (Z : List GRegionAbs),
                    X.isErased gfd.tyParams θ = true →
                    X.isPipe = false →
                    substGAbsListFanoutAux false (fun _ => 0) gfd.tyParams θ metaList (X :: Z) =
                      substGAbsListFanoutAux false (fun _ => 0) gfd.tyParams θ metaList Z := by
                  intro X Z hX hXp
                  have hX_nil : substGRegionAbsFanout? false (fun _ => 0) gfd.tyParams θ metaList X = [] := by
                    simp [substGRegionAbsFanout?, hX]
                  cases Z with
                  | nil => simp [substGAbsListFanoutAux, hX_nil]
                  | cons W Ws =>
                    have hpair : isFanoutPipeMainPair X W = false := by
                      simp [isFanoutPipeMainPair, hXp]
                    dsimp only [substGAbsListFanoutAux]
                    rw [hpair, hX_nil]; rfl
                rw [hcons_aux X_abs _ hX_er rfl]
                exact hih
            | cons c₀ cs =>
              have hmap_ne : ((LLBCSharp.toSymbolicTy (θ tp.id)).allRegions).isEmpty = false := by
                rw [← eraseDups_isEmpty_eq_abs, hall]; rfl
              cases hou_empty : (gfd.outerRegionsOfImplicit r_tp).isEmpty
              · have hf_ou : ((gfd.outerRegionsOfImplicit r_tp).filterMap (fun ρ =>
                    ((absIds.zip gfd.regions).find? (fun q => q.2 == ρ)).map Prod.fst)).isEmpty = false := by
                  rw [houters_empty]; exact hou_empty
                rw [hf_ou]
                simp only [Bool.false_eq_true, ↓reduceIte, hid_pipe]
                simp only [List.cons_append, List.nil_append]
                let Ap : GRegionAbs :=
                  { absId := pid, regions := [r_tp],
                    vals := (impLinks r_tp).flatMap GInternalLink.pipeVals,
                    projs := P_pipe r_tp ++ (impLinks r_tp).flatMap (GInternalLink.pipeProjs r_tp),
                    waitsOn := (gfd.outerRegionsOfImplicit r_tp).filterMap (fun ρ =>
                      ((absIds.zip gfd.regions).find? (fun q => q.2 == ρ)).map Prod.fst),
                    edgeOutIds := [mid], isImplicit := true, isPipe := true }
                let Am : GRegionAbs :=
                  { absId := mid, regions := [r_tp],
                    vals := (impLinks r_tp).flatMap GInternalLink.mainVals,
                    projs := M_imp r_tp ++ (impLinks r_tp).flatMap (GInternalLink.mainProjs r_tp),
                    waitsOn := [pid], edgeOutIds := [], isImplicit := true, isPipe := false }
                have hAp_er : Ap.isErased gfd.tyParams θ = false := by
                  simp [Ap, GRegionAbs.isErased, hmap_r, hmap_ne]
                have hAm_er : Am.isErased gfd.tyParams θ = false := by
                  simp [Am, GRegionAbs.isErased, hmap_r, hmap_ne]
                have hpair : isFanoutPipeMainPair Ap Am = true := by
                  simp [isFanoutPipeMainPair, GRegionAbs.isFannedOut, Ap, Am]
                have hcons_aux : ∀ (Z : List GRegionAbs),
                    substGAbsListFanoutAux false (fun _ => 0) gfd.tyParams θ metaList (Ap :: Am :: Z) =
                      interleavePairs
                        (substGRegionAbsFanout? false (fun _ => 0) gfd.tyParams θ metaList Ap)
                        (substGRegionAbsFanout? false (fun _ => 0) gfd.tyParams θ metaList Am) ++
                      substGAbsListFanoutAux false (fun _ => 0) gfd.tyParams θ metaList Z := by
                  intro Z
                  cases Z with
                  | nil =>
                    dsimp only [substGAbsListFanoutAux]
                    rw [hpair]; simp
                  | cons W Ws =>
                    dsimp only [substGAbsListFanoutAux]
                    rw [hpair]; rfl
                change ((substGAbsListFanoutAux false (fun _ => 0) gfd.tyParams θ metaList
                    (Ap :: Am :: _)).map _) = _
                rw [hcons_aux, List.map_append, ← hall]
                congr 1
                · -- Compare `interleavePairs` of `(Ap, Am)` with `(c₀ :: cs).flatMap`
                  have hfr_p : Ap.fanoutRegions gfd.tyParams θ =
                      (LLBCSharp.toSymbolicTy (θ tp.id)).allRegions.eraseDups := by
                    simp only [GRegionAbs.fanoutRegions, Ap, List.flatMap_singleton, mapRegionDedup, hmap_r]
                    exact eraseDups_eq_self_of_nodup (nodup_eraseDups _)
                  have hfr_m : Am.fanoutRegions gfd.tyParams θ =
                      (LLBCSharp.toSymbolicTy (θ tp.id)).allRegions.eraseDups := by
                    simp only [GRegionAbs.fanoutRegions, Am, List.flatMap_singleton, mapRegionDedup, hmap_r]
                    exact eraseDups_eq_self_of_nodup (nodup_eraseDups _)
                  have hfan_p : substGRegionAbsFanout? false (fun _ => 0) gfd.tyParams θ metaList Ap =
                      ((LLBCSharp.toSymbolicTy (θ tp.id)).allRegions.eraseDups.zipIdx 0).map fun (c, idx) =>
                        substGRegionAbsOne false (fun _ => 0) gfd.tyParams θ metaList Ap idx [c] (some c) := by
                    simp [substGRegionAbsFanout?, hAp_er, GRegionAbs.isFannedOut, Ap, hfr_p]
                  have hfan_m : substGRegionAbsFanout? false (fun _ => 0) gfd.tyParams θ metaList Am =
                      ((LLBCSharp.toSymbolicTy (θ tp.id)).allRegions.eraseDups.zipIdx 0).map fun (c, idx) =>
                        substGRegionAbsOne false (fun _ => 0) gfd.tyParams θ metaList Am idx [c] (some c) := by
                    simp [substGRegionAbsFanout?, hAm_er, GRegionAbs.isFannedOut, Am, hfr_m]
                  rw [hfan_p, hfan_m, interleavePairs_map]
                  have hinter_map : ∀ (xs : List (LLBC.RegionVar × Nat))
                      (fp fm : LLBC.RegionVar × Nat → LLBCSharp.RegionAbs)
                      (hmap : LLBCSharp.RegionAbs → LLBCSharp.RegionAbs),
                      (xs.flatMap (fun p => [fp p, fm p])).map hmap =
                        xs.flatMap (fun p => [hmap (fp p), hmap (fm p)]) := by
                    intro xs fp fm hmap
                    induction xs with | nil => rfl | cons x xs ihx => simp [ihx]
                  rw [hinter_map]
                  have hAp_in : Ap ∈ A_in := List.mem_append_right _ (List.mem_flatMap.mpr ⟨r_tp,
                    List.mem_map_of_mem (List.of_mem_zip hmem_p).2, by
                      dsimp only; rw [hf_ou]; simp [hid_pipe, hid_main, Ap]⟩)
                  have hAm_in : Am ∈ A_in := List.mem_append_right _ (List.mem_flatMap.mpr ⟨r_tp,
                    List.mem_map_of_mem (List.of_mem_zip hmem_p).2, by
                      dsimp only; rw [hf_ou]; simp [hid_pipe, hid_main, Am]⟩)
                  have hmeta_p := find?_mkFanoutMeta_of_mem hnd_all_abs hAp_in hAp_er
                  have hmeta_m := find?_mkFanoutMeta_of_mem hnd_all_abs hAm_in hAm_er
                  dsimp only [Ap] at hmeta_p
                  dsimp only [Am] at hmeta_m
                  change metaList.find? (fun e => e.1 == pid) = _ at hmeta_p
                  change metaList.find? (fun e => e.1 == mid) = _ at hmeta_m
                  have hcnt_p : Ap.fanoutCount gfd.tyParams θ =
                      (LLBCSharp.toSymbolicTy (θ tp.id)).allRegions.eraseDups.length := by
                    simp [GRegionAbs.fanoutCount, hAp_er, GRegionAbs.isFannedOut, Ap, hfr_p]
                  have hcnt_m : Am.fanoutCount gfd.tyParams θ =
                      (LLBCSharp.toSymbolicTy (θ tp.id)).allRegions.eraseDups.length := by
                    simp [GRegionAbs.fanoutCount, hAm_er, GRegionAbs.isFannedOut, Am, hfr_m]
                  have hcongr_pair : ∀ p ∈ (LLBCSharp.toSymbolicTy (θ tp.id)).allRegions.eraseDups.zipIdx 0,
                      let c := p.1
                      let idx := p.2
                      let C₁ := substGRegionAbsOne false (fun _ => 0) gfd.tyParams θ metaList Ap idx [c] (some c)
                      let C₂ := substGRegionAbsOne false (fun _ => 0) gfd.tyParams θ metaList Am idx [c] (some c)
                      [if b then { C₁ with noPureShr := true } else C₁,
                       if b then { C₂ with noPureShr := true } else C₂] =
                      let id_main := (LLBCSharp.lookupDagAbsId? mainPairsDag c).getD 0
                      let nestEdgesOut := (fd.nestedInnerRegionsDag.filter (fun r_in =>
                        (fd.outerRegionsOfInnerDag r_in).contains c)).filterMap fun r_in =>
                        (LLBCSharp.lookupDagAbsId? pipePairsDag r_in).map fun id_pipe => (id_pipe, [])
                      if fd.nestedInnerRegionsDag.contains c then
                        let id_pipe := (LLBCSharp.lookupDagAbsId? pipePairsDag c).getD 0
                        let pipeWaits := ((fd.outerRegionsOfInnerDag c).filter (fun ρ' =>
                          fd.regions.contains ρ')).filterMap (LLBCSharp.lookupDagAbsId? mainPairsDag)
                        [{ absId := id_pipe, regions := [c], vals := pipeValsDag c, projs := pipeProjsDag c,
                           waitsOn := pipeWaits, edgeOutTys := [(id_main, [])], noPureShr := b },
                         { absId := id_main, regions := [c], vals := mainValsDag c, projs := mainProjsDag c,
                           waitsOn := [id_pipe], edgeOutTys := nestEdgesOut, noPureShr := b }]
                      else
                        [{ absId := id_main, regions := [c], vals := mainValsDag c, projs := mainProjsDag c,
                           waitsOn := [], edgeOutTys := nestEdgesOut, noPureShr := b }] := by
                    intro ⟨c, idx⟩ hzip
                    have hc_mem_er : c ∈ (LLBCSharp.toSymbolicTy (θ tp.id)).allRegions.eraseDups := by
                      have hmem_fst : ∀ {zs : List LLBC.RegionVar} {m : Nat}, (c, idx) ∈ zs.zipIdx m → c ∈ zs := by
                        intro zs m hm
                        induction zs generalizing m with
                        | nil => cases hm
                        | cons z zs ihz =>
                          rw [List.zipIdx_cons, List.mem_cons] at hm
                          rcases hm with ⟨rfl, _⟩ | hm'
                          · exact List.mem_cons_self
                          · exact List.mem_cons_of_mem _ (ihz hm')
                      exact hmem_fst hzip
                    have hc_mem : c ∈ (LLBCSharp.toSymbolicTy (θ tp.id)).allRegions :=
                      List.mem_eraseDups.mp hc_mem_er
                    obtain ⟨hun, hmid_dag, hnest_nil, hmvals, hmprojs, hpvals, hpprojs⟩ := hc_common hzip
                    have hpid_dag : (LLBCSharp.lookupDagAbsId? pipePairsDag c).getD 0 = fanoutAbsId pid idx := by
                      rw [hfind_imp_pipe_dag pid tp r_tp hmem_p hou_empty hzip]; rfl
                    have hnested_c : fd.nestedInnerRegionsDag.contains c = true := by
                      rw [List.contains_iff_mem, hfd_nest, List.mem_flatMap]
                      exact ⟨(tp, r_tp), (List.of_mem_zip hmem_p).2, by simp [hou_empty, hc_mem_er]⟩
                    have hlt_len : idx < (LLBCSharp.toSymbolicTy (θ tp.id)).allRegions.eraseDups.length := by
                      have hlt_aux : ∀ {zs : List LLBC.RegionVar} {m : Nat},
                          (c, idx) ∈ zs.zipIdx m → idx < m + zs.length := by
                        intro zs m hm
                        induction zs generalizing m with
                        | nil => cases hm
                        | cons z zs ihz =>
                          rw [List.zipIdx_cons, List.mem_cons] at hm
                          rcases hm with ⟨rfl, rfl⟩ | hm'
                          · simp
                          · have := ihz hm'; simp; omega
                      simpa using hlt_aux hzip
                    have hpipe_waits : Ap.waitsOn.flatMap (mapFanoutTargetIds metaList true [r_tp] idx) =
                        ((fd.outerRegionsOfInnerDag c).filter (fun ρ' => fd.regions.contains ρ')).filterMap
                          (LLBCSharp.lookupDagAbsId? mainPairsDag) := by
                      rw [outerRegionsOfInnerDag_substGFunDecl_eq_implicit_multi hval hnd_id
                        hnodupRegs hnone hnoImpStatic hparamTvars hretTvars hparamExp hretExp hparamAdt hretAdt
                        hparamDag hretDag hp_reg.1 hp_reg.2.1 hp_reg.2.2 hc_mem]
                      have hflt_id : (gfd.outerRegionsOfImplicit r_tp).filter (fun ρ' => fd.regions.contains ρ') =
                          gfd.outerRegionsOfImplicit r_tp := by
                        rw [List.filter_eq_self]
                        intro ρ' hρ'
                        rw [List.contains_iff_mem, hfd_regs]
                        exact List.mem_append_left _
                          (outerRegionsOfImplicit_subset_regions hnone hparamExp hretExp hparamDag hretDag hρ')
                      rw [hflt_id]
                      dsimp only [Ap]
                      have hgo_waits : ∀ (rs : List LLBC.RegionVar),
                          (∀ ρ₀ ∈ rs, ρ₀ ∈ gfd.regions) →
                          (rs.filterMap (fun ρ =>
                            ((absIds.zip gfd.regions).find? (fun p => p.2 == ρ)).map Prod.fst)).flatMap
                              (mapFanoutTargetIds metaList true [r_tp] idx) =
                            rs.filterMap (LLBCSharp.lookupDagAbsId? mainPairsDag) := by
                        intro rs hrs
                        induction rs with
                        | nil => rfl
                        | cons ρ₀ rs ih_o =>
                          have hρ₀_in := hrs ρ₀ List.mem_cons_self
                          have htail := ih_o (fun y hy => hrs y (List.mem_cons_of_mem _ hy))
                          simp only [List.filterMap_cons]
                          have hidx : ∃ i, gfd.regions[i]? = some ρ₀ := List.mem_iff_getElem?.mp hρ₀_in
                          rcases hidx with ⟨i, hi⟩
                          rcases List.getElem?_eq_some_iff.mp hi with ⟨hi_lt, hget⟩
                          have hf := find?_zip_unique_fst hlenAbs hnd_exp hi_lt
                          rw [hget] at hf
                          let aid₀ := absIds[i]'(hlenAbs ▸ hi_lt)
                          have haid_mem : (aid₀, ρ₀) ∈ absIds.zip gfd.regions := by
                            rw [← hget, ← List.getElem_zip (i := i)]
                            exact List.getElem_mem (by simp [hlenAbs, hi_lt])
                          let E_abs : GRegionAbs :=
                            { absId := aid₀, regions := [ρ₀], vals := (A_main ρ₀).1,
                              projs := (A_main ρ₀).2, waitsOn := [],
                              edgeOutIds := ((gfd.implicitRegions.map Prod.snd).filter (fun r_in =>
                                (gfd.outerRegionsOfImplicit r_in).contains ρ₀)).filterMap (fun r_in =>
                                  ((pipeIds.zip (gfd.implicitRegions.map Prod.snd)).find? (fun p => p.2 == r_in)).map Prod.fst),
                              isImplicit := false, isPipe := false }
                          have hE_in : E_abs ∈ A_in :=
                            List.mem_append_left _ (List.mem_map.mpr ⟨(aid₀, ρ₀), haid_mem, rfl⟩)
                          have hm_E := find?_mkFanoutMeta_of_mem (tps := gfd.tyParams) (θ := θ) hnd_all_abs hE_in
                            (by simp [E_abs, GRegionAbs.isErased])
                          have hmap_aid : mapFanoutTargetIds metaList true [r_tp] idx aid₀ = [fanoutAbsId aid₀ 0] := by
                            dsimp only [mapFanoutTargetIds]
                            rw [hm_E]
                            simp [GRegionAbs.isFannedOut, GRegionAbs.fanoutCount, GRegionAbs.isErased]
                          have hf' : ((absIds.zip gfd.regions).find? (fun p => p.2 == ρ₀)).map Prod.fst = some aid₀ := hf
                          rw [hf']
                          dsimp only [Option.map_some]
                          rw [List.flatMap_cons, hmap_aid, hfind_exp_dag aid₀ ρ₀ haid_mem]
                          simp [htail]
                      exact hgo_waits (gfd.outerRegionsOfImplicit r_tp)
                        (fun ρ₀ hρ₀ => outerRegionsOfImplicit_subset_regions hnone hparamExp hretExp hparamDag hretDag hρ₀)
                    have hedge_p : Ap.edgeOutIds.flatMap (mapFanoutTargetIds metaList true [r_tp] idx) =
                        [fanoutAbsId mid idx] := by
                      dsimp only [Ap]
                      rw [List.flatMap_singleton]
                      dsimp only [mapFanoutTargetIds]
                      dsimp only [Am] at hcnt_m
                      rw [hmeta_m]
                      simp [GRegionAbs.isFannedOut, hcnt_m, hlt_len]
                    have hwait_m : Am.waitsOn.flatMap (mapFanoutTargetIds metaList true [r_tp] idx) =
                        [fanoutAbsId pid idx] := by
                      dsimp only [Am]
                      rw [List.flatMap_singleton]
                      dsimp only [mapFanoutTargetIds]
                      dsimp only [Ap] at hcnt_p
                      rw [hmeta_p]
                      simp [GRegionAbs.isFannedOut, hcnt_p, hlt_len]
                    have hA1_nil : (lowerFanoutAbsMap gfd.tyParams θ A_main M_imp c).1 = [] := by
                      have hnot : r_tp ∉ LLBCSharp.staticRegion :: gfd.regions :=
                        implicitRegion_not_in_regions_or_static hnodupRegs hnoImpStatic hp_reg.1 hp_reg.2.1 hp_reg.2.2
                      simp [lowerFanoutAbsMap, hun, congrArg Prod.fst (hA_meta r_tp hnot)]
                    simp only [hnested_c, ↓reduceIte, hpid_dag, hmid_dag, hnest_nil]
                    dsimp only [Ap, Am, GRegionAbs.isFannedOut, substGRegionAbsOne, fanoutExtraVals,
                      fanoutMappedProjs, mainValsDag, mainProjsDag, pipeValsDag, pipeProjsDag]
                    simp only [List.length_cons, List.length_nil, beq_self_eq_true,
                      Bool.true_and, List.flatMap_nil, List.map_nil, Bool.false_eq_true, ↓reduceIte,
                      List.append_nil]
                    dsimp only [Ap] at hpipe_waits hedge_p
                    dsimp only [Am] at hwait_m
                    dsimp only [substGVal] at hpvals hmvals
                    rw [hpipe_waits, hedge_p, hwait_m, hpvals, hpprojs, hA1_nil, List.nil_append,
                      hmvals, hmprojs]
                    cases b <;> rfl
                  have hflat_zip : ∀ (rs : List LLBC.RegionVar) (k : Nat)
                      (f : LLBC.RegionVar × Nat → List LLBCSharp.RegionAbs)
                      (g : LLBC.RegionVar → List LLBCSharp.RegionAbs),
                      (∀ p ∈ rs.zipIdx k, f p = g p.1) →
                      (rs.zipIdx k).flatMap f = rs.flatMap g := by
                    intro rs k f g h
                    induction rs generalizing k with
                    | nil => rfl
                    | cons r rs ihr =>
                      simp only [List.zipIdx_cons, List.flatMap_cons]
                      rw [h (r, k) List.mem_cons_self,
                        ihr (k + 1) (fun p hp => h p (List.mem_cons_of_mem _ hp))]
                  exact hflat_zip (LLBCSharp.toSymbolicTy (θ tp.id)).allRegions.eraseDups 0
                    (fun p =>
                      let c := p.1
                      let idx := p.2
                      let C₁ := substGRegionAbsOne false (fun _ => 0) gfd.tyParams θ metaList Ap idx [c] (some c)
                      let C₂ := substGRegionAbsOne false (fun _ => 0) gfd.tyParams θ metaList Am idx [c] (some c)
                      [if b then { C₁ with noPureShr := true } else C₁,
                       if b then { C₂ with noPureShr := true } else C₂])
                    (fun c =>
                      let id_main := (LLBCSharp.lookupDagAbsId? mainPairsDag c).getD 0
                      let nestEdgesOut := (fd.nestedInnerRegionsDag.filter (fun r_in =>
                        (fd.outerRegionsOfInnerDag r_in).contains c)).filterMap fun r_in =>
                        (LLBCSharp.lookupDagAbsId? pipePairsDag r_in).map fun id_pipe => (id_pipe, [])
                      if fd.nestedInnerRegionsDag.contains c then
                        let id_pipe := (LLBCSharp.lookupDagAbsId? pipePairsDag c).getD 0
                        let pipeWaits := ((fd.outerRegionsOfInnerDag c).filter (fun ρ' =>
                          fd.regions.contains ρ')).filterMap (LLBCSharp.lookupDagAbsId? mainPairsDag)
                        [{ absId := id_pipe, regions := [c], vals := pipeValsDag c, projs := pipeProjsDag c,
                           waitsOn := pipeWaits, edgeOutTys := [(id_main, [])], noPureShr := b },
                         { absId := id_main, regions := [c], vals := mainValsDag c, projs := mainProjsDag c,
                           waitsOn := [id_pipe], edgeOutTys := nestEdgesOut, noPureShr := b }]
                      else
                        [{ absId := id_main, regions := [c], vals := mainValsDag c, projs := mainProjsDag c,
                           waitsOn := [], edgeOutTys := nestEdgesOut, noPureShr := b }])
                    hcongr_pair
              · have hf_ou : ((gfd.outerRegionsOfImplicit r_tp).filterMap (fun ρ =>
                    ((absIds.zip gfd.regions).find? (fun q => q.2 == ρ)).map Prod.fst)).isEmpty = true := by
                  rw [houters_empty]; exact hou_empty
                rw [hf_ou]
                simp only [↓reduceIte, List.singleton_append]
                let Am : GRegionAbs :=
                  { absId := mid, regions := [r_tp],
                    vals := (impLinks r_tp).flatMap GInternalLink.mainVals,
                    projs := M_imp r_tp ++ (impLinks r_tp).flatMap (GInternalLink.mainProjs r_tp),
                    waitsOn := [], edgeOutIds := [], isImplicit := true, isPipe := false }
                have hAm_er : Am.isErased gfd.tyParams θ = false := by
                  simp [Am, GRegionAbs.isErased, hmap_r, hmap_ne]
                have hcons_aux : ∀ (Z : List GRegionAbs),
                    substGAbsListFanoutAux false (fun _ => 0) gfd.tyParams θ metaList (Am :: Z) =
                      substGRegionAbsFanout? false (fun _ => 0) gfd.tyParams θ metaList Am ++
                      substGAbsListFanoutAux false (fun _ => 0) gfd.tyParams θ metaList Z := by
                  intro Z
                  cases Z with
                  | nil => simp [substGAbsListFanoutAux]
                  | cons W Ws =>
                    have hpair : isFanoutPipeMainPair Am W = false := by
                      simp [isFanoutPipeMainPair, Am]
                    dsimp only [substGAbsListFanoutAux]
                    rw [hpair]; rfl
                change ((substGAbsListFanoutAux false (fun _ => 0) gfd.tyParams θ metaList (Am :: _)).map _) = _
                rw [hcons_aux, List.map_append, ← hall]
                congr 1
                · have hfr_m : Am.fanoutRegions gfd.tyParams θ =
                      (LLBCSharp.toSymbolicTy (θ tp.id)).allRegions.eraseDups := by
                    simp only [GRegionAbs.fanoutRegions, Am, List.flatMap_singleton, mapRegionDedup, hmap_r]
                    exact eraseDups_eq_self_of_nodup (nodup_eraseDups _)
                  have hfan_m : substGRegionAbsFanout? false (fun _ => 0) gfd.tyParams θ metaList Am =
                      ((LLBCSharp.toSymbolicTy (θ tp.id)).allRegions.eraseDups.zipIdx 0).map fun (c, idx) =>
                        substGRegionAbsOne false (fun _ => 0) gfd.tyParams θ metaList Am idx [c] (some c) := by
                    simp [substGRegionAbsFanout?, hAm_er, GRegionAbs.isFannedOut, Am, hfr_m]
                  rw [hfan_m, List.map_map]
                  have hcongr_single : ∀ p ∈ (LLBCSharp.toSymbolicTy (θ tp.id)).allRegions.eraseDups.zipIdx 0,
                      let c := p.1
                      let idx := p.2
                      let C := substGRegionAbsOne false (fun _ => 0) gfd.tyParams θ metaList Am idx [c] (some c)
                      [if b then { C with noPureShr := true } else C] =
                      let id_main := (LLBCSharp.lookupDagAbsId? mainPairsDag c).getD 0
                      let nestEdgesOut := (fd.nestedInnerRegionsDag.filter (fun r_in =>
                        (fd.outerRegionsOfInnerDag r_in).contains c)).filterMap fun r_in =>
                        (LLBCSharp.lookupDagAbsId? pipePairsDag r_in).map fun id_pipe => (id_pipe, [])
                      if fd.nestedInnerRegionsDag.contains c then
                        let id_pipe := (LLBCSharp.lookupDagAbsId? pipePairsDag c).getD 0
                        let pipeWaits := ((fd.outerRegionsOfInnerDag c).filter (fun ρ' =>
                          fd.regions.contains ρ')).filterMap (LLBCSharp.lookupDagAbsId? mainPairsDag)
                        [{ absId := id_pipe, regions := [c], vals := pipeValsDag c, projs := pipeProjsDag c,
                           waitsOn := pipeWaits, edgeOutTys := [(id_main, [])], noPureShr := b },
                         { absId := id_main, regions := [c], vals := mainValsDag c, projs := mainProjsDag c,
                           waitsOn := [id_pipe], edgeOutTys := nestEdgesOut, noPureShr := b }]
                      else
                        [{ absId := id_main, regions := [c], vals := mainValsDag c, projs := mainProjsDag c,
                           waitsOn := [], edgeOutTys := nestEdgesOut, noPureShr := b }] := by
                    intro ⟨c, idx⟩ hzip
                    have hc_mem : c ∈ (LLBCSharp.toSymbolicTy (θ tp.id)).allRegions := by
                      have hmem_fst : ∀ {zs : List LLBC.RegionVar} {m : Nat}, (c, idx) ∈ zs.zipIdx m → c ∈ zs := by
                        intro zs m hm
                        induction zs generalizing m with
                        | nil => cases hm
                        | cons z zs ihz =>
                          rw [List.zipIdx_cons, List.mem_cons] at hm
                          rcases hm with ⟨rfl, _⟩ | hm'
                          · exact List.mem_cons_self
                          · exact List.mem_cons_of_mem _ (ihz hm')
                      exact List.mem_eraseDups.mp (hmem_fst hzip)
                    obtain ⟨hun, hmid_dag, hnest_nil, hmvals, hmprojs, _, _⟩ := hc_common hzip
                    have hnot_nested_c : fd.nestedInnerRegionsDag.contains c = false := by
                      rw [Bool.eq_false_iff]
                      intro hm
                      have hm' := List.contains_iff_mem.mp hm
                      rw [hfd_nest, List.mem_flatMap] at hm'
                      rcases hm' with ⟨⟨tp', r_tp'⟩, hp', hrc'⟩
                      cases hne' : (gfd.outerRegionsOfImplicit r_tp').isEmpty with
                      | true => simp [hne'] at hrc'
                      | false =>
                        simp [hne'] at hrc'
                        have hnot_eq : tp'.id ≠ tp.id := by
                          intro heq
                          have htp_eq : tp' = tp := by
                            have hp'_reg := mem_implicitRegions_iff.mp hp'
                            have h1 := find?_id_eq_some hnd_id hp'_reg.1
                            have h2 := find?_id_eq_some hnd_id hp_reg.1
                            rw [heq] at h1; rw [h1] at h2; exact Option.some.inj h2
                          subst htp_eq
                          have hr_eq : r_tp' = r_tp := by
                            have hp'_reg := mem_implicitRegions_iff.mp hp'
                            rw [hp_reg.2.2] at hp'_reg
                            exact Option.some.inj hp'_reg.2.2.symm
                          subst hr_eq
                          rw [hou_empty] at hne'; cases hne'
                        exact (hval tp hp_reg.1).2.2.2.2.2.2.2.2.2.2.1 tp'
                          (mem_implicitRegions_iff.mp hp').1 hnot_eq c hc_mem hrc'
                    have hA1_nil : (lowerFanoutAbsMap gfd.tyParams θ A_main M_imp c).1 = [] := by
                      have hnot : r_tp ∉ LLBCSharp.staticRegion :: gfd.regions :=
                        implicitRegion_not_in_regions_or_static hnodupRegs hnoImpStatic hp_reg.1 hp_reg.2.1 hp_reg.2.2
                      simp [lowerFanoutAbsMap, hun, congrArg Prod.fst (hA_meta r_tp hnot)]
                    simp only [hnot_nested_c, Bool.false_eq_true, ↓reduceIte, hmid_dag, hnest_nil]
                    dsimp only [substGRegionAbsOne, fanoutExtraVals, fanoutMappedProjs,
                      mainValsDag, mainProjsDag]
                    simp only [Am, List.flatMap_nil, Bool.false_eq_true, ↓reduceIte, List.append_nil]
                    dsimp only [substGVal] at hmvals
                    rw [hA1_nil, List.nil_append, hmvals, hmprojs]
                    cases b <;> rfl
                  have hmap_to_flat : ∀ (rs : List LLBC.RegionVar) (k : Nat)
                      (f : LLBC.RegionVar × Nat → LLBCSharp.RegionAbs)
                      (g : LLBC.RegionVar → List LLBCSharp.RegionAbs),
                      (∀ p ∈ rs.zipIdx k, [f p] = g p.1) →
                      (rs.zipIdx k).map f = rs.flatMap g := by
                    intro rs k f g h
                    induction rs generalizing k with
                    | nil => rfl
                    | cons r rs ihr =>
                      simp only [List.zipIdx_cons, List.map_cons, List.flatMap_cons]
                      have h1 := h (r, k) List.mem_cons_self
                      have h2 := ihr (k + 1) (fun p hp => h p (List.mem_cons_of_mem _ hp))
                      rw [← h1, ← h2]; rfl
                  exact hmap_to_flat (LLBCSharp.toSymbolicTy (θ tp.id)).allRegions.eraseDups 0
                    (fun p =>
                      let c := p.1
                      let idx := p.2
                      let C := substGRegionAbsOne false (fun _ => 0) gfd.tyParams θ metaList Am idx [c] (some c)
                      if b then { C with noPureShr := true } else C)
                    (fun c =>
                      let id_main := (LLBCSharp.lookupDagAbsId? mainPairsDag c).getD 0
                      let nestEdgesOut := (fd.nestedInnerRegionsDag.filter (fun r_in =>
                        (fd.outerRegionsOfInnerDag r_in).contains c)).filterMap fun r_in =>
                        (LLBCSharp.lookupDagAbsId? pipePairsDag r_in).map fun id_pipe => (id_pipe, [])
                      if fd.nestedInnerRegionsDag.contains c then
                        let id_pipe := (LLBCSharp.lookupDagAbsId? pipePairsDag c).getD 0
                        let pipeWaits := ((fd.outerRegionsOfInnerDag c).filter (fun ρ' =>
                          fd.regions.contains ρ')).filterMap (LLBCSharp.lookupDagAbsId? mainPairsDag)
                        [{ absId := id_pipe, regions := [c], vals := pipeValsDag c, projs := pipeProjsDag c,
                           waitsOn := pipeWaits, edgeOutTys := [(id_main, [])], noPureShr := b },
                         { absId := id_main, regions := [c], vals := mainValsDag c, projs := mainProjsDag c,
                           waitsOn := [id_pipe], edgeOutTys := nestEdgesOut, noPureShr := b }]
                      else
                        [{ absId := id_main, regions := [c], vals := mainValsDag c, projs := mainProjsDag c,
                           waitsOn := [], edgeOutTys := nestEdgesOut, noPureShr := b }])
                    hcongr_single
    exact himp_zip pipeIds mainImpIds gfd.implicitRegions hlenPipe hlenImp
      (fun _ h => h) (fun _ h => h)

end SubstInitFinalDagFanout

end LeanDev.LLBCSharp.Generic
