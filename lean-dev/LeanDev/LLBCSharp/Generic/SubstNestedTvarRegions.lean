import LeanDev.LLBCSharp.Generic.SubstNestedTvarCore

/-!
# 2-Tier Nested `&mut` in `T` — Region Alignment & Projection Lowering (`Generic/SubstNestedTvarRegions.lean`)

Region alignment, abstraction-map lowering (`lowerNested2MainMap`, `lowerNested2PipeMap`),
`initExternGen_substNested2`, and `projOutputGen_substNested2`.
-/

namespace LeanDev.LLBCSharp.Generic

open LeanDev.LLBCSharp
open LeanDev.ITree

/-! ## Section 1: Region Alignment, `InitSymGen` → `InitSym.mkNested`, & `FinalSymGen` → `FinalSym.mkNested` -/

section Nested2InitFinal

/-- Whether `tp` is instantiated to a 2-tier nested mutable borrow under `θ`. -/
def tpIsNested2 (θ : TySubst) (tp : TyParamDecl) : Bool :=
  match LLBCSharp.toSymbolicTy (θ tp.id) with
  | .refMut _ τ_in => τ_in.hasBorrows
  | _ => false

/-- Outer-then-inner regions `[ρ_out, ρ_in]` introduced by a 2-tier nested `tp` (or `[]`). -/
def tpNested2Regions (θ : TySubst) (tp : TyParamDecl) : List LLBC.RegionVar :=
  match LLBCSharp.toSymbolicTy (θ tp.id) with
  | .refMut ρ_out τ_in =>
    if τ_in.hasBorrows then [ρ_out] ++ τ_in.allRegions.eraseDups else []
  | _ => []

/-- Inner region `[ρ_in]` introduced by a 2-tier nested `tp` (or `[]`). -/
def tpNested2InnerRegions (θ : TySubst) (tp : TyParamDecl) : List LLBC.RegionVar :=
  match LLBCSharp.toSymbolicTy (θ tp.id) with
  | .refMut _ τ_in => if τ_in.hasBorrows then τ_in.allRegions.eraseDups else []
  | _ => []

/-- Concrete `absIds` aligned 1-to-1 with `fd.regions`. -/
def nested2AbsIds (gfd : GFunDecl) (θ : TySubst)
    (absIds mainImpIds : List LLBCSharp.AbsId) : List LLBCSharp.AbsId :=
  absIds.map (nestedTvarAbsId · 0) ++
    (mainImpIds.zip gfd.implicitRegions).flatMap fun (id, (tp, _)) =>
      if tpIsNested2 θ tp then [nestedTvarAbsId id 0, nestedTvarAbsId id 2] else []

/-- Concrete `pipeIds` aligned 1-to-1 with `fd.nestedInnerRegions`. -/
def nested2PipeIds (gfd : GFunDecl) (θ : TySubst)
    (mainImpIds : List LLBCSharp.AbsId) : List LLBCSharp.AbsId :=
  (mainImpIds.zip gfd.implicitRegions).flatMap fun (id, (tp, _)) =>
    if tpIsNested2 θ tp then [nestedTvarAbsId id 1] else []

theorem tpNested2Regions_eq_of_valid {tps : List TyParamDecl} {fnRegs : List LLBC.RegionVar}
    {θ : TySubst} (hval : ValidTySubstNested2 tps fnRegs θ) {tp : TyParamDecl} (htp : tp ∈ tps) :
    (LLBCSharp.toSymbolicTy (θ tp.id)).hasBorrows = false ∧ tpNested2Regions θ tp = [] ∧
      tpNested2InnerRegions θ tp = [] ∨
    ∃ ρ_out τ_in ρ_in,
      LLBCSharp.toSymbolicTy (θ tp.id) = .refMut ρ_out τ_in ∧
      τ_in.hasBorrows = true ∧ τ_in.flatMut = true ∧ τ_in.isFlatSymForget = true ∧
      τ_in.noRefInRef = true ∧ τ_in.noRawPtrRegions = true ∧
      τ_in.containsRegion ρ_out = false ∧ τ_in.allRegions.eraseDups = [ρ_in] ∧
      τ_in.nestedPairCleanAt ρ_in = true ∧
      LLBCSharp.giveBackDataTy? [ρ_in] τ_in = some (LLBCSharp.eraseTyData τ_in) ∧
      tpNested2Regions θ tp = [ρ_out, ρ_in] ∧
      tpNested2InnerRegions θ tp = [ρ_in] := by
  rcases ValidTySubstNested2.shape_cases hval htp with ⟨hb, _⟩ |
      ⟨ρ_out, τ_in, ρ_in, hτs, hbor, hflat, hfsf, hnr, hnrp, hself, hed, hcl, hgb⟩
  · left
    refine ⟨hb, ?_, ?_⟩
    · cases hτs : LLBCSharp.toSymbolicTy (θ tp.id) with
      | refMut ρ_out τ_in =>
        rw [hτs] at hb
        simp [LLBCSharp.Ty.hasBorrows] at hb
      | _ => simp [tpNested2Regions, hτs]
    · cases hτs : LLBCSharp.toSymbolicTy (θ tp.id) with
      | refMut ρ_out τ_in =>
        rw [hτs] at hb
        simp [LLBCSharp.Ty.hasBorrows] at hb
      | _ => simp [tpNested2InnerRegions, hτs]
  · right
    refine ⟨ρ_out, τ_in, ρ_in, hτs, hbor, hflat, hfsf, hnr, hnrp, hself, hed, hcl, hgb, ?_, ?_⟩
    · simp [tpNested2Regions, hτs, hbor, hed]
    · simp [tpNested2InnerRegions, hτs, hbor, hed]

private theorem dedupRegionsAux_cons_mem_n2 {seen : List LLBC.RegionVar} {a : LLBC.RegionVar}
    (ha : a ∈ seen) (xs : List LLBC.RegionVar) :
    dedupRegionsAux seen (a :: xs) = dedupRegionsAux seen xs := by
  simp [dedupRegionsAux, ha]

private theorem dedupRegionsAux_cons_not_mem_n2 {seen : List LLBC.RegionVar} {a : LLBC.RegionVar}
    (ha : a ∉ seen) (xs : List LLBC.RegionVar) :
    dedupRegionsAux seen (a :: xs) = a :: dedupRegionsAux (a :: seen) xs := by
  simp [dedupRegionsAux, ha]

private theorem dedupRegionsAux_append_nested2 {tps : List TyParamDecl}
    {fnRegs : List LLBC.RegionVar} {θ : TySubst} (hval : ValidTySubstNested2 tps fnRegs θ) :
    ∀ (sub : List TyParamDecl) (seen : List LLBC.RegionVar),
      (∀ tp ∈ sub, tp ∈ tps) →
      (∀ tp ∈ sub, ∀ r ∈ (LLBCSharp.toSymbolicTy (θ tp.id)).allRegions, r ∉ seen) →
      (∀ tp₁ ∈ sub, ∀ tp₂ ∈ sub, tp₁.id ≠ tp₂.id →
        ∀ r ∈ (LLBCSharp.toSymbolicTy (θ tp₁.id)).allRegions,
          r ∉ (LLBCSharp.toSymbolicTy (θ tp₂.id)).allRegions) →
      (sub.map TyParamDecl.id).Nodup →
      dedupRegionsAux seen
        (sub.flatMap fun tp => (LLBCSharp.toSymbolicTy (θ tp.id)).allRegions) =
      sub.flatMap (tpNested2Regions θ)
  | [], _, _, _, _, _ => by simp [dedupRegionsAux]
  | tp :: sub, seen, hsub, hseen, hdisj, hnd => by
    have ⟨hnd_h, hnd_t⟩ := List.nodup_cons.mp hnd
    rw [List.flatMap_cons, List.flatMap_cons]
    have htp : tp ∈ tps := hsub tp List.mem_cons_self
    have hsub' : ∀ x ∈ sub, x ∈ tps := fun x hx => hsub x (List.mem_cons_of_mem _ hx)
    have hdisj' : ∀ tp₁ ∈ sub, ∀ tp₂ ∈ sub, tp₁.id ≠ tp₂.id →
        ∀ r ∈ (LLBCSharp.toSymbolicTy (θ tp₁.id)).allRegions,
          r ∉ (LLBCSharp.toSymbolicTy (θ tp₂.id)).allRegions :=
      fun tp₁ h1 tp₂ h2 hne r hr => hdisj tp₁ (List.mem_cons_of_mem _ h1) tp₂ (List.mem_cons_of_mem _ h2) hne r hr
    rcases tpNested2Regions_eq_of_valid hval htp with ⟨hb, hreg, _⟩ |
        ⟨ρ_out, τ_in, ρ_in, hτs, _, _, _, _, _, hself, hed, _, _, hreg, _⟩
    · have har : (LLBCSharp.toSymbolicTy (θ tp.id)).allRegions = [] :=
        SubstInitFinal.allRegions_ty_eq_nil_of_hasBorrows_false hb
      rw [har, hreg, List.nil_append, List.nil_append]
      exact dedupRegionsAux_append_nested2 hval sub seen hsub'
        (fun x hx r hr => hseen x (List.mem_cons_of_mem _ hx) r hr) hdisj' hnd_t
    · have har : (LLBCSharp.toSymbolicTy (θ tp.id)).allRegions = ρ_out :: τ_in.allRegions := by
        simp [hτs, LLBCSharp.Ty.allRegions]
      have hne_ri_ro : ρ_in ≠ ρ_out := fun h => by
        subst h
        have hc := (ValidTySubstNested2.nested2_containsRegion_iff hed (r := ρ_in)).mpr rfl
        rw [hself] at hc; cases hc
      have hro_not_seen : ρ_out ∉ seen :=
        hseen tp List.mem_cons_self ρ_out (by rw [har]; exact List.mem_cons_self)
      have hri_mem_in : ρ_in ∈ τ_in.allRegions :=
        (ValidTySubstNested2.nested2_mem_eraseDups_iff hed (r := ρ_in)).mpr rfl
      have hri_not_seen : ρ_in ∉ seen :=
        hseen tp List.mem_cons_self ρ_in (by rw [har]; exact List.mem_cons_of_mem _ hri_mem_in)
      have hall_in_eq : ∀ xs : List LLBC.RegionVar,
          (∀ r ∈ xs, r = ρ_in) →
          ∀ ys, ρ_in ∈ ρ_in :: seen →
          dedupRegionsAux (ρ_in :: ρ_out :: seen) (xs ++ ys) =
            dedupRegionsAux (ρ_in :: ρ_out :: seen) ys := by
        intro xs hxs ys hmem
        induction xs with
        | nil => rfl
        | cons x xs ihxs =>
          rcases hxs x List.mem_cons_self with rfl
          rw [List.cons_append, dedupRegionsAux_cons_mem_n2 (List.mem_cons_self)]
          exact ihxs (fun z hz => hxs z (List.mem_cons_of_mem _ hz))
      cases hτin : τ_in.allRegions with
      | nil =>
        rw [hτin] at hed; cases hed
      | cons r₀ rest =>
        have hr₀ : r₀ = ρ_in :=
          (ValidTySubstNested2.nested2_mem_eraseDups_iff hed (r := r₀)).mp (by rw [hτin]; exact List.mem_cons_self)
        rw [hr₀] at hτin
        rw [har, hτin, List.cons_append, List.cons_append,
          dedupRegionsAux_cons_not_mem_n2 hro_not_seen,
          dedupRegionsAux_cons_not_mem_n2 (by simp [hne_ri_ro, hri_not_seen])]
        have hrest_eq : ∀ r ∈ rest, r = ρ_in := fun r hr =>
          (ValidTySubstNested2.nested2_mem_eraseDups_iff hed (r := r)).mp
            (by rw [hτin]; exact List.mem_cons_of_mem _ hr)
        rw [hall_in_eq rest hrest_eq _ (List.mem_cons_self)]
        rw [hreg]
        congr 2
        apply dedupRegionsAux_append_nested2 hval sub (ρ_in :: ρ_out :: seen) hsub' _ hdisj' hnd_t
        intro x hx r hr hmem
        simp only [List.mem_cons] at hmem
        rcases hmem with rfl | hro | hmem
        · have hne : x.id ≠ tp.id := fun heq => by
            have := List.mem_map.mpr ⟨x, hx, heq⟩
            exact hnd_h this
          exact hdisj x (List.mem_cons_of_mem _ hx) tp List.mem_cons_self hne r hr
            (by rw [har]; exact List.mem_cons_of_mem _ hri_mem_in)
        · have hne : x.id ≠ tp.id := fun heq => by
            have := List.mem_map.mpr ⟨x, hx, heq⟩
            exact hnd_h this
          rw [hro] at hr
          exact hdisj x (List.mem_cons_of_mem _ hx) tp List.mem_cons_self hne ρ_out hr
            (by rw [har]; exact List.mem_cons_self)
        · exact hseen x (List.mem_cons_of_mem _ hx) r hr hmem

theorem instRegions_eq_nested2 {tps : List TyParamDecl} {fnRegs : List LLBC.RegionVar}
    {θ : TySubst} (hval : ValidTySubstNested2 tps fnRegs θ) (hnd : (tps.map TyParamDecl.id).Nodup) :
    instRegions tps fnRegs θ = fnRegs ++ tps.flatMap (tpNested2Regions θ) := by
  rw [instRegions_eq_of_not_containsStatic fnRegs θ (fun _ htp => hval.not_containsStatic htp)]
  congr 1
  exact dedupRegionsAux_append_nested2 hval tps fnRegs (fun _ h => h)
    (fun tp htp r hr => ValidTySubstNested2.disjoint_fnRegions hval htp hr)
    (fun tp₁ h₁ tp₂ h₂ hne r hr => ValidTySubstNested2.disjoint_params hval h₁ h₂ hne.symm hr)
    hnd

private theorem flatMap_tpNested2Regions_aux {tps_all : List TyParamDecl} {fnRegs : List LLBC.RegionVar}
    {θ : TySubst} (hval : ValidTySubstNested2 tps_all fnRegs θ)
    (himp : ∀ tp ∈ tps_all, tp.noBorrows = false → ∃ r_tp, tp.implicitRegion = some r_tp) :
    ∀ sub : List TyParamDecl, (∀ tp ∈ sub, tp ∈ tps_all) →
      sub.flatMap (tpNested2Regions θ) =
        (sub.filterMap fun tp => if tp.noBorrows then none else tp.implicitRegion.map (fun r => (tp, r))).flatMap
          (fun p => tpNested2Regions θ p.1)
  | [], _ => rfl
  | tp :: sub, hsub => by
    have htp : tp ∈ tps_all := hsub tp List.mem_cons_self
    have ih := flatMap_tpNested2Regions_aux hval himp sub (fun x hx => hsub x (List.mem_cons_of_mem _ hx))
    rw [List.flatMap_cons, List.filterMap_cons]
    rcases tpNested2Regions_eq_of_valid hval htp with ⟨_, hnil, _⟩ |
        ⟨_, _, _, hτs, _, _, _, _, _, _, _, _, _, hreg, _⟩
    · rw [hnil, List.nil_append]
      cases hnb : tp.noBorrows
      · obtain ⟨r_tp, hr⟩ := himp tp htp hnb
        simp only [Bool.false_eq_true, ↓reduceIte, hr, Option.map_some, List.flatMap_cons]
        rw [hnil, List.nil_append, ih]
      · simp [ih]
    · have hnb : tp.noBorrows = false := by
        cases hnb' : tp.noBorrows
        · rfl
        · have hf := ValidTySubstNested2.hasBorrows_false_of_noBorrows hval htp hnb'
          simp [hτs, LLBCSharp.Ty.hasBorrows] at hf
      obtain ⟨r_tp, hr⟩ := himp tp htp hnb
      simp only [hnb, Bool.false_eq_true, ↓reduceIte, hr, Option.map_some, List.flatMap_cons]
      rw [hreg, ih]

theorem flatMap_tpNested2Regions_eq_implicit {gfd : GFunDecl} {θ : TySubst}
    (hwf : FunDeclNested2SubstWF gfd θ) :
    gfd.tyParams.flatMap (tpNested2Regions θ) =
      gfd.implicitRegions.flatMap (fun p => tpNested2Regions θ p.1) :=
  flatMap_tpNested2Regions_aux hwf.1 hwf.2.2.1 gfd.tyParams (fun _ h => h)

private theorem flatMap_tpNested2InnerRegions_aux {tps_all : List TyParamDecl} {fnRegs : List LLBC.RegionVar}
    {θ : TySubst} (hval : ValidTySubstNested2 tps_all fnRegs θ)
    (himp : ∀ tp ∈ tps_all, tp.noBorrows = false → ∃ r_tp, tp.implicitRegion = some r_tp) :
    ∀ sub : List TyParamDecl, (∀ tp ∈ sub, tp ∈ tps_all) →
      sub.flatMap (tpNested2InnerRegions θ) =
        (sub.filterMap fun tp => if tp.noBorrows then none else tp.implicitRegion.map (fun r => (tp, r))).flatMap
          (fun p => tpNested2InnerRegions θ p.1)
  | [], _ => rfl
  | tp :: sub, hsub => by
    have htp : tp ∈ tps_all := hsub tp List.mem_cons_self
    have ih := flatMap_tpNested2InnerRegions_aux hval himp sub (fun x hx => hsub x (List.mem_cons_of_mem _ hx))
    rw [List.flatMap_cons, List.filterMap_cons]
    rcases tpNested2Regions_eq_of_valid hval htp with ⟨_, _, hnil⟩ |
        ⟨_, _, _, hτs, _, _, _, _, _, _, _, _, _, _, hreg⟩
    · rw [hnil, List.nil_append]
      cases hnb : tp.noBorrows
      · obtain ⟨r_tp, hr⟩ := himp tp htp hnb
        simp only [Bool.false_eq_true, ↓reduceIte, hr, Option.map_some, List.flatMap_cons]
        rw [hnil, List.nil_append, ih]
      · simp [ih]
    · have hnb : tp.noBorrows = false := by
        cases hnb' : tp.noBorrows
        · rfl
        · have hf := ValidTySubstNested2.hasBorrows_false_of_noBorrows hval htp hnb'
          simp [hτs, LLBCSharp.Ty.hasBorrows] at hf
      obtain ⟨r_tp, hr⟩ := himp tp htp hnb
      simp only [hnb, Bool.false_eq_true, ↓reduceIte, hr, Option.map_some, List.flatMap_cons]
      rw [hreg, ih]

theorem flatMap_tpNested2InnerRegions_eq_implicit {gfd : GFunDecl} {θ : TySubst}
    (hwf : FunDeclNested2SubstWF gfd θ) :
    gfd.tyParams.flatMap (tpNested2InnerRegions θ) =
      gfd.implicitRegions.flatMap (fun p => tpNested2InnerRegions θ p.1) :=
  flatMap_tpNested2InnerRegions_aux hwf.1 hwf.2.2.1 gfd.tyParams (fun _ h => h)

theorem tp_hasBorrows_of_tpIsNested2 {tps : List TyParamDecl} {fnRegs : List LLBC.RegionVar}
    {θ : TySubst} (hval : ValidTySubstNested2 tps fnRegs θ) {tp : TyParamDecl} (htp : tp ∈ tps)
    (hn : tpIsNested2 θ tp = true) :
    ∃ ρ_out τ_in ρ_in,
      LLBCSharp.toSymbolicTy (θ tp.id) = .refMut ρ_out τ_in ∧
      τ_in.hasBorrows = true ∧ τ_in.flatMut = true ∧ τ_in.isFlatSymForget = true ∧
      τ_in.noRefInRef = true ∧ τ_in.noRawPtrRegions = true ∧
      τ_in.containsRegion ρ_out = false ∧ τ_in.allRegions.eraseDups = [ρ_in] ∧
      τ_in.nestedPairCleanAt ρ_in = true ∧
      LLBCSharp.giveBackDataTy? [ρ_in] τ_in = some (LLBCSharp.eraseTyData τ_in) ∧
      tpNested2Regions θ tp = [ρ_out, ρ_in] ∧
      tpNested2InnerRegions θ tp = [ρ_in] := by
  rcases tpNested2Regions_eq_of_valid hval htp with ⟨hb, _⟩ | hres
  · exfalso
    cases hτs : LLBCSharp.toSymbolicTy (θ tp.id) with
    | refMut ρ_out τ_in =>
      simp [tpIsNested2, hτs] at hn
      rw [hτs] at hb
      simp [LLBCSharp.Ty.hasBorrows] at hb
    | _ => simp [tpIsNested2, hτs] at hn
  · exact hres

mutual
private theorem tyList_containsRegion_false_of_hasBorrows_false
    (τs : LLBC.TyList) (hb : τs.hasBorrows = false) (r : LLBC.RegionVar) :
    τs.containsRegion r = false := by
  cases τs with
  | nil => rfl
  | cons τ τs =>
    simp only [LLBC.TyList.hasBorrows, Bool.or_eq_false_iff] at hb
    simp [LLBC.TyList.containsRegion, containsRegion_false_of_hasBorrows_false_llbc τ hb.1 r,
      tyList_containsRegion_false_of_hasBorrows_false τs hb.2 r]
termination_by sizeOf τs

private theorem containsRegion_false_of_hasBorrows_false_llbc
    (τ : LLBC.Ty) (hb : τ.hasBorrows = false) (r : LLBC.RegionVar) :
    τ.containsRegion r = false := by
  cases τ with
  | bool | int | unit | rawPtr _ => rfl
  | pair a b =>
    simp only [LLBC.Ty.hasBorrows, Bool.or_eq_false_iff] at hb
    simp [LLBC.Ty.containsRegion, containsRegion_false_of_hasBorrows_false_llbc a hb.1 r,
      containsRegion_false_of_hasBorrows_false_llbc b hb.2 r]
  | sum a b =>
    simp only [LLBC.Ty.hasBorrows, Bool.or_eq_false_iff] at hb
    simp [LLBC.Ty.containsRegion, containsRegion_false_of_hasBorrows_false_llbc a hb.1 r,
      containsRegion_false_of_hasBorrows_false_llbc b hb.2 r]
  | unsafeCell a =>
    simp only [LLBC.Ty.hasBorrows] at hb
    exact containsRegion_false_of_hasBorrows_false_llbc a hb r
  | ref _ _ | refMut _ _ => cases hb
  | adt s =>
    cases s with
    | mk nm args szm1 m fl rs bms =>
      simp only [LLBC.Ty.hasBorrows, LLBC.AdtSpec.hasBorrows_eq, Bool.or_eq_false_iff,
        Bool.not_eq_false'] at hb
      cases rs with
      | nil =>
        have htl := tyList_containsRegion_false_of_hasBorrows_false args hb.2 r
        simpa [LLBC.Ty.containsRegion, LLBC.AdtSpec.containsRegion] using htl
      | cons _ _ =>
        simp [LLBC.AdtSpec.regionArgs] at hb
termination_by sizeOf τ
end

private theorem containsRegion_false_of_hasBorrows_false :
    ∀ {τs : LLBCSharp.Ty}, τs.hasBorrows = false → ∀ r, τs.containsRegion r = false
  | .bool, _, _ | .int, _, _ | .unit, _, _ | .rawPtr _, _, _ => rfl
  | .pair a b, hb, r | .sum a b, hb, r => by
    simp only [LLBCSharp.Ty.hasBorrows, Bool.or_eq_false_iff] at hb
    simp [LLBCSharp.Ty.containsRegion, containsRegion_false_of_hasBorrows_false hb.1 r,
      containsRegion_false_of_hasBorrows_false hb.2 r]
  | .unsafeCell a, hb, r => by
    simp only [LLBCSharp.Ty.hasBorrows] at hb
    exact containsRegion_false_of_hasBorrows_false hb r
  | .adt s, hb, r => by
    simp only [LLBCSharp.Ty.hasBorrows, LLBC.AdtSpec.hasBorrows_eq, Bool.or_eq_false_iff] at hb
    have har : s.regionArgs = [] := by
      cases h : s.regionArgs with
      | nil => rfl
      | cons _ _ => simp [h] at hb
    simp [LLBCSharp.Ty.containsRegion, har,
      tyList_containsRegion_false_of_hasBorrows_false s.typeArgs hb.2 r]

private theorem collectNestedOuterRegions_eq_nil_of_hasBorrows_false
    {τs : LLBCSharp.Ty} (hb : τs.hasBorrows = false) (r : LLBC.RegionVar) :
    τs.collectNestedOuterRegions r = [] := by
  induction τs with
  | bool | int | unit | rawPtr _ | adt _ => rfl
  | pair a b iha ihb =>
    simp only [LLBCSharp.Ty.hasBorrows, Bool.or_eq_false_iff] at hb
    simp [LLBCSharp.Ty.collectNestedOuterRegions, iha hb.1, ihb hb.2]
  | sum a b iha ihb =>
    simp only [LLBCSharp.Ty.hasBorrows, Bool.or_eq_false_iff] at hb
    simp [LLBCSharp.Ty.collectNestedOuterRegions, iha hb.1, ihb hb.2]
  | unsafeCell a iha =>
    simp only [LLBCSharp.Ty.hasBorrows] at hb
    exact iha hb
  | ref _ _ | refMut _ _ => cases hb

private theorem collectNestedOuterRegions_refMut_flat_of_hasBorrows_false
    {ρ : LLBC.RegionVar} {τ : LLBCSharp.Ty} (hb : τ.hasBorrows = false) (r : LLBC.RegionVar) :
    (LLBCSharp.Ty.refMut ρ τ).collectNestedOuterRegions r = [] := by
  have hcr : τ.containsRegion r = false := containsRegion_false_of_hasBorrows_false hb r
  have hrec := collectNestedOuterRegions_eq_nil_of_hasBorrows_false hb r
  simp [LLBCSharp.Ty.collectNestedOuterRegions, hcr, hrec]

private theorem collectNestedOuterRegions_eq_nil_of_noBorrowTvar_noExp {tps : List TyParamDecl}
    {fnRegs : List LLBC.RegionVar} {θ : TySubst} (hval : ValidTySubstNested2 tps fnRegs θ) :
    ∀ (τ : GTy),
      tvarIn tps τ = true →
      noBorrowTvarIn tps τ = true →
      noExplicitNestedMut tps τ = true →
      ∀ r, (LLBCSharp.toSymbolicTy (substGTy θ τ)).collectNestedOuterRegions r = [] := by
  intro τ htin hnbt hne r
  induction τ with
  | bool | int | unit => rfl
  | pair τ₀ τ₁ ih₀ ih₁ =>
    simp only [tvarIn, noBorrowTvarIn, noExplicitNestedMut, Bool.and_eq_true] at htin hnbt hne
    simp only [substGTy, LLBCSharp.toSymbolicTy, LLBCSharp.Ty.collectNestedOuterRegions,
      ih₀ htin.1 hnbt.1 hne.1, ih₁ htin.2 hnbt.2 hne.2, List.append_nil, List.eraseDups_nil]
  | sum τ₀ τ₁ ih₀ ih₁ =>
    simp only [tvarIn, noBorrowTvarIn, noExplicitNestedMut, Bool.and_eq_true] at htin hnbt hne
    simp only [substGTy, LLBCSharp.toSymbolicTy, LLBCSharp.Ty.collectNestedOuterRegions,
      ih₀ htin.1 hnbt.1 hne.1, ih₁ htin.2 hnbt.2 hne.2, List.append_nil, List.eraseDups_nil]
  | ref _ τ' ih | unsafeCell τ' ih =>
    simp only [tvarIn, noBorrowTvarIn, noExplicitNestedMut] at htin hnbt hne
    exact ih htin hnbt hne
  | rawPtr τ' _ =>
    simp only [substGTy, LLBCSharp.toSymbolicTy, LLBCSharp.Ty.collectNestedOuterRegions]
  | refMut ρ τ_in _ =>
    simp only [tvarIn, noBorrowTvarIn, noExplicitNestedMut, Bool.and_eq_true,
      Bool.not_eq_true'] at htin hnbt hne
    have hb : (substGTySym θ τ_in).hasBorrows = false :=
      substGTySym_hasBorrows_false_of_hasBorrowsOf_false_nested2 hval hne.1
    change (LLBCSharp.Ty.refMut ρ (substGTySym θ τ_in)).collectNestedOuterRegions r = []
    exact collectNestedOuterRegions_refMut_flat_of_hasBorrows_false hb r
  | adt s =>
    simp [substGTy, LLBCSharp.toSymbolicTy, LLBCSharp.Ty.collectNestedOuterRegions]
  | tvar α =>
    simp only [noBorrowTvarIn] at hnbt
    cases hf : tps.find? (·.id == α) with
    | none => rw [hf] at hnbt; cases hnbt
    | some tp =>
      rw [hf] at hnbt
      have htp := List.mem_of_find?_eq_some hf
      have hid : tp.id = α := beq_iff_eq.mp (List.find?_some (p := fun x : TyParamDecl => x.id == α) hf)
      subst hid
      have hb : (LLBCSharp.toSymbolicTy (θ tp.id)).hasBorrows = false :=
        ValidTySubstNested2.hasBorrows_false_of_noBorrows hval htp hnbt
      exact collectNestedOuterRegions_eq_nil_of_hasBorrows_false hb r

private theorem collectNestedOuterRegions_refMut_nested2
    {ρ_out : LLBC.RegionVar} {τ_in : LLBCSharp.Ty} {ρ_in r : LLBC.RegionVar}
    (hbor : τ_in.hasBorrows = true) (hflat : τ_in.flatMut = true)
    (hself : τ_in.containsRegion ρ_out = false)
    (hed : τ_in.allRegions.eraseDups = [ρ_in]) :
    (LLBCSharp.Ty.refMut ρ_out τ_in).collectNestedOuterRegions r =
      if r == ρ_in then [ρ_out] else [] := by
  have hrec : τ_in.collectNestedOuterRegions r = [] := by
    have hel : ∀ (τ₀ : LLBCSharp.Ty), τ₀.flatMut = true → τ₀.collectNestedOuterRegions r = [] := by
      intro τ₀
      induction τ₀ with
      | bool | int | unit | rawPtr _ | adt _ => intro _; rfl
      | pair a b iha ihb =>
        intro h; simp only [LLBCSharp.Ty.flatMut, Bool.and_eq_true] at h
        simp [LLBCSharp.Ty.collectNestedOuterRegions, iha h.1, ihb h.2]
      | sum a b iha ihb =>
        intro h; simp only [LLBCSharp.Ty.flatMut, Bool.and_eq_true] at h
        simp [LLBCSharp.Ty.collectNestedOuterRegions, iha h.1, ihb h.2]
      | ref _ a iha =>
        intro h; exact iha h
      | refMut _ τ' =>
        intro h
        simp only [LLBCSharp.Ty.flatMut, Bool.not_eq_true'] at h
        exact collectNestedOuterRegions_refMut_flat_of_hasBorrows_false h r
      | unsafeCell τ' =>
        intro h
        simp only [LLBCSharp.Ty.flatMut, Bool.not_eq_true'] at h
        exact collectNestedOuterRegions_eq_nil_of_hasBorrows_false h r
    exact hel τ_in hflat
  dsimp only [LLBCSharp.Ty.collectNestedOuterRegions]
  rw [hrec]
  by_cases hr : r == ρ_in
  · have heq : r = ρ_in := beq_iff_eq.mp hr
    subst heq
    have hne : ρ_out ≠ r := fun h => by
      have hc := (ValidTySubstNested2.nested2_containsRegion_iff hed (r := r)).mpr rfl
      rw [← h, hself] at hc; cases hc
    have hcr : τ_in.containsRegion r = true :=
      (ValidTySubstNested2.nested2_containsRegion_iff hed (r := r)).mpr rfl
    simp [hne, hbor, hflat, hcr]; rfl
  · have hcr : τ_in.containsRegion r = false := by
      rw [Bool.eq_false_iff]
      intro hc
      have heq := (ValidTySubstNested2.nested2_containsRegion_iff hed (r := r)).mp hc
      exact hr (beq_iff_eq.mpr heq)
    simp [hcr, hr]

private theorem collectNestedOuterRegions_topOrPair_subset {tps : List TyParamDecl}
    {fnRegs : List LLBC.RegionVar} {θ : TySubst}
    (hval : ValidTySubstNested2 tps fnRegs θ) :
    ∀ (τ : GTy),
      tvarIn tps τ = true →
      tvarTopOrPairOnly tps τ = true →
      noExplicitNestedMut tps τ = true →
      ∀ (r ρ : LLBC.RegionVar),
        ρ ∈ (LLBCSharp.toSymbolicTy (substGTy θ τ)).collectNestedOuterRegions r →
        ∃ tp ∈ tps, ∃ τ_in ρ_in,
          LLBCSharp.toSymbolicTy (θ tp.id) = .refMut ρ τ_in ∧
          τ_in.hasBorrows = true ∧ τ_in.allRegions.eraseDups = [ρ_in] ∧ r = ρ_in ∧
          τ.containsTvar tp.id = true := by
  intro τ htin htop hne r ρ hmem
  induction τ with
  | pair τ₀ τ₁ ih₀ ih₁ =>
    simp only [tvarIn, tvarTopOrPairOnly, noExplicitNestedMut, Bool.and_eq_true] at htin htop hne
    simp only [substGTy, LLBCSharp.toSymbolicTy, LLBCSharp.Ty.collectNestedOuterRegions] at hmem
    rw [List.mem_eraseDups, List.mem_append] at hmem
    rcases hmem with h₀ | h₁
    · obtain ⟨tp, htp, τ_in, ρ_in, hτs, hbor, hed, hr, hct⟩ := ih₀ htin.1 htop.1 hne.1 h₀
      exact ⟨tp, htp, τ_in, ρ_in, hτs, hbor, hed, hr, by simp [GTy.containsTvar, hct]⟩
    · obtain ⟨tp, htp, τ_in, ρ_in, hτs, hbor, hed, hr, hct⟩ := ih₁ htin.2 htop.2 hne.2 h₁
      exact ⟨tp, htp, τ_in, ρ_in, hτs, hbor, hed, hr, by simp [GTy.containsTvar, hct]⟩
  | tvar α =>
    simp only [tvarIn, List.any_eq_true, beq_iff_eq] at htin
    obtain ⟨tp, htp, rfl⟩ := htin
    rcases tpNested2Regions_eq_of_valid hval htp with ⟨hb, _⟩ |
        ⟨ρ_out, τ_in, ρ_in, hτs, hbor, hflat, _, _, _, hself, hed, _, _, _⟩
    · change ρ ∈ (LLBCSharp.toSymbolicTy (θ tp.id)).collectNestedOuterRegions r at hmem
      rw [collectNestedOuterRegions_eq_nil_of_hasBorrows_false hb r] at hmem
      cases hmem
    · change ρ ∈ (LLBCSharp.toSymbolicTy (θ tp.id)).collectNestedOuterRegions r at hmem
      rw [hτs, collectNestedOuterRegions_refMut_nested2 hbor hflat hself hed] at hmem
      split at hmem
      · rename_i hr
        simp only [List.mem_singleton] at hmem
        subst hmem
        exact ⟨tp, htp, τ_in, ρ_in, hτs, hbor, hed, beq_iff_eq.mp hr, by simp [GTy.containsTvar]⟩
      · cases hmem
  | bool | int | unit | sum _ _ | ref _ _ | refMut _ _ | rawPtr _ | unsafeCell _ | adt _ =>
    simp only [tvarTopOrPairOnly] at htop
    have hemp := collectNestedOuterRegions_eq_nil_of_noBorrowTvar_noExp hval _ htin htop hne r
    rw [hemp] at hmem
    cases hmem

theorem find?_id_eq_some_of_nodup :
    ∀ {tps : List TyParamDecl}, (tps.map TyParamDecl.id).Nodup →
      ∀ {tp : TyParamDecl}, tp ∈ tps → tps.find? (·.id == tp.id) = some tp
  | [], _, _, h => by cases h
  | x :: xs, hnd, tp, hmem => by
    rw [List.map_cons, List.nodup_cons] at hnd
    simp only [List.find?]
    rcases List.mem_cons.mp hmem with rfl | htail
    · simp
    · have hne : (x.id == tp.id) = false := beq_false_of_ne fun heq =>
        hnd.1 (heq ▸ List.mem_map.mpr ⟨tp, htail, rfl⟩)
      rw [hne]
      exact find?_id_eq_some_of_nodup hnd.2 htail

mutual
private theorem containsTvarList_false_of_noBorrowTvarInList {tps : List TyParamDecl} {tp : TyParamDecl}
    (htp : tp ∈ tps) (hnd : (tps.map TyParamDecl.id).Nodup) (hnb : tp.noBorrows = false) :
    ∀ τs : GTyList, noBorrowTvarInList tps τs = true → τs.containsTvar tp.id = false
  | .nil, _ => rfl
  | .cons a τs, h => by
    simp only [noBorrowTvarInList, Bool.and_eq_true] at h
    simp [GTyList.containsTvar, containsTvar_false_of_noBorrowTvarIn htp hnd hnb a h.1,
      containsTvarList_false_of_noBorrowTvarInList htp hnd hnb τs h.2]

private theorem containsTvarAdt_false_of_noBorrowTvarInAdt {tps : List TyParamDecl} {tp : TyParamDecl}
    (htp : tp ∈ tps) (hnd : (tps.map TyParamDecl.id).Nodup) (hnb : tp.noBorrows = false) :
    ∀ s : GAdtSpec, noBorrowTvarInAdt tps s = true → s.containsTvar tp.id = false
  | .mk _ args _ _ _ _ _ _ _ _, h => by
    simp only [noBorrowTvarInAdt] at h
    exact containsTvarList_false_of_noBorrowTvarInList htp hnd hnb args h

private theorem containsTvar_false_of_noBorrowTvarIn {tps : List TyParamDecl} {tp : TyParamDecl}
    (htp : tp ∈ tps) (hnd : (tps.map TyParamDecl.id).Nodup) (hnb : tp.noBorrows = false) :
    ∀ τ : GTy, noBorrowTvarIn tps τ = true → τ.containsTvar tp.id = false
  | .bool, _ | .int, _ | .unit, _ => rfl
  | .pair a b, h | .sum a b, h => by
    simp only [noBorrowTvarIn, Bool.and_eq_true] at h
    simp [GTy.containsTvar, containsTvar_false_of_noBorrowTvarIn htp hnd hnb a h.1,
      containsTvar_false_of_noBorrowTvarIn htp hnd hnb b h.2]
  | .ref _ a, h | .refMut _ a, h | .rawPtr a, h | .unsafeCell a, h => by
    simp only [noBorrowTvarIn] at h
    exact containsTvar_false_of_noBorrowTvarIn htp hnd hnb a h
  | .adt s, h => by
    simp only [noBorrowTvarIn] at h
    exact containsTvarAdt_false_of_noBorrowTvarInAdt htp hnd hnb s h
  | .tvar α, h => by
    by_cases heq : tp.id == α
    · have hid : α = tp.id := (beq_iff_eq.mp heq).symm
      subst hid
      simp only [noBorrowTvarIn] at h
      rw [find?_id_eq_some_of_nodup hnd htp] at h
      cases hnb.symm.trans h
    · simp [GTy.containsTvar, heq]
end

private theorem mem_collectNestedOuterRegions_of_containsTvar {tps : List TyParamDecl}
    {θ : TySubst} (hnd : (tps.map TyParamDecl.id).Nodup)
    {tp : TyParamDecl} (htp : tp ∈ tps) (hnb : tp.noBorrows = false)
    {ρ_out : LLBC.RegionVar} {τ_in : LLBCSharp.Ty} {ρ_in : LLBC.RegionVar}
    (hτs : LLBCSharp.toSymbolicTy (θ tp.id) = .refMut ρ_out τ_in)
    (hbor : τ_in.hasBorrows = true) (hflat : τ_in.flatMut = true)
    (hself : τ_in.containsRegion ρ_out = false) (hed : τ_in.allRegions.eraseDups = [ρ_in]) :
    ∀ τ : GTy,
      tvarTopOrPairOnly tps τ = true →
      τ.containsTvar tp.id = true →
      ρ_out ∈ (LLBCSharp.toSymbolicTy (substGTy θ τ)).collectNestedOuterRegions ρ_in := by
  intro τ htop hct
  induction τ with
  | pair τ₀ τ₁ ih₀ ih₁ =>
    simp only [tvarTopOrPairOnly, Bool.and_eq_true] at htop
    simp only [GTy.containsTvar, Bool.or_eq_true] at hct
    simp only [substGTy, LLBCSharp.toSymbolicTy, LLBCSharp.Ty.collectNestedOuterRegions]
    rw [List.mem_eraseDups, List.mem_append]
    rcases hct with h₀ | h₁
    · exact .inl (ih₀ htop.1 h₀)
    · exact .inr (ih₁ htop.2 h₁)
  | tvar α =>
    simp only [GTy.containsTvar, beq_iff_eq] at hct
    rw [← hct]
    change ρ_out ∈ (LLBCSharp.toSymbolicTy (θ tp.id)).collectNestedOuterRegions ρ_in
    rw [hτs, collectNestedOuterRegions_refMut_nested2 hbor hflat hself hed]
    simp
  | bool | int | unit | sum _ _ | ref _ _ | refMut _ _ | rawPtr _ | unsafeCell _ | adt _ =>
    simp only [tvarTopOrPairOnly] at htop
    have hf := containsTvar_false_of_noBorrowTvarIn htp hnd hnb _ htop
    cases hf.symm.trans hct

theorem fd_outerRegionsOfInner_eq_nested2 {gfd : GFunDecl} {θ : TySubst}
    (hwf : FunDeclNested2SubstWF gfd θ) :
    let fd := (substGFunDecl θ gfd).toSymbolicFunDecl
    ∀ r : LLBC.RegionVar,
      fd.outerRegionsOfInner r =
        match gfd.tyParams.find? (fun tp =>
            match LLBCSharp.toSymbolicTy (θ tp.id) with
            | .refMut _ τ_in => τ_in.hasBorrows && (τ_in.allRegions.eraseDups == [r])
            | _ => false) with
        | some tp =>
          match LLBCSharp.toSymbolicTy (θ tp.id) with
          | .refMut ρ_out _ => [ρ_out]
          | _ => []
        | none => [] := by
  intro fd r
  rcases hwf with ⟨hval, hnd_id, himp, _, _, _, hparT, hretT, _, _, hparTop, hretTop,
    hparNM, hretNM, _, _, hused, _, _, _, _, _⟩
  have hmem_iff : ∀ ρ, ρ ∈ fd.outerRegionsOfInner r ↔
      ∃ tp ∈ gfd.tyParams, ∃ τ_in ρ_in,
        LLBCSharp.toSymbolicTy (θ tp.id) = .refMut ρ τ_in ∧
        τ_in.hasBorrows = true ∧ τ_in.allRegions.eraseDups = [ρ_in] ∧ r = ρ_in := by
    intro ρ
    simp only [fd, LLBCSharp.FunDecl.outerRegionsOfInner, LLBCSharp.outerRegionsOfInner,
      SubstInitFinal.toSymbolicFunDecl_substGFunDecl_params,
      SubstInitFinal.toSymbolicFunDecl_substGFunDecl_retTy,
      List.mem_eraseDups, List.mem_append, List.mem_flatMap, List.mem_map, Prod.exists]
    constructor
    · rintro (⟨_, _, ⟨x, τ, hx, hpair⟩, hmem⟩ | hmem)
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hpair
        obtain ⟨tp, htp, τ_in, ρ_in, hτs, hbor, hed, hr, _⟩ :=
          collectNestedOuterRegions_topOrPair_subset hval τ (hparT (x, τ) hx) (hparTop (x, τ) hx)
            (hparNM (x, τ) hx) r ρ hmem
        exact ⟨tp, htp, τ_in, ρ_in, hτs, hbor, hed, hr⟩
      · obtain ⟨tp, htp, τ_in, ρ_in, hτs, hbor, hed, hr, _⟩ :=
          collectNestedOuterRegions_topOrPair_subset hval gfd.retTy hretT hretTop hretNM r ρ hmem
        exact ⟨tp, htp, τ_in, ρ_in, hτs, hbor, hed, hr⟩
    · rintro ⟨tp, htp, τ_in, ρ_in, hτs, hbor, hed, rfl⟩
      rcases tp_hasBorrows_of_tpIsNested2 hval htp (by simp [tpIsNested2, hτs, hbor]) with
        ⟨ρ', τ_in', ρ_in', hτs', _, hflat, _, _, _, hself, hed', _, _, _, _⟩
      rw [hτs] at hτs'; cases hτs'
      rw [hed] at hed'; cases hed'
      have hnb : tp.noBorrows = false := by
        cases h : tp.noBorrows
        · rfl
        · have hf := ValidTySubstNested2.hasBorrows_false_of_noBorrows hval htp h
          rw [hτs] at hf; simp [LLBCSharp.Ty.hasBorrows] at hf
      have hu := hused tp htp hnb (by rw [hτs]; exact rfl)
      simp only [Bool.or_eq_true, List.any_eq_true] at hu
      rcases hu with ⟨⟨x, τ⟩, hx, hct⟩ | hct
      · left
        refine ⟨x, substGTySym θ τ, ⟨x, τ, hx, rfl⟩, ?_⟩
        exact mem_collectNestedOuterRegions_of_containsTvar hnd_id htp hnb hτs hbor hflat hself hed
          τ (hparTop (x, τ) hx) hct
      · right
        exact mem_collectNestedOuterRegions_of_containsTvar hnd_id htp hnb hτs hbor hflat hself hed
          gfd.retTy hretTop hct
  have hnd : fd.outerRegionsOfInner r |>.Nodup :=
    Generic.nodup_eraseDups _
  cases hf : gfd.tyParams.find? (fun tp =>
      match LLBCSharp.toSymbolicTy (θ tp.id) with
      | .refMut _ τ_in => τ_in.hasBorrows && (τ_in.allRegions.eraseDups == [r])
      | _ => false) with
  | none =>
    rw [List.eq_nil_iff_forall_not_mem]
    intro ρ hmem
    obtain ⟨tp, htp, τ_in, ρ_in, hτs, hbor, hed, hr⟩ := (hmem_iff ρ).mp hmem
    subst hr
    have hsat := List.find?_eq_none.mp hf tp htp
    simp [hτs, hbor, hed] at hsat
  | some tp =>
    have htp := List.mem_of_find?_eq_some hf
    have hsat := List.find?_some (p := fun tp : TyParamDecl =>
      match LLBCSharp.toSymbolicTy (θ tp.id) with
      | .refMut _ τ_in => τ_in.hasBorrows && (τ_in.allRegions.eraseDups == [r])
      | _ => false) hf
    rcases ValidTySubstNested2.shape_cases hval htp with ⟨hb, _⟩ |
        ⟨ρ_out, τ_in, ρ_in, hτs, hbor, _, _, _, _, _, hed, _, _⟩
    · cases hτs : LLBCSharp.toSymbolicTy (θ tp.id) with
      | refMut ρ_out τ_in =>
        rw [hτs] at hb; simp [LLBCSharp.Ty.hasBorrows] at hb
      | _ => simp [hτs] at hsat
    · dsimp only
      rw [hτs] at hsat ⊢
      simp only [hbor, Bool.true_and, beq_iff_eq, hed, List.singleton_inj] at hsat
      subst hsat
      have huniq : ∀ ρ, ρ ∈ fd.outerRegionsOfInner ρ_in ↔ ρ = ρ_out := by
        intro ρ
        rw [hmem_iff ρ]
        constructor
        · rintro ⟨tp', htp', τ_in', ρ_in', hτs', hbor', hed', hr'⟩
          by_cases heq : tp'.id = tp.id
          · rw [heq, hτs] at hτs'; cases hτs'; rfl
          · exfalso
            have hm₁ : ρ_in ∈ (LLBCSharp.toSymbolicTy (θ tp.id)).allRegions := by
              rw [hτs, LLBCSharp.Ty.allRegions]
              exact List.mem_cons_of_mem _ ((ValidTySubstNested2.nested2_mem_eraseDups_iff hed (r := ρ_in)).mpr rfl)
            have hm₂ : ρ_in ∈ (LLBCSharp.toSymbolicTy (θ tp'.id)).allRegions := by
              rw [hτs', LLBCSharp.Ty.allRegions, hr']
              exact List.mem_cons_of_mem _ ((ValidTySubstNested2.nested2_mem_eraseDups_iff hed' (r := ρ_in')).mpr rfl)
            exact ValidTySubstNested2.disjoint_params hval htp htp' heq hm₁ hm₂
        · rintro rfl
          exact ⟨tp, htp, τ_in, ρ_in, hτs, hbor, hed, rfl⟩
      cases hl : fd.outerRegionsOfInner ρ_in with
      | nil =>
        have hfalse := (huniq ρ_out).mpr rfl
        rw [hl] at hfalse; cases hfalse
      | cons a rest =>
        have ha : a = ρ_out := (huniq a).mp (by rw [hl]; exact List.mem_cons_self)
        subst ha
        have hrest : rest = [] := by
          cases rest with
          | nil => rfl
          | cons b tl =>
            have hb : b = a := (huniq b).mp (by rw [hl]; exact List.mem_cons_of_mem _ List.mem_cons_self)
            rw [hl, hb, List.nodup_cons] at hnd
            exact absurd List.mem_cons_self hnd.1
        rw [hrest]

theorem fd_nestedInnerRegions_eq_nested2 {gfd : GFunDecl} {θ : TySubst}
    (hwf : FunDeclNested2SubstWF gfd θ) :
    (substGFunDecl θ gfd).toSymbolicFunDecl.nestedInnerRegions =
      gfd.tyParams.flatMap (tpNested2InnerRegions θ) := by
  let fd := (substGFunDecl θ gfd).toSymbolicFunDecl
  have hval := hwf.1
  have hnd := hwf.2.1
  have hreg_eq : fd.regions = gfd.regions ++ gfd.tyParams.flatMap (tpNested2Regions θ) := by
    change instRegions gfd.tyParams gfd.regions θ = _
    exact instRegions_eq_nested2 hval hnd
  have hout := fd_outerRegionsOfInner_eq_nested2 hwf
  have hfilter : ∀ r, LLBCSharp.isNestedInnerRegion fd.params fd.retTy r =
      (gfd.tyParams.any fun tp => match LLBCSharp.toSymbolicTy (θ tp.id) with
        | .refMut _ τ_in => τ_in.hasBorrows && (τ_in.allRegions.eraseDups == [r])
        | _ => false) := by
    intro r
    dsimp only [LLBCSharp.isNestedInnerRegion]
    have h' : fd.outerRegionsOfInner r = LLBCSharp.outerRegionsOfInner fd.params fd.retTy r := rfl
    rw [← h', hout r]
    cases hf : gfd.tyParams.find? (fun tp => match LLBCSharp.toSymbolicTy (θ tp.id) with
        | .refMut _ τ_in => τ_in.hasBorrows && (τ_in.allRegions.eraseDups == [r])
        | _ => false) with
    | none =>
      have hfalse : (gfd.tyParams.any fun tp => match LLBCSharp.toSymbolicTy (θ tp.id) with
          | .refMut _ τ_in => τ_in.hasBorrows && (τ_in.allRegions.eraseDups == [r])
          | _ => false) = false := by
        rw [Bool.eq_false_iff]
        intro hmem
        rw [List.any_eq_true] at hmem
        obtain ⟨tp, htp, hp⟩ := hmem
        exact List.find?_eq_none.mp hf tp htp hp
      rw [hfalse]
      rfl
    | some tp =>
      have htp := List.mem_of_find?_eq_some hf
      have hp := List.find?_some (p := fun tp : TyParamDecl => match LLBCSharp.toSymbolicTy (θ tp.id) with
        | .refMut _ τ_in => τ_in.hasBorrows && (τ_in.allRegions.eraseDups == [r])
        | _ => false) hf
      have hany : (gfd.tyParams.any fun tp => match LLBCSharp.toSymbolicTy (θ tp.id) with
          | .refMut _ τ_in => τ_in.hasBorrows && (τ_in.allRegions.eraseDups == [r])
          | _ => false) = true := List.any_eq_true.mpr ⟨tp, htp, hp⟩
      rw [hany]
      cases hτs : LLBCSharp.toSymbolicTy (θ tp.id) with
      | refMut _ _ => simp [hτs]
      | _ => simp [hτs] at hp
  dsimp only [LLBCSharp.FunDecl.nestedInnerRegions]
  rw [show (fun ρ => LLBCSharp.isNestedInnerRegion fd.params fd.retTy ρ) =
    (fun ρ => gfd.tyParams.any fun tp => match LLBCSharp.toSymbolicTy (θ tp.id) with
      | .refMut _ τ_in => τ_in.hasBorrows && (τ_in.allRegions.eraseDups == [ρ])
      | _ => false) from funext hfilter]
  rw [hreg_eq, List.filter_append]
  have hfn : gfd.regions.filter (fun ρ => gfd.tyParams.any fun tp =>
      match LLBCSharp.toSymbolicTy (θ tp.id) with
      | .refMut _ τ_in => τ_in.hasBorrows && (τ_in.allRegions.eraseDups == [ρ])
      | _ => false) = [] := by
    rw [List.filter_eq_nil_iff]
    intro ρ hρ hmem
    simp only [List.any_eq_true] at hmem
    obtain ⟨tp, htp, hp⟩ := hmem
    cases hτs : LLBCSharp.toSymbolicTy (θ tp.id) with
    | refMut ρ_out τ_in =>
      rw [hτs] at hp
      simp only [Bool.and_eq_true, beq_iff_eq] at hp
      have hm : ρ ∈ (LLBCSharp.toSymbolicTy (θ tp.id)).allRegions := by
        rw [hτs, LLBCSharp.Ty.allRegions]
        exact List.mem_cons_of_mem _ ((ValidTySubstNested2.nested2_mem_eraseDups_iff hp.2 (r := ρ)).mpr rfl)
      exact ValidTySubstNested2.disjoint_fnRegions hval htp hm hρ
    | _ => simp [hτs] at hp
  rw [hfn, List.nil_append]
  have hsub : ∀ sub : List TyParamDecl, (∀ tp ∈ sub, tp ∈ gfd.tyParams) →
      (sub.flatMap (tpNested2Regions θ)).filter (fun ρ => gfd.tyParams.any fun tp =>
        match LLBCSharp.toSymbolicTy (θ tp.id) with
        | .refMut _ τ_in => τ_in.hasBorrows && (τ_in.allRegions.eraseDups == [ρ])
        | _ => false) =
      sub.flatMap (tpNested2InnerRegions θ) := by
    intro sub hs
    induction sub with
    | nil => rfl
    | cons tp rest ih =>
      have htp := hs tp List.mem_cons_self
      rw [List.flatMap_cons, List.filter_append, ih (fun x hx => hs x (List.mem_cons_of_mem _ hx)),
        List.flatMap_cons]
      congr 1
      rcases tpNested2Regions_eq_of_valid hval htp with ⟨_, hreg, hin⟩ |
          ⟨ρ_out, τ_in, ρ_in, hτs, hbor, _, _, _, _, hself, hed, _, _, hreg, hin⟩
      · rw [hreg, hin]; rfl
      · rw [hreg, hin]
        have hro_f : (gfd.tyParams.any fun tp' =>
            match LLBCSharp.toSymbolicTy (θ tp'.id) with
            | .refMut _ τ_in' => τ_in'.hasBorrows && (τ_in'.allRegions.eraseDups == [ρ_out])
            | _ => false) = false := by
          rw [Bool.eq_false_iff]
          intro hmem
          rw [List.any_eq_true] at hmem
          obtain ⟨tp', htp', hp'⟩ := hmem
          cases hτs' : LLBCSharp.toSymbolicTy (θ tp'.id) with
          | refMut ρ_out' τ_in' =>
            rw [hτs'] at hp'
            simp only [Bool.and_eq_true, beq_iff_eq] at hp'
            by_cases heq : tp'.id = tp.id
            · rw [heq, hτs] at hτs'; cases hτs'
              rw [hed, List.singleton_inj] at hp'
              have hc := (ValidTySubstNested2.nested2_containsRegion_iff hed (r := ρ_in)).mpr rfl
              rw [hp'.2, hself] at hc; cases hc
            · have hm₁ : ρ_out ∈ (LLBCSharp.toSymbolicTy (θ tp.id)).allRegions := by
                rw [hτs, LLBCSharp.Ty.allRegions]; exact List.mem_cons_self
              have hm₂ : ρ_out ∈ (LLBCSharp.toSymbolicTy (θ tp'.id)).allRegions := by
                rw [hτs', LLBCSharp.Ty.allRegions]
                exact List.mem_cons_of_mem _ ((ValidTySubstNested2.nested2_mem_eraseDups_iff hp'.2 (r := ρ_out)).mpr rfl)
              exact ValidTySubstNested2.disjoint_params hval htp' htp (Ne.symm heq) hm₂ hm₁
          | _ => simp [hτs'] at hp'
        have hri_t : (gfd.tyParams.any fun tp' =>
            match LLBCSharp.toSymbolicTy (θ tp'.id) with
            | .refMut _ τ_in' => τ_in'.hasBorrows && (τ_in'.allRegions.eraseDups == [ρ_in])
            | _ => false) = true :=
          List.any_eq_true.mpr ⟨tp, htp, by simp [hτs, hbor, hed]⟩
        simp [hro_f, hri_t]
  exact hsub gfd.tyParams (fun _ h => h)

theorem fd_nestedInnerRegions_ne_substGFunDecl {gfd : GFunDecl} {θ : TySubst}
    (hwf : FunDeclNested2SubstWF gfd θ) :
    (substGFunDecl θ gfd).toSymbolicFunDecl.nestedInnerRegions ≠ [] :=
  hwf.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.1

theorem fd_wellShapedNested2_substGFunDecl {gfd : GFunDecl} {θ : TySubst}
    (hwf : FunDeclNested2SubstWF gfd θ) :
    let fd := (substGFunDecl θ gfd).toSymbolicFunDecl
    LLBCSharp.wellShapedNested2Sig fd.regions (fd.params.map Prod.snd) fd.retTy = true :=
  hwf.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.2

private theorem collectNestedOuterRegions_eq_nil_of_hasMutBorrows_false
    {τ : LLBCSharp.Ty} (h : τ.hasMutBorrows = false) (r : LLBC.RegionVar) :
    τ.collectNestedOuterRegions r = [] := by
  induction τ with
  | bool | int | unit | rawPtr _ | adt _ => rfl
  | pair a b iha ihb | sum a b iha ihb =>
    simp only [LLBCSharp.Ty.hasMutBorrows, Bool.or_eq_false_iff] at h
    simp [LLBCSharp.Ty.collectNestedOuterRegions, iha h.1, ihb h.2]
  | ref _ a iha | unsafeCell a iha => exact iha h
  | refMut _ _ => simp [LLBCSharp.Ty.hasMutBorrows] at h

private theorem collectNestedOuterRegions_eq_nil_of_hasBorrows_false_n2
    {τ : LLBCSharp.Ty} (h : τ.hasBorrows = false) (r : LLBC.RegionVar) :
    τ.collectNestedOuterRegions r = [] := by
  induction τ with
  | bool | int | unit | rawPtr _ | adt _ => rfl
  | pair a b iha ihb | sum a b iha ihb =>
    simp only [LLBCSharp.Ty.hasBorrows, Bool.or_eq_false_iff] at h
    simp [LLBCSharp.Ty.collectNestedOuterRegions, iha h.1, ihb h.2]
  | ref _ _ | refMut _ _ => simp [LLBCSharp.Ty.hasBorrows] at h
  | unsafeCell a iha => exact iha h

private theorem collectNestedOuterRegions_eq_nil_of_hasNonStaticMut_false
    {τ : LLBCSharp.Ty} (hns : τ.hasNonStaticMutBorrows = false) (hsh : τ.staticShapeOk = true)
    (r : LLBC.RegionVar) :
    τ.collectNestedOuterRegions r = [] := by
  induction τ with
  | bool | int | unit | rawPtr _ | adt _ => rfl
  | pair a b iha ihb =>
    simp only [LLBCSharp.Ty.hasNonStaticMutBorrows, Bool.or_eq_false_iff] at hns
    simp only [LLBCSharp.Ty.staticShapeOk, Bool.and_eq_true] at hsh
    simp [LLBCSharp.Ty.collectNestedOuterRegions, iha hns.1 hsh.1, ihb hns.2 hsh.2]
  | sum a b iha ihb =>
    simp only [LLBCSharp.Ty.hasNonStaticMutBorrows, Bool.or_eq_false_iff] at hns
    simp only [LLBCSharp.Ty.staticShapeOk, Bool.and_eq_true] at hsh
    simp [LLBCSharp.Ty.collectNestedOuterRegions, iha hns.1 hsh.1.2, ihb hns.2 hsh.2]
  | unsafeCell a iha =>
    simp only [LLBCSharp.Ty.staticShapeOk, Bool.and_eq_true] at hsh
    exact iha hns hsh.2
  | ref ρ a iha =>
    dsimp only [LLBCSharp.Ty.staticShapeOk] at hsh
    split at hsh
    · simp only [Bool.and_eq_true, Bool.not_eq_true'] at hsh
      exact collectNestedOuterRegions_eq_nil_of_hasBorrows_false_n2 hsh.1 r
    · simp only [Bool.and_eq_true] at hsh
      exact iha hns hsh.2
  | refMut ρ a _ =>
    simp only [LLBCSharp.Ty.hasNonStaticMutBorrows, Bool.or_eq_false_iff, bne_eq_false_iff_eq] at hns
    rcases hns with ⟨rfl, _⟩
    simp only [LLBCSharp.Ty.staticShapeOk, beq_self_eq_true, ↓reduceIte, Bool.and_eq_true,
      Bool.not_eq_true'] at hsh
    have hnil := collectNestedOuterRegions_eq_nil_of_hasBorrows_false_n2 hsh.1 r
    simp [LLBCSharp.Ty.collectNestedOuterRegions, hsh.1, hnil]

theorem fd_hasNonStaticMutSignature_true_of_nestedInner_ne {fd : LLBCSharp.FunDecl}
    (hne : fd.nestedInnerRegions ≠ []) (hwf : fd.regionsStaticWF = true) :
    fd.hasNonStaticMutSignature = true := by
  by_cases hm : fd.hasNonStaticMutSignature = true
  · exact hm
  · exfalso
    have hmf : fd.hasNonStaticMutSignature = false := Bool.eq_false_iff.mpr hm
    rw [LLBCSharp.FunDecl.hasNonStaticMutSignature_eq_false_iff] at hmf
    have hni_nil : fd.nestedInnerRegions = [] := by
      rw [LLBCSharp.FunDecl.nestedInnerRegions, List.filter_eq_nil_iff]
      intro r _ hnot
      simp only [LLBCSharp.isNestedInnerRegion] at hnot
      have hf : LLBCSharp.outerRegionsOfInner fd.params fd.retTy r = [] := by
        dsimp only [LLBCSharp.outerRegionsOfInner]
        rw [SubstInitFinal.eraseDups_eq_nil_iff, List.append_eq_nil_iff]
        constructor
        · rw [List.flatMap_eq_nil_iff]
          intro ⟨x, τ⟩ hx
          have hno : τ.hasNonStaticMutBorrows = false := by
            by_cases hc : τ.hasNonStaticMutBorrows = true
            · have hbm : (fd.params.any (fun (_, τ) => τ.hasNonStaticMutBorrows)) = true :=
                List.any_eq_true.mpr ⟨(x, τ), hx, hc⟩
              rw [hbm] at hmf
              cases hmf.2.1
            · exact Bool.eq_false_iff.mpr hc
          exact collectNestedOuterRegions_eq_nil_of_hasNonStaticMut_false hno
            (fd.regionsStaticWF_params_staticShapeOk hwf (x, τ) hx) r
        · exact collectNestedOuterRegions_eq_nil_of_hasNonStaticMut_false hmf.2.2
            (fd.regionsStaticWF_ret_staticShapeOk hwf) r
      rw [hf] at hnot
      cases hnot
    exact hne hni_nil

theorem fd_hasMutSignature_true_of_nestedInner_ne {fd : LLBCSharp.FunDecl}
    (hne : fd.nestedInnerRegions ≠ []) :
    fd.hasMutSignature = true := by
  by_cases hm : fd.hasMutSignature = true
  · exact hm
  · exfalso
    have hmf : fd.hasMutSignature = false := Bool.eq_false_iff.mpr hm
    rw [LLBCSharp.FunDecl.hasMutSignature_eq_false_iff] at hmf
    have hni_nil : fd.nestedInnerRegions = [] := by
      rw [LLBCSharp.FunDecl.nestedInnerRegions, List.filter_eq_nil_iff]
      intro r _ hnot
      simp only [LLBCSharp.isNestedInnerRegion] at hnot
      have hf : LLBCSharp.outerRegionsOfInner fd.params fd.retTy r = [] := by
        dsimp only [LLBCSharp.outerRegionsOfInner]
        rw [SubstInitFinal.eraseDups_eq_nil_iff, List.append_eq_nil_iff]
        constructor
        · rw [List.flatMap_eq_nil_iff]
          intro ⟨x, τ⟩ hx
          have hno : τ.hasMutBorrows = false := by
            by_cases hc : τ.hasMutBorrows = true
            · have hbm : (fd.params.any (fun (_, τ) => τ.hasMutBorrows)) = true :=
                List.any_eq_true.mpr ⟨(x, τ), hx, hc⟩
              rw [hbm] at hmf
              cases hmf.2.1
            · exact Bool.eq_false_iff.mpr hc
          exact collectNestedOuterRegions_eq_nil_of_hasMutBorrows_false hno r
        · exact collectNestedOuterRegions_eq_nil_of_hasMutBorrows_false hmf.2.2 r
      rw [hf] at hnot
      cases hnot
    exact hne hni_nil

/-- Concrete main `(vals, projs)` map lowered for Stage 1b `InitSym.mkNested`/`FinalSym.mkNested`. -/
def lowerNested2MainMap (outerLoanOf : LLBCSharp.SymId → LLBC.Loan)
    (tps : List TyParamDecl) (θ : TySubst)
    (A_ext : LLBC.RegionVar → List GVal × List GAbsProj)
    (M_ext : LLBC.RegionVar → List GAbsProj) :
    LLBC.RegionVar → List LLBCSharp.Val × List LLBCSharp.AbsProj := fun ρ =>
  match tps.find? (fun tp => match LLBCSharp.toSymbolicTy (θ tp.id) with
      | .refMut ρ_out τ_in => τ_in.hasBorrows && ((ρ == ρ_out) || (τ_in.allRegions.eraseDups == [ρ]))
      | _ => false) with
  | some tp =>
    match tp.implicitRegion, LLBCSharp.toSymbolicTy (θ tp.id) with
    | some r_tp, .refMut ρ_out τ_in =>
      if ρ == ρ_out then
        ((M_ext r_tp).flatMap (nested2OuterVal outerLoanOf τ_in), [])
      else
        ([], (M_ext r_tp).flatMap (nested2MainProj τ_in ρ))
    | _, _ => ([], [])
  | none =>
    ((A_ext ρ).1.map (substGValNested2 outerLoanOf θ), (A_ext ρ).2.filterMap (substGAbsProj? tps θ))

/-- Concrete `pipe_ρ` projector map lowered for Stage 1b `InitSym.mkNested`/`FinalSym.mkNested`. -/
def lowerNested2PipeMap (outerLoanOf : LLBCSharp.SymId → LLBC.Loan)
    (tps : List TyParamDecl) (θ : TySubst)
    (M_ext : LLBC.RegionVar → List GAbsProj) :
    LLBC.RegionVar → List LLBCSharp.AbsProj := fun ρ =>
  match tps.find? (fun tp => match LLBCSharp.toSymbolicTy (θ tp.id) with
      | .refMut _ τ_in => τ_in.hasBorrows && (τ_in.allRegions.eraseDups == [ρ])
      | _ => false) with
  | some tp =>
    match tp.implicitRegion, LLBCSharp.toSymbolicTy (θ tp.id) with
    | some r_tp, .refMut _ τ_in => (M_ext r_tp).flatMap (nested2PipeProj outerLoanOf τ_in ρ)
    | _, _ => []
  | none => []

theorem lowerNested2MainMap_append (outerLoanOf : LLBCSharp.SymId → LLBC.Loan)
    (tps : List TyParamDecl) (θ : TySubst)
    (A₀ A₁ : LLBC.RegionVar → List GVal × List GAbsProj)
    (M₀ M₁ : LLBC.RegionVar → List GAbsProj) :
    lowerNested2MainMap outerLoanOf tps θ
      (fun r => ((A₀ r).1 ++ (A₁ r).1, (A₀ r).2 ++ (A₁ r).2)) (fun r => M₀ r ++ M₁ r) =
    fun ρ =>
      ((lowerNested2MainMap outerLoanOf tps θ A₀ M₀ ρ).1 ++
       (lowerNested2MainMap outerLoanOf tps θ A₁ M₁ ρ).1,
       (lowerNested2MainMap outerLoanOf tps θ A₀ M₀ ρ).2 ++
       (lowerNested2MainMap outerLoanOf tps θ A₁ M₁ ρ).2) := by
  funext ρ
  dsimp only [lowerNested2MainMap]
  cases tps.find? _ with
  | none => simp [List.map_append, List.filterMap_append]
  | some tp =>
    dsimp only
    cases hreg : tp.implicitRegion with
    | none => rfl
    | some _ =>
      cases hτs : LLBCSharp.toSymbolicTy (θ tp.id) with
      | refMut ρ_out τ_in =>
        dsimp only
        by_cases hρ : ρ == ρ_out <;> simp [hρ, List.flatMap_append]
      | bool | int | unit | rawPtr _ | pair _ _ | sum _ _ | ref _ _ | unsafeCell _ | adt _ => rfl

theorem lowerNested2PipeMap_append (outerLoanOf : LLBCSharp.SymId → LLBC.Loan)
    (tps : List TyParamDecl) (θ : TySubst)
    (M₀ M₁ : LLBC.RegionVar → List GAbsProj) :
    lowerNested2PipeMap outerLoanOf tps θ (fun r => M₀ r ++ M₁ r) =
    fun ρ =>
      lowerNested2PipeMap outerLoanOf tps θ M₀ ρ ++
      lowerNested2PipeMap outerLoanOf tps θ M₁ ρ := by
  funext ρ
  dsimp only [lowerNested2PipeMap]
  cases tps.find? _ with
  | none => rfl
  | some tp =>
    dsimp only
    cases hreg : tp.implicitRegion with
    | none => rfl
    | some _ =>
      cases hτs : LLBCSharp.toSymbolicTy (θ tp.id) with
      | refMut _ _ => simp [List.flatMap_append]
      | bool | int | unit | rawPtr _ | pair _ _ | sum _ _ | ref _ _ | unsafeCell _ | adt _ => rfl

private theorem flatMut_of_hasBorrows_false_n2 :
    ∀ {τ : LLBCSharp.Ty}, τ.hasBorrows = false → τ.flatMut = true
  | .bool, _ | .int, _ | .unit, _ | .rawPtr _, _ => rfl
  | .pair _ _, h | .sum _ _, h => by
    simp only [LLBCSharp.Ty.hasBorrows, Bool.or_eq_false_iff] at h
    simp [LLBCSharp.Ty.flatMut, flatMut_of_hasBorrows_false_n2 h.1, flatMut_of_hasBorrows_false_n2 h.2]
  | .unsafeCell _, h => by simpa [LLBCSharp.Ty.hasBorrows, LLBCSharp.Ty.flatMut] using h
  | .adt s, h => by
    simp only [LLBCSharp.Ty.hasBorrows, LLBC.AdtSpec.hasBorrows_eq, Bool.or_eq_false_iff] at h
    simp [LLBCSharp.Ty.flatMut, LLBC.AdtSpec.flatMut_eq, h.2]

private theorem noRefInRef_of_hasBorrows_false_n2 :
    ∀ (τ : LLBCSharp.Ty), τ.hasBorrows = false → τ.noRefInRef = true := by
  intro τ h
  induction τ with
  | bool | int | unit | rawPtr _ | adt _ => rfl
  | pair _ _ ih₀ ih₁ | sum _ _ ih₀ ih₁ =>
    simp only [LLBCSharp.Ty.hasBorrows, Bool.or_eq_false_iff] at h
    simp [LLBCSharp.Ty.noRefInRef, ih₀ h.1, ih₁ h.2]
  | unsafeCell _ ih =>
    simp only [LLBCSharp.Ty.hasBorrows] at h
    exact ih h
  | ref _ _ | refMut _ _ => simp [LLBCSharp.Ty.hasBorrows] at h

private theorem hasTopRef_false_of_hasBorrows_false_n2 :
    ∀ {τ : LLBCSharp.Ty}, τ.hasBorrows = false → τ.hasTopRef = false
  | .bool, _ | .int, _ | .unit, _ | .rawPtr _, _ | .adt _, _ | .unsafeCell _, _ => rfl
  | .pair _ _, h | .sum _ _, h => by
    simp only [LLBCSharp.Ty.hasBorrows, Bool.or_eq_false_iff] at h
    simp [LLBCSharp.Ty.hasTopRef, hasTopRef_false_of_hasBorrows_false_n2 h.1,
      hasTopRef_false_of_hasBorrows_false_n2 h.2]

private theorem mem_of_lookup_eq_some_top {α β : Type} [BEq α] [LawfulBEq α] :
    ∀ (xs : List (α × β)) {k : α} {v : β}, xs.lookup k = some v → (k, v) ∈ xs
  | [], _, _, h => by cases h
  | (k', v') :: rest, k, v, h => by
    simp only [List.lookup] at h
    cases hkk : k == k'
    · rw [hkk] at h
      exact List.mem_cons_of_mem _ (mem_of_lookup_eq_some_top rest h)
    · rw [hkk] at h
      cases h
      rw [beq_iff_eq.mp hkk]
      exact List.mem_cons_self

theorem substGStateNested2_containsLoan_iff (outerLoanOf : LLBCSharp.SymId → LLBC.Loan)
    (tps : List TyParamDecl) (θ : TySubst) {Ω : GState} {ℓ : LLBC.Loan}
    (hc : (substGStateNested2 outerLoanOf tps θ Ω).containsLoan ℓ) :
    Ω.containsLoan ℓ = true ∨ ∃ σ, Ω.containsSym σ = true ∧ outerLoanOf σ = ℓ := by
  simp only [LLBCSharp.State.containsLoan] at hc
  rcases hc with ⟨id, vc, hid_c, hvc⟩ | hAbs
  · rw [substGStateNested2_lookupIdent?, Option.map_eq_some_iff] at hid_c
    obtain ⟨v, hid, rfl⟩ := hid_c
    have hmem : (id, v) ∈ Ω.env := mem_of_lookup_eq_some_top Ω.env hid
    rcases substGValNested2_containsLoan_iff outerLoanOf θ ℓ v hvc with hl | ⟨σ, hσ, heq⟩
    · exact .inl (by
        simp only [GState.containsLoan, Bool.or_eq_true, List.any_eq_true]
        exact .inl ⟨(id, v), hmem, hl⟩)
    · exact .inr ⟨σ, by
        simp only [GState.containsSym, Bool.or_eq_true, List.any_eq_true]
        exact .inl ⟨(id, v), hmem, hσ⟩, heq⟩
  · simp only [substGStateNested2, List.mem_flatMap] at hAbs
    obtain ⟨Bc, ⟨B, hB, hBc_mem⟩, hBclo⟩ := hAbs
    simp only [LLBCSharp.RegionAbs.containsLoan, LLBCSharp.RegionAbs.containsValsLoan,
      LLBCSharp.RegionAbs.containsProjsLoan, Bool.or_eq_true, List.any_eq_true] at hBclo
    dsimp only [substGRegionAbsListNested2] at hBc_mem
    cases hBimp : B.isImplicit
    · simp only [hBimp, Bool.false_eq_true, ↓reduceIte, List.mem_singleton] at hBc_mem
      subst hBc_mem
      rcases hBclo with ⟨vc, hvc, hlo⟩ | ⟨pc, hpc, hlo⟩
      · rw [List.mem_map] at hvc
        obtain ⟨v, hv, rfl⟩ := hvc
        rcases substGValNested2_containsLoan_iff outerLoanOf θ ℓ v hlo with hl | ⟨σ, hσ, heq⟩
        · exact .inl (by
            simp only [GState.containsLoan, Bool.or_eq_true, List.any_eq_true]
            exact .inr ⟨B, hB, by
              simp only [GRegionAbs.containsLoan, Bool.or_eq_true, List.any_eq_true]
              exact .inl ⟨v, hv, hl⟩⟩)
        · exact .inr ⟨σ, by
            simp only [GState.containsSym, Bool.or_eq_true, List.any_eq_true]
            exact .inr ⟨B, hB, by
              simp only [GRegionAbs.containsSym, Bool.or_eq_true, List.any_eq_true]
              exact .inl ⟨v, hv, hσ⟩⟩, heq⟩
      · rw [List.mem_filterMap] at hpc
        obtain ⟨p, hp, hsub⟩ := hpc
        cases p <;> simp [substGAbsProj?] at hsub <;> rcases hsub with ⟨_, rfl⟩ <;>
          simp only [LLBCSharp.AbsProj.containsLoan] at hlo <;>
          exact .inl (by
            simp only [GState.containsLoan, Bool.or_eq_true, List.any_eq_true]
            exact .inr ⟨B, hB, by
              simp only [GRegionAbs.containsLoan, Bool.or_eq_true, List.any_eq_true]
              exact .inr ⟨_, hp, by simp [GAbsProj.containsLoan, hlo]⟩⟩)
    · simp only [hBimp, ↓reduceIte] at hBc_mem
      split at hBc_mem <;> try contradiction
      split at hBc_mem <;> try contradiction
      split at hBc_mem <;> try contradiction
      split at hBc_mem <;> try contradiction
      split at hBc_mem <;> try contradiction
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hBc_mem
      rcases hBc_mem with rfl | rfl | rfl
      · rcases hBclo with ⟨vc, hvc, hlo⟩ | ⟨pc, hpc, _⟩
        · rw [List.mem_flatMap] at hvc
          obtain ⟨p, hp, hpv⟩ := hvc
          cases p <;> simp [nested2OuterVal] at hpv <;> subst hpv <;>
            · simp [LLBCSharp.Val.containsLoan] at hlo
              exact .inr ⟨_, by
                simp only [GState.containsSym, Bool.or_eq_true, List.any_eq_true]
                exact .inr ⟨B, hB, by
                  simp only [GRegionAbs.containsSym, Bool.or_eq_true, List.any_eq_true]
                  exact .inr ⟨_, hp, by simp [GAbsProj.containsSym]⟩⟩, hlo.symm⟩
        · simp at hpc
      · rcases hBclo with ⟨vc, hvc, _⟩ | ⟨pc, hpc, hlo⟩
        · simp at hvc
        · rw [List.mem_flatMap] at hpc
          obtain ⟨p, hp, hpp⟩ := hpc
          cases p <;> simp [nested2PipeProj] at hpp <;> subst hpp <;>
            · simp [LLBCSharp.AbsProj.containsLoan] at hlo
              exact .inr ⟨_, by
                simp only [GState.containsSym, Bool.or_eq_true, List.any_eq_true]
                exact .inr ⟨B, hB, by
                  simp only [GRegionAbs.containsSym, Bool.or_eq_true, List.any_eq_true]
                  exact .inr ⟨_, hp, by simp [GAbsProj.containsSym]⟩⟩, hlo.symm⟩
      · rcases hBclo with ⟨vc, hvc, _⟩ | ⟨pc, hpc, hlo⟩
        · simp at hvc
        · rw [List.mem_flatMap] at hpc
          obtain ⟨p, hp, hpp⟩ := hpc
          cases p <;> simp [nested2MainProj] at hpp <;> subst hpp <;>
            simp [LLBCSharp.AbsProj.containsLoan] at hlo

theorem substGStateNested2_freshLoan_outer (outerLoanOf : LLBCSharp.SymId → LLBC.Loan)
    (hinj : Function.Injective outerLoanOf) (tps : List TyParamDecl) (θ : TySubst)
    {Ω : GState} {σ : LLBCSharp.SymId}
    (hfreshSym : Ω.FreshSym σ) (hdisj : ExplicitLoansDisjoint outerLoanOf Ω) :
    (substGStateNested2 outerLoanOf tps θ Ω).FreshLoan (outerLoanOf σ) := by
  intro hc
  rcases substGStateNested2_containsLoan_iff outerLoanOf tps θ hc with hl | ⟨σ', hσ', heq⟩
  · exact hdisj σ (outerLoanOf σ) hl rfl
  · have hEq := hinj heq
    subst hEq
    simp only [GState.FreshSym] at hfreshSym
    rw [hσ'] at hfreshSym
    cases hfreshSym

theorem nested2_find?_eq_some_of_mem_allRegions {tps : List TyParamDecl}
    {fnRegs : List LLBC.RegionVar} {θ : TySubst}
    (hval : ValidTySubstNested2 tps fnRegs θ) (hnd : (tps.map TyParamDecl.id).Nodup)
    {tp : TyParamDecl} (htp : tp ∈ tps)
    {ρ_out : LLBC.RegionVar} {τ_in : LLBCSharp.Ty} {ρ_in r : LLBC.RegionVar}
    (hτs : LLBCSharp.toSymbolicTy (θ tp.id) = .refMut ρ_out τ_in)
    (hbor : τ_in.hasBorrows = true) (hed : τ_in.allRegions.eraseDups = [ρ_in])
    (hr : r = ρ_out ∨ r = ρ_in) :
    tps.find? (fun tp' => match LLBCSharp.toSymbolicTy (θ tp'.id) with
        | .refMut ρ_o τ_i => τ_i.hasBorrows && ((r == ρ_o) || (τ_i.allRegions.eraseDups == [r]))
        | _ => false) = some tp := by
  have hmem_r : r ∈ (LLBCSharp.toSymbolicTy (θ tp.id)).allRegions := by
    rw [hτs, LLBCSharp.Ty.allRegions]
    rcases hr with rfl | rfl
    · exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ ((ValidTySubstNested2.nested2_mem_eraseDups_iff hed (r := r)).mpr rfl)
  have hsat_tp : (match LLBCSharp.toSymbolicTy (θ tp.id) with
      | .refMut ρ_o τ_i => τ_i.hasBorrows && ((r == ρ_o) || (τ_i.allRegions.eraseDups == [r]))
      | _ => false) = true := by
    rw [hτs]; rcases hr with rfl | rfl <;> simp [hbor, hed]
  have haux : ∀ sub : List TyParamDecl, (∀ x ∈ sub, x ∈ tps) → tp ∈ sub →
      sub.find? (fun tp' => match LLBCSharp.toSymbolicTy (θ tp'.id) with
        | .refMut ρ_o τ_i => τ_i.hasBorrows && ((r == ρ_o) || (τ_i.allRegions.eraseDups == [r]))
        | _ => false) = some tp := by
    intro sub hsub hm
    induction sub with
    | nil => cases hm
    | cons x xs ih =>
      simp only [List.find?]
      by_cases hxp : (match LLBCSharp.toSymbolicTy (θ x.id) with
          | .refMut ρ_o τ_i => τ_i.hasBorrows && ((r == ρ_o) || (τ_i.allRegions.eraseDups == [r]))
          | _ => false) = true
      · rw [hxp]
        congr 1
        have hx := hsub x List.mem_cons_self
        by_cases heq : x.id = tp.id
        · have hfind_x := find?_id_eq_some_of_nodup hnd hx
          have hfind_tp := find?_id_eq_some_of_nodup hnd htp
          rw [heq] at hfind_x
          rw [hfind_x] at hfind_tp; cases hfind_tp; rfl
        · exfalso
          cases hτx : LLBCSharp.toSymbolicTy (θ x.id) with
          | refMut ρ_ox τ_ix =>
            rw [hτx] at hxp
            simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hxp
            rcases ValidTySubstNested2.shape_cases hval hx with ⟨hbx, _⟩ |
                ⟨_, _, ρ_ix, hτx', _, _, _, _, _, _, hedx, _, _⟩
            · rw [hτx] at hbx; simp [LLBCSharp.Ty.hasBorrows] at hbx
            · rw [hτx] at hτx'; cases hτx'
              have hmem_x : r ∈ (LLBCSharp.toSymbolicTy (θ x.id)).allRegions := by
                rw [hτx, LLBCSharp.Ty.allRegions]
                rcases hxp.2 with rfl | hri
                · exact List.mem_cons_self
                · rw [hri, List.singleton_inj] at hedx; subst hedx
                  exact List.mem_cons_of_mem _ ((ValidTySubstNested2.nested2_mem_eraseDups_iff hri (r := r)).mpr rfl)
              exact ValidTySubstNested2.disjoint_params hval hx htp (Ne.symm heq) hmem_x hmem_r
          | _ => simp [hτx] at hxp
      · have hxpf : (match LLBCSharp.toSymbolicTy (θ x.id) with
            | .refMut ρ_o τ_i => τ_i.hasBorrows && ((r == ρ_o) || (τ_i.allRegions.eraseDups == [r]))
            | _ => false) = false := Bool.eq_false_iff.mpr hxp
        rw [hxpf]
        rcases List.mem_cons.mp hm with rfl | htail
        · exact absurd hsat_tp hxp
        · exact ih (fun y hy => hsub y (List.mem_cons_of_mem _ hy)) htail
  exact haux tps (fun _ h => h) htp

theorem nested2_find?_pipe_eq_some_of_mem {tps : List TyParamDecl}
    {fnRegs : List LLBC.RegionVar} {θ : TySubst}
    (hval : ValidTySubstNested2 tps fnRegs θ) (hnd : (tps.map TyParamDecl.id).Nodup)
    {tp : TyParamDecl} (htp : tp ∈ tps)
    {ρ_out : LLBC.RegionVar} {τ_in : LLBCSharp.Ty} {ρ_in : LLBC.RegionVar}
    (hτs : LLBCSharp.toSymbolicTy (θ tp.id) = .refMut ρ_out τ_in)
    (hbor : τ_in.hasBorrows = true) (hed : τ_in.allRegions.eraseDups = [ρ_in]) :
    tps.find? (fun tp' => match LLBCSharp.toSymbolicTy (θ tp'.id) with
        | .refMut _ τ_i => τ_i.hasBorrows && (τ_i.allRegions.eraseDups == [ρ_in])
        | _ => false) = some tp := by
  have hmem_r : ρ_in ∈ (LLBCSharp.toSymbolicTy (θ tp.id)).allRegions := by
    rw [hτs, LLBCSharp.Ty.allRegions]
    exact List.mem_cons_of_mem _ ((ValidTySubstNested2.nested2_mem_eraseDups_iff hed (r := ρ_in)).mpr rfl)
  have hsat_tp : (match LLBCSharp.toSymbolicTy (θ tp.id) with
      | .refMut _ τ_i => τ_i.hasBorrows && (τ_i.allRegions.eraseDups == [ρ_in])
      | _ => false) = true := by simp [hτs, hbor, hed]
  have haux : ∀ sub : List TyParamDecl, (∀ x ∈ sub, x ∈ tps) → tp ∈ sub →
      sub.find? (fun tp' => match LLBCSharp.toSymbolicTy (θ tp'.id) with
        | .refMut _ τ_i => τ_i.hasBorrows && (τ_i.allRegions.eraseDups == [ρ_in])
        | _ => false) = some tp := by
    intro sub hsub hm
    induction sub with
    | nil => cases hm
    | cons x xs ih =>
      simp only [List.find?]
      by_cases hxp : (match LLBCSharp.toSymbolicTy (θ x.id) with
          | .refMut _ τ_i => τ_i.hasBorrows && (τ_i.allRegions.eraseDups == [ρ_in])
          | _ => false) = true
      · rw [hxp]
        congr 1
        have hx := hsub x List.mem_cons_self
        by_cases heq : x.id = tp.id
        · have hfind_x := find?_id_eq_some_of_nodup hnd hx
          have hfind_tp := find?_id_eq_some_of_nodup hnd htp
          rw [heq] at hfind_x
          rw [hfind_x] at hfind_tp; cases hfind_tp; rfl
        · exfalso
          cases hτx : LLBCSharp.toSymbolicTy (θ x.id) with
          | refMut ρ_ox τ_ix =>
            rw [hτx] at hxp
            simp only [Bool.and_eq_true, beq_iff_eq] at hxp
            have hmem_x : ρ_in ∈ (LLBCSharp.toSymbolicTy (θ x.id)).allRegions := by
              rw [hτx, LLBCSharp.Ty.allRegions]
              exact List.mem_cons_of_mem _ ((ValidTySubstNested2.nested2_mem_eraseDups_iff hxp.2 (r := ρ_in)).mpr rfl)
            exact ValidTySubstNested2.disjoint_params hval hx htp (Ne.symm heq) hmem_x hmem_r
          | _ => simp [hτx] at hxp
      · have hxpf : (match LLBCSharp.toSymbolicTy (θ x.id) with
            | .refMut _ τ_i => τ_i.hasBorrows && (τ_i.allRegions.eraseDups == [ρ_in])
            | _ => false) = false := Bool.eq_false_iff.mpr hxp
        rw [hxpf]
        rcases List.mem_cons.mp hm with rfl | htail
        · exact absurd hsat_tp hxp
        · exact ih (fun y hy => hsub y (List.mem_cons_of_mem _ hy)) htail
  exact haux tps (fun _ h => h) htp

theorem nested2_find?_none_of_mem_fnRegs {tps : List TyParamDecl}
    {fnRegs : List LLBC.RegionVar} {θ : TySubst}
    (hval : ValidTySubstNested2 tps fnRegs θ) {r : LLBC.RegionVar} (hr : r ∈ fnRegs) :
    tps.find? (fun tp => match LLBCSharp.toSymbolicTy (θ tp.id) with
        | .refMut ρ_o τ_i => τ_i.hasBorrows && ((r == ρ_o) || (τ_i.allRegions.eraseDups == [r]))
        | _ => false) = none ∧
    tps.find? (fun tp => match LLBCSharp.toSymbolicTy (θ tp.id) with
        | .refMut _ τ_i => τ_i.hasBorrows && (τ_i.allRegions.eraseDups == [r])
        | _ => false) = none := by
  constructor
  · rw [List.find?_eq_none]; intro tp htp hsat
    cases hτs : LLBCSharp.toSymbolicTy (θ tp.id) with
    | refMut ρ_o τ_i =>
      rw [hτs] at hsat
      simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hsat
      rcases ValidTySubstNested2.shape_cases hval htp with ⟨hb, _⟩ |
          ⟨_, _, _, hτs', _, _, _, _, _, _, hed, _, _⟩
      · rw [hτs] at hb; simp [LLBCSharp.Ty.hasBorrows] at hb
      · rw [hτs] at hτs'; cases hτs'
        have hm : r ∈ (LLBCSharp.toSymbolicTy (θ tp.id)).allRegions := by
          rw [hτs, LLBCSharp.Ty.allRegions]
          rcases hsat.2 with rfl | hri
          · exact List.mem_cons_self
          · rw [hri, List.singleton_inj] at hed; subst hed
            exact List.mem_cons_of_mem _ ((ValidTySubstNested2.nested2_mem_eraseDups_iff hri (r := r)).mpr rfl)
        exact ValidTySubstNested2.disjoint_fnRegions hval htp hm hr
    | _ => simp [hτs] at hsat
  · rw [List.find?_eq_none]; intro tp htp hsat
    cases hτs : LLBCSharp.toSymbolicTy (θ tp.id) with
    | refMut ρ_o τ_i =>
      rw [hτs] at hsat
      simp only [Bool.and_eq_true, beq_iff_eq] at hsat
      have hm : r ∈ (LLBCSharp.toSymbolicTy (θ tp.id)).allRegions := by
        rw [hτs, LLBCSharp.Ty.allRegions]
        exact List.mem_cons_of_mem _ ((ValidTySubstNested2.nested2_mem_eraseDups_iff hsat.2 (r := r)).mpr rfl)
      exact ValidTySubstNested2.disjoint_fnRegions hval htp hm hr
    | _ => simp [hτs] at hsat

theorem nested2_find?_none_of_static {tps : List TyParamDecl}
    {fnRegs : List LLBC.RegionVar} {θ : TySubst}
    (hval : ValidTySubstNested2 tps fnRegs θ) :
    tps.find? (fun tp => match LLBCSharp.toSymbolicTy (θ tp.id) with
        | .refMut ρ_o τ_i => τ_i.hasBorrows &&
            ((LLBCSharp.staticRegion == ρ_o) || (τ_i.allRegions.eraseDups == [LLBCSharp.staticRegion]))
        | _ => false) = none ∧
    tps.find? (fun tp => match LLBCSharp.toSymbolicTy (θ tp.id) with
        | .refMut _ τ_i => τ_i.hasBorrows && (τ_i.allRegions.eraseDups == [LLBCSharp.staticRegion])
        | _ => false) = none := by
  constructor
  · rw [List.find?_eq_none]; intro tp htp hsat
    cases hτs : LLBCSharp.toSymbolicTy (θ tp.id) with
    | refMut ρ_o τ_i =>
      rw [hτs] at hsat
      simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hsat
      have hns := hval.not_containsStatic htp
      rw [hτs] at hns
      simp only [LLBCSharp.Ty.containsRegion, Bool.or_eq_false_iff, beq_eq_false_iff_ne] at hns
      rcases hsat.2 with heq | hri
      · exact hns.1 heq
      · have hcr : τ_i.containsRegion LLBCSharp.staticRegion = true :=
          (ValidTySubstNested2.nested2_containsRegion_iff hri (r := LLBCSharp.staticRegion)).mpr rfl
        rw [hns.2] at hcr; cases hcr
    | _ => simp [hτs] at hsat
  · rw [List.find?_eq_none]; intro tp htp hsat
    cases hτs : LLBCSharp.toSymbolicTy (θ tp.id) with
    | refMut ρ_o τ_i =>
      rw [hτs] at hsat
      simp only [Bool.and_eq_true, beq_iff_eq] at hsat
      have hns := hval.not_containsStatic htp
      rw [hτs] at hns
      simp only [LLBCSharp.Ty.containsRegion, Bool.or_eq_false_iff] at hns
      have hcr : τ_i.containsRegion LLBCSharp.staticRegion = true :=
        (ValidTySubstNested2.nested2_containsRegion_iff hsat.2 (r := LLBCSharp.staticRegion)).mpr rfl
      rw [hns.2] at hcr; cases hcr
    | _ => simp [hτs] at hsat

theorem nested2_find?_none_of_static_or_fnRegs {tps : List TyParamDecl}
    {fnRegs : List LLBC.RegionVar} {θ : TySubst}
    (hval : ValidTySubstNested2 tps fnRegs θ) {r : LLBC.RegionVar}
    (hr : (r == LLBCSharp.staticRegion || fnRegs.contains r) = true) :
    tps.find? (fun tp => match LLBCSharp.toSymbolicTy (θ tp.id) with
        | .refMut ρ_o τ_i => τ_i.hasBorrows && ((r == ρ_o) || (τ_i.allRegions.eraseDups == [r]))
        | _ => false) = none ∧
    tps.find? (fun tp => match LLBCSharp.toSymbolicTy (θ tp.id) with
        | .refMut _ τ_i => τ_i.hasBorrows && (τ_i.allRegions.eraseDups == [r])
        | _ => false) = none := by
  simp only [Bool.or_eq_true, beq_iff_eq, List.contains_iff_mem] at hr
  rcases hr with rfl | hmem
  · exact nested2_find?_none_of_static hval
  · exact nested2_find?_none_of_mem_fnRegs hval hmem

theorem lowerNested2MainMap_staticRegion (outerLoanOf : LLBCSharp.SymId → LLBC.Loan)
    {tps : List TyParamDecl} {fnRegs : List LLBC.RegionVar} {θ : TySubst}
    (hval : ValidTySubstNested2 tps fnRegs θ)
    (A : LLBC.RegionVar → List GVal × List GAbsProj)
    (M : LLBC.RegionVar → List GAbsProj) :
    (lowerNested2MainMap outerLoanOf tps θ A M LLBCSharp.staticRegion).1 =
      (A LLBCSharp.staticRegion).1.map (substGValNested2 outerLoanOf θ) := by
  dsimp only [lowerNested2MainMap]
  rw [(nested2_find?_none_of_static hval).1]

private theorem absMap_containsLoan_lowerNested2_imp {outerLoanOf : LLBCSharp.SymId → LLBC.Loan}
    {tps : List TyParamDecl} {θ : TySubst}
    {A : LLBC.RegionVar → List GVal × List GAbsProj} {P M : LLBC.RegionVar → List GAbsProj} {ℓ : LLBC.Loan}
    (h : LLBCSharp.AbsMap.containsLoan (lowerNested2MainMap outerLoanOf tps θ A M) ℓ ∨
         LLBCSharp.PipeProjMap.containsLoan (lowerNested2PipeMap outerLoanOf tps θ M) ℓ) :
    GAbsMap.containsLoan A P M ℓ ∨
    ∃ σ, GAbsMap.containsSym A P M σ ∧ outerLoanOf σ = ℓ := by
  rcases h with ⟨ρ, hρ⟩ | ⟨ρ, p, hp, hplo⟩
  · dsimp only [lowerNested2MainMap] at hρ
    cases hf : tps.find? _ with
    | none =>
      rw [hf] at hρ; dsimp only at hρ
      rcases hρ with ⟨vc, hvc, hlo⟩ | ⟨pc, hpc, hlo⟩
      · rw [List.mem_map] at hvc
        obtain ⟨v, hv, rfl⟩ := hvc
        rcases substGValNested2_containsLoan_iff outerLoanOf θ ℓ v hlo with hl | ⟨σ, hσ, heq⟩
        · exact .inl ⟨ρ, .inl (List.any_eq_true.mpr ⟨v, hv, hl⟩)⟩
        · exact .inr ⟨σ, ⟨ρ, .inl (List.any_eq_true.mpr ⟨v, hv, hσ⟩)⟩, heq⟩
      · rw [List.mem_filterMap] at hpc
        obtain ⟨p, hp, hsub⟩ := hpc
        cases p <;> simp [substGAbsProj?] at hsub <;> rcases hsub with ⟨_, rfl⟩ <;>
          simp [LLBCSharp.AbsProj.containsLoan] at hlo <;>
          exact .inl ⟨ρ, .inr (.inl (List.any_eq_true.mpr ⟨_, hp, by simp [GAbsProj.containsLoan, hlo]⟩))⟩
    | some tp =>
      rw [hf] at hρ; dsimp only at hρ
      cases hreg : tp.implicitRegion with
      | none => rw [hreg] at hρ; rcases hρ with ⟨_, h, _⟩ | ⟨_, h, _⟩ <;> cases h
      | some r_tp =>
        rw [hreg] at hρ
        cases hτs : LLBCSharp.toSymbolicTy (θ tp.id) with
        | refMut ρ_out τ_in =>
          rw [hτs] at hρ; dsimp only at hρ
          split at hρ
          · rcases hρ with ⟨vc, hvc, hlo⟩ | ⟨_, h, _⟩
            · rw [List.mem_flatMap] at hvc
              obtain ⟨p, hp, hpv⟩ := hvc
              cases p <;> simp [nested2OuterVal] at hpv <;> subst hpv <;>
                · simp [LLBCSharp.Val.containsLoan] at hlo
                  exact .inr ⟨_, ⟨r_tp, .inr (.inr (.inr (List.any_eq_true.mpr ⟨_, hp, by simp [GAbsProj.containsSym]⟩)))⟩, hlo.symm⟩
            · cases h
          · rcases hρ with ⟨_, h, _⟩ | ⟨pc, hpc, hlo⟩
            · cases h
            · rw [List.mem_flatMap] at hpc
              obtain ⟨p, hp, hpp⟩ := hpc
              cases p <;> simp [nested2MainProj] at hpp <;> subst hpp <;>
                simp [LLBCSharp.AbsProj.containsLoan] at hlo
        | _ => rw [hτs] at hρ; rcases hρ with ⟨_, h, _⟩ | ⟨_, h, _⟩ <;> cases h
  · dsimp only [lowerNested2PipeMap] at hp
    cases hf : tps.find? _ with
    | none => rw [hf] at hp; cases hp
    | some tp =>
      rw [hf] at hp; dsimp only at hp
      cases hreg : tp.implicitRegion with
      | none => rw [hreg] at hp; cases hp
      | some r_tp =>
        rw [hreg] at hp
        cases hτs : LLBCSharp.toSymbolicTy (θ tp.id) with
        | refMut ρ_out τ_in =>
          rw [hτs] at hp; dsimp only at hp
          rw [List.mem_flatMap] at hp
          obtain ⟨p0, hp0, hpp⟩ := hp
          cases p0 <;> simp [nested2PipeProj] at hpp <;> subst hpp <;>
            · simp [LLBCSharp.AbsProj.containsLoan] at hplo
              exact .inr ⟨_, ⟨r_tp, .inr (.inr (.inr (List.any_eq_true.mpr ⟨_, hp0, by simp [GAbsProj.containsSym]⟩)))⟩, hplo.symm⟩
        | _ => rw [hτs] at hp; cases hp

private theorem absMap_containsSym_lowerNested2_imp {outerLoanOf : LLBCSharp.SymId → LLBC.Loan}
    {tps : List TyParamDecl} {θ : TySubst}
    {A : LLBC.RegionVar → List GVal × List GAbsProj} {P M : LLBC.RegionVar → List GAbsProj} {σ : LLBCSharp.SymId}
    (h : LLBCSharp.AbsMap.containsSym (lowerNested2MainMap outerLoanOf tps θ A M) σ ∨
         LLBCSharp.PipeProjMap.containsSym (lowerNested2PipeMap outerLoanOf tps θ M) σ) :
    GAbsMap.containsSym A P M σ := by
  rcases h with ⟨ρ, hρ⟩ | ⟨ρ, p, hp, hps⟩
  · dsimp only [lowerNested2MainMap] at hρ
    cases hf : tps.find? _ with
    | none =>
      rw [hf] at hρ; dsimp only at hρ
      rcases hρ with ⟨vc, hvc, hsym⟩ | ⟨pc, hpc, hsym⟩
      · rw [List.mem_map] at hvc; obtain ⟨v, hv, rfl⟩ := hvc
        rw [substGValNested2_containsSym] at hsym
        exact ⟨ρ, .inl (List.any_eq_true.mpr ⟨v, hv, hsym⟩)⟩
      · rw [List.mem_filterMap] at hpc; obtain ⟨p, hp, hsub⟩ := hpc
        cases p <;> simp [substGAbsProj?] at hsub <;> rcases hsub with ⟨_, rfl⟩ <;>
          simp [LLBCSharp.AbsProj.containsSym] at hsym <;>
          exact ⟨ρ, .inr (.inl (List.any_eq_true.mpr ⟨_, hp, by simp [GAbsProj.containsSym, hsym]⟩))⟩
    | some tp =>
      rw [hf] at hρ; dsimp only at hρ
      cases hreg : tp.implicitRegion with
      | none => rw [hreg] at hρ; rcases hρ with ⟨_, h, _⟩ | ⟨_, h, _⟩ <;> cases h
      | some r_tp =>
        rw [hreg] at hρ
        cases hτs : LLBCSharp.toSymbolicTy (θ tp.id) with
        | refMut ρ_out τ_in =>
          rw [hτs] at hρ; dsimp only at hρ
          split at hρ
          · rcases hρ with ⟨vc, hvc, hsym⟩ | ⟨_, h, _⟩
            · rw [List.mem_flatMap] at hvc; obtain ⟨p, _, hpv⟩ := hvc
              cases p <;> simp [nested2OuterVal] at hpv <;> subst hpv <;> simp [LLBCSharp.Val.containsSym] at hsym
            · cases h
          · rcases hρ with ⟨_, h, _⟩ | ⟨pc, hpc, hsym⟩
            · cases h
            · rw [List.mem_flatMap] at hpc; obtain ⟨p, hp, hpp⟩ := hpc
              cases p <;> simp [nested2MainProj] at hpp <;> subst hpp <;>
                · simp [LLBCSharp.AbsProj.containsSym] at hsym
                  subst hsym; exact ⟨r_tp, .inr (.inr (.inr (List.any_eq_true.mpr ⟨_, hp, by simp [GAbsProj.containsSym]⟩)))⟩
        | _ => rw [hτs] at hρ; rcases hρ with ⟨_, h, _⟩ | ⟨_, h, _⟩ <;> cases h
  · dsimp only [lowerNested2PipeMap] at hp
    cases hf : tps.find? _ with
    | none => rw [hf] at hp; cases hp
    | some tp =>
      rw [hf] at hp; dsimp only at hp
      cases hreg : tp.implicitRegion with
      | none => rw [hreg] at hp; cases hp
      | some r_tp =>
        rw [hreg] at hp
        cases hτs : LLBCSharp.toSymbolicTy (θ tp.id) with
        | refMut ρ_out τ_in =>
          rw [hτs] at hp; dsimp only at hp
          rw [List.mem_flatMap] at hp
          obtain ⟨p0, _, hpp⟩ := hp
          cases p0 <;> simp [nested2PipeProj] at hpp <;> subst hpp <;> simp [LLBCSharp.AbsProj.containsSym] at hps
        | _ => rw [hτs] at hp; cases hp

private theorem lowerNested2MainMap_empty (outerLoanOf : LLBCSharp.SymId → LLBC.Loan)
    (tps : List TyParamDecl) (θ : TySubst) :
    lowerNested2MainMap outerLoanOf tps θ (fun _ => ([], [])) (fun _ => []) = fun _ => ([], []) := by
  funext r; dsimp only [lowerNested2MainMap]
  cases tps.find? _ with
  | none => rfl
  | some tp =>
    dsimp only
    cases tp.implicitRegion <;> cases LLBCSharp.toSymbolicTy (θ tp.id) <;> try rfl
    dsimp only; split <;> rfl

private theorem lowerNested2PipeMap_empty (outerLoanOf : LLBCSharp.SymId → LLBC.Loan)
    (tps : List TyParamDecl) (θ : TySubst) :
    lowerNested2PipeMap outerLoanOf tps θ (fun _ => []) = fun _ => [] := by
  funext r; dsimp only [lowerNested2PipeMap]
  cases tps.find? _ with
  | none => rfl
  | some tp =>
    dsimp only
    cases tp.implicitRegion <;> cases LLBCSharp.toSymbolicTy (θ tp.id) <;> rfl

private theorem gAbsMap_containsLoan_append_left
    {A₀ A₁ : LLBC.RegionVar → List GVal × List GAbsProj}
    {P₀ P₁ M₀ M₁ : LLBC.RegionVar → List GAbsProj} {ℓ : LLBC.Loan}
    (h : GAbsMap.containsLoan A₀ P₀ M₀ ℓ) :
    GAbsMap.containsLoan (fun r => ((A₀ r).1 ++ (A₁ r).1, (A₀ r).2 ++ (A₁ r).2))
      (fun r => P₀ r ++ P₁ r) (fun r => M₀ r ++ M₁ r) ℓ := by
  obtain ⟨r, hr | hr | hr | hr⟩ := h
  · exact ⟨r, .inl (by simp [List.any_append, hr])⟩
  · exact ⟨r, .inr (.inl (by simp [List.any_append, hr]))⟩
  · exact ⟨r, .inr (.inr (.inl (by simp [List.any_append, hr])))⟩
  · exact ⟨r, .inr (.inr (.inr (by simp [List.any_append, hr])))⟩

private theorem gAbsMap_containsLoan_append_right
    {A₀ A₁ : LLBC.RegionVar → List GVal × List GAbsProj}
    {P₀ P₁ M₀ M₁ : LLBC.RegionVar → List GAbsProj} {ℓ : LLBC.Loan}
    (h : GAbsMap.containsLoan A₁ P₁ M₁ ℓ) :
    GAbsMap.containsLoan (fun r => ((A₀ r).1 ++ (A₁ r).1, (A₀ r).2 ++ (A₁ r).2))
      (fun r => P₀ r ++ P₁ r) (fun r => M₀ r ++ M₁ r) ℓ := by
  obtain ⟨r, hr | hr | hr | hr⟩ := h
  · exact ⟨r, .inl (by simp [List.any_append, hr])⟩
  · exact ⟨r, .inr (.inl (by simp [List.any_append, hr]))⟩
  · exact ⟨r, .inr (.inr (.inl (by simp [List.any_append, hr])))⟩
  · exact ⟨r, .inr (.inr (.inr (by simp [List.any_append, hr])))⟩

theorem initExternGen_substNested2 (outerLoanOf : LLBCSharp.SymId → LLBC.Loan)
    (hinj : Function.Injective outerLoanOf)
    {tps : List TyParamDecl} {fnRegs : List LLBC.RegionVar} {θ : TySubst}
    (hval : ValidTySubstNested2 tps fnRegs θ) (hnd_id : (tps.map TyParamDecl.id).Nodup)
    (_himp : ∀ tp ∈ tps, tp.noBorrows = false → ∃ r_tp, tp.implicitRegion = some r_tp)
    (himp_uniq : ∀ tp₁ ∈ tps, ∀ tp₂ ∈ tps, ∀ r,
      tp₁.implicitRegion = some r → tp₂.implicitRegion = some r → tp₁.id = tp₂.id)
    (himp_disj : ∀ tp ∈ tps, ∀ r_tp, tp.implicitRegion = some r_tp → r_tp ∉ fnRegs)
    {Ω : GState} {τ : GTy} {A : LLBC.RegionVar → List GVal × List GAbsProj}
    {P M : LLBC.RegionVar → List GAbsProj}
    (hext : InitExternGen tps Ω τ A P M)
    (htv : tvarIn tps τ = true) (hexp : explicitRegsIn fnRegs τ = true)
    (htop : tvarTopOrPairOnly tps τ = true) (hadt : adtTyArgsNoBorrows tps τ = true)
    (hdisj : ExplicitLoansDisjoint outerLoanOf Ω)
    (hnoLoanOf : ∀ σ ℓ, GAbsMap.containsLoan A P M ℓ → outerLoanOf σ ≠ ℓ) :
    LLBCSharp.InitExternNested (substGStateNested2 outerLoanOf tps θ Ω) (substGTySym θ τ)
      (lowerNested2MainMap outerLoanOf tps θ A M) (lowerNested2PipeMap outerLoanOf tps θ M) := by
  induction hext with
  | symbolic hnoBor =>
    have hb := substGTySym_hasBorrows_false_of_hasBorrowsOf_false_nested2 hval hnoBor
    rw [lowerNested2MainMap_empty, lowerNested2PipeMap_empty]
    exact .base (.symbolic hb)
  | pair h₀ h₁ hdl hds ih₀ ih₁ =>
    rename_i τ₀ τ₁ A₀ A₁ P₀ P₁ M₀ M₁
    simp only [tvarIn, explicitRegsIn, tvarTopOrPairOnly, adtTyArgsNoBorrows, Bool.and_eq_true] at htv hexp htop hadt
    rw [substGTySym_pair, lowerNested2MainMap_append, lowerNested2PipeMap_append]
    have hnl₀ : ∀ σ ℓ, GAbsMap.containsLoan A₀ P₀ M₀ ℓ → outerLoanOf σ ≠ ℓ :=
      fun σ ℓ h => hnoLoanOf σ ℓ (gAbsMap_containsLoan_append_left h)
    have hnl₁ : ∀ σ ℓ, GAbsMap.containsLoan A₁ P₁ M₁ ℓ → outerLoanOf σ ≠ ℓ :=
      fun σ ℓ h => hnoLoanOf σ ℓ (gAbsMap_containsLoan_append_right h)
    refine .pair (ih₀ htv.1 hexp.1 htop.1 hadt.1 hnl₀) (ih₁ htv.2 hexp.2 htop.2 hadt.2 hnl₁) ?_ ?_
    · intro ℓ ha₀
      rcases absMap_containsLoan_lowerNested2_imp ha₀ with hl₀ | ⟨σ, hs₀, rfl⟩
      · constructor
        · intro ha₁
          rcases absMap_containsLoan_lowerNested2_imp (.inl ha₁) with hl₁ | ⟨σ, _, hσ⟩
          · exact hdl ℓ hl₀ hl₁
          · exact hnl₀ σ ℓ hl₀ hσ
        · intro hp₁
          rcases absMap_containsLoan_lowerNested2_imp (.inr hp₁) with hl₁ | ⟨σ, _, hσ⟩
          · exact hdl ℓ hl₀ hl₁
          · exact hnl₀ σ ℓ hl₀ hσ
      · constructor
        · intro ha₁
          rcases absMap_containsLoan_lowerNested2_imp (.inl ha₁) with hl₁ | ⟨σ', hs₁, hσ⟩
          · exact hnl₁ σ (outerLoanOf σ) hl₁ rfl
          · exact hds σ' (hinj hσ ▸ hs₀) hs₁
        · intro hp₁
          rcases absMap_containsLoan_lowerNested2_imp (.inr hp₁) with hl₁ | ⟨σ', hs₁, hσ⟩
          · exact hnl₁ σ (outerLoanOf σ) hl₁ rfl
          · exact hds σ' (hinj hσ ▸ hs₀) hs₁
    · intro σ ha₀
      have hs₀ := absMap_containsSym_lowerNested2_imp (P := P₀) ha₀
      exact ⟨fun ha₁ => hds σ hs₀ (absMap_containsSym_lowerNested2_imp (P := P₁) (.inl ha₁)),
             fun hp₁ => hds σ hs₀ (absMap_containsSym_lowerNested2_imp (P := P₁) (.inr hp₁))⟩
  | shared hnoBor hfreshLoan =>
    rename_i ρ τ ℓ
    simp only [tvarIn] at htv
    simp only [explicitRegsIn, Bool.and_eq_true] at hexp
    have hb := substGTySym_hasBorrows_false_of_hasBorrowsOf_false_nested2 hval hnoBor
    have hfln := substGStateNested2_freshLoan outerLoanOf tps θ hfreshLoan
      (fun σ => hnoLoanOf σ ℓ ⟨ρ, .inl (List.any_eq_true.mpr ⟨.borrowShr ℓ τ, by simp, by simp [GVal.containsLoan]⟩)⟩)
    have hm : lowerNested2MainMap outerLoanOf tps θ
        (fun r => (if r == ρ then [.borrowShr ℓ τ] else [], [])) (fun _ => []) =
        fun r => if r == ρ then ([.borrowShr ℓ (substGTySym θ τ)], []) else ([], []) := by
      funext r; dsimp only [lowerNested2MainMap]
      by_cases hrr : r == ρ
      · have heq : r = ρ := beq_iff_eq.mp hrr; subst heq
        rw [(nested2_find?_none_of_static_or_fnRegs hval hexp.1).1]; simp [substGValNested2]
      · cases tps.find? _ with
        | none => simp [hrr]
        | some tp =>
          dsimp only
          cases tp.implicitRegion <;> cases LLBCSharp.toSymbolicTy (θ tp.id) <;> simp [hrr]
    rw [substGTySym_ref, hm, lowerNested2PipeMap_empty]
    exact .base (.shared hb hfln)
  | mutPlain hnoBor hfreshLoan =>
    rename_i ρ τ ℓ
    simp only [tvarIn] at htv
    simp only [explicitRegsIn, Bool.and_eq_true] at hexp
    have hb := substGTySym_hasBorrows_false_of_hasBorrowsOf_false_nested2 hval hnoBor
    have hfln := substGStateNested2_freshLoan outerLoanOf tps θ hfreshLoan
      (fun σ => hnoLoanOf σ ℓ ⟨ρ, .inl (List.any_eq_true.mpr ⟨.borrowMut ℓ (.ignored τ), by simp, by simp [GVal.containsLoan]⟩)⟩)
    have hm : lowerNested2MainMap outerLoanOf tps θ
        (fun r => (if r == ρ then [.borrowMut ℓ (.ignored τ)] else [], [])) (fun _ => []) =
        fun r => if r == ρ then ([.borrowMut ℓ (.ignored (substGTySym θ τ))], []) else ([], []) := by
      funext r; dsimp only [lowerNested2MainMap]
      by_cases hrr : r == ρ
      · have heq : r = ρ := beq_iff_eq.mp hrr; subst heq
        rw [(nested2_find?_none_of_static_or_fnRegs hval hexp.1).1]; simp [substGValNested2]
      · cases tps.find? _ with
        | none => simp [hrr]
        | some tp =>
          dsimp only
          cases tp.implicitRegion <;> cases LLBCSharp.toSymbolicTy (θ tp.id) <;> simp [hrr]
    rw [substGTySym_refMut, hm, lowerNested2PipeMap_empty]
    exact .base (.mut hb hfln)
  | mutNestedTvar htp hnb _ =>
    exfalso
    simp only [tvarTopOrPairOnly, noBorrowTvarIn] at htop
    rw [find?_id_eq_some_of_nodup hnd_id htp] at htop
    cases hnb.symm.trans htop
  | symProjTvar htp hnb hreg hfreshSym =>
    rename_i tp r_tp σ_ext
    have hfs := substGStateNested2_freshSym outerLoanOf tps θ hfreshSym
    have hfln := substGStateNested2_freshLoan_outer outerLoanOf hinj tps θ hfreshSym hdisj
    rcases ValidTySubstNested2.shape_cases hval htp with ⟨hb, _⟩ |
        ⟨ρ_out, τ_in, ρ_in, hτs, hbor, hflat, _, _, _, hself, hed, _, _⟩
    · have hm : lowerNested2MainMap outerLoanOf tps θ (fun _ => ([], []))
          (fun r => if r == r_tp then [.projBorrows σ_ext (.tvar tp.id) [r_tp]] else []) =
          fun _ => ([], []) := by
        funext r; dsimp only [lowerNested2MainMap]
        cases hf : tps.find? _ with
        | none => rfl
        | some tp' =>
          have hsat := List.find?_some (p := fun tp' : TyParamDecl =>
            match LLBCSharp.toSymbolicTy (θ tp'.id) with
            | .refMut ρ_o τ_i => τ_i.hasBorrows && ((r == ρ_o) || (τ_i.allRegions.eraseDups == [r]))
            | _ => false) hf
          have htp' := List.mem_of_find?_eq_some hf
          dsimp only
          cases hreg' : tp'.implicitRegion with
          | none => rfl
          | some r_tp' =>
            cases hτs' : LLBCSharp.toSymbolicTy (θ tp'.id) with
            | refMut ρ_o τ_i =>
              rw [hτs'] at hsat
              simp only [Bool.and_eq_true] at hsat
              have hne_id : tp'.id ≠ tp.id := fun heq => by
                rw [heq] at hτs'; rw [hτs'] at hb; simp [LLBCSharp.Ty.hasBorrows] at hb
              have hne_r : (r_tp' == r_tp) = false := beq_false_of_ne fun heq =>
                hne_id (himp_uniq tp' htp' tp htp r_tp (heq ▸ hreg') hreg)
              dsimp only; split <;> simp [hne_r]
            | _ => rfl
      have hp : lowerNested2PipeMap outerLoanOf tps θ
          (fun r => if r == r_tp then [.projBorrows σ_ext (.tvar tp.id) [r_tp]] else []) =
          fun _ => [] := by
        funext r; dsimp only [lowerNested2PipeMap]
        cases hf : tps.find? _ with
        | none => rfl
        | some tp' =>
          have hsat := List.find?_some (p := fun tp' : TyParamDecl =>
            match LLBCSharp.toSymbolicTy (θ tp'.id) with
            | .refMut _ τ_i => τ_i.hasBorrows && (τ_i.allRegions.eraseDups == [r])
            | _ => false) hf
          have htp' := List.mem_of_find?_eq_some hf
          dsimp only
          cases hreg' : tp'.implicitRegion with
          | none => rfl
          | some r_tp' =>
            cases hτs' : LLBCSharp.toSymbolicTy (θ tp'.id) with
            | refMut ρ_o τ_i =>
              rw [hτs'] at hsat; simp only [Bool.and_eq_true] at hsat
              have hne_id : tp'.id ≠ tp.id := fun heq => by
                rw [heq] at hτs'; rw [hτs'] at hb; simp [LLBCSharp.Ty.hasBorrows] at hb
              have hne_r : (r_tp' == r_tp) = false := beq_false_of_ne fun heq =>
                hne_id (himp_uniq tp' htp' tp htp r_tp (heq ▸ hreg') hreg)
              simp [hne_r]
            | _ => rfl
      rw [hm, hp]
      exact .base (.symbolic hb)
    · have hτs' : substGTySym θ (.tvar tp.id) = .refMut ρ_out τ_in := hτs
      have hne_ro_ri : ρ_out ≠ ρ_in := ValidTySubstNested2.nested2_regions_ne hself hed
      have hm : lowerNested2MainMap outerLoanOf tps θ (fun _ => ([], []))
          (fun r => if r == r_tp then [.projBorrows σ_ext (.tvar tp.id) [r_tp]] else []) =
          fun ρ => (if ρ == ρ_out then [.borrowMut (outerLoanOf σ_ext) (.ignored τ_in)] else [],
                    if τ_in.containsRegion ρ then [.projBorrows σ_ext τ_in [ρ]] else []) := by
        funext ρ; dsimp only [lowerNested2MainMap]
        by_cases hro : ρ = ρ_out
        · subst hro
          rw [nested2_find?_eq_some_of_mem_allRegions hval hnd_id htp hτs hbor hed (.inl rfl)]
          simp [hreg, hτs, nested2OuterVal, hself]
        · by_cases hri : ρ = ρ_in
          · subst hri
            rw [nested2_find?_eq_some_of_mem_allRegions hval hnd_id htp hτs hbor hed (.inr rfl)]
            have hcr := (ValidTySubstNested2.nested2_containsRegion_iff hed (r := ρ)).mpr rfl
            simp [hreg, hτs, beq_false_of_ne hro, hcr, nested2MainProj]
          · have hcr : τ_in.containsRegion ρ = false := Bool.eq_false_iff.mpr fun h =>
              hri ((ValidTySubstNested2.nested2_containsRegion_iff hed (r := ρ)).mp h)
            simp only [beq_false_of_ne hro, hcr]
            cases hf : tps.find? _ with
            | none => rfl
            | some tp' =>
              have hsat := List.find?_some (p := fun tp' : TyParamDecl =>
                match LLBCSharp.toSymbolicTy (θ tp'.id) with
                | .refMut ρ_o τ_i => τ_i.hasBorrows && ((ρ == ρ_o) || (τ_i.allRegions.eraseDups == [ρ]))
                | _ => false) hf
              have htp' := List.mem_of_find?_eq_some hf
              dsimp only
              cases hreg' : tp'.implicitRegion with
              | none => rfl
              | some r_tp' =>
                cases hτs'' : LLBCSharp.toSymbolicTy (θ tp'.id) with
                | refMut ρ_o τ_i =>
                  rw [hτs''] at hsat; simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hsat
                  have hne_id : tp'.id ≠ tp.id := fun heq => by
                    rw [heq, hτs] at hτs''; cases hτs''
                    rcases hsat.2 with h1 | h2
                    · exact hro h1
                    · rw [hed, List.singleton_inj] at h2; exact hri h2.symm
                  have hne_r : (r_tp' == r_tp) = false := beq_false_of_ne fun heq =>
                    hne_id (himp_uniq tp' htp' tp htp r_tp (heq ▸ hreg') hreg)
                  dsimp only; split <;> simp [hne_r]
                | _ => rfl
      have hp : lowerNested2PipeMap outerLoanOf tps θ
          (fun r => if r == r_tp then [.projBorrows σ_ext (.tvar tp.id) [r_tp]] else []) =
          fun ρ => if τ_in.containsRegion ρ then [.pendingProjLoans (outerLoanOf σ_ext) τ_in [ρ]] else [] := by
        funext ρ; dsimp only [lowerNested2PipeMap]
        by_cases hri : ρ = ρ_in
        · subst hri
          rw [nested2_find?_pipe_eq_some_of_mem hval hnd_id htp hτs hbor hed]
          have hcr := (ValidTySubstNested2.nested2_containsRegion_iff hed (r := ρ)).mpr rfl
          simp [hreg, hτs, hcr, nested2PipeProj]
        · have hcr : τ_in.containsRegion ρ = false := Bool.eq_false_iff.mpr fun h =>
            hri ((ValidTySubstNested2.nested2_containsRegion_iff hed (r := ρ)).mp h)
          simp only [hcr]
          cases hf : tps.find? _ with
          | none => rfl
          | some tp' =>
            have hsat := List.find?_some (p := fun tp' : TyParamDecl =>
              match LLBCSharp.toSymbolicTy (θ tp'.id) with
              | .refMut _ τ_i => τ_i.hasBorrows && (τ_i.allRegions.eraseDups == [ρ])
              | _ => false) hf
            have htp' := List.mem_of_find?_eq_some hf
            dsimp only
            cases hreg' : tp'.implicitRegion with
            | none => rfl
            | some r_tp' =>
              cases hτs'' : LLBCSharp.toSymbolicTy (θ tp'.id) with
              | refMut ρ_o τ_i =>
                rw [hτs''] at hsat; simp only [Bool.and_eq_true, beq_iff_eq] at hsat
                have hne_id : tp'.id ≠ tp.id := fun heq => by
                  rw [heq, hτs] at hτs''; cases hτs''
                  rw [hed, List.singleton_inj] at hsat; exact hri hsat.2.symm
                have hne_r : (r_tp' == r_tp) = false := beq_false_of_ne fun heq =>
                  hne_id (himp_uniq tp' htp' tp htp r_tp (heq ▸ hreg') hreg)
                simp [hne_r]
              | _ => rfl
      have hnr_in : τ_in.noRefInRef = true := by
        have hnr := ValidTySubstNested2.noRefInRef hval htp
        rw [hτs] at hnr; exact hnr
      rw [hτs', hm, hp]
      exact .refMutNested hbor hflat hself hfln hfs hnr_in
  | symProjAdt hbor hregs hfreshSym =>
    rename_i s σ_ext
    have hnb_tvar : noBorrowTvarIn tps (.adt s) = true := by
      simpa [tvarTopOrPairOnly] using htop
    have hadt_args : GTyList.hasBorrowsOf tps s.typeArgs = false := by
      cases s; simp only [adtTyArgsNoBorrows, adtTyArgsNoBorrowsAdt, Bool.and_eq_true, Bool.not_eq_true'] at hadt
      exact hadt.1
    have hexp_rs : ∀ r ∈ s.regionArgs, r ∈ fnRegs := by
      intro r hr
      cases s; simp only [explicitRegsIn, explicitRegsInAdt, Bool.and_eq_true, List.all_eq_true,
        List.contains_iff_mem] at hexp
      exact hexp.1 r hr
    let s' := substGAdtSpec θ s
    have hs'_rs : s'.regionArgs = s.regionArgs := by cases s; rfl
    have hs'_args : s'.typeArgs = substGTyList θ s.typeArgs := by cases s; rfl
    have hargs_nb : s'.typeArgs.hasBorrows = false := by
      rw [hs'_args, substGTyList_hasBorrows_of_noBorrowTvarInList hval]
      · exact hadt_args
      · cases s; exact hnb_tvar
    have hbor_c : (LLBCSharp.Ty.adt s').hasBorrows = true := by
      simp [LLBCSharp.Ty.hasBorrows, LLBC.AdtSpec.hasBorrows_eq, hs'_rs]; exact .inl hregs
    have hflat_c : (LLBCSharp.Ty.adt s').flatMut = true := by
      simp [LLBCSharp.Ty.flatMut, LLBC.AdtSpec.flatMut_eq, hargs_nb]
    have hfs := substGStateNested2_freshSym outerLoanOf tps θ hfreshSym
    have hm : lowerNested2MainMap outerLoanOf tps θ
        (fun r => ([], if s.regionArgs.contains r then [.projBorrows σ_ext (.adt s) [r]] else []))
        (fun _ => []) =
        fun r => if (LLBCSharp.Ty.adt s').containsRegion r then
          ([], [.projBorrows σ_ext (.adt s') [r]]) else ([], []) := by
      funext r
      have hcr : (LLBCSharp.Ty.adt s').containsRegion r = s.regionArgs.contains r := by
        simp [LLBCSharp.Ty.containsRegion, hs'_rs,
          tyList_containsRegion_false_of_hasBorrows_false _ hargs_nb r]
      rw [hcr]; dsimp only [lowerNested2MainMap]
      by_cases hmem : r ∈ s.regionArgs
      · have hfind : tps.find? (fun tp => tp.implicitRegion == some r) = none := by
          rw [List.find?_eq_none]
          intro tp htp hsat
          exact himp_disj tp htp r (beq_iff_eq.mp hsat) (hexp_rs r hmem)
        have hmap : mapRegion tps θ r = [r] := by simp [mapRegion, hfind]
        rw [(nested2_find?_none_of_mem_fnRegs hval (hexp_rs r hmem)).1]
        dsimp only
        simp [hmem, substGAbsProj?, hmap, s']
        rfl
      · have hmc : s.regionArgs.contains r = false := Bool.eq_false_iff.mpr (by simpa using hmem)
        simp only [hmc]
        cases tps.find? _ with
        | none => simp
        | some tp =>
          dsimp only
          cases tp.implicitRegion <;> cases LLBCSharp.toSymbolicTy (θ tp.id) <;> simp
    have hτ_c : substGTySym θ (.adt s) = .adt s' := rfl
    rw [hτ_c, hm, lowerNested2PipeMap_empty]
    exact .base (.symProj hbor_c hflat_c hfs rfl rfl)

theorem gAbsMap_containsSym_append_left
    {A₀ A₁ : LLBC.RegionVar → List GVal × List GAbsProj}
    {P₀ P₁ M₀ M₁ : LLBC.RegionVar → List GAbsProj} {σ : LLBCSharp.SymId}
    (h : GAbsMap.containsSym A₀ P₀ M₀ σ) :
    GAbsMap.containsSym (fun r => ((A₀ r).1 ++ (A₁ r).1, (A₀ r).2 ++ (A₁ r).2))
      (fun r => P₀ r ++ P₁ r) (fun r => M₀ r ++ M₁ r) σ := by
  obtain ⟨r, hr | hr | hr | hr⟩ := h
  · exact ⟨r, .inl (by simp [List.any_append, hr])⟩
  · exact ⟨r, .inr (.inl (by simp [List.any_append, hr]))⟩
  · exact ⟨r, .inr (.inr (.inl (by simp [List.any_append, hr])))⟩
  · exact ⟨r, .inr (.inr (.inr (by simp [List.any_append, hr])))⟩

theorem gAbsMap_containsSym_append_right
    {A₀ A₁ : LLBC.RegionVar → List GVal × List GAbsProj}
    {P₀ P₁ M₀ M₁ : LLBC.RegionVar → List GAbsProj} {σ : LLBCSharp.SymId}
    (h : GAbsMap.containsSym A₁ P₁ M₁ σ) :
    GAbsMap.containsSym (fun r => ((A₀ r).1 ++ (A₁ r).1, (A₀ r).2 ++ (A₁ r).2))
      (fun r => P₀ r ++ P₁ r) (fun r => M₀ r ++ M₁ r) σ := by
  obtain ⟨r, hr | hr | hr | hr⟩ := h
  · exact ⟨r, .inl (by simp [List.any_append, hr])⟩
  · exact ⟨r, .inr (.inl (by simp [List.any_append, hr]))⟩
  · exact ⟨r, .inr (.inr (.inl (by simp [List.any_append, hr])))⟩
  · exact ⟨r, .inr (.inr (.inr (by simp [List.any_append, hr])))⟩

theorem initExternGenList_substNested2 (outerLoanOf : LLBCSharp.SymId → LLBC.Loan)
    (hinj : Function.Injective outerLoanOf)
    {tps : List TyParamDecl} {fnRegs : List LLBC.RegionVar} {θ : TySubst}
    (hval : ValidTySubstNested2 tps fnRegs θ) (hnd_id : (tps.map TyParamDecl.id).Nodup)
    (himp : ∀ tp ∈ tps, tp.noBorrows = false → ∃ r_tp, tp.implicitRegion = some r_tp)
    (himp_uniq : ∀ tp₁ ∈ tps, ∀ tp₂ ∈ tps, ∀ r,
      tp₁.implicitRegion = some r → tp₂.implicitRegion = some r → tp₁.id = tp₂.id)
    (himp_disj : ∀ tp ∈ tps, ∀ r_tp, tp.implicitRegion = some r_tp → r_tp ∉ fnRegs)
    {Ω : GState} {τs : List GTy}
    {A : LLBC.RegionVar → List GVal × List GAbsProj} {P M : LLBC.RegionVar → List GAbsProj}
    (hext : InitExternGenList tps Ω τs A P M)
    (htv : ∀ τ ∈ τs, tvarIn tps τ = true) (hexp : ∀ τ ∈ τs, explicitRegsIn fnRegs τ = true)
    (htop : ∀ τ ∈ τs, tvarTopOrPairOnly tps τ = true)
    (hadt : ∀ τ ∈ τs, adtTyArgsNoBorrows tps τ = true)
    (hdisj : ExplicitLoansDisjoint outerLoanOf Ω)
    (hnoLoanOf : ∀ σ ℓ, GAbsMap.containsLoan A P M ℓ → outerLoanOf σ ≠ ℓ) :
    LLBCSharp.InitExternNestedList (substGStateNested2 outerLoanOf tps θ Ω) (τs.map (substGTySym θ))
      (lowerNested2MainMap outerLoanOf tps θ A M) (lowerNested2PipeMap outerLoanOf tps θ M) := by
  induction hext with
  | nil =>
    rw [lowerNested2MainMap_empty, lowerNested2PipeMap_empty]
    exact .nil
  | cons hh ht hdl hds ih =>
    rename_i τ τs A_h A_t P_h P_t M_h M_t
    rw [List.map_cons, lowerNested2MainMap_append, lowerNested2PipeMap_append]
    have hnl_h : ∀ σ ℓ, GAbsMap.containsLoan A_h P_h M_h ℓ → outerLoanOf σ ≠ ℓ :=
      fun σ ℓ h => hnoLoanOf σ ℓ (gAbsMap_containsLoan_append_left h)
    have hnl_t : ∀ σ ℓ, GAbsMap.containsLoan A_t P_t M_t ℓ → outerLoanOf σ ≠ ℓ :=
      fun σ ℓ h => hnoLoanOf σ ℓ (gAbsMap_containsLoan_append_right h)
    refine .cons
      (initExternGen_substNested2 outerLoanOf hinj hval hnd_id himp himp_uniq himp_disj hh
        (htv τ List.mem_cons_self) (hexp τ List.mem_cons_self)
        (htop τ List.mem_cons_self) (hadt τ List.mem_cons_self) hdisj hnl_h)
      (ih (fun t h => htv t (List.mem_cons_of_mem _ h))
          (fun t h => hexp t (List.mem_cons_of_mem _ h))
          (fun t h => htop t (List.mem_cons_of_mem _ h))
          (fun t h => hadt t (List.mem_cons_of_mem _ h)) hnl_t)
      ?_ ?_
    · intro ℓ ha₀
      rcases absMap_containsLoan_lowerNested2_imp ha₀ with hl₀ | ⟨σ, hs₀, rfl⟩
      · constructor
        · intro ha₁
          rcases absMap_containsLoan_lowerNested2_imp (.inl ha₁) with hl₁ | ⟨σ, _, hσ⟩
          · exact hdl ℓ hl₀ hl₁
          · exact hnl_h σ ℓ hl₀ hσ
        · intro hp₁
          rcases absMap_containsLoan_lowerNested2_imp (.inr hp₁) with hl₁ | ⟨σ, _, hσ⟩
          · exact hdl ℓ hl₀ hl₁
          · exact hnl_h σ ℓ hl₀ hσ
      · constructor
        · intro ha₁
          rcases absMap_containsLoan_lowerNested2_imp (.inl ha₁) with hl₁ | ⟨σ', hs₁, hσ⟩
          · exact hnl_t σ (outerLoanOf σ) hl₁ rfl
          · exact hds σ' (hinj hσ ▸ hs₀) hs₁
        · intro hp₁
          rcases absMap_containsLoan_lowerNested2_imp (.inr hp₁) with hl₁ | ⟨σ', hs₁, hσ⟩
          · exact hnl_t σ (outerLoanOf σ) hl₁ rfl
          · exact hds σ' (hinj hσ ▸ hs₀) hs₁
    · intro σ ha₀
      have hs₀ := absMap_containsSym_lowerNested2_imp (P := P_h) ha₀
      exact ⟨fun ha₁ => hds σ hs₀ (absMap_containsSym_lowerNested2_imp (P := P_t) (.inl ha₁)),
             fun hp₁ => hds σ hs₀ (absMap_containsSym_lowerNested2_imp (P := P_t) (.inr hp₁))⟩



theorem substSymBNested2_eq_sym_of_hasBorrows_false
    (outerLoanOf : LLBCSharp.SymId → LLBC.Loan) (σ : LLBCSharp.SymId) {τ : LLBCSharp.Ty}
    (hb : τ.hasBorrows = false) :
    substSymBNested2 outerLoanOf σ τ = .sym σ τ := by
  cases τ <;> simp_all [substSymBNested2, LLBCSharp.Ty.hasBorrows]

theorem projOutputGen_substNested2 (outerLoanOf : LLBCSharp.SymId → LLBC.Loan)
    (hinj : Function.Injective outerLoanOf)
    {tps : List TyParamDecl} {fnRegs : List LLBC.RegionVar} {θ : TySubst}
    (hval : ValidTySubstNested2 tps fnRegs θ) (hnd_id : (tps.map TyParamDecl.id).Nodup)
    (himp_uniq : ∀ tp₁ ∈ tps, ∀ tp₂ ∈ tps, ∀ r,
      tp₁.implicitRegion = some r → tp₂.implicitRegion = some r → tp₁.id = tp₂.id)
    (himp_disj : ∀ tp ∈ tps, ∀ r_tp, tp.implicitRegion = some r_tp → r_tp ∉ fnRegs)
    {Ω : GState} {τ : GTy} {v : GVal}
    {A : LLBC.RegionVar → List GVal × List GAbsProj} {P M : LLBC.RegionVar → List GAbsProj}
    (hproj : ProjOutputGen tps Ω τ v A P M)
    (htv : tvarIn tps τ = true) (hexp : explicitRegsIn fnRegs τ = true)
    (htop : tvarTopOrPairOnly tps τ = true) (hadt : adtTyArgsNoBorrows tps τ = true)
    (hdisj : ExplicitLoansDisjoint outerLoanOf Ω)
    (hnoLoanOf : ∀ σ ℓ, (v.containsLoan ℓ = true ∨ GAbsMap.containsLoan A P M ℓ) → outerLoanOf σ ≠ ℓ) :
    LLBCSharp.ProjOutputNested (substGStateNested2 outerLoanOf tps θ Ω) (substGTySym θ τ)
      (substGValNested2 outerLoanOf θ v)
      (lowerNested2MainMap outerLoanOf tps θ A M) (lowerNested2PipeMap outerLoanOf tps θ M) := by
  induction hproj with
  | symbolic hnoBor hfreshSym =>
    have hb := substGTySym_hasBorrows_false_of_hasBorrowsOf_false_nested2 hval hnoBor
    have hfs := substGStateNested2_freshSym outerLoanOf tps θ hfreshSym
    rw [lowerNested2MainMap_empty, lowerNested2PipeMap_empty]
    exact .base (.symbolic hb hfs)
  | pair h₀ h₁ hdp ih₀ ih₁ =>
    rename_i τ₀ τ₁ v₀ v₁ A₀ A₁ P₀ P₁ M₀ M₁
    simp only [tvarIn, explicitRegsIn, tvarTopOrPairOnly, adtTyArgsNoBorrows, Bool.and_eq_true] at htv hexp htop hadt
    rw [substGTySym_pair, lowerNested2MainMap_append, lowerNested2PipeMap_append]
    have hnl₀ : ∀ σ ℓ, (v₀.containsLoan ℓ = true ∨ GAbsMap.containsLoan A₀ P₀ M₀ ℓ) → outerLoanOf σ ≠ ℓ := by
      intro σ ℓ h; apply hnoLoanOf σ ℓ
      rcases h with hv | ha
      · exact .inl (by simp [GVal.containsLoan, hv])
      · exact .inr (gAbsMap_containsLoan_append_left ha)
    have hnl₁ : ∀ σ ℓ, (v₁.containsLoan ℓ = true ∨ GAbsMap.containsLoan A₁ P₁ M₁ ℓ) → outerLoanOf σ ≠ ℓ := by
      intro σ ℓ h; apply hnoLoanOf σ ℓ
      rcases h with hv | ha
      · exact .inl (by simp [GVal.containsLoan, hv])
      · exact .inr (gAbsMap_containsLoan_append_right ha)
    refine .pair (ih₀ htv.1 hexp.1 htop.1 hadt.1 hnl₀) (ih₁ htv.2 hexp.2 htop.2 hadt.2 hnl₁) ⟨?_, ?_⟩
    · intro σ hs₀
      have hsg : v₀.containsSym σ = true ∨ GAbsMap.containsSym A₀ P₀ M₀ σ := by
        rcases hs₀ with hv | ha
        · exact .inl (by simpa [substGValNested2_containsSym] using hv)
        · exact .inr (absMap_containsSym_lowerNested2_imp (P := P₀) ha)
      have hds := hdp.2 σ hsg
      refine ⟨?_, ?_, ?_⟩
      · rw [Bool.eq_false_iff]; intro h
        rw [substGValNested2_containsSym] at h; rw [h] at hds; cases hds.1
      · intro h; exact hds.2 (absMap_containsSym_lowerNested2_imp (P := P₁) (.inl h))
      · intro h; exact hds.2 (absMap_containsSym_lowerNested2_imp (P := P₁) (.inr h))
    · intro ℓ hl₀
      have hlg : (v₀.containsLoan ℓ = true ∨ GAbsMap.containsLoan A₀ P₀ M₀ ℓ) ∨
          ∃ σ, (v₀.containsSym σ = true ∨ GAbsMap.containsSym A₀ P₀ M₀ σ) ∧ outerLoanOf σ = ℓ := by
        rcases hl₀ with hv | ha
        · rcases substGValNested2_containsLoan_iff outerLoanOf θ ℓ v₀ hv with h | ⟨σ, hs, heq⟩
          · exact .inl (.inl h)
          · exact .inr ⟨σ, .inl hs, heq⟩
        · rcases absMap_containsLoan_lowerNested2_imp ha with h | ⟨σ, hs, heq⟩
          · exact .inl (.inr h)
          · exact .inr ⟨σ, .inr hs, heq⟩
      rcases hlg with h0 | ⟨σ, hs0, rfl⟩
      · have hdl := hdp.1 ℓ h0
        refine ⟨?_, ?_, ?_⟩
        · rw [Bool.eq_false_iff]; intro hv1
          rcases substGValNested2_containsLoan_iff outerLoanOf θ ℓ v₁ hv1 with h | ⟨σ, _, heq⟩
          · rw [h] at hdl; cases hdl.1
          · exact hnl₀ σ ℓ h0 heq
        · intro ha1
          rcases absMap_containsLoan_lowerNested2_imp (.inl ha1) with h | ⟨σ, _, heq⟩
          · exact hdl.2 h
          · exact hnl₀ σ ℓ h0 heq
        · intro hp1
          rcases absMap_containsLoan_lowerNested2_imp (.inr hp1) with h | ⟨σ, _, heq⟩
          · exact hdl.2 h
          · exact hnl₀ σ ℓ h0 heq
      · have hds := hdp.2 σ hs0
        refine ⟨?_, ?_, ?_⟩
        · rw [Bool.eq_false_iff]; intro hv1
          rcases substGValNested2_containsLoan_iff outerLoanOf θ (outerLoanOf σ) v₁ hv1 with h | ⟨σ', hs', heq⟩
          · exact hnl₁ σ (outerLoanOf σ) (.inl h) rfl
          · have hσeq := hinj heq
            rw [hσeq] at hs'; rw [hs'] at hds; cases hds.1
        · intro ha1
          rcases absMap_containsLoan_lowerNested2_imp (.inl ha1) with h | ⟨σ', hs', heq⟩
          · exact hnl₁ σ (outerLoanOf σ) (.inr h) rfl
          · exact hds.2 (hinj heq ▸ hs')
        · intro hp1
          rcases absMap_containsLoan_lowerNested2_imp (.inr hp1) with h | ⟨σ', hs', heq⟩
          · exact hnl₁ σ (outerLoanOf σ) (.inr h) rfl
          · exact hds.2 (hinj heq ▸ hs')
  | shared hnoBor hfreshSym hfreshLoan =>
    rename_i ρ τ σ ℓ
    simp only [explicitRegsIn, Bool.and_eq_true] at hexp
    have hb := substGTySym_hasBorrows_false_of_hasBorrowsOf_false_nested2 hval hnoBor
    have hfs := substGStateNested2_freshSym outerLoanOf tps θ hfreshSym
    have hfln := substGStateNested2_freshLoan outerLoanOf tps θ hfreshLoan
      (fun σ' => hnoLoanOf σ' ℓ (.inl (by simp [GVal.containsLoan])))
    have hm : lowerNested2MainMap outerLoanOf tps θ
        (fun r => (if r == ρ then [.loanShr ℓ (.sym σ τ)] else [], [])) (fun _ => []) =
        fun r => (if r == ρ then [.loanShr ℓ (LLBCSharp.Val.mkSym σ (substGTySym θ τ))] else [], []) := by
      funext r; dsimp only [lowerNested2MainMap]
      by_cases hrr : r == ρ
      · have heq : r = ρ := beq_iff_eq.mp hrr; subst heq
        rw [(nested2_find?_none_of_static_or_fnRegs hval hexp.1).1]; simp [substGValNested2, LLBCSharp.Val.mkSym, hb]
      · cases tps.find? _ with
        | none => simp [hrr]
        | some tp =>
          dsimp only; cases tp.implicitRegion <;> cases LLBCSharp.toSymbolicTy (θ tp.id) <;> simp [hrr]
    rw [substGTySym_ref, hm, lowerNested2PipeMap_empty]
    dsimp only [substGValNested2]
    exact .base (.shared (ρ := ρ) (flatMut_of_hasBorrows_false_n2 hb) hfs hfln
      (noRefInRef_of_hasBorrows_false_n2 _ hb) (hasTopRef_false_of_hasBorrows_false_n2 hb))
  | mutPlain hnoBor hfreshSym hfreshLoan =>
    rename_i ρ τ σ ℓ
    simp only [explicitRegsIn, Bool.and_eq_true] at hexp
    have hb := substGTySym_hasBorrows_false_of_hasBorrowsOf_false_nested2 hval hnoBor
    have hfs := substGStateNested2_freshSym outerLoanOf tps θ hfreshSym
    have hfln := substGStateNested2_freshLoan outerLoanOf tps θ hfreshLoan
      (fun σ' => hnoLoanOf σ' ℓ (.inl (by simp [GVal.containsLoan])))
    have hm : lowerNested2MainMap outerLoanOf tps θ
        (fun r => (if r == ρ then [.loanMut ℓ τ] else [], [])) (fun _ => []) =
        fun r => (if r == ρ then [.loanMut ℓ (substGTySym θ τ)] else [], []) := by
      funext r; dsimp only [lowerNested2MainMap]
      by_cases hrr : r == ρ
      · have heq : r = ρ := beq_iff_eq.mp hrr; subst heq
        rw [(nested2_find?_none_of_static_or_fnRegs hval hexp.1).1]; simp [substGValNested2]
      · cases tps.find? _ with
        | none => simp [hrr]
        | some tp =>
          dsimp only; cases tp.implicitRegion <;> cases LLBCSharp.toSymbolicTy (θ tp.id) <;> simp [hrr]
    rw [substGTySym_refMut, hm, lowerNested2PipeMap_empty]
    dsimp only [substGValNested2]
    exact .base (.mut (ρ := ρ) hb hfs hfln)
  | mutNestedTvar htp hnb _ =>
    exfalso
    simp only [tvarTopOrPairOnly, noBorrowTvarIn] at htop
    rw [find?_id_eq_some_of_nodup hnd_id htp] at htop
    cases hnb.symm.trans htop
  | symProjTvar htp hnb hreg hfreshSym =>
    rename_i tp r_tp σ
    have hfs := substGStateNested2_freshSym outerLoanOf tps θ hfreshSym
    have hfln := substGStateNested2_freshLoan_outer outerLoanOf hinj tps θ hfreshSym hdisj
    rcases ValidTySubstNested2.shape_cases hval htp with ⟨hb, _⟩ |
        ⟨ρ_out, τ_in, ρ_in, hτs, hbor, hflat, _, _, _, hself, hed, _, _⟩
    · have hm : lowerNested2MainMap outerLoanOf tps θ (fun _ => ([], []))
          (fun r => if r == r_tp then [.projLoans σ (.tvar tp.id) [r_tp]] else []) =
          fun _ => ([], []) := by
        funext r; dsimp only [lowerNested2MainMap]
        cases hf : tps.find? _ with
        | none => rfl
        | some tp' =>
          have hsat := List.find?_some (p := fun tp' : TyParamDecl =>
            match LLBCSharp.toSymbolicTy (θ tp'.id) with
            | .refMut ρ_o τ_i => τ_i.hasBorrows && ((r == ρ_o) || (τ_i.allRegions.eraseDups == [r]))
            | _ => false) hf
          have htp' := List.mem_of_find?_eq_some hf
          dsimp only
          cases hreg' : tp'.implicitRegion with
          | none => rfl
          | some r_tp' =>
            cases hτs' : LLBCSharp.toSymbolicTy (θ tp'.id) with
            | refMut ρ_o τ_i =>
              rw [hτs'] at hsat; simp only [Bool.and_eq_true] at hsat
              have hne_id : tp'.id ≠ tp.id := fun heq => by
                rw [heq] at hτs'; rw [hτs'] at hb; simp [LLBCSharp.Ty.hasBorrows] at hb
              have hne_r : (r_tp' == r_tp) = false := beq_false_of_ne fun heq =>
                hne_id (himp_uniq tp' htp' tp htp r_tp (heq ▸ hreg') hreg)
              dsimp only; split <;> simp [hne_r]
            | _ => rfl
      have hp : lowerNested2PipeMap outerLoanOf tps θ
          (fun r => if r == r_tp then [.projLoans σ (.tvar tp.id) [r_tp]] else []) =
          fun _ => [] := by
        funext r; dsimp only [lowerNested2PipeMap]
        cases hf : tps.find? _ with
        | none => rfl
        | some tp' =>
          have hsat := List.find?_some (p := fun tp' : TyParamDecl =>
            match LLBCSharp.toSymbolicTy (θ tp'.id) with
            | .refMut _ τ_i => τ_i.hasBorrows && (τ_i.allRegions.eraseDups == [r])
            | _ => false) hf
          have htp' := List.mem_of_find?_eq_some hf
          dsimp only
          cases hreg' : tp'.implicitRegion with
          | none => rfl
          | some r_tp' =>
            cases hτs' : LLBCSharp.toSymbolicTy (θ tp'.id) with
            | refMut ρ_o τ_i =>
              rw [hτs'] at hsat; simp only [Bool.and_eq_true] at hsat
              have hne_id : tp'.id ≠ tp.id := fun heq => by
                rw [heq] at hτs'; rw [hτs'] at hb; simp [LLBCSharp.Ty.hasBorrows] at hb
              have hne_r : (r_tp' == r_tp) = false := beq_false_of_ne fun heq =>
                hne_id (himp_uniq tp' htp' tp htp r_tp (heq ▸ hreg') hreg)
              simp [hne_r]
            | _ => rfl
      have hτs' : substGTySym θ (.tvar tp.id) = LLBCSharp.toSymbolicTy (θ tp.id) := rfl
      have hv_eq : substGValNested2 outerLoanOf θ (.symB σ (.tvar tp.id)) =
          .sym σ (substGTySym θ (.tvar tp.id)) := by
        dsimp only [substGValNested2]
        exact substSymBNested2_eq_sym_of_hasBorrows_false outerLoanOf σ (by rw [hτs']; exact hb)
      rw [hv_eq, hm, hp]
      exact .base (.symbolic (by rw [hτs']; exact hb) hfs)
    · have hτs' : substGTySym θ (.tvar tp.id) = .refMut ρ_out τ_in := hτs
      have hv_eq : substGValNested2 outerLoanOf θ (.symB σ (.tvar tp.id)) =
          .borrowMut (outerLoanOf σ) (.symB σ τ_in) := by
        dsimp only [substGValNested2]
        rw [hτs']
        simp [substSymBNested2, hbor]
      have hm : lowerNested2MainMap outerLoanOf tps θ (fun _ => ([], []))
          (fun r => if r == r_tp then [.projLoans σ (.tvar tp.id) [r_tp]] else []) =
          fun ρ => (if ρ == ρ_out then [.loanMut (outerLoanOf σ) τ_in] else [],
                    if τ_in.containsRegion ρ then [.projLoans σ τ_in [ρ]] else []) := by
        funext ρ; dsimp only [lowerNested2MainMap]
        by_cases hro : ρ = ρ_out
        · subst hro
          rw [nested2_find?_eq_some_of_mem_allRegions hval hnd_id htp hτs hbor hed (.inl rfl)]
          simp [hreg, hτs, nested2OuterVal, hself]
        · by_cases hri : ρ = ρ_in
          · subst hri
            rw [nested2_find?_eq_some_of_mem_allRegions hval hnd_id htp hτs hbor hed (.inr rfl)]
            have hcr := (ValidTySubstNested2.nested2_containsRegion_iff hed (r := ρ)).mpr rfl
            simp [hreg, hτs, beq_false_of_ne hro, hcr, nested2MainProj]
          · have hcr : τ_in.containsRegion ρ = false := Bool.eq_false_iff.mpr fun h =>
              hri ((ValidTySubstNested2.nested2_containsRegion_iff hed (r := ρ)).mp h)
            simp only [beq_false_of_ne hro, hcr]
            cases hf : tps.find? _ with
            | none => rfl
            | some tp' =>
              have hsat := List.find?_some (p := fun tp' : TyParamDecl =>
                match LLBCSharp.toSymbolicTy (θ tp'.id) with
                | .refMut ρ_o τ_i => τ_i.hasBorrows && ((ρ == ρ_o) || (τ_i.allRegions.eraseDups == [ρ]))
                | _ => false) hf
              have htp' := List.mem_of_find?_eq_some hf
              dsimp only
              cases hreg' : tp'.implicitRegion with
              | none => rfl
              | some r_tp' =>
                cases hτs'' : LLBCSharp.toSymbolicTy (θ tp'.id) with
                | refMut ρ_o τ_i =>
                  rw [hτs''] at hsat; simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hsat
                  have hne_id : tp'.id ≠ tp.id := fun heq => by
                    rw [heq, hτs] at hτs''; cases hτs''
                    rcases hsat.2 with h1 | h2
                    · exact hro h1
                    · rw [hed, List.singleton_inj] at h2; exact hri h2.symm
                  have hne_r : (r_tp' == r_tp) = false := beq_false_of_ne fun heq =>
                    hne_id (himp_uniq tp' htp' tp htp r_tp (heq ▸ hreg') hreg)
                  dsimp only; split <;> simp [hne_r]
                | _ => rfl
      have hp : lowerNested2PipeMap outerLoanOf tps θ
          (fun r => if r == r_tp then [.projLoans σ (.tvar tp.id) [r_tp]] else []) =
          fun ρ => if τ_in.containsRegion ρ then [.pendingProjBorrows (outerLoanOf σ) τ_in [ρ]] else [] := by
        funext ρ; dsimp only [lowerNested2PipeMap]
        by_cases hri : ρ = ρ_in
        · subst hri
          rw [nested2_find?_pipe_eq_some_of_mem hval hnd_id htp hτs hbor hed]
          have hcr := (ValidTySubstNested2.nested2_containsRegion_iff hed (r := ρ)).mpr rfl
          simp [hreg, hτs, hcr, nested2PipeProj]
        · have hcr : τ_in.containsRegion ρ = false := Bool.eq_false_iff.mpr fun h =>
            hri ((ValidTySubstNested2.nested2_containsRegion_iff hed (r := ρ)).mp h)
          simp only [hcr]
          cases hf : tps.find? _ with
          | none => rfl
          | some tp' =>
            have hsat := List.find?_some (p := fun tp' : TyParamDecl =>
              match LLBCSharp.toSymbolicTy (θ tp'.id) with
              | .refMut _ τ_i => τ_i.hasBorrows && (τ_i.allRegions.eraseDups == [ρ])
              | _ => false) hf
            have htp' := List.mem_of_find?_eq_some hf
            dsimp only
            cases hreg' : tp'.implicitRegion with
            | none => rfl
            | some r_tp' =>
              cases hτs'' : LLBCSharp.toSymbolicTy (θ tp'.id) with
              | refMut ρ_o τ_i =>
                rw [hτs''] at hsat; simp only [Bool.and_eq_true, beq_iff_eq] at hsat
                have hne_id : tp'.id ≠ tp.id := fun heq => by
                  rw [heq, hτs] at hτs''; cases hτs''
                  rw [hed, List.singleton_inj] at hsat; exact hri hsat.2.symm
                have hne_r : (r_tp' == r_tp) = false := beq_false_of_ne fun heq =>
                  hne_id (himp_uniq tp' htp' tp htp r_tp (heq ▸ hreg') hreg)
                simp [hne_r]
              | _ => rfl
      have hnr_in : τ_in.noRefInRef = true := by
        have hnr := ValidTySubstNested2.noRefInRef hval htp
        rw [hτs] at hnr; exact hnr
      rw [hτs', hv_eq, hm, hp]
      exact .refMutNested hbor hflat hself hfln hfs hnr_in
  | symProjAdt hbor hregs hfreshSym =>
    rename_i s σ
    have hnb_tvar : noBorrowTvarIn tps (.adt s) = true := by
      simpa [tvarTopOrPairOnly] using htop
    have hadt_args : GTyList.hasBorrowsOf tps s.typeArgs = false := by
      cases s; simp only [adtTyArgsNoBorrows, adtTyArgsNoBorrowsAdt, Bool.and_eq_true, Bool.not_eq_true'] at hadt
      exact hadt.1
    have hexp_rs : ∀ r ∈ s.regionArgs, r ∈ fnRegs := by
      intro r hr
      cases s; simp only [explicitRegsIn, explicitRegsInAdt, Bool.and_eq_true, List.all_eq_true,
        List.contains_iff_mem] at hexp
      exact hexp.1 r hr
    let s' := substGAdtSpec θ s
    have hs'_rs : s'.regionArgs = s.regionArgs := by cases s; rfl
    have hs'_args : s'.typeArgs = substGTyList θ s.typeArgs := by cases s; rfl
    have hargs_nb : s'.typeArgs.hasBorrows = false := by
      rw [hs'_args, substGTyList_hasBorrows_of_noBorrowTvarInList hval]
      · exact hadt_args
      · cases s; exact hnb_tvar
    have hbor_c : (LLBCSharp.Ty.adt s').hasBorrows = true := by
      simp [LLBCSharp.Ty.hasBorrows, LLBC.AdtSpec.hasBorrows_eq, hs'_rs]; exact .inl hregs
    have hflat_c : (LLBCSharp.Ty.adt s').flatMut = true := by
      simp [LLBCSharp.Ty.flatMut, LLBC.AdtSpec.flatMut_eq, hargs_nb]
    have hfs := substGStateNested2_freshSym outerLoanOf tps θ hfreshSym
    have hm : lowerNested2MainMap outerLoanOf tps θ
        (fun r => ([], if s.regionArgs.contains r then [.projLoans σ (.adt s) [r]] else []))
        (fun _ => []) =
        fun r => if (LLBCSharp.Ty.adt s').containsRegion r then
          ([], [.projLoans σ (.adt s') [r]]) else ([], []) := by
      funext r
      have hcr : (LLBCSharp.Ty.adt s').containsRegion r = s.regionArgs.contains r := by
        simp [LLBCSharp.Ty.containsRegion, hs'_rs,
          tyList_containsRegion_false_of_hasBorrows_false _ hargs_nb r]
      rw [hcr]; dsimp only [lowerNested2MainMap]
      by_cases hmem : r ∈ s.regionArgs
      · have hfind : tps.find? (fun tp => tp.implicitRegion == some r) = none := by
          rw [List.find?_eq_none]; intro tp htp hsat
          exact himp_disj tp htp r (beq_iff_eq.mp hsat) (hexp_rs r hmem)
        have hmap : mapRegion tps θ r = [r] := by simp [mapRegion, hfind]
        rw [(nested2_find?_none_of_mem_fnRegs hval (hexp_rs r hmem)).1]
        dsimp only
        simp [hmem, substGAbsProj?, hmap, s']; rfl
      · have hmc : s.regionArgs.contains r = false := Bool.eq_false_iff.mpr (by simpa using hmem)
        simp only [hmc]
        cases tps.find? _ with
        | none => simp
        | some tp =>
          dsimp only
          cases tp.implicitRegion <;> cases LLBCSharp.toSymbolicTy (θ tp.id) <;> simp
    have hτ_c : substGTySym θ (.adt s) = .adt s' := rfl
    have hv_c : substGValNested2 outerLoanOf θ (.symB σ (.adt s)) = .symB σ (.adt s') := by
      dsimp only [substGValNested2]
      rw [hτ_c]
      simp [substSymBNested2, (by simpa [hτ_c] using hbor_c : (LLBCSharp.Ty.adt s').hasBorrows = true)]
    rw [hτ_c, hv_c, hm, lowerNested2PipeMap_empty]
    exact .base (.symProj hbor_c hflat_c hfs rfl rfl)

theorem projOutputGenList_substNested2 (outerLoanOf : LLBCSharp.SymId → LLBC.Loan)
    (hinj : Function.Injective outerLoanOf)
    {tps : List TyParamDecl} {fnRegs : List LLBC.RegionVar} {θ : TySubst}
    (hval : ValidTySubstNested2 tps fnRegs θ) (hnd_id : (tps.map TyParamDecl.id).Nodup)
    (himp_uniq : ∀ tp₁ ∈ tps, ∀ tp₂ ∈ tps, ∀ r,
      tp₁.implicitRegion = some r → tp₂.implicitRegion = some r → tp₁.id = tp₂.id)
    (himp_disj : ∀ tp ∈ tps, ∀ r_tp, tp.implicitRegion = some r_tp → r_tp ∉ fnRegs)
    {Ω : GState} {τs : List GTy} {vs : List GVal}
    {A : LLBC.RegionVar → List GVal × List GAbsProj} {P M : LLBC.RegionVar → List GAbsProj}
    (hproj : ProjOutputGenList tps Ω τs vs A P M)
    (htv : ∀ τ ∈ τs, tvarIn tps τ = true) (hexp : ∀ τ ∈ τs, explicitRegsIn fnRegs τ = true)
    (htop : ∀ τ ∈ τs, tvarTopOrPairOnly tps τ = true)
    (hadt : ∀ τ ∈ τs, adtTyArgsNoBorrows tps τ = true)
    (hdisj : ExplicitLoansDisjoint outerLoanOf Ω)
    (hnoLoanOf : ∀ σ ℓ, (vs.any (fun v => v.containsLoan ℓ) = true ∨ GAbsMap.containsLoan A P M ℓ) →
      outerLoanOf σ ≠ ℓ) :
    LLBCSharp.ProjOutputNestedList (substGStateNested2 outerLoanOf tps θ Ω) (τs.map (substGTySym θ))
      (vs.map (substGValNested2 outerLoanOf θ))
      (lowerNested2MainMap outerLoanOf tps θ A M) (lowerNested2PipeMap outerLoanOf tps θ M) := by
  induction hproj with
  | nil =>
    rw [lowerNested2MainMap_empty, lowerNested2PipeMap_empty]
    exact .nil
  | cons hh ht hdl ih =>
    rename_i τ τs v vs A_h A_t P_h P_t M_h M_t
    rw [List.map_cons, List.map_cons, lowerNested2MainMap_append, lowerNested2PipeMap_append]
    have hnl_h : ∀ σ ℓ, (v.containsLoan ℓ = true ∨ GAbsMap.containsLoan A_h P_h M_h ℓ) → outerLoanOf σ ≠ ℓ := by
      intro σ ℓ h; apply hnoLoanOf σ ℓ
      rcases h with hv | ha
      · exact .inl (by simp [hv])
      · exact .inr (gAbsMap_containsLoan_append_left ha)
    have hnl_t : ∀ σ ℓ, (vs.any (fun v => v.containsLoan ℓ) = true ∨ GAbsMap.containsLoan A_t P_t M_t ℓ) →
        outerLoanOf σ ≠ ℓ := by
      intro σ ℓ h; apply hnoLoanOf σ ℓ
      rcases h with hv | ha
      · exact .inl (by simp [hv])
      · exact .inr (gAbsMap_containsLoan_append_right ha)
    refine .cons
      (projOutputGen_substNested2 outerLoanOf hinj hval hnd_id himp_uniq himp_disj hh
        (htv τ List.mem_cons_self) (hexp τ List.mem_cons_self)
        (htop τ List.mem_cons_self) (hadt τ List.mem_cons_self) hdisj hnl_h)
      (ih (fun t h => htv t (List.mem_cons_of_mem _ h))
          (fun t h => hexp t (List.mem_cons_of_mem _ h))
          (fun t h => htop t (List.mem_cons_of_mem _ h))
          (fun t h => hadt t (List.mem_cons_of_mem _ h)) hnl_t)
      ⟨?_, ?_⟩
    · intro σ hs₀
      have hsg : v.containsSym σ = true ∨ GAbsMap.containsSym A_h P_h M_h σ := by
        rcases hs₀ with hv | ha
        · exact .inl (by simpa [substGValNested2_containsSym] using hv)
        · exact .inr (absMap_containsSym_lowerNested2_imp (P := P_h) ha)
      have hds := hdl.2 σ hsg
      refine ⟨?_, ?_, ?_⟩
      · rw [Bool.eq_false_iff]; intro h
        rw [List.any_eq_true] at h
        obtain ⟨vc, hvc, hsym⟩ := h
        rw [List.mem_map] at hvc; obtain ⟨w, hw, rfl⟩ := hvc
        rw [substGValNested2_containsSym] at hsym
        have hf := List.any_eq_true.mpr ⟨w, hw, hsym⟩
        rw [hf] at hds; cases hds.1
      · intro h; exact hds.2 (absMap_containsSym_lowerNested2_imp (P := P_t) (.inl h))
      · intro h; exact hds.2 (absMap_containsSym_lowerNested2_imp (P := P_t) (.inr h))
    · intro ℓ hl₀
      have hlg : (v.containsLoan ℓ = true ∨ GAbsMap.containsLoan A_h P_h M_h ℓ) ∨
          ∃ σ, (v.containsSym σ = true ∨ GAbsMap.containsSym A_h P_h M_h σ) ∧ outerLoanOf σ = ℓ := by
        rcases hl₀ with hv | ha
        · rcases substGValNested2_containsLoan_iff outerLoanOf θ ℓ v hv with h | ⟨σ, hs, heq⟩
          · exact .inl (.inl h)
          · exact .inr ⟨σ, .inl hs, heq⟩
        · rcases absMap_containsLoan_lowerNested2_imp ha with h | ⟨σ, hs, heq⟩
          · exact .inl (.inr h)
          · exact .inr ⟨σ, .inr hs, heq⟩
      rcases hlg with h0 | ⟨σ, hs0, rfl⟩
      · have hdl' := hdl.1 ℓ h0
        refine ⟨?_, ?_, ?_⟩
        · rw [Bool.eq_false_iff]; intro h
          rw [List.any_eq_true] at h
          obtain ⟨vc, hvc, hlo⟩ := h
          rw [List.mem_map] at hvc; obtain ⟨w, hw, rfl⟩ := hvc
          rcases substGValNested2_containsLoan_iff outerLoanOf θ ℓ w hlo with h | ⟨σ, _, heq⟩
          · have hf := List.any_eq_true.mpr ⟨w, hw, h⟩; rw [hf] at hdl'; cases hdl'.1
          · exact hnl_h σ ℓ h0 heq
        · intro ha1
          rcases absMap_containsLoan_lowerNested2_imp (.inl ha1) with h | ⟨σ, _, heq⟩
          · exact hdl'.2 h
          · exact hnl_h σ ℓ h0 heq
        · intro hp1
          rcases absMap_containsLoan_lowerNested2_imp (.inr hp1) with h | ⟨σ, _, heq⟩
          · exact hdl'.2 h
          · exact hnl_h σ ℓ h0 heq
      · have hds := hdl.2 σ hs0
        refine ⟨?_, ?_, ?_⟩
        · rw [Bool.eq_false_iff]; intro h
          rw [List.any_eq_true] at h
          obtain ⟨vc, hvc, hlo⟩ := h
          rw [List.mem_map] at hvc; obtain ⟨w, hw, rfl⟩ := hvc
          rcases substGValNested2_containsLoan_iff outerLoanOf θ (outerLoanOf σ) w hlo with h | ⟨σ', hs', heq⟩
          · exact hnl_t σ (outerLoanOf σ) (.inl (List.any_eq_true.mpr ⟨w, hw, h⟩)) rfl
          · have hσeq := hinj heq
            rw [hσeq] at hs'
            have hf := List.any_eq_true.mpr ⟨w, hw, hs'⟩; rw [hf] at hds; cases hds.1
        · intro ha1
          rcases absMap_containsLoan_lowerNested2_imp (.inl ha1) with h | ⟨σ', hs', heq⟩
          · exact hnl_t σ (outerLoanOf σ) (.inr h) rfl
          · exact hds.2 (hinj heq ▸ hs')
        · intro hp1
          rcases absMap_containsLoan_lowerNested2_imp (.inr hp1) with h | ⟨σ', hs', heq⟩
          · exact hnl_t σ (outerLoanOf σ) (.inr h) rfl
          · exact hds.2 (hinj heq ▸ hs')


end Nested2InitFinal

end LeanDev.LLBCSharp.Generic
