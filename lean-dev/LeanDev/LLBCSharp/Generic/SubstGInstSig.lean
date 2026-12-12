import LeanDev.LLBCSharp.Generic.SubstInstSig

/-!
# Substitution Preservation for `GInstSig` & Section 4c Helpers (`Generic/SubstGInstSig.lean`)

Proves substitution preservation (`expandRefMut = false`) from `Generic/BorrowCheck.lean`
Section 4c checks and `GInstSig` into concrete `LLBCSharp.InstSig` (flat `InstSig.mk` and
2-level nested `InstSig.mkNested`), companion to `Generic/SubstInstSig.lean`:
1. `opaqueSharedRetOkGen_subst`: `opaqueSharedRetOkGen` → `LLBCSharp.opaqueSharedRetOk`
2. `projPartitionOkGen_subst`: `projPartitionOkGen` → `LLBCSharp.InstSig.projPartitionOk`
3. `wellShapedNested2SigGen_subst`: `wellShapedNested2SigGen` → `LLBCSharp.wellShapedNested2Sig`
4. `nestedArgMutOrderOkGen_subst`: `nestedArgMutOrderOkGen` → `LLBCSharp.nestedArgMutOrderOk`
5. `gInstSig_subst` & `gInstSig_erasedAbsEmptyVals`: `GInstSig` → `LLBCSharp.InstSig`
-/

namespace LeanDev.LLBCSharp.Generic

open LeanDev.LLBCSharp
open SubstInstSig

namespace SubstGInstSig

/-! ## Pure Helpers -/

/-- Unified region scoping predicate covering both explicit regions (`ExplicitRegScoped`)
    and implicit borrow-bearing type-parameter regions in `tps`. -/
def ScopedReg (tps : List TyParamDecl) (θ : TySubst) (r : LLBC.RegionVar) : Prop :=
  ExplicitRegScoped tps θ r ∨ ∃ tp ∈ tps, tp.noBorrows = false ∧ tp.implicitRegion = some r

theorem scopedReg_of_explicit {tps : List TyParamDecl} {θ : TySubst} {r : LLBC.RegionVar}
    (h : ExplicitRegScoped tps θ r) : ScopedReg tps θ r := Or.inl h

theorem scopedReg_staticRegion {tps : List TyParamDecl} {fnRegs : List LLBC.RegionVar}
    {θ : TySubst} (hval : ValidTySubst tps fnRegs θ)
    (hnoImpStatic : tps.all (fun tp => tp.implicitRegion != some LLBCSharp.staticRegion) = true) :
    ScopedReg tps θ LLBCSharp.staticRegion :=
  Or.inl (explicitRegScoped_staticRegion hval hnoImpStatic)

theorem scopedReg_of_mem_allRegs {tps : List TyParamDecl} {θ : TySubst}
    {sigRegs : List LLBC.RegionVar} (hreg_disj : ∀ r ∈ sigRegs, ExplicitRegScoped tps θ r)
    {r : LLBC.RegionVar} (hr : r ∈ sigRegs ++ implicitRegsGen tps) : ScopedReg tps θ r := by
  rcases List.mem_append.mp hr with hs | hi
  · exact Or.inl (hreg_disj r hs)
  · exact Or.inr (mem_implicitRegsGen_iff.mp hi)

theorem mapRegion_inj_of_scoped {tps : List TyParamDecl} {fnRegs : List LLBC.RegionVar}
    {θ : TySubst} (hval : ValidTySubst tps fnRegs θ)
    (himp_uniq : ∀ tp ∈ tps, ∀ tp' ∈ tps, tp'.id ≠ tp.id →
      tp.implicitRegion.isSome → tp'.implicitRegion ≠ tp.implicitRegion)
    (htp_uniq : ∀ tp₁ ∈ tps, ∀ tp₂ ∈ tps, tp₁.id = tp₂.id → tp₁.implicitRegion = tp₂.implicitRegion)
    {r₁ r₂ c : LLBC.RegionVar}
    (hs₁ : ScopedReg tps θ r₁) (hs₂ : ScopedReg tps θ r₂)
    (hc₁ : c ∈ mapRegion tps θ r₁) (hc₂ : c ∈ mapRegion tps θ r₂) : r₁ = r₂ := by
  by_cases hne : r₁ = r₂
  · exact hne
  · exfalso
    rcases hs₁ with hex₁ | ⟨tp₁, htp₁, _, himp₁⟩
    · rw [hex₁.mapRegion_eq, List.mem_singleton] at hc₁
      rcases hs₂ with hex₂ | ⟨tp₂, htp₂, _, himp₂⟩
      · rw [hex₂.mapRegion_eq, List.mem_singleton] at hc₂; exact hne (hc₁ ▸ hc₂)
      · rw [mapRegion_of_tvar himp_uniq htp₂ himp₂] at hc₂
        exact hex₁.2 tp₂ htp₂ (hc₁ ▸ hc₂)
    · rw [mapRegion_of_tvar himp_uniq htp₁ himp₁] at hc₁
      rcases hs₂ with hex₂ | ⟨tp₂, htp₂, _, himp₂⟩
      · rw [hex₂.mapRegion_eq, List.mem_singleton] at hc₂
        exact hex₂.2 tp₁ htp₁ (hc₂ ▸ hc₁)
      · rw [mapRegion_of_tvar himp_uniq htp₂ himp₂] at hc₂
        have hne_id : tp₂.id ≠ tp₁.id := fun heq => hne (by
          have h := htp_uniq tp₂ htp₂ tp₁ htp₁ heq
          rw [himp₁, himp₂] at h; exact (Option.some.inj h).symm)
        exact (hval tp₁ htp₁).2.2.2.2.2.2.2.2.2.2.2.1 tp₂ htp₂ hne_id c hc₁ hc₂

theorem flatMap_mapRegion_contains_iff {tps : List TyParamDecl} {fnRegs : List LLBC.RegionVar}
    {θ : TySubst} (hval : ValidTySubst tps fnRegs θ)
    (himp_uniq : ∀ tp ∈ tps, ∀ tp' ∈ tps, tp'.id ≠ tp.id →
      tp.implicitRegion.isSome → tp'.implicitRegion ≠ tp.implicitRegion)
    (htp_uniq : ∀ tp₁ ∈ tps, ∀ tp₂ ∈ tps, tp₁.id = tp₂.id → tp₁.implicitRegion = tp₂.implicitRegion)
    {R : List LLBC.RegionVar} (hR : ∀ r' ∈ R, ScopedReg tps θ r')
    {r c : LLBC.RegionVar} (hr : ScopedReg tps θ r) (hc : c ∈ mapRegion tps θ r) :
    (R.flatMap (mapRegion tps θ)).contains c = R.contains r := by
  by_cases hmem : R.contains r = true
  · have hrR : r ∈ R := List.contains_iff_mem.mp hmem
    have hcR : c ∈ R.flatMap (mapRegion tps θ) := List.mem_flatMap.mpr ⟨r, hrR, hc⟩
    rw [hmem, List.contains_iff_mem.mpr hcR]
  · have hrf : R.contains r = false := Bool.eq_false_iff.mpr hmem
    rw [hrf]
    apply Bool.eq_false_iff.mpr
    intro hcm
    rw [List.contains_iff_mem, List.mem_flatMap] at hcm
    obtain ⟨r', hr'R, hcr'⟩ := hcm
    have heq := mapRegion_inj_of_scoped hval himp_uniq htp_uniq (hR r' hr'R) hr hcr' hc
    subst heq
    exact hmem (List.contains_iff_mem.mpr hr'R)

theorem hasBorrowsOf_false_imp_nestedMutShapeOkGen {tps : List TyParamDecl} :
    ∀ {τ : GTy}, τ.hasBorrowsOf tps = false → τ.nestedMutShapeOkGen tps = true
  | .bool, _ | .int, _ | .unit, _ | .rawPtr _, _ => rfl
  | .pair τ₀ τ₁, h | .sum τ₀ τ₁, h => by
    simp only [GTy.hasBorrowsOf, Bool.or_eq_false_iff] at h
    simp [GTy.nestedMutShapeOkGen,
      hasBorrowsOf_false_imp_nestedMutShapeOkGen h.1,
      hasBorrowsOf_false_imp_nestedMutShapeOkGen h.2]
  | .ref _ _, h | .refMut _ _, h => by simp [GTy.hasBorrowsOf] at h
  | .unsafeCell τ₀, h => by simpa [GTy.hasBorrowsOf, GTy.nestedMutShapeOkGen] using h
  | .adt (.mk _ args _ _ _ _ _ _ _ _), h => by
    simp only [GTy.hasBorrowsOf, GAdtSpec.hasBorrowsOf, Bool.or_eq_false_iff] at h
    simpa [GTy.nestedMutShapeOkGen, GAdtSpec.typeArgs] using h.2
  | .tvar α, h => by
    dsimp only [GTy.hasBorrowsOf] at h
    cases hf : tps.find? (·.id == α) <;> simp [hf] at h
    simp [GTy.nestedMutShapeOkGen, hf]

theorem flatMutGen_imp_nestedMutShapeOkGen {tps : List TyParamDecl} :
    ∀ {τ : GTy}, τ.flatMutGen tps = true → τ.nestedMutShapeOkGen tps = true
  | .bool, _ | .int, _ | .unit, _ | .rawPtr _, _ => rfl
  | .pair τ₀ τ₁, h | .sum τ₀ τ₁, h => by
    simp only [GTy.flatMutGen, Bool.and_eq_true] at h
    simp [GTy.nestedMutShapeOkGen,
      flatMutGen_imp_nestedMutShapeOkGen h.1,
      flatMutGen_imp_nestedMutShapeOkGen h.2]
  | .ref _ τ₀, h => by simpa [GTy.flatMutGen, GTy.nestedMutShapeOkGen] using h
  | .refMut _ τ₀, h => by
    simp only [GTy.flatMutGen, Bool.not_eq_true'] at h
    dsimp only [GTy.nestedMutShapeOkGen]
    exact hasBorrowsOf_false_imp_nestedMutShapeOkGen h
  | .unsafeCell τ₀, h => by simpa [GTy.flatMutGen, GTy.nestedMutShapeOkGen] using h
  | .adt s, h => by simpa [GTy.flatMutGen, GTy.nestedMutShapeOkGen] using h
  | .tvar α, h => by simpa [GTy.flatMutGen, GTy.nestedMutShapeOkGen] using h

end SubstGInstSig

open SubstGInstSig

/-! ## Section 1: `opaqueSharedRetOkGen` → `LLBCSharp.opaqueSharedRetOk` -/

private theorem opaqueSharedRetArgOk_of_isPlain_hasBorrows_false (retTy_c : LLBCSharp.Ty) :
    ∀ (v_c : LLBCSharp.Val) (τ_c : LLBCSharp.Ty),
      v_c.isPlainVal = true → τ_c.hasBorrows = false →
      LLBCSharp.opaqueSharedRetArgOk v_c τ_c retTy_c = true
  | .pair v₀ v₁, .pair τ₀ τ₁, hp, hb => by
    simp only [LLBCSharp.Val.isPlainVal, Bool.and_eq_true] at hp
    simp only [LLBCSharp.Ty.hasBorrows, Bool.or_eq_false_iff] at hb
    simp [LLBCSharp.opaqueSharedRetArgOk,
      opaqueSharedRetArgOk_of_isPlain_hasBorrows_false retTy_c v₀ τ₀ hp.1 hb.1,
      opaqueSharedRetArgOk_of_isPlain_hasBorrows_false retTy_c v₁ τ₁ hp.2 hb.2]
  | .left v₀ _, .sum τ₀ _, hp, hb => by
    simp only [LLBCSharp.Val.isPlainVal] at hp
    simp only [LLBCSharp.Ty.hasBorrows, Bool.or_eq_false_iff] at hb
    simpa [LLBCSharp.opaqueSharedRetArgOk] using
      opaqueSharedRetArgOk_of_isPlain_hasBorrows_false retTy_c v₀ τ₀ hp hb.1
  | .right v₁ _, .sum _ τ₁, hp, hb => by
    simp only [LLBCSharp.Val.isPlainVal] at hp
    simp only [LLBCSharp.Ty.hasBorrows, Bool.or_eq_false_iff] at hb
    simpa [LLBCSharp.opaqueSharedRetArgOk] using
      opaqueSharedRetArgOk_of_isPlain_hasBorrows_false retTy_c v₁ τ₁ hp hb.2
  | .borrowShr _ _, .ref _ _, hp, _ => by cases hp
  | .lit _, .bool, _, _ | .lit _, .int, _, _ | .lit _, .unit, _, _
  | .lit _, .rawPtr _, _, _ | .lit _, .pair _ _, _, _ | .lit _, .sum _ _, _, _
  | .lit _, .ref _ _, _, _ | .lit _, .refMut _ _, _, _ | .lit _, .unsafeCell _, _, _
  | .lit _, .adt _, _, _
  | .rawPtr _ _ _, _, _, _ | .sym _ _, _, _, _ | .bot _, _, _, _
  | .ignored _, _, _, _ | .symB _ _, _, _, _ | .borrowMut _ _, _, _, _
  | .loanMut _ _, _, _, _ | .loanShr _ _, _, _, _ | .borrowRes _ _, _, _, _
  | .pair _ _, .bool, _, _ | .pair _ _, .int, _, _ | .pair _ _, .unit, _, _
  | .pair _ _, .rawPtr _, _, _ | .pair _ _, .sum _ _, _, _ | .pair _ _, .ref _ _, _, _
  | .pair _ _, .refMut _ _, _, _ | .pair _ _, .unsafeCell _, _, _ | .pair _ _, .adt _, _, _
  | .left _ _, .bool, _, _ | .left _ _, .int, _, _ | .left _ _, .unit, _, _
  | .left _ _, .rawPtr _, _, _ | .left _ _, .pair _ _, _, _ | .left _ _, .ref _ _, _, _
  | .left _ _, .refMut _ _, _, _ | .left _ _, .unsafeCell _, _, _ | .left _ _, .adt _, _, _
  | .right _ _, .bool, _, _ | .right _ _, .int, _, _ | .right _ _, .unit, _, _
  | .right _ _, .rawPtr _, _, _ | .right _ _, .pair _ _, _, _ | .right _ _, .ref _ _, _, _
  | .right _ _, .refMut _ _, _, _ | .right _ _, .unsafeCell _, _, _ | .right _ _, .adt _, _, _
  | .borrowShr _ _, .bool, _, _ | .borrowShr _ _, .int, _, _ | .borrowShr _ _, .unit, _, _
  | .borrowShr _ _, .rawPtr _, _, _ | .borrowShr _ _, .pair _ _, _, _ | .borrowShr _ _, .sum _ _, _, _
  | .borrowShr _ _, .refMut _ _, _, _ | .borrowShr _ _, .unsafeCell _, _, _ | .borrowShr _ _, .adt _, _, _ => rfl

private theorem opaqueSharedRetArgOkGen_subst {tps : List TyParamDecl} {fnRegs : List LLBC.RegionVar}
    {θ : TySubst} (hval : ValidTySubst tps fnRegs θ)
    (himp : ∀ tp ∈ tps, tp.noBorrows = false → ∃ r_tp, tp.implicitRegion = some r_tp)
    (himp_none : ∀ tp ∈ tps, tp.noBorrows = true → tp.implicitRegion = none)
    (himp_uniq : ∀ tp ∈ tps, ∀ tp' ∈ tps, tp'.id ≠ tp.id →
      tp.implicitRegion.isSome → tp'.implicitRegion ≠ tp.implicitRegion)
    (htp_uniq : ∀ tp₁ ∈ tps, ∀ tp₂ ∈ tps, tp₁.id = tp₂.id → tp₁.implicitRegion = tp₂.implicitRegion)
    {Ω : GState} {regions : List LLBC.RegionVar}
    {retTy : GTy} (hret_sh : retTy.nestedMutShapeOkGen tps = true)
    (hret_exp : ∀ ρ ∈ retTy.allExplicitRegions, ExplicitRegScoped tps θ ρ) :
    ∀ {allowAny : Bool} {v : GVal} {τ : GTy},
      WellTypedArgGen tps Ω regions allowAny v τ →
      τ.nestedMutShapeOkGen tps = true →
      (∀ ρ ∈ τ.allExplicitRegions, ExplicitRegScoped tps θ ρ) →
      (∀ r, τ.containsRegion tps r = true → ScopedReg tps θ r) →
      (∀ r, retTy.containsRegion tps r = true → ScopedReg tps θ r) →
      opaqueSharedRetArgOkGen tps v τ retTy = true →
      LLBCSharp.opaqueSharedRetArgOk (substGVal θ v) (substGTySym θ τ) (substGTySym θ retTy) = true := by
  intro allowAny v τ hw
  induction hw with
  | symbolic hnoBor hplain _ _ =>
    intro _ _ _ _ _
    exact opaqueSharedRetArgOk_of_isPlain_hasBorrows_false _ _ _
      (substGValWith_isPlainVal_of_isPlain false (fun _ => 0) θ hplain)
      (substGTySym_hasBorrows_false_of_hasBorrowsOf_false hval hnoBor)
  | pair _ _ ih₀ ih₁ =>
    intro hsh hexp hsc hret_sc hok
    simp only [GTy.nestedMutShapeOkGen, Bool.and_eq_true] at hsh
    simp only [GTy.allExplicitRegions, List.mem_append] at hexp
    simp only [GTy.containsRegion, Bool.or_eq_true] at hsc
    simp only [opaqueSharedRetArgOkGen, Bool.and_eq_true] at hok
    dsimp only [substGVal, substGValWith]
    simp only [substGTySym_pair, LLBCSharp.opaqueSharedRetArgOk, Bool.and_eq_true]
    exact ⟨ih₀ hsh.1 (fun ρ hρ => hexp ρ (Or.inl hρ)) (fun r hr => hsc r (Or.inl hr)) hret_sc hok.1,
      ih₁ hsh.2 (fun ρ hρ => hexp ρ (Or.inr hρ)) (fun r hr => hsc r (Or.inr hr)) hret_sc hok.2⟩
  | sumLeft _ _ ih =>
    intro hsh hexp hsc hret_sc hok
    simp only [GTy.nestedMutShapeOkGen, Bool.and_eq_true] at hsh
    simp only [GTy.allExplicitRegions, List.mem_append] at hexp
    simp only [GTy.containsRegion, Bool.or_eq_true] at hsc
    dsimp only [opaqueSharedRetArgOkGen] at hok
    dsimp only [substGVal, substGValWith]
    simp only [substGTySym_sum, LLBCSharp.opaqueSharedRetArgOk]
    exact ih hsh.1 (fun ρ hρ => hexp ρ (Or.inl hρ)) (fun r hr => hsc r (Or.inl hr)) hret_sc hok
  | sumRight _ _ ih =>
    intro hsh hexp hsc hret_sc hok
    simp only [GTy.nestedMutShapeOkGen, Bool.and_eq_true] at hsh
    simp only [GTy.allExplicitRegions, List.mem_append] at hexp
    simp only [GTy.containsRegion, Bool.or_eq_true] at hsc
    dsimp only [opaqueSharedRetArgOkGen] at hok
    dsimp only [substGVal, substGValWith]
    simp only [substGTySym_sum, LLBCSharp.opaqueSharedRetArgOk]
    exact ih hsh.2 (fun ρ hρ => hexp ρ (Or.inr hρ)) (fun r hr => hsc r (Or.inr hr)) hret_sc hok
  | @shared _ ℓ ρ τ_in _ _ _ _ _ _ _ _ =>
    intro hsh hexp hsc hret_sc hok
    dsimp only [substGVal, substGValWith]
    simp only [substGTySym_ref, LLBCSharp.opaqueSharedRetArgOk]
    cases hb_c : (substGTySym θ τ_in).hasBorrows
    · simp
    · have hb_g : τ_in.hasBorrowsOf tps = true := by
        cases hbg : τ_in.hasBorrowsOf tps
        · rw [substGTySym_hasBorrows_false_of_hasBorrowsOf_false hval hbg] at hb_c; cases hb_c
        · rfl
      dsimp only [opaqueSharedRetArgOkGen] at hok
      simp only [hb_g, ↓reduceIte, List.all_eq_true] at hok
      have hρ_exp : ExplicitRegScoped tps θ ρ := hexp ρ List.mem_cons_self
      have hsh_in : τ_in.nestedMutShapeOkGen tps = true :=
        flatMutGen_imp_nestedMutShapeOkGen (by simpa [GTy.nestedMutShapeOkGen] using hsh)
      have hexp_in : ∀ ρ' ∈ τ_in.allExplicitRegions, ExplicitRegScoped tps θ ρ' :=
        fun ρ' hρ' => hexp ρ' (List.mem_cons_of_mem _ hρ')
      split
      · rw [List.all_eq_true]
        intro c hc_all
        rw [substGTySym_allRegions_eq_flatMap hval himp himp_uniq τ_in hsh_in
          (fun ρ' hρ' => (hexp_in ρ' hρ').1), List.mem_flatMap] at hc_all
        obtain ⟨r, hr_in, hc_map⟩ := hc_all
        have hrr := hok r hr_in
        simp only [Bool.or_eq_true, beq_iff_eq, Bool.not_eq_true'] at hrr
        rcases hrr with rfl | hret_nr
        · rw [hρ_exp.mapRegion_eq, List.mem_singleton] at hc_map; simp [hc_map]
        · by_cases hcr : (substGTySym θ retTy).containsRegion c = true
          · exfalso
            rw [substGTySym_containsRegion_iff hval himp himp_none himp_uniq hret_sh
              (fun ρ' hρ' => (hret_exp ρ' hρ').1) c] at hcr
            obtain ⟨r', hr', hcr'⟩ := hcr
            have hr_sc : ScopedReg tps θ r :=
              hsc r (Bool.or_eq_true_iff.mpr (Or.inr ((containsRegion_gen_iff_mem_allRegionsGen himp_none r τ_in).mpr hr_in)))
            have heq := mapRegion_inj_of_scoped hval himp_uniq htp_uniq (hret_sc r' hr') hr_sc hcr' hc_map
            subst heq
            rw [hret_nr] at hr'; cases hr'
          · have hcf : (substGTySym θ retTy).containsRegion c = false := Bool.eq_false_iff.mpr hcr
            simp [hcf]
      · rfl
  | @staticShared ℓ τ_in _ _ _ hnoBor _ _ _ _ _ _ _ _ _ _ =>
    intro _ _ _ _ _
    dsimp only [substGVal, substGValWith]
    simp [substGTySym_ref, LLBCSharp.opaqueSharedRetArgOk,
      substGTySym_hasBorrows_false_of_hasBorrowsOf_false hval hnoBor]
  | mutPlain _ _ _ _ _ | mutNested _ _ _ _ _ _ | staticMut _ _ _ _ _ _ _ _ _ _ =>
    intro _ _ _ _ _; rfl
  | @symProj _ _ τ_sv _ _ _ _ _ _ _ _ =>
    intro _ _ _ _ _
    dsimp only [substGVal, substGValWith]
    cases (substGTySym θ τ_sv).hasBorrows <;> rfl

theorem opaqueSharedRetOkGen_subst {tps : List TyParamDecl} {fnRegs : List LLBC.RegionVar}
    {θ : TySubst} (hval : ValidTySubst tps fnRegs θ)
    (himp : ∀ tp ∈ tps, tp.noBorrows = false → ∃ r_tp, tp.implicitRegion = some r_tp)
    (himp_none : ∀ tp ∈ tps, tp.noBorrows = true → tp.implicitRegion = none)
    (himp_uniq : ∀ tp ∈ tps, ∀ tp' ∈ tps, tp'.id ≠ tp.id →
      tp.implicitRegion.isSome → tp'.implicitRegion ≠ tp.implicitRegion)
    (htp_uniq : ∀ tp₁ ∈ tps, ∀ tp₂ ∈ tps, tp₁.id = tp₂.id → tp₁.implicitRegion = tp₂.implicitRegion)
    {Ω : GState} {regions : List LLBC.RegionVar}
    {argVals : List GVal} {paramTys : List GTy} {retTy : GTy}
    (hwt : WellTypedArgsGen tps Ω regions argVals paramTys)
    (hsh_p : ∀ τ ∈ paramTys, τ.nestedMutShapeOkGen tps = true)
    (hexp_p : ∀ τ ∈ paramTys, ∀ ρ ∈ τ.allExplicitRegions, ExplicitRegScoped tps θ ρ)
    (hsc_p : ∀ τ ∈ paramTys, ∀ r, τ.containsRegion tps r = true → ScopedReg tps θ r)
    (hsh_r : retTy.nestedMutShapeOkGen tps = true)
    (hexp_r : ∀ ρ ∈ retTy.allExplicitRegions, ExplicitRegScoped tps θ ρ)
    (hsc_r : ∀ r, retTy.containsRegion tps r = true → ScopedReg tps θ r)
    (hok : opaqueSharedRetOkGen tps argVals paramTys retTy = true) :
    LLBCSharp.opaqueSharedRetOk (argVals.map (substGVal θ)) (paramTys.map (substGTySym θ))
      (substGTySym θ retTy) = true := by
  induction hwt with
  | nil => rfl
  | cons hh ht ih =>
    simp only [opaqueSharedRetOkGen, Bool.and_eq_true] at hok
    simp only [List.map_cons, LLBCSharp.opaqueSharedRetOk, Bool.and_eq_true]
    exact ⟨opaqueSharedRetArgOkGen_subst hval himp himp_none himp_uniq htp_uniq hsh_r hexp_r
        hh (hsh_p _ List.mem_cons_self) (hexp_p _ List.mem_cons_self)
        (hsc_p _ List.mem_cons_self) hsc_r hok.1,
      ih (fun τ hτ => hsh_p τ (List.mem_cons_of_mem _ hτ))
        (fun τ hτ => hexp_p τ (List.mem_cons_of_mem _ hτ))
        (fun τ hτ => hsc_p τ (List.mem_cons_of_mem _ hτ)) hok.2⟩

/-! ## Section 2: `projPartitionOkGen` → `LLBCSharp.InstSig.projPartitionOk` -/

private def compressMask {α : Type} : List Bool → List α → List α
  | [], _ => []
  | _, [] => []
  | k :: ks, b :: bs => if k then b :: compressMask ks bs else compressMask ks bs

private theorem compressMask_length {α : Type} : ∀ (k : List Bool) (m : List α),
    m.length = k.length → (compressMask k m).length = k.count true
  | [], [], _ => rfl
  | true :: ks, _ :: ms, h => by
    simp only [List.length_cons, Nat.succ.injEq] at h
    simp [compressMask, compressMask_length ks ms h]
  | false :: ks, _ :: ms, h => by
    simp only [List.length_cons, Nat.succ.injEq] at h
    simp [compressMask, compressMask_length ks ms h]

private theorem compressMask_append {α : Type} : ∀ (k₀ k₁ : List Bool) (m₀ m₁ : List α),
    m₀.length = k₀.length →
    compressMask (k₀ ++ k₁) (m₀ ++ m₁) = compressMask k₀ m₀ ++ compressMask k₁ m₁
  | [], k₁, [], m₁, _ => rfl
  | true :: ks, k₁, b :: ms, m₁, h => by
    simp only [List.length_cons, Nat.succ.injEq] at h
    simp [compressMask, compressMask_append ks k₁ ms m₁ h]
  | false :: ks, k₁, _ :: ms, m₁, h => by
    simp only [List.length_cons, Nat.succ.injEq] at h
    simp [compressMask, compressMask_append ks k₁ ms m₁ h]

private theorem compressMask_replicate {α : Type} (a : α) : ∀ (k : List Bool),
    compressMask k (List.replicate k.length a) = List.replicate (k.count true) a
  | [] => rfl
  | true :: ks => by simp [List.replicate_succ, compressMask, compressMask_replicate a ks]
  | false :: ks => by simp [List.replicate_succ, compressMask, compressMask_replicate a ks]

private theorem compressMask_zipWith_add : ∀ (k b : List Bool) (c : List Nat),
    b.length = k.length → c.length = k.length →
    compressMask k (List.zipWith (fun x y => y + if x then 1 else 0) b c) =
      List.zipWith (fun x y => y + if x then 1 else 0) (compressMask k b) (compressMask k c)
  | [], [], [], _, _ => rfl
  | true :: ks, x :: bs, y :: cs, hb, hc => by
    simp only [List.length_cons, Nat.succ.injEq] at hb hc
    simp [compressMask, compressMask_zipWith_add ks bs cs hb hc]
  | false :: ks, _ :: bs, _ :: cs, hb, hc => by
    simp only [List.length_cons, Nat.succ.injEq] at hb hc
    simp [compressMask, compressMask_zipWith_add ks bs cs hb hc]

private theorem compressMask_zipWith_false_id : ∀ (k b : List Bool) (c : List Nat),
    b.length = k.length → c.length = k.length →
    (compressMask k b).all (· == false) = true →
    compressMask k (List.zipWith (fun x y => y + if x then 1 else 0) b c) = compressMask k c
  | [], [], [], _, _, _ => rfl
  | kb :: ks, x :: bs, y :: cs, hb, hc, hf => by
    simp only [List.length_cons, Nat.succ.injEq] at hb hc
    cases kb
    · dsimp only [compressMask] at hf ⊢
      exact compressMask_zipWith_false_id ks bs cs hb hc hf
    · simp only [compressMask, List.zipWith_cons_cons, List.all_cons, Bool.and_eq_true, beq_iff_eq,
        ↓reduceIte] at hf ⊢
      simp only [hf.1]
      exact congrArg (y :: ·) (compressMask_zipWith_false_id ks bs cs hb hc hf.2)

private theorem compressMask_all_le_one (k : List Bool) : ∀ (c : List Nat),
    c.all (· ≤ 1) = true → (compressMask k c).all (· ≤ 1) = true
  | [] => by cases k <;> simp [compressMask]
  | x :: xs => by
    cases k with
    | nil => simp [compressMask]
    | cons kb ks =>
      intro h
      simp only [List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at h
      cases kb
      · simp [compressMask, compressMask_all_le_one ks xs h.2]
      · simp [compressMask, h.1, compressMask_all_le_one ks xs h.2]

private theorem maskCounts_len_of_some : ∀ {n : Nat} {ms : List (List Bool)} {c : List Nat},
    LLBCSharp.maskCounts n ms = some c → c.length = n
  | n, [], c, h => by simp only [LLBCSharp.maskCounts, Option.some.injEq] at h; subst h; simp
  | n, m :: ms, c, h => by
    dsimp only [LLBCSharp.maskCounts] at h
    split at h
    · cases hrec : LLBCSharp.maskCounts n ms with
      | none => rw [hrec] at h; cases h
      | some cs =>
        rw [hrec] at h; simp only [Option.map_some, Option.some.injEq] at h; subst h
        have hcs := maskCounts_len_of_some hrec
        have hm : m.length = n := beq_iff_eq.mp (by assumption)
        simp [List.length_zipWith, hm, hcs]
    · cases h

private theorem compressMask_zipWith_eq_replicate_zero : ∀ (k b : List Bool) (cs : List Nat),
    b.length = k.length → cs.length = k.length →
    compressMask k (List.zipWith (fun x y => y + if x then 1 else 0) b cs) =
      List.replicate (k.count true) 0 →
    (∀ x ∈ compressMask k b, x = false) ∧ compressMask k cs = List.replicate (k.count true) 0
  | [], [], [], _, _, _ => ⟨(fun _ h => by cases h), rfl⟩
  | kb :: ks, xb :: bs, xc :: cs, hb, hc, hz => by
    simp only [List.length_cons, Nat.succ.injEq] at hb hc
    cases kb
    · simp only [compressMask, List.zipWith_cons_cons, List.count_cons, Bool.false_eq_true, ↓reduceIte] at hz ⊢
      exact compressMask_zipWith_eq_replicate_zero ks bs cs hb hc hz
    · simp only [compressMask, List.zipWith_cons_cons, List.count_cons_self, ↓reduceIte] at hz ⊢
      rw [List.replicate_succ, List.cons.injEq] at hz
      have hxb : xb = false := by cases xb <;> simp at hz; rfl
      have hxc : xc = 0 := by simp [hxb] at hz; exact hz.1
      have ⟨h1, h2⟩ := compressMask_zipWith_eq_replicate_zero ks bs cs hb hc hz.2
      refine ⟨fun z hz => by
        rcases List.mem_cons.mp hz with rfl | hz
        · exact hxb
        · exact h1 z hz, ?_⟩
      rw [hxc, List.replicate_succ, h2]

private theorem maskCounts_all_zero_of_filterMap {k : List Bool} :
    ∀ {α : Type} (keep : α → Bool) (f : α → List Bool) (xs : List α) {c : List Nat},
      (∀ x ∈ xs, (f x).length = k.length) →
      (∀ x ∈ xs, keep x = true → ∃ b ∈ compressMask k (f x), b = true) →
      LLBCSharp.maskCounts k.length (xs.map f) = some c →
      compressMask k c = List.replicate (k.count true) 0 →
      xs.filter keep = []
  | _, _, _, [], _, _, _, _, _ => rfl
  | _, keep, f, x :: xs, c, hlen, hpos, hc, hrep => by
    have hfx : (f x).length = k.length := hlen x List.mem_cons_self
    simp only [List.map_cons, LLBCSharp.maskCounts, hfx, beq_self_eq_true, ↓reduceIte] at hc
    cases hrec : LLBCSharp.maskCounts k.length (xs.map f) with
    | none => rw [hrec] at hc; cases hc
    | some cs =>
      rw [hrec] at hc; simp only [Option.map_some, Option.some.injEq] at hc; subst hc
      have hcs_len : cs.length = k.length := maskCounts_len_of_some hrec
      have ⟨hx_false, hcs_rep⟩ := compressMask_zipWith_eq_replicate_zero k (f x) cs hfx hcs_len
        (by simpa [compressMask_zipWith_add k (f x) cs hfx hcs_len] using hrep)
      have hkx : keep x = false := by
        cases hkx' : keep x
        · rfl
        · obtain ⟨b, hb_mem, rfl⟩ := hpos x List.mem_cons_self hkx'
          exact absurd (hx_false true hb_mem) (by decide)
      simp only [List.filter_cons, hkx, Bool.false_eq_true, ↓reduceIte]
      exact maskCounts_all_zero_of_filterMap keep f xs
        (fun y hy => hlen y (List.mem_cons_of_mem _ hy))
        (fun y hy => hpos y (List.mem_cons_of_mem _ hy))
        hrec hcs_rep

private theorem maskCounts_filterCompress (k : List Bool) :
    ∀ {α : Type} (keep : α → Bool) (f : α → List Bool) (xs : List α) {c : List Nat},
      (∀ x ∈ xs, (f x).length = k.length) →
      (∀ x ∈ xs, keep x = false → (compressMask k (f x)).all (· == false) = true) →
      LLBCSharp.maskCounts k.length (xs.map f) = some c →
      LLBCSharp.maskCounts (k.count true)
        ((xs.filter keep).map (fun x => compressMask k (f x))) = some (compressMask k c)
  | _, _, _, [], c, _, _, hc => by
    simp only [List.map_nil, LLBCSharp.maskCounts, Option.some.injEq] at hc
    subst hc
    simp [List.filter_nil, List.map_nil, LLBCSharp.maskCounts, compressMask_replicate]
  | α, keep, f, x :: xs, c, hlen, hdrop, hc => by
    have hfx : (f x).length = k.length := hlen x List.mem_cons_self
    simp only [List.map_cons, LLBCSharp.maskCounts, hfx, beq_self_eq_true, ↓reduceIte] at hc
    cases hrec : LLBCSharp.maskCounts k.length (xs.map f) with
    | none => rw [hrec] at hc; cases hc
    | some cs =>
      rw [hrec] at hc; simp only [Option.map_some, Option.some.injEq] at hc; subst hc
      have hcs_len : cs.length = k.length := maskCounts_len_of_some hrec
      have ih := maskCounts_filterCompress k keep f xs
        (fun y hy => hlen y (List.mem_cons_of_mem _ hy))
        (fun y hy => hdrop y (List.mem_cons_of_mem _ hy)) hrec
      cases hk : keep x
      · simp only [List.filter_cons, hk, Bool.false_eq_true, ↓reduceIte]
        rw [ih, compressMask_zipWith_false_id k (f x) cs hfx hcs_len (hdrop x List.mem_cons_self hk)]
      · simp only [List.filter_cons, hk, ↓reduceIte, List.map_cons, LLBCSharp.maskCounts]
        have hcl : ((compressMask k (f x)).length == k.count true) = true :=
          beq_iff_eq.mpr (compressMask_length k (f x) hfx)
        simp only [hcl, ↓reduceIte, ih, Option.map_some]
        congr 1
        exact (compressMask_zipWith_add k (f x) cs hfx hcs_len).symm

private def keptMaskGen (tps : List TyParamDecl) (θ : TySubst) (τ : GTy) : List Bool :=
  (τ.allRegionsGen tps).map (fun r => !(mapRegion tps θ r).isEmpty)

private theorem allRegions_substGTySym_len_eq {tps : List TyParamDecl} {fnRegs : List LLBC.RegionVar}
    {θ : TySubst} (hval : ValidTySubst tps fnRegs θ)
    (himp : ∀ tp ∈ tps, tp.noBorrows = false → ∃ r_tp, tp.implicitRegion = some r_tp)
    (himp_uniq : ∀ tp ∈ tps, ∀ tp' ∈ tps, tp'.id ≠ tp.id →
      tp.implicitRegion.isSome → tp'.implicitRegion ≠ tp.implicitRegion)
    (τ : GTy) (hsh : τ.nestedMutShapeOkGen tps = true)
    (hexp : ∀ ρ ∈ τ.allExplicitRegions, ExplicitRegScoped tps θ ρ) :
    (substGTySym θ τ).allRegions.length = (keptMaskGen tps θ τ).count true := by
  rw [substGTySym_allRegions_eq_flatMap hval himp himp_uniq τ hsh (fun ρ hρ => (hexp ρ hρ).1)]
  dsimp only [keptMaskGen]
  induction τ.allRegionsGen tps with
  | nil => rfl
  | cons r rs ih =>
    have hlen := mapRegion_length_le_one hval r
    rw [List.flatMap_cons, List.map_cons, List.length_append, List.count_cons]
    cases hm : mapRegion tps θ r with
    | nil => simp [ih]
    | cons a l =>
      rw [hm] at hlen
      have hl : l = [] := List.eq_nil_of_length_eq_zero (by simp only [List.length_cons] at hlen; omega)
      subst hl; simp [ih]; omega

private theorem compressMask_keptMaskGen_eq {tps : List TyParamDecl} {fnRegs : List LLBC.RegionVar}
    {θ : TySubst} (hval : ValidTySubst tps fnRegs θ)
    (himp : ∀ tp ∈ tps, tp.noBorrows = false → ∃ r_tp, tp.implicitRegion = some r_tp)
    (himp_none : ∀ tp ∈ tps, tp.noBorrows = true → tp.implicitRegion = none)
    (himp_uniq : ∀ tp ∈ tps, ∀ tp' ∈ tps, tp'.id ≠ tp.id →
      tp.implicitRegion.isSome → tp'.implicitRegion ≠ tp.implicitRegion)
    (htp_uniq : ∀ tp₁ ∈ tps, ∀ tp₂ ∈ tps, tp₁.id = tp₂.id → tp₁.implicitRegion = tp₂.implicitRegion)
    (τ : GTy) (R : List LLBC.RegionVar)
    (hsh : τ.nestedMutShapeOkGen tps = true)
    (hexp : ∀ ρ ∈ τ.allExplicitRegions, ExplicitRegScoped tps θ ρ)
    (hsc : ∀ r, τ.containsRegion tps r = true → ScopedReg tps θ r)
    (hR : ∀ r ∈ R, ScopedReg tps θ r) :
    compressMask (keptMaskGen tps θ τ) (projPosMaskGen tps τ R) =
      LLBCSharp.projPosMask (substGTySym θ τ) (R.flatMap (mapRegion tps θ)) := by
  dsimp only [keptMaskGen, projPosMaskGen, LLBCSharp.projPosMask]
  rw [substGTySym_allRegions_eq_flatMap hval himp himp_uniq τ hsh (fun ρ hρ => (hexp ρ hρ).1)]
  have hsub : ∀ r ∈ τ.allRegionsGen tps, ScopedReg tps θ r :=
    fun r hr => hsc r ((containsRegion_gen_iff_mem_allRegionsGen himp_none r τ).mpr hr)
  generalize hrs : τ.allRegionsGen tps = rs at hsub
  clear hrs
  induction rs with
  | nil => rfl
  | cons r rs ih =>
    have hr_sc := hsub r List.mem_cons_self
    have hlen := mapRegion_length_le_one hval r
    rw [List.map_cons, List.map_cons, List.flatMap_cons, List.map_append]
    cases hm : mapRegion tps θ r with
    | nil =>
      simp only [List.isEmpty_nil, Bool.not_true, List.nil_append, List.map_nil]
      dsimp only [compressMask]
      exact ih (fun r' hr' => hsub r' (List.mem_cons_of_mem _ hr'))
    | cons c cs =>
      rw [hm] at hlen
      have hcs : cs = [] := List.eq_nil_of_length_eq_zero (by simp only [List.length_cons] at hlen; omega)
      subst hcs
      have hc_mem : c ∈ mapRegion tps θ r := by rw [hm]; exact List.mem_singleton.mpr rfl
      have hcont := flatMap_mapRegion_contains_iff hval himp_uniq htp_uniq hR hr_sc hc_mem
      simp only [List.isEmpty_cons, Bool.not_false, List.map_cons]
      dsimp only [compressMask]
      rw [hcont, ih (fun r' hr' => hsub r' (List.mem_cons_of_mem _ hr'))]; rfl

private theorem projPosMaskGen_has_true_of_kept {tps : List TyParamDecl} {fnRegs : List LLBC.RegionVar}
    {θ : TySubst} (hval : ValidTySubst tps fnRegs θ)
    (himp : ∀ tp ∈ tps, tp.noBorrows = false → ∃ r_tp, tp.implicitRegion = some r_tp)
    (himp_none : ∀ tp ∈ tps, tp.noBorrows = true → tp.implicitRegion = none)
    (himp_uniq : ∀ tp ∈ tps, ∀ tp' ∈ tps, tp'.id ≠ tp.id →
      tp.implicitRegion.isSome → tp'.implicitRegion ≠ tp.implicitRegion)
    (htp_uniq : ∀ tp₁ ∈ tps, ∀ tp₂ ∈ tps, tp₁.id = tp₂.id → tp₁.implicitRegion = tp₂.implicitRegion)
    (τ : GTy) (R : List LLBC.RegionVar)
    (hsh : τ.nestedMutShapeOkGen tps = true)
    (hexp : ∀ ρ ∈ τ.allExplicitRegions, ExplicitRegScoped tps θ ρ)
    (hsc : ∀ r, τ.containsRegion tps r = true → ScopedReg tps θ r)
    (hR : ∀ r ∈ R, ScopedReg tps θ r)
    (hR_in : ∀ r ∈ R, τ.containsRegion tps r = true)
    (hne : (R.flatMap (mapRegion tps θ)).isEmpty = false) :
    ∃ b ∈ compressMask (keptMaskGen tps θ τ) (projPosMaskGen tps τ R), b = true := by
  rw [compressMask_keptMaskGen_eq hval himp himp_none himp_uniq htp_uniq τ R hsh hexp hsc hR]
  have hne_nil : R.flatMap (mapRegion tps θ) ≠ [] := List.isEmpty_eq_false_iff.mp hne
  obtain ⟨c, hc⟩ := List.exists_mem_of_ne_nil _ hne_nil
  rw [List.mem_flatMap] at hc
  obtain ⟨r, hrR, hcr⟩ := hc
  have hτ_in : τ.containsRegion tps r = true := hR_in r hrR
  have hc_τ : (substGTySym θ τ).containsRegion c = true :=
    (substGTySym_containsRegion_iff hval himp himp_none himp_uniq hsh (fun ρ hρ => (hexp ρ hρ).1) c).mpr
      ⟨r, hτ_in, hcr⟩
  have hc_all : c ∈ (substGTySym θ τ).allRegions :=
    (containsRegion_llbc_iff_mem_allRegions (substGTySym θ τ) c).mp hc_τ
  refine ⟨(R.flatMap (mapRegion tps θ)).contains c,
    List.mem_map.mpr ⟨c, hc_all, rfl⟩,
    List.contains_iff_mem.mpr (List.mem_flatMap.mpr ⟨r, hrR, hcr⟩)⟩

mutual
private theorem keptMaskGen_list_eq {tps : List TyParamDecl} {θ : TySubst}
    (l₁ l₂ : GTyList) (heq : l₁.eqUpToRegions l₂ = true)
    (hex₁ : ∀ ρ ∈ l₁.allExplicitRegions, ExplicitRegScoped tps θ ρ)
    (hex₂ : ∀ ρ ∈ l₂.allExplicitRegions, ExplicitRegScoped tps θ ρ) :
    (l₁.allRegionsGen tps).map (fun r => !(mapRegion tps θ r).isEmpty) =
      (l₂.allRegionsGen tps).map (fun r => !(mapRegion tps θ r).isEmpty) :=
  match l₁, l₂ with
  | .nil, .nil => rfl
  | .cons h₁ t₁, .cons h₂ t₂ => by
    simp only [GTyList.eqUpToRegions, Bool.and_eq_true] at heq
    simp only [GTyList.allExplicitRegions, List.mem_append] at hex₁ hex₂
    simp only [GTyList.allRegionsGen, List.map_append]
    congr 1
    · exact keptMaskGen_ty_eq h₁ h₂ heq.1 (fun ρ hρ => hex₁ ρ (Or.inl hρ)) (fun ρ hρ => hex₂ ρ (Or.inl hρ))
    · exact keptMaskGen_list_eq t₁ t₂ heq.2 (fun ρ hρ => hex₁ ρ (Or.inr hρ)) (fun ρ hρ => hex₂ ρ (Or.inr hρ))
  | .nil, .cons _ _ | .cons _ _, .nil => by simp [GTyList.eqUpToRegions] at heq

private theorem keptMaskGen_adt_eq {tps : List TyParamDecl} {θ : TySubst}
    (s₁ s₂ : GAdtSpec) (heq : s₁.eqUpToRegions s₂ = true)
    (hex₁ : ∀ ρ ∈ s₁.allExplicitRegions, ExplicitRegScoped tps θ ρ)
    (hex₂ : ∀ ρ ∈ s₂.allExplicitRegions, ExplicitRegScoped tps θ ρ) :
    (s₁.allRegionsGen tps).map (fun r => !(mapRegion tps θ r).isEmpty) =
      (s₂.allRegionsGen tps).map (fun r => !(mapRegion tps θ r).isEmpty) :=
  match s₁, s₂ with
  | .mk nm₁ args₁ sz₁ m₁ fr₁ se₁ sy₁ cp₁ rs₁ bms₁,
    .mk nm₂ args₂ sz₂ m₂ fr₂ se₂ sy₂ cp₂ rs₂ bms₂ => by
    simp only [GAdtSpec.eqUpToRegions, Bool.and_eq_true, beq_iff_eq] at heq
    rcases heq with ⟨⟨⟨⟨⟨⟨⟨⟨⟨_, hargs⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, hlen⟩, _⟩
    simp only [GAdtSpec.allExplicitRegions, List.mem_append] at hex₁ hex₂
    simp only [GAdtSpec.allRegionsGen, List.map_append]
    have hrs1 : rs₁.map (fun r => !(mapRegion tps θ r).isEmpty) = List.replicate rs₁.length true := by
      apply List.eq_replicate_iff.mpr
      refine ⟨by simp, ?_⟩
      intro b hb; rw [List.mem_map] at hb
      obtain ⟨r, hr, rfl⟩ := hb
      rw [(hex₁ r (Or.inl hr)).mapRegion_eq]; rfl
    have hrs2 : rs₂.map (fun r => !(mapRegion tps θ r).isEmpty) = List.replicate rs₂.length true := by
      apply List.eq_replicate_iff.mpr
      refine ⟨by simp, ?_⟩
      intro b hb; rw [List.mem_map] at hb
      obtain ⟨r, hr, rfl⟩ := hb
      rw [(hex₂ r (Or.inl hr)).mapRegion_eq]; rfl
    congr 1
    · rw [hrs1, hrs2, hlen]
    · exact keptMaskGen_list_eq args₁ args₂ hargs (fun ρ hρ => hex₁ ρ (Or.inr hρ)) (fun ρ hρ => hex₂ ρ (Or.inr hρ))

private theorem keptMaskGen_ty_eq {tps : List TyParamDecl} {θ : TySubst}
    (τ₁ τ₂ : GTy) (heq : τ₁.eqUpToRegions τ₂ = true)
    (hex₁ : ∀ ρ ∈ τ₁.allExplicitRegions, ExplicitRegScoped tps θ ρ)
    (hex₂ : ∀ ρ ∈ τ₂.allExplicitRegions, ExplicitRegScoped tps θ ρ) :
    keptMaskGen tps θ τ₁ = keptMaskGen tps θ τ₂ :=
  match τ₁, τ₂ with
  | .bool, .bool | .int, .int | .unit, .unit => rfl
  | .pair a₀ a₁, .pair b₀ b₁ | .sum a₀ a₁, .sum b₀ b₁ => by
    simp only [GTy.eqUpToRegions, Bool.and_eq_true] at heq
    simp only [GTy.allExplicitRegions, List.mem_append] at hex₁ hex₂
    simp only [keptMaskGen, GTy.allRegionsGen, List.map_append]
    congr 1
    · exact keptMaskGen_ty_eq a₀ b₀ heq.1 (fun ρ hρ => hex₁ ρ (Or.inl hρ)) (fun ρ hρ => hex₂ ρ (Or.inl hρ))
    · exact keptMaskGen_ty_eq a₁ b₁ heq.2 (fun ρ hρ => hex₁ ρ (Or.inr hρ)) (fun ρ hρ => hex₂ ρ (Or.inr hρ))
  | .ref ρ₁ a, .ref ρ₂ b => by
    simp only [keptMaskGen, GTy.allRegionsGen, List.map_cons]
    rw [(hex₁ ρ₁ List.mem_cons_self).mapRegion_eq, (hex₂ ρ₂ List.mem_cons_self).mapRegion_eq]
    congr 1
    exact keptMaskGen_ty_eq a b heq
      (fun ρ hρ => hex₁ ρ (List.mem_cons_of_mem _ hρ))
      (fun ρ hρ => hex₂ ρ (List.mem_cons_of_mem _ hρ))
  | .refMut ρ₁ a, .refMut ρ₂ b => by
    simp only [keptMaskGen, GTy.allRegionsGen, List.map_cons]
    rw [(hex₁ ρ₁ List.mem_cons_self).mapRegion_eq, (hex₂ ρ₂ List.mem_cons_self).mapRegion_eq]
    congr 1
    exact keptMaskGen_ty_eq a b heq
      (fun ρ hρ => hex₁ ρ (List.mem_cons_of_mem _ hρ))
      (fun ρ hρ => hex₂ ρ (List.mem_cons_of_mem _ hρ))
  | .rawPtr _, .rawPtr _ => rfl
  | .unsafeCell a, .unsafeCell b => by
    simp only [GTy.eqUpToRegions] at heq
    simp only [GTy.allExplicitRegions] at hex₁ hex₂
    exact keptMaskGen_ty_eq a b heq hex₁ hex₂
  | .adt s₁, .adt s₂ => keptMaskGen_adt_eq s₁ s₂ heq hex₁ hex₂
  | .tvar α, .tvar β => by
    simp only [GTy.eqUpToRegions, beq_iff_eq] at heq; subst heq; rfl
  | .bool, .int | .bool, .unit | .bool, .pair _ _ | .bool, .sum _ _
  | .bool, .ref _ _ | .bool, .refMut _ _ | .bool, .rawPtr _
  | .bool, .unsafeCell _ | .bool, .adt _ | .bool, .tvar _
  | .int, .bool | .int, .unit | .int, .pair _ _ | .int, .sum _ _
  | .int, .ref _ _ | .int, .refMut _ _ | .int, .rawPtr _
  | .int, .unsafeCell _ | .int, .adt _ | .int, .tvar _
  | .unit, .bool | .unit, .int | .unit, .pair _ _ | .unit, .sum _ _
  | .unit, .ref _ _ | .unit, .refMut _ _ | .unit, .rawPtr _
  | .unit, .unsafeCell _ | .unit, .adt _ | .unit, .tvar _
  | .pair _ _, .bool | .pair _ _, .int | .pair _ _, .unit | .pair _ _, .sum _ _
  | .pair _ _, .ref _ _ | .pair _ _, .refMut _ _ | .pair _ _, .rawPtr _
  | .pair _ _, .unsafeCell _ | .pair _ _, .adt _ | .pair _ _, .tvar _
  | .sum _ _, .bool | .sum _ _, .int | .sum _ _, .unit | .sum _ _, .pair _ _
  | .sum _ _, .ref _ _ | .sum _ _, .refMut _ _ | .sum _ _, .rawPtr _
  | .sum _ _, .unsafeCell _ | .sum _ _, .adt _ | .sum _ _, .tvar _
  | .ref _ _, .bool | .ref _ _, .int | .ref _ _, .unit | .ref _ _, .pair _ _
  | .ref _ _, .sum _ _ | .ref _ _, .refMut _ _ | .ref _ _, .rawPtr _
  | .ref _ _, .unsafeCell _ | .ref _ _, .adt _ | .ref _ _, .tvar _
  | .refMut _ _, .bool | .refMut _ _, .int | .refMut _ _, .unit | .refMut _ _, .pair _ _
  | .refMut _ _, .sum _ _ | .refMut _ _, .ref _ _ | .refMut _ _, .rawPtr _
  | .refMut _ _, .unsafeCell _ | .refMut _ _, .adt _ | .refMut _ _, .tvar _
  | .rawPtr _, .bool | .rawPtr _, .int | .rawPtr _, .unit | .rawPtr _, .pair _ _
  | .rawPtr _, .sum _ _ | .rawPtr _, .ref _ _ | .rawPtr _, .refMut _ _
  | .rawPtr _, .unsafeCell _ | .rawPtr _, .adt _ | .rawPtr _, .tvar _
  | .unsafeCell _, .bool | .unsafeCell _, .int | .unsafeCell _, .unit | .unsafeCell _, .pair _ _
  | .unsafeCell _, .sum _ _ | .unsafeCell _, .ref _ _ | .unsafeCell _, .refMut _ _
  | .unsafeCell _, .rawPtr _ | .unsafeCell _, .adt _ | .unsafeCell _, .tvar _
  | .adt _, .bool | .adt _, .int | .adt _, .unit | .adt _, .pair _ _
  | .adt _, .sum _ _ | .adt _, .ref _ _ | .adt _, .refMut _ _
  | .adt _, .rawPtr _ | .adt _, .unsafeCell _ | .adt _, .tvar _
  | .tvar _, .bool | .tvar _, .int | .tvar _, .unit | .tvar _, .pair _ _
  | .tvar _, .sum _ _ | .tvar _, .ref _ _ | .tvar _, .refMut _ _
  | .tvar _, .rawPtr _ | .tvar _, .unsafeCell _ | .tvar _, .adt _ => by
    simp [GTy.eqUpToRegions] at heq
end

private theorem list_filterMap_filter_pair {α : Type} (keep : α → Bool) (g : α → LLBCSharp.Ty × List LLBC.RegionVar) :
    ∀ (xs : List α),
      xs.filterMap (fun x => if keep x then some (g x) else none) = (xs.filter keep).map g
  | [] => rfl
  | x :: xs => by
    rw [List.filterMap_cons, List.filter_cons]
    cases hk : keep x <;> simp [list_filterMap_filter_pair keep g xs]

private theorem maskCoverEqGen_subst {tps : List TyParamDecl} {fnRegs : List LLBC.RegionVar}
    {θ : TySubst} (hval : ValidTySubst tps fnRegs θ)
    (himp : ∀ tp ∈ tps, tp.noBorrows = false → ∃ r_tp, tp.implicitRegion = some r_tp)
    (himp_none : ∀ tp ∈ tps, tp.noBorrows = true → tp.implicitRegion = none)
    (himp_uniq : ∀ tp ∈ tps, ∀ tp' ∈ tps, tp'.id ≠ tp.id →
      tp.implicitRegion.isSome → tp'.implicitRegion ≠ tp.implicitRegion)
    (htp_uniq : ∀ tp₁ ∈ tps, ∀ tp₂ ∈ tps, tp₁.id = tp₂.id → tp₁.implicitRegion = tp₂.implicitRegion)
    {bs ls : List (GTy × List LLBC.RegionVar)}
    (hbs_sc : ∀ p ∈ bs, p.1.nestedMutShapeOkGen tps = true ∧
      (∀ ρ ∈ p.1.allExplicitRegions, ExplicitRegScoped tps θ ρ) ∧
      (∀ r, p.1.containsRegion tps r = true → ScopedReg tps θ r) ∧
      (∀ r ∈ p.2, ScopedReg tps θ r) ∧ (∀ r ∈ p.2, p.1.containsRegion tps r = true))
    (hls_sc : ∀ p ∈ ls, p.1.nestedMutShapeOkGen tps = true ∧
      (∀ ρ ∈ p.1.allExplicitRegions, ExplicitRegScoped tps θ ρ) ∧
      (∀ r, p.1.containsRegion tps r = true → ScopedReg tps θ r) ∧
      (∀ r ∈ p.2, ScopedReg tps θ r) ∧ (∀ r ∈ p.2, p.1.containsRegion tps r = true))
    (hcov : maskCoverEqGen tps bs ls = true) :
    LLBCSharp.maskCoverEq
      (bs.filterMap (fun p =>
        let R' := p.2.flatMap (mapRegion tps θ)
        if R'.isEmpty then none else some (substGTySym θ p.1, R')))
      (ls.filterMap (fun p =>
        let R' := p.2.flatMap (mapRegion tps θ)
        if R'.isEmpty then none else some (substGTySym θ p.1, R'))) = true := by
  let conv : GTy × List LLBC.RegionVar → Option (LLBCSharp.Ty × List LLBC.RegionVar) := fun p =>
    let R' := p.2.flatMap (mapRegion tps θ)
    if R'.isEmpty then none else some (substGTySym θ p.1, R')
  let keep : GTy × List LLBC.RegionVar → Bool := fun p => !(p.2.flatMap (mapRegion tps θ)).isEmpty
  have hfm_eq : ∀ xs : List (GTy × List LLBC.RegionVar),
      xs.filterMap conv = (xs.filter keep).map (fun p => (substGTySym θ p.1, p.2.flatMap (mapRegion tps θ))) := by
    intro xs
    rw [← list_filterMap_filter_pair keep (fun p => (substGTySym θ p.1, p.2.flatMap (mapRegion tps θ))) xs]
    congr 1; funext p
    dsimp only [conv, keep]
    by_cases he : (p.2.flatMap (mapRegion tps θ)).isEmpty = true <;> simp [he]
  cases bs with
  | nil =>
    simp only [maskCoverEqGen, List.isEmpty_iff] at hcov
    subst hcov
    rfl
  | cons p₀ bs_rest =>
    have hls_ne : ls ≠ [] := by
      intro h; simp [maskCoverEqGen, h] at hcov
    let τ₀ := p₀.1
    let R₀ := p₀.2
    have hcov' := hcov
    dsimp only [maskCoverEqGen] at hcov'
    have hls_e : ls.isEmpty = false := List.isEmpty_eq_false_iff.mpr hls_ne
    simp only [hls_e, Bool.false_eq_true, ↓reduceIte] at hcov'
    have hagree : ((p₀ :: bs_rest).all (fun p => τ₀.eqUpToRegions p.1) &&
        ls.all (fun p => τ₀.eqUpToRegions p.1)) = true := by
      cases ha : ((p₀ :: bs_rest).all (fun p => τ₀.eqUpToRegions p.1) &&
          ls.all (fun p => τ₀.eqUpToRegions p.1))
      · have ha' : (!(((p₀ :: bs_rest).all fun x => p₀.1.eqUpToRegions x.1) &&
            ls.all fun x => p₀.1.eqUpToRegions x.1)) = true := by
          dsimp only [τ₀] at ha; rw [ha]; rfl
        rw [ha'] at hcov'; contradiction
      · rfl
    have hagree' : (((p₀ :: bs_rest).all fun x => p₀.1.eqUpToRegions x.1) &&
        ls.all fun x => p₀.1.eqUpToRegions x.1) = true := hagree
    simp only [hagree', Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hcov'
    simp only [Bool.and_eq_true, List.all_eq_true] at hagree
    cases hcb : LLBCSharp.maskCounts (τ₀.allRegionsGen tps).length
        ((p₀ :: bs_rest).map fun p => projPosMaskGen tps p.1 p.2) with
    | none => rw [hcb] at hcov'; cases hcov'
    | some c_b =>
      cases hcl : LLBCSharp.maskCounts (τ₀.allRegionsGen tps).length
          (ls.map fun p => projPosMaskGen tps p.1 p.2) with
      | none => rw [hcb, hcl] at hcov'; cases hcov'
      | some c_l =>
        rw [hcb, hcl] at hcov'
        simp only [Bool.and_eq_true, beq_iff_eq] at hcov'
        rcases hcov' with ⟨hcb_eq, hcb_le1⟩
        subst hcb_eq
        let k := keptMaskGen tps θ τ₀
        have hk_eq_b : ∀ p ∈ p₀ :: bs_rest, keptMaskGen tps θ p.1 = k := fun p hp =>
          (keptMaskGen_ty_eq _ _ (hagree.1 p hp)
            (hbs_sc p₀ List.mem_cons_self).2.1 (hbs_sc p hp).2.1).symm
        have hk_eq_l : ∀ p ∈ ls, keptMaskGen tps θ p.1 = k := fun p hp =>
          (keptMaskGen_ty_eq _ _ (hagree.2 p hp)
            (hbs_sc p₀ List.mem_cons_self).2.1 (hls_sc p hp).2.1).symm
        have hk_len_b : ∀ p ∈ p₀ :: bs_rest, (projPosMaskGen tps p.1 p.2).length = k.length := by
          intro p hp
          have heq := hk_eq_b p hp
          have hlen := congrArg List.length heq
          simp only [keptMaskGen, List.length_map] at hlen
          simpa [projPosMaskGen] using hlen
        have hk_len_l : ∀ p ∈ ls, (projPosMaskGen tps p.1 p.2).length = k.length := by
          intro p hp
          have heq := hk_eq_l p hp
          have hlen := congrArg List.length heq
          simp only [keptMaskGen, List.length_map] at hlen
          simpa [projPosMaskGen] using hlen
        have hdrop_b : ∀ p ∈ p₀ :: bs_rest, keep p = false →
            (compressMask k (projPosMaskGen tps p.1 p.2)).all (· == false) = true := by
          intro p hp hkf
          rw [← hk_eq_b p hp]
          have hsc := hbs_sc p hp
          rw [compressMask_keptMaskGen_eq hval himp himp_none himp_uniq htp_uniq
            p.1 p.2 hsc.1 hsc.2.1 hsc.2.2.1 hsc.2.2.2.1]
          have hem : p.2.flatMap (mapRegion tps θ) = [] := by
            simp only [keep, Bool.not_eq_false', List.isEmpty_iff] at hkf; exact hkf
          rw [hem, List.all_eq_true]
          intro x hx; rw [LLBCSharp.projPosMask, List.mem_map] at hx
          rcases hx with ⟨c, _, rfl⟩; simp
        have hdrop_l : ∀ p ∈ ls, keep p = false →
            (compressMask k (projPosMaskGen tps p.1 p.2)).all (· == false) = true := by
          intro p hp hkf
          rw [← hk_eq_l p hp]
          have hsc := hls_sc p hp
          rw [compressMask_keptMaskGen_eq hval himp himp_none himp_uniq htp_uniq
            p.1 p.2 hsc.1 hsc.2.1 hsc.2.2.1 hsc.2.2.2.1]
          have hem : p.2.flatMap (mapRegion tps θ) = [] := by
            simp only [keep, Bool.not_eq_false', List.isEmpty_iff] at hkf; exact hkf
          rw [hem, List.all_eq_true]
          intro x hx; rw [LLBCSharp.projPosMask, List.mem_map] at hx
          rcases hx with ⟨c, _, rfl⟩; simp
        have hlen_k : (τ₀.allRegionsGen tps).length = k.length := by simp [k, keptMaskGen]
        rw [hlen_k] at hcb hcl
        have hmc_b := maskCounts_filterCompress k keep (fun p => projPosMaskGen tps p.1 p.2)
          (p₀ :: bs_rest) hk_len_b hdrop_b hcb
        have hmc_l := maskCounts_filterCompress k keep (fun p => projPosMaskGen tps p.1 p.2)
          ls hk_len_l hdrop_l hcl
        have hpos_b : ∀ p ∈ p₀ :: bs_rest, keep p = true →
            ∃ b ∈ compressMask k (projPosMaskGen tps p.1 p.2), b = true := by
          intro p hp hkt
          rw [← hk_eq_b p hp]
          have hsc := hbs_sc p hp
          exact projPosMaskGen_has_true_of_kept hval himp himp_none himp_uniq htp_uniq
            p.1 p.2 hsc.1 hsc.2.1 hsc.2.2.1 hsc.2.2.2.1 hsc.2.2.2.2
            (by simpa [keep] using hkt)
        have hpos_l : ∀ p ∈ ls, keep p = true →
            ∃ b ∈ compressMask k (projPosMaskGen tps p.1 p.2), b = true := by
          intro p hp hkt
          rw [← hk_eq_l p hp]
          have hsc := hls_sc p hp
          exact projPosMaskGen_has_true_of_kept hval himp himp_none himp_uniq htp_uniq
            p.1 p.2 hsc.1 hsc.2.1 hsc.2.2.1 hsc.2.2.2.1 hsc.2.2.2.2
            (by simpa [keep] using hkt)
        rw [hfm_eq, hfm_eq]
        cases hf_b : (p₀ :: bs_rest).filter keep with
        | nil =>
          simp only [hf_b, List.map_nil, LLBCSharp.maskCounts, Option.some.injEq] at hmc_b
          have hls_nil := maskCounts_all_zero_of_filterMap keep (fun p => projPosMaskGen tps p.1 p.2)
            ls hk_len_l hpos_l hcl hmc_b.symm
          simp [hls_nil, LLBCSharp.maskCoverEq]
        | cons b₀ bt =>
          have hls_f_ne : ls.filter keep ≠ [] := by
            intro hf_l
            simp only [hf_l, List.map_nil, LLBCSharp.maskCounts, Option.some.injEq] at hmc_l
            have hbs_nil := maskCounts_all_zero_of_filterMap keep (fun p => projPosMaskGen tps p.1 p.2)
              (p₀ :: bs_rest) hk_len_b hpos_b hcb hmc_l.symm
            rw [hbs_nil] at hf_b; cases hf_b
          have h_is_l : ((ls.filter keep).map (fun p => (substGTySym θ p.1, p.2.flatMap (mapRegion tps θ)))).isEmpty = false := by
            cases hf_l : ls.filter keep with
            | nil => exact absurd hf_l hls_f_ne
            | cons _ _ => rfl
          have hb₀_mem : b₀ ∈ p₀ :: bs_rest := (List.mem_filter.mp (hf_b ▸ List.mem_cons_self)).1
          have heq_τ₀_b₀ : LLBCSharp.EqUpToRegions (substGTySym θ τ₀) (substGTySym θ b₀.1) :=
            eqUpToRegions_substGTySym_of_eqUpToRegions (hagree.1 b₀ hb₀_mem) θ
          have hlen_b₀ : (substGTySym θ b₀.1).allRegions.length = k.count true := by
            rw [allRegions_substGTySym_len_eq hval himp himp_uniq b₀.1 (hbs_sc b₀ hb₀_mem).1 (hbs_sc b₀ hb₀_mem).2.1,
              hk_eq_b b₀ hb₀_mem]
          have hagree_c_b : ((b₀ :: bt).map (fun p => (substGTySym θ p.1, p.2.flatMap (mapRegion tps θ)))).all
              (fun p => decide (LLBCSharp.EqUpToRegions (substGTySym θ b₀.1) p.1)) = true := by
            rw [List.all_eq_true]; intro q hq
            rw [← hf_b, List.mem_map] at hq
            obtain ⟨p, hp_f, rfl⟩ := hq
            have hp_m := (List.mem_filter.mp hp_f).1
            exact decide_eq_true (heq_τ₀_b₀.symm.trans (eqUpToRegions_substGTySym_of_eqUpToRegions (hagree.1 p hp_m) θ))
          have hagree_c_l : ((ls.filter keep).map (fun p => (substGTySym θ p.1, p.2.flatMap (mapRegion tps θ)))).all
              (fun p => decide (LLBCSharp.EqUpToRegions (substGTySym θ b₀.1) p.1)) = true := by
            rw [List.all_eq_true]; intro q hq
            rw [List.mem_map] at hq
            obtain ⟨p, hp_f, rfl⟩ := hq
            have hp_m := (List.mem_filter.mp hp_f).1
            exact decide_eq_true (heq_τ₀_b₀.symm.trans (eqUpToRegions_substGTySym_of_eqUpToRegions (hagree.2 p hp_m) θ))
          have hmap_b : ((b₀ :: bt).map (fun p => (substGTySym θ p.1, p.2.flatMap (mapRegion tps θ)))).map
              (fun p => LLBCSharp.projPosMask p.1 p.2) =
              ((p₀ :: bs_rest).filter keep).map (fun p => compressMask k (projPosMaskGen tps p.1 p.2)) := by
            rw [← hf_b]; simp only [List.map_map]; apply List.map_congr_left
            intro p hp_f
            have hp_m := (List.mem_filter.mp hp_f).1
            have hsc := hbs_sc p hp_m
            dsimp only [Function.comp_def]
            rw [← hk_eq_b p hp_m]
            exact (compressMask_keptMaskGen_eq hval himp himp_none himp_uniq htp_uniq
              p.1 p.2 hsc.1 hsc.2.1 hsc.2.2.1 hsc.2.2.2.1).symm
          have hmap_l : ((ls.filter keep).map (fun p => (substGTySym θ p.1, p.2.flatMap (mapRegion tps θ)))).map
              (fun p => LLBCSharp.projPosMask p.1 p.2) =
              (ls.filter keep).map (fun p => compressMask k (projPosMaskGen tps p.1 p.2)) := by
            simp only [List.map_map]; apply List.map_congr_left
            intro p hp_f
            have hp_m := (List.mem_filter.mp hp_f).1
            have hsc := hls_sc p hp_m
            dsimp only [Function.comp_def]
            rw [← hk_eq_l p hp_m]
            exact (compressMask_keptMaskGen_eq hval himp himp_none himp_uniq htp_uniq
              p.1 p.2 hsc.1 hsc.2.1 hsc.2.2.1 hsc.2.2.2.1).symm
          dsimp only [LLBCSharp.maskCoverEq]
          simp only [List.map_cons, h_is_l, Bool.false_eq_true, ↓reduceIte]
          simp only [List.map_cons] at hagree_c_b hmap_b
          simp only [hagree_c_b, hagree_c_l, Bool.and_self, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
          rw [hlen_b₀, hmap_b, hmap_l, hmc_b, hmc_l]
          simp [compressMask_all_le_one k c_b hcb_le1]

private theorem filterMap_substGAbsProj_projBorrows (tps : List TyParamDecl) (θ : TySubst)
    (σ_p : LLBCSharp.SymId) :
    ∀ (ps : List GAbsProj),
      ((ps.filterMap (substGAbsProj? tps θ)).filterMap fun
        | .projBorrows σ' τ' R' => if σ' == σ_p then some (τ', R') else none
        | _ => none) =
      (ps.filterMap fun
        | .projBorrows σ' τ' R' => if σ' == σ_p then some (τ', R') else none
        | _ => none).filterMap (fun q =>
          let R' := q.2.flatMap (mapRegion tps θ)
          if R'.isEmpty then none else some (substGTySym θ q.1, R'))
  | [] => rfl
  | x :: xs => by
    rw [List.filterMap_cons, List.filterMap_cons]
    cases x with
    | projBorrows σ' τ' R' =>
      dsimp only [substGAbsProj?]
      cases hem : (R'.flatMap (mapRegion tps θ)).isEmpty
      · simp only [Bool.false_eq_true, ↓reduceIte, List.filterMap_cons]
        cases hσ' : (σ' == σ_p)
        · simp only [Bool.false_eq_true, ↓reduceIte]
          exact filterMap_substGAbsProj_projBorrows tps θ σ_p xs
        · simp only [↓reduceIte, List.filterMap_cons, hem, Bool.false_eq_true]
          exact congrArg (_ :: ·) (filterMap_substGAbsProj_projBorrows tps θ σ_p xs)
      · simp only [↓reduceIte]
        cases hσ' : (σ' == σ_p)
        · simp only [Bool.false_eq_true, ↓reduceIte]
          exact filterMap_substGAbsProj_projBorrows tps θ σ_p xs
        · simp only [↓reduceIte, List.filterMap_cons, hem]
          exact filterMap_substGAbsProj_projBorrows tps θ σ_p xs
    | projLoans _ _ _ | pendingProjLoans _ _ _ | pendingProjBorrows _ _ _ =>
      dsimp only [substGAbsProj?]
      cases hem : (List.isEmpty _) <;>
        simp only [Bool.false_eq_true, ↓reduceIte, List.filterMap_cons,
          filterMap_substGAbsProj_projBorrows tps θ σ_p xs]

private theorem filterMap_substGAbsProj_projLoans (tps : List TyParamDecl) (θ : TySubst)
    (σ_p : LLBCSharp.SymId) :
    ∀ (ps : List GAbsProj),
      ((ps.filterMap (substGAbsProj? tps θ)).filterMap fun
        | .projLoans σ' τ' R' => if σ' == σ_p then some (τ', R') else none
        | _ => none) =
      (ps.filterMap fun
        | .projLoans σ' τ' R' => if σ' == σ_p then some (τ', R') else none
        | _ => none).filterMap (fun q =>
          let R' := q.2.flatMap (mapRegion tps θ)
          if R'.isEmpty then none else some (substGTySym θ q.1, R'))
  | [] => rfl
  | x :: xs => by
    rw [List.filterMap_cons, List.filterMap_cons]
    cases x with
    | projLoans σ' τ' R' =>
      dsimp only [substGAbsProj?]
      cases hem : (R'.flatMap (mapRegion tps θ)).isEmpty
      · simp only [Bool.false_eq_true, ↓reduceIte, List.filterMap_cons]
        cases hσ' : (σ' == σ_p)
        · simp only [Bool.false_eq_true, ↓reduceIte]
          exact filterMap_substGAbsProj_projLoans tps θ σ_p xs
        · simp only [↓reduceIte, List.filterMap_cons, hem, Bool.false_eq_true]
          exact congrArg (_ :: ·) (filterMap_substGAbsProj_projLoans tps θ σ_p xs)
      · simp only [↓reduceIte]
        cases hσ' : (σ' == σ_p)
        · simp only [Bool.false_eq_true, ↓reduceIte]
          exact filterMap_substGAbsProj_projLoans tps θ σ_p xs
        · simp only [↓reduceIte, List.filterMap_cons, hem]
          exact filterMap_substGAbsProj_projLoans tps θ σ_p xs
    | projBorrows _ _ _ | pendingProjLoans _ _ _ | pendingProjBorrows _ _ _ =>
      dsimp only [substGAbsProj?]
      cases hem : (List.isEmpty _) <;>
        simp only [Bool.false_eq_true, ↓reduceIte, List.filterMap_cons,
          filterMap_substGAbsProj_projLoans tps θ σ_p xs]

private theorem flatMap_projLoans_substGRegionAbs_eq (tps : List TyParamDecl) (θ : TySubst)
    (σ_p : LLBCSharp.SymId) (keptIds : List AbsId) :
    ∀ (As : List GRegionAbs),
      (∀ A ∈ As, A.isErased tps θ = true → ∀ p ∈ A.projs, substGAbsProj? tps θ p = none) →
      ((As.filterMap (substGRegionAbs? tps θ keptIds)).flatMap fun A => A.projs.filterMap fun
        | .projLoans σ' τ R => if σ' == σ_p then some (τ, R) else none
        | _ => none) =
      (As.flatMap fun A => A.projs.filterMap fun
        | .projLoans σ' τ R => if σ' == σ_p then some (τ, R) else none
        | _ => none).filterMap (fun q =>
          let R' := q.2.flatMap (mapRegion tps θ)
          if R'.isEmpty then none else some (substGTySym θ q.1, R'))
  | [], _ => rfl
  | A :: As, her => by
    rw [List.filterMap_cons, List.flatMap_cons, list_filterMap_append]
    have htl := flatMap_projLoans_substGRegionAbs_eq tps θ σ_p keptIds As
      (fun B hB => her B (List.mem_cons_of_mem _ hB))
    cases herA : A.isErased tps θ
    · have hsA : substGRegionAbs? tps θ keptIds A = some
          { absId := A.absId
            regions := A.regions.flatMap (mapRegion tps θ)
            vals := A.vals.map (substGValWith false (fun _ => 0) θ)
            projs := A.projs.filterMap (substGAbsProj? tps θ)
            waitsOn := A.waitsOn.filter (fun x => keptIds.contains x)
            edgeOutTys := (A.edgeOutIds.filter (fun x => keptIds.contains x)).map (fun x => (x, []))
            noPureShr := A.noPureShr } := by
        simp [substGRegionAbs?, substGRegionAbsWith?, herA]
      rw [hsA]
      simp only [List.flatMap_cons]
      rw [filterMap_substGAbsProj_projLoans tps θ σ_p A.projs, htl]
    · have hsA : substGRegionAbs? tps θ keptIds A = none := by
        simp [substGRegionAbs?, substGRegionAbsWith?, herA]
      rw [hsA]
      have hnone := her A List.mem_cons_self herA
      have hhd_nil : (A.projs.filterMap fun
          | .projLoans σ' τ R => if σ' == σ_p then some (τ, R) else none
          | _ => none).filterMap (fun q =>
            let R' := q.2.flatMap (mapRegion tps θ)
            if R'.isEmpty then none else some (substGTySym θ q.1, R')) = [] := by
        rw [List.eq_nil_iff_forall_not_mem]
        intro q hq
        rw [List.mem_filterMap] at hq
        obtain ⟨⟨τ', R'⟩, hq_in, hq_conv⟩ := hq
        rw [List.mem_filterMap] at hq_in
        obtain ⟨y, hy_in, hy_eq⟩ := hq_in
        cases y with
        | projLoans σ' τ'' R'' =>
          simp only at hy_eq
          split at hy_eq <;> try contradiction
          injection hy_eq with hpair
          have hr'' : R'' = R' := by injection hpair
          have hpy := hnone (.projLoans σ' τ'' R'') hy_in
          dsimp only [substGAbsProj?] at hpy
          split at hpy
          · rename_i hem
            dsimp only at hq_conv
            rw [← hr'', hem] at hq_conv
            simp at hq_conv
          · cases hpy
        | projBorrows _ _ _ | pendingProjLoans _ _ _ | pendingProjBorrows _ _ _ => cases hy_eq
      rw [hhd_nil, List.nil_append, htl]

theorem projPartitionOkGen_subst {tps : List TyParamDecl} {fnRegs : List LLBC.RegionVar}
    {θ : TySubst} (hval : ValidTySubst tps fnRegs θ)
    (himp : ∀ tp ∈ tps, tp.noBorrows = false → ∃ r_tp, tp.implicitRegion = some r_tp)
    (himp_none : ∀ tp ∈ tps, tp.noBorrows = true → tp.implicitRegion = none)
    (himp_uniq : ∀ tp ∈ tps, ∀ tp' ∈ tps, tp'.id ≠ tp.id →
      tp.implicitRegion.isSome → tp'.implicitRegion ≠ tp.implicitRegion)
    (htp_uniq : ∀ tp₁ ∈ tps, ∀ tp₂ ∈ tps, tp₁.id = tp₂.id → tp₁.implicitRegion = tp₂.implicitRegion)
    {Ω : GState} (her : ErasedAbsEmptyVals tps θ Ω)
    {inProjs : List GAbsProj}
    (hin_sc : ∀ σ τ R, GAbsProj.projBorrows σ τ R ∈ inProjs →
      τ.nestedMutShapeOkGen tps = true ∧
      (∀ ρ ∈ τ.allExplicitRegions, ExplicitRegScoped tps θ ρ) ∧
      (∀ r, τ.containsRegion tps r = true → ScopedReg tps θ r) ∧
      (∀ r ∈ R, ScopedReg tps θ r) ∧ (∀ r ∈ R, τ.containsRegion tps r = true))
    (habs_sc : ∀ A ∈ Ω.abs, ∀ σ τ R, GAbsProj.projLoans σ τ R ∈ A.projs →
      τ.nestedMutShapeOkGen tps = true ∧
      (∀ ρ ∈ τ.allExplicitRegions, ExplicitRegScoped tps θ ρ) ∧
      (∀ r, τ.containsRegion tps r = true → ScopedReg tps θ r) ∧
      (∀ r ∈ R, ScopedReg tps θ r) ∧ (∀ r ∈ R, τ.containsRegion tps r = true))
    (hpart : projPartitionOkGen tps Ω inProjs = true) :
    LLBCSharp.InstSig.projPartitionOk (substGState tps θ Ω)
      (inProjs.filterMap (substGAbsProj? tps θ)) = true := by
  dsimp only [LLBCSharp.InstSig.projPartitionOk]
  rw [List.all_eq_true]
  intro σ hσ_mem
  rw [LLBCSharp.mem_dedupSymsAux, List.mem_filterMap] at hσ_mem
  obtain ⟨⟨q, hq_in, hq_eq⟩, _⟩ := hσ_mem
  rw [List.mem_filterMap] at hq_in
  obtain ⟨p, hp_in, hp_sub⟩ := hq_in
  cases p with
  | projBorrows σ_p τ_p R_p =>
    dsimp only [substGAbsProj?] at hp_sub
    split at hp_sub
    · cases hp_sub
    · injection hp_sub with hp_eq
      subst hp_eq
      injection hq_eq with hσ_eq
      subst hσ_eq
      have hσ_gen : σ_p ∈ LLBCSharp.dedupSymsAux [] (inProjs.filterMap fun
          | .projBorrows σ' _ _ => some σ'
          | _ => none) := by
        rw [LLBCSharp.mem_dedupSymsAux]
        exact ⟨List.mem_filterMap.mpr ⟨.projBorrows σ_p τ_p R_p, hp_in, rfl⟩, List.not_mem_nil⟩
      dsimp only [projPartitionOkGen] at hpart
      have hcov_gen := List.all_eq_true.mp hpart σ_p hσ_gen
      let conv : GTy × List LLBC.RegionVar → Option (LLBCSharp.Ty × List LLBC.RegionVar) := fun q =>
        let R' := q.2.flatMap (mapRegion tps θ)
        if R'.isEmpty then none else some (substGTySym θ q.1, R')
      have hbs_eq :
          ((inProjs.filterMap (substGAbsProj? tps θ)).filterMap fun
            | .projBorrows σ' τ' R' => if σ' == σ_p then some (τ', R') else none
            | _ => none) =
          (inProjs.filterMap fun
            | .projBorrows σ' τ' R' => if σ' == σ_p then some (τ', R') else none
            | _ => none).filterMap conv :=
        filterMap_substGAbsProj_projBorrows tps θ σ_p inProjs
      have hls_eq :
          ((substGState tps θ Ω).abs.flatMap fun A => A.projs.filterMap fun
            | .projLoans σ' τ R => if σ' == σ_p then some (τ, R) else none
            | _ => none) =
          (Ω.abs.flatMap fun A => A.projs.filterMap fun
            | .projLoans σ' τ R => if σ' == σ_p then some (τ, R) else none
            | _ => none).filterMap conv := by
        simp only [substGState, substGStateWith]
        exact flatMap_projLoans_substGRegionAbs_eq tps θ σ_p
          ((Ω.abs.filter (fun B => !B.isErased tps θ)).map GRegionAbs.absId) Ω.abs
          (fun A hA herA => (her A hA herA).2)
      erw [hbs_eq, hls_eq]
      refine maskCoverEqGen_subst hval himp himp_none himp_uniq htp_uniq ?_ ?_ hcov_gen
      · intro q hq
        rw [List.mem_filterMap] at hq
        obtain ⟨p, hp_in_l, hp_q⟩ := hq
        cases p with
        | projBorrows σ' τ' R' =>
          simp only at hp_q; split at hp_q <;> try contradiction
          injection hp_q with hp_q'; subst hp_q'
          exact hin_sc σ' τ' R' hp_in_l
        | projLoans _ _ _ | pendingProjLoans _ _ _ | pendingProjBorrows _ _ _ => cases hp_q
      · intro q hq
        rw [List.mem_flatMap] at hq
        obtain ⟨A, hA_m, hqA⟩ := hq
        rw [List.mem_filterMap] at hqA
        obtain ⟨p, hp_m, hp_q⟩ := hqA
        cases p with
        | projLoans σ' τ' R' =>
          simp only at hp_q; split at hp_q <;> try contradiction
          injection hp_q with hp_q'; subst hp_q'
          exact habs_sc A hA_m σ' τ' R' hp_m
        | projBorrows _ _ _ | pendingProjLoans _ _ _ | pendingProjBorrows _ _ _ => cases hp_q
  | projLoans _ _ _ | pendingProjLoans _ _ _ | pendingProjBorrows _ _ _ =>
    dsimp only [substGAbsProj?] at hp_sub
    split at hp_sub <;> try contradiction
    injection hp_sub with hp_eq; subst hp_eq; cases hq_eq

/-! ## Section 3: `wellShapedNested2SigGen` → `LLBCSharp.wellShapedNested2Sig` -/

private theorem hasBorrowsOf_false_imp_flatMutGen {tps : List TyParamDecl} :
    ∀ {τ : GTy}, τ.hasBorrowsOf tps = false → τ.flatMutGen tps = true
  | .bool, _ | .int, _ | .unit, _ | .rawPtr _, _ => rfl
  | .pair a b, h | .sum a b, h => by
    simp only [GTy.hasBorrowsOf, Bool.or_eq_false_iff] at h
    simp [GTy.flatMutGen, hasBorrowsOf_false_imp_flatMutGen h.1, hasBorrowsOf_false_imp_flatMutGen h.2]
  | .ref _ _, h | .refMut _ _, h => by simp [GTy.hasBorrowsOf] at h
  | .unsafeCell _, h => by simpa [GTy.hasBorrowsOf, GTy.flatMutGen] using h
  | .adt (.mk _ args _ _ _ _ _ _ _ _), h => by
    simp only [GTy.hasBorrowsOf, GAdtSpec.hasBorrowsOf, Bool.or_eq_false_iff] at h
    simpa [GTy.flatMutGen, GAdtSpec.typeArgs] using h.2
  | .tvar α, h => by
    dsimp only [GTy.hasBorrowsOf] at h
    cases hf : tps.find? (·.id == α) <;> simp [hf] at h
    simp [GTy.flatMutGen, hf]

def flatInnerMutGen (tps : List TyParamDecl) : GTy → Bool
  | .pair τ₀ τ₁ | .sum τ₀ τ₁ => flatInnerMutGen tps τ₀ && flatInnerMutGen tps τ₁
  | .ref _ τ | .unsafeCell τ => flatInnerMutGen tps τ
  | .refMut _ τ_in => (!τ_in.hasBorrowsOf tps || τ_in.flatMutGen tps) && flatInnerMutGen tps τ_in
  | _ => true

private theorem hasBorrowsOf_false_imp_flatInnerMutGen {tps : List TyParamDecl} :
    ∀ {τ : GTy}, τ.hasBorrowsOf tps = false → flatInnerMutGen tps τ = true
  | .bool, _ | .int, _ | .unit, _ | .rawPtr _, _ | .adt _, _ | .tvar _, _ => rfl
  | .pair a b, h | .sum a b, h => by
    simp only [GTy.hasBorrowsOf, Bool.or_eq_false_iff] at h
    simp [flatInnerMutGen, hasBorrowsOf_false_imp_flatInnerMutGen h.1,
      hasBorrowsOf_false_imp_flatInnerMutGen h.2]
  | .ref _ _, h | .refMut _ _, h => by simp [GTy.hasBorrowsOf] at h
  | .unsafeCell τ₀, h => by
    simp only [GTy.hasBorrowsOf] at h
    simpa [flatInnerMutGen] using hasBorrowsOf_false_imp_flatInnerMutGen h

private theorem flatMutGen_imp_flatInnerMutGen {tps : List TyParamDecl} :
    ∀ (τ : GTy), τ.flatMutGen tps = true → flatInnerMutGen tps τ = true
  | .bool => fun _ => rfl
  | .int => fun _ => rfl
  | .unit => fun _ => rfl
  | .rawPtr _ => fun _ => rfl
  | .adt _ => fun _ => rfl
  | .tvar _ => fun _ => rfl
  | .pair a b => fun h => by
    simp only [GTy.flatMutGen, Bool.and_eq_true] at h
    simp [flatInnerMutGen, flatMutGen_imp_flatInnerMutGen a h.1, flatMutGen_imp_flatInnerMutGen b h.2]
  | .sum a b => fun h => by
    simp only [GTy.flatMutGen, Bool.and_eq_true] at h
    simp [flatInnerMutGen, flatMutGen_imp_flatInnerMutGen a h.1, flatMutGen_imp_flatInnerMutGen b h.2]
  | .ref _ τ₀ => fun h => by
    simpa [GTy.flatMutGen, flatInnerMutGen] using flatMutGen_imp_flatInnerMutGen τ₀ h
  | .refMut _ τ₀ => fun h => by
    simp only [GTy.flatMutGen, Bool.not_eq_true'] at h
    simp [flatInnerMutGen, h, hasBorrowsOf_false_imp_flatInnerMutGen h]
  | .unsafeCell τ₀ => fun h => by
    simp only [GTy.flatMutGen, Bool.not_eq_true'] at h
    simpa [flatInnerMutGen] using hasBorrowsOf_false_imp_flatInnerMutGen h

private theorem hasBorrowsOf_imp_exists_containsRegion {tps : List TyParamDecl}
    (himp : ∀ tp ∈ tps, tp.noBorrows = false → ∃ r_tp, tp.implicitRegion = some r_tp) :
    ∀ {τ : GTy}, τ.nestedMutShapeOkGen tps = true → τ.hasBorrowsOf tps = true →
      ∃ r, τ.containsRegion tps r = true
  | .bool, _, h | .int, _, h | .unit, _, h | .rawPtr _, _, h => by simp [GTy.hasBorrowsOf] at h
  | .pair a b, hsh, hb | .sum a b, hsh, hb => by
    simp only [GTy.nestedMutShapeOkGen, Bool.and_eq_true] at hsh
    simp only [GTy.hasBorrowsOf, Bool.or_eq_true] at hb
    rcases hb with ha | hbb
    · obtain ⟨r, hr⟩ := hasBorrowsOf_imp_exists_containsRegion himp hsh.1 ha
      exact ⟨r, by simp [GTy.containsRegion, hr]⟩
    · obtain ⟨r, hr⟩ := hasBorrowsOf_imp_exists_containsRegion himp hsh.2 hbb
      exact ⟨r, by simp [GTy.containsRegion, hr]⟩
  | .ref ρ _, _, _ => ⟨ρ, by simp [GTy.containsRegion]⟩
  | .refMut ρ _, _, _ => ⟨ρ, by simp [GTy.containsRegion]⟩
  | .unsafeCell τ₀, hsh, hb => by
    simp only [GTy.nestedMutShapeOkGen, GTy.hasBorrowsOf] at hsh hb; rw [hb] at hsh; cases hsh
  | .adt (.mk _ args _ _ _ _ _ _ rs _), hsh, hb => by
    simp only [GTy.nestedMutShapeOkGen, GAdtSpec.typeArgs, Bool.not_eq_true'] at hsh
    cases rs with
    | nil => simp [GTy.hasBorrowsOf, GAdtSpec.hasBorrowsOf, hsh] at hb
    | cons r _ => exact ⟨r, by simp [GTy.containsRegion, GAdtSpec.containsRegion]⟩
  | .tvar α, hsh, hb => by
    simp only [GTy.nestedMutShapeOkGen, Option.isSome_iff_exists] at hsh
    rcases hsh with ⟨tp, hfind⟩
    have htp := List.mem_of_find?_eq_some hfind
    simp only [GTy.hasBorrowsOf, hfind] at hb
    have hnb : tp.noBorrows = false := by cases h' : tp.noBorrows <;> simp [h'] at hb; rfl
    obtain ⟨r_tp, himp_r⟩ := himp tp htp hnb
    exact ⟨r_tp, by simp [GTy.containsRegion, hfind, himp_r]⟩

private theorem mem_collectOuterOf_sub_pair_left {tps : List TyParamDecl} {r ρ : LLBC.RegionVar} {a b : GTy}
    (h : ρ ∈ a.collectOuterOf r tps) : ρ ∈ (GTy.pair a b).collectOuterOf r tps := by
  simp only [GTy.collectOuterOf, List.mem_eraseDups, List.mem_append]; left; exact h

private theorem mem_collectOuterOf_sub_pair_right {tps : List TyParamDecl} {r ρ : LLBC.RegionVar} {a b : GTy}
    (h : ρ ∈ b.collectOuterOf r tps) : ρ ∈ (GTy.pair a b).collectOuterOf r tps := by
  simp only [GTy.collectOuterOf, List.mem_eraseDups, List.mem_append]; right; exact h

private theorem mem_collectOuterOf_sub_sum_left {tps : List TyParamDecl} {r ρ : LLBC.RegionVar} {a b : GTy}
    (h : ρ ∈ a.collectOuterOf r tps) : ρ ∈ (GTy.sum a b).collectOuterOf r tps := by
  simp only [GTy.collectOuterOf, List.mem_eraseDups, List.mem_append]; left; exact h

private theorem mem_collectOuterOf_sub_sum_right {tps : List TyParamDecl} {r ρ : LLBC.RegionVar} {a b : GTy}
    (h : ρ ∈ b.collectOuterOf r tps) : ρ ∈ (GTy.sum a b).collectOuterOf r tps := by
  simp only [GTy.collectOuterOf, List.mem_eraseDups, List.mem_append]; right; exact h

private theorem mem_collectOuterOf_sub_ref {tps : List TyParamDecl} {r ρ ρ₀ : LLBC.RegionVar} {a : GTy}
    (h : ρ ∈ a.collectOuterOf r tps) : ρ ∈ (GTy.ref ρ₀ a).collectOuterOf r tps := h

private theorem mem_collectOuterOf_sub_unsafeCell {tps : List TyParamDecl} {r ρ : LLBC.RegionVar} {a : GTy}
    (h : ρ ∈ a.collectOuterOf r tps) : ρ ∈ (GTy.unsafeCell a).collectOuterOf r tps := h

private theorem mem_collectOuterOf_sub_refMut {tps : List TyParamDecl} {r ρ ρ₀ : LLBC.RegionVar} {a : GTy}
    (h : ρ ∈ a.collectOuterOf r tps) : ρ ∈ (GTy.refMut ρ₀ a).collectOuterOf r tps := by
  dsimp only [GTy.collectOuterOf]
  split
  · rw [List.mem_eraseDups]; exact List.mem_cons_of_mem _ h
  · exact h

private theorem mem_collectOuterOf_head_refMut {tps : List TyParamDecl} {r ρ₀ : LLBC.RegionVar} {a : GTy}
    (hne : ρ₀ ≠ r) (hc : a.containsRegion tps r = true) :
    ρ₀ ∈ (GTy.refMut ρ₀ a).collectOuterOf r tps := by
  dsimp only [GTy.collectOuterOf]
  have hcond : (ρ₀ != r && a.containsRegion tps r) = true := by simp [hne, hc]
  simp only [hcond, ↓reduceIte, List.mem_eraseDups]; exact List.mem_cons_self

private theorem underOuter_flatMutGen {tps : List TyParamDecl}
    (himp : ∀ tp ∈ tps, tp.noBorrows = false → ∃ r_tp, tp.implicitRegion = some r_tp)
    (allRegs : List LLBC.RegionVar)
    (outerOf : LLBC.RegionVar → List LLBC.RegionVar)
    (nestedInner : List LLBC.RegionVar)
    (hni : ∀ r ∈ allRegs, !(outerOf r).isEmpty = true → r ∈ nestedInner)
    (hdisj : ∀ ρ ∈ nestedInner, ∀ ρ' ∈ outerOf ρ, ρ' ∈ allRegs ∧ ρ' ∉ nestedInner)
    (ρ_out : LLBC.RegionVar) :
    ∀ {τ_in : GTy},
      τ_in.nestedMutShapeOkGen tps = true →
      τ_in.hasSelfNestedMutGen tps = false →
      τ_in.containsRegion tps ρ_out = false →
      (∀ r, τ_in.containsRegion tps r = true → r ∈ allRegs) →
      (∀ r ρ, ρ ∈ τ_in.collectOuterOf r tps → ρ ∈ outerOf r) →
      (∀ r, τ_in.containsRegion tps r = true → ρ_out ∈ outerOf r) →
      τ_in.flatMutGen tps = true
  | .bool, _, _, _, _, _, _ => rfl
  | .int, _, _, _, _, _, _ => rfl
  | .unit, _, _, _, _, _, _ => rfl
  | .rawPtr _, _, _, _, _, _, _ => rfl
  | .pair a b, hsh, hself, hnc, hall, hco, hro => by
    simp only [GTy.nestedMutShapeOkGen, Bool.and_eq_true] at hsh
    simp only [GTy.hasSelfNestedMutGen, Bool.or_eq_false_iff] at hself
    simp only [GTy.containsRegion, Bool.or_eq_false_iff] at hnc
    simp only [GTy.flatMutGen, Bool.and_eq_true]
    exact ⟨underOuter_flatMutGen himp allRegs outerOf nestedInner hni hdisj ρ_out
        hsh.1 hself.1 hnc.1
        (fun r hr => hall r (by simp [GTy.containsRegion, hr]))
        (fun r ρ hρ => hco r ρ (mem_collectOuterOf_sub_pair_left hρ))
        (fun r hr => hro r (by simp [GTy.containsRegion, hr])),
      underOuter_flatMutGen himp allRegs outerOf nestedInner hni hdisj ρ_out
        hsh.2 hself.2 hnc.2
        (fun r hr => hall r (by simp [GTy.containsRegion, hr]))
        (fun r ρ hρ => hco r ρ (mem_collectOuterOf_sub_pair_right hρ))
        (fun r hr => hro r (by simp [GTy.containsRegion, hr]))⟩
  | .sum a b, hsh, hself, hnc, hall, hco, hro => by
    simp only [GTy.nestedMutShapeOkGen, Bool.and_eq_true] at hsh
    simp only [GTy.hasSelfNestedMutGen, Bool.or_eq_false_iff] at hself
    simp only [GTy.containsRegion, Bool.or_eq_false_iff] at hnc
    simp only [GTy.flatMutGen, Bool.and_eq_true]
    exact ⟨underOuter_flatMutGen himp allRegs outerOf nestedInner hni hdisj ρ_out
        hsh.1 hself.1 hnc.1
        (fun r hr => hall r (by simp [GTy.containsRegion, hr]))
        (fun r ρ hρ => hco r ρ (mem_collectOuterOf_sub_sum_left hρ))
        (fun r hr => hro r (by simp [GTy.containsRegion, hr])),
      underOuter_flatMutGen himp allRegs outerOf nestedInner hni hdisj ρ_out
        hsh.2 hself.2 hnc.2
        (fun r hr => hall r (by simp [GTy.containsRegion, hr]))
        (fun r ρ hρ => hco r ρ (mem_collectOuterOf_sub_sum_right hρ))
        (fun r hr => hro r (by simp [GTy.containsRegion, hr]))⟩
  | .ref _ a, hsh, _, _, _, _, _ => hsh
  | .unsafeCell a, hsh, _, _, _, _, _ => hsh
  | .adt s, hsh, _, _, _, _, _ => hsh
  | .tvar α, hsh, _, _, _, _, _ => hsh
  | .refMut ρ₁ a, hsh, hself, hnc, hall, hco, hro => by
    simp only [GTy.nestedMutShapeOkGen] at hsh
    simp only [GTy.hasSelfNestedMutGen, Bool.or_eq_false_iff, Bool.and_eq_false_iff] at hself
    simp only [GTy.flatMutGen, Bool.not_eq_true']
    cases ha : a.hasBorrowsOf tps with
    | false => rfl
    | true =>
      exfalso
      obtain ⟨r, hr⟩ := hasBorrowsOf_imp_exists_containsRegion himp hsh ha
      have hne_r : ρ₁ ≠ r := by
        intro heq; subst heq
        rcases hself.1 with hnb | hnc'
        · rw [ha] at hnb; cases hnb
        · rw [hr] at hnc'; cases hnc'
      have hr_all : r ∈ allRegs := hall r (by simp [GTy.containsRegion, hr])
      have hρ₁_out : ρ₁ ∈ outerOf r := hco r ρ₁ (mem_collectOuterOf_head_refMut hne_r hr)
      have hr_ni : r ∈ nestedInner := hni r hr_all (by cases h' : outerOf r <;> simp_all)
      have ⟨hρ₁_all, hρ₁_nni⟩ := hdisj r hr_ni ρ₁ hρ₁_out
      have hρ_out_mem : ρ_out ∈ outerOf ρ₁ := hro ρ₁ (by simp [GTy.containsRegion])
      have hρ₁_ni : ρ₁ ∈ nestedInner := hni ρ₁ hρ₁_all (by cases h' : outerOf ρ₁ <;> simp_all)
      exact hρ₁_nni hρ₁_ni

theorem flatInnerMutGen_of_wellShaped {tps : List TyParamDecl}
    (himp : ∀ tp ∈ tps, tp.noBorrows = false → ∃ r_tp, tp.implicitRegion = some r_tp)
    (allRegs : List LLBC.RegionVar)
    (outerOf : LLBC.RegionVar → List LLBC.RegionVar)
    (nestedInner : List LLBC.RegionVar)
    (hni : ∀ r ∈ allRegs, !(outerOf r).isEmpty = true → r ∈ nestedInner)
    (hdisj : ∀ ρ ∈ nestedInner, ∀ ρ' ∈ outerOf ρ, ρ' ∈ allRegs ∧ ρ' ∉ nestedInner) :
    ∀ {τ : GTy},
      τ.nestedMutShapeOkGen tps = true →
      τ.hasSelfNestedMutGen tps = false →
      (∀ r, τ.containsRegion tps r = true → r ∈ allRegs) →
      (∀ r ρ, ρ ∈ τ.collectOuterOf r tps → ρ ∈ outerOf r) →
      flatInnerMutGen tps τ = true
  | .bool, _, _, _, _ | .int, _, _, _, _ | .unit, _, _, _, _ | .rawPtr _, _, _, _, _
  | .adt _, _, _, _, _ | .tvar _, _, _, _, _ => rfl
  | .pair a b, hsh, hself, hall, hco => by
    simp only [GTy.nestedMutShapeOkGen, Bool.and_eq_true] at hsh
    simp only [GTy.hasSelfNestedMutGen, Bool.or_eq_false_iff] at hself
    simp only [flatInnerMutGen, Bool.and_eq_true]
    exact ⟨flatInnerMutGen_of_wellShaped himp allRegs outerOf nestedInner hni hdisj hsh.1 hself.1
        (fun r hr => hall r (by simp [GTy.containsRegion, hr]))
        (fun r ρ hρ => hco r ρ (mem_collectOuterOf_sub_pair_left hρ)),
      flatInnerMutGen_of_wellShaped himp allRegs outerOf nestedInner hni hdisj hsh.2 hself.2
        (fun r hr => hall r (by simp [GTy.containsRegion, hr]))
        (fun r ρ hρ => hco r ρ (mem_collectOuterOf_sub_pair_right hρ))⟩
  | .sum a b, hsh, hself, hall, hco => by
    simp only [GTy.nestedMutShapeOkGen, Bool.and_eq_true] at hsh
    simp only [GTy.hasSelfNestedMutGen, Bool.or_eq_false_iff] at hself
    simp only [flatInnerMutGen, Bool.and_eq_true]
    exact ⟨flatInnerMutGen_of_wellShaped himp allRegs outerOf nestedInner hni hdisj hsh.1 hself.1
        (fun r hr => hall r (by simp [GTy.containsRegion, hr]))
        (fun r ρ hρ => hco r ρ (mem_collectOuterOf_sub_sum_left hρ)),
      flatInnerMutGen_of_wellShaped himp allRegs outerOf nestedInner hni hdisj hsh.2 hself.2
        (fun r hr => hall r (by simp [GTy.containsRegion, hr]))
        (fun r ρ hρ => hco r ρ (mem_collectOuterOf_sub_sum_right hρ))⟩
  | .ref _ a, hsh, _, _, _ => by
    simpa [flatInnerMutGen] using flatMutGen_imp_flatInnerMutGen a hsh
  | .unsafeCell a, hsh, _, _, _ => by
    simp only [GTy.nestedMutShapeOkGen, Bool.not_eq_true'] at hsh
    simpa [flatInnerMutGen] using hasBorrowsOf_false_imp_flatInnerMutGen hsh
  | .refMut ρ_out a, hsh, hself, hall, hco => by
    simp only [GTy.nestedMutShapeOkGen] at hsh
    simp only [GTy.hasSelfNestedMutGen, Bool.or_eq_false_iff, Bool.and_eq_false_iff] at hself
    simp only [flatInnerMutGen, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true']
    cases ha : a.hasBorrowsOf tps with
    | false => exact ⟨Or.inl rfl, hasBorrowsOf_false_imp_flatInnerMutGen ha⟩
    | true =>
      have hnc : a.containsRegion tps ρ_out = false := by
        rcases hself.1 with hnb | hnc'
        · rw [ha] at hnb; cases hnb
        · exact hnc'
      have hflat : a.flatMutGen tps = true :=
        underOuter_flatMutGen himp allRegs outerOf nestedInner hni hdisj ρ_out hsh hself.2 hnc
          (fun r hr => hall r (by simp [GTy.containsRegion, hr]))
          (fun r ρ hρ => hco r ρ (mem_collectOuterOf_sub_refMut hρ))
          (fun r hr => by
            have hne : ρ_out ≠ r := fun heq => by subst heq; rw [hr] at hnc; cases hnc
            exact hco r ρ_out (mem_collectOuterOf_head_refMut hne hr))
      exact ⟨Or.inr hflat, flatMutGen_imp_flatInnerMutGen a hflat⟩

private theorem llbcFlatMut_imp_collectNestedOuterRegions_nil (c : LLBC.RegionVar) :
    ∀ (τ : LLBCSharp.Ty), τ.flatMut = true → τ.collectNestedOuterRegions c = []
  | .bool => fun _ => rfl
  | .int => fun _ => rfl
  | .unit => fun _ => rfl
  | .rawPtr _ => fun _ => rfl
  | .adt _ => fun _ => rfl
  | .pair a b => fun h => by
    simp only [LLBCSharp.Ty.flatMut, Bool.and_eq_true] at h
    simp [LLBCSharp.Ty.collectNestedOuterRegions,
      llbcFlatMut_imp_collectNestedOuterRegions_nil c a h.1,
      llbcFlatMut_imp_collectNestedOuterRegions_nil c b h.2]
  | .sum a b => fun h => by
    simp only [LLBCSharp.Ty.flatMut, Bool.and_eq_true] at h
    simp [LLBCSharp.Ty.collectNestedOuterRegions,
      llbcFlatMut_imp_collectNestedOuterRegions_nil c a h.1,
      llbcFlatMut_imp_collectNestedOuterRegions_nil c b h.2]
  | .ref _ a => fun h => by
    simpa [LLBCSharp.Ty.collectNestedOuterRegions] using llbcFlatMut_imp_collectNestedOuterRegions_nil c a h
  | .unsafeCell a => fun h => by
    simp only [LLBCSharp.Ty.flatMut, Bool.not_eq_true'] at h
    simpa [LLBCSharp.Ty.collectNestedOuterRegions] using
      llbcFlatMut_imp_collectNestedOuterRegions_nil c a (llbcHasBorrows_false_imp_flat_noRef_noTop h).1
  | .refMut ρ' a => fun h => by
    simp only [LLBCSharp.Ty.flatMut, Bool.not_eq_true'] at h
    have hrest := llbcFlatMut_imp_collectNestedOuterRegions_nil c a (llbcHasBorrows_false_imp_flat_noRef_noTop h).1
    simp [LLBCSharp.Ty.collectNestedOuterRegions, h, hrest]

private theorem containsRegionList_imp_hasBorrowsOf {tps : List TyParamDecl} {r : LLBC.RegionVar}
    (himp_none : ∀ tp ∈ tps, tp.noBorrows = true → tp.implicitRegion = none) :
    ∀ (l : GTyList), l.containsRegion tps r = true → l.hasBorrowsOf tps = true
  | .nil => fun h => by cases h
  | .cons hd tl => fun h => by
    simp only [GTyList.containsRegion, Bool.or_eq_true] at h
    simp only [GTyList.hasBorrowsOf, Bool.or_eq_true]
    rcases h with h | h
    · exact Or.inl (containsRegion_imp_hasBorrowsOf himp_none hd h)
    · exact Or.inr (containsRegionList_imp_hasBorrowsOf himp_none tl h)
where
  containsRegion_imp_hasBorrowsOf {tps : List TyParamDecl} {r : LLBC.RegionVar}
      (himp_none : ∀ tp ∈ tps, tp.noBorrows = true → tp.implicitRegion = none) :
      ∀ (τ : GTy), τ.containsRegion tps r = true → τ.hasBorrowsOf tps = true
    | .bool => fun h => by simp [GTy.containsRegion] at h
    | .int => fun h => by simp [GTy.containsRegion] at h
    | .unit => fun h => by simp [GTy.containsRegion] at h
    | .rawPtr _ => fun h => by simp [GTy.containsRegion] at h
    | .pair a b => fun h => by
      simp only [GTy.containsRegion, Bool.or_eq_true] at h
      simp only [GTy.hasBorrowsOf, Bool.or_eq_true]
      rcases h with h | h
      · exact Or.inl (containsRegion_imp_hasBorrowsOf himp_none a h)
      · exact Or.inr (containsRegion_imp_hasBorrowsOf himp_none b h)
    | .sum a b => fun h => by
      simp only [GTy.containsRegion, Bool.or_eq_true] at h
      simp only [GTy.hasBorrowsOf, Bool.or_eq_true]
      rcases h with h | h
      · exact Or.inl (containsRegion_imp_hasBorrowsOf himp_none a h)
      · exact Or.inr (containsRegion_imp_hasBorrowsOf himp_none b h)
    | .ref _ _ => fun _ => rfl
    | .refMut _ _ => fun _ => rfl
    | .unsafeCell a => fun h => by
      simpa [GTy.containsRegion, GTy.hasBorrowsOf] using containsRegion_imp_hasBorrowsOf himp_none a h
    | .adt (.mk _ args _ _ _ _ _ _ rs _) => fun h => by
      simp only [GTy.containsRegion, GAdtSpec.containsRegion, Bool.or_eq_true] at h
      cases rs with
      | nil =>
        simp only [List.contains_nil, Bool.false_eq_true, false_or] at h
        simp only [GTy.hasBorrowsOf, GAdtSpec.hasBorrowsOf, List.isEmpty_nil, Bool.not_true, Bool.false_or]
        exact containsRegionList_imp_hasBorrowsOf himp_none args h
      | cons _ _ =>
        simp [GTy.hasBorrowsOf, GAdtSpec.hasBorrowsOf]
    | .tvar α => fun h => by
      dsimp only [GTy.containsRegion] at h
      dsimp only [GTy.hasBorrowsOf]
      cases hf : tps.find? (·.id == α) with
      | none => simp [hf] at h
      | some tp =>
        have h' : (tp.implicitRegion == some r) = true := by simpa [hf] using h
        have htp := List.mem_of_find?_eq_some hf
        cases hnb : tp.noBorrows
        · simp [hnb]
        · rw [himp_none tp htp hnb] at h'; cases h'

private theorem containsRegion_imp_hasBorrowsOf {tps : List TyParamDecl} {r : LLBC.RegionVar}
    (himp_none : ∀ tp ∈ tps, tp.noBorrows = true → tp.implicitRegion = none)
    (τ : GTy) (h : τ.containsRegion tps r = true) : τ.hasBorrowsOf tps = true :=
  containsRegionList_imp_hasBorrowsOf.containsRegion_imp_hasBorrowsOf himp_none τ h

theorem collectNestedOuterRegions_subset_collectOuterOf {tps : List TyParamDecl}
    {fnRegs : List LLBC.RegionVar} {θ : TySubst} (hval : ValidTySubst tps fnRegs θ)
    (himp : ∀ tp ∈ tps, tp.noBorrows = false → ∃ r_tp, tp.implicitRegion = some r_tp)
    (himp_none : ∀ tp ∈ tps, tp.noBorrows = true → tp.implicitRegion = none)
    (himp_uniq : ∀ tp ∈ tps, ∀ tp' ∈ tps, tp'.id ≠ tp.id →
      tp.implicitRegion.isSome → tp'.implicitRegion ≠ tp.implicitRegion)
    (htp_uniq : ∀ tp₁ ∈ tps, ∀ tp₂ ∈ tps, tp₁.id = tp₂.id → tp₁.implicitRegion = tp₂.implicitRegion)
    {allRegs : List LLBC.RegionVar} (hall_sc : ∀ r ∈ allRegs, ScopedReg tps θ r)
    {r c : LLBC.RegionVar} (hr : r ∈ allRegs) (hc : c ∈ mapRegion tps θ r) :
    ∀ {τ : GTy},
      τ.nestedMutShapeOkGen tps = true →
      (∀ ρ ∈ τ.allExplicitRegions, ExplicitRegScoped tps θ ρ) →
      (∀ r', τ.containsRegion tps r' = true → r' ∈ allRegs) →
      ∀ ρ', ρ' ∈ (substGTySym θ τ).collectNestedOuterRegions c → ρ' ∈ τ.collectOuterOf r tps
  | .bool, _, _, _, _, h | .int, _, _, _, _, h | .unit, _, _, _, _, h | .rawPtr _, _, _, _, _, h => by
    dsimp only [substGTySym, substGTy, LLBCSharp.toSymbolicTy, LLBCSharp.Ty.collectNestedOuterRegions] at h
    cases h
  | .adt s, _, _, _, _, h => by
    dsimp only [substGTySym, substGTy, LLBCSharp.toSymbolicTy, LLBCSharp.Ty.collectNestedOuterRegions] at h
    cases h
  | .tvar α, hsh, _, _, ρ', h => by
    simp only [GTy.nestedMutShapeOkGen, Option.isSome_iff_exists] at hsh
    rcases hsh with ⟨tp, hfind⟩
    have htp := List.mem_of_find?_eq_some hfind
    have heq : tp.id = α := beq_iff_eq.mp (List.find?_some (p := fun tp : TyParamDecl => tp.id == α) hfind)
    subst heq
    have hc_nil := llbcFlatMut_imp_collectNestedOuterRegions_nil c (substGTySym θ (.tvar tp.id)) (hval tp htp).2.1
    rw [hc_nil] at h; cases h
  | .pair a b, hsh, hexp, hregs, ρ', h => by
    simp only [GTy.nestedMutShapeOkGen, Bool.and_eq_true] at hsh
    simp only [GTy.allExplicitRegions, List.mem_append] at hexp
    simp only [substGTySym_pair, LLBCSharp.Ty.collectNestedOuterRegions, List.mem_eraseDups,
      List.mem_append] at h
    rcases h with h | h
    · exact mem_collectOuterOf_sub_pair_left
        (collectNestedOuterRegions_subset_collectOuterOf hval himp himp_none himp_uniq htp_uniq hall_sc hr hc
          hsh.1 (fun ρ hρ => hexp ρ (Or.inl hρ)) (fun r' h' => hregs r' (by simp [GTy.containsRegion, h'])) ρ' h)
    · exact mem_collectOuterOf_sub_pair_right
        (collectNestedOuterRegions_subset_collectOuterOf hval himp himp_none himp_uniq htp_uniq hall_sc hr hc
          hsh.2 (fun ρ hρ => hexp ρ (Or.inr hρ)) (fun r' h' => hregs r' (by simp [GTy.containsRegion, h'])) ρ' h)
  | .sum a b, hsh, hexp, hregs, ρ', h => by
    simp only [GTy.nestedMutShapeOkGen, Bool.and_eq_true] at hsh
    simp only [GTy.allExplicitRegions, List.mem_append] at hexp
    simp only [substGTySym_sum, LLBCSharp.Ty.collectNestedOuterRegions, List.mem_eraseDups,
      List.mem_append] at h
    rcases h with h | h
    · exact mem_collectOuterOf_sub_sum_left
        (collectNestedOuterRegions_subset_collectOuterOf hval himp himp_none himp_uniq htp_uniq hall_sc hr hc
          hsh.1 (fun ρ hρ => hexp ρ (Or.inl hρ)) (fun r' h' => hregs r' (by simp [GTy.containsRegion, h'])) ρ' h)
    · exact mem_collectOuterOf_sub_sum_right
        (collectNestedOuterRegions_subset_collectOuterOf hval himp himp_none himp_uniq htp_uniq hall_sc hr hc
          hsh.2 (fun ρ hρ => hexp ρ (Or.inr hρ)) (fun r' h' => hregs r' (by simp [GTy.containsRegion, h'])) ρ' h)
  | .ref ρ₀ a, hsh, hexp, hregs, ρ', h => by
    simp only [GTy.nestedMutShapeOkGen] at hsh
    simp only [GTy.allExplicitRegions, List.mem_cons] at hexp
    exact collectNestedOuterRegions_subset_collectOuterOf hval himp himp_none himp_uniq htp_uniq hall_sc hr hc
      (flatMutGen_imp_nestedMutShapeOkGen hsh) (fun ρ hρ => hexp ρ (Or.inr hρ))
      (fun r' h' => hregs r' (by simp [GTy.containsRegion, h'])) ρ' h
  | .unsafeCell a, hsh, hexp, hregs, ρ', h => by
    simp only [GTy.nestedMutShapeOkGen, Bool.not_eq_true'] at hsh
    simp only [GTy.allExplicitRegions] at hexp
    exact collectNestedOuterRegions_subset_collectOuterOf hval himp himp_none himp_uniq htp_uniq hall_sc hr hc
      (hasBorrowsOf_false_imp_nestedMutShapeOkGen hsh) hexp
      (fun r' h' => hregs r' (by simp [GTy.containsRegion, h'])) ρ' h
  | .refMut ρ₀ a, hsh, hexp, hregs, ρ', h => by
    simp only [GTy.nestedMutShapeOkGen] at hsh
    simp only [GTy.allExplicitRegions, List.mem_cons] at hexp
    simp only [substGTySym_refMut, LLBCSharp.Ty.collectNestedOuterRegions] at h
    have hrest_sub : ∀ x ∈ (substGTySym θ a).collectNestedOuterRegions c, x ∈ a.collectOuterOf r tps :=
      collectNestedOuterRegions_subset_collectOuterOf hval himp himp_none himp_uniq htp_uniq hall_sc hr hc
        hsh (fun ρ hρ => hexp ρ (Or.inr hρ)) (fun r' h' => hregs r' (by simp [GTy.containsRegion, h']))
    split at h
    · next hcond =>
      simp only [Bool.and_eq_true, bne_iff_ne, ne_eq] at hcond
      have hcr : a.containsRegion tps r = true := by
        have hcr_c := hcond.2
        rw [substGTySym_containsRegion_iff hval himp himp_none himp_uniq hsh
          (fun ρ hρ => (hexp ρ (Or.inr hρ)).1) c] at hcr_c
        rcases hcr_c with ⟨r', hr', hcr'⟩
        have hr'_in := hregs r' (by simp [GTy.containsRegion, hr'])
        have hreq := mapRegion_inj_of_scoped hval himp_uniq htp_uniq (hall_sc r' hr'_in) (hall_sc r hr) hcr' hc
        subst hreq; exact hr'
      have hne : ρ₀ ≠ r := fun heq => by
        subst heq
        rw [(hexp ρ₀ (Or.inl rfl)).mapRegion_eq, List.mem_singleton] at hc
        exact hcond.1.1.1 hc.symm
      rw [List.mem_eraseDups, List.mem_cons] at h
      rcases h with rfl | h
      · exact mem_collectOuterOf_head_refMut hne hcr
      · exact mem_collectOuterOf_sub_refMut (hrest_sub ρ' h)
    · exact mem_collectOuterOf_sub_refMut (hrest_sub ρ' h)

theorem collectNestedOuterRegions_eq_collectOuterOf {tps : List TyParamDecl}
    {fnRegs : List LLBC.RegionVar} {θ : TySubst} (hval : ValidTySubst tps fnRegs θ)
    (himp : ∀ tp ∈ tps, tp.noBorrows = false → ∃ r_tp, tp.implicitRegion = some r_tp)
    (himp_none : ∀ tp ∈ tps, tp.noBorrows = true → tp.implicitRegion = none)
    (himp_uniq : ∀ tp ∈ tps, ∀ tp' ∈ tps, tp'.id ≠ tp.id →
      tp.implicitRegion.isSome → tp'.implicitRegion ≠ tp.implicitRegion)
    (htp_uniq : ∀ tp₁ ∈ tps, ∀ tp₂ ∈ tps, tp₁.id = tp₂.id → tp₁.implicitRegion = tp₂.implicitRegion)
    {allRegs : List LLBC.RegionVar} (hall_sc : ∀ r ∈ allRegs, ScopedReg tps θ r)
    {r c : LLBC.RegionVar} (hr : r ∈ allRegs) (hc : c ∈ mapRegion tps θ r) :
    ∀ {τ : GTy},
      τ.nestedMutShapeOkGen tps = true →
      flatInnerMutGen tps τ = true →
      (∀ ρ ∈ τ.allExplicitRegions, ExplicitRegScoped tps θ ρ) →
      (∀ r', τ.containsRegion tps r' = true → r' ∈ allRegs) →
      (substGTySym θ τ).collectNestedOuterRegions c = τ.collectOuterOf r tps
  | .bool, _, _, _, _ | .int, _, _, _, _ | .unit, _, _, _, _ | .rawPtr _, _, _, _, _ => rfl
  | .adt s, _, _, _, _ => rfl
  | .tvar α, hsh, _, _, _ => by
    simp only [GTy.nestedMutShapeOkGen, Option.isSome_iff_exists] at hsh
    rcases hsh with ⟨tp, hfind⟩
    have htp := List.mem_of_find?_eq_some hfind
    have heq : tp.id = α := beq_iff_eq.mp (List.find?_some (p := fun tp : TyParamDecl => tp.id == α) hfind)
    subst heq
    exact llbcFlatMut_imp_collectNestedOuterRegions_nil c (substGTySym θ (.tvar tp.id)) (hval tp htp).2.1
  | .pair a b, hsh, hfl, hexp, hregs => by
    simp only [GTy.nestedMutShapeOkGen, Bool.and_eq_true] at hsh
    simp only [flatInnerMutGen, Bool.and_eq_true] at hfl
    simp only [GTy.allExplicitRegions, List.mem_append] at hexp
    simp only [substGTySym_pair, LLBCSharp.Ty.collectNestedOuterRegions, GTy.collectOuterOf]
    rw [collectNestedOuterRegions_eq_collectOuterOf hval himp himp_none himp_uniq htp_uniq hall_sc hr hc
        (τ := a) hsh.1 hfl.1 (fun ρ hρ => hexp ρ (Or.inl hρ)) (fun r' h' => hregs r' (by simp [GTy.containsRegion, h'])),
      collectNestedOuterRegions_eq_collectOuterOf hval himp himp_none himp_uniq htp_uniq hall_sc hr hc
        (τ := b) hsh.2 hfl.2 (fun ρ hρ => hexp ρ (Or.inr hρ)) (fun r' h' => hregs r' (by simp [GTy.containsRegion, h']))]
  | .sum a b, hsh, hfl, hexp, hregs => by
    simp only [GTy.nestedMutShapeOkGen, Bool.and_eq_true] at hsh
    simp only [flatInnerMutGen, Bool.and_eq_true] at hfl
    simp only [GTy.allExplicitRegions, List.mem_append] at hexp
    simp only [substGTySym_sum, LLBCSharp.Ty.collectNestedOuterRegions, GTy.collectOuterOf]
    rw [collectNestedOuterRegions_eq_collectOuterOf hval himp himp_none himp_uniq htp_uniq hall_sc hr hc
        (τ := a) hsh.1 hfl.1 (fun ρ hρ => hexp ρ (Or.inl hρ)) (fun r' h' => hregs r' (by simp [GTy.containsRegion, h'])),
      collectNestedOuterRegions_eq_collectOuterOf hval himp himp_none himp_uniq htp_uniq hall_sc hr hc
        (τ := b) hsh.2 hfl.2 (fun ρ hρ => hexp ρ (Or.inr hρ)) (fun r' h' => hregs r' (by simp [GTy.containsRegion, h']))]
  | .ref ρ₀ a, hsh, hfl, hexp, hregs => by
    simp only [GTy.nestedMutShapeOkGen] at hsh
    simp only [flatInnerMutGen] at hfl
    simp only [GTy.allExplicitRegions, List.mem_cons] at hexp
    exact collectNestedOuterRegions_eq_collectOuterOf hval himp himp_none himp_uniq htp_uniq hall_sc hr hc
      (τ := a) (flatMutGen_imp_nestedMutShapeOkGen hsh) hfl (fun ρ hρ => hexp ρ (Or.inr hρ))
      (fun r' h' => hregs r' (by simp [GTy.containsRegion, h']))
  | .unsafeCell a, hsh, hfl, hexp, hregs => by
    simp only [GTy.nestedMutShapeOkGen, Bool.not_eq_true'] at hsh
    simp only [flatInnerMutGen] at hfl
    simp only [GTy.allExplicitRegions] at hexp
    exact collectNestedOuterRegions_eq_collectOuterOf hval himp himp_none himp_uniq htp_uniq hall_sc hr hc
      (τ := a) (hasBorrowsOf_false_imp_nestedMutShapeOkGen hsh) hfl hexp
      (fun r' h' => hregs r' (by simp [GTy.containsRegion, h']))
  | .refMut ρ₀ a, hsh, hfl, hexp, hregs => by
    simp only [GTy.nestedMutShapeOkGen] at hsh
    simp only [flatInnerMutGen, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at hfl
    simp only [GTy.allExplicitRegions, List.mem_cons] at hexp
    have ih := collectNestedOuterRegions_eq_collectOuterOf hval himp himp_none himp_uniq htp_uniq hall_sc hr hc
      hsh hfl.2 (fun ρ hρ => hexp ρ (Or.inr hρ)) (fun r' h' => hregs r' (by simp [GTy.containsRegion, h']))
    simp only [substGTySym_refMut, LLBCSharp.Ty.collectNestedOuterRegions, GTy.collectOuterOf, ih]
    have hcr_iff : (substGTySym θ a).containsRegion c = a.containsRegion tps r := by
      by_cases ha : a.containsRegion tps r = true
      · rw [ha]
        exact (substGTySym_containsRegion_iff hval himp himp_none himp_uniq hsh
          (fun ρ hρ => (hexp ρ (Or.inr hρ)).1) c).mpr ⟨r, ha, hc⟩
      · have haf : a.containsRegion tps r = false := Bool.eq_false_iff.mpr ha
        rw [haf]
        apply Bool.eq_false_iff.mpr; intro hc'
        rw [substGTySym_containsRegion_iff hval himp himp_none himp_uniq hsh
          (fun ρ hρ => (hexp ρ (Or.inr hρ)).1) c] at hc'
        rcases hc' with ⟨r', hr', hcr'⟩
        have hr'_in := hregs r' (by simp [GTy.containsRegion, hr'])
        have hreq := mapRegion_inj_of_scoped hval himp_uniq htp_uniq (hall_sc r' hr'_in) (hall_sc r hr) hcr' hc
        subst hreq; exact ha hr'
    have hne_iff : (ρ₀ != c) = (ρ₀ != r) := by
      have hρ₀ := hexp ρ₀ (Or.inl rfl)
      by_cases hrr : ρ₀ = r
      · subst hrr; rw [hρ₀.mapRegion_eq, List.mem_singleton] at hc; subst hc; simp
      · have hne_c : ρ₀ ≠ c := fun h' => hrr (mapRegion_inj_of_scoped hval himp_uniq htp_uniq
          (Or.inl hρ₀) (hall_sc r hr) (by rw [hρ₀.mapRegion_eq]; exact List.mem_singleton.mpr rfl) (h' ▸ hc))
        have hne_c : ρ₀ ≠ c := fun h' => hrr (mapRegion_inj_of_scoped hval himp_uniq htp_uniq
          (Or.inl hρ₀) (hall_sc r hr) (by rw [hρ₀.mapRegion_eq]; exact List.mem_singleton.mpr rfl) (h' ▸ hc))
        have h1 : (ρ₀ != c) = true := by simp [hne_c]
        have h2 : (ρ₀ != r) = true := by simp [hrr]
        rw [h1, h2]
    rw [hcr_iff, hne_iff]
    cases hcr : a.containsRegion tps r
    · simp
    · have ha_bor : a.hasBorrowsOf tps = true := containsRegion_imp_hasBorrowsOf himp_none a hcr
      have ha_flat : a.flatMutGen tps = true := by
        rcases hfl.1 with hnb | hf
        · rw [ha_bor] at hnb; cases hnb
        · exact hf
      have hc_bor : (substGTySym θ a).hasBorrows = true := by
        cases hb : (substGTySym θ a).hasBorrows
        · rw [← hcr_iff, containsRegion_llbc_iff_mem_allRegions, symTy_allRegions_eq_nil_of_hasBorrows_false _ hb] at hcr
          cases hcr
        · rfl
      have hc_flat : (substGTySym θ a).flatMut = true := substGTySym_flatMut_of_flatMutGen hval ha_flat
      simp [hc_bor, hc_flat]

private theorem llbcHasBorrows_false_imp_hasNestedMut_false :
    ∀ {τ : LLBCSharp.Ty}, τ.hasBorrows = false → τ.hasNestedMut = false
  | .bool, _ | .int, _ | .unit, _ | .rawPtr _, _ | .adt _, _ => rfl
  | .pair a b, h | .sum a b, h => by
    simp only [LLBCSharp.Ty.hasBorrows, Bool.or_eq_false_iff] at h
    simp [LLBCSharp.Ty.hasNestedMut, llbcHasBorrows_false_imp_hasNestedMut_false h.1,
      llbcHasBorrows_false_imp_hasNestedMut_false h.2]
  | .ref _ _, h | .refMut _ _, h => by simp [LLBCSharp.Ty.hasBorrows] at h
  | .unsafeCell a, h => by
    simp only [LLBCSharp.Ty.hasBorrows] at h
    simpa [LLBCSharp.Ty.hasNestedMut] using llbcHasBorrows_false_imp_hasNestedMut_false h

private theorem llbcTyList_hasBorrows_false_imp_hasMutBorrows_false (R : List LLBC.RegionVar) :
    ∀ (l : LLBC.TyList), l.hasBorrows = false → l.hasMutBorrowsIn R = false
  | .nil => fun _ => rfl
  | .cons τ τs => fun h => by
    simp only [LLBC.TyList.hasBorrows, Bool.or_eq_false_iff] at h
    simp only [LLBC.TyList.hasMutBorrowsIn, Bool.or_eq_false_iff]
    exact ⟨llbcHasBorrows_false_imp_hasMutBorrowsIn_false R τ h.1,
      llbcTyList_hasBorrows_false_imp_hasMutBorrows_false R τs h.2⟩
where
  llbcHasBorrows_false_imp_hasMutBorrowsIn_false (R : List LLBC.RegionVar) :
      ∀ (τ : LLBC.Ty), τ.hasBorrows = false → τ.hasMutBorrowsIn R = false
    | .bool => fun _ => rfl
    | .int => fun _ => rfl
    | .unit => fun _ => rfl
    | .rawPtr _ => fun _ => rfl
    | .pair a b => fun h => by
      simp only [LLBC.Ty.hasBorrows, Bool.or_eq_false_iff] at h
      simp [LLBC.Ty.hasMutBorrowsIn, llbcHasBorrows_false_imp_hasMutBorrowsIn_false R a h.1,
        llbcHasBorrows_false_imp_hasMutBorrowsIn_false R b h.2]
    | .sum a b => fun h => by
      simp only [LLBC.Ty.hasBorrows, Bool.or_eq_false_iff] at h
      simp [LLBC.Ty.hasMutBorrowsIn, llbcHasBorrows_false_imp_hasMutBorrowsIn_false R a h.1,
        llbcHasBorrows_false_imp_hasMutBorrowsIn_false R b h.2]
    | .ref _ _ => fun h => by simp [LLBC.Ty.hasBorrows] at h
    | .refMut _ _ => fun h => by simp [LLBC.Ty.hasBorrows] at h
    | .unsafeCell a => fun h => by
      simp only [LLBC.Ty.hasBorrows] at h
      simpa [LLBC.Ty.hasMutBorrowsIn] using llbcHasBorrows_false_imp_hasMutBorrowsIn_false R a h
    | .adt (.mk nm args sz md f rs bms) => fun h => by
      simp only [LLBC.Ty.hasBorrows, LLBC.AdtSpec.hasBorrows_eq, Bool.or_eq_false_iff,
        Bool.not_eq_false', List.isEmpty_iff] at h
      dsimp only [LLBC.Ty.hasMutBorrowsIn]
      rw [LLBC.AdtSpec.hasMutBorrowsIn_eq, h.1, List.zip_nil_left, List.any_nil, Bool.false_or]
      exact llbcTyList_hasBorrows_false_imp_hasMutBorrows_false R args h.2

private theorem llbcHasBorrows_false_imp_hasMutBorrows_false :
    ∀ {τ : LLBCSharp.Ty}, τ.hasBorrows = false → τ.hasMutBorrows = false
  | .bool, _ | .int, _ | .unit, _ | .rawPtr _, _ => rfl
  | .pair a b, h | .sum a b, h => by
    simp only [LLBCSharp.Ty.hasBorrows, Bool.or_eq_false_iff] at h
    simp [LLBCSharp.Ty.hasMutBorrows, llbcHasBorrows_false_imp_hasMutBorrows_false h.1,
      llbcHasBorrows_false_imp_hasMutBorrows_false h.2]
  | .ref _ _, h | .refMut _ _, h => by simp [LLBCSharp.Ty.hasBorrows] at h
  | .unsafeCell a, h => by
    simp only [LLBCSharp.Ty.hasBorrows] at h
    simpa [LLBCSharp.Ty.hasMutBorrows] using llbcHasBorrows_false_imp_hasMutBorrows_false h
  | .adt s, h => by
    simp only [LLBCSharp.Ty.hasBorrows, LLBC.AdtSpec.hasBorrows_eq, Bool.or_eq_false_iff,
      Bool.not_eq_false', List.isEmpty_iff] at h
    dsimp only [LLBCSharp.Ty.hasMutBorrows]
    rw [LLBC.AdtSpec.hasMutBorrowsIn_eq, h.1, List.zip_nil_left, List.any_nil, Bool.false_or]
    exact llbcTyList_hasBorrows_false_imp_hasMutBorrows_false s.allRegions s.typeArgs h.2

private theorem llbcFlatMut_imp_hasNestedMut_false :
    ∀ (τ : LLBCSharp.Ty), τ.flatMut = true → τ.hasNestedMut = false
  | .bool => fun _ => rfl
  | .int => fun _ => rfl
  | .unit => fun _ => rfl
  | .rawPtr _ => fun _ => rfl
  | .adt _ => fun _ => rfl
  | .pair a b => fun h => by
    simp only [LLBCSharp.Ty.flatMut, Bool.and_eq_true] at h
    simp [LLBCSharp.Ty.hasNestedMut, llbcFlatMut_imp_hasNestedMut_false a h.1,
      llbcFlatMut_imp_hasNestedMut_false b h.2]
  | .sum a b => fun h => by
    simp only [LLBCSharp.Ty.flatMut, Bool.and_eq_true] at h
    simp [LLBCSharp.Ty.hasNestedMut, llbcFlatMut_imp_hasNestedMut_false a h.1,
      llbcFlatMut_imp_hasNestedMut_false b h.2]
  | .ref _ a => fun h => by
    simpa [LLBCSharp.Ty.hasNestedMut] using llbcFlatMut_imp_hasNestedMut_false a h
  | .refMut _ a => fun h => by
    simp only [LLBCSharp.Ty.flatMut, Bool.not_eq_true'] at h
    simp [LLBCSharp.Ty.hasNestedMut, h, llbcHasBorrows_false_imp_hasNestedMut_false h]
  | .unsafeCell a => fun h => by
    simp only [LLBCSharp.Ty.flatMut, Bool.not_eq_true'] at h
    simpa [LLBCSharp.Ty.hasNestedMut] using llbcHasBorrows_false_imp_hasNestedMut_false h

private theorem hasNestedMutGen_false_imp_hasNestedMut_false {tps : List TyParamDecl}
    {fnRegs : List LLBC.RegionVar} {θ : TySubst} (hval : ValidTySubst tps fnRegs θ) :
    ∀ {τ : GTy},
      τ.nestedMutShapeOkGen tps = true →
      flatInnerMutGen tps τ = true →
      τ.hasNestedMutGen tps = false →
      (substGTySym θ τ).hasNestedMut = false
  | .bool, _, _, _ | .int, _, _, _ | .unit, _, _, _ | .rawPtr _, _, _, _ => rfl
  | .adt s, _, _, _ => rfl
  | .tvar α, hsh, _, _ => by
    simp only [GTy.nestedMutShapeOkGen, Option.isSome_iff_exists] at hsh
    rcases hsh with ⟨tp, hfind⟩
    have htp := List.mem_of_find?_eq_some hfind
    have heq : tp.id = α := beq_iff_eq.mp (List.find?_some (p := fun tp : TyParamDecl => tp.id == α) hfind)
    subst heq
    have hf : (substGTySym θ (.tvar tp.id)).flatMut = true := (hval tp htp).2.1
    generalize substGTySym θ (.tvar tp.id) = τ_c at hf ⊢
    clear hfind htp
    induction τ_c with
    | bool | int | unit | rawPtr _ | adt _ => rfl
    | pair a b iha ihb =>
      simp only [LLBCSharp.Ty.flatMut, Bool.and_eq_true] at hf
      simp [LLBCSharp.Ty.hasNestedMut, iha hf.1, ihb hf.2]
    | sum a b iha ihb =>
      simp only [LLBCSharp.Ty.flatMut, Bool.and_eq_true] at hf
      simp [LLBCSharp.Ty.hasNestedMut, iha hf.1, ihb hf.2]
    | ref _ a iha => simpa [LLBCSharp.Ty.hasNestedMut] using iha hf
    | refMut _ a =>
      simp only [LLBCSharp.Ty.flatMut, Bool.not_eq_true'] at hf
      simp [LLBCSharp.Ty.hasNestedMut, hf, llbcHasBorrows_false_imp_hasNestedMut_false hf]
    | unsafeCell a =>
      simp only [LLBCSharp.Ty.flatMut, Bool.not_eq_true'] at hf
      simpa [LLBCSharp.Ty.hasNestedMut] using llbcHasBorrows_false_imp_hasNestedMut_false hf
  | .pair a b, hsh, hfl, hn => by
    simp only [GTy.nestedMutShapeOkGen, Bool.and_eq_true] at hsh
    simp only [flatInnerMutGen, Bool.and_eq_true] at hfl
    simp only [GTy.hasNestedMutGen, Bool.or_eq_false_iff] at hn
    simp [substGTySym_pair, LLBCSharp.Ty.hasNestedMut,
      hasNestedMutGen_false_imp_hasNestedMut_false hval hsh.1 hfl.1 hn.1,
      hasNestedMutGen_false_imp_hasNestedMut_false hval hsh.2 hfl.2 hn.2]
  | .sum a b, hsh, hfl, hn => by
    simp only [GTy.nestedMutShapeOkGen, Bool.and_eq_true] at hsh
    simp only [flatInnerMutGen, Bool.and_eq_true] at hfl
    simp only [GTy.hasNestedMutGen, Bool.or_eq_false_iff] at hn
    simp [substGTySym_sum, LLBCSharp.Ty.hasNestedMut,
      hasNestedMutGen_false_imp_hasNestedMut_false hval hsh.1 hfl.1 hn.1,
      hasNestedMutGen_false_imp_hasNestedMut_false hval hsh.2 hfl.2 hn.2]
  | .ref _ a, hsh, hfl, hn => by
    simp only [GTy.nestedMutShapeOkGen] at hsh
    simp only [flatInnerMutGen] at hfl
    simp only [GTy.hasNestedMutGen] at hn
    simpa [substGTySym_ref, LLBCSharp.Ty.hasNestedMut] using
      hasNestedMutGen_false_imp_hasNestedMut_false hval (flatMutGen_imp_nestedMutShapeOkGen hsh) hfl hn
  | .unsafeCell a, hsh, hfl, hn => by
    simp only [GTy.nestedMutShapeOkGen, Bool.not_eq_true'] at hsh
    simp only [flatInnerMutGen] at hfl
    simp only [GTy.hasNestedMutGen] at hn
    simpa [substGTySym_unsafeCell, LLBCSharp.Ty.hasNestedMut] using
      hasNestedMutGen_false_imp_hasNestedMut_false hval (hasBorrowsOf_false_imp_nestedMutShapeOkGen hsh) hfl hn
  | .refMut _ a, hsh, hfl, hn => by
    simp only [GTy.nestedMutShapeOkGen] at hsh
    simp only [flatInnerMutGen, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at hfl
    simp only [GTy.hasNestedMutGen, Bool.or_eq_false_iff, Bool.and_eq_false_iff] at hn
    have ih := hasNestedMutGen_false_imp_hasNestedMut_false hval hsh hfl.2 hn.2
    simp only [substGTySym_refMut, LLBCSharp.Ty.hasNestedMut, ih, Bool.or_false, Bool.and_eq_false_iff]
    rcases hn.1 with hnb | hnf
    · left; exact substGTySym_hasBorrows_false_of_hasBorrowsOf_false hval hnb
    · rcases hfl.1 with hnb' | hf'
      · left; exact substGTySym_hasBorrows_false_of_hasBorrowsOf_false hval hnb'
      · rw [hf'] at hnf; cases hnf

private theorem hasMutBorrowsInGenList_mono {tps : List TyParamDecl} {R₀ R₁ : List LLBC.RegionVar}
    (hsub : ∀ r ∈ R₀, r ∈ R₁) :
    ∀ (l : GTyList), l.hasMutBorrowsInGen tps R₀ = true → l.hasMutBorrowsInGen tps R₁ = true
  | .nil => fun h => by cases h
  | .cons τ τs => fun h => by
    simp only [GTyList.hasMutBorrowsInGen, Bool.or_eq_true] at h ⊢
    rcases h with h | h
    · exact Or.inl (hasMutBorrowsInGen_mono hsub τ h)
    · exact Or.inr (hasMutBorrowsInGenList_mono hsub τs h)
where
  hasMutBorrowsInGen_mono {tps : List TyParamDecl} {R₀ R₁ : List LLBC.RegionVar}
      (hsub : ∀ r ∈ R₀, r ∈ R₁) :
      ∀ (τ : GTy), τ.hasMutBorrowsInGen tps R₀ = true → τ.hasMutBorrowsInGen tps R₁ = true
    | .bool => fun h => by cases h
    | .int => fun h => by cases h
    | .unit => fun h => by cases h
    | .rawPtr _ => fun h => by cases h
    | .pair a b => fun h => by
      simp only [GTy.hasMutBorrowsInGen, Bool.or_eq_true] at h ⊢
      rcases h with h | h
      · exact Or.inl (hasMutBorrowsInGen_mono hsub a h)
      · exact Or.inr (hasMutBorrowsInGen_mono hsub b h)
    | .sum a b => fun h => by
      simp only [GTy.hasMutBorrowsInGen, Bool.or_eq_true] at h ⊢
      rcases h with h | h
      · exact Or.inl (hasMutBorrowsInGen_mono hsub a h)
      · exact Or.inr (hasMutBorrowsInGen_mono hsub b h)
    | .ref _ a => fun h => hasMutBorrowsInGen_mono hsub a h
    | .unsafeCell a => fun h => hasMutBorrowsInGen_mono hsub a h
    | .refMut ρ a => fun h => by
      simp only [GTy.hasMutBorrowsInGen, Bool.or_eq_true, List.contains_iff_mem] at h ⊢
      rcases h with h | h
      · exact Or.inl (hsub ρ h)
      · exact Or.inr (hasMutBorrowsInGen_mono hsub a h)
    | .adt (.mk _ args _ _ _ _ _ _ rs bms) => fun h => by
      simp only [GTy.hasMutBorrowsInGen, GAdtSpec.hasMutBorrowsInGen, Bool.or_eq_true, List.any_eq_true] at h ⊢
      rcases h with ⟨idx, hlt, hm⟩ | h
      · left; refine ⟨idx, hlt, ?_⟩
        cases hrs : rs[idx]? with
        | none => simp [hrs] at hm
        | some ρ =>
          cases hb : bms[idx]? with
          | none => simp [hrs, hb] at hm
          | some m =>
            cases m with
            | none => simp [hrs, hb] at hm
            | some x =>
              simp only [hrs, hb, List.contains_iff_mem] at hm ⊢
              exact hsub ρ hm
      · exact Or.inr (hasMutBorrowsInGenList_mono hsub args h)
    | .tvar α => fun h => by
      dsimp only [GTy.hasMutBorrowsInGen] at h ⊢
      cases hf : tps.find? (·.id == α) with
      | none => rfl
      | some tp =>
        rw [hf] at h; dsimp only at h
        cases hnb : tp.noBorrows
        · simp only [hnb, Bool.false_eq_true, ↓reduceIte] at h ⊢
          cases himp : tp.implicitRegion with
          | none => rfl
          | some r_tp =>
            rw [himp] at h; dsimp only at h ⊢
            rw [List.contains_iff_mem] at h ⊢
            exact hsub r_tp h
        · rw [hnb] at h; simp at h

private theorem hasMutBorrowsInGen_allRegions_false_imp_llbc_false {tps : List TyParamDecl}
    {fnRegs : List LLBC.RegionVar} {θ : TySubst} (hval : ValidTySubst tps fnRegs θ)
    (himp : ∀ tp ∈ tps, tp.noBorrows = false → ∃ r_tp, tp.implicitRegion = some r_tp) :
    ∀ {τ : GTy},
      τ.nestedMutShapeOkGen tps = true →
      τ.hasMutBorrowsInGen tps (τ.allRegionsGen tps) = false →
      (substGTySym θ τ).hasMutBorrows = false
  | .bool, _, _ | .int, _, _ | .unit, _, _ | .rawPtr _, _, _ => rfl
  | .pair a b, hsh, hnm => by
    simp only [GTy.nestedMutShapeOkGen, Bool.and_eq_true] at hsh
    have hna : a.hasMutBorrowsInGen tps (a.allRegionsGen tps) = false := by
      cases h' : a.hasMutBorrowsInGen tps (a.allRegionsGen tps)
      · rfl
      · have h1 := hasMutBorrowsInGenList_mono.hasMutBorrowsInGen_mono
          (R₁ := (a.pair b).allRegionsGen tps)
          (fun r hr => List.mem_append.mpr (Or.inl hr)) a h'
        have h2 : (a.pair b).hasMutBorrowsInGen tps ((a.pair b).allRegionsGen tps) = true :=
          Bool.or_eq_true_iff.mpr (Or.inl h1)
        rw [h2] at hnm; cases hnm
    have hnb : b.hasMutBorrowsInGen tps (b.allRegionsGen tps) = false := by
      cases h' : b.hasMutBorrowsInGen tps (b.allRegionsGen tps)
      · rfl
      · have h1 := hasMutBorrowsInGenList_mono.hasMutBorrowsInGen_mono
          (R₁ := (a.pair b).allRegionsGen tps)
          (fun r hr => List.mem_append.mpr (Or.inr hr)) b h'
        have h2 : (a.pair b).hasMutBorrowsInGen tps ((a.pair b).allRegionsGen tps) = true :=
          Bool.or_eq_true_iff.mpr (Or.inr h1)
        rw [h2] at hnm; cases hnm
    have ra := hasMutBorrowsInGen_allRegions_false_imp_llbc_false hval himp hsh.1 hna
    have rb := hasMutBorrowsInGen_allRegions_false_imp_llbc_false hval himp hsh.2 hnb
    simp [substGTySym_pair, LLBCSharp.Ty.hasMutBorrows, ra, rb]
  | .sum a b, hsh, hnm => by
    simp only [GTy.nestedMutShapeOkGen, Bool.and_eq_true] at hsh
    have hna : a.hasMutBorrowsInGen tps (a.allRegionsGen tps) = false := by
      cases h' : a.hasMutBorrowsInGen tps (a.allRegionsGen tps)
      · rfl
      · have h1 := hasMutBorrowsInGenList_mono.hasMutBorrowsInGen_mono
          (R₁ := (a.sum b).allRegionsGen tps)
          (fun r hr => List.mem_append.mpr (Or.inl hr)) a h'
        have h2 : (a.sum b).hasMutBorrowsInGen tps ((a.sum b).allRegionsGen tps) = true :=
          Bool.or_eq_true_iff.mpr (Or.inl h1)
        rw [h2] at hnm; cases hnm
    have hnb : b.hasMutBorrowsInGen tps (b.allRegionsGen tps) = false := by
      cases h' : b.hasMutBorrowsInGen tps (b.allRegionsGen tps)
      · rfl
      · have h1 := hasMutBorrowsInGenList_mono.hasMutBorrowsInGen_mono
          (R₁ := (a.sum b).allRegionsGen tps)
          (fun r hr => List.mem_append.mpr (Or.inr hr)) b h'
        have h2 : (a.sum b).hasMutBorrowsInGen tps ((a.sum b).allRegionsGen tps) = true :=
          Bool.or_eq_true_iff.mpr (Or.inr h1)
        rw [h2] at hnm; cases hnm
    have ra := hasMutBorrowsInGen_allRegions_false_imp_llbc_false hval himp hsh.1 hna
    have rb := hasMutBorrowsInGen_allRegions_false_imp_llbc_false hval himp hsh.2 hnb
    simp [substGTySym_sum, LLBCSharp.Ty.hasMutBorrows, ra, rb]
  | .ref ρ a, hsh, hnm => by
    simp only [GTy.nestedMutShapeOkGen] at hsh
    have hna : a.hasMutBorrowsInGen tps (a.allRegionsGen tps) = false := by
      cases h' : a.hasMutBorrowsInGen tps (a.allRegionsGen tps)
      · rfl
      · have h1 := hasMutBorrowsInGenList_mono.hasMutBorrowsInGen_mono
          (fun r hr => List.mem_cons_of_mem ρ hr) a h'
        simp only [GTy.hasMutBorrowsInGen, GTy.allRegionsGen] at hnm
        rw [h1] at hnm; cases hnm
    simpa [substGTySym_ref, LLBCSharp.Ty.hasMutBorrows] using
      hasMutBorrowsInGen_allRegions_false_imp_llbc_false hval himp (flatMutGen_imp_nestedMutShapeOkGen hsh) hna
  | .unsafeCell a, hsh, _ => by
    simp only [GTy.nestedMutShapeOkGen, Bool.not_eq_true'] at hsh
    have hnb := substGTySym_hasBorrows_false_of_hasBorrowsOf_false hval hsh
    simp only [substGTySym_unsafeCell, LLBCSharp.Ty.hasMutBorrows]
    exact llbcHasBorrows_false_imp_hasMutBorrows_false hnb
  | .refMut ρ a, _, hnm => by
    simp [GTy.hasMutBorrowsInGen, GTy.allRegionsGen] at hnm
  | .adt (.mk nm args sz md fr se sy cp rs bms), hsh, hnm => by
    simp only [GTy.nestedMutShapeOkGen, GAdtSpec.typeArgs, Bool.not_eq_true'] at hsh
    have hnb_l := substGTyList_hasBorrows_false_of_hasBorrowsOf_false hval args hsh
    dsimp only [substGTySym, substGTy, LLBCSharp.toSymbolicTy, LLBCSharp.Ty.hasMutBorrows]
    rw [LLBC.AdtSpec.hasMutBorrowsIn_eq]
    have hm_l : (substGAdtSpec θ (.mk nm args sz md fr se sy cp rs bms)).typeArgs.hasMutBorrowsIn
        (substGAdtSpec θ (.mk nm args sz md fr se sy cp rs bms)).allRegions = false :=
      llbcTyList_hasBorrows_false_imp_hasMutBorrows_false _ (substGTyList θ args) hnb_l
    rw [hm_l, Bool.or_false, Bool.eq_false_iff]
    intro hbm; rw [List.any_eq_true] at hbm
    rcases hbm with ⟨⟨ρ, bm⟩, hmem, hcond⟩
    dsimp only [substGAdtSpec] at hmem hcond
    simp only [Bool.and_eq_true, Option.isSome_iff_exists] at hcond
    rcases hcond.2 with ⟨m, rfl⟩
    simp only [GTy.hasMutBorrowsInGen, GAdtSpec.hasMutBorrowsInGen, GTy.allRegionsGen, GAdtSpec.allRegionsGen,
      Bool.or_eq_false_iff] at hnm
    have hex : ∃ idx < rs.length, rs[idx]? = some ρ ∧ bms[idx]? = some (some m) := by
      change (ρ, some m) ∈ rs.zip bms at hmem
      clear hnm hnb_l hm_l hcond
      induction rs generalizing bms with
      | nil => cases hmem
      | cons r' rs' ih =>
        cases bms with
        | nil => simp at hmem
        | cons b' bs' =>
          simp only [List.zip_cons_cons, List.mem_cons, Prod.mk.injEq] at hmem
          rcases hmem with ⟨rfl, rfl⟩ | hm
          · exact ⟨0, by simp, rfl, rfl⟩
          · obtain ⟨i, hi, hr, hb⟩ := ih bs' hm
            exact ⟨i + 1, by simp [hi], hr, hb⟩
    rcases hex with ⟨idx, hlt, hrs, hb⟩
    have hfalse : ((List.range rs.length).any fun idx =>
        match rs[idx]?, bms[idx]? with
        | some ρ, some (some _) => (rs ++ GTyList.allRegionsGen tps args).contains ρ
        | _, _ => false) = false := hnm.1
    have htrue : ((List.range rs.length).any fun idx =>
        match rs[idx]?, bms[idx]? with
        | some ρ, some (some _) => (rs ++ GTyList.allRegionsGen tps args).contains ρ
        | _, _ => false) = true :=
      List.any_eq_true.mpr ⟨idx, List.mem_range.mpr hlt,
        by simp [hrs, hb, List.mem_of_getElem? hrs]⟩
    rw [htrue] at hfalse; cases hfalse
  | .tvar α, hsh, hnm => by
    simp only [GTy.nestedMutShapeOkGen, Option.isSome_iff_exists] at hsh
    rcases hsh with ⟨tp, hfind⟩
    have htp := List.mem_of_find?_eq_some hfind
    have heq : tp.id = α := beq_iff_eq.mp (List.find?_some (p := fun tp : TyParamDecl => tp.id == α) hfind)
    subst heq
    cases hnb : tp.noBorrows with
    | true =>
      have hnb' := (hval tp htp).2.2.2.2.2.2.2.2.2.1 hnb
      exact llbcHasBorrows_false_imp_hasMutBorrows_false hnb'
    | false =>
      obtain ⟨r_tp, himp_r⟩ := himp tp htp hnb
      simp [GTy.hasMutBorrowsInGen, GTy.allRegionsGen, hfind, hnb, himp_r] at hnm

private theorem noNestedMutInSumGen_subst {tps : List TyParamDecl} {fnRegs : List LLBC.RegionVar}
    {θ : TySubst} (hval : ValidTySubst tps fnRegs θ)
    (himp : ∀ tp ∈ tps, tp.noBorrows = false → ∃ r_tp, tp.implicitRegion = some r_tp)
    (htvar_ns : ∀ tp ∈ tps, (LLBCSharp.toSymbolicTy (θ tp.id)).noNestedMutInSum = true) :
    ∀ {τ : GTy},
      τ.nestedMutShapeOkGen tps = true →
      flatInnerMutGen tps τ = true →
      τ.noNestedMutInSumGen tps = true →
      (substGTySym θ τ).noNestedMutInSum = true
  | .bool, _, _, _ | .int, _, _, _ | .unit, _, _, _ | .rawPtr _, _, _, _ => rfl
  | .adt _, _, _, _ => rfl
  | .tvar α, hsh, _, _ => by
    simp only [GTy.nestedMutShapeOkGen, Option.isSome_iff_exists] at hsh
    rcases hsh with ⟨tp, hfind⟩
    have htp := List.mem_of_find?_eq_some hfind
    have heq : tp.id = α := beq_iff_eq.mp (List.find?_some (p := fun tp : TyParamDecl => tp.id == α) hfind)
    subst heq
    exact htvar_ns tp htp
  | .pair a b, hsh, hfl, hnm => by
    simp only [GTy.nestedMutShapeOkGen, Bool.and_eq_true] at hsh
    simp only [flatInnerMutGen, Bool.and_eq_true] at hfl
    simp only [GTy.noNestedMutInSumGen, Bool.and_eq_true] at hnm
    simp [substGTySym_pair, LLBCSharp.Ty.noNestedMutInSum,
      noNestedMutInSumGen_subst hval himp htvar_ns hsh.1 hfl.1 hnm.1,
      noNestedMutInSumGen_subst hval himp htvar_ns hsh.2 hfl.2 hnm.2]
  | .sum a b, hsh, hfl, hnm => by
    simp only [GTy.nestedMutShapeOkGen, Bool.and_eq_true] at hsh
    simp only [flatInnerMutGen, Bool.and_eq_true] at hfl
    simp only [GTy.noNestedMutInSumGen, Bool.and_eq_true, Bool.not_eq_true'] at hnm
    simp only [substGTySym_sum, LLBCSharp.Ty.noNestedMutInSum, Bool.and_eq_true, Bool.not_eq_true']
    exact ⟨⟨⟨hasNestedMutGen_false_imp_hasNestedMut_false hval hsh.1 hfl.1 hnm.1.1.1,
        hasNestedMutGen_false_imp_hasNestedMut_false hval hsh.2 hfl.2 hnm.1.1.2⟩,
      hasMutBorrowsInGen_allRegions_false_imp_llbc_false hval himp hsh.1 hnm.1.2⟩,
      hasMutBorrowsInGen_allRegions_false_imp_llbc_false hval himp hsh.2 hnm.2⟩
  | .ref _ a, hsh, hfl, hnm => by
    simp only [GTy.nestedMutShapeOkGen] at hsh
    simp only [flatInnerMutGen] at hfl
    simp only [GTy.noNestedMutInSumGen, Bool.not_eq_true'] at hnm
    simp only [substGTySym_ref, LLBCSharp.Ty.noNestedMutInSum, Bool.not_eq_true']
    exact hasNestedMutGen_false_imp_hasNestedMut_false hval (flatMutGen_imp_nestedMutShapeOkGen hsh) hfl hnm
  | .unsafeCell a, hsh, hfl, hnm => by
    simp only [GTy.nestedMutShapeOkGen, Bool.not_eq_true'] at hsh
    simp only [flatInnerMutGen] at hfl
    simp only [GTy.noNestedMutInSumGen, Bool.not_eq_true'] at hnm
    simp only [substGTySym_unsafeCell, LLBCSharp.Ty.noNestedMutInSum, Bool.not_eq_true']
    exact hasNestedMutGen_false_imp_hasNestedMut_false hval (hasBorrowsOf_false_imp_nestedMutShapeOkGen hsh) hfl hnm
  | .refMut _ a, hsh, hfl, hnm => by
    simp only [GTy.nestedMutShapeOkGen] at hsh
    simp only [flatInnerMutGen, Bool.and_eq_true] at hfl
    simp only [GTy.noNestedMutInSumGen, Bool.and_eq_true, Bool.not_eq_true'] at hnm
    simp only [substGTySym_refMut, LLBCSharp.Ty.noNestedMutInSum, Bool.and_eq_true, Bool.not_eq_true']
    exact ⟨hasNestedMutGen_false_imp_hasNestedMut_false hval hsh hfl.2 hnm.1,
      noNestedMutInSumGen_subst hval himp htvar_ns hsh hfl.2 hnm.2⟩

private theorem llbcHasMutBorrows_false_giveBackList_none (c : LLBC.RegionVar) (R : List LLBC.RegionVar) :
    ∀ (l : LLBC.TyList), l.hasMutBorrowsIn R = false → c ∈ R → LLBCSharp.giveBackDataTyList? [c] l = none
  | .nil => fun _ _ => rfl
  | .cons τ τs => fun h hc => by
    simp only [LLBC.TyList.hasMutBorrowsIn, Bool.or_eq_false_iff] at h
    simp [LLBCSharp.giveBackDataTyList?,
      llbcHasMutBorrows_false_giveBackLLBC_none c R τ h.1 hc,
      llbcHasMutBorrows_false_giveBackList_none c R τs h.2 hc, LLBCSharp.combinePairBackTy]
where
  llbcHasMutBorrows_false_giveBackLLBC_none (c : LLBC.RegionVar) (R : List LLBC.RegionVar) :
      ∀ (τ : LLBC.Ty), τ.hasMutBorrowsIn R = false → c ∈ R → LLBCSharp.giveBackDataTyLLBC? [c] τ = none
    | .bool => fun _ _ => rfl
    | .int => fun _ _ => rfl
    | .unit => fun _ _ => rfl
    | .rawPtr _ => fun _ _ => rfl
    | .unsafeCell _ => fun _ _ => rfl
    | .ref _ _ => fun _ _ => rfl
    | .refMut ρ τ_in => fun h hc => by
      simp only [LLBC.Ty.hasMutBorrowsIn, Bool.or_eq_false_iff] at h
      have hne : ρ ≠ c := fun heq => by
        have hc' : R.contains ρ = true := List.contains_iff_mem.mpr (heq ▸ hc)
        rw [h.1] at hc'; cases hc'
      have hcf : ([c].contains ρ) = false := by cases h' : ([c].contains ρ) <;> simp_all
      dsimp only [LLBCSharp.giveBackDataTyLLBC?]
      rw [hcf]
      exact llbcHasMutBorrows_false_giveBackLLBC_none c R τ_in h.2 hc
    | .pair a b => fun h hc => by
      simp only [LLBC.Ty.hasMutBorrowsIn, Bool.or_eq_false_iff] at h
      simp [LLBCSharp.giveBackDataTyLLBC?,
        llbcHasMutBorrows_false_giveBackLLBC_none c R a h.1 hc,
        llbcHasMutBorrows_false_giveBackLLBC_none c R b h.2 hc, LLBCSharp.combinePairBackTy]
    | .sum a b => fun h hc => by
      simp only [LLBC.Ty.hasMutBorrowsIn, Bool.or_eq_false_iff] at h
      simp [LLBCSharp.giveBackDataTyLLBC?,
        llbcHasMutBorrows_false_giveBackLLBC_none c R a h.1 hc,
        llbcHasMutBorrows_false_giveBackLLBC_none c R b h.2 hc]
    | .adt (.mk nm args sz md f rs bms) => fun h hc => by
      dsimp only [LLBC.Ty.hasMutBorrowsIn] at h
      rw [LLBC.AdtSpec.hasMutBorrowsIn_eq, Bool.or_eq_false_iff] at h
      dsimp only [LLBCSharp.giveBackDataTyLLBC?, LLBCSharp.combineAdtBackTys]
      rw [llbcHasMutBorrows_false_giveBackList_none c R args h.2 hc]
      have hfold : ∀ (pairs : List (LLBC.RegionVar × Option LLBC.ModelTy)) (acc : Option LLBCSharp.DataTy),
          acc = none → (∀ p ∈ pairs, p.1 ∈ R → ∀ x, p.2 ≠ some x) →
          pairs.foldl (fun a (ρ, bm) => match bm with
            | some m => if [c].contains ρ then LLBCSharp.combinePairBackTy a (some (LLBCSharp.modelTyToBackDataTy nm m)) else a
            | none => a) acc = none := by
        intro pairs
        induction pairs with
        | nil => intro acc ha _; exact ha
        | cons hd tl ih =>
          intro acc ha hp
          dsimp only [List.foldl_cons]
          apply ih _ _ (fun p hpt => hp p (List.mem_cons_of_mem _ hpt))
          cases hbm : hd.2 with
          | none => exact ha
          | some x =>
            have hne : hd.1 ≠ c := fun heq => hp hd List.mem_cons_self (heq ▸ hc) x hbm
            have hcf : ([c].contains hd.1) = false := by cases h' : ([c].contains hd.1) <;> simp_all
            dsimp only; rw [hcf]; exact ha
      have hreg : ((rs.zip bms).foldl (fun acc (ρ, bm) => match bm with
          | some m => if [c].contains ρ then LLBCSharp.combinePairBackTy acc (some (LLBCSharp.modelTyToBackDataTy nm m)) else acc
          | none => acc) none) = none :=
        hfold (rs.zip bms) none rfl (fun p hp hpR x hbm => by
          have h1 := h.1
          rw [Bool.eq_false_iff] at h1
          apply h1; rw [List.any_eq_true]; refine ⟨p, hp, ?_⟩
          simp [hpR, hbm])
      exact congrArg (fun x => LLBCSharp.combinePairBackTy x none) hreg

private theorem llbcHasMutBorrows_false_giveBack_none (c : LLBC.RegionVar) :
    ∀ (τ : LLBCSharp.Ty), τ.hasMutBorrows = false → LLBCSharp.giveBackDataTy? [c] τ = none
  | .bool => fun _ => rfl
  | .int => fun _ => rfl
  | .unit => fun _ => rfl
  | .rawPtr _ => fun _ => rfl
  | .unsafeCell _ => fun _ => rfl
  | .ref _ _ => fun _ => rfl
  | .refMut _ _ => fun h => by cases h
  | .pair a b => fun h => by
    simp only [LLBCSharp.Ty.hasMutBorrows, Bool.or_eq_false_iff] at h
    simp [LLBCSharp.giveBackDataTy?, llbcHasMutBorrows_false_giveBack_none c a h.1,
      llbcHasMutBorrows_false_giveBack_none c b h.2, LLBCSharp.combinePairBackTy]
  | .sum a b => fun h => by
    simp only [LLBCSharp.Ty.hasMutBorrows, Bool.or_eq_false_iff] at h
    simp [LLBCSharp.giveBackDataTy?, llbcHasMutBorrows_false_giveBack_none c a h.1,
      llbcHasMutBorrows_false_giveBack_none c b h.2]
  | .adt s => fun h => by
    dsimp only [LLBCSharp.Ty.hasMutBorrows] at h
    by_cases hcs : c ∈ s.allRegions
    · exact llbcHasMutBorrows_false_giveBackList_none.llbcHasMutBorrows_false_giveBackLLBC_none c s.allRegions (.adt s) h hcs
    · exact giveBackDataTy_none_of_not_mem_allRegions (.adt s) hcs

private theorem noNestedMutInSum_imp_nestedPairCleanAt (c : LLBC.RegionVar) :
    ∀ {τ : LLBCSharp.Ty}, τ.noNestedMutInSum = true → τ.nestedPairCleanAt c = true
  | .bool, _ | .int, _ | .unit, _ | .rawPtr _, _ | .ref _ _, _
  | .refMut _ _, _ | .unsafeCell _, _ | .adt _, _ => rfl
  | .pair a b, h => by
    simp only [LLBCSharp.Ty.noNestedMutInSum, Bool.and_eq_true] at h
    simp [LLBCSharp.Ty.nestedPairCleanAt,
      noNestedMutInSum_imp_nestedPairCleanAt c h.1,
      noNestedMutInSum_imp_nestedPairCleanAt c h.2]
  | .sum a b, h => by
    simp only [LLBCSharp.Ty.noNestedMutInSum, Bool.and_eq_true, Bool.not_eq_true'] at h
    have g0 := llbcHasMutBorrows_false_giveBack_none c a h.1.2
    have g1 := llbcHasMutBorrows_false_giveBack_none c b h.2
    simp [LLBCSharp.Ty.nestedPairCleanAt, LLBCSharp.giveBackDataTy?, g0, g1]

private theorem nestedPairCleanGen_subst {tps : List TyParamDecl} {fnRegs : List LLBC.RegionVar}
    {θ : TySubst} (hval : ValidTySubst tps fnRegs θ)
    (himp : ∀ tp ∈ tps, tp.noBorrows = false → ∃ r_tp, tp.implicitRegion = some r_tp)
    (himp_uniq : ∀ tp ∈ tps, ∀ tp' ∈ tps, tp'.id ≠ tp.id →
      tp.implicitRegion.isSome → tp'.implicitRegion ≠ tp.implicitRegion)
    (htp_uniq : ∀ tp₁ ∈ tps, ∀ tp₂ ∈ tps, tp₁.id = tp₂.id → tp₁.implicitRegion = tp₂.implicitRegion)
    (htvar_ns : ∀ tp ∈ tps, (LLBCSharp.toSymbolicTy (θ tp.id)).noNestedMutInSum = true)
    {sigRegs : List LLBC.RegionVar} (hreg_disj : ∀ r ∈ sigRegs, ExplicitRegScoped tps θ r)
    {r c : LLBC.RegionVar} (hr : r ∈ sigRegs ++ implicitRegsGen tps) (hc : c ∈ mapRegion tps θ r) :
    ∀ {τ : GTy},
      τ.nestedMutShapeOkGen tps = true →
      (∀ ρ ∈ τ.allExplicitRegions, ExplicitRegScoped tps θ ρ) →
      τ.nestedPairCleanGen tps r = true →
      (substGTySym θ τ).nestedPairCleanAt c = true
  | .bool, _, _, _ | .int, _, _, _ | .unit, _, _, _ | .rawPtr _, _, _, _
  | .ref _ _, _, _, _ | .refMut _ _, _, _, _ | .unsafeCell _, _, _, _ | .adt _, _, _, _ => rfl
  | .tvar α, hsh, _, _ => by
    simp only [GTy.nestedMutShapeOkGen, Option.isSome_iff_exists] at hsh
    rcases hsh with ⟨tp, hfind⟩
    have htp := List.mem_of_find?_eq_some hfind
    have heq : tp.id = α := beq_iff_eq.mp (List.find?_some (p := fun tp : TyParamDecl => tp.id == α) hfind)
    subst heq
    exact noNestedMutInSum_imp_nestedPairCleanAt c (htvar_ns tp htp)
  | .pair a b, hsh, hexp, hcl => by
    simp only [GTy.nestedMutShapeOkGen, Bool.and_eq_true] at hsh
    simp only [GTy.allExplicitRegions, List.mem_append] at hexp
    simp only [GTy.nestedPairCleanGen, Bool.and_eq_true] at hcl
    simp [substGTySym_pair, LLBCSharp.Ty.nestedPairCleanAt,
      nestedPairCleanGen_subst hval himp himp_uniq htp_uniq htvar_ns hreg_disj hr hc hsh.1 (fun ρ hρ => hexp ρ (Or.inl hρ)) hcl.1,
      nestedPairCleanGen_subst hval himp himp_uniq htp_uniq htvar_ns hreg_disj hr hc hsh.2 (fun ρ hρ => hexp ρ (Or.inr hρ)) hcl.2]
  | .sum a b, _, hexp, hcl => by
    simp only [GTy.nestedPairCleanGen, Option.isNone_iff_eq_none] at hcl
    dsimp only [substGTySym_sum, LLBCSharp.Ty.nestedPairCleanAt]
    cases hg : LLBCSharp.giveBackDataTy? [c] (.sum (substGTySym θ a) (substGTySym θ b)) with
    | none => rfl
    | some _ =>
      have hne := giveBackDataTy_isSome_imp_gen hval himp himp_uniq htp_uniq hreg_disj hr hc (.sum a b)
        (by rw [substGTySym_sum, hg]; rfl) hexp
      rw [hcl] at hne; cases hne

private theorem nestedParamInnerCleanGen_subst {tps : List TyParamDecl} {fnRegs : List LLBC.RegionVar}
    {θ : TySubst} (hval : ValidTySubst tps fnRegs θ)
    (himp : ∀ tp ∈ tps, tp.noBorrows = false → ∃ r_tp, tp.implicitRegion = some r_tp)
    (himp_none : ∀ tp ∈ tps, tp.noBorrows = true → tp.implicitRegion = none)
    (himp_uniq : ∀ tp ∈ tps, ∀ tp' ∈ tps, tp'.id ≠ tp.id →
      tp.implicitRegion.isSome → tp'.implicitRegion ≠ tp.implicitRegion)
    (htp_uniq : ∀ tp₁ ∈ tps, ∀ tp₂ ∈ tps, tp₁.id = tp₂.id → tp₁.implicitRegion = tp₂.implicitRegion)
    (htvar_ns : ∀ tp ∈ tps, (LLBCSharp.toSymbolicTy (θ tp.id)).noNestedMutInSum = true)
    {sigRegs : List LLBC.RegionVar} (hreg_disj : ∀ r ∈ sigRegs, ExplicitRegScoped tps θ r)
    {r c : LLBC.RegionVar} (hr : r ∈ sigRegs ++ implicitRegsGen tps) (hc : c ∈ mapRegion tps θ r) :
    ∀ {τ : GTy},
      τ.nestedMutShapeOkGen tps = true →
      flatInnerMutGen tps τ = true →
      (∀ ρ ∈ τ.allExplicitRegions, ExplicitRegScoped tps θ ρ) →
      (∀ r', τ.containsRegion tps r' = true → r' ∈ sigRegs ++ implicitRegsGen tps) →
      τ.nestedParamInnerCleanGen tps r = true →
      (substGTySym θ τ).nestedParamInnerClean c = true
  | .bool, _, _, _, _, _ | .int, _, _, _, _, _ | .unit, _, _, _, _, _ | .rawPtr _, _, _, _, _, _
  | .sum _ _, _, _, _, _, _ | .ref _ _, _, _, _, _, _ | .unsafeCell _, _, _, _, _, _ | .adt _, _, _, _, _, _ => rfl
  | .tvar α, hsh, _, _, _, _ => by
    simp only [GTy.nestedMutShapeOkGen, Option.isSome_iff_exists] at hsh
    rcases hsh with ⟨tp, hfind⟩
    have htp := List.mem_of_find?_eq_some hfind
    have heq : tp.id = α := beq_iff_eq.mp (List.find?_some (p := fun tp : TyParamDecl => tp.id == α) hfind)
    subst heq
    have hf : (substGTySym θ (.tvar tp.id)).flatMut = true := (hval tp htp).2.1
    generalize substGTySym θ (.tvar tp.id) = τ_c at hf ⊢
    induction τ_c with
    | bool | int | unit | rawPtr _ | sum _ _ | ref _ _ | unsafeCell _ | adt _ => rfl
    | pair a b iha ihb =>
      simp only [LLBCSharp.Ty.flatMut, Bool.and_eq_true] at hf
      simp [LLBCSharp.Ty.nestedParamInnerClean, iha hf.1, ihb hf.2]
    | refMut _ a =>
      simp only [LLBCSharp.Ty.flatMut, Bool.not_eq_true'] at hf
      simp [LLBCSharp.Ty.nestedParamInnerClean, hf]
  | .pair a b, hsh, hfl, hexp, hregs, hcl => by
    simp only [GTy.nestedMutShapeOkGen, Bool.and_eq_true] at hsh
    simp only [flatInnerMutGen, Bool.and_eq_true] at hfl
    simp only [GTy.allExplicitRegions, List.mem_append] at hexp
    simp only [GTy.nestedParamInnerCleanGen, Bool.and_eq_true] at hcl
    simp [substGTySym_pair, LLBCSharp.Ty.nestedParamInnerClean,
      nestedParamInnerCleanGen_subst hval himp himp_none himp_uniq htp_uniq htvar_ns hreg_disj hr hc hsh.1 hfl.1
        (fun ρ hρ => hexp ρ (Or.inl hρ)) (fun r' h' => hregs r' (by simp [GTy.containsRegion, h'])) hcl.1,
      nestedParamInnerCleanGen_subst hval himp himp_none himp_uniq htp_uniq htvar_ns hreg_disj hr hc hsh.2 hfl.2
        (fun ρ hρ => hexp ρ (Or.inr hρ)) (fun r' h' => hregs r' (by simp [GTy.containsRegion, h'])) hcl.2]
  | .refMut ρ' τ_in, hsh, hfl, hexp, hregs, hcl => by
    simp only [GTy.nestedMutShapeOkGen] at hsh
    simp only [flatInnerMutGen, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at hfl
    simp only [GTy.allExplicitRegions, List.mem_cons] at hexp
    dsimp only [substGTySym_refMut, LLBCSharp.Ty.nestedParamInnerClean]
    split
    · next hcond =>
      simp only [Bool.and_eq_true, bne_iff_ne, ne_eq] at hcond
      have hρ' := hexp ρ' (Or.inl rfl)
      have hne_r : ρ' ≠ r := fun heq => by
        subst heq; rw [hρ'.mapRegion_eq, List.mem_singleton] at hc; exact hcond.1.1.1 hc.symm
      have hcr : τ_in.containsRegion tps r = true := by
        have hcr_c := hcond.2
        rw [substGTySym_containsRegion_iff hval himp himp_none himp_uniq hsh
          (fun ρ hρ => (hexp ρ (Or.inr hρ)).1) c] at hcr_c
        rcases hcr_c with ⟨r', hr', hcr'⟩
        have hr'_in := hregs r' (by simp [GTy.containsRegion, hr'])
        have hreq := mapRegion_inj_of_scoped hval himp_uniq htp_uniq
          (scopedReg_of_mem_allRegs hreg_disj hr'_in) (scopedReg_of_mem_allRegs hreg_disj hr) hcr' hc
        subst hreq; exact hr'
      have hbor : τ_in.hasBorrowsOf tps = true := containsRegion_imp_hasBorrowsOf himp_none τ_in hcr
      have hflat : τ_in.flatMutGen tps = true := by
        rcases hfl.1 with hnb | hf
        · rw [hbor] at hnb; cases hnb
        · exact hf
      have hcond_gen : (ρ' != r && τ_in.hasBorrowsOf tps && τ_in.flatMutGen tps && τ_in.containsRegion tps r) = true := by
        simp [hne_r, hbor, hflat, hcr]
      simp only [GTy.nestedParamInnerCleanGen, hcond_gen, ↓reduceIte] at hcl
      exact nestedPairCleanGen_subst hval himp himp_uniq htp_uniq htvar_ns hreg_disj hr hc hsh
        (fun ρ hρ => hexp ρ (Or.inr hρ)) hcl
    · rfl

private theorem llbcMayEmitDirectMutProj_imp_containsRegion (c : LLBC.RegionVar) :
    ∀ {τ : LLBCSharp.Ty}, τ.mayEmitDirectMutProj c = true → τ.containsRegion c = true
  | .bool, h | .int, h | .unit, h | .rawPtr _, h | .ref _ _, h | .refMut _ _, h | .unsafeCell _, h => by cases h
  | .pair a b, h => by
    simp only [LLBCSharp.Ty.mayEmitDirectMutProj, Bool.or_eq_true] at h
    simp only [LLBCSharp.Ty.containsRegion, Bool.or_eq_true]
    rcases h with h | h
    · exact Or.inl (llbcMayEmitDirectMutProj_imp_containsRegion c h)
    · exact Or.inr (llbcMayEmitDirectMutProj_imp_containsRegion c h)
  | .sum a b, h => giveBackDataTy_isSome_imp_containsRegion _ h
  | .adt s, h => by
    simp only [LLBCSharp.Ty.mayEmitDirectMutProj, Bool.and_eq_true] at h
    exact giveBackDataTy_isSome_imp_containsRegion (.adt s) h.2

private theorem mayEmitDirectMutProjGen_imp {tps : List TyParamDecl} {fnRegs : List LLBC.RegionVar}
    {θ : TySubst} (hval : ValidTySubst tps fnRegs θ)
    (himp : ∀ tp ∈ tps, tp.noBorrows = false → ∃ r_tp, tp.implicitRegion = some r_tp)
    (himp_none : ∀ tp ∈ tps, tp.noBorrows = true → tp.implicitRegion = none)
    (himp_uniq : ∀ tp ∈ tps, ∀ tp' ∈ tps, tp'.id ≠ tp.id →
      tp.implicitRegion.isSome → tp'.implicitRegion ≠ tp.implicitRegion)
    (htp_uniq : ∀ tp₁ ∈ tps, ∀ tp₂ ∈ tps, tp₁.id = tp₂.id → tp₁.implicitRegion = tp₂.implicitRegion)
    {sigRegs : List LLBC.RegionVar} (hreg_disj : ∀ r ∈ sigRegs, ExplicitRegScoped tps θ r)
    {r c : LLBC.RegionVar} (hr : r ∈ sigRegs ++ implicitRegsGen tps) (hc : c ∈ mapRegion tps θ r) :
    ∀ {τ : GTy},
      τ.nestedMutShapeOkGen tps = true →
      (∀ ρ ∈ τ.allExplicitRegions, ExplicitRegScoped tps θ ρ) →
      (∀ r', τ.containsRegion tps r' = true → r' ∈ sigRegs ++ implicitRegsGen tps) →
      (substGTySym θ τ).mayEmitDirectMutProj c = true →
      τ.mayEmitDirectMutProjGen tps r = true
  | .bool, _, _, _, h | .int, _, _, _, h | .unit, _, _, _, h | .rawPtr _, _, _, _, h
  | .ref _ _, _, _, _, h | .refMut _ _, _, _, _, h | .unsafeCell _, _, _, _, h => by
    dsimp only [substGTySym, substGTy, LLBCSharp.toSymbolicTy, LLBCSharp.Ty.mayEmitDirectMutProj] at h; cases h
  | .pair a b, hsh, hexp, hregs, h => by
    simp only [GTy.nestedMutShapeOkGen, Bool.and_eq_true] at hsh
    simp only [GTy.allExplicitRegions, List.mem_append] at hexp
    simp only [substGTySym_pair, LLBCSharp.Ty.mayEmitDirectMutProj, Bool.or_eq_true] at h
    simp only [GTy.mayEmitDirectMutProjGen, Bool.or_eq_true]
    rcases h with h | h
    · exact Or.inl (mayEmitDirectMutProjGen_imp hval himp himp_none himp_uniq htp_uniq hreg_disj hr hc hsh.1
        (fun ρ hρ => hexp ρ (Or.inl hρ)) (fun r' h' => hregs r' (by simp [GTy.containsRegion, h'])) h)
    · exact Or.inr (mayEmitDirectMutProjGen_imp hval himp himp_none himp_uniq htp_uniq hreg_disj hr hc hsh.2
        (fun ρ hρ => hexp ρ (Or.inr hρ)) (fun r' h' => hregs r' (by simp [GTy.containsRegion, h'])) h)
  | .sum a b, _, hexp, _, h => by
    dsimp only [substGTySym_sum, LLBCSharp.Ty.mayEmitDirectMutProj] at h
    exact giveBackDataTy_isSome_imp_gen hval himp himp_uniq htp_uniq hreg_disj hr hc (.sum a b) h hexp
  | .adt s, hsh, hexp, _, h => by
    simp only [GTy.nestedMutShapeOkGen, GAdtSpec.typeArgs, Bool.not_eq_true'] at hsh
    dsimp only [substGTySym, substGTy, LLBCSharp.toSymbolicTy, LLBCSharp.Ty.mayEmitDirectMutProj] at h
    rw [Bool.and_eq_true] at h
    dsimp only [GTy.mayEmitDirectMutProjGen]
    have hg := giveBackDataTy_isSome_imp_gen hval himp himp_uniq htp_uniq hreg_disj hr hc (.adt s) h.2 hexp
    have hnb_l := substGTyList_hasBorrows_false_of_hasBorrowsOf_false hval s.typeArgs hsh
    have hb_r : (substGAdtSpec θ s).regionArgs ≠ [] := by
      intro hem
      have hsf := substGAdtSpec_fields θ s
      have hb_f : (substGAdtSpec θ s).hasBorrows = false := by
        rw [LLBC.AdtSpec.hasBorrows_eq, hem, hsf.2, hnb_l]; rfl
      rw [hb_f] at h; cases h.1
    have hsf := substGAdtSpec_fields θ s
    rw [hsf.1] at hb_r
    cases s with | mk nm args sz md fr se sy cp rs bms =>
    simp only [GAdtSpec.regionArgs] at hb_r
    simp [GTy.hasBorrowsOf, GAdtSpec.hasBorrowsOf, hb_r, hg]
  | .tvar α, hsh, _, hregs, h => by
    have hcr_c := llbcMayEmitDirectMutProj_imp_containsRegion c h
    rw [substGTySym_containsRegion_iff hval himp himp_none himp_uniq hsh (fun _ h0 => by cases h0) c] at hcr_c
    rcases hcr_c with ⟨r', hr', hcr'⟩
    have hreq := mapRegion_inj_of_scoped hval himp_uniq htp_uniq
      (scopedReg_of_mem_allRegs hreg_disj (hregs r' hr')) (scopedReg_of_mem_allRegs hreg_disj hr) hcr' hc
    subst hreq
    simp [GTy.mayEmitDirectMutProjGen, containsRegion_imp_hasBorrowsOf himp_none (.tvar α) hr', hr']

private theorem noNestedMutUnderRegionGen_subst {tps : List TyParamDecl} {fnRegs : List LLBC.RegionVar}
    {θ : TySubst} (hval : ValidTySubst tps fnRegs θ)
    (himp_uniq : ∀ tp ∈ tps, ∀ tp' ∈ tps, tp'.id ≠ tp.id →
      tp.implicitRegion.isSome → tp'.implicitRegion ≠ tp.implicitRegion)
    (htp_uniq : ∀ tp₁ ∈ tps, ∀ tp₂ ∈ tps, tp₁.id = tp₂.id → tp₁.implicitRegion = tp₂.implicitRegion)
    {sigRegs : List LLBC.RegionVar} (hreg_disj : ∀ r ∈ sigRegs, ExplicitRegScoped tps θ r)
    {r c : LLBC.RegionVar} (hr : r ∈ sigRegs ++ implicitRegsGen tps) (hc : c ∈ mapRegion tps θ r) :
    ∀ {τ : GTy},
      τ.nestedMutShapeOkGen tps = true →
      (∀ ρ ∈ τ.allExplicitRegions, ExplicitRegScoped tps θ ρ) →
      τ.noNestedMutUnderRegionGen tps r = true →
      (substGTySym θ τ).noNestedMutUnderRegion c = true
  | .bool, _, _, _ | .int, _, _, _ | .unit, _, _, _ | .rawPtr _, _, _, _
  | .sum _ _, _, _, _ | .ref _ _, _, _, _ | .unsafeCell _, _, _, _ | .adt _, _, _, _ => rfl
  | .tvar α, hsh, _, _ => by
    simp only [GTy.nestedMutShapeOkGen, Option.isSome_iff_exists] at hsh
    rcases hsh with ⟨tp, hfind⟩
    have htp := List.mem_of_find?_eq_some hfind
    have heq : tp.id = α := beq_iff_eq.mp (List.find?_some (p := fun tp : TyParamDecl => tp.id == α) hfind)
    subst heq
    have hf : (substGTySym θ (.tvar tp.id)).flatMut = true := (hval tp htp).2.1
    generalize substGTySym θ (.tvar tp.id) = τ_c at hf ⊢
    induction τ_c with
    | bool | int | unit | rawPtr _ | sum _ _ | ref _ _ | unsafeCell _ | adt _ => rfl
    | pair a b iha ihb =>
      simp only [LLBCSharp.Ty.flatMut, Bool.and_eq_true] at hf
      simp [LLBCSharp.Ty.noNestedMutUnderRegion, iha hf.1, ihb hf.2]
    | refMut ρ' a =>
      simp only [LLBCSharp.Ty.flatMut, Bool.not_eq_true'] at hf
      dsimp only [LLBCSharp.Ty.noNestedMutUnderRegion]
      split <;> simp [hf]
  | .pair a b, hsh, hexp, hno => by
    simp only [GTy.nestedMutShapeOkGen, Bool.and_eq_true] at hsh
    simp only [GTy.allExplicitRegions, List.mem_append] at hexp
    simp only [GTy.noNestedMutUnderRegionGen, Bool.and_eq_true] at hno
    simp [substGTySym_pair, LLBCSharp.Ty.noNestedMutUnderRegion,
      noNestedMutUnderRegionGen_subst hval himp_uniq htp_uniq hreg_disj hr hc hsh.1 (fun ρ hρ => hexp ρ (Or.inl hρ)) hno.1,
      noNestedMutUnderRegionGen_subst hval himp_uniq htp_uniq hreg_disj hr hc hsh.2 (fun ρ hρ => hexp ρ (Or.inr hρ)) hno.2]
  | .refMut ρ' τ_in, hsh, hexp, hno => by
    simp only [GTy.nestedMutShapeOkGen] at hsh
    simp only [GTy.allExplicitRegions, List.mem_cons] at hexp
    dsimp only [substGTySym_refMut, LLBCSharp.Ty.noNestedMutUnderRegion]
    cases hceq : (ρ' == c)
    · rfl
    · have hρ' := hexp ρ' (Or.inl rfl)
      have hrc : ρ' = c := beq_iff_eq.mp hceq
      have hrr : r = ρ' := mapRegion_inj_of_scoped hval himp_uniq htp_uniq
        (scopedReg_of_mem_allRegs hreg_disj hr) (Or.inl hρ') (hrc ▸ hc)
        (by rw [hρ'.mapRegion_eq]; exact List.mem_singleton.mpr rfl)
      subst hrr
      simp only [GTy.noNestedMutUnderRegionGen, beq_self_eq_true, ↓reduceIte, hsh, Bool.and_true,
        Bool.not_eq_true'] at hno
      simp [substGTySym_hasBorrows_false_of_hasBorrowsOf_false hval hno]

def isProjOutputShapeGen (tps : List TyParamDecl) : GTy → Bool
  | .pair a b => isProjOutputShapeGen tps a && isProjOutputShapeGen tps b
  | .ref _ τ_in => !τ_in.hasBorrowsOf tps
  | .refMut _ τ_in =>
    if τ_in.hasBorrowsOf tps then
      match τ_in with
      | .tvar _ => true
      | _ => false
    else true
  | _ => true

private theorem hasBorrowsOf_false_imp_isProjOutputShapeGen {tps : List TyParamDecl} :
    ∀ {τ : GTy}, τ.hasBorrowsOf tps = false → isProjOutputShapeGen tps τ = true
  | .bool, _ | .int, _ | .unit, _ | .rawPtr _, _ | .sum _ _, _
  | .unsafeCell _, _ | .adt _, _ | .tvar _, _ => rfl
  | .pair a b, h => by
    simp only [GTy.hasBorrowsOf, Bool.or_eq_false_iff] at h
    simp [isProjOutputShapeGen, hasBorrowsOf_false_imp_isProjOutputShapeGen h.1,
      hasBorrowsOf_false_imp_isProjOutputShapeGen h.2]
  | .ref _ _, h => by cases h
  | .refMut _ _, h => by cases h

theorem projOutputGen_isProjOutputShapeGen {tps : List TyParamDecl} {Ω : GState} :
    ∀ {τ : GTy} {v : GVal} {A : LLBC.RegionVar → List GVal × List GAbsProj}
      {P : LLBC.RegionVar → List GAbsProj} {M : LLBC.RegionVar → List GAbsProj},
      ProjOutputGen tps Ω τ v A P M → isProjOutputShapeGen tps τ = true
  | _, _, _, _, _, .symbolic hnb _ => hasBorrowsOf_false_imp_isProjOutputShapeGen hnb
  | _, _, _, _, _, .pair h₀ h₁ _ => by
    simp [isProjOutputShapeGen, projOutputGen_isProjOutputShapeGen h₀,
      projOutputGen_isProjOutputShapeGen h₁]
  | _, _, _, _, _, .shared hnb _ _ => by simp [isProjOutputShapeGen, hnb]
  | _, _, _, _, _, .mutPlain hnb _ _ => by simp [isProjOutputShapeGen, hnb]
  | _, _, _, _, _, .mutNestedTvar _ _ _ _ _ _ => by simp [isProjOutputShapeGen]
  | _, _, _, _, _, .symProjTvar _ _ _ _ => rfl
  | _, _, _, _, _, .symProjAdt _ _ _ => rfl

private theorem nestedChildEraseOkGen_subst {tps : List TyParamDecl} {fnRegs : List LLBC.RegionVar}
    {θ : TySubst} (hval : ValidTySubst tps fnRegs θ)
    (himp : ∀ tp ∈ tps, tp.noBorrows = false → ∃ r_tp, tp.implicitRegion = some r_tp)
    (himp_none : ∀ tp ∈ tps, tp.noBorrows = true → tp.implicitRegion = none)
    (himp_uniq : ∀ tp ∈ tps, ∀ tp' ∈ tps, tp'.id ≠ tp.id →
      tp.implicitRegion.isSome → tp'.implicitRegion ≠ tp.implicitRegion)
    (htp_uniq : ∀ tp₁ ∈ tps, ∀ tp₂ ∈ tps, tp₁.id = tp₂.id → tp₁.implicitRegion = tp₂.implicitRegion)
    {sigRegs : List LLBC.RegionVar} (hreg_disj : ∀ r ∈ sigRegs, ExplicitRegScoped tps θ r)
    {r c : LLBC.RegionVar} (hr : r ∈ sigRegs ++ implicitRegsGen tps) (hc : c ∈ mapRegion tps θ r) :
    ∀ {τ : GTy},
      τ.nestedMutShapeOkGen tps = true →
      flatInnerMutGen tps τ = true →
      τ.hasSelfNestedMutGen tps = false →
      isProjOutputShapeGen tps τ = true →
      (∀ ρ ∈ τ.allExplicitRegions, ExplicitRegScoped tps θ ρ) →
      (∀ r', τ.containsRegion tps r' = true → r' ∈ sigRegs ++ implicitRegsGen tps) →
      (∀ tp ∈ tps, tp.noBorrows = false → tp.implicitRegion = some r →
        (τ.nestedMutInnerDataTysGen tps r).isEmpty = false →
        LLBCSharp.giveBackDataTy? [c] (substGTySym θ (.tvar tp.id)) =
          some (LLBCSharp.eraseTyData (substGTySym θ (.tvar tp.id)))) →
      (substGTySym θ τ).nestedChildEraseOk c = true
  | .bool, _, _, _, _, _, _, _ | .int, _, _, _, _, _, _, _ | .unit, _, _, _, _, _, _, _
  | .rawPtr _, _, _, _, _, _, _, _ | .sum _ _, _, _, _, _, _, _, _ | .ref _ _, _, _, _, _, _, _, _
  | .unsafeCell _, _, _, _, _, _, _, _ | .adt _, _, _, _, _, _, _, _ => rfl
  | .tvar α, hsh, _, _, _, _, _, _ => by
    simp only [GTy.nestedMutShapeOkGen, Option.isSome_iff_exists] at hsh
    rcases hsh with ⟨tp, hfind⟩
    have htp := List.mem_of_find?_eq_some hfind
    have heq : tp.id = α := beq_iff_eq.mp (List.find?_some (p := fun tp : TyParamDecl => tp.id == α) hfind)
    subst heq
    have hf : (substGTySym θ (.tvar tp.id)).flatMut = true := (hval tp htp).2.1
    generalize substGTySym θ (.tvar tp.id) = τ_c at hf ⊢
    induction τ_c with
    | bool | int | unit | rawPtr _ | sum _ _ | ref _ _ | unsafeCell _ | adt _ => rfl
    | pair a b iha ihb =>
      simp only [LLBCSharp.Ty.flatMut, Bool.and_eq_true] at hf
      simp [LLBCSharp.Ty.nestedChildEraseOk, iha hf.1, ihb hf.2]
    | refMut _ a =>
      simp only [LLBCSharp.Ty.flatMut, Bool.not_eq_true'] at hf
      simp [LLBCSharp.Ty.nestedChildEraseOk, hf]
  | .pair a b, hsh, hfl, hself, hpo, hexp, hregs, htvar_er => by
    simp only [GTy.nestedMutShapeOkGen, Bool.and_eq_true] at hsh
    simp only [flatInnerMutGen, Bool.and_eq_true] at hfl
    simp only [GTy.hasSelfNestedMutGen, Bool.or_eq_false_iff] at hself
    simp only [isProjOutputShapeGen, Bool.and_eq_true] at hpo
    simp only [GTy.allExplicitRegions, List.mem_append] at hexp
    have iha := nestedChildEraseOkGen_subst hval himp himp_none himp_uniq htp_uniq hreg_disj hr hc
      hsh.1 hfl.1 hself.1 hpo.1 (fun ρ hρ => hexp ρ (Or.inl hρ))
      (fun r' h' => hregs r' (by simp [GTy.containsRegion, h']))
      (fun tp htp hnb himp_r hne => htvar_er tp htp hnb himp_r (by
        rw [List.isEmpty_eq_false_iff] at hne ⊢
        simp only [GTy.nestedMutInnerDataTysGen, ne_eq, List.append_eq_nil_iff, not_and]
        exact fun ha_nil => absurd ha_nil hne))
    have ihb := nestedChildEraseOkGen_subst hval himp himp_none himp_uniq htp_uniq hreg_disj hr hc
      hsh.2 hfl.2 hself.2 hpo.2 (fun ρ hρ => hexp ρ (Or.inr hρ))
      (fun r' h' => hregs r' (by simp [GTy.containsRegion, h']))
      (fun tp htp hnb himp_r hne => htvar_er tp htp hnb himp_r (by
        rw [List.isEmpty_eq_false_iff] at hne ⊢
        simp only [GTy.nestedMutInnerDataTysGen, ne_eq, List.append_eq_nil_iff, not_and]
        exact fun _ hb_nil => absurd hb_nil hne))
    simp [substGTySym_pair, LLBCSharp.Ty.nestedChildEraseOk, iha, ihb]
  | .refMut ρ' τ_in, hsh, hfl, hself, hpo, hexp, hregs, htvar_er => by
    simp only [GTy.nestedMutShapeOkGen] at hsh
    simp only [flatInnerMutGen, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at hfl
    simp only [GTy.hasSelfNestedMutGen, Bool.or_eq_false_iff, Bool.and_eq_false_iff] at hself
    simp only [GTy.allExplicitRegions, List.mem_cons] at hexp
    dsimp only [substGTySym_refMut, LLBCSharp.Ty.nestedChildEraseOk]
    split
    · next hcond =>
      simp only [Bool.and_eq_true] at hcond
      have hcr : τ_in.containsRegion tps r = true := by
        have hcr_c := hcond.2
        rw [substGTySym_containsRegion_iff hval himp himp_none himp_uniq hsh
          (fun ρ hρ => (hexp ρ (Or.inr hρ)).1) c] at hcr_c
        rcases hcr_c with ⟨r', hr', hcr'⟩
        have hr'_in := hregs r' (by simp [GTy.containsRegion, hr'])
        have hreq := mapRegion_inj_of_scoped hval himp_uniq htp_uniq
          (scopedReg_of_mem_allRegs hreg_disj hr'_in) (scopedReg_of_mem_allRegs hreg_disj hr) hcr' hc
        subst hreq; exact hr'
      have hbor : τ_in.hasBorrowsOf tps = true := containsRegion_imp_hasBorrowsOf himp_none τ_in hcr
      dsimp only [isProjOutputShapeGen] at hpo
      rw [hbor] at hpo
      cases τ_in with
      | tvar α =>
        simp only [GTy.nestedMutShapeOkGen, Option.isSome_iff_exists] at hsh
        rcases hsh with ⟨tp, hfind⟩
        have htp := List.mem_of_find?_eq_some hfind
        have heq : tp.id = α := beq_iff_eq.mp (List.find?_some (p := fun tp : TyParamDecl => tp.id == α) hfind)
        subst heq
        dsimp only [GTy.containsRegion] at hcr
        rw [hfind] at hcr
        have himp_r : tp.implicitRegion = some r := beq_iff_eq.mp hcr
        have hnb : tp.noBorrows = false := Bool.eq_false_iff.mpr fun ht => by
          rw [himp_none tp htp ht] at himp_r; cases himp_r
        have hne_r : ρ' ≠ r := fun heq => by
          subst heq
          rcases hself.1 with hnb' | hnc'
          · rw [hbor] at hnb'; cases hnb'
          · dsimp only [GTy.containsRegion] at hnc'
            rw [hfind] at hnc'; simp [himp_r] at hnc'
        have hcond_gen : (ρ' != r && (GTy.tvar tp.id).hasBorrowsOf tps &&
            (GTy.tvar tp.id).flatMutGen tps && (GTy.tvar tp.id).containsRegion tps r) = true := by
          have hflat : (GTy.tvar tp.id).flatMutGen tps = true := by
            rcases hfl.1 with hnb' | hf
            · rw [hbor] at hnb'; cases hnb'
            · exact hf
          have hcr' : (GTy.tvar tp.id).containsRegion tps r = true := by
            dsimp only [GTy.containsRegion]; rw [hfind]; simp [himp_r]
          simp [hne_r, hbor, hflat, hcr']
        have hne_list : ((GTy.refMut ρ' (.tvar tp.id)).nestedMutInnerDataTysGen tps r).isEmpty = false := by
          dsimp only [GTy.nestedMutInnerDataTysGen]
          simp only [hcond_gen, ↓reduceIte]
          have hgb : giveBackGTyGen? tps [r] (.tvar tp.id) = some (.tvar tp.id) := by
            simp [giveBackGTyGen?, GTy.hasMutBorrowsInGen, hfind, hnb, himp_r]
          rw [hgb]; rfl
        exact beq_iff_eq.mpr (htvar_er tp htp hnb himp_r hne_list)
      | _ => simp at hpo
    · rfl

private theorem llbc_nestedRetChildPairs_eq_forOuter (ρ_out c : LLBC.RegionVar) :
    ∀ {τ : LLBCSharp.Ty},
      τ.hasSelfNestedMut = false →
      τ.nestedChildEraseOk c = true →
      (∀ ρ' ∈ τ.collectNestedOuterRegions c, ρ' = ρ_out) →
      τ.nestedRetChildPairs c = (τ.nestedMutInnerDataTysForOuter ρ_out c).map (fun dty => (ρ_out, dty))
  | .bool, _, _, _ | .int, _, _, _ | .unit, _, _, _ | .rawPtr _, _, _, _
  | .sum _ _, _, _, _ | .ref _ _, _, _, _ | .unsafeCell _, _, _, _ | .adt _, _, _, _ => rfl
  | .pair a b, hself, hce, hco => by
    simp only [LLBCSharp.Ty.hasSelfNestedMut, Bool.or_eq_false_iff] at hself
    simp only [LLBCSharp.Ty.nestedChildEraseOk, Bool.and_eq_true] at hce
    simp only [LLBCSharp.Ty.collectNestedOuterRegions, List.mem_eraseDups, List.mem_append] at hco
    simp only [LLBCSharp.Ty.nestedRetChildPairs, LLBCSharp.Ty.nestedMutInnerDataTysForOuter, List.map_append]
    rw [llbc_nestedRetChildPairs_eq_forOuter ρ_out c hself.1 hce.1 (fun ρ' h' => hco ρ' (Or.inl h')),
      llbc_nestedRetChildPairs_eq_forOuter ρ_out c hself.2 hce.2 (fun ρ' h' => hco ρ' (Or.inr h'))]
  | .refMut ρ' τ_in, hself, hce, hco => by
    simp only [LLBCSharp.Ty.hasSelfNestedMut, Bool.or_eq_false_iff, Bool.and_eq_false_iff] at hself
    dsimp only [LLBCSharp.Ty.nestedChildEraseOk] at hce
    dsimp only [LLBCSharp.Ty.nestedRetChildPairs, LLBCSharp.Ty.nestedMutInnerDataTysForOuter]
    by_cases hcond : (τ_in.hasBorrows && τ_in.flatMut) && τ_in.containsRegion c = true
    · simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
      have hne_c : ρ' ≠ c := fun heq => by
        subst heq; rcases hself.1 with hnb | hnc
        · rw [hcond.1.1] at hnb; cases hnb
        · rw [hcond.2] at hnc; cases hnc
      have hρ'_mem : ρ' ∈ (LLBCSharp.Ty.refMut ρ' τ_in).collectNestedOuterRegions c := by
        dsimp only [LLBCSharp.Ty.collectNestedOuterRegions]
        have hc' : (ρ' != c && τ_in.hasBorrows && τ_in.flatMut && τ_in.containsRegion c) = true := by
          simp [hne_c, hcond.1.1, hcond.1.2, hcond.2]
        simp only [hc', ↓reduceIte, List.mem_eraseDups]; exact List.mem_cons_self
      have heq_out : ρ' = ρ_out := hco ρ' hρ'_mem
      subst heq_out
      have hce' : LLBCSharp.giveBackDataTy? [c] τ_in = some (LLBCSharp.eraseTyData τ_in) := by
        simpa [hcond.1.1, hcond.1.2, hcond.2] using hce
      simp [hne_c, hcond.1.1, hcond.1.2, hcond.2, hce']
    · have hcf : ((τ_in.hasBorrows && τ_in.flatMut) && τ_in.containsRegion c) = false :=
        Bool.eq_false_iff.mpr hcond
      have hcf2 : (ρ' == ρ_out && ρ' != c && τ_in.hasBorrows && τ_in.flatMut && τ_in.containsRegion c) = false := by
        cases hc1 : (ρ' == ρ_out) <;> cases hc2 : (ρ' != c) <;> simp_all
      simp [hcf, hcf2]

private theorem nestedMutInnerDataTys_imp_gen {tps : List TyParamDecl} {fnRegs : List LLBC.RegionVar}
    {θ : TySubst} (hval : ValidTySubst tps fnRegs θ)
    (himp : ∀ tp ∈ tps, tp.noBorrows = false → ∃ r_tp, tp.implicitRegion = some r_tp)
    (himp_none : ∀ tp ∈ tps, tp.noBorrows = true → tp.implicitRegion = none)
    (himp_uniq : ∀ tp ∈ tps, ∀ tp' ∈ tps, tp'.id ≠ tp.id →
      tp.implicitRegion.isSome → tp'.implicitRegion ≠ tp.implicitRegion)
    (htp_uniq : ∀ tp₁ ∈ tps, ∀ tp₂ ∈ tps, tp₁.id = tp₂.id → tp₁.implicitRegion = tp₂.implicitRegion)
    {sigRegs : List LLBC.RegionVar} (hreg_disj : ∀ r ∈ sigRegs, ExplicitRegScoped tps θ r)
    {r c : LLBC.RegionVar} (hr : r ∈ sigRegs ++ implicitRegsGen tps) (hc : c ∈ mapRegion tps θ r) :
    ∀ {τ : GTy},
      τ.nestedMutShapeOkGen tps = true →
      flatInnerMutGen tps τ = true →
      (∀ ρ ∈ τ.allExplicitRegions, ExplicitRegScoped tps θ ρ) →
      (∀ r', τ.containsRegion tps r' = true → r' ∈ sigRegs ++ implicitRegsGen tps) →
      ((substGTySym θ τ).nestedMutInnerDataTysAt c).isEmpty = false →
      (τ.nestedMutInnerDataTysGen tps r).isEmpty = false
  | .bool, _, _, _, _, h | .int, _, _, _, _, h | .unit, _, _, _, _, h | .rawPtr _, _, _, _, _, h
  | .sum _ _, _, _, _, _, h | .ref _ _, _, _, _, _, h | .unsafeCell _, _, _, _, _, h
  | .adt _, _, _, _, _, h => by
    dsimp only [substGTySym, substGTy, LLBCSharp.toSymbolicTy, LLBCSharp.Ty.nestedMutInnerDataTysAt] at h
    cases h
  | .tvar α, hsh, _, _, _, h => by
    simp only [GTy.nestedMutShapeOkGen, Option.isSome_iff_exists] at hsh
    rcases hsh with ⟨tp, hfind⟩
    have htp := List.mem_of_find?_eq_some hfind
    have heq : tp.id = α := beq_iff_eq.mp (List.find?_some (p := fun tp : TyParamDecl => tp.id == α) hfind)
    subst heq
    have hf : (substGTySym θ (.tvar tp.id)).flatMut = true := (hval tp htp).2.1
    exfalso
    clear hfind htp
    generalize substGTySym θ (.tvar tp.id) = τ_c at hf h
    induction τ_c with
    | bool | int | unit | rawPtr _ | sum _ _ | ref _ _ | unsafeCell _ | adt _ =>
      cases h
    | pair a b iha ihb =>
      simp only [LLBCSharp.Ty.flatMut, Bool.and_eq_true] at hf
      dsimp only [LLBCSharp.Ty.nestedMutInnerDataTysAt] at h
      rw [Bool.eq_false_iff, ne_eq, List.isEmpty_iff, List.append_eq_nil_iff, not_and] at h
      by_cases ha : (a.nestedMutInnerDataTysAt c).isEmpty = false
      · exact iha hf.1 ha
      · rw [Bool.not_eq_false, List.isEmpty_iff] at ha
        apply h ha
        cases hb : (b.nestedMutInnerDataTysAt c).isEmpty
        · exfalso; exact ihb hf.2 hb
        · exact List.isEmpty_iff.mp hb
    | refMut _ a =>
      simp only [LLBCSharp.Ty.flatMut, Bool.not_eq_true'] at hf
      dsimp only [LLBCSharp.Ty.nestedMutInnerDataTysAt] at h
      simp only [hf, Bool.false_and, Bool.and_false] at h; cases h
  | .pair a b, hsh, hfl, hexp, hregs, h => by
    simp only [GTy.nestedMutShapeOkGen, Bool.and_eq_true] at hsh
    simp only [flatInnerMutGen, Bool.and_eq_true] at hfl
    simp only [GTy.allExplicitRegions, List.mem_append] at hexp
    dsimp only [substGTySym_pair, LLBCSharp.Ty.nestedMutInnerDataTysAt] at h
    rw [Bool.eq_false_iff, ne_eq, List.isEmpty_iff, List.append_eq_nil_iff, not_and] at h
    dsimp only [GTy.nestedMutInnerDataTysGen]
    rw [Bool.eq_false_iff, ne_eq, List.isEmpty_iff, List.append_eq_nil_iff, not_and]
    intro ha_nil hb_nil
    apply h
    · cases ha' : ((substGTySym θ a).nestedMutInnerDataTysAt c).isEmpty
      · have hg := nestedMutInnerDataTys_imp_gen hval himp himp_none himp_uniq htp_uniq hreg_disj hr hc
          hsh.1 hfl.1 (fun ρ hρ => hexp ρ (Or.inl hρ)) (fun r' h' => hregs r' (by simp [GTy.containsRegion, h'])) ha'
        rw [ha_nil] at hg; cases hg
      · exact List.isEmpty_iff.mp ha'
    · cases hb' : ((substGTySym θ b).nestedMutInnerDataTysAt c).isEmpty
      · have hg := nestedMutInnerDataTys_imp_gen hval himp himp_none himp_uniq htp_uniq hreg_disj hr hc
          hsh.2 hfl.2 (fun ρ hρ => hexp ρ (Or.inr hρ)) (fun r' h' => hregs r' (by simp [GTy.containsRegion, h'])) hb'
        rw [hb_nil] at hg; cases hg
      · exact List.isEmpty_iff.mp hb'
  | .refMut ρ' τ_in, hsh, hfl, hexp, hregs, h => by
    simp only [GTy.nestedMutShapeOkGen] at hsh
    simp only [flatInnerMutGen, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at hfl
    simp only [GTy.allExplicitRegions, List.mem_cons] at hexp
    dsimp only [substGTySym_refMut, LLBCSharp.Ty.nestedMutInnerDataTysAt] at h
    split at h
    · next hcond =>
      simp only [Bool.and_eq_true, bne_iff_ne, ne_eq] at hcond
      have hρ' := hexp ρ' (Or.inl rfl)
      have hne_r : ρ' ≠ r := fun heq => by
        subst heq; rw [hρ'.mapRegion_eq, List.mem_singleton] at hc; exact hcond.1.1.1 hc.symm
      have hcr : τ_in.containsRegion tps r = true := by
        have hcr_c := hcond.2
        rw [substGTySym_containsRegion_iff hval himp himp_none himp_uniq hsh
          (fun ρ hρ => (hexp ρ (Or.inr hρ)).1) c] at hcr_c
        rcases hcr_c with ⟨r', hr', hcr'⟩
        have hr'_in := hregs r' (by simp [GTy.containsRegion, hr'])
        have hreq := mapRegion_inj_of_scoped hval himp_uniq htp_uniq
          (scopedReg_of_mem_allRegs hreg_disj hr'_in) (scopedReg_of_mem_allRegs hreg_disj hr) hcr' hc
        subst hreq; exact hr'
      have hbor : τ_in.hasBorrowsOf tps = true := containsRegion_imp_hasBorrowsOf himp_none τ_in hcr
      have hflat : τ_in.flatMutGen tps = true := by
        rcases hfl.1 with hnb | hf
        · rw [hbor] at hnb; cases hnb
        · exact hf
      have hcond_gen : (ρ' != r && τ_in.hasBorrowsOf tps && τ_in.flatMutGen tps && τ_in.containsRegion tps r) = true := by
        simp [hne_r, hbor, hflat, hcr]
      have hne_c : (LLBCSharp.giveBackDataTy? [c] (substGTySym θ τ_in)).isSome = true := by
        cases hg : LLBCSharp.giveBackDataTy? [c] (substGTySym θ τ_in) <;> simp [hg] at h; rfl
      have hg := giveBackDataTy_isSome_imp_gen hval himp himp_uniq htp_uniq hreg_disj hr hc τ_in hne_c
        (fun ρ hρ => hexp ρ (Or.inr hρ))
      simp only [GTy.nestedMutInnerDataTysGen, hcond_gen, ↓reduceIte]
      cases hg' : giveBackGTyGen? tps [r] τ_in <;> simp [hg'] at hg ⊢
    · cases h

private theorem nestedMutInnerDataTysForOuter_imp_gen {tps : List TyParamDecl}
    {fnRegs : List LLBC.RegionVar} {θ : TySubst} (hval : ValidTySubst tps fnRegs θ)
    (himp : ∀ tp ∈ tps, tp.noBorrows = false → ∃ r_tp, tp.implicitRegion = some r_tp)
    (himp_none : ∀ tp ∈ tps, tp.noBorrows = true → tp.implicitRegion = none)
    (himp_uniq : ∀ tp ∈ tps, ∀ tp' ∈ tps, tp'.id ≠ tp.id →
      tp.implicitRegion.isSome → tp'.implicitRegion ≠ tp.implicitRegion)
    (htp_uniq : ∀ tp₁ ∈ tps, ∀ tp₂ ∈ tps, tp₁.id = tp₂.id → tp₁.implicitRegion = tp₂.implicitRegion)
    {sigRegs : List LLBC.RegionVar} (hreg_disj : ∀ r ∈ sigRegs, ExplicitRegScoped tps θ r)
    {ρ_out r c : LLBC.RegionVar} (hr : r ∈ sigRegs ++ implicitRegsGen tps) (hc : c ∈ mapRegion tps θ r) :
    ∀ {τ : GTy},
      τ.nestedMutShapeOkGen tps = true →
      flatInnerMutGen tps τ = true →
      (∀ ρ ∈ τ.allExplicitRegions, ExplicitRegScoped tps θ ρ) →
      (∀ r', τ.containsRegion tps r' = true → r' ∈ sigRegs ++ implicitRegsGen tps) →
      τ.nestedMutInnerDataTysForOuterGen tps ρ_out r = [] →
      (substGTySym θ τ).nestedMutInnerDataTysForOuter ρ_out c = []
  | .bool, _, _, _, _, _ | .int, _, _, _, _, _ | .unit, _, _, _, _, _ | .rawPtr _, _, _, _, _, _
  | .sum _ _, _, _, _, _, _ | .ref _ _, _, _, _, _, _ | .unsafeCell _, _, _, _, _, _
  | .adt _, _, _, _, _, _ => rfl
  | .tvar α, hsh, _, _, _, _ => by
    simp only [GTy.nestedMutShapeOkGen, Option.isSome_iff_exists] at hsh
    rcases hsh with ⟨tp, hfind⟩
    have htp := List.mem_of_find?_eq_some hfind
    have heq : tp.id = α := beq_iff_eq.mp (List.find?_some (p := fun tp : TyParamDecl => tp.id == α) hfind)
    subst heq
    have hf : (substGTySym θ (.tvar tp.id)).flatMut = true := (hval tp htp).2.1
    generalize substGTySym θ (.tvar tp.id) = τ_c at hf ⊢
    induction τ_c with
    | bool | int | unit | rawPtr _ | sum _ _ | ref _ _ | unsafeCell _ | adt _ => rfl
    | pair a b iha ihb =>
      simp only [LLBCSharp.Ty.flatMut, Bool.and_eq_true] at hf
      simp only [LLBCSharp.Ty.nestedMutInnerDataTysForOuter, iha hf.1, ihb hf.2, List.nil_append]
    | refMut _ a =>
      simp only [LLBCSharp.Ty.flatMut, Bool.not_eq_true'] at hf
      dsimp only [LLBCSharp.Ty.nestedMutInnerDataTysForOuter]; rw [hf]; simp
  | .pair a b, hsh, hfl, hexp, hregs, hem => by
    simp only [GTy.nestedMutShapeOkGen, Bool.and_eq_true] at hsh
    simp only [flatInnerMutGen, Bool.and_eq_true] at hfl
    simp only [GTy.allExplicitRegions, List.mem_append] at hexp
    simp only [GTy.nestedMutInnerDataTysForOuterGen, List.append_eq_nil_iff] at hem
    simp [substGTySym_pair, LLBCSharp.Ty.nestedMutInnerDataTysForOuter,
      nestedMutInnerDataTysForOuter_imp_gen hval himp himp_none himp_uniq htp_uniq hreg_disj hr hc
        hsh.1 hfl.1 (fun ρ hρ => hexp ρ (Or.inl hρ)) (fun r' h' => hregs r' (by simp [GTy.containsRegion, h'])) hem.1,
      nestedMutInnerDataTysForOuter_imp_gen hval himp himp_none himp_uniq htp_uniq hreg_disj hr hc
        hsh.2 hfl.2 (fun ρ hρ => hexp ρ (Or.inr hρ)) (fun r' h' => hregs r' (by simp [GTy.containsRegion, h'])) hem.2]
  | .refMut ρ' τ_in, hsh, hfl, hexp, hregs, hem => by
    simp only [GTy.nestedMutShapeOkGen] at hsh
    simp only [flatInnerMutGen, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at hfl
    simp only [GTy.allExplicitRegions, List.mem_cons] at hexp
    dsimp only [substGTySym_refMut, LLBCSharp.Ty.nestedMutInnerDataTysForOuter]
    split
    · next hcond =>
      simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne, ne_eq] at hcond
      have hρ' := hexp ρ' (Or.inl rfl)
      have hne_r : ρ' ≠ r := fun heq => by
        subst heq; rw [hρ'.mapRegion_eq, List.mem_singleton] at hc; exact hcond.1.1.1.2 hc.symm
      have hcr : τ_in.containsRegion tps r = true := by
        have hcr_c := hcond.2
        rw [substGTySym_containsRegion_iff hval himp himp_none himp_uniq hsh
          (fun ρ hρ => (hexp ρ (Or.inr hρ)).1) c] at hcr_c
        rcases hcr_c with ⟨r', hr', hcr'⟩
        have hr'_in := hregs r' (by simp [GTy.containsRegion, hr'])
        have hreq := mapRegion_inj_of_scoped hval himp_uniq htp_uniq
          (scopedReg_of_mem_allRegs hreg_disj hr'_in) (scopedReg_of_mem_allRegs hreg_disj hr) hcr' hc
        subst hreq; exact hr'
      have hbor : τ_in.hasBorrowsOf tps = true := containsRegion_imp_hasBorrowsOf himp_none τ_in hcr
      have hflat : τ_in.flatMutGen tps = true := by
        rcases hfl.1 with hnb | hf
        · rw [hbor] at hnb; cases hnb
        · exact hf
      have hne_out : ρ_out ≠ r := hcond.1.1.1.1 ▸ hne_r
      have hcond_gen : (ρ' == ρ_out && ρ' != r && τ_in.hasBorrowsOf tps && τ_in.flatMutGen tps &&
          τ_in.containsRegion tps r) = true := by
        simp [hcond.1.1.1.1, hne_out, hbor, hflat, hcr]
      simp only [GTy.nestedMutInnerDataTysForOuterGen, hcond_gen, ↓reduceIte] at hem
      have hg_none : giveBackGTyGen? tps [r] τ_in = none := by
        cases hg : giveBackGTyGen? tps [r] τ_in <;> simp [hg] at hem; rfl
      cases hg_c : LLBCSharp.giveBackDataTy? [c] (substGTySym θ τ_in)
      · rfl
      · have hs := giveBackDataTy_isSome_imp_gen hval himp himp_uniq htp_uniq hreg_disj hr hc τ_in
          (by rw [hg_c]; rfl) (fun ρ hρ => hexp ρ (Or.inr hρ))
        rw [hg_none] at hs; cases hs
    · rfl

private theorem llbc_nestedMutInnerDataTysForOuter_eq_at (ρ_out c : LLBC.RegionVar) :
    ∀ {τ : LLBCSharp.Ty},
      τ.hasSelfNestedMut = false →
      (∀ ρ' ∈ τ.collectNestedOuterRegions c, ρ' = ρ_out) →
      τ.nestedMutInnerDataTysForOuter ρ_out c = τ.nestedMutInnerDataTysAt c
  | .bool, _, _ | .int, _, _ | .unit, _, _ | .rawPtr _, _, _
  | .sum _ _, _, _ | .ref _ _, _, _ | .unsafeCell _, _, _ | .adt _, _, _ => rfl
  | .pair a b, hself, hco => by
    simp only [LLBCSharp.Ty.hasSelfNestedMut, Bool.or_eq_false_iff] at hself
    simp only [LLBCSharp.Ty.collectNestedOuterRegions, List.mem_eraseDups, List.mem_append] at hco
    simp [LLBCSharp.Ty.nestedMutInnerDataTysForOuter, LLBCSharp.Ty.nestedMutInnerDataTysAt,
      llbc_nestedMutInnerDataTysForOuter_eq_at ρ_out c hself.1 (fun ρ' h' => hco ρ' (Or.inl h')),
      llbc_nestedMutInnerDataTysForOuter_eq_at ρ_out c hself.2 (fun ρ' h' => hco ρ' (Or.inr h'))]
  | .refMut ρ' τ_in, hself, hco => by
    simp only [LLBCSharp.Ty.hasSelfNestedMut, Bool.or_eq_false_iff, Bool.and_eq_false_iff] at hself
    dsimp only [LLBCSharp.Ty.nestedMutInnerDataTysForOuter, LLBCSharp.Ty.nestedMutInnerDataTysAt]
    by_cases hcond : ρ' != c && τ_in.hasBorrows && τ_in.flatMut && τ_in.containsRegion c = true
    · simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
      have hρ'_mem : ρ' ∈ (LLBCSharp.Ty.refMut ρ' τ_in).collectNestedOuterRegions c := by
        dsimp only [LLBCSharp.Ty.collectNestedOuterRegions]
        have hc' : (ρ' != c && τ_in.hasBorrows && τ_in.flatMut && τ_in.containsRegion c) = true := by
          simp [hcond.1.1.1, hcond.1.1.2, hcond.1.2, hcond.2]
        simp only [hc', ↓reduceIte, List.mem_eraseDups]; exact List.mem_cons_self
      have heq := hco ρ' hρ'_mem
      subst heq
      simp [hcond.1.1.1, hcond.1.1.2, hcond.1.2, hcond.2]
    · have hf : (ρ' != c && τ_in.hasBorrows && τ_in.flatMut && τ_in.containsRegion c) = false :=
        Bool.eq_false_iff.mpr hcond
      have hf1 : (ρ' == ρ_out && ρ' != c && τ_in.hasBorrows && τ_in.flatMut && τ_in.containsRegion c) = false := by
        cases h0 : (ρ' == ρ_out) <;> simp_all
      simp only [hf, hf1]

private theorem gen_nestedMutInnerDataTysForOuter_eq_at {tps : List TyParamDecl} (ρ_out r : LLBC.RegionVar) :
    ∀ {τ : GTy},
      τ.hasSelfNestedMutGen tps = false →
      (∀ ρ' ∈ τ.collectOuterOf r tps, ρ' = ρ_out) →
      τ.nestedMutInnerDataTysForOuterGen tps ρ_out r = τ.nestedMutInnerDataTysGen tps r
  | .bool, _, _ | .int, _, _ | .unit, _, _ | .rawPtr _, _, _
  | .sum _ _, _, _ | .ref _ _, _, _ | .unsafeCell _, _, _ | .adt _, _, _ | .tvar _, _, _ => rfl
  | .pair a b, hself, hco => by
    simp only [GTy.hasSelfNestedMutGen, Bool.or_eq_false_iff] at hself
    simp only [GTy.collectOuterOf, List.mem_eraseDups, List.mem_append] at hco
    simp [GTy.nestedMutInnerDataTysForOuterGen, GTy.nestedMutInnerDataTysGen,
      gen_nestedMutInnerDataTysForOuter_eq_at ρ_out r hself.1 (fun ρ' h' => hco ρ' (Or.inl h')),
      gen_nestedMutInnerDataTysForOuter_eq_at ρ_out r hself.2 (fun ρ' h' => hco ρ' (Or.inr h'))]
  | .refMut ρ' τ_in, hself, hco => by
    simp only [GTy.hasSelfNestedMutGen, Bool.or_eq_false_iff, Bool.and_eq_false_iff] at hself
    dsimp only [GTy.nestedMutInnerDataTysForOuterGen, GTy.nestedMutInnerDataTysGen]
    by_cases hcond : ρ' != r && τ_in.hasBorrowsOf tps && τ_in.flatMutGen tps && τ_in.containsRegion tps r = true
    · simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
      have hρ'_mem : ρ' ∈ (GTy.refMut ρ' τ_in).collectOuterOf r tps := by
        dsimp only [GTy.collectOuterOf]
        have hc : (ρ' != r && τ_in.containsRegion tps r) = true := by simp [hcond.1.1.1, hcond.2]
        simp only [hc, ↓reduceIte, List.mem_eraseDups]; exact List.mem_cons_self
      have heq := hco ρ' hρ'_mem
      subst heq
      simp [hcond.1.1.1, hcond.1.1.2, hcond.1.2, hcond.2]
    · have hf : (ρ' != r && τ_in.hasBorrowsOf tps && τ_in.flatMutGen tps && τ_in.containsRegion tps r) = false :=
        Bool.eq_false_iff.mpr hcond
      have hf1 : (ρ' == ρ_out && ρ' != r && τ_in.hasBorrowsOf tps && τ_in.flatMutGen tps && τ_in.containsRegion tps r) = false := by
        cases h0 : (ρ' == ρ_out) <;> simp_all
      simp only [hf, hf1]

private theorem flatMap_eq_single_of_nodup {α β : Type} [DecidableEq α] (f : α → List β) (x : α) :
    ∀ (xs : List α), xs.Nodup → x ∈ xs → (∀ y ∈ xs, y ≠ x → f y = []) → xs.flatMap f = f x
  | [], _, h, _ => by cases h
  | a :: as, hnd, hm, hall => by
    simp only [List.nodup_cons] at hnd
    rw [List.flatMap_cons]
    rcases List.mem_cons.mp hm with rfl | hm'
    · have htail : as.flatMap f = [] := List.flatMap_eq_nil_iff.mpr fun y hy =>
        hall y (List.mem_cons_of_mem _ hy) (fun heq => hnd.1 (heq ▸ hy))
      rw [htail, List.append_nil]
    · have hne : a ≠ x := fun heq => hnd.1 (heq ▸ hm')
      rw [hall a List.mem_cons_self hne, List.nil_append]
      exact flatMap_eq_single_of_nodup f x as hnd.2 hm' (fun y hy => hall y (List.mem_cons_of_mem _ hy))

private theorem flatMap_length_ge_of_mem {α β : Type} (f : α → List β) (x : α) :
    ∀ (xs : List α), x ∈ xs → (f x).length ≤ (xs.flatMap f).length
  | [], h => by cases h
  | a :: as, hm => by
    rw [List.flatMap_cons, List.length_append]
    rcases List.mem_cons.mp hm with rfl | hm'
    · exact Nat.le_add_right _ _
    · exact Nat.le_trans (flatMap_length_ge_of_mem f x as hm') (Nat.le_add_left _ _)

private theorem flatMap_two_distinct_length_le {α β : Type} [DecidableEq α] (f : α → List β)
    (x y : α) (hne : x ≠ y) :
    ∀ (xs : List α), xs.Nodup → x ∈ xs → y ∈ xs →
      (f x).length + (f y).length ≤ (xs.flatMap f).length
  | [], _, hx, _ => by cases hx
  | a :: as, hnd, hx, hy => by
    simp only [List.nodup_cons] at hnd
    rw [List.flatMap_cons, List.length_append]
    rcases List.mem_cons.mp hx with rfl | hx'
    · have hy' : y ∈ as := (List.mem_cons.mp hy).resolve_left hne.symm
      exact Nat.add_le_add_left (flatMap_length_ge_of_mem f y as hy') _
    · rcases List.mem_cons.mp hy with rfl | hy'
      · have hle := flatMap_length_ge_of_mem f x as hx'
        omega
      · exact Nat.le_trans (flatMap_two_distinct_length_le f x y hne as hnd.2 hx' hy') (Nat.le_add_left _ _)

private theorem mem_collectOuterOf_imp_explicit {tps : List TyParamDecl} {r ρ : LLBC.RegionVar} :
    ∀ (τ : GTy), ρ ∈ τ.collectOuterOf r tps → ρ ∈ τ.allExplicitRegions
  | .bool, h | .int, h | .unit, h | .rawPtr _, h | .adt _, h | .tvar _, h => by cases h
  | .pair a b, h | .sum a b, h => by
    simp only [GTy.collectOuterOf, List.mem_eraseDups, List.mem_append] at h
    simp only [GTy.allExplicitRegions, List.mem_append]
    rcases h with h | h
    · exact Or.inl (mem_collectOuterOf_imp_explicit a h)
    · exact Or.inr (mem_collectOuterOf_imp_explicit b h)
  | .ref _ a, h => by
    simp only [GTy.allExplicitRegions, List.mem_cons]
    exact Or.inr (mem_collectOuterOf_imp_explicit a h)
  | .unsafeCell a, h => mem_collectOuterOf_imp_explicit a h
  | .refMut ρ₀ a, h => by
    dsimp only [GTy.collectOuterOf] at h
    simp only [GTy.allExplicitRegions, List.mem_cons]
    split at h
    · rw [List.mem_eraseDups, List.mem_cons] at h
      rcases h with rfl | h
      · exact Or.inl rfl
      · exact Or.inr (mem_collectOuterOf_imp_explicit a h)
    · exact Or.inr (mem_collectOuterOf_imp_explicit a h)

private theorem collectOuterOf_eq_nil_of_hasBorrowsOf_false_single {tps : List TyParamDecl}
    (r_in : LLBC.RegionVar) :
    ∀ (τ : GTy), τ.hasBorrowsOf tps = false → τ.collectOuterOf r_in tps = []
  | .bool, _ | .int, _ | .unit, _ | .rawPtr _, _ | .adt _, _ | .tvar _, _ => rfl
  | .pair a b, h | .sum a b, h => by
    simp only [GTy.hasBorrowsOf, Bool.or_eq_false_iff] at h
    simp [GTy.collectOuterOf, collectOuterOf_eq_nil_of_hasBorrowsOf_false_single r_in a h.1,
      collectOuterOf_eq_nil_of_hasBorrowsOf_false_single r_in b h.2]
  | .ref _ _, h | .refMut _ _, h => by simp [GTy.hasBorrowsOf] at h
  | .unsafeCell a, h => collectOuterOf_eq_nil_of_hasBorrowsOf_false_single r_in a h

mutual
private theorem mayContainStaticOfList_false_not_containsStatic_s {tps : List TyParamDecl}
    (hnoImpStatic : tps.all (fun tp => tp.implicitRegion != some LLBCSharp.staticRegion) = true) :
    ∀ (l : GTyList), l.mayContainStaticOf tps = false → l.containsRegion tps LLBCSharp.staticRegion = false
  | .nil, _ => rfl
  | .cons a l', h => by
    simp only [GTyList.mayContainStaticOf, Bool.or_eq_false_iff] at h
    simp [GTyList.containsRegion, mayContainStaticOf_false_not_containsStatic_s hnoImpStatic a h.1,
      mayContainStaticOfList_false_not_containsStatic_s hnoImpStatic l' h.2]
termination_by l => sizeOf l

private theorem mayContainStaticOf_false_not_containsStatic_s {tps : List TyParamDecl}
    (hnoImpStatic : tps.all (fun tp => tp.implicitRegion != some LLBCSharp.staticRegion) = true) :
    ∀ (τ : GTy), τ.mayContainStaticOf tps = false → τ.containsRegion tps LLBCSharp.staticRegion = false
  | .bool, _ | .int, _ | .unit, _ | .rawPtr _, _ => rfl
  | .pair a b, h | .sum a b, h => by
    simp only [GTy.mayContainStaticOf, Bool.or_eq_false_iff] at h
    simp [GTy.containsRegion, mayContainStaticOf_false_not_containsStatic_s hnoImpStatic a h.1,
      mayContainStaticOf_false_not_containsStatic_s hnoImpStatic b h.2]
  | .ref ρ a, h | .refMut ρ a, h => by
    simp only [GTy.mayContainStaticOf, Bool.or_eq_false_iff, beq_eq_false_iff_ne] at h
    have hne : (LLBCSharp.staticRegion == ρ) = false := beq_false_of_ne (Ne.symm h.1)
    simp [GTy.containsRegion, hne, mayContainStaticOf_false_not_containsStatic_s hnoImpStatic a h.2]
  | .unsafeCell a, h => mayContainStaticOf_false_not_containsStatic_s hnoImpStatic a h
  | .adt (.mk nm args szm m fr se sy cp rs bms), h => by
    have hsz : sizeOf args < 1 + sizeOf (GAdtSpec.mk nm args szm m fr se sy cp rs bms) := by
      simp only [GAdtSpec.mk.sizeOf_spec]; omega
    simp only [GTy.mayContainStaticOf, GAdtSpec.mayContainStaticOf, Bool.or_eq_false_iff] at h
    dsimp only [GTy.containsRegion, GAdtSpec.containsRegion]
    rw [h.1, mayContainStaticOfList_false_not_containsStatic_s hnoImpStatic args h.2]
    rfl
  | .tvar α, _ => by
    dsimp only [GTy.containsRegion]
    cases hf : tps.find? (·.id == α) with
    | none => rfl
    | some tp =>
      have hmem := List.mem_of_find?_eq_some hf
      have hne := List.all_eq_true.mp hnoImpStatic tp hmem
      rw [bne_iff_ne] at hne
      exact beq_false_of_ne hne
termination_by τ => sizeOf τ
decreasing_by all_goals (simp_wf; try omega)
end

private theorem hasBorrowsOf_false_not_containsRegion_s {tps : List TyParamDecl}
    (himp_none : ∀ tp ∈ tps, tp.noBorrows = true → tp.implicitRegion = none)
    (r_in : LLBC.RegionVar) {τ : GTy} (h : τ.hasBorrowsOf tps = false) :
    τ.containsRegion tps r_in = false := by
  cases hc : τ.containsRegion tps r_in
  · rfl
  · rw [containsRegion_imp_hasBorrowsOf himp_none τ hc] at h; cases h

private theorem collectOuterOf_static_eq_nil_s {tps : List TyParamDecl}
    (himp_none : ∀ tp ∈ tps, tp.noBorrows = true → tp.implicitRegion = none)
    (hnoImpStatic : tps.all (fun tp => tp.implicitRegion != some LLBCSharp.staticRegion) = true) :
    ∀ (τ : GTy), τ.staticShapeOkOf tps = true →
      τ.collectOuterOf LLBCSharp.staticRegion tps = []
  | .bool, _ | .int, _ | .unit, _ | .rawPtr _, _ | .adt _, _ | .tvar _, _ => rfl
  | .pair a b, hst => by
    simp only [GTy.staticShapeOkOf, Bool.and_eq_true] at hst
    simp [GTy.collectOuterOf, collectOuterOf_static_eq_nil_s himp_none hnoImpStatic a hst.1,
      collectOuterOf_static_eq_nil_s himp_none hnoImpStatic b hst.2]
  | .sum a b, hst => by
    simp only [GTy.staticShapeOkOf, Bool.and_eq_true] at hst
    simp [GTy.collectOuterOf, collectOuterOf_static_eq_nil_s himp_none hnoImpStatic a hst.1.2,
      collectOuterOf_static_eq_nil_s himp_none hnoImpStatic b hst.2]
  | .unsafeCell a, hst => by
    simp only [GTy.staticShapeOkOf, Bool.and_eq_true] at hst
    exact collectOuterOf_static_eq_nil_s himp_none hnoImpStatic a hst.2
  | .ref ρ a, hst => by
    dsimp only [GTy.staticShapeOkOf] at hst
    by_cases hρ : (ρ == LLBCSharp.staticRegion) = true
    · rw [hρ] at hst; simp only [↓reduceIte, Bool.and_eq_true, Bool.not_eq_true'] at hst
      exact collectOuterOf_eq_nil_of_hasBorrowsOf_false_single LLBCSharp.staticRegion a hst.1
    · rw [Bool.eq_false_iff.mpr hρ] at hst; simp only [Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at hst
      exact collectOuterOf_static_eq_nil_s himp_none hnoImpStatic a hst.2
  | .refMut ρ a, hst => by
    dsimp only [GTy.staticShapeOkOf] at hst
    by_cases hρ : (ρ == LLBCSharp.staticRegion) = true
    · rw [hρ] at hst; simp only [↓reduceIte, Bool.and_eq_true, Bool.not_eq_true'] at hst
      dsimp only [GTy.collectOuterOf]
      rw [hasBorrowsOf_false_not_containsRegion_s himp_none LLBCSharp.staticRegion hst.1,
        collectOuterOf_eq_nil_of_hasBorrowsOf_false_single LLBCSharp.staticRegion a hst.1, Bool.and_false]
      rfl
    · rw [Bool.eq_false_iff.mpr hρ] at hst
      simp only [Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, Bool.not_eq_true'] at hst
      dsimp only [GTy.collectOuterOf]
      rw [mayContainStaticOf_false_not_containsStatic_s hnoImpStatic a hst.1,
        collectOuterOf_static_eq_nil_s himp_none hnoImpStatic a hst.2, Bool.and_false]
      rfl

theorem wellShapedNested2SigGen_subst {tps : List TyParamDecl} {fnRegs : List LLBC.RegionVar}
    {θ : TySubst} (hval : ValidTySubst tps fnRegs θ)
    (himp : ∀ tp ∈ tps, tp.noBorrows = false → ∃ r_tp, tp.implicitRegion = some r_tp)
    (himp_none : ∀ tp ∈ tps, tp.noBorrows = true → tp.implicitRegion = none)
    (himp_uniq : ∀ tp ∈ tps, ∀ tp' ∈ tps, tp'.id ≠ tp.id →
      tp.implicitRegion.isSome → tp'.implicitRegion ≠ tp.implicitRegion)
    (htp_uniq : ∀ tp₁ ∈ tps, ∀ tp₂ ∈ tps, tp₁.id = tp₂.id → tp₁.implicitRegion = tp₂.implicitRegion)
    (htvar_ns : ∀ tp ∈ tps, (LLBCSharp.toSymbolicTy (θ tp.id)).noNestedMutInSum = true)
    (hnoImpStatic : tps.all (fun tp => tp.implicitRegion != some LLBCSharp.staticRegion) = true)
    {regions : List LLBC.RegionVar} (hnodupRegs : regions.Nodup)
    (hreg_disj : ∀ r ∈ regions, ExplicitRegScoped tps θ r)
    {paramTys : List GTy} {retTy : GTy}
    (hp_sh : ∀ τ ∈ paramTys, τ.nestedMutShapeOkGen tps = true)
    (hr_sh : retTy.nestedMutShapeOkGen tps = true)
    (hp_st : ∀ τ ∈ paramTys, τ.staticShapeOkOf tps = true)
    (hr_st : retTy.staticShapeOkOf tps = true)
    (hp_exp : ∀ τ ∈ paramTys, ∀ ρ ∈ τ.allExplicitRegions, ExplicitRegScoped tps θ ρ)
    (hr_exp : ∀ ρ ∈ retTy.allExplicitRegions, ExplicitRegScoped tps θ ρ)
    (hp_regs : ∀ τ ∈ paramTys, ∀ r, τ.containsRegion tps r = true → r = LLBCSharp.staticRegion ∨ r ∈ regions ++ implicitRegsGen tps)
    (hr_regs : ∀ r, retTy.containsRegion tps r = true → r = LLBCSharp.staticRegion ∨ r ∈ regions ++ implicitRegsGen tps)
    (hr_proj : isProjOutputShapeGen tps retTy = true)
    (htvar_er : ∀ tp ∈ tps, tp.noBorrows = false → ∀ r_tp ∈ tp.implicitRegion,
      (retTy.nestedMutInnerDataTysGen tps r_tp).isEmpty = false →
      ∀ c ∈ (substGTySym θ (.tvar tp.id)).allRegions,
        LLBCSharp.giveBackDataTy? [c] (substGTySym θ (.tvar tp.id)) =
          some (LLBCSharp.eraseTyData (substGTySym θ (.tvar tp.id))))
    (hws : wellShapedNested2SigGen tps regions paramTys retTy = true) :
    LLBCSharp.wellShapedNested2Sig ((regions ++ implicitRegsGen tps).flatMap (mapRegion tps θ))
      (paramTys.map (substGTySym θ)) (substGTySym θ retTy) = true := by
  let allRegs := regions ++ implicitRegsGen tps
  let allRegs' := LLBCSharp.staticRegion :: allRegs
  let regions_c := allRegs.flatMap (mapRegion tps θ)
  let paramTys_c := paramTys.map (substGTySym θ)
  let retTy_c := substGTySym θ retTy
  let outerOf := fun r => ((paramTys.flatMap (GTy.collectOuterOf r tps)) ++ retTy.collectOuterOf r tps).eraseDups
  let nestedInner := allRegs.filter (fun r => !(outerOf r).isEmpty)
  let outerOf_c := LLBCSharp.outerRegionsOfInnerTys paramTys_c retTy_c
  let nestedInner_c := LLBCSharp.nestedInnerRegionsOf regions_c paramTys_c retTy_c
  dsimp only [LLBCSharp.wellShapedNested2Sig]
  cases hni_c : (LLBCSharp.nestedInnerRegionsOf regions_c paramTys_c retTy_c).isEmpty with
  | true => rfl
  | false =>
    have hall_sc : ∀ r ∈ allRegs, ScopedReg tps θ r := fun r hr => scopedReg_of_mem_allRegs hreg_disj hr
    have hreg_disj' : ∀ r ∈ LLBCSharp.staticRegion :: regions, ExplicitRegScoped tps θ r := fun r hr =>
      (List.mem_cons.mp hr).elim (fun h => h ▸ explicitRegScoped_staticRegion hval hnoImpStatic) (hreg_disj r)
    have hall_sc' : ∀ r ∈ allRegs', ScopedReg tps θ r := fun r hr =>
      (List.mem_cons.mp hr).elim (fun h => h ▸ scopedReg_staticRegion hval hnoImpStatic) (hall_sc r)
    have hp_regs' : ∀ τ ∈ paramTys, ∀ r, τ.containsRegion tps r = true → r ∈ allRegs' := fun τ hτ r hr =>
      List.mem_cons.mpr (hp_regs τ hτ r hr)
    have hr_regs' : ∀ r, retTy.containsRegion tps r = true → r ∈ allRegs' := fun r hr =>
      List.mem_cons.mpr (hr_regs r hr)
    have hp_regs_sig : ∀ τ ∈ paramTys, ∀ r, τ.containsRegion tps r = true →
        r ∈ (LLBCSharp.staticRegion :: regions) ++ implicitRegsGen tps := hp_regs'
    have hr_regs_sig : ∀ r, retTy.containsRegion tps r = true →
        r ∈ (LLBCSharp.staticRegion :: regions) ++ implicitRegsGen tps := hr_regs'
    have houter_static : outerOf LLBCSharp.staticRegion = [] := by
      dsimp only [outerOf]
      have hp_nil : paramTys.flatMap (GTy.collectOuterOf LLBCSharp.staticRegion tps) = [] :=
        List.flatMap_eq_nil_iff.mpr fun τ hτ => collectOuterOf_static_eq_nil_s himp_none hnoImpStatic τ (hp_st τ hτ)
      have hr_nil : retTy.collectOuterOf LLBCSharp.staticRegion tps = [] :=
        collectOuterOf_static_eq_nil_s himp_none hnoImpStatic retTy hr_st
      simp [hp_nil, hr_nil]
    have hni_ne_c : nestedInner_c ≠ [] := List.isEmpty_eq_false_iff.mp hni_c
    obtain ⟨c₀, hc₀⟩ := List.exists_mem_of_ne_nil _ hni_ne_c
    simp only [nestedInner_c, LLBCSharp.nestedInnerRegionsOf, LLBCSharp.isNestedInnerRegion, List.mem_filter] at hc₀
    have hc₀_regs : c₀ ∈ regions_c := hc₀.1
    rw [List.mem_flatMap] at hc₀_regs
    obtain ⟨r₀, hr₀, hcr₀⟩ := hc₀_regs
    have hsub_o : ∀ r c, r ∈ allRegs → c ∈ mapRegion tps θ r → ∀ ρ', ρ' ∈ outerOf_c c → ρ' ∈ outerOf r := by
      intro r c hr hc ρ' hρ'
      simp only [outerOf_c, LLBCSharp.outerRegionsOfInnerTys, LLBCSharp.outerRegionsOfInner,
        List.mem_eraseDups, List.mem_append, List.mem_flatMap, List.mem_map] at hρ'
      simp only [outerOf, List.mem_eraseDups, List.mem_append, List.mem_flatMap]
      rcases hρ' with ⟨⟨_, ⟨τc, hτc_m, rfl⟩, hmem⟩⟩ | hmem
      · obtain ⟨τ, hτ, rfl⟩ := List.mem_map.mp hτc_m
        left; exact ⟨τ, hτ, collectNestedOuterRegions_subset_collectOuterOf hval himp himp_none himp_uniq htp_uniq
          hall_sc' (List.mem_cons_of_mem _ hr) hc (hp_sh τ hτ) (hp_exp τ hτ) (hp_regs' τ hτ) ρ' hmem⟩
      · right; exact collectNestedOuterRegions_subset_collectOuterOf hval himp himp_none himp_uniq htp_uniq
          hall_sc' (List.mem_cons_of_mem _ hr) hc hr_sh hr_exp hr_regs' ρ' hmem
    have hr₀_ne : !(outerOf r₀).isEmpty = true := by
      cases ho : (outerOf r₀).isEmpty
      · rfl
      · rw [List.isEmpty_iff] at ho
        have hc₀_ne : outerOf_c c₀ ≠ [] := fun hem => by
          have h' := hc₀.2; dsimp only [outerOf_c, LLBCSharp.outerRegionsOfInnerTys] at hem
          rw [hem] at h'; cases h'
        obtain ⟨ρ', hρ'⟩ := List.exists_mem_of_ne_nil _ hc₀_ne
        have h0 := hsub_o r₀ c₀ hr₀ hcr₀ ρ' hρ'
        rw [ho] at h0; cases h0
    have hni_ne : nestedInner.isEmpty = false := by
      rw [Bool.eq_false_iff, ne_eq, List.isEmpty_iff]
      intro hem
      have hm : r₀ ∈ nestedInner := List.mem_filter.mpr ⟨hr₀, hr₀_ne⟩
      rw [hem] at hm; cases hm
    dsimp only [wellShapedNested2SigGen] at hws
    change (if nestedInner.isEmpty then true else _) = true at hws
    simp only [hni_ne, Bool.false_eq_true, ↓reduceIte] at hws
    simp only [Bool.and_eq_true, Bool.not_eq_true', List.all_eq_true, beq_iff_eq] at hws
    rcases hws with ⟨⟨⟨⟨⟨hall_nd, hp_self⟩, hr_self⟩, hp_ns⟩, hr_ns⟩, hni_all⟩
    have hni_mem' : ∀ r ∈ allRegs', !(outerOf r).isEmpty = true → r ∈ nestedInner := fun r hr hne =>
      (List.mem_cons.mp hr).elim
        (fun h => by rw [h, houter_static] at hne; cases hne)
        (fun hr' => List.mem_filter.mpr ⟨hr', hne⟩)
    have hdisj_g : ∀ ρ ∈ nestedInner, ∀ ρ' ∈ outerOf ρ, ρ' ∈ allRegs ∧ ρ' ∉ nestedInner := by
      intro ρ hρ ρ' hρ'
      have ha := (hni_all ρ hρ).1.1.1.1.1.1.1.1.1.1 ρ' hρ'
      simp only [List.contains_iff_mem] at ha
      exact ⟨ha.1, fun h'' => by
        dsimp only [nestedInner] at h''
        rw [List.contains_iff_mem.mpr h''] at ha
        cases ha.2⟩
    have hdisj_g' : ∀ ρ ∈ nestedInner, ∀ ρ' ∈ outerOf ρ, ρ' ∈ allRegs' ∧ ρ' ∉ nestedInner :=
      fun ρ hρ ρ' hρ' => ⟨List.mem_cons_of_mem _ (hdisj_g ρ hρ ρ' hρ').1, (hdisj_g ρ hρ ρ' hρ').2⟩
    have hp_fl : ∀ τ ∈ paramTys, flatInnerMutGen tps τ = true := fun τ hτ =>
      flatInnerMutGen_of_wellShaped himp allRegs' outerOf nestedInner hni_mem' hdisj_g'
        (hp_sh τ hτ) (Bool.eq_false_iff.mpr fun h => by
          have := hp_self τ hτ; simp [h] at this)
        (hp_regs' τ hτ) (fun r ρ hρ => List.mem_eraseDups.mpr (List.mem_append.mpr (Or.inl (List.mem_flatMap.mpr ⟨τ, hτ, hρ⟩))))
    have hr_fl : flatInnerMutGen tps retTy = true :=
      flatInnerMutGen_of_wellShaped himp allRegs' outerOf nestedInner hni_mem' hdisj_g'
        hr_sh hr_self hr_regs'
        (fun r ρ hρ => List.mem_eraseDups.mpr (List.mem_append.mpr (Or.inr hρ)))
    have ho_eq : ∀ r c, r ∈ allRegs → c ∈ mapRegion tps θ r → outerOf_c c = outerOf r := by
      intro r c hr hc
      have hmap_p : ∀ (ps : List GTy),
          (∀ τ ∈ ps, τ.nestedMutShapeOkGen tps = true) →
          (∀ τ ∈ ps, flatInnerMutGen tps τ = true) →
          (∀ τ ∈ ps, ∀ ρ ∈ τ.allExplicitRegions, ExplicitRegScoped tps θ ρ) →
          (∀ τ ∈ ps, ∀ r', τ.containsRegion tps r' = true → r' ∈ allRegs') →
          ((ps.map (substGTySym θ)).map (fun τ => ("" , τ))).flatMap
              (fun p => p.2.collectNestedOuterRegions c) =
            ps.flatMap (GTy.collectOuterOf r tps) := by
        intro ps hps_sh hps_fl hps_exp hps_regs
        induction ps with
        | nil => rfl
        | cons hd tl ih =>
          simp only [List.map_cons, List.flatMap_cons]
          rw [collectNestedOuterRegions_eq_collectOuterOf hval himp himp_none himp_uniq htp_uniq
              hall_sc' (List.mem_cons_of_mem _ hr) hc (hps_sh hd List.mem_cons_self) (hps_fl hd List.mem_cons_self)
              (hps_exp hd List.mem_cons_self) (hps_regs hd List.mem_cons_self),
            ih (fun x hx => hps_sh x (List.mem_cons_of_mem _ hx))
              (fun x hx => hps_fl x (List.mem_cons_of_mem _ hx))
              (fun x hx => hps_exp x (List.mem_cons_of_mem _ hx))
              (fun x hx => hps_regs x (List.mem_cons_of_mem _ hx))]
      dsimp only [outerOf_c, LLBCSharp.outerRegionsOfInnerTys, LLBCSharp.outerRegionsOfInner, outerOf]
      congr 1; congr 1
      · exact hmap_p paramTys hp_sh hp_fl hp_exp hp_regs'
      · exact collectNestedOuterRegions_eq_collectOuterOf hval himp himp_none himp_uniq htp_uniq
          hall_sc' (List.mem_cons_of_mem _ hr) hc hr_sh hr_fl hr_exp hr_regs'
    have himp_nd : (implicitRegsGen tps).Nodup :=
      (List.nodup_append.mp (of_decide_eq_true hall_nd)).2.1
    have hreg_c_nd : regions_c.Nodup :=
      flatMap_mapRegion_nodup hval himp_uniq htp_uniq himp_nd hnodupRegs hreg_disj
    have hni_c_nd : nestedInner_c.Nodup := hreg_c_nd.sublist (List.filter_sublist)
    have hpre_c : ∀ c ∈ nestedInner_c, ∃ r ∈ nestedInner, c ∈ mapRegion tps θ r := by
      intro c hc_ni
      dsimp only [nestedInner_c, LLBCSharp.nestedInnerRegionsOf] at hc_ni
      rw [List.mem_filter] at hc_ni
      obtain ⟨r, hr, hcr⟩ := List.mem_flatMap.mp hc_ni.1
      refine ⟨r, List.mem_filter.mpr ⟨hr, ?_⟩, hcr⟩
      have h' := hc_ni.2
      simp only [LLBCSharp.isNestedInnerRegion] at h'
      change !(outerOf_c c).isEmpty = true at h'
      rwa [ho_eq r c hr hcr] at h'
    have hself_c : LLBCSharp.hasSelfNestedMutTys paramTys_c retTy_c = false := by
      simp only [LLBCSharp.hasSelfNestedMutTys, LLBCSharp.hasSelfNestedMut, Bool.or_eq_false_iff,
        List.any_eq_false, List.mem_map]
      refine ⟨?_, ?_⟩
      · intro (_, τc) ⟨τc', hτc', heq⟩
        obtain ⟨τ, hτ, rfl⟩ := List.mem_map.mp hτc'
        have h' : τc = substGTySym θ τ := (Prod.ext_iff.mp heq).2.symm
        subst h'
        have hs := hasSelfNestedMutGen_subst hval himp himp_none himp_uniq
          (Bool.eq_false_iff.mpr fun h => by have := hp_self τ hτ; simp [h] at this)
          (hp_sh τ hτ) (hp_exp τ hτ)
        rw [hs]; exact Bool.false_ne_true
      · exact hasSelfNestedMutGen_subst hval himp himp_none himp_uniq hr_self hr_sh hr_exp
    have hns_p_c : paramTys_c.all LLBCSharp.Ty.noNestedMutInSum = true := by
      rw [List.all_eq_true]; intro τc hτc
      obtain ⟨τ, hτ, rfl⟩ := List.mem_map.mp hτc
      exact noNestedMutInSumGen_subst hval himp htvar_ns (hp_sh τ hτ) (hp_fl τ hτ) (hp_ns τ hτ)
    have hns_r_c : retTy_c.noNestedMutInSum = true :=
      noNestedMutInSumGen_subst hval himp htvar_ns hr_sh hr_fl hr_ns
    have hexp_outer : ∀ r ∈ nestedInner, ∀ ρ' ∈ outerOf r, ExplicitRegScoped tps θ ρ' := by
      intro r hr ρ' hρ'
      simp only [outerOf, List.mem_eraseDups, List.mem_append, List.mem_flatMap] at hρ'
      rcases hρ' with ⟨τ, hτ, hm⟩ | hm
      · exact hp_exp τ hτ ρ' (mem_collectOuterOf_imp_explicit τ hm)
      · exact hr_exp ρ' (mem_collectOuterOf_imp_explicit retTy hm)
    have helem_c : ∀ ρ', regions_c.contains ρ' = decide (ρ' ∈ regions_c) := fun ρ' => by
      by_cases h' : ρ' ∈ regions_c <;> simp [h']
    have hni_c_all_1 : ∀ c ∈ nestedInner_c,
        (outerOf_c c).all (fun ρ' => regions_c.contains ρ' && !nestedInner_c.contains ρ') = true ∧
        (outerOf_c c).length ≤ 1 ∧
        ((outerOf_c c).filter (fun ρ' => regions_c.contains ρ')).flatMap
          (LLBCSharp.outerChildDataTysSig regions_c paramTys_c retTy_c) == retTy_c.nestedMutInnerDataTysAt c ∧
        paramTys_c.all (LLBCSharp.Ty.nestedParamInnerClean c) = true ∧
        ((paramTys_c.flatMap (LLBCSharp.Ty.nestedMutInnerDataTysAt c)).isEmpty ||
          paramTys_c.all (fun τ => !τ.mayEmitDirectMutProj c)) = true ∧
        ((retTy_c.nestedMutInnerDataTysAt c).isEmpty || !retTy_c.mayEmitDirectMutProj c) = true := by
      intro c hc_ni
      obtain ⟨r, hr, hcr⟩ := hpre_c c hc_ni
      have hr_all : r ∈ allRegs := (List.mem_filter.mp hr).1
      have hrow := hni_all r hr
      have hoeq := ho_eq r c hr_all hcr
      have hsub1 : (outerOf_c c).all (fun ρ' => regions_c.contains ρ' && !nestedInner_c.contains ρ') = true := by
        rw [List.all_eq_true, hoeq]; intro ρ' hρ'
        have hsc := hexp_outer r hr ρ' hρ'
        have h1 := (hdisj_g r hr ρ' hρ')
        have hmem_c : ρ' ∈ regions_c := List.mem_flatMap.mpr ⟨ρ', h1.1, by rw [hsc.mapRegion_eq]; exact List.mem_singleton.mpr rfl⟩
        have hnmem_c : ρ' ∉ nestedInner_c := by
          intro hni'
          dsimp only [nestedInner_c, LLBCSharp.nestedInnerRegionsOf] at hni'
          rw [List.mem_filter] at hni'
          have h' : !(outerOf_c ρ').isEmpty = true := hni'.2
          rw [ho_eq ρ' ρ' h1.1 (by rw [hsc.mapRegion_eq]; exact List.mem_singleton.mpr rfl)] at h'
          exact h1.2 (List.mem_filter.mpr ⟨h1.1, h'⟩)
        simp [hmem_c, hnmem_c]
      have hlen1 : (outerOf_c c).length ≤ 1 := by
        rw [hoeq]; exact of_decide_eq_true hrow.1.1.1.1.1.2
      have hclean_p : paramTys_c.all (LLBCSharp.Ty.nestedParamInnerClean c) = true := by
        rw [List.all_eq_true]; intro τc hτc
        obtain ⟨τ, hτ, rfl⟩ := List.mem_map.mp hτc
        exact nestedParamInnerCleanGen_subst hval himp himp_none himp_uniq htp_uniq htvar_ns hreg_disj'
          (List.mem_cons_of_mem _ hr_all) hcr
          (hp_sh τ hτ) (hp_fl τ hτ) (hp_exp τ hτ) (hp_regs_sig τ hτ) (hrow.1.1.1.1.1.1.1.1.2 τ hτ)
      have hdir_p : ((paramTys_c.flatMap (LLBCSharp.Ty.nestedMutInnerDataTysAt c)).isEmpty ||
          paramTys_c.all (fun τ => !τ.mayEmitDirectMutProj c)) = true := by
        cases hep : (paramTys_c.flatMap (LLBCSharp.Ty.nestedMutInnerDataTysAt c)).isEmpty
        · apply Bool.or_eq_true_iff.mpr; right; rw [List.all_eq_true]; intro τc hτc
          obtain ⟨τ, hτ, rfl⟩ := List.mem_map.mp hτc
          rw [Bool.eq_false_iff, ne_eq, List.isEmpty_iff] at hep
          obtain ⟨x, hx⟩ := List.exists_mem_of_ne_nil _ hep
          obtain ⟨τc0, hτc0, hmem_x⟩ := List.mem_flatMap.mp hx
          obtain ⟨τ0, hτ0, rfl⟩ := List.mem_map.mp hτc0
          have hne0 : (LLBCSharp.Ty.nestedMutInnerDataTysAt c (substGTySym θ τ0)).isEmpty = false := by
            cases he0 : (LLBCSharp.Ty.nestedMutInnerDataTysAt c (substGTySym θ τ0)).isEmpty
            · rfl
            · rw [List.isEmpty_iff] at he0; rw [he0] at hmem_x; cases hmem_x
          have hg0 := nestedMutInnerDataTys_imp_gen hval himp himp_none himp_uniq htp_uniq hreg_disj'
            (List.mem_cons_of_mem _ hr_all) hcr
            (hp_sh τ0 hτ0) (hp_fl τ0 hτ0) (hp_exp τ0 hτ0) (hp_regs_sig τ0 hτ0) hne0
          have hep_g : (paramTys.flatMap (GTy.nestedMutInnerDataTysGen tps r)).isEmpty = false := by
            rw [Bool.eq_false_iff, ne_eq, List.isEmpty_iff]; intro hem
            have h0 : τ0.nestedMutInnerDataTysGen tps r = [] := by
              rw [List.eq_nil_iff_forall_not_mem]; intro y hy
              have hm := List.mem_flatMap.mpr ⟨τ0, hτ0, hy⟩
              rw [hem] at hm; cases hm
            rw [h0] at hg0; cases hg0
          have hnd_g : (paramTys.all (fun τ => !τ.mayEmitDirectMutProjGen tps r)) = true := by
            rcases Bool.or_eq_true_iff.mp hrow.1.1.1.1.1.1.1.2 with h1 | h2
            · rw [hep_g] at h1; cases h1
            · exact h2
          rw [List.all_eq_true] at hnd_g
          have hnd_τ := hnd_g τ hτ
          simp only [Bool.not_eq_true'] at hnd_τ ⊢
          cases hm : (substGTySym θ τ).mayEmitDirectMutProj c
          · rfl
          · exact absurd (mayEmitDirectMutProjGen_imp hval himp himp_none himp_uniq htp_uniq hreg_disj'
              (List.mem_cons_of_mem _ hr_all) hcr
              (hp_sh τ hτ) (hp_exp τ hτ) (hp_regs_sig τ hτ) hm) (by rw [hnd_τ]; decide)
        · exact Bool.or_eq_true_iff.mpr (Or.inl rfl)
      have hdir_r : ((retTy_c.nestedMutInnerDataTysAt c).isEmpty || !retTy_c.mayEmitDirectMutProj c) = true := by
        cases hep : (retTy_c.nestedMutInnerDataTysAt c).isEmpty
        · apply Bool.or_eq_true_iff.mpr; right
          have hg0 := nestedMutInnerDataTys_imp_gen hval himp himp_none himp_uniq htp_uniq hreg_disj'
            (List.mem_cons_of_mem _ hr_all) hcr
            hr_sh hr_fl hr_exp hr_regs_sig hep
          have hnd_g : retTy.mayEmitDirectMutProjGen tps r = false := by
            rcases Bool.or_eq_true_iff.mp hrow.1.1.1.1.1.1.2 with h1 | h2
            · rw [hg0] at h1; cases h1
            · simp only [Bool.not_eq_true'] at h2; exact h2
          simp only [Bool.not_eq_true']
          cases hm : retTy_c.mayEmitDirectMutProj c
          · rfl
          · exact absurd (mayEmitDirectMutProjGen_imp hval himp himp_none himp_uniq htp_uniq hreg_disj'
              (List.mem_cons_of_mem _ hr_all) hcr
              hr_sh hr_exp hr_regs_sig hm) (by rw [hnd_g]; decide)
        · exact Bool.or_eq_true_iff.mpr (Or.inl rfl)
      have heq_child : ((outerOf_c c).filter (fun ρ' => regions_c.contains ρ')).flatMap
          (LLBCSharp.outerChildDataTysSig regions_c paramTys_c retTy_c) == retTy_c.nestedMutInnerDataTysAt c := by
        rw [beq_iff_eq]
        have hne_o : outerOf_c c ≠ [] := by
          have h' := (List.mem_filter.mp hc_ni).2
          dsimp only [LLBCSharp.isNestedInnerRegion] at h'
          rw [Bool.not_eq_true', List.isEmpty_eq_false_iff] at h'
          exact h'
        obtain ⟨ρ_out, tail_o, ho_cons⟩ := List.exists_cons_of_ne_nil hne_o
        have htail_nil : tail_o = [] := by
          have hlen' := hlen1; rw [ho_cons, List.length_cons] at hlen'
          exact List.eq_nil_of_length_eq_zero (by omega)
        subst htail_nil
        have hρ_out_mem : ρ_out ∈ outerOf r := by rw [← hoeq, ho_cons]; exact List.mem_cons_self
        have hρ_out_sc := hexp_outer r hr ρ_out hρ_out_mem
        have hρ_out_all : ρ_out ∈ allRegs := (hdisj_g r hr ρ_out hρ_out_mem).1
        have hρ_out_rc : regions_c.contains ρ_out = true :=
          List.contains_iff_mem.mpr (List.mem_flatMap.mpr ⟨ρ_out, hρ_out_all,
            by rw [hρ_out_sc.mapRegion_eq]; exact List.mem_singleton.mpr rfl⟩)
        simp only [ho_cons, List.filter_cons, hρ_out_rc, ↓reduceIte, List.filter_nil, List.flatMap_cons,
          List.flatMap_nil, List.append_nil]
        dsimp only [LLBCSharp.outerChildDataTysSig]
        change (nestedInner_c.filter (fun c_in => (outerOf_c c_in).contains ρ_out)).flatMap
            (fun c_in => retTy_c.nestedMutInnerDataTysForOuter ρ_out c_in) = retTy_c.nestedMutInnerDataTysAt c
        have hc_in_filt : c ∈ nestedInner_c.filter (fun c_in => (outerOf_c c_in).contains ρ_out) :=
          List.mem_filter.mpr ⟨hc_ni, by rw [ho_cons]; simp⟩
        have hnd_filt : (nestedInner_c.filter (fun c_in => (outerOf_c c_in).contains ρ_out)).Nodup :=
          hni_c_nd.sublist (List.filter_sublist)
        have hothers_nil : ∀ c_in ∈ nestedInner_c.filter (fun c_in => (outerOf_c c_in).contains ρ_out),
            c_in ≠ c → retTy_c.nestedMutInnerDataTysForOuter ρ_out c_in = [] := by
          intro c_in hcin hne_c
          rw [List.mem_filter] at hcin
          obtain ⟨r_in, hr_in, hcr_in⟩ := hpre_c c_in hcin.1
          have hr_in_all : r_in ∈ allRegs := (List.mem_filter.mp hr_in).1
          have hne_r : r_in ≠ r := fun heq => by
            subst heq
            have : c_in = c := by
              have hc1 := hcr_in; have hc2 := hcr
              rcases List.mem_append.mp hr_all with hex | him
              · rw [(hreg_disj r_in hex).mapRegion_eq, List.mem_singleton] at hc1 hc2; exact hc1.trans hc2.symm
              · obtain ⟨tp, htp, _, himp_r⟩ := mem_implicitRegsGen_iff.mp him
                rw [mapRegion_of_tvar himp_uniq htp himp_r] at hc1 hc2
                have hlen_le := (hval tp htp).2.2.2.2.1
                have hlen_eq : (substGTySym θ (.tvar tp.id)).allRegions.length ≤ 1 := by
                  simpa [substGTySym, substGTy, toSymbolicTy_allRegions_eq_llbc] using hlen_le
                cases hregs_l : (substGTySym θ (.tvar tp.id)).allRegions with
                | nil => rw [hregs_l] at hc1; cases hc1
                | cons a l =>
                  cases l with
                  | nil => rw [hregs_l, List.mem_singleton] at hc1 hc2; exact hc1.trans hc2.symm
                  | cons b l => rw [hregs_l] at hlen_eq; simp at hlen_eq
            exact hne_c this
          have hr_in_filt : r_in ∈ nestedInner.filter (fun r' => (outerOf r').contains ρ_out) := by
            rw [List.mem_filter]
            refine ⟨hr_in, ?_⟩
            rw [← ho_eq r_in c_in hr_in_all hcr_in]; exact hcin.2
          have hr_filt : r ∈ nestedInner.filter (fun r' => (outerOf r').contains ρ_out) :=
            List.mem_filter.mpr ⟨hr, by rw [← hoeq, ho_cons]; exact List.contains_iff_mem.mpr List.mem_cons_self⟩
          have hrow_eq := hrow.1.1.1.1.1.1.1.1.1.2
          have ho_r : outerOf r = [ρ_out] := by rw [← hoeq, ho_cons]
          have ho_r_unfold := ho_r
          dsimp only [outerOf] at ho_r_unfold
          have hρ_out_all_b : (regions ++ implicitRegsGen tps).contains ρ_out = true := List.contains_iff_mem.mpr hρ_out_all
          dsimp only [implicitRegsGen] at hρ_out_all_b
          simp only [ho_r_unfold, List.filter_cons, hρ_out_all_b, ↓reduceIte, List.filter_nil, List.flatMap_cons,
            List.flatMap_nil, List.append_nil] at hrow_eq
          have hlen_sum := flatMap_two_distinct_length_le
            (fun r' => retTy.nestedMutInnerDataTysForOuterGen tps ρ_out r') r_in r hne_r
            (nestedInner.filter (fun r' => (outerOf r').contains ρ_out))
            (((of_decide_eq_true hall_nd).sublist List.filter_sublist).sublist List.filter_sublist) hr_in_filt hr_filt
          rw [hrow_eq] at hlen_sum
          have hself_eq : retTy.nestedMutInnerDataTysForOuterGen tps ρ_out r = retTy.nestedMutInnerDataTysGen tps r :=
            gen_nestedMutInnerDataTysForOuter_eq_at ρ_out r hr_self
              (fun ρ' hρ' => by
                have hm : ρ' ∈ outerOf r := List.mem_eraseDups.mpr (List.mem_append.mpr (Or.inr hρ'))
                rw [ho_r, List.mem_singleton] at hm; exact hm)
          rw [hself_eq] at hlen_sum
          have hlen_zero : (retTy.nestedMutInnerDataTysForOuterGen tps ρ_out r_in).length = 0 := by omega
          have hgen_nil : retTy.nestedMutInnerDataTysForOuterGen tps ρ_out r_in = [] :=
            List.eq_nil_of_length_eq_zero hlen_zero
          exact nestedMutInnerDataTysForOuter_imp_gen hval himp himp_none himp_uniq htp_uniq hreg_disj'
            (List.mem_cons_of_mem _ hr_in_all) hcr_in hr_sh hr_fl hr_exp hr_regs_sig hgen_nil
        rw [flatMap_eq_single_of_nodup _ c _ hnd_filt hc_in_filt hothers_nil]
        exact llbc_nestedMutInnerDataTysForOuter_eq_at ρ_out c
          (hasSelfNestedMutGen_subst hval himp himp_none himp_uniq hr_self hr_sh hr_exp)
          (fun ρ' hρ' => by
            have hm : ρ' ∈ outerOf_c c := List.mem_eraseDups.mpr (List.mem_append.mpr (Or.inr hρ'))
            rw [ho_cons, List.mem_singleton] at hm; exact hm)
      exact ⟨hsub1, hlen1, heq_child, hclean_p, hdir_p, hdir_r⟩
    have hret_c : LLBCSharp.retNestedChildMatchesErase regions_c paramTys_c retTy_c = true := by
      dsimp only [LLBCSharp.retNestedChildMatchesErase]
      rw [List.all_eq_true]; intro c hc_ni
      obtain ⟨r, hr, hcr⟩ := hpre_c c hc_ni
      have hr_all : r ∈ allRegs := (List.mem_filter.mp hr).1
      have hrow := hni_all r hr
      have hoeq := ho_eq r c hr_all hcr
      have hlen_o : (outerOf_c c).length ≤ 1 := by rw [hoeq]; exact of_decide_eq_true hrow.1.1.1.1.1.2
      have hlen_act : ((outerOf_c c).filter (fun ρ' =>
          regions_c.contains ρ' && !(retTy_c.nestedMutInnerDataTysForOuter ρ' c).isEmpty)).length ≤ 1 :=
        Nat.le_trans (List.length_filter_le _ _) hlen_o
      have hnp_u : paramTys_c.all (LLBCSharp.Ty.noNestedMutUnderRegion c) = true := by
        rw [List.all_eq_true]; intro τc hτc
        obtain ⟨τ, hτ, rfl⟩ := List.mem_map.mp hτc
        exact noNestedMutUnderRegionGen_subst hval himp_uniq htp_uniq hreg_disj hr_all hcr
          (hp_sh τ hτ) (hp_exp τ hτ) (hrow.1.1.1.2 τ hτ)
      have hce_r : retTy_c.nestedChildEraseOk c = true :=
        nestedChildEraseOkGen_subst hval himp himp_none himp_uniq htp_uniq hreg_disj'
          (List.mem_cons_of_mem _ hr_all) hcr
          hr_sh hr_fl hr_self hr_proj hr_exp hr_regs_sig
          (fun tp htp hnb himp_r hne => htvar_er tp htp hnb r himp_r hne c (by
            have hcr' := hcr
            rw [mapRegion_of_tvar himp_uniq htp himp_r] at hcr'
            exact hcr'))
      have hnr_u : retTy_c.noNestedMutUnderRegion c = true :=
        noNestedMutUnderRegionGen_subst hval himp_uniq htp_uniq hreg_disj hr_all hcr
          hr_sh hr_exp hrow.1.2
      have hrcp : retTy_c.nestedRetChildPairs c ==
          ((outerOf_c c).filter (fun ρ' => regions_c.contains ρ')).flatMap
            (fun ρ' => (retTy_c.nestedMutInnerDataTysForOuter ρ' c).map fun dty => (ρ', dty)) := by
        rw [beq_iff_eq]
        have hne_o : outerOf_c c ≠ [] := by
          have h' := (List.mem_filter.mp hc_ni).2
          dsimp only [LLBCSharp.isNestedInnerRegion] at h'
          rw [Bool.not_eq_true', List.isEmpty_eq_false_iff] at h'
          exact h'
        obtain ⟨ρ_out, tail_o, ho_cons⟩ := List.exists_cons_of_ne_nil hne_o
        have htail_nil : tail_o = [] := List.eq_nil_of_length_eq_zero (by rw [ho_cons, List.length_cons] at hlen_o; omega)
        subst htail_nil
        have hρ_out_mem : ρ_out ∈ outerOf r := by rw [← hoeq, ho_cons]; exact List.mem_cons_self
        have hρ_out_sc := hexp_outer r hr ρ_out hρ_out_mem
        have hρ_out_rc : regions_c.contains ρ_out = true :=
          List.contains_iff_mem.mpr (List.mem_flatMap.mpr ⟨ρ_out, (hdisj_g r hr ρ_out hρ_out_mem).1,
            by rw [hρ_out_sc.mapRegion_eq]; exact List.mem_singleton.mpr rfl⟩)
        simp only [ho_cons, List.filter_cons, hρ_out_rc, ↓reduceIte, List.filter_nil, List.flatMap_cons,
          List.flatMap_nil, List.append_nil]
        exact llbc_nestedRetChildPairs_eq_forOuter ρ_out c
          (hasSelfNestedMutGen_subst hval himp himp_none himp_uniq hr_self hr_sh hr_exp) hce_r
          (fun ρ' hρ' => by
            have hm : ρ' ∈ outerOf_c c := List.mem_eraseDups.mpr (List.mem_append.mpr (Or.inr hρ'))
            rw [ho_cons, List.mem_singleton] at hm; exact hm)
      rw [beq_iff_eq] at hrcp
      simp only [helem_c] at hlen_act hrcp
      dsimp only [outerOf_c] at hlen_act hrcp
      simp [hlen_act, hnp_u, hce_r, hnr_u, hrcp]
    dsimp only [regions_c, allRegs, paramTys_c, retTy_c] at hreg_c_nd hself_c hns_p_c hns_r_c hret_c
    simp only [Bool.false_eq_true, ↓reduceIte]
    rw [Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true,
      beq_iff_eq]
    refine ⟨⟨⟨⟨⟨decide_eq_true hreg_c_nd, hself_c⟩, hns_p_c⟩, hns_r_c⟩, ?_⟩, hret_c⟩
    rw [List.all_eq_true]; intro c hc_ni
    have hc_ni' : c ∈ nestedInner_c := hc_ni
    obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hni_c_all_1 c hc_ni'
    dsimp only [regions_c, allRegs, paramTys_c, retTy_c, outerOf_c, nestedInner_c] at h1 h2 h3 h4 h5 h6
    simp only [Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨⟨⟨⟨⟨h1, h3⟩, h4⟩, h5⟩, h6⟩, h2⟩

/-! ## Section 4: `nestedArgMutOrderOkGen` → `LLBCSharp.nestedArgMutOrderOk` -/

private theorem llbcHasBorrows_false_imp_subHas_false (c : LLBC.RegionVar) :
    ∀ (τ_c : LLBCSharp.Ty) (v_c : LLBCSharp.Val),
      τ_c.hasBorrows = false →
      LLBCSharp.subHasConcreteMutAt c v_c τ_c = false ∧ LLBCSharp.subHasSymMutAt c v_c τ_c = false
  | τ_c, v_c, h => by
    cases v_c with
    | pair v₀ v₁ =>
      cases τ_c with
      | pair τ₀ τ₁ =>
        simp only [LLBCSharp.Ty.hasBorrows, Bool.or_eq_false_iff] at h
        have i₀ := llbcHasBorrows_false_imp_subHas_false c τ₀ v₀ h.1
        have i₁ := llbcHasBorrows_false_imp_subHas_false c τ₁ v₁ h.2
        simp [LLBCSharp.subHasConcreteMutAt, LLBCSharp.subHasSymMutAt, i₀.1, i₁.1, i₀.2, i₁.2]
      | _ =>
        have hg := llbcHasMutBorrows_false_giveBack_none c _ (llbcHasBorrows_false_imp_hasMutBorrows_false h)
        simp [LLBCSharp.subHasConcreteMutAt, LLBCSharp.subHasSymMutAt, hg]
    | symB _ _ =>
      have hg := llbcHasMutBorrows_false_giveBack_none c τ_c (llbcHasBorrows_false_imp_hasMutBorrows_false h)
      simp [LLBCSharp.subHasConcreteMutAt, LLBCSharp.subHasSymMutAt, hg]
    | _ =>
      have hg := llbcHasMutBorrows_false_giveBack_none c τ_c (llbcHasBorrows_false_imp_hasMutBorrows_false h)
      simp [LLBCSharp.subHasConcreteMutAt, LLBCSharp.subHasSymMutAt, hg]

private theorem llbcHasBorrows_false_imp_valHasNested_false (c : LLBC.RegionVar) :
    ∀ (τ_c : LLBCSharp.Ty) (v_c : LLBCSharp.Val),
      τ_c.hasBorrows = false →
      LLBCSharp.valHasConcreteNestedMutAt c v_c τ_c = false ∧
      LLBCSharp.valHasSymNestedMutAt c v_c τ_c = false ∧
      LLBCSharp.nestedArgMutOrderAux c v_c τ_c = true
  | τ_c, v_c, h => by
    cases v_c with
    | pair v₀ v₁ =>
      cases τ_c with
      | pair τ₀ τ₁ =>
        simp only [LLBCSharp.Ty.hasBorrows, Bool.or_eq_false_iff] at h
        have i₀ := llbcHasBorrows_false_imp_valHasNested_false c τ₀ v₀ h.1
        have i₁ := llbcHasBorrows_false_imp_valHasNested_false c τ₁ v₁ h.2
        simp [LLBCSharp.valHasConcreteNestedMutAt, LLBCSharp.valHasSymNestedMutAt,
          LLBCSharp.nestedArgMutOrderAux, i₀.1, i₁.1, i₀.2.1, i₁.2.1, i₀.2.2, i₁.2.2]
      | _ => simp [LLBCSharp.valHasConcreteNestedMutAt, LLBCSharp.valHasSymNestedMutAt,
          LLBCSharp.nestedArgMutOrderAux]
    | borrowMut _ _ =>
      cases τ_c with
      | refMut _ _ => cases h
      | _ => simp [LLBCSharp.valHasConcreteNestedMutAt, LLBCSharp.valHasSymNestedMutAt,
          LLBCSharp.nestedArgMutOrderAux]
    | _ => simp [LLBCSharp.valHasConcreteNestedMutAt, LLBCSharp.valHasSymNestedMutAt,
        LLBCSharp.nestedArgMutOrderAux]

private theorem llbcTy_toSymbolicTy_hasBorrows :
    ∀ (τ : LLBC.Ty), (LLBCSharp.toSymbolicTy τ).hasBorrows = τ.hasBorrows
  | .bool | .int | .unit | .ref _ _ | .refMut _ _ | .adt _ => rfl
  | .pair a b | .sum a b => by
    simp [LLBCSharp.toSymbolicTy, LLBCSharp.Ty.hasBorrows, LLBC.Ty.hasBorrows,
      llbcTy_toSymbolicTy_hasBorrows a, llbcTy_toSymbolicTy_hasBorrows b]
  | .rawPtr a | .unsafeCell a => by
    simp [LLBCSharp.toSymbolicTy, LLBCSharp.Ty.hasBorrows, LLBC.Ty.hasBorrows,
      llbcTy_toSymbolicTy_hasBorrows a]

private theorem eqUpToRegionsList_subst_hasBorrows {θ : TySubst} :
    ∀ {l₁ l₂ : GTyList}, l₁.eqUpToRegions l₂ = true →
      (substGTyList θ l₁).hasBorrows = (substGTyList θ l₂).hasBorrows
  | .nil, .nil, _ => rfl
  | .cons a₁ l₁, .cons a₂ l₂, h => by
    simp only [GTyList.eqUpToRegions, Bool.and_eq_true] at h
    have ha : (substGTy θ a₁).hasBorrows = (substGTy θ a₂).hasBorrows := by
      rw [← llbcTy_toSymbolicTy_hasBorrows, ← llbcTy_toSymbolicTy_hasBorrows]
      exact eqUpToRegions_subst_hasBorrows h.1
    simp [substGTyList, LLBC.TyList.hasBorrows, ha, eqUpToRegionsList_subst_hasBorrows h.2]
  | .nil, .cons _ _, h | .cons _ _, .nil, h => by cases h
where
  eqUpToRegions_subst_hasBorrows :
      ∀ {τ₁ τ₂ : GTy}, τ₁.eqUpToRegions τ₂ = true →
        (substGTySym θ τ₁).hasBorrows = (substGTySym θ τ₂).hasBorrows
    | .bool, .bool, _ => rfl
    | .int, .int, _ => rfl
    | .unit, .unit, _ => rfl
    | .ref _ _, .ref _ _, _ => rfl
    | .refMut _ _, .refMut _ _, _ => rfl
    | .pair a₁ b₁, .pair a₂ b₂, h => by
      simp only [GTy.eqUpToRegions, Bool.and_eq_true] at h
      simp [substGTySym_pair, LLBCSharp.Ty.hasBorrows,
        eqUpToRegions_subst_hasBorrows h.1, eqUpToRegions_subst_hasBorrows h.2]
    | .sum a₁ b₁, .sum a₂ b₂, h => by
      simp only [GTy.eqUpToRegions, Bool.and_eq_true] at h
      simp [substGTySym_sum, LLBCSharp.Ty.hasBorrows,
        eqUpToRegions_subst_hasBorrows h.1, eqUpToRegions_subst_hasBorrows h.2]
    | .rawPtr _, .rawPtr _, _ => by
      simp [substGTySym_rawPtr, LLBCSharp.Ty.hasBorrows]
    | .unsafeCell a₁, .unsafeCell a₂, h => by
      simp only [GTy.eqUpToRegions] at h
      simp [substGTySym_unsafeCell, LLBCSharp.Ty.hasBorrows, eqUpToRegions_subst_hasBorrows h]
    | .adt s₁, .adt s₂, h => by
      cases s₁ with | mk nm₁ args₁ sz₁ m₁ fr₁ se₁ sy₁ cp₁ rs₁ bms₁ =>
      cases s₂ with | mk nm₂ args₂ sz₂ m₂ fr₂ se₂ sy₂ cp₂ rs₂ bms₂ =>
      simp only [GTy.eqUpToRegions, GAdtSpec.eqUpToRegions, Bool.and_eq_true, beq_iff_eq] at h
      have hsf₁ := substGAdtSpec_fields θ ⟨nm₁, args₁, sz₁, m₁, fr₁, se₁, sy₁, cp₁, rs₁, bms₁⟩
      have hsf₂ := substGAdtSpec_fields θ ⟨nm₂, args₂, sz₂, m₂, fr₂, se₂, sy₂, cp₂, rs₂, bms₂⟩
      dsimp only [substGTySym, substGTy, LLBCSharp.toSymbolicTy, LLBCSharp.Ty.hasBorrows]
      rw [LLBC.AdtSpec.hasBorrows_eq, LLBC.AdtSpec.hasBorrows_eq, hsf₁.1, hsf₂.1, hsf₁.2, hsf₂.2]
      dsimp only [GAdtSpec.regionArgs, GAdtSpec.typeArgs]
      have hlen : rs₁.isEmpty = rs₂.isEmpty := by
        cases rs₁ <;> cases rs₂ <;> simp at h ⊢
      rw [hlen, eqUpToRegionsList_subst_hasBorrows h.1.1.1.1.1.1.1.1.2]
    | .tvar α, .tvar β, h => by
      simp only [GTy.eqUpToRegions, beq_iff_eq] at h
      subst h; rfl
    | .bool, .int, h | .bool, .unit, h | .bool, .pair _ _, h | .bool, .sum _ _, h
    | .bool, .ref _ _, h | .bool, .refMut _ _, h | .bool, .rawPtr _, h | .bool, .unsafeCell _, h
    | .bool, .adt _, h | .bool, .tvar _, h
    | .int, .bool, h | .int, .unit, h | .int, .pair _ _, h | .int, .sum _ _, h
    | .int, .ref _ _, h | .int, .refMut _ _, h | .int, .rawPtr _, h | .int, .unsafeCell _, h
    | .int, .adt _, h | .int, .tvar _, h
    | .unit, .bool, h | .unit, .int, h | .unit, .pair _ _, h | .unit, .sum _ _, h
    | .unit, .ref _ _, h | .unit, .refMut _ _, h | .unit, .rawPtr _, h | .unit, .unsafeCell _, h
    | .unit, .adt _, h | .unit, .tvar _, h
    | .pair _ _, .bool, h | .pair _ _, .int, h | .pair _ _, .unit, h | .pair _ _, .sum _ _, h
    | .pair _ _, .ref _ _, h | .pair _ _, .refMut _ _, h | .pair _ _, .rawPtr _, h | .pair _ _, .unsafeCell _, h
    | .pair _ _, .adt _, h | .pair _ _, .tvar _, h
    | .sum _ _, .bool, h | .sum _ _, .int, h | .sum _ _, .unit, h | .sum _ _, .pair _ _, h
    | .sum _ _, .ref _ _, h | .sum _ _, .refMut _ _, h | .sum _ _, .rawPtr _, h | .sum _ _, .unsafeCell _, h
    | .sum _ _, .adt _, h | .sum _ _, .tvar _, h
    | .ref _ _, .bool, h | .ref _ _, .int, h | .ref _ _, .unit, h | .ref _ _, .pair _ _, h
    | .ref _ _, .sum _ _, h | .ref _ _, .refMut _ _, h | .ref _ _, .rawPtr _, h | .ref _ _, .unsafeCell _, h
    | .ref _ _, .adt _, h | .ref _ _, .tvar _, h
    | .refMut _ _, .bool, h | .refMut _ _, .int, h | .refMut _ _, .unit, h | .refMut _ _, .pair _ _, h
    | .refMut _ _, .sum _ _, h | .refMut _ _, .ref _ _, h | .refMut _ _, .rawPtr _, h | .refMut _ _, .unsafeCell _, h
    | .refMut _ _, .adt _, h | .refMut _ _, .tvar _, h
    | .rawPtr _, .bool, h | .rawPtr _, .int, h | .rawPtr _, .unit, h | .rawPtr _, .pair _ _, h
    | .rawPtr _, .sum _ _, h | .rawPtr _, .ref _ _, h | .rawPtr _, .refMut _ _, h | .rawPtr _, .unsafeCell _, h
    | .rawPtr _, .adt _, h | .rawPtr _, .tvar _, h
    | .unsafeCell _, .bool, h | .unsafeCell _, .int, h | .unsafeCell _, .unit, h | .unsafeCell _, .pair _ _, h
    | .unsafeCell _, .sum _ _, h | .unsafeCell _, .ref _ _, h | .unsafeCell _, .refMut _ _, h | .unsafeCell _, .rawPtr _, h
    | .unsafeCell _, .adt _, h | .unsafeCell _, .tvar _, h
    | .adt _, .bool, h | .adt _, .int, h | .adt _, .unit, h | .adt _, .pair _ _, h
    | .adt _, .sum _ _, h | .adt _, .ref _ _, h | .adt _, .refMut _ _, h | .adt _, .rawPtr _, h
    | .adt _, .unsafeCell _, h | .adt _, .tvar _, h
    | .tvar _, .bool, h | .tvar _, .int, h | .tvar _, .unit, h | .tvar _, .pair _ _, h
    | .tvar _, .sum _ _, h | .tvar _, .ref _ _, h | .tvar _, .refMut _ _, h | .tvar _, .rawPtr _, h
    | .tvar _, .unsafeCell _, h | .tvar _, .adt _, h => by cases h

private theorem subHasConcreteMutAt_imp {tps : List TyParamDecl} {fnRegs : List LLBC.RegionVar}
    {θ : TySubst} (hval : ValidTySubst tps fnRegs θ)
    (himp : ∀ tp ∈ tps, tp.noBorrows = false → ∃ r_tp, tp.implicitRegion = some r_tp)
    (himp_uniq : ∀ tp ∈ tps, ∀ tp' ∈ tps, tp'.id ≠ tp.id →
      tp.implicitRegion.isSome → tp'.implicitRegion ≠ tp.implicitRegion)
    (htp_uniq : ∀ tp₁ ∈ tps, ∀ tp₂ ∈ tps, tp₁.id = tp₂.id → tp₁.implicitRegion = tp₂.implicitRegion)
    {sigRegs : List LLBC.RegionVar} (hreg_disj : ∀ r ∈ sigRegs, ExplicitRegScoped tps θ r)
    {r c : LLBC.RegionVar} (hr : r ∈ sigRegs ++ implicitRegsGen tps) (hc : c ∈ mapRegion tps θ r)
    {Ω : GState} :
    ∀ {allowAny : Bool} {v : GVal} {τ : GTy},
      WellTypedArgGen tps Ω (sigRegs ++ implicitRegsGen tps) allowAny v τ →
      (∀ ρ ∈ τ.allExplicitRegions, ExplicitRegScoped tps θ ρ) →
      LLBCSharp.subHasConcreteMutAt c (substGVal θ v) (substGTySym θ τ) = true →
      subHasConcreteMutGen tps r v τ = true := by
  intro allowAny v τ hw
  induction hw with
  | @symbolic _ v τ hnoBor _ _ _ =>
    intro _ hsub
    have hnb := substGTySym_hasBorrows_false_of_hasBorrowsOf_false hval hnoBor
    have h0 := (llbcHasBorrows_false_imp_subHas_false c (substGTySym θ τ) (substGVal θ v) hnb).1
    rw [h0] at hsub; cases hsub
  | pair _ _ ih₀ ih₁ =>
    intro hexp hsub
    simp only [GTy.allExplicitRegions, List.mem_append] at hexp
    dsimp only [substGVal, substGValWith] at hsub
    simp only [substGTySym_pair, LLBCSharp.subHasConcreteMutAt, Bool.or_eq_true] at hsub
    simp only [subHasConcreteMutGen, Bool.or_eq_true]
    rcases hsub with h | h
    · exact Or.inl (ih₀ (fun ρ hρ => hexp ρ (Or.inl hρ)) h)
    · exact Or.inr (ih₁ (fun ρ hρ => hexp ρ (Or.inr hρ)) h)
  | @sumLeft _ _ _ τ₀ τ₁ _ _ _ | @sumRight _ _ _ τ₀ τ₁ _ _ _ =>
    intro hexp hsub
    dsimp only [substGVal, substGValWith] at hsub
    simp only [substGTySym_sum, LLBCSharp.subHasConcreteMutAt] at hsub
    exact giveBackDataTy_isSome_imp_gen hval himp himp_uniq htp_uniq hreg_disj hr hc (.sum τ₀ τ₁)
      (by simpa [substGTySym_sum] using hsub) hexp
  | shared _ _ _ _ _ _ | staticShared _ _ _ _ _ _ _ _ _ _ _ =>
    intro _ hsub
    dsimp only [substGVal, substGValWith] at hsub
    simp only [substGTySym_ref, LLBCSharp.subHasConcreteMutAt, LLBCSharp.giveBackDataTy?] at hsub
    cases hsub
  | @mutPlain _ _ _ ρ τ_in _ _ _ _ _ | @mutNested _ _ _ ρ τ_in _ _ _ _ _ _ =>
    intro hexp hsub
    dsimp only [substGVal, substGValWith] at hsub
    simp only [substGTySym_refMut, LLBCSharp.subHasConcreteMutAt] at hsub
    exact giveBackDataTy_isSome_imp_gen hval himp himp_uniq htp_uniq hreg_disj hr hc (.refMut ρ τ_in)
      (by simpa [substGTySym_refMut] using hsub) hexp
  | @staticMut _ _ τ_in _ _ _ _ _ _ _ _ _ _ _ =>
    intro hexp hsub
    dsimp only [substGVal, substGValWith] at hsub
    simp only [substGTySym_refMut, LLBCSharp.subHasConcreteMutAt] at hsub
    exact giveBackDataTy_isSome_imp_gen hval himp himp_uniq htp_uniq hreg_disj hr hc (.refMut LLBCSharp.staticRegion τ_in)
      (by simpa [substGTySym_refMut] using hsub) hexp
  | @symProj _ σ τ_sv τ _ _ _ heq _ _ _ =>
    intro _ hsub
    dsimp only [substGVal, substGValWith] at hsub
    cases hhb : (substGTySym θ τ_sv).hasBorrows
    · simp only [hhb, Bool.false_eq_true, ↓reduceIte] at hsub
      have hhb_τ : (substGTySym θ τ).hasBorrows = false := by
        rw [← eqUpToRegionsList_subst_hasBorrows.eqUpToRegions_subst_hasBorrows heq, hhb]
      have h0 := (llbcHasBorrows_false_imp_subHas_false c (substGTySym θ τ) (.sym σ (substGTySym θ τ_sv)) hhb_τ).1
      rw [h0] at hsub; cases hsub
    · simp only [hhb, ↓reduceIte] at hsub
      cases hsub

private theorem subHasSymMutAt_imp {tps : List TyParamDecl} {fnRegs : List LLBC.RegionVar}
    {θ : TySubst} (hval : ValidTySubst tps fnRegs θ)
    (himp : ∀ tp ∈ tps, tp.noBorrows = false → ∃ r_tp, tp.implicitRegion = some r_tp)
    (himp_uniq : ∀ tp ∈ tps, ∀ tp' ∈ tps, tp'.id ≠ tp.id →
      tp.implicitRegion.isSome → tp'.implicitRegion ≠ tp.implicitRegion)
    (htp_uniq : ∀ tp₁ ∈ tps, ∀ tp₂ ∈ tps, tp₁.id = tp₂.id → tp₁.implicitRegion = tp₂.implicitRegion)
    {sigRegs : List LLBC.RegionVar} (hreg_disj : ∀ r ∈ sigRegs, ExplicitRegScoped tps θ r)
    {r c : LLBC.RegionVar} (hr : r ∈ sigRegs ++ implicitRegsGen tps) (hc : c ∈ mapRegion tps θ r)
    {Ω : GState} :
    ∀ {allowAny : Bool} {v : GVal} {τ : GTy},
      WellTypedArgGen tps Ω (sigRegs ++ implicitRegsGen tps) allowAny v τ →
      (∀ ρ ∈ τ.allExplicitRegions, ExplicitRegScoped tps θ ρ) →
      LLBCSharp.subHasSymMutAt c (substGVal θ v) (substGTySym θ τ) = true →
      subHasSymMutGen tps r v τ = true := by
  intro allowAny v τ hw
  induction hw with
  | @symbolic _ v τ hnoBor _ _ _ =>
    intro _ hsub
    have hnb := substGTySym_hasBorrows_false_of_hasBorrowsOf_false hval hnoBor
    have h0 := (llbcHasBorrows_false_imp_subHas_false c (substGTySym θ τ) (substGVal θ v) hnb).2
    rw [h0] at hsub; cases hsub
  | pair _ _ ih₀ ih₁ =>
    intro hexp hsub
    simp only [GTy.allExplicitRegions, List.mem_append] at hexp
    dsimp only [substGVal, substGValWith] at hsub
    simp only [substGTySym_pair, LLBCSharp.subHasSymMutAt, Bool.or_eq_true] at hsub
    simp only [subHasSymMutGen, Bool.or_eq_true]
    rcases hsub with h | h
    · exact Or.inl (ih₀ (fun ρ hρ => hexp ρ (Or.inl hρ)) h)
    · exact Or.inr (ih₁ (fun ρ hρ => hexp ρ (Or.inr hρ)) h)
  | sumLeft _ _ _ | sumRight _ _ _ | shared _ _ _ _ _ _ | staticShared _ _ _ _ _ _ _ _ _ _ _
  | mutPlain _ _ _ _ _ | mutNested _ _ _ _ _ _ | staticMut _ _ _ _ _ _ _ _ _ _ =>
    intro _ hsub
    dsimp only [substGVal, substGValWith, LLBCSharp.subHasSymMutAt] at hsub
    cases hsub
  | @symProj _ σ τ_sv τ _ _ _ heq _ _ _ =>
    intro hexp hsub
    dsimp only [substGVal, substGValWith] at hsub
    cases hhb : (substGTySym θ τ_sv).hasBorrows
    · simp only [hhb, Bool.false_eq_true, ↓reduceIte] at hsub
      have hhb_τ : (substGTySym θ τ).hasBorrows = false := by
        rw [← eqUpToRegionsList_subst_hasBorrows.eqUpToRegions_subst_hasBorrows heq, hhb]
      have h0 := (llbcHasBorrows_false_imp_subHas_false c (substGTySym θ τ) (.sym σ (substGTySym θ τ_sv)) hhb_τ).2
      rw [h0] at hsub; cases hsub
    · simp only [hhb, ↓reduceIte] at hsub
      exact giveBackDataTy_isSome_imp_gen hval himp himp_uniq htp_uniq hreg_disj hr hc τ hsub hexp

private theorem valHasConcreteNestedMutAt_imp {tps : List TyParamDecl} {fnRegs : List LLBC.RegionVar}
    {θ : TySubst} (hval : ValidTySubst tps fnRegs θ)
    (himp : ∀ tp ∈ tps, tp.noBorrows = false → ∃ r_tp, tp.implicitRegion = some r_tp)
    (himp_none : ∀ tp ∈ tps, tp.noBorrows = true → tp.implicitRegion = none)
    (himp_uniq : ∀ tp ∈ tps, ∀ tp' ∈ tps, tp'.id ≠ tp.id →
      tp.implicitRegion.isSome → tp'.implicitRegion ≠ tp.implicitRegion)
    (htp_uniq : ∀ tp₁ ∈ tps, ∀ tp₂ ∈ tps, tp₁.id = tp₂.id → tp₁.implicitRegion = tp₂.implicitRegion)
    (hnoImpStatic : tps.all (fun tp => tp.implicitRegion != some LLBCSharp.staticRegion) = true)
    {sigRegs : List LLBC.RegionVar} (hreg_disj : ∀ r ∈ sigRegs, ExplicitRegScoped tps θ r)
    {r c : LLBC.RegionVar} (hr : r ∈ sigRegs ++ implicitRegsGen tps) (hc : c ∈ mapRegion tps θ r)
    {Ω : GState} :
    ∀ {allowAny : Bool} {v : GVal} {τ : GTy},
      WellTypedArgGen tps Ω (sigRegs ++ implicitRegsGen tps) allowAny v τ →
      (∀ ρ ∈ τ.allExplicitRegions, ExplicitRegScoped tps θ ρ) →
      (∀ r', τ.containsRegion tps r' = true → r' = LLBCSharp.staticRegion ∨ r' ∈ sigRegs ++ implicitRegsGen tps) →
      LLBCSharp.valHasConcreteNestedMutAt c (substGVal θ v) (substGTySym θ τ) = true →
      valHasConcreteNestedMutGen tps r v τ = true := by
  intro allowAny v τ hw
  induction hw with
  | @symbolic _ v τ hnoBor _ _ _ =>
    intro _ _ h
    have hnb := substGTySym_hasBorrows_false_of_hasBorrowsOf_false hval hnoBor
    have h0 := (llbcHasBorrows_false_imp_valHasNested_false c (substGTySym θ τ) (substGVal θ v) hnb).1
    rw [h0] at h; cases h
  | pair _ _ ih₀ ih₁ =>
    intro hexp hregs h
    simp only [GTy.allExplicitRegions, List.mem_append] at hexp
    dsimp only [substGVal, substGValWith] at h
    simp only [substGTySym_pair, LLBCSharp.valHasConcreteNestedMutAt, Bool.or_eq_true] at h
    simp only [valHasConcreteNestedMutGen, Bool.or_eq_true]
    rcases h with h | h
    · exact Or.inl (ih₀ (fun ρ hρ => hexp ρ (Or.inl hρ)) (fun r' h' => hregs r' (by simp [GTy.containsRegion, h'])) h)
    · exact Or.inr (ih₁ (fun ρ hρ => hexp ρ (Or.inr hρ)) (fun r' h' => hregs r' (by simp [GTy.containsRegion, h'])) h)
  | sumLeft _ _ _ | sumRight _ _ _ | shared _ _ _ _ _ _ | staticShared _ _ _ _ _ _ _ _ _ _ _ =>
    intro _ _ h
    dsimp only [substGVal, substGValWith, LLBCSharp.valHasConcreteNestedMutAt] at h
    cases h
  | mutPlain _ hnoBor _ _ _ | staticMut hnoBor _ _ _ _ _ _ _ _ _ =>
    intro _ _ h
    have hnb := substGTySym_hasBorrows_false_of_hasBorrowsOf_false hval hnoBor
    dsimp only [substGVal, substGValWith] at h
    simp only [substGTySym_refMut, LLBCSharp.valHasConcreteNestedMutAt, hnb,
      Bool.false_and, Bool.and_false] at h
    cases h
  | @symProj _ σ τ_sv τ _ _ _ heq _ _ _ =>
    intro _ _ h
    dsimp only [substGVal, substGValWith] at h
    cases hhb : (substGTySym θ τ_sv).hasBorrows
    · simp only [hhb, Bool.false_eq_true, ↓reduceIte] at h
      have hhb_τ : (substGTySym θ τ).hasBorrows = false := by
        rw [← eqUpToRegionsList_subst_hasBorrows.eqUpToRegions_subst_hasBorrows heq, hhb]
      have h0 := (llbcHasBorrows_false_imp_valHasNested_false c (substGTySym θ τ) (.sym σ (substGTySym θ τ_sv)) hhb_τ).1
      rw [h0] at h; cases h
    · simp only [hhb, ↓reduceIte] at h
      cases h
  | @mutNested _ ℓ v_in ρ' τ_in _ hbor hflat _ hinner _ =>
    intro hexp hregs h
    simp only [GTy.allExplicitRegions, List.mem_cons] at hexp
    dsimp only [substGVal, substGValWith] at h
    dsimp only [substGTySym_refMut, LLBCSharp.valHasConcreteNestedMutAt] at h
    split at h
    · next hcond =>
      simp only [Bool.and_eq_true, bne_iff_ne, ne_eq] at hcond
      have hρ' := hexp ρ' (Or.inl rfl)
      have hne_r : ρ' ≠ r := fun heq => by
        subst heq; rw [hρ'.mapRegion_eq, List.mem_singleton] at hc; exact hcond.1.1.1 hc.symm
      have hsh_in := flatMutGen_imp_nestedMutShapeOkGen hflat
      have hcr : τ_in.containsRegion tps r = true := by
        have hcr_c := hcond.2
        rw [substGTySym_containsRegion_iff hval himp himp_none himp_uniq hsh_in
          (fun ρ hρ => (hexp ρ (Or.inr hρ)).1) c] at hcr_c
        rcases hcr_c with ⟨r', hr', hcr'⟩
        have hsc' : ScopedReg tps θ r' :=
          (hregs r' (by simp [GTy.containsRegion, hr'])).elim
            (fun hst => hst ▸ scopedReg_staticRegion hval hnoImpStatic)
            (scopedReg_of_mem_allRegs hreg_disj)
        have hreq := mapRegion_inj_of_scoped hval himp_uniq htp_uniq
          hsc' (scopedReg_of_mem_allRegs hreg_disj hr) hcr' hc
        subst hreq; exact hr'
      have hcond_gen : (ρ' != r && τ_in.hasBorrowsOf tps && τ_in.flatMutGen tps && τ_in.containsRegion tps r) = true := by
        simp [hne_r, hbor, hflat, hcr]
      simp only [valHasConcreteNestedMutGen, hcond_gen, ↓reduceIte]
      exact subHasConcreteMutAt_imp hval himp himp_uniq htp_uniq hreg_disj hr hc hinner
        (fun ρ hρ => hexp ρ (Or.inr hρ)) h
    · cases h

private theorem valHasSymNestedMutAt_imp {tps : List TyParamDecl} {fnRegs : List LLBC.RegionVar}
    {θ : TySubst} (hval : ValidTySubst tps fnRegs θ)
    (himp : ∀ tp ∈ tps, tp.noBorrows = false → ∃ r_tp, tp.implicitRegion = some r_tp)
    (himp_none : ∀ tp ∈ tps, tp.noBorrows = true → tp.implicitRegion = none)
    (himp_uniq : ∀ tp ∈ tps, ∀ tp' ∈ tps, tp'.id ≠ tp.id →
      tp.implicitRegion.isSome → tp'.implicitRegion ≠ tp.implicitRegion)
    (htp_uniq : ∀ tp₁ ∈ tps, ∀ tp₂ ∈ tps, tp₁.id = tp₂.id → tp₁.implicitRegion = tp₂.implicitRegion)
    (hnoImpStatic : tps.all (fun tp => tp.implicitRegion != some LLBCSharp.staticRegion) = true)
    {sigRegs : List LLBC.RegionVar} (hreg_disj : ∀ r ∈ sigRegs, ExplicitRegScoped tps θ r)
    {r c : LLBC.RegionVar} (hr : r ∈ sigRegs ++ implicitRegsGen tps) (hc : c ∈ mapRegion tps θ r)
    {Ω : GState} :
    ∀ {allowAny : Bool} {v : GVal} {τ : GTy},
      WellTypedArgGen tps Ω (sigRegs ++ implicitRegsGen tps) allowAny v τ →
      (∀ ρ ∈ τ.allExplicitRegions, ExplicitRegScoped tps θ ρ) →
      (∀ r', τ.containsRegion tps r' = true → r' = LLBCSharp.staticRegion ∨ r' ∈ sigRegs ++ implicitRegsGen tps) →
      LLBCSharp.valHasSymNestedMutAt c (substGVal θ v) (substGTySym θ τ) = true →
      valHasSymNestedMutGen tps r v τ = true := by
  intro allowAny v τ hw
  induction hw with
  | @symbolic _ v τ hnoBor _ _ _ =>
    intro _ _ h
    have hnb := substGTySym_hasBorrows_false_of_hasBorrowsOf_false hval hnoBor
    have h0 := (llbcHasBorrows_false_imp_valHasNested_false c (substGTySym θ τ) (substGVal θ v) hnb).2.1
    rw [h0] at h; cases h
  | pair _ _ ih₀ ih₁ =>
    intro hexp hregs h
    simp only [GTy.allExplicitRegions, List.mem_append] at hexp
    dsimp only [substGVal, substGValWith] at h
    simp only [substGTySym_pair, LLBCSharp.valHasSymNestedMutAt, Bool.or_eq_true] at h
    simp only [valHasSymNestedMutGen, Bool.or_eq_true]
    rcases h with h | h
    · exact Or.inl (ih₀ (fun ρ hρ => hexp ρ (Or.inl hρ)) (fun r' h' => hregs r' (by simp [GTy.containsRegion, h'])) h)
    · exact Or.inr (ih₁ (fun ρ hρ => hexp ρ (Or.inr hρ)) (fun r' h' => hregs r' (by simp [GTy.containsRegion, h'])) h)
  | sumLeft _ _ _ | sumRight _ _ _ | shared _ _ _ _ _ _ | staticShared _ _ _ _ _ _ _ _ _ _ _ =>
    intro _ _ h
    dsimp only [substGVal, substGValWith, LLBCSharp.valHasSymNestedMutAt] at h
    cases h
  | mutPlain _ hnoBor _ _ _ | staticMut hnoBor _ _ _ _ _ _ _ _ _ =>
    intro _ _ h
    have hnb := substGTySym_hasBorrows_false_of_hasBorrowsOf_false hval hnoBor
    dsimp only [substGVal, substGValWith] at h
    simp only [substGTySym_refMut, LLBCSharp.valHasSymNestedMutAt, hnb,
      Bool.false_and, Bool.and_false] at h
    cases h
  | @symProj _ σ τ_sv τ _ _ _ heq _ _ _ =>
    intro _ _ h
    dsimp only [substGVal, substGValWith] at h
    cases hhb : (substGTySym θ τ_sv).hasBorrows
    · simp only [hhb, Bool.false_eq_true, ↓reduceIte] at h
      have hhb_τ : (substGTySym θ τ).hasBorrows = false := by
        rw [← eqUpToRegionsList_subst_hasBorrows.eqUpToRegions_subst_hasBorrows heq, hhb]
      have h0 := (llbcHasBorrows_false_imp_valHasNested_false c (substGTySym θ τ) (.sym σ (substGTySym θ τ_sv)) hhb_τ).2.1
      rw [h0] at h; cases h
    · simp only [hhb, ↓reduceIte] at h
      cases h
  | @mutNested _ ℓ v_in ρ' τ_in _ hbor hflat _ hinner _ =>
    intro hexp hregs h
    simp only [GTy.allExplicitRegions, List.mem_cons] at hexp
    dsimp only [substGVal, substGValWith] at h
    dsimp only [substGTySym_refMut, LLBCSharp.valHasSymNestedMutAt] at h
    split at h
    · next hcond =>
      simp only [Bool.and_eq_true, bne_iff_ne, ne_eq] at hcond
      have hρ' := hexp ρ' (Or.inl rfl)
      have hne_r : ρ' ≠ r := fun heq => by
        subst heq; rw [hρ'.mapRegion_eq, List.mem_singleton] at hc; exact hcond.1.1.1 hc.symm
      have hsh_in := flatMutGen_imp_nestedMutShapeOkGen hflat
      have hcr : τ_in.containsRegion tps r = true := by
        have hcr_c := hcond.2
        rw [substGTySym_containsRegion_iff hval himp himp_none himp_uniq hsh_in
          (fun ρ hρ => (hexp ρ (Or.inr hρ)).1) c] at hcr_c
        rcases hcr_c with ⟨r', hr', hcr'⟩
        have hsc' : ScopedReg tps θ r' :=
          (hregs r' (by simp [GTy.containsRegion, hr'])).elim
            (fun hst => hst ▸ scopedReg_staticRegion hval hnoImpStatic)
            (scopedReg_of_mem_allRegs hreg_disj)
        have hreq := mapRegion_inj_of_scoped hval himp_uniq htp_uniq
          hsc' (scopedReg_of_mem_allRegs hreg_disj hr) hcr' hc
        subst hreq; exact hr'
      have hcond_gen : (ρ' != r && τ_in.hasBorrowsOf tps && τ_in.flatMutGen tps && τ_in.containsRegion tps r) = true := by
        simp [hne_r, hbor, hflat, hcr]
      simp only [valHasSymNestedMutGen, hcond_gen, ↓reduceIte]
      exact subHasSymMutAt_imp hval himp himp_uniq htp_uniq hreg_disj hr hc hinner
        (fun ρ hρ => hexp ρ (Or.inr hρ)) h
    · cases h

private theorem nestedArgMutOrderAuxGen_subst {tps : List TyParamDecl} {fnRegs : List LLBC.RegionVar}
    {θ : TySubst} (hval : ValidTySubst tps fnRegs θ)
    (himp : ∀ tp ∈ tps, tp.noBorrows = false → ∃ r_tp, tp.implicitRegion = some r_tp)
    (himp_none : ∀ tp ∈ tps, tp.noBorrows = true → tp.implicitRegion = none)
    (himp_uniq : ∀ tp ∈ tps, ∀ tp' ∈ tps, tp'.id ≠ tp.id →
      tp.implicitRegion.isSome → tp'.implicitRegion ≠ tp.implicitRegion)
    (htp_uniq : ∀ tp₁ ∈ tps, ∀ tp₂ ∈ tps, tp₁.id = tp₂.id → tp₁.implicitRegion = tp₂.implicitRegion)
    (hnoImpStatic : tps.all (fun tp => tp.implicitRegion != some LLBCSharp.staticRegion) = true)
    {sigRegs : List LLBC.RegionVar} (hreg_disj : ∀ r ∈ sigRegs, ExplicitRegScoped tps θ r)
    {r c : LLBC.RegionVar} (hr : r ∈ sigRegs ++ implicitRegsGen tps) (hc : c ∈ mapRegion tps θ r)
    {Ω : GState} :
    ∀ {allowAny : Bool} {v : GVal} {τ : GTy},
      WellTypedArgGen tps Ω (sigRegs ++ implicitRegsGen tps) allowAny v τ →
      (∀ ρ ∈ τ.allExplicitRegions, ExplicitRegScoped tps θ ρ) →
      (∀ r', τ.containsRegion tps r' = true → r' = LLBCSharp.staticRegion ∨ r' ∈ sigRegs ++ implicitRegsGen tps) →
      nestedArgMutOrderAuxGen tps r v τ = true →
      LLBCSharp.nestedArgMutOrderAux c (substGVal θ v) (substGTySym θ τ) = true := by
  intro allowAny v τ hw
  induction hw with
  | @symbolic _ v τ hnoBor _ _ _ =>
    intro _ _ _
    have hnb := substGTySym_hasBorrows_false_of_hasBorrowsOf_false hval hnoBor
    exact (llbcHasBorrows_false_imp_valHasNested_false c (substGTySym θ τ) (substGVal θ v) hnb).2.2
  | @pair _ v₀ v₁ τ₀ τ₁ h₀ h₁ ih₀ ih₁ =>
    intro hexp hregs hord
    simp only [GTy.allExplicitRegions, List.mem_append] at hexp
    simp only [nestedArgMutOrderAuxGen, Bool.and_eq_true, Bool.not_eq_true'] at hord
    dsimp only [substGVal, substGValWith]
    simp only [substGTySym_pair, LLBCSharp.nestedArgMutOrderAux, Bool.and_eq_true, Bool.not_eq_true']
    refine ⟨⟨ih₀ (fun ρ hρ => hexp ρ (Or.inl hρ)) (fun r' h' => hregs r' (by simp [GTy.containsRegion, h'])) hord.1.1,
        ih₁ (fun ρ hρ => hexp ρ (Or.inr hρ)) (fun r' h' => hregs r' (by simp [GTy.containsRegion, h'])) hord.1.2⟩,
      ?_⟩
    cases hs : LLBCSharp.valHasSymNestedMutAt c (substGVal θ v₀) (substGTySym θ τ₀)
    · simp [substGVal] at hs ⊢; simp [hs]
    · cases hco : LLBCSharp.valHasConcreteNestedMutAt c (substGVal θ v₁) (substGTySym θ τ₁)
      · simp [substGVal] at hco ⊢; simp [hco]
      · exfalso
        have hs_g := valHasSymNestedMutAt_imp hval himp himp_none himp_uniq htp_uniq hnoImpStatic hreg_disj hr hc h₀
          (fun ρ hρ => hexp ρ (Or.inl hρ)) (fun r' h' => hregs r' (by simp [GTy.containsRegion, h'])) hs
        have hco_g := valHasConcreteNestedMutAt_imp hval himp himp_none himp_uniq htp_uniq hnoImpStatic hreg_disj hr hc h₁
          (fun ρ hρ => hexp ρ (Or.inr hρ)) (fun r' h' => hregs r' (by simp [GTy.containsRegion, h'])) hco
        rw [hs_g, hco_g] at hord; cases hord.2
  | sumLeft _ _ _ | sumRight _ _ _ | shared _ _ _ _ _ _ | staticShared _ _ _ _ _ _ _ _ _ _ _ =>
    intro _ _ _; dsimp only [substGVal, substGValWith]; simp [LLBCSharp.nestedArgMutOrderAux]
  | mutPlain _ hnoBor _ _ _ | staticMut hnoBor _ _ _ _ _ _ _ _ _ =>
    intro _ _ _
    have hnb := substGTySym_hasBorrows_false_of_hasBorrowsOf_false hval hnoBor
    dsimp only [substGVal, substGValWith]
    simp [substGTySym_refMut, LLBCSharp.nestedArgMutOrderAux, hnb]
  | @symProj _ σ τ_sv τ _ _ _ heq _ _ _ =>
    intro _ _ _
    dsimp only [substGVal, substGValWith]
    cases hhb : (substGTySym θ τ_sv).hasBorrows
    · simp only [Bool.false_eq_true, ↓reduceIte]
      have hhb_τ : (substGTySym θ τ).hasBorrows = false := by
        rw [← eqUpToRegionsList_subst_hasBorrows.eqUpToRegions_subst_hasBorrows heq, hhb]
      exact (llbcHasBorrows_false_imp_valHasNested_false c (substGTySym θ τ) (.sym σ (substGTySym θ τ_sv)) hhb_τ).2.2
    · simp [LLBCSharp.nestedArgMutOrderAux]
  | @mutNested _ ℓ v_in ρ' τ_in _ hbor hflat _ hinner _ =>
    intro hexp hregs hord
    simp only [GTy.allExplicitRegions, List.mem_cons] at hexp
    dsimp only [substGVal, substGValWith]
    dsimp only [substGTySym_refMut, LLBCSharp.nestedArgMutOrderAux]
    split
    · next hcond =>
      simp only [Bool.and_eq_true, bne_iff_ne, ne_eq] at hcond
      have hρ' := hexp ρ' (Or.inl rfl)
      have hne_r : ρ' ≠ r := fun heq => by
        subst heq; rw [hρ'.mapRegion_eq, List.mem_singleton] at hc; exact hcond.1.1.1 hc.symm
      have hsh_in := flatMutGen_imp_nestedMutShapeOkGen hflat
      have hcr : τ_in.containsRegion tps r = true := by
        have hcr_c := hcond.2
        rw [substGTySym_containsRegion_iff hval himp himp_none himp_uniq hsh_in
          (fun ρ hρ => (hexp ρ (Or.inr hρ)).1) c] at hcr_c
        rcases hcr_c with ⟨r', hr', hcr'⟩
        have hsc' : ScopedReg tps θ r' :=
          (hregs r' (by simp [GTy.containsRegion, hr'])).elim
            (fun hst => hst ▸ scopedReg_staticRegion hval hnoImpStatic)
            (scopedReg_of_mem_allRegs hreg_disj)
        have hreq := mapRegion_inj_of_scoped hval himp_uniq htp_uniq
          hsc' (scopedReg_of_mem_allRegs hreg_disj hr) hcr' hc
        subst hreq; exact hr'
      have hcond_gen : (ρ' != r && τ_in.hasBorrowsOf tps && τ_in.flatMutGen tps && τ_in.containsRegion tps r) = true := by
        simp [hne_r, hbor, hflat, hcr]
      simp only [nestedArgMutOrderAuxGen, hcond_gen, ↓reduceIte, Bool.not_eq_true'] at hord
      simp only [Bool.not_eq_true']
      cases hco : LLBCSharp.subHasConcreteMutAt c (substGVal θ v_in) (substGTySym θ τ_in)
      · simp [substGVal] at hco ⊢; simp [hco]
      · cases hs : LLBCSharp.subHasSymMutAt c (substGVal θ v_in) (substGTySym θ τ_in)
        · simp [substGVal] at hs ⊢; simp [hs]
        · exfalso
          have hco_g := subHasConcreteMutAt_imp hval himp himp_uniq htp_uniq hreg_disj hr hc hinner
            (fun ρ hρ => hexp ρ (Or.inr hρ)) hco
          have hs_g := subHasSymMutAt_imp hval himp himp_uniq htp_uniq hreg_disj hr hc hinner
            (fun ρ hρ => hexp ρ (Or.inr hρ)) hs
          rw [hco_g, hs_g] at hord; cases hord
    · rfl

private theorem mem_zip_wellTypedArgsGen {tps : List TyParamDecl} {Ω : GState}
    {regions : List LLBC.RegionVar} :
    ∀ {vs : List GVal} {τs : List GTy},
      WellTypedArgsGen tps Ω regions vs τs →
      ∀ p ∈ vs.zip τs, Nonempty (WellTypedArgGen tps Ω regions false p.1 p.2)
  | [], [], .nil, _, h => by cases h
  | _ :: vs, _ :: τs, .cons hhd htl, p, hp => by
    rw [List.zip_cons_cons, List.mem_cons] at hp
    rcases hp with rfl | hmem
    · exact ⟨hhd⟩
    · exact mem_zip_wellTypedArgsGen htl p hmem

private theorem mem_zip_map_pairs {α β γ δ : Type} (f : α → γ) (g : β → δ) :
    ∀ {xs : List α} {ys : List β} {c : γ} {d : δ},
      (c, d) ∈ (xs.map f).zip (ys.map g) →
      ∃ a b, (a, b) ∈ xs.zip ys ∧ f a = c ∧ g b = d
  | [], _, _, _, h => by cases h
  | _, [], _, _, h => by simp at h
  | a :: xs, b :: ys, c, d, h => by
    simp only [List.map_cons, List.zip_cons_cons, List.mem_cons] at h
    rcases h with heq | htl
    · injection heq with h1 h2
      exact ⟨a, b, List.mem_cons_self, h1.symm, h2.symm⟩
    · obtain ⟨a', b', hm, h1, h2⟩ := mem_zip_map_pairs f g htl
      exact ⟨a', b', List.mem_cons_of_mem _ hm, h1, h2⟩

private theorem nestedArgMutOrderListGen_subst {tps : List TyParamDecl} {fnRegs : List LLBC.RegionVar}
    {θ : TySubst} (hval : ValidTySubst tps fnRegs θ)
    (himp : ∀ tp ∈ tps, tp.noBorrows = false → ∃ r_tp, tp.implicitRegion = some r_tp)
    (himp_none : ∀ tp ∈ tps, tp.noBorrows = true → tp.implicitRegion = none)
    (himp_uniq : ∀ tp ∈ tps, ∀ tp' ∈ tps, tp'.id ≠ tp.id →
      tp.implicitRegion.isSome → tp'.implicitRegion ≠ tp.implicitRegion)
    (htp_uniq : ∀ tp₁ ∈ tps, ∀ tp₂ ∈ tps, tp₁.id = tp₂.id → tp₁.implicitRegion = tp₂.implicitRegion)
    (hnoImpStatic : tps.all (fun tp => tp.implicitRegion != some LLBCSharp.staticRegion) = true)
    {sigRegs : List LLBC.RegionVar} (hreg_disj : ∀ r ∈ sigRegs, ExplicitRegScoped tps θ r)
    {r c : LLBC.RegionVar} (hr : r ∈ sigRegs ++ implicitRegsGen tps) (hc : c ∈ mapRegion tps θ r)
    {Ω : GState} :
    ∀ {argVals : List GVal} {paramTys : List GTy},
      WellTypedArgsGen tps Ω (sigRegs ++ implicitRegsGen tps) argVals paramTys →
      (∀ τ ∈ paramTys, ∀ ρ ∈ τ.allExplicitRegions, ExplicitRegScoped tps θ ρ) →
      (∀ τ ∈ paramTys, ∀ r', τ.containsRegion tps r' = true → r' = LLBCSharp.staticRegion ∨ r' ∈ sigRegs ++ implicitRegsGen tps) →
      nestedArgMutOrderListGen tps r argVals paramTys = true →
      LLBCSharp.nestedArgMutOrderListAux c (argVals.map (substGVal θ)) (paramTys.map (substGTySym θ)) = true
  | [], [], .nil, _, _, _ => rfl
  | v :: vs, τ :: τs, .cons hhead htail, hp_exp, hp_regs, hlist => by
    simp only [nestedArgMutOrderListGen, Bool.and_eq_true, Bool.not_eq_true'] at hlist
    simp only [List.map_cons, LLBCSharp.nestedArgMutOrderListAux, Bool.and_eq_true, Bool.not_eq_true']
    refine ⟨⟨nestedArgMutOrderAuxGen_subst hval himp himp_none himp_uniq htp_uniq hnoImpStatic hreg_disj hr hc hhead
          (hp_exp τ List.mem_cons_self) (hp_regs τ List.mem_cons_self) hlist.1.1,
        ?_⟩,
      nestedArgMutOrderListGen_subst hval himp himp_none himp_uniq htp_uniq hnoImpStatic hreg_disj hr hc htail
        (fun τ' h' => hp_exp τ' (List.mem_cons_of_mem _ h'))
        (fun τ' h' => hp_regs τ' (List.mem_cons_of_mem _ h')) hlist.2⟩
    cases hs : LLBCSharp.valHasSymNestedMutAt c (substGVal θ v) (substGTySym θ τ)
    · simp
    · cases hany : ((vs.map (substGVal θ)).zip (τs.map (substGTySym θ))).any
          (fun p => LLBCSharp.valHasConcreteNestedMutAt c p.1 p.2)
      · simp
      · exfalso
        rw [List.any_eq_true] at hany
        obtain ⟨⟨vc, τc⟩, hmem_z, hconc_c⟩ := hany
        obtain ⟨v', τ', hmem_g, hvc, hτc⟩ := mem_zip_map_pairs (substGVal θ) (substGTySym θ) hmem_z
        subst hvc hτc
        obtain ⟨hw'⟩ := mem_zip_wellTypedArgsGen htail (v', τ') hmem_g
        have hτ'_mem : τ' ∈ τs := (List.of_mem_zip hmem_g).2
        have hs_g := valHasSymNestedMutAt_imp hval himp himp_none himp_uniq htp_uniq hnoImpStatic hreg_disj hr hc hhead
          (hp_exp τ List.mem_cons_self) (hp_regs τ List.mem_cons_self) hs
        have hco_g := valHasConcreteNestedMutAt_imp hval himp himp_none himp_uniq htp_uniq hnoImpStatic hreg_disj hr hc hw'
          (hp_exp τ' (List.mem_cons_of_mem _ hτ'_mem)) (hp_regs τ' (List.mem_cons_of_mem _ hτ'_mem)) hconc_c
        have hany_g : ((vs.zip τs).any (fun p => valHasConcreteNestedMutGen tps r p.1 p.2)) = true :=
          List.any_eq_true.mpr ⟨(v', τ'), hmem_g, hco_g⟩
        rw [hs_g, hany_g] at hlist; cases hlist.1.2

theorem nestedArgMutOrderOkGen_subst {tps : List TyParamDecl} {fnRegs : List LLBC.RegionVar}
    {θ : TySubst} (hval : ValidTySubst tps fnRegs θ)
    (himp : ∀ tp ∈ tps, tp.noBorrows = false → ∃ r_tp, tp.implicitRegion = some r_tp)
    (himp_none : ∀ tp ∈ tps, tp.noBorrows = true → tp.implicitRegion = none)
    (himp_uniq : ∀ tp ∈ tps, ∀ tp' ∈ tps, tp'.id ≠ tp.id →
      tp.implicitRegion.isSome → tp'.implicitRegion ≠ tp.implicitRegion)
    (htp_uniq : ∀ tp₁ ∈ tps, ∀ tp₂ ∈ tps, tp₁.id = tp₂.id → tp₁.implicitRegion = tp₂.implicitRegion)
    (hnoImpStatic : tps.all (fun tp => tp.implicitRegion != some LLBCSharp.staticRegion) = true)
    {sigRegs : List LLBC.RegionVar} (hreg_disj : ∀ r ∈ sigRegs, ExplicitRegScoped tps θ r)
    {Ω : GState} {argVals : List GVal} {paramTys : List GTy}
    (htyped : WellTypedArgsGen tps Ω (sigRegs ++ implicitRegsGen tps) argVals paramTys)
    (hp_exp : ∀ τ ∈ paramTys, ∀ ρ ∈ τ.allExplicitRegions, ExplicitRegScoped tps θ ρ)
    (hp_regs : ∀ τ ∈ paramTys, ∀ r, τ.containsRegion tps r = true → r = LLBCSharp.staticRegion ∨ r ∈ sigRegs ++ implicitRegsGen tps)
    (hord : nestedArgMutOrderOkGen tps (sigRegs ++ implicitRegsGen tps) argVals paramTys = true) :
    LLBCSharp.nestedArgMutOrderOk ((sigRegs ++ implicitRegsGen tps).flatMap (mapRegion tps θ))
      (argVals.map (substGVal θ)) (paramTys.map (substGTySym θ)) = true := by
  dsimp only [LLBCSharp.nestedArgMutOrderOk]
  rw [List.all_eq_true]; intro c hc_mem
  rw [List.mem_flatMap] at hc_mem
  obtain ⟨r, hr, hc⟩ := hc_mem
  dsimp only [nestedArgMutOrderOkGen] at hord
  rw [List.all_eq_true] at hord
  exact nestedArgMutOrderListGen_subst hval himp himp_none himp_uniq htp_uniq hnoImpStatic hreg_disj hr hc htyped
    hp_exp hp_regs (hord r hr)

end LeanDev.LLBCSharp.Generic




