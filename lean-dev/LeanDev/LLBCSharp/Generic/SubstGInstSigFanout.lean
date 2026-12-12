import LeanDev.LLBCSharp.Generic.SubstCoreFanout

/-!
# Multi-Region Fan-Out Substitution for `GInstSig` (`Generic/SubstGInstSigFanout.lean`)

Stage 3b-3 Wave 2 Track 2C lowering `GInstSig` (from `Generic/BorrowCheck.lean`) via
`substGStateFanout` / `substGAbsListFanout` (from `Generic/SubstCoreFanout.lean`) directly into:
1. `LLBCSharp.InstSigDag.mk` for multi-lifetime / DAG calls (including `swap`, `choose`, `f_mut2`
   instantiated at arbitrary borrow multiplicity `k = (mapRegion tps θ r).length ≥ 0` such as
   `T = (&'2 mut Int, &'3 mut Int)`), and
2. `LLBCSharp.InstSig.mk` for flat (`nestedInnerRegionsDagOf = []`) calls,

with `applyNoPureShrFloor` supporting `A.noPureShr = callee.hasMutSignature || !callee.isPureShrCallee`
and `A.childOutTys = []`.
-/

namespace LeanDev.LLBCSharp.Generic

open LeanDev.LLBCSharp

namespace SubstGInstSigFanout

/-! ## Section 1A: Multi-Region Scoping & Type-Level Coherence (`ValidTySubstMulti`) -/

section TypeCoherence

theorem find_tvar_mem_eq {tps : List TyParamDecl} {α : TyVar} {tp : TyParamDecl}
    (hf : tps.find? (·.id == α) = some tp) : tp ∈ tps ∧ tp.id = α :=
  ⟨List.mem_of_find?_eq_some hf, beq_iff_eq.mp (List.find?_some (p := fun x : TyParamDecl => x.id == α) hf)⟩

theorem mapRegion_of_not_imp {tps : List TyParamDecl} {θ : TySubst} {ρ : LLBC.RegionVar}
    (h : ∀ tp ∈ tps, tp.implicitRegion ≠ some ρ) :
    mapRegion tps θ ρ = [ρ] := by
  dsimp only [mapRegion]
  cases hf : tps.find? (fun tp => tp.implicitRegion == some ρ) with
  | none => rfl
  | some tp =>
    exfalso
    exact h tp (List.mem_of_find?_eq_some hf)
      (beq_iff_eq.mp (List.find?_some (p := fun tp : TyParamDecl => tp.implicitRegion == some ρ) hf))

theorem mapRegion_of_tvar {tps : List TyParamDecl} {θ : TySubst}
    (himp_uniq : ∀ tp ∈ tps, ∀ tp' ∈ tps, tp'.id ≠ tp.id →
      tp.implicitRegion.isSome → tp'.implicitRegion ≠ tp.implicitRegion)
    {tp : TyParamDecl} {r_tp : LLBC.RegionVar}
    (htp : tp ∈ tps) (hreg : tp.implicitRegion = some r_tp) :
    mapRegion tps θ r_tp = (substGTySym θ (.tvar tp.id)).allRegions := by
  dsimp only [mapRegion]
  cases hf : tps.find? (fun x => x.implicitRegion == some r_tp) with
  | none =>
    exfalso
    have hneq := List.find?_eq_none.mp hf tp htp
    simp [hreg] at hneq
  | some tp' =>
    have hmem' := List.mem_of_find?_eq_some hf
    have hreg' : tp'.implicitRegion = some r_tp :=
      beq_iff_eq.mp (List.find?_some (p := fun x : TyParamDecl => x.implicitRegion == some r_tp) hf)
    by_cases hid : tp'.id = tp.id
    · simp [hid]
    · exact absurd (hreg'.trans hreg.symm)
        (himp_uniq tp htp tp' hmem' hid (by simp [hreg]))

theorem flatMap_mapRegion_of_no_imp {tps : List TyParamDecl} {θ : TySubst} :
    ∀ {rs : List LLBC.RegionVar}, (∀ r ∈ rs, ∀ tp ∈ tps, tp.implicitRegion ≠ some r) →
      rs.flatMap (mapRegion tps θ) = rs
  | [], _ => rfl
  | r :: rs, h => by
    rw [List.flatMap_cons,
      mapRegion_of_not_imp (h r List.mem_cons_self),
      flatMap_mapRegion_of_no_imp (fun r' hr' => h r' (List.mem_cons_of_mem _ hr'))]
    rfl

theorem toSymbolicTy_allRegions_eq_llbc :
    ∀ τ : LLBC.Ty, (LLBCSharp.toSymbolicTy τ).allRegions = τ.allRegions
  | .bool | .int | .unit | .rawPtr _ => rfl
  | .pair τ₀ τ₁ => by
    simp [LLBCSharp.toSymbolicTy, LLBCSharp.Ty.allRegions, LLBC.Ty.allRegions,
      toSymbolicTy_allRegions_eq_llbc τ₀, toSymbolicTy_allRegions_eq_llbc τ₁]
  | .sum τ₀ τ₁ => by
    simp [LLBCSharp.toSymbolicTy, LLBCSharp.Ty.allRegions, LLBC.Ty.allRegions,
      toSymbolicTy_allRegions_eq_llbc τ₀, toSymbolicTy_allRegions_eq_llbc τ₁]
  | .ref _ τ | .refMut _ τ => by
    simp [LLBCSharp.toSymbolicTy, LLBCSharp.Ty.allRegions, LLBC.Ty.allRegions,
      toSymbolicTy_allRegions_eq_llbc τ]
  | .unsafeCell τ => toSymbolicTy_allRegions_eq_llbc τ
  | .adt _ => rfl

mutual
theorem llbcTyList_hasBorrows_of_eqUpToRegions :
    ∀ {l₁ l₂ : LLBC.TyList}, LLBC.TyList.EqUpToRegions l₁ l₂ → l₁.hasBorrows = l₂.hasBorrows
  | _, _, .nil => rfl
  | _, _, .cons hhd htl => by
    simp [LLBC.TyList.hasBorrows, llbcTy_hasBorrows_of_eqUpToRegions hhd,
      llbcTyList_hasBorrows_of_eqUpToRegions htl]

theorem llbcAdtSpec_hasBorrows_of_eqUpToRegions :
    ∀ {s₁ s₂ : LLBC.AdtSpec}, LLBC.AdtSpec.EqUpToRegions s₁ s₂ → s₁.hasBorrows = s₂.hasBorrows
  | _, _, .mk (rs := rs) (rs' := rs') hlen hargs => by
    have he : rs.isEmpty = rs'.isEmpty := by cases rs <;> cases rs' <;> simp_all
    simp [LLBC.AdtSpec.hasBorrows_eq, LLBC.AdtSpec.regionArgs, LLBC.AdtSpec.typeArgs,
      he, llbcTyList_hasBorrows_of_eqUpToRegions hargs]

theorem llbcTy_hasBorrows_of_eqUpToRegions :
    ∀ {τ₁ τ₂ : LLBC.Ty}, LLBC.Ty.EqUpToRegions τ₁ τ₂ → τ₁.hasBorrows = τ₂.hasBorrows
  | _, _, .bool | _, _, .int | _, _, .unit => rfl
  | _, _, .rawPtr h | _, _, .unsafeCell h => by
    simp [LLBC.Ty.hasBorrows, llbcTy_hasBorrows_of_eqUpToRegions h]
  | _, _, .ref _ _ _ | _, _, .refMut _ _ _ => rfl
  | _, _, .pair h₀ h₁ | _, _, .sum h₀ h₁ => by
    simp [LLBC.Ty.hasBorrows, llbcTy_hasBorrows_of_eqUpToRegions h₀,
      llbcTy_hasBorrows_of_eqUpToRegions h₁]
  | _, _, .adt h => llbcAdtSpec_hasBorrows_of_eqUpToRegions h
end

theorem symTy_hasBorrows_of_eqUpToRegions :
    ∀ {τ₁ τ₂ : LLBCSharp.Ty}, LLBCSharp.EqUpToRegions τ₁ τ₂ → τ₁.hasBorrows = τ₂.hasBorrows
  | _, _, .bool | _, _, .int | _, _, .unit => rfl
  | _, _, .rawPtr ih | _, _, .unsafeCell ih => by
    simp [LLBCSharp.Ty.hasBorrows, symTy_hasBorrows_of_eqUpToRegions ih]
  | _, _, .ref _ _ _ | _, _, .refMut _ _ _ => rfl
  | _, _, .pair h₀ h₁ | _, _, .sum h₀ h₁ => by
    simp [LLBCSharp.Ty.hasBorrows, symTy_hasBorrows_of_eqUpToRegions h₀,
      symTy_hasBorrows_of_eqUpToRegions h₁]
  | _, _, .adt hadt => llbcAdtSpec_hasBorrows_of_eqUpToRegions hadt

mutual
theorem llbcTyList_allRegions_eq_nil_of_hasBorrows_false : ∀ (l : LLBC.TyList),
    l.hasBorrows = false → l.allRegions = []
  | .nil, _ => rfl
  | .cons hd tl, h => by
    simp only [LLBC.TyList.hasBorrows, Bool.or_eq_false_iff] at h
    simp [LLBC.TyList.allRegions, llbcTy_allRegions_eq_nil_of_hasBorrows_false hd h.1,
      llbcTyList_allRegions_eq_nil_of_hasBorrows_false tl h.2]
theorem llbcAdtSpec_allRegions_eq_nil_of_hasBorrows_false : ∀ (s : LLBC.AdtSpec),
    s.hasBorrows = false → s.allRegions = []
  | .mk _ args _ _ _ rs _, h => by
    simp only [LLBC.AdtSpec.hasBorrows_eq, LLBC.AdtSpec.regionArgs, LLBC.AdtSpec.typeArgs,
      Bool.or_eq_false_iff, Bool.not_eq_false'] at h
    simp [LLBC.AdtSpec.allRegions, List.isEmpty_iff.mp h.1,
      llbcTyList_allRegions_eq_nil_of_hasBorrows_false args h.2]
theorem llbcTy_allRegions_eq_nil_of_hasBorrows_false : ∀ (τ : LLBC.Ty),
    τ.hasBorrows = false → τ.allRegions = []
  | .bool, _ | .int, _ | .unit, _ | .rawPtr _, _ => rfl
  | .pair τ₀ τ₁, h | .sum τ₀ τ₁, h => by
    simp only [LLBC.Ty.hasBorrows, Bool.or_eq_false_iff] at h
    simp [LLBC.Ty.allRegions, llbcTy_allRegions_eq_nil_of_hasBorrows_false τ₀ h.1,
      llbcTy_allRegions_eq_nil_of_hasBorrows_false τ₁ h.2]
  | .ref _ _, h | .refMut _ _, h => by simp [LLBC.Ty.hasBorrows] at h
  | .unsafeCell τ, h => llbcTy_allRegions_eq_nil_of_hasBorrows_false τ h
  | .adt s, h => llbcAdtSpec_allRegions_eq_nil_of_hasBorrows_false s h
end

theorem symTy_allRegions_eq_nil_of_hasBorrows_false :
    ∀ (τ : LLBCSharp.Ty), τ.hasBorrows = false → τ.allRegions = []
  | .bool, _ | .int, _ | .unit, _ | .rawPtr _, _ => rfl
  | .pair τ₀ τ₁, hb | .sum τ₀ τ₁, hb => by
    simp only [LLBCSharp.Ty.hasBorrows, Bool.or_eq_false_iff] at hb
    simp [LLBCSharp.Ty.allRegions, symTy_allRegions_eq_nil_of_hasBorrows_false τ₀ hb.1,
      symTy_allRegions_eq_nil_of_hasBorrows_false τ₁ hb.2]
  | .ref _ _, hb | .refMut _ _, hb => by simp [LLBCSharp.Ty.hasBorrows] at hb
  | .unsafeCell τ, hb => symTy_allRegions_eq_nil_of_hasBorrows_false τ hb
  | .adt s, hb => llbcAdtSpec_allRegions_eq_nil_of_hasBorrows_false s hb

mutual
theorem llbcTyList_allRegions_ne_nil_of_hasBorrows_true : ∀ (l : LLBC.TyList),
    l.hasBorrows = true → l.allRegions ≠ []
  | .nil, h => by simp [LLBC.TyList.hasBorrows] at h
  | .cons hd tl, h => by
    simp only [LLBC.TyList.hasBorrows, Bool.or_eq_true] at h
    rcases h with h0 | h1
    · exact fun he => llbcTy_allRegions_ne_nil_of_hasBorrows_true hd h0 (List.append_eq_nil_iff.mp he).1
    · exact fun he => llbcTyList_allRegions_ne_nil_of_hasBorrows_true tl h1 (List.append_eq_nil_iff.mp he).2
theorem llbcAdtSpec_allRegions_ne_nil_of_hasBorrows_true : ∀ (s : LLBC.AdtSpec),
    s.hasBorrows = true → s.allRegions ≠ []
  | .mk _ args _ _ _ rs _, h => by
    simp only [LLBC.AdtSpec.hasBorrows_eq, LLBC.AdtSpec.regionArgs, LLBC.AdtSpec.typeArgs,
      Bool.or_eq_true] at h
    rcases h with h0 | h1
    · intro he; have := (List.append_eq_nil_iff.mp he).1; simp [this] at h0
    · exact fun he => llbcTyList_allRegions_ne_nil_of_hasBorrows_true args h1 (List.append_eq_nil_iff.mp he).2
theorem llbcTy_allRegions_ne_nil_of_hasBorrows_true : ∀ (τ : LLBC.Ty),
    τ.hasBorrows = true → τ.allRegions ≠ []
  | .bool, h | .int, h | .unit, h | .rawPtr _, h => by simp [LLBC.Ty.hasBorrows] at h
  | .pair τ₀ τ₁, h | .sum τ₀ τ₁, h => by
    simp only [LLBC.Ty.hasBorrows, Bool.or_eq_true] at h
    rcases h with h0 | h1
    · exact fun he => llbcTy_allRegions_ne_nil_of_hasBorrows_true τ₀ h0 (List.append_eq_nil_iff.mp he).1
    · exact fun he => llbcTy_allRegions_ne_nil_of_hasBorrows_true τ₁ h1 (List.append_eq_nil_iff.mp he).2
  | .ref _ _, _ | .refMut _ _, _ => by simp [LLBC.Ty.allRegions]
  | .unsafeCell τ, h => llbcTy_allRegions_ne_nil_of_hasBorrows_true τ h
  | .adt s, h => llbcAdtSpec_allRegions_ne_nil_of_hasBorrows_true s h
end

theorem symTy_allRegions_ne_nil_of_hasBorrows_true :
    ∀ (τ : LLBCSharp.Ty), τ.hasBorrows = true → τ.allRegions ≠ []
  | .bool, h | .int, h | .unit, h | .rawPtr _, h => by simp [LLBCSharp.Ty.hasBorrows] at h
  | .pair τ₀ τ₁, h | .sum τ₀ τ₁, h => by
    simp only [LLBCSharp.Ty.hasBorrows, Bool.or_eq_true] at h
    rcases h with h0 | h1
    · exact fun he => symTy_allRegions_ne_nil_of_hasBorrows_true τ₀ h0 (List.append_eq_nil_iff.mp he).1
    · exact fun he => symTy_allRegions_ne_nil_of_hasBorrows_true τ₁ h1 (List.append_eq_nil_iff.mp he).2
  | .ref _ _, _ | .refMut _ _, _ => by simp [LLBCSharp.Ty.allRegions]
  | .unsafeCell τ, h => symTy_allRegions_ne_nil_of_hasBorrows_true τ h
  | .adt s, h => llbcAdtSpec_allRegions_ne_nil_of_hasBorrows_true s h

mutual
theorem substGTyList_allRegions_eq_nil_multi {tps : List TyParamDecl}
    {fnRegs : List LLBC.RegionVar} {θ : TySubst} (hval : ValidTySubstMulti tps fnRegs θ) :
    ∀ (l : GTyList), l.hasBorrowsOf tps = false →
      (substGTyList θ l).allRegions = [] ∧ (l.allRegionsGen tps).flatMap (mapRegion tps θ) = []
  | .nil, _ => ⟨rfl, rfl⟩
  | .cons hd tl, h => by
    simp only [GTyList.hasBorrowsOf, Bool.or_eq_false_iff] at h
    have ⟨h1, h2⟩ := substGTySym_allRegions_eq_nil_multi hval hd h.1
    have ⟨h3, h4⟩ := substGTyList_allRegions_eq_nil_multi hval tl h.2
    rw [substGTySym, toSymbolicTy_allRegions_eq_llbc] at h1
    simp [substGTyList, LLBC.TyList.allRegions, GTyList.allRegionsGen, h1, h2, h3, h4]

theorem substGAdtSpec_allRegions_eq_nil_multi {tps : List TyParamDecl}
    {fnRegs : List LLBC.RegionVar} {θ : TySubst} (hval : ValidTySubstMulti tps fnRegs θ) :
    ∀ (s : GAdtSpec), s.hasBorrowsOf tps = false →
      (substGAdtSpec θ s).allRegions = [] ∧ (s.allRegionsGen tps).flatMap (mapRegion tps θ) = []
  | .mk nm args szm1 m fr se sy cp rs bms, h => by
    simp only [GAdtSpec.hasBorrowsOf, Bool.or_eq_false_iff, Bool.not_eq_false'] at h
    have hnil : rs = [] := List.isEmpty_iff.mp h.1
    have ⟨h1, h2⟩ := substGTyList_allRegions_eq_nil_multi hval args h.2
    simp only [substGAdtSpec, LLBC.AdtSpec.allRegions_eq, LLBC.AdtSpec.regionArgs, LLBC.AdtSpec.typeArgs,
      GAdtSpec.allRegionsGen, hnil, h1, h2, List.nil_append, and_self]

theorem substGTySym_allRegions_eq_nil_multi {tps : List TyParamDecl}
    {fnRegs : List LLBC.RegionVar} {θ : TySubst} (hval : ValidTySubstMulti tps fnRegs θ) :
    ∀ (τ : GTy), τ.hasBorrowsOf tps = false →
      (substGTySym θ τ).allRegions = [] ∧ (τ.allRegionsGen tps).flatMap (mapRegion tps θ) = []
  | .bool, _ | .int, _ | .unit, _ | .rawPtr _, _ => ⟨rfl, rfl⟩
  | .pair τ₀ τ₁, h | .sum τ₀ τ₁, h => by
    simp only [GTy.hasBorrowsOf, Bool.or_eq_false_iff] at h
    have ⟨h1, h2⟩ := substGTySym_allRegions_eq_nil_multi hval τ₀ h.1
    have ⟨h3, h4⟩ := substGTySym_allRegions_eq_nil_multi hval τ₁ h.2
    simp [substGTySym_pair, substGTySym_sum, LLBCSharp.Ty.allRegions, GTy.allRegionsGen, h1, h2, h3, h4]
  | .ref _ _, h | .refMut _ _, h => by simp [GTy.hasBorrowsOf] at h
  | .unsafeCell τ, h => by
    have ⟨h1, h2⟩ := substGTySym_allRegions_eq_nil_multi hval τ h
    simp [substGTySym_unsafeCell, LLBCSharp.Ty.allRegions, GTy.allRegionsGen, h1, h2]
  | .adt s, h => by
    have ⟨h1, h2⟩ := substGAdtSpec_allRegions_eq_nil_multi hval s h
    exact ⟨h1, h2⟩
  | .tvar α, h => by
    dsimp only [GTy.hasBorrowsOf] at h
    cases hf : tps.find? (·.id == α) with
    | none => rw [hf] at h; cases h
    | some tp =>
      rw [hf] at h
      simp only [Bool.not_eq_false'] at h
      obtain ⟨hmem, heq⟩ := find_tvar_mem_eq hf
      subst heq
      have hb := (hval tp hmem).2.2.2.2.2.2.2.2.1 h
      have hnil := symTy_allRegions_eq_nil_of_hasBorrows_false _ hb
      simp [substGTySym, substGTy, GTy.allRegionsGen, hf, h, hnil]
end

theorem flatMutGen_allRegions_subst_multi {tps : List TyParamDecl} {fnRegs : List LLBC.RegionVar}
    {θ : TySubst} (hval : ValidTySubstMulti tps fnRegs θ)
    (himp : ∀ tp ∈ tps, tp.noBorrows = false → ∃ r_tp, tp.implicitRegion = some r_tp)
    (himp_uniq : ∀ tp ∈ tps, ∀ tp' ∈ tps, tp'.id ≠ tp.id →
      tp.implicitRegion.isSome → tp'.implicitRegion ≠ tp.implicitRegion) :
    ∀ {τ : GTy}, τ.flatMutGen tps = true →
      (∀ r ∈ τ.allExplicitRegions, ∀ tp ∈ tps, tp.implicitRegion ≠ some r) →
      (substGTySym θ τ).allRegions = (τ.allRegionsGen tps).flatMap (mapRegion tps θ) := by
  intro τ hflat hexp
  induction τ with
  | bool | int | unit | rawPtr _ => rfl
  | pair τ₀ τ₁ ih₀ ih₁ | sum τ₀ τ₁ ih₀ ih₁ =>
    simp only [GTy.flatMutGen, Bool.and_eq_true] at hflat
    simp only [GTy.allExplicitRegions, List.mem_append] at hexp
    simp only [substGTySym_pair, substGTySym_sum, LLBCSharp.Ty.allRegions, GTy.allRegionsGen,
      List.flatMap_append]
    rw [ih₀ hflat.1 (fun r hr => hexp r (Or.inl hr)),
      ih₁ hflat.2 (fun r hr => hexp r (Or.inr hr))]
  | ref ρ τ ih =>
    simp only [GTy.allExplicitRegions, List.mem_cons] at hexp
    simp only [substGTySym_ref, LLBCSharp.Ty.allRegions, GTy.allRegionsGen, List.flatMap_cons]
    rw [mapRegion_of_not_imp (hexp ρ (Or.inl rfl)), List.singleton_append,
      ih hflat (fun r hr => hexp r (Or.inr hr))]
  | refMut ρ τ _ =>
    simp only [GTy.flatMutGen, Bool.not_eq_true'] at hflat
    simp only [GTy.allExplicitRegions, List.mem_cons] at hexp
    have ⟨h1, h2⟩ := substGTySym_allRegions_eq_nil_multi hval τ hflat
    simp [substGTySym_refMut, LLBCSharp.Ty.allRegions, GTy.allRegionsGen,
      mapRegion_of_not_imp (hexp ρ (Or.inl rfl)), h1, h2]
  | unsafeCell τ _ =>
    simp only [GTy.flatMutGen, Bool.not_eq_true'] at hflat
    have ⟨h1, h2⟩ := substGTySym_allRegions_eq_nil_multi hval τ hflat
    simp [substGTySym_unsafeCell, LLBCSharp.Ty.allRegions, GTy.allRegionsGen, h1, h2]
  | adt s =>
    cases s with
    | mk nm args szm1 m fr se sy cp rs bms =>
      simp only [GTy.flatMutGen, GAdtSpec.typeArgs, Bool.not_eq_true'] at hflat
      simp only [GTy.allExplicitRegions, GAdtSpec.allExplicitRegions, List.mem_append] at hexp
      have ⟨h1, h2⟩ := substGTyList_allRegions_eq_nil_multi hval args hflat
      have hrs : rs.flatMap (mapRegion tps θ) = rs :=
        flatMap_mapRegion_of_no_imp (fun r hr => hexp r (Or.inl hr))
      simp [substGTySym, substGTy, LLBCSharp.toSymbolicTy, LLBCSharp.Ty.allRegions,
        substGAdtSpec, LLBC.AdtSpec.allRegions, GTy.allRegionsGen, GAdtSpec.allRegionsGen, hrs, h1, h2]
  | tvar α =>
    dsimp only [GTy.flatMutGen] at hflat
    cases hf : tps.find? (·.id == α) with
    | none => rw [hf] at hflat; cases hflat
    | some tp =>
      rw [hf] at hflat
      obtain ⟨hmem, heq⟩ := find_tvar_mem_eq hf
      subst heq
      cases hnb : tp.noBorrows
      · obtain ⟨r_tp, hr_tp⟩ := himp tp hmem hnb
        simp [GTy.allRegionsGen, hf, hnb, hr_tp, mapRegion_of_tvar himp_uniq hmem hr_tp]
      · simp [GTy.allRegionsGen, hf, hnb]
        exact symTy_allRegions_eq_nil_of_hasBorrows_false _ ((hval tp hmem).2.2.2.2.2.2.2.2.1 hnb)

theorem flatMutGen_imp_flatMutOf {tps : List TyParamDecl} :
    ∀ (τ : GTy), τ.flatMutGen tps = true → τ.flatMutOf tps = true := by
  intro τ h
  induction τ with
  | bool | int | unit | rawPtr _ | refMut _ _ | unsafeCell _ | adt _ | tvar _ => exact h
  | pair _ _ ih₀ ih₁ | sum _ _ ih₀ ih₁ =>
    simp only [GTy.flatMutGen, Bool.and_eq_true] at h
    simp [GTy.flatMutOf, ih₀ h.1, ih₁ h.2]
  | ref _ _ ih => exact ih h

theorem noRefInRefGen_imp_noRefInRefOf {tps : List TyParamDecl} :
    ∀ (τ : GTy), τ.noRefInRefGen tps = true → τ.noRefInRefOf tps = true := by
  intro τ h
  have htop : ∀ (x : GTy), x.hasTopRefGen tps = false → x.hasTopRefOf tps = false := by
    intro x hx
    induction x with
    | bool | int | unit | rawPtr _ | refMut _ _ | unsafeCell _ | adt _ => rfl
    | tvar _ => exact hx
    | ref _ _ => simp [GTy.hasTopRefGen] at hx
    | pair a b iha ihb | sum a b iha ihb =>
      simp only [GTy.hasTopRefGen, Bool.or_eq_false_iff] at hx
      simp [GTy.hasTopRefOf, iha hx.1, ihb hx.2]
  induction τ with
  | bool | int | unit | rawPtr _ | adt _ | tvar _ => exact h
  | pair _ _ ih₀ ih₁ | sum _ _ ih₀ ih₁ =>
    simp only [GTy.noRefInRefGen, Bool.and_eq_true] at h
    simp [GTy.noRefInRefOf, ih₀ h.1, ih₁ h.2]
  | ref _ _ ih =>
    simp only [GTy.noRefInRefGen, Bool.and_eq_true, Bool.not_eq_true'] at h
    simp [GTy.noRefInRefOf, htop _ h.1, ih h.2]
  | refMut _ _ ih | unsafeCell _ ih => exact ih h

theorem substGTySym_flatMut_of_flatMutGen_multi {tps : List TyParamDecl}
    {fnRegs : List LLBC.RegionVar} {θ : TySubst} (hval : ValidTySubstMulti tps fnRegs θ)
    {τ : GTy} (h : τ.flatMutGen tps = true) : (substGTySym θ τ).flatMut = true :=
  substGTySym_flatMut_multi hval (flatMutGen_imp_flatMutOf τ h)

theorem substGTySym_noRefInRef_of_noRefInRefGen_multi {tps : List TyParamDecl}
    {fnRegs : List LLBC.RegionVar} {θ : TySubst} (hval : ValidTySubstMulti tps fnRegs θ)
    {τ : GTy} (h : τ.noRefInRefGen tps = true) : (substGTySym θ τ).noRefInRef = true :=
  substGTySym_noRefInRef_multi hval (noRefInRefGen_imp_noRefInRefOf τ h)

theorem substGTyList_hasBorrows_false_multi {tps : List TyParamDecl}
    {fnRegs : List LLBC.RegionVar} {θ : TySubst} (hval : ValidTySubstMulti tps fnRegs θ) :
    ∀ {l : GTyList}, l.hasBorrowsOf tps = false → (substGTyList θ l).hasBorrows = false
  | .nil, _ => rfl
  | .cons hd tl, h => by
    simp only [GTyList.hasBorrowsOf, Bool.or_eq_false_iff] at h
    have hhd := substGTySym_hasBorrows_false_multi hval h.1
    have htl := substGTyList_hasBorrows_false_multi hval h.2
    simp only [substGTyList, LLBC.TyList.hasBorrows, Bool.or_eq_false_iff]
    exact ⟨by simpa [substGTySym, LLBCSharp.toSymbolicTy_hasBorrows] using hhd, htl⟩

theorem substGTySym_nestedMutShapeOk_multi {tps : List TyParamDecl}
    {fnRegs : List LLBC.RegionVar} {θ : TySubst} (hval : ValidTySubstMulti tps fnRegs θ) :
    ∀ (τ : GTy), τ.nestedMutShapeOkGen tps = true → (substGTySym θ τ).nestedMutShapeOk = true
  | .bool, _ | .int, _ | .unit, _ | .rawPtr _, _ => rfl
  | .pair τ₀ τ₁, h => by
    simp only [GTy.nestedMutShapeOkGen, Bool.and_eq_true] at h
    simp [substGTySym_pair, LLBCSharp.Ty.nestedMutShapeOk,
      substGTySym_nestedMutShapeOk_multi hval τ₀ h.1,
      substGTySym_nestedMutShapeOk_multi hval τ₁ h.2]
  | .sum τ₀ τ₁, h => by
    simp only [GTy.nestedMutShapeOkGen, Bool.and_eq_true] at h
    simp [substGTySym_sum, LLBCSharp.Ty.nestedMutShapeOk,
      substGTySym_nestedMutShapeOk_multi hval τ₀ h.1,
      substGTySym_nestedMutShapeOk_multi hval τ₁ h.2]
  | .ref _ τ₀, h => by
    simpa [GTy.nestedMutShapeOkGen, substGTySym_ref, LLBCSharp.Ty.nestedMutShapeOk] using
      substGTySym_flatMut_of_flatMutGen_multi hval h
  | .refMut _ τ₀, h => by
    simpa [GTy.nestedMutShapeOkGen, substGTySym_refMut, LLBCSharp.Ty.nestedMutShapeOk] using
      substGTySym_nestedMutShapeOk_multi hval τ₀ h
  | .unsafeCell τ₀, h => by
    simp only [GTy.nestedMutShapeOkGen, Bool.not_eq_true'] at h
    simpa [substGTySym_unsafeCell, LLBCSharp.Ty.nestedMutShapeOk] using
      substGTySym_hasBorrows_false_multi hval h
  | .adt (.mk nm args szm1 m fr se sy cp rs bms), h => by
    simp only [GTy.nestedMutShapeOkGen, GAdtSpec.typeArgs, Bool.not_eq_true'] at h
    have hb : (substGTyList θ args).hasBorrows = false := substGTyList_hasBorrows_false_multi hval h
    simp [substGTySym, substGTy, LLBCSharp.toSymbolicTy, LLBCSharp.Ty.nestedMutShapeOk,
      LLBC.AdtSpec.flatMut_eq, LLBC.AdtSpec.typeArgs, substGAdtSpec, hb]
  | .tvar α, h => by
    dsimp only [GTy.nestedMutShapeOkGen] at h
    cases hf : tps.find? (·.id == α) with
    | none => rw [hf] at h; cases h
    | some tp =>
      obtain ⟨hmem, heq⟩ := find_tvar_mem_eq hf
      subst heq
      exact LLBCSharp.Ty.flatMut_imp_nestedMutShapeOk (hval tp hmem).2.1

theorem substGTySym_allRegions_eq_flatMap_multi {tps : List TyParamDecl}
    {fnRegs : List LLBC.RegionVar} {θ : TySubst} (hval : ValidTySubstMulti tps fnRegs θ)
    (himp : ∀ tp ∈ tps, tp.noBorrows = false → ∃ r_tp, tp.implicitRegion = some r_tp)
    (himp_uniq : ∀ tp ∈ tps, ∀ tp' ∈ tps, tp'.id ≠ tp.id →
      tp.implicitRegion.isSome → tp'.implicitRegion ≠ tp.implicitRegion) :
    ∀ (τ : GTy), τ.nestedMutShapeOkGen tps = true →
      (∀ r ∈ τ.allExplicitRegions, ∀ tp ∈ tps, tp.implicitRegion ≠ some r) →
      (substGTySym θ τ).allRegions = (τ.allRegionsGen tps).flatMap (mapRegion tps θ)
  | .bool, _, _ | .int, _, _ | .unit, _, _ | .rawPtr _, _, _ => rfl
  | .pair τ₀ τ₁, hn, hexp | .sum τ₀ τ₁, hn, hexp => by
    simp only [GTy.nestedMutShapeOkGen, Bool.and_eq_true] at hn
    have h0 := substGTySym_allRegions_eq_flatMap_multi hval himp himp_uniq τ₀ hn.1
      (fun r hr => hexp r (by simp [GTy.allExplicitRegions, hr]))
    have h1 := substGTySym_allRegions_eq_flatMap_multi hval himp himp_uniq τ₁ hn.2
      (fun r hr => hexp r (by simp [GTy.allExplicitRegions, hr]))
    simp [substGTySym_pair, substGTySym_sum, LLBCSharp.Ty.allRegions, GTy.allRegionsGen,
      List.flatMap_append, h0, h1]
  | .ref ρ τ₀, hn, hexp => by
    dsimp only [GTy.nestedMutShapeOkGen] at hn
    have hflat := flatMutGen_allRegions_subst_multi hval himp himp_uniq hn
      (fun r hr => hexp r (by simp [GTy.allExplicitRegions, hr]))
    have hm : mapRegion tps θ ρ = [ρ] :=
      mapRegion_of_not_imp (hexp ρ (by simp [GTy.allExplicitRegions]))
    simp [substGTySym_ref, LLBCSharp.Ty.allRegions, GTy.allRegionsGen, hm, hflat]
  | .refMut ρ τ₀, hn, hexp => by
    dsimp only [GTy.nestedMutShapeOkGen] at hn
    have h0 := substGTySym_allRegions_eq_flatMap_multi hval himp himp_uniq τ₀ hn
      (fun r hr => hexp r (by simp [GTy.allExplicitRegions, hr]))
    have hm : mapRegion tps θ ρ = [ρ] :=
      mapRegion_of_not_imp (hexp ρ (by simp [GTy.allExplicitRegions]))
    simp [substGTySym_refMut, LLBCSharp.Ty.allRegions, GTy.allRegionsGen, hm, h0]
  | .unsafeCell τ₀, hn, _ => by
    simp only [GTy.nestedMutShapeOkGen, Bool.not_eq_true'] at hn
    have ⟨h1, h2⟩ := substGTySym_allRegions_eq_nil_multi hval τ₀ hn
    simp [substGTySym_unsafeCell, LLBCSharp.Ty.allRegions, GTy.allRegionsGen, h1, h2]
  | .adt (.mk nm args szm1 m fr se sy cp rs bms), hn, hexp => by
    simp only [GTy.nestedMutShapeOkGen, Bool.not_eq_true'] at hn
    have ⟨h1, h2⟩ := substGTyList_allRegions_eq_nil_multi hval args hn
    have hm_rs : rs.flatMap (mapRegion tps θ) = rs :=
      flatMap_mapRegion_of_no_imp (fun r hr => hexp r (by
        simp [GTy.allExplicitRegions, GAdtSpec.allExplicitRegions, hr]))
    simp [substGTySym, substGTy, substGAdtSpec, LLBCSharp.toSymbolicTy, LLBCSharp.Ty.allRegions,
      LLBC.AdtSpec.allRegions_eq, LLBC.AdtSpec.regionArgs, LLBC.AdtSpec.typeArgs,
      GTy.allRegionsGen, GAdtSpec.allRegionsGen, h1, h2, hm_rs]
  | .tvar α, hn, _ => by
    dsimp only [GTy.nestedMutShapeOkGen] at hn
    cases hf : tps.find? (·.id == α) with
    | none => rw [hf] at hn; cases hn
    | some tp =>
      obtain ⟨hmem, heq⟩ := find_tvar_mem_eq hf
      subst heq
      by_cases hnb : tp.noBorrows = true
      · have hb := (hval tp hmem).2.2.2.2.2.2.2.2.1 hnb
        have hnil := symTy_allRegions_eq_nil_of_hasBorrows_false _ hb
        simp [substGTySym, substGTy, GTy.allRegionsGen, hf, hnb, hnil]
      · have hnb_f : tp.noBorrows = false := Bool.eq_false_iff.mpr hnb
        obtain ⟨r_tp, hreg⟩ := himp tp hmem hnb_f
        rw [substGTySym, substGTy, GTy.allRegionsGen]
        simp only [hf, hnb_f, hreg, Bool.false_eq_true, ↓reduceIte, List.flatMap_cons,
          List.flatMap_nil, List.append_nil]
        exact (mapRegion_of_tvar himp_uniq hmem hreg).symm

mutual
theorem llbcTyList_containsRegion_iff_mem_allRegions (r : LLBC.RegionVar) :
    ∀ (l : LLBC.TyList), l.containsRegion r = true ↔ r ∈ l.allRegions
  | .nil => by simp [LLBC.TyList.containsRegion, LLBC.TyList.allRegions]
  | .cons hd tl => by
    simp [LLBC.TyList.containsRegion, LLBC.TyList.allRegions,
      llbcTy_containsRegion_iff_mem_allRegions r hd,
      llbcTyList_containsRegion_iff_mem_allRegions r tl]

theorem llbcAdtSpec_containsRegion_iff_mem_allRegions (r : LLBC.RegionVar) :
    ∀ (s : LLBC.AdtSpec), s.containsRegion r = true ↔ r ∈ s.allRegions
  | .mk _ args _ _ _ rs _ => by
    simp [LLBC.AdtSpec.containsRegion_eq, LLBC.AdtSpec.allRegions_eq,
      LLBC.AdtSpec.regionArgs, LLBC.AdtSpec.typeArgs,
      llbcTyList_containsRegion_iff_mem_allRegions r args]

theorem llbcTy_containsRegion_iff_mem_allRegions (r : LLBC.RegionVar) :
    ∀ (τ : LLBC.Ty), τ.containsRegion r = true ↔ r ∈ τ.allRegions
  | .bool | .int | .unit | .rawPtr _ => by simp [LLBC.Ty.containsRegion, LLBC.Ty.allRegions]
  | .pair τ₀ τ₁ | .sum τ₀ τ₁ => by
    simp [LLBC.Ty.containsRegion, LLBC.Ty.allRegions,
      llbcTy_containsRegion_iff_mem_allRegions r τ₀,
      llbcTy_containsRegion_iff_mem_allRegions r τ₁]
  | .ref ρ τ₀ | .refMut ρ τ₀ => by
    simp only [LLBC.Ty.containsRegion, LLBC.Ty.allRegions, Bool.or_eq_true, List.mem_cons,
      beq_iff_eq, llbcTy_containsRegion_iff_mem_allRegions r τ₀]
  | .unsafeCell τ₀ => by
    simpa [LLBC.Ty.containsRegion, LLBC.Ty.allRegions] using
      llbcTy_containsRegion_iff_mem_allRegions r τ₀
  | .adt s => llbcAdtSpec_containsRegion_iff_mem_allRegions r s
end

theorem containsRegion_llbc_iff_mem_allRegions :
    ∀ (τ : LLBCSharp.Ty) (r : LLBC.RegionVar), τ.containsRegion r = true ↔ r ∈ τ.allRegions
  | .bool, _ | .int, _ | .unit, _ | .rawPtr _, _ => by
    simp [LLBCSharp.Ty.containsRegion, LLBCSharp.Ty.allRegions]
  | .pair τ₀ τ₁, r | .sum τ₀ τ₁, r => by
    simp [LLBCSharp.Ty.containsRegion, LLBCSharp.Ty.allRegions,
      containsRegion_llbc_iff_mem_allRegions τ₀ r,
      containsRegion_llbc_iff_mem_allRegions τ₁ r]
  | .ref ρ τ₀, r | .refMut ρ τ₀, r => by
    simp only [LLBCSharp.Ty.containsRegion, LLBCSharp.Ty.allRegions, Bool.or_eq_true, List.mem_cons,
      beq_iff_eq, containsRegion_llbc_iff_mem_allRegions τ₀ r]
  | .unsafeCell τ₀, r => by
    simpa [LLBCSharp.Ty.containsRegion, LLBCSharp.Ty.allRegions] using
      containsRegion_llbc_iff_mem_allRegions τ₀ r
  | .adt s, r => by
    simpa [LLBCSharp.Ty.containsRegion, LLBCSharp.Ty.allRegions] using
      llbcAdtSpec_containsRegion_iff_mem_allRegions r s

mutual
theorem containsRegion_genList_iff_mem_allRegionsGen {tps : List TyParamDecl}
    (himp_none : ∀ tp ∈ tps, tp.noBorrows = true → tp.implicitRegion = none) (r : LLBC.RegionVar) :
    ∀ (l : GTyList), l.containsRegion tps r = true ↔ r ∈ l.allRegionsGen tps
  | .nil => by simp [GTyList.containsRegion, GTyList.allRegionsGen]
  | .cons hd tl => by
    simp [GTyList.containsRegion, GTyList.allRegionsGen,
      containsRegion_gen_iff_mem_allRegionsGen himp_none r hd,
      containsRegion_genList_iff_mem_allRegionsGen himp_none r tl]

theorem containsRegion_genAdt_iff_mem_allRegionsGen {tps : List TyParamDecl}
    (himp_none : ∀ tp ∈ tps, tp.noBorrows = true → tp.implicitRegion = none) (r : LLBC.RegionVar) :
    ∀ (s : GAdtSpec), s.containsRegion tps r = true ↔ r ∈ s.allRegionsGen tps
  | .mk _ args _ _ _ _ _ _ rs _ => by
    simp [GAdtSpec.containsRegion, GAdtSpec.allRegionsGen,
      containsRegion_genList_iff_mem_allRegionsGen himp_none r args]

theorem containsRegion_gen_iff_mem_allRegionsGen {tps : List TyParamDecl}
    (himp_none : ∀ tp ∈ tps, tp.noBorrows = true → tp.implicitRegion = none) (r : LLBC.RegionVar) :
    ∀ (τ : GTy), τ.containsRegion tps r = true ↔ r ∈ τ.allRegionsGen tps
  | .bool | .int | .unit | .rawPtr _ => by simp [GTy.containsRegion, GTy.allRegionsGen]
  | .pair τ₀ τ₁ | .sum τ₀ τ₁ => by
    simp [GTy.containsRegion, GTy.allRegionsGen,
      containsRegion_gen_iff_mem_allRegionsGen himp_none r τ₀,
      containsRegion_gen_iff_mem_allRegionsGen himp_none r τ₁]
  | .ref ρ τ₀ | .refMut ρ τ₀ => by
    simp only [GTy.containsRegion, GTy.allRegionsGen, Bool.or_eq_true, List.mem_cons,
      beq_iff_eq, containsRegion_gen_iff_mem_allRegionsGen himp_none r τ₀]
  | .unsafeCell τ₀ => by
    simpa [GTy.containsRegion, GTy.allRegionsGen] using
      containsRegion_gen_iff_mem_allRegionsGen himp_none r τ₀
  | .adt s => containsRegion_genAdt_iff_mem_allRegionsGen himp_none r s
  | .tvar α => by
    dsimp only [GTy.containsRegion, GTy.allRegionsGen]
    cases hf : tps.find? (·.id == α) with
    | none => simp
    | some tp =>
      have hmem := List.mem_of_find?_eq_some hf
      cases hnb : tp.noBorrows
      · cases himp : tp.implicitRegion with
        | none => simp [himp]
        | some r_tp =>
          simp [hnb, himp]
          exact ⟨fun h => h.symm, fun h => h.symm⟩
      · simp [himp_none tp hmem hnb]
end

theorem substGTySym_containsRegion_iff_multi {tps : List TyParamDecl} {fnRegs : List LLBC.RegionVar}
    {θ : TySubst} (hval : ValidTySubstMulti tps fnRegs θ)
    (himp : ∀ tp ∈ tps, tp.noBorrows = false → ∃ r_tp, tp.implicitRegion = some r_tp)
    (himp_none : ∀ tp ∈ tps, tp.noBorrows = true → tp.implicitRegion = none)
    (himp_uniq : ∀ tp ∈ tps, ∀ tp' ∈ tps, tp'.id ≠ tp.id →
      tp.implicitRegion.isSome → tp'.implicitRegion ≠ tp.implicitRegion)
    {τ : GTy} (hn : τ.nestedMutShapeOkGen tps = true)
    (hexp : ∀ r ∈ τ.allExplicitRegions, ∀ tp ∈ tps, tp.implicitRegion ≠ some r)
    (c : LLBC.RegionVar) :
    (substGTySym θ τ).containsRegion c = true ↔
      ∃ r, τ.containsRegion tps r = true ∧ c ∈ mapRegion tps θ r := by
  rw [containsRegion_llbc_iff_mem_allRegions,
    substGTySym_allRegions_eq_flatMap_multi hval himp himp_uniq τ hn hexp, List.mem_flatMap]
  constructor
  · rintro ⟨r, hr, hc⟩
    exact ⟨r, (containsRegion_gen_iff_mem_allRegionsGen himp_none r τ).mpr hr, hc⟩
  · rintro ⟨r, hr, hc⟩
    exact ⟨r, (containsRegion_gen_iff_mem_allRegionsGen himp_none r τ).mp hr, hc⟩

end TypeCoherence

section ScopingHelpers

def ExplicitRegScoped (tps : List TyParamDecl) (θ : TySubst) (r : LLBC.RegionVar) : Prop :=
  (∀ tp ∈ tps, tp.implicitRegion ≠ some r) ∧
  (∀ tp ∈ tps, r ∉ (LLBCSharp.toSymbolicTy (θ tp.id)).allRegions)

theorem ExplicitRegScoped.mapRegion_eq {tps : List TyParamDecl} {θ : TySubst}
    {r : LLBC.RegionVar} (h : ExplicitRegScoped tps θ r) :
    mapRegion tps θ r = [r] :=
  mapRegion_of_not_imp h.1

def ScopedReg (tps : List TyParamDecl) (θ : TySubst) (r : LLBC.RegionVar) : Prop :=
  ExplicitRegScoped tps θ r ∨ ∃ tp ∈ tps, tp.noBorrows = false ∧ tp.implicitRegion = some r

theorem explicitRegScoped_staticRegion_multi {tps : List TyParamDecl} {fnRegs : List LLBC.RegionVar}
    {θ : TySubst} (hval : ValidTySubstMulti tps fnRegs θ)
    (hnoImpStatic : tps.all (fun tp => tp.implicitRegion != some LLBCSharp.staticRegion) = true) :
    ExplicitRegScoped tps θ LLBCSharp.staticRegion := by
  refine ⟨fun tp htp => ?_, fun tp htp hmem => ?_⟩
  · have h := List.all_eq_true.mp hnoImpStatic tp htp
    simpa [bne_iff_ne] using h
  · have h := (containsRegion_llbc_iff_mem_allRegions _ LLBCSharp.staticRegion).mpr hmem
    rw [hval.not_containsStatic htp] at h; cases h

theorem scopedReg_staticRegion_multi {tps : List TyParamDecl} {fnRegs : List LLBC.RegionVar}
    {θ : TySubst} (hval : ValidTySubstMulti tps fnRegs θ)
    (hnoImpStatic : tps.all (fun tp => tp.implicitRegion != some LLBCSharp.staticRegion) = true) :
    ScopedReg tps θ LLBCSharp.staticRegion :=
  Or.inl (explicitRegScoped_staticRegion_multi hval hnoImpStatic)

theorem mem_implicitRegsGen_iff {tps : List TyParamDecl} {r : LLBC.RegionVar} :
    r ∈ implicitRegsGen tps ↔ ∃ tp ∈ tps, tp.noBorrows = false ∧ tp.implicitRegion = some r := by
  simp only [implicitRegsGen, List.mem_filterMap]
  constructor
  · rintro ⟨tp, htp, hmatch⟩
    cases hnb : tp.noBorrows <;> simp [hnb] at hmatch
    exact ⟨tp, htp, hnb, hmatch⟩
  · rintro ⟨tp, htp, hnb, himp_r⟩
    exact ⟨tp, htp, by simp [hnb, himp_r]⟩

theorem scopedReg_of_mem_allRegs {tps : List TyParamDecl} {θ : TySubst}
    {sigRegs : List LLBC.RegionVar} (hreg_disj : ∀ r ∈ sigRegs, ExplicitRegScoped tps θ r)
    {r : LLBC.RegionVar} (hr : r ∈ sigRegs ++ implicitRegsGen tps) : ScopedReg tps θ r := by
  rcases List.mem_append.mp hr with hs | hi
  · exact Or.inl (hreg_disj r hs)
  · exact Or.inr (mem_implicitRegsGen_iff.mp hi)

theorem mapRegionDedup_nodup_multi {tps : List TyParamDecl} {θ : TySubst}
    {r : LLBC.RegionVar} : (mapRegionDedup tps θ r).Nodup :=
  mapRegionDedup_nodup tps θ r

theorem mapRegion_inj_of_scoped_multi {tps : List TyParamDecl} {fnRegs : List LLBC.RegionVar}
    {θ : TySubst} (hval : ValidTySubstMulti tps fnRegs θ)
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
        exact (hval tp₁ htp₁).2.2.2.2.2.2.2.2.2.2.1 tp₂ htp₂ hne_id c hc₁ hc₂

theorem flatMap_mapRegion_contains_iff_multi {tps : List TyParamDecl}
    {fnRegs : List LLBC.RegionVar} {θ : TySubst} (hval : ValidTySubstMulti tps fnRegs θ)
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
    have heq := mapRegion_inj_of_scoped_multi hval himp_uniq htp_uniq (hR r' hr'R) hr hcr' hc
    subst heq
    exact hmem (List.contains_iff_mem.mpr hr'R)

theorem implicitRegsGen_nodup_of_uniq {tps : List TyParamDecl}
    (himp_uniq : ∀ tp ∈ tps, ∀ tp' ∈ tps, tp'.id ≠ tp.id →
      tp.implicitRegion.isSome → tp'.implicitRegion ≠ tp.implicitRegion)
    (htp_id_nd : (tps.map TyParamDecl.id).Nodup) :
    (implicitRegsGen tps).Nodup := by
  dsimp only [implicitRegsGen]
  induction tps with
  | nil => simp
  | cons tp tps ih =>
    simp only [List.map_cons, List.nodup_cons] at htp_id_nd
    rw [List.filterMap_cons]
    cases hnb : tp.noBorrows
    · cases himp_r : tp.implicitRegion with
      | none =>
        simp
        exact ih (fun a ha b hb => himp_uniq a (by simp [ha]) b (by simp [hb])) htp_id_nd.2
      | some r =>
        simp only [Bool.false_eq_true, ↓reduceIte, List.nodup_cons]
        refine ⟨?_, ih (fun a ha b hb => himp_uniq a (by simp [ha]) b (by simp [hb])) htp_id_nd.2⟩
        intro hr
        rw [List.mem_filterMap] at hr
        obtain ⟨tp', htp', hm'⟩ := hr
        cases hnb' : tp'.noBorrows <;> simp [hnb'] at hm'
        have hne : tp'.id ≠ tp.id := fun heq => htp_id_nd.1 (heq ▸ List.mem_map.mpr ⟨tp', htp', rfl⟩)
        exact himp_uniq tp List.mem_cons_self tp' (List.mem_cons_of_mem tp htp') hne
          (by simp [himp_r]) (hm'.trans himp_r.symm)
    · simp
      exact ih (fun a ha b hb => himp_uniq a (by simp [ha]) b (by simp [hb])) htp_id_nd.2

theorem allRegs_nodup_of_scoped {tps : List TyParamDecl}
    {regions : List LLBC.RegionVar} (hnd : regions.Nodup)
    (htp_nd : (tps.map TyParamDecl.id).Nodup)
    (himp_uniq : ∀ tp ∈ tps, ∀ tp' ∈ tps, tp'.id ≠ tp.id →
      tp.implicitRegion.isSome → tp'.implicitRegion ≠ tp.implicitRegion)
    (hreg_disj : ∀ r ∈ regions, ExplicitRegScoped tps θ r) :
    (regions ++ implicitRegsGen tps).Nodup := by
  rw [List.nodup_append]
  refine ⟨hnd, implicitRegsGen_nodup_of_uniq himp_uniq htp_nd, ?_⟩
  intro r hr r' hr' heq; subst heq
  obtain ⟨tp, htp, _, himp_r⟩ := mem_implicitRegsGen_iff.mp hr'
  exact (hreg_disj r hr).1 tp htp himp_r

theorem flatMap_mapRegionDedup_nodup_multi {tps : List TyParamDecl} {fnRegs : List LLBC.RegionVar}
    {θ : TySubst} (hval : ValidTySubstMulti tps fnRegs θ)
    (himp_uniq : ∀ tp ∈ tps, ∀ tp' ∈ tps, tp'.id ≠ tp.id →
      tp.implicitRegion.isSome → tp'.implicitRegion ≠ tp.implicitRegion)
    (htp_uniq : ∀ tp₁ ∈ tps, ∀ tp₂ ∈ tps, tp₁.id = tp₂.id → tp₁.implicitRegion = tp₂.implicitRegion)
    {allRegs : List LLBC.RegionVar} (hall_nd : allRegs.Nodup)
    (hall_sc : ∀ r ∈ allRegs, ScopedReg tps θ r) :
    (allRegs.flatMap (mapRegionDedup tps θ)).Nodup := by
  induction allRegs with
  | nil => exact List.nodup_nil
  | cons x xs ih =>
    simp only [List.nodup_cons] at hall_nd
    rw [List.flatMap_cons, List.nodup_append]
    refine ⟨mapRegionDedup_nodup_multi,
      ih hall_nd.2 (fun r hr => hall_sc r (List.mem_cons_of_mem _ hr)), ?_⟩
    intro c hc₁ c' hc₂ heq; subst heq
    rw [List.mem_flatMap] at hc₂
    obtain ⟨y, hy, hcy⟩ := hc₂
    have heq := mapRegion_inj_of_scoped_multi hval himp_uniq htp_uniq
      (hall_sc x List.mem_cons_self) (hall_sc y (List.mem_cons_of_mem _ hy))
      (mem_mapRegionDedup_iff.mp hc₁) (mem_mapRegionDedup_iff.mp hcy)
    subst heq
    exact hall_nd.1 hy

theorem mapRegion_explicit_eq_of_mem {tps : List TyParamDecl}
    (himp_uniq : ∀ tp ∈ tps, ∀ tp' ∈ tps, tp'.id ≠ tp.id →
      tp.implicitRegion.isSome → tp'.implicitRegion ≠ tp.implicitRegion)
    {sigRegs : List LLBC.RegionVar}
    (hreg_disj : ∀ r ∈ sigRegs, ExplicitRegScoped tps θ r)
    {ρ r : LLBC.RegionVar} (hρ : ExplicitRegScoped tps θ ρ)
    (hr : r ∈ sigRegs ++ implicitRegsGen tps) (hc : ρ ∈ mapRegion tps θ r) :
    r = ρ := by
  simp only [List.mem_append, mem_implicitRegsGen_iff] at hr
  rcases hr with hs | ⟨tp, htp, _, himp_r⟩
  · rw [(hreg_disj r hs).mapRegion_eq, List.mem_singleton] at hc; exact hc.symm
  · rw [mapRegion_of_tvar himp_uniq htp himp_r] at hc
    exact absurd hc (hρ.2 tp htp)

mutual
theorem containsRegion_list_imp_scopedReg_multi {tps : List TyParamDecl} {θ : TySubst}
    (himp_none : ∀ tp ∈ tps, tp.noBorrows = true → tp.implicitRegion = none) {r : LLBC.RegionVar} :
    ∀ (l : GTyList), l.containsRegion tps r = true →
      (∀ ρ ∈ l.allExplicitRegions, ExplicitRegScoped tps θ ρ) → ScopedReg tps θ r
  | .nil, h, _ => by simp [GTyList.containsRegion] at h
  | .cons hd tl, h, hexp => by
    simp only [GTyList.containsRegion, Bool.or_eq_true] at h
    simp only [GTyList.allExplicitRegions, List.mem_append] at hexp
    rcases h with h0 | h1
    · exact containsRegion_imp_scopedReg_multi himp_none hd h0 (fun ρ hρ => hexp ρ (Or.inl hρ))
    · exact containsRegion_list_imp_scopedReg_multi himp_none tl h1 (fun ρ hρ => hexp ρ (Or.inr hρ))

theorem containsRegion_adt_imp_scopedReg_multi {tps : List TyParamDecl} {θ : TySubst}
    (himp_none : ∀ tp ∈ tps, tp.noBorrows = true → tp.implicitRegion = none) {r : LLBC.RegionVar} :
    ∀ (s : GAdtSpec), s.containsRegion tps r = true →
      (∀ ρ ∈ s.allExplicitRegions, ExplicitRegScoped tps θ ρ) → ScopedReg tps θ r
  | .mk nm args szm1 m fr se sy cp rs bms, h, hexp => by
    simp only [GAdtSpec.containsRegion, Bool.or_eq_true, List.contains_iff_mem] at h
    simp only [GAdtSpec.allExplicitRegions, List.mem_append] at hexp
    rcases h with h0 | h1
    · exact Or.inl (hexp r (Or.inl h0))
    · exact containsRegion_list_imp_scopedReg_multi himp_none args h1 (fun ρ hρ => hexp ρ (Or.inr hρ))

theorem containsRegion_imp_scopedReg_multi {tps : List TyParamDecl} {θ : TySubst}
    (himp_none : ∀ tp ∈ tps, tp.noBorrows = true → tp.implicitRegion = none) {r : LLBC.RegionVar} :
    ∀ (τ : GTy), τ.containsRegion tps r = true →
      (∀ ρ ∈ τ.allExplicitRegions, ExplicitRegScoped tps θ ρ) → ScopedReg tps θ r
  | .bool, h, _ | .int, h, _ | .unit, h, _ | .rawPtr _, h, _ => by simp [GTy.containsRegion] at h
  | .pair a b, h, hexp | .sum a b, h, hexp => by
    simp only [GTy.containsRegion, Bool.or_eq_true] at h
    simp only [GTy.allExplicitRegions, List.mem_append] at hexp
    rcases h with h0 | h1
    · exact containsRegion_imp_scopedReg_multi himp_none a h0 (fun ρ hρ => hexp ρ (Or.inl hρ))
    · exact containsRegion_imp_scopedReg_multi himp_none b h1 (fun ρ hρ => hexp ρ (Or.inr hρ))
  | .ref ρ a, h, hexp | .refMut ρ a, h, hexp => by
    simp only [GTy.containsRegion, Bool.or_eq_true, beq_iff_eq] at h
    simp only [GTy.allExplicitRegions, List.mem_cons] at hexp
    rcases h with rfl | h1
    · exact Or.inl (hexp r (Or.inl rfl))
    · exact containsRegion_imp_scopedReg_multi himp_none a h1 (fun ρ' hρ' => hexp ρ' (Or.inr hρ'))
  | .unsafeCell a, h, hexp => containsRegion_imp_scopedReg_multi himp_none a h hexp
  | .adt s, h, hexp => containsRegion_adt_imp_scopedReg_multi himp_none s h hexp
  | .tvar α, h, _ => by
    dsimp only [GTy.containsRegion] at h
    cases hf : tps.find? (·.id == α) with
    | none => rw [hf] at h; cases h
    | some tp =>
      rw [hf] at h
      have hmem := List.mem_of_find?_eq_some hf
      cases hnb : tp.noBorrows
      · cases himp : tp.implicitRegion with
        | none => simp [himp] at h
        | some r0 =>
          simp only [himp, beq_iff_eq] at h
          exact Or.inr ⟨tp, hmem, hnb, h ▸ himp⟩
      · simp [himp_none tp hmem hnb] at h
end

theorem containsRegion_and_mapRegion_eq_multi {tps : List TyParamDecl}
    {fnRegs : List LLBC.RegionVar} {θ : TySubst} (hval : ValidTySubstMulti tps fnRegs θ)
    (himp_none : ∀ tp ∈ tps, tp.noBorrows = true → tp.implicitRegion = none)
    (himp_uniq : ∀ tp ∈ tps, ∀ tp' ∈ tps, tp'.id ≠ tp.id →
      tp.implicitRegion.isSome → tp'.implicitRegion ≠ tp.implicitRegion)
    (htp_uniq : ∀ tp₁ ∈ tps, ∀ tp₂ ∈ tps, tp₁.id = tp₂.id → tp₁.implicitRegion = tp₂.implicitRegion)
    {sigRegs : List LLBC.RegionVar} (hreg_disj : ∀ r ∈ sigRegs, ExplicitRegScoped tps θ r)
    {τ : GTy} (hexp : ∀ ρ ∈ τ.allExplicitRegions, ExplicitRegScoped tps θ ρ)
    {r c : LLBC.RegionVar} (hr : r ∈ sigRegs ++ implicitRegsGen tps) (hc : c ∈ mapRegion tps θ r)
    {r' : LLBC.RegionVar} (hr' : τ.containsRegion tps r' = true) (hcr' : c ∈ mapRegion tps θ r') :
    r = r' :=
  mapRegion_inj_of_scoped_multi hval himp_uniq htp_uniq
    (scopedReg_of_mem_allRegs hreg_disj hr)
    (containsRegion_imp_scopedReg_multi himp_none τ hr' hexp) hc hcr'

end ScopingHelpers

/-! ## Section 1B: Multiplicity-General Mask Calculus & `projPartitionOkGen` -/

section MaskCalculus

def regionCountsGen (tps : List TyParamDecl) (θ : TySubst) (τ : GTy) : List Nat :=
  (τ.allRegionsGen tps).map (fun r => (mapRegion tps θ r).length)

def keptMaskGen (tps : List TyParamDecl) (θ : TySubst) (τ : GTy) : List Bool :=
  (regionCountsGen tps θ τ).map (fun k => 0 < k)

def expandByCounts {α : Type} : List Nat → List α → List α
  | [], _ => []
  | _, [] => []
  | k :: ks, b :: bs => List.replicate k b ++ expandByCounts ks bs

theorem expandByCounts_length {α : Type} : ∀ (ks : List Nat) (m : List α),
    m.length = ks.length → (expandByCounts ks m).length = ks.sum
  | [], [], _ => rfl
  | k :: ks, b :: bs, h => by
    simp only [List.length_cons, Nat.succ.injEq] at h
    simp [expandByCounts, List.sum_cons, expandByCounts_length ks bs h]

theorem replicate_add_eq {α : Type} (a : α) : ∀ (k n : Nat),
    List.replicate (k + n) a = List.replicate k a ++ List.replicate n a
  | 0, n => by rw [Nat.zero_add, List.replicate_zero, List.nil_append]
  | k + 1, n => by
    rw [Nat.succ_add, List.replicate_succ, List.replicate_succ, replicate_add_eq a k n,
      List.cons_append]

theorem expandByCounts_replicate {α : Type} (a : α) : ∀ (ks : List Nat),
    expandByCounts ks (List.replicate ks.length a) = List.replicate ks.sum a
  | [] => rfl
  | k :: ks => by
    simp only [List.length_cons, List.replicate_succ, expandByCounts, List.sum_cons,
      expandByCounts_replicate a ks, replicate_add_eq]

theorem zipWith_append_eq {α β γ : Type} (f : α → β → γ) :
    ∀ {xs₁ : List α} {ys₁ : List β} (xs₂ : List α) (ys₂ : List β),
      xs₁.length = ys₁.length →
      List.zipWith f (xs₁ ++ xs₂) (ys₁ ++ ys₂) = List.zipWith f xs₁ ys₁ ++ List.zipWith f xs₂ ys₂
  | [], [], _, _, _ => rfl
  | x :: xs₁, y :: ys₁, xs₂, ys₂, h => by
    simp only [List.length_cons, Nat.succ.injEq] at h
    simp [List.cons_append, List.zipWith_cons_cons, zipWith_append_eq f xs₂ ys₂ h]

theorem expandByCounts_zipWith_add : ∀ (ks : List Nat) (b : List Bool) (c : List Nat),
    b.length = ks.length → c.length = ks.length →
    expandByCounts ks (List.zipWith (fun x y => y + if x then 1 else 0) b c) =
      List.zipWith (fun x y => y + if x then 1 else 0)
        (expandByCounts ks b) (expandByCounts ks c)
  | [], [], [], _, _ => rfl
  | k :: ks, x :: bs, y :: cs, hb, hc => by
    simp only [List.length_cons, Nat.succ.injEq] at hb hc
    dsimp only [List.zipWith_cons_cons, expandByCounts]
    have hrep : List.replicate k (y + if x then 1 else 0) =
        List.zipWith (fun a b => b + if a then 1 else 0)
          (List.replicate k x) (List.replicate k y) := by
      induction k with
      | zero => rfl
      | succ n ihn =>
        rw [List.replicate_succ, List.replicate_succ, List.replicate_succ,
          List.zipWith_cons_cons, ihn]
    rw [hrep, zipWith_append_eq _ _ _ (by simp), expandByCounts_zipWith_add ks bs cs hb hc]

theorem expandByCounts_zipWith_false_id : ∀ (ks : List Nat) (b : List Bool) (c : List Nat),
    b.length = ks.length → c.length = ks.length →
    (expandByCounts ks b).all (· == false) = true →
    expandByCounts ks (List.zipWith (fun x y => y + if x then 1 else 0) b c) =
      expandByCounts ks c
  | [], [], [], _, _, _ => rfl
  | k :: ks, x :: bs, y :: cs, hb, hc, hf => by
    simp only [List.length_cons, Nat.succ.injEq] at hb hc
    simp only [expandByCounts, List.all_append, Bool.and_eq_true, List.all_eq_true,
      beq_iff_eq] at hf
    have ih := expandByCounts_zipWith_false_id ks bs cs hb hc
      (List.all_eq_true.mpr (fun a ha => beq_iff_eq.mpr (hf.2 a ha)))
    dsimp only [List.zipWith_cons_cons, expandByCounts]
    rw [ih]
    cases k with
    | zero => rfl
    | succ n =>
      have hx : x = false := hf.1 x (List.mem_replicate.mpr ⟨Nat.succ_ne_zero n, rfl⟩)
      simp [hx]

theorem expandByCounts_all_le_one : ∀ (ks c : List Nat),
    c.all (· ≤ 1) = true → (expandByCounts ks c).all (· ≤ 1) = true
  | [], _ => fun _ => rfl
  | _ :: _, [] => fun _ => rfl
  | k :: ks, x :: xs => fun h => by
    simp only [List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at h
    simp only [expandByCounts, List.all_append, Bool.and_eq_true, List.all_eq_true,
      decide_eq_true_eq]
    refine ⟨fun y hy => ?_, fun y hy => ?_⟩
    · rw [(List.mem_replicate.mp hy).2]; exact h.1
    · exact decide_eq_true_eq.mp (List.all_eq_true.mp (expandByCounts_all_le_one ks xs
        (List.all_eq_true.mpr (fun a ha => decide_eq_true_eq.mpr (by
          exact decide_eq_true_eq.mp (List.all_eq_true.mp h.2 a ha))))) y hy)

theorem maskCounts_len_of_some : ∀ {n : Nat} {ms : List (List Bool)} {c : List Nat},
    LLBCSharp.maskCounts n ms = some c → c.length = n
  | n, [], c, h => by simp only [LLBCSharp.maskCounts, Option.some.injEq] at h; subst h; simp
  | n, m :: ms, c, h => by
    dsimp only [LLBCSharp.maskCounts] at h
    cases hm : m.length == n with
    | false => rw [hm] at h; simp at h
    | true =>
      rw [hm] at h
      cases hrec : LLBCSharp.maskCounts n ms with
      | none => rw [hrec] at h; cases h
      | some cs =>
        rw [hrec] at h; simp only [↓reduceIte, Option.map_some, Option.some.injEq] at h; subst h
        have hcs := maskCounts_len_of_some hrec
        have hml : m.length = n := beq_iff_eq.mp hm
        simp [List.length_zipWith, hcs, hml]

theorem expandByCounts_zipWith_eq_replicate_zero : ∀ (ks : List Nat) (b : List Bool) (cs : List Nat),
    b.length = ks.length → cs.length = ks.length →
    expandByCounts ks (List.zipWith (fun x y => y + if x then 1 else 0) b cs) =
      List.replicate ks.sum 0 →
    (∀ a ∈ expandByCounts ks b, a = false) ∧ expandByCounts ks cs = List.replicate ks.sum 0
  | [], [], [], _, _, _ => ⟨(fun _ ha => by cases ha), rfl⟩
  | k :: ks, x :: bs, y :: cs, hb, hc, hrep => by
    simp only [List.length_cons, Nat.succ.injEq] at hb hc
    dsimp only [List.zipWith_cons_cons, expandByCounts] at hrep ⊢
    rw [List.sum_cons, replicate_add_eq] at hrep
    obtain ⟨hhead, htail⟩ := List.append_inj hrep (by simp)
    have ih := expandByCounts_zipWith_eq_replicate_zero ks bs cs hb hc htail
    cases k with
    | zero => exact ⟨fun a ha => ih.1 a (by simpa using ha), by simpa using ih.2⟩
    | succ n =>
      have h0 : y + (if x then 1 else 0) = 0 := by
        have := congrArg List.head? hhead
        simpa [List.replicate_succ] using this
      have hx : x = false := by cases x <;> simp at h0 ⊢
      have hy : y = 0 := by omega
      subst hx; subst hy
      refine ⟨fun a ha => ?_, ?_⟩
      · rcases List.mem_append.mp ha with h | h
        · exact (List.mem_replicate.mp h).2
        · exact ih.1 a h
      · rw [List.sum_cons, Nat.succ_add, List.replicate_succ, List.replicate_succ,
          List.cons_append, ih.2, replicate_add_eq]

theorem maskCounts_all_zero_of_filterExpand (ks : List Nat) :
    ∀ {α : Type} (keep : α → Bool) (f : α → List Bool) (xs : List α) {c : List Nat},
      (∀ x ∈ xs, (f x).length = ks.length) →
      (∀ x ∈ xs, keep x = true → ∃ b ∈ expandByCounts ks (f x), b = true) →
      LLBCSharp.maskCounts ks.length (xs.map f) = some c →
      expandByCounts ks c = List.replicate ks.sum 0 →
      xs.filter keep = []
  | _, _, _, [], _, _, _, _, _ => rfl
  | α, keep, f, x :: xs, c, hlen, hpos, hc, hrep => by
    have hfx : (f x).length = ks.length := hlen x List.mem_cons_self
    simp only [List.map_cons, LLBCSharp.maskCounts, hfx, beq_self_eq_true, ↓reduceIte] at hc
    cases hrec : LLBCSharp.maskCounts ks.length (xs.map f) with
    | none => rw [hrec] at hc; cases hc
    | some cs =>
      rw [hrec] at hc; simp only [Option.map_some, Option.some.injEq] at hc; subst hc
      have hcs_len : cs.length = ks.length := maskCounts_len_of_some hrec
      have ⟨hx_false, hcs_rep⟩ := expandByCounts_zipWith_eq_replicate_zero ks (f x) cs hfx hcs_len hrep
      have hkx : keep x = false := by
        cases hkx' : keep x
        · rfl
        · obtain ⟨b, hb_mem, rfl⟩ := hpos x List.mem_cons_self hkx'
          exact absurd (hx_false true hb_mem) (by decide)
      simp only [List.filter_cons, hkx, Bool.false_eq_true, ↓reduceIte]
      exact maskCounts_all_zero_of_filterExpand ks keep f xs
        (fun y hy => hlen y (List.mem_cons_of_mem _ hy))
        (fun y hy => hpos y (List.mem_cons_of_mem _ hy)) hrec hcs_rep

theorem maskCounts_filterExpand (ks : List Nat) :
    ∀ {α : Type} (keep : α → Bool) (f : α → List Bool) (xs : List α) {c : List Nat},
      (∀ x ∈ xs, (f x).length = ks.length) →
      (∀ x ∈ xs, keep x = false → (expandByCounts ks (f x)).all (· == false) = true) →
      LLBCSharp.maskCounts ks.length (xs.map f) = some c →
      LLBCSharp.maskCounts ks.sum ((xs.filter keep).map (fun x => expandByCounts ks (f x))) =
        some (expandByCounts ks c)
  | _, _, _, [], c, _, _, hc => by
    simp only [List.map_nil, LLBCSharp.maskCounts, Option.some.injEq] at hc
    subst hc
    simp [List.filter_nil, List.map_nil, LLBCSharp.maskCounts, expandByCounts_replicate]
  | α, keep, f, x :: xs, c, hlen, hdrop, hc => by
    have hfx : (f x).length = ks.length := hlen x List.mem_cons_self
    simp only [List.map_cons, LLBCSharp.maskCounts, hfx, beq_self_eq_true, ↓reduceIte] at hc
    cases hrec : LLBCSharp.maskCounts ks.length (xs.map f) with
    | none => rw [hrec] at hc; cases hc
    | some cs =>
      rw [hrec] at hc; simp only [Option.map_some, Option.some.injEq] at hc; subst hc
      have hcs_len : cs.length = ks.length := maskCounts_len_of_some hrec
      have ih := maskCounts_filterExpand ks keep f xs
        (fun y hy => hlen y (List.mem_cons_of_mem _ hy))
        (fun y hy => hdrop y (List.mem_cons_of_mem _ hy)) hrec
      cases hk : keep x
      · simp only [List.filter_cons, hk, Bool.false_eq_true, ↓reduceIte]
        rw [ih, expandByCounts_zipWith_false_id ks (f x) cs hfx hcs_len (hdrop x List.mem_cons_self hk)]
      · simp only [List.filter_cons, hk, ↓reduceIte, List.map_cons, LLBCSharp.maskCounts]
        have hcl : ((expandByCounts ks (f x)).length == ks.sum) = true :=
          beq_iff_eq.mpr (expandByCounts_length ks (f x) hfx)
        simp only [hcl, ↓reduceIte, ih, Option.map_some]
        congr 1
        exact (expandByCounts_zipWith_add ks (f x) cs hfx hcs_len).symm

theorem expandByCounts_projPosMaskGen_eq {tps : List TyParamDecl} {fnRegs : List LLBC.RegionVar}
    {θ : TySubst} (hval : ValidTySubstMulti tps fnRegs θ)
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
    expandByCounts (regionCountsGen tps θ τ) (projPosMaskGen tps τ R) =
      LLBCSharp.projPosMask (substGTySym θ τ) (R.flatMap (mapRegion tps θ)) := by
  dsimp only [regionCountsGen, projPosMaskGen, LLBCSharp.projPosMask]
  rw [substGTySym_allRegions_eq_flatMap_multi hval himp himp_uniq τ hsh (fun ρ hρ => (hexp ρ hρ).1)]
  have hsub : ∀ r ∈ τ.allRegionsGen tps, ScopedReg tps θ r :=
    fun r hr => hsc r ((containsRegion_gen_iff_mem_allRegionsGen himp_none r τ).mpr hr)
  generalize hrs : τ.allRegionsGen tps = rs at hsub
  clear hrs
  induction rs with
  | nil => rfl
  | cons r rs ih =>
    have hr_sc := hsub r List.mem_cons_self
    rw [List.map_cons, List.map_cons, List.flatMap_cons, List.map_append]
    dsimp only [expandByCounts]
    rw [ih (fun r' hr' => hsub r' (List.mem_cons_of_mem _ hr'))]
    congr 1
    have hmap_eq : (mapRegion tps θ r).map (fun c => (R.flatMap (mapRegion tps θ)).contains c) =
        List.replicate (mapRegion tps θ r).length (R.contains r) := by
      apply List.eq_replicate_iff.mpr
      refine ⟨by simp, ?_⟩
      intro b hb
      rw [List.mem_map] at hb
      rcases hb with ⟨c, hc, rfl⟩
      exact flatMap_mapRegion_contains_iff_multi hval himp_uniq htp_uniq hR hr_sc hc
    exact hmap_eq.symm

theorem allRegions_substGTySym_len_eq_multi {tps : List TyParamDecl}
    {fnRegs : List LLBC.RegionVar} {θ : TySubst} (hval : ValidTySubstMulti tps fnRegs θ)
    (himp : ∀ tp ∈ tps, tp.noBorrows = false → ∃ r_tp, tp.implicitRegion = some r_tp)
    (himp_uniq : ∀ tp ∈ tps, ∀ tp' ∈ tps, tp'.id ≠ tp.id →
      tp.implicitRegion.isSome → tp'.implicitRegion ≠ tp.implicitRegion)
    (τ : GTy) (hsh : τ.nestedMutShapeOkGen tps = true)
    (hexp : ∀ ρ ∈ τ.allExplicitRegions, ExplicitRegScoped tps θ ρ) :
    (substGTySym θ τ).allRegions.length = (regionCountsGen tps θ τ).sum := by
  rw [substGTySym_allRegions_eq_flatMap_multi hval himp himp_uniq τ hsh (fun ρ hρ => (hexp ρ hρ).1)]
  dsimp only [regionCountsGen]
  induction τ.allRegionsGen tps with
  | nil => rfl
  | cons r rs ih => simp [List.flatMap_cons, List.sum_cons, ih]

theorem projPosMaskGen_has_true_of_kept_multi {tps : List TyParamDecl}
    {fnRegs : List LLBC.RegionVar} {θ : TySubst} (hval : ValidTySubstMulti tps fnRegs θ)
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
    ∃ b ∈ expandByCounts (regionCountsGen tps θ τ) (projPosMaskGen tps τ R), b = true := by
  rw [expandByCounts_projPosMaskGen_eq hval himp himp_none himp_uniq htp_uniq τ R hsh hexp hsc hR]
  have hne_nil : R.flatMap (mapRegion tps θ) ≠ [] := List.isEmpty_eq_false_iff.mp hne
  obtain ⟨c, hc⟩ := List.exists_mem_of_ne_nil _ hne_nil
  rw [List.mem_flatMap] at hc
  obtain ⟨r, hrR, hcr⟩ := hc
  have hτ_in : τ.containsRegion tps r = true := hR_in r hrR
  have hc_τ : (substGTySym θ τ).containsRegion c = true :=
    (substGTySym_containsRegion_iff_multi hval himp himp_none himp_uniq hsh (fun ρ hρ => (hexp ρ hρ).1) c).mpr
      ⟨r, hτ_in, hcr⟩
  have hc_all : c ∈ (substGTySym θ τ).allRegions :=
    (containsRegion_llbc_iff_mem_allRegions (substGTySym θ τ) c).mp hc_τ
  refine ⟨(R.flatMap (mapRegion tps θ)).contains c,
    List.mem_map.mpr ⟨c, hc_all, rfl⟩,
    List.contains_iff_mem.mpr (List.mem_flatMap.mpr ⟨r, hrR, hcr⟩)⟩

mutual
theorem regionCountsGen_list_eq {tps : List TyParamDecl} {θ : TySubst}
    (l₁ l₂ : GTyList) (heq : l₁.eqUpToRegions l₂ = true)
    (hex₁ : ∀ ρ ∈ l₁.allExplicitRegions, ExplicitRegScoped tps θ ρ)
    (hex₂ : ∀ ρ ∈ l₂.allExplicitRegions, ExplicitRegScoped tps θ ρ) :
    (l₁.allRegionsGen tps).map (fun r => (mapRegion tps θ r).length) =
      (l₂.allRegionsGen tps).map (fun r => (mapRegion tps θ r).length) :=
  match l₁, l₂ with
  | .nil, .nil => rfl
  | .cons h₁ t₁, .cons h₂ t₂ => by
    simp only [GTyList.eqUpToRegions, Bool.and_eq_true] at heq
    simp only [GTyList.allExplicitRegions, List.mem_append] at hex₁ hex₂
    simp only [GTyList.allRegionsGen, List.map_append]
    congr 1
    · exact regionCountsGen_ty_eq h₁ h₂ heq.1 (fun ρ hρ => hex₁ ρ (Or.inl hρ)) (fun ρ hρ => hex₂ ρ (Or.inl hρ))
    · exact regionCountsGen_list_eq t₁ t₂ heq.2 (fun ρ hρ => hex₁ ρ (Or.inr hρ)) (fun ρ hρ => hex₂ ρ (Or.inr hρ))
  | .nil, .cons _ _ | .cons _ _, .nil => by simp [GTyList.eqUpToRegions] at heq

theorem regionCountsGen_adt_eq {tps : List TyParamDecl} {θ : TySubst}
    (s₁ s₂ : GAdtSpec) (heq : s₁.eqUpToRegions s₂ = true)
    (hex₁ : ∀ ρ ∈ s₁.allExplicitRegions, ExplicitRegScoped tps θ ρ)
    (hex₂ : ∀ ρ ∈ s₂.allExplicitRegions, ExplicitRegScoped tps θ ρ) :
    (s₁.allRegionsGen tps).map (fun r => (mapRegion tps θ r).length) =
      (s₂.allRegionsGen tps).map (fun r => (mapRegion tps θ r).length) :=
  match s₁, s₂ with
  | .mk _ args₁ _ _ _ _ _ _ rs₁ _, .mk _ args₂ _ _ _ _ _ _ rs₂ _ => by
    simp only [GAdtSpec.eqUpToRegions, Bool.and_eq_true, beq_iff_eq] at heq
    rcases heq with ⟨⟨⟨⟨⟨⟨⟨⟨⟨_, hargs⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, hlen⟩, _⟩
    simp only [GAdtSpec.allExplicitRegions, List.mem_append] at hex₁ hex₂
    simp only [GAdtSpec.allRegionsGen, List.map_append]
    have hrs1 : rs₁.map (fun r => (mapRegion tps θ r).length) = List.replicate rs₁.length 1 := by
      apply List.eq_replicate_iff.mpr
      refine ⟨by simp, ?_⟩
      intro k hk; rw [List.mem_map] at hk
      rcases hk with ⟨r, hr, rfl⟩
      rw [(hex₁ r (Or.inl hr)).mapRegion_eq]; rfl
    have hrs2 : rs₂.map (fun r => (mapRegion tps θ r).length) = List.replicate rs₂.length 1 := by
      apply List.eq_replicate_iff.mpr
      refine ⟨by simp, ?_⟩
      intro k hk; rw [List.mem_map] at hk
      rcases hk with ⟨r, hr, rfl⟩
      rw [(hex₂ r (Or.inl hr)).mapRegion_eq]; rfl
    congr 1
    · rw [hrs1, hrs2, hlen]
    · exact regionCountsGen_list_eq args₁ args₂ hargs (fun ρ hρ => hex₁ ρ (Or.inr hρ)) (fun ρ hρ => hex₂ ρ (Or.inr hρ))

theorem regionCountsGen_ty_eq {tps : List TyParamDecl} {θ : TySubst}
    (τ₁ τ₂ : GTy) (heq : τ₁.eqUpToRegions τ₂ = true)
    (hex₁ : ∀ ρ ∈ τ₁.allExplicitRegions, ExplicitRegScoped tps θ ρ)
    (hex₂ : ∀ ρ ∈ τ₂.allExplicitRegions, ExplicitRegScoped tps θ ρ) :
    regionCountsGen tps θ τ₁ = regionCountsGen tps θ τ₂ :=
  match τ₁, τ₂ with
  | .bool, .bool | .int, .int | .unit, .unit | .rawPtr _, .rawPtr _ => rfl
  | .pair a₀ a₁, .pair b₀ b₁ | .sum a₀ a₁, .sum b₀ b₁ => by
    simp only [GTy.eqUpToRegions, Bool.and_eq_true] at heq
    simp only [GTy.allExplicitRegions, List.mem_append] at hex₁ hex₂
    simp only [regionCountsGen, GTy.allRegionsGen, List.map_append]
    congr 1
    · exact regionCountsGen_ty_eq a₀ b₀ heq.1 (fun ρ hρ => hex₁ ρ (Or.inl hρ)) (fun ρ hρ => hex₂ ρ (Or.inl hρ))
    · exact regionCountsGen_ty_eq a₁ b₁ heq.2 (fun ρ hρ => hex₁ ρ (Or.inr hρ)) (fun ρ hρ => hex₂ ρ (Or.inr hρ))
  | .ref ρ₁ a, .ref ρ₂ b | .refMut ρ₁ a, .refMut ρ₂ b => by
    simp only [GTy.eqUpToRegions] at heq
    simp only [GTy.allExplicitRegions, List.mem_cons] at hex₁ hex₂
    simp only [regionCountsGen, GTy.allRegionsGen, List.map_cons]
    rw [(hex₁ ρ₁ (Or.inl rfl)).mapRegion_eq, (hex₂ ρ₂ (Or.inl rfl)).mapRegion_eq]
    exact congrArg (_ :: ·) (regionCountsGen_ty_eq a b heq
      (fun ρ hρ => hex₁ ρ (Or.inr hρ)) (fun ρ hρ => hex₂ ρ (Or.inr hρ)))
  | .unsafeCell a, .unsafeCell b => by
    simp only [GTy.eqUpToRegions] at heq
    exact regionCountsGen_ty_eq a b heq hex₁ hex₂
  | .adt s₁, .adt s₂ => regionCountsGen_adt_eq s₁ s₂ heq hex₁ hex₂
  | .tvar α, .tvar β => by
    simp only [GTy.eqUpToRegions, beq_iff_eq] at heq; subst heq; rfl
  | .bool, .int | .bool, .unit | .bool, .pair _ _ | .bool, .sum _ _
  | .bool, .ref _ _ | .bool, .refMut _ _ | .bool, .rawPtr _ | .bool, .unsafeCell _ | .bool, .adt _ | .bool, .tvar _
  | .int, .bool | .int, .unit | .int, .pair _ _ | .int, .sum _ _
  | .int, .ref _ _ | .int, .refMut _ _ | .int, .rawPtr _ | .int, .unsafeCell _ | .int, .adt _ | .int, .tvar _
  | .unit, .bool | .unit, .int | .unit, .pair _ _ | .unit, .sum _ _
  | .unit, .ref _ _ | .unit, .refMut _ _ | .unit, .rawPtr _ | .unit, .unsafeCell _ | .unit, .adt _ | .unit, .tvar _
  | .pair _ _, .bool | .pair _ _, .int | .pair _ _, .unit | .pair _ _, .sum _ _
  | .pair _ _, .ref _ _ | .pair _ _, .refMut _ _ | .pair _ _, .rawPtr _ | .pair _ _, .unsafeCell _ | .pair _ _, .adt _ | .pair _ _, .tvar _
  | .sum _ _, .bool | .sum _ _, .int | .sum _ _, .unit | .sum _ _, .pair _ _
  | .sum _ _, .ref _ _ | .sum _ _, .refMut _ _ | .sum _ _, .rawPtr _ | .sum _ _, .unsafeCell _ | .sum _ _, .adt _ | .sum _ _, .tvar _
  | .ref _ _, .bool | .ref _ _, .int | .ref _ _, .unit | .ref _ _, .pair _ _
  | .ref _ _, .sum _ _ | .ref _ _, .refMut _ _ | .ref _ _, .rawPtr _ | .ref _ _, .unsafeCell _ | .ref _ _, .adt _ | .ref _ _, .tvar _
  | .refMut _ _, .bool | .refMut _ _, .int | .refMut _ _, .unit | .refMut _ _, .pair _ _
  | .refMut _ _, .sum _ _ | .refMut _ _, .ref _ _ | .refMut _ _, .rawPtr _ | .refMut _ _, .unsafeCell _ | .refMut _ _, .adt _ | .refMut _ _, .tvar _
  | .rawPtr _, .bool | .rawPtr _, .int | .rawPtr _, .unit | .rawPtr _, .pair _ _
  | .rawPtr _, .sum _ _ | .rawPtr _, .ref _ _ | .rawPtr _, .refMut _ _ | .rawPtr _, .unsafeCell _ | .rawPtr _, .adt _ | .rawPtr _, .tvar _
  | .unsafeCell _, .bool | .unsafeCell _, .int | .unsafeCell _, .unit | .unsafeCell _, .pair _ _
  | .unsafeCell _, .sum _ _ | .unsafeCell _, .ref _ _ | .unsafeCell _, .refMut _ _ | .unsafeCell _, .rawPtr _ | .unsafeCell _, .adt _ | .unsafeCell _, .tvar _
  | .adt _, .bool | .adt _, .int | .adt _, .unit | .adt _, .pair _ _
  | .adt _, .sum _ _ | .adt _, .ref _ _ | .adt _, .refMut _ _ | .adt _, .rawPtr _ | .adt _, .unsafeCell _ | .adt _, .tvar _
  | .tvar _, .bool | .tvar _, .int | .tvar _, .unit | .tvar _, .pair _ _
  | .tvar _, .sum _ _ | .tvar _, .ref _ _ | .tvar _, .refMut _ _ | .tvar _, .rawPtr _ | .tvar _, .unsafeCell _ | .tvar _, .adt _ => by
    simp [GTy.eqUpToRegions] at heq
end

theorem list_filterMap_filter_pair {α : Type} (keep : α → Bool)
    (g : α → LLBCSharp.Ty × List LLBC.RegionVar) :
    ∀ (xs : List α),
      xs.filterMap (fun x => if keep x then some (g x) else none) = (xs.filter keep).map g
  | [] => rfl
  | x :: xs => by
    rw [List.filterMap_cons, List.filter_cons]
    cases hk : keep x <;> simp [list_filterMap_filter_pair keep g xs]

theorem maskCoverEqGen_subst_multi {tps : List TyParamDecl} {fnRegs : List LLBC.RegionVar}
    {θ : TySubst} (hval : ValidTySubstMulti tps fnRegs θ)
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
    subst hcov; rfl
  | cons p₀ bs_rest =>
    have hls_ne : ls ≠ [] := by intro h; simp [maskCoverEqGen, h] at hcov
    let τ₀ := p₀.1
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
        let ks := regionCountsGen tps θ τ₀
        have hk_eq_b : ∀ p ∈ p₀ :: bs_rest, regionCountsGen tps θ p.1 = ks := fun p hp =>
          (regionCountsGen_ty_eq _ _ (hagree.1 p hp)
            (hbs_sc p₀ List.mem_cons_self).2.1 (hbs_sc p hp).2.1).symm
        have hk_eq_l : ∀ p ∈ ls, regionCountsGen tps θ p.1 = ks := fun p hp =>
          (regionCountsGen_ty_eq _ _ (hagree.2 p hp)
            (hbs_sc p₀ List.mem_cons_self).2.1 (hls_sc p hp).2.1).symm
        have hk_len_b : ∀ p ∈ p₀ :: bs_rest, (projPosMaskGen tps p.1 p.2).length = ks.length := by
          intro p hp
          have hlen := congrArg List.length (hk_eq_b p hp)
          simp only [regionCountsGen, List.length_map] at hlen
          simpa [projPosMaskGen] using hlen
        have hk_len_l : ∀ p ∈ ls, (projPosMaskGen tps p.1 p.2).length = ks.length := by
          intro p hp
          have hlen := congrArg List.length (hk_eq_l p hp)
          simp only [regionCountsGen, List.length_map] at hlen
          simpa [projPosMaskGen] using hlen
        have hdrop_b : ∀ p ∈ p₀ :: bs_rest, keep p = false →
            (expandByCounts ks (projPosMaskGen tps p.1 p.2)).all (· == false) = true := by
          intro p hp hkf
          rw [← hk_eq_b p hp]
          have hsc := hbs_sc p hp
          rw [expandByCounts_projPosMaskGen_eq hval himp himp_none himp_uniq htp_uniq
            p.1 p.2 hsc.1 hsc.2.1 hsc.2.2.1 hsc.2.2.2.1]
          have hem : p.2.flatMap (mapRegion tps θ) = [] := by
            simp only [keep, Bool.not_eq_false', List.isEmpty_iff] at hkf; exact hkf
          rw [hem, List.all_eq_true]
          intro x hx; rw [LLBCSharp.projPosMask, List.mem_map] at hx
          rcases hx with ⟨c, _, rfl⟩; simp
        have hdrop_l : ∀ p ∈ ls, keep p = false →
            (expandByCounts ks (projPosMaskGen tps p.1 p.2)).all (· == false) = true := by
          intro p hp hkf
          rw [← hk_eq_l p hp]
          have hsc := hls_sc p hp
          rw [expandByCounts_projPosMaskGen_eq hval himp himp_none himp_uniq htp_uniq
            p.1 p.2 hsc.1 hsc.2.1 hsc.2.2.1 hsc.2.2.2.1]
          have hem : p.2.flatMap (mapRegion tps θ) = [] := by
            simp only [keep, Bool.not_eq_false', List.isEmpty_iff] at hkf; exact hkf
          rw [hem, List.all_eq_true]
          intro x hx; rw [LLBCSharp.projPosMask, List.mem_map] at hx
          rcases hx with ⟨c, _, rfl⟩; simp
        have hlen_k : (τ₀.allRegionsGen tps).length = ks.length := by simp [ks, regionCountsGen]
        rw [hlen_k] at hcb hcl
        have hmc_b := maskCounts_filterExpand ks keep (fun p => projPosMaskGen tps p.1 p.2)
          (p₀ :: bs_rest) hk_len_b hdrop_b hcb
        have hmc_l := maskCounts_filterExpand ks keep (fun p => projPosMaskGen tps p.1 p.2)
          ls hk_len_l hdrop_l hcl
        have hpos_b : ∀ p ∈ p₀ :: bs_rest, keep p = true →
            ∃ b ∈ expandByCounts ks (projPosMaskGen tps p.1 p.2), b = true := by
          intro p hp hkt
          rw [← hk_eq_b p hp]
          have hsc := hbs_sc p hp
          exact projPosMaskGen_has_true_of_kept_multi hval himp himp_none himp_uniq htp_uniq
            p.1 p.2 hsc.1 hsc.2.1 hsc.2.2.1 hsc.2.2.2.1 hsc.2.2.2.2
            (by simpa [keep] using hkt)
        have hpos_l : ∀ p ∈ ls, keep p = true →
            ∃ b ∈ expandByCounts ks (projPosMaskGen tps p.1 p.2), b = true := by
          intro p hp hkt
          rw [← hk_eq_l p hp]
          have hsc := hls_sc p hp
          exact projPosMaskGen_has_true_of_kept_multi hval himp himp_none himp_uniq htp_uniq
            p.1 p.2 hsc.1 hsc.2.1 hsc.2.2.1 hsc.2.2.2.1 hsc.2.2.2.2
            (by simpa [keep] using hkt)
        rw [hfm_eq, hfm_eq]
        cases hf_b : (p₀ :: bs_rest).filter keep with
        | nil =>
          simp only [hf_b, List.map_nil, LLBCSharp.maskCounts, Option.some.injEq] at hmc_b
          have hls_nil := maskCounts_all_zero_of_filterExpand ks keep (fun p => projPosMaskGen tps p.1 p.2)
            ls hk_len_l hpos_l hcl hmc_b.symm
          simp [hls_nil, LLBCSharp.maskCoverEq]
        | cons b₀ bt =>
          have hls_f_ne : ls.filter keep ≠ [] := by
            intro hf_l
            simp only [hf_l, List.map_nil, LLBCSharp.maskCounts, Option.some.injEq] at hmc_l
            have hbs_nil := maskCounts_all_zero_of_filterExpand ks keep (fun p => projPosMaskGen tps p.1 p.2)
              (p₀ :: bs_rest) hk_len_b hpos_b hcb hmc_l.symm
            rw [hbs_nil] at hf_b; cases hf_b
          have h_is_l : ((ls.filter keep).map (fun p => (substGTySym θ p.1, p.2.flatMap (mapRegion tps θ)))).isEmpty = false := by
            cases hf_l : ls.filter keep with
            | nil => exact absurd hf_l hls_f_ne
            | cons _ _ => rfl
          have hb₀_mem : b₀ ∈ p₀ :: bs_rest := (List.mem_filter.mp (hf_b ▸ List.mem_cons_self)).1
          have heq_τ₀_b₀ : LLBCSharp.EqUpToRegions (substGTySym θ τ₀) (substGTySym θ b₀.1) :=
            eqUpToRegions_substGTySym_of_eqUpToRegions (hagree.1 b₀ hb₀_mem) θ
          have hlen_b₀ : (substGTySym θ b₀.1).allRegions.length = ks.sum := by
            rw [allRegions_substGTySym_len_eq_multi hval himp himp_uniq b₀.1 (hbs_sc b₀ hb₀_mem).1 (hbs_sc b₀ hb₀_mem).2.1,
              hk_eq_b b₀ hb₀_mem]
          have hagree_c_b : ((b₀ :: bt).map (fun p => (substGTySym θ p.1, p.2.flatMap (mapRegion tps θ)))).all
              (fun p => decide (LLBCSharp.EqUpToRegions (substGTySym θ b₀.1) p.1)) = true := by
            rw [List.all_eq_true]; intro q hq
            rw [← hf_b, List.mem_map] at hq
            obtain ⟨p, hp_f, rfl⟩ := hq
            have hp_mem := (List.mem_filter.mp hp_f).1
            exact decide_eq_true (heq_τ₀_b₀.symm.trans (eqUpToRegions_substGTySym_of_eqUpToRegions (hagree.1 p hp_mem) θ))
          have hagree_c_l : ((ls.filter keep).map (fun p => (substGTySym θ p.1, p.2.flatMap (mapRegion tps θ)))).all
              (fun p => decide (LLBCSharp.EqUpToRegions (substGTySym θ b₀.1) p.1)) = true := by
            rw [List.all_eq_true]; intro q hq
            rw [List.mem_map] at hq
            obtain ⟨p, hp_f, rfl⟩ := hq
            have hp_mem := (List.mem_filter.mp hp_f).1
            exact decide_eq_true (heq_τ₀_b₀.symm.trans (eqUpToRegions_substGTySym_of_eqUpToRegions (hagree.2 p hp_mem) θ))
          have hmc_b' : LLBCSharp.maskCounts (substGTySym θ b₀.1).allRegions.length
              ((b₀ :: bt).map (fun p => LLBCSharp.projPosMask (substGTySym θ p.1) (p.2.flatMap (mapRegion tps θ)))) =
              some (expandByCounts ks c_b) := by
            rw [hlen_b₀, ← hmc_b, hf_b]
            congr 1; apply List.map_congr_left
            intro p hp
            have hpm := (List.mem_filter.mp (hf_b ▸ hp)).1
            have hsc := hbs_sc p hpm
            rw [← hk_eq_b p hpm]
            exact (expandByCounts_projPosMaskGen_eq hval himp himp_none himp_uniq htp_uniq
              p.1 p.2 hsc.1 hsc.2.1 hsc.2.2.1 hsc.2.2.2.1).symm
          have hmc_l' : LLBCSharp.maskCounts (substGTySym θ b₀.1).allRegions.length
              (((ls.filter keep).map (fun p => (substGTySym θ p.1, p.2.flatMap (mapRegion tps θ)))).map
                (fun p => LLBCSharp.projPosMask p.1 p.2)) = some (expandByCounts ks c_b) := by
            rw [hlen_b₀, ← hmc_l, List.map_map]
            congr 1; apply List.map_congr_left
            intro p hp
            have hpm := (List.mem_filter.mp hp).1
            have hsc := hls_sc p hpm
            dsimp only [Function.comp_def]
            rw [← hk_eq_l p hpm]
            exact (expandByCounts_projPosMaskGen_eq hval himp himp_none himp_uniq htp_uniq
              p.1 p.2 hsc.1 hsc.2.1 hsc.2.2.1 hsc.2.2.2.1).symm
          simp only [List.map_cons, LLBCSharp.maskCoverEq, h_is_l, Bool.false_eq_true, ↓reduceIte]
          have hagree_all : (((substGTySym θ b₀.1, b₀.2.flatMap (mapRegion tps θ)) ::
                bt.map (fun p => (substGTySym θ p.1, p.2.flatMap (mapRegion tps θ)))).all
                (fun p => decide (LLBCSharp.EqUpToRegions (substGTySym θ b₀.1) p.1)) &&
              ((ls.filter keep).map (fun p => (substGTySym θ p.1, p.2.flatMap (mapRegion tps θ)))).all
                (fun p => decide (LLBCSharp.EqUpToRegions (substGTySym θ b₀.1) p.1))) = true := by
            simpa [List.map_cons] using And.intro hagree_c_b hagree_c_l
          simp only [hagree_all, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
          have hmc_b'' : LLBCSharp.maskCounts (substGTySym θ b₀.1).allRegions.length
              (LLBCSharp.projPosMask (substGTySym θ b₀.1) (b₀.2.flatMap (mapRegion tps θ)) ::
                (bt.map (fun p => (substGTySym θ p.1, p.2.flatMap (mapRegion tps θ)))).map
                (fun p => LLBCSharp.projPosMask p.1 p.2)) = some (expandByCounts ks c_b) := by
            simpa [List.map_cons, List.map_map, Function.comp_def] using hmc_b'
          rw [hmc_b'', hmc_l']
          simp [expandByCounts_all_le_one ks c_b hcb_le1]

theorem maskCounts_append_eq (n : Nat) :
    ∀ {ms₁ ms₂ : List (List Bool)} {c₁ c₂ : List Nat},
      LLBCSharp.maskCounts n ms₁ = some c₁ → LLBCSharp.maskCounts n ms₂ = some c₂ →
      LLBCSharp.maskCounts n (ms₁ ++ ms₂) = some (List.zipWith (· + ·) c₁ c₂)
  | [], ms₂, c₁, c₂, h₁, h₂ => by
    simp only [LLBCSharp.maskCounts, Option.some.injEq] at h₁
    subst h₁
    have hc₂ : c₂.length = n := maskCounts_len_of_some h₂
    have hzip : List.zipWith (· + ·) (List.replicate n 0) c₂ = c₂ := by
      clear h₂ ms₂
      induction c₂ generalizing n with
      | nil => simp at hc₂; subst hc₂; rfl
      | cons x xs ih =>
        cases n with
        | zero => simp at hc₂
        | succ m =>
          simp only [List.length_cons, Nat.succ.injEq] at hc₂
          simp [List.replicate_succ, List.zipWith_cons_cons, ih m hc₂]
    simpa [hzip] using h₂
  | m :: ms₁, ms₂, c₁, c₂, h₁, h₂ => by
    dsimp only [LLBCSharp.maskCounts] at h₁
    cases hm : m.length == n with
    | false => rw [hm] at h₁; simp at h₁
    | true =>
      rw [hm] at h₁
      cases hrec : LLBCSharp.maskCounts n ms₁ with
      | none => rw [hrec] at h₁; cases h₁
      | some cs₁ =>
        rw [hrec] at h₁; simp only [↓reduceIte, Option.map_some, Option.some.injEq] at h₁; subst h₁
        have ih := maskCounts_append_eq n hrec h₂
        simp only [List.cons_append, LLBCSharp.maskCounts, hm, ↓reduceIte, ih, Option.map_some,
          Option.some.injEq]
        have hlen1 := maskCounts_len_of_some hrec
        have hlen2 := maskCounts_len_of_some h₂
        have hml : m.length = n := beq_iff_eq.mp hm
        clear hrec h₂ ih hm
        have hzip_reassoc : ∀ (m : List Bool) (xs₁ xs₂ : List Nat),
            m.length = xs₁.length → xs₁.length = xs₂.length →
            List.zipWith (· + ·) (List.zipWith (fun b c => c + if b then 1 else 0) m xs₁) xs₂ =
              List.zipWith (fun b c => c + if b then 1 else 0) m (List.zipWith (· + ·) xs₁ xs₂) := by
          intro m xs₁ xs₂ hm1 hm2
          induction m generalizing xs₁ xs₂ with
          | nil =>
            cases xs₁ <;> cases xs₂ <;> simp at hm1 hm2 ⊢
          | cons b bs ih_m =>
            cases xs₁ with
            | nil => simp at hm1
            | cons x₁ xs₁ =>
              cases xs₂ with
              | nil => simp at hm2
              | cons x₂ xs₂ =>
                simp only [List.length_cons, Nat.succ.injEq] at hm1 hm2
                simp only [List.zipWith_cons_cons, List.cons.injEq]
                exact ⟨by omega, ih_m xs₁ xs₂ hm1 hm2⟩
        exact (hzip_reassoc m cs₁ c₂ (hml.trans hlen1.symm) (hlen1.trans hlen2.symm)).symm

theorem maskCounts_split_nodup (τ : LLBCSharp.Ty) :
    ∀ {cs : List LLBC.RegionVar}, cs.Nodup →
      LLBCSharp.maskCounts τ.allRegions.length (cs.map (fun c => LLBCSharp.projPosMask τ [c])) =
        some (τ.allRegions.map (fun x => if cs.contains x then 1 else 0))
  | [], _ => by
    simp only [List.map_nil, LLBCSharp.maskCounts, Option.some.injEq]
    induction τ.allRegions with
    | nil => rfl
    | cons _ _ ih => simp [List.replicate_succ, ih]
  | c :: cs, hnd => by
    rw [List.nodup_cons] at hnd
    have ih := maskCounts_split_nodup τ hnd.2
    have hlen : (((LLBCSharp.projPosMask τ [c]).length == τ.allRegions.length) = true) := by
      simp [LLBCSharp.projPosMask]
    rw [List.map_cons, LLBCSharp.maskCounts, hlen, ih]
    simp only [↓reduceIte, Option.map_some, Option.some.injEq, LLBCSharp.projPosMask]
    clear ih hlen
    induction τ.allRegions with
    | nil => rfl
    | cons x xs ihx =>
      simp only [List.map_cons, List.zipWith_cons_cons, List.cons.injEq]
      refine ⟨?_, ihx⟩
      by_cases hxc : x = c
      · subst hxc; simp [hnd.1]
      · by_cases hxm : x ∈ cs <;> simp [hxm, hxc]

mutual
theorem llbcTyList_eqUpToRegions_allRegions_len :
    ∀ {l₁ l₂ : LLBC.TyList}, LLBC.TyList.EqUpToRegions l₁ l₂ → l₁.allRegions.length = l₂.allRegions.length
  | _, _, .nil => rfl
  | _, _, .cons hh ht => by
    simp [LLBC.TyList.allRegions, llbcTy_eqUpToRegions_allRegions_len hh,
      llbcTyList_eqUpToRegions_allRegions_len ht]

theorem llbcAdtSpec_eqUpToRegions_allRegions_len :
    ∀ {s₁ s₂ : LLBC.AdtSpec}, LLBC.AdtSpec.EqUpToRegions s₁ s₂ → s₁.allRegions.length = s₂.allRegions.length
  | _, _, .mk hlen hargs => by
    simp [LLBC.AdtSpec.allRegions_eq, LLBC.AdtSpec.regionArgs, LLBC.AdtSpec.typeArgs,
      hlen, llbcTyList_eqUpToRegions_allRegions_len hargs]

theorem llbcTy_eqUpToRegions_allRegions_len :
    ∀ {τ₁ τ₂ : LLBC.Ty}, LLBC.Ty.EqUpToRegions τ₁ τ₂ → τ₁.allRegions.length = τ₂.allRegions.length
  | _, _, .bool | _, _, .int | _, _, .unit => rfl
  | _, _, .rawPtr _ => by simp [LLBC.Ty.allRegions]
  | _, _, .unsafeCell h => by
    dsimp only [LLBC.Ty.allRegions]; exact llbcTy_eqUpToRegions_allRegions_len h
  | _, _, .ref _ _ h | _, _, .refMut _ _ h => by
    simp [LLBC.Ty.allRegions, llbcTy_eqUpToRegions_allRegions_len h]
  | _, _, .pair h₀ h₁ | _, _, .sum h₀ h₁ => by
    simp [LLBC.Ty.allRegions, llbcTy_eqUpToRegions_allRegions_len h₀,
      llbcTy_eqUpToRegions_allRegions_len h₁]
  | _, _, .adt h => llbcAdtSpec_eqUpToRegions_allRegions_len h
end

theorem symTy_eqUpToRegions_allRegions_len :
    ∀ {τ₁ τ₂ : LLBCSharp.Ty}, LLBCSharp.EqUpToRegions τ₁ τ₂ → τ₁.allRegions.length = τ₂.allRegions.length
  | _, _, .bool | _, _, .int | _, _, .unit => rfl
  | _, _, .rawPtr _ => by simp [LLBCSharp.Ty.allRegions]
  | _, _, .unsafeCell h => by
    dsimp only [LLBCSharp.Ty.allRegions]; exact symTy_eqUpToRegions_allRegions_len h
  | _, _, .ref _ _ h | _, _, .refMut _ _ h => by
    simp [LLBCSharp.Ty.allRegions, symTy_eqUpToRegions_allRegions_len h]
  | _, _, .pair h₀ h₁ | _, _, .sum h₀ h₁ => by
    simp [LLBCSharp.Ty.allRegions, symTy_eqUpToRegions_allRegions_len h₀,
      symTy_eqUpToRegions_allRegions_len h₁]
  | _, _, .adt h => llbcAdtSpec_eqUpToRegions_allRegions_len h

theorem maskCoverEq_congr_parts
    {bs bs' ls ls' : List (LLBCSharp.Ty × List LLBC.RegionVar)}
    (hb_emp : bs'.isEmpty = bs.isEmpty) (hl_emp : ls'.isEmpty = ls.isEmpty)
    (hb_ty : ∀ b₀ ∈ bs, ∀ b ∈ bs', LLBCSharp.EqUpToRegions b₀.1 b.1)
    (hl_ty : ∀ b₀ ∈ bs, ∀ l ∈ ls', LLBCSharp.EqUpToRegions b₀.1 l.1)
    (hb_cnt : ∀ b₀ ∈ bs,
      LLBCSharp.maskCounts b₀.1.allRegions.length (bs'.map (fun p => LLBCSharp.projPosMask p.1 p.2)) =
      LLBCSharp.maskCounts b₀.1.allRegions.length (bs.map (fun p => LLBCSharp.projPosMask p.1 p.2)))
    (hl_cnt : ∀ b₀ ∈ bs,
      LLBCSharp.maskCounts b₀.1.allRegions.length (ls'.map (fun p => LLBCSharp.projPosMask p.1 p.2)) =
      LLBCSharp.maskCounts b₀.1.allRegions.length (ls.map (fun p => LLBCSharp.projPosMask p.1 p.2)))
    (hcov : LLBCSharp.maskCoverEq bs ls = true) :
    LLBCSharp.maskCoverEq bs' ls' = true := by
  cases bs with
  | nil =>
    simp only [LLBCSharp.maskCoverEq, List.isEmpty_iff] at hcov
    subst hcov
    have hb' : bs' = [] := List.isEmpty_iff.mp hb_emp
    have hl' : ls' = [] := List.isEmpty_iff.mp hl_emp
    subst hb' hl'; rfl
  | cons b₀ bt =>
    cases bs' with
    | nil => simp at hb_emp
    | cons b₀' bt' =>
      have hls_ne : ls ≠ [] := by intro h; simp [LLBCSharp.maskCoverEq, h] at hcov
      have hls_e : ls.isEmpty = false := List.isEmpty_eq_false_iff.mpr hls_ne
      have hls'_e : ls'.isEmpty = false := hl_emp.trans hls_e
      have hcov' := hcov
      simp only [LLBCSharp.maskCoverEq, hls_e, Bool.false_eq_true, ↓reduceIte] at hcov'
      have heq₀ : LLBCSharp.EqUpToRegions b₀.1 b₀'.1 := hb_ty b₀ List.mem_cons_self b₀' List.mem_cons_self
      have hlen_eq : b₀'.1.allRegions.length = b₀.1.allRegions.length :=
        symTy_eqUpToRegions_allRegions_len heq₀.symm
      have hagree_b' : (b₀' :: bt').all (fun p => decide (LLBCSharp.EqUpToRegions b₀'.1 p.1)) = true := by
        rw [List.all_eq_true]; intro p hp
        exact decide_eq_true (heq₀.symm.trans (hb_ty b₀ List.mem_cons_self p hp))
      have hagree_l' : ls'.all (fun p => decide (LLBCSharp.EqUpToRegions b₀'.1 p.1)) = true := by
        rw [List.all_eq_true]; intro p hp
        exact decide_eq_true (heq₀.symm.trans (hl_ty b₀ List.mem_cons_self p hp))
      have hagree_orig : ((b₀ :: bt).all (fun p => decide (LLBCSharp.EqUpToRegions b₀.1 p.1)) &&
          ls.all (fun p => decide (LLBCSharp.EqUpToRegions b₀.1 p.1))) = true := by
        cases ha : ((b₀ :: bt).all (fun p => decide (LLBCSharp.EqUpToRegions b₀.1 p.1)) &&
            ls.all (fun p => decide (LLBCSharp.EqUpToRegions b₀.1 p.1)))
        · rw [ha] at hcov'; cases hcov'
        · rfl
      simp only [hagree_orig, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hcov'
      simp only [LLBCSharp.maskCoverEq, hls'_e, Bool.false_eq_true, ↓reduceIte,
        hagree_b', hagree_l', Bool.and_self, Bool.not_true, hlen_eq]
      rw [hb_cnt b₀ List.mem_cons_self, hl_cnt b₀ List.mem_cons_self]
      exact hcov'

theorem maskCounts_perm (n : Nat) :
    ∀ {ms₁ ms₂ : List (List Bool)}, ms₁.Perm ms₂ →
      LLBCSharp.maskCounts n ms₁ = LLBCSharp.maskCounts n ms₂
  | _, _, .nil => rfl
  | _, _, .cons x h => by
    dsimp only [LLBCSharp.maskCounts]
    rw [maskCounts_perm n h]
  | _, _, .swap x y l => by
    dsimp only [LLBCSharp.maskCounts]
    cases hx : x.length == n with
    | false => cases hy : y.length == n <;> simp
    | true =>
      cases hy : y.length == n with
      | false => simp only [↓reduceIte, Bool.false_eq_true]; cases LLBCSharp.maskCounts n l <;> rfl
      | true =>
        simp only [↓reduceIte]
        cases hrec : LLBCSharp.maskCounts n l with
      | none => rfl
      | some cs =>
        simp only [Option.map_some, Option.some.injEq]
        have hxl : x.length = n := beq_iff_eq.mp hx
        have hyl : y.length = n := beq_iff_eq.mp hy
        have hcl : cs.length = n := maskCounts_len_of_some hrec
        clear hrec hx hy
        induction x generalizing n y cs with
        | nil =>
          simp at hxl; subst hxl
          cases y <;> cases cs <;> rfl
        | cons b bs ihx =>
          cases n with
          | zero => simp at hxl
          | succ k =>
            cases y with
            | nil => simp at hyl
            | cons b' ys =>
              cases cs with
              | nil => simp at hcl
              | cons c cs' =>
                simp only [List.length_cons, Nat.succ.injEq] at hxl hyl hcl
                simp only [List.zipWith_cons_cons, List.cons.injEq]
                exact ⟨by omega, ihx (n := k) (y := ys) (cs := cs') hxl hyl hcl⟩
  | _, _, .trans h₁ h₂ => (maskCounts_perm n h₁).trans (maskCounts_perm n h₂)

theorem flatMap_swap_perm {α β γ : Type} (g : α → β → List γ) :
    ∀ (xs : List α) (ys : List β),
      (xs.flatMap fun a => ys.flatMap (g a)).Perm (ys.flatMap fun b => xs.flatMap (fun a => g a b))
  | [], ys => by simp
  | x :: xs, ys => by
    simp only [List.flatMap_cons]
    have hcons : (ys.flatMap fun b => g x b ++ xs.flatMap fun a => g a b).Perm
        ((ys.flatMap (g x)) ++ (ys.flatMap fun b => xs.flatMap fun a => g a b)) := by
      induction ys with
      | nil => simp
      | cons y ys ihy =>
        simp only [List.flatMap_cons]
        have h1 : (g x y ++ (xs.flatMap (fun a => g a y) ++ (ys.flatMap (g x) ++ ys.flatMap (fun b => xs.flatMap (fun a => g a b))))).Perm
            (g x y ++ (ys.flatMap (g x) ++ (xs.flatMap (fun a => g a y) ++ ys.flatMap (fun b => xs.flatMap (fun a => g a b))))) :=
          List.Perm.append_left _ (by
            simpa [List.append_assoc] using List.Perm.append_right _ List.perm_append_comm)
        have h0 : ((g x y ++ xs.flatMap (fun a => g a y)) ++
            (ys.flatMap (g x) ++ ys.flatMap (fun b => xs.flatMap (fun a => g a b)))).Perm
            (g x y ++ (xs.flatMap (fun a => g a y) ++
              (ys.flatMap (g x) ++ ys.flatMap (fun b => xs.flatMap (fun a => g a b))))) := by
          simp [List.append_assoc]
        exact ((List.Perm.append_left (g x y ++ xs.flatMap (fun a => g a y)) ihy).trans
          (h0.trans h1)).trans (by simp [List.append_assoc])
    have ih := flatMap_swap_perm g xs ys
    exact (List.Perm.append_left _ ih).trans hcons.symm

theorem maskCounts_append_combine (n : Nat) :
    ∀ (ms₁ ms₂ : List (List Bool)),
      LLBCSharp.maskCounts n (ms₁ ++ ms₂) =
        match LLBCSharp.maskCounts n ms₁, LLBCSharp.maskCounts n ms₂ with
        | some c₁, some c₂ => some (List.zipWith (· + ·) c₁ c₂)
        | _, _ => none
  | [], ms₂ => by
    cases h₂ : LLBCSharp.maskCounts n ms₂ with
    | none => simp [LLBCSharp.maskCounts, h₂]
    | some c₂ =>
      have happ := maskCounts_append_eq n (ms₁ := []) (c₁ := List.replicate n 0) rfl h₂
      rw [List.nil_append, h₂] at happ
      simpa [LLBCSharp.maskCounts, h₂] using happ
  | m :: ms₁, ms₂ => by
    have ih := maskCounts_append_combine n ms₁ ms₂
    dsimp only [List.cons_append, LLBCSharp.maskCounts]
    cases hm : m.length == n with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
    | true =>
      simp only [↓reduceIte, ih]
      cases h₁ : LLBCSharp.maskCounts n ms₁ <;> cases h₂ : LLBCSharp.maskCounts n ms₂ <;>
        simp only [Option.map_none, Option.map_some, Option.some.injEq]
      rename_i c₁ c₂
      have hc₁ := maskCounts_len_of_some h₁
      have hc₂ := maskCounts_len_of_some h₂
      have hml : m.length = n := beq_iff_eq.mp hm
      have hre : ∀ (m₀ : List Bool) (n₀ : Nat) (a₀ b₀ : List Nat),
          m₀.length = n₀ → a₀.length = n₀ → b₀.length = n₀ →
          List.zipWith (fun b c => c + if b = true then 1 else 0) m₀ (List.zipWith (· + ·) a₀ b₀) =
            List.zipWith (· + ·) (List.zipWith (fun b c => c + if b = true then 1 else 0) m₀ a₀) b₀ := by
        intro m₀
        induction m₀ with
        | nil =>
          intro n₀ a₀ b₀ hm₀ ha₀ hb₀
          simp at hm₀; subst hm₀; cases a₀ <;> cases b₀ <;> rfl
        | cons b bs ihm =>
          intro n₀ a₀ b₀ hm₀ ha₀ hb₀
          cases n₀ with
          | zero => simp at hm₀
          | succ k =>
            cases a₀ with
            | nil => simp at ha₀
            | cons x₁ xs₁ =>
              cases b₀ with
              | nil => simp at hb₀
              | cons x₂ xs₂ =>
                simp only [List.length_cons, Nat.succ.injEq] at hm₀ ha₀ hb₀
                simp only [List.zipWith_cons_cons, List.cons.injEq]
                exact ⟨by omega, ihm k xs₁ xs₂ hm₀ ha₀ hb₀⟩
      exact hre m n c₁ c₂ hml hc₁ hc₂

theorem maskCounts_flatMap_congr_eq (n : Nat) {α : Type}
    (f g : α → List (LLBCSharp.Ty × List LLBC.RegionVar)) :
    ∀ xs : List α,
      (∀ x ∈ xs, (f x).isEmpty = (g x).isEmpty ∧
        LLBCSharp.maskCounts n ((f x).map (fun p => LLBCSharp.projPosMask p.1 p.2)) =
        LLBCSharp.maskCounts n ((g x).map (fun p => LLBCSharp.projPosMask p.1 p.2))) →
      (xs.flatMap f).isEmpty = (xs.flatMap g).isEmpty ∧
      LLBCSharp.maskCounts n ((xs.flatMap f).map (fun p => LLBCSharp.projPosMask p.1 p.2)) =
      LLBCSharp.maskCounts n ((xs.flatMap g).map (fun p => LLBCSharp.projPosMask p.1 p.2))
  | [], _ => ⟨rfl, rfl⟩
  | x :: xs, h => by
    have hx := h x List.mem_cons_self
    have ih := maskCounts_flatMap_congr_eq n f g xs (fun y hy => h y (List.mem_cons_of_mem _ hy))
    refine ⟨by
      have his_app : ∀ {α : Type} (a b : List α), (a ++ b).isEmpty = (a.isEmpty && b.isEmpty) := by
        intro α a b; cases a <;> simp
      simp only [List.flatMap_cons, his_app, hx.1, ih.1], ?_⟩
    simp only [List.flatMap_cons, List.map_append]
    rw [maskCounts_append_combine, maskCounts_append_combine, hx.2, ih.2]

theorem split_proj_parts_congr (n : Nat) {cs R' : List LLBC.RegionVar}
    (hnd : cs.Nodup) (τc : LLBCSharp.Ty) (hlen : τc.allRegions.length = n)
    (hsub : ∀ c ∈ R', c ∈ cs ∧ τc.containsRegion c = true) :
    let parts := cs.filterMap (fun c => if R'.contains c && τc.containsRegion c then some (τc, [c]) else none)
    let unf := if R'.isEmpty then [] else [(τc, R')]
    parts.isEmpty = unf.isEmpty ∧
    LLBCSharp.maskCounts n (parts.map (fun p => LLBCSharp.projPosMask p.1 p.2)) =
    LLBCSharp.maskCounts n (unf.map (fun p => LLBCSharp.projPosMask p.1 p.2)) := by
  intro parts unf
  let cs_f := cs.filter (fun c => R'.contains c && τc.containsRegion c)
  have hparts_eq : parts = cs_f.map (fun c => (τc, [c])) := by
    have haux : ∀ (p : LLBC.RegionVar → Bool) (xs : List LLBC.RegionVar),
        xs.filterMap (fun c => if p c then some (τc, [c]) else none) =
          (xs.filter p).map (fun c => (τc, [c])) := by
      intro p xs
      induction xs with
      | nil => rfl
      | cons c cs ih =>
        simp only [List.filterMap_cons, List.filter_cons]
        cases p c <;> simp [ih]
    exact haux _ cs
  have hmem_iff : ∀ c, c ∈ cs_f ↔ c ∈ R' := by
    intro c
    simp only [cs_f, List.mem_filter, Bool.and_eq_true, List.contains_iff_mem]
    exact ⟨fun h => h.2.1, fun h => ⟨(hsub c h).1, h, (hsub c h).2⟩⟩
  have hemp : parts.isEmpty = unf.isEmpty := by
    rw [hparts_eq]
    cases hr : R'.isEmpty
    · obtain ⟨c, hc⟩ := List.exists_mem_of_ne_nil R' (List.isEmpty_eq_false_iff.mp hr)
      have hcf : c ∈ cs_f := (hmem_iff c).mpr hc
      cases hcs : cs_f with
      | nil => rw [hcs] at hcf; cases hcf
      | cons _ _ => simp [unf, hr]
    · have hnil : R' = [] := List.isEmpty_iff.mp hr
      have hcs : cs_f = [] := List.eq_nil_iff_forall_not_mem.mpr (fun c hc => by
        have := (hmem_iff c).mp hc; rw [hnil] at this; cases this)
      simp [unf, hr, hcs]
  refine ⟨hemp, ?_⟩
  have hsp := maskCounts_split_nodup τc (hnd.filter (fun c => R'.contains c && τc.containsRegion c))
  rw [hlen] at hsp
  have hmap_c : List.map (fun p => LLBCSharp.projPosMask p.1 p.2) (cs_f.map (fun c => (τc, [c]))) =
      cs_f.map (fun c => LLBCSharp.projPosMask τc [c]) := by
    rw [List.map_map]; rfl
  have hsp' : LLBCSharp.maskCounts n (cs_f.map (fun c => LLBCSharp.projPosMask τc [c])) =
      some (τc.allRegions.map (fun x => if R'.contains x then 1 else 0)) := by
    rw [hsp]; congr 1; apply List.map_congr_left; intro x _
    by_cases hxr : x ∈ R'
    · have hsubx := hsub x hxr
      simp [hxr, hsubx]
    · simp [hxr]
  rw [hparts_eq, hmap_c, hsp']
  cases hr : R'.isEmpty with
  | true =>
    have hnil : R' = [] := List.isEmpty_iff.mp hr
    subst hnil
    simp only [unf, hr, ↓reduceIte, List.map_nil, LLBCSharp.maskCounts, Option.some.injEq]
    clear hmap_c hemp hsp hsp' hparts_eq hmem_iff hsub cs_f
    rw [← hlen]
    induction τc.allRegions with
    | nil => rfl
    | cons x xs ihx =>
      simp only [List.map_cons, List.length_cons, List.replicate_succ, List.contains_nil,
        Bool.false_eq_true, ↓reduceIte, List.cons.injEq]
      exact ⟨trivial, ihx⟩
  | false =>
    simp only [unf, hr, Bool.false_eq_true, ↓reduceIte, List.map_cons, List.map_nil,
      LLBCSharp.maskCounts, LLBCSharp.projPosMask, List.length_map, hlen, beq_self_eq_true,
      ↓reduceIte, Option.map_some, Option.some.injEq]
    clear hmap_c hemp hsp hsp' hparts_eq hmem_iff hsub cs_f
    rw [← hlen]
    induction τc.allRegions with
    | nil => rfl
    | cons x xs ihx =>
      simp only [List.map_cons, List.length_cons, List.replicate_succ, List.zipWith_cons_cons,
        List.cons.injEq]
      exact ⟨by cases R'.contains x <;> rfl, ihx⟩

theorem mem_dedupSymsAux_imp : ∀ (acc xs : List LLBCSharp.SymId) {σ : LLBCSharp.SymId},
    σ ∈ LLBCSharp.dedupSymsAux acc xs → σ ∈ xs
  | _, [], _, h => by simp [LLBCSharp.dedupSymsAux] at h
  | acc, x :: xs, σ, h => by
    dsimp only [LLBCSharp.dedupSymsAux] at h
    split at h
    · exact List.mem_cons_of_mem _ (mem_dedupSymsAux_imp acc xs h)
    · rcases List.mem_cons.mp h with rfl | h'
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (mem_dedupSymsAux_imp (x :: acc) xs h')

theorem mem_dedupSymsAux_of_mem : ∀ (acc xs : List LLBCSharp.SymId) {σ : LLBCSharp.SymId},
    σ ∉ acc → σ ∈ xs → σ ∈ LLBCSharp.dedupSymsAux acc xs
  | _, [], _, _, h => by cases h
  | acc, x :: xs, σ, hna, hx => by
    dsimp only [LLBCSharp.dedupSymsAux]
    split
    · next hcon =>
      rcases List.mem_cons.mp hx with rfl | hx'
      · exact absurd (List.contains_iff_mem.mp hcon) hna
      · exact mem_dedupSymsAux_of_mem acc xs hna hx'
    · rcases List.mem_cons.mp hx with rfl | hx'
      · exact List.mem_cons_self
      · by_cases hxeq : σ = x
        · exact hxeq ▸ List.mem_cons_self
        · exact List.mem_cons_of_mem _ (mem_dedupSymsAux_of_mem (x :: acc) xs
            (fun hm => by rcases List.mem_cons.mp hm with rfl | hm'; exact hxeq rfl; exact hna hm') hx')

theorem substGAbsProjAt?_projBorrows_eq_of_singleton {tps : List TyParamDecl}
    {fnRegs : List LLBC.RegionVar} {θ : TySubst} (hval : ValidTySubstMulti tps fnRegs θ)
    (himp : ∀ tp ∈ tps, tp.noBorrows = false → ∃ r_tp, tp.implicitRegion = some r_tp)
    (himp_none : ∀ tp ∈ tps, tp.noBorrows = true → tp.implicitRegion = none)
    (himp_uniq : ∀ tp ∈ tps, ∀ tp' ∈ tps, tp'.id ≠ tp.id →
      tp.implicitRegion.isSome → tp'.implicitRegion ≠ tp.implicitRegion)
    {r c : LLBC.RegionVar} (hm : mapRegion tps θ r = [c])
    {σ : LLBCSharp.SymId} {τ : GTy} {R : List LLBC.RegionVar}
    (hsh : τ.nestedMutShapeOkGen tps = true)
    (hexp : ∀ ρ ∈ τ.allExplicitRegions, ∀ tp ∈ tps, tp.implicitRegion ≠ some ρ)
    (hRr : R = [r]) (hτr : τ.containsRegion tps r = true) :
    substGAbsProjAt? tps θ c (.projBorrows σ τ R) =
      substGAbsProj? tps θ (.projBorrows σ τ R) := by
  subst hRr
  have hτc : (substGTySym θ τ).containsRegion c = true :=
    (substGTySym_containsRegion_iff_multi hval himp himp_none himp_uniq hsh hexp c).mpr
      ⟨r, hτr, hm ▸ List.mem_cons_self⟩
  simp [substGAbsProjAt?, substGAbsProj?, hm, hτc]

theorem projLoans_flatMap_nil_of_erased {tps : List TyParamDecl} {θ : TySubst}
    {A : GRegionAbs} (her : A.isErased tps θ = true) {R : List LLBC.RegionVar}
    (hsub : ∀ r ∈ R, r ∈ A.regions) :
    R.flatMap (mapRegion tps θ) = [] := by
  dsimp only [GRegionAbs.isErased] at her
  simp only [Bool.and_eq_true] at her
  have hnil : A.regions.flatMap (mapRegion tps θ) = [] := List.isEmpty_iff.mp her.2
  rw [List.flatMap_eq_nil_iff]
  intro r hr
  exact (List.flatMap_eq_nil_iff.mp hnil) r (hsub r hr)

theorem filterMap_filterMap_bind {α β γ : Type} (f : α → Option β) (g : β → Option γ) :
    ∀ xs : List α, (xs.filterMap f).filterMap g = xs.filterMap (fun x => (f x).bind g)
  | [] => rfl
  | x :: xs => by
    simp only [List.filterMap_cons]
    cases hf : f x with
    | none => simp [filterMap_filterMap_bind f g xs]
    | some y =>
      simp only [Option.bind_some]
      cases hg : g y <;> simp [hg, filterMap_filterMap_bind f g xs]

theorem flatMap_congr_mem {α β : Type} (f g : α → List β) :
    ∀ xs : List α, (∀ x ∈ xs, f x = g x) → xs.flatMap f = xs.flatMap g
  | [], _ => rfl
  | x :: xs, h => by
    simp only [List.flatMap_cons]
    rw [h x List.mem_cons_self, flatMap_congr_mem f g xs (fun y hy => h y (List.mem_cons_of_mem _ hy))]

theorem flatMap_flatMap_eq {α β γ : Type} (f : α → List β) (g : β → List γ) :
    ∀ xs : List α, (xs.flatMap f).flatMap g = xs.flatMap (fun x => (f x).flatMap g)
  | [] => rfl
  | x :: xs => by simp [List.flatMap_cons, List.flatMap_append, flatMap_flatMap_eq f g xs]

theorem filterMap_flatMap_eq {α β γ : Type} (f : α → List β) (g : β → Option γ) :
    ∀ xs : List α, (xs.flatMap f).filterMap g = xs.flatMap (fun x => (f x).filterMap g)
  | [] => rfl
  | x :: xs => by simp [List.flatMap_cons, filterMap_flatMap_eq f g xs]

theorem filterMap_eq_flatMap_toList {α β : Type} (f : α → Option β) :
    ∀ xs : List α, xs.filterMap f = xs.flatMap (fun x => (f x).toList)
  | [] => rfl
  | x :: xs => by
    simp only [List.filterMap_cons, List.flatMap_cons]
    cases f x <;> simp [filterMap_eq_flatMap_toList f xs]

theorem perm_flatMap_congr {α β : Type} (f g : α → List β) :
    ∀ xs : List α, (∀ x ∈ xs, (f x).Perm (g x)) → (xs.flatMap f).Perm (xs.flatMap g)
  | [], _ => .nil
  | x :: xs, h =>
    (h x List.mem_cons_self).append
      (perm_flatMap_congr f g xs (fun y hy => h y (List.mem_cons_of_mem _ hy)))

private theorem projPosMask_eq_of_mem_iff (τ : LLBCSharp.Ty)
    {R₁ R₂ : List LLBC.RegionVar} (hmem : ∀ c, c ∈ R₁ ↔ c ∈ R₂) :
    LLBCSharp.projPosMask τ R₁ = LLBCSharp.projPosMask τ R₂ := by
  dsimp only [LLBCSharp.projPosMask]
  congr 1; funext ρ
  exact Bool.eq_iff_iff.mpr (by simp only [List.contains_iff_mem]; exact hmem ρ)

theorem projPartition_bs_congr {tps : List TyParamDecl} {fnRegs : List LLBC.RegionVar}
    {θ : TySubst} (hval : ValidTySubstMulti tps fnRegs θ)
    (himp : ∀ tp ∈ tps, tp.noBorrows = false → ∃ r_tp, tp.implicitRegion = some r_tp)
    (himp_none : ∀ tp ∈ tps, tp.noBorrows = true → tp.implicitRegion = none)
    (himp_uniq : ∀ tp ∈ tps, ∀ tp' ∈ tps, tp'.id ≠ tp.id →
      tp.implicitRegion.isSome → tp'.implicitRegion ≠ tp.implicitRegion)
    {allRegs : List LLBC.RegionVar} {inProjs_g : LLBC.RegionVar → List GAbsProj}
    (hin_sc : ∀ r ∈ allRegs, ∀ σ τ R, GAbsProj.projBorrows σ τ R ∈ inProjs_g r →
      τ.nestedMutShapeOkGen tps = true ∧
      (∀ ρ ∈ τ.allExplicitRegions, ExplicitRegScoped tps θ ρ) ∧
      (∀ r' ∈ R, r' = r) ∧ τ.containsRegion tps r = true)
    (inProjs_c : LLBC.RegionVar → List LLBCSharp.AbsProj)
    (hinc : ∀ r ∈ allRegs, ∀ c ∈ mapRegionDedup tps θ r,
      inProjs_c c = (inProjs_g r).filterMap (substGAbsProjAt? tps θ c))
    (σ₀ : LLBCSharp.SymId) (n : Nat)
    (hlen : ∀ r ∈ allRegs, ∀ σ τ R, GAbsProj.projBorrows σ τ R ∈ inProjs_g r →
      σ = σ₀ → (substGTySym θ τ).allRegions.length = n) :
    let pickB : GAbsProj → Option (GTy × List LLBC.RegionVar) := fun
      | .projBorrows σ' τ' R' => if σ' == σ₀ then some (τ', R') else none | _ => none
    let pickBC : LLBCSharp.AbsProj → Option (LLBCSharp.Ty × List LLBC.RegionVar) := fun
      | .projBorrows σ' τ' R' => if σ' == σ₀ then some (τ', R') else none | _ => none
    let conv : GTy × List LLBC.RegionVar → Option (LLBCSharp.Ty × List LLBC.RegionVar) := fun p =>
      let R' := p.2.flatMap (mapRegion tps θ)
      if R'.isEmpty then none else some (substGTySym θ p.1, R')
    let bs_unf := ((allRegs.flatMap inProjs_g).filterMap pickB).filterMap conv
    let bs_c := ((allRegs.flatMap (mapRegionDedup tps θ)).flatMap inProjs_c).filterMap pickBC
    (bs_c.isEmpty = bs_unf.isEmpty) ∧
    (∀ b ∈ bs_c, ∃ b' ∈ bs_unf, b.1 = b'.1) ∧
    LLBCSharp.maskCounts n (bs_c.map (fun p => LLBCSharp.projPosMask p.1 p.2)) =
      LLBCSharp.maskCounts n (bs_unf.map (fun p => LLBCSharp.projPosMask p.1 p.2)) := by
  intro pickB pickBC conv bs_unf bs_c
  let g_c : LLBC.RegionVar → List (LLBCSharp.Ty × List LLBC.RegionVar) := fun r =>
    (inProjs_g r).flatMap fun q => (mapRegionDedup tps θ r).filterMap fun c =>
      (substGAbsProjAt? tps θ c q).bind pickBC
  let g_u : LLBC.RegionVar → List (LLBCSharp.Ty × List LLBC.RegionVar) := fun r =>
    (inProjs_g r).flatMap fun q => ((pickB q).bind conv).toList
  have hc_perm : bs_c.Perm (allRegs.flatMap g_c) := by
    dsimp only [bs_c, g_c]
    rw [flatMap_flatMap_eq, filterMap_eq_flatMap_toList, flatMap_flatMap_eq]
    apply perm_flatMap_congr _ _ allRegs
    intro r hr
    have hstep1 : ((mapRegionDedup tps θ r).flatMap inProjs_c).flatMap (fun p => (pickBC p).toList) =
        (mapRegionDedup tps θ r).flatMap (fun c => (inProjs_g r).flatMap (fun q =>
          ((substGAbsProjAt? tps θ c q).bind pickBC).toList)) := by
      rw [flatMap_flatMap_eq]
      apply flatMap_congr_mem
      intro c hc
      rw [hinc r hr c hc, filterMap_eq_flatMap_toList, flatMap_flatMap_eq]
      apply flatMap_congr_mem
      intro q _
      cases substGAbsProjAt? tps θ c q <;> simp
    rw [hstep1]
    have hsw := flatMap_swap_perm (fun c q => ((substGAbsProjAt? tps θ c q).bind pickBC).toList)
      (mapRegionDedup tps θ r) (inProjs_g r)
    refine hsw.trans (perm_flatMap_congr _ _ (inProjs_g r) (fun q _ => ?_))
    rw [← filterMap_eq_flatMap_toList]
  have hu_eq : bs_unf = allRegs.flatMap g_u := by
    dsimp only [bs_unf, g_u]
    rw [filterMap_filterMap_bind, filterMap_flatMap_eq]
    exact flatMap_congr_mem _ _ allRegs (fun r _ => filterMap_eq_flatMap_toList _ (inProjs_g r))
  have hgrp : ∀ r ∈ allRegs, (g_c r).isEmpty = (g_u r).isEmpty ∧
      LLBCSharp.maskCounts n ((g_c r).map (fun p => LLBCSharp.projPosMask p.1 p.2)) =
      LLBCSharp.maskCounts n ((g_u r).map (fun p => LLBCSharp.projPosMask p.1 p.2)) := by
    intro r hr
    apply maskCounts_flatMap_congr_eq n _ _ (inProjs_g r)
    intro q hq
    cases q with
    | projLoans σ₁ τ₁ R₁ =>
      have hl0 : ((mapRegionDedup tps θ r).filterMap fun c =>
          (substGAbsProjAt? tps θ c (.projLoans σ₁ τ₁ R₁)).bind pickBC) = [] := by
        rw [List.filterMap_eq_nil_iff]; intro c _; dsimp only [substGAbsProjAt?, pickBC]; split <;> rfl
      rw [hl0]; exact ⟨rfl, rfl⟩
    | pendingProjLoans ℓ₁ τ₁ R₁ =>
      have hl0 : ((mapRegionDedup tps θ r).filterMap fun c =>
          (substGAbsProjAt? tps θ c (.pendingProjLoans ℓ₁ τ₁ R₁)).bind pickBC) = [] := by
        rw [List.filterMap_eq_nil_iff]; intro c _; dsimp only [substGAbsProjAt?, pickBC]; split <;> rfl
      rw [hl0]; exact ⟨rfl, rfl⟩
    | pendingProjBorrows ℓ₁ τ₁ R₁ =>
      have hl0 : ((mapRegionDedup tps θ r).filterMap fun c =>
          (substGAbsProjAt? tps θ c (.pendingProjBorrows ℓ₁ τ₁ R₁)).bind pickBC) = [] := by
        rw [List.filterMap_eq_nil_iff]; intro c _; dsimp only [substGAbsProjAt?, pickBC]; split <;> rfl
      rw [hl0]; exact ⟨rfl, rfl⟩
    | projBorrows σ' τ' R' =>
      by_cases hσ : σ' = σ₀
      · subst hσ
        obtain ⟨hsh, hexp, hRr, hτr⟩ := hin_sc r hr σ' τ' R' hq
        have hlen' : (substGTySym θ τ').allRegions.length = n := hlen r hr σ' τ' R' hq rfl
        have hsub : ∀ c ∈ R'.flatMap (mapRegion tps θ),
            c ∈ mapRegionDedup tps θ r ∧ (substGTySym θ τ').containsRegion c = true := by
          intro c hc
          rw [List.mem_flatMap] at hc
          rcases hc with ⟨r', hr'R, hcr'⟩
          have heq := hRr r' hr'R
          subst heq
          refine ⟨mem_mapRegionDedup_iff.mpr hcr',
            (substGTySym_containsRegion_iff_multi hval himp himp_none himp_uniq hsh
              (fun ρ hρ => (hexp ρ hρ).1) c).mpr ⟨r', hτr, hcr'⟩⟩
        have hsp := split_proj_parts_congr n (R' := R'.flatMap (mapRegion tps θ))
          mapRegionDedup_nodup_multi (substGTySym θ τ') hlen' hsub
        have hl_eq : ((mapRegionDedup tps θ r).filterMap fun c =>
            (substGAbsProjAt? tps θ c (.projBorrows σ' τ' R')).bind pickBC) =
            (mapRegionDedup tps θ r).filterMap (fun c =>
              if (R'.flatMap (mapRegion tps θ)).contains c && (substGTySym θ τ').containsRegion c then
                some (substGTySym θ τ', [c]) else none) := by
          congr 1; funext c
          dsimp only [substGAbsProjAt?, pickBC]
          split <;> simp
        have hr_eq : ((pickB (.projBorrows σ' τ' R')).bind conv).toList =
            if (R'.flatMap (mapRegion tps θ)).isEmpty then [] else
              [(substGTySym θ τ', R'.flatMap (mapRegion tps θ))] := by
          simp only [pickB, beq_self_eq_true, ↓reduceIte, Option.bind_some, conv]
          split <;> rfl
        rw [hl_eq, hr_eq]
        exact hsp
      · have hbf : (σ' == σ₀) = false := beq_false_of_ne hσ
        have hl0 : ((mapRegionDedup tps θ r).filterMap fun c =>
            (substGAbsProjAt? tps θ c (.projBorrows σ' τ' R')).bind pickBC) = [] := by
          rw [List.filterMap_eq_nil_iff]
          intro c _
          dsimp only [substGAbsProjAt?, pickBC]
          split <;> simp [hσ]
        have hr0 : ((pickB (.projBorrows σ' τ' R')).bind conv).toList = [] := by
          simp [pickB, hσ]
        rw [hl0, hr0]; exact ⟨rfl, rfl⟩
  have hall := maskCounts_flatMap_congr_eq n g_c g_u allRegs hgrp
  refine ⟨?_, ?_, ?_⟩
  · cases hc_e : bs_c.isEmpty
    · obtain ⟨b, hb⟩ := List.exists_mem_of_ne_nil bs_c (List.isEmpty_eq_false_iff.mp hc_e)
      have hb' := hc_perm.mem_iff.mp hb
      have hne : (allRegs.flatMap g_c).isEmpty = false := by
        cases hf : allRegs.flatMap g_c <;> simp_all
      rw [hne] at hall
      rw [← hu_eq] at hall
      exact hall.1
    · have hc_nil : bs_c = [] := List.isEmpty_iff.mp hc_e
      have hgc_nil : allRegs.flatMap g_c = [] :=
        List.eq_nil_of_length_eq_zero (by simpa [hc_nil] using hc_perm.length_eq.symm)
      rw [hgc_nil, ← hu_eq] at hall
      exact hall.1
  · intro b hb
    have hb' := hc_perm.mem_iff.mp hb
    rw [List.mem_flatMap] at hb'
    rcases hb' with ⟨r, hr, hbr⟩
    dsimp only [g_c] at hbr
    rw [List.mem_flatMap] at hbr
    rcases hbr with ⟨q, hq, hbq⟩
    rw [List.mem_filterMap] at hbq
    rcases hbq with ⟨c, hc, hqb⟩
    cases q with
    | projLoans _ _ _ | pendingProjLoans _ _ _ | pendingProjBorrows _ _ _ =>
      dsimp only [substGAbsProjAt?] at hqb
      split at hqb <;> simp [pickBC] at hqb
    | projBorrows σ' τ' R' =>
      dsimp only [substGAbsProjAt?, pickBC] at hqb
      split at hqb
      · next hcond =>
        simp only [Option.bind_some, beq_iff_eq] at hqb
        split at hqb <;> cases hqb
        rename_i hσ
        subst hσ
        obtain ⟨_, _, hRr, _⟩ := hin_sc r hr σ' τ' R' hq
        have hne_R : (R'.flatMap (mapRegion tps θ)).isEmpty = false := by
          cases he : (R'.flatMap (mapRegion tps θ)).isEmpty
          · rfl
          · have hnil : R'.flatMap (mapRegion tps θ) = [] := List.isEmpty_iff.mp he
            simp [hnil] at hcond
        refine ⟨(substGTySym θ τ', R'.flatMap (mapRegion tps θ)), ?_, rfl⟩
        rw [hu_eq, List.mem_flatMap]
        refine ⟨r, hr, List.mem_flatMap.mpr ⟨.projBorrows σ' τ' R', hq, ?_⟩⟩
        cases he : (R'.flatMap (mapRegion tps θ)).isEmpty
        · simp only [pickB, beq_self_eq_true, ↓reduceIte, Option.bind_some, conv, he,
            Bool.false_eq_true, ↓reduceIte, Option.toList, List.mem_singleton]
        · have hnil : R'.flatMap (mapRegion tps θ) = [] := List.isEmpty_iff.mp he
          simp [hnil] at hcond
      · cases hqb
  · rw [maskCounts_perm n (hc_perm.map (fun p => LLBCSharp.projPosMask p.1 p.2)), hu_eq]
    exact hall.2

theorem projPartition_ls_congr {tps : List TyParamDecl} {fnRegs : List LLBC.RegionVar}
    {θ : TySubst} (hval : ValidTySubstMulti tps fnRegs θ)
    (himp : ∀ tp ∈ tps, tp.noBorrows = false → ∃ r_tp, tp.implicitRegion = some r_tp)
    (himp_none : ∀ tp ∈ tps, tp.noBorrows = true → tp.implicitRegion = none)
    (himp_uniq : ∀ tp ∈ tps, ∀ tp' ∈ tps, tp'.id ≠ tp.id →
      tp.implicitRegion.isSome → tp'.implicitRegion ≠ tp.implicitRegion)
    {Ω : GState}
    (habs_sc : ∀ A ∈ Ω.abs, ∀ σ τ R, GAbsProj.projLoans σ τ R ∈ A.projs →
      τ.nestedMutShapeOkGen tps = true ∧
      (∀ ρ ∈ τ.allExplicitRegions, ExplicitRegScoped tps θ ρ) ∧
      (∀ r ∈ R, τ.containsRegion tps r = true) ∧
      (A.isImplicit = true → ∀ r ∈ R, r ∈ A.regions))
    (σ₀ : LLBCSharp.SymId) (n : Nat)
    (hlen : ∀ A ∈ Ω.abs, ∀ σ τ R, GAbsProj.projLoans σ τ R ∈ A.projs →
      σ = σ₀ → (substGTySym θ τ).allRegions.length = n) :
    let pickL : GAbsProj → Option (GTy × List LLBC.RegionVar) := fun
      | .projLoans σ' τ R => if σ' == σ₀ then some (τ, R) else none | _ => none
    let pickLC : LLBCSharp.AbsProj → Option (LLBCSharp.Ty × List LLBC.RegionVar) := fun
      | .projLoans σ' τ R => if σ' == σ₀ then some (τ, R) else none | _ => none
    let conv : GTy × List LLBC.RegionVar → Option (LLBCSharp.Ty × List LLBC.RegionVar) := fun p =>
      let R' := p.2.flatMap (mapRegion tps θ)
      if R'.isEmpty then none else some (substGTySym θ p.1, R')
    let ls_unf := (Ω.abs.flatMap (fun A => A.projs.filterMap pickL)).filterMap conv
    let ls_c := (substGStateFanout tps θ Ω).abs.flatMap (fun A => A.projs.filterMap pickLC)
    (ls_c.isEmpty = ls_unf.isEmpty) ∧
    (∀ l ∈ ls_c, ∃ l' ∈ ls_unf, l.1 = l'.1) ∧
    LLBCSharp.maskCounts n (ls_c.map (fun p => LLBCSharp.projPosMask p.1 p.2)) =
      LLBCSharp.maskCounts n (ls_unf.map (fun p => LLBCSharp.projPosMask p.1 p.2)) := by
  intro pickL pickLC conv ls_unf ls_c
  let g_c : GRegionAbs → List (LLBCSharp.Ty × List LLBC.RegionVar) := fun A =>
    (substGRegionAbsFanout? false (fun _ => 0) tps θ (mkFanoutMeta tps θ Ω.abs) A).flatMap
      (fun B => B.projs.filterMap pickLC)
  let g_u : GRegionAbs → List (LLBCSharp.Ty × List LLBC.RegionVar) := fun A =>
    A.projs.flatMap fun q => ((pickL q).bind conv).toList
  have hperm_fm : ∀ {α β : Type} (f : α → List β) {xs ys : List α},
      xs.Perm ys → (xs.flatMap f).Perm (ys.flatMap f) := by
    intro α β f xs ys hp
    induction hp with
    | nil => exact .nil
    | cons _ _ ih => exact ih.append_left _
    | swap x y l =>
      simp only [List.flatMap_cons, ← List.append_assoc]
      exact List.Perm.append_right _ List.perm_append_comm
    | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  have hc_perm : ls_c.Perm (Ω.abs.flatMap g_c) := by
    dsimp only [ls_c, g_c, substGStateFanout, substGStateFanoutWith, substGAbsListFanout]
    have hp := substGAbsListFanoutAux_perm_flatMap false (fun _ => 0) tps θ (mkFanoutMeta tps θ Ω.abs) Ω.abs
    exact (hperm_fm _ hp).trans (by rw [flatMap_flatMap_eq])
  have hu_eq : ls_unf = Ω.abs.flatMap g_u := by
    dsimp only [ls_unf, g_u]
    rw [filterMap_flatMap_eq]
    exact flatMap_congr_mem _ _ Ω.abs (fun A _ =>
      (filterMap_filterMap_bind _ _ _).trans (filterMap_eq_flatMap_toList _ A.projs))
  have hgrp : ∀ A ∈ Ω.abs, (g_c A).isEmpty = (g_u A).isEmpty ∧
      LLBCSharp.maskCounts n ((g_c A).map (fun p => LLBCSharp.projPosMask p.1 p.2)) =
      LLBCSharp.maskCounts n ((g_u A).map (fun p => LLBCSharp.projPosMask p.1 p.2)) := by
    intro A hA
    dsimp only [g_c, g_u]
    by_cases her : A.isErased tps θ = true
    · have hgu : A.projs.flatMap (fun q => ((pickL q).bind conv).toList) = [] := by
        rw [List.eq_nil_iff_forall_not_mem]
        intro p hp; rw [List.mem_flatMap] at hp; rcases hp with ⟨q, hq, hpq⟩
        cases q with
        | projBorrows _ _ _ | pendingProjLoans _ _ _ | pendingProjBorrows _ _ _ => simp [pickL] at hpq
        | projLoans σ' τ R =>
          obtain ⟨_, _, _, hsubA⟩ := habs_sc A hA σ' τ R hq
          have himpA : A.isImplicit = true := by
            dsimp only [GRegionAbs.isErased] at her; exact (Bool.and_eq_true _ _ |>.mp her).1
          have hnil := projLoans_flatMap_nil_of_erased her (hsubA himpA)
          simp only [pickL, conv] at hpq
          cases hσ : (σ' == σ₀) with
          | false => simp [hσ] at hpq
          | true =>
            simp only [hσ, ↓reduceIte, Option.bind_some, Option.toList] at hpq
            have hnil' : (R.flatMap (mapRegion tps θ)).isEmpty = true := by rw [hnil]; rfl
            simp [hnil'] at hpq
      simp [substGRegionAbsFanout?, her, hgu]
    · have hner : A.isErased tps θ = false := Bool.eq_false_iff.mpr her
      by_cases hfan : A.isFannedOut = true
      · have hfan_nd : (A.fanoutRegions tps θ).Nodup := A.fanoutRegions_nodup tps θ
        have hstep_c : ((substGRegionAbsFanout? false (fun _ => 0) tps θ (mkFanoutMeta tps θ Ω.abs) A).flatMap
            (fun B => B.projs.filterMap pickLC)).Perm
            (A.projs.flatMap fun q => (A.fanoutRegions tps θ).filterMap fun c =>
              (substGAbsProjAt? tps θ c q).bind pickLC) := by
          have hzip_flat : ∀ (xs : List LLBC.RegionVar) (k : Nat) (f : LLBC.RegionVar → List (LLBCSharp.Ty × List LLBC.RegionVar)),
              ((xs.zipIdx k).flatMap (fun p => f p.1)) = xs.flatMap f := by
            intro xs; induction xs with
            | nil => intro _ _; rfl
            | cons x xs ihx =>
              intro k f
              rw [List.zipIdx_cons, List.flatMap_cons, List.flatMap_cons, ihx (k + 1) f]
          have hfan_eq : substGRegionAbsFanout? false (fun _ => 0) tps θ (mkFanoutMeta tps θ Ω.abs) A =
              (A.fanoutRegions tps θ).zipIdx.map fun p =>
                { absId := fanoutAbsId A.absId p.2
                  regions := [p.1]
                  vals := (if p.2 == 0 then A.vals.map (substGValWith false (fun _ => 0) θ) else []) ++ []
                  projs := A.projs.filterMap (substGAbsProjAt? tps θ p.1)
                  waitsOn := A.waitsOn.flatMap (mapFanoutTargetIds (mkFanoutMeta tps θ Ω.abs) A.isFannedOut A.regions p.2)
                  edgeOutTys := (A.edgeOutIds.flatMap (mapFanoutTargetIds (mkFanoutMeta tps θ Ω.abs) A.isFannedOut A.regions p.2)).map (·, [])
                  noPureShr := A.noPureShr } := by
            dsimp only [substGRegionAbsFanout?, substGRegionAbsOne, fanoutExtraVals, fanoutMappedProjs]
            simp only [hner, hfan, Bool.false_eq_true, ↓reduceIte]
          have hsub_f : (substGRegionAbsFanout? false (fun _ => 0) tps θ (mkFanoutMeta tps θ Ω.abs) A).flatMap
              (fun B => B.projs.filterMap pickLC) =
              (A.fanoutRegions tps θ).flatMap (fun c => A.projs.flatMap fun q =>
                ((substGAbsProjAt? tps θ c q).bind pickLC).toList) := by
            rw [hfan_eq, List.flatMap_map]
            rw [hzip_flat (A.fanoutRegions tps θ) 0 (fun c => (A.projs.filterMap (substGAbsProjAt? tps θ c)).filterMap pickLC)]
            apply flatMap_congr_mem; intro c _
            exact (filterMap_filterMap_bind _ _ _).trans (filterMap_eq_flatMap_toList _ _)
          rw [hsub_f]
          have hsw := flatMap_swap_perm (fun c q => ((substGAbsProjAt? tps θ c q).bind pickLC).toList)
            (A.fanoutRegions tps θ) A.projs
          refine hsw.trans (perm_flatMap_congr _ _ A.projs (fun q _ => ?_))
          rw [← filterMap_eq_flatMap_toList]
        have hperm_grp : (A.projs.flatMap fun q => (A.fanoutRegions tps θ).filterMap fun c =>
              (substGAbsProjAt? tps θ c q).bind pickLC).isEmpty =
            (A.projs.flatMap fun q => ((pickL q).bind conv).toList).isEmpty ∧
            LLBCSharp.maskCounts n ((A.projs.flatMap fun q => (A.fanoutRegions tps θ).filterMap fun c =>
              (substGAbsProjAt? tps θ c q).bind pickLC).map (fun p => LLBCSharp.projPosMask p.1 p.2)) =
            LLBCSharp.maskCounts n ((A.projs.flatMap fun q => ((pickL q).bind conv).toList).map
              (fun p => LLBCSharp.projPosMask p.1 p.2)) := by
          apply maskCounts_flatMap_congr_eq n _ _ A.projs
          intro q hq
          cases q with
          | projBorrows σ₁ τ₁ R₁ =>
            have hl0 : ((A.fanoutRegions tps θ).filterMap fun c =>
                (substGAbsProjAt? tps θ c (.projBorrows σ₁ τ₁ R₁)).bind pickLC) = [] := by
              rw [List.filterMap_eq_nil_iff]; intro c _; dsimp only [substGAbsProjAt?, pickLC]; split <;> rfl
            rw [hl0]; exact ⟨rfl, rfl⟩
          | pendingProjLoans ℓ₁ τ₁ R₁ =>
            have hl0 : ((A.fanoutRegions tps θ).filterMap fun c =>
                (substGAbsProjAt? tps θ c (.pendingProjLoans ℓ₁ τ₁ R₁)).bind pickLC) = [] := by
              rw [List.filterMap_eq_nil_iff]; intro c _; dsimp only [substGAbsProjAt?, pickLC]; split <;> rfl
            rw [hl0]; exact ⟨rfl, rfl⟩
          | pendingProjBorrows ℓ₁ τ₁ R₁ =>
            have hl0 : ((A.fanoutRegions tps θ).filterMap fun c =>
                (substGAbsProjAt? tps θ c (.pendingProjBorrows ℓ₁ τ₁ R₁)).bind pickLC) = [] := by
              rw [List.filterMap_eq_nil_iff]; intro c _; dsimp only [substGAbsProjAt?, pickLC]; split <;> rfl
            rw [hl0]; exact ⟨rfl, rfl⟩
          | projLoans σ' τ' R' =>
            by_cases hσ : σ' = σ₀
            · subst hσ
              obtain ⟨hsh, hexp, hτR, himp_sub⟩ := habs_sc A hA σ' τ' R' hq
              have hlen' : (substGTySym θ τ').allRegions.length = n := hlen A hA σ' τ' R' hq rfl
              have himpA : A.isImplicit = true := by
                dsimp only [GRegionAbs.isFannedOut] at hfan; exact (Bool.and_eq_true _ _ |>.mp hfan).1
              have hsub : ∀ c ∈ R'.flatMap (mapRegion tps θ),
                  c ∈ A.fanoutRegions tps θ ∧ (substGTySym θ τ').containsRegion c = true := by
                intro c hc
                rw [List.mem_flatMap] at hc; rcases hc with ⟨r', hr'R, hcr'⟩
                refine ⟨A.mem_fanoutRegions_iff.mpr (List.mem_flatMap.mpr ⟨r', himp_sub himpA r' hr'R, hcr'⟩), ?_⟩
                exact (substGTySym_containsRegion_iff_multi hval himp himp_none himp_uniq hsh
                  (fun ρ hρ => (hexp ρ hρ).1) c).mpr ⟨r', hτR r' hr'R, hcr'⟩
              have hsp := split_proj_parts_congr n (R' := R'.flatMap (mapRegion tps θ))
                hfan_nd (substGTySym θ τ') hlen' hsub
              have hl_eq : ((A.fanoutRegions tps θ).filterMap fun c =>
                  (substGAbsProjAt? tps θ c (.projLoans σ' τ' R')).bind pickLC) =
                  (A.fanoutRegions tps θ).filterMap (fun c =>
                    if (R'.flatMap (mapRegion tps θ)).contains c && (substGTySym θ τ').containsRegion c then
                      some (substGTySym θ τ', [c]) else none) := by
                congr 1; funext c; dsimp only [substGAbsProjAt?, pickLC]; split <;> simp
              have hr_eq : ((pickL (.projLoans σ' τ' R')).bind conv).toList =
                  if (R'.flatMap (mapRegion tps θ)).isEmpty then [] else
                    [(substGTySym θ τ', R'.flatMap (mapRegion tps θ))] := by
                simp only [pickL, beq_self_eq_true, ↓reduceIte, Option.bind_some, conv]; split <;> rfl
              rw [hl_eq, hr_eq]; exact hsp
            · have hl0 : ((A.fanoutRegions tps θ).filterMap fun c =>
                  (substGAbsProjAt? tps θ c (.projLoans σ' τ' R')).bind pickLC) = [] := by
                rw [List.filterMap_eq_nil_iff]; intro c _; dsimp only [substGAbsProjAt?, pickLC]; split <;> simp [hσ]
              have hr0 : ((pickL (.projLoans σ' τ' R')).bind conv).toList = [] := by simp [pickL, hσ]
              rw [hl0, hr0]; exact ⟨rfl, rfl⟩
        refine ⟨?_, ?_⟩
        · have hce_eq : ((substGRegionAbsFanout? false (fun _ => 0) tps θ (mkFanoutMeta tps θ Ω.abs) A).flatMap
              (fun B => B.projs.filterMap pickLC)).isEmpty =
              (A.projs.flatMap fun q => (A.fanoutRegions tps θ).filterMap fun c =>
                (substGAbsProjAt? tps θ c q).bind pickLC).isEmpty := by
            cases he : (A.projs.flatMap fun q => (A.fanoutRegions tps θ).filterMap fun c =>
                (substGAbsProjAt? tps θ c q).bind pickLC).isEmpty
            · obtain ⟨p, hp⟩ := List.exists_mem_of_ne_nil _ (List.isEmpty_eq_false_iff.mp he)
              have hp' := hstep_c.mem_iff.mpr hp
              cases hce : ((substGRegionAbsFanout? false (fun _ => 0) tps θ (mkFanoutMeta tps θ Ω.abs) A).flatMap
                  (fun B => B.projs.filterMap pickLC)) with
              | nil => rw [hce] at hp'; cases hp'
              | cons _ _ => rfl
            · have hnil := List.isEmpty_iff.mp he
              have hce : ((substGRegionAbsFanout? false (fun _ => 0) tps θ (mkFanoutMeta tps θ Ω.abs) A).flatMap
                  (fun B => B.projs.filterMap pickLC)) = [] :=
                List.eq_nil_of_length_eq_zero (by simpa [hnil] using hstep_c.length_eq)
              rw [hce]; rfl
          exact hce_eq.trans hperm_grp.1
        · rw [maskCounts_perm n (hstep_c.map (fun p => LLBCSharp.projPosMask p.1 p.2))]
          exact hperm_grp.2
      · have hnf : A.isFannedOut = false := Bool.eq_false_iff.mpr hfan
        have hnf_eq : substGRegionAbsFanout? false (fun _ => 0) tps θ (mkFanoutMeta tps θ Ω.abs) A =
            [{ absId := fanoutAbsId A.absId 0
               regions := A.fanoutRegions tps θ
               vals := A.vals.map (substGValWith false (fun _ => 0) θ) ++ []
               projs := A.projs.filterMap (substGAbsProjDedup? tps θ)
               waitsOn := A.waitsOn.flatMap (mapFanoutTargetIds (mkFanoutMeta tps θ Ω.abs) A.isFannedOut A.regions 0)
               edgeOutTys := (A.edgeOutIds.flatMap (mapFanoutTargetIds (mkFanoutMeta tps θ Ω.abs) A.isFannedOut A.regions 0)).map (·, [])
               noPureShr := A.noPureShr }] := by
          dsimp only [substGRegionAbsFanout?, substGRegionAbsOne, fanoutExtraVals, fanoutMappedProjs]
          simp only [hner, hnf, Bool.false_eq_true, beq_self_eq_true, ↓reduceIte]
        rw [hnf_eq, List.flatMap_cons, List.flatMap_nil, List.append_nil,
          filterMap_filterMap_bind, filterMap_eq_flatMap_toList]
        apply maskCounts_flatMap_congr_eq n _ _ A.projs
        intro q _
        cases q with
        | projBorrows _ _ _ | pendingProjLoans _ _ _ | pendingProjBorrows _ _ _ =>
          dsimp only [substGAbsProjDedup?, pickL, pickLC]
          split <;> simp
        | projLoans σ' τ' R' =>
          dsimp only [substGAbsProjDedup?, pickL, conv, pickLC]
          have he_eq : ((R'.flatMap (mapRegionDedup tps θ)).eraseDups).isEmpty =
              (R'.flatMap (mapRegion tps θ)).isEmpty :=
            flatMap_mapRegionDedup_eraseDups_isEmpty tps θ R'
          cases he : (R'.flatMap (mapRegion tps θ)).isEmpty
          · have hed : ((R'.flatMap (mapRegionDedup tps θ)).eraseDups).isEmpty = false := he_eq.trans he
            cases hσ : (σ' == σ₀)
            · simp only [hed, hσ, Bool.false_eq_true, ↓reduceIte, Option.bind_some,
                Option.toList]; exact ⟨rfl, rfl⟩
            · simp only [he, hed, hσ, Bool.false_eq_true, ↓reduceIte, Option.bind_some,
                Option.toList, List.isEmpty_cons, List.map_singleton, true_and]
              congr 2
              exact projPosMask_eq_of_mem_iff (substGTySym θ τ') (fun c =>
                List.mem_eraseDups.trans mem_flatMap_mapRegionDedup_iff)
          · have hed : ((R'.flatMap (mapRegionDedup tps θ)).eraseDups).isEmpty = true := he_eq.trans he
            have h_conv : ((pickL (.projLoans σ' τ' R')).bind conv).toList = [] := by
              dsimp only [pickL, conv]
              cases hσ : (σ' == σ₀)
              · simp only [Bool.false_eq_true, ↓reduceIte, Option.bind_none, Option.toList]
              · simp only [↓reduceIte, Option.bind_some]
                rw [he]
                rfl
            rw [h_conv]
            simp only [hed, ↓reduceIte, Option.bind_none, Option.toList, and_self]
  have hall := maskCounts_flatMap_congr_eq n g_c g_u Ω.abs hgrp
  refine ⟨?_, ?_, ?_⟩
  · cases hc_e : ls_c.isEmpty
    · obtain ⟨l, hl⟩ := List.exists_mem_of_ne_nil ls_c (List.isEmpty_eq_false_iff.mp hc_e)
      have hl' := hc_perm.mem_iff.mp hl
      have hne : (Ω.abs.flatMap g_c).isEmpty = false := by cases hf : Ω.abs.flatMap g_c <;> simp_all
      rw [hne] at hall; rw [← hu_eq] at hall; exact hall.1
    · have hc_nil : ls_c = [] := List.isEmpty_iff.mp hc_e
      have hgc_nil : Ω.abs.flatMap g_c = [] :=
        List.eq_nil_of_length_eq_zero (by simpa [hc_nil] using hc_perm.length_eq.symm)
      rw [hgc_nil, ← hu_eq] at hall; exact hall.1
  · intro l hl
    have hl' := hc_perm.mem_iff.mp hl
    rw [List.mem_flatMap] at hl'; rcases hl' with ⟨A, hA, hlA⟩
    dsimp only [g_c] at hlA
    rw [List.mem_flatMap] at hlA; rcases hlA with ⟨B, hB, hlb⟩
    rw [List.mem_filterMap] at hlb; rcases hlb with ⟨q_c, hqc, hql⟩
    by_cases her : A.isErased tps θ = true
    · have : substGRegionAbsFanout? false (fun _ => 0) tps θ (mkFanoutMeta tps θ Ω.abs) A = [] := by
        dsimp only [substGRegionAbsFanout?]; rw [her]; rfl
      rw [this] at hB; cases hB
    · have hner : A.isErased tps θ = false := Bool.eq_false_iff.mpr her
      by_cases hfan : A.isFannedOut = true
      · have hfan_eq : substGRegionAbsFanout? false (fun _ => 0) tps θ (mkFanoutMeta tps θ Ω.abs) A =
            (A.fanoutRegions tps θ).zipIdx.map fun p =>
              { absId := fanoutAbsId A.absId p.2
                regions := [p.1]
                vals := (if p.2 == 0 then A.vals.map (substGValWith false (fun _ => 0) θ) else []) ++ []
                projs := A.projs.filterMap (substGAbsProjAt? tps θ p.1)
                waitsOn := A.waitsOn.flatMap (mapFanoutTargetIds (mkFanoutMeta tps θ Ω.abs) A.isFannedOut A.regions p.2)
                edgeOutTys := (A.edgeOutIds.flatMap (mapFanoutTargetIds (mkFanoutMeta tps θ Ω.abs) A.isFannedOut A.regions p.2)).map (·, [])
                noPureShr := A.noPureShr } := by
          dsimp only [substGRegionAbsFanout?, substGRegionAbsOne, fanoutExtraVals, fanoutMappedProjs]
          simp only [hner, hfan, Bool.false_eq_true, ↓reduceIte]
        rw [hfan_eq, List.mem_map] at hB
        rcases hB with ⟨⟨c, idx⟩, _, rfl⟩
        rw [List.mem_filterMap] at hqc
        rcases hqc with ⟨q, hq, hqq⟩
        cases q with
        | projBorrows _ _ _ | pendingProjLoans _ _ _ | pendingProjBorrows _ _ _ =>
          dsimp only [substGAbsProjAt?] at hqq; split at hqq <;> cases hqq; simp [pickLC] at hql
        | projLoans σ' τ' R' =>
          dsimp only [substGAbsProjAt?] at hqq; split at hqq <;> cases hqq
          next hcond =>
            dsimp only [pickLC] at hql; split at hql <;> cases hql
            rename_i hσ
            have hne_R : (R'.flatMap (mapRegion tps θ)).isEmpty = false := by
              cases he : (R'.flatMap (mapRegion tps θ)).isEmpty
              · rfl
              · have hnil : R'.flatMap (mapRegion tps θ) = [] := List.isEmpty_iff.mp he
                simp [hnil] at hcond
            refine ⟨(substGTySym θ τ', R'.flatMap (mapRegion tps θ)), ?_, rfl⟩
            rw [hu_eq, List.mem_flatMap]
            refine ⟨A, hA, List.mem_flatMap.mpr ⟨.projLoans σ' τ' R', hq, ?_⟩⟩
            cases he : (R'.flatMap (mapRegion tps θ)).isEmpty
            · simp only [pickL, conv, hσ, Option.bind_some, he, Bool.false_eq_true, ↓reduceIte,
                Option.toList, List.mem_singleton]
            · rw [he] at hne_R; cases hne_R
      · have hnf : A.isFannedOut = false := Bool.eq_false_iff.mpr hfan
        have hnf_eq : substGRegionAbsFanout? false (fun _ => 0) tps θ (mkFanoutMeta tps θ Ω.abs) A =
            [{ absId := fanoutAbsId A.absId 0
               regions := A.fanoutRegions tps θ
               vals := A.vals.map (substGValWith false (fun _ => 0) θ) ++ []
               projs := A.projs.filterMap (substGAbsProjDedup? tps θ)
               waitsOn := A.waitsOn.flatMap (mapFanoutTargetIds (mkFanoutMeta tps θ Ω.abs) A.isFannedOut A.regions 0)
               edgeOutTys := (A.edgeOutIds.flatMap (mapFanoutTargetIds (mkFanoutMeta tps θ Ω.abs) A.isFannedOut A.regions 0)).map (·, [])
               noPureShr := A.noPureShr }] := by
          dsimp only [substGRegionAbsFanout?, substGRegionAbsOne, fanoutExtraVals, fanoutMappedProjs]
          simp only [hner, hnf, Bool.false_eq_true, beq_self_eq_true, ↓reduceIte]
        rw [hnf_eq, List.mem_singleton] at hB
        subst hB
        rw [List.mem_filterMap] at hqc
        rcases hqc with ⟨q, hq, hqq⟩
        cases q with
        | projBorrows _ _ _ | pendingProjLoans _ _ _ | pendingProjBorrows _ _ _ =>
          dsimp only [substGAbsProjDedup?] at hqq; split at hqq <;> cases hqq; simp [pickLC] at hql
        | projLoans σ' τ' R' =>
          dsimp only [substGAbsProjDedup?] at hqq; split at hqq <;> cases hqq
          next hne_R =>
            dsimp only [pickLC] at hql; split at hql <;> cases hql
            rename_i hσ
            have hef : (R'.flatMap (mapRegion tps θ)).isEmpty = false := by
              rw [← flatMap_mapRegionDedup_eraseDups_isEmpty]
              exact Bool.eq_false_iff.mpr hne_R
            refine ⟨(substGTySym θ τ', R'.flatMap (mapRegion tps θ)), ?_, rfl⟩
            rw [hu_eq, List.mem_flatMap]
            refine ⟨A, hA, List.mem_flatMap.mpr ⟨.projLoans σ' τ' R', hq, ?_⟩⟩
            simp only [pickL, conv, hσ, Option.bind_some, hef, Bool.false_eq_true, ↓reduceIte,
              Option.toList, List.mem_singleton]
  · rw [maskCounts_perm n (hc_perm.map (fun p => LLBCSharp.projPosMask p.1 p.2)), hu_eq]
    exact hall.2

theorem projPartitionOkGen_substFanout {tps : List TyParamDecl} {fnRegs : List LLBC.RegionVar}
    {θ : TySubst} (hval : ValidTySubstMulti tps fnRegs θ)
    (himp : ∀ tp ∈ tps, tp.noBorrows = false → ∃ r_tp, tp.implicitRegion = some r_tp)
    (himp_none : ∀ tp ∈ tps, tp.noBorrows = true → tp.implicitRegion = none)
    (himp_uniq : ∀ tp ∈ tps, ∀ tp' ∈ tps, tp'.id ≠ tp.id →
      tp.implicitRegion.isSome → tp'.implicitRegion ≠ tp.implicitRegion)
    (htp_uniq : ∀ tp₁ ∈ tps, ∀ tp₂ ∈ tps, tp₁.id = tp₂.id → tp₁.implicitRegion = tp₂.implicitRegion)
    {Ω : GState} {allRegs : List LLBC.RegionVar}
    {inProjs_g : LLBC.RegionVar → List GAbsProj}
    (hin_sc : ∀ r ∈ allRegs, ∀ σ τ R, GAbsProj.projBorrows σ τ R ∈ inProjs_g r →
      τ.nestedMutShapeOkGen tps = true ∧
      (∀ ρ ∈ τ.allExplicitRegions, ExplicitRegScoped tps θ ρ) ∧
      (∀ r', τ.containsRegion tps r' = true → ScopedReg tps θ r') ∧
      (∀ r' ∈ R, ScopedReg tps θ r') ∧
      (∀ r' ∈ R, r' = r) ∧ τ.containsRegion tps r = true)
    (habs_sc : ∀ A ∈ Ω.abs, ∀ σ τ R, GAbsProj.projLoans σ τ R ∈ A.projs →
      τ.nestedMutShapeOkGen tps = true ∧
      (∀ ρ ∈ τ.allExplicitRegions, ExplicitRegScoped tps θ ρ) ∧
      (∀ r, τ.containsRegion tps r = true → ScopedReg tps θ r) ∧
      (∀ r ∈ R, ScopedReg tps θ r) ∧ (∀ r ∈ R, τ.containsRegion tps r = true) ∧
      (A.isImplicit = true → ∀ r ∈ R, r ∈ A.regions))
    (inProjs_c : LLBC.RegionVar → List LLBCSharp.AbsProj)
    (hinc : ∀ r ∈ allRegs, ∀ c ∈ mapRegionDedup tps θ r,
      inProjs_c c = (inProjs_g r).filterMap (substGAbsProjAt? tps θ c))
    (hpart : projPartitionOkGen tps Ω (allRegs.flatMap inProjs_g) = true) :
    LLBCSharp.InstSig.projPartitionOk (substGStateFanout tps θ Ω)
      ((allRegs.flatMap (mapRegionDedup tps θ)).flatMap inProjs_c) = true := by
  dsimp only [LLBCSharp.InstSig.projPartitionOk]
  rw [List.all_eq_true]
  intro σ hσ_mem
  have hσ_fm := mem_dedupSymsAux_imp [] _ hσ_mem
  rw [List.mem_filterMap] at hσ_fm
  rcases hσ_fm with ⟨p_c, hp_c_mem, hp_c_eq⟩
  cases p_c with
  | projLoans _ _ _ | pendingProjLoans _ _ _ | pendingProjBorrows _ _ _ => simp at hp_c_eq
  | projBorrows σc _ _ =>
    simp only [Option.some.injEq] at hp_c_eq; subst hp_c_eq
    rw [List.mem_flatMap] at hp_c_mem
    rcases hp_c_mem with ⟨c₀, hc₀_mem, hpc⟩
    rw [List.mem_flatMap] at hc₀_mem
    rcases hc₀_mem with ⟨r₀, hr₀, hcr₀⟩
    rw [hinc r₀ hr₀ c₀ hcr₀, List.mem_filterMap] at hpc
    rcases hpc with ⟨p₀, hp₀, hp₀_at⟩
    cases p₀ with
    | projLoans _ _ _ | pendingProjLoans _ _ _ | pendingProjBorrows _ _ _ => simp [substGAbsProjAt?] at hp₀_at
    | projBorrows σ₀ τ₀_g R₀_g =>
      dsimp only [substGAbsProjAt?] at hp₀_at
      split at hp₀_at <;> simp at hp₀_at
      rcases hp₀_at with ⟨hσ_eq, _⟩
      subst hσ_eq
      have hσ_g : σ₀ ∈ LLBCSharp.dedupSymsAux [] ((allRegs.flatMap inProjs_g).filterMap fun
          | .projBorrows s _ _ => some s | _ => none) := by
        apply mem_dedupSymsAux_of_mem [] _ (by simp)
        rw [List.mem_filterMap]
        exact ⟨.projBorrows σ₀ τ₀_g R₀_g, List.mem_flatMap.mpr ⟨r₀, hr₀, hp₀⟩, rfl⟩
      dsimp only [projPartitionOkGen] at hpart
      rw [List.all_eq_true] at hpart
      have hcov_g := hpart σ₀ hσ_g
      let pickB : GAbsProj → Option (GTy × List LLBC.RegionVar) := fun
        | .projBorrows σ' τ' R' => if σ' == σ₀ then some (τ', R') else none
        | _ => none
      let pickL : GAbsProj → Option (GTy × List LLBC.RegionVar) := fun
        | .projLoans σ' τ R => if σ' == σ₀ then some (τ, R) else none
        | _ => none
      let pickBC : LLBCSharp.AbsProj → Option (LLBCSharp.Ty × List LLBC.RegionVar) := fun
        | .projBorrows σ' τ' R' => if σ' == σ₀ then some (τ', R') else none
        | _ => none
      let pickLC : LLBCSharp.AbsProj → Option (LLBCSharp.Ty × List LLBC.RegionVar) := fun
        | .projLoans σ' τ R => if σ' == σ₀ then some (τ, R) else none
        | _ => none
      let conv : GTy × List LLBC.RegionVar → Option (LLBCSharp.Ty × List LLBC.RegionVar) := fun p =>
        let R' := p.2.flatMap (mapRegion tps θ)
        if R'.isEmpty then none else some (substGTySym θ p.1, R')
      let bs_g := (allRegs.flatMap inProjs_g).filterMap pickB
      let ls_g := Ω.abs.flatMap (fun A => A.projs.filterMap pickL)
      have hcov_unf := maskCoverEqGen_subst_multi hval himp himp_none himp_uniq htp_uniq
        (bs := bs_g) (ls := ls_g)
        (fun p hp => by
          dsimp only [bs_g] at hp
          rw [List.mem_filterMap] at hp; rcases hp with ⟨q, hq, hqp⟩
          rw [List.mem_flatMap] at hq; rcases hq with ⟨r, hr, hqr⟩
          cases q with
          | projBorrows _ _ _ =>
            dsimp only [pickB] at hqp; split at hqp <;> cases hqp
            have hs := hin_sc r hr _ _ _ hqr
            exact ⟨hs.1, hs.2.1, hs.2.2.1, hs.2.2.2.1, fun r' hr' => (hs.2.2.2.2.1 r' hr') ▸ hs.2.2.2.2.2⟩
          | _ => cases hqp)
        (fun p hp => by
          dsimp only [ls_g] at hp
          rw [List.mem_flatMap] at hp; rcases hp with ⟨A, hA, hpA⟩
          rw [List.mem_filterMap] at hpA; rcases hpA with ⟨q, hq, hqp⟩
          cases q with
          | projLoans _ _ _ =>
            dsimp only [pickL] at hqp; split at hqp <;> cases hqp
            have hs := habs_sc A hA _ _ _ hq
            exact ⟨hs.1, hs.2.1, hs.2.2.1, hs.2.2.2.1, hs.2.2.2.2.1⟩
          | _ => cases hqp)
        hcov_g
      let bs_unf := bs_g.filterMap conv
      let ls_unf := ls_g.filterMap conv
      let bs_c := ((allRegs.flatMap (mapRegionDedup tps θ)).flatMap inProjs_c).filterMap pickBC
      let ls_c := (substGStateFanout tps θ Ω).abs.flatMap (fun A => A.projs.filterMap pickLC)
      have hτ₀_in : (τ₀_g, R₀_g) ∈ bs_g := List.mem_filterMap.mpr
        ⟨.projBorrows σ₀ τ₀_g R₀_g, List.mem_flatMap.mpr ⟨r₀, hr₀, hp₀⟩, by simp [pickB]⟩
      cases hbg : bs_g with
      | nil => rw [hbg] at hτ₀_in; cases hτ₀_in
      | cons bg₀ bg_tl =>
        have hbg₀_sc : GTy.nestedMutShapeOkGen tps bg₀.1 = true ∧
            (∀ ρ ∈ bg₀.1.allExplicitRegions, ExplicitRegScoped tps θ ρ) := by
          have hmem : bg₀ ∈ bs_g := by rw [hbg]; exact List.mem_cons_self
          dsimp only [bs_g] at hmem
          rw [List.mem_filterMap] at hmem; rcases hmem with ⟨q, hq, hqp⟩
          rw [List.mem_flatMap] at hq; rcases hq with ⟨r, hr, hqr⟩
          cases q with
          | projBorrows _ _ _ =>
            dsimp only [pickB] at hqp; split at hqp <;> cases hqp
            have hs := hin_sc r hr _ _ _ hqr
            exact ⟨hs.1, hs.2.1⟩
          | _ => cases hqp
        let n := (substGTySym θ bg₀.1).allRegions.length
        have hagree_g : (bg₀ :: bg_tl).all (fun p => bg₀.1.eqUpToRegions p.1) = true ∧
            ls_g.all (fun p => bg₀.1.eqUpToRegions p.1) = true := by
          have hc : maskCoverEqGen tps bs_g ls_g = true := hcov_g
          rw [hbg] at hc
          have hne : ls_g.isEmpty = false := by
            cases hl : ls_g.isEmpty
            · rfl
            · simp [maskCoverEqGen, hl] at hc
          simp only [maskCoverEqGen, hne, Bool.false_eq_true, ↓reduceIte] at hc
          split at hc
          · cases hc
          · next hnot =>
            have h' : ((bg₀ :: bg_tl).all (fun p => bg₀.1.eqUpToRegions p.1) &&
                ls_g.all (fun p => bg₀.1.eqUpToRegions p.1)) = true := by simpa using hnot
            exact Bool.and_eq_true _ _ |>.mp h'
        have hlen_b : ∀ r ∈ allRegs, ∀ σ τ R, GAbsProj.projBorrows σ τ R ∈ inProjs_g r →
            σ = σ₀ → (substGTySym θ τ).allRegions.length = n := by
          intro r hr σ τ R hqr hσ
          subst hσ
          have hmem : (τ, R) ∈ bs_g := List.mem_filterMap.mpr
            ⟨.projBorrows σ τ R, List.mem_flatMap.mpr ⟨r, hr, hqr⟩, by simp [pickB]⟩
          rw [hbg] at hmem
          have heq := (List.all_eq_true.mp hagree_g.1) (τ, R) hmem
          have hsc := hin_sc r hr σ τ R hqr
          dsimp only [n]
          rw [allRegions_substGTySym_len_eq_multi hval himp himp_uniq τ hsc.1 hsc.2.1,
            allRegions_substGTySym_len_eq_multi hval himp himp_uniq bg₀.1 hbg₀_sc.1 hbg₀_sc.2,
            ← regionCountsGen_ty_eq bg₀.1 τ heq hbg₀_sc.2 hsc.2.1]
        have hlen_l : ∀ A ∈ Ω.abs, ∀ σ τ R, GAbsProj.projLoans σ τ R ∈ A.projs →
            σ = σ₀ → (substGTySym θ τ).allRegions.length = n := by
          intro A hA σ τ R hqa hσ
          subst hσ
          have hmem : (τ, R) ∈ ls_g := List.mem_flatMap.mpr
            ⟨A, hA, List.mem_filterMap.mpr ⟨.projLoans σ τ R, hqa, by simp [pickL]⟩⟩
          have heq := (List.all_eq_true.mp hagree_g.2) (τ, R) hmem
          have hsc := habs_sc A hA σ τ R hqa
          dsimp only [n]
          rw [allRegions_substGTySym_len_eq_multi hval himp himp_uniq τ hsc.1 hsc.2.1,
            allRegions_substGTySym_len_eq_multi hval himp himp_uniq bg₀.1 hbg₀_sc.1 hbg₀_sc.2,
            ← regionCountsGen_ty_eq bg₀.1 τ heq hbg₀_sc.2 hsc.2.1]
        have hbs := projPartition_bs_congr hval himp himp_none himp_uniq
          (fun r hr σ τ R hqr => by
            have hs := hin_sc r hr σ τ R hqr
            exact ⟨hs.1, hs.2.1, hs.2.2.2.2.1, hs.2.2.2.2.2⟩)
          inProjs_c hinc σ₀ n hlen_b
        have hls := projPartition_ls_congr hval himp himp_none himp_uniq
          (fun A hA σ τ R hqa => by
            have hs := habs_sc A hA σ τ R hqa
            exact ⟨hs.1, hs.2.1, hs.2.2.2.2.1, hs.2.2.2.2.2⟩)
          σ₀ n hlen_l
        have hunf_len : ∀ b₀ ∈ bs_unf, b₀.1.allRegions.length = n := by
          intro b₀ hb₀
          dsimp only [bs_unf] at hb₀
          rw [List.mem_filterMap] at hb₀; rcases hb₀ with ⟨p, hp, hconv⟩
          dsimp only [conv] at hconv; split at hconv <;> cases hconv
          dsimp only [bs_g] at hp
          rw [List.mem_filterMap] at hp; rcases hp with ⟨q, hq, hqp⟩
          rw [List.mem_flatMap] at hq; rcases hq with ⟨r, hr, hqr⟩
          cases q with
          | projBorrows σ' τ' R' =>
            dsimp only [pickB] at hqp
            by_cases hσ : (σ' == σ₀) = true
            · simp only [hσ, ↓reduceIte, Option.some.injEq] at hqp
              rcases hqp with ⟨rfl, rfl⟩
              exact hlen_b r hr _ _ _ hqr (beq_iff_eq.mp hσ)
            · simp [hσ] at hqp
          | _ => cases hqp
        have hty_unf : ∀ b₀ ∈ bs_unf, ∀ b ∈ bs_unf, LLBCSharp.EqUpToRegions b₀.1 b.1 := by
          cases hbu : bs_unf with
          | nil => intro b₀ hb₀; cases hb₀
          | cons u₀ ut =>
            have hcu : LLBCSharp.maskCoverEq bs_unf ls_unf = true := hcov_unf
            rw [hbu] at hcu
            have hne : ls_unf.isEmpty = false := by
              cases hl : ls_unf.isEmpty
              · rfl
              · simp [LLBCSharp.maskCoverEq, hl] at hcu
            simp only [LLBCSharp.maskCoverEq, hne,
              Bool.false_eq_true, ↓reduceIte] at hcu
            have hall_u : (u₀ :: ut).all (fun p => decide (LLBCSharp.EqUpToRegions u₀.1 p.1)) = true := by
              cases ha : (u₀ :: ut).all (fun p => decide (LLBCSharp.EqUpToRegions u₀.1 p.1))
              · simp [ha] at hcu
              · rfl
            rw [List.all_eq_true] at hall_u
            intro b₀ hb₀ b hb
            have h1 := of_decide_eq_true (hall_u b₀ (hbu ▸ hb₀))
            have h2 := of_decide_eq_true (hall_u b (hbu ▸ hb))
            exact h1.symm.trans h2
        have hl_unf : ∀ b₀ ∈ bs_unf, ∀ l ∈ ls_unf, LLBCSharp.EqUpToRegions b₀.1 l.1 := by
          cases hbu : bs_unf with
          | nil => intro b₀ hb₀; cases hb₀
          | cons u₀ ut =>
            have hcu : LLBCSharp.maskCoverEq bs_unf ls_unf = true := hcov_unf
            rw [hbu] at hcu
            have hne : ls_unf.isEmpty = false := by
              cases hl : ls_unf.isEmpty
              · rfl
              · simp [LLBCSharp.maskCoverEq, hl] at hcu
            simp only [LLBCSharp.maskCoverEq, hne,
              Bool.false_eq_true, ↓reduceIte] at hcu
            have hall_u : (u₀ :: ut).all (fun p => decide (LLBCSharp.EqUpToRegions u₀.1 p.1)) = true ∧
                ls_unf.all (fun p => decide (LLBCSharp.EqUpToRegions u₀.1 p.1)) = true := by
              split at hcu
              · cases hcu
              · next hnot =>
                have h' : ((u₀ :: ut).all (fun p => decide (LLBCSharp.EqUpToRegions u₀.1 p.1)) &&
                    ls_unf.all (fun p => decide (LLBCSharp.EqUpToRegions u₀.1 p.1))) = true := by simpa using hnot
                exact Bool.and_eq_true _ _ |>.mp h'
            intro b₀ hb₀ l hl
            have h1 := of_decide_eq_true ((List.all_eq_true.mp hall_u.1) b₀ (hbu ▸ hb₀))
            have h2 := of_decide_eq_true ((List.all_eq_true.mp hall_u.2) l hl)
            exact h1.symm.trans h2
        exact maskCoverEq_congr_parts hbs.1 hls.1
          (fun b₀ hb₀ b hb => by
            obtain ⟨b', hb', heq⟩ := hbs.2.1 b hb
            exact heq ▸ hty_unf b₀ hb₀ b' hb')
          (fun b₀ hb₀ l hl => by
            obtain ⟨l', hl', heq⟩ := hls.2.1 l hl
            exact heq ▸ hl_unf b₀ hb₀ l' hl')
          (fun b₀ hb₀ => by rw [hunf_len b₀ hb₀]; exact hbs.2.2)
          (fun b₀ hb₀ => by rw [hunf_len b₀ hb₀]; exact hls.2.2)
          hcov_unf

theorem flatMutGen_imp_nestedMutShapeOkGen {tps : List TyParamDecl} :
    ∀ {τ : GTy}, τ.flatMutGen tps = true → τ.nestedMutShapeOkGen tps = true
  | .bool, _ | .int, _ | .unit, _ | .rawPtr _, _ => rfl
  | .pair _ _, h | .sum _ _, h => by
    simp only [GTy.flatMutGen, Bool.and_eq_true] at h
    simp [GTy.nestedMutShapeOkGen, flatMutGen_imp_nestedMutShapeOkGen h.1,
      flatMutGen_imp_nestedMutShapeOkGen h.2]
  | .ref _ _, h => by simpa [GTy.flatMutGen, GTy.nestedMutShapeOkGen] using h
  | .refMut _ τ_in, h => by
    simp only [GTy.flatMutGen, Bool.not_eq_true'] at h
    dsimp only [GTy.nestedMutShapeOkGen]
    exact flatMutGen_hasBorrows_false_imp_nestedMutShapeOkGen h
  | .unsafeCell _, h | .adt _, h | .tvar _, h => by simpa [GTy.flatMutGen, GTy.nestedMutShapeOkGen] using h
where
  flatMutGen_hasBorrows_false_imp_nestedMutShapeOkGen :
      ∀ {τ : GTy}, τ.hasBorrowsOf tps = false → τ.nestedMutShapeOkGen tps = true
    | .bool, _ | .int, _ | .unit, _ | .rawPtr _, _ => rfl
    | .pair _ _, h | .sum _ _, h => by
      simp only [GTy.hasBorrowsOf, Bool.or_eq_false_iff] at h
      simp [GTy.nestedMutShapeOkGen, flatMutGen_hasBorrows_false_imp_nestedMutShapeOkGen h.1,
        flatMutGen_hasBorrows_false_imp_nestedMutShapeOkGen h.2]
    | .ref _ _, h | .refMut _ _, h => by simp [GTy.hasBorrowsOf] at h
    | .unsafeCell _, h => by simp [GTy.hasBorrowsOf] at h; simp [GTy.nestedMutShapeOkGen, h]
    | .adt s, h => by
      rcases s with ⟨nm, args, szm1, m, fr, se, sy, cp, rs, bms⟩
      simp only [GTy.hasBorrowsOf, GAdtSpec.hasBorrowsOf, Bool.or_eq_false_iff] at h
      simp [GTy.nestedMutShapeOkGen, GAdtSpec.typeArgs, h.2]
    | .tvar α, h => by
      dsimp only [GTy.hasBorrowsOf] at h
      cases hf : tps.find? (·.id == α) <;> simp [hf] at h
      simp [GTy.nestedMutShapeOkGen, hf]

private theorem opaqueSharedRetArgOk_of_isPlain_hasBorrows_false :
    ∀ (v : LLBCSharp.Val) (τ retTy : LLBCSharp.Ty),
      v.isPlainVal = true → τ.hasBorrows = false → LLBCSharp.opaqueSharedRetArgOk v τ retTy = true := by
  intro v
  induction v with
  | pair v₀ v₁ ih₀ ih₁ =>
    intro τ retTy hp hb
    cases τ with
    | pair τ₀ τ₁ =>
      simp only [LLBCSharp.Val.isPlainVal, Bool.and_eq_true] at hp
      simp only [LLBCSharp.Ty.hasBorrows, Bool.or_eq_false_iff] at hb
      simp [LLBCSharp.opaqueSharedRetArgOk, ih₀ τ₀ retTy hp.1 hb.1, ih₁ τ₁ retTy hp.2 hb.2]
    | _ => rfl
  | left v₀ _ ih =>
    intro τ retTy hp hb
    cases τ with
    | sum τ₀ _ =>
      simp only [LLBCSharp.Val.isPlainVal] at hp
      simp only [LLBCSharp.Ty.hasBorrows, Bool.or_eq_false_iff] at hb
      exact ih τ₀ retTy hp hb.1
    | _ => rfl
  | right v₁ _ ih =>
    intro τ retTy hp hb
    cases τ with
    | sum _ τ₁ =>
      simp only [LLBCSharp.Val.isPlainVal] at hp
      simp only [LLBCSharp.Ty.hasBorrows, Bool.or_eq_false_iff] at hb
      exact ih τ₁ retTy hp hb.2
    | _ => rfl
  | borrowShr _ _ => intro _ _ hp _; simp [LLBCSharp.Val.isPlainVal] at hp
  | _ => intro τ _ _ _; cases τ <;> rfl

theorem opaqueSharedRetArgOkGen_substFanout {tps : List TyParamDecl} {fnRegs : List LLBC.RegionVar}
    {θ : TySubst} (hval : ValidTySubstMulti tps fnRegs θ)
    (himp : ∀ tp ∈ tps, tp.noBorrows = false → ∃ r_tp, tp.implicitRegion = some r_tp)
    (himp_none : ∀ tp ∈ tps, tp.noBorrows = true → tp.implicitRegion = none)
    (himp_uniq : ∀ tp ∈ tps, ∀ tp' ∈ tps, tp'.id ≠ tp.id →
      tp.implicitRegion.isSome → tp'.implicitRegion ≠ tp.implicitRegion)
    (htp_uniq : ∀ tp₁ ∈ tps, ∀ tp₂ ∈ tps, tp₁.id = tp₂.id → tp₁.implicitRegion = tp₂.implicitRegion)
    {Ω : GState} {regions : List LLBC.RegionVar} {retTy : GTy}
    (hret_sh : retTy.nestedMutShapeOkGen tps = true)
    (hret_exp : ∀ ρ ∈ retTy.allExplicitRegions, ExplicitRegScoped tps θ ρ) :
    ∀ {allowAny : Bool} {v : GVal} {τ : GTy},
      WellTypedArgGen tps Ω regions allowAny v τ →
      τ.nestedMutShapeOkGen tps = true →
      (∀ ρ ∈ τ.allExplicitRegions, ExplicitRegScoped tps θ ρ) →
      (∀ r, τ.containsRegion tps r = true → ScopedReg tps θ r) →
      (∀ r, retTy.containsRegion tps r = true → ScopedReg tps θ r) →
      opaqueSharedRetArgOkGen tps v τ retTy = true →
      LLBCSharp.opaqueSharedRetArgOk (substGValWith false (fun _ => 0) θ v) (substGTySym θ τ)
        (substGTySym θ retTy) = true := by
  intro allowAny v τ hw
  induction hw with
  | symbolic hnoBor hplain _ _ =>
    intro _ _ _ _ _
    exact opaqueSharedRetArgOk_of_isPlain_hasBorrows_false _ _ _
      (substGValWith_isPlainVal_of_isPlain false (fun _ => 0) θ hplain)
      (substGTySym_hasBorrows_false_multi hval hnoBor)
  | pair _ _ ih₀ ih₁ =>
    intro hsh hexp hsc hret_sc hok
    simp only [GTy.nestedMutShapeOkGen, Bool.and_eq_true] at hsh
    simp only [GTy.allExplicitRegions, List.mem_append] at hexp
    simp only [GTy.containsRegion, Bool.or_eq_true] at hsc
    simp only [opaqueSharedRetArgOkGen, Bool.and_eq_true] at hok
    dsimp only [substGValWith]
    simp only [substGTySym_pair, LLBCSharp.opaqueSharedRetArgOk, Bool.and_eq_true]
    exact ⟨ih₀ hsh.1 (fun ρ hρ => hexp ρ (.inl hρ)) (fun r hr => hsc r (.inl hr)) hret_sc hok.1,
      ih₁ hsh.2 (fun ρ hρ => hexp ρ (.inr hρ)) (fun r hr => hsc r (.inr hr)) hret_sc hok.2⟩
  | sumLeft _ _ ih =>
    intro hsh hexp hsc hret_sc hok
    simp only [GTy.nestedMutShapeOkGen, Bool.and_eq_true] at hsh
    simp only [GTy.allExplicitRegions, List.mem_append] at hexp
    simp only [GTy.containsRegion, Bool.or_eq_true] at hsc
    dsimp only [opaqueSharedRetArgOkGen] at hok
    dsimp only [substGValWith]
    simp only [substGTySym_sum, LLBCSharp.opaqueSharedRetArgOk]
    exact ih hsh.1 (fun ρ hρ => hexp ρ (.inl hρ)) (fun r hr => hsc r (.inl hr)) hret_sc hok
  | sumRight _ _ ih =>
    intro hsh hexp hsc hret_sc hok
    simp only [GTy.nestedMutShapeOkGen, Bool.and_eq_true] at hsh
    simp only [GTy.allExplicitRegions, List.mem_append] at hexp
    simp only [GTy.containsRegion, Bool.or_eq_true] at hsc
    dsimp only [opaqueSharedRetArgOkGen] at hok
    dsimp only [substGValWith]
    simp only [substGTySym_sum, LLBCSharp.opaqueSharedRetArgOk]
    exact ih hsh.2 (fun ρ hρ => hexp ρ (.inr hρ)) (fun r hr => hsc r (.inr hr)) hret_sc hok
  | @shared _ ℓ ρ τ_in _ _ _ _ _ _ _ _ =>
    intro hsh hexp hsc hret_sc hok
    dsimp only [substGValWith]
    simp only [substGTySym_ref, LLBCSharp.opaqueSharedRetArgOk]
    cases hb_c : (substGTySym θ τ_in).hasBorrows
    · simp
    · have hb_g : τ_in.hasBorrowsOf tps = true := by
        cases hbg : τ_in.hasBorrowsOf tps
        · rw [substGTySym_hasBorrows_false_multi hval hbg] at hb_c; cases hb_c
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
        rw [substGTySym_allRegions_eq_flatMap_multi hval himp himp_uniq τ_in hsh_in
          (fun ρ' hρ' => (hexp_in ρ' hρ').1), List.mem_flatMap] at hc_all
        obtain ⟨r, hr_in, hc_map⟩ := hc_all
        have hrr := hok r hr_in
        simp only [Bool.or_eq_true, beq_iff_eq, Bool.not_eq_true'] at hrr
        rcases hrr with rfl | hret_nr
        · rw [hρ_exp.mapRegion_eq, List.mem_singleton] at hc_map; simp [hc_map]
        · by_cases hcr : (substGTySym θ retTy).containsRegion c = true
          · exfalso
            rw [substGTySym_containsRegion_iff_multi hval himp himp_none himp_uniq hret_sh
              (fun ρ' hρ' => (hret_exp ρ' hρ').1) c] at hcr
            obtain ⟨r', hr', hcr'⟩ := hcr
            have hr_sc : ScopedReg tps θ r :=
              hsc r (Bool.or_eq_true_iff.mpr (.inr ((containsRegion_gen_iff_mem_allRegionsGen himp_none r τ_in).mpr hr_in)))
            have heq := mapRegion_inj_of_scoped_multi hval himp_uniq htp_uniq (hret_sc r' hr') hr_sc hcr' hc_map
            subst heq; rw [hret_nr] at hr'; cases hr'
          · simp [Bool.eq_false_iff.mpr hcr]
      · rfl
  | mutPlain _ _ _ _ _ | mutNested _ _ _ _ _ _ | staticMut _ _ _ _ _ _ _ _ _ _ =>
    intro _ _ _ _ _; rfl
  | staticShared hnoBor _ _ _ _ _ _ _ _ _ _ =>
    intro _ _ _ _ _
    dsimp only [substGValWith]
    simp [substGTySym_ref, LLBCSharp.opaqueSharedRetArgOk,
      substGTySym_hasBorrows_false_multi hval hnoBor]
  | @symProj _ _ τ_sv _ _ _ _ _ _ _ _ =>
    intro _ _ _ _ _
    dsimp only [substGValWith]; cases (substGTySym θ τ_sv).hasBorrows <;> rfl

theorem opaqueSharedRetOkGen_substFanout {tps : List TyParamDecl} {fnRegs : List LLBC.RegionVar}
    {θ : TySubst} (hval : ValidTySubstMulti tps fnRegs θ)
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
    LLBCSharp.opaqueSharedRetOk (argVals.map (substGValWith false (fun _ => 0) θ))
      (paramTys.map (substGTySym θ)) (substGTySym θ retTy) = true := by
  induction hwt with
  | nil => rfl
  | cons hh ht ih =>
    simp only [opaqueSharedRetOkGen, Bool.and_eq_true] at hok
    simp only [List.map_cons, LLBCSharp.opaqueSharedRetOk, Bool.and_eq_true]
    exact ⟨opaqueSharedRetArgOkGen_substFanout hval himp himp_none himp_uniq htp_uniq hsh_r hexp_r
        hh (hsh_p _ List.mem_cons_self) (hexp_p _ List.mem_cons_self)
        (hsc_p _ List.mem_cons_self) hsc_r hok.1,
      ih (fun τ hτ => hsh_p τ (List.mem_cons_of_mem _ hτ))
        (fun τ hτ => hexp_p τ (List.mem_cons_of_mem _ hτ))
        (fun τ hτ => hsc_p τ (List.mem_cons_of_mem _ hτ)) hok.2⟩

end MaskCalculus

end SubstGInstSigFanout

end LeanDev.LLBCSharp.Generic
