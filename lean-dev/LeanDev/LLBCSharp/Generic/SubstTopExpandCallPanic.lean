import LeanDev.LLBCSharp.Generic.SubstTopExpand

/-!
# Expand-Mode Merge, `StateRelGen`, and Panic-Call Helpers (`SubstTopExpandCallPanic.lean`)

Companion to `SubstTopExpandCall.lean` providing:
1. Expand-mode (`expandRefMut = true`) `MergeAbsGen` and `StateRelGen` lowering
   (`mergeAbsGen_subst_expand`, `StateRelGen.mergeExpandOk`, `stateRelGen_substExpandCall`),
   including `StateRelGen.dropStaticLoanShr` and `StateRelGen.clearStaticAbs`.
2. Call and panic-call child-slot / `InstSigPanic` helper lemmas for flat `expandRefMut = true`
   lowering (`funDecl_callExpectedChildTysPanic_of_nestedInner_nil_expand`,
   `instSigPanic_newAbs_length_of_nested_nil`, etc.).
-/

namespace LeanDev.LLBCSharp.Generic

open LeanDev.ITree

/-! ## Section 1: Expand-Mode `MergeAbsGen` & `StateRelGen` Lowering -/

section MergeAbsAndStateRelExpand

private theorem substGRegionAbsWith?_absId (expandRefMut : Bool) (loanOf : LLBCSharp.SymId → LLBC.Loan)
    (tps : List TyParamDecl) (θ : TySubst) (keptIds : List LLBCSharp.AbsId)
    {A : GRegionAbs} {A_c : LLBCSharp.RegionAbs}
    (h : substGRegionAbsWith? expandRefMut loanOf tps θ keptIds A = some A_c) : A_c.absId = A.absId := by
  unfold substGRegionAbsWith? at h; cases he : A.isErased tps θ <;> simp [he] at h; subst h; rfl

theorem substGRegionAbsWith?_erased_false_true (loanOf : LLBCSharp.SymId → LLBC.Loan)
    {tps : List TyParamDecl} {θ : TySubst} {keptIds : List LLBCSharp.AbsId}
    {A : GRegionAbs} {A' : LLBCSharp.RegionAbs}
    (h : substGRegionAbsWith? true loanOf tps θ keptIds A = some A') :
    A.isErased tps θ = false ∧
    A' = { absId := A.absId, regions := A.regions.flatMap (mapRegion tps θ),
           vals := A.vals.map (substGValWith true loanOf θ) ++ absPermProjsExpandVals loanOf tps θ A.projs,
           projs := absPermProjsExpandProjs tps θ A.projs, waitsOn := A.waitsOn.filter (keptIds.contains ·),
           edgeOutTys := (A.edgeOutIds.filter (keptIds.contains ·)).map (·, []), noPureShr := A.noPureShr } := by
  unfold substGRegionAbsWith? at h; cases he : A.isErased tps θ
  · simp only [he, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at h; exact ⟨rfl, h.symm⟩
  · simp [he] at h

theorem absPermProjsExpandVals_append (loanOf : LLBCSharp.SymId → LLBC.Loan)
    (tps : List TyParamDecl) (θ : TySubst) (ps₀ ps₁ : List GAbsProj) :
    absPermProjsExpandVals loanOf tps θ (ps₀ ++ ps₁) =
      absPermProjsExpandVals loanOf tps θ ps₀ ++ absPermProjsExpandVals loanOf tps θ ps₁ := List.filterMap_append

theorem absPermProjsExpandProjs_append (tps : List TyParamDecl) (θ : TySubst) (ps₀ ps₁ : List GAbsProj) :
    absPermProjsExpandProjs tps θ (ps₀ ++ ps₁) =
      absPermProjsExpandProjs tps θ ps₀ ++ absPermProjsExpandProjs tps θ ps₁ := List.filterMap_append

theorem absPermProjsExpandVals_erased (loanOf : LLBCSharp.SymId → LLBC.Loan)
    (tps : List TyParamDecl) (θ : TySubst) {p : GAbsProj}
    (hp : match p with | .projBorrows _ _ R | .projLoans _ _ R => (R.flatMap (mapRegion tps θ)).isEmpty = true | _ => True) :
    absPermProjsExpandVals loanOf tps θ [p] = [] := by
  cases p with
  | projBorrows _ τ R | projLoans _ τ R =>
    dsimp only [absPermProjsExpandVals, List.filterMap_cons, List.filterMap_nil]; cases substGTySym θ τ <;> simp [hp]
  | pendingProjBorrows _ _ _ | pendingProjLoans _ _ _ => rfl

theorem absPermProjsExpandProjs_erased (tps : List TyParamDecl) (θ : TySubst) {p : GAbsProj}
    (hp : match p with | .projBorrows _ _ R | .projLoans _ _ R
      | .pendingProjBorrows _ _ R | .pendingProjLoans _ _ R => (R.flatMap (mapRegion tps θ)).isEmpty = true) :
    absPermProjsExpandProjs tps θ [p] = [] := by
  cases p with
  | projBorrows _ τ R | projLoans _ τ R =>
    dsimp only [absPermProjsExpandProjs, List.filterMap_cons, List.filterMap_nil]; cases substGTySym θ τ <;> simp [substGAbsProj?, hp]
  | pendingProjBorrows _ _ R | pendingProjLoans _ _ R =>
    dsimp only [absPermProjsExpandProjs, List.filterMap_cons, List.filterMap_nil, substGAbsProj?]; simp [hp]

theorem absPermProjsExpandVals_proj_refMut (loanOf : LLBCSharp.SymId → LLBC.Loan)
    (tps : List TyParamDecl) (θ : TySubst) (σ : LLBCSharp.SymId) (τ : GTy) (R : List LLBC.RegionVar)
    {ρ : LLBC.RegionVar} {τ_in : LLBCSharp.Ty} (hne : (R.flatMap (mapRegion tps θ)).isEmpty = false)
    (hτ : substGTySym θ τ = .refMut ρ τ_in) (hnb : τ_in.hasBorrows = false) :
    absPermProjsExpandVals loanOf tps θ [.projLoans σ τ R] = [.loanMut (loanOf σ) τ_in] ∧
    absPermProjsExpandVals loanOf tps θ [.projBorrows σ τ R] = [.borrowMut (loanOf σ) (.ignored τ_in)] := by
  dsimp only [absPermProjsExpandVals, List.filterMap_cons, List.filterMap_nil]; rw [hτ]; simp [hne, hnb]

theorem absPermProjsExpandProjs_proj_refMut (tps : List TyParamDecl) (θ : TySubst)
    (σ : LLBCSharp.SymId) (τ : GTy) (R : List LLBC.RegionVar) {ρ : LLBC.RegionVar} {τ_in : LLBCSharp.Ty}
    (hne : (R.flatMap (mapRegion tps θ)).isEmpty = false) (hτ : substGTySym θ τ = .refMut ρ τ_in) (hnb : τ_in.hasBorrows = false) :
    absPermProjsExpandProjs tps θ [.projLoans σ τ R] = [] ∧
    absPermProjsExpandProjs tps θ [.projBorrows σ τ R] = [] := by
  dsimp only [absPermProjsExpandProjs, List.filterMap_cons, List.filterMap_nil]; rw [hτ]; simp [hne, hnb]

theorem absPermProjsExpandVals_proj_other (loanOf : LLBCSharp.SymId → LLBC.Loan)
    (tps : List TyParamDecl) (θ : TySubst) (σ : LLBCSharp.SymId) (τ : GTy) (R : List LLBC.RegionVar)
    (hno : ∀ ρ τ_in, substGTySym θ τ = .refMut ρ τ_in → τ_in.hasBorrows = true) :
    absPermProjsExpandVals loanOf tps θ [.projLoans σ τ R] = [] ∧
    absPermProjsExpandVals loanOf tps θ [.projBorrows σ τ R] = [] := by
  dsimp only [absPermProjsExpandVals, List.filterMap_cons, List.filterMap_nil]
  cases hτ : substGTySym θ τ with
  | refMut ρ τ_in => simp [hno ρ τ_in hτ]
  | _ => exact ⟨rfl, rfl⟩

theorem absPermProjsExpandProjs_proj_other (tps : List TyParamDecl) (θ : TySubst)
    (σ : LLBCSharp.SymId) (τ : GTy) (R : List LLBC.RegionVar)
    (hne : (R.flatMap (mapRegion tps θ)).isEmpty = false)
    (hno : ∀ ρ τ_in, substGTySym θ τ = .refMut ρ τ_in → τ_in.hasBorrows = true) :
    absPermProjsExpandProjs tps θ [.projLoans σ τ R] = [.projLoans σ (substGTySym θ τ) (R.flatMap (mapRegion tps θ))] ∧
    absPermProjsExpandProjs tps θ [.projBorrows σ τ R] = [.projBorrows σ (substGTySym θ τ) (R.flatMap (mapRegion tps θ))] := by
  dsimp only [absPermProjsExpandProjs, List.filterMap_cons, List.filterMap_nil]
  cases hτ : substGTySym θ τ with
  | refMut ρ τ_in => simp [substGAbsProj?, hne, hτ, hno ρ τ_in hτ]
  | _ => simp [substGAbsProj?, hne, hτ]

private theorem substGRegionAbsWith?_true_with_vals (loanOf : LLBCSharp.SymId → LLBC.Loan) {tps : List TyParamDecl} {θ : TySubst} {keptIds : List LLBCSharp.AbsId}
    {A : GRegionAbs} {A' : LLBCSharp.RegionAbs} (h : substGRegionAbsWith? true loanOf tps θ keptIds A = some A') (vals' : List GVal) :
    substGRegionAbsWith? true loanOf tps θ keptIds { A with vals := vals' } =
      some { A' with vals := vals'.map (substGValWith true loanOf θ) ++ absPermProjsExpandVals loanOf tps θ A.projs } := by
  obtain ⟨her, rfl⟩ := substGRegionAbsWith?_erased_false_true loanOf h
  simp only [substGRegionAbsWith?, (show ({ A with vals := vals' } : GRegionAbs).isErased tps θ = false from her), Bool.false_eq_true, ↓reduceIte]; rfl

private theorem substGRegionAbsWith?_true_with_projs (loanOf : LLBCSharp.SymId → LLBC.Loan) {tps : List TyParamDecl} {θ : TySubst} {keptIds : List LLBCSharp.AbsId}
    {A : GRegionAbs} {A' : LLBCSharp.RegionAbs} (h : substGRegionAbsWith? true loanOf tps θ keptIds A = some A') (projs' : List GAbsProj) :
    substGRegionAbsWith? true loanOf tps θ keptIds { A with projs := projs' } =
      some { A' with vals := A.vals.map (substGValWith true loanOf θ) ++ absPermProjsExpandVals loanOf tps θ projs', projs := absPermProjsExpandProjs tps θ projs' } := by
  obtain ⟨her, rfl⟩ := substGRegionAbsWith?_erased_false_true loanOf h
  simp only [substGRegionAbsWith?, (show ({ A with projs := projs' } : GRegionAbs).isErased tps θ = false from her), Bool.false_eq_true, ↓reduceIte]; rfl

private theorem abs_projSplit (loanOf : LLBCSharp.SymId → LLBC.Loan) {tps : List TyParamDecl} {θ : TySubst} {keptIds : List LLBCSharp.AbsId}
    {A : GRegionAbs} {A' B' : LLBCSharp.RegionAbs} {pre suf : List GAbsProj} {p : GAbsProj} {dv : List LLBCSharp.Val} {dp : List LLBCSharp.AbsProj}
    (hsub : substGRegionAbsWith? true loanOf tps θ keptIds A = some A') (hprojs : A.projs = pre ++ [p] ++ suf)
    (hsub' : substGRegionAbsWith? true loanOf tps θ keptIds { A with projs := pre ++ suf } = some B')
    (hv : absPermProjsExpandVals loanOf tps θ [p] = dv) (hp : absPermProjsExpandProjs tps θ [p] = dp) :
    A'.vals = (A.vals.map (substGValWith true loanOf θ) ++ absPermProjsExpandVals loanOf tps θ pre) ++ dv ++ absPermProjsExpandVals loanOf tps θ suf ∧
      A'.projs = absPermProjsExpandProjs tps θ pre ++ dp ++ absPermProjsExpandProjs tps θ suf ∧
      B' = { A' with
        vals := (A.vals.map (substGValWith true loanOf θ) ++ absPermProjsExpandVals loanOf tps θ pre) ++ absPermProjsExpandVals loanOf tps θ suf,
        projs := absPermProjsExpandProjs tps θ pre ++ absPermProjsExpandProjs tps θ suf } := by
  obtain ⟨_, rfl⟩ := substGRegionAbsWith?_erased_false_true loanOf hsub; obtain ⟨_, rfl⟩ := substGRegionAbsWith?_erased_false_true loanOf hsub'
  have hv_A : absPermProjsExpandVals loanOf tps θ A.projs = absPermProjsExpandVals loanOf tps θ pre ++ dv ++ absPermProjsExpandVals loanOf tps θ suf := by
    rw [hprojs, absPermProjsExpandVals_append, absPermProjsExpandVals_append, hv]
  have hp_A : absPermProjsExpandProjs tps θ A.projs = absPermProjsExpandProjs tps θ pre ++ dp ++ absPermProjsExpandProjs tps θ suf := by
    rw [hprojs, absPermProjsExpandProjs_append, absPermProjsExpandProjs_append, hp]
  refine ⟨by rw [hv_A]; simp [List.append_assoc], hp_A, ?_⟩
  congr 1
  · rw [absPermProjsExpandVals_append, List.append_assoc]
  · exact absPermProjsExpandProjs_append tps θ pre suf

/-- Lower `MergeAbsGen` to `LLBCSharp.MergeAbs` under `expandRefMut = true` and `loanOf`. -/
theorem mergeAbsGen_subst_expand (loanOf : LLBCSharp.SymId → LLBC.Loan)
    {tps : List TyParamDecl} {fnRegs : List LLBC.RegionVar} {θ : TySubst}
    (hval : ValidTySubst tps fnRegs θ) (keptIds : List LLBCSharp.AbsId) :
    ∀ {A₀ A₁ A : GRegionAbs} {A₀' A₁' A' : LLBCSharp.RegionAbs},
      MergeAbsGen A₀ A₁ A →
      substGRegionAbsWith? true loanOf tps θ keptIds A₀ = some A₀' →
      substGRegionAbsWith? true loanOf tps θ keptIds A₁ = some A₁' →
      substGRegionAbsWith? true loanOf tps θ keptIds A = some A' →
      (∀ r₁ ∈ A₀.regions ++ A₁.regions, ∀ r₂ ∈ A₀.regions ++ A₁.regions,
        r₁ ≠ r₂ → ∀ c ∈ mapRegion tps θ r₁, c ∉ mapRegion tps θ r₂) →
      (∀ σ τ R, GAbsProj.projLoans σ τ R ∈ A₀.projs → τ.noRawPtrRegionsOf tps = true) →
      (A₁.vals = [] ∨ absPermProjsExpandVals loanOf tps θ A₀.projs = []) →
      (tps.all (fun tp => tp.implicitRegion != some LLBCSharp.staticRegion) = true) →
      LLBCSharp.MergeAbs A₀' A₁' A'
  | A₀, A₁, _, A₀', A₁', A', .union _ _ absId hwaits _ hstatic, h₀, h₁, hA, hdisj, _, hord, hnoImpStatic => by
    obtain ⟨_, rfl⟩ := substGRegionAbsWith?_erased_false_true loanOf h₀
    obtain ⟨_, rfl⟩ := substGRegionAbsWith?_erased_false_true loanOf h₁
    obtain ⟨_, rfl⟩ := substGRegionAbsWith?_erased_false_true loanOf hA
    have hwaits' : A₀.absId ∉ A₁.waitsOn.filter (keptIds.contains ·) ∧ A₁.absId ∉ A₀.waitsOn.filter (keptIds.contains ·) :=
      ⟨fun hm => hwaits.1 (List.mem_filter.mp hm).1, fun hm => hwaits.2 (List.mem_filter.mp hm).1⟩
    let A₀c : LLBCSharp.RegionAbs :=
      { absId := A₀.absId, regions := A₀.regions.flatMap (mapRegion tps θ),
        vals := A₀.vals.map (substGValWith true loanOf θ) ++ absPermProjsExpandVals loanOf tps θ A₀.projs,
        projs := absPermProjsExpandProjs tps θ A₀.projs, waitsOn := A₀.waitsOn.filter (keptIds.contains ·),
        edgeOutTys := (A₀.edgeOutIds.filter (keptIds.contains ·)).map (fun x => (x, [])), noPureShr := A₀.noPureShr }
    let A₁c : LLBCSharp.RegionAbs :=
      { absId := A₁.absId, regions := A₁.regions.flatMap (mapRegion tps θ),
        vals := A₁.vals.map (substGValWith true loanOf θ) ++ absPermProjsExpandVals loanOf tps θ A₁.projs,
        projs := absPermProjsExpandProjs tps θ A₁.projs, waitsOn := A₁.waitsOn.filter (keptIds.contains ·),
        edgeOutTys := (A₁.edgeOutIds.filter (keptIds.contains ·)).map (fun x => (x, [])), noPureShr := A₁.noPureShr }
    have hstatic' :
        ((!A₀c.regions.contains LLBCSharp.staticRegion && !A₁c.regions.contains LLBCSharp.staticRegion) ||
         (A₀c.isStatic && A₁c.isStatic)) = true := by
      simp only [GRegionAbs.isStatic, Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq] at hstatic
      rcases hstatic with ⟨hns₀, hns₁⟩ | ⟨⟨_, hr₀⟩, ⟨_, hr₁⟩⟩
      · have hc₀ := flatMap_mapRegion_containsStatic_false (fun _ htp => hval.not_containsStatic htp) hns₀
        have hc₁ := flatMap_mapRegion_containsStatic_false (fun _ htp => hval.not_containsStatic htp) hns₁
        dsimp only [A₀c, A₁c]; rw [hc₀, hc₁]; rfl
      · rw [Bool.or_eq_true]; right
        dsimp only [LLBCSharp.RegionAbs.isStatic, A₀c, A₁c]
        rw [hr₀, hr₁, List.flatMap_cons, List.flatMap_nil, List.append_nil,
          SubstInitFinal.mapRegion_static θ hnoImpStatic, beq_self_eq_true]
    refine Eq.mp ?_ (LLBCSharp.MergeAbs.union A₀c A₁c absId hwaits' hstatic')
    congr 1; dsimp only [A₀c, A₁c]; congr 1
    · rw [SubstInstSig.eraseDups_flatMap_mapRegion_eq hval (A₀.regions ++ A₁.regions) hdisj, List.flatMap_append]
    · rw [List.map_append, absPermProjsExpandVals_append]; rcases hord with h1_nil | hep0_nil <;> simp [*, List.append_assoc]
    · exact (absPermProjsExpandProjs_append tps θ A₀.projs A₁.projs).symm
    · rw [SubstInstSig.dedupAbsIdsAux_nil_eq_eraseDups, ← List.filter_append, ← SubstInstSig.eraseDups_filter_comm,
          SubstInstSig.filter_filter_comm, ← SubstInstSig.eraseDups_filter_comm]
    · simp [List.filter_append, List.map_append]
  | A₀, A₁, A, A₀', A₁', A', @MergeAbsGen.mutCancel _ _ _ ℓ τ _ pre₀ suf₀ pre₁ suf₁ hvals₀ hvals₁ _ hty hmerge, h₀, h₁, hA, hdisj, hnr_tps, hord, hnoImpStatic => by
    obtain ⟨_, h0eq⟩ := substGRegionAbsWith?_erased_false_true loanOf h₀; obtain ⟨_, h1eq⟩ := substGRegionAbsWith?_erased_false_true loanOf h₁
    have h0_nil := hord.elim (fun h1 => by rw [hvals₁] at h1; simp at h1) id
    have hv0' : A₀'.vals = pre₀.map (substGValWith true loanOf θ) ++ [.loanMut ℓ (substGTySym θ τ)] ++ (suf₀.map (substGValWith true loanOf θ) ++ absPermProjsExpandVals loanOf tps θ A₀.projs) := by
      subst h0eq; rw [hvals₀]; simp [List.map_append, List.append_assoc, substGValWith]
    have hv1' : A₁'.vals = pre₁.map (substGValWith true loanOf θ) ++ [.borrowMut ℓ (.ignored (substGTySym θ τ))] ++ (suf₁.map (substGValWith true loanOf θ) ++ absPermProjsExpandVals loanOf tps θ A₁.projs) := by
      subst h1eq; rw [hvals₁, ← hty]; simp [List.map_append, List.append_assoc, substGValWith]
    exact LLBCSharp.MergeAbs.mutCancel hv0' hv1' (by simpa [List.map_append, List.append_assoc] using mergeAbsGen_subst_expand loanOf hval keptIds hmerge (substGRegionAbsWith?_true_with_vals loanOf h₀ (pre₀ ++ suf₀)) (substGRegionAbsWith?_true_with_vals loanOf h₁ (pre₁ ++ suf₁)) hA hdisj hnr_tps (.inr h0_nil) hnoImpStatic)
  | A₀, A₁, A, A₀', A₁', A', @MergeAbsGen.sharedCancel _ _ _ ℓ τ v pre₁ suf₁ hloan hvals₁ hmerge, h₀, h₁, hA, hdisj, hnr_tps, hord, hnoImpStatic => by
    obtain ⟨_, h0eq⟩ := substGRegionAbsWith?_erased_false_true loanOf h₀; obtain ⟨_, h1eq⟩ := substGRegionAbsWith?_erased_false_true loanOf h₁
    have h0_nil := hord.elim (fun h1 => by rw [hvals₁] at h1; simp at h1) id
    have hloan' : LLBCSharp.Val.loanShr ℓ (substGValWith true loanOf θ v) ∈ A₀'.vals := by subst h0eq; exact List.mem_append_left _ (List.mem_map.mpr ⟨_, hloan, rfl⟩)
    have hv1' : A₁'.vals = pre₁.map (substGValWith true loanOf θ) ++ [.borrowShr ℓ (substGTySym θ τ)] ++ (suf₁.map (substGValWith true loanOf θ) ++ absPermProjsExpandVals loanOf tps θ A₁.projs) := by
      subst h1eq; rw [hvals₁]; simp [List.map_append, List.append_assoc, substGValWith]
    exact LLBCSharp.MergeAbs.sharedCancel hloan' hv1' (by simpa [List.map_append, List.append_assoc] using mergeAbsGen_subst_expand loanOf hval keptIds hmerge h₀ (substGRegionAbsWith?_true_with_vals loanOf h₁ (pre₁ ++ suf₁)) hA hdisj hnr_tps (.inr h0_nil) hnoImpStatic)
  | A₀, A₁, A, A₀', A₁', A', @MergeAbsGen.projCancel _ _ _ σ τ _ R _ pre₀ suf₀ pre₁ suf₁ hprojs₀ hprojs₁ _ hty hregs _ hmerge, h₀, h₁, hA, hdisj, hnr_tps, hord, hnoImpStatic => by
    subst hty hregs
    have h0' := substGRegionAbsWith?_true_with_projs loanOf h₀ (pre₀ ++ suf₀); have h1' := substGRegionAbsWith?_true_with_projs loanOf h₁ (pre₁ ++ suf₁)
    have hnr_sub : ∀ σ₁ τ₁ R₁, GAbsProj.projLoans σ₁ τ₁ R₁ ∈ pre₀ ++ suf₀ → τ₁.noRawPtrRegionsOf tps = true := fun σ₁ τ₁ R₁ hm =>
      hnr_tps σ₁ τ₁ R₁ (hprojs₀ ▸ (List.mem_append.mp hm).elim (List.mem_append_left suf₀ ∘ List.mem_append_left _) (List.mem_append_right _))
    have hord_sub : A₁.vals = [] ∨ absPermProjsExpandVals loanOf tps θ (pre₀ ++ suf₀) = [] := hord.imp_right fun h0 => by
      rw [hprojs₀, absPermProjsExpandVals_append, absPermProjsExpandVals_append, List.append_eq_nil_iff, List.append_eq_nil_iff] at h0; rw [absPermProjsExpandVals_append, h0.1.1, h0.2]; rfl
    have hsub := mergeAbsGen_subst_expand loanOf hval keptIds hmerge h0' h1' hA hdisj hnr_sub hord_sub hnoImpStatic
    by_cases he : (R.flatMap (mapRegion tps θ)).isEmpty = true
    · obtain ⟨hv0, hp0, hb0⟩ := abs_projSplit loanOf h₀ hprojs₀ h0' (absPermProjsExpandVals_erased loanOf tps θ he) (absPermProjsExpandProjs_erased tps θ he)
      obtain ⟨hv1, hp1, hb1⟩ := abs_projSplit loanOf h₁ hprojs₁ h1' (absPermProjsExpandVals_erased loanOf tps θ he) (absPermProjsExpandProjs_erased tps θ he)
      rw [hb0, hb1] at hsub
      rw [show (A₀.vals.map (substGValWith true loanOf θ) ++ absPermProjsExpandVals loanOf tps θ pre₀) ++ absPermProjsExpandVals loanOf tps θ suf₀ = A₀'.vals by simp [hv0, List.append_assoc],
        show absPermProjsExpandProjs tps θ pre₀ ++ absPermProjsExpandProjs tps θ suf₀ = A₀'.projs by simp [hp0],
        show (A₁.vals.map (substGValWith true loanOf θ) ++ absPermProjsExpandVals loanOf tps θ pre₁) ++ absPermProjsExpandVals loanOf tps θ suf₁ = A₁'.vals by simp [hv1, List.append_assoc],
        show absPermProjsExpandProjs tps θ pre₁ ++ absPermProjsExpandProjs tps θ suf₁ = A₁'.projs by simp [hp1]] at hsub; simpa using hsub
    · have he_f := Bool.eq_false_iff.mpr he
      by_cases hrm : ∃ ρ τ_in, substGTySym θ τ = .refMut ρ τ_in ∧ τ_in.hasBorrows = false
      · rcases hrm with ⟨ρ, τ_in, hτ, hnb⟩
        obtain ⟨hv0', hp0, hb0⟩ := abs_projSplit loanOf h₀ hprojs₀ h0' (absPermProjsExpandVals_proj_refMut loanOf tps θ σ τ R he_f hτ hnb).1 (absPermProjsExpandProjs_proj_refMut tps θ σ τ R he_f hτ hnb).1
        obtain ⟨hv1', hp1, hb1⟩ := abs_projSplit loanOf h₁ hprojs₁ h1' (absPermProjsExpandVals_proj_refMut loanOf tps θ σ τ R he_f hτ hnb).2 (absPermProjsExpandProjs_proj_refMut tps θ σ τ R he_f hτ hnb).2
        rw [hb0, hb1, show absPermProjsExpandProjs tps θ pre₀ ++ absPermProjsExpandProjs tps θ suf₀ = A₀'.projs by simp [hp0],
          show absPermProjsExpandProjs tps θ pre₁ ++ absPermProjsExpandProjs tps θ suf₁ = A₁'.projs by simp [hp1]] at hsub
        exact LLBCSharp.MergeAbs.mutCancel hv0' hv1' hsub
      · have hno : ∀ ρ τ_in, substGTySym θ τ = .refMut ρ τ_in → τ_in.hasBorrows = true := fun ρ τ_in hτ => by cases hb : τ_in.hasBorrows; exact absurd ⟨ρ, τ_in, hτ, hb⟩ hrm; rfl
        obtain ⟨hep0_v, hep1_v⟩ := absPermProjsExpandVals_proj_other loanOf tps θ σ τ R hno; obtain ⟨hep0_p, hep1_p⟩ := absPermProjsExpandProjs_proj_other tps θ σ τ R he_f hno
        obtain ⟨hv0, hp0', hb0⟩ := abs_projSplit loanOf h₀ hprojs₀ h0' hep0_v hep0_p; obtain ⟨hv1, hp1', hb1⟩ := abs_projSplit loanOf h₁ hprojs₁ h1' hep1_v hep1_p
        rw [hb0, hb1] at hsub
        rw [show (A₀.vals.map (substGValWith true loanOf θ) ++ absPermProjsExpandVals loanOf tps θ pre₀) ++ absPermProjsExpandVals loanOf tps θ suf₀ = A₀'.vals by simp [hv0, List.append_assoc],
          show (A₁.vals.map (substGValWith true loanOf θ) ++ absPermProjsExpandVals loanOf tps θ pre₁) ++ absPermProjsExpandVals loanOf tps θ suf₁ = A₁'.vals by simp [hv1, List.append_assoc]] at hsub
        exact LLBCSharp.MergeAbs.projCancel hp0' hp1' (LLBCSharp.projMaskMatch_refl _ _) (substGTySym_noRawPtrRegions hval τ (hnr_tps σ τ R (by rw [hprojs₀]; simp))) hsub

/-- Extra ordering invariant required on `MergeAbsGen` steps under `expandRefMut = true` so
    expanded projector values commute properly with `A₁.vals`. Satisfied automatically on all
    implicit abstractions (`A₁.vals = []`). -/
def StateRelGen.mergeExpandOk (loanOf : LLBCSharp.SymId → LLBC.Loan) (tps : List TyParamDecl)
    (θ : TySubst) : ∀ {Ω_l Ω_r : GState}, StateRelGen tps Ω_l Ω_r → Prop
  | _, _, .trans h₀₁ h₁₂ => h₀₁.mergeExpandOk loanOf tps θ ∧ h₁₂.mergeExpandOk loanOf tps θ
  | _, _, .mergeAbs (A₀ := A₀) (A₁ := A₁) .. =>
    A₀.isErased tps θ = false → A₁.isErased tps θ = false →
      A₁.vals = [] ∨ absPermProjsExpandVals loanOf tps θ A₀.projs = []
  | _, _, .mergeAbsWaits (A₀ := A₀) (A₁ := A₁) .. =>
    A₀.isErased tps θ = false → A₁.isErased tps θ = false →
      A₁.vals = [] ∨ absPermProjsExpandVals loanOf tps θ A₀.projs = []
  | _, _, .mergeParentChildWaits (A₀ := A₀) (A₁ := A₁) .. =>
    A₀.isErased tps θ = false → A₁.isErased tps θ = false →
      A₁.vals = [] ∨ absPermProjsExpandVals loanOf tps θ A₀.projs = []
  | _, _, _ => True

private theorem list_erase_filter_comm {α : Type} [BEq α] [LawfulBEq α]
    (p : α → Bool) (x : α) (hpx : p x = true) (xs : List α) : (xs.filter p).erase x = (xs.erase x).filter p := by
  induction xs with
  | nil => rfl
  | cons y ys ih =>
    rw [List.filter_cons, List.erase_cons]
    by_cases hyx : y = x
    · subst hyx; rw [beq_self_eq_true y, hpx]; simp only [↓reduceIte, List.erase_cons, beq_self_eq_true]
    · have hne := beq_false_of_ne hyx
      cases hpy : p y <;> simp [hne, hpy, ih]

private theorem mem_erase_of_nodup_false {α : Type} [BEq α] [LawfulBEq α]
    {a : α} {xs : List α} (hnd : xs.Nodup) : a ∉ xs.erase a := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    have hnd' := List.nodup_cons.mp hnd
    rw [List.erase_cons]
    cases hx : x == a
    · simp only [Bool.false_eq_true, ↓reduceIte, List.mem_cons]
      rintro (rfl | hm); exact absurd (beq_self_eq_true a) (Bool.eq_false_iff.mp hx); exact ih hnd'.2 hm
    · simp only [↓reduceIte]; exact beq_iff_eq.mp hx ▸ hnd'.1

private theorem gState_uniqueAbsAt_removeAbs (Ω : GState) (a₀ a₁ : LLBCSharp.AbsId)
    (huniq : Ω.UniqueAbsAt a₁) : (Ω.removeAbs a₀).UniqueAbsAt a₁ := by
  have hle : ∀ (xs : List GRegionAbs), ((xs.filter (·.absId != a₀)).filter (·.absId == a₁)).length ≤
      (xs.filter (·.absId == a₁)).length := fun xs => by
    induction xs with
    | nil => exact Nat.le.refl
    | cons B Bs ih =>
      rw [List.filter_cons]
      cases B.absId != a₀ <;> simp only [Bool.false_eq_true, ↓reduceIte, List.filter_cons] <;>
        cases B.absId == a₁ <;> simp only [Bool.false_eq_true, ↓reduceIte, List.length_cons] <;>
        first | exact ih | exact Nat.le_trans ih (Nat.le_succ _) | exact Nat.succ_le_succ ih
  exact Nat.le_trans (hle Ω.abs) huniq

private theorem substGStateWith_pushAbs_of_erased_expand (loanOf : LLBCSharp.SymId → LLBC.Loan)
    (tps : List TyParamDecl) (θ : TySubst) (Ω : GState) {A : GRegionAbs} (he : A.isErased tps θ = true) :
    substGStateWith true loanOf tps θ (Ω.pushAbs A) = substGStateWith true loanOf tps θ Ω := by
  apply LLBCSharp.State.ext
  · intro _; rfl
  · dsimp only [substGStateWith, GState.pushAbs]
    have hkept : ((Ω.abs ++ [A]).filter (fun B => !B.isErased tps θ)).map GRegionAbs.absId =
        (Ω.abs.filter (fun B => !B.isErased tps θ)).map GRegionAbs.absId := by simp [List.filter_append, he]
    have hnone : [A].filterMap (substGRegionAbsWith? true loanOf tps θ
        ((Ω.abs.filter (fun B => !B.isErased tps θ)).map GRegionAbs.absId)) = [] := by simp [substGRegionAbsWith?, he]
    rw [hkept, List.filterMap_append, hnone, List.append_nil]

private theorem substGStateWith_freshAbsId_rem_expand (loanOf : LLBCSharp.SymId → LLBC.Loan)
    (tps : List TyParamDecl) (θ : TySubst) {Ω : GState} {a₀ a₁ a_new : LLBCSharp.AbsId}
    (hfresh : ((Ω.removeAbs a₀).removeAbs a₁).FreshAbsId a_new) :
    (((substGStateWith true loanOf tps θ Ω).removeAbs a₀).removeAbs a₁).FreshAbsId a_new := by
  dsimp only [LLBCSharp.State.FreshAbsId, LLBCSharp.State.containsAbsId, LLBCSharp.State.removeAbs, substGStateWith]
  intro ⟨Bc, hBc, hid⟩
  rw [List.mem_filter, List.mem_filter, List.mem_filterMap] at hBc
  obtain ⟨⟨⟨B, hB, hsubB⟩, hne1⟩, hne0⟩ := hBc
  have hBid := substGRegionAbsWith?_absId true loanOf tps θ _ hsubB; rw [hBid] at hne0 hne1 hid
  have hbot : ((Ω.removeAbs a₀).removeAbs a₁).hasAbsId a_new = true :=
    List.any_eq_true.mpr ⟨B, List.mem_filter.mpr ⟨List.mem_filter.mpr ⟨hB, hne1⟩, hne0⟩, beq_iff_eq.mpr hid⟩
  dsimp only [GState.FreshAbsId] at hfresh; rw [hbot] at hfresh; cases hfresh

private theorem substGAbsProj?_isPending_false {tps : List TyParamDecl} {θ : TySubst}
    {p : GAbsProj} {pc : LLBCSharp.AbsProj} (hp : p.isPending = false) (hsub : substGAbsProj? tps θ p = some pc) :
    pc.isPending = false := by
  cases p with
  | projLoans _ τ R | projBorrows _ τ R =>
    simp only [substGAbsProj?] at hsub; split at hsub
    · cases hsub
    · cases hτ : substGTySym θ τ <;> simp [hτ] at hsub <;> cases hsub <;> rfl
  | pendingProjLoans _ _ _ | pendingProjBorrows _ _ _ => cases hp

private theorem substGRegionAbsWith?_true_projs_isPending_false {loanOf : LLBCSharp.SymId → LLBC.Loan}
    {tps : List TyParamDecl} {θ : TySubst} {keptIds : List LLBCSharp.AbsId}
    {A : GRegionAbs} {A_c : LLBCSharp.RegionAbs}
    (hsub : substGRegionAbsWith? true loanOf tps θ keptIds A = some A_c)
    (hnoPend : ∀ p ∈ A.projs, p.isPending = false) : ∀ p ∈ A_c.projs, p.isPending = false := by
  obtain ⟨_, rfl⟩ := substGRegionAbsWith?_erased_false_true loanOf hsub
  intro p hp; rcases List.mem_filterMap.mp hp with ⟨pg, hpg, hsubp⟩
  cases pg with
  | projBorrows _ τ R | projLoans _ τ R =>
    dsimp only [] at hsubp; split at hsubp
    · split at hsubp; cases hsubp; exact substGAbsProj?_isPending_false (hnoPend _ hpg) hsubp
    · exact substGAbsProj?_isPending_false (hnoPend _ hpg) hsubp
  | pendingProjBorrows _ _ _ | pendingProjLoans _ _ _ => cases hnoPend _ hpg

private theorem mergeAbsGen_not_waitsOn {A₀ A₁ A : GRegionAbs} (h : MergeAbsGen A₀ A₁ A) :
    A₁.absId ∉ A₀.waitsOn ∧ A₀.absId ∉ A₁.waitsOn := by
  induction h with
  | union _ _ _ hw _ _ => exact ⟨hw.2, hw.1⟩
  | mutCancel _ _ _ _ _ ih | sharedCancel _ _ _ ih | projCancel _ _ _ _ _ _ _ ih => exact ih

private theorem lookupAbs?_removeAbs {Ω : GState} {a₀ a₁ : LLBCSharp.AbsId} {A₁ : GRegionAbs}
    (hA₁ : Ω.lookupAbs? a₁ = some A₁) (hne : a₀ ≠ a₁) : (Ω.removeAbs a₀).lookupAbs? a₁ = some A₁ := by
  dsimp only [GState.lookupAbs?, GState.removeAbs] at hA₁ ⊢
  generalize Ω.abs = xs at hA₁ ⊢
  induction xs with
  | nil => cases hA₁
  | cons B Bs ih =>
    rw [List.find?_cons] at hA₁; rw [List.filter_cons]
    cases hb1 : B.absId == a₁
    · rw [hb1] at hA₁; cases B.absId != a₀ <;> simp [hb1, ih hA₁]
    · have hb0 : (B.absId != a₀) = true := bne_iff_ne.mpr fun h => hne (h.symm.trans (beq_iff_eq.mp hb1))
      rw [hb1] at hA₁; simp [hb0, hb1, hA₁]

private theorem keptIds_remove2_mem_congr (tps : List TyParamDecl) (θ : TySubst)
    (Ω_l : GState) (id₀ id₁ idA : LLBCSharp.AbsId) :
    let keptIds := (((Ω_l.removeAbs id₀).removeAbs id₁).abs.filter
      (fun B => !B.isErased tps θ)).map GRegionAbs.absId ++ [idA]
    let keptIds_l := (Ω_l.abs.filter (fun B => !B.isErased tps θ)).map GRegionAbs.absId
    ∀ x, x ≠ id₀ → x ≠ id₁ → x ≠ idA → keptIds.contains x = keptIds_l.contains x := by
  intro keptIds keptIds_l x hx0 hx1 hxA; apply Bool.eq_iff_iff.mpr
  simp only [keptIds, keptIds_l, GState.removeAbs, List.contains_iff_mem,
    List.mem_append, List.mem_singleton, List.mem_map, List.mem_filter, bne_iff_ne]
  exact ⟨by rintro (⟨B, ⟨⟨⟨hB, _⟩, _⟩, hBer⟩, rfl⟩ | hEq); exact ⟨B, ⟨hB, hBer⟩, rfl⟩; exact absurd hEq hxA,
         by rintro ⟨B, ⟨hB, hBer⟩, rfl⟩; exact .inl ⟨B, ⟨⟨⟨hB, hx0⟩, hx1⟩, hBer⟩, rfl⟩⟩

private theorem mem_substGStateWith_abs_exists {expandRefMut : Bool} {loanOf : LLBCSharp.SymId → LLBC.Loan}
    {tps : List TyParamDecl} {θ : TySubst} {Ω : GState} {C : LLBCSharp.RegionAbs}
    (hC : C ∈ (substGStateWith expandRefMut loanOf tps θ Ω).abs) :
    ∃ Cg ∈ Ω.abs, ∃ _hsub : substGRegionAbsWith? expandRefMut loanOf tps θ
        ((Ω.abs.filter (fun B => !B.isErased tps θ)).map GRegionAbs.absId) Cg = some C, Cg.absId = C.absId := by
  dsimp only [substGStateWith] at hC; rw [List.mem_filterMap] at hC; rcases hC with ⟨Cg, hCg, hsub⟩
  exact ⟨Cg, hCg, hsub, (substGRegionAbsWith?_absId expandRefMut loanOf tps θ _ hsub).symm⟩

private theorem stateRelGen_mergeNonErasedBase
    (loanOf : LLBCSharp.SymId → LLBC.Loan) {tps : List TyParamDecl} {θ : TySubst}
    {Ω_l : GState} {A₀ A₁ A_in : GRegionAbs} {A₀_c A₁_c A_c : LLBCSharp.RegionAbs}
    (hA₀ : Ω_l.lookupAbs? A₀.absId = some A₀) (hA₁ : Ω_l.lookupAbs? A₁.absId = some A₁)
    (hner₀ : A₀.isErased tps θ = false) (hner₁ : A₁.isErased tps θ = false)
    (huniq₀ : Ω_l.UniqueAbsAt A₀.absId) (huniq₁ : Ω_l.UniqueAbsAt A₁.absId)
    (hfreshAbs : ((Ω_l.removeAbs A₀.absId).removeAbs A₁.absId).FreshAbsId A_in.absId)
    (hfind₀ : (substGStateWith true loanOf tps θ Ω_l).findAbs? A₀.absId = some A₀_c)
    (hfind₁ : (substGStateWith true loanOf tps θ Ω_l).findAbs? A₁.absId = some A₁_c)
    (hsubA : substGRegionAbsWith? true loanOf tps θ
      ((((Ω_l.removeAbs A₀.absId).removeAbs A₁.absId).abs.filter
        (fun B => !B.isErased tps θ)).map GRegionAbs.absId ++ [A_in.absId]) A_in = some A_c) :
    let keptIds_l := (Ω_l.abs.filter (fun B => !B.isErased tps θ)).map GRegionAbs.absId
    let Ω_c := substGStateWith true loanOf tps θ Ω_l
    substGRegionAbsWith? true loanOf tps θ keptIds_l A₀ = some A₀_c ∧
    substGRegionAbsWith? true loanOf tps θ keptIds_l A₁ = some A₁_c ∧
    A₀_c.absId = A₀.absId ∧ A₁_c.absId = A₁.absId ∧ A_c.absId = A_in.absId ∧
    Ω_c.UniqueAbsAt A₀.absId ∧ Ω_c.UniqueAbsAt A₁.absId ∧
    ((Ω_c.removeAbs A₀.absId).removeAbs A₁.absId).FreshAbsId A_in.absId := by
  have hsub₀_l := (substGStateWith_findAbs?_of_not_erased true loanOf tps θ hA₀ hner₀).symm.trans hfind₀
  have hsub₁_l := (substGStateWith_findAbs?_of_not_erased true loanOf tps θ hA₁ hner₁).symm.trans hfind₁
  exact ⟨hsub₀_l, hsub₁_l, substGRegionAbsWith?_absId true loanOf tps θ _ hsub₀_l,
    substGRegionAbsWith?_absId true loanOf tps θ _ hsub₁_l, substGRegionAbsWith?_absId true loanOf tps θ _ hsubA,
    substGStateWith_uniqueAbsAt true loanOf tps θ huniq₀,
    substGStateWith_uniqueAbsAt true loanOf tps θ huniq₁,
    substGStateWith_freshAbsId_rem_expand loanOf tps θ hfreshAbs⟩

private theorem stateRelGen_mergeAbs_substExpand {E : Effect} {R : Type} (loanOf : LLBCSharp.SymId → LLBC.Loan)
    {tps : List TyParamDecl} {fnRegs : List LLBC.RegionVar} {θ : TySubst} (hval : ValidTySubst tps fnRegs θ)
    {Ω_l : GState} {A₀ A₁ A : GRegionAbs} (hA₀ : Ω_l.lookupAbs? A₀.absId = some A₀) (hA₁ : Ω_l.lookupAbs? A₁.absId = some A₁)
    (hne : A₀.absId ≠ A₁.absId) (hmerge_g : MergeAbsGen A₀ A₁ A) (huniq₀ : Ω_l.UniqueAbsAt A₀.absId) (huniq₁ : Ω_l.UniqueAbsAt A₁.absId)
    (hfreshAbs : ((Ω_l.removeAbs A₀.absId).removeAbs A₁.absId).FreshAbsId A.absId) (hwaits₀ : A₀.waitsOn = []) (hwaits₁ : A₁.waitsOn = [])
    (hnoWaiter : ∀ C ∈ Ω_l.abs, C.absId ≠ A₀.absId → C.absId ≠ A₁.absId → A₀.absId ∉ C.waitsOn ∧ A₁.absId ∉ C.waitsOn)
    (hnoPending₀ : ∀ p ∈ A₀.projs, p.isPending = false) (hnoPending₁ : ∀ p ∈ A₁.projs, p.isPending = false)
    (hchild₀ : A₀.edgeOutIds = []) (hchild₁ : A₁.edgeOutIds = [])
    (hnoImpStatic : tps.all (fun tp => tp.implicitRegion != some LLBCSharp.staticRegion) = true)
    (hvalid : MergeConcreteValid true loanOf tps θ Ω_l A₀ A₁ A false false)
    (hord : A₀.isErased tps θ = false → A₁.isErased tps θ = false → A₁.vals = [] ∨ absPermProjsExpandVals loanOf tps θ A₀.projs = [])
    (k_r : ContITree E R) :
    let Ω_c := substGStateWith true loanOf tps θ Ω_l
    let k_l := if A₀.isErased tps θ && A₁.isErased tps θ then k_r else
      let keptIds := (((Ω_l.removeAbs A₀.absId).removeAbs A₁.absId).abs.filter (fun B => !B.isErased tps θ)).map GRegionAbs.absId ++ [A.absId]
      match Ω_c.findAbs? A₀.absId, Ω_c.findAbs? A₁.absId, substGRegionAbsWith? true loanOf tps θ keptIds A with
      | some A₀_c, some A₁_c, some A_c => LLBCSharp.synthesizeMergeAbsITree A₀_c A₁_c A_c k_r | _, _, _ => k_r
    LLBCSharp.StateRelITree Ω_c (substGStateWith true loanOf tps θ (((Ω_l.removeAbs A₀.absId).removeAbs A₁.absId).pushAbs A)) k_r k_l := by
  intro Ω_c k_l
  rcases hvalid with ⟨_, ⟨he₀, he₁⟩ | ⟨hner₀, hner₁, hnoEdgeOut, hnoWaiterChildA, hregDisj, hnoRawPtr, _, hrest⟩⟩
  · rw [show k_l = k_r by simp [k_l, he₀, he₁], substGStateWith_pushAbs_of_erased_expand loanOf tps θ _ (mergeAbsGen_erased_of_both_erased hmerge_g he₀ he₁),
      substGStateWith_removeAbs_of_erased true loanOf tps θ (lookupAbs?_removeAbs hA₁ hne) (gState_uniqueAbsAt_removeAbs Ω_l A₀.absId A₁.absId huniq₁) he₁,
      substGStateWith_removeAbs_of_erased true loanOf tps θ hA₀ huniq₀ he₀]
    exact .refl Ω_c k_r
  · dsimp only [Ω_c] at hrest
    let keptIds := (((Ω_l.removeAbs A₀.absId).removeAbs A₁.absId).abs.filter (fun B => !B.isErased tps θ)).map GRegionAbs.absId ++ [A.absId]
    change match Ω_c.findAbs? A₀.absId, Ω_c.findAbs? A₁.absId, substGRegionAbsWith? true loanOf tps θ keptIds A with | some _, some _, some _ => _ | _, _, _ => False at hrest
    cases hfind₀ : Ω_c.findAbs? A₀.absId with | none => rw [hfind₀] at hrest; cases hrest | some A₀_c =>
    cases hfind₁ : Ω_c.findAbs? A₁.absId with | none => rw [hfind₀, hfind₁] at hrest; cases hrest | some A₁_c =>
    cases hsubA : substGRegionAbsWith? true loanOf tps θ keptIds A with | none => rw [hfind₀, hfind₁, hsubA] at hrest; cases hrest | some A_c =>
    rw [hfind₀, hfind₁, hsubA] at hrest; simp only [Bool.false_eq_true, ↓reduceIte] at hrest
    obtain ⟨hnoDupShr_c, hnoDupMut_c, hnoUncancMut_c, hnoUncancProj_c, hdisjProjBorrows_c, huniqProjCancel_c, hnoCancelBorrow_c, hnoCancelLoan_c, _, _, _⟩ := hrest
    rw [show k_l = LLBCSharp.synthesizeMergeAbsITree A₀_c A₁_c A_c k_r by
      dsimp only [k_l]; simp only [hner₀, hner₁, Bool.and_self, Bool.false_eq_true, ↓reduceIte, hfind₀, hfind₁]
      have hsubA' : substGRegionAbsWith? true loanOf tps θ keptIds A = some A_c := hsubA; dsimp only [keptIds] at hsubA'; rw [hsubA']]
    obtain ⟨hsub₀_l, hsub₁_l, hid₀, hid₁, hidA, huniq₀_c, huniq₁_c, hfresh_c⟩ := stateRelGen_mergeNonErasedBase loanOf hA₀ hA₁ hner₀ hner₁ huniq₀ huniq₁ hfreshAbs hfind₀ hfind₁ hsubA
    let keptIds_l := (Ω_l.abs.filter (fun B => !B.isErased tps θ)).map GRegionAbs.absId
    have hsub₀_k := (substGRegionAbsWith?_keptIds_congr true loanOf tps θ keptIds keptIds_l A₀ (fun _ hw => by rw [hwaits₀] at hw; cases hw) (fun _ he => by rw [hchild₀] at he; cases he)).trans hsub₀_l
    have hsub₁_k := (substGRegionAbsWith?_keptIds_congr true loanOf tps θ keptIds keptIds_l A₁ (fun _ hw => by rw [hwaits₁] at hw; cases hw) (fun _ he => by rw [hchild₁] at he; cases he)).trans hsub₁_l
    have hmerge_c := mergeAbsGen_subst_expand loanOf hval keptIds hmerge_g hsub₀_k hsub₁_k hsubA hregDisj hnoRawPtr (hord hner₀ hner₁) hnoImpStatic
    rw [substGStateWith_mergeAbs_eq true loanOf tps θ hA₀ hA₁ huniq₁ hne hner₀ hner₁ (mergeAbsGen_not_erased_of_not_erased hmerge_g hner₀) hwaits₁ hchild₁ hnoWaiter hnoEdgeOut hnoWaiterChildA hsubA, ← hid₀, ← hid₁]
    obtain ⟨_, hs0⟩ := substGRegionAbsWith?_erased_false_true loanOf hsub₀_l; obtain ⟨_, hs1⟩ := substGRegionAbsWith?_erased_false_true loanOf hsub₁_l
    have hnoWaiter_c : ∀ C ∈ Ω_c.abs, C.absId ≠ _ → C.absId ≠ _ → _ ∉ C.waitsOn ∧ _ ∉ C.waitsOn := fun C hC hne0 hne1 => by
      obtain ⟨Cg, hCg, hsubC, hCid⟩ := mem_substGStateWith_abs_exists hC; obtain ⟨_, hsC⟩ := substGRegionAbsWith?_erased_false_true loanOf hsubC
      have hw := hnoWaiter Cg hCg (hid₀ ▸ hCid ▸ hne0) (hid₁ ▸ hCid ▸ hne1); rw [hsC]
      exact ⟨fun hm => hw.1 (hid₀ ▸ (List.mem_filter.mp hm).1), fun hm => hw.2 (hid₁ ▸ (List.mem_filter.mp hm).1)⟩
    exact .mergeAbs (hid₀ ▸ hfind₀) (hid₁ ▸ hfind₁) (hid₀ ▸ hid₁ ▸ hne) (.mk hmerge_c) (hid₀ ▸ huniq₀_c) (hid₁ ▸ huniq₁_c) (hid₀ ▸ hid₁ ▸ hidA ▸ hfresh_c)
      (fun ℓ h1 h2 => by simpa [Ω_c, hid₀, hid₁] using hnoDupShr_c ℓ h1 h2) (fun ℓ h0 h2 => let hdm := hnoDupMut_c ℓ h0 h2; ⟨by simpa [Ω_c, hid₀, hid₁] using hdm.1, hdm.2⟩)
      hnoUncancMut_c hnoUncancProj_c hdisjProjBorrows_c huniqProjCancel_c hnoWaiter_c hnoCancelBorrow_c hnoCancelLoan_c
      (by rw [hs0]; simp [hwaits₀]) (by rw [hs1]; simp [hwaits₁]) (substGRegionAbsWith?_true_projs_isPending_false hsub₀_l hnoPending₀)
      (substGRegionAbsWith?_true_projs_isPending_false hsub₁_l hnoPending₁) (by rw [hs0]; simp [LLBCSharp.RegionAbs.childOutTys, hchild₀]) (by rw [hs1]; simp [LLBCSharp.RegionAbs.childOutTys, hchild₁])

private theorem stateRelGen_mergeAbsWaits_substExpand {E : Effect} {R : Type} (loanOf : LLBCSharp.SymId → LLBC.Loan)
    {tps : List TyParamDecl} {fnRegs : List LLBC.RegionVar} {θ : TySubst} (hval : ValidTySubst tps fnRegs θ)
    {Ω_l : GState} {A₀ A₁ A : GRegionAbs} (hA₀ : Ω_l.lookupAbs? A₀.absId = some A₀) (hA₁ : Ω_l.lookupAbs? A₁.absId = some A₁)
    (hne : A₀.absId ≠ A₁.absId) (hmerge_g : MergeAbsGen A₀ A₁ A) (huniq₀ : Ω_l.UniqueAbsAt A₀.absId) (huniq₁ : Ω_l.UniqueAbsAt A₁.absId)
    (hfreshAbs : ((Ω_l.removeAbs A₀.absId).removeAbs A₁.absId).FreshAbsId A.absId)
    (hnoBoth : ∀ C ∈ Ω_l.abs, C.absId ≠ A₀.absId → C.absId ≠ A₁.absId → ¬ (A₀.absId ∈ C.waitsOn ∧ A₁.absId ∈ C.waitsOn))
    (hdisjWaits : ∀ w, w ∈ A₀.waitsOn → w ∉ A₁.waitsOn)
    (hselfNoWaits : A₀.isErased tps θ = false → A₁.isErased tps θ = false →
      A₀.absId ∉ A₀.waitsOn ∧ A₁.absId ∉ A₁.waitsOn ∧ A₀.absId ∉ A₀.edgeOutIds ∧ A₁.absId ∉ A₀.edgeOutIds ∧ A₀.absId ∉ A₁.edgeOutIds ∧ A₁.absId ∉ A₁.edgeOutIds)
    (hnoImpStatic : tps.all (fun tp => tp.implicitRegion != some LLBCSharp.staticRegion) = true)
    (hvalid : MergeConcreteValid true loanOf tps θ Ω_l A₀ A₁ A true false)
    (hord : A₀.isErased tps θ = false → A₁.isErased tps θ = false → A₁.vals = [] ∨ absPermProjsExpandVals loanOf tps θ A₀.projs = [])
    (k_r : ContITree E R) :
    let Ω_c := substGStateWith true loanOf tps θ Ω_l
    let k_l := if A₀.isErased tps θ && A₁.isErased tps θ then k_r else
      let keptIds := (((Ω_l.removeAbs A₀.absId).removeAbs A₁.absId).abs.filter (fun B => !B.isErased tps θ)).map GRegionAbs.absId ++ [A.absId]
      match Ω_c.findAbs? A₀.absId, Ω_c.findAbs? A₁.absId, substGRegionAbsWith? true loanOf tps θ keptIds A with
      | some A₀_c, some A₁_c, some A_c => LLBCSharp.synthesizeMergeAbsWaitsITree Ω_c A₀_c A₁_c A_c k_r | _, _, _ => k_r
    LLBCSharp.StateRelITree Ω_c (substGStateWith true loanOf tps θ
        (((((Ω_l.removeAbs A₀.absId).removeAbs A₁.absId).rewriteWaitsOnAll A.absId A₀.absId).rewriteWaitsOnAll A.absId A₁.absId).pushAbs A)) k_r k_l := by
  intro Ω_c k_l
  rcases hvalid with ⟨hndW_imp, ⟨he₀, he₁⟩ | ⟨hner₀, hner₁, hnoEdgeOut, hnoWaiterChildA, hregDisj, hnoRawPtr, _, hrest⟩⟩
  · rw [show k_l = k_r by simp [k_l, he₀, he₁], substGStateWith_mergeAbsWaits_erased_eq true loanOf tps θ hA₀ hA₁ huniq₀ huniq₁ hfreshAbs (hndW_imp (.inl rfl)) he₀ he₁ (mergeAbsGen_erased_of_both_erased hmerge_g he₀ he₁)]
    exact .refl Ω_c k_r
  · have hndW := hndW_imp (.inl rfl); dsimp only [Ω_c] at hrest
    let keptIds := (((Ω_l.removeAbs A₀.absId).removeAbs A₁.absId).abs.filter (fun B => !B.isErased tps θ)).map GRegionAbs.absId ++ [A.absId]
    change match Ω_c.findAbs? A₀.absId, Ω_c.findAbs? A₁.absId, substGRegionAbsWith? true loanOf tps θ keptIds A with | some _, some _, some _ => _ | _, _, _ => False at hrest
    cases hfind₀ : Ω_c.findAbs? A₀.absId with | none => rw [hfind₀] at hrest; cases hrest | some A₀_c =>
    cases hfind₁ : Ω_c.findAbs? A₁.absId with | none => rw [hfind₀, hfind₁] at hrest; cases hrest | some A₁_c =>
    cases hsubA : substGRegionAbsWith? true loanOf tps θ keptIds A with | none => rw [hfind₀, hfind₁, hsubA] at hrest; cases hrest | some A_c =>
    rw [hfind₀, hfind₁, hsubA] at hrest; simp only [Bool.false_eq_true, ↓reduceIte] at hrest
    obtain ⟨hnoDupShr_c, hnoDupMut_c, hnoUncancMut_c, hnoUncancProj_c, hdisjProjBorrows_c, huniqProjCancel_c, hnoCancelBorrow_c, hnoCancelLoan_c, hwaits_c, _, _⟩ := hrest
    obtain ⟨hdisjPendLoans_c, hdisjPendBorrows_c, hnoReach₀₁_c, hnoReach₁₀_c⟩ := hwaits_c trivial
    rw [show k_l = LLBCSharp.synthesizeMergeAbsWaitsITree Ω_c A₀_c A₁_c A_c k_r by
      dsimp only [k_l]; simp only [hner₀, hner₁, Bool.and_self, Bool.false_eq_true, ↓reduceIte, hfind₀, hfind₁]
      have hsubA' : substGRegionAbsWith? true loanOf tps θ keptIds A = some A_c := hsubA; dsimp only [keptIds] at hsubA'; rw [hsubA']]
    obtain ⟨hsub₀_l, hsub₁_l, hid₀, hid₁, hidA, huniq₀_c, huniq₁_c, hfresh_c⟩ := stateRelGen_mergeNonErasedBase loanOf hA₀ hA₁ hner₀ hner₁ huniq₀ huniq₁ hfreshAbs hfind₀ hfind₁ hsubA
    obtain ⟨hw00, hw11, he00, he10, he01, he11⟩ := hselfNoWaits hner₀ hner₁; have hnotW₀₁ := mergeAbsGen_not_waitsOn hmerge_g
    have hmemA₀ := List.mem_of_find?_eq_some hA₀; have hmemA₁ := List.mem_of_find?_eq_some hA₁
    let keptIds_l := (Ω_l.abs.filter (fun B => !B.isErased tps θ)).map GRegionAbs.absId
    have hmem_kept := keptIds_remove2_mem_congr tps θ Ω_l A₀.absId A₁.absId A.absId
    have hsub₀_k := (substGRegionAbsWith?_keptIds_congr true loanOf tps θ keptIds keptIds_l A₀
      (fun w hw => hmem_kept w (fun h => hw00 (h ▸ hw)) (fun h => hnotW₀₁.1 (h ▸ hw)) (fun h => (hnoWaiterChildA A₀ hmemA₀).1 (h ▸ hw)))
      (fun e he => hmem_kept e (fun h => he00 (h ▸ he)) (fun h => he10 (h ▸ he)) (fun h => (hnoWaiterChildA A₀ hmemA₀).2 (h ▸ he)))).trans hsub₀_l
    have hsub₁_k := (substGRegionAbsWith?_keptIds_congr true loanOf tps θ keptIds keptIds_l A₁
      (fun w hw => hmem_kept w (fun h => hnotW₀₁.2 (h ▸ hw)) (fun h => hw11 (h ▸ hw)) (fun h => (hnoWaiterChildA A₁ hmemA₁).1 (h ▸ hw)))
      (fun e he => hmem_kept e (fun h => he01 (h ▸ he)) (fun h => he11 (h ▸ he)) (fun h => (hnoWaiterChildA A₁ hmemA₁).2 (h ▸ he)))).trans hsub₁_l
    have hmerge_c := mergeAbsGen_subst_expand loanOf hval keptIds hmerge_g hsub₀_k hsub₁_k hsubA hregDisj hnoRawPtr (hord hner₀ hner₁) hnoImpStatic
    rw [substGStateWith_mergeAbsWaits_eq true loanOf tps θ hA₀ hA₁ hne rfl hner₀ hner₁ (mergeAbsGen_not_erased_of_not_erased hmerge_g hner₀) hndW hnoBoth hnoEdgeOut hnoWaiterChildA hsubA, ← hid₀, ← hid₁, ← hidA]
    have hnoBoth_c : ∀ C ∈ Ω_c.abs, C.absId ≠ A₀_c.absId → C.absId ≠ A₁_c.absId → ¬ (A₀_c.absId ∈ C.waitsOn ∧ A₁_c.absId ∈ C.waitsOn) := fun C hC hne0 hne1 ⟨hm0, hm1⟩ => by
      obtain ⟨Cg, hCg, hsubC, hCid⟩ := mem_substGStateWith_abs_exists hC; obtain ⟨_, hsC⟩ := substGRegionAbsWith?_erased_false_true loanOf hsubC; rw [hsC] at hm0 hm1
      exact hnoBoth Cg hCg (hid₀ ▸ hCid ▸ hne0) (hid₁ ▸ hCid ▸ hne1) ⟨hid₀ ▸ (List.mem_filter.mp hm0).1, hid₁ ▸ (List.mem_filter.mp hm1).1⟩
    have hdisjWaits_c : ∀ w, w ∈ A₀_c.waitsOn → w ∉ A₁_c.waitsOn := fun w hw0 hw1 => by
      obtain ⟨_, hs0⟩ := substGRegionAbsWith?_erased_false_true loanOf hsub₀_l; obtain ⟨_, hs1⟩ := substGRegionAbsWith?_erased_false_true loanOf hsub₁_l
      rw [hs0] at hw0; rw [hs1] at hw1; exact hdisjWaits w (List.mem_filter.mp hw0).1 (List.mem_filter.mp hw1).1
    exact .mergeAbsWaits (hid₀ ▸ hfind₀) (hid₁ ▸ hfind₁) (hid₀ ▸ hid₁ ▸ hne) hmerge_c (hid₀ ▸ huniq₀_c) (hid₁ ▸ huniq₁_c) (hid₀ ▸ hid₁ ▸ hidA ▸ hfresh_c)
      (fun ℓ h1 h2 => by simpa [Ω_c, hid₀, hid₁] using hnoDupShr_c ℓ h1 h2) (fun ℓ h0 h2 => let hdm := hnoDupMut_c ℓ h0 h2; ⟨by simpa [Ω_c, hid₀, hid₁] using hdm.1, hdm.2⟩)
      hnoUncancMut_c hnoUncancProj_c hdisjProjBorrows_c huniqProjCancel_c hnoBoth_c hdisjWaits_c hdisjPendLoans_c hdisjPendBorrows_c
      ⟨by simpa [Ω_c, hid₀, hid₁] using hnoReach₀₁_c, by simpa [Ω_c, hid₀, hid₁] using hnoReach₁₀_c⟩ hnoCancelBorrow_c hnoCancelLoan_c

private theorem stateRelGen_mergeParentChildWaits_substExpand {E : Effect} {R : Type} (loanOf : LLBCSharp.SymId → LLBC.Loan)
    {tps : List TyParamDecl} {fnRegs : List LLBC.RegionVar} {θ : TySubst} (hval : ValidTySubst tps fnRegs θ)
    {Ω_l : GState} {A₀ A₁ A' : GRegionAbs} (hA₀ : Ω_l.lookupAbs? A₀.absId = some A₀) (hA₁ : Ω_l.lookupAbs? A₁.absId = some A₁)
    (hne : A₀.absId ≠ A₁.absId) (hchild : A₁.absId ∈ A₀.waitsOn) (huniqW : A₀.waitsOn.Nodup)
    (hnoPending₀ : ∀ p ∈ A₀.projs, p.isPending = false) (hnoPending₁ : ∀ p ∈ A₁.projs, p.isPending = false)
    (hmerge_g : MergeAbsGen { A₀ with waitsOn := A₀.waitsOn.erase A₁.absId } A₁ A')
    (huniq₀ : Ω_l.UniqueAbsAt A₀.absId) (huniq₁ : Ω_l.UniqueAbsAt A₁.absId) (hfreshAbs : ((Ω_l.removeAbs A₀.absId).removeAbs A₁.absId).FreshAbsId A'.absId)
    (hnoOtherWaiter : ∀ C ∈ Ω_l.abs, C.absId ≠ A₀.absId → C.absId ≠ A₁.absId → A₁.absId ∉ C.waitsOn)
    (hdisjWaits : ∀ w, w ∈ A₀.waitsOn → w ≠ A₁.absId → w ∉ A₁.waitsOn)
    (hselfNoWaits : A₀.isErased tps θ = false → A₁.isErased tps θ = false →
      A₀.absId ∉ A₀.waitsOn ∧ A₀.absId ∉ A₁.waitsOn ∧ A₁.absId ∉ A₁.waitsOn ∧ A₀.absId ∉ A₁.edgeOutIds ∧ A₁.absId ∉ A₁.edgeOutIds)
    (hnoImpStatic : tps.all (fun tp => tp.implicitRegion != some LLBCSharp.staticRegion) = true)
    (hvalid : MergeConcreteValid true loanOf tps θ Ω_l A₀ A₁ A' false true)
    (hord : A₀.isErased tps θ = false → A₁.isErased tps θ = false → A₁.vals = [] ∨ absPermProjsExpandVals loanOf tps θ A₀.projs = [])
    (k_r : ContITree E R) :
    let Ω_c := substGStateWith true loanOf tps θ Ω_l
    let k_l := if A₀.isErased tps θ && A₁.isErased tps θ then k_r else
      let keptIds := (((Ω_l.removeAbs A₀.absId).removeAbs A₁.absId).abs.filter (fun B => !B.isErased tps θ)).map GRegionAbs.absId ++ [A'.absId]
      match Ω_c.findAbs? A₀.absId, Ω_c.findAbs? A₁.absId, substGRegionAbsWith? true loanOf tps θ keptIds A' with
      | some A₀_c, some A₁_c, some A_c => LLBCSharp.synthesizeMergeParentChildITree Ω_c A₀_c A₁_c { A_c with edgeOutTys := A₀_c.edgeOutTys } k_r | _, _, _ => k_r
    LLBCSharp.StateRelITree Ω_c (substGStateWith true loanOf tps θ
        (((((Ω_l.removeAbs A₀.absId).removeAbs A₁.absId).rewriteWaitsOnAll A'.absId A₀.absId).rewriteWaitsOnAll A'.absId A₁.absId).pushAbs { A' with edgeOutIds := A₀.edgeOutIds })) k_r k_l := by
  intro Ω_c k_l
  rcases hvalid with ⟨hndW_imp, ⟨he₀, he₁⟩ | ⟨hner₀, hner₁, hnoEdgeOut, hnoWaiterChildA, hregDisj, hnoRawPtr, hpcEdge, hrest⟩⟩
  · have heA' := mergeAbsGen_erased_of_both_erased hmerge_g (show ({ A₀ with waitsOn := A₀.waitsOn.erase A₁.absId } : GRegionAbs).isErased tps θ = true from he₀) he₁
    rw [show k_l = k_r by simp [k_l, he₀, he₁], substGStateWith_mergeAbsWaits_erased_eq true loanOf tps θ (A_push := { A' with edgeOutIds := A₀.edgeOutIds }) hA₀ hA₁ huniq₀ huniq₁ hfreshAbs (hndW_imp (.inr rfl)) he₀ he₁ heA']
    exact .refl Ω_c k_r
  · have hndW := hndW_imp (.inr rfl); obtain ⟨he00, he10, heA0⟩ := hpcEdge rfl; dsimp only [Ω_c] at hrest
    let keptIds := (((Ω_l.removeAbs A₀.absId).removeAbs A₁.absId).abs.filter (fun B => !B.isErased tps θ)).map GRegionAbs.absId ++ [A'.absId]
    change match Ω_c.findAbs? A₀.absId, Ω_c.findAbs? A₁.absId, substGRegionAbsWith? true loanOf tps θ keptIds A' with | some _, some _, some _ => _ | _, _, _ => False at hrest
    cases hfind₀ : Ω_c.findAbs? A₀.absId with | none => rw [hfind₀] at hrest; cases hrest | some A₀_c =>
    cases hfind₁ : Ω_c.findAbs? A₁.absId with | none => rw [hfind₀, hfind₁] at hrest; cases hrest | some A₁_c =>
    cases hsubA : substGRegionAbsWith? true loanOf tps θ keptIds A' with | none => rw [hfind₀, hfind₁, hsubA] at hrest; cases hrest | some A_c =>
    rw [hfind₀, hfind₁, hsubA] at hrest; simp only [Bool.false_eq_true, ↓reduceIte] at hrest
    obtain ⟨hnoDupShr_c, hnoDupMut_c, hnoUncancMut_c, hnoUncancProj_c, hdisjProjBorrows_c, huniqProjCancel_c, hnoCancelBorrow_c, hnoCancelLoan_c, _, hpcReach, _⟩ := hrest
    have hnoReach₁₀_c := hpcReach trivial
    rw [show k_l = LLBCSharp.synthesizeMergeParentChildITree Ω_c A₀_c A₁_c { A_c with edgeOutTys := A₀_c.edgeOutTys } k_r by
      dsimp only [k_l]; simp only [hner₀, hner₁, Bool.and_self, Bool.false_eq_true, ↓reduceIte, hfind₀, hfind₁]
      have hsubA' : substGRegionAbsWith? true loanOf tps θ keptIds A' = some A_c := hsubA; dsimp only [keptIds] at hsubA'; rw [hsubA']]
    obtain ⟨hsub₀_l, hsub₁_l, hid₀, hid₁, hidA, huniq₀_c, huniq₁_c, hfresh_c⟩ := stateRelGen_mergeNonErasedBase loanOf hA₀ hA₁ hner₀ hner₁ huniq₀ huniq₁ hfreshAbs hfind₀ hfind₁ hsubA
    obtain ⟨hw00, hw01, hw11, he01, he11⟩ := hselfNoWaits hner₀ hner₁; have hmemA₀ := List.mem_of_find?_eq_some hA₀; have hmemA₁ := List.mem_of_find?_eq_some hA₁
    let keptIds_l := (Ω_l.abs.filter (fun B => !B.isErased tps θ)).map GRegionAbs.absId
    have hmem_kept := keptIds_remove2_mem_congr tps θ Ω_l A₀.absId A₁.absId A'.absId
    obtain ⟨_, hs0⟩ := substGRegionAbsWith?_erased_false_true loanOf hsub₀_l; obtain ⟨_, hs1⟩ := substGRegionAbsWith?_erased_false_true loanOf hsub₁_l; obtain ⟨_, hsA⟩ := substGRegionAbsWith?_erased_false_true loanOf hsubA
    let A₀_er : GRegionAbs := { A₀ with waitsOn := A₀.waitsOn.erase A₁.absId }; let A₀_c_er : LLBCSharp.RegionAbs := { A₀_c with waitsOn := A₀_c.waitsOn.erase A₁_c.absId }
    have hsub₀_er_k : substGRegionAbsWith? true loanOf tps θ keptIds A₀_er = some A₀_c_er := by
      rw [substGRegionAbsWith?_keptIds_congr true loanOf tps θ keptIds keptIds_l A₀_er
        (fun w hw => hmem_kept w (fun h => hw00 (h ▸ List.mem_of_mem_erase hw)) (fun h => mem_erase_of_nodup_false huniqW (h ▸ hw)) (fun h => (hnoWaiterChildA A₀ hmemA₀).1 (h ▸ List.mem_of_mem_erase hw)))
        (fun e he => hmem_kept e (fun h => he00 (h ▸ he)) (fun h => he10 (h ▸ he)) (fun h => heA0 (h ▸ he)))]
      unfold substGRegionAbsWith?; rw [show A₀_er.isErased tps θ = A₀.isErased tps θ from rfl, hner₀]; simp only [Bool.false_eq_true, ↓reduceIte, Option.some.injEq]
      dsimp only [A₀_er, A₀_c_er]; rw [hs0]; congr 1; rw [hid₁]
      exact (list_erase_filter_comm keptIds_l.contains A₁.absId (List.contains_iff_mem.mpr (List.mem_map.mpr ⟨A₁, List.mem_filter.mpr ⟨hmemA₁, by simp [hner₁]⟩, rfl⟩)) A₀.waitsOn).symm
    have hsub₁_k := (substGRegionAbsWith?_keptIds_congr true loanOf tps θ keptIds keptIds_l A₁
      (fun w hw => hmem_kept w (fun h => hw01 (h ▸ hw)) (fun h => hw11 (h ▸ hw)) (fun h => (hnoWaiterChildA A₁ hmemA₁).1 (h ▸ hw)))
      (fun e he => hmem_kept e (fun h => he01 (h ▸ he)) (fun h => he11 (h ▸ he)) (fun h => (hnoWaiterChildA A₁ hmemA₁).2 (h ▸ he)))).trans hsub₁_l
    have hmerge_c := mergeAbsGen_subst_expand loanOf hval keptIds hmerge_g hsub₀_er_k hsub₁_k hsubA hregDisj hnoRawPtr (hord hner₀ hner₁) hnoImpStatic
    have hnerA' := mergeAbsGen_not_erased_of_not_erased hmerge_g (show A₀_er.isErased tps θ = false from hner₀)
    have hsubPush : substGRegionAbsWith? true loanOf tps θ keptIds { A' with edgeOutIds := A₀.edgeOutIds } = some { A_c with edgeOutTys := A₀_c.edgeOutTys } := by
      unfold substGRegionAbsWith?; rw [show ({ A' with edgeOutIds := A₀.edgeOutIds } : GRegionAbs).isErased tps θ = A'.isErased tps θ from rfl, hnerA']
      simp only [Bool.false_eq_true, ↓reduceIte, Option.some.injEq]; rw [hsA, hs0]; congr 1; congr 1
      exact list_filter_congr A₀.edgeOutIds keptIds.contains keptIds_l.contains (fun e he => hmem_kept e (fun h => he00 (h ▸ he)) (fun h => he10 (h ▸ he)) (fun h => heA0 (h ▸ he)))
    rw [substGStateWith_mergeAbsWaits_eq true loanOf tps θ (A_out := A') (A_push := { A' with edgeOutIds := A₀.edgeOutIds })
      hA₀ hA₁ hne rfl hner₀ hner₁ hnerA' hndW (fun C hC h0 h1 ⟨_, hm1⟩ => hnoOtherWaiter C hC h0 h1 hm1) hnoEdgeOut hnoWaiterChildA hsubPush, ← hid₀, ← hid₁, ← hidA]
    have hchild_c : A₁_c.absId ∈ A₀_c.waitsOn := by rw [hs0, hid₁]; exact List.mem_filter.mpr ⟨hchild, List.contains_iff_mem.mpr (List.mem_map.mpr ⟨A₁, List.mem_filter.mpr ⟨hmemA₁, by simp [hner₁]⟩, rfl⟩)⟩
    have hnoOtherWaiter_c : ∀ C ∈ Ω_c.abs, C.absId ≠ A₀_c.absId → C.absId ≠ A₁_c.absId → A₁_c.absId ∉ C.waitsOn := fun C hC hne0 hne1 hm => by
      obtain ⟨Cg, hCg, hsubC, hCid⟩ := mem_substGStateWith_abs_exists hC; obtain ⟨_, hsC⟩ := substGRegionAbsWith?_erased_false_true loanOf hsubC; rw [hsC] at hm
      exact hnoOtherWaiter Cg hCg (hid₀ ▸ hCid ▸ hne0) (hid₁ ▸ hCid ▸ hne1) (hid₁ ▸ (List.mem_filter.mp hm).1)
    have hdisjWaits_c : ∀ w, w ∈ A₀_c.waitsOn → w ≠ A₁_c.absId → w ∉ A₁_c.waitsOn := fun w hw0 hne1 hw1 => by
      rw [hs0] at hw0; rw [hs1] at hw1; exact hdisjWaits w (List.mem_filter.mp hw0).1 (hid₁ ▸ hne1) (List.mem_filter.mp hw1).1
    exact .mergeParentChildWaits (hid₀ ▸ hfind₀) (hid₁ ▸ hfind₁) (hid₀ ▸ hid₁ ▸ hne) hchild_c (by rw [hs0]; exact huniqW.filter _)
      (substGRegionAbsWith?_true_projs_isPending_false hsub₀_l hnoPending₀) (substGRegionAbsWith?_true_projs_isPending_false hsub₁_l hnoPending₁)
      (by simpa [A₀_c_er, hid₁] using hmerge_c) (hid₀ ▸ huniq₀_c) (hid₁ ▸ huniq₁_c) (hid₀ ▸ hid₁ ▸ hidA ▸ hfresh_c)
      (fun ℓ h1 h2 => by simpa [Ω_c, hid₀, hid₁] using hnoDupShr_c ℓ h1 h2) (fun ℓ h0 h2 => let hdm := hnoDupMut_c ℓ h0 h2; ⟨by simpa [Ω_c, hid₀, hid₁] using hdm.1, hdm.2⟩)
      hnoUncancMut_c hnoUncancProj_c hdisjProjBorrows_c huniqProjCancel_c hnoOtherWaiter_c hdisjWaits_c (by simpa [Ω_c, hid₀, hid₁] using hnoReach₁₀_c) hnoCancelBorrow_c hnoCancelLoan_c

/-- Full `StateRelGen` lowering under `expandRefMut = true` (including `.mergeAbs*`). -/
theorem stateRelGen_substExpandCall {E : Effect} {R : Type}
    (loanOf : LLBCSharp.SymId → LLBC.Loan)
    {tps : List TyParamDecl} {fnRegs : List LLBC.RegionVar} {θ : TySubst}
    (hval : ValidTySubst tps fnRegs θ)
    (himp : ∀ tp ∈ tps, tp.noBorrows = false → ∃ r_tp, tp.implicitRegion = some r_tp)
    (himp_fn : ∀ tp ∈ tps, ∀ r_tp, tp.implicitRegion = some r_tp → r_tp ∉ fnRegs)
    (himp_uniq : ∀ tp ∈ tps, ∀ tp' ∈ tps, tp'.id ≠ tp.id →
      tp.implicitRegion.isSome → tp'.implicitRegion ≠ tp.implicitRegion) :
    ∀ {Ω_l Ω_r : GState} (d : StateRelGen tps Ω_l Ω_r),
      ErasedAbsEmptyVals tps θ Ω_l →
      d.validForConcrete true loanOf tps fnRegs θ →
      d.mergeExpandOk loanOf tps θ →
      ∀ (k_r : ContITree E R),
        LLBCSharp.StateRelITree
          (substGStateWith true loanOf tps θ Ω_l)
          (substGStateWith true loanOf tps θ Ω_r)
          k_r (synthStateRelGenITree true loanOf tps θ d k_r)
  | _, _, .trans h₀₁ h₁₂, her, hvalid, hme, k_r =>
    .trans
      (stateRelGen_substExpandCall loanOf hval himp himp_fn himp_uniq h₀₁ her hvalid.1 hme.1
        (synthStateRelGenITree true loanOf tps θ h₁₂ k_r))
      (stateRelGen_substExpandCall loanOf hval himp himp_fn himp_uniq h₁₂
        (stateRelGen_erasedAbsEmptyVals h₀₁ her) hvalid.2 hme.2 k_r)
  | _, _, .mergeAbs (hA₀ := hA₀) (hA₁ := hA₁) (hne := hne) (hmerge := hmerge)
      (huniq₀ := huniq₀) (huniq₁ := huniq₁) (hfreshAbs := hfreshAbs) (hwaits₀ := hwaits₀)
      (hwaits₁ := hwaits₁) (hnoWaiter := hnoWaiter) (hnoPending₀ := hnoPending₀)
      (hnoPending₁ := hnoPending₁) (hchild₀ := hchild₀) (hchild₁ := hchild₁)
      (hnoImpStatic := hnoImpStatic) ..,
      _, hvalid, hme, k_r =>
    stateRelGen_mergeAbs_substExpand loanOf hval hA₀ hA₁ hne hmerge huniq₀ huniq₁ hfreshAbs
      hwaits₀ hwaits₁ hnoWaiter hnoPending₀ hnoPending₁ hchild₀ hchild₁ hnoImpStatic hvalid hme k_r
  | _, _, .mergeAbsWaits (hA₀ := hA₀) (hA₁ := hA₁) (hne := hne) (hmerge := hmerge)
      (huniq₀ := huniq₀) (huniq₁ := huniq₁) (hfreshAbs := hfreshAbs) (hnoBoth := hnoBoth)
      (hdisjWaits := hdisjWaits) (hnoImpStatic := hnoImpStatic) .., _, hvalid, hme, k_r =>
    stateRelGen_mergeAbsWaits_substExpand loanOf hval hA₀ hA₁ hne hmerge huniq₀ huniq₁ hfreshAbs
      hnoBoth hdisjWaits (fun h0 h1 => hvalid.2 h0 h1) hnoImpStatic hvalid.1 hme k_r
  | _, _, .mergeParentChildWaits (hA₀ := hA₀) (hA₁ := hA₁) (hne := hne) (hchild := hchild)
      (huniqW := huniqW) (hnoPending₀ := hnoPending₀) (hnoPending₁ := hnoPending₁) (hmerge := hmerge)
      (huniq₀ := huniq₀) (huniq₁ := huniq₁) (hfreshAbs := hfreshAbs)
      (hnoOtherWaiter := hnoOtherWaiter) (hdisjWaits := hdisjWaits)
      (hnoImpStatic := hnoImpStatic) .., _, hvalid, hme, k_r =>
    stateRelGen_mergeParentChildWaits_substExpand loanOf hval hA₀ hA₁ hne hchild huniqW
      hnoPending₀ hnoPending₁ hmerge huniq₀ huniq₁ hfreshAbs hnoOtherWaiter hdisjWaits
      (fun h0 h1 => hvalid.2 h0 h1) hnoImpStatic hvalid.1 hme k_r
  | _, _, .refl _, her, hvalid, _, k_r
  | _, _, .toSymbolic .., her, hvalid, _, k_r
  | _, _, .moveValue .., her, hvalid, _, k_r
  | _, _, .toAbs .., her, hvalid, _, k_r
  | _, _, .toAbsSymB .., her, hvalid, _, k_r
  | _, _, .substSymBAt .., her, hvalid, _, k_r
  | _, _, .substLoan .., her, hvalid, _, k_r
  | _, _, .reborrowMutBorrow .., her, hvalid, _, k_r
  | _, _, .absPerm .., her, hvalid, _, k_r
  | _, _, .absPermProjs .., her, hvalid, _, k_r
  | _, _, .absClearValue .., her, hvalid, _, k_r
  | _, _, .absTaintNoPureShr .., her, hvalid, _, k_r
  | _, _, .dropStaticMut .., her, hvalid, _, k_r
  | _, _, .dropStaticLoanMut .., her, hvalid, _, k_r
  | _, _, .dropStaticShr .., her, hvalid, _, k_r
  | _, _, .dropStaticLoanShr .., her, hvalid, _, k_r
  | _, _, .clearStaticAbs .., her, hvalid, _, k_r
  | _, _, .introEmptyAbs .., her, hvalid, _, k_r =>
    stateRelGen_substWith_noMerge loanOf hval himp himp_fn himp_uniq _ her (by trivial) hvalid k_r

end MergeAbsAndStateRelExpand

/-! ## Section 2: Flat `FunDecl` / `InstSig` / `InstSigPanic` Child-Slot Helpers -/

section ExpandCallPanicHelpers

theorem funDecl_nestedInnerRegions_eq_expand (fd : LLBCSharp.FunDecl) :
    fd.nestedInnerRegions = LLBCSharp.nestedInnerRegionsOf fd.regions (fd.params.map Prod.snd) fd.retTy := by
  have hfp : ∀ ρ, ((fd.params.map Prod.snd).map (fun τ => (("", τ) : LLBC.Var × LLBCSharp.Ty))).flatMap (fun (_, τ) => τ.collectNestedOuterRegions ρ) =
      fd.params.flatMap (fun (_, τ) => τ.collectNestedOuterRegions ρ) := fun ρ => by
    induction fd.params with | nil => rfl | cons _ _ ih => dsimp only [List.map_cons, List.flatMap_cons]; exact congrArg (_ ++ ·) ih
  dsimp only [LLBCSharp.FunDecl.nestedInnerRegions, LLBCSharp.nestedInnerRegionsOf]
  exact List.filter_congr fun ρ _ => by simp only [LLBCSharp.isNestedInnerRegion, LLBCSharp.outerRegionsOfInner, hfp]

theorem funDecl_callExpectedChildTys_of_nestedInner_nil_expand (fd : LLBCSharp.FunDecl)
    (hni : LLBCSharp.nestedInnerRegionsOf fd.regions (fd.params.map Prod.snd) fd.retTy = []) :
    fd.callExpectedChildTys = List.replicate fd.regions.length [] := by
  dsimp only [LLBCSharp.FunDecl.callExpectedChildTys]; rw [funDecl_nestedInnerRegions_eq_expand, hni]
  have hflat : ∀ rs : List LLBC.RegionVar, (rs.flatMap fun ρ => if ([] : List LLBC.RegionVar).contains ρ then [fd.remSlotTysFor ρ, []] else [fd.outerChildDataTysAt ρ]) =
      rs.map fd.outerChildDataTysAt := fun rs => by
    induction rs with | nil => rfl | cons _ _ ih =>
      dsimp only [List.flatMap_cons, List.contains_nil, Bool.false_eq_true, ↓reduceIte, List.singleton_append, List.map_cons]; exact congrArg (_ :: ·) ih
  rw [hflat]; have hzero : ∀ ρ, fd.outerChildDataTysAt ρ = [] := fun ρ => by simp [LLBCSharp.FunDecl.outerChildDataTysAt, hni]
  induction fd.regions with | nil => rfl | cons r _ ih => simp [hzero r, ih, List.replicate]

theorem instSig_newAbs_length_of_nested_nil {Ω : LLBCSharp.State} {regions : List LLBC.RegionVar} {paramTys : List LLBCSharp.Ty}
    {argVals : List LLBCSharp.Val} {retTy : LLBCSharp.Ty} {newAbs : List LLBCSharp.RegionAbs} {retVal : LLBCSharp.Val}
    (hinst : LLBCSharp.InstSig Ω regions paramTys argVals retTy newAbs retVal) (hni : LLBCSharp.nestedInnerRegionsOf regions paramTys retTy = []) :
    (newAbs.filter (!·.isStatic)).length = regions.length := by
  cases hinst with
  | mk hlen =>
    rw [List.filter_append,
      List.filter_eq_self.mpr (fun A hA => by
        obtain ⟨⟨_, ρ⟩, hp, rfl⟩ := List.mem_map.mp hA
        have hnoStaticReg : regions.contains LLBCSharp.staticRegion = false := by assumption
        have hne : ρ ≠ LLBCSharp.staticRegion := fun heq => by
          subst heq; rw [List.contains_iff_mem.mpr (List.of_mem_zip hp).2] at hnoStaticReg; cases hnoStaticReg
        simp [LLBCSharp.RegionAbs.isStatic, hne]),
      List.filter_eq_nil_iff.mpr (fun A hA => by simp [LLBCSharp.isStatic_of_mem_mkStaticOutAbs hA]),
      List.append_nil]
    simp [hlen]
  | mkNested => exact absurd hni (by assumption)

theorem funDecl_callExpectedChildTysPanic_of_nestedInner_nil_expand (fd : LLBCSharp.FunDecl)
    (hni : LLBCSharp.nestedInnerRegionsOf fd.regions (fd.params.map Prod.snd) fd.retTy = []) :
    fd.callExpectedChildTysPanic = List.replicate fd.regions.length [] := by
  dsimp only [LLBCSharp.FunDecl.callExpectedChildTysPanic]; rw [funDecl_nestedInnerRegions_eq_expand, hni]
  induction fd.regions with
  | nil => rfl
  | cons _ _ ih =>
    dsimp only [List.flatMap_cons, List.contains_nil, Bool.false_eq_true, ↓reduceIte, List.singleton_append, List.length_cons, List.replicate]
    exact congrArg ([] :: ·) ih

theorem instSigPanic_newAbs_length_of_nested_nil {Ω : LLBCSharp.State} {regions : List LLBC.RegionVar} {paramTys : List LLBCSharp.Ty}
    {argVals : List LLBCSharp.Val} {retTy : LLBCSharp.Ty} {newAbs : List LLBCSharp.RegionAbs}
    (hinst : LLBCSharp.InstSigPanic Ω regions paramTys argVals retTy newAbs) (hni : LLBCSharp.nestedInnerRegionsOf regions paramTys retTy = []) :
    newAbs.length = regions.length := by
  cases hinst with
  | mk hlen => simp [hlen]
  | mkNested => exact absurd hni (by assumption)

end ExpandCallPanicHelpers

end LeanDev.LLBCSharp.Generic
