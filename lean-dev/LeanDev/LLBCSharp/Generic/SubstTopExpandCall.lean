import LeanDev.LLBCSharp.Generic.SubstTopExpand

/-!
# Expand-Mode Call & Merge Generic Borrow-Checking Substitution (`SubstTopExpandCall.lean`)

Companion to `SubstTopExpand.lean` extending `expandRefMut = true` lowering (with parametric
`loanOf : LLBCSharp.SymId → LLBC.Loan`) across:
1. `MergeAbsGen` & `StateRelGen` (`mergeAbsGen_subst_expand`, `stateRelGen_substExpandCall`),
   including `MergeAbsGen.projCancel` on `.refMut _ τ_in` lowering to `LLBCSharp.MergeAbs.mutCancel`.
2. `GInstSig` (`wellTypedArgGen_subst_expand`, `projInputGen_subst_expand`,
   `projOutputGen_subst_expand`, `gInstSig_subst_expand`).
3. `SymEvalStmtGen.callSymbolic` & full mutual flat lowering (`symEvalStmtGen_substExpandCall`).
4. Top-level flat exports (`borrowChecksSem_of_genDeriv_flat_expand_call_with`,
   `borrowChecksSafeNested_of_genDeriv_flat_expand_call_with`).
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

private theorem substGRegionAbsWith?_erased_false_true (loanOf : LLBCSharp.SymId → LLBC.Loan)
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

private theorem absPermProjsExpandVals_append (loanOf : LLBCSharp.SymId → LLBC.Loan)
    (tps : List TyParamDecl) (θ : TySubst) (ps₀ ps₁ : List GAbsProj) :
    absPermProjsExpandVals loanOf tps θ (ps₀ ++ ps₁) =
      absPermProjsExpandVals loanOf tps θ ps₀ ++ absPermProjsExpandVals loanOf tps θ ps₁ := List.filterMap_append

private theorem absPermProjsExpandProjs_append (tps : List TyParamDecl) (θ : TySubst) (ps₀ ps₁ : List GAbsProj) :
    absPermProjsExpandProjs tps θ (ps₀ ++ ps₁) =
      absPermProjsExpandProjs tps θ ps₀ ++ absPermProjsExpandProjs tps θ ps₁ := List.filterMap_append

private theorem absPermProjsExpandVals_erased (loanOf : LLBCSharp.SymId → LLBC.Loan)
    (tps : List TyParamDecl) (θ : TySubst) {p : GAbsProj}
    (hp : match p with | .projBorrows _ _ R | .projLoans _ _ R => (R.flatMap (mapRegion tps θ)).isEmpty = true | _ => True) :
    absPermProjsExpandVals loanOf tps θ [p] = [] := by
  cases p with
  | projBorrows _ τ R | projLoans _ τ R =>
    dsimp only [absPermProjsExpandVals, List.filterMap_cons, List.filterMap_nil]; cases substGTySym θ τ <;> simp [hp]
  | pendingProjBorrows _ _ _ | pendingProjLoans _ _ _ => rfl

private theorem absPermProjsExpandProjs_erased (tps : List TyParamDecl) (θ : TySubst) {p : GAbsProj}
    (hp : match p with | .projBorrows _ _ R | .projLoans _ _ R
      | .pendingProjBorrows _ _ R | .pendingProjLoans _ _ R => (R.flatMap (mapRegion tps θ)).isEmpty = true) :
    absPermProjsExpandProjs tps θ [p] = [] := by
  cases p with
  | projBorrows _ τ R | projLoans _ τ R =>
    dsimp only [absPermProjsExpandProjs, List.filterMap_cons, List.filterMap_nil]; cases substGTySym θ τ <;> simp [substGAbsProj?, hp]
  | pendingProjBorrows _ _ R | pendingProjLoans _ _ R =>
    dsimp only [absPermProjsExpandProjs, List.filterMap_cons, List.filterMap_nil, substGAbsProj?]; simp [hp]

private theorem absPermProjsExpandVals_proj_refMut (loanOf : LLBCSharp.SymId → LLBC.Loan)
    (tps : List TyParamDecl) (θ : TySubst) (σ : LLBCSharp.SymId) (τ : GTy) (R : List LLBC.RegionVar)
    {ρ : LLBC.RegionVar} {τ_in : LLBCSharp.Ty} (hne : (R.flatMap (mapRegion tps θ)).isEmpty = false)
    (hτ : substGTySym θ τ = .refMut ρ τ_in) (hnb : τ_in.hasBorrows = false) :
    absPermProjsExpandVals loanOf tps θ [.projLoans σ τ R] = [.loanMut (loanOf σ) τ_in] ∧
    absPermProjsExpandVals loanOf tps θ [.projBorrows σ τ R] = [.borrowMut (loanOf σ) (.ignored τ_in)] := by
  dsimp only [absPermProjsExpandVals, List.filterMap_cons, List.filterMap_nil]; rw [hτ]; simp [hne, hnb]

private theorem absPermProjsExpandProjs_proj_refMut (tps : List TyParamDecl) (θ : TySubst)
    (σ : LLBCSharp.SymId) (τ : GTy) (R : List LLBC.RegionVar) {ρ : LLBC.RegionVar} {τ_in : LLBCSharp.Ty}
    (hne : (R.flatMap (mapRegion tps θ)).isEmpty = false) (hτ : substGTySym θ τ = .refMut ρ τ_in) (hnb : τ_in.hasBorrows = false) :
    absPermProjsExpandProjs tps θ [.projLoans σ τ R] = [] ∧
    absPermProjsExpandProjs tps θ [.projBorrows σ τ R] = [] := by
  dsimp only [absPermProjsExpandProjs, List.filterMap_cons, List.filterMap_nil]; rw [hτ]; simp [hne, hnb]

private theorem absPermProjsExpandVals_proj_other (loanOf : LLBCSharp.SymId → LLBC.Loan)
    (tps : List TyParamDecl) (θ : TySubst) (σ : LLBCSharp.SymId) (τ : GTy) (R : List LLBC.RegionVar)
    (hno : ∀ ρ τ_in, substGTySym θ τ = .refMut ρ τ_in → τ_in.hasBorrows = true) :
    absPermProjsExpandVals loanOf tps θ [.projLoans σ τ R] = [] ∧
    absPermProjsExpandVals loanOf tps θ [.projBorrows σ τ R] = [] := by
  dsimp only [absPermProjsExpandVals, List.filterMap_cons, List.filterMap_nil]
  cases hτ : substGTySym θ τ with
  | refMut ρ τ_in => simp [hno ρ τ_in hτ]
  | _ => exact ⟨rfl, rfl⟩

private theorem absPermProjsExpandProjs_proj_other (tps : List TyParamDecl) (θ : TySubst)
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
  | _, _, .introEmptyAbs .., her, hvalid, _, k_r =>
    stateRelGen_substWith_noMerge loanOf hval himp himp_fn himp_uniq _ her (by trivial) hvalid k_r

end MergeAbsAndStateRelExpand

/-! ## Section 2: Expand-Mode `GInstSig` Lowering -/

section GInstSigExpand

private theorem substGValWith_eq_false_of_isPlain (loanOf : LLBCSharp.SymId → LLBC.Loan)
    (θ : TySubst) : ∀ {v : GVal}, v.isPlain tps = true →
    substGValWith true loanOf θ v = substGVal θ v
  | .lit _, _ => rfl
  | .unit, _ => rfl
  | .sym _ _, _ => rfl
  | .pair v₀ v₁, hp => by
    simp only [GVal.isPlain, Bool.and_eq_true] at hp
    simp only [substGVal, substGValWith, substGValWith_eq_false_of_isPlain loanOf θ hp.1,
      substGValWith_eq_false_of_isPlain loanOf θ hp.2]
  | .left v _, hp => by
    simp only [GVal.isPlain] at hp
    simp only [substGVal, substGValWith, substGValWith_eq_false_of_isPlain loanOf θ hp]
  | .right _ v, hp => by
    simp only [GVal.isPlain] at hp
    simp only [substGVal, substGValWith, substGValWith_eq_false_of_isPlain loanOf θ hp]

private theorem wellTypedArgGen_hasBorrows_false_plain_expand
    (loanOf : LLBCSharp.SymId → LLBC.Loan) {tps : List TyParamDecl} {fnRegs : List LLBC.RegionVar}
    {θ : TySubst} (hval : ValidTySubst tps fnRegs θ) {Ω : GState} {regions : List LLBC.RegionVar} :
    ∀ {allowAny : Bool} {v : GVal} {τ : GTy},
      WellTypedArgGen tps Ω regions allowAny v τ →
      v.noRawPtrRegionsOf tps = true → τ.noRawPtrRegionsOf tps = true →
      (substGTySym θ τ).hasBorrows = false →
      substGValWith true loanOf θ v = substGVal θ v ∧
      (substGValWith true loanOf θ v).isPlainVal = true ∧
      (substGValWith true loanOf θ v).sizeof = (substGTySym θ τ).sizeof ∧
      (substGValWith true loanOf θ v).ty = substGTySym θ τ := by
  intro allowAny v τ hw
  induction hw with
  | @symbolic _ v τ _ hplain hsz hty =>
    intro _ _ _
    have he := substGValWith_eq_false_of_isPlain loanOf θ hplain
    exact ⟨he, by rw [he]; exact substGValWith_isPlainVal_of_isPlain false (fun _ => 0) θ hplain,
      by rw [he]; exact substGValWith_sizeof_of_sizeEq false (fun _ => 0) θ (sizeEqBool_sound hsz),
      by rw [he, SubstInstSig.substGVal_ty_of_isPlain θ v hplain, hty]⟩
  | pair _ _ ih₀ ih₁ =>
    intro hnv hnt hb
    simp only [GVal.noRawPtrRegionsOf, GTy.noRawPtrRegionsOf, Bool.and_eq_true] at hnv hnt
    simp only [substGTySym_pair, LLBCSharp.Ty.hasBorrows, Bool.or_eq_false_iff] at hb
    have r₀ := ih₀ hnv.1 hnt.1 hb.1; have r₁ := ih₁ hnv.2 hnt.2 hb.2
    exact ⟨by simp [substGVal, substGValWith, r₀.1, r₁.1], by simp [substGValWith, LLBCSharp.Val.isPlainVal, r₀.2.1, r₁.2.1],
      by simp [substGValWith, LLBCSharp.Val.sizeof, r₀.2.2.1, r₁.2.2.1, substGTySym_pair, LLBCSharp.Ty.sizeof],
      by simp [substGValWith, LLBCSharp.Val.ty, r₀.2.2.2, r₁.2.2.2, substGTySym_pair]⟩
  | sumLeft _ heq₁ ih =>
    intro hnv hnt hb
    simp only [GVal.noRawPtrRegionsOf, GTy.noRawPtrRegionsOf, Bool.and_eq_true] at hnv hnt
    simp only [substGTySym_sum, LLBCSharp.Ty.hasBorrows, Bool.or_eq_false_iff] at hb
    have r₀ := ih hnv.1 hnt.1 hb.1
    have hτ1eq := eq_of_eqUpToRegions_of_hasBorrows_false (eqUpToRegions_substGTySym_of_eqUpToRegions heq₁ θ) hb.2 (substGTySym_noRawPtrRegions hval _ hnt.2)
    exact ⟨by simp [substGVal, substGValWith, r₀.1], by simp [substGValWith, LLBCSharp.Val.isPlainVal, r₀.2.1],
      by simp [substGValWith, LLBCSharp.Val.sizeof, r₀.2.2.1, LLBCSharp.Ty.sizeof, substGTySym_sum, hτ1eq],
      by simp [substGValWith, LLBCSharp.Val.ty, r₀.2.2.2, hτ1eq, substGTySym_sum]⟩
  | sumRight _ heq₀ ih =>
    intro hnv hnt hb
    simp only [GVal.noRawPtrRegionsOf, GTy.noRawPtrRegionsOf, Bool.and_eq_true] at hnv hnt
    simp only [substGTySym_sum, LLBCSharp.Ty.hasBorrows, Bool.or_eq_false_iff] at hb
    have r₁ := ih hnv.1 hnt.2 hb.2
    have hτ0eq := eq_of_eqUpToRegions_of_hasBorrows_false (eqUpToRegions_substGTySym_of_eqUpToRegions heq₀ θ) hb.1 (substGTySym_noRawPtrRegions hval _ hnt.1)
    exact ⟨by simp [substGVal, substGValWith, r₁.1], by simp [substGValWith, LLBCSharp.Val.isPlainVal, r₁.2.1],
      by simp [substGValWith, LLBCSharp.Val.sizeof, r₁.2.2.1, LLBCSharp.Ty.sizeof, substGTySym_sum, hτ0eq],
      by simp [substGValWith, LLBCSharp.Val.ty, r₁.2.2.2, hτ0eq, substGTySym_sum]⟩
  | @symProj _ σ τ_sv τ _ _ _ heq _ _ _ =>
    intro _ hnt hb
    have hτeq := eq_of_eqUpToRegions_of_hasBorrows_false (eqUpToRegions_substGTySym_of_eqUpToRegions heq θ) hb (substGTySym_noRawPtrRegions hval τ hnt)
    dsimp only [substGVal, substGValWith]; rw [hτeq]
    cases hτ : substGTySym θ τ with
    | refMut _ _ => rw [hτ] at hb; simp [LLBCSharp.Ty.hasBorrows] at hb
    | _ => rw [hτ] at hb; simp [hb]; exact ⟨rfl, rfl, rfl⟩
  | shared _ _ _ _ _ _ | staticShared _ _ _ _ _ _ _ _ _ _ _ =>
    intro _ _ hb; simp [substGTySym_ref, LLBCSharp.Ty.hasBorrows] at hb
  | mutPlain _ _ _ _ _ | mutNested _ _ _ _ _ _ | staticMut _ _ _ _ _ _ _ _ _ _ =>
    intro _ _ hb; simp [substGTySym_refMut, LLBCSharp.Ty.hasBorrows] at hb

private theorem hasBorrows_false_of_mutNested_flat
    {tps : List TyParamDecl} {fnRegs : List LLBC.RegionVar} {θ : TySubst}
    (hval : ValidTySubst tps fnRegs θ)
    (himp : ∀ tp ∈ tps, tp.noBorrows = false → ∃ r_tp, tp.implicitRegion = some r_tp)
    (himp_none : ∀ tp ∈ tps, tp.noBorrows = true → tp.implicitRegion = none)
    (himp_uniq : ∀ tp ∈ tps, ∀ tp' ∈ tps, tp'.id ≠ tp.id →
      tp.implicitRegion.isSome → tp'.implicitRegion ≠ tp.implicitRegion)
    (hnoImpStatic : tps.all (fun tp => tp.implicitRegion != some LLBCSharp.staticRegion) = true)
    {regions : List LLBC.RegionVar} {ρ' : LLBC.RegionVar} {τ_in : GTy}
    (hbor : τ_in.hasBorrowsOf tps = true)
    (hflat : τ_in.flatMutGen tps = true) (hnoSelf : τ_in.containsRegion tps ρ' = false)
    (hsh : τ_in.nestedMutShapeOkGen tps = true)
    (hst : (GTy.refMut ρ' τ_in).staticShapeOkOf tps = true)
    (hρ' : SubstInstSig.ExplicitRegScoped tps θ ρ')
    (hexp : ∀ ρ ∈ τ_in.allExplicitRegions, SubstInstSig.ExplicitRegScoped tps θ ρ)
    (hregs : ∀ r, τ_in.containsRegion tps r = true → r = LLBCSharp.staticRegion ∨ r ∈ regions)
    (hcnil : ∀ c ∈ regions.flatMap (mapRegion tps θ),
      (LLBCSharp.Ty.refMut ρ' (substGTySym θ τ_in)).collectNestedOuterRegions c = []) :
    (substGTySym θ τ_in).hasBorrows = false := by
  have hmc : τ_in.mayContainStaticOf tps = false := by
    dsimp only [GTy.staticShapeOkOf] at hst
    split at hst
    · simp [hbor] at hst
    · simp only [Bool.and_eq_true, Bool.not_eq_true'] at hst; exact hst.1
  have hnot_st : (substGTySym θ τ_in).containsRegion LLBCSharp.staticRegion = false :=
    substGTySym_containsStatic_false_of_tp tps θ
      (fun tp htp => (hval tp htp).2.2.2.2.2.2.2.2.2.1)
      (fun _ htp _ => hval.not_containsStatic htp) τ_in hmc
  cases hb : (substGTySym θ τ_in).hasBorrows
  · rfl
  · exfalso
    have hne_all := SubstInstSig.symTy_allRegions_ne_nil_of_hasBorrows_true _ hb
    rcases List.exists_cons_of_ne_nil hne_all with ⟨c, cs, hcs⟩
    have hc_all : c ∈ (substGTySym θ τ_in).allRegions := by rw [hcs]; exact List.mem_cons_self
    have hc_ne_st : c ≠ LLBCSharp.staticRegion := fun heq => by
      subst heq
      have htr := (SubstInstSig.containsRegion_llbc_iff_mem_allRegions (substGTySym θ τ_in) LLBCSharp.staticRegion).mpr hc_all
      rw [htr] at hnot_st; cases hnot_st
    rw [← SubstInstSig.containsRegion_llbc_iff_mem_allRegions,
      SubstInstSig.substGTySym_containsRegion_iff hval himp himp_none himp_uniq hsh
        (fun ρ hρ => (hexp ρ hρ).1) c] at hc_all
    rcases hc_all with ⟨r, hr, hcr⟩
    have hr_mem : r ∈ regions := by
      rcases hregs r hr with rfl | hrm
      · rw [SubstInitFinal.mapRegion_static θ hnoImpStatic, List.mem_singleton] at hcr
        exact absurd hcr hc_ne_st
      · exact hrm
    have hc_mem : c ∈ regions.flatMap (mapRegion tps θ) :=
      List.mem_flatMap.mpr ⟨r, hr_mem, hcr⟩
    have hne_c : ρ' ≠ c := by
      intro heq; subst heq
      by_cases hm : ∃ tp ∈ tps, tp.implicitRegion = some r
      · rcases hm with ⟨tp, htp, himp_r⟩
        rw [SubstInstSig.mapRegion_of_tvar himp_uniq htp himp_r] at hcr
        exact hρ'.2 tp htp hcr
      · rw [SubstInstSig.mapRegion_of_not_imp (fun tp htp h => hm ⟨tp, htp, h⟩),
          List.mem_singleton] at hcr
        subst hcr; rw [hnoSelf] at hr; cases hr
    have hcol := SubstInstSig.collectNestedOuterRegions_nil_refMut (hcnil c hc_mem)
    have hc_false := hcol.1 hne_c hb (SubstInstSig.substGTySym_flatMut_of_flatMutGen hval hflat)
    have hc_true := (SubstInstSig.containsRegion_llbc_iff_mem_allRegions (substGTySym θ τ_in) c).mpr
      (by rw [hcs]; exact List.mem_cons_self)
    rw [hc_true] at hc_false; cases hc_false

private theorem symTy_refMut_of_eqUpToRegions {τ₀ τ₁ : LLBCSharp.Ty} {ρ : LLBC.RegionVar}
    {τ_in : LLBCSharp.Ty} (heq : LLBCSharp.EqUpToRegions τ₀ τ₁) (hτ₁ : τ₁ = .refMut ρ τ_in)
    (hnb : τ_in.hasBorrows = false) (hnr : τ₁.noRawPtrRegions = true) :
    ∃ ρ₀, τ₀ = .refMut ρ₀ τ_in := by
  subst hτ₁
  cases h0 : τ₀ with
  | refMut ρ₀ τ₀_in =>
    rw [h0] at heq; cases heq with
    | refMut _ _ hin => exact ⟨ρ₀, by rw [eq_of_eqUpToRegions_of_hasBorrows_false hin hnb hnr]⟩
  | _ => rw [h0] at heq; cases heq

private theorem tvar_isSymProjHead_of_nonRefMut {tps : List TyParamDecl} {θ : TySubst}
    (hflat_tvar : ∀ tp ∈ tps, SubstInstSig.flatTvarShapeOk true (LLBCSharp.toSymbolicTy (θ tp.id)) = true)
    {tp : TyParamDecl} (htp : tp ∈ tps)
    (hb : (substGTySym θ (.tvar tp.id)).hasBorrows = true)
    (hrm : ¬ ∃ ρ τ_in, substGTySym θ (.tvar tp.id) = .refMut ρ τ_in ∧ τ_in.hasBorrows = false) :
    (substGTySym θ (.tvar tp.id)).isSymProjHead = true := by
  have hft : SubstInstSig.flatTvarShapeOk true (substGTySym θ (.tvar tp.id)) = true := hflat_tvar tp htp
  simp only [SubstInstSig.flatTvarShapeOk, hb, Bool.not_true, Bool.false_or,
    Bool.or_eq_true, Bool.and_eq_true] at hft
  rcases hft with hsph | ⟨_, hm⟩
  · exact hsph
  · exfalso
    cases hτ : substGTySym θ (.tvar tp.id) with
    | refMut ρ τ_in => rw [hτ] at hm; exact hrm ⟨ρ, τ_in, hτ, by simpa using hm⟩
    | _ => rw [hτ] at hm; cases hm

private theorem find?_tp_of_flatMutGen_tvar {tps : List TyParamDecl} {α : TyVar}
    (hflat : (GTy.tvar α).flatMutGen tps = true) : ∃ tp ∈ tps, tp.id = α := by
  simp only [GTy.flatMutGen] at hflat
  cases hf : tps.find? (·.id == α) with
  | none => simp [hf] at hflat
  | some tp => exact ⟨tp, (SubstInitFinal.find?_sat hf).1, beq_iff_eq.mp (SubstInitFinal.find?_sat hf).2⟩

theorem wellTypedArgGen_subst_expand
    (loanOf : LLBCSharp.SymId → LLBC.Loan)
    {tps : List TyParamDecl} {fnRegs : List LLBC.RegionVar} {θ : TySubst}
    (hval : ValidTySubst tps fnRegs θ)
    (himp : ∀ tp ∈ tps, tp.noBorrows = false → ∃ r_tp, tp.implicitRegion = some r_tp)
    (himp_none : ∀ tp ∈ tps, tp.noBorrows = true → tp.implicitRegion = none)
    (himp_uniq : ∀ tp ∈ tps, ∀ tp' ∈ tps, tp'.id ≠ tp.id → tp.implicitRegion.isSome → tp'.implicitRegion ≠ tp.implicitRegion)
    (hflat_tvar : ∀ tp ∈ tps, SubstInstSig.flatTvarShapeOk true (LLBCSharp.toSymbolicTy (θ tp.id)) = true)
    (hnoImpStatic : tps.all (fun tp => tp.implicitRegion != some LLBCSharp.staticRegion) = true)
    {Ω : GState} (her : ErasedAbsEmptyVals tps θ Ω) {regions : List LLBC.RegionVar} :
    ∀ {v : GVal} {τ : GTy},
      WellTypedArgGen tps Ω regions false v τ →
      v.noRawPtrRegionsOf tps = true → τ.noRawPtrRegionsOf tps = true → τ.nestedMutShapeOkGen tps = true →
      τ.staticShapeOkOf tps = true →
      (∀ ρ ∈ τ.allExplicitRegions, SubstInstSig.ExplicitRegScoped tps θ ρ) →
      (∀ r, τ.containsRegion tps r = true → r = LLBCSharp.staticRegion ∨ r ∈ regions) →
      (∀ c ∈ regions.flatMap (mapRegion tps θ), (substGTySym θ τ).collectNestedOuterRegions c = []) →
      LLBCSharp.WellTypedArg (substGStateWith true loanOf tps θ Ω) (regions.flatMap (mapRegion tps θ))
        (substGValWith true loanOf θ v) (substGTySym θ τ) := by
  have haux : ∀ {allowAny : Bool} {v : GVal} {τ : GTy},
      WellTypedArgGen tps Ω regions allowAny v τ →
      allowAny = false →
      v.noRawPtrRegionsOf tps = true → τ.noRawPtrRegionsOf tps = true → τ.nestedMutShapeOkGen tps = true →
      τ.staticShapeOkOf tps = true →
      (∀ ρ ∈ τ.allExplicitRegions, SubstInstSig.ExplicitRegScoped tps θ ρ) →
      (∀ r, τ.containsRegion tps r = true → r = LLBCSharp.staticRegion ∨ r ∈ regions) →
      (∀ c ∈ regions.flatMap (mapRegion tps θ), (substGTySym θ τ).collectNestedOuterRegions c = []) →
      LLBCSharp.WellTypedArg (substGStateWith true loanOf tps θ Ω) (regions.flatMap (mapRegion tps θ))
        (substGValWith true loanOf θ v) (substGTySym θ τ) := by
    intro allowAny v τ hw
    induction hw with
    | @symbolic _ v τ hnoBor hplain hsz hty =>
      intro _ _ _ _ _ _ _ _
      rw [substGValWith_eq_false_of_isPlain loanOf θ hplain]
      exact .symbolic (substGTySym_hasBorrows_false_of_hasBorrowsOf_false hval hnoBor)
        (substGValWith_isPlainVal_of_isPlain false (fun _ => 0) θ hplain)
        (substGValWith_sizeof_of_sizeEq false (fun _ => 0) θ (sizeEqBool_sound hsz))
        (by rw [SubstInstSig.substGVal_ty_of_isPlain θ v hplain, hty])
    | pair _ _ ih₀ ih₁ =>
      intro ha hnv hnt hsh hst hexp hregs hcnil
      simp only [GVal.noRawPtrRegionsOf, GTy.noRawPtrRegionsOf, GTy.nestedMutShapeOkGen, GTy.staticShapeOkOf, Bool.and_eq_true] at hnv hnt hsh hst
      simp only [GTy.allExplicitRegions, List.mem_append] at hexp
      exact .pair
        (ih₀ ha hnv.1 hnt.1 hsh.1 hst.1 (fun ρ h => hexp ρ (.inl h))
          (fun r hr => hregs r (by simp [GTy.containsRegion, hr]))
          (fun c hc => (SubstInstSig.collectNestedOuterRegions_nil_pair_left (by simpa [substGTySym_pair] using hcnil c hc)).1))
        (ih₁ ha hnv.2 hnt.2 hsh.2 hst.2 (fun ρ h => hexp ρ (.inr h))
          (fun r hr => hregs r (by simp [GTy.containsRegion, hr]))
          (fun c hc => (SubstInstSig.collectNestedOuterRegions_nil_pair_left (by simpa [substGTySym_pair] using hcnil c hc)).2))
    | sumLeft _ heq₁ ih =>
      intro ha hnv hnt hsh hst hexp hregs hcnil
      simp only [GVal.noRawPtrRegionsOf, GTy.noRawPtrRegionsOf, GTy.nestedMutShapeOkGen, GTy.staticShapeOkOf, Bool.and_eq_true] at hnv hnt hsh hst
      simp only [GTy.allExplicitRegions, List.mem_append] at hexp
      exact .sumLeft
        (ih ha hnv.1 hnt.1 hsh.1 hst.1.2 (fun ρ h => hexp ρ (.inl h))
          (fun r hr => hregs r (by simp [GTy.containsRegion, hr]))
          (fun c hc => (SubstInstSig.collectNestedOuterRegions_nil_sum_left (by simpa [substGTySym_sum] using hcnil c hc)).1))
        (eqUpToRegions_substGTySym_of_eqUpToRegions heq₁ θ)
    | sumRight _ heq₀ ih =>
      intro ha hnv hnt hsh hst hexp hregs hcnil
      simp only [GVal.noRawPtrRegionsOf, GTy.noRawPtrRegionsOf, GTy.nestedMutShapeOkGen, GTy.staticShapeOkOf, Bool.and_eq_true] at hnv hnt hsh hst
      simp only [GTy.allExplicitRegions, List.mem_append] at hexp
      exact .sumRight
        (ih ha hnv.1 hnt.2 hsh.2 hst.2 (fun ρ h => hexp ρ (.inr h))
          (fun r hr => hregs r (by simp [GTy.containsRegion, hr]))
          (fun c hc => (SubstInstSig.collectNestedOuterRegions_nil_sum_left (by simpa [substGTySym_sum] using hcnil c hc)).2))
        (eqUpToRegions_substGTySym_of_eqUpToRegions heq₀ θ)
    | @shared _ ℓ ρ _ _ _ hmem hnoBor hloan hplain hsz hty =>
      intro _ _ _ _ _ hexp _ _
      have hρ := hexp ρ (by simp [GTy.allExplicitRegions])
      have hlook' := substGStateWith_lookupHole? true loanOf tps θ her hloan
      dsimp only [substGValWith, substGHole] at hlook' ⊢; rw [substGValWith_eq_false_of_isPlain loanOf θ hplain] at hlook'
      exact .shared (List.mem_flatMap.mpr ⟨ρ, hmem, by rw [hρ.mapRegion_eq]; simp⟩) (substGTySym_hasBorrows_false_of_hasBorrowsOf_false hval hnoBor)
        hlook' (substGValWith_isPlainVal_of_isPlain false (fun _ => 0) θ hplain) (substGValWith_sizeof_of_sizeEq false (fun _ => 0) θ (sizeEqBool_sound hsz))
        (by erw [SubstInstSig.substGVal_ty_of_isPlain θ _ hplain, hty])
    | @mutPlain _ ℓ _ ρ _ hmem hnoBor hplain hsz hty =>
      intro _ _ _ _ _ hexp _ _
      have hρ := hexp ρ (by simp [GTy.allExplicitRegions])
      dsimp only [substGValWith]; rw [substGValWith_eq_false_of_isPlain loanOf θ hplain]
      exact .mut (List.mem_flatMap.mpr ⟨ρ, hmem, by rw [hρ.mapRegion_eq]; simp⟩) (substGTySym_hasBorrows_false_of_hasBorrowsOf_false hval hnoBor)
        (substGValWith_isPlainVal_of_isPlain false (fun _ => 0) θ hplain) (substGValWith_sizeof_of_sizeEq false (fun _ => 0) θ (sizeEqBool_sound hsz))
        (by erw [SubstInstSig.substGVal_ty_of_isPlain θ _ hplain, hty]; rfl)
    | @mutNested _ ℓ _ ρ' _ hmem hbor hflat hnoSelf hinner _ =>
      intro _ hnv hnt hsh hst hexp hregs hcnil
      simp only [GTy.allExplicitRegions, List.mem_cons] at hexp; have hρ' := hexp ρ' (.inl rfl)
      have hb_false := hasBorrows_false_of_mutNested_flat hval himp himp_none himp_uniq hnoImpStatic hbor hflat hnoSelf hsh hst
        hρ' (fun ρ h => hexp ρ (.inr h)) (fun r hr => hregs r (by simp [GTy.containsRegion, hr])) (fun c hc => by simpa [substGTySym_refMut] using hcnil c hc)
      have hp := wellTypedArgGen_hasBorrows_false_plain_expand loanOf hval hinner hnv hnt hb_false
      exact .mut (List.mem_flatMap.mpr ⟨ρ', hmem, by rw [hρ'.mapRegion_eq]; simp⟩) hb_false hp.2.1 hp.2.2.1 hp.2.2.2
    | @staticShared ℓ τ h_loan A v_shr hnoBor hnr hroot hA hregs_A hnotImp hnoImpStatic' hloan hplain hsz hty =>
      intro _ _ _ _ _ _ _ _
      have hclean := lookupHole?_some_isRootedClean hloan
      have hinStatic_c := substGHole_insideStaticAbs_of_lookupAbs? true loanOf (θ := θ)
        hnoImpStatic' hclean hroot hA hregs_A hnotImp
      have hloan_c := substGStateWith_lookupHole? true loanOf tps θ her hloan
      dsimp only [substGValWith, substGHole] at hinStatic_c hloan_c ⊢
      rw [substGValWith_eq_false_of_isPlain loanOf θ hplain] at hloan_c
      exact .staticShared
        (substGTySym_hasBorrows_false_of_hasBorrowsOf_false hval hnoBor)
        hinStatic_c hloan_c
        (substGValWith_isPlainVal_of_isPlain false (fun _ => 0) θ hplain)
        (substGValWith_sizeof_of_sizeEq false (fun _ => 0) θ (sizeEqBool_sound hsz))
        (by erw [SubstInstSig.substGVal_ty_of_isPlain θ _ hplain, hty])
        (substGTySym_noRawPtrRegions hval τ (noRawPtrRegions_of_hasBorrows_false tps τ hnoBor hnr))
    | @staticMut ℓ v₀ τ A hnoBor hnr hA hregs_A hnotImp hnoImpStatic' hloan hplain hsz hty =>
      intro _ _ _ _ _ _ _ _
      have herA : A.isErased tps θ = false := by simp [GRegionAbs.isErased, hnotImp]
      let keptIds := (Ω.abs.filter (fun B => !B.isErased tps θ)).map GRegionAbs.absId
      let Ac : LLBCSharp.RegionAbs :=
        { absId := A.absId, regions := A.regions.flatMap (mapRegion tps θ),
          vals := A.vals.map (substGValWith true loanOf θ) ++ absPermProjsExpandVals loanOf tps θ A.projs,
          projs := absPermProjsExpandProjs tps θ A.projs,
          waitsOn := A.waitsOn.filter (keptIds.contains ·),
          edgeOutTys := (A.edgeOutIds.filter (keptIds.contains ·)).map (·, []),
          noPureShr := A.noPureShr }
      have hsub : substGRegionAbsWith? true loanOf tps θ keptIds A = some Ac := by
        unfold substGRegionAbsWith?; simp only [herA, Bool.false_eq_true, ↓reduceIte]; rfl
      have hAc_mem : Ac ∈ (substGStateWith true loanOf tps θ Ω).abs :=
        List.mem_filterMap.mpr ⟨A, hA, hsub⟩
      have hAc_static : Ac.isStatic = true := by
        dsimp only [LLBCSharp.RegionAbs.isStatic, Ac]
        rw [hregs_A, List.flatMap_cons, List.flatMap_nil, List.append_nil,
          SubstInitFinal.mapRegion_static θ hnoImpStatic']
        exact beq_self_eq_true _
      have hloan_c : .loanMut ℓ (substGTySym θ τ) ∈ Ac.vals :=
        List.mem_append_left _ (List.mem_map.mpr ⟨.loanMut ℓ τ, hloan, rfl⟩)
      dsimp only [substGValWith]; rw [substGValWith_eq_false_of_isPlain loanOf θ hplain]
      exact .staticMut
        (substGTySym_hasBorrows_false_of_hasBorrowsOf_false hval hnoBor)
        hAc_mem hAc_static hloan_c
        (substGValWith_isPlainVal_of_isPlain false (fun _ => 0) θ hplain)
        (substGValWith_sizeof_of_sizeEq false (fun _ => 0) θ (sizeEqBool_sound hsz))
        (by erw [SubstInstSig.substGVal_ty_of_isPlain θ _ hplain, hty]; rfl)
        (substGTySym_noRawPtrRegions hval τ (noRawPtrRegions_of_hasBorrows_false tps τ hnoBor hnr))
    | @symProj _ σ τ_sv τ _ hflat hregs_in heq hhead hnoRefInRef _ =>
      intro ha _ hnt hsh _ hexp _ _
      have hnr' := substGTySym_noRawPtrRegions hval τ hnt; have heq' := eqUpToRegions_substGTySym_of_eqUpToRegions heq θ
      cases hb : (substGTySym θ τ).hasBorrows with
      | false =>
        rw [substGValWith, eq_of_eqUpToRegions_of_hasBorrows_false heq' hb hnr']
        have hb' : (substGTySym θ τ).hasBorrows = false := hb
        cases hτ : substGTySym θ τ with
        | refMut _ _ => rw [hτ] at hb'; simp [LLBCSharp.Ty.hasBorrows] at hb'
        | _ => rw [hτ] at hb'; simp only [hb', Bool.false_eq_true, ↓reduceIte]; exact .symbolic hb' rfl rfl rfl
      | true =>
        have hregs' : ∀ c, (substGTySym θ τ).containsRegion c = true → c ∈ regions.flatMap (mapRegion tps θ) := fun c hc => by
          rw [SubstInstSig.substGTySym_containsRegion_iff hval himp himp_none himp_uniq hsh (fun ρ hρ => (hexp ρ hρ).1) c] at hc
          rcases hc with ⟨r, hr, hcr⟩; exact List.mem_flatMap.mpr ⟨r, hregs_in r hr, hcr⟩
        by_cases hrm : ∃ ρ τ_in, substGTySym θ τ = .refMut ρ τ_in ∧ τ_in.hasBorrows = false
        · rcases hrm with ⟨ρ, τ_in, hτ, hnb_in⟩
          obtain ⟨ρ_sv, htsv⟩ := symTy_refMut_of_eqUpToRegions heq' hτ hnb_in (hτ ▸ hnr')
          simp only [substGValWith, htsv, hnb_in, hτ, ↓reduceIte, Bool.not_false]
          exact .mut (hregs' ρ (by rw [hτ]; simp [LLBCSharp.Ty.containsRegion])) hnb_in rfl rfl rfl
        · have hhead' : (substGTySym θ τ).isSymProjHead = true := by
            subst ha
            rcases hhead with hfl | hsph | ⟨α, rfl⟩
            · cases hfl
            · exact SubstInstSig.substGTySym_isSymProjHead hsph
            · obtain ⟨tp_α, htp_α, rfl⟩ := find?_tp_of_flatMutGen_tvar hflat
              exact tvar_isSymProjHead_of_nonRefMut hflat_tvar htp_α hb hrm
          have hflat' := SubstInstSig.substGTySym_flatMut_of_flatMutGen hval hflat
          have hbor_sv := (SubstInstSig.symTy_hasBorrows_of_eqUpToRegions heq').trans hb
          have hnoRef' := SubstInstSig.substGTySym_noRefInRef_of_noRefInRefGen hval hnoRefInRef
          dsimp only [substGValWith]
          cases hsv : substGTySym θ τ_sv with
          | refMut _ _ =>
            exfalso; rw [hsv] at heq'
            cases hτ : substGTySym θ τ with
            | refMut _ _ => rw [hτ] at hhead'; simp [LLBCSharp.Ty.isSymProjHead] at hhead'
            | _ => rw [hτ] at heq'; cases heq'
          | _ => rw [hsv] at hbor_sv heq'; simp only [hbor_sv, ↓reduceIte]; exact .symProj hb hflat' hregs' heq' hhead' hnoRef' hnr'
  intro v τ hw
  exact haux hw rfl

theorem wellTypedArgsGen_subst_expand
    (loanOf : LLBCSharp.SymId → LLBC.Loan)
    {tps : List TyParamDecl} {fnRegs : List LLBC.RegionVar} {θ : TySubst}
    (hval : ValidTySubst tps fnRegs θ)
    (himp : ∀ tp ∈ tps, tp.noBorrows = false → ∃ r_tp, tp.implicitRegion = some r_tp)
    (himp_none : ∀ tp ∈ tps, tp.noBorrows = true → tp.implicitRegion = none)
    (himp_uniq : ∀ tp ∈ tps, ∀ tp' ∈ tps, tp'.id ≠ tp.id → tp.implicitRegion.isSome → tp'.implicitRegion ≠ tp.implicitRegion)
    (hflat_tvar : ∀ tp ∈ tps, SubstInstSig.flatTvarShapeOk true (LLBCSharp.toSymbolicTy (θ tp.id)) = true)
    (hnoImpStatic : tps.all (fun tp => tp.implicitRegion != some LLBCSharp.staticRegion) = true)
    {Ω : GState} (her : ErasedAbsEmptyVals tps θ Ω) {regions : List LLBC.RegionVar} :
    ∀ {vs : List GVal} {τs : List GTy},
      WellTypedArgsGen tps Ω regions vs τs →
      (∀ v ∈ vs, v.noRawPtrRegionsOf tps = true) → (∀ τ ∈ τs, τ.noRawPtrRegionsOf tps = true) →
      (∀ τ ∈ τs, τ.nestedMutShapeOkGen tps = true) →
      (∀ τ ∈ τs, τ.staticShapeOkOf tps = true) →
      (∀ τ ∈ τs, ∀ ρ ∈ τ.allExplicitRegions, SubstInstSig.ExplicitRegScoped tps θ ρ) →
      (∀ τ ∈ τs, ∀ r, τ.containsRegion tps r = true → r = LLBCSharp.staticRegion ∨ r ∈ regions) →
      (∀ τ ∈ τs, ∀ c ∈ regions.flatMap (mapRegion tps θ), (substGTySym θ τ).collectNestedOuterRegions c = []) →
      LLBCSharp.WellTypedArgs (substGStateWith true loanOf tps θ Ω) (regions.flatMap (mapRegion tps θ))
        (vs.map (substGValWith true loanOf θ)) (τs.map (substGTySym θ)) := by
  intro vs τs hws
  induction hws with
  | nil => intro _ _ _ _ _ _ _; exact .nil
  | @cons v _ τ _ hh _ ih =>
    intro hnv hnt hsh hst hexp hregs hcnil
    exact .cons
      (wellTypedArgGen_subst_expand loanOf hval himp himp_none himp_uniq hflat_tvar hnoImpStatic her hh
        (hnv v (.head _)) (hnt τ (.head _)) (hsh τ (.head _)) (hst τ (.head _)) (hexp τ (.head _)) (hregs τ (.head _)) (hcnil τ (.head _)))
      (ih (fun x hx => hnv x (.tail _ hx)) (fun x hx => hnt x (.tail _ hx)) (fun x hx => hsh x (.tail _ hx))
        (fun x hx => hst x (.tail _ hx)) (fun x hx => hexp x (.tail _ hx)) (fun x hx => hregs x (.tail _ hx)) (fun x hx => hcnil x (.tail _ hx)))

private theorem containsRegion_false_of_not_mem_regions
    {tps : List TyParamDecl} {fnRegs : List LLBC.RegionVar} {θ : TySubst}
    (hval : ValidTySubst tps fnRegs θ)
    (himp : ∀ tp ∈ tps, tp.noBorrows = false → ∃ r_tp, tp.implicitRegion = some r_tp)
    (himp_none : ∀ tp ∈ tps, tp.noBorrows = true → tp.implicitRegion = none)
    (himp_uniq : ∀ tp ∈ tps, ∀ tp' ∈ tps, tp'.id ≠ tp.id →
      tp.implicitRegion.isSome → tp'.implicitRegion ≠ tp.implicitRegion)
    {τ : GTy} (hsh : τ.nestedMutShapeOkGen tps = true)
    (hexp : ∀ ρ ∈ τ.allExplicitRegions, SubstInstSig.ExplicitRegScoped tps θ ρ)
    {r c : LLBC.RegionVar} (hc : c ∈ mapRegion tps θ r)
    (hnoReg : τ.containsRegion tps r = false)
    (huniq_r : ∀ r', τ.containsRegion tps r' = true → c ∈ mapRegion tps θ r' → r' = r) :
    (substGTySym θ τ).containsRegion c = false := by
  cases hb : (substGTySym θ τ).containsRegion c
  · rfl
  · exfalso
    rw [SubstInstSig.substGTySym_containsRegion_iff hval himp himp_none himp_uniq hsh
      (fun ρ hρ => (hexp ρ hρ).1) c] at hb
    rcases hb with ⟨r', hr', hcr'⟩
    have heq := huniq_r r' hr' hcr'
    subst heq; rw [hnoReg] at hr'; cases hr'

private theorem projInputGen_containsRegion_false {tps : List TyParamDecl} {r : LLBC.RegionVar} :
    ∀ {v : GVal} {τ : GTy} {vs : List GVal} {m p : List GAbsProj},
      ProjInputGen tps r v τ vs m p → τ.containsRegion tps r = false → vs = [] ∧ m = [] ∧ p = []
  | _, _, _, _, _, .ignore _, _ => ⟨rfl, rfl, rfl⟩
  | .pair _ _, .pair _ _, _, _, _, .pair h₀ h₁, hc => by
    simp only [GTy.containsRegion, Bool.or_eq_false_iff] at hc
    have r₀ := projInputGen_containsRegion_false h₀ hc.1
    have r₁ := projInputGen_containsRegion_false h₁ hc.2
    simp [r₀.1, r₀.2.1, r₀.2.2, r₁.1, r₁.2.1, r₁.2.2]
  | .left _ _, .sum _ _, _, _, _, .sumLeft hi _ _, hc => by
    simp only [GTy.containsRegion, Bool.or_eq_false_iff] at hc; exact projInputGen_containsRegion_false hi hc.1
  | .right _ _, .sum _ _, _, _, _, .sumRight hi _ _, hc => by
    simp only [GTy.containsRegion, Bool.or_eq_false_iff] at hc; exact projInputGen_containsRegion_false hi hc.2
  | .borrowShr _ _, .ref _ _, _, _, _, .shared _, hc | .borrowMut _ _, .refMut _ _, _, _, _, .mutPlain .., hc => by
    simp [GTy.containsRegion] at hc
  | .borrowMut _ _, .refMut ρ' _, _, _, _, .mutNested _ _ _ hinner, hc => by
    simp only [GTy.containsRegion, Bool.or_eq_false_iff, beq_eq_false_iff_ne] at hc
    have ri := projInputGen_containsRegion_false hinner hc.2
    simp [beq_false_of_ne hc.1, hc.2, ri.1, ri.2.1]
  | .symB _ _, _, _, _, _, .symProj hreg .., hc => by rw [hreg] at hc; cases hc

private theorem projInputGen_implicit_vs_nil {tps : List TyParamDecl} {r : LLBC.RegionVar}
    (hr_imp : ∀ ρ, SubstInstSig.ExplicitRegScoped tps θ ρ → ρ ≠ r) :
    ∀ {v : GVal} {τ : GTy} {vs : List GVal} {m p : List GAbsProj},
      ProjInputGen tps r v τ vs m p →
      (∀ ρ ∈ τ.allExplicitRegions, SubstInstSig.ExplicitRegScoped tps θ ρ) → vs = []
  | _, _, _, _, _, .ignore _, _ | .symB _ _, _, [], _, _, .symProj .., _ => rfl
  | .pair _ _, .pair _ _, _, _, _, .pair h₀ h₁, hexp => by
    simp only [GTy.allExplicitRegions, List.mem_append] at hexp
    simp [projInputGen_implicit_vs_nil hr_imp h₀ fun ρ h => hexp ρ (Or.inl h),
      projInputGen_implicit_vs_nil hr_imp h₁ fun ρ h => hexp ρ (Or.inr h)]
  | .left _ _, .sum _ _, _, _, _, .sumLeft hi _ _, hexp => by
    simp only [GTy.allExplicitRegions, List.mem_append] at hexp; exact projInputGen_implicit_vs_nil hr_imp hi fun ρ h => hexp ρ (Or.inl h)
  | .right _ _, .sum _ _, _, _, _, .sumRight hi _ _, hexp => by
    simp only [GTy.allExplicitRegions, List.mem_append] at hexp; exact projInputGen_implicit_vs_nil hr_imp hi fun ρ h => hexp ρ (Or.inr h)
  | .borrowShr _ _, .ref _ _, _, _, _, .shared _, hexp | .borrowMut _ _, .refMut _ _, _, _, _, .mutPlain .., hexp =>
    absurd rfl (hr_imp r (hexp r (by simp [GTy.allExplicitRegions])))
  | .borrowMut _ _, .refMut ρ' _, _, _, _, .mutNested _ _ _ hinner, hexp => by
    simp only [GTy.allExplicitRegions, List.mem_cons] at hexp
    simp [beq_false_of_ne (Ne.symm (hr_imp ρ' (hexp ρ' (Or.inl rfl)))),
      projInputGen_implicit_vs_nil hr_imp hinner fun ρ h => hexp ρ (Or.inr h)]

mutual
private theorem hasBorrowsOf_false_containsRegion_ty {tps : List TyParamDecl}
    (himp_none : ∀ tp ∈ tps, tp.noBorrows = true → tp.implicitRegion = none) (r : LLBC.RegionVar) :
    ∀ (τ : GTy), τ.hasBorrowsOf tps = false → τ.containsRegion tps r = false
  | .bool, _ | .int, _ | .unit, _ | .rawPtr _, _ => rfl
  | .pair τ₀ τ₁, h | .sum τ₀ τ₁, h => by
    simp only [GTy.hasBorrowsOf, Bool.or_eq_false_iff] at h
    simp [GTy.containsRegion, hasBorrowsOf_false_containsRegion_ty himp_none r τ₀ h.1, hasBorrowsOf_false_containsRegion_ty himp_none r τ₁ h.2]
  | .ref _ _, h | .refMut _ _, h => by simp [GTy.hasBorrowsOf] at h
  | .unsafeCell τ_in, h => hasBorrowsOf_false_containsRegion_ty himp_none r τ_in h
  | .adt s, h => hasBorrowsOf_false_containsRegion_adt himp_none r s h
  | .tvar α, h => by
    simp only [GTy.hasBorrowsOf, GTy.containsRegion] at h ⊢
    cases hf : tps.find? (·.id == α) with
    | none => simp
    | some tp =>
      simp only [hf] at h ⊢
      have hnb : tp.noBorrows = true := by cases h0 : tp.noBorrows <;> simp [h0] at h ⊢
      simp [himp_none tp (SubstInitFinal.find?_sat hf).1 hnb]

private theorem hasBorrowsOf_false_containsRegion_list {tps : List TyParamDecl}
    (himp_none : ∀ tp ∈ tps, tp.noBorrows = true → tp.implicitRegion = none) (r : LLBC.RegionVar) :
    ∀ (ts : GTyList), ts.hasBorrowsOf tps = false → ts.containsRegion tps r = false
  | .nil, _ => rfl
  | .cons t ts, h => by
    simp only [GTyList.hasBorrowsOf, Bool.or_eq_false_iff] at h
    simp [GTyList.containsRegion, hasBorrowsOf_false_containsRegion_ty himp_none r t h.1, hasBorrowsOf_false_containsRegion_list himp_none r ts h.2]

private theorem hasBorrowsOf_false_containsRegion_adt {tps : List TyParamDecl}
    (himp_none : ∀ tp ∈ tps, tp.noBorrows = true → tp.implicitRegion = none) (r : LLBC.RegionVar) :
    ∀ (s : GAdtSpec), s.hasBorrowsOf tps = false → s.containsRegion tps r = false
  | .mk _ args _ _ _ _ _ _ rs _, h => by
    simp only [GAdtSpec.hasBorrowsOf, Bool.or_eq_false_iff] at h
    cases rs with
    | nil => simp only [GAdtSpec.containsRegion, List.contains_nil, Bool.false_or]; exact hasBorrowsOf_false_containsRegion_list himp_none r args h.2
    | cons _ _ => simp at h
end

private theorem projInputGen_hasBorrowsOf_false_nil {tps : List TyParamDecl}
    (himp_none : ∀ tp ∈ tps, tp.noBorrows = true → tp.implicitRegion = none) {r : LLBC.RegionVar} :
    ∀ {v : GVal} {τ : GTy} {vs : List GVal} {m p : List GAbsProj},
      ProjInputGen tps r v τ vs m p → τ.hasBorrowsOf tps = false → vs = [] ∧ m = [] ∧ p = []
  | _, _, _, _, _, .ignore _, _ => ⟨rfl, rfl, rfl⟩
  | _, _, _, _, _, .pair h₀ h₁, h => by
    simp only [GTy.hasBorrowsOf, Bool.or_eq_false_iff] at h
    have r₀ := projInputGen_hasBorrowsOf_false_nil himp_none h₀ h.1
    have r₁ := projInputGen_hasBorrowsOf_false_nil himp_none h₁ h.2
    exact ⟨by simp [r₀.1, r₁.1], by simp [r₀.2.1, r₁.2.1], by simp [r₀.2.2, r₁.2.2]⟩
  | _, _, _, _, _, .sumLeft hi _ _, h => by simp only [GTy.hasBorrowsOf, Bool.or_eq_false_iff] at h; exact projInputGen_hasBorrowsOf_false_nil himp_none hi h.1
  | _, _, _, _, _, .sumRight hi _ _, h => by simp only [GTy.hasBorrowsOf, Bool.or_eq_false_iff] at h; exact projInputGen_hasBorrowsOf_false_nil himp_none hi h.2
  | _, _, _, _, _, .shared _, h | _, _, _, _, _, .mutPlain .., h | _, _, _, _, _, .mutNested .., h => by simp [GTy.hasBorrowsOf] at h
  | _, _, _, _, _, .symProj hreg .., h => by rw [hasBorrowsOf_false_containsRegion_ty himp_none r _ h] at hreg; cases hreg

private theorem projInput_symbolic_ignore (loanOf : LLBCSharp.SymId → LLBC.Loan)
    {tps : List TyParamDecl} {fnRegs : List LLBC.RegionVar} {θ : TySubst}
    (hval : ValidTySubst tps fnRegs θ) (himp_none : ∀ tp ∈ tps, tp.noBorrows = true → tp.implicitRegion = none)
    {Ω : GState} {c r : LLBC.RegionVar} {v : GVal} {τ : GTy} {vs : List GVal} {m p : List GAbsProj}
    (hp : ProjInputGen tps r v τ vs m p) (hnoBor : τ.hasBorrowsOf tps = false) :
    LLBCSharp.ProjInput (substGStateWith true loanOf tps θ Ω) c
      (substGValWith true loanOf θ v) (substGTySym θ τ)
      (vs.map (substGValWith true loanOf θ) ++ absPermProjsExpandVals loanOf tps θ m)
      (absPermProjsExpandProjs tps θ m) ∧
      absPermProjsExpandVals loanOf tps θ p = [] ∧ absPermProjsExpandProjs tps θ p = [] := by
  obtain ⟨hvs, hm, hp'⟩ := projInputGen_hasBorrowsOf_false_nil himp_none hp hnoBor
  have hnb := substGTySym_hasBorrows_false_of_hasBorrowsOf_false hval hnoBor
  have hnc : (substGTySym θ τ).containsRegion c = false := by
    cases hcr : (substGTySym θ τ).containsRegion c
    · rfl
    · rw [SubstInstSig.containsRegion_llbc_iff_mem_allRegions,
        SubstInstSig.symTy_allRegions_eq_nil_of_hasBorrows_false _ hnb] at hcr; cases hcr
  rw [hvs, hm, hp']; exact ⟨.ignore hnc, rfl, rfl⟩

private theorem projInputGen_explicit_epv_nil (loanOf : LLBCSharp.SymId → LLBC.Loan)
    {tps : List TyParamDecl} {fnRegs : List LLBC.RegionVar} {θ : TySubst}
    (hval : ValidTySubst tps fnRegs θ)
    (himp : ∀ tp ∈ tps, tp.noBorrows = false → ∃ r_tp, tp.implicitRegion = some r_tp)
    (himp_none : ∀ tp ∈ tps, tp.noBorrows = true → tp.implicitRegion = none)
    (himp_uniq : ∀ tp ∈ tps, ∀ tp' ∈ tps, tp'.id ≠ tp.id →
      tp.implicitRegion.isSome → tp'.implicitRegion ≠ tp.implicitRegion)
    (hnoImpStatic : tps.all (fun tp => tp.implicitRegion != some LLBCSharp.staticRegion) = true)
    {Ω : GState} {regions : List LLBC.RegionVar} {r : LLBC.RegionVar}
    (hr_exp : SubstInstSig.ExplicitRegScoped tps θ r)
    {allowAny : Bool} {v : GVal} {τ : GTy} {vs : List GVal} {m p : List GAbsProj}
    (hp : ProjInputGen tps r v τ vs m p) (hw : WellTypedArgGen tps Ω regions allowAny v τ)
    (ha : allowAny = false ∨ (substGTySym θ τ).hasBorrows = false)
    (hsh : τ.nestedMutShapeOkGen tps = true)
    (hst : τ.staticShapeOkOf tps = true)
    (hexp : ∀ ρ ∈ τ.allExplicitRegions, SubstInstSig.ExplicitRegScoped tps θ ρ)
    (hregs : ∀ r', τ.containsRegion tps r' = true → r' = LLBCSharp.staticRegion ∨ r' ∈ regions)
    (hcnil : ∀ c' ∈ regions.flatMap (mapRegion tps θ), (substGTySym θ τ).collectNestedOuterRegions c' = []) :
    absPermProjsExpandVals loanOf tps θ m = [] := by
  revert allowAny hw ha hsh hst hexp hregs hcnil
  induction hp with
  | ignore _ | shared _ | mutPlain _ _ => intro _ _ _ _ _ _ _ _; rfl
  | pair h₀ h₁ ih₀ ih₁ =>
    intro _ hw ha hsh hst hexp hregs hcnil
    cases hw with
    | symbolic hnb _ _ _ => rw [(projInputGen_hasBorrowsOf_false_nil himp_none (.pair h₀ h₁) hnb).2.1]; rfl
    | pair w₀ w₁ =>
      simp only [GTy.nestedMutShapeOkGen, GTy.staticShapeOkOf, Bool.and_eq_true] at hsh hst; simp only [GTy.allExplicitRegions, List.mem_append] at hexp
      have ha₀ := ha.imp_right fun hb => (Bool.or_eq_false_iff.mp (by simpa [substGTySym_pair, LLBCSharp.Ty.hasBorrows] using hb)).1
      have ha₁ := ha.imp_right fun hb => (Bool.or_eq_false_iff.mp (by simpa [substGTySym_pair, LLBCSharp.Ty.hasBorrows] using hb)).2
      rw [absPermProjsExpandVals_append, ih₀ w₀ ha₀ hsh.1 hst.1 (fun ρ h => hexp ρ (.inl h)) (fun r' hr' => hregs r' (by simp [GTy.containsRegion, hr']))
          (fun c' hc' => (SubstInstSig.collectNestedOuterRegions_nil_pair_left (by simpa [substGTySym_pair] using hcnil c' hc')).1),
        ih₁ w₁ ha₁ hsh.2 hst.2 (fun ρ h => hexp ρ (.inr h)) (fun r' hr' => hregs r' (by simp [GTy.containsRegion, hr']))
          (fun c' hc' => (SubstInstSig.collectNestedOuterRegions_nil_pair_left (by simpa [substGTySym_pair] using hcnil c' hc')).2)]; rfl
  | sumLeft hinner _ _ ih =>
    intro _ hw ha hsh hst hexp hregs hcnil
    cases hw with
    | symbolic hnb _ _ _ => rw [(projInputGen_hasBorrowsOf_false_nil himp_none (.sumLeft hinner ‹_› ‹_›) hnb).2.1]; rfl
    | sumLeft wi _ =>
      simp only [GTy.nestedMutShapeOkGen, GTy.staticShapeOkOf, Bool.and_eq_true] at hsh hst; simp only [GTy.allExplicitRegions, List.mem_append] at hexp
      exact ih wi (ha.imp_right fun hb => (Bool.or_eq_false_iff.mp (by simpa [substGTySym_sum, LLBCSharp.Ty.hasBorrows] using hb)).1)
        hsh.1 hst.1.2 (fun ρ h => hexp ρ (.inl h)) (fun r' hr' => hregs r' (by simp [GTy.containsRegion, hr']))
        (fun c' hc' => (SubstInstSig.collectNestedOuterRegions_nil_sum_left (by simpa [substGTySym_sum] using hcnil c' hc')).1)
  | sumRight hinner _ _ ih =>
    intro _ hw ha hsh hst hexp hregs hcnil
    cases hw with
    | symbolic hnb _ _ _ => rw [(projInputGen_hasBorrowsOf_false_nil himp_none (.sumRight hinner ‹_› ‹_›) hnb).2.1]; rfl
    | sumRight wi _ =>
      simp only [GTy.nestedMutShapeOkGen, GTy.staticShapeOkOf, Bool.and_eq_true] at hsh hst; simp only [GTy.allExplicitRegions, List.mem_append] at hexp
      exact ih wi (ha.imp_right fun hb => (Bool.or_eq_false_iff.mp (by simpa [substGTySym_sum, LLBCSharp.Ty.hasBorrows] using hb)).2)
        hsh.2 hst.2 (fun ρ h => hexp ρ (.inr h)) (fun r' hr' => hregs r' (by simp [GTy.containsRegion, hr']))
        (fun c' hc' => (SubstInstSig.collectNestedOuterRegions_nil_sum_left (by simpa [substGTySym_sum] using hcnil c' hc')).2)
  | @mutNested _ _ ρ' τ_in _ _ _ hbor hflat hnoSelf _ ih =>
    intro _ hw _ hsh hst hexp hregs hcnil
    cases hw with
    | symbolic hnb _ _ _ => simp [GTy.hasBorrowsOf] at hnb
    | mutPlain _ hnb _ _ _ | staticMut hnb _ _ _ _ _ _ _ _ _ => rw [hbor] at hnb; cases hnb
    | mutNested _ _ _ _ wi =>
      simp only [GTy.nestedMutShapeOkGen] at hsh; simp only [GTy.allExplicitRegions, List.mem_cons] at hexp
      have hst_in : τ_in.staticShapeOkOf tps = true := by
        have hst' := hst; dsimp only [GTy.staticShapeOkOf] at hst'
        split at hst'
        · simp [hbor] at hst'
        · simp only [Bool.and_eq_true] at hst'; exact hst'.2
      have hb_in := hasBorrows_false_of_mutNested_flat hval himp himp_none himp_uniq hnoImpStatic hbor hflat hnoSelf hsh hst
        (hexp ρ' (.inl rfl)) (fun ρ hρ => hexp ρ (.inr hρ)) (fun r' hr' => hregs r' (by simp [GTy.containsRegion, hr'])) (fun c' hc' => by simpa [substGTySym_refMut] using hcnil c' hc')
      by_cases hrr' : r = ρ'
      · subst hrr'; simp [absPermProjsExpandVals]
      · simp only [beq_false_of_ne hrr', Bool.false_eq_true, ↓reduceIte]
        exact ih wi (.inr hb_in) hsh hst_in (fun ρ hρ => hexp ρ (.inr hρ)) (fun r' hr' => hregs r' (by simp [GTy.containsRegion, hr']))
          (fun c' hc' => (SubstInstSig.collectNestedOuterRegions_nil_refMut (by simpa [substGTySym_refMut] using hcnil c' hc')).2)
  | @symProj σ _ τ hreg _ _ _ =>
    intro _ hw ha _ _ _ _ _
    cases hw with
    | symbolic hnb _ _ _ => rw [hasBorrowsOf_false_containsRegion_ty himp_none _ _ hnb] at hreg; cases hreg
    | symProj _ _ _ _ hhead _ _ =>
      have hno : ∀ ρ τ_in, substGTySym θ τ = .refMut ρ τ_in → τ_in.hasBorrows = true := fun ρ τ_in hτ => by
        rcases ha with rfl | hb_false
        · rcases hhead with hfl | hsph | ⟨α, rfl⟩
          · cases hfl
          · have hsph' := SubstInstSig.substGTySym_isSymProjHead (θ := θ) hsph; rw [hτ] at hsph'; simp [LLBCSharp.Ty.isSymProjHead] at hsph'
          · simp only [GTy.containsRegion] at hreg; cases hf : tps.find? (·.id == α) with | none => simp [hf] at hreg | some tp =>
            simp only [hf] at hreg; cases himp_r : tp.implicitRegion with | none => simp [himp_r] at hreg | some r' =>
            simp only [himp_r, beq_iff_eq] at hreg; exact absurd (hreg ▸ himp_r) (hr_exp.1 tp (SubstInitFinal.find?_sat hf).1)
        · rw [hτ] at hb_false; simp [LLBCSharp.Ty.hasBorrows] at hb_false
      exact (absPermProjsExpandVals_proj_other loanOf tps θ σ τ [r] hno).2

theorem projInputGen_subst_expand
    (loanOf : LLBCSharp.SymId → LLBC.Loan)
    {tps : List TyParamDecl} {fnRegs : List LLBC.RegionVar} {θ : TySubst}
    (hval : ValidTySubst tps fnRegs θ)
    (himp : ∀ tp ∈ tps, tp.noBorrows = false → ∃ r_tp, tp.implicitRegion = some r_tp)
    (himp_none : ∀ tp ∈ tps, tp.noBorrows = true → tp.implicitRegion = none)
    (himp_uniq : ∀ tp ∈ tps, ∀ tp' ∈ tps, tp'.id ≠ tp.id →
      tp.implicitRegion.isSome → tp'.implicitRegion ≠ tp.implicitRegion)
    (htp_uniq : ∀ tp₁ ∈ tps, ∀ tp₂ ∈ tps, tp₁.id = tp₂.id → tp₁.implicitRegion = tp₂.implicitRegion)
    (hflat_tvar : ∀ tp ∈ tps, SubstInstSig.flatTvarShapeOk true (LLBCSharp.toSymbolicTy (θ tp.id)) = true)
    (hnoImpStatic : tps.all (fun tp => tp.implicitRegion != some LLBCSharp.staticRegion) = true)
    {sigRegs : List LLBC.RegionVar}
    (hnoStaticReg : sigRegs.contains LLBCSharp.staticRegion = false)
    (hreg_disj : ∀ r ∈ sigRegs, SubstInstSig.ExplicitRegScoped tps θ r)
    {Ω : GState} {regions : List LLBC.RegionVar}
    (hsub_regs : ∀ r, r ∈ sigRegs ++ implicitRegsGen tps ↔ r ∈ regions)
    {r c : LLBC.RegionVar} (hr : r ∈ sigRegs ++ implicitRegsGen tps) (hc : c ∈ mapRegion tps θ r) :
    ∀ {allowAny : Bool} {v : GVal} {τ : GTy} {vs : List GVal} {m p : List GAbsProj},
      ProjInputGen tps r v τ vs m p →
      WellTypedArgGen tps Ω regions allowAny v τ →
      v.noRawPtrRegionsOf tps = true → τ.noRawPtrRegionsOf tps = true →
      τ.nestedMutShapeOkGen tps = true →
      τ.staticShapeOkOf tps = true →
      (∀ ρ ∈ τ.allExplicitRegions, SubstInstSig.ExplicitRegScoped tps θ ρ) →
      (∀ r', τ.containsRegion tps r' = true → r' = LLBCSharp.staticRegion ∨ r' ∈ regions) →
      (∀ c' ∈ regions.flatMap (mapRegion tps θ), (substGTySym θ τ).collectNestedOuterRegions c' = []) →
      (allowAny = false ∨ (substGTySym θ τ).hasBorrows = false) →
      LLBCSharp.ProjInput (substGStateWith true loanOf tps θ Ω) c
        (substGValWith true loanOf θ v) (substGTySym θ τ)
        (vs.map (substGValWith true loanOf θ) ++ absPermProjsExpandVals loanOf tps θ m)
        (absPermProjsExpandProjs tps θ m) ∧
      absPermProjsExpandVals loanOf tps θ p = [] ∧
      absPermProjsExpandProjs tps θ p = [] := by
  have hc_ne_static : c ≠ LLBCSharp.staticRegion := fun heq => by
    subst heq
    dsimp only [mapRegion] at hc
    cases hfind : tps.find? (fun tp => tp.implicitRegion == some r) with
    | some tp =>
      rw [hfind] at hc
      have hcs := (SubstInstSig.containsRegion_llbc_iff_mem_allRegions
        (LLBCSharp.toSymbolicTy (θ tp.id)) LLBCSharp.staticRegion).mpr hc
      rw [hval.not_containsStatic (List.mem_of_find?_eq_some hfind)] at hcs; cases hcs
    | none =>
      rw [hfind, List.mem_singleton] at hc; subst hc
      rcases List.mem_append.mp hr with hr_s | hr_i
      · rw [List.contains_iff_mem.mpr hr_s] at hnoStaticReg; cases hnoStaticReg
      · obtain ⟨tp, htp, _, himp_eq⟩ := SubstInstSig.mem_implicitRegsGen_iff.mp hr_i
        exact (bne_iff_ne.mp (List.all_eq_true.mp hnoImpStatic tp htp)) himp_eq
  intro allowAny v τ vs m p hp hw hnv hnt hsh hst hexp hregs hcnil ha
  revert allowAny hw hnv hnt hsh hst hexp hregs hcnil ha
  induction hp with
  | ignore hnoReg =>
    intro _ _ _ _ hsh _ hexp hregs _ _
    exact ⟨.ignore (containsRegion_false_of_not_mem_regions hval himp himp_none himp_uniq hsh hexp hc hnoReg
      (fun r' hr' hcr' => by
        rcases hregs r' hr' with rfl | hrm
        · rw [SubstInitFinal.mapRegion_static θ hnoImpStatic, List.mem_singleton] at hcr'
          exact absurd hcr' hc_ne_static
        · exact SubstInstSig.mapRegion_inj_of_allRegs hval himp_uniq htp_uniq hreg_disj r'
            ((hsub_regs r').mpr hrm) r hr c hcr' hc)), rfl, rfl⟩
  | @pair v₀ v₁ τ₀ τ₁ vs₀ vs₁ m₀ m₁ p₀ p₁ h₀ h₁ ih₀ ih₁ =>
    intro _ hw hnv hnt hsh hst hexp hregs hcnil ha
    cases hw with
    | symbolic hnb _ _ _ => exact projInput_symbolic_ignore loanOf hval himp_none (.pair h₀ h₁) hnb
    | pair w₀ w₁ =>
      simp only [GVal.noRawPtrRegionsOf, GTy.noRawPtrRegionsOf, GTy.nestedMutShapeOkGen, GTy.staticShapeOkOf, Bool.and_eq_true] at hnv hnt hsh hst
      simp only [GTy.allExplicitRegions, List.mem_append] at hexp
      have ha₀ := ha.imp_right fun hb => (Bool.or_eq_false_iff.mp (by simpa [substGTySym_pair, LLBCSharp.Ty.hasBorrows] using hb)).1
      have ha₁ := ha.imp_right fun hb => (Bool.or_eq_false_iff.mp (by simpa [substGTySym_pair, LLBCSharp.Ty.hasBorrows] using hb)).2
      have r₀ := ih₀ w₀ hnv.1 hnt.1 hsh.1 hst.1 (fun ρ hρ => hexp ρ (.inl hρ)) (fun r' hr' => hregs r' (by simp [GTy.containsRegion, hr']))
        (fun c' hc' => (SubstInstSig.collectNestedOuterRegions_nil_pair_left (by simpa [substGTySym_pair] using hcnil c' hc')).1) ha₀
      have r₁ := ih₁ w₁ hnv.2 hnt.2 hsh.2 hst.2 (fun ρ hρ => hexp ρ (.inr hρ)) (fun r' hr' => hregs r' (by simp [GTy.containsRegion, hr']))
        (fun c' hc' => (SubstInstSig.collectNestedOuterRegions_nil_pair_left (by simpa [substGTySym_pair] using hcnil c' hc')).2) ha₁
      have hp' := LLBCSharp.ProjInput.pair r₀.1 r₁.1
      rw [List.map_append, absPermProjsExpandVals_append, absPermProjsExpandProjs_append]
      refine ⟨?_, by simp [absPermProjsExpandVals_append, r₀.2.1, r₁.2.1], by simp [absPermProjsExpandProjs_append, r₀.2.2, r₁.2.2]⟩
      rcases List.mem_append.mp hr with hr_sig | hr_imp
      · have hm₀ := projInputGen_explicit_epv_nil loanOf hval himp himp_none himp_uniq hnoImpStatic (hreg_disj r hr_sig) h₀ w₀ ha₀ hsh.1 hst.1
          (fun ρ hρ => hexp ρ (.inl hρ)) (fun r' hr' => hregs r' (by simp [GTy.containsRegion, hr']))
          (fun c' hc' => (SubstInstSig.collectNestedOuterRegions_nil_pair_left (by simpa [substGTySym_pair] using hcnil c' hc')).1)
        simpa [substGValWith, hm₀, List.append_assoc] using hp'
      · rw [SubstInstSig.mem_implicitRegsGen_iff] at hr_imp
        rcases hr_imp with ⟨tp, htp, _, himp_r⟩
        have hvs₁ := projInputGen_implicit_vs_nil (fun ρ hρ heq => hρ.1 tp htp (heq ▸ himp_r)) h₁ (fun ρ hρ => hexp ρ (.inr hρ))
        simpa [substGValWith, hvs₁, List.append_assoc] using hp'
  | @sumLeft _ _ τ₀ τ₁ _ _ _ hinner heq₁ hnoMut ih =>
    intro _ hw hnv hnt hsh hst hexp hregs hcnil ha
    cases hw with
    | symbolic hnb _ _ _ => exact projInput_symbolic_ignore loanOf hval himp_none (.sumLeft hinner heq₁ hnoMut) hnb
    | sumLeft winner _ =>
      simp only [GVal.noRawPtrRegionsOf, GTy.noRawPtrRegionsOf, GTy.nestedMutShapeOkGen, GTy.staticShapeOkOf, Bool.and_eq_true] at hnv hnt hsh hst
      simp only [GTy.allExplicitRegions, List.mem_append] at hexp
      have r₀ := ih winner hnv.1 hnt.1 hsh.1 hst.1.2 (fun ρ hρ => hexp ρ (.inl hρ)) (fun r' hr' => hregs r' (by simp [GTy.containsRegion, hr']))
        (fun c' hc' => (SubstInstSig.collectNestedOuterRegions_nil_sum_left (by simpa [substGTySym_sum] using hcnil c' hc')).1)
        (ha.imp_right fun hb => (Bool.or_eq_false_iff.mp (by simpa [substGTySym_sum, LLBCSharp.Ty.hasBorrows] using hb)).1)
      have hnoMut_c := SubstInstSig.hasMutBorrowsInGen_false_imp_giveBack_none hval himp_uniq htp_uniq
        hreg_disj hr hc (.sum τ₀ τ₁) (by simpa using hnoMut) (fun ρ hρ => by simp only [GTy.allExplicitRegions, List.mem_append] at hρ; exact hexp ρ hρ)
      rw [substGTySym_sum] at hnoMut_c
      exact ⟨.sumLeft r₀.1 (eqUpToRegions_substGTySym_of_eqUpToRegions heq₁ θ) hnoMut_c, r₀.2.1, r₀.2.2⟩
  | @sumRight _ _ τ₀ τ₁ _ _ _ hinner heq₀ hnoMut ih =>
    intro _ hw hnv hnt hsh hst hexp hregs hcnil ha
    cases hw with
    | symbolic hnb _ _ _ => exact projInput_symbolic_ignore loanOf hval himp_none (.sumRight hinner heq₀ hnoMut) hnb
    | sumRight winner _ =>
      simp only [GVal.noRawPtrRegionsOf, GTy.noRawPtrRegionsOf, GTy.nestedMutShapeOkGen, GTy.staticShapeOkOf, Bool.and_eq_true] at hnv hnt hsh hst
      simp only [GTy.allExplicitRegions, List.mem_append] at hexp
      have r₁ := ih winner hnv.1 hnt.2 hsh.2 hst.2 (fun ρ hρ => hexp ρ (.inr hρ)) (fun r' hr' => hregs r' (by simp [GTy.containsRegion, hr']))
        (fun c' hc' => (SubstInstSig.collectNestedOuterRegions_nil_sum_left (by simpa [substGTySym_sum] using hcnil c' hc')).2)
        (ha.imp_right fun hb => (Bool.or_eq_false_iff.mp (by simpa [substGTySym_sum, LLBCSharp.Ty.hasBorrows] using hb)).2)
      have hnoMut_c := SubstInstSig.hasMutBorrowsInGen_false_imp_giveBack_none hval himp_uniq htp_uniq
        hreg_disj hr hc (.sum τ₀ τ₁) (by simpa using hnoMut) (fun ρ hρ => by simp only [GTy.allExplicitRegions, List.mem_append] at hρ; exact hexp ρ hρ)
      rw [substGTySym_sum] at hnoMut_c
      exact ⟨.sumRight r₁.1 (eqUpToRegions_substGTySym_of_eqUpToRegions heq₀ θ) hnoMut_c, r₁.2.1, r₁.2.2⟩
  | shared hnoBor =>
    intro _ _ _ _ _ _ hexp _ _ _
    simp only [GTy.allExplicitRegions, List.mem_cons] at hexp
    rw [(hexp r (.inl rfl)).mapRegion_eq, List.mem_singleton] at hc; subst hc
    exact ⟨.shared (substGTySym_hasBorrows_false_of_hasBorrowsOf_false hval hnoBor), rfl, rfl⟩
  | @mutPlain _ v_in _ _ hv =>
    intro _ _ _ _ _ _ hexp _ _ _
    simp only [GTy.allExplicitRegions, List.mem_cons] at hexp
    rw [(hexp r (.inl rfl)).mapRegion_eq, List.mem_singleton] at hc; subst hc
    have hv_plain : (substGValWith true loanOf θ v_in).isPlainVal = true := by
      rw [substGValWith_eq_false_of_isPlain loanOf θ hv]
      exact substGValWith_isPlainVal_of_isPlain false (fun _ => 0) θ hv
    exact ⟨.mut (SubstInstSig.isPlainVal_imp_hasNoBorrows _ hv_plain), rfl, rfl⟩
  | @mutNested _ v_in ρ' τ_in _ _ _ hbor hflat hnoSelf hinner _ =>
    intro _ hw hnv hnt hsh hst hexp hregs hcnil _
    cases hw with
    | symbolic hnb _ _ _ => simp [GTy.hasBorrowsOf] at hnb
    | mutPlain _ hnb _ _ _ | staticMut hnb _ _ _ _ _ _ _ _ _ => rw [hbor] at hnb; cases hnb
    | mutNested hmem_ρ' _ _ _ wi =>
      simp only [GVal.noRawPtrRegionsOf, GTy.noRawPtrRegionsOf, GTy.nestedMutShapeOkGen] at hnv hnt hsh
      simp only [GTy.allExplicitRegions, List.mem_cons] at hexp
      have hρ' := hexp ρ' (.inl rfl)
      have hb_false := hasBorrows_false_of_mutNested_flat hval himp himp_none himp_uniq hnoImpStatic hbor hflat hnoSelf hsh hst
        hρ' (fun ρ hρ => hexp ρ (.inr hρ)) (fun r' hr' => hregs r' (by simp [GTy.containsRegion, hr']))
        (fun c' hc' => by simpa [substGTySym_refMut] using hcnil c' hc')
      have hp' := wellTypedArgGen_hasBorrows_false_plain_expand loanOf hval wi hnv hnt hb_false
      have hv_nb := SubstInstSig.isPlainVal_imp_hasNoBorrows _ hp'.2.1
      by_cases hrr' : r = ρ'
      · subst hrr'; rw [hρ'.mapRegion_eq, List.mem_singleton] at hc; subst hc
        simp only [beq_self_eq_true, ↓reduceIte, bne_self_eq_false, Bool.false_and,
          Bool.false_eq_true, List.map_cons, List.map_nil, absPermProjsExpandVals, absPermProjsExpandProjs]
        exact ⟨by simpa [substGValWith, substGTySym_refMut] using LLBCSharp.ProjInput.mut hv_nb, rfl, rfl⟩
      · have hne_c : c ≠ ρ' := fun heq => hrr' (SubstInstSig.mapRegion_inj_of_allRegs hval himp_uniq htp_uniq hreg_disj
          r hr ρ' ((hsub_regs ρ').mpr hmem_ρ') c hc
          (by rw [hρ'.mapRegion_eq, heq]; exact .head _))
        have hc_in_f : (substGTySym θ τ_in).containsRegion c = false := by
          cases hc_in : (substGTySym θ τ_in).containsRegion c
          · rfl
          · rw [SubstInstSig.containsRegion_llbc_iff_mem_allRegions,
              SubstInstSig.symTy_allRegions_eq_nil_of_hasBorrows_false _ hb_false] at hc_in; cases hc_in
        have hnoReg_in : τ_in.containsRegion tps r = false := by
          cases hc_g : τ_in.containsRegion tps r
          · rfl
          · exfalso
            have hc_c : (substGTySym θ τ_in).containsRegion c = true := by
              rw [SubstInstSig.substGTySym_containsRegion_iff hval himp himp_none himp_uniq hsh
                (fun ρ hρ => (hexp ρ (.inr hρ)).1) c]; exact ⟨r, hc_g, hc⟩
            rw [hc_in_f] at hc_c; cases hc_c
        have ri := projInputGen_containsRegion_false hinner hnoReg_in
        have hnc : (substGTySym θ (.refMut ρ' τ_in)).containsRegion c = false := by
          simp [substGTySym_refMut, LLBCSharp.Ty.containsRegion, beq_false_of_ne hne_c, hc_in_f]
        simp only [beq_false_of_ne hrr', Bool.false_eq_true, ↓reduceIte, hnoReg_in, Bool.and_false]
        rw [ri.1, ri.2.1]
        exact ⟨.ignore hnc, by simp [absPermProjsExpandVals], by simp [absPermProjsExpandProjs]⟩
  | @symProj σ τ_sv τ hreg hflat hnoRefInRef heq =>
    intro _ hw _ hnt hsh _ hexp _ _ ha
    cases hw with
    | symbolic hnb _ _ _ => rw [hasBorrowsOf_false_containsRegion_ty himp_none _ _ hnb] at hreg; cases hreg
    | symProj _ _ _ _ hhead _ _ =>
      have hmap := SubstInstSig.mapRegion_mem_allRegs hval hc
      have hc_reg : (substGTySym θ τ).containsRegion c = true := by
        rw [SubstInstSig.substGTySym_containsRegion_iff hval himp himp_none himp_uniq hsh
          (fun ρ hρ => (hexp ρ hρ).1) c]; exact ⟨r, hreg, hc⟩
      have hb_τ : (substGTySym θ τ).hasBorrows = true := by
        cases hb : (substGTySym θ τ).hasBorrows
        · rw [SubstInstSig.containsRegion_llbc_iff_mem_allRegions,
            SubstInstSig.symTy_allRegions_eq_nil_of_hasBorrows_false _ hb] at hc_reg; cases hc_reg
        · rfl
      have heq' := eqUpToRegions_substGTySym_of_eqUpToRegions heq θ
      have hnr' := substGTySym_noRawPtrRegions hval τ hnt
      by_cases hrm : ∃ ρ τ_in, substGTySym θ τ = .refMut ρ τ_in ∧ τ_in.hasBorrows = false
      · rcases hrm with ⟨ρ, τ_in, hτ, hnb_in⟩
        have hcρ : c = ρ := by
          rw [hτ] at hc_reg; simp only [LLBCSharp.Ty.containsRegion, Bool.or_eq_true, beq_iff_eq] at hc_reg
          rcases hc_reg with rfl | hc_in
          · rfl
          · rw [SubstInstSig.containsRegion_llbc_iff_mem_allRegions,
              SubstInstSig.symTy_allRegions_eq_nil_of_hasBorrows_false _ hnb_in] at hc_in; cases hc_in
        subst hcρ
        obtain ⟨ρ_sv, htsv⟩ := symTy_refMut_of_eqUpToRegions heq' hτ hnb_in (hτ ▸ hnr')
        have hep_v := (absPermProjsExpandVals_proj_refMut loanOf tps θ σ τ [r] (by simp [hmap]) hτ hnb_in).2
        have hep_p := (absPermProjsExpandProjs_proj_refMut tps θ σ τ [r] (by simp [hmap]) hτ hnb_in).2
        simp only [substGValWith, htsv, hnb_in, hτ, hep_v, hep_p, Bool.not_false, ↓reduceIte, List.map_nil, List.nil_append]
        exact ⟨by simpa using LLBCSharp.ProjInput.mut (v := .sym σ τ_in) (τ := τ_in) rfl, rfl, rfl⟩
      · have hno : ∀ ρ τ_in, substGTySym θ τ = .refMut ρ τ_in → τ_in.hasBorrows = true := fun ρ τ_in hτ => by
          cases hb : τ_in.hasBorrows; exact absurd ⟨ρ, τ_in, hτ, hb⟩ hrm; rfl
        have hep_v := (absPermProjsExpandVals_proj_other loanOf tps θ σ τ [r] hno).2
        have hep_p := (absPermProjsExpandProjs_proj_other tps θ σ τ [r] (by simp [hmap]) hno).2
        have hflat' := SubstInstSig.substGTySym_flatMut_of_flatMutGen hval hflat
        have hnoRef' := SubstInstSig.substGTySym_noRefInRef_of_noRefInRefGen hval hnoRefInRef
        have hhead' : (substGTySym θ τ).isSymProjHead = true := by
          rcases ha with rfl | hb_false
          · rcases hhead with hfl | hsph | ⟨α, rfl⟩
            · cases hfl
            · exact SubstInstSig.substGTySym_isSymProjHead hsph
            · cases hf : tps.find? (·.id == α) with
              | none => simp [GTy.containsRegion, hf] at hreg
              | some tp =>
                have hsat := SubstInitFinal.find?_sat hf
                rw [show (GTy.tvar α) = .tvar tp.id from congrArg GTy.tvar (beq_iff_eq.mp hsat.2).symm] at hb_τ hrm ⊢
                exact tvar_isSymProjHead_of_nonRefMut hflat_tvar hsat.1 hb_τ hrm
          · rw [hb_false] at hb_τ; cases hb_τ
        have hbor_sv := (SubstInstSig.symTy_hasBorrows_of_eqUpToRegions heq').trans hb_τ
        dsimp only [substGValWith]
        cases hsv : substGTySym θ τ_sv with
        | refMut _ _ =>
          rw [hsv] at heq'
          cases hτ : substGTySym θ τ with
          | refMut ρ τ_in =>
            have h1 := hno _ _ hτ; rw [hτ] at hflat'
            simp only [LLBCSharp.Ty.flatMut, Bool.not_eq_true'] at hflat'; rw [h1] at hflat'; cases hflat'
          | _ => rw [hτ] at heq'; cases heq'
        | _ =>
          rw [hsv] at hbor_sv heq'
          simp only [hep_v, hep_p, List.flatMap_cons, List.flatMap_nil, List.append_nil, hmap, List.map_nil, hbor_sv, ↓reduceIte]
          exact ⟨LLBCSharp.ProjInput.symProj hc_reg hflat' heq' hhead' hnoRef', rfl, rfl⟩

private theorem projInputsGen_implicit_vs_nil {tps : List TyParamDecl} {r : LLBC.RegionVar}
    (hr_imp : ∀ ρ, SubstInstSig.ExplicitRegScoped tps θ ρ → ρ ≠ r) :
    ∀ {vs : List GVal} {τs : List GTy} {vs_out : List GVal} {m p : List GAbsProj},
      ProjInputsGen tps r vs τs vs_out m p →
      (∀ τ ∈ τs, ∀ ρ ∈ τ.allExplicitRegions, SubstInstSig.ExplicitRegScoped tps θ ρ) →
      vs_out = []
  | _, _, _, _, _, .nil, _ => rfl
  | _, _, _, _, _, .cons hh ht, hexp => by
    have h1 := projInputGen_implicit_vs_nil hr_imp hh (hexp _ List.mem_cons_self)
    have h2 := projInputsGen_implicit_vs_nil hr_imp ht (fun τ hτ => hexp τ (List.mem_cons_of_mem _ hτ))
    simp [h1, h2]

theorem projInputsGen_subst_expand
    (loanOf : LLBCSharp.SymId → LLBC.Loan)
    {tps : List TyParamDecl} {fnRegs : List LLBC.RegionVar} {θ : TySubst}
    (hval : ValidTySubst tps fnRegs θ)
    (himp : ∀ tp ∈ tps, tp.noBorrows = false → ∃ r_tp, tp.implicitRegion = some r_tp)
    (himp_none : ∀ tp ∈ tps, tp.noBorrows = true → tp.implicitRegion = none)
    (himp_uniq : ∀ tp ∈ tps, ∀ tp' ∈ tps, tp'.id ≠ tp.id →
      tp.implicitRegion.isSome → tp'.implicitRegion ≠ tp.implicitRegion)
    (htp_uniq : ∀ tp₁ ∈ tps, ∀ tp₂ ∈ tps, tp₁.id = tp₂.id → tp₁.implicitRegion = tp₂.implicitRegion)
    (hflat_tvar : ∀ tp ∈ tps, SubstInstSig.flatTvarShapeOk true (LLBCSharp.toSymbolicTy (θ tp.id)) = true)
    (hnoImpStatic : tps.all (fun tp => tp.implicitRegion != some LLBCSharp.staticRegion) = true)
    {sigRegs : List LLBC.RegionVar}
    (hnoStaticReg : sigRegs.contains LLBCSharp.staticRegion = false)
    (hreg_disj : ∀ r ∈ sigRegs, SubstInstSig.ExplicitRegScoped tps θ r)
    {Ω : GState} {regions : List LLBC.RegionVar}
    (hsub_regs : ∀ r, r ∈ sigRegs ++ implicitRegsGen tps ↔ r ∈ regions)
    {r c : LLBC.RegionVar} (hr : r ∈ sigRegs ++ implicitRegsGen tps) (hc : c ∈ mapRegion tps θ r) :
    ∀ {vs : List GVal} {τs : List GTy} {vs_out : List GVal} {ms ps : List GAbsProj},
      ProjInputsGen tps r vs τs vs_out ms ps →
      WellTypedArgsGen tps Ω regions vs τs →
      (∀ v ∈ vs, v.noRawPtrRegionsOf tps = true) →
      (∀ τ ∈ τs, τ.noRawPtrRegionsOf tps = true) →
      (∀ τ ∈ τs, τ.nestedMutShapeOkGen tps = true) →
      (∀ τ ∈ τs, τ.staticShapeOkOf tps = true) →
      (∀ τ ∈ τs, ∀ ρ ∈ τ.allExplicitRegions, SubstInstSig.ExplicitRegScoped tps θ ρ) →
      (∀ τ ∈ τs, ∀ r', τ.containsRegion tps r' = true → r' = LLBCSharp.staticRegion ∨ r' ∈ regions) →
      (∀ τ ∈ τs, ∀ c' ∈ regions.flatMap (mapRegion tps θ), (substGTySym θ τ).collectNestedOuterRegions c' = []) →
      LLBCSharp.ProjInputs (substGStateWith true loanOf tps θ Ω) c
        (vs.map (substGValWith true loanOf θ)) (τs.map (substGTySym θ))
        (vs_out.map (substGValWith true loanOf θ) ++ absPermProjsExpandVals loanOf tps θ ms)
        (absPermProjsExpandProjs tps θ ms) ∧
      absPermProjsExpandVals loanOf tps θ ps = [] ∧
      absPermProjsExpandProjs tps θ ps = [] := by
  intro vs τs vs_out ms ps hps
  induction hps with
  | nil => intro _ _ _ _ _ _ _ _; exact ⟨.nil, rfl, rfl⟩
  | @cons v _ τ _ _ _ _ _ _ _ hh ht ih =>
    intro hws hnv hnt hsh hst hexp hregs hcnil
    cases hws with
    | cons wh wt =>
      have rh := projInputGen_subst_expand loanOf hval himp himp_none himp_uniq htp_uniq hflat_tvar hnoImpStatic
        hnoStaticReg hreg_disj hsub_regs hr hc hh wh (hnv v List.mem_cons_self) (hnt τ List.mem_cons_self)
        (hsh τ List.mem_cons_self) (hst τ List.mem_cons_self) (hexp τ List.mem_cons_self) (hregs τ List.mem_cons_self)
        (hcnil τ List.mem_cons_self) (Or.inl rfl)
      have rt := ih wt (fun x hx => hnv x (List.mem_cons_of_mem _ hx))
        (fun x hx => hnt x (List.mem_cons_of_mem _ hx)) (fun x hx => hsh x (List.mem_cons_of_mem _ hx))
        (fun x hx => hst x (List.mem_cons_of_mem _ hx)) (fun x hx => hexp x (List.mem_cons_of_mem _ hx))
        (fun x hx => hregs x (List.mem_cons_of_mem _ hx)) (fun x hx => hcnil x (List.mem_cons_of_mem _ hx))
      have hc_app := LLBCSharp.ProjInputs.cons rh.1 rt.1
      rw [List.map_append, absPermProjsExpandVals_append, absPermProjsExpandProjs_append]
      refine ⟨?_, by simp [absPermProjsExpandVals_append, rh.2.1, rt.2.1],
        by simp [absPermProjsExpandProjs_append, rh.2.2, rt.2.2]⟩
      rcases List.mem_append.mp hr with hr_sig | hr_imp
      · have hm₀ := projInputGen_explicit_epv_nil loanOf hval himp himp_none himp_uniq hnoImpStatic
          (hreg_disj r hr_sig) hh wh (Or.inl rfl) (hsh τ List.mem_cons_self) (hst τ List.mem_cons_self)
          (hexp τ List.mem_cons_self) (hregs τ List.mem_cons_self) (hcnil τ List.mem_cons_self)
        simpa [hm₀, List.append_assoc] using hc_app
      · rw [SubstInstSig.mem_implicitRegsGen_iff] at hr_imp
        rcases hr_imp with ⟨tp, htp, _, himp_r⟩
        have hvt_nil := projInputsGen_implicit_vs_nil
          (fun ρ hρ heq => hρ.1 tp htp (heq ▸ himp_r)) ht (fun x hx => hexp x (List.mem_cons_of_mem _ hx))
        simpa [hvt_nil, List.append_assoc] using hc_app

private theorem substGValWith_symB_hasBorrows_false (expandRefMut : Bool)
    (loanOf : LLBCSharp.SymId → LLBC.Loan) (θ : TySubst) (σ : LLBCSharp.SymId) {τ : GTy}
    (hb : (substGTySym θ τ).hasBorrows = false) :
    substGValWith expandRefMut loanOf θ (.symB σ τ) = .sym σ (substGTySym θ τ) := by
  dsimp only [substGValWith]
  cases expandRefMut
  · simp [hb]
  · cases hτ : substGTySym θ τ <;> simp [hτ] at hb ⊢
    all_goals first | rfl | (rw [hb]; rfl) | simp_all [LLBCSharp.Ty.hasBorrows]

private theorem substGValWith_symB_nonRefMut (loanOf : LLBCSharp.SymId → LLBC.Loan)
    (θ : TySubst) (σ : LLBCSharp.SymId) {τ : GTy}
    (hb : (substGTySym θ τ).hasBorrows = true)
    (hnot : ∀ ρ τ_in, substGTySym θ τ ≠ .refMut ρ τ_in) :
    substGValWith true loanOf θ (.symB σ τ) = .symB σ (substGTySym θ τ) := by
  cases hτ : substGTySym θ τ with
  | refMut ρ τ_in => exact absurd hτ (hnot ρ τ_in)
  | _ => dsimp only [substGValWith]; rw [hτ] at hb ⊢; simp [hb]

private theorem flatTvarShapeOk_isSymProjHead_of_nonRefMut {τ : LLBCSharp.Ty}
    (hft : SubstInstSig.flatTvarShapeOk true τ = true)
    (hb : τ.hasBorrows = true) (hnot : ∀ ρ τ_in, τ ≠ .refMut ρ τ_in) :
    τ.isSymProjHead = true := by
  cases τ with
  | refMut ρ τ_in => exact absurd rfl (hnot ρ τ_in)
  | _ => simp_all [SubstInstSig.flatTvarShapeOk, LLBCSharp.Ty.hasBorrows, LLBCSharp.Ty.isSymProjHead]

private theorem projOutputGen_freshSym_of_containsSym {tps : List TyParamDecl} {Ω : GState} :
    ∀ {τ : GTy} {v : GVal} {A : LLBC.RegionVar → List GVal × List GAbsProj}
      {P M : LLBC.RegionVar → List GAbsProj},
      ProjOutputGen tps Ω τ v A P M →
      (∀ σ, v.containsSym σ = true → Ω.FreshSym σ) ∧
      (∀ r σ, (A r).1.any (GVal.containsSym σ) = true → Ω.FreshSym σ) ∧
      (∀ r σ, (A r).2.any (GAbsProj.containsSym σ) = true → Ω.FreshSym σ) ∧
      (∀ r σ, (P r).any (GAbsProj.containsSym σ) = true → Ω.FreshSym σ) ∧
      (∀ r σ, (M r).any (GAbsProj.containsSym σ) = true → Ω.FreshSym σ)
  | _, _, _, _, _, .symbolic _ hfs =>
    ⟨fun _ h => by simp only [GVal.containsSym, beq_iff_eq] at h; exact h ▸ hfs,
     fun _ _ h => by simp at h, fun _ _ h => by simp at h, fun _ _ h => by simp at h, fun _ _ h => by simp at h⟩
  | _, _, _, _, _, .pair h0 h1 _ =>
    have i0 := projOutputGen_freshSym_of_containsSym h0; have i1 := projOutputGen_freshSym_of_containsSym h1
    ⟨fun σ h => (Bool.or_eq_true _ _ |>.mp (by simpa [GVal.containsSym] using h)).elim (i0.1 σ) (i1.1 σ),
     fun r σ h => (Bool.or_eq_true _ _ |>.mp (by simpa [List.any_append] using h)).elim (i0.2.1 r σ) (i1.2.1 r σ),
     fun r σ h => (Bool.or_eq_true _ _ |>.mp (by simpa [List.any_append] using h)).elim (i0.2.2.1 r σ) (i1.2.2.1 r σ),
     fun r σ h => (Bool.or_eq_true _ _ |>.mp (by simpa [List.any_append] using h)).elim (i0.2.2.2.1 r σ) (i1.2.2.2.1 r σ),
     fun r σ h => (Bool.or_eq_true _ _ |>.mp (by simpa [List.any_append] using h)).elim (i0.2.2.2.2 r σ) (i1.2.2.2.2 r σ)⟩
  | _, _, _, _, _, .shared _ hfs _ =>
    ⟨fun _ h => by simp [GVal.containsSym] at h, fun r σ h => by dsimp only at h; split at h <;> simp_all [GVal.containsSym], fun _ _ h => by simp at h, fun _ _ h => by simp at h, fun _ _ h => by simp at h⟩
  | _, _, _, _, _, .mutPlain _ hfs _ =>
    ⟨fun _ h => by simp only [GVal.containsSym, beq_iff_eq] at h; exact h ▸ hfs, fun r _ h => by dsimp only at h; split at h <;> simp_all [GVal.containsSym], fun _ _ h => by simp at h, fun _ _ h => by simp at h, fun _ _ h => by simp at h⟩
  | _, _, _, _, _, .mutNestedTvar _ _ _ _ hfs _ =>
    ⟨fun _ h => by simp only [GVal.containsSym, beq_iff_eq] at h; exact h ▸ hfs, fun r _ h => by dsimp only at h; split at h <;> simp_all [GVal.containsSym],
     fun _ _ h => by simp at h, fun _ _ h => by dsimp only at h; split at h <;> simp_all [GAbsProj.containsSym], fun r σ h => by dsimp only at h; split at h <;> simp_all [GAbsProj.containsSym]⟩
  | _, _, _, _, _, .symProjTvar _ _ _ hfs =>
    ⟨fun _ h => by simp only [GVal.containsSym, beq_iff_eq] at h; exact h ▸ hfs, fun _ _ h => by simp at h, fun _ _ h => by simp at h, fun _ _ h => by simp at h,
     fun r σ h => by dsimp only at h; split at h <;> simp_all [GAbsProj.containsSym]⟩
  | _, _, _, _, _, .symProjAdt _ _ hfs =>
    ⟨fun _ h => by simp only [GVal.containsSym, beq_iff_eq] at h; exact h ▸ hfs, fun _ _ h => by simp at h, fun _ _ h => by dsimp only at h; split at h <;> simp_all [GAbsProj.containsSym],
     fun _ _ h => by simp at h, fun _ _ h => by simp at h⟩

private theorem projOutputGen_A1_mem_explicit {tps : List TyParamDecl} {Ω : GState} :
    ∀ {τ : GTy} {v : GVal} {A : LLBC.RegionVar → List GVal × List GAbsProj} {P M : LLBC.RegionVar → List GAbsProj} {r : LLBC.RegionVar},
      ProjOutputGen tps Ω τ v A P M → (A r).1 ≠ [] → r ∈ τ.allExplicitRegions
  | _, _, _, _, _, _, .symbolic _ _, h | _, _, _, _, _, _, .symProjTvar _ _ _ _, h | _, _, _, _, _, _, .symProjAdt _ _ _, h => by simp at h
  | _, _, _, _, _, _, .pair h0 h1 _, h => by
    simp only [GTy.allExplicitRegions, List.mem_append]; obtain ⟨x, hx⟩ := List.exists_mem_of_ne_nil _ h
    exact (List.mem_append.mp hx).elim (fun hx => .inl (projOutputGen_A1_mem_explicit h0 (List.ne_nil_of_mem hx))) (fun hx => .inr (projOutputGen_A1_mem_explicit h1 (List.ne_nil_of_mem hx)))
  | .ref ρ _, _, _, _, _, r, .shared _ _ _, h | .refMut ρ _, _, _, _, _, r, .mutPlain _ _ _, h | .refMut ρ _, _, _, _, _, r, .mutNestedTvar _ _ _ _ _ _, h => by
    by_cases hr : r = ρ; subst hr; exact .head _; simp [beq_false_of_ne hr] at h

private theorem projOutputGen_epv_A2_nil (loanOf : LLBCSharp.SymId → LLBC.Loan) {tps : List TyParamDecl} {θ : TySubst} {Ω : GState} :
    ∀ {τ : GTy} {v : GVal} {A : LLBC.RegionVar → List GVal × List GAbsProj} {P M : LLBC.RegionVar → List GAbsProj} (r : LLBC.RegionVar),
      ProjOutputGen tps Ω τ v A P M → absPermProjsExpandVals loanOf tps θ (A r).2 = []
  | _, _, _, _, _, _, .symbolic _ _ | _, _, _, _, _, _, .shared _ _ _ | _, _, _, _, _, _, .mutPlain _ _ _ | _, _, _, _, _, _, .mutNestedTvar _ _ _ _ _ _ | _, _, _, _, _, _, .symProjTvar _ _ _ _ => rfl
  | _, _, _, _, _, r, .pair h0 h1 _ => by simp [absPermProjsExpandVals_append, projOutputGen_epv_A2_nil loanOf r h0, projOutputGen_epv_A2_nil loanOf r h1]
  | _, _, _, _, _, _, .symProjAdt _ _ _ => by dsimp only; split <;> simp [absPermProjsExpandVals, substGTySym, substGTy, LLBCSharp.toSymbolicTy]

private theorem absPermProjsExpandVals_containsLoan_imp (loanOf : LLBCSharp.SymId → LLBC.Loan) (tps : List TyParamDecl) (θ : TySubst) {ps : List GAbsProj} {ℓ : LLBC.Loan} :
    (absPermProjsExpandVals loanOf tps θ ps).any (LLBCSharp.Val.containsLoan ℓ) = true → ∃ σ, ps.any (GAbsProj.containsSym σ) = true ∧ loanOf σ = ℓ := by
  intro h; rcases List.any_eq_true.mp h with ⟨v, hv, hvl⟩; rw [absPermProjsExpandVals, List.mem_filterMap] at hv; rcases hv with ⟨p, hp, hopt⟩
  cases p with
  | projBorrows σ τ _ | projLoans σ τ _ =>
    dsimp only at hopt; cases hτ : substGTySym θ τ with
    | refMut _ _ => rw [hτ] at hopt; dsimp only at hopt; split at hopt; injection hopt with hveq; subst hveq; simp only [LLBCSharp.Val.containsLoan, Bool.or_false, beq_iff_eq] at hvl; exact ⟨σ, List.any_eq_true.mpr ⟨_, hp, by simp [GAbsProj.containsSym]⟩, hvl.symm⟩; cases hopt
    | _ => rw [hτ] at hopt; cases hopt
  | pendingProjBorrows _ _ _ | pendingProjLoans _ _ _ => cases hopt

private theorem absPermProjsExpandVals_containsSym_false (loanOf : LLBCSharp.SymId → LLBC.Loan) (tps : List TyParamDecl) (θ : TySubst) (ps : List GAbsProj) (σ : LLBCSharp.SymId) :
    (absPermProjsExpandVals loanOf tps θ ps).any (LLBCSharp.Val.containsSym σ) = false := by
  rw [Bool.eq_false_iff, ne_eq, List.any_eq_true]; rintro ⟨v, hv, hvs⟩; rw [absPermProjsExpandVals, List.mem_filterMap] at hv; rcases hv with ⟨p, _, hopt⟩
  cases p with
  | projBorrows _ τ _ | projLoans _ τ _ =>
    dsimp only at hopt; cases hτ : substGTySym θ τ with
    | refMut _ _ => rw [hτ] at hopt; dsimp only at hopt; split at hopt; injection hopt with hveq; subst hveq; simp [LLBCSharp.Val.containsSym] at hvs; cases hopt
    | _ => rw [hτ] at hopt; cases hopt
  | pendingProjBorrows _ _ _ | pendingProjLoans _ _ _ => cases hopt

private theorem absPermProjsExpandProjs_contains_imp (tps : List TyParamDecl) (θ : TySubst) {ps : List GAbsProj} :
    (∀ {ℓ}, (absPermProjsExpandProjs tps θ ps).any (LLBCSharp.AbsProj.containsLoan ℓ) = true → ps.any (GAbsProj.containsLoan ℓ) = true) ∧
    (∀ {σ}, (absPermProjsExpandProjs tps θ ps).any (LLBCSharp.AbsProj.containsSym σ) = true → ps.any (GAbsProj.containsSym σ) = true) := by
  have hof : ∀ {p q}, (match p with
      | .projBorrows _ τ R | .projLoans _ τ R =>
        match substGTySym θ τ with | .refMut _ τ_in => if !(R.flatMap (mapRegion tps θ)).isEmpty && !τ_in.hasBorrows then none else substGAbsProj? tps θ p | _ => substGAbsProj? tps θ p
      | _ => substGAbsProj? tps θ p) = some q → substGAbsProj? tps θ p = some q := fun {p q} hopt => by
    cases p with
    | projBorrows _ τ _ | projLoans _ τ _ =>
      dsimp only at hopt
      cases hτ : substGTySym θ τ with
      | refMut _ _ => rw [hτ] at hopt; dsimp only at hopt; split at hopt <;> first | cases hopt | exact hopt
      | _ => rw [hτ] at hopt; exact hopt
    | pendingProjBorrows _ _ _ | pendingProjLoans _ _ _ => exact hopt
  have hsq : ∀ {p q σ}, substGAbsProj? tps θ p = some q → q.containsSym σ = p.containsSym σ := fun {p q σ} h => by
    cases p <;> dsimp only [substGAbsProj?] at h <;> split at h <;> simp at h <;> subst h <;> rfl
  refine ⟨fun h => ?_, fun h => ?_⟩
  · rcases List.any_eq_true.mp h with ⟨q, hq, hqc⟩; rw [absPermProjsExpandProjs, List.mem_filterMap] at hq; rcases hq with ⟨p, hp, hopt⟩
    exact List.any_eq_true.mpr ⟨p, hp, (SubstInitFinal.containsLoan_substGAbsProj? (hof hopt)).symm.trans hqc⟩
  · rcases List.any_eq_true.mp h with ⟨q, hq, hqc⟩; rw [absPermProjsExpandProjs, List.mem_filterMap] at hq; rcases hq with ⟨p, hp, hopt⟩
    exact List.any_eq_true.mpr ⟨p, hp, (hsq (hof hopt)).symm.trans hqc⟩

private theorem absMap_expand_contains_props (loanOf : LLBCSharp.SymId → LLBC.Loan) {tps : List TyParamDecl} {θ : TySubst} {allRegs : List LLBC.RegionVar}
    {A : LLBC.RegionVar → List GVal × List GAbsProj} {P M : LLBC.RegionVar → List GAbsProj} {Ac : LLBC.RegionVar → List LLBCSharp.Val × List LLBCSharp.AbsProj}
    (hm : ∀ r c, r ∈ allRegs → c ∈ mapRegion tps θ r →
      (Ac c).1 = (A r).1.map (substGValWith true loanOf θ) ++ absPermProjsExpandVals loanOf tps θ (M r) ∧
      (Ac c).2 = absPermProjsExpandProjs tps θ ((A r).2 ++ M r))
    (hzero : ∀ c, c ∉ allRegs.flatMap (mapRegion tps θ) → Ac c = ([], [])) :
    (∀ σ, LLBCSharp.AbsMap.containsSym Ac σ → GAbsMap.containsSym A P M σ) ∧
    (∀ ℓ, LLBCSharp.AbsMap.containsLoan Ac ℓ →
      (∃ r, (A r).1.any (GVal.containsLoan ℓ) = true ∨ (A r).2.any (GAbsProj.containsLoan ℓ) = true ∨ (M r).any (GAbsProj.containsLoan ℓ) = true) ∨
      ∃ σ, GAbsMap.containsSym A P M σ ∧ loanOf σ = ℓ) := by
  refine ⟨fun σ ⟨c, h⟩ => ?_, fun ℓ ⟨c, h⟩ => ?_⟩
  · by_cases hcm : c ∈ allRegs.flatMap (mapRegion tps θ)
    · rcases List.mem_flatMap.mp hcm with ⟨r, hr, hc⟩; rcases h with ⟨v, hv, hvs⟩ | ⟨q, hq, hqs⟩
      · rw [(hm r c hr hc).1, List.mem_append] at hv; rcases hv with hv | hv
        · rcases List.mem_map.mp hv with ⟨v₀, hv₀, rfl⟩; rw [SubstInitFinal.containsSym_substGValWith] at hvs; exact ⟨r, .inl (List.any_eq_true.mpr ⟨v₀, hv₀, hvs⟩)⟩
        · have hf := absPermProjsExpandVals_containsSym_false loanOf tps θ (M r) σ; rw [Bool.eq_false_iff, ne_eq, List.any_eq_true] at hf; exact absurd ⟨v, hv, hvs⟩ hf
      · have hsy := (absPermProjsExpandProjs_contains_imp tps θ).2 (by rw [← (hm r c hr hc).2]; exact List.any_eq_true.mpr ⟨q, hq, hqs⟩)
        rw [List.any_append, Bool.or_eq_true] at hsy; exact ⟨r, hsy.elim (fun h => .inr (.inl h)) (fun h => .inr (.inr (.inr h)))⟩
    · rcases h with ⟨_, hv, _⟩ | ⟨_, hq, _⟩ <;> rw [hzero c hcm] at * <;> cases ‹_ ∈ []›
  · by_cases hcm : c ∈ allRegs.flatMap (mapRegion tps θ)
    · rcases List.mem_flatMap.mp hcm with ⟨r, hr, hc⟩; rcases h with ⟨v, hv, hvl⟩ | ⟨q, hq, hql⟩
      · rw [(hm r c hr hc).1, List.mem_append] at hv; rcases hv with hv | hv
        · rcases List.mem_map.mp hv with ⟨v₀, hv₀, rfl⟩
          rcases SubstInitFinal.containsLoan_substGValWith_imp true loanOf θ ℓ hvl with hl | ⟨_, σ, hs, hσ⟩
          · exact .inl ⟨r, .inl (List.any_eq_true.mpr ⟨v₀, hv₀, hl⟩)⟩
          · exact .inr ⟨σ, ⟨r, .inl (List.any_eq_true.mpr ⟨v₀, hv₀, hs⟩)⟩, hσ⟩
        · obtain ⟨σ, hs, hσ⟩ := absPermProjsExpandVals_containsLoan_imp loanOf tps θ (List.any_eq_true.mpr ⟨v, hv, hvl⟩); exact .inr ⟨σ, ⟨r, .inr (.inr (.inr hs))⟩, hσ⟩
      · have hl := (absPermProjsExpandProjs_contains_imp tps θ).1 (by rw [← (hm r c hr hc).2]; exact List.any_eq_true.mpr ⟨q, hq, hql⟩)
        rw [List.any_append, Bool.or_eq_true] at hl; exact .inl ⟨r, hl.elim (fun h => .inr (.inl h)) (fun h => .inr (.inr h))⟩
    · rcases h with ⟨_, hv, _⟩ | ⟨_, hq, _⟩ <;> rw [hzero c hcm] at * <;> cases ‹_ ∈ []›

private theorem disjProjOutput_expand (loanOf : LLBCSharp.SymId → LLBC.Loan) {θ : TySubst} (hinj : Function.Injective loanOf)
    {v₀ v₁ : GVal} {A₀ A₁ : LLBC.RegionVar → List GVal × List GAbsProj} {P₀ P₁ M₀ M₁ : LLBC.RegionVar → List GAbsProj}
    {Ac₀ Ac₁ : LLBC.RegionVar → List LLBCSharp.Val × List LLBCSharp.AbsProj} (hdisj : DisjProjOutputGen v₀ A₀ P₀ M₀ v₁ A₁ P₁ M₁)
    (hno₀ : ∀ σ ℓ, (v₀.containsLoan ℓ = true ∨ ∃ r, (A₀ r).1.any (GVal.containsLoan ℓ) = true ∨ (A₀ r).2.any (GAbsProj.containsLoan ℓ) = true ∨ (M₀ r).any (GAbsProj.containsLoan ℓ) = true) → loanOf σ ≠ ℓ)
    (hno₁ : ∀ σ ℓ, (v₁.containsLoan ℓ = true ∨ ∃ r, (A₁ r).1.any (GVal.containsLoan ℓ) = true ∨ (A₁ r).2.any (GAbsProj.containsLoan ℓ) = true ∨ (M₁ r).any (GAbsProj.containsLoan ℓ) = true) → loanOf σ ≠ ℓ)
    (h0_sym : ∀ σ, LLBCSharp.AbsMap.containsSym Ac₀ σ → GAbsMap.containsSym A₀ P₀ M₀ σ)
    (h0_loan : ∀ ℓ, LLBCSharp.AbsMap.containsLoan Ac₀ ℓ → (∃ r, (A₀ r).1.any (GVal.containsLoan ℓ) = true ∨ (A₀ r).2.any (GAbsProj.containsLoan ℓ) = true ∨ (M₀ r).any (GAbsProj.containsLoan ℓ) = true) ∨ ∃ σ, GAbsMap.containsSym A₀ P₀ M₀ σ ∧ loanOf σ = ℓ)
    (h1_sym : ∀ σ, LLBCSharp.AbsMap.containsSym Ac₁ σ → GAbsMap.containsSym A₁ P₁ M₁ σ)
    (h1_loan : ∀ ℓ, LLBCSharp.AbsMap.containsLoan Ac₁ ℓ → (∃ r, (A₁ r).1.any (GVal.containsLoan ℓ) = true ∨ (A₁ r).2.any (GAbsProj.containsLoan ℓ) = true ∨ (M₁ r).any (GAbsProj.containsLoan ℓ) = true) ∨ ∃ σ, GAbsMap.containsSym A₁ P₁ M₁ σ ∧ loanOf σ = ℓ) :
    LLBCSharp.DisjProjOutput (substGValWith true loanOf θ v₀) Ac₀ (substGValWith true loanOf θ v₁) Ac₁ := by
  have toMap : ∀ {A : LLBC.RegionVar → List GVal × List GAbsProj} {P M : LLBC.RegionVar → List GAbsProj} {ℓ},
      (∃ r, (A r).1.any (GVal.containsLoan ℓ) = true ∨ (A r).2.any (GAbsProj.containsLoan ℓ) = true ∨ (M r).any (GAbsProj.containsLoan ℓ) = true) → GAbsMap.containsLoan A P M ℓ :=
    fun ⟨r, h⟩ => ⟨r, h.elim .inl (fun h => h.elim (fun h => .inr (.inl h)) (fun h => .inr (.inr (.inr h))))⟩
  refine ⟨fun σ h => ?_, fun ℓ h => ?_⟩
  · have hd := hdisj.2 σ (h.elim (fun hv => Or.inl (by rwa [SubstInitFinal.containsSym_substGValWith] at hv)) (fun ha => Or.inr (h0_sym σ ha)))
    refine ⟨?_, fun ha1 => hd.2 (h1_sym σ ha1)⟩
    cases hv1 : (substGValWith true loanOf θ v₁).containsSym σ; rfl; rw [SubstInitFinal.containsSym_substGValWith] at hv1; simp [hd.1] at hv1
  · have h_or : (v₀.containsLoan ℓ = true ∨ ∃ r, (A₀ r).1.any (GVal.containsLoan ℓ) = true ∨ (A₀ r).2.any (GAbsProj.containsLoan ℓ) = true ∨ (M₀ r).any (GAbsProj.containsLoan ℓ) = true) ∨
        (∃ σ, (v₀.containsSym σ = true ∨ GAbsMap.containsSym A₀ P₀ M₀ σ) ∧ loanOf σ = ℓ) := by
      rcases h with hv | ha
      · rcases SubstInitFinal.containsLoan_substGValWith_imp true loanOf θ ℓ hv with hl | ⟨_, σ, hs, hσ⟩; exact .inl (.inl hl); exact .inr ⟨σ, .inl hs, hσ⟩
      · exact (h0_loan ℓ ha).elim (fun hr => .inl (.inr hr)) (fun ⟨σ, hs, hσ⟩ => .inr ⟨σ, .inr hs, hσ⟩)
    rcases h_or with h_ex | ⟨σ, hsy, hσℓ⟩
    · have hd := hdisj.1 ℓ (h_ex.elim .inl (fun hr => .inr (toMap hr)))
      refine ⟨?_, fun ha1 => (h1_loan ℓ ha1).elim (fun hr => hd.2 (toMap hr)) (fun ⟨σ, _, hσℓ⟩ => hno₀ σ ℓ h_ex hσℓ)⟩
      cases hv1 : (substGValWith true loanOf θ v₁).containsLoan ℓ; rfl
      rcases SubstInitFinal.containsLoan_substGValWith_imp true loanOf θ ℓ hv1 with hl | ⟨_, σ, _, hσℓ⟩
      · exact absurd hl (by simp [hd.1])
      · exact absurd hσℓ (hno₀ σ ℓ h_ex)
    · have hd := hdisj.2 σ hsy
      refine ⟨?_, fun ha1 => (h1_loan ℓ ha1).elim (fun hr => hno₁ σ ℓ (.inr hr) hσℓ) (fun ⟨σ', hs', hσ'⟩ => by have heq := hinj (hσ'.trans hσℓ.symm); subst heq; exact hd.2 hs')⟩
      cases hv1 : (substGValWith true loanOf θ v₁).containsLoan ℓ; rfl
      rcases SubstInitFinal.containsLoan_substGValWith_imp true loanOf θ ℓ hv1 with hl | ⟨_, σ', hs', hσ'⟩
      · exact absurd hσℓ (hno₁ σ ℓ (.inl hl))
      · have heq := hinj (hσ'.trans hσℓ.symm); subst heq; exact absurd hs' (by simp [hd.1])

private theorem tvar_hb_false_of_nested_nil
    {tps : List TyParamDecl} {fnRegs : List LLBC.RegionVar} {θ : TySubst}
    (hval : ValidTySubst tps fnRegs θ)
    (himp_uniq : ∀ tp ∈ tps, ∀ tp' ∈ tps, tp'.id ≠ tp.id →
      tp.implicitRegion.isSome → tp'.implicitRegion ≠ tp.implicitRegion)
    {sigRegs : List LLBC.RegionVar} {tp : TyParamDecl} {r_tp ρ : LLBC.RegionVar}
    (htp : tp ∈ tps) (hnb : tp.noBorrows = false) (himp_r : tp.implicitRegion = some r_tp)
    (hρ : SubstInstSig.ExplicitRegScoped tps θ ρ)
    (hcnil : ∀ c ∈ (sigRegs ++ implicitRegsGen tps).flatMap (mapRegion tps θ),
      (LLBCSharp.Ty.refMut ρ (substGTySym θ (.tvar tp.id))).collectNestedOuterRegions c = []) :
    (substGTySym θ (.tvar tp.id)).hasBorrows = false := by
  have hflat' := (hval tp htp).2.1
  cases hb : (substGTySym θ (.tvar tp.id)).hasBorrows
  · rfl
  · exfalso
    rcases List.exists_cons_of_ne_nil (SubstInstSig.symTy_allRegions_ne_nil_of_hasBorrows_true _ hb) with ⟨c, _, hcs⟩
    have hc_all : c ∈ (substGTySym θ (.tvar tp.id)).allRegions := hcs ▸ .head _
    have hc_map : c ∈ mapRegion tps θ r_tp := by
      rw [SubstInstSig.mapRegion_of_tvar himp_uniq htp himp_r]
      simpa [substGTySym, substGTy, SubstInstSig.toSymbolicTy_allRegions_eq_llbc] using hc_all
    have hrt_mem : r_tp ∈ sigRegs ++ implicitRegsGen tps :=
      List.mem_append_right _ (SubstInstSig.mem_implicitRegsGen_iff.mpr ⟨tp, htp, hnb, himp_r⟩)
    have hrel := (SubstInstSig.collectNestedOuterRegions_nil_refMut
      (hcnil c (List.mem_flatMap.mpr ⟨r_tp, hrt_mem, hc_map⟩))).1
    have hne_ρ : ρ ≠ c := fun h => by
      subst h; exact absurd (by simpa [substGTySym, substGTy, SubstInstSig.toSymbolicTy_allRegions_eq_llbc] using hc_all) (hρ.2 tp htp)
    have hcr : (substGTySym θ (.tvar tp.id)).containsRegion c = true :=
      (SubstInstSig.containsRegion_llbc_iff_mem_allRegions _ c).mpr hc_all
    rw [hrel hne_ρ hb hflat'] at hcr; cases hcr

theorem projOutputGen_subst_expand
    (loanOf : LLBCSharp.SymId → LLBC.Loan)
    {tps : List TyParamDecl} {fnRegs : List LLBC.RegionVar} {θ : TySubst}
    (hval : ValidTySubst tps fnRegs θ)
    (himp : ∀ tp ∈ tps, tp.noBorrows = false → ∃ r_tp, tp.implicitRegion = some r_tp)
    (himp_none : ∀ tp ∈ tps, tp.noBorrows = true → tp.implicitRegion = none)
    (himp_uniq : ∀ tp ∈ tps, ∀ tp' ∈ tps, tp'.id ≠ tp.id →
      tp.implicitRegion.isSome → tp'.implicitRegion ≠ tp.implicitRegion)
    (htp_uniq : ∀ tp₁ ∈ tps, ∀ tp₂ ∈ tps, tp₁.id = tp₂.id → tp₁.implicitRegion = tp₂.implicitRegion)
    (hflat_tvar : ∀ tp ∈ tps, SubstInstSig.flatTvarShapeOk true (LLBCSharp.toSymbolicTy (θ tp.id)) = true)
    (hinj : Function.Injective loanOf)
    {sigRegs : List LLBC.RegionVar}
    (hreg_disj : ∀ r ∈ sigRegs, SubstInstSig.ExplicitRegScoped tps θ r)
    {Ω : GState} :
    ∀ {τ : GTy} {v : GVal} {A : LLBC.RegionVar → List GVal × List GAbsProj}
      {P M : LLBC.RegionVar → List GAbsProj},
      ProjOutputGen tps Ω τ v A P M →
      τ.nestedMutShapeOkGen tps = true →
      (∀ ρ ∈ τ.allExplicitRegions, SubstInstSig.ExplicitRegScoped tps θ ρ) →
      (∀ r', τ.containsRegion tps r' = true → r' ∈ sigRegs ++ implicitRegsGen tps) →
      (∀ c ∈ (sigRegs ++ implicitRegsGen tps).flatMap (mapRegion tps θ),
        (substGTySym θ τ).collectNestedOuterRegions c = []) →
      (∀ σ, Ω.FreshLoan (loanOf σ)) →
      (∀ σ ℓ, (v.containsLoan ℓ = true ∨ ∃ r,
        (A r).1.any (GVal.containsLoan ℓ) = true ∨
        (A r).2.any (GAbsProj.containsLoan ℓ) = true ∨
        (M r).any (GAbsProj.containsLoan ℓ) = true) → loanOf σ ≠ ℓ) →
      ∃ Ac : LLBC.RegionVar → List LLBCSharp.Val × List LLBCSharp.AbsProj,
        LLBCSharp.ProjOutput (substGStateWith true loanOf tps θ Ω) (substGTySym θ τ)
          (substGValWith true loanOf θ v) Ac ∧
        (∀ r c, r ∈ sigRegs ++ implicitRegsGen tps → c ∈ mapRegion tps θ r →
          (Ac c).1 = (A r).1.map (substGValWith true loanOf θ) ++ absPermProjsExpandVals loanOf tps θ (M r) ∧
          (Ac c).2 = absPermProjsExpandProjs tps θ ((A r).2 ++ M r)) ∧
        (∀ r, mapRegion tps θ r = [] →
          (A r).1 = [] ∧ absPermProjsExpandVals loanOf tps θ (M r) = [] ∧
          absPermProjsExpandProjs tps θ (A r).2 = [] ∧ absPermProjsExpandProjs tps θ (M r) = []) ∧
        (∀ c, c ∉ (sigRegs ++ implicitRegsGen tps).flatMap (mapRegion tps θ) → Ac c = ([], []))
  | _, _, _, _, _, .symbolic hnoBor hfs, _, _, _, _, _, _ =>
    ⟨_, .symbolic (substGTySym_hasBorrows_false_of_hasBorrowsOf_false hval hnoBor)
      (SubstInitFinal.freshSym_substGStateWith true loanOf tps θ hfs),
      (fun _ _ _ _ => ⟨rfl, rfl⟩), (fun _ _ => ⟨rfl, rfl, rfl, rfl⟩), (fun _ _ => rfl)⟩
  | _, _, _, _, _, .pair (v₀ := v₀) (v₁ := v₁) (A₀ := A₀) (A₁ := A₁) (P₀ := P₀) (P₁ := P₁) (M₀ := M₀) (M₁ := M₁) h0 h1 hdisj, hsh, hexp, hregs, hcnil, hfl, hno => by
    simp only [GTy.nestedMutShapeOkGen, Bool.and_eq_true] at hsh; simp only [GTy.allExplicitRegions, List.mem_append] at hexp
    have hno0 : ∀ σ ℓ, (v₀.containsLoan ℓ = true ∨ ∃ r, (A₀ r).1.any (GVal.containsLoan ℓ) = true ∨ (A₀ r).2.any (GAbsProj.containsLoan ℓ) = true ∨ (M₀ r).any (GAbsProj.containsLoan ℓ) = true) → loanOf σ ≠ ℓ :=
      fun σ ℓ hl => hno σ ℓ (hl.elim (fun h => .inl (by simp [GVal.containsLoan, h])) fun ⟨r, hr⟩ => .inr ⟨r, hr.elim (fun h => .inl (by simp [h])) (fun hr => hr.elim (fun h => .inr (.inl (by simp [h]))) (fun h => .inr (.inr (by simp [h]))))⟩)
    have hno1 : ∀ σ ℓ, (v₁.containsLoan ℓ = true ∨ ∃ r, (A₁ r).1.any (GVal.containsLoan ℓ) = true ∨ (A₁ r).2.any (GAbsProj.containsLoan ℓ) = true ∨ (M₁ r).any (GAbsProj.containsLoan ℓ) = true) → loanOf σ ≠ ℓ :=
      fun σ ℓ hl => hno σ ℓ (hl.elim (fun h => .inl (by simp [GVal.containsLoan, h])) fun ⟨r, hr⟩ => .inr ⟨r, hr.elim (fun h => .inl (by simp [h])) (fun hr => hr.elim (fun h => .inr (.inl (by simp [h]))) (fun h => .inr (.inr (by simp [h]))))⟩)
    obtain ⟨Ac0, hp0, hm0, hn0, hz0⟩ := projOutputGen_subst_expand loanOf hval himp himp_none himp_uniq htp_uniq hflat_tvar hinj hreg_disj h0 hsh.1 (fun ρ hρ => hexp ρ (.inl hρ)) (fun r' hr' => hregs r' (by simp [GTy.containsRegion, hr']))
      (fun c hc => (SubstInstSig.collectNestedOuterRegions_nil_pair_left (by simpa [substGTySym_pair] using hcnil c hc)).1) hfl hno0
    obtain ⟨Ac1, hp1, hm1, hn1, hz1⟩ := projOutputGen_subst_expand loanOf hval himp himp_none himp_uniq htp_uniq hflat_tvar hinj hreg_disj h1 hsh.2 (fun ρ hρ => hexp ρ (.inr hρ)) (fun r' hr' => hregs r' (by simp [GTy.containsRegion, hr']))
      (fun c hc => (SubstInstSig.collectNestedOuterRegions_nil_pair_left (by simpa [substGTySym_pair] using hcnil c hc)).2) hfl hno1
    have hc0 := absMap_expand_contains_props loanOf (P := P₀) hm0 hz0; have hc1 := absMap_expand_contains_props loanOf (P := P₁) hm1 hz1
    refine ⟨_, .pair hp0 hp1 (disjProjOutput_expand loanOf (θ := θ) hinj hdisj hno0 hno1 hc0.1 hc0.2 hc1.1 hc1.2), ?_, ?_, fun c hc => by simp [hz0 c hc, hz1 c hc]⟩
    · intro r c hr hc; have e0 := hm0 r c hr hc; have e1 := hm1 r c hr hc
      simp only [List.map_append, absPermProjsExpandVals_append, absPermProjsExpandProjs_append, e0.1, e0.2, e1.1, e1.2]
      by_cases hM0 : M₀ r = []
      · simp [hM0, absPermProjsExpandVals, absPermProjsExpandProjs, List.append_assoc]
      · obtain ⟨tp, htp, _, himp_r⟩ := SubstInstSig.projOutputGen_M_mem_implicit h0 hM0
        have hA1₁ : (A₁ r).1 = [] := Classical.byContradiction fun hne => (hexp r (.inr (projOutputGen_A1_mem_explicit h1 hne))).1 tp htp himp_r
        have hA1₂ : (A₁ r).2 = [] := Classical.byContradiction fun hne => (hexp r (.inr (SubstInstSig.projOutputGen_A2_mem_explicit h1 hne))).1 tp htp himp_r
        simp [hA1₁, hA1₂, absPermProjsExpandVals, absPermProjsExpandProjs, List.append_assoc]
    · intro r hr; have e0 := hn0 r hr; have e1 := hn1 r hr
      simp [absPermProjsExpandVals_append, absPermProjsExpandProjs_append, e0.1, e0.2.1, e0.2.2.1, e0.2.2.2, e1.1, e1.2.1, e1.2.2.1, e1.2.2.2]
  | .ref ρ τ₀, _, _, _, _, .shared (σ := σ) (ℓ := ℓ) hnoBor hfs hfl', _, hexp, hregs, _, _, hno => by
    have hnb' := substGTySym_hasBorrows_false_of_hasBorrowsOf_false hval hnoBor; have hfnt := SubstInstSig.llbcHasBorrows_false_imp_flat_noRef_noTop hnb'
    have hfs' := SubstInitFinal.freshSym_substGStateWith true loanOf tps θ hfs
    have hfl'' := SubstInitFinal.freshLoan_substGStateWith true loanOf tps θ hfl' (fun _ σ' _ heq => absurd heq (hno σ' ℓ (.inl (by simp [GVal.containsLoan]))))
    have hρ := hexp ρ List.mem_cons_self
    have hρ_in : ρ ∈ (sigRegs ++ implicitRegsGen tps).flatMap (mapRegion tps θ) := List.mem_flatMap.mpr ⟨ρ, hregs ρ (by simp [GTy.containsRegion]), by rw [hρ.mapRegion_eq]; simp⟩
    refine ⟨_, .shared hfnt.1 hfs' hfl'' hfnt.2.1 hfnt.2.2, ?_, ?_, fun c hc => by have hne : c ≠ ρ := fun h' => hc (h' ▸ hρ_in); simp [hne]⟩
    · intro r c hr hc
      have hiff : c = ρ ↔ r = ρ := ⟨fun h' => SubstInstSig.mapRegion_explicit_eq_of_mem himp_uniq hreg_disj hρ hr (h' ▸ hc), fun h' => by rw [h', hρ.mapRegion_eq, List.mem_singleton] at hc; exact hc⟩
      by_cases hcr : c = ρ
      · have hnb'' : (LLBCSharp.toSymbolicTy (substGTy θ τ₀)).hasBorrows = false := hnb'
        exact ⟨by simp [hcr, hiff.mp hcr, absPermProjsExpandVals, substGValWith, substGTySym, LLBCSharp.Val.mkSym, hnb''], rfl⟩
      · have hrn : r ≠ ρ := fun h => hcr (hiff.mpr h); exact ⟨by simp [hcr, hrn, absPermProjsExpandVals], rfl⟩
    · intro r hr; have hne : r ≠ ρ := fun h' => by rw [h', hρ.mapRegion_eq] at hr; cases hr
      simp [hne, absPermProjsExpandVals, absPermProjsExpandProjs]
  | .refMut ρ _, _, _, _, _, .mutPlain (σ := σ) (ℓ := ℓ) hnoBor hfs hfl', _, hexp, hregs, _, _, hno => by
    have hnb' := substGTySym_hasBorrows_false_of_hasBorrowsOf_false hval hnoBor; have hfs' := SubstInitFinal.freshSym_substGStateWith true loanOf tps θ hfs
    have hfl'' := SubstInitFinal.freshLoan_substGStateWith true loanOf tps θ hfl' (fun _ σ' _ heq => absurd heq (hno σ' ℓ (.inl (by simp [GVal.containsLoan]))))
    have hρ := hexp ρ List.mem_cons_self
    have hρ_in : ρ ∈ (sigRegs ++ implicitRegsGen tps).flatMap (mapRegion tps θ) := List.mem_flatMap.mpr ⟨ρ, hregs ρ (by simp [GTy.containsRegion]), by rw [hρ.mapRegion_eq]; simp⟩
    refine ⟨_, .mut hnb' hfs' hfl'', ?_, ?_, fun c hc => by have hne : c ≠ ρ := fun h' => hc (h' ▸ hρ_in); simp [hne]⟩
    · intro r c hr hc
      have hiff : c = ρ ↔ r = ρ := ⟨fun h' => SubstInstSig.mapRegion_explicit_eq_of_mem himp_uniq hreg_disj hρ hr (h' ▸ hc), fun h' => by rw [h', hρ.mapRegion_eq, List.mem_singleton] at hc; exact hc⟩
      by_cases hcr : c = ρ; exact ⟨by simp [hcr, hiff.mp hcr, absPermProjsExpandVals, substGValWith, substGTySym], rfl⟩
      have hrn : r ≠ ρ := fun h => hcr (hiff.mpr h); exact ⟨by simp [hcr, hrn, absPermProjsExpandVals], rfl⟩
    · intro r hr; have hne : r ≠ ρ := fun h' => by rw [h', hρ.mapRegion_eq] at hr; cases hr
      simp [hne, absPermProjsExpandVals, absPermProjsExpandProjs]
  | .refMut ρ _, _, _, _, _, .mutNestedTvar (tp := tp) (r_tp := r_tp) (ℓ := ℓ) (σ := σ) htp hnb himp_r hnoSelf hfs hfl', _, hexp, hregs, hcnil, _, hno => by
    have hfs' := SubstInitFinal.freshSym_substGStateWith true loanOf tps θ hfs
    have hfl'' := SubstInitFinal.freshLoan_substGStateWith true loanOf tps θ hfl' (fun _ σ' _ heq => absurd heq (hno σ' ℓ (.inl (by simp [GVal.containsLoan]))))
    have hρ := hexp ρ List.mem_cons_self
    have hb_false := tvar_hb_false_of_nested_nil hval himp_uniq htp hnb himp_r hρ (fun c hc => by simpa [substGTySym_refMut] using hcnil c hc)
    have hm_tvar : mapRegion tps θ r_tp = [] := by
      rw [SubstInstSig.mapRegion_of_tvar himp_uniq htp himp_r]; simpa [substGTySym, substGTy, SubstInstSig.toSymbolicTy_allRegions_eq_llbc] using SubstInstSig.symTy_allRegions_eq_nil_of_hasBorrows_false _ hb_false
    have hρ_in : ρ ∈ (sigRegs ++ implicitRegsGen tps).flatMap (mapRegion tps θ) := List.mem_flatMap.mpr ⟨ρ, hregs ρ (by simp [GTy.containsRegion]), by rw [hρ.mapRegion_eq]; simp⟩
    have hv_eq : substGValWith true loanOf θ (.borrowMut ℓ (.symB σ (.tvar tp.id))) = .borrowMut ℓ (.sym σ (substGTySym θ (.tvar tp.id))) :=
      substGValWith_symB_hasBorrows_false true loanOf θ σ hb_false ▸ rfl
    rw [hv_eq]; refine ⟨_, .mut hb_false hfs' hfl'', ?_, ?_, fun c hc => by have hne : c ≠ ρ := fun h' => hc (h' ▸ hρ_in); simp [hne]⟩
    · intro r c hr hc
      have hiff : c = ρ ↔ r = ρ := ⟨fun h' => SubstInstSig.mapRegion_explicit_eq_of_mem himp_uniq hreg_disj hρ hr (h' ▸ hc), fun h' => by rw [h', hρ.mapRegion_eq, List.mem_singleton] at hc; exact hc⟩
      have hnr_tp : r ≠ r_tp := fun h' => by rw [h', hm_tvar] at hc; cases hc
      refine ⟨?_, by simp [beq_false_of_ne hnr_tp, absPermProjsExpandProjs]⟩
      by_cases hcr : c = ρ; · simp [hcr, hiff.mp hcr, absPermProjsExpandVals, substGValWith, substGTySym]; exact fun h => absurd h hnoSelf.symm
      · have hrn : r ≠ ρ := fun h => hcr (hiff.mpr h); simp [hcr, hrn, beq_false_of_ne hnr_tp, absPermProjsExpandVals]
    · intro r hr; have hne_ρ : r ≠ ρ := fun h' => by rw [h', hρ.mapRegion_eq] at hr; cases hr
      by_cases hrt : r = r_tp
      · subst hrt; refine ⟨by simp [hne_ρ], ?_, rfl, ?_⟩ <;> simp [absPermProjsExpandVals, absPermProjsExpandProjs, substGAbsProj?] <;> cases substGTySym θ (.tvar tp.id) <;> simp [hm_tvar]
      · simp [hne_ρ, hrt, absPermProjsExpandVals, absPermProjsExpandProjs]
  | _, _, _, _, _, .symProjTvar (tp := tp) (r_tp := r_tp) (σ := σ) htp hnb himp_r hfs, _, _, _, _, hfl, _ => by
    have hfs' := SubstInitFinal.freshSym_substGStateWith true loanOf tps θ hfs
    have hr_tp_mem : r_tp ∈ sigRegs ++ implicitRegsGen tps := List.mem_append_right _ (SubstInstSig.mem_implicitRegsGen_iff.mpr ⟨tp, htp, hnb, himp_r⟩)
    cases hb : (substGTySym θ (.tvar tp.id)).hasBorrows with
    | false =>
      have hm_tvar : mapRegion tps θ r_tp = [] := by
        rw [SubstInstSig.mapRegion_of_tvar himp_uniq htp himp_r]; simpa [substGTySym, substGTy, SubstInstSig.toSymbolicTy_allRegions_eq_llbc] using SubstInstSig.symTy_allRegions_eq_nil_of_hasBorrows_false _ hb
      rw [substGValWith_symB_hasBorrows_false true loanOf θ σ hb]; refine ⟨_, .symbolic hb hfs', ?_, ?_, fun _ _ => rfl⟩
      · intro r c _ hc; have hnr_tp : r ≠ r_tp := fun h' => by rw [h', hm_tvar] at hc; cases hc
        simp [hnr_tp, absPermProjsExpandVals, absPermProjsExpandProjs]
      · intro r _; by_cases hrt : r = r_tp
        · subst hrt; refine ⟨rfl, ?_, rfl, ?_⟩ <;> simp [absPermProjsExpandVals, absPermProjsExpandProjs, substGAbsProj?] <;> cases substGTySym θ (.tvar tp.id) <;> simp [hm_tvar]
        · simp [hrt, absPermProjsExpandVals, absPermProjsExpandProjs]
    | true =>
      have hflat' := (hval tp htp).2.1; have hnoRef' := (hval tp htp).1; have hlen_le := (hval tp htp).2.2.2.2.1
      obtain ⟨c_tp, hc_tp_eq⟩ : ∃ c_tp, mapRegion tps θ r_tp = [c_tp] := by
        rw [SubstInstSig.mapRegion_of_tvar himp_uniq htp himp_r]
        have hne_nil := SubstInstSig.symTy_allRegions_ne_nil_of_hasBorrows_true _ hb
        cases hregs_eq : (substGTySym θ (.tvar tp.id)).allRegions with
        | nil => exfalso; exact hne_nil (by simpa [substGTySym, substGTy, SubstInstSig.toSymbolicTy_allRegions_eq_llbc] using hregs_eq)
        | cons a l => cases l with | nil => exact ⟨a, by simp⟩ | cons _ _ =>
          have : (LLBCSharp.toSymbolicTy (θ tp.id)).allRegions.length ≥ 2 := by
            have hlen : (substGTySym θ (.tvar tp.id)).allRegions.length ≥ 2 := by rw [hregs_eq]; simp
            simpa [substGTySym, substGTy, SubstInstSig.toSymbolicTy_allRegions_eq_llbc] using hlen
          omega
      have hc_tp_mem : c_tp ∈ mapRegion tps θ r_tp := hc_tp_eq ▸ .head _; have hc_tp_in := List.mem_flatMap.mpr ⟨r_tp, hr_tp_mem, hc_tp_mem⟩
      have hcr_in_iff : ∀ c', (substGTySym θ (.tvar tp.id)).containsRegion c' = true ↔ c' = c_tp := fun c' => by
        rw [SubstInstSig.containsRegion_llbc_iff_mem_allRegions]
        have heq_reg : (substGTySym θ (.tvar tp.id)).allRegions = [c_tp] := by rw [SubstInstSig.mapRegion_of_tvar himp_uniq htp himp_r] at hc_tp_eq; simpa [substGTySym, substGTy, SubstInstSig.toSymbolicTy_allRegions_eq_llbc] using hc_tp_eq
        rw [heq_reg, List.mem_singleton]
      have hft := hflat_tvar tp htp
      by_cases hrm : ∃ ρ_r τ_in, substGTySym θ (.tvar tp.id) = .refMut ρ_r τ_in
      · rcases hrm with ⟨ρ_r, τ_in, hτ⟩
        have hft' : τ_in.hasBorrows = false := by have h0 : SubstInstSig.flatTvarShapeOk true (.refMut ρ_r τ_in) = true := hτ ▸ hft; simpa [SubstInstSig.flatTvarShapeOk, LLBCSharp.Ty.hasBorrows, LLBCSharp.Ty.isSymProjHead] using h0
        have hρ_eq : ρ_r = c_tp := (hcr_in_iff ρ_r).mp (by simp [hτ, LLBCSharp.Ty.containsRegion]); subst hρ_eq
        have hfln := SubstInitFinal.freshLoan_substGStateWith true loanOf tps θ (hfl σ) (fun _ σ' hsym heq => absurd (hinj heq) (fun h => by subst h; rw [hfs] at hsym; cases hsym))
        rw [hτ, show substGValWith true loanOf θ (.symB σ (.tvar tp.id)) = .borrowMut (loanOf σ) (.sym σ τ_in) by dsimp only [substGValWith]; rw [hτ]; simp [hft']]
        refine ⟨_, .mut hft' hfs' hfln, ?_, ?_, fun c hc => by have hne : c ≠ ρ_r := fun h' => hc (h' ▸ hc_tp_in); simp [hne]⟩
        · intro r c hr hc
          have hiff_tp : c = ρ_r ↔ r = r_tp := ⟨fun h' => SubstInstSig.mapRegion_inj_of_allRegs hval himp_uniq htp_uniq hreg_disj r hr r_tp hr_tp_mem c hc (h' ▸ hc_tp_mem), fun h' => by rw [h', hc_tp_eq, List.mem_singleton] at hc; exact hc⟩
          by_cases hct : c = ρ_r; · simp [hct, hiff_tp.mp hct, absPermProjsExpandVals, absPermProjsExpandProjs, hτ, hc_tp_eq, hft']
          · have hrr : r ≠ r_tp := fun h' => hct (hiff_tp.mpr h'); simp [hct, beq_false_of_ne hrr, absPermProjsExpandVals, absPermProjsExpandProjs]
        · intro r hr; have hne_tp : r ≠ r_tp := fun h' => by rw [h', hc_tp_eq] at hr; cases hr
          simp [hne_tp, absPermProjsExpandVals, absPermProjsExpandProjs]
      · have hnot_rm : ∀ ρ_r τ_in, substGTySym θ (.tvar tp.id) ≠ .refMut ρ_r τ_in := fun ρ_r τ_in h => hrm ⟨ρ_r, τ_in, h⟩
        rw [substGValWith_symB_nonRefMut loanOf θ σ hb hnot_rm]
        refine ⟨_, .symProj hb hflat' hfs' (flatTvarShapeOk_isSymProjHead_of_nonRefMut hft hb hnot_rm) hnoRef', ?_, ?_,
          fun c hc => by simp [Bool.eq_false_iff.mpr fun h' => hc (((hcr_in_iff c).mp h') ▸ hc_tp_in)]⟩
        · intro r c hr hc
          have hiff_tp : c = c_tp ↔ r = r_tp := ⟨fun h' => SubstInstSig.mapRegion_inj_of_allRegs hval himp_uniq htp_uniq hreg_disj r hr r_tp hr_tp_mem c hc (h' ▸ hc_tp_mem), fun h' => by rw [h', hc_tp_eq, List.mem_singleton] at hc; exact hc⟩
          by_cases hct : c = c_tp
          · have hc_in : (substGTySym θ (.tvar tp.id)).containsRegion c = true := (hcr_in_iff c).mpr hct
            simp only [hiff_tp.mp hct, beq_self_eq_true, ↓reduceIte, hc_in, List.map_nil, List.nil_append]
            refine ⟨?_, ?_⟩
            · dsimp only [absPermProjsExpandVals, List.filterMap_cons, List.filterMap_nil]; cases hτ' : substGTySym θ (.tvar tp.id) with | refMut ρ_r τ_in => exact absurd hτ' (hnot_rm ρ_r τ_in) | _ => rfl
            · dsimp only [absPermProjsExpandProjs, List.filterMap_cons, List.filterMap_nil]; cases hτ' : substGTySym θ (.tvar tp.id) with | refMut ρ_r τ_in => exact absurd hτ' (hnot_rm ρ_r τ_in) | _ => simp [substGAbsProj?, hc_tp_eq, hτ'.symm, hct]
          · have hrr : r ≠ r_tp := fun h' => hct (hiff_tp.mpr h')
            have hc_in : (substGTySym θ (.tvar tp.id)).containsRegion c = false := Bool.eq_false_iff.mpr fun h' => hct ((hcr_in_iff c).mp h')
            simp [hc_in, hrr, absPermProjsExpandVals, absPermProjsExpandProjs]
        · intro r hr; have hne_tp : r ≠ r_tp := fun h' => by rw [h', hc_tp_eq] at hr; cases hr
          simp [hne_tp, absPermProjsExpandVals, absPermProjsExpandProjs]
  | .adt s, _, _, _, _, .symProjAdt (σ := σ) _ hregs_ne hfs, hsh, hexp, hregs, _, _, _ => by
    simp only [GTy.nestedMutShapeOkGen, Bool.not_eq_true'] at hsh
    have hnb_l := SubstInstSig.substGTyList_hasBorrows_false_of_hasBorrowsOf_false hval s.typeArgs hsh
    have hfs' := SubstInitFinal.freshSym_substGStateWith true loanOf tps θ hfs; have hsf := SubstInstSig.substGAdtSpec_fields θ s
    have hbor' : (substGTySym θ (.adt s)).hasBorrows = true := by dsimp only [substGTySym, substGTy, LLBCSharp.toSymbolicTy, LLBCSharp.Ty.hasBorrows]; rw [LLBC.AdtSpec.hasBorrows_eq, hsf.1]; simp [hregs_ne]
    have hflat' : (substGTySym θ (.adt s)).flatMut = true := by dsimp only [substGTySym, substGTy, LLBCSharp.toSymbolicTy, LLBCSharp.Ty.flatMut]; rw [LLBC.AdtSpec.flatMut_eq, hsf.2]; simp [hnb_l]
    have hhead' : (substGTySym θ (.adt s)).isSymProjHead = true := by simp [substGTySym, substGTy, LLBCSharp.toSymbolicTy, LLBCSharp.Ty.isSymProjHead]
    have hnoRef' : (substGTySym θ (.adt s)).noRefInRef = true := by simp [substGTySym, substGTy, LLBCSharp.toSymbolicTy, LLBCSharp.Ty.noRefInRef]
    have hcr_adt : ∀ c, (substGTySym θ (.adt s)).containsRegion c = s.regionArgs.contains c := fun c => by
      have hnl : c ∉ (substGTyList θ s.typeArgs).allRegions := by rw [SubstInstSig.llbcTyList_allRegions_eq_nil_of_hasBorrows_false _ hnb_l]; exact List.not_mem_nil
      have hnc : LLBC.TyList.containsRegion c (substGTyList θ s.typeArgs) = false := Bool.eq_false_iff.mpr fun h' => hnl ((SubstInstSig.llbcTyList_containsRegion_iff_mem_allRegions _ _).mp h')
      dsimp only [substGTySym, substGTy, LLBCSharp.toSymbolicTy, LLBCSharp.Ty.containsRegion]; rw [LLBC.AdtSpec.containsRegion_eq, hsf.1, hsf.2]; simp [hnc]
    have hnot_rm : ∀ ρ_r τ_in, substGTySym θ (.adt s) ≠ .refMut ρ_r τ_in := fun _ _ h => by simp [substGTySym, substGTy, LLBCSharp.toSymbolicTy] at h
    rw [substGValWith_symB_nonRefMut loanOf θ σ hbor' hnot_rm]; refine ⟨_, .symProj hbor' hflat' hfs' hhead' hnoRef', ?_, ?_, fun c hc => ?_⟩
    · intro r c hr hc
      have hiff_arg : s.regionArgs.contains c = s.regionArgs.contains r := Bool.eq_iff_iff.mpr
        ⟨fun hc_arg => (SubstInstSig.mapRegion_explicit_eq_of_mem himp_uniq hreg_disj (hexp c (SubstInstSig.mem_allExplicitRegions_adt_of_mem_regionArgs (List.contains_iff_mem.mp hc_arg))) hr hc) ▸ hc_arg,
         fun hr_arg => by rw [(hexp r (SubstInstSig.mem_allExplicitRegions_adt_of_mem_regionArgs (List.contains_iff_mem.mp hr_arg))).mapRegion_eq, List.mem_singleton] at hc; exact hc ▸ hr_arg⟩
      rw [hcr_adt, hiff_arg]; refine ⟨by cases s.regionArgs.contains r <;> simp [absPermProjsExpandVals, substGTySym, substGTy, LLBCSharp.toSymbolicTy], ?_⟩
      cases hrs : s.regionArgs.contains r
      · have hnr : r ∉ s.regionArgs := fun hm => by simp [hm] at hrs
        simp [hnr, absPermProjsExpandProjs]
      · have hm : r ∈ s.regionArgs := List.contains_iff_mem.mp hrs; have hex_r := hexp r (SubstInstSig.mem_allExplicitRegions_adt_of_mem_regionArgs hm)
        rw [hex_r.mapRegion_eq, List.mem_singleton] at hc; subst hc
        simp [hm, absPermProjsExpandProjs, substGAbsProj?, hex_r.mapRegion_eq, substGTySym, substGTy, LLBCSharp.toSymbolicTy]
    · intro r hr; have hnr : r ∉ s.regionArgs := fun hm => by rw [(hexp r (SubstInstSig.mem_allExplicitRegions_adt_of_mem_regionArgs hm)).mapRegion_eq] at hr; cases hr
      simp [hnr, absPermProjsExpandVals, absPermProjsExpandProjs]
    · have hnc : c ∉ s.regionArgs := fun hm => by
        have hex_c := hexp c (SubstInstSig.mem_allExplicitRegions_adt_of_mem_regionArgs hm)
        have hcont : (GTy.adt s).containsRegion tps c = true := by rcases s with ⟨_, _, _, _, _, _, _, _, ra, _⟩; exact Bool.or_eq_true _ _ |>.mpr (.inl (List.contains_iff_mem.mpr hm))
        exact hc (List.mem_flatMap.mpr ⟨c, hregs c hcont, by rw [hex_c.mapRegion_eq]; exact .head _⟩)
      simp [hcr_adt, hnc]

private theorem opaqueSharedRetOkGen_subst_expand
    (loanOf : LLBCSharp.SymId → LLBC.Loan)
    {tps : List TyParamDecl} {fnRegs : List LLBC.RegionVar} {θ : TySubst}
    (hval : ValidTySubst tps fnRegs θ)
    (himp : ∀ tp ∈ tps, tp.noBorrows = false → ∃ r_tp, tp.implicitRegion = some r_tp)
    (himp_none : ∀ tp ∈ tps, tp.noBorrows = true → tp.implicitRegion = none)
    (himp_uniq : ∀ tp ∈ tps, ∀ tp' ∈ tps, tp'.id ≠ tp.id →
      tp.implicitRegion.isSome → tp'.implicitRegion ≠ tp.implicitRegion)
    (htp_uniq : ∀ tp₁ ∈ tps, ∀ tp₂ ∈ tps, tp₁.id = tp₂.id → tp₁.implicitRegion = tp₂.implicitRegion)
    {Ω : GState} {regions : List LLBC.RegionVar} {argVals : List GVal} {paramTys : List GTy} {retTy : GTy}
    (hwt : WellTypedArgsGen tps Ω regions argVals paramTys)
    (hsh_p : ∀ τ ∈ paramTys, τ.nestedMutShapeOkGen tps = true)
    (hexp_p : ∀ τ ∈ paramTys, ∀ ρ ∈ τ.allExplicitRegions, SubstInstSig.ExplicitRegScoped tps θ ρ)
    (hsc_p : ∀ τ ∈ paramTys, ∀ r, τ.containsRegion tps r = true → SubstGInstSig.ScopedReg tps θ r)
    (hsh_r : retTy.nestedMutShapeOkGen tps = true)
    (hexp_r : ∀ ρ ∈ retTy.allExplicitRegions, SubstInstSig.ExplicitRegScoped tps θ ρ)
    (hsc_r : ∀ r, retTy.containsRegion tps r = true → SubstGInstSig.ScopedReg tps θ r)
    (hok : opaqueSharedRetOkGen tps argVals paramTys retTy = true) :
    LLBCSharp.opaqueSharedRetOk (argVals.map (substGValWith true loanOf θ))
      (paramTys.map (substGTySym θ)) (substGTySym θ retTy) = true := by
  have heq : ∀ {v : GVal} {τ_c ret_c : LLBCSharp.Ty},
      LLBCSharp.opaqueSharedRetArgOk (substGValWith true loanOf θ v) τ_c ret_c =
        LLBCSharp.opaqueSharedRetArgOk (substGVal θ v) τ_c ret_c := by
    intro v; induction v with
    | pair _ _ ih0 ih1 => intro τ_c _; cases τ_c <;> simp [substGVal, substGValWith, LLBCSharp.opaqueSharedRetArgOk, ih0, ih1]
    | left _ _ ih0 => intro τ_c _; cases τ_c <;> simp [substGVal, substGValWith, LLBCSharp.opaqueSharedRetArgOk, ih0]
    | right _ _ ih1 => intro τ_c _; cases τ_c <;> simp [substGVal, substGValWith, LLBCSharp.opaqueSharedRetArgOk, ih1]
    | symB _ τ_sv =>
      intro τ_c _; dsimp only [substGVal, substGValWith]
      cases substGTySym θ τ_sv <;> cases τ_c <;> simp [LLBCSharp.opaqueSharedRetArgOk] <;> first | rfl | (split <;> rfl)
    | _ => intro _ _; rfl
  have hsub := opaqueSharedRetOkGen_subst hval himp himp_none himp_uniq htp_uniq
    hwt hsh_p hexp_p hsc_p hsh_r hexp_r hsc_r hok
  clear hwt hsh_p hexp_p hsc_p hsh_r hexp_r hsc_r hok
  induction argVals generalizing paramTys with
  | nil => cases paramTys <;> exact hsub
  | cons _ _ ih =>
    cases paramTys with
    | nil => cases hsub
    | cons _ _ => simp only [List.map_cons, LLBCSharp.opaqueSharedRetOk, Bool.and_eq_true] at hsub ⊢; exact ⟨heq.symm ▸ hsub.1, ih hsub.2⟩

private def isFlatRefMutTy : LLBCSharp.Ty → Bool
  | .refMut _ τ_in => !τ_in.hasBorrows
  | _ => false

private theorem isFlatRefMutTy_of_eqUpToRegions {τ₀ τ₁ : LLBCSharp.Ty}
    (h : LLBCSharp.EqUpToRegions τ₀ τ₁) : isFlatRefMutTy τ₀ = isFlatRefMutTy τ₁ := by
  cases h with
  | refMut _ _ h => simp [isFlatRefMutTy, SubstInstSig.symTy_hasBorrows_of_eqUpToRegions h]
  | _ => rfl

private theorem filterMap_isFlatRefMut_absProj_eq (tps : List TyParamDecl) (θ : TySubst)
    (ps : List GAbsProj) :
    absPermProjsExpandProjs tps θ ps =
      (ps.filterMap (substGAbsProj? tps θ)).filter (fun p => match p with
        | .projLoans _ τ _ | .projBorrows _ τ _ => !isFlatRefMutTy τ
        | _ => true) := by
  let keepFn : LLBCSharp.AbsProj → Bool := fun p => match p with
    | .projLoans _ τ _ | .projBorrows _ τ _ => !isFlatRefMutTy τ | _ => true
  let fExp : GAbsProj → Option LLBCSharp.AbsProj := fun p => match p with
    | .projBorrows _ τ R | .projLoans _ τ R =>
      match substGTySym θ τ with
      | .refMut _ τ_in => if !(R.flatMap (mapRegion tps θ)).isEmpty && !τ_in.hasBorrows then none else substGAbsProj? tps θ p
      | _ => substGAbsProj? tps θ p
    | _ => substGAbsProj? tps θ p
  have h1 : ∀ p : GAbsProj, fExp p = (substGAbsProj? tps θ p).bind (fun q => if keepFn q then some q else none) := by
    intro p; cases p with
    | projLoans _ τ R | projBorrows _ τ R =>
      dsimp only [fExp]; simp only [substGAbsProj?]; cases (R.flatMap (mapRegion tps θ)).isEmpty
      · cases substGTySym θ τ <;> try simp [keepFn, isFlatRefMutTy]
        rename_i _ τ_in; cases τ_in.hasBorrows <;> simp
      · cases substGTySym θ τ <;> simp
    | pendingProjLoans _ _ R | pendingProjBorrows _ _ R => dsimp only [fExp]; simp only [substGAbsProj?]; cases (R.flatMap (mapRegion tps θ)).isEmpty <;> simp [keepFn]
  change ps.filterMap fExp = (ps.filterMap (substGAbsProj? tps θ)).filter keepFn
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    rw [List.filterMap_cons, List.filterMap_cons, h1 p]
    cases substGAbsProj? tps θ p with
    | none => exact ih
    | some q => cases hk : keepFn q <;> simp [hk, ih]

private theorem filterMap_drop_flatRefMut_eq {β : Type} (keep : LLBCSharp.AbsProj → Bool)
    (f : LLBCSharp.AbsProj → Option β) (ps : List LLBCSharp.AbsProj)
    (hkeep : ∀ p ∈ ps, (f p).isSome = true → keep p = true) :
    (ps.filter keep).filterMap f = ps.filterMap f := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    rw [List.filter_cons, List.filterMap_cons]
    cases hk : keep p
    · have hnone : f p = none := by cases hfp : f p with | none => rfl | some _ => have := hkeep p List.mem_cons_self (by simp [hfp]); rw [this] at hk; cases hk
      simp [hnone, ih (fun q hq => hkeep q (List.mem_cons_of_mem _ hq))]
    · simp [List.filterMap_cons, ih (fun q hq => hkeep q (List.mem_cons_of_mem _ hq))]

private theorem maskCoverEq_mem_eqUpToRegions
    {bs ls : List (LLBCSharp.Ty × List LLBC.RegionVar)} {τ₀ : LLBCSharp.Ty} {R₀ : List LLBC.RegionVar}
    (hm : LLBCSharp.maskCoverEq bs ls = true) (hb0 : (τ₀, R₀) ∈ bs) :
    ∀ {τ' R'}, (τ', R') ∈ bs ∨ (τ', R') ∈ ls → LLBCSharp.EqUpToRegions τ₀ τ' := fun {τ' R'} hmem => by
  cases bs with
  | nil => cases hb0
  | cons hd tl =>
    dsimp only [LLBCSharp.maskCoverEq] at hm
    by_cases hls_e : ls.isEmpty
    · simp [hls_e] at hm
    · simp only [hls_e] at hm
      cases ha : ((hd :: tl).all (fun (τ, _) => decide (LLBCSharp.EqUpToRegions hd.1 τ)) &&
          ls.all (fun (τ, _) => decide (LLBCSharp.EqUpToRegions hd.1 τ)))
      · rw [ha] at hm; cases hm
      · simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at ha
        exact (ha.1 (τ₀, R₀) hb0).symm.trans (hmem.elim (ha.1 (τ', R')) (ha.2 (τ', R')))

private theorem projPartitionOkGen_subst_expand
    (loanOf : LLBCSharp.SymId → LLBC.Loan)
    {tps : List TyParamDecl} {fnRegs : List LLBC.RegionVar} {θ : TySubst}
    (hval : ValidTySubst tps fnRegs θ)
    (himp : ∀ tp ∈ tps, tp.noBorrows = false → ∃ r_tp, tp.implicitRegion = some r_tp)
    (himp_none : ∀ tp ∈ tps, tp.noBorrows = true → tp.implicitRegion = none)
    (himp_uniq : ∀ tp ∈ tps, ∀ tp' ∈ tps, tp'.id ≠ tp.id →
      tp.implicitRegion.isSome → tp'.implicitRegion ≠ tp.implicitRegion)
    (htp_uniq : ∀ tp₁ ∈ tps, ∀ tp₂ ∈ tps, tp₁.id = tp₂.id → tp₁.implicitRegion = tp₂.implicitRegion)
    {Ω : GState} (her : ErasedAbsEmptyVals tps θ Ω)
    {inProjs : List GAbsProj}
    (hin_sc : ∀ σ τ R, GAbsProj.projBorrows σ τ R ∈ inProjs →
      τ.nestedMutShapeOkGen tps = true ∧ (∀ ρ ∈ τ.allExplicitRegions, SubstInstSig.ExplicitRegScoped tps θ ρ) ∧
      (∀ r, τ.containsRegion tps r = true → SubstGInstSig.ScopedReg tps θ r) ∧
      (∀ r ∈ R, SubstGInstSig.ScopedReg tps θ r) ∧ (∀ r ∈ R, τ.containsRegion tps r = true))
    (habs_sc : ∀ A ∈ Ω.abs, ∀ σ τ R, GAbsProj.projLoans σ τ R ∈ A.projs →
      τ.nestedMutShapeOkGen tps = true ∧ (∀ ρ ∈ τ.allExplicitRegions, SubstInstSig.ExplicitRegScoped tps θ ρ) ∧
      (∀ r, τ.containsRegion tps r = true → SubstGInstSig.ScopedReg tps θ r) ∧
      (∀ r ∈ R, SubstGInstSig.ScopedReg tps θ r) ∧ (∀ r ∈ R, τ.containsRegion tps r = true))
    (hpart : projPartitionOkGen tps Ω inProjs = true) :
    LLBCSharp.InstSig.projPartitionOk (substGStateWith true loanOf tps θ Ω)
      (absPermProjsExpandProjs tps θ inProjs) = true := by
  have hpart_f := List.all_eq_true.mp (projPartitionOkGen_subst hval himp himp_none himp_uniq htp_uniq her hin_sc habs_sc hpart)
  dsimp only [LLBCSharp.InstSig.projPartitionOk]; rw [List.all_eq_true]; intro σ hσ
  rw [LLBCSharp.mem_dedupSymsAux, List.mem_filterMap] at hσ; obtain ⟨⟨q, hq_in, hq_eq⟩, _⟩ := hσ
  rw [filterMap_isFlatRefMut_absProj_eq, List.mem_filter] at hq_in
  cases q with
  | projBorrows σ' τ₀ R₀ =>
    simp only at hq_eq hq_in; injection hq_eq with hσ'; subst hσ'
    have hnf0 : isFlatRefMutTy τ₀ = false := Bool.eq_false_iff.mpr (by simpa using hq_in.2)
    have hm_old := hpart_f σ' (LLBCSharp.mem_dedupSymsAux.mpr ⟨List.mem_filterMap.mpr ⟨.projBorrows σ' τ₀ R₀, hq_in.1, rfl⟩, List.not_mem_nil⟩)
    let borProj : LLBCSharp.AbsProj → Option (LLBCSharp.Ty × List LLBC.RegionVar) := fun
      | .projBorrows σ'' τ' R' => if σ'' == σ' then some (τ', R') else none | _ => none
    let loanProj : LLBCSharp.AbsProj → Option (LLBCSharp.Ty × List LLBC.RegionVar) := fun
      | .projLoans σ'' τ R => if σ'' == σ' then some (τ, R) else none | _ => none
    have extract_hall : ∀ {τ' R'},
        (τ', R') ∈ (inProjs.filterMap (substGAbsProj? tps θ)).filterMap borProj ∨
        (τ', R') ∈ ((substGState tps θ Ω).abs.flatMap fun B => B.projs.filterMap loanProj) →
        isFlatRefMutTy τ' = false := fun hmem => by
      have hb0 : (τ₀, R₀) ∈ (inProjs.filterMap (substGAbsProj? tps θ)).filterMap borProj :=
        List.mem_filterMap.mpr ⟨.projBorrows σ' τ₀ R₀, hq_in.1, by simp [borProj]⟩
      rw [← isFlatRefMutTy_of_eqUpToRegions (maskCoverEq_mem_eqUpToRegions hm_old hb0 hmem), hnf0]
    have hbs_eq : (absPermProjsExpandProjs tps θ inProjs).filterMap borProj = (inProjs.filterMap (substGAbsProj? tps θ)).filterMap borProj := by
      rw [filterMap_isFlatRefMut_absProj_eq]
      refine filterMap_drop_flatRefMut_eq _ _ _ fun p hp hs => ?_
      cases p with
      | projBorrows σ'' τ' R' =>
        by_cases hσ : σ'' == σ'
        · simp only [beq_iff_eq] at hσ
          have hm_p : (τ', R') ∈ (inProjs.filterMap (substGAbsProj? tps θ)).filterMap borProj :=
            List.mem_filterMap.mpr ⟨.projBorrows σ'' τ' R', hp, by simp [borProj, hσ]⟩
          simp [extract_hall (.inl hm_p)]
        · simp [borProj] at hs; exact absurd (beq_iff_eq.mpr hs) hσ
      | projLoans _ _ _ | pendingProjLoans _ _ _ | pendingProjBorrows _ _ _ => simp [borProj] at hs
    let keepIds0 := (Ω.abs.filter (fun B => !B.isErased tps θ)).map GRegionAbs.absId
    have hls_eq : ((substGStateWith true loanOf tps θ Ω).abs.flatMap (fun A => A.projs.filterMap loanProj)) =
        ((substGState tps θ Ω).abs.flatMap (fun A => A.projs.filterMap loanProj)) := by
      dsimp only [substGStateWith, substGState]
      suffices hcongr : ∀ xs : List GRegionAbs, (∀ A ∈ xs, A ∈ Ω.abs) →
          ((xs.filterMap (substGRegionAbsWith? true loanOf tps θ keepIds0)).flatMap (fun A => A.projs.filterMap loanProj)) =
          ((xs.filterMap (substGRegionAbs? tps θ keepIds0)).flatMap (fun A => A.projs.filterMap loanProj)) from hcongr Ω.abs fun _ h => h
      intro xs hxs; induction xs with
      | nil => rfl
      | cons A xs ih =>
        have hA := hxs A List.mem_cons_self; have ih' := ih (fun B hB => hxs B (.tail _ hB))
        rw [List.filterMap_cons, List.filterMap_cons]
        cases hsub : substGRegionAbsWith? true loanOf tps θ keepIds0 A with
        | none =>
          have he_t : A.isErased tps θ = true := by unfold substGRegionAbsWith? at hsub; cases he : A.isErased tps θ <;> simp [he] at hsub; rfl
          have hsub' : substGRegionAbs? tps θ keepIds0 A = none := by unfold substGRegionAbs? substGRegionAbsWith?; simp [he_t]
          simp [hsub', ih']
        | some _ =>
          obtain ⟨he_f, rfl⟩ := substGRegionAbsWith?_erased_false_true loanOf hsub
          obtain ⟨Ac', hsub', hprojs'⟩ : ∃ Ac', substGRegionAbs? tps θ keepIds0 A = some Ac' ∧
              Ac'.projs = A.projs.filterMap (substGAbsProj? tps θ) := by
            unfold substGRegionAbs? substGRegionAbsWith?; simp only [he_f, Bool.false_eq_true, ↓reduceIte]; exact ⟨_, rfl, rfl⟩
          rw [hsub']; dsimp only; rw [List.flatMap_cons, List.flatMap_cons, ih']; congr 1; rw [hprojs']; dsimp only; rw [filterMap_isFlatRefMut_absProj_eq]
          refine filterMap_drop_flatRefMut_eq _ _ _ fun p hp hs => ?_
          cases p with
          | projLoans σ'' τ' R' =>
            by_cases hσ : σ'' = σ'
            · subst hσ
              have hm_ls : (τ', R') ∈ ((substGState tps θ Ω).abs.flatMap fun B => B.projs.filterMap loanProj) :=
                List.mem_flatMap.mpr ⟨Ac', List.mem_filterMap.mpr ⟨A, hA, hsub'⟩,
                  hprojs' ▸ List.mem_filterMap.mpr ⟨.projLoans σ'' τ' R', hp, by simp [loanProj]⟩⟩
              simp [extract_hall (.inr hm_ls)]
            · simp [loanProj] at hs; exact absurd hs hσ
          | projBorrows _ _ _ | pendingProjLoans _ _ _ | pendingProjBorrows _ _ _ => simp [loanProj] at hs
    exact (congr (congrArg LLBCSharp.maskCoverEq hbs_eq) hls_eq).trans hm_old
  | projLoans _ _ _ | pendingProjLoans _ _ _ | pendingProjBorrows _ _ _ => cases hq_eq

private theorem substGStateWith_pushAbsList_expand (loanOf : LLBCSharp.SymId → LLBC.Loan) (tps : List TyParamDecl) (θ : TySubst) (Ω : GState) (newAbs : List GRegionAbs)
    (hno_old : ∀ A ∈ Ω.abs, ∀ B ∈ newAbs, B.absId ∉ A.waitsOn ∧ B.absId ∉ A.edgeOutIds)
    (hno_new : ∀ B ∈ newAbs, ∀ A ∈ Ω.abs, A.absId ∉ B.waitsOn ∧ A.absId ∉ B.edgeOutIds) :
    substGStateWith true loanOf tps θ (Ω.pushAbsList newAbs) =
      (substGStateWith true loanOf tps θ Ω).pushAbsList (newAbs.filterMap (substGRegionAbsWith? true loanOf tps θ ((newAbs.filter (fun B => !B.isErased tps θ)).map GRegionAbs.absId))) := by
  let kOld := (Ω.abs.filter (fun A => !A.isErased tps θ)).map GRegionAbs.absId; let kNew := (newAbs.filter (fun B => !B.isErased tps θ)).map GRegionAbs.absId
  have hfilt : ∀ {xs k₁ k₂ : List LLBCSharp.AbsId}, (∀ x ∈ xs, x ∉ k₂) → xs.filter (fun id => (k₁ ++ k₂).contains id) = xs.filter (fun id => k₁.contains id) :=
    fun h => List.filter_congr fun x hx => by simp [h x hx]
  have hfOld : ∀ A ∈ Ω.abs, substGRegionAbsWith? true loanOf tps θ (kOld ++ kNew) A = substGRegionAbsWith? true loanOf tps θ kOld A := fun A hA => by
    unfold substGRegionAbsWith?; cases he : A.isErased tps θ
    · simp only [Bool.false_eq_true, ↓reduceIte]
      have hm : ∀ x ∈ A.waitsOn ++ A.edgeOutIds, x ∉ kNew := fun x hx hmem => by
        simp only [kNew, List.mem_map, List.mem_filter] at hmem; obtain ⟨B, ⟨hB, _⟩, rfl⟩ := hmem; exact (List.mem_append.mp hx).elim (hno_old A hA B hB).1 (hno_old A hA B hB).2
      rw [hfilt fun x hx => hm x (List.mem_append_left _ hx), hfilt fun x hx => hm x (List.mem_append_right _ hx)]
    · simp
  have hfNew : ∀ B ∈ newAbs, substGRegionAbsWith? true loanOf tps θ (kOld ++ kNew) B = substGRegionAbsWith? true loanOf tps θ kNew B := fun B hB => by
    unfold substGRegionAbsWith?; cases he : B.isErased tps θ
    · simp only [Bool.false_eq_true, ↓reduceIte]
      have hm : ∀ x ∈ B.waitsOn ++ B.edgeOutIds, x ∉ kOld := fun x hx hmem => by
        simp only [kOld, List.mem_map, List.mem_filter] at hmem; obtain ⟨A, ⟨hA, _⟩, rfl⟩ := hmem; exact (List.mem_append.mp hx).elim (hno_new B hB A hA).1 (hno_new B hB A hA).2
      have hflt : ∀ {xs : List LLBCSharp.AbsId}, (∀ x ∈ xs, x ∉ kOld) → xs.filter (fun id => (kOld ++ kNew).contains id) = xs.filter (fun id => kNew.contains id) :=
        fun h => List.filter_congr fun x hx => by simp [h x hx]
      rw [hflt fun x hx => hm x (List.mem_append_left _ hx), hflt fun x hx => hm x (List.mem_append_right _ hx)]
    · simp
  have hfm : ∀ {α β : Type _} (f g : α → Option β) (xs : List α), (∀ x ∈ xs, f x = g x) → xs.filterMap f = xs.filterMap g := fun f g xs hfg => by
    induction xs with
    | nil => rfl
    | cons x _ ih =>
      rw [List.filterMap_cons, List.filterMap_cons, hfg x (.head _)]
      cases g x
      · exact ih fun y hy => hfg y (.tail _ hy)
      · exact congrArg (_ :: ·) (ih fun y hy => hfg y (.tail _ hy))
  simp only [substGStateWith, GState.pushAbsList, LLBCSharp.State.pushAbsList, List.filterMap_append]; congr 1
  rw [show ((Ω.abs ++ newAbs).filter (fun A => !A.isErased tps θ)).map GRegionAbs.absId = kOld ++ kNew by simp [kOld, kNew, List.filter_append, List.map_append]]
  congr 1; exact hfm _ _ _ hfOld; exact hfm _ _ _ hfNew

private theorem mem_getD_find?_fst (xs : List (LLBCSharp.AbsId × LLBC.RegionVar)) {r : LLBC.RegionVar} (hr : r ∈ xs.map Prod.snd) :
    ((xs.find? (fun p => p.2 == r)).map Prod.fst).getD 0 ∈ xs.map Prod.fst := by
  induction xs with | nil => cases hr | cons hd _ ih =>
    simp only [List.map_cons, List.mem_cons] at hr ⊢; dsimp only [List.find?]
    cases h : hd.2 == r; exact .inr (ih (hr.resolve_left fun heq => by subst heq; simp at h)); simp

private theorem nestedInnerRegionsOf_nil_imp_collectOuter_nil_expand {regions_c : List LLBC.RegionVar} {paramTys_c : List LLBCSharp.Ty} {retTy_c : LLBCSharp.Ty}
    (hni : LLBCSharp.nestedInnerRegionsOf regions_c paramTys_c retTy_c = []) :
    ∀ c ∈ regions_c, (∀ τ_c ∈ paramTys_c, τ_c.collectNestedOuterRegions c = []) ∧ retTy_c.collectNestedOuterRegions c = [] := by
  intro c hc
  have hnot_mem : c ∉ LLBCSharp.nestedInnerRegionsOf regions_c paramTys_c retTy_c := by rw [hni]; exact List.not_mem_nil
  have his_false : LLBCSharp.isNestedInnerRegion (paramTys_c.map (fun τ => ("", τ))) retTy_c c = false := by
    cases hb : LLBCSharp.isNestedInnerRegion (paramTys_c.map (fun τ => ("", τ))) retTy_c c; rfl; exact absurd (List.mem_filter.mpr ⟨hc, hb⟩) hnot_mem
  dsimp only [LLBCSharp.isNestedInnerRegion, LLBCSharp.outerRegionsOfInner] at his_false; rw [List.flatMap_map] at his_false; dsimp only at his_false
  have he_nil : ((paramTys_c.flatMap (LLBCSharp.Ty.collectNestedOuterRegions c)) ++ retTy_c.collectNestedOuterRegions c).eraseDups = [] := by
    cases he : ((paramTys_c.flatMap (LLBCSharp.Ty.collectNestedOuterRegions c)) ++ retTy_c.collectNestedOuterRegions c).eraseDups; rfl; rw [he] at his_false; cases his_false
  have happ : (paramTys_c.flatMap (LLBCSharp.Ty.collectNestedOuterRegions c)) ++ retTy_c.collectNestedOuterRegions c = [] :=
    List.eq_nil_iff_forall_not_mem.mpr fun x hx => by have hm := List.mem_eraseDups.mpr hx; rw [he_nil] at hm; cases hm
  rw [List.append_eq_nil_iff, List.flatMap_eq_nil_iff] at happ; exact happ

private theorem projInputsGen_explicit_epv_nil (loanOf : LLBCSharp.SymId → LLBC.Loan) {tps : List TyParamDecl} {fnRegs : List LLBC.RegionVar} {θ : TySubst}
    (hval : ValidTySubst tps fnRegs θ) (himp : ∀ tp ∈ tps, tp.noBorrows = false → ∃ r_tp, tp.implicitRegion = some r_tp)
    (himp_none : ∀ tp ∈ tps, tp.noBorrows = true → tp.implicitRegion = none)
    (himp_uniq : ∀ tp ∈ tps, ∀ tp' ∈ tps, tp'.id ≠ tp.id → tp.implicitRegion.isSome → tp'.implicitRegion ≠ tp.implicitRegion)
    (hnoImpStatic : tps.all (fun tp => tp.implicitRegion != some LLBCSharp.staticRegion) = true)
    {Ω : GState} {regions : List LLBC.RegionVar} {r : LLBC.RegionVar} (hr_exp : SubstInstSig.ExplicitRegScoped tps θ r) :
    ∀ {argVals : List GVal} {paramTys : List GTy} {av : List GVal} {ap pp : List GAbsProj},
      ProjInputsGen tps r argVals paramTys av ap pp → WellTypedArgsGen tps Ω regions argVals paramTys →
      (∀ τ ∈ paramTys, τ.nestedMutShapeOkGen tps = true) →
      (∀ τ ∈ paramTys, τ.staticShapeOkOf tps = true) →
      (∀ τ ∈ paramTys, ∀ ρ ∈ τ.allExplicitRegions, SubstInstSig.ExplicitRegScoped tps θ ρ) →
      (∀ τ ∈ paramTys, ∀ r', τ.containsRegion tps r' = true → r' = LLBCSharp.staticRegion ∨ r' ∈ regions) →
      (∀ τ ∈ paramTys, ∀ c ∈ regions.flatMap (mapRegion tps θ), (substGTySym θ τ).collectNestedOuterRegions c = []) → absPermProjsExpandVals loanOf tps θ ap = [] := by
  intro argVals paramTys av ap pp hps
  induction hps with
  | nil => intro _ _ _ _ _ _; rfl
  | cons hh _ ih =>
    intro hws hsh hst hexp hregs hcnil
    cases hws with
    | cons wh wt =>
      have hm0 := projInputGen_explicit_epv_nil loanOf hval himp himp_none himp_uniq hnoImpStatic hr_exp hh wh (.inl rfl)
        (hsh _ List.mem_cons_self) (hst _ List.mem_cons_self) (hexp _ List.mem_cons_self)
        (fun r' hr' => hregs _ List.mem_cons_self r' hr') (fun c hc => hcnil _ List.mem_cons_self c hc)
      have hm1 := ih wt (fun τ hτ => hsh τ (List.mem_cons_of_mem _ hτ)) (fun τ hτ => hst τ (List.mem_cons_of_mem _ hτ))
        (fun τ hτ => hexp τ (List.mem_cons_of_mem _ hτ)) (fun {x} hx => hregs x (List.mem_cons_of_mem _ hx))
        (fun {x} hx => hcnil x (List.mem_cons_of_mem _ hx))
      simp [absPermProjsExpandVals_append, hm0, hm1]

mutual
private theorem containsRegion_gen_of_explicit {tps : List TyParamDecl} {r : LLBC.RegionVar} : ∀ {τ : GTy}, r ∈ τ.allExplicitRegions → τ.containsRegion tps r = true
  | .pair _ _, h | .sum _ _, h => by simp only [GTy.allExplicitRegions, List.mem_append] at h; simp only [GTy.containsRegion, Bool.or_eq_true]; exact h.elim (fun h' => .inl (containsRegion_gen_of_explicit h')) (fun h' => .inr (containsRegion_gen_of_explicit h'))
  | .ref _ _, h | .refMut _ _, h => by simp only [GTy.allExplicitRegions, List.mem_cons] at h; simp only [GTy.containsRegion, Bool.or_eq_true, beq_iff_eq]; exact h.elim .inl (fun h' => .inr (containsRegion_gen_of_explicit h'))
  | .unsafeCell a, h => containsRegion_gen_of_explicit (τ := a) h
  | .adt (.mk _ _ _ _ _ _ _ _ _ _), h => by simp only [GAdtSpec.allExplicitRegions, GTy.allExplicitRegions, List.mem_append] at h; simp only [GTy.containsRegion, GAdtSpec.containsRegion, Bool.or_eq_true, List.contains_iff_mem]; exact h.elim .inl (fun h' => .inr (containsRegionList_gen_of_explicit h'))

private theorem containsRegionList_gen_of_explicit {tps : List TyParamDecl} {r : LLBC.RegionVar} : ∀ {τs : GTyList}, r ∈ τs.allExplicitRegions → τs.containsRegion tps r = true
  | .nil, h => by cases h
  | .cons _ _, h => by simp only [GTyList.allExplicitRegions, List.mem_append] at h; simp only [GTyList.containsRegion, Bool.or_eq_true]; exact h.elim (fun h' => .inl (containsRegion_gen_of_explicit h')) (fun h' => .inr (containsRegionList_gen_of_explicit h'))
end

private theorem substGAbsProj_none_of_expand_nil (loanOf : LLBCSharp.SymId → LLBC.Loan) {tps : List TyParamDecl} {θ : TySubst} {ps : List GAbsProj}
    (hv : absPermProjsExpandVals loanOf tps θ ps = []) (hp : absPermProjsExpandProjs tps θ ps = []) : ∀ p ∈ ps, substGAbsProj? tps θ p = none := fun p hpm => by
  have hvp := List.filterMap_eq_nil_iff.mp hv p hpm; have hpp := List.filterMap_eq_nil_iff.mp hp p hpm
  cases p with
  | projBorrows _ τ _ | projLoans _ τ _ =>
    dsimp only at hvp hpp; cases hτ : substGTySym θ τ with | refMut _ _ => rw [hτ] at hvp hpp; dsimp only at hvp hpp; split at hvp; cases hvp; next hf => simpa [hf] using hpp | _ => rw [hτ] at hpp; exact hpp
  | pendingProjLoans _ _ _ | pendingProjBorrows _ _ _ => exact hpp

private theorem projOutputGen_P_mapRegion_nil {tps : List TyParamDecl} {θ : TySubst} {Ω : GState} :
    ∀ {τ : GTy} {v : GVal} {A : LLBC.RegionVar → List GVal × List GAbsProj} {P M : LLBC.RegionVar → List GAbsProj} {r : LLBC.RegionVar},
      ProjOutputGen tps Ω τ v A P M → mapRegion tps θ r = [] → ∀ p ∈ P r, substGAbsProj? tps θ p = none
  | _, _, _, _, _, _, .symbolic _ _, _ | _, _, _, _, _, _, .shared _ _ _, _ | _, _, _, _, _, _, .mutPlain _ _ _, _ | _, _, _, _, _, _, .symProjTvar _ _ _ _, _ | _, _, _, _, _, _, .symProjAdt _ _ _, _ => fun _ h => by cases h
  | _, _, _, _, _, _, .pair h0 h1 _, hnil => fun p hp => (List.mem_append.mp hp).elim (projOutputGen_P_mapRegion_nil h0 hnil p) (projOutputGen_P_mapRegion_nil h1 hnil p)
  | _, _, _, _, _, _, .mutNestedTvar _ _ _ _ _ _, hnil => fun p hp => by
    dsimp only at hp; split at hp
    · next heq => simp only [List.mem_singleton] at hp; subst hp; rw [beq_iff_eq.mp heq] at hnil; simp [substGAbsProj?, hnil]
    · cases hp

private theorem substGRegionAbsWith?_eq_none_of_isErased (loanOf : LLBCSharp.SymId → LLBC.Loan) {tps : List TyParamDecl} {θ : TySubst} {keepIds : List AbsId} {B : GRegionAbs}
    (h : B.isErased tps θ = true) : substGRegionAbsWith? true loanOf tps θ keepIds B = none := by simp [substGRegionAbsWith?, h]

private theorem substGRegionAbsWith?_singleton_of_nonempty (loanOf : LLBCSharp.SymId → LLBC.Loan)
    {tps : List TyParamDecl} {θ : TySubst} {keepIds : List AbsId} {B : GRegionAbs} {r c : LLBC.RegionVar}
    (hr : B.regions = [r]) (hc : mapRegion tps θ r = [c]) :
    substGRegionAbsWith? true loanOf tps θ keepIds B = some
      { absId := B.absId, regions := [c],
        vals := B.vals.map (substGValWith true loanOf θ) ++ absPermProjsExpandVals loanOf tps θ B.projs,
        projs := absPermProjsExpandProjs tps θ B.projs,
        waitsOn := B.waitsOn.filter (keepIds.contains ·),
        edgeOutTys := (B.edgeOutIds.filter (keepIds.contains ·)).map (·, []), noPureShr := B.noPureShr } := by
  have he : B.isErased tps θ = false := by simp [GRegionAbs.isErased, hr, hc]
  simp [substGRegionAbsWith?, he, hr, hc, absPermProjsExpandVals, absPermProjsExpandProjs]; exact ⟨rfl, rfl⟩

private theorem flatMap_A_in_projs_eq_expand {tps : List TyParamDecl} {fnRegs : List LLBC.RegionVar}
    {θ : TySubst} (hval : ValidTySubst tps fnRegs θ)
    (himp_uniq : ∀ tp ∈ tps, ∀ tp' ∈ tps, tp'.id ≠ tp.id → tp.implicitRegion.isSome → tp'.implicitRegion ≠ tp.implicitRegion)
    {allRegs : List LLBC.RegionVar} (hall_sc : ∀ r ∈ allRegs, SubstGInstSig.ScopedReg tps θ r)
    {A_in_projs : LLBC.RegionVar → List GAbsProj}
    {A_in_c : LLBC.RegionVar → List LLBCSharp.Val × List LLBCSharp.AbsProj}
    (hA_in2 : ∀ r ∈ allRegs, ∀ c ∈ mapRegion tps θ r, (A_in_c c).2 = absPermProjsExpandProjs tps θ (A_in_projs r))
    (hA_nil2 : ∀ r ∈ allRegs, mapRegion tps θ r = [] → absPermProjsExpandProjs tps θ (A_in_projs r) = []) :
    (allRegs.flatMap (mapRegion tps θ)).flatMap (fun c => (A_in_c c).2) =
      absPermProjsExpandProjs tps θ (allRegs.flatMap A_in_projs) := by
  induction allRegs with
  | nil => rfl
  | cons r rs ih =>
    have hr : r ∈ r :: rs := List.mem_cons_self
    rw [List.flatMap_cons, List.flatMap_append, List.flatMap_cons, absPermProjsExpandProjs_append,
      ih (fun x hx => hall_sc x (.tail _ hx)) (fun x hx => hA_in2 x (.tail _ hx)) (fun x hx => hA_nil2 x (.tail _ hx))]
    congr 1
    rcases SubstGInstSigMain.mapRegion_eq_nil_or_singleton hval himp_uniq (hall_sc r hr) with hnil | ⟨c, hc⟩
    · rw [hnil]; simp [hA_nil2 r hr hnil]
    · rw [hc]; simp [hA_in2 r hr c (hc ▸ List.mem_cons_self)]

private theorem collectNestedOuterRegions_static_eq_nil_expand :
    ∀ {τ : LLBCSharp.Ty}, τ.staticShapeOk = true →
      τ.collectNestedOuterRegions LLBCSharp.staticRegion = []
  | .bool, _ | .int, _ | .unit, _ | .rawPtr _, _ | .adt _, _ => rfl
  | .pair τ₀ τ₁, h => by
    simp only [LLBCSharp.Ty.staticShapeOk, Bool.and_eq_true] at h
    simp [LLBCSharp.Ty.collectNestedOuterRegions,
      collectNestedOuterRegions_static_eq_nil_expand h.1, collectNestedOuterRegions_static_eq_nil_expand h.2]
  | .sum τ₀ τ₁, h => by
    simp only [LLBCSharp.Ty.staticShapeOk, Bool.and_eq_true] at h
    simp [LLBCSharp.Ty.collectNestedOuterRegions,
      collectNestedOuterRegions_static_eq_nil_expand h.1.2, collectNestedOuterRegions_static_eq_nil_expand h.2]
  | .ref ρ τ₀, h => by
    dsimp only [LLBCSharp.Ty.staticShapeOk, LLBCSharp.Ty.collectNestedOuterRegions] at h ⊢
    split at h
    · simp only [Bool.and_eq_true, Bool.not_eq_true'] at h
      exact collectNestedOuterRegions_static_eq_nil_expand (LLBCSharp.Ty.staticShapeOk_of_hasBorrows_false h.1)
    · simp only [Bool.and_eq_true] at h
      exact collectNestedOuterRegions_static_eq_nil_expand h.2
  | .unsafeCell τ₀, h => by
    simp only [LLBCSharp.Ty.staticShapeOk, Bool.and_eq_true] at h
    dsimp only [LLBCSharp.Ty.collectNestedOuterRegions]
    exact collectNestedOuterRegions_static_eq_nil_expand h.2
  | .refMut ρ τ₀, h => by
    dsimp only [LLBCSharp.Ty.staticShapeOk, LLBCSharp.Ty.collectNestedOuterRegions] at h ⊢
    split at h
    · simp only [Bool.and_eq_true, Bool.not_eq_true'] at h
      simp [h.1, collectNestedOuterRegions_static_eq_nil_expand (LLBCSharp.Ty.staticShapeOk_of_hasBorrows_false h.1)]
    · simp only [Bool.and_eq_true, Bool.not_eq_true'] at h
      simp [h.1, collectNestedOuterRegions_static_eq_nil_expand h.2]

private theorem collectOuterOf_eq_nil_of_hasBorrowsOf_false_ec {tps : List TyParamDecl}
    (r_in : LLBC.RegionVar) :
    ∀ (τ : GTy), τ.hasBorrowsOf tps = false → τ.collectOuterOf r_in tps = []
  | .bool, _ | .int, _ | .unit, _ | .rawPtr _, _ | .adt _, _ | .tvar _, _ => rfl
  | .pair a b, h | .sum a b, h => by
    simp only [GTy.hasBorrowsOf, Bool.or_eq_false_iff] at h
    simp [GTy.collectOuterOf, collectOuterOf_eq_nil_of_hasBorrowsOf_false_ec r_in a h.1,
      collectOuterOf_eq_nil_of_hasBorrowsOf_false_ec r_in b h.2]
  | .ref _ _, h | .refMut _ _, h => by simp [GTy.hasBorrowsOf] at h
  | .unsafeCell a, h => collectOuterOf_eq_nil_of_hasBorrowsOf_false_ec r_in a h

mutual
private theorem mayContainStaticOfList_false_not_containsStatic_ec {tps : List TyParamDecl}
    (hnoImpStatic : tps.all (fun tp => tp.implicitRegion != some LLBCSharp.staticRegion) = true) :
    ∀ (l : GTyList), l.mayContainStaticOf tps = false → l.containsRegion tps LLBCSharp.staticRegion = false
  | .nil, _ => rfl
  | .cons a l', h => by
    simp only [GTyList.mayContainStaticOf, Bool.or_eq_false_iff] at h
    simp [GTyList.containsRegion, mayContainStaticOf_false_not_containsStatic_ec hnoImpStatic a h.1,
      mayContainStaticOfList_false_not_containsStatic_ec hnoImpStatic l' h.2]
termination_by l => sizeOf l

private theorem mayContainStaticOf_false_not_containsStatic_ec {tps : List TyParamDecl}
    (hnoImpStatic : tps.all (fun tp => tp.implicitRegion != some LLBCSharp.staticRegion) = true) :
    ∀ (τ : GTy), τ.mayContainStaticOf tps = false → τ.containsRegion tps LLBCSharp.staticRegion = false
  | .bool, _ | .int, _ | .unit, _ | .rawPtr _, _ => rfl
  | .pair a b, h | .sum a b, h => by
    simp only [GTy.mayContainStaticOf, Bool.or_eq_false_iff] at h
    simp [GTy.containsRegion, mayContainStaticOf_false_not_containsStatic_ec hnoImpStatic a h.1,
      mayContainStaticOf_false_not_containsStatic_ec hnoImpStatic b h.2]
  | .ref ρ a, h | .refMut ρ a, h => by
    simp only [GTy.mayContainStaticOf, Bool.or_eq_false_iff, beq_eq_false_iff_ne] at h
    have hne : (LLBCSharp.staticRegion == ρ) = false := beq_false_of_ne (Ne.symm h.1)
    simp [GTy.containsRegion, hne, mayContainStaticOf_false_not_containsStatic_ec hnoImpStatic a h.2]
  | .unsafeCell a, h => mayContainStaticOf_false_not_containsStatic_ec hnoImpStatic a h
  | .adt (.mk nm args szm m fr se sy cp rs bms), h => by
    have _hsz : sizeOf args < 1 + sizeOf (GAdtSpec.mk nm args szm m fr se sy cp rs bms) := by
      simp only [GAdtSpec.mk.sizeOf_spec]; omega
    simp only [GTy.mayContainStaticOf, GAdtSpec.mayContainStaticOf, Bool.or_eq_false_iff] at h
    dsimp only [GTy.containsRegion, GAdtSpec.containsRegion]
    rw [h.1, mayContainStaticOfList_false_not_containsStatic_ec hnoImpStatic args h.2]
  | .tvar α, _ => by
    dsimp only [GTy.containsRegion]
    cases hf : tps.find? (·.id == α) with
    | none => rfl
    | some tp => exact beq_false_of_ne (bne_iff_ne.mp (List.all_eq_true.mp hnoImpStatic tp (List.mem_of_find?_eq_some hf)))
termination_by τ => sizeOf τ
decreasing_by all_goals (simp_wf; try omega)
end

private theorem collectOuterOf_static_eq_nil_ec {tps : List TyParamDecl}
    (hnoImpStatic : tps.all (fun tp => tp.implicitRegion != some LLBCSharp.staticRegion) = true) :
    ∀ (τ : GTy), τ.staticShapeOkOf tps = true → τ.collectOuterOf LLBCSharp.staticRegion tps = []
  | .bool, _ | .int, _ | .unit, _ | .rawPtr _, _ | .adt _, _ | .tvar _, _ => rfl
  | .pair a b, hst => by
    simp only [GTy.staticShapeOkOf, Bool.and_eq_true] at hst
    simp [GTy.collectOuterOf, collectOuterOf_static_eq_nil_ec hnoImpStatic a hst.1, collectOuterOf_static_eq_nil_ec hnoImpStatic b hst.2]
  | .sum a b, hst => by
    simp only [GTy.staticShapeOkOf, Bool.and_eq_true] at hst
    simp [GTy.collectOuterOf, collectOuterOf_static_eq_nil_ec hnoImpStatic a hst.1.2, collectOuterOf_static_eq_nil_ec hnoImpStatic b hst.2]
  | .unsafeCell a, hst => by
    simp only [GTy.staticShapeOkOf, Bool.and_eq_true] at hst
    exact collectOuterOf_static_eq_nil_ec hnoImpStatic a hst.2
  | .ref ρ a, hst => by
    dsimp only [GTy.staticShapeOkOf] at hst
    by_cases hρ : (ρ == LLBCSharp.staticRegion) = true
    · rw [hρ] at hst; simp only [↓reduceIte, Bool.and_eq_true, Bool.not_eq_true'] at hst
      exact collectOuterOf_eq_nil_of_hasBorrowsOf_false_ec LLBCSharp.staticRegion a hst.1
    · rw [Bool.eq_false_iff.mpr hρ] at hst; simp only [Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at hst
      exact collectOuterOf_static_eq_nil_ec hnoImpStatic a hst.2
  | .refMut ρ a, hst => by
    dsimp only [GTy.staticShapeOkOf] at hst
    by_cases hρ : (ρ == LLBCSharp.staticRegion) = true
    · rw [hρ] at hst; simp only [↓reduceIte, Bool.and_eq_true, Bool.not_eq_true'] at hst
      have hρ_eq := beq_iff_eq.mp hρ; subst hρ_eq; dsimp only [GTy.collectOuterOf]; rw [bne_self_eq_false, Bool.false_and]
      exact collectOuterOf_eq_nil_of_hasBorrowsOf_false_ec LLBCSharp.staticRegion a hst.1
    · rw [Bool.eq_false_iff.mpr hρ] at hst; simp only [Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, Bool.not_eq_true'] at hst
      dsimp only [GTy.collectOuterOf]
      rw [mayContainStaticOf_false_not_containsStatic_ec hnoImpStatic a hst.1,
        collectOuterOf_static_eq_nil_ec hnoImpStatic a hst.2, Bool.and_false]; rfl

private theorem mkStaticOutGAbs_filterMap_substGRegionAbsWith?_expand
    (loanOf : LLBCSharp.SymId → LLBC.Loan) {tps : List TyParamDecl} {θ : TySubst}
    (hnoImpStatic : tps.all (fun tp => tp.implicitRegion != some LLBCSharp.staticRegion) = true)
    (keptIds : List LLBCSharp.AbsId) (staticId : LLBCSharp.AbsId) (vals : List GVal) :
    (mkStaticOutGAbs staticId vals).filterMap (substGRegionAbsWith? true loanOf tps θ keptIds) =
      LLBCSharp.mkStaticOutAbs staticId (vals.map (substGValWith true loanOf θ)) := by
  cases vals with
  | nil => rfl
  | cons v vs =>
    simp only [mkStaticOutGAbs_cons, List.map_cons, LLBCSharp.mkStaticOutAbs_cons,
      List.filterMap_cons, List.filterMap_nil]
    rw [substGRegionAbsWith?_singleton_of_nonempty loanOf rfl (SubstInitFinal.mapRegion_static θ hnoImpStatic)]
    simp [absPermProjsExpandVals, absPermProjsExpandProjs]

private theorem gInstSig_abs_expand_commute (loanOf : LLBCSharp.SymId → LLBC.Loan) {tps : List TyParamDecl} {fnRegs : List LLBC.RegionVar} {θ : TySubst}
    (hval : ValidTySubst tps fnRegs θ) (himp : ∀ tp ∈ tps, tp.noBorrows = false → ∃ r_tp, tp.implicitRegion = some r_tp)
    (himp_none : ∀ tp ∈ tps, tp.noBorrows = true → tp.implicitRegion = none)
    (himp_uniq : ∀ tp ∈ tps, ∀ tp' ∈ tps, tp'.id ≠ tp.id → tp.implicitRegion.isSome → tp'.implicitRegion ≠ tp.implicitRegion)
    (hnoImpStatic : tps.all (fun tp => tp.implicitRegion != some LLBCSharp.staticRegion) = true)
    {sigRegs : List LLBC.RegionVar} (hreg_disj : ∀ r ∈ sigRegs, SubstInstSig.ExplicitRegScoped tps θ r)
    {Ω : GState} {regions : List LLBC.RegionVar} (_hsub_regs : ∀ r, r ∈ sigRegs ++ implicitRegsGen tps ↔ r ∈ regions)
    {argVals : List GVal} {paramTys : List GTy} {retTy : GTy} {retVal : GVal}
    {A_in_vals : LLBC.RegionVar → List GVal} {A_in_projs P_in : LLBC.RegionVar → List GAbsProj}
    {A_out : LLBC.RegionVar → List GVal × List GAbsProj} {P_out M_out : LLBC.RegionVar → List GAbsProj}
    (htyped : WellTypedArgsGen tps Ω regions argVals paramTys)
    (hin : ∀ r ∈ sigRegs ++ implicitRegsGen tps, Nonempty (ProjInputsGen tps r argVals paramTys (A_in_vals r) (A_in_projs r) (P_in r)))
    (hout : ProjOutputGen tps Ω retTy retVal A_out P_out M_out)
    (hp_sh : ∀ τ ∈ paramTys, τ.nestedMutShapeOkGen tps = true)
    (hp_st : ∀ τ ∈ paramTys, τ.staticShapeOkOf tps = true)
    (hp_exp : ∀ τ ∈ paramTys, ∀ ρ ∈ τ.allExplicitRegions, SubstInstSig.ExplicitRegScoped tps θ ρ)
    (hp_regs : ∀ τ ∈ paramTys, ∀ r, τ.containsRegion tps r = true → r = LLBCSharp.staticRegion ∨ r ∈ regions)
    (hp_cnil : ∀ τ ∈ paramTys, ∀ c ∈ regions.flatMap (mapRegion tps θ), (substGTySym θ τ).collectNestedOuterRegions c = [])
    (hr_exp : ∀ ρ ∈ retTy.allExplicitRegions, SubstInstSig.ExplicitRegScoped tps θ ρ) :
    ∀ r ∈ sigRegs ++ implicitRegsGen tps,
      (absPermProjsExpandVals loanOf tps θ (A_in_projs r) = [] ∨ (A_out r).1 = []) ∧
      (∀ B_vals B_projs, B_vals = A_in_vals r ++ (A_out r).1 → B_projs = A_in_projs r ++ (A_out r).2 ++ M_out r →
        B_vals = [] ∨ absPermProjsExpandVals loanOf tps θ B_projs = []) := fun r hr => by
  rcases List.mem_append.mp hr with hr_sig | hr_imp
  · have ⟨hpi⟩ := hin r hr
    have h_in_epv := projInputsGen_explicit_epv_nil loanOf hval himp himp_none himp_uniq hnoImpStatic (hreg_disj r hr_sig) hpi htyped hp_sh hp_st hp_exp hp_regs hp_cnil
    have hM_nil : M_out r = [] := by
      by_cases hne : M_out r = []; exact hne
      obtain ⟨tp, htp, _, himp_r⟩ := SubstInstSig.projOutputGen_M_mem_implicit hout hne; exact absurd himp_r ((hreg_disj r hr_sig).1 tp htp)
    exact ⟨.inl h_in_epv, fun _ _ _ hb => .inr (by rw [hb, absPermProjsExpandVals_append, absPermProjsExpandVals_append, h_in_epv, projOutputGen_epv_A2_nil loanOf (θ := θ) r hout, hM_nil]; rfl)⟩
  · rcases SubstInstSig.mem_implicitRegsGen_iff.mp hr_imp with ⟨tp, htp, _, himp_r⟩
    have hA_out_nil : (A_out r).1 = [] := by
      by_cases hne : (A_out r).1 = []; exact hne; exact absurd himp_r ((hr_exp r (projOutputGen_A1_mem_explicit hout hne)).1 tp htp)
    have ⟨hpi⟩ := hin r hr
    have hA_in_nil : A_in_vals r = [] := projInputsGen_implicit_vs_nil (fun _ hρ heq => hρ.1 tp htp (heq ▸ himp_r)) hpi (fun τ hτ => hp_exp τ hτ)
    exact ⟨.inr hA_out_nil, fun _ _ hbv _ => .inl (by rw [hbv, hA_in_nil, hA_out_nil]; rfl)⟩

theorem gInstSig_subst_expand
    (loanOf : LLBCSharp.SymId → LLBC.Loan)
    {tps : List TyParamDecl} {fnRegs : List LLBC.RegionVar} {θ : TySubst}
    (hval : ValidTySubst tps fnRegs θ)
    (himp : ∀ tp ∈ tps, tp.noBorrows = false → ∃ r_tp, tp.implicitRegion = some r_tp)
    (himp_none : ∀ tp ∈ tps, tp.noBorrows = true → tp.implicitRegion = none)
    (himp_uniq : ∀ tp ∈ tps, ∀ tp' ∈ tps, tp'.id ≠ tp.id →
      tp.implicitRegion.isSome → tp'.implicitRegion ≠ tp.implicitRegion)
    (htp_uniq : ∀ tp₁ ∈ tps, ∀ tp₂ ∈ tps, tp₁.id = tp₂.id → tp₁.implicitRegion = tp₂.implicitRegion)
    (htp_nodup : (tps.map TyParamDecl.id).Nodup)
    (hflat_tvar : ∀ tp ∈ tps, SubstInstSig.flatTvarShapeOk true (LLBCSharp.toSymbolicTy (θ tp.id)) = true)
    (hinj : Function.Injective loanOf)
    {sig : GFunSig} {tyInst : TyVar → GTy} {regMap : LLBC.RegionVar → LLBC.RegionVar}
    {Ω : GState} {argVals : List GVal} {retVal : GVal} {newAbs : List GRegionAbs} {Ω' : GState}
    (hsig : GInstSig tps sig tyInst regMap Ω argVals retVal newAbs Ω')
    (her : ErasedAbsEmptyVals tps θ Ω)
    (hreg_disj : ∀ r ∈ sig.regions.map regMap, SubstInstSig.ExplicitRegScoped tps θ r)
    (hp_nv : ∀ v ∈ argVals, v.noRawPtrRegionsOf tps = true)
    (hp_nt : ∀ τ ∈ sig.params.map (fun (_, τ) => mapRegionsGTy regMap (substGTyGen tyInst τ)),
      τ.noRawPtrRegionsOf tps = true)
    (hp_sh : ∀ τ ∈ sig.params.map (fun (_, τ) => mapRegionsGTy regMap (substGTyGen tyInst τ)),
      τ.nestedMutShapeOkGen tps = true)
    (hp_exp : ∀ τ ∈ sig.params.map (fun (_, τ) => mapRegionsGTy regMap (substGTyGen tyInst τ)),
      ∀ ρ ∈ τ.allExplicitRegions, SubstInstSig.ExplicitRegScoped tps θ ρ)
    (hp_regs : ∀ τ ∈ sig.params.map (fun (_, τ) => mapRegionsGTy regMap (substGTyGen tyInst τ)),
      ∀ r, τ.containsRegion tps r = true → r = LLBCSharp.staticRegion ∨ r ∈ sig.regions.map regMap ++ implicitRegsGen tps)
    (hr_sh : (mapRegionsGTy regMap (substGTyGen tyInst sig.retTy)).nestedMutShapeOkGen tps = true)
    (hr_exp : ∀ ρ ∈ (mapRegionsGTy regMap (substGTyGen tyInst sig.retTy)).allExplicitRegions,
      SubstInstSig.ExplicitRegScoped tps θ ρ)
    (hr_regs : ∀ r, (mapRegionsGTy regMap (substGTyGen tyInst sig.retTy)).containsRegion tps r = true →
      r = LLBCSharp.staticRegion ∨ r ∈ sig.regions.map regMap ++ implicitRegsGen tps)
    (habs_sc : ∀ A ∈ Ω.abs, ∀ σ τ R, GAbsProj.projLoans σ τ R ∈ A.projs →
      τ.nestedMutShapeOkGen tps = true ∧
      (∀ ρ ∈ τ.allExplicitRegions, SubstInstSig.ExplicitRegScoped tps θ ρ) ∧
      (∀ r, τ.containsRegion tps r = true → SubstGInstSig.ScopedReg tps θ r) ∧
      (∀ r ∈ R, SubstGInstSig.ScopedReg tps θ r) ∧ (∀ r ∈ R, τ.containsRegion tps r = true))
    (hfreshEdges : ∀ A ∈ Ω.abs, ∀ id ∈ A.waitsOn ++ A.edgeOutIds, ¬ Ω.FreshAbsId id)
    (hni : LLBCSharp.nestedInnerRegionsOf
        ((sig.regions.map regMap ++ implicitRegsGen tps).flatMap (mapRegion tps θ))
        ((sig.params.map (fun (_, τ) => mapRegionsGTy regMap (substGTyGen tyInst τ))).map (substGTySym θ))
        (substGTySym θ (mapRegionsGTy regMap (substGTyGen tyInst sig.retTy))) = [])
    (hfreshLoan : ∀ σ, Ω.FreshLoan (loanOf σ))
    (hnoLoan_args : ∀ v ∈ argVals, ∀ σ, v.containsLoan (loanOf σ) = false)
    (hnoLoan_ret : ∀ σ, retVal.containsLoan (loanOf σ) = false)
    (hnoLoan_new : ∀ B ∈ newAbs, ∀ σ, B.vals.any (GVal.containsLoan (loanOf σ)) = false ∧
      B.projs.any (GAbsProj.containsLoan (loanOf σ)) = false)
    (hargNotFreshSym : ∀ v ∈ argVals, ∀ σ, v.containsSym σ = true → ¬ Ω.FreshSym σ) :
    let regions_c := (sig.regions.map regMap ++ implicitRegsGen tps).flatMap (mapRegion tps θ)
    let paramTys_c := (sig.params.map (fun (_, τ) => mapRegionsGTy regMap (substGTyGen tyInst τ))).map (substGTySym θ)
    let retTy_c := substGTySym θ (mapRegionsGTy regMap (substGTyGen tyInst sig.retTy))
    let keepIds := (newAbs.filter (fun B => !B.isErased tps θ)).map GRegionAbs.absId
    let newAbs_c := newAbs.filterMap (substGRegionAbsWith? true loanOf tps θ keepIds)
    LLBCSharp.InstSig (substGStateWith true loanOf tps θ Ω) regions_c paramTys_c
      (argVals.map (substGValWith true loanOf θ)) retTy_c
      newAbs_c (substGValWith true loanOf θ retVal) ∧
    substGStateWith true loanOf tps θ Ω' = (substGStateWith true loanOf tps θ Ω).pushAbsList newAbs_c ∧
    (∀ A ∈ newAbs_c, A.noPureShr = (if A.isStatic then false else !(sig.pureShrOk && !sig.emitBack)) ∧ A.childOutTys = []) ∧
    (∀ B ∈ newAbs, B.vals = [] ∨ absPermProjsExpandVals loanOf tps θ B.projs = []) ∧
    ErasedAbsEmptyVals tps θ Ω' := by
  cases hsig
  next paramTys retTy absIds pipeIds mainImpIds A_in_vals A_in_projs P_in A_out P_out M_out staticId
      hparamTys hretTy hnodupRegs hlenAbs hlenPipe hlenImp hnodupAbs hfreshAbs htyped
      hin hout hshrValid hdisjOut _ hprojPart hopaqueRet hself hws2 _ hnewAbs hΩ'
      hstaticId hnoStaticReg hnoImpStatic hparamShape hretShape =>
    let regions := sig.regions.map regMap; let allRegs := regions ++ implicitRegsGen tps
    let regions_c := allRegs.flatMap (mapRegion tps θ); let paramTys_c := paramTys.map (substGTySym θ); let retTy_c := substGTySym θ retTy
    rw [← hparamTys] at hp_nt hp_sh hp_exp hp_regs hni ⊢; rw [← hretTy] at hr_sh hr_exp hr_regs hni ⊢; subst hΩ' hnewAbs
    have hp_st : ∀ τ ∈ paramTys, τ.staticShapeOkOf tps = true := List.all_eq_true.mp hparamShape
    have hp_shape_c : paramTys_c.all LLBCSharp.Ty.staticShapeOk = true :=
      List.all_eq_true.mpr fun _ hτ_c => by obtain ⟨τ, hτ, rfl⟩ := List.mem_map.mp hτ_c; exact substGTySym_staticShapeOk_of_validTySubst hval (hp_st τ hτ)
    have hr_shape_c : retTy_c.staticShapeOk = true := substGTySym_staticShapeOk_of_validTySubst hval hretShape
    have hnoStaticReg_c : regions_c.contains LLBCSharp.staticRegion = false := by
      rw [Bool.eq_false_iff]; intro hcont
      obtain ⟨r, hr, hmr⟩ := List.mem_flatMap.mp (List.contains_iff_mem.mp hcont)
      dsimp only [mapRegion] at hmr
      cases hfind : tps.find? (fun tp => tp.implicitRegion == some r) with
      | some tp =>
        rw [hfind] at hmr
        have hcs := (SubstInstSig.containsRegion_llbc_iff_mem_allRegions (LLBCSharp.toSymbolicTy (θ tp.id)) LLBCSharp.staticRegion).mpr hmr
        rw [hval.not_containsStatic (List.mem_of_find?_eq_some hfind)] at hcs; cases hcs
      | none =>
        rw [hfind, List.mem_singleton] at hmr; subst hmr
        rcases List.mem_append.mp hr with hr_reg | hr_imp
        · rw [List.contains_iff_mem.mpr hr_reg] at hnoStaticReg; cases hnoStaticReg.2
        · obtain ⟨tp, htp, _, himp_eq⟩ := SubstInstSig.mem_implicitRegsGen_iff.mp hr_imp
          exact (bne_iff_ne.mp (List.all_eq_true.mp hnoImpStatic tp htp)) himp_eq
    have hnd_all := SubstGInstSigMain.allRegs_nodup_of_scoped hnodupRegs htp_nodup himp_uniq hreg_disj
    have hall_sc := SubstGInstSigMain.allRegs_scoped hreg_disj
    have hnd_reg_c := SubstGInstSigMain.regions_c_nodup hval himp_uniq htp_uniq hnd_all hall_sc
    have hcol_nil := nestedInnerRegionsOf_nil_imp_collectOuter_nil_expand hni
    have hp_cnil : ∀ τ ∈ paramTys, ∀ c ∈ regions_c, (substGTySym θ τ).collectNestedOuterRegions c = [] :=
      fun τ hτ c hc => (hcol_nil c hc).1 (substGTySym θ τ) (List.mem_map.mpr ⟨τ, hτ, rfl⟩)
    let outerOf := fun r => ((paramTys.flatMap (GTy.collectOuterOf r tps)) ++ retTy.collectOuterOf r tps).eraseDups
    let nestedRegs := allRegs.filter (fun r => !(outerOf r).isEmpty)
    have hflat_o : ∀ r ∈ allRegs, ∀ c ∈ mapRegion tps θ r, outerOf r = [] := fun r hr c hc => by
      by_cases hnest_nil : nestedRegs = []
      · have hnot : r ∉ nestedRegs := by rw [hnest_nil]; exact List.not_mem_nil
        simp only [nestedRegs, List.mem_filter, not_and, Bool.not_eq_true] at hnot; have ho := hnot hr
        cases hoeq : outerOf r; rfl; rw [hoeq] at ho; cases ho
      · let allRegs' := LLBCSharp.staticRegion :: allRegs
        have hall_sc' : ∀ r' ∈ allRegs', SubstGInstSig.ScopedReg tps θ r' := fun r' hr' =>
          (List.mem_cons.mp hr').elim (fun h => h ▸ SubstGInstSig.scopedReg_staticRegion hval hnoImpStatic) (hall_sc r')
        have houter_static : outerOf LLBCSharp.staticRegion = [] := by
          dsimp only [outerOf]
          rw [List.flatMap_eq_nil_iff.mpr fun τ hτ => collectOuterOf_static_eq_nil_ec hnoImpStatic τ (hp_st τ hτ),
            collectOuterOf_static_eq_nil_ec hnoImpStatic retTy hretShape]; rfl
        have hni_allRegs' : ∀ r' ∈ allRegs', !(outerOf r').isEmpty = true → r' ∈ nestedRegs := fun r' hr' hne' =>
          (List.mem_cons.mp hr').elim (fun h => by rw [h, houter_static] at hne'; cases hne') (fun h => List.mem_filter.mpr ⟨h, hne'⟩)
        have hws_un := hws2; dsimp only [wellShapedNested2SigGen] at hws_un
        have hself_un := hself; simp only [Bool.and_eq_true, List.all_eq_true, Bool.not_eq_true'] at hself_un
        have hdisj_nest : ∀ ρ ∈ nestedRegs, ∀ ρ' ∈ outerOf ρ, ρ' ∈ allRegs' ∧ ρ' ∉ nestedRegs := by
          split at hws_un
          · next hne => exfalso; exact hnest_nil (by cases hf : nestedRegs; rfl; dsimp only [nestedRegs] at hf; rw [hf] at hne; cases hne)
          · simp only [Bool.and_eq_true, List.all_eq_true] at hws_un; intro ρ hρ ρ' hρ'
            have hpa := (hws_un.2 ρ hρ).1.1.1.1.1.1.1.1.1.1 ρ' hρ'; simp only [List.contains_eq_mem, Bool.not_eq_true'] at hpa
            exact ⟨List.mem_cons_of_mem _ (of_decide_eq_true hpa.1), of_decide_eq_false hpa.2⟩
        have hp_regs_a : ∀ τ ∈ paramTys, ∀ r', τ.containsRegion tps r' = true → r' ∈ allRegs' :=
          fun τ hτ r' hr' => List.mem_cons.mpr (hp_regs τ hτ r' hr')
        have hr_regs_a : ∀ r', retTy.containsRegion tps r' = true → r' ∈ allRegs' :=
          fun r' hr' => List.mem_cons.mpr (hr_regs r' hr')
        have hflat_p : ∀ τ ∈ paramTys, flatInnerMutGen tps τ = true := fun τ hτ =>
          flatInnerMutGen_of_wellShaped himp allRegs' outerOf nestedRegs hni_allRegs'
            hdisj_nest (hp_sh τ hτ) (hself_un.1 τ hτ) (hp_regs_a τ hτ) (fun r ρ hρ => by simp only [outerOf, List.mem_eraseDups, List.mem_append, List.mem_flatMap]; exact .inl ⟨τ, hτ, hρ⟩)
        have hflat_r : flatInnerMutGen tps retTy = true :=
          flatInnerMutGen_of_wellShaped himp allRegs' outerOf nestedRegs hni_allRegs'
            hdisj_nest hr_sh hself_un.2 hr_regs_a (fun r ρ hρ => by simp only [outerOf, List.mem_eraseDups, List.mem_append]; exact .inr hρ)
        have hc_in : c ∈ regions_c := List.mem_flatMap.mpr ⟨r, hr, hc⟩
        have hr_mem' : r ∈ allRegs' := List.mem_cons_of_mem _ hr
        have hp_o : paramTys.flatMap (GTy.collectOuterOf r tps) = [] := List.flatMap_eq_nil_iff.mpr fun τ hτ => by
          rw [← collectNestedOuterRegions_eq_collectOuterOf hval himp himp_none himp_uniq htp_uniq hall_sc' hr_mem' hc (hp_sh τ hτ) (hflat_p τ hτ) (hp_exp τ hτ) (hp_regs_a τ hτ)]; exact hp_cnil τ hτ c hc_in
        have hr_o : retTy.collectOuterOf r tps = [] := by
          rw [← collectNestedOuterRegions_eq_collectOuterOf hval himp himp_none himp_uniq htp_uniq hall_sc' hr_mem' hc hr_sh hflat_r hr_exp hr_regs_a]; exact (hcol_nil c hc_in).2
        dsimp only [outerOf]; rw [hp_o, hr_o]; rfl
    have hcomm := gInstSig_abs_expand_commute loanOf hval himp himp_none himp_uniq hnoImpStatic hreg_disj (fun _ => Iff.rfl) htyped hin hout hp_sh hp_st hp_exp hp_regs hp_cnil hr_exp
    let mainPairs := absIds.zip regions ++ mainImpIds.zip (implicitRegsGen tps); let pipePairs := pipeIds.zip nestedRegs
    let mainIdOf := fun r => ((mainPairs.find? (fun p => p.2 == r)).map Prod.fst).getD 0
    have hmp_snd : mainPairs.map Prod.snd = allRegs := by dsimp only [mainPairs, allRegs]; rw [List.map_append, List.map_snd_zip (Nat.le_of_eq hlenAbs.symm), List.map_snd_zip (Nat.le_of_eq hlenImp.symm)]
    have hmp_fst : mainPairs.map Prod.fst = absIds ++ mainImpIds := by dsimp only [mainPairs]; rw [List.map_append, List.map_fst_zip (Nat.le_of_eq hlenAbs), List.map_fst_zip (Nat.le_of_eq hlenImp)]
    have hpp_fst : pipePairs.map Prod.fst = pipeIds := List.map_fst_zip (Nat.le_of_eq hlenPipe)
    have hpp_snd : pipePairs.map Prod.snd = nestedRegs := List.map_snd_zip (Nat.le_of_eq hlenPipe.symm)
    let callAbs := buildCallAbsList tps regions absIds pipeIds mainImpIds paramTys retTy A_in_vals A_in_projs P_in A_out P_out M_out (!(sig.pureShrOk && !sig.emitBack))
    let staticAbs := mkStaticOutGAbs staticId (A_out LLBCSharp.staticRegion).1
    let fullAbs := callAbs ++ staticAbs
    have hmid_in_imp : ∀ r ∈ allRegs, mainIdOf r ∈ absIds ++ mainImpIds := fun r hr => by dsimp only [mainIdOf]; rw [← hmp_fst]; exact mem_getD_find?_fst mainPairs (hmp_snd ▸ hr)
    have to_all3 : ∀ id ∈ absIds ++ mainImpIds, id ∈ absIds ++ pipeIds ++ mainImpIds := fun id h => (List.mem_append.mp h).elim (fun h' => List.mem_append_left _ (List.mem_append_left _ h')) (List.mem_append_right _)
    have hmem_call_abs : ∀ B ∈ callAbs, B.absId ∈ absIds ++ pipeIds ++ mainImpIds ∧ (∀ id, (id ∈ B.waitsOn ∨ id ∈ B.edgeOutIds) → id ∈ absIds ++ pipeIds ++ mainImpIds) ∧
        B.noPureShr = !(sig.pureShrOk && !sig.emitBack) ∧ (B.vals = [] ∨ absPermProjsExpandVals loanOf tps θ B.projs = []) := by
      intro B hB; rcases List.mem_flatMap.mp hB with ⟨r, hr, hmem⟩; have hmid_in := to_all3 _ (hmid_in_imp r hr)
      cases ho_e : (outerOf r).isEmpty
      · have ho_e' : (outerOf r).isEmpty = false := ho_e; simp only [outerOf] at ho_e'; simp only [ho_e', Bool.false_eq_true, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false] at hmem
        have hpid : ((pipePairs.find? (fun p => p.2 == r)).map Prod.fst).getD 0 ∈ absIds ++ pipeIds ++ mainImpIds :=
          List.mem_append_left _ (List.mem_append_right _ (by rw [← hpp_fst]; exact mem_getD_find?_fst pipePairs (hpp_snd ▸ List.mem_filter.mpr ⟨hr, by simp [ho_e]⟩)))
        rcases hmem with rfl | rfl
        · refine ⟨hpid, fun id hid => hid.elim (fun h => by rcases List.mem_filterMap.mp h with ⟨_, _, ho⟩; rcases Option.map_eq_some_iff.mp ho with ⟨p, hp, rfl⟩; exact to_all3 _ (hmp_fst ▸ List.mem_map.mpr ⟨p, List.mem_of_find?_eq_some hp, rfl⟩))
            (fun h => (List.mem_singleton.mp h) ▸ hmid_in), rfl, .inl rfl⟩
        · exact ⟨hmid_in, fun id hid => hid.elim (fun h => (List.mem_singleton.mp h) ▸ hpid) (fun h => by cases h), rfl, (hcomm r hr).2 _ _ rfl rfl⟩
      · have ho_e' : (outerOf r).isEmpty = true := ho_e; simp only [outerOf] at ho_e'; simp only [ho_e', ↓reduceIte, List.mem_singleton] at hmem; subst hmem
        exact ⟨hmid_in, fun id hid => hid.elim (fun h => by cases h) (fun h => by rcases List.mem_filterMap.mp h with ⟨_, _, ho⟩; rcases Option.map_eq_some_iff.mp ho with ⟨p, hp, rfl⟩; exact List.mem_append_left _ (List.mem_append_right _ (hpp_fst ▸ List.mem_map.mpr ⟨p, List.mem_of_find?_eq_some hp, rfl⟩))),
          rfl, (hcomm r hr).2 _ _ rfl rfl⟩
    have hpush := substGStateWith_pushAbsList_expand loanOf tps θ Ω fullAbs
      (fun A _ B hB => by
        rcases List.mem_append.mp hB with hB | hB
        · have hfr := hfreshAbs B.absId (hmem_call_abs B hB).1
          exact ⟨fun hm => hfreshEdges A ‹_› B.absId (List.mem_append_left _ hm) hfr, fun hm => hfreshEdges A ‹_› B.absId (List.mem_append_right _ hm) hfr⟩
        · obtain ⟨_, rfl⟩ := mem_mkStaticOutGAbs hB
          exact ⟨fun hm => hfreshEdges A ‹_› staticId (List.mem_append_left _ hm) hstaticId.2, fun hm => hfreshEdges A ‹_› staticId (List.mem_append_right _ hm) hstaticId.2⟩)
      (fun B hB A hA => by
        rcases List.mem_append.mp hB with hB | hB
        · have hne : ∀ id, (id ∈ B.waitsOn ∨ id ∈ B.edgeOutIds) → A.absId ≠ id := fun id hid heq => by
            have hfr := hfreshAbs id ((hmem_call_abs B hB).2.1 id hid); dsimp only [GState.FreshAbsId, GState.hasAbsId] at hfr; rw [List.any_eq_true.mpr ⟨A, hA, by simp [heq]⟩] at hfr; cases hfr
          exact ⟨fun hm => hne A.absId (.inl hm) rfl, fun hm => hne A.absId (.inr hm) rfl⟩
        · obtain ⟨_, rfl⟩ := mem_mkStaticOutGAbs hB
          exact ⟨fun hm => (by cases hm), fun hm => (by cases hm)⟩)
    let keepIds := (fullAbs.filter (fun B => !B.isErased tps θ)).map GRegionAbs.absId
    let keepIds_call := (callAbs.filter (fun B => !B.isErased tps θ)).map GRegionAbs.absId
    have hsplit_abs : fullAbs.filterMap (substGRegionAbsWith? true loanOf tps θ keepIds) =
        callAbs.filterMap (substGRegionAbsWith? true loanOf tps θ keepIds_call) ++
        LLBCSharp.mkStaticOutAbs staticId ((A_out LLBCSharp.staticRegion).1.map (substGValWith true loanOf θ)) := by
      dsimp only [fullAbs, staticAbs]
      rw [List.filterMap_append, mkStaticOutGAbs_filterMap_substGRegionAbsWith?_expand loanOf hnoImpStatic keepIds staticId]
      congr 1
      have hfm : ∀ {α β : Type _} (f g : α → Option β) (xs : List α), (∀ x ∈ xs, f x = g x) → xs.filterMap f = xs.filterMap g := fun f g xs hfg => by
        induction xs with
        | nil => rfl
        | cons x _ ih =>
          rw [List.filterMap_cons, List.filterMap_cons, hfg x (.head _)]
          cases g x with
          | none => exact ih fun y hy => hfg y (.tail _ hy)
          | some _ => exact congrArg (_ :: ·) (ih fun y hy => hfg y (.tail _ hy))
      refine hfm _ _ _ fun B hB => ?_
      dsimp only [substGRegionAbsWith?]; split
      · rfl
      · have hcont_eq : ∀ aid, (aid ∈ B.waitsOn ∨ aid ∈ B.edgeOutIds) → keepIds.contains aid = keepIds_call.contains aid := fun aid hid => by
          have hne : aid ≠ staticId := fun heq => hstaticId.1 (heq ▸ (hmem_call_abs B hB).2.1 aid hid)
          dsimp only [keepIds, keepIds_call, fullAbs, staticAbs]; rw [List.filter_append, List.map_append]
          apply Bool.eq_iff_iff.mpr; rw [List.contains_iff_mem, List.contains_iff_mem, List.mem_append]
          exact ⟨fun h => h.elim id fun hs => by obtain ⟨C, hC, rfl⟩ := List.mem_map.mp hs; obtain ⟨_, rfl⟩ := mem_mkStaticOutGAbs (List.mem_filter.mp hC).1; exact absurd rfl hne, Or.inl⟩
        rw [List.filter_congr fun aid hid => hcont_eq aid (.inl hid),
          List.filter_congr fun aid hid => hcont_eq aid (.inr hid)]
    have hnoPure : ∀ A ∈ fullAbs.filterMap (substGRegionAbsWith? true loanOf tps θ keepIds),
        A.noPureShr = (if A.isStatic then false else !(sig.pureShrOk && !sig.emitBack)) ∧ A.childOutTys = [] := fun A hA => by
      rw [hsplit_abs, List.mem_append] at hA
      rcases hA with hA | hA
      · rcases List.mem_filterMap.mp hA with ⟨B, hB, hres⟩; obtain ⟨_, rfl⟩ := substGRegionAbsWith?_erased_false_true loanOf hres
        have hBr : ∃ r ∈ allRegs, B.regions = [r] := by
          rcases List.mem_flatMap.mp hB with ⟨r, hr, hm⟩; split at hm <;> simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
          · subst hm; exact ⟨r, hr, rfl⟩
          · rcases hm with rfl | rfl <;> exact ⟨r, hr, rfl⟩
        obtain ⟨r, hr, hBr_eq⟩ := hBr
        have hnot_st : (LLBCSharp.RegionAbs.mk B.absId (B.regions.flatMap (mapRegion tps θ))
            (B.vals.map (substGValWith true loanOf θ) ++ absPermProjsExpandVals loanOf tps θ B.projs)
            (absPermProjsExpandProjs tps θ B.projs) (B.waitsOn.filter (keepIds_call.contains ·))
            ((B.edgeOutIds.filter (keepIds_call.contains ·)).map (·, [])) B.noPureShr).isStatic = false := by
          dsimp only [LLBCSharp.RegionAbs.isStatic]; rw [beq_eq_false_iff_ne]; intro heq_st
          have hmem_st : LLBCSharp.staticRegion ∈ B.regions.flatMap (mapRegion tps θ) := heq_st ▸ List.mem_cons_self
          rw [hBr_eq, List.flatMap_cons, List.flatMap_nil, List.append_nil] at hmem_st
          have hmem_c : LLBCSharp.staticRegion ∈ regions_c := List.mem_flatMap.mpr ⟨r, hr, hmem_st⟩
          rw [List.contains_iff_mem.mpr hmem_c] at hnoStaticReg_c; cases hnoStaticReg_c
        simp only [hnot_st, Bool.false_eq_true, ↓reduceIte]
        exact ⟨(hmem_call_abs B hB).2.2.1, by simp [LLBCSharp.RegionAbs.childOutTys, List.flatMap_map]⟩
      · have hst := LLBCSharp.isStatic_of_mem_mkStaticOutAbs hA
        obtain ⟨_, rfl⟩ := LLBCSharp.mem_mkStaticOutAbs hA
        simp [hst, LLBCSharp.RegionAbs.childOutTys]
    have hnoLoan_out_map : ∀ r σ ℓ, ((A_out r).1.any (GVal.containsLoan ℓ) = true ∨ (A_out r).2.any (GAbsProj.containsLoan ℓ) = true ∨ (M_out r).any (GAbsProj.containsLoan ℓ) = true) → loanOf σ ≠ ℓ := by
      intro r σ ℓ hl heq; subst heq
      have hr_cases : r = LLBCSharp.staticRegion ∨ r ∈ allRegs := by
        rcases hl with hl | hl | hl <;> obtain ⟨_, hp, _⟩ := List.any_eq_true.mp hl
        · exact hr_regs r (containsRegion_gen_of_explicit (projOutputGen_A1_mem_explicit hout (List.ne_nil_of_mem hp)))
        · exact hr_regs r (containsRegion_gen_of_explicit (SubstInstSig.projOutputGen_A2_mem_explicit hout (List.ne_nil_of_mem hp)))
        · obtain ⟨tp, htp, hnb, himp_r⟩ := SubstInstSig.projOutputGen_M_mem_implicit hout (List.ne_nil_of_mem hp)
          exact .inr (List.mem_append_right _ (SubstInstSig.mem_implicitRegsGen_iff.mpr ⟨tp, htp, hnb, himp_r⟩))
      rcases hr_cases with rfl | hr_all
      · rcases hl with hl | hl | hl
        · obtain ⟨w, hw, _⟩ := List.any_eq_true.mp hl
          cases hvs : (A_out LLBCSharp.staticRegion).1 with
          | nil => rw [hvs] at hw; cases hw
          | cons v₀ vs₀ =>
            have hB : GRegionAbs.mk staticId [LLBCSharp.staticRegion] (v₀ :: vs₀) [] [] [] false false false ∈ fullAbs :=
              List.mem_append_right _ (by simp [staticAbs, mkStaticOutGAbs, hvs])
            have hnl := (hnoLoan_new _ hB σ).1; dsimp only at hnl; rw [← hvs, hl] at hnl; cases hnl
        · obtain ⟨_, hp, _⟩ := List.any_eq_true.mp hl
          have hexp_st := SubstInstSig.projOutputGen_A2_mem_explicit hout (List.ne_nil_of_mem hp)
          -- An ADT with regionArgs containing staticRegion contradicts retTy.staticShapeOkOf tps = true!
          exfalso
          have hno_adt_st : ∀ {τ_r : GTy} {v_r : GVal} {A_r : LLBC.RegionVar → List GVal × List GAbsProj} {P_r M_r : LLBC.RegionVar → List GAbsProj},
              ProjOutputGen tps Ω τ_r v_r A_r P_r M_r → τ_r.staticShapeOkOf tps = true → (A_r LLBCSharp.staticRegion).2 = [] := by
            intro τ_r v_r A_r P_r M_r hpo; induction hpo with
            | symbolic _ _ | shared _ _ _ | mutPlain _ _ _ | mutNestedTvar _ _ _ _ _ _ | symProjTvar _ _ _ _ => intro _; rfl
            | pair _ _ _ ih0 ih1 => intro hs; simp only [GTy.staticShapeOkOf, Bool.and_eq_true] at hs; simp [ih0 hs.1, ih1 hs.2]
            | @symProjAdt s _ _ _ _ =>
              intro hs
              rcases s with ⟨_, _, _, _, _, _, _, _, ra, _⟩
              simp only [GTy.staticShapeOkOf, GAdtSpec.mayContainStaticOf, Bool.not_eq_true', Bool.or_eq_false_iff] at hs
              simp only [GAdtSpec.regionArgs, ite_eq_right_iff, List.contains_iff_mem]
              intro hm; rw [List.contains_iff_mem.mpr hm] at hs; cases hs.1
          rw [hno_adt_st hout hretShape] at hp; cases hp
        · obtain ⟨_, hp, _⟩ := List.any_eq_true.mp hl
          obtain ⟨tp, htp, _, himp_r⟩ := SubstInstSig.projOutputGen_M_mem_implicit hout (List.ne_nil_of_mem hp)
          exact (bne_iff_ne.mp (List.all_eq_true.mp hnoImpStatic tp htp)) himp_r
      · have hB_mem : ∃ B ∈ fullAbs, B.vals = A_in_vals r ++ (A_out r).1 ∧ B.projs = A_in_projs r ++ (A_out r).2 ++ M_out r := by
          dsimp only [fullAbs, callAbs, buildCallAbsList]; cases ho_e : (outerOf r).isEmpty
          · have ho_e' : (outerOf r).isEmpty = false := ho_e; simp only [outerOf] at ho_e'; exact ⟨_, List.mem_append_left _ (List.mem_flatMap.mpr ⟨r, hr_all, by simp only [ho_e', Bool.false_eq_true, ↓reduceIte]; exact .tail _ (.head _)⟩), rfl, rfl⟩
          · have ho_e' : (outerOf r).isEmpty = true := ho_e; simp only [outerOf] at ho_e'; exact ⟨_, List.mem_append_left _ (List.mem_flatMap.mpr ⟨r, hr_all, by simp only [ho_e', ↓reduceIte]; exact .head _⟩), rfl, rfl⟩
        rcases hB_mem with ⟨B, hB, hBv, hBp⟩; have hnl := hnoLoan_new B hB σ; rw [hBv, hBp] at hnl; rcases hl with hl | hl | hl <;> simp [hl] at hnl
    have hnoLoan_out : ∀ σ ℓ, (retVal.containsLoan ℓ = true ∨ ∃ r, (A_out r).1.any (GVal.containsLoan ℓ) = true ∨ (A_out r).2.any (GAbsProj.containsLoan ℓ) = true ∨ (M_out r).any (GAbsProj.containsLoan ℓ) = true) → loanOf σ ≠ ℓ :=
      fun σ ℓ hl => hl.elim (fun hv heq => by subst heq; rw [hnoLoan_ret σ] at hv; cases hv) (fun ⟨r, hr⟩ => hnoLoan_out_map r σ ℓ hr)
    have hreg_disj' : ∀ r ∈ LLBCSharp.staticRegion :: regions, SubstInstSig.ExplicitRegScoped tps θ r :=
      fun r hr => (List.mem_cons.mp hr).elim (fun h => h ▸ SubstInstSig.explicitRegScoped_staticRegion hval hnoImpStatic) (hreg_disj r)
    have hr_regs' : ∀ r', retTy.containsRegion tps r' = true → r' ∈ (LLBCSharp.staticRegion :: regions) ++ implicitRegsGen tps :=
      fun r' hr' => by rw [List.cons_append]; exact List.mem_cons.mpr (hr_regs r' hr')
    have hr_cnil' : ∀ c ∈ ((LLBCSharp.staticRegion :: regions) ++ implicitRegsGen tps).flatMap (mapRegion tps θ), retTy_c.collectNestedOuterRegions c = [] := by
      intro c hc; simp only [List.cons_append, List.flatMap_cons, SubstInitFinal.mapRegion_static θ hnoImpStatic, List.mem_cons] at hc
      exact hc.elim (fun h => h ▸ collectNestedOuterRegions_static_eq_nil_expand hr_shape_c) (fun h => (hcol_nil c h).2)
    obtain ⟨A_out_c, hout_c, hm_out, hn_out, hz_out⟩ := projOutputGen_subst_expand loanOf hval himp himp_none himp_uniq htp_uniq hflat_tvar hinj hreg_disj' hout hr_sh hr_exp hr_regs' hr_cnil' hfreshLoan hnoLoan_out
    have hM_static_nil : M_out LLBCSharp.staticRegion = [] := by
      by_cases hne : M_out LLBCSharp.staticRegion = []; exact hne
      obtain ⟨tp, htp, _, himp_r⟩ := SubstInstSig.projOutputGen_M_mem_implicit hout hne
      exact absurd himp_r (bne_iff_ne.mp (List.all_eq_true.mp hnoImpStatic tp htp))
    have hA_out_static : (A_out_c LLBCSharp.staticRegion).1 = (A_out LLBCSharp.staticRegion).1.map (substGValWith true loanOf θ) := by
      have hm_st := (hm_out LLBCSharp.staticRegion LLBCSharp.staticRegion (List.mem_append_left _ List.mem_cons_self)
        (by rw [SubstInitFinal.mapRegion_static θ hnoImpStatic]; exact List.mem_cons_self)).1
      rw [hm_st, hM_static_nil]; simp [absPermProjsExpandVals]
    let A_in_c : LLBC.RegionVar → List LLBCSharp.Val × List LLBCSharp.AbsProj := fun c =>
      match allRegs.find? (fun r => (mapRegion tps θ r).contains c) with
      | some r => ((A_in_vals r).map (substGValWith true loanOf θ) ++ absPermProjsExpandVals loanOf tps θ (A_in_projs r), absPermProjsExpandProjs tps θ (A_in_projs r)) | none => ([], [])
    have hA_in : ∀ r ∈ allRegs, ∀ c ∈ mapRegion tps θ r,
        (A_in_c c).1 = (A_in_vals r).map (substGValWith true loanOf θ) ++ absPermProjsExpandVals loanOf tps θ (A_in_projs r) ∧ (A_in_c c).2 = absPermProjsExpandProjs tps θ (A_in_projs r) := fun r hr c hc => by
      have hpre : allRegs.find? (fun r => (mapRegion tps θ r).contains c) = some r := by
        suffices hsuff : ∀ xs : List LLBC.RegionVar, (∀ x ∈ xs, SubstGInstSig.ScopedReg tps θ x) → r ∈ xs → xs.find? (fun r => (mapRegion tps θ r).contains c) = some r from hsuff allRegs hall_sc hr
        intro xs hxs hr_xs; induction xs with | nil => cases hr_xs | cons r₀ _ ih =>
          dsimp only [List.find?]; cases hct : (mapRegion tps θ r₀).contains c
          · exact ih (fun x hx => hxs x (.tail _ hx)) ((List.mem_cons.mp hr_xs).resolve_left fun h => by subst h; rw [List.contains_iff_mem.mpr hc] at hct; cases hct)
          · rw [SubstGInstSig.mapRegion_inj_of_scoped hval himp_uniq htp_uniq (hxs r₀ (.head _)) (hxs r hr_xs) (List.contains_iff_mem.mp hct) hc]
      dsimp only [A_in_c]; rw [hpre]; exact ⟨rfl, rfl⟩
    let absIds_c := allRegs.filterMap (fun r => if (mapRegion tps θ r).isEmpty then none else some (mainIdOf r))
    have hdummy := SubstGInstSigMain.buildCallAbsList_filterMap_flat hval himp_uniq hreg_disj hnodupRegs htp_nodup hlenAbs hlenImp paramTys retTy hlenPipe hnodupAbs
      (A_in_vals := fun _ => []) (A_in_projs := fun _ => []) (P_in := fun _ => []) (A_out := fun _ => ([], [])) (P_out := fun _ => []) (M_out := fun _ => []) false (A_in_c := fun _ => ([], [])) (A_out_c := fun _ => ([], []))
      (fun _ _ _ _ => ⟨rfl, rfl⟩) (fun _ _ _ _ => ⟨rfl, rfl⟩) hflat_o
    have hpipe_ne_main : ∀ id ∈ pipeIds, ∀ r' ∈ allRegs, mainIdOf r' ≠ id := fun id hid r' hr' heq => by
      have hnd_p := hnodupAbs; rw [List.nodup_append, List.nodup_append] at hnd_p
      exact (List.mem_append.mp (hmid_in_imp r' hr')).elim (fun hm => hnd_p.1.2.2 _ hm _ hid heq)
        (fun hm => hnd_p.2.2 _ (List.mem_append_right _ hid) _ hm heq.symm)
    have hno_pipe_keep : ∀ id ∈ pipeIds, id ∉ keepIds_call := fun id hid hmem => by
      simp only [keepIds_call, List.mem_map, List.mem_filter] at hmem; rcases hmem with ⟨B, ⟨hB, hner⟩, rfl⟩
      simp only [Bool.not_eq_true'] at hner; rcases List.mem_flatMap.mp hB with ⟨r', hr', hmem'⟩
      cases ho_e : (outerOf r').isEmpty
      · have ho_e' : (outerOf r').isEmpty = false := ho_e; simp only [outerOf] at ho_e'
        simp only [ho_e', Bool.false_eq_true, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false] at hmem'
        rcases hmem' with rfl | rfl
        · cases hmr : mapRegion tps θ r' with
          | nil => dsimp only [GRegionAbs.isErased] at hner; simp [hmr] at hner; rw [(hreg_disj r' hner).mapRegion_eq] at hmr; cases hmr
          | cons c' _ => rw [hflat_o r' hr' c' (hmr ▸ .head _)] at ho_e; cases ho_e
        · exact hpipe_ne_main _ hid r' hr' rfl
      · have ho_e' : (outerOf r').isEmpty = true := ho_e; simp only [outerOf] at ho_e'
        simp only [ho_e', ↓reduceIte, List.mem_singleton] at hmem'; subst hmem'; exact hpipe_ne_main _ hid r' hr' rfl
    have hnew_eq : callAbs.filterMap (substGRegionAbsWith? true loanOf tps θ keepIds_call) =
        (absIds_c.zip regions_c).map (fun (id, ρ) =>
          { absId := id, regions := [ρ], vals := (A_in_c ρ).1 ++ (A_out_c ρ).1, projs := (A_in_c ρ).2 ++ (A_out_c ρ).2, noPureShr := !(sig.pureShrOk && !sig.emitBack) }) := by
      have hfm_fm : ∀ {α β γ : Type _} (f : α → List β) (g : β → Option γ) (xs : List α), (xs.flatMap f).filterMap g = xs.flatMap (fun x => (f x).filterMap g) :=
        fun _ _ xs => by induction xs <;> simp [List.flatMap_cons, List.filterMap_append, *]
      dsimp only [callAbs, buildCallAbsList, absIds_c, regions_c]; rw [hfm_fm]
      suffices hsub_ind : ∀ xs : List LLBC.RegionVar, (∀ r ∈ xs, r ∈ allRegs) →
          (xs.flatMap (fun r =>
            (if (outerOf r).isEmpty then
              [{ absId := mainIdOf r, regions := [r], vals := A_in_vals r ++ (A_out r).1, projs := A_in_projs r ++ (A_out r).2 ++ M_out r, waitsOn := [],
                 edgeOutIds := (nestedRegs.filter (fun r_in => (outerOf r_in).contains r)).filterMap (fun r_in => (pipePairs.find? (fun p => p.2 == r_in)).map Prod.fst),
                 isImplicit := !(regions.contains r), isPipe := false, noPureShr := !(sig.pureShrOk && !sig.emitBack) }]
            else let id_pipe := ((pipePairs.find? (fun p => p.2 == r)).map Prod.fst).getD 0
              [{ absId := id_pipe, regions := [r], vals := [], projs := P_in r ++ P_out r, waitsOn := (outerOf r).filterMap (fun ρ => (mainPairs.find? (fun p => p.2 == ρ)).map Prod.fst),
                 edgeOutIds := [mainIdOf r], isImplicit := !(regions.contains r), isPipe := true, noPureShr := !(sig.pureShrOk && !sig.emitBack) },
               { absId := mainIdOf r, regions := [r], vals := A_in_vals r ++ (A_out r).1, projs := A_in_projs r ++ (A_out r).2 ++ M_out r, waitsOn := [id_pipe], edgeOutIds := [],
                 isImplicit := !(regions.contains r), isPipe := false, noPureShr := !(sig.pureShrOk && !sig.emitBack) }]).filterMap (substGRegionAbsWith? true loanOf tps θ keepIds_call))) =
          ((xs.filterMap (fun r => if (mapRegion tps θ r).isEmpty then none else some (mainIdOf r))).zip (xs.flatMap (mapRegion tps θ))).map (fun (id, ρ) =>
            { absId := id, regions := [ρ], vals := (A_in_c ρ).1 ++ (A_out_c ρ).1, projs := (A_in_c ρ).2 ++ (A_out_c ρ).2, noPureShr := !(sig.pureShrOk && !sig.emitBack) }) from hsub_ind allRegs fun _ h => h
      intro xs hxs; induction xs with | nil => rfl | cons r _ ih =>
        have hr := hxs r (.head _); have ih' := ih fun x hx => hxs x (.tail _ hx); rw [List.flatMap_cons, List.filterMap_cons, List.flatMap_cons]
        rcases SubstGInstSigMain.mapRegion_eq_nil_or_singleton hval himp_uniq (hall_sc r hr) with hnil | ⟨c, hc⟩
        · simp only [hnil, List.isEmpty_nil, ↓reduceIte, List.nil_append]
          have hr_not_reg : r ∉ regions := fun hr' => by rw [(hreg_disj r hr').mapRegion_eq] at hnil; cases hnil
          have he_nil : ∀ B : GRegionAbs, B.regions = [r] → B.isImplicit = true → B.isErased tps θ = true := fun B hBr hBi => by simp [GRegionAbs.isErased, hBr, hBi, hnil]
          cases (outerOf r).isEmpty <;> simp only [Bool.false_eq_true, ↓reduceIte, List.filterMap_cons, List.filterMap_nil]
          · rw [substGRegionAbsWith?_eq_none_of_isErased loanOf (he_nil _ rfl (by simp [hr_not_reg]))]; dsimp only
            rw [substGRegionAbsWith?_eq_none_of_isErased loanOf (he_nil _ rfl (by simp [hr_not_reg]))]; exact ih'
          · rw [substGRegionAbsWith?_eq_none_of_isErased loanOf (he_nil _ rfl (by simp [hr_not_reg]))]; exact ih'
        · have ho_emp : (outerOf r).isEmpty = true := by rw [hflat_o r hr c (hc ▸ .head _)]; rfl
          have hedges_nil : ((nestedRegs.filter (fun r_in => (outerOf r_in).contains r)).filterMap (fun r_in => (pipePairs.find? (fun p => p.2 == r_in)).map Prod.fst)).filter (keepIds_call.contains ·) = [] :=
            List.filter_eq_nil_iff.mpr fun _ hid => by
              rcases List.mem_filterMap.mp hid with ⟨_, _, ho⟩; rcases Option.map_eq_some_iff.mp ho with ⟨p, hp, rfl⟩
              simp [hno_pipe_keep p.1 (hpp_fst ▸ List.mem_map.mpr ⟨p, List.mem_of_find?_eq_some hp, rfl⟩)]
          have hain := hA_in r hr c (hc ▸ .head _); have haout := hm_out r c (by rw [List.cons_append]; exact List.mem_cons_of_mem _ hr) (hc ▸ .head _)
          have hvals_eq : (A_in_vals r ++ (A_out r).1).map (substGValWith true loanOf θ) ++ absPermProjsExpandVals loanOf tps θ (A_in_projs r ++ (A_out r).2 ++ M_out r) = (A_in_c c).1 ++ (A_out_c c).1 := by
            rw [List.map_append, absPermProjsExpandVals_append, absPermProjsExpandVals_append, hain.1, haout.1, projOutputGen_epv_A2_nil loanOf (θ := θ) r hout, List.append_nil]
            rcases (hcomm r hr).1 with h | h <;> simp [h, List.append_assoc]
          have hprojs_eq : absPermProjsExpandProjs tps θ (A_in_projs r ++ (A_out r).2 ++ M_out r) = (A_in_c c).2 ++ (A_out_c c).2 := by
            rw [absPermProjsExpandProjs_append, absPermProjsExpandProjs_append, hain.2, haout.2, absPermProjsExpandProjs_append, List.append_assoc]
          simp only [ho_emp, ↓reduceIte, hc, List.isEmpty_cons, Bool.false_eq_true, List.cons_append, List.nil_append, List.zip_cons_cons, List.map_cons, List.filterMap_cons, List.filterMap_nil]
          rw [substGRegionAbsWith?_singleton_of_nonempty loanOf rfl hc]; dsimp only; simp only [hedges_nil, List.filter_nil, List.map_nil]; rw [hvals_eq, hprojs_eq]; exact congrArg (_ :: ·) ih'
    have hpart_c : LLBCSharp.InstSig.projPartitionOk (substGStateWith true loanOf tps θ Ω) (regions_c.flatMap (fun c => (A_in_c c).2)) = true := by
      have hp0 := projPartitionOkGen_subst_expand loanOf hval himp himp_none himp_uniq htp_uniq her
        (fun σ τ R hm => by
          rcases List.mem_flatMap.mp hm with ⟨r, hr, hmr⟩; obtain ⟨hpi⟩ := hin r hr
          exact SubstGInstSigMain.projInputs_projBorrows_scoped (hall_sc r hr) hpi hp_exp
            (fun τ' hτ' r' hr' => (hp_regs τ' hτ' r' hr').elim (fun h => h ▸ SubstGInstSig.scopedReg_staticRegion hval hnoImpStatic) (hall_sc r')) σ τ R hmr)
        habs_sc hprojPart
      rwa [flatMap_A_in_projs_eq_expand hval himp_uniq hall_sc (fun r hr c hc => (hA_in r hr c hc).2)
        (fun r hr hnil => by obtain ⟨hpi⟩ := hin r hr; rw [filterMap_isFlatRefMut_absProj_eq, List.filterMap_eq_nil_iff.mpr (SubstGInstSigMain.projInputs_mapRegion_nil_empty hnil hpi hp_exp).2.1]; rfl)]
    have hdisj_c : ∀ v ∈ argVals.map (substGValWith true loanOf θ), ∀ ℓ,
        ((substGValWith true loanOf θ retVal).containsLoan ℓ = true ∨ LLBCSharp.AbsMap.containsLoan A_out_c ℓ) → v.containsLoan ℓ = false := by
      intro v hv ℓ hdisj; rcases List.mem_map.mp hv with ⟨v₀, hv₀, rfl⟩; rw [Bool.eq_false_iff, ne_eq]; intro hvl
      rcases SubstInitFinal.containsLoan_substGValWith_imp true loanOf θ ℓ hvl with hv₀_l | ⟨_, σ, hv₀_s, hσ_eq⟩
      · rcases hdisj with hret | hc_out
        · rcases SubstInitFinal.containsLoan_substGValWith_imp true loanOf θ ℓ hret with hret_l | ⟨_, σ', _, hσ'⟩
          · have hf := hdisjOut v₀ hv₀ ℓ (.inl hret_l); rw [hv₀_l] at hf; cases hf
          · have hv_nl := hnoLoan_args v₀ hv₀ σ'; rw [hσ'] at hv_nl; rw [hv_nl] at hv₀_l; cases hv₀_l
        · rcases (absMap_expand_contains_props loanOf (P := P_out) hm_out hz_out).2 ℓ hc_out with ⟨r, hr_out⟩ | ⟨σ', _, hσ'⟩
          · have hf := hdisjOut v₀ hv₀ ℓ (.inr ⟨r, hr_out.elim .inl (fun h => h.elim (fun h => .inr (.inl h)) (fun h => .inr (.inr (.inr h))))⟩); rw [hv₀_l] at hf; cases hf
          · have hv_nl := hnoLoan_args v₀ hv₀ σ'; rw [hσ'] at hv_nl; rw [hv_nl] at hv₀_l; cases hv₀_l
      · subst hσ_eq; rcases hdisj with hret | hc_out
        · rcases SubstInitFinal.containsLoan_substGValWith_imp true loanOf θ (loanOf σ) hret with hret_l | ⟨_, σ', hret_s, hσ'⟩
          · rw [hnoLoan_ret σ] at hret_l; cases hret_l
          · exact hargNotFreshSym v₀ hv₀ σ hv₀_s ((projOutputGen_freshSym_of_containsSym hout).1 σ (hinj hσ' ▸ hret_s))
        · rcases (absMap_expand_contains_props loanOf (P := P_out) hm_out hz_out).2 (loanOf σ) hc_out with ⟨r, hr_out⟩ | ⟨σ', hm_sym', hσ'⟩
          · exact hnoLoan_out_map r σ (loanOf σ) hr_out rfl
          · have hfr' : Ω.FreshSym σ := by
              rcases hinj hσ' ▸ hm_sym' with ⟨r, hr | hr | hr | hr⟩ <;>
                first | exact (projOutputGen_freshSym_of_containsSym hout).2.1 r σ hr | exact (projOutputGen_freshSym_of_containsSym hout).2.2.1 r σ hr |
                  exact (projOutputGen_freshSym_of_containsSym hout).2.2.2.1 r σ hr | exact (projOutputGen_freshSym_of_containsSym hout).2.2.2.2 r σ hr
            exact hargNotFreshSym v₀ hv₀ σ hv₀_s hfr'
    have hself_c : LLBCSharp.hasSelfNestedMutTys paramTys_c retTy_c = false := by
      have hself_un := hself; simp only [Bool.and_eq_true, List.all_eq_true, Bool.not_eq_true'] at hself_un
      dsimp only [LLBCSharp.hasSelfNestedMutTys, LLBCSharp.hasSelfNestedMut, paramTys_c, retTy_c]; rw [Bool.or_eq_false_iff, List.map_map]
      refine ⟨?_, SubstInstSig.hasSelfNestedMutGen_subst hval himp himp_none himp_uniq hself_un.2 hr_sh hr_exp⟩
      cases h : (paramTys.map ((fun τ => ("", τ)) ∘ substGTySym θ)).any (fun (_, τ) => τ.hasSelfNestedMut); rfl
      rcases List.any_eq_true.mp h with ⟨⟨_, τ_c⟩, hm, hτ_c⟩; rcases List.mem_map.mp hm with ⟨τ, hτ, heq⟩; injection heq with _ hτ_eq; subst hτ_eq
      have hff := SubstInstSig.hasSelfNestedMutGen_subst hval himp himp_none himp_uniq (hself_un.1 τ hτ) (hp_sh τ hτ) (hp_exp τ hτ)
      dsimp only at hτ_c; rw [hff] at hτ_c; cases hτ_c
    have hinst : LLBCSharp.InstSig (substGStateWith true loanOf tps θ Ω) regions_c paramTys_c
        (argVals.map (substGValWith true loanOf θ)) retTy_c (fullAbs.filterMap (substGRegionAbsWith? true loanOf tps θ keepIds)) (substGValWith true loanOf θ retVal) := by
      rw [hsplit_abs, hnew_eq, ← hA_out_static]
      exact LLBCSharp.InstSig.mk hdummy.1 hdummy.2.1
        (fun id hid => substGStateWith_freshAbsId true loanOf tps θ (hfreshAbs id (hdummy.2.2.1 id hid)))
        (wellTypedArgsGen_subst_expand loanOf hval himp himp_none himp_uniq hflat_tvar hnoImpStatic her htyped hp_nv hp_nt hp_sh hp_st hp_exp hp_regs hp_cnil)
        (fun c hc => by
          rcases List.mem_flatMap.mp hc with ⟨r, hr, hcr⟩; obtain ⟨hpi⟩ := hin r hr; rw [(hA_in r hr c hcr).1, (hA_in r hr c hcr).2]
          exact (projInputsGen_subst_expand loanOf hval himp himp_none himp_uniq htp_uniq hflat_tvar hnoImpStatic (sigRegs := regions) hnoStaticReg.2 hreg_disj (fun _ => Iff.rfl) hr hcr hpi htyped hp_nv hp_nt hp_sh hp_st hp_exp hp_regs hp_cnil).1)
        hout_c
        (fun v hv ℓ hℓ => by
          rcases List.mem_map.mp hv with ⟨v₀, hv₀, rfl⟩
          obtain ⟨h, v_shr, hlook⟩ := hshrValid v₀ hv₀ ℓ (by rwa [← substGValWith_containsBorrowShrRes true loanOf θ ℓ v₀])
          exact ⟨substGHole h, substGValWith true loanOf θ v_shr, substGStateWith_lookupHole? true loanOf tps θ her hlook⟩)
        hdisj_c hpart_c
        (opaqueSharedRetOkGen_subst_expand loanOf hval himp himp_none himp_uniq htp_uniq htyped hp_sh hp_exp
          (fun τ hτ r hr => (hp_regs τ hτ r hr).elim (fun h => h ▸ SubstGInstSig.scopedReg_staticRegion hval hnoImpStatic) (hall_sc r))
          hr_sh hr_exp (fun r hr => (hr_regs r hr).elim (fun h => h ▸ SubstGInstSig.scopedReg_staticRegion hval hnoImpStatic) (hall_sc r)) hopaqueRet)
        hni hself_c (!(sig.pureShrOk && !sig.emitBack)) staticId
        (fun hm => hstaticId.1 (hdummy.2.2.1 staticId hm))
        (substGStateWith_freshAbsId true loanOf tps θ hstaticId.2) hnoStaticReg_c hp_shape_c hr_shape_c
    have hmem_full_abs : ∀ B ∈ fullAbs, B.vals = [] ∨ absPermProjsExpandVals loanOf tps θ B.projs = [] := fun B hB =>
      (List.mem_append.mp hB).elim (fun h => (hmem_call_abs B h).2.2.2) (fun h => by obtain ⟨_, rfl⟩ := mem_mkStaticOutGAbs h; exact .inr rfl)
    have her_post : ErasedAbsEmptyVals tps θ (Ω.pushAbsList fullAbs) := fun B hB hBer => by
      rcases List.mem_append.mp hB with hB | hB; exact her B hB hBer
      rcases List.mem_append.mp hB with hB | hB_st
      · rcases List.mem_flatMap.mp hB with ⟨r, hr, hmem⟩
        have hnil : mapRegion tps θ r = [] := by
          cases hmr : mapRegion tps θ r
          · rfl
          · exfalso
            have hBr : B.regions = [r] := by
              split at hmem <;> simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
              · subst hmem; rfl
              · rcases hmem with rfl | rfl <;> rfl
            dsimp only [GRegionAbs.isErased] at hBer; simp [hBr, hmr] at hBer
        obtain ⟨hpi⟩ := hin r hr; obtain ⟨hinv, hinm, hinp⟩ := SubstGInstSigMain.projInputs_mapRegion_nil_empty hnil hpi hp_exp; obtain ⟨houtv, hMnv, hA2p, hMp⟩ := hn_out r hnil
        have hA2_none := substGAbsProj_none_of_expand_nil loanOf (projOutputGen_epv_A2_nil loanOf (θ := θ) r hout) hA2p; have hM_none := substGAbsProj_none_of_expand_nil loanOf hMnv hMp
        have hmain : ∀ B' : GRegionAbs, B'.vals = A_in_vals r ++ (A_out r).1 → B'.projs = A_in_projs r ++ (A_out r).2 ++ M_out r → B'.vals = [] ∧ ∀ p ∈ B'.projs, substGAbsProj? tps θ p = none := fun B' hBv hBp => by
          rw [hBv, hBp]; exact ⟨by simp [hinv, houtv], fun p hp => by simp only [List.mem_append] at hp; rcases hp with (h | h) | h <;> first | exact hinm p h | exact hA2_none p h | exact hM_none p h⟩
        split at hmem <;> simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
        · subst hmem; exact hmain _ rfl rfl
        · rcases hmem with rfl | rfl
          · exact ⟨rfl, fun p hp => (List.mem_append.mp hp).elim (hinp p) (projOutputGen_P_mapRegion_nil hout hnil p)⟩
          · exact hmain _ rfl rfl
      · obtain ⟨_, rfl⟩ := mem_mkStaticOutGAbs hB_st
        simp [GRegionAbs.isErased] at hBer
    exact ⟨hinst, hpush, hnoPure, hmem_full_abs, her_post⟩

end GInstSigExpand

/-! ## Section 3: Statement & Call Lowering (`expandRefMut = true` + Merges + `.callSymbolic`) -/

section StmtLoweringExpandCall

private theorem list_eq_singleton_headD_expand {α : Type _} (xs : List α) (d : α) (h : xs.length = 1) : [xs.headD d] = xs := by
  cases xs with | nil => simp at h | cons _ xs => cases xs with | nil => rfl | cons _ _ => simp at h

private theorem evalArgsGen_envTypesPreservedStrong_expand (loanOf : LLBCSharp.SymId → LLBC.Loan) (tps : List TyParamDecl) (θ : TySubst) :
    ∀ {Ω Ω' : GState} {args : List GOperand} {vs : List GVal} (h : EvalArgsGen tps Ω args vs Ω'),
      ErasedAbsEmptyVals tps θ Ω → h.MoveTyEq → EnvTypesPreservedStrong (substGStateWith true loanOf tps θ Ω) (substGStateWith true loanOf tps θ Ω')
  | _, _, _, _, .nil _, _, _ => EnvTypesPreservedStrong.refl _
  | _, _, _, _, .cons h₀ hrest, her, hmt => EnvTypesPreservedStrong.trans (evalOpGen_envTypesPreservedStrong_expand loanOf tps θ h₀ her hmt.1)
      (evalArgsGen_envTypesPreservedStrong_expand loanOf tps θ hrest (evalOpGen_erasedAbsEmptyVals tps θ her h₀) hmt.2)

theorem evalArgsGen_envTypesPreserved_expand (loanOf : LLBCSharp.SymId → LLBC.Loan) (tps : List TyParamDecl) (θ : TySubst)
    {Ω Ω' : GState} {args : List GOperand} {vs : List GVal} (h : EvalArgsGen tps Ω args vs Ω') (her : ErasedAbsEmptyVals tps θ Ω) (hmt : h.MoveTyEq) :
    (substGStateWith true loanOf tps θ Ω).envTypesPreserved (substGStateWith true loanOf tps θ Ω') = Bool.true :=
  (evalArgsGen_envTypesPreservedStrong_expand loanOf tps θ h her hmt).to_envTypesPreserved

private theorem funDecl_nestedInnerRegions_eq_expand (fd : LLBCSharp.FunDecl) :
    fd.nestedInnerRegions = LLBCSharp.nestedInnerRegionsOf fd.regions (fd.params.map Prod.snd) fd.retTy := by
  have hfp : ∀ ρ, ((fd.params.map Prod.snd).map (fun τ => (("", τ) : LLBC.Var × LLBCSharp.Ty))).flatMap (fun (_, τ) => τ.collectNestedOuterRegions ρ) =
      fd.params.flatMap (fun (_, τ) => τ.collectNestedOuterRegions ρ) := fun ρ => by
    induction fd.params with | nil => rfl | cons _ _ ih => dsimp only [List.map_cons, List.flatMap_cons]; exact congrArg (_ ++ ·) ih
  dsimp only [LLBCSharp.FunDecl.nestedInnerRegions, LLBCSharp.nestedInnerRegionsOf]
  exact List.filter_congr fun ρ _ => by simp only [LLBCSharp.isNestedInnerRegion, LLBCSharp.outerRegionsOfInner, hfp]

private theorem funDecl_callExpectedChildTys_of_nestedInner_nil_expand (fd : LLBCSharp.FunDecl)
    (hni : LLBCSharp.nestedInnerRegionsOf fd.regions (fd.params.map Prod.snd) fd.retTy = []) :
    fd.callExpectedChildTys = List.replicate fd.regions.length [] := by
  dsimp only [LLBCSharp.FunDecl.callExpectedChildTys]; rw [funDecl_nestedInnerRegions_eq_expand, hni]
  have hflat : ∀ rs : List LLBC.RegionVar, (rs.flatMap fun ρ => if ([] : List LLBC.RegionVar).contains ρ then [fd.remSlotTysFor ρ, []] else [fd.outerChildDataTysAt ρ]) =
      rs.map fd.outerChildDataTysAt := fun rs => by
    induction rs with | nil => rfl | cons _ _ ih =>
      dsimp only [List.flatMap_cons, List.contains_nil, Bool.false_eq_true, ↓reduceIte, List.singleton_append, List.map_cons]; exact congrArg (_ :: ·) ih
  rw [hflat]; have hzero : ∀ ρ, fd.outerChildDataTysAt ρ = [] := fun ρ => by simp [LLBCSharp.FunDecl.outerChildDataTysAt, hni]
  induction fd.regions with | nil => rfl | cons r _ ih => simp [hzero r, ih, List.replicate]

private theorem instSig_newAbs_length_of_nested_nil {Ω : LLBCSharp.State} {regions : List LLBC.RegionVar} {paramTys : List LLBCSharp.Ty}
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

theorem symEvalStmtGen_callSymbolic_lower_expand {E : Effect} {R : Type} {prog : LLBCSharp.Prog} {fnEnv : LLBCSharp.FnEnv E}
    (loanOf : LLBCSharp.SymId → LLBC.Loan) {tps : List TyParamDecl} {fnRegs : List LLBC.RegionVar} {θ : TySubst} (hval : ValidTySubst tps fnRegs θ)
    (himp : ∀ tp ∈ tps, tp.noBorrows = false → ∃ r_tp, tp.implicitRegion = some r_tp)
    (himp_none : ∀ tp ∈ tps, tp.noBorrows = true → tp.implicitRegion = none)
    (himp_uniq : ∀ tp ∈ tps, ∀ tp' ∈ tps, tp'.id ≠ tp.id → tp.implicitRegion.isSome → tp'.implicitRegion ≠ tp.implicitRegion)
    (htp_uniq : ∀ tp₁ ∈ tps, ∀ tp₂ ∈ tps, tp₁.id = tp₂.id → tp₁.implicitRegion = tp₂.implicitRegion)
    (htp_nodup : (tps.map TyParamDecl.id).Nodup)
    (hflat_tvar : ∀ tp ∈ tps, SubstInstSig.flatTvarShapeOk true (LLBCSharp.toSymbolicTy (θ tp.id)) = true)
    (hinj : Function.Injective loanOf) {Ω₀ Ω_n Ω_abs Ω' : GState} {dest : GPlace} {fnName : LLBC.FunName}
    {args : List GOperand} {sig : GFunSig} {tyInst : TyVar → GTy} {regMap : LLBC.RegionVar → LLBC.RegionVar}
    {argVals : List GVal} {newAbs : List GRegionAbs} {v_out v_p : GVal} {u : LLBCSharp.Unnamed} {fd : LLBCSharp.FunDecl}
    (her : ErasedAbsEmptyVals tps θ Ω₀) (hfd : prog.findFun? fnName = some fd)
    (hfd_regs : fd.regions = (sig.regions.map regMap ++ implicitRegsGen tps).flatMap (mapRegion tps θ))
    (hfd_params : fd.params.map Prod.snd = (sig.params.map (fun (_, τ) => mapRegionsGTy regMap (substGTyGen tyInst τ))).map (substGTySym θ))
    (hfd_retTy : fd.retTy = substGTySym θ (mapRegionsGTy regMap (substGTyGen tyInst sig.retTy)))
    (hfd_outlives : fd.outlives = []) (hfd_pure : fd.isPureShrCallee = (sig.pureShrOk && !sig.emitBack))
    (hargs : EvalArgsGen tps Ω₀ args argVals Ω_n) (htys_args : (substGStateWith true loanOf tps θ Ω₀).envTypesPreserved (substGStateWith true loanOf tps θ Ω_n) = Bool.true)
    (hinst : GInstSig tps sig tyInst regMap Ω_n argVals v_out newAbs Ω_abs) (hupd : UpdatePlaceGen Ω_abs dest v_out v_p Ω') (hfresh : Ω'.lookupIdent? (.unnamed u) = none)
    (hreg_disj : ∀ r ∈ sig.regions.map regMap, SubstInstSig.ExplicitRegScoped tps θ r) (hp_nv : ∀ v ∈ argVals, v.noRawPtrRegionsOf tps = true)
    (hp_nt : ∀ τ ∈ sig.params.map (fun (_, τ) => mapRegionsGTy regMap (substGTyGen tyInst τ)), τ.noRawPtrRegionsOf tps = true)
    (hp_sh : ∀ τ ∈ sig.params.map (fun (_, τ) => mapRegionsGTy regMap (substGTyGen tyInst τ)), τ.nestedMutShapeOkGen tps = true)
    (hp_exp : ∀ τ ∈ sig.params.map (fun (_, τ) => mapRegionsGTy regMap (substGTyGen tyInst τ)), ∀ ρ ∈ τ.allExplicitRegions, SubstInstSig.ExplicitRegScoped tps θ ρ)
    (hp_regs : ∀ τ ∈ sig.params.map (fun (_, τ) => mapRegionsGTy regMap (substGTyGen tyInst τ)),
      ∀ r, τ.containsRegion tps r = true → r = LLBCSharp.staticRegion ∨ r ∈ sig.regions.map regMap ++ implicitRegsGen tps)
    (hr_sh : (mapRegionsGTy regMap (substGTyGen tyInst sig.retTy)).nestedMutShapeOkGen tps = true)
    (hr_exp : ∀ ρ ∈ (mapRegionsGTy regMap (substGTyGen tyInst sig.retTy)).allExplicitRegions, SubstInstSig.ExplicitRegScoped tps θ ρ)
    (hr_regs : ∀ r, (mapRegionsGTy regMap (substGTyGen tyInst sig.retTy)).containsRegion tps r = true →
      r = LLBCSharp.staticRegion ∨ r ∈ sig.regions.map regMap ++ implicitRegsGen tps)
    (habs_sc : ∀ A ∈ Ω_n.abs, ∀ σ τ R, GAbsProj.projLoans σ τ R ∈ A.projs →
      τ.nestedMutShapeOkGen tps = true ∧ (∀ ρ ∈ τ.allExplicitRegions, SubstInstSig.ExplicitRegScoped tps θ ρ) ∧
      (∀ r, τ.containsRegion tps r = true → SubstGInstSig.ScopedReg tps θ r) ∧ (∀ r ∈ R, SubstGInstSig.ScopedReg tps θ r) ∧ (∀ r ∈ R, τ.containsRegion tps r = true))
    (hfreshEdges : ∀ A ∈ Ω_n.abs, ∀ id ∈ A.waitsOn ++ A.edgeOutIds, ¬ Ω_n.FreshAbsId id) (hni : LLBCSharp.nestedInnerRegionsOf fd.regions (fd.params.map Prod.snd) fd.retTy = [])
    (hfreshLoan : ∀ σ, Ω_n.FreshLoan (loanOf σ)) (hnoLoan_args : ∀ v ∈ argVals, ∀ σ, v.containsLoan (loanOf σ) = false) (hnoLoan_ret : ∀ σ, v_out.containsLoan (loanOf σ) = false)
    (hnoLoan_new : ∀ B ∈ newAbs, ∀ σ, B.vals.any (GVal.containsLoan (loanOf σ)) = false ∧ B.projs.any (GAbsProj.containsLoan (loanOf σ)) = false)
    (hargNotFreshSym : ∀ v ∈ argVals, ∀ σ, v.containsSym σ = true → ¬ Ω_n.FreshSym σ) (k : LLBCSharp.ContITree E R) :
    let keepIds := (newAbs.filter (fun B => !B.isErased tps θ)).map GRegionAbs.absId
    let newAbs_c := newAbs.filterMap (substGRegionAbsWith? true loanOf tps θ keepIds)
    LLBCSharp.SymEvalStmtITree prog fnEnv (substGStateWith true loanOf tps θ Ω₀) (substGStmtSym θ (.call dest fnName args))
      [(.unit, substGStateWith true loanOf tps θ (Ω'.setIdent (.unnamed u) v_p))] [k]
      (LLBCSharp.applyCallSymbolicITree fnEnv (substGStateWith true loanOf tps θ Ω₀) (substGPlaceSym θ dest) fnName
        (args.map (substGOperandSym θ)) fd newAbs_c (substGValWith true loanOf θ v_out) (substGValWith true loanOf θ v_p) u k) ∧
    ErasedAbsEmptyVals tps θ (Ω'.setIdent (.unnamed u) v_p) := by
  have her_n := evalArgsGen_erasedAbsEmptyVals tps θ her hargs
  have hni_raw : LLBCSharp.nestedInnerRegionsOf ((sig.regions.map regMap ++ implicitRegsGen tps).flatMap (mapRegion tps θ))
      ((sig.params.map (fun (_, τ) => mapRegionsGTy regMap (substGTyGen tyInst τ))).map (substGTySym θ)) (substGTySym θ (mapRegionsGTy regMap (substGTyGen tyInst sig.retTy))) = [] := by
    rw [← hfd_regs, ← hfd_params, ← hfd_retTy]; exact hni
  obtain ⟨hinst_c, habs_eq, hmeta, _, her_abs⟩ := gInstSig_subst_expand loanOf hval himp himp_none himp_uniq htp_uniq htp_nodup hflat_tvar hinj
    hinst her_n hreg_disj hp_nv hp_nt hp_sh hp_exp hp_regs hr_sh hr_exp hr_regs habs_sc hfreshEdges hni_raw hfreshLoan hnoLoan_args hnoLoan_ret hnoLoan_new hargNotFreshSym
  obtain ⟨hc, hres_c, hlook_c, hover_c, hupd_c, hsize_p, hsize_v, hty_p_eq, hty_out_eq⟩ := updatePlaceGen_substWith true loanOf tps θ her_abs hupd
  have hnoImpStatic : tps.all (fun tp => tp.implicitRegion != some LLBCSharp.staticRegion) = true := by
    cases hinst; assumption
  have hret_regs_c : ∀ ρ ∈ fd.retTy.nonStaticRegions, ρ ∈ fd.regions := fun ρ hρ => by
    dsimp only [LLBCSharp.Ty.nonStaticRegions] at hρ
    obtain ⟨hρ_all, hρ_ne⟩ := List.mem_filter.mp hρ; rw [bne_iff_ne] at hρ_ne
    rw [hfd_retTy, SubstInstSig.substGTySym_allRegions_eq_flatMap hval himp himp_uniq _ hr_sh (fun r hr => (hr_exp r hr).1), List.mem_flatMap] at hρ_all
    rcases hρ_all with ⟨r, hr_mem, hρ_map⟩
    rcases hr_regs r ((SubstInstSig.containsRegion_gen_iff_mem_allRegionsGen himp_none r _).mpr hr_mem) with rfl | hr_in
    · rw [SubstInitFinal.mapRegion_static θ hnoImpStatic, List.mem_singleton] at hρ_map; exact absurd hρ_map hρ_ne
    · exact hfd_regs ▸ List.mem_flatMap.mpr ⟨r, hr_in, hρ_map⟩
  rw [← hfd_params, ← hfd_regs, ← hfd_retTy] at hinst_c
  refine ⟨?_, erasedAbsEmptyVals_setIdent tps θ (erasedAbsEmptyVals_updatePlaceGen tps θ her_abs hupd) (.unnamed u) v_p⟩
  rw [show substGStmtSym θ (.call dest fnName args) = LLBCSharp.Stmt.call (substGPlaceSym θ dest) fnName (args.map (substGOperandSym θ)) from by simp [substGStmtSym, substGStmt, LLBCSharp.toSymbolicStmt, Function.comp_def],
    substGStateWith_setIdent]
  exact LLBCSharp.SymEvalStmtITree.callSymbolic (fnEnv := fnEnv) (k := k) hfd (evalArgsGen_substWith true loanOf hval her hargs)
    hinst_c habs_eq hres_c hlook_c hover_c hupd_c (by simp [substGStateWith_lookupIdent?, hfresh]) hsize_p hsize_v htys_args hret_regs_c
    (by rw [LLBCSharp.eqUpToRegions_stateValTy_iff]; exact hty_out_eq)
    (fun _ => by rw [LLBCSharp.stateValTy_eq, LLBCSharp.eraseTyData_eraseRegions]; exact LLBCSharp.eraseTyData_eq_of_eqUpToRegions hty_p_eq)
    (fun _ => LLBCSharp.EqUpToRegions.trans hty_out_eq hty_p_eq.symm)
    (by rw [funDecl_callExpectedChildTys_of_nestedInner_nil_expand fd hni, ← instSig_newAbs_length_of_nested_nil hinst_c hni, List.map_eq_replicate_iff]; exact fun A hA => (hmeta A (List.mem_filter.mp hA).1).2)
    (fun A hA => by simp only [List.isEmpty_iff.mpr ((funDecl_nestedInnerRegions_eq_expand fd).trans hni), ↓reduceIte, hfd_pure]; exact (hmeta A hA).1) hfd_outlives

mutual
noncomputable def synthSymEvalStmtGenITreeExpandCall {E : Effect} {R : Type} {tps : List TyParamDecl} {gprog : GProg} {gexterns : List GFunSig}
    (loanOf : LLBCSharp.SymId → LLBC.Loan) (reorgHint : ReorgHint tps) (relHint : RelHint tps) (prog : LLBCSharp.Prog) (fnEnv : LLBCSharp.FnEnv E) (θ : TySubst) :
    ∀ {Ω : GState} {s : GStmt} {S : List (LLBCSharp.Outcome × GState)}, SymEvalStmtGen tps gprog gexterns Ω s S → List (LLBCSharp.ContITree E R) → LLBCSharp.ContITree E R
  | _, _, _, .reorg hreorg heval, ks => lowerReorgGenContExpand loanOf tps θ hreorg (synthSymEvalStmtGenITreeExpandCall loanOf reorgHint relHint prog fnEnv θ heval ks)
  | _, _, _, .skip _, ks | _, _, _, .output _ _, ks | _, _, _, .ret _, ks | _, _, _, .brk _ _, ks | _, _, _, .cont _ _, ks => ks.headD (fun _ => ITree.panic)
  | _, _, _, .seq heval₀ hcont, ks => synthSymEvalStmtGenITreeExpandCall loanOf reorgHint relHint prog fnEnv θ heval₀ (synthSymEvalContGenITreeExpandCall loanOf reorgHint relHint prog fnEnv θ hcont ks)
  | _, _, _, .ifTrue _ heval, ks | _, _, _, .ifFalse _ heval, ks | _, _, _, .matchSumLeft _ _ heval, ks | _, _, _, .matchSumRight _ _ heval, ks =>
    synthSymEvalStmtGenITreeExpandCall loanOf reorgHint relHint prog fnEnv θ heval ks
  | _, _, _, .ifSymbolic (Ω := Ω) (op := op) (S₀ := S₀) _ _ heval₀ heval₁, ks =>
    let k₀ := synthSymEvalStmtGenITreeExpandCall loanOf reorgHint relHint prog fnEnv θ heval₀ (ks.take S₀.length)
    let k₁ := synthSymEvalStmtGenITreeExpandCall loanOf reorgHint relHint prog fnEnv θ heval₁ (ks.drop S₀.length)
    fun ρ => ITree.bind (LLBCSharp.translateOperandITree (substGStateWith true loanOf tps θ Ω) (substGOperandSym θ op) ρ) fun
      | .lit (.bool true) => k₀ ρ | .lit (.bool false) => k₁ ρ | _ => ITree.ub
  | Ω, _, _, .assign (p := p) (rv := rv) (v := v) (v_p := v_p) (u := u) _ _ _, ks =>
    LLBCSharp.applyAssignITree (substGStateWith true loanOf tps θ Ω) (substGPlaceSym θ p) (substGRvalSym θ rv) (substGValWith true loanOf θ v) (substGValWith true loanOf θ v_p) u (ks.headD (fun _ => ITree.panic))
  | _, _, _, .panic _, _ | _, _, _, .postSplitPendingAndClear .., _ => fun _ => ITree.panic
  | _, _, _, .callSymbolic (Ω₀ := Ω₀) (dest := dest) (fnName := fnName) (args := args) (newAbs := newAbs) (v_out := v_out) (v_p := v_p) (u := u) .., ks =>
    match prog.findFun? fnName with
    | some fd => let keepIds := (newAbs.filter (fun B => !B.isErased tps θ)).map GRegionAbs.absId
      LLBCSharp.applyCallSymbolicITree fnEnv (substGStateWith true loanOf tps θ Ω₀) (substGPlaceSym θ dest) fnName (args.map (substGOperandSym θ)) fd
        (newAbs.filterMap (substGRegionAbsWith? true loanOf tps θ keepIds)) (substGValWith true loanOf θ v_out) (substGValWith true loanOf θ v_p) u (ks.headD (fun _ => ITree.panic))
    | none => fun _ => ITree.panic
  | _, _, _, .postReorg (S₀ := S₀) heval hreorg _, ks =>
    synthSymEvalStmtGenITreeExpandCall loanOf reorgHint relHint prog fnEnv θ heval
      ((List.finRange S₀.length).map fun i => lowerReorgGenContExpand loanOf tps θ (pickReorgBranch reorgHint (hreorg (S₀[i.1]'i.2) (List.getElem_mem i.2))).2.2
        (ks.getD (pickReorgBranch reorgHint (hreorg (S₀[i.1]'i.2) (List.getElem_mem i.2))).1.1 (fun _ => ITree.panic)))
  | _, _, _, .join (S₀ := S₀) heval hjoin _, ks =>
    synthSymEvalStmtGenITreeExpandCall loanOf reorgHint relHint prog fnEnv θ heval
      ((List.finRange S₀.length).map fun i => synthStateRelGenITree true loanOf tps θ (pickRelBranch relHint (hjoin (S₀[i.1]'i.2) (List.getElem_mem i.2))).2.2
        (ks.getD (pickRelBranch relHint (hjoin (S₀[i.1]'i.2) (List.getElem_mem i.2))).1.1 (fun _ => ITree.panic)))

noncomputable def synthSymEvalContGenITreeExpandCall {E : Effect} {R : Type} {tps : List TyParamDecl} {gprog : GProg} {gexterns : List GFunSig}
    (loanOf : LLBCSharp.SymId → LLBC.Loan) (reorgHint : ReorgHint tps) (relHint : RelHint tps) (prog : LLBCSharp.Prog) (fnEnv : LLBCSharp.FnEnv E) (θ : TySubst) :
    ∀ {S₀ : List (LLBCSharp.Outcome × GState)} {s : GStmt} {S : List (LLBCSharp.Outcome × GState)}, SymEvalContGen tps gprog gexterns S₀ s S → List (LLBCSharp.ContITree E R) → List (LLBCSharp.ContITree E R)
  | _, _, _, .nil _, _ => []
  | _, _, _, .consUnit (S₁ := S₁) heval₁ hrest, ks =>
    synthSymEvalStmtGenITreeExpandCall loanOf reorgHint relHint prog fnEnv θ heval₁ (ks.take S₁.length) :: synthSymEvalContGenITreeExpandCall loanOf reorgHint relHint prog fnEnv θ hrest (ks.drop S₁.length)
  | _, _, _, .consOther _ hrest, ks => ks.headD (fun _ => ITree.panic) :: synthSymEvalContGenITreeExpandCall loanOf reorgHint relHint prog fnEnv θ hrest (ks.drop 1)
end

mutual
def symEvalStmtGen_validExpandCall {tps : List TyParamDecl} {gprog : GProg} {gexterns : List GFunSig}
    (loanOf : LLBCSharp.SymId → LLBC.Loan) (reorgHint : ReorgHint tps) (relHint : RelHint tps) (prog : LLBCSharp.Prog) (fnRegs : List LLBC.RegionVar) (θ : TySubst) :
    ∀ {Ω : GState} {s : GStmt} {S : List (LLBCSharp.Outcome × GState)}, SymEvalStmtGen tps gprog gexterns Ω s S → Prop
  | _, _, _, .reorg hreorg heval => hreorg.noAbsEndOrSplit ∧ hreorg.validForConcrete true loanOf tps θ ∧ symEvalStmtGen_validExpandCall loanOf reorgHint relHint prog fnRegs θ heval
  | _, _, _, .skip _ | _, _, _, .output _ _ | _, _, _, .ret _ | _, _, _, .panic _ | _, _, _, .brk _ _ | _, _, _, .cont _ _ => True
  | _, _, _, .seq heval₀ hcont => symEvalStmtGen_validExpandCall loanOf reorgHint relHint prog fnRegs θ heval₀ ∧ symEvalContGen_validExpandCall loanOf reorgHint relHint prog fnRegs θ hcont
  | _, _, _, .ifTrue hcond heval | _, _, _, .ifFalse hcond heval => hcond.MoveTyEq ∧ symEvalStmtGen_validExpandCall loanOf reorgHint relHint prog fnRegs θ heval
  | _, _, _, .ifSymbolic (Ω' := Ω') (σ := σ) hcond _ heval₀ heval₁ => hcond.MoveTyEq ∧ Ω'.noSymB σ ∧ Ω'.symSizeMatchesAtWith true loanOf θ σ (.lit (.bool true)) ∧
    Ω'.symSizeMatchesAtWith true loanOf θ σ (.lit (.bool false)) ∧ symEvalStmtGen_validExpandCall loanOf reorgHint relHint prog fnRegs θ heval₀ ∧ symEvalStmtGen_validExpandCall loanOf reorgHint relHint prog fnRegs θ heval₁
  | _, _, _, .matchSumLeft _ _ heval | _, _, _, .matchSumRight _ _ heval => symEvalStmtGen_validExpandCall loanOf reorgHint relHint prog fnRegs θ heval
  | _, _, _, .assign hrv _ _ => hrv.MoveTyEq ∧ hrv.freshLoansDisj loanOf ∧ hrv.exactTyForExpand true θ
  | _, _, _, .callSymbolic (Ω_n := Ω_n) (fnName := fnName) (sig := sig) (tyInst := tyInst) (regMap := regMap) (argVals := argVals) (v_out := v_out) (newAbs := newAbs) (hargs := hargs) .. =>
    let paramTys := sig.params.map (fun (_, τ) => mapRegionsGTy regMap (substGTyGen tyInst τ))
    let retTy := mapRegionsGTy regMap (substGTyGen tyInst sig.retTy)
    hargs.MoveTyEq ∧ (∀ tp ∈ tps, tp.noBorrows = false → SubstInstSig.flatTvarShapeOk true (LLBCSharp.toSymbolicTy (θ tp.id)) = true) ∧
    (∀ σ, Ω_n.FreshLoan (loanOf σ)) ∧ (∀ v ∈ argVals, ∀ σ, v.containsLoan (loanOf σ) = false) ∧ (∀ σ, v_out.containsLoan (loanOf σ) = false) ∧
    (∀ B ∈ newAbs, ∀ σ, B.vals.any (GVal.containsLoan (loanOf σ)) = false ∧ B.projs.any (GAbsProj.containsLoan (loanOf σ)) = false) ∧ (∀ v ∈ argVals, ∀ σ, v.containsSym σ = true → ¬ Ω_n.FreshSym σ) ∧
    ∃ fd, prog.findFun? fnName = some fd ∧ fd.regions = (sig.regions.map regMap ++ implicitRegsGen tps).flatMap (mapRegion tps θ) ∧
      fd.params.map Prod.snd = paramTys.map (substGTySym θ) ∧ fd.retTy = substGTySym θ retTy ∧ fd.outlives = [] ∧ fd.isPureShrCallee = (sig.pureShrOk && !sig.emitBack) ∧
      (∀ r ∈ sig.regions.map regMap, SubstInstSig.ExplicitRegScoped tps θ r) ∧ (∀ v ∈ argVals, v.noRawPtrRegionsOf tps = true) ∧
      (∀ τ ∈ paramTys, τ.noRawPtrRegionsOf tps = true) ∧ (∀ τ ∈ paramTys, τ.nestedMutShapeOkGen tps = true) ∧ (∀ τ ∈ paramTys, ∀ ρ ∈ τ.allExplicitRegions, SubstInstSig.ExplicitRegScoped tps θ ρ) ∧
      (∀ τ ∈ paramTys, ∀ r, τ.containsRegion tps r = true → r = LLBCSharp.staticRegion ∨ r ∈ sig.regions.map regMap ++ implicitRegsGen tps) ∧ retTy.nestedMutShapeOkGen tps = true ∧
      (∀ ρ ∈ retTy.allExplicitRegions, SubstInstSig.ExplicitRegScoped tps θ ρ) ∧
      (∀ r, retTy.containsRegion tps r = true → r = LLBCSharp.staticRegion ∨ r ∈ sig.regions.map regMap ++ implicitRegsGen tps) ∧
      (∀ A ∈ Ω_n.abs, ∀ σ τ R, GAbsProj.projLoans σ τ R ∈ A.projs → τ.nestedMutShapeOkGen tps = true ∧ (∀ ρ ∈ τ.allExplicitRegions, SubstInstSig.ExplicitRegScoped tps θ ρ) ∧
        (∀ r, τ.containsRegion tps r = true → SubstGInstSig.ScopedReg tps θ r) ∧ (∀ r ∈ R, SubstGInstSig.ScopedReg tps θ r) ∧ (∀ r ∈ R, τ.containsRegion tps r = true)) ∧
      (∀ A ∈ Ω_n.abs, ∀ id ∈ A.waitsOn ++ A.edgeOutIds, ¬ Ω_n.FreshAbsId id) ∧ LLBCSharp.nestedInnerRegionsOf fd.regions (fd.params.map Prod.snd) fd.retTy = []
  | _, _, _, .postReorg (S₀ := S₀) (S := S) heval hreorg hback => symEvalStmtGen_validExpandCall loanOf reorgHint relHint prog fnRegs θ heval ∧
    (∀ (i : Nat) (hi : i < S₀.length), let w := pickReorgBranch reorgHint (hreorg (S₀[i]'hi) (List.getElem_mem hi)); w.2.2.noAbsEndOrSplit ∧ w.2.2.validForConcrete true loanOf tps θ) ∧
    (∀ (q : LLBCSharp.Outcome × GState) (hq : q ∈ S), let w := pickReorgBack reorgHint (hback q hq); w.2.2.2.noAbsEndOrSplit ∧ w.2.2.2.validForConcrete true loanOf tps θ)
  | _, _, _, .join (S₀ := S₀) (S := S) heval hjoin hback => symEvalStmtGen_validExpandCall loanOf reorgHint relHint prog fnRegs θ heval ∧
    (∀ (i : Nat) (hi : i < S₀.length), let w := pickRelBranch relHint (hjoin (S₀[i]'hi) (List.getElem_mem hi)); w.2.2.mergeExpandOk loanOf tps θ ∧ w.2.2.validForConcrete true loanOf tps fnRegs θ) ∧
    (∀ (q : LLBCSharp.Outcome × GState) (hq : q ∈ S), let w := pickRelBack relHint (hback q hq); w.2.2.2.mergeExpandOk loanOf tps θ ∧ w.2.2.2.validForConcrete true loanOf tps fnRegs θ)
  | _, _, _, .postSplitPendingAndClear .. => False

def symEvalContGen_validExpandCall {tps : List TyParamDecl} {gprog : GProg} {gexterns : List GFunSig}
    (loanOf : LLBCSharp.SymId → LLBC.Loan) (reorgHint : ReorgHint tps) (relHint : RelHint tps) (prog : LLBCSharp.Prog) (fnRegs : List LLBC.RegionVar) (θ : TySubst) :
    ∀ {S₀ : List (LLBCSharp.Outcome × GState)} {s : GStmt} {S : List (LLBCSharp.Outcome × GState)}, SymEvalContGen tps gprog gexterns S₀ s S → Prop
  | _, _, _, .nil _ => True
  | _, _, _, .consUnit heval₁ hrest => symEvalStmtGen_validExpandCall loanOf reorgHint relHint prog fnRegs θ heval₁ ∧ symEvalContGen_validExpandCall loanOf reorgHint relHint prog fnRegs θ hrest
  | _, _, _, .consOther _ hrest => symEvalContGen_validExpandCall loanOf reorgHint relHint prog fnRegs θ hrest
end

mutual
theorem symEvalStmtGen_erasedAbsEmptyVals_expandCall {tps : List TyParamDecl} {fnRegs : List LLBC.RegionVar} {gprog : GProg} {gexterns : List GFunSig}
    (loanOf : LLBCSharp.SymId → LLBC.Loan) (reorgHint : ReorgHint tps) (relHint : RelHint tps) (prog : LLBCSharp.Prog) (θ : TySubst) (hval : ValidTySubst tps fnRegs θ)
    (himp : ∀ tp ∈ tps, tp.noBorrows = false → ∃ r_tp, tp.implicitRegion = some r_tp) (himp_none : ∀ tp ∈ tps, tp.noBorrows = true → tp.implicitRegion = none)
    (himp_uniq : ∀ tp ∈ tps, ∀ tp' ∈ tps, tp'.id ≠ tp.id → tp.implicitRegion.isSome → tp'.implicitRegion ≠ tp.implicitRegion)
    (htp_uniq : ∀ tp₁ ∈ tps, ∀ tp₂ ∈ tps, tp₁.id = tp₂.id → tp₁.implicitRegion = tp₂.implicitRegion) (htp_nodup : (tps.map TyParamDecl.id).Nodup) (hinj : Function.Injective loanOf) :
    ∀ {Ω : GState} {s : GStmt} {S : List (LLBCSharp.Outcome × GState)} (d : SymEvalStmtGen tps gprog gexterns Ω s S),
      ErasedAbsEmptyVals tps θ Ω → symEvalStmtGen_validExpandCall loanOf reorgHint relHint prog fnRegs θ d → ∀ p ∈ S, ErasedAbsEmptyVals tps θ p.2
  | _, _, _, .reorg hreorg heval, her, hvalid, p, hp =>
    symEvalStmtGen_erasedAbsEmptyVals_expandCall loanOf reorgHint relHint prog θ hval himp himp_none himp_uniq htp_uniq htp_nodup hinj heval (reorgGen_erasedAbsEmptyVals true loanOf tps θ hreorg her hvalid.2.1) hvalid.2.2 p hp
  | _, _, _, .skip _, her, _, p, hp | _, _, _, .output _ _, her, _, p, hp | _, _, _, .ret _, her, _, p, hp | _, _, _, .panic _, her, _, p, hp | _, _, _, .brk _ _, her, _, p, hp | _, _, _, .cont _ _, her, _, p, hp => by
    rw [List.mem_singleton] at hp; subst hp; exact her
  | _, _, _, .seq heval₀ hcont, her, hvalid, p, hp =>
    symEvalContGen_erasedAbsEmptyVals_expandCall loanOf reorgHint relHint prog θ hval himp himp_none himp_uniq htp_uniq htp_nodup hinj hcont
      (symEvalStmtGen_erasedAbsEmptyVals_expandCall loanOf reorgHint relHint prog θ hval himp himp_none himp_uniq htp_uniq htp_nodup hinj heval₀ her hvalid.1) hvalid.2 p hp
  | _, _, _, .ifTrue hcond heval, her, hvalid, p, hp | _, _, _, .ifFalse hcond heval, her, hvalid, p, hp =>
    symEvalStmtGen_erasedAbsEmptyVals_expandCall loanOf reorgHint relHint prog θ hval himp himp_none himp_uniq htp_uniq htp_nodup hinj heval (evalOpGen_erasedAbsEmptyVals tps θ her hcond) hvalid.2 p hp
  | _, _, _, .ifSymbolic hcond _ heval₀ heval₁, her, hvalid, p, hp => by
    have her' := evalOpGen_erasedAbsEmptyVals tps θ her hcond
    exact (List.mem_append.mp hp).elim
      (symEvalStmtGen_erasedAbsEmptyVals_expandCall loanOf reorgHint relHint prog θ hval himp himp_none himp_uniq htp_uniq htp_nodup hinj heval₀ (erasedAbsEmptyVals_substSym tps θ _ _ _ her') hvalid.2.2.2.2.1 p)
      (symEvalStmtGen_erasedAbsEmptyVals_expandCall loanOf reorgHint relHint prog θ hval himp himp_none himp_uniq htp_uniq htp_nodup hinj heval₁ (erasedAbsEmptyVals_substSym tps θ _ _ _ her') hvalid.2.2.2.2.2 p)
  | _, _, _, .matchSumLeft _ _ heval, her, hvalid, p, hp | _, _, _, .matchSumRight _ _ heval, her, hvalid, p, hp =>
    symEvalStmtGen_erasedAbsEmptyVals_expandCall loanOf reorgHint relHint prog θ hval himp himp_none himp_uniq htp_uniq htp_nodup hinj heval her hvalid p hp
  | _, _, _, .assign hrv hupd _, her, _, p, hp => by rw [List.mem_singleton] at hp; subst hp; exact erasedAbsEmptyVals_assign tps θ her hrv hupd
  | _, _, _, .callSymbolic (sig := sig) (tyInst := tyInst) (regMap := regMap) (u := u) (hargs := hargs) (hinst := hinst) (hupd := hupd) .., her, hvalid, p, hp => by
    rw [List.mem_singleton] at hp; subst hp; dsimp only
    obtain ⟨_, hft', hfl, hnl_a, hnl_r, hnl_n, hnfs, fd, _, hfd_regs, hfd_params, hfd_retTy, _, _, hreg_disj, hp_nv, hp_nt, hp_sh, hp_exp, hp_regs, hr_sh, hr_exp, hr_regs, habs_sc, hfreshEdges, hni⟩ := hvalid
    have hft : ∀ tp ∈ tps, SubstInstSig.flatTvarShapeOk true (LLBCSharp.toSymbolicTy (θ tp.id)) = true := fun tp htp => by
      cases hnb : tp.noBorrows; exact hft' tp htp hnb; obtain ⟨_, _, _, _, _, _, _, _, _, hnoB, _⟩ := hval tp htp; simp [SubstInstSig.flatTvarShapeOk, hnoB hnb]
    have hni_raw : LLBCSharp.nestedInnerRegionsOf ((sig.regions.map regMap ++ implicitRegsGen tps).flatMap (mapRegion tps θ))
        ((sig.params.map (fun (_, τ) => mapRegionsGTy regMap (substGTyGen tyInst τ))).map (substGTySym θ)) (substGTySym θ (mapRegionsGTy regMap (substGTyGen tyInst sig.retTy))) = [] := by rw [← hfd_regs, ← hfd_params, ← hfd_retTy]; exact hni
    obtain ⟨_, _, _, _, her_abs⟩ := gInstSig_subst_expand loanOf hval himp himp_none himp_uniq htp_uniq htp_nodup hft hinj hinst (evalArgsGen_erasedAbsEmptyVals tps θ her hargs) hreg_disj hp_nv hp_nt hp_sh hp_exp hp_regs hr_sh hr_exp hr_regs habs_sc hfreshEdges hni_raw hfl hnl_a hnl_r hnl_n hnfs
    exact erasedAbsEmptyVals_setIdent tps θ (erasedAbsEmptyVals_updatePlaceGen tps θ her_abs hupd) (.unnamed u) _
  | _, _, _, .postReorg heval _ hback, her, hvalid, q, hq =>
    let w := pickReorgBack reorgHint (hback q hq)
    reorgGen_erasedAbsEmptyVals true loanOf tps θ w.2.2.2 (symEvalStmtGen_erasedAbsEmptyVals_expandCall loanOf reorgHint relHint prog θ hval himp himp_none himp_uniq htp_uniq htp_nodup hinj heval her hvalid.1 w.1 w.2.1.down) (hvalid.2.2 q hq).2
  | _, _, _, .join heval _ hback, her, hvalid, q, hq =>
    let w := pickRelBack relHint (hback q hq)
    stateRelGen_erasedAbsEmptyVals w.2.2.2 (symEvalStmtGen_erasedAbsEmptyVals_expandCall loanOf reorgHint relHint prog θ hval himp himp_none himp_uniq htp_uniq htp_nodup hinj heval her hvalid.1 w.1 w.2.1.down)
  | _, _, _, .postSplitPendingAndClear .., _, hvalid, _, _ => False.elim hvalid

theorem symEvalContGen_erasedAbsEmptyVals_expandCall {tps : List TyParamDecl} {fnRegs : List LLBC.RegionVar} {gprog : GProg} {gexterns : List GFunSig}
    (loanOf : LLBCSharp.SymId → LLBC.Loan) (reorgHint : ReorgHint tps) (relHint : RelHint tps) (prog : LLBCSharp.Prog) (θ : TySubst) (hval : ValidTySubst tps fnRegs θ)
    (himp : ∀ tp ∈ tps, tp.noBorrows = false → ∃ r_tp, tp.implicitRegion = some r_tp) (himp_none : ∀ tp ∈ tps, tp.noBorrows = true → tp.implicitRegion = none)
    (himp_uniq : ∀ tp ∈ tps, ∀ tp' ∈ tps, tp'.id ≠ tp.id → tp.implicitRegion.isSome → tp'.implicitRegion ≠ tp.implicitRegion)
    (htp_uniq : ∀ tp₁ ∈ tps, ∀ tp₂ ∈ tps, tp₁.id = tp₂.id → tp₁.implicitRegion = tp₂.implicitRegion) (htp_nodup : (tps.map TyParamDecl.id).Nodup) (hinj : Function.Injective loanOf) :
    ∀ {S₀ : List (LLBCSharp.Outcome × GState)} {s : GStmt} {S : List (LLBCSharp.Outcome × GState)} (c : SymEvalContGen tps gprog gexterns S₀ s S),
      (∀ p ∈ S₀, ErasedAbsEmptyVals tps θ p.2) → symEvalContGen_validExpandCall loanOf reorgHint relHint prog fnRegs θ c → ∀ p ∈ S, ErasedAbsEmptyVals tps θ p.2
  | _, _, _, .nil _, _, _, _, hp => by cases hp
  | _, _, _, .consUnit heval₁ hrest, her₀, hvalid, p, hp => (List.mem_append.mp hp).elim
      (symEvalStmtGen_erasedAbsEmptyVals_expandCall loanOf reorgHint relHint prog θ hval himp himp_none himp_uniq htp_uniq htp_nodup hinj heval₁ (her₀ _ (.head _)) hvalid.1 p)
      (symEvalContGen_erasedAbsEmptyVals_expandCall loanOf reorgHint relHint prog θ hval himp himp_none himp_uniq htp_uniq htp_nodup hinj hrest (fun q hq => her₀ q (.tail _ hq)) hvalid.2 p)
  | _, _, _, .consOther _ hrest, her₀, hvalid, p, hp => (List.mem_cons.mp hp).elim (fun h => h ▸ her₀ _ (.head _))
      (symEvalContGen_erasedAbsEmptyVals_expandCall loanOf reorgHint relHint prog θ hval himp himp_none himp_uniq htp_uniq htp_nodup hinj hrest (fun q hq => her₀ q (.tail _ hq)) hvalid p)
end

mutual
theorem symEvalStmtGen_substExpandCall {E : Effect} {R : Type} {tps : List TyParamDecl} {fnRegs : List LLBC.RegionVar} {gprog : GProg} {gexterns : List GFunSig}
    (loanOf : LLBCSharp.SymId → LLBC.Loan) (reorgHint : ReorgHint tps) (relHint : RelHint tps) (prog : LLBCSharp.Prog) (fnEnv : LLBCSharp.FnEnv E) (θ : TySubst) (hval : ValidTySubst tps fnRegs θ)
    (himp : ∀ tp ∈ tps, tp.noBorrows = false → ∃ r_tp, tp.implicitRegion = some r_tp) (himp_none : ∀ tp ∈ tps, tp.noBorrows = true → tp.implicitRegion = none)
    (himp_fn : ∀ tp ∈ tps, ∀ r_tp, tp.implicitRegion = some r_tp → r_tp ∉ fnRegs)
    (himp_uniq : ∀ tp ∈ tps, ∀ tp' ∈ tps, tp'.id ≠ tp.id → tp.implicitRegion.isSome → tp'.implicitRegion ≠ tp.implicitRegion)
    (htp_uniq : ∀ tp₁ ∈ tps, ∀ tp₂ ∈ tps, tp₁.id = tp₂.id → tp₁.implicitRegion = tp₂.implicitRegion) (htp_nodup : (tps.map TyParamDecl.id).Nodup) (hinj : Function.Injective loanOf) :
    ∀ {Ω : GState} {s : GStmt} {S : List (LLBCSharp.Outcome × GState)} (d : SymEvalStmtGen tps gprog gexterns Ω s S) (ks : List (LLBCSharp.ContITree E R)),
      ks.length = S.length → ErasedAbsEmptyVals tps θ Ω → symEvalStmtGen_validExpandCall loanOf reorgHint relHint prog fnRegs θ d →
      LLBCSharp.SymEvalStmtITree prog fnEnv (substGStateWith true loanOf tps θ Ω) (substGStmtSym θ s)
        (S.map fun p => (p.1, substGStateWith true loanOf tps θ p.2)) ks (synthSymEvalStmtGenITreeExpandCall loanOf reorgHint relHint prog fnEnv θ d ks)
  | _, _, _, .reorg hreorg heval, ks, hlen, her, hvalid =>
    .reorg (reorgGen_subst_itree_expand loanOf hval hreorg her hvalid.1 hvalid.2.1 _)
      (symEvalStmtGen_substExpandCall loanOf reorgHint relHint prog fnEnv θ hval himp himp_none himp_fn himp_uniq htp_uniq htp_nodup hinj heval ks hlen (reorgGen_erasedAbsEmptyVals true loanOf tps θ hreorg her hvalid.2.1) hvalid.2.2)
  | Ω, _, _, .skip _, ks, hlen, _, _ => by rw [← list_eq_singleton_headD_expand ks (fun _ => ITree.panic) hlen]; exact .skip (substGStateWith true loanOf tps θ Ω) _
  | _, _, _, .seq heval₀ hcont, ks, hlen, her, hvalid => by
    have hcont_c := symEvalContGen_substExpandCall loanOf reorgHint relHint prog fnEnv θ hval himp himp_none himp_fn himp_uniq htp_uniq htp_nodup hinj hcont ks hlen
      (symEvalStmtGen_erasedAbsEmptyVals_expandCall loanOf reorgHint relHint prog θ hval himp himp_none himp_uniq htp_uniq htp_nodup hinj heval₀ her hvalid.1) hvalid.2
    exact .seq (symEvalStmtGen_substExpandCall loanOf reorgHint relHint prog fnEnv θ hval himp himp_none himp_fn himp_uniq htp_uniq htp_nodup hinj heval₀ (synthSymEvalContGenITreeExpandCall loanOf reorgHint relHint prog fnEnv θ hcont ks) hcont_c.1 her hvalid.1) hcont_c.2
  | _, _, _, .ifTrue hcond heval, ks, hlen, her, hvalid =>
    .ifTrue (evalOpGen_substWith true loanOf hval her hcond) (symEvalStmtGen_substExpandCall loanOf reorgHint relHint prog fnEnv θ hval himp himp_none himp_fn himp_uniq htp_uniq htp_nodup hinj heval ks hlen (evalOpGen_erasedAbsEmptyVals tps θ her hcond) hvalid.2) (evalOpGen_envTypesPreserved_expand loanOf tps θ hcond her hvalid.1)
  | _, _, _, .ifFalse hcond heval, ks, hlen, her, hvalid =>
    .ifFalse (evalOpGen_substWith true loanOf hval her hcond) (symEvalStmtGen_substExpandCall loanOf reorgHint relHint prog fnEnv θ hval himp himp_none himp_fn himp_uniq htp_uniq htp_nodup hinj heval ks hlen (evalOpGen_erasedAbsEmptyVals tps θ her hcond) hvalid.2) (evalOpGen_envTypesPreserved_expand loanOf tps θ hcond her hvalid.1)
  | _, _, _, .ifSymbolic (v := v) (σ := σ) (S₀ := S₀) hcond hsym heval₀ heval₁, ks, hlen, her, hvalid => by
    simp only [List.length_append] at hlen; have her' := evalOpGen_erasedAbsEmptyVals tps θ her hcond
    have heval₀_c := symEvalStmtGen_substExpandCall loanOf reorgHint relHint prog fnEnv θ hval himp himp_none himp_fn himp_uniq htp_uniq htp_nodup hinj heval₀ (ks.take S₀.length) (List.length_take_of_le (by omega)) (erasedAbsEmptyVals_substSym tps θ _ _ _ her') hvalid.2.2.2.2.1
    have heval₁_c := symEvalStmtGen_substExpandCall loanOf reorgHint relHint prog fnEnv θ hval himp himp_none himp_fn himp_uniq htp_uniq htp_nodup hinj heval₁ (ks.drop S₀.length) (by rw [List.length_drop]; omega) (erasedAbsEmptyVals_substSym tps θ _ _ _ her') hvalid.2.2.2.2.2
    rw [substGStateWith_substSym_expand loanOf tps θ hvalid.2.1 hvalid.2.2.1] at heval₀_c; rw [substGStateWith_substSym_expand loanOf tps θ hvalid.2.1 hvalid.2.2.2.1] at heval₁_c
    have hif := LLBCSharp.SymEvalStmtITree.ifSymbolic (evalOpGen_substWith true loanOf hval her hcond) (by rw [substGValWith_stripLoans, hsym]; rfl : (substGValWith true loanOf θ v).stripLoans = .sym σ .bool) heval₀_c heval₁_c (evalOpGen_envTypesPreserved_expand loanOf tps θ hcond her hvalid.1)
    rw [List.take_append_drop, ← List.map_append] at hif; exact hif
  | _, _, _, .matchSumLeft (w := w) (τ₁ := τ₁) hread hleft heval, ks, hlen, her, hvalid =>
    .matchSum (readPlaceGen_substWith true loanOf tps θ her hread) (.inl ⟨substGValWith true loanOf θ w, substGTySym θ τ₁, by rw [substGValWith_stripLoans, hleft]; rfl, rfl⟩)
      (symEvalStmtGen_substExpandCall loanOf reorgHint relHint prog fnEnv θ hval himp himp_none himp_fn himp_uniq htp_uniq htp_nodup hinj heval ks hlen her hvalid)
  | _, _, _, .matchSumRight (w := w) (τ₀ := τ₀) hread hright heval, ks, hlen, her, hvalid =>
    .matchSum (readPlaceGen_substWith true loanOf tps θ her hread) (.inr ⟨substGValWith true loanOf θ w, substGTySym θ τ₀, by rw [substGValWith_stripLoans, hright]; rfl, rfl⟩)
      (symEvalStmtGen_substExpandCall loanOf reorgHint relHint prog fnEnv θ hval himp himp_none himp_fn himp_uniq htp_uniq htp_nodup hinj heval ks hlen her hvalid)
  | _, _, _, .output hread hcopy, ks, hlen, her, _ => by rw [← list_eq_singleton_headD_expand ks (fun _ => ITree.panic) hlen]; exact .output (readPlaceGen_substWith true loanOf tps θ her hread) (copyValGen_substWith true loanOf hval hcopy)
  | Ω, _, _, .assign (Ω' := Ω') (p := p) (rv := rv) (v := v) (v_p := v_p) (u := u) hrv hupd hfresh, ks, hlen, her, hvalid => by
    rw [← list_eq_singleton_headD_expand ks (fun _ => ITree.panic) hlen]
    obtain ⟨_, hres_c, hlook_c, hover_c, hupd_c, hsize_p, hsize_v, hty_p_eq, hty_v_eq⟩ := updatePlaceGen_substWith true loanOf tps θ (evalRvalGen_erasedAbsEmptyVals tps θ her hrv) hupd
    dsimp only [synthSymEvalStmtGenITreeExpandCall, List.map]; rw [substGStateWith_setIdent]
    exact .assign (evalRvalGen_substWith true loanOf hval her hrv (fun _ => hvalid.2.1) hvalid.2.2) hres_c hlook_c hover_c hupd_c (by simp [substGStateWith_lookupIdent?, hfresh]) hsize_p hsize_v
      (evalRvalGen_envTypesPreserved_expand loanOf tps θ hrv her hvalid.1) (by rw [LLBCSharp.eqUpToRegions_stateValTy_iff]; exact hty_v_eq)
      (fun _ => by rw [LLBCSharp.stateValTy_eq, LLBCSharp.eraseTyData_eraseRegions]; exact LLBCSharp.eraseTyData_eq_of_eqUpToRegions hty_p_eq) (fun _ => LLBCSharp.EqUpToRegions.trans hty_v_eq hty_p_eq.symm)
  | Ω, _, _, .ret _, ks, hlen, _, _ => by rw [← list_eq_singleton_headD_expand ks (fun _ => ITree.panic) hlen]; exact .ret (substGStateWith true loanOf tps θ Ω) _
  | Ω, _, _, .panic _, ks, hlen, _, _ => by rw [← list_eq_singleton_headD_expand ks (fun _ => ITree.panic) hlen]; exact .panic (substGStateWith true loanOf tps θ Ω) _
  | _, _, _, .brk Ω i, ks, hlen, _, _ => by rw [← list_eq_singleton_headD_expand ks (fun _ => ITree.panic) hlen]; exact .brk (substGStateWith true loanOf tps θ Ω) i _
  | _, _, _, .cont Ω i, ks, hlen, _, _ => by rw [← list_eq_singleton_headD_expand ks (fun _ => ITree.panic) hlen]; exact .cont (substGStateWith true loanOf tps θ Ω) i _
  | _, _, _, .callSymbolic _ _ _ _ _ _ _ hargs hinst hupd hfresh, ks, hlen, her, hvalid => by
    obtain ⟨hmt, hft', hfl, hnl_a, hnl_r, hnl_n, hnfs, fd, hfd, hfd_regs, hfd_params, hfd_retTy, hfd_outlives, hfd_pure, hreg_disj, hp_nv, hp_nt, hp_sh, hp_exp, hp_regs, hr_sh, hr_exp, hr_regs, habs_sc, hfreshEdges, hni⟩ := hvalid
    have hft : ∀ tp ∈ tps, SubstInstSig.flatTvarShapeOk true (LLBCSharp.toSymbolicTy (θ tp.id)) = true := fun tp htp => by
      cases hnb : tp.noBorrows; exact hft' tp htp hnb; obtain ⟨_, _, _, _, _, _, _, _, _, hnoB, _⟩ := hval tp htp; simp [SubstInstSig.flatTvarShapeOk, hnoB hnb]
    have hcall := symEvalStmtGen_callSymbolic_lower_expand (fnEnv := fnEnv) loanOf hval himp himp_none himp_uniq htp_uniq htp_nodup hft hinj
      her hfd hfd_regs hfd_params hfd_retTy hfd_outlives hfd_pure hargs (evalArgsGen_envTypesPreserved_expand loanOf tps θ hargs her hmt)
      hinst hupd hfresh hreg_disj hp_nv hp_nt hp_sh hp_exp hp_regs hr_sh hr_exp hr_regs habs_sc hfreshEdges hni hfl hnl_a hnl_r hnl_n hnfs (ks.headD (fun _ => ITree.panic))
    rw [← list_eq_singleton_headD_expand ks (fun _ => ITree.panic) hlen]; dsimp only [synthSymEvalStmtGenITreeExpandCall, List.map]; rw [hfd]; exact hcall.1
  | _, _, _, .postReorg (S₀ := S₀) (S := S) heval hreorg hback, ks, hlen, her, hvalid => by
    let K₀ := (List.finRange S₀.length).map fun i => let w := pickReorgBranch reorgHint (hreorg (S₀[i.1]'i.2) (List.getElem_mem i.2)); lowerReorgGenContExpand loanOf tps θ w.2.2 (ks.getD w.1.1 (fun _ => ITree.panic))
    have hlen₀ : K₀.length = S₀.length := by simp [K₀]
    have heval_c := symEvalStmtGen_substExpandCall loanOf reorgHint relHint prog fnEnv θ hval himp himp_none himp_fn himp_uniq htp_uniq htp_nodup hinj heval K₀ hlen₀ her hvalid.1
    refine .postReorg heval_c (by simp [K₀]) (by simp [hlen]) ?_ ?_
    · intro i hi; have hi₀ : i < S₀.length := by simpa using hi
      let w := pickReorgBranch reorgHint (hreorg (S₀[i]'hi₀) (List.getElem_mem hi₀)); have hw_lt : w.1.1 < S.length := w.1.2
      have hre := reorgGen_subst_itree_expand loanOf hval w.2.2 (symEvalStmtGen_erasedAbsEmptyVals_expandCall loanOf reorgHint relHint prog θ hval himp himp_none himp_uniq htp_uniq htp_nodup hinj heval her hvalid.1 (S₀[i]'hi₀) (List.getElem_mem hi₀)) (hvalid.2.1 i hi₀).1 (hvalid.2.1 i hi₀).2 (ks[w.1.1]'(by omega))
      have hget : K₀[i]'(by omega) = lowerReorgGenContExpand loanOf tps θ w.2.2 (ks[w.1.1]'(by omega)) := by
        dsimp only [K₀]; rw [List.getElem_map, List.getElem_finRange]; congr 1; rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega : w.1.1 < ks.length)]; rfl
      exact ⟨w.1.1, by simpa using hw_lt, by simpa using w.2.1.down, by simpa [hget] using hre⟩
    · intro r _ hr_mem; rcases List.mem_map.mp hr_mem with ⟨⟨r', Ω₁⟩, hq_mem, hEq⟩; cases hEq
      let w := pickReorgBack reorgHint (hback (r', Ω₁) hq_mem); have hp_eq : (r', w.1.2) = w.1 := Prod.ext w.2.2.1.down.symm rfl
      exact ⟨substGStateWith true loanOf tps θ w.1.2, _, _, List.mem_map.mpr ⟨(r', w.1.2), hp_eq ▸ w.2.1.down, rfl⟩, reorgGen_subst_itree_expand (E := E) (R := R) loanOf hval w.2.2.2 (symEvalStmtGen_erasedAbsEmptyVals_expandCall loanOf reorgHint relHint prog θ hval himp himp_none himp_uniq htp_uniq htp_nodup hinj heval her hvalid.1 w.1 w.2.1.down) (hvalid.2.2 (r', Ω₁) hq_mem).1 (hvalid.2.2 (r', Ω₁) hq_mem).2 (fun _ => ITree.panic)⟩
  | _, _, _, .join (S₀ := S₀) (S := S) heval hjoin hback, ks, hlen, her, hvalid => by
    let K₀ := (List.finRange S₀.length).map fun i => let w := pickRelBranch relHint (hjoin (S₀[i.1]'i.2) (List.getElem_mem i.2)); synthStateRelGenITree true loanOf tps θ w.2.2 (ks.getD w.1.1 (fun _ => ITree.panic))
    have hlen₀ : K₀.length = S₀.length := by simp [K₀]
    have heval_c := symEvalStmtGen_substExpandCall loanOf reorgHint relHint prog fnEnv θ hval himp himp_none himp_fn himp_uniq htp_uniq htp_nodup hinj heval K₀ hlen₀ her hvalid.1
    refine .join heval_c (by simp [K₀]) (by simp [hlen]) ?_ ?_
    · intro i hi; have hi₀ : i < S₀.length := by simpa using hi
      let w := pickRelBranch relHint (hjoin (S₀[i]'hi₀) (List.getElem_mem hi₀)); have hw_lt : w.1.1 < S.length := w.1.2
      have hsr := stateRelGen_substExpandCall loanOf hval himp himp_fn himp_uniq w.2.2 (symEvalStmtGen_erasedAbsEmptyVals_expandCall loanOf reorgHint relHint prog θ hval himp himp_none himp_uniq htp_uniq htp_nodup hinj heval her hvalid.1 (S₀[i]'hi₀) (List.getElem_mem hi₀)) (hvalid.2.1 i hi₀).2 (hvalid.2.1 i hi₀).1 (ks[w.1.1]'(by omega))
      have hget : K₀[i]'(by omega) = synthStateRelGenITree true loanOf tps θ w.2.2 (ks[w.1.1]'(by omega)) := by
        dsimp only [K₀]; rw [List.getElem_map, List.getElem_finRange]; congr 1; rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega : w.1.1 < ks.length)]; rfl
      exact ⟨w.1.1, by simpa using hw_lt, by simpa using w.2.1.down, by simpa [hget] using hsr⟩
    · intro r _ hr_mem; rcases List.mem_map.mp hr_mem with ⟨⟨r', Ω₁⟩, hq_mem, hEq⟩; cases hEq
      let w := pickRelBack relHint (hback (r', Ω₁) hq_mem); have hp_eq : (r', w.1.2) = w.1 := Prod.ext w.2.2.1.down.symm rfl
      exact ⟨substGStateWith true loanOf tps θ w.1.2, _, _, List.mem_map.mpr ⟨(r', w.1.2), hp_eq ▸ w.2.1.down, rfl⟩, stateRelGen_substExpandCall loanOf hval himp himp_fn himp_uniq w.2.2.2 (symEvalStmtGen_erasedAbsEmptyVals_expandCall loanOf reorgHint relHint prog θ hval himp himp_none himp_uniq htp_uniq htp_nodup hinj heval her hvalid.1 w.1 w.2.1.down) (hvalid.2.2 (r', Ω₁) hq_mem).2 (hvalid.2.2 (r', Ω₁) hq_mem).1 (fun _ => ITree.panic)⟩
  | _, _, _, .postSplitPendingAndClear .., _, _, _, hvalid => False.elim hvalid

theorem symEvalContGen_substExpandCall {E : Effect} {R : Type} {tps : List TyParamDecl} {fnRegs : List LLBC.RegionVar} {gprog : GProg} {gexterns : List GFunSig}
    (loanOf : LLBCSharp.SymId → LLBC.Loan) (reorgHint : ReorgHint tps) (relHint : RelHint tps) (prog : LLBCSharp.Prog) (fnEnv : LLBCSharp.FnEnv E) (θ : TySubst) (hval : ValidTySubst tps fnRegs θ)
    (himp : ∀ tp ∈ tps, tp.noBorrows = false → ∃ r_tp, tp.implicitRegion = some r_tp) (himp_none : ∀ tp ∈ tps, tp.noBorrows = true → tp.implicitRegion = none)
    (himp_fn : ∀ tp ∈ tps, ∀ r_tp, tp.implicitRegion = some r_tp → r_tp ∉ fnRegs)
    (himp_uniq : ∀ tp ∈ tps, ∀ tp' ∈ tps, tp'.id ≠ tp.id → tp.implicitRegion.isSome → tp'.implicitRegion ≠ tp.implicitRegion)
    (htp_uniq : ∀ tp₁ ∈ tps, ∀ tp₂ ∈ tps, tp₁.id = tp₂.id → tp₁.implicitRegion = tp₂.implicitRegion) (htp_nodup : (tps.map TyParamDecl.id).Nodup) (hinj : Function.Injective loanOf) :
    ∀ {S₀ : List (LLBCSharp.Outcome × GState)} {s : GStmt} {S : List (LLBCSharp.Outcome × GState)} (c : SymEvalContGen tps gprog gexterns S₀ s S) (ks : List (LLBCSharp.ContITree E R)),
      ks.length = S.length → (∀ p ∈ S₀, ErasedAbsEmptyVals tps θ p.2) → symEvalContGen_validExpandCall loanOf reorgHint relHint prog fnRegs θ c →
      (synthSymEvalContGenITreeExpandCall loanOf reorgHint relHint prog fnEnv θ c ks).length = S₀.length ∧
      LLBCSharp.SymEvalContITree prog fnEnv (S₀.map fun p => (p.1, substGStateWith true loanOf tps θ p.2)) (substGStmtSym θ s) (S.map fun p => (p.1, substGStateWith true loanOf tps θ p.2)) ks
        (synthSymEvalContGenITreeExpandCall loanOf reorgHint relHint prog fnEnv θ c ks)
  | _, _, _, .nil s₁, ks, hlen, _, _ => by cases ks with | nil => exact ⟨rfl, .nil (substGStmtSym θ s₁)⟩ | cons _ _ => simp at hlen
  | _, _, _, .consUnit (S₁ := S₁) heval₁ hrest, ks, hlen, her₀, hvalid => by
    simp only [List.length_append] at hlen
    have hrest_c := symEvalContGen_substExpandCall loanOf reorgHint relHint prog fnEnv θ hval himp himp_none himp_fn himp_uniq htp_uniq htp_nodup hinj hrest (ks.drop S₁.length) (by rw [List.length_drop]; omega) (fun q hq => her₀ q (.tail _ hq)) hvalid.2
    refine ⟨by simp [synthSymEvalContGenITreeExpandCall, hrest_c.1], ?_⟩
    have hc := LLBCSharp.SymEvalContITree.consUnit (symEvalStmtGen_substExpandCall loanOf reorgHint relHint prog fnEnv θ hval himp himp_none himp_fn himp_uniq htp_uniq htp_nodup hinj heval₁ (ks.take S₁.length) (List.length_take_of_le (by omega)) (her₀ _ (.head _)) hvalid.1) hrest_c.2
    rw [List.take_append_drop, ← List.map_append] at hc; exact hc
  | _ :: _, _, _ :: _, .consOther hne hrest, ks, hlen, her₀, hvalid => by
    cases ks with | nil => simp at hlen | cons _ k_rest =>
      simp only [List.length_cons, Nat.succ.injEq] at hlen
      have hrest_c := symEvalContGen_substExpandCall loanOf reorgHint relHint prog fnEnv θ hval himp himp_none himp_fn himp_uniq htp_uniq htp_nodup hinj hrest k_rest hlen (fun x hx => her₀ x (.tail _ hx)) hvalid
      exact ⟨by simp [synthSymEvalContGenITreeExpandCall, hrest_c.1], .consNonUnit hne hrest_c.2⟩
end

end StmtLoweringExpandCall

/-! ## Section 4: Top-Level Flat Expand + Merge + Call Assembly -/

/-- Exit-branch concrete validity conditions for flat `GenDeriv` lowering under
    `expandRefMut = true` (allowing `.mergeAbs*` steps). -/
def GenDerivFlatExitValidExpandCall {gfd : GFunDecl} {absIds : List LLBCSharp.AbsId} {A_ext : LLBC.RegionVar → List GVal × List GAbsProj} {P_ext M_ext : LLBC.RegionVar → List GAbsProj}
    {paramVals : List GVal} {Ω₀ : GState} {S : List (LLBCSharp.Outcome × GState)} (loanOf : LLBCSharp.SymId → LLBC.Loan)
    (finalHint : FinalHint gfd absIds A_ext P_ext M_ext Ω₀) (θ : TySubst) (hinit : InitSymGen gfd absIds A_ext P_ext M_ext paramVals Ω₀)
    (hexit : ∀ p ∈ S, p.1 = .panic ∨ ∃ Ω₁, p.1 = .ret ∧ Nonempty (FinalSymGen gfd absIds A_ext P_ext M_ext Ω₀ p.2 Ω₁)) : Prop :=
  ∀ p, ∀ (hp : p ∈ S) (hret : p.1 = .ret),
    let w := pickFinalRet finalHint hexit hp hret
    SubstInitFinal.finalMainImpIdsOf w.2 = SubstInitFinal.initMainImpIdsOf hinit ∧
    (finalSymRelOf w.2).mergeExpandOk loanOf gfd.tyParams θ ∧ StateRelGen.validForConcrete true loanOf gfd.tyParams gfd.regions θ (finalSymRelOf w.2) ∧
    (∀ σ, p.2.FreshLoan (loanOf σ)) ∧ (∀ σ, w.1.FreshLoan (loanOf σ))

noncomputable def synthExitContsFlatExpandCall {E : Effect} {gfd : GFunDecl} {absIds : List LLBCSharp.AbsId} {A_ext : LLBC.RegionVar → List GVal × List GAbsProj} {P_ext M_ext : LLBC.RegionVar → List GAbsProj}
    {paramVals : List GVal} {Ω₀ : GState} {S : List (LLBCSharp.Outcome × GState)} (loanOf : LLBCSharp.SymId → LLBC.Loan)
    (finalHint : FinalHint gfd absIds A_ext P_ext M_ext Ω₀) (θ : TySubst)
    (hinit : InitSymGen gfd absIds A_ext P_ext M_ext paramVals Ω₀)
    (hexit : ∀ p ∈ S, p.1 = .panic ∨ ∃ Ω₁, p.1 = .ret ∧ Nonempty (FinalSymGen gfd absIds A_ext P_ext M_ext Ω₀ p.2 Ω₁)) : List (LLBCSharp.ContITree E (LLBCSharp.FnRetData E)) :=
  let fd := (substGFunDecl θ gfd).toSymbolicFunDecl
  let absIds_c := SubstInitFinal.flatAbsIds gfd θ absIds (SubstInitFinal.initMainImpIdsOf hinit)
  S.attach.map fun ⟨p, hp⟩ => match h : p.1 with
    | .ret => synthStateRelGenITree true loanOf gfd.tyParams θ (finalSymRelOf (pickFinalRet finalHint hexit hp h).2) (LLBCSharp.finalContITree fd absIds_c) | _ => fun _ => ITree.panic

noncomputable def synthGenFnSemFlatExpandCall {E : Effect} {gprog : GProg} {gexterns : List GFunSig} {gfd : GFunDecl} (loanOf : LLBCSharp.SymId → LLBC.Loan)
    (reorgHint : ReorgHint gfd.tyParams) (relHint : RelHint gfd.tyParams) (prog : LLBCSharp.Prog) (fnEnv : LLBCSharp.FnEnv E) (θ : TySubst)
    (d : GenDeriv gprog gexterns gfd) (finalHint : FinalHint gfd d.absIdsOf d.A_extOf d.P_extOf d.M_extOf d.Ω₀Of) : LLBCSharp.FnSem E :=
  let fd := (substGFunDecl θ gfd).toSymbolicFunDecl
  let Ω₀_c := substGStateWith true loanOf gfd.tyParams θ d.Ω₀Of
  let e_body := synthSymEvalStmtGenITreeExpandCall loanOf reorgHint relHint prog fnEnv θ d.hevalOf (synthExitContsFlatExpandCall loanOf finalHint θ d.hinitOf d.hexitOf)
  LLBCSharp.initSymWrapITree fd (Ω₀_c.abs.map LLBCSharp.RegionAbs.absId) (d.paramValsOf.map (substGValWith true loanOf θ)) Ω₀_c.abs e_body

theorem borrowChecksSem_of_genDeriv_flat_expand_call_with {E : Effect} {gprog : GProg} {gexterns : List GFunSig} {gfd : GFunDecl}
    (loanOf : LLBCSharp.SymId → LLBC.Loan) (reorgHint : ReorgHint gfd.tyParams) (relHint : RelHint gfd.tyParams)
    (prog : LLBCSharp.Prog) (fnEnv : LLBCSharp.FnEnv E) (θ : TySubst)
    (hinj : Function.Injective loanOf) (hwf : FunDeclFlatSubstWFExpand gfd θ) (d : GenDeriv gprog gexterns gfd)
    (finalHint : FinalHint gfd d.absIdsOf d.A_extOf d.P_extOf d.M_extOf d.Ω₀Of) (hfresh₀ : ∀ σ, d.Ω₀Of.FreshLoan (loanOf σ))
    (hvalid : symEvalStmtGen_validExpandCall loanOf reorgHint relHint prog gfd.regions θ d.hevalOf)
    (hexit_v : GenDerivFlatExitValidExpandCall loanOf finalHint θ d.hinitOf d.hexitOf)
    (hfreshExtStatic : ∀ σ ℓ,
      ((d.A_extOf LLBCSharp.staticRegion).1.any (GVal.containsLoan ℓ)) = true → loanOf σ ≠ ℓ := by
      intro _ _ hc; (conv at hc => lhs; whnf); first | cases hc | omega) :
    LLBCSharp.BorrowChecksSem prog fnEnv (substGFunDecl θ gfd).toSymbolicFunDecl
      (synthGenFnSemFlatExpandCall loanOf reorgHint relHint prog fnEnv θ d finalHint) := by
  obtain ⟨hval, hnd_id, himp, himp_none, himp_fn, himp_uniq, hflatTvar, hparamTvars, hretTvars,
    hparamExp, hretExp, hparamNoMut, hretNoMut, hparamAdt, hretAdt, hout, htpOut,
    hnoStaticReg, htpOutlStatic, hparamShape, hlocalShape, hretShape, hbodyShape⟩ := hwf
  have himp_complete : ∀ tp ∈ gfd.tyParams, tp.noBorrows = false → tp.implicitRegion.isSome = true := fun tp htp hnb => by obtain ⟨_, hr⟩ := himp tp htp hnb; simp [hr]
  have htp_uniq : ∀ tp₁ ∈ gfd.tyParams, ∀ tp₂ ∈ gfd.tyParams, tp₁.id = tp₂.id → tp₁.implicitRegion = tp₂.implicitRegion := by
    have hlem : ∀ {xs : List TyParamDecl}, (xs.map TyParamDecl.id).Nodup → ∀ tp₁ ∈ xs, ∀ tp₂ ∈ xs, tp₁.id = tp₂.id → tp₁.implicitRegion = tp₂.implicitRegion := fun {xs} hnd => by
      induction xs with | nil => intro _ h; cases h | cons _ _ ih =>
        simp only [List.map_cons, List.nodup_cons, List.mem_map] at hnd; intro tp₁ h₁ tp₂ h₂ heq
        rcases List.mem_cons.mp h₁ with rfl | h₁' <;> rcases List.mem_cons.mp h₂ with rfl | h₂'
        · rfl
        · exact absurd ⟨tp₂, h₂', heq.symm⟩ hnd.1
        · exact absurd ⟨tp₁, h₁', heq⟩ hnd.1
        · exact ih hnd.2 tp₁ h₁' tp₂ h₂' heq
    exact hlem hnd_id
  rcases d with ⟨hinit, heval, hexit⟩
  dsimp only [GenDeriv.absIdsOf, GenDeriv.A_extOf, GenDeriv.P_extOf, GenDeriv.M_extOf, GenDeriv.paramValsOf, GenDeriv.Ω₀Of, GenDeriv.SOf, GenDeriv.hinitOf, GenDeriv.hevalOf, GenDeriv.hexitOf] at finalHint hfresh₀ hvalid hexit_v hfreshExtStatic ⊢
  rename_i absIds A_ext P_ext M_ext paramVals Ω₀ S
  have hinit_extract := hinit
  cases hinit_extract with
  | @mk _ _ _ _ _ _ _ hlenAbs _ _ _ _ hnodupRegs hext _ _ _ _ _ _ _ _ _ _ =>
  let fd := (substGFunDecl θ gfd).toSymbolicFunDecl; let absIds_c := SubstInitFinal.flatAbsIds gfd θ absIds (SubstInitFinal.initMainImpIdsOf hinit)
  let A_ext_c := lowerFlatAbsMap true loanOf gfd.tyParams θ A_ext M_ext; let paramVals_c := paramVals.map (substGValWith true loanOf θ)
  let Ω₀_c := substGStateWith true loanOf gfd.tyParams θ Ω₀; let S_c := S.map fun p => (p.1, substGStateWith true loanOf gfd.tyParams θ p.2)
  let K_c := synthExitContsFlatExpandCall (E := E) loanOf finalHint θ hinit hexit; let e_body := synthSymEvalStmtGenITreeExpandCall loanOf reorgHint relHint prog fnEnv θ heval K_c
  have hlenK : K_c.length = S.length := by simp [K_c, synthExitContsFlatExpandCall]
  have her₀ := initSymGen_erasedAbsEmptyVals (θ := θ) hinit
  have hstaticWF : fd.regionsStaticWF = true :=
    SubstInitFinal.regionsStaticWF_substGFunDecl gfd θ hval hnoStaticReg (by simp [hout])
      htpOutlStatic hparamTvars hretTvars hparamExp hretExp hparamShape hlocalShape hretShape hbodyShape
  refine ⟨absIds_c, A_ext_c, paramVals_c, Ω₀_c, S_c, K_c, e_body,
    initSymGen_subst_flat true loanOf gfd θ hinit hval hnd_id himp_none himp_complete hflatTvar hparamTvars hretTvars hparamExp hretExp hparamNoMut hretNoMut hparamAdt hout htpOut (fun _ => hinj) (fun _ => hfresh₀) (fun _ => hfreshExtStatic),
    symEvalStmtGen_substExpandCall loanOf reorgHint relHint prog fnEnv θ hval himp himp_none himp_fn himp_uniq htp_uniq hnd_id hinj heval K_c hlenK her₀ hvalid,
    by simp [S_c, hlenK],
    hstaticWF,
    (fun _ => rfl), ?_, (SubstInitFinal.nestedInnerRegions_substGFunDecl_eq_nil gfd θ hval hparamTvars hretTvars hparamNoMut hretNoMut).1⟩
  intro i hi; have hi_S : i < S.length := by simpa [S_c] using hi
  have hk0 : K_c[i]'(by omega) = (match h : (S[i]'hi_S).1 with | .ret => synthStateRelGenITree true loanOf gfd.tyParams θ (finalSymRelOf (pickFinalRet finalHint hexit (List.getElem_mem hi_S) h).2) (LLBCSharp.finalContITree fd absIds_c) | _ => fun _ => ITree.panic) := by
    change (S.attach.map _)[i]'(by simp [hi_S]) = _; rw [List.getElem_map, List.getElem_attach]
  rcases hexit (S[i]'hi_S) (List.getElem_mem hi_S) with hpan | ⟨_, hret, _⟩
  · exact .inl ⟨substGStateWith true loanOf gfd.tyParams θ (S[i]'hi_S).2, by simp [S_c, hpan], by simp [hk0, hpan]⟩
  · let w := pickFinalRet finalHint hexit (List.getElem_mem hi_S) hret; have hv_ex := hexit_v (S[i]'hi_S) (List.getElem_mem hi_S) hret
    have hfin_c := finalSymGen_subst_flat true loanOf gfd θ w.2 hlenAbs hnodupRegs hext hval hnd_id himp_none himp_complete hflatTvar hparamTvars hretTvars hparamExp hretExp hparamNoMut hretNoMut hretAdt hout htpOut (fun _ => hinj) (fun _ => hfresh₀) (fun _ => hv_ex.2.2.2.1) (fun _ => hv_ex.2.2.2.2)
    rw [congrArg (SubstInitFinal.flatAbsIds gfd θ absIds) hv_ex.1] at hfin_c
    have hsr := stateRelGen_substExpandCall loanOf hval himp himp_fn himp_uniq (finalSymRelOf w.2) (symEvalStmtGen_erasedAbsEmptyVals_expandCall loanOf reorgHint relHint prog θ hval himp himp_none himp_uniq htp_uniq hnd_id hinj heval her₀ hvalid (S[i]'hi_S) (List.getElem_mem hi_S)) hv_ex.2.2.1 hv_ex.2.1 (LLBCSharp.finalContITree (E := E) fd absIds_c)
    refine .inr ⟨substGStateWith true loanOf gfd.tyParams θ (S[i]'hi_S).2, substGStateWith true loanOf gfd.tyParams θ w.1, by simp [S_c, hret], hfin_c, ?_⟩
    rw [hk0]; split; exact hsr; next hne => exact absurd hret hne

theorem borrowChecksSafeNested_of_genDeriv_flat_expand_call_with {E : Effect} {gprog : GProg} {gexterns : List GFunSig} {gfd : GFunDecl}
    (loanOf : LLBCSharp.SymId → LLBC.Loan) (reorgHint : ReorgHint gfd.tyParams) (relHint : RelHint gfd.tyParams)
    (prog : LLBCSharp.Prog) (fnEnv : LLBCSharp.FnEnv E) (θ : TySubst)
    (hinj : Function.Injective loanOf) (hwf : FunDeclFlatSubstWFExpand gfd θ) (d : GenDeriv gprog gexterns gfd)
    (finalHint : FinalHint gfd d.absIdsOf d.A_extOf d.P_extOf d.M_extOf d.Ω₀Of) (hfresh₀ : ∀ σ, d.Ω₀Of.FreshLoan (loanOf σ))
    (hvalid : symEvalStmtGen_validExpandCall loanOf reorgHint relHint prog gfd.regions θ d.hevalOf)
    (hexit_v : GenDerivFlatExitValidExpandCall loanOf finalHint θ d.hinitOf d.hexitOf)
    (hfreshExtStatic : ∀ σ ℓ,
      ((d.A_extOf LLBCSharp.staticRegion).1.any (GVal.containsLoan ℓ)) = true → loanOf σ ≠ ℓ := by
      intro _ _ hc; (conv at hc => lhs; whnf); first | cases hc | omega) :
    BorrowChecksSafeNested prog fnEnv (substGFunDecl θ gfd).toSymbolicFunDecl (synthGenFnSemFlatExpandCall loanOf reorgHint relHint prog fnEnv θ d finalHint) :=
  borrowChecksSafeNested_of_flat_compiled (borrowChecksSem_of_genDeriv_flat_expand_call_with loanOf reorgHint relHint prog fnEnv θ hinj hwf d finalHint hfresh₀ hvalid hexit_v hfreshExtStatic)

end LeanDev.LLBCSharp.Generic
