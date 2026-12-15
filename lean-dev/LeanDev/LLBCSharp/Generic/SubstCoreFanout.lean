import LeanDev.LLBCSharp.Generic.SubstCore

/-!
# Multi-Region Fan-Out Substitution Core (`LLBCSharp.Generic.SubstCoreFanout`)

Wave 1 foundation for **Stage 3b-3 (Option B Multi-Abstraction Fan-Out)** lifting `ValidTySubst`'s
`τs.allRegions.length ≤ 1` guard to `τs.allRegions.Nodup` (`ValidTySubstMulti`) strictly inside
`LLBCSharp/Generic/`:
1. **Section 1:** `ValidTySubstMulti`, `ValidTySubstMulti.of_validTySubst`, `validTySubstMultiBool`,
   and `ValidTySubstMulti` versions of the type-level preservation lemmas.
2. **Section 2:** Collision-free Cantor pairing `fanoutAbsId` and strictly kernel-checked
   bijectivity/injectivity `fanoutAbsId_inj`.
3. **Section 3:** Fan-out abstraction lowering (`substGAbsProjAt?`, `substGRegionAbsFanout?`,
   paired `(pipe, main)`-interleaved `substGAbsListFanout`, `substGStateFanoutWith`,
   `substGStateFanout`, and `substGHoleFanout`).
4. **Section 4:** `FreshAbsId`, `UniqueAbsAt`, `absIds_nodup`, environment/identifier,
   and freshness/loan-safety preservation under `substGAbsListFanout` / `substGStateFanoutWith`.
-/

namespace LeanDev.LLBCSharp.Generic

open LeanDev.LLBCSharp

/-! ## Section 1: `ValidTySubstMulti` & Type-Level Preservation -/

/-- Multi-region admissibility condition on a ground type instantiation `θ : TySubst`
    for type parameters `tps` and base function regions `fnRegions`:
    drops `ValidTySubst`'s `τs.allRegions.length ≤ 1` (and does not require `τs.allRegions.Nodup`)
    while keeping all borrow-shape, trait, freshness, and cross-parameter disjointness invariants. -/
def ValidTySubstMulti (tps : List TyParamDecl) (fnRegions : List LLBC.RegionVar)
    (θ : TySubst) : Prop :=
  ∀ tp ∈ tps,
    let τ := θ tp.id
    let τs := LLBCSharp.toSymbolicTy τ
    τs.noRefInRef = true ∧
    τs.flatMut = true ∧
    τs.isFlatSymForget = true ∧
    τs.noRawPtrRegions = true ∧
    (tp.isCopy = true → τ.isCopy = true) ∧
    (tp.isFreeze = true → τ.isFreeze = true) ∧
    (tp.isSend = true → τ.isSend = true) ∧
    (tp.isSync = true → τ.isSync = true) ∧
    (tp.noBorrows = true → τs.hasBorrows = false) ∧
    (∀ ρ ∈ τs.allRegions, ρ ∉ fnRegions) ∧
    (∀ tp' ∈ tps, tp'.id ≠ tp.id →
      ∀ ρ ∈ τs.allRegions, ρ ∉ (LLBCSharp.toSymbolicTy (θ tp'.id)).allRegions) ∧
    τs.containsRegion LLBCSharp.staticRegion = false ∧
    (tp.isStatic = true → τs.nonStaticRegions = [])

theorem ValidTySubstMulti.of_validTySubst {tps : List TyParamDecl}
    {fnRegions : List LLBC.RegionVar} {θ : TySubst}
    (h : ValidTySubst tps fnRegions θ) :
    ValidTySubstMulti tps fnRegions θ := by
  intro tp htp
  rcases h tp htp with ⟨h3, h4, h5, h6, _, h8, h9, h10, h11, h12, h13, h14, h15, h16⟩
  exact ⟨h3, h4, h5, h6, h8, h9, h10, h11, h12, h13, h14, h15, h16⟩

/-- Decidable checker for `ValidTySubstMulti` (for 1-line `by decide` instantiation proofs). -/
def validTySubstMultiBool (tps : List TyParamDecl) (fnRegions : List LLBC.RegionVar)
    (θ : TySubst) : Bool :=
  tps.all fun tp =>
    let τ := θ tp.id
    let τs := LLBCSharp.toSymbolicTy τ
    τs.noRefInRef &&
    τs.flatMut &&
    τs.isFlatSymForget &&
    τs.noRawPtrRegions &&
    (!tp.isCopy || τ.isCopy) &&
    (!tp.isFreeze || τ.isFreeze) &&
    (!tp.isSend || τ.isSend) &&
    (!tp.isSync || τ.isSync) &&
    (!tp.noBorrows || !τs.hasBorrows) &&
    τs.allRegions.all (fun ρ => !fnRegions.contains ρ) &&
    (tps.all fun tp' =>
      (tp'.id == tp.id) ||
      τs.allRegions.all (fun ρ => !(LLBCSharp.toSymbolicTy (θ tp'.id)).allRegions.contains ρ)) &&
    !τs.containsRegion LLBCSharp.staticRegion &&
    (!tp.isStatic || τs.nonStaticRegions.isEmpty)

theorem validTySubstMultiBool_sound {tps : List TyParamDecl} {fnRegions : List LLBC.RegionVar}
    {θ : TySubst} (h : validTySubstMultiBool tps fnRegions θ = true) :
    ValidTySubstMulti tps fnRegions θ := by
  intro tp htp
  simp only [validTySubstMultiBool, List.all_eq_true, Bool.and_eq_true, Bool.not_eq_true',
    Bool.or_eq_true, beq_iff_eq, List.isEmpty_iff] at h
  have htp_ok := h tp htp
  rcases htp_ok with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h3, h4⟩, h5⟩, h6⟩, h8⟩, h9⟩, h10⟩, h11⟩, h12⟩, h13⟩, h14⟩, h15⟩, h16⟩
  refine ⟨h3, h4, h5, h6, ?_, ?_, ?_, ?_, ?_, ?_, ?_, h15, ?_⟩
  · intro hc; simp [hc] at h8; exact h8
  · intro hf; simp [hf] at h9; exact h9
  · intro hs; simp [hs] at h10; exact h10
  · intro hsy; simp [hsy] at h11; exact hsy ▸ h11
  · intro hnb; simp [hnb] at h12; exact h12
  · intro ρ hρ hmem
    have hfalse := h13 ρ hρ
    rw [List.contains_iff_mem.mpr hmem] at hfalse
    cases hfalse
  · intro tp' htp' hne ρ hρ hmem
    rcases h14 tp' htp' with heq | hdisj
    · exact absurd heq hne
    · have hfalse := hdisj ρ hρ
      rw [List.contains_iff_mem.mpr hmem] at hfalse
      cases hfalse
  · intro hst; simp [hst] at h16; exact h16

theorem ValidTySubstMulti.not_containsStatic {tps : List TyParamDecl}
    {fnRegions : List LLBC.RegionVar} {θ : TySubst}
    (hval : ValidTySubstMulti tps fnRegions θ) {tp : TyParamDecl} (htp : tp ∈ tps) :
    (LLBCSharp.toSymbolicTy (θ tp.id)).containsRegion LLBCSharp.staticRegion = false :=
  (hval tp htp).2.2.2.2.2.2.2.2.2.2.2.1

theorem ValidTySubstMulti.isStatic_nonStaticRegions_nil {tps : List TyParamDecl}
    {fnRegions : List LLBC.RegionVar} {θ : TySubst}
    (hval : ValidTySubstMulti tps fnRegions θ) {tp : TyParamDecl} (htp : tp ∈ tps)
    (hst : tp.isStatic = true) :
    (LLBCSharp.toSymbolicTy (θ tp.id)).nonStaticRegions = [] :=
  (hval tp htp).2.2.2.2.2.2.2.2.2.2.2.2 hst

theorem ValidTySubstMulti.nonStaticRegions_eq_allRegions {tps : List TyParamDecl}
    {fnRegions : List LLBC.RegionVar} {θ : TySubst}
    (hval : ValidTySubstMulti tps fnRegions θ) {tp : TyParamDecl} (htp : tp ∈ tps) :
    (LLBCSharp.toSymbolicTy (θ tp.id)).nonStaticRegions =
      (LLBCSharp.toSymbolicTy (θ tp.id)).allRegions :=
  LLBCSharp.Ty.nonStaticRegions_eq_allRegions_of_false (hval.not_containsStatic htp)

theorem ValidTySubstMulti.instRegions_eq {tps : List TyParamDecl}
    {fnRegions : List LLBC.RegionVar} {θ : TySubst}
    (hval : ValidTySubstMulti tps fnRegions θ) (baseRegions : List LLBC.RegionVar) :
    instRegions tps baseRegions θ =
      baseRegions ++ dedupRegionsAux baseRegions
        (tps.flatMap (fun tp => (LLBCSharp.toSymbolicTy (θ tp.id)).allRegions)) :=
  instRegions_eq_of_not_containsStatic baseRegions θ fun _ htp => hval.not_containsStatic htp

theorem ValidTySubstMulti.instOutlives_eq {tps : List TyParamDecl}
    {fnRegions : List LLBC.RegionVar} {θ : TySubst}
    (hval : ValidTySubstMulti tps fnRegions θ)
    (baseOutlives : List (LLBC.RegionVar × LLBC.RegionVar)) :
    instOutlives tps baseOutlives θ =
      baseOutlives ++ tps.flatMap (fun tp =>
        (LLBCSharp.toSymbolicTy (θ tp.id)).allRegions.eraseDups.flatMap fun ρ_in =>
          tp.outlivesRegions.map fun ρ_out => (ρ_in, ρ_out)) :=
  instOutlives_eq_of_not_containsStatic baseOutlives θ fun _ htp => hval.not_containsStatic htp

theorem substGTySym_staticShapeOk_multi {tps : List TyParamDecl}
    {fnRegs : List LLBC.RegionVar} {θ : TySubst} (hval : ValidTySubstMulti tps fnRegs θ)
    {τ : GTy} (h : τ.staticShapeOkOf tps = true) :
    (substGTySym θ τ).staticShapeOk = true :=
  substGTySym_staticShapeOk_of_tp tps θ
    (fun _ htp => LLBCSharp.Ty.staticShapeOk_of_containsStatic_false (hval.not_containsStatic htp))
    (fun _ htp => (hval _ htp).2.2.2.1)
    (fun _ htp => (hval _ htp).2.2.2.2.2.2.2.2.1)
    (fun _ htp _ => hval.not_containsStatic htp) h

theorem substGPlaceSym_staticShapeOk_multi {tps : List TyParamDecl}
    {fnRegs : List LLBC.RegionVar} {θ : TySubst} (hval : ValidTySubstMulti tps fnRegs θ)
    {p : GPlace} (h : p.staticShapeOkGen tps = true) :
    (substGPlaceSym θ p).staticShapeOk = true :=
  toSymbolicPlace_substGPlace_staticShapeOk_of_tp tps θ
    (fun _ => substGTySym_staticShapeOk_multi hval) p h

theorem substGOperandSym_staticShapeOk_multi {tps : List TyParamDecl}
    {fnRegs : List LLBC.RegionVar} {θ : TySubst} (hval : ValidTySubstMulti tps fnRegs θ)
    {o : GOperand} (h : o.staticShapeOkGen tps = true) :
    (substGOperandSym θ o).staticShapeOk = true :=
  toSymbolicOperand_substGOperand_staticShapeOk_of_tp tps θ
    (fun _ => substGTySym_staticShapeOk_multi hval) o h

theorem substGRvalSym_staticShapeOk_multi {tps : List TyParamDecl}
    {fnRegs : List LLBC.RegionVar} {θ : TySubst} (hval : ValidTySubstMulti tps fnRegs θ)
    {rv : GRval} (h : rv.staticShapeOkGen tps = true) :
    (substGRvalSym θ rv).staticShapeOk = true :=
  toSymbolicRval_substGRval_staticShapeOk_of_tp tps θ
    (fun _ => substGTySym_staticShapeOk_multi hval) rv h

theorem substGStmtSym_staticShapeOk_multi {tps : List TyParamDecl}
    {fnRegs : List LLBC.RegionVar} {θ : TySubst} (hval : ValidTySubstMulti tps fnRegs θ)
    {s : GStmt} (h : s.staticShapeOkGen tps = true) :
    (substGStmtSym θ s).staticShapeOk = true :=
  toSymbolicStmt_substGStmt_staticShapeOk_of_tp tps θ
    (fun _ => substGTySym_staticShapeOk_multi hval) s h

theorem substGTySym_hasNonStaticMutBorrows_false_multi {tps : List TyParamDecl}
    {fnRegs : List LLBC.RegionVar} {θ : TySubst} (hval : ValidTySubstMulti tps fnRegs θ)
    {τ : GTy} (h : τ.hasNonStaticMutBorrowsGen tps = false) :
    (substGTySym θ τ).hasNonStaticMutBorrows = false :=
  substGTySym_hasNonStaticMut_false_of_tp tps θ
    (fun _ htp => ⟨(hval _ htp).2.2.2.2.2.2.2.2.1,
      fun hst => hval.isStatic_nonStaticRegions_nil htp hst⟩) τ h

private theorem find_tvar_mem_eq {tps : List TyParamDecl} {α : TyVar} {tp : TyParamDecl}
    (hfind : tps.find? (·.id == α) = some tp) :
    tp ∈ tps ∧ tp.id = α :=
  ⟨List.mem_of_find?_eq_some hfind,
   beq_iff_eq.mp (List.find?_some (p := fun tp : TyParamDecl => tp.id == α) hfind)⟩

private theorem toSymbolicTy_isCopy_eq_fanout (τ : LLBC.Ty) :
    (LLBCSharp.toSymbolicTy τ).isCopy = τ.isCopy := by
  induction τ with
  | bool | int | unit | rawPtr _ | ref _ _ | refMut _ _ | unsafeCell _ => rfl
  | pair _ _ ih₀ ih₁ => simp [LLBCSharp.toSymbolicTy, LLBCSharp.Ty.isCopy, LLBC.Ty.isCopy, ih₀, ih₁]
  | sum _ _ ih₀ ih₁ => simp [LLBCSharp.toSymbolicTy, LLBCSharp.Ty.isCopy, LLBC.Ty.isCopy, ih₀, ih₁]
  | adt s => cases s; rfl

private theorem toSymbolicTy_hasBorrows_eq_fanout (τ : LLBC.Ty) :
    (LLBCSharp.toSymbolicTy τ).hasBorrows = τ.hasBorrows := by
  induction τ with
  | bool | int | unit | rawPtr _ | ref _ _ | refMut _ _ => rfl
  | pair _ _ ih₀ ih₁ =>
    simp [LLBCSharp.toSymbolicTy, LLBCSharp.Ty.hasBorrows, LLBC.Ty.hasBorrows, ih₀, ih₁]
  | sum _ _ ih₀ ih₁ =>
    simp [LLBCSharp.toSymbolicTy, LLBCSharp.Ty.hasBorrows, LLBC.Ty.hasBorrows, ih₀, ih₁]
  | unsafeCell _ ih =>
    simpa [LLBCSharp.toSymbolicTy, LLBCSharp.Ty.hasBorrows, LLBC.Ty.hasBorrows] using ih
  | adt _ => rfl

private theorem hasNoRegions_toSymbolicTy_eq_fanout (τ : LLBC.Ty) :
    (LLBCSharp.toSymbolicTy τ).hasNoRegions = llbcHasNoRegions τ := by
  induction τ with
  | bool | int | unit => rfl
  | pair _ _ ih₀ ih₁ => simp [LLBCSharp.toSymbolicTy, LLBCSharp.Ty.hasNoRegions, llbcHasNoRegions, ih₀, ih₁]
  | sum _ _ ih₀ ih₁ => simp [LLBCSharp.toSymbolicTy, LLBCSharp.Ty.hasNoRegions, llbcHasNoRegions, ih₀, ih₁]
  | ref _ _ _ | refMut _ _ _ => rfl
  | unsafeCell _ ih => simp [LLBCSharp.toSymbolicTy, LLBCSharp.Ty.hasNoRegions, llbcHasNoRegions, ih]
  | rawPtr _ ih => simp [LLBCSharp.toSymbolicTy, LLBCSharp.Ty.hasNoRegions, llbcHasNoRegions, ih]
  | adt s => cases s; rfl

private theorem toSymbolicTy_noRawPtrRegions_eq_fanout (τ : LLBC.Ty) :
    (LLBCSharp.toSymbolicTy τ).noRawPtrRegions = llbcTyNoRawPtrRegions τ := by
  induction τ with
  | bool | int | unit => rfl
  | pair _ _ ih₀ ih₁ => simp [LLBCSharp.toSymbolicTy, LLBCSharp.Ty.noRawPtrRegions, llbcTyNoRawPtrRegions, ih₀, ih₁]
  | sum _ _ ih₀ ih₁ => simp [LLBCSharp.toSymbolicTy, LLBCSharp.Ty.noRawPtrRegions, llbcTyNoRawPtrRegions, ih₀, ih₁]
  | ref _ _ ih | refMut _ _ ih | unsafeCell _ ih =>
    simp [LLBCSharp.toSymbolicTy, LLBCSharp.Ty.noRawPtrRegions, llbcTyNoRawPtrRegions, ih]
  | rawPtr τ₀ _ =>
    simp [LLBCSharp.toSymbolicTy, LLBCSharp.Ty.noRawPtrRegions, llbcTyNoRawPtrRegions,
      hasNoRegions_toSymbolicTy_eq_fanout τ₀]
  | adt s => cases s; rfl

theorem substGTySym_isCopy_of_isCopyOf_multi {tps : List TyParamDecl} {fnRegs : List LLBC.RegionVar}
    {θ : TySubst} (hval : ValidTySubstMulti tps fnRegs θ) :
    ∀ {τ : GTy}, τ.isCopyOf tps = true → (substGTySym θ τ).isCopy = true
  | .bool, _ | .int, _ | .unit, _ | .ref _ _, _ | .rawPtr _, _ => rfl
  | .pair _ _, h => by
    simp only [GTy.isCopyOf, Bool.and_eq_true] at h
    simp [substGTySym_pair, LLBCSharp.Ty.isCopy,
      substGTySym_isCopy_of_isCopyOf_multi hval h.1,
      substGTySym_isCopy_of_isCopyOf_multi hval h.2]
  | .sum _ _, h => by
    simp only [GTy.isCopyOf, Bool.and_eq_true] at h
    simp [substGTySym_sum, LLBCSharp.Ty.isCopy,
      substGTySym_isCopy_of_isCopyOf_multi hval h.1,
      substGTySym_isCopy_of_isCopyOf_multi hval h.2]
  | .refMut _ _, h | .unsafeCell _, h | .adt _, h => by simp [GTy.isCopyOf] at h
  | .tvar α, h => by
    dsimp only [GTy.isCopyOf] at h
    cases hfind : tps.find? (·.id == α) with
    | none => rw [hfind] at h; cases h
    | some tp =>
      rw [hfind] at h
      obtain ⟨hmem, heq⟩ := find_tvar_mem_eq hfind
      have hcopy := (hval tp hmem).2.2.2.2.1 h
      rw [← heq]
      simpa [substGTySym, substGTy, toSymbolicTy_isCopy_eq_fanout] using hcopy

mutual
private theorem substGTyList_hasBorrows_false_multi (θ : TySubst) {tps : List TyParamDecl}
    {fnRegs : List LLBC.RegionVar} (hval : ValidTySubstMulti tps fnRegs θ) :
    ∀ {args : GTyList}, args.hasBorrowsOf tps = false →
      LLBC.TyList.hasBorrows (substGTyList θ args) = false
  | .nil, _ => rfl
  | .cons hd tl, h => by
    simp only [GTyList.hasBorrowsOf, Bool.or_eq_false_iff] at h
    have hhd := substGTySym_hasBorrows_false_multi hval h.1
    have htl := substGTyList_hasBorrows_false_multi θ hval h.2
    simp only [substGTyList, LLBC.TyList.hasBorrows, Bool.or_eq_false_iff]
    exact ⟨by simpa [substGTySym, toSymbolicTy_hasBorrows_eq_fanout] using hhd, htl⟩

private theorem substGAdtSpec_hasBorrows_false_multi (θ : TySubst) {tps : List TyParamDecl}
    {fnRegs : List LLBC.RegionVar} (hval : ValidTySubstMulti tps fnRegs θ) :
    ∀ {s : GAdtSpec}, s.hasBorrowsOf tps = false →
      (substGAdtSpec θ s).hasBorrows = false
  | .mk nm args szm1 m fr se sy cp rs bms, h => by
    simp only [GAdtSpec.hasBorrowsOf, Bool.or_eq_false_iff, Bool.not_eq_false'] at h
    have hargs := substGTyList_hasBorrows_false_multi θ hval h.2
    rw [substGAdtSpec, LLBC.AdtSpec.hasBorrows_eq]
    simp [LLBC.AdtSpec.regionArgs, LLBC.AdtSpec.typeArgs, List.isEmpty_iff.mp h.1, hargs]

theorem substGTySym_hasBorrows_false_multi {tps : List TyParamDecl}
    {fnRegs : List LLBC.RegionVar} {θ : TySubst} (hval : ValidTySubstMulti tps fnRegs θ) :
    ∀ {τ : GTy}, τ.hasBorrowsOf tps = false → (substGTySym θ τ).hasBorrows = false
  | .bool, _ | .int, _ | .unit, _ | .rawPtr _, _ => rfl
  | .pair _ _, h => by
    simp only [GTy.hasBorrowsOf, Bool.or_eq_false_iff] at h
    simp [substGTySym_pair, LLBCSharp.Ty.hasBorrows,
      substGTySym_hasBorrows_false_multi hval h.1,
      substGTySym_hasBorrows_false_multi hval h.2]
  | .sum _ _, h => by
    simp only [GTy.hasBorrowsOf, Bool.or_eq_false_iff] at h
    simp [substGTySym_sum, LLBCSharp.Ty.hasBorrows,
      substGTySym_hasBorrows_false_multi hval h.1,
      substGTySym_hasBorrows_false_multi hval h.2]
  | .ref _ _, h | .refMut _ _, h => by simp [GTy.hasBorrowsOf] at h
  | .unsafeCell τ, h => by
    dsimp only [GTy.hasBorrowsOf] at h
    simpa [substGTySym_unsafeCell, LLBCSharp.Ty.hasBorrows] using
      substGTySym_hasBorrows_false_multi hval h
  | .adt s, h => by
    dsimp only [GTy.hasBorrowsOf] at h
    simpa [substGTySym, substGTy, LLBCSharp.toSymbolicTy, LLBCSharp.Ty.hasBorrows] using
      substGAdtSpec_hasBorrows_false_multi θ hval h
  | .tvar α, h => by
    dsimp only [GTy.hasBorrowsOf] at h
    cases hfind : tps.find? (·.id == α) with
    | none => rw [hfind] at h; cases h
    | some tp =>
      rw [hfind] at h
      simp only [Bool.not_eq_false'] at h
      obtain ⟨hmem, heq⟩ := find_tvar_mem_eq hfind
      rw [← heq]
      exact (hval tp hmem).2.2.2.2.2.2.2.2.1 h
end

private theorem hasTopRef_false_of_hasBorrows_false_multi :
    ∀ {τ : LLBCSharp.Ty}, τ.hasBorrows = false → τ.hasTopRef = false
  | .bool, _ | .int, _ | .unit, _ | .rawPtr _, _ | .refMut _ _, _ | .unsafeCell _, _ | .adt _, _ => rfl
  | .ref _ _, h => by simp [LLBCSharp.Ty.hasBorrows] at h
  | .pair τ₀ τ₁, h | .sum τ₀ τ₁, h => by
    simp only [LLBCSharp.Ty.hasBorrows, Bool.or_eq_false_iff] at h
    simp [LLBCSharp.Ty.hasTopRef, hasTopRef_false_of_hasBorrows_false_multi h.1,
      hasTopRef_false_of_hasBorrows_false_multi h.2]

theorem substGTySym_hasTopRef_false_multi {tps : List TyParamDecl} {fnRegs : List LLBC.RegionVar}
    {θ : TySubst} (hval : ValidTySubstMulti tps fnRegs θ) :
    ∀ {τ : GTy}, τ.hasTopRefOf tps = false → (substGTySym θ τ).hasTopRef = false
  | .bool, _ | .int, _ | .unit, _ | .rawPtr _, _ | .refMut _ _, _ | .unsafeCell _, _ | .adt _, _ => rfl
  | .ref _ _, h => by simp [GTy.hasTopRefOf] at h
  | .pair _ _, h => by
    simp only [GTy.hasTopRefOf, Bool.or_eq_false_iff] at h
    simp [substGTySym_pair, LLBCSharp.Ty.hasTopRef,
      substGTySym_hasTopRef_false_multi hval h.1, substGTySym_hasTopRef_false_multi hval h.2]
  | .sum _ _, h => by
    simp only [GTy.hasTopRefOf, Bool.or_eq_false_iff] at h
    simp [substGTySym_sum, LLBCSharp.Ty.hasTopRef,
      substGTySym_hasTopRef_false_multi hval h.1, substGTySym_hasTopRef_false_multi hval h.2]
  | .tvar α, h => by
    dsimp only [GTy.hasTopRefOf] at h
    cases hfind : tps.find? (·.id == α) with
    | none => rw [hfind] at h; cases h
    | some tp =>
      rw [hfind] at h
      simp only [Bool.not_eq_false'] at h
      obtain ⟨hmem, heq⟩ := find_tvar_mem_eq hfind
      rw [← heq]
      exact hasTopRef_false_of_hasBorrows_false_multi ((hval tp hmem).2.2.2.2.2.2.2.2.1 h)

theorem substGTySym_noRefInRef_multi {tps : List TyParamDecl} {fnRegs : List LLBC.RegionVar}
    {θ : TySubst} (hval : ValidTySubstMulti tps fnRegs θ) :
    ∀ {τ : GTy}, τ.noRefInRefOf tps = true → (substGTySym θ τ).noRefInRef = true := by
  intro τ
  induction τ with
  | bool | int | unit | rawPtr _ | adt _ => intro _; rfl
  | pair τ₀ τ₁ ih₀ ih₁ =>
    intro h; simp only [GTy.noRefInRefOf, Bool.and_eq_true] at h
    simp [substGTySym_pair, LLBCSharp.Ty.noRefInRef, ih₀ h.1, ih₁ h.2]
  | sum τ₀ τ₁ ih₀ ih₁ =>
    intro h; simp only [GTy.noRefInRefOf, Bool.and_eq_true] at h
    simp [substGTySym_sum, LLBCSharp.Ty.noRefInRef, ih₀ h.1, ih₁ h.2]
  | ref ρ τ ih =>
    intro h; simp only [GTy.noRefInRefOf, Bool.and_eq_true, Bool.not_eq_true'] at h
    simp [substGTySym_ref, LLBCSharp.Ty.noRefInRef,
      substGTySym_hasTopRef_false_multi hval h.1, ih h.2]
  | refMut ρ τ ih =>
    intro h; simpa [GTy.noRefInRefOf, substGTySym_refMut, LLBCSharp.Ty.noRefInRef] using ih h
  | unsafeCell τ ih =>
    intro h; simpa [GTy.noRefInRefOf, substGTySym_unsafeCell, LLBCSharp.Ty.noRefInRef] using ih h
  | tvar α =>
    intro h; dsimp only [GTy.noRefInRefOf] at h
    cases hfind : tps.find? (·.id == α) with
    | none => rw [hfind] at h; cases h
    | some tp =>
      obtain ⟨hmem, heq⟩ := find_tvar_mem_eq hfind
      rw [← heq]; exact (hval tp hmem).1

theorem substGTySym_flatMut_multi {tps : List TyParamDecl} {fnRegs : List LLBC.RegionVar}
    {θ : TySubst} (hval : ValidTySubstMulti tps fnRegs θ) :
    ∀ {τ : GTy}, τ.flatMutOf tps = true → (substGTySym θ τ).flatMut = true := by
  intro τ
  induction τ with
  | bool | int | unit | rawPtr _ => intro _; rfl
  | pair τ₀ τ₁ ih₀ ih₁ =>
    intro h; simp only [GTy.flatMutOf, Bool.and_eq_true] at h
    simp [substGTySym_pair, LLBCSharp.Ty.flatMut, ih₀ h.1, ih₁ h.2]
  | sum τ₀ τ₁ ih₀ ih₁ =>
    intro h; simp only [GTy.flatMutOf, Bool.and_eq_true] at h
    simp [substGTySym_sum, LLBCSharp.Ty.flatMut, ih₀ h.1, ih₁ h.2]
  | ref ρ τ ih =>
    intro h; simpa [GTy.flatMutOf, substGTySym_ref, LLBCSharp.Ty.flatMut] using ih h
  | refMut ρ τ _ =>
    intro h; simp only [GTy.flatMutOf, Bool.not_eq_true'] at h
    simp [substGTySym_refMut, LLBCSharp.Ty.flatMut, substGTySym_hasBorrows_false_multi hval h]
  | unsafeCell τ _ =>
    intro h; simp only [GTy.flatMutOf, Bool.not_eq_true'] at h
    simp [substGTySym_unsafeCell, LLBCSharp.Ty.flatMut, substGTySym_hasBorrows_false_multi hval h]
  | adt s =>
    intro h
    cases s with
    | mk nm args szm1 m fr se sy cp rs bms =>
      simp only [GTy.flatMutOf, GAdtSpec.typeArgs, Bool.not_eq_true'] at h
      have hargs := substGTyList_hasBorrows_false_multi θ hval h
      simp only [substGTySym, substGTy, LLBCSharp.toSymbolicTy, LLBCSharp.Ty.flatMut,
        substGAdtSpec, LLBC.AdtSpec.flatMut_eq, LLBC.AdtSpec.typeArgs]
      simp [hargs]
  | tvar α =>
    intro h; dsimp only [GTy.flatMutOf] at h
    cases hfind : tps.find? (·.id == α) with
    | none => rw [hfind] at h; cases h
    | some tp =>
      obtain ⟨hmem, heq⟩ := find_tvar_mem_eq hfind
      rw [← heq]; exact (hval tp hmem).2.1

mutual
private theorem substGTyList_noRawPtrRegions_multi {tps : List TyParamDecl} {fnRegs : List LLBC.RegionVar}
    {θ : TySubst} (hval : ValidTySubstMulti tps fnRegs θ) :
    ∀ (l : GTyList), l.noRawPtrRegionsOf tps = true →
      llbcTyListNoRawPtrRegions (substGTyList θ l) = true
  | .nil, _ => rfl
  | .cons hd tl, h => by
    simp only [GTyList.noRawPtrRegionsOf, Bool.and_eq_true] at h
    have hhd := substGTySym_noRawPtrRegions_multi hval hd h.1
    rw [substGTySym, toSymbolicTy_noRawPtrRegions_eq_fanout] at hhd
    simp [substGTyList, llbcTyListNoRawPtrRegions, hhd, substGTyList_noRawPtrRegions_multi hval tl h.2]

private theorem substGAdtSpec_noRawPtrRegions_multi {tps : List TyParamDecl} {fnRegs : List LLBC.RegionVar}
    {θ : TySubst} (hval : ValidTySubstMulti tps fnRegs θ) :
    ∀ (s : GAdtSpec), s.noRawPtrRegionsOf tps = true →
      adtSpecNoRawPtrRegions (substGAdtSpec θ s) = true
  | .mk _ args _ _ _ _ _ _ _ _, h => by
    simp only [GAdtSpec.noRawPtrRegionsOf] at h
    simpa [substGAdtSpec, adtSpecNoRawPtrRegions] using substGTyList_noRawPtrRegions_multi hval args h

theorem substGTySym_noRawPtrRegions_multi {tps : List TyParamDecl} {fnRegs : List LLBC.RegionVar}
    {θ : TySubst} (hval : ValidTySubstMulti tps fnRegs θ) :
    ∀ (τ : GTy), τ.noRawPtrRegionsOf tps = true → (substGTySym θ τ).noRawPtrRegions = true
  | .bool, _ | .int, _ | .unit, _ => rfl
  | .pair τ₀ τ₁, h => by
    simp only [GTy.noRawPtrRegionsOf, Bool.and_eq_true] at h
    simp [substGTySym_pair, LLBCSharp.Ty.noRawPtrRegions,
      substGTySym_noRawPtrRegions_multi hval τ₀ h.1,
      substGTySym_noRawPtrRegions_multi hval τ₁ h.2]
  | .sum τ₀ τ₁, h => by
    simp only [GTy.noRawPtrRegionsOf, Bool.and_eq_true] at h
    simp [substGTySym_sum, LLBCSharp.Ty.noRawPtrRegions,
      substGTySym_noRawPtrRegions_multi hval τ₀ h.1,
      substGTySym_noRawPtrRegions_multi hval τ₁ h.2]
  | .ref _ τ, h | .refMut _ τ, h | .unsafeCell τ, h => by
    dsimp only [GTy.noRawPtrRegionsOf] at h
    simpa [substGTySym_ref, substGTySym_refMut, substGTySym_unsafeCell,
      LLBCSharp.Ty.noRawPtrRegions] using substGTySym_noRawPtrRegions_multi hval τ h
  | .rawPtr τ, h => by
    simp only [GTy.noRawPtrRegionsOf, Bool.and_eq_true, Bool.not_eq_true'] at h
    have hb := substGTySym_hasBorrows_false_multi hval h.1
    have hnr := substGTySym_noRawPtrRegions_multi hval τ h.2
    exact hasNoRegions_of_hasBorrows_false_of_noRawPtrRegions (substGTySym θ τ) hb hnr
  | .adt s, h => by
    dsimp only [GTy.noRawPtrRegionsOf] at h
    simpa [substGTySym, substGTy, LLBCSharp.toSymbolicTy, LLBCSharp.Ty.noRawPtrRegions] using
      substGAdtSpec_noRawPtrRegions_multi hval s h
  | .tvar α, h => by
    dsimp only [GTy.noRawPtrRegionsOf] at h
    cases hfind : tps.find? (·.id == α) with
    | none => rw [hfind] at h; cases h
    | some tp =>
      obtain ⟨hmem, heq⟩ := find_tvar_mem_eq hfind
      rw [← heq]; exact (hval tp hmem).2.2.2.1
end

theorem substGValWith_hasPlainTy_multi (expandRefMut : Bool) (loanOf : LLBCSharp.SymId → LLBC.Loan)
    {tps : List TyParamDecl} {fnRegs : List LLBC.RegionVar} {θ : TySubst}
    (hval : ValidTySubstMulti tps fnRegs θ) :
    ∀ {v : GVal} {τ : GTy},
      v.isPlain tps = true → v.ty.eqUpToRegions τ = true →
      τ.hasBorrowsOf tps = false → τ.noRawPtrRegionsOf tps = true →
      (substGValWith expandRefMut loanOf θ v).hasPlainTy (substGTySym θ τ) = true := by
  intro v
  induction v with
  | lit l =>
    intro τ _ heq _ _
    cases l <;> cases τ <;> simp [GVal.ty, GTy.eqUpToRegions] at heq <;> rfl
  | unit =>
    intro τ _ heq _ _
    cases τ <;> simp [GVal.ty, GTy.eqUpToRegions] at heq <;> rfl
  | pair v₀ v₁ ih₀ ih₁ =>
    intro τ hp heq hb hnr
    cases τ with
    | pair τ₀ τ₁ =>
      simp only [GVal.isPlain, Bool.and_eq_true] at hp
      simp only [GVal.ty, GTy.eqUpToRegions, Bool.and_eq_true] at heq
      simp only [GTy.hasBorrowsOf, Bool.or_eq_false_iff] at hb
      simp only [GTy.noRawPtrRegionsOf, Bool.and_eq_true] at hnr
      simp [substGValWith, substGTySym_pair, LLBCSharp.Val.hasPlainTy,
        ih₀ hp.1 heq.1 hb.1 hnr.1, ih₁ hp.2 heq.2 hb.2 hnr.2]
    | _ => simp [GVal.ty, GTy.eqUpToRegions] at heq
  | left v τ₁' ih =>
    intro τ hp heq hb hnr
    cases τ with
    | sum τ₀ τ₁ =>
      simp only [GVal.ty, GTy.eqUpToRegions, Bool.and_eq_true] at heq
      simp only [GTy.hasBorrowsOf, Bool.or_eq_false_iff] at hb
      simp only [GTy.noRawPtrRegionsOf, Bool.and_eq_true] at hnr
      have h1 := eq_of_eqUpToRegions_of_hasBorrows_false
        (eqUpToRegions_substGTySym_of_eqUpToRegions heq.2 θ)
        (substGTySym_hasBorrows_false_multi hval hb.2)
        (substGTySym_noRawPtrRegions_multi hval τ₁ hnr.2)
      simp [substGValWith, substGTySym_sum, LLBCSharp.Val.hasPlainTy, h1,
        ih hp heq.1 hb.1 hnr.1]
    | _ => simp [GVal.ty, GTy.eqUpToRegions] at heq
  | right τ₀' v ih =>
    intro τ hp heq hb hnr
    cases τ with
    | sum τ₀ τ₁ =>
      simp only [GVal.ty, GTy.eqUpToRegions, Bool.and_eq_true] at heq
      simp only [GTy.hasBorrowsOf, Bool.or_eq_false_iff] at hb
      simp only [GTy.noRawPtrRegionsOf, Bool.and_eq_true] at hnr
      have h0 := eq_of_eqUpToRegions_of_hasBorrows_false
        (eqUpToRegions_substGTySym_of_eqUpToRegions heq.1 θ)
        (substGTySym_hasBorrows_false_multi hval hb.1)
        (substGTySym_noRawPtrRegions_multi hval τ₀ hnr.1)
      simp [substGValWith, substGTySym_sum, LLBCSharp.Val.hasPlainTy, h0,
        ih hp heq.2 hb.2 hnr.2]
    | _ => simp [GVal.ty, GTy.eqUpToRegions] at heq
  | sym σ τ' =>
    intro τ _ heq hb hnr
    dsimp only [GVal.ty] at heq
    have hτ := eq_of_eqUpToRegions_of_hasBorrows_false
      (eqUpToRegions_substGTySym_of_eqUpToRegions heq θ)
      (substGTySym_hasBorrows_false_multi hval hb)
      (substGTySym_noRawPtrRegions_multi hval τ hnr)
    simp [substGValWith, LLBCSharp.Val.hasPlainTy, hτ]
  | bot _ | ignored _ | symB _ _ | borrowMut _ _ | loanMut _ _
  | borrowShr _ _ | loanShr _ _ | resBorrowMut _ _ =>
    intro τ hp _ _ _
    simp [GVal.isPlain] at hp

private theorem mem_implicitRegions_iff_cf {gfd : GFunDecl} {tp : TyParamDecl} {r_tp : LLBC.RegionVar} :
    (tp, r_tp) ∈ gfd.implicitRegions ↔
      tp ∈ gfd.tyParams ∧ tp.noBorrows = false ∧ tp.implicitRegion = some r_tp := by
  simp only [GFunDecl.implicitRegions, List.mem_filterMap]
  constructor
  · rintro ⟨tp', hmem, h⟩
    cases hnb : tp'.noBorrows <;> simp [hnb] at h
    cases hreg : tp'.implicitRegion <;> simp [hreg] at h
    rcases h with ⟨rfl, rfl⟩
    exact ⟨hmem, hnb, hreg⟩
  · rintro ⟨hmem, hnb, hreg⟩
    exact ⟨tp, hmem, by simp [hnb, hreg]⟩

mutual
private theorem allRegionsLLBC_eq_nil_of_hasBorrows_false_cf :
    ∀ (τ : LLBC.Ty), τ.hasBorrows = false → τ.allRegions = []
  | .bool, _ | .int, _ | .unit, _ | .rawPtr _, _ => rfl
  | .ref _ _, h | .refMut _ _, h => by simp [LLBC.Ty.hasBorrows] at h
  | .unsafeCell τ', h => by
    simp only [LLBC.Ty.hasBorrows] at h
    exact allRegionsLLBC_eq_nil_of_hasBorrows_false_cf τ' h
  | .pair τ₀ τ₁, h | .sum τ₀ τ₁, h => by
    simp only [LLBC.Ty.hasBorrows, Bool.or_eq_false_iff] at h
    simp [LLBC.Ty.allRegions, allRegionsLLBC_eq_nil_of_hasBorrows_false_cf τ₀ h.1,
      allRegionsLLBC_eq_nil_of_hasBorrows_false_cf τ₁ h.2]
  | .adt (.mk nm args szm m fl rs bms), h => by
    simp only [LLBC.Ty.hasBorrows, LLBC.AdtSpec.hasBorrows_eq, Bool.or_eq_false_iff] at h
    have hrs : rs = [] := by
      cases rs with | nil => rfl | cons _ _ => exact Bool.noConfusion h.1
    simp [LLBC.Ty.allRegions, LLBC.AdtSpec.allRegions, hrs]
    exact allRegionsList_eq_nil_of_hasBorrows_false_cf args h.2
termination_by τ => sizeOf τ
decreasing_by all_goals (simp_wf; try omega)

private theorem allRegionsList_eq_nil_of_hasBorrows_false_cf :
    ∀ (xs : LLBC.TyList), xs.hasBorrows = false → xs.allRegions = []
  | .nil, _ => rfl
  | .cons x xs', h => by
    simp only [LLBC.TyList.hasBorrows, Bool.or_eq_false_iff] at h
    simp [LLBC.TyList.allRegions, allRegionsLLBC_eq_nil_of_hasBorrows_false_cf x h.1,
      allRegionsList_eq_nil_of_hasBorrows_false_cf xs' h.2]
termination_by xs => sizeOf xs
decreasing_by all_goals (simp_wf; try omega)
end

private theorem allRegions_eq_nil_of_hasBorrows_false_cf :
    ∀ {τ : LLBCSharp.Ty}, τ.hasBorrows = false → τ.allRegions = [] := by
  intro τ h
  induction τ with
  | bool | int | unit | rawPtr _ => rfl
  | ref _ _ | refMut _ _ => simp [LLBCSharp.Ty.hasBorrows] at h
  | unsafeCell τ' ih =>
    simp only [LLBCSharp.Ty.hasBorrows] at h
    exact ih h
  | pair τ₀ τ₁ ih₀ ih₁ | sum τ₀ τ₁ ih₀ ih₁ =>
    simp only [LLBCSharp.Ty.hasBorrows, Bool.or_eq_false_iff] at h
    simp [LLBCSharp.Ty.allRegions, ih₀ h.1, ih₁ h.2]
  | adt s =>
    rcases s with ⟨nm, args, szm, m, fl, rs, bms⟩
    simp only [LLBCSharp.Ty.hasBorrows, LLBC.AdtSpec.hasBorrows_eq, Bool.or_eq_false_iff] at h
    have hrs : rs = [] := by
      cases rs with | nil => rfl | cons _ _ => exact Bool.noConfusion h.1
    simp [LLBCSharp.Ty.allRegions, LLBC.AdtSpec.allRegions, hrs]
    exact allRegionsList_eq_nil_of_hasBorrows_false_cf args h.2

theorem instRegions_eq_append_flat_multi {gfd : GFunDecl} {θ : TySubst}
    (hval : ValidTySubstMulti gfd.tyParams gfd.regions θ)
    (hnd_id : (gfd.tyParams.map TyParamDecl.id).Nodup)
    (himp_complete : ∀ tp ∈ gfd.tyParams, tp.noBorrows = false → tp.implicitRegion.isSome = true) :
    instRegions gfd.tyParams gfd.regions θ =
      gfd.regions ++ gfd.implicitRegions.flatMap
        (fun (tp, _) => (LLBCSharp.toSymbolicTy (θ tp.id)).allRegions.eraseDups) := by
  rw [hval.instRegions_eq]
  have himp_part :
      (gfd.tyParams.flatMap fun tp => (LLBCSharp.toSymbolicTy (θ tp.id)).allRegions) =
      gfd.implicitRegions.flatMap (fun (tp, _) => (LLBCSharp.toSymbolicTy (θ tp.id)).allRegions) := by
    have hsub : ∀ xs : List TyParamDecl,
        (∀ tp ∈ xs, tp ∈ gfd.tyParams) →
        (xs.flatMap fun tp => (LLBCSharp.toSymbolicTy (θ tp.id)).allRegions) =
        ((xs.filterMap fun tp => if tp.noBorrows then none else tp.implicitRegion.map (tp, ·)).flatMap
          fun (tp, _) => (LLBCSharp.toSymbolicTy (θ tp.id)).allRegions) := by
      intro xs hxs
      induction xs with
      | nil => rfl
      | cons tp tps ih =>
        have htp := hxs tp List.mem_cons_self
        have htail := ih (fun tp' hm => hxs tp' (List.mem_cons_of_mem _ hm))
        dsimp only [List.flatMap_cons, List.filterMap_cons]
        cases hnb : tp.noBorrows
        · obtain ⟨r, hr⟩ := Option.isSome_iff_exists.mp (himp_complete tp htp hnb)
          simp only [hr, Option.map_some, List.flatMap_cons]
          exact congrArg (_ ++ ·) htail
        · have hnoBor : (LLBCSharp.toSymbolicTy (θ tp.id)).hasBorrows = false :=
            (hval tp htp).2.2.2.2.2.2.2.2.1 hnb
          have hnil : (LLBCSharp.toSymbolicTy (θ tp.id)).allRegions = [] :=
            allRegions_eq_nil_of_hasBorrows_false_cf hnoBor
          simp [hnil]
          exact htail
    exact hsub gfd.tyParams (fun _ hm => hm)
  rw [himp_part]
  have hnd_imp : (gfd.implicitRegions.map (fun p => p.1.id)).Nodup := by
    have hsub : ∀ xs : List TyParamDecl, (xs.map TyParamDecl.id).Nodup →
        ((xs.filterMap fun tp => if tp.noBorrows then none else tp.implicitRegion.map (tp, ·)).map
          (fun p => p.1.id)).Nodup := by
      intro xs hxs
      induction xs with
      | nil => exact .nil
      | cons x xs ih =>
        simp only [List.map_cons, List.nodup_cons] at hxs
        dsimp only [List.filterMap_cons]
        cases hxb : x.noBorrows
        · simp only [Bool.false_eq_true, ↓reduceIte]
          cases x.implicitRegion with
          | none => exact ih hxs.2
          | some r =>
            simp only [Option.map_some, List.map_cons]
            rw [List.nodup_cons]
            refine ⟨fun hm => hxs.1 (by
              rw [List.mem_map] at hm
              rcases hm with ⟨⟨tp', r'⟩, hmem', heq⟩
              dsimp only at heq
              rw [List.mem_filterMap] at hmem'
              rcases hmem' with ⟨tp'', hmem'', hopt⟩
              cases hnb'' : tp''.noBorrows <;> simp [hnb''] at hopt
              cases hreg'' : tp''.implicitRegion <;> simp [hreg''] at hopt
              rcases hopt with ⟨rfl, rfl⟩
              exact heq ▸ List.mem_map_of_mem hmem''), ih hxs.2⟩
        · simp only [↓reduceIte]
          exact ih hxs.2
    exact hsub gfd.tyParams hnd_id
  have hdedup_imps : ∀ (seen : List LLBC.RegionVar) (ps : List (TyParamDecl × LLBC.RegionVar)),
      (∀ p ∈ ps, p.1 ∈ gfd.tyParams) → (ps.map (fun p => p.1.id)).Nodup →
      (∀ p ∈ ps, ∀ ρ ∈ (LLBCSharp.toSymbolicTy (θ p.1.id)).allRegions, ρ ∉ seen) →
      dedupRegionsAux seen (ps.flatMap (fun (tp, _) => (LLBCSharp.toSymbolicTy (θ tp.id)).allRegions)) =
        ps.flatMap (fun (tp, _) => (LLBCSharp.toSymbolicTy (θ tp.id)).allRegions.eraseDups) := by
    intro seen ps hsub hndp hdisj_s
    induction ps with
    | nil => rfl
    | cons p ps ih =>
      simp only [List.map_cons, List.nodup_cons] at hndp
      simp only [List.flatMap_cons]
      have hp_mem : p.1 ∈ gfd.tyParams := hsub p List.mem_cons_self
      have hdisj_tail : ∀ ρ₁ ∈ (LLBCSharp.toSymbolicTy (θ p.1.id)).allRegions,
          ρ₁ ∉ ps.flatMap (fun (tp, _) => (LLBCSharp.toSymbolicTy (θ tp.id)).allRegions) := by
        intro ρ₁ hρ₁ hρ₂
        rw [List.mem_flatMap] at hρ₂
        rcases hρ₂ with ⟨q, hq, hρq⟩
        have hq_mem : q.1 ∈ gfd.tyParams := hsub q (List.mem_cons_of_mem _ hq)
        have hne_id : q.1.id ≠ p.1.id := fun heq => hndp.1 (heq ▸ List.mem_map_of_mem hq)
        exact (hval p.1 hp_mem).2.2.2.2.2.2.2.2.2.2.1 q.1 hq_mem hne_id ρ₁ hρ₁ hρq
      rw [dedupRegionsAux_append_disj seen _ _ hdisj_tail,
        dedupRegionsAux_disj_seen seen _ (hdisj_s p List.mem_cons_self),
        dedupRegionsAux_nil_eq_eraseDups,
        ih (fun q hq => hsub q (List.mem_cons_of_mem _ hq)) hndp.2
          (fun q hq => hdisj_s q (List.mem_cons_of_mem _ hq))]
  rw [hdedup_imps gfd.regions gfd.implicitRegions (fun p hp => (mem_implicitRegions_iff_cf.mp hp).1) hnd_imp
    (fun ⟨tp, r_tp⟩ hm ρ hρ_tp hρ_base =>
      (hval tp (mem_implicitRegions_iff_cf.mp hm).1).2.2.2.2.2.2.2.2.2.1 ρ hρ_tp hρ_base)]

/-! ## Section 2: Collision-Free Cantor Pairing (`fanoutAbsId`) -/

/-- Collision-free bijective Cantor pairing encoding `(aid, idx) ↦ AbsId`. -/
def fanoutAbsId (aid idx : Nat) : LLBCSharp.AbsId :=
  ((aid + idx) * (aid + idx + 1)) / 2 + idx

private def triNat (n : Nat) : Nat :=
  (n * (n + 1)) / 2

private theorem two_mul_triNat (n : Nat) : 2 * triNat n = n * (n + 1) := by
  dsimp only [triNat]
  have heven : n * (n + 1) % 2 = 0 := by
    rcases Nat.mod_two_eq_zero_or_one n with h0 | h1
    · simp [Nat.mul_mod, h0]
    · simp [Nat.mul_mod, h1, Nat.add_mod]
  omega

private theorem triNat_succ (n : Nat) : triNat (n + 1) = triNat n + n + 1 := by
  have h1 := two_mul_triNat (n + 1)
  have h0 := two_mul_triNat n
  have hmul : (n + 1) * (n + 1 + 1) = n * (n + 1) + 2 * (n + 1) := by
    calc (n + 1) * (n + 1 + 1)
        = (n + 1) * (n + 2) := rfl
      _ = (n + 1) * n + (n + 1) * 2 := Nat.mul_add (n + 1) n 2
      _ = n * (n + 1) + 2 * (n + 1) := by rw [Nat.mul_comm (n + 1) n, Nat.mul_comm (n + 1) 2]
  omega

private theorem triNat_mono {a b : Nat} (h : a ≤ b) : triNat a ≤ triNat b := by
  dsimp only [triNat]
  exact Nat.div_le_div_right (Nat.mul_le_mul h (Nat.add_le_add_right h 1))

private theorem fanoutAbsId_lt_of_sum_lt {a₁ i₁ a₂ i₂ : Nat}
    (hlt : a₁ + i₁ < a₂ + i₂) :
    fanoutAbsId a₁ i₁ < fanoutAbsId a₂ i₂ := by
  have hle : a₁ + i₁ + 1 ≤ a₂ + i₂ := hlt
  have htri : triNat (a₁ + i₁ + 1) ≤ triNat (a₂ + i₂) := triNat_mono hle
  rw [triNat_succ] at htri
  change triNat (a₁ + i₁) + i₁ < triNat (a₂ + i₂) + i₂
  omega

theorem fanoutAbsId_inj {a₁ i₁ a₂ i₂ : Nat}
    (h : fanoutAbsId a₁ i₁ = fanoutAbsId a₂ i₂) :
    a₁ = a₂ ∧ i₁ = i₂ := by
  rcases Nat.lt_trichotomy (a₁ + i₁) (a₂ + i₂) with hlt | heq | hgt
  · exact False.elim (Nat.ne_of_lt (fanoutAbsId_lt_of_sum_lt hlt) h)
  · have htri : triNat (a₁ + i₁) = triNat (a₂ + i₂) := congrArg triNat heq
    change triNat (a₁ + i₁) + i₁ = triNat (a₂ + i₂) + i₂ at h
    rw [htri] at h
    have hi : i₁ = i₂ := Nat.add_left_cancel h
    subst hi
    exact ⟨Nat.add_right_cancel heq, rfl⟩
  · exact False.elim (Nat.ne_of_lt (fanoutAbsId_lt_of_sum_lt hgt) h.symm)

theorem fanoutAbsId_ne_of_fst_ne {a₁ i₁ a₂ i₂ : Nat} (hne : a₁ ≠ a₂) :
    fanoutAbsId a₁ i₁ ≠ fanoutAbsId a₂ i₂ :=
  fun h => hne (fanoutAbsId_inj h).1

theorem fanoutAbsId_ne_of_snd_ne {a₁ i₁ a₂ i₂ : Nat} (hne : i₁ ≠ i₂) :
    fanoutAbsId a₁ i₁ ≠ fanoutAbsId a₂ i₂ :=
  fun h => hne (fanoutAbsId_inj h).2

/-! ## Section 3: Fan-Out Abstraction & State Lowering -/

/-- Deduplicated region mapping for fan-out lowering (`mapRegion` followed by `eraseDups`). -/
def mapRegionDedup (tps : List TyParamDecl) (θ : TySubst) (ρ : LLBC.RegionVar) :
    List LLBC.RegionVar :=
  (mapRegion tps θ ρ).eraseDups

theorem mapRegionDedup_nodup (tps : List TyParamDecl) (θ : TySubst) (ρ : LLBC.RegionVar) :
    (mapRegionDedup tps θ ρ).Nodup :=
  nodup_eraseDups _

theorem mem_mapRegionDedup_iff {tps : List TyParamDecl} {θ : TySubst} {ρ c : LLBC.RegionVar} :
    c ∈ mapRegionDedup tps θ ρ ↔ c ∈ mapRegion tps θ ρ :=
  List.mem_eraseDups

theorem mem_flatMap_mapRegionDedup_iff {tps : List TyParamDecl} {θ : TySubst}
    {R : List LLBC.RegionVar} {c : LLBC.RegionVar} :
    c ∈ R.flatMap (mapRegionDedup tps θ) ↔ c ∈ R.flatMap (mapRegion tps θ) := by
  simp only [List.mem_flatMap, mem_mapRegionDedup_iff]

theorem flatMap_mapRegionDedup_eraseDups_isEmpty (tps : List TyParamDecl) (θ : TySubst)
    (R : List LLBC.RegionVar) :
    (R.flatMap (mapRegionDedup tps θ)).eraseDups.isEmpty =
      (R.flatMap (mapRegion tps θ)).isEmpty := by
  cases h₁ : (R.flatMap (mapRegionDedup tps θ)).eraseDups with
  | nil =>
    cases h₂ : R.flatMap (mapRegion tps θ) with
    | nil => rfl
    | cons x _ =>
      have hx : x ∈ R.flatMap (mapRegion tps θ) := by rw [h₂]; exact List.mem_cons_self
      have hx' : x ∈ (R.flatMap (mapRegionDedup tps θ)).eraseDups :=
        List.mem_eraseDups.mpr (mem_flatMap_mapRegionDedup_iff.mpr hx)
      rw [h₁] at hx'; cases hx'
  | cons x _ =>
    cases h₂ : R.flatMap (mapRegion tps θ) with
    | nil =>
      have hx : x ∈ (R.flatMap (mapRegionDedup tps θ)).eraseDups := by rw [h₁]; exact List.mem_cons_self
      have hx' : x ∈ R.flatMap (mapRegion tps θ) := mem_flatMap_mapRegionDedup_iff.mp (List.mem_eraseDups.mp hx)
      rw [h₂] at hx'; cases hx'
    | cons _ _ => rfl

/-- Deduplicated non-fanned-out lowering of `GAbsProj` under `(tps, θ)`: computes
    `R' := (R.flatMap (mapRegionDedup tps θ)).eraseDups` so concrete projector region lists
    are unconditionally `Nodup` even when `θ` repeats a lifetime. -/
def substGAbsProjDedup? (tps : List TyParamDecl) (θ : TySubst) :
    GAbsProj → Option LLBCSharp.AbsProj
  | .projLoans σ τ R =>
    let R' := (R.flatMap (mapRegionDedup tps θ)).eraseDups
    if R'.isEmpty then none else some (.projLoans σ (substGTySym θ τ) R')
  | .projBorrows σ τ R =>
    let R' := (R.flatMap (mapRegionDedup tps θ)).eraseDups
    if R'.isEmpty then none else some (.projBorrows σ (substGTySym θ τ) R')
  | .pendingProjLoans ℓ τ R =>
    let R' := (R.flatMap (mapRegionDedup tps θ)).eraseDups
    if R'.isEmpty then none else some (.pendingProjLoans ℓ (substGTySym θ τ) R')
  | .pendingProjBorrows ℓ τ R =>
    let R' := (R.flatMap (mapRegionDedup tps θ)).eraseDups
    if R'.isEmpty then none else some (.pendingProjBorrows ℓ (substGTySym θ τ) R')

theorem substGAbsProjDedup?_substLoan (tps : List TyParamDecl) (θ : TySubst)
    (ℓ_new ℓ_old : LLBC.Loan) (p : GAbsProj) :
    substGAbsProjDedup? tps θ (p.substLoan ℓ_new ℓ_old) =
      (substGAbsProjDedup? tps θ p).map (LLBCSharp.AbsProj.substLoan ℓ_new ℓ_old) := by
  cases p <;> dsimp only [GAbsProj.substLoan, substGAbsProjDedup?] <;> split <;> rfl

theorem substGAbsProjDedup?_substSymB (tps : List TyParamDecl) (θ : TySubst)
    (σ_new σ_old : LLBCSharp.SymId) (p : GAbsProj) :
    substGAbsProjDedup? tps θ (p.substSymB σ_new σ_old) =
      (substGAbsProjDedup? tps θ p).map (LLBCSharp.AbsProj.substSymB σ_new σ_old) := by
  cases p <;> dsimp only [GAbsProj.substSymB, substGAbsProjDedup?] <;> split <;>
    simp [LLBCSharp.AbsProj.substSymB]

theorem substGAbsProjDedup?_resolvePendingLoan (tps : List TyParamDecl) (θ : TySubst)
    (ℓ : LLBC.Loan) (σ_new : LLBCSharp.SymId) (p : GAbsProj)
    (hpend : ∀ τ R, p = .pendingProjLoans ℓ τ R → ¬ (R.flatMap (mapRegion tps θ)).isEmpty) :
    substGAbsProjDedup? tps θ (p.resolvePendingLoan ℓ σ_new) =
      (substGAbsProjDedup? tps θ p).map (LLBCSharp.AbsProj.resolvePendingLoan ℓ σ_new) := by
  cases p with
  | projLoans _ _ R | projBorrows _ _ R | pendingProjBorrows _ _ R =>
    dsimp only [GAbsProj.resolvePendingLoan, substGAbsProjDedup?]
    split <;> rfl
  | pendingProjLoans ℓ' τ R =>
    dsimp only [GAbsProj.resolvePendingLoan, substGAbsProjDedup?]
    by_cases hℓ : ℓ' = ℓ
    · subst hℓ
      have hne : ((R.flatMap (mapRegionDedup tps θ)).eraseDups).isEmpty = false := by
        rw [flatMap_mapRegionDedup_eraseDups_isEmpty]
        exact Bool.eq_false_iff.mpr (hpend τ R rfl)
      simp [hne, LLBCSharp.AbsProj.resolvePendingLoan]
    · have hℓf : (ℓ' == ℓ) = false := beq_false_of_ne hℓ
      simp only [hℓf, Bool.false_eq_true, ↓reduceIte]
      split <;> simp [LLBCSharp.AbsProj.resolvePendingLoan, hℓf]

/-- Lower a `GAbsProj` specifically for concrete region `c` inside a fanned-out
    implicit `GRegionAbs`, projecting `R'` onto `[c]` when `c ∈ R'` and `τ'.containsRegion c`. -/
def substGAbsProjAt? (tps : List TyParamDecl) (θ : TySubst) (c : LLBC.RegionVar) :
    GAbsProj → Option LLBCSharp.AbsProj
  | .projLoans σ τ R =>
    let R' := R.flatMap (mapRegion tps θ)
    let τ' := substGTySym θ τ
    if R'.contains c && τ'.containsRegion c then some (.projLoans σ τ' [c]) else none
  | .projBorrows σ τ R =>
    let R' := R.flatMap (mapRegion tps θ)
    let τ' := substGTySym θ τ
    if R'.contains c && τ'.containsRegion c then some (.projBorrows σ τ' [c]) else none
  | .pendingProjLoans ℓ τ R =>
    let R' := R.flatMap (mapRegion tps θ)
    let τ' := substGTySym θ τ
    if R'.contains c && τ'.containsRegion c then some (.pendingProjLoans ℓ τ' [c]) else none
  | .pendingProjBorrows ℓ τ R =>
    let R' := R.flatMap (mapRegion tps θ)
    let τ' := substGTySym θ τ
    if R'.contains c && τ'.containsRegion c then some (.pendingProjBorrows ℓ τ' [c]) else none

theorem substGAbsProjAt?_substLoan (tps : List TyParamDecl) (θ : TySubst)
    (c : LLBC.RegionVar) (ℓ_new ℓ_old : LLBC.Loan) (p : GAbsProj) :
    substGAbsProjAt? tps θ c (p.substLoan ℓ_new ℓ_old) =
      (substGAbsProjAt? tps θ c p).map (LLBCSharp.AbsProj.substLoan ℓ_new ℓ_old) := by
  cases p <;> dsimp only [GAbsProj.substLoan, substGAbsProjAt?] <;> split <;> rfl

theorem substGAbsProjAt?_substSymB (tps : List TyParamDecl) (θ : TySubst)
    (c : LLBC.RegionVar) (σ_new σ_old : LLBCSharp.SymId) (p : GAbsProj) :
    substGAbsProjAt? tps θ c (p.substSymB σ_new σ_old) =
      (substGAbsProjAt? tps θ c p).map (LLBCSharp.AbsProj.substSymB σ_new σ_old) := by
  cases p <;> dsimp only [GAbsProj.substSymB, substGAbsProjAt?]
  · split <;> simp [LLBCSharp.AbsProj.substSymB]
  · split <;> simp [LLBCSharp.AbsProj.substSymB]
  · split <;> rfl
  · split <;> rfl

theorem substGAbsProjAt?_resolvePendingLoan (tps : List TyParamDecl) (θ : TySubst)
    (c : LLBC.RegionVar) (ℓ : LLBC.Loan) (σ_new : LLBCSharp.SymId) (p : GAbsProj) :
    substGAbsProjAt? tps θ c (p.resolvePendingLoan ℓ σ_new) =
      (substGAbsProjAt? tps θ c p).map (LLBCSharp.AbsProj.resolvePendingLoan ℓ σ_new) := by
  cases p
  · dsimp only [GAbsProj.resolvePendingLoan, substGAbsProjAt?]; split <;> rfl
  · dsimp only [GAbsProj.resolvePendingLoan, substGAbsProjAt?]; split <;> rfl
  · dsimp only [GAbsProj.resolvePendingLoan]
    rename_i ℓ' τ R
    by_cases hℓ : ℓ' = ℓ
    · subst hℓ
      simp only [beq_self_eq_true, ↓reduceIte, substGAbsProjAt?]
      split <;> simp [LLBCSharp.AbsProj.resolvePendingLoan]
    · have hbf : (ℓ' == ℓ) = false := beq_false_of_ne hℓ
      simp only [hbf, Bool.false_eq_true, ↓reduceIte, substGAbsProjAt?]
      split <;> simp [LLBCSharp.AbsProj.resolvePendingLoan, hbf]
  · dsimp only [GAbsProj.resolvePendingLoan, substGAbsProjAt?]; split <;> rfl

/-- Whether `A : GRegionAbs` fans out per mapped concrete region (single-region implicit abstraction). -/
def GRegionAbs.isFannedOut (A : GRegionAbs) : Bool :=
  A.isImplicit && (A.regions.length == 1)

/-- Concrete deduplicated region list obtained by expanding `A.regions` via `mapRegionDedup tps θ`. -/
def GRegionAbs.fanoutRegions (tps : List TyParamDecl) (θ : TySubst) (A : GRegionAbs) :
    List LLBC.RegionVar :=
  (A.regions.flatMap (mapRegionDedup tps θ)).eraseDups

theorem GRegionAbs.fanoutRegions_nodup (tps : List TyParamDecl) (θ : TySubst) (A : GRegionAbs) :
    (A.fanoutRegions tps θ).Nodup :=
  nodup_eraseDups _

theorem GRegionAbs.mem_fanoutRegions_iff {tps : List TyParamDecl} {θ : TySubst} {A : GRegionAbs}
    {c : LLBC.RegionVar} :
    c ∈ A.fanoutRegions tps θ ↔ c ∈ A.regions.flatMap (mapRegion tps θ) :=
  List.mem_eraseDups.trans mem_flatMap_mapRegionDedup_iff

/-- Number of concrete `LLBCSharp.RegionAbs` copies produced by lowering `A`. -/
def GRegionAbs.fanoutCount (tps : List TyParamDecl) (θ : TySubst) (A : GRegionAbs) : Nat :=
  if A.isErased tps θ then 0
  else if A.isFannedOut then (A.fanoutRegions tps θ).length
  else 1

/-- Ordered list of concrete `LLBCSharp.AbsId`s produced by lowering `A`. -/
def GRegionAbs.fanoutIds (tps : List TyParamDecl) (θ : TySubst) (A : GRegionAbs) :
    List LLBCSharp.AbsId :=
  (List.range (A.fanoutCount tps θ)).map (fanoutAbsId A.absId)

theorem GRegionAbs.fanoutCount_pos_of_not_erased {tps : List TyParamDecl} {θ : TySubst}
    {A : GRegionAbs} (hner : A.isErased tps θ = false) :
    0 < A.fanoutCount tps θ := by
  dsimp only [GRegionAbs.fanoutCount]
  rw [hner]
  simp only [Bool.false_eq_true, ↓reduceIte]
  cases hf : A.isFannedOut
  · simp
  · simp only [↓reduceIte]
    have himp : A.isImplicit = true := by
      have hf' := hf
      dsimp only [GRegionAbs.isFannedOut] at hf'
      exact (Bool.and_eq_true _ _ |>.mp hf').1
    have hne : (A.regions.flatMap (mapRegion tps θ)).isEmpty = false := by
      dsimp only [GRegionAbs.isErased] at hner
      rw [himp] at hner
      simpa using hner
    cases hreg : A.fanoutRegions tps θ with
    | nil =>
      dsimp only [GRegionAbs.fanoutRegions] at hreg
      have hnil : (A.regions.flatMap (mapRegion tps θ)).isEmpty = true := by
        rw [← flatMap_mapRegionDedup_eraseDups_isEmpty, hreg]; rfl
      rw [hnil] at hne
      cases hne
    | cons _ _ => simp

/-- Metadata `(absId, isFannedOut, regions, fanoutCount)` for active abstractions in `GState.abs`. -/
abbrev FanoutMeta := LLBCSharp.AbsId × Bool × List LLBC.RegionVar × Nat

def mkFanoutMeta (tps : List TyParamDecl) (θ : TySubst) (As : List GRegionAbs) :
    List FanoutMeta :=
  As.filterMap fun A =>
    if A.isErased tps θ then none
    else some (A.absId, A.isFannedOut, A.regions, A.fanoutCount tps θ)

/-- Map a single generic target `absId` (`tid`) from source `(srcFanned, srcRegs, idx)`
    to its concrete `AbsId`s according to `metaList`. -/
def mapFanoutTargetIds (metaList : List FanoutMeta)
    (srcFanned : Bool) (srcRegs : List LLBC.RegionVar) (idx : Nat)
    (tid : LLBCSharp.AbsId) : List LLBCSharp.AbsId :=
  match metaList.find? (fun e => e.1 == tid) with
  | none => []
  | some (_, dstFanned, dstRegs, cnt) =>
    if dstFanned then
      if srcFanned && srcRegs == dstRegs then
        if idx < cnt then [fanoutAbsId tid idx] else []
      else
        (List.range cnt).map (fanoutAbsId tid)
    else
      if 0 < cnt then [fanoutAbsId tid 0] else []

def fanoutExtraVals (expandRefMut : Bool) (loanOf : LLBCSharp.SymId → LLBC.Loan)
    (tps : List TyParamDecl) (θ : TySubst) (cOpt : Option LLBC.RegionVar)
    (projs : List GAbsProj) : List LLBCSharp.Val :=
  if expandRefMut then
    projs.filterMap fun
      | .projBorrows σ τ R =>
        let R' := R.flatMap (mapRegion tps θ)
        match substGTySym θ τ with
        | .refMut _ τ_in =>
          let ok := match cOpt with
            | some c => R'.contains c && !τ_in.hasBorrows && (LLBCSharp.Ty.refMut c τ_in).containsRegion c
            | none => !R'.isEmpty && !τ_in.hasBorrows
          if ok then some (.borrowMut (loanOf σ) (.ignored τ_in)) else none
        | _ => none
      | .projLoans σ τ R =>
        let R' := R.flatMap (mapRegion tps θ)
        match substGTySym θ τ with
        | .refMut _ τ_in =>
          let ok := match cOpt with
            | some c => R'.contains c && !τ_in.hasBorrows && (LLBCSharp.Ty.refMut c τ_in).containsRegion c
            | none => !R'.isEmpty && !τ_in.hasBorrows
          if ok then some (.loanMut (loanOf σ) τ_in) else none
        | _ => none
      | _ => none
  else []

def fanoutMappedProjs (expandRefMut : Bool) (tps : List TyParamDecl) (θ : TySubst)
    (cOpt : Option LLBC.RegionVar) (projs : List GAbsProj) : List LLBCSharp.AbsProj :=
  let sub := match cOpt with
    | some c => substGAbsProjAt? tps θ c
    | none => substGAbsProjDedup? tps θ
  if expandRefMut then
    projs.filterMap fun p =>
      match p with
      | .projBorrows _ τ R | .projLoans _ τ R =>
        let R' := R.flatMap (mapRegion tps θ)
        let hit := match cOpt with
          | some c => R'.contains c
          | none => !R'.isEmpty
        match substGTySym θ τ with
        | .refMut _ τ_in => if hit && !τ_in.hasBorrows then none else sub p
        | _ => sub p
      | _ => sub p
  else projs.filterMap sub

def substGRegionAbsOne (expandRefMut : Bool) (loanOf : LLBCSharp.SymId → LLBC.Loan)
    (tps : List TyParamDecl) (θ : TySubst) (metaList : List FanoutMeta)
    (A : GRegionAbs) (idx : Nat) (regs : List LLBC.RegionVar)
    (cOpt : Option LLBC.RegionVar) : LLBCSharp.RegionAbs :=
  let mappedVals := if idx == 0 then A.vals.map (substGValWith expandRefMut loanOf θ) else []
  let extraVals := fanoutExtraVals expandRefMut loanOf tps θ cOpt A.projs
  let mappedProjs := fanoutMappedProjs expandRefMut tps θ cOpt A.projs
  { absId := fanoutAbsId A.absId idx
    regions := regs
    vals := mappedVals ++ extraVals
    projs := mappedProjs
    waitsOn := A.waitsOn.flatMap (mapFanoutTargetIds metaList A.isFannedOut A.regions idx)
    edgeOutTys := (A.edgeOutIds.flatMap (mapFanoutTargetIds metaList A.isFannedOut A.regions idx)).map (·, [])
    noPureShr := A.noPureShr }

/-- Fan out a single `GRegionAbs` into `0`, `1`, or `k` concrete `LLBCSharp.RegionAbs`s. -/
def substGRegionAbsFanout? (expandRefMut : Bool) (loanOf : LLBCSharp.SymId → LLBC.Loan)
    (tps : List TyParamDecl) (θ : TySubst) (metaList : List FanoutMeta)
    (A : GRegionAbs) : List LLBCSharp.RegionAbs :=
  if A.isErased tps θ then []
  else if A.isFannedOut then
    (A.fanoutRegions tps θ).zipIdx.map fun (c, idx) =>
      substGRegionAbsOne expandRefMut loanOf tps θ metaList A idx [c] (some c)
  else
    [substGRegionAbsOne expandRefMut loanOf tps θ metaList A 0 (A.fanoutRegions tps θ) none]

/-- Interleave paired lists `[p₀, m₀, p₁, m₁, ...]` preserving order. -/
def interleavePairs {α : Type} : List α → List α → List α
  | x :: xs, y :: ys => x :: y :: interleavePairs xs ys
  | xs, ys => xs ++ ys

/-- Pairing predicate recognizing adjacent `(A_pipe, A_main)` implicit pairs that should be
    interleaved `[pipe_{c_0}, main_{c_0}, pipe_{c_1}, main_{c_1}, ...]` to match `buildDagAbsList`. -/
def isFanoutPipeMainPair (A_pipe A_main : GRegionAbs) : Bool :=
  A_pipe.isFannedOut && A_pipe.isPipe &&
  A_main.isFannedOut && !A_main.isPipe &&
  A_pipe.regions == A_main.regions &&
  A_pipe.edgeOutIds.contains A_main.absId

/-- Lower a list of `GRegionAbs` with paired `(pipe, main)` interleaving against `metaList`. -/
def substGAbsListFanoutAux (expandRefMut : Bool) (loanOf : LLBCSharp.SymId → LLBC.Loan)
    (tps : List TyParamDecl) (θ : TySubst) (metaList : List FanoutMeta) :
    List GRegionAbs → List LLBCSharp.RegionAbs
  | [] => []
  | [A] => substGRegionAbsFanout? expandRefMut loanOf tps θ metaList A
  | A₁ :: A₂ :: rest =>
    if isFanoutPipeMainPair A₁ A₂ then
      interleavePairs
        (substGRegionAbsFanout? expandRefMut loanOf tps θ metaList A₁)
        (substGRegionAbsFanout? expandRefMut loanOf tps θ metaList A₂) ++
      substGAbsListFanoutAux expandRefMut loanOf tps θ metaList rest
    else
      substGRegionAbsFanout? expandRefMut loanOf tps θ metaList A₁ ++
      substGAbsListFanoutAux expandRefMut loanOf tps θ metaList (A₂ :: rest)

/-- Lower a list of `GRegionAbs` with self-derived `mkFanoutMeta`. -/
def substGAbsListFanout (expandRefMut : Bool) (loanOf : LLBCSharp.SymId → LLBC.Loan)
    (tps : List TyParamDecl) (θ : TySubst) (As : List GRegionAbs) :
    List LLBCSharp.RegionAbs :=
  substGAbsListFanoutAux expandRefMut loanOf tps θ (mkFanoutMeta tps θ As) As

/-- Lower a `GState` to a concrete `LLBCSharp.State` with multi-region abstraction fan-out
    and configurable `.refMut` expansion. -/
def substGStateFanoutWith (expandRefMut : Bool) (loanOf : LLBCSharp.SymId → LLBC.Loan)
    (tps : List TyParamDecl) (θ : TySubst) (Ω : GState) : LLBCSharp.State :=
  let env' : LLBCSharp.Env :=
    Ω.env.foldr (fun (id, v) m =>
        Iris.Std.PartialMap.insert (M := LLBCSharp.StateF) m id
          (substGValWith expandRefMut loanOf θ v))
      (Iris.Std.PartialMap.empty (M := LLBCSharp.StateF))
  { env := env'
    abs := substGAbsListFanout expandRefMut loanOf tps θ Ω.abs }

/-- Lower a `GState` to a concrete `LLBCSharp.State` in DAG/nested mode with fan-out. -/
def substGStateFanout (tps : List TyParamDecl) (θ : TySubst) (Ω : GState) : LLBCSharp.State :=
  substGStateFanoutWith false (fun _ => 0) tps θ Ω

/-- Lower a `GHole` to a concrete `LLBCSharp.Hole` using the `idx = 0` fan-out copy (`fanoutAbsId aid 0`)
    for abstraction holes `.inAbs aid idx h`. -/
def substGHoleFanout : GHole → LLBCSharp.Hole
  | .inVar x h => substGValHole (.id x) h
  | .inAbs aid idx h => substGValHole (.abs (fanoutAbsId aid 0) idx) h
  | _ => .id (.unnamed 0)

/-! ## Section 4: `FreshAbsId`, `UniqueAbsAt`, `absIds_nodup`, & State Inspection Lemmas -/

theorem interleavePairs_perm {α : Type} :
    ∀ (xs ys : List α), (interleavePairs xs ys).Perm (xs ++ ys)
  | [], ys => by simp [interleavePairs]
  | x :: xs, [] => by simp [interleavePairs]
  | x :: xs, y :: ys => by
    dsimp only [interleavePairs, List.cons_append]
    have hrest := interleavePairs_perm xs ys
    exact List.Perm.cons x ((hrest.cons y).trans List.perm_middle.symm)

theorem substGAbsListFanoutAux_perm_flatMap (expandRefMut : Bool)
    (loanOf : LLBCSharp.SymId → LLBC.Loan) (tps : List TyParamDecl) (θ : TySubst)
    (metaList : List FanoutMeta) (As : List GRegionAbs) :
    (substGAbsListFanoutAux expandRefMut loanOf tps θ metaList As).Perm
      (As.flatMap (substGRegionAbsFanout? expandRefMut loanOf tps θ metaList)) := by
  match As with
  | [] => simp [substGAbsListFanoutAux]
  | [A] => simp [substGAbsListFanoutAux]
  | A₁ :: A₂ :: rest =>
    dsimp only [substGAbsListFanoutAux]
    split
    · have hp1 := interleavePairs_perm
        (substGRegionAbsFanout? expandRefMut loanOf tps θ metaList A₁)
        (substGRegionAbsFanout? expandRefMut loanOf tps θ metaList A₂)
      have hp2 := substGAbsListFanoutAux_perm_flatMap expandRefMut loanOf tps θ metaList rest
      simpa [List.flatMap_cons, List.append_assoc] using hp1.append hp2
    · have hp2 := substGAbsListFanoutAux_perm_flatMap expandRefMut loanOf tps θ metaList (A₂ :: rest)
      simpa [List.flatMap_cons] using List.Perm.append_left _ hp2
termination_by As.length

theorem mem_substGAbsListFanoutAux_iff (expandRefMut : Bool)
    (loanOf : LLBCSharp.SymId → LLBC.Loan) (tps : List TyParamDecl) (θ : TySubst)
    (metaList : List FanoutMeta) {As : List GRegionAbs} {Bc : LLBCSharp.RegionAbs} :
    Bc ∈ substGAbsListFanoutAux expandRefMut loanOf tps θ metaList As ↔
      ∃ A ∈ As, Bc ∈ substGRegionAbsFanout? expandRefMut loanOf tps θ metaList A := by
  rw [(substGAbsListFanoutAux_perm_flatMap expandRefMut loanOf tps θ metaList As).mem_iff,
    List.mem_flatMap]

theorem mem_substGAbsListFanout_iff (expandRefMut : Bool)
    (loanOf : LLBCSharp.SymId → LLBC.Loan) (tps : List TyParamDecl) (θ : TySubst)
    {As : List GRegionAbs} {Bc : LLBCSharp.RegionAbs} :
    Bc ∈ substGAbsListFanout expandRefMut loanOf tps θ As ↔
      ∃ A ∈ As, Bc ∈ substGRegionAbsFanout? expandRefMut loanOf tps θ (mkFanoutMeta tps θ As) A :=
  mem_substGAbsListFanoutAux_iff expandRefMut loanOf tps θ (mkFanoutMeta tps θ As)

theorem substGRegionAbsFanout?_length (expandRefMut : Bool)
    (loanOf : LLBCSharp.SymId → LLBC.Loan) (tps : List TyParamDecl) (θ : TySubst)
    (metaList : List FanoutMeta) (A : GRegionAbs) :
    (substGRegionAbsFanout? expandRefMut loanOf tps θ metaList A).length =
      A.fanoutCount tps θ := by
  dsimp only [substGRegionAbsFanout?, GRegionAbs.fanoutCount]
  split
  · rfl
  · split
    · simp [List.length_map, List.length_zipIdx]
    · rfl

theorem substGRegionAbsFanout?_map_absId (expandRefMut : Bool)
    (loanOf : LLBCSharp.SymId → LLBC.Loan) (tps : List TyParamDecl) (θ : TySubst)
    (metaList : List FanoutMeta) (A : GRegionAbs) :
    (substGRegionAbsFanout? expandRefMut loanOf tps θ metaList A).map (·.absId) =
      A.fanoutIds tps θ := by
  dsimp only [substGRegionAbsFanout?, GRegionAbs.fanoutIds, GRegionAbs.fanoutCount]
  split
  · rfl
  · split
    · have hzip : ∀ (rs : List LLBC.RegionVar) (k : Nat),
          (rs.zipIdx k).map (fun p => fanoutAbsId A.absId p.2) =
            (List.range rs.length).map (fun i => fanoutAbsId A.absId (k + i)) := by
        intro rs
        induction rs with
        | nil => intro k; rfl
        | cons r rs ih =>
          intro k
          simp only [List.zipIdx_cons, List.map_cons, List.length_cons, List.range_succ_eq_map,
            List.map_map, Function.comp_def, Nat.add_zero]
          refine congrArg (fanoutAbsId A.absId k :: ·) ?_
          simpa [Nat.add_assoc, Nat.add_comm 1] using ih (k + 1)
      simp only [List.map_map, Function.comp_def, substGRegionAbsOne]
      simpa using hzip (A.fanoutRegions tps θ) 0
    · simp [substGRegionAbsOne, List.range_one]

theorem mem_fanoutIds_iff {tps : List TyParamDecl} {θ : TySubst} {A : GRegionAbs}
    {cid : LLBCSharp.AbsId} :
    cid ∈ A.fanoutIds tps θ ↔ ∃ idx < A.fanoutCount tps θ, cid = fanoutAbsId A.absId idx := by
  simp only [GRegionAbs.fanoutIds, List.mem_map, List.mem_range]
  exact ⟨fun ⟨i, hi, h⟩ => ⟨i, hi, h.symm⟩, fun ⟨i, hi, h⟩ => ⟨i, hi, h.symm⟩⟩

theorem mem_substGRegionAbsFanout?_absId (expandRefMut : Bool)
    (loanOf : LLBCSharp.SymId → LLBC.Loan) (tps : List TyParamDecl) (θ : TySubst)
    (metaList : List FanoutMeta) {A : GRegionAbs} {Bc : LLBCSharp.RegionAbs}
    (hmem : Bc ∈ substGRegionAbsFanout? expandRefMut loanOf tps θ metaList A) :
    ∃ idx < A.fanoutCount tps θ, Bc.absId = fanoutAbsId A.absId idx := by
  have hm : Bc.absId ∈ (substGRegionAbsFanout? expandRefMut loanOf tps θ metaList A).map (·.absId) :=
    List.mem_map.mpr ⟨Bc, hmem, rfl⟩
  rw [substGRegionAbsFanout?_map_absId] at hm
  exact mem_fanoutIds_iff.mp hm

private theorem nodup_map_of_inj {α β : Type} {f : α → β}
    (hinj : ∀ a b, f a = f b → a = b) :
    ∀ {xs : List α}, xs.Nodup → (xs.map f).Nodup
  | [], _ => List.nodup_nil
  | x :: xs, hnd => by
    simp only [List.map_cons, List.nodup_cons] at hnd ⊢
    refine ⟨?_, nodup_map_of_inj hinj hnd.2⟩
    intro hm
    rw [List.mem_map] at hm
    rcases hm with ⟨y, hy, heq⟩
    exact hnd.1 (hinj y x heq ▸ hy)

theorem fanoutIds_nodup (tps : List TyParamDecl) (θ : TySubst) (A : GRegionAbs) :
    (A.fanoutIds tps θ).Nodup := by
  dsimp only [GRegionAbs.fanoutIds]
  exact nodup_map_of_inj (fun _ _ h => (fanoutAbsId_inj h).2) List.nodup_range

theorem substGAbsListFanout_absIds_nodup (expandRefMut : Bool)
    (loanOf : LLBCSharp.SymId → LLBC.Loan) (tps : List TyParamDecl) (θ : TySubst)
    {As : List GRegionAbs} (hnd : (As.map GRegionAbs.absId).Nodup) :
    ((substGAbsListFanout expandRefMut loanOf tps θ As).map LLBCSharp.RegionAbs.absId).Nodup := by
  dsimp only [substGAbsListFanout]
  rw [(substGAbsListFanoutAux_perm_flatMap expandRefMut loanOf tps θ (mkFanoutMeta tps θ As) As |>.map _).nodup_iff]
  rw [List.map_flatMap]
  generalize mkFanoutMeta tps θ As = metaList
  induction As with
  | nil => exact List.nodup_nil
  | cons A Bs ih =>
    simp only [List.map_cons, List.nodup_cons] at hnd
    simp only [List.flatMap_cons, List.nodup_append]
    have hndA : ((substGRegionAbsFanout? expandRefMut loanOf tps θ metaList A).map (·.absId)).Nodup := by
      rw [substGRegionAbsFanout?_map_absId]; exact fanoutIds_nodup tps θ A
    refine ⟨hndA, ih hnd.2, ?_⟩
    intro cid hA cid' hBs heq
    rw [substGRegionAbsFanout?_map_absId, mem_fanoutIds_iff] at hA
    rw [List.mem_flatMap] at hBs
    rcases hA with ⟨i, _, rfl⟩
    rcases hBs with ⟨B, hBmem, hB⟩
    rw [substGRegionAbsFanout?_map_absId, mem_fanoutIds_iff] at hB
    rcases hB with ⟨j, _, rfl⟩
    have hne : A.absId ≠ B.absId := fun he => hnd.1 (he ▸ List.mem_map.mpr ⟨B, hBmem, rfl⟩)
    exact absurd heq (fanoutAbsId_ne_of_fst_ne hne)

theorem substGStateFanoutWith_freshAbsId (expandRefMut : Bool)
    (loanOf : LLBCSharp.SymId → LLBC.Loan) (tps : List TyParamDecl) (θ : TySubst)
    {Ω : GState} {aid : LLBCSharp.AbsId} (hfresh : Ω.FreshAbsId aid) (idx : Nat) :
    (substGStateFanoutWith expandRefMut loanOf tps θ Ω).FreshAbsId (fanoutAbsId aid idx) := by
  intro ⟨Bc, hBc, hEq⟩
  simp only [substGStateFanoutWith, mem_substGAbsListFanout_iff] at hBc
  rcases hBc with ⟨A, hAmem, hsub⟩
  obtain ⟨j, _, hBid⟩ := mem_substGRegionAbsFanout?_absId expandRefMut loanOf tps θ _ hsub
  have heq : fanoutAbsId aid idx = fanoutAbsId A.absId j := hEq.symm.trans hBid
  have haid : aid = A.absId := (fanoutAbsId_inj heq).1
  have hhas : Ω.hasAbsId aid = true :=
    List.any_eq_true.mpr ⟨A, hAmem, beq_iff_eq.mpr haid.symm⟩
  rw [hfresh] at hhas
  cases hhas

theorem substGStateFanoutWith_uniqueAbsAt (expandRefMut : Bool)
    (loanOf : LLBCSharp.SymId → LLBC.Loan) (tps : List TyParamDecl) (θ : TySubst)
    {Ω : GState} {aid : LLBCSharp.AbsId} (huniq : Ω.UniqueAbsAt aid) (idx : Nat) :
    (substGStateFanoutWith expandRefMut loanOf tps θ Ω).UniqueAbsAt (fanoutAbsId aid idx) := by
  dsimp only [LLBCSharp.State.UniqueAbsAt, substGStateFanoutWith, substGAbsListFanout]
  dsimp only [GState.UniqueAbsAt] at huniq
  rw [List.countP_eq_length_filter]
  have hperm := substGAbsListFanoutAux_perm_flatMap expandRefMut loanOf tps θ
    (mkFanoutMeta tps θ Ω.abs) Ω.abs
  rw [(hperm.filter _).length_eq]
  have hle : ∀ xs : List GRegionAbs,
      ((xs.flatMap (substGRegionAbsFanout? expandRefMut loanOf tps θ (mkFanoutMeta tps θ Ω.abs))).filter
        (fun A => A.absId == fanoutAbsId aid idx)).length ≤
        (xs.filter (fun B => B.absId == aid)).length := by
    intro xs
    induction xs with
    | nil => simp
    | cons B Bs ih =>
      simp only [List.flatMap_cons, List.filter_append, List.length_append, List.filter_cons]
      have hsub_le :
          ((substGRegionAbsFanout? expandRefMut loanOf tps θ (mkFanoutMeta tps θ Ω.abs) B).filter
            (fun A => A.absId == fanoutAbsId aid idx)).length ≤
            if (B.absId == aid) = true then 1 else 0 := by
        by_cases hBeq : B.absId = aid
        · subst hBeq
          simp only [beq_self_eq_true, ↓reduceIte]
          have hnd : ((substGRegionAbsFanout? expandRefMut loanOf tps θ (mkFanoutMeta tps θ Ω.abs) B).map (·.absId)).Nodup := by
            rw [substGRegionAbsFanout?_map_absId]; exact fanoutIds_nodup tps θ B
          have hlen_le : ∀ (ys : List LLBCSharp.RegionAbs), (ys.map (·.absId)).Nodup →
              (ys.filter (fun A => A.absId == fanoutAbsId B.absId idx)).length ≤ 1 := by
            intro ys hys
            induction ys with
            | nil => simp
            | cons X Xs ihX =>
              simp only [List.map_cons, List.nodup_cons] at hys
              simp only [List.filter_cons]
              by_cases hx : X.absId = fanoutAbsId B.absId idx
              · have hnone : (Xs.filter (fun A => A.absId == fanoutAbsId B.absId idx)) = [] := by
                  rw [List.filter_eq_nil_iff]
                  intro Y hY
                  simp only [beq_iff_eq]
                  intro hYeq
                  exact hys.1 (hx ▸ hYeq ▸ List.mem_map.mpr ⟨Y, hY, rfl⟩)
                simp [hx, hnone]
              · have hx' : (X.absId == fanoutAbsId B.absId idx) = false := beq_false_of_ne hx
                simp only [hx', Bool.false_eq_true, ↓reduceIte]
                exact ihX hys.2
          exact hlen_le _ hnd
        · have hBf : (B.absId == aid) = false := beq_false_of_ne hBeq
          simp only [hBf, Bool.false_eq_true, ↓reduceIte, Nat.le_zero]
          rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]
          intro X hX
          simp only [beq_iff_eq]
          obtain ⟨j, _, hXid⟩ := mem_substGRegionAbsFanout?_absId expandRefMut loanOf tps θ _ hX
          rw [hXid]
          exact fanoutAbsId_ne_of_fst_ne hBeq
      cases hBeq : (B.absId == aid)
      · simp only [hBeq, Bool.false_eq_true, ↓reduceIte] at hsub_le ⊢; omega
      · simp only [hBeq, ↓reduceIte, List.length_cons] at hsub_le ⊢; omega
  exact Nat.le_trans (hle Ω.abs) huniq

private theorem get?_lowerGEnv_fanout (expandRefMut : Bool) (loanOf : LLBCSharp.SymId → LLBC.Loan)
    (θ : TySubst) (env : List (LLBCSharp.Ident × GVal)) (q : LLBCSharp.Ident) :
    Iris.Std.PartialMap.get? (M := LLBCSharp.StateF)
        (env.foldr (fun (k, v) m =>
            Iris.Std.PartialMap.insert (M := LLBCSharp.StateF) m k
              (substGValWith expandRefMut loanOf θ v))
          (Iris.Std.PartialMap.empty (M := LLBCSharp.StateF))) q =
      (env.lookup q).map (substGValWith expandRefMut loanOf θ) := by
  induction env with
  | nil => simp [List.lookup]
  | cons p rest ih =>
    rcases p with ⟨k, v⟩
    simp only [List.foldr_cons, List.lookup]
    rw [Iris.Std.LawfulPartialMap.get?_insert (M := LLBCSharp.StateF)]
    by_cases hqk : k = q
    · subst hqk
      simp
    · have hqk' : (q == k) = false := beq_false_of_ne (Ne.symm hqk)
      simp only [hqk, hqk']
      exact ih

theorem substGStateFanoutWith_lookupIdent? (expandRefMut : Bool)
    (loanOf : LLBCSharp.SymId → LLBC.Loan) (tps : List TyParamDecl) (θ : TySubst)
    (Ω : GState) (id : LLBCSharp.Ident) :
    (substGStateFanoutWith expandRefMut loanOf tps θ Ω) id =
      (Ω.lookupIdent? id).map (substGValWith expandRefMut loanOf θ) :=
  get?_lowerGEnv_fanout expandRefMut loanOf θ Ω.env id

theorem substGStateFanoutWith_lookupVar? (expandRefMut : Bool)
    (loanOf : LLBCSharp.SymId → LLBC.Loan) (tps : List TyParamDecl) (θ : TySubst)
    (Ω : GState) (x : LLBC.Var) :
    (substGStateFanoutWith expandRefMut loanOf tps θ Ω) (.var x) =
      (Ω.lookupVar? x).map (substGValWith expandRefMut loanOf θ) :=
  substGStateFanoutWith_lookupIdent? expandRefMut loanOf tps θ Ω (.var x)

theorem substGStateFanoutWith_inDom (expandRefMut : Bool)
    (loanOf : LLBCSharp.SymId → LLBC.Loan) (tps : List TyParamDecl) (θ : TySubst)
    {Ω : GState} {x : LLBC.Var} (hdom : Ω.inDom x) :
    (substGStateFanoutWith expandRefMut loanOf tps θ Ω).inDom x := by
  simp only [GState.inDom, GState.lookupVar?, Option.isSome_iff_exists] at hdom
  obtain ⟨v, hv⟩ := hdom
  simp only [LLBCSharp.State.inDom, Option.isSome_iff_exists]
  exact ⟨substGValWith expandRefMut loanOf θ v, by simp [substGStateFanoutWith_lookupIdent?, hv]⟩

theorem substGStateFanoutWith_setIdent (expandRefMut : Bool)
    (loanOf : LLBCSharp.SymId → LLBC.Loan) (tps : List TyParamDecl) (θ : TySubst)
    (Ω : GState) (id : LLBCSharp.Ident) (w : GVal) :
    substGStateFanoutWith expandRefMut loanOf tps θ (Ω.setIdent id w) =
      (substGStateFanoutWith expandRefMut loanOf tps θ Ω).set id
        (substGValWith expandRefMut loanOf θ w) := by
  apply LLBCSharp.State.ext
  · intro q
    rw [substGStateFanoutWith_lookupIdent?]
    dsimp only [GState.setIdent, GState.lookupIdent?]
    rw [assocSet_lookup]
    by_cases hq : q = id
    · subst hq; simp
    · have hqb : (q == id) = false := beq_false_of_ne hq
      simp only [hqb, Bool.false_eq_true, ↓reduceIte]
      rw [LLBCSharp.State.set_ne _ _ hq, substGStateFanoutWith_lookupIdent?]
      rfl
  · rfl

theorem substGStateFanoutWith_updateVar (expandRefMut : Bool)
    (loanOf : LLBCSharp.SymId → LLBC.Loan) (tps : List TyParamDecl) (θ : TySubst)
    (Ω : GState) (x : LLBC.Var) (w : GVal) :
    substGStateFanoutWith expandRefMut loanOf tps θ (Ω.updateVar x w) =
      (substGStateFanoutWith expandRefMut loanOf tps θ Ω).set (.var x)
        (substGValWith expandRefMut loanOf θ w) :=
  substGStateFanoutWith_setIdent expandRefMut loanOf tps θ Ω (.var x) w

theorem substGStateFanoutWith_eraseIdent (expandRefMut : Bool)
    (loanOf : LLBCSharp.SymId → LLBC.Loan) (tps : List TyParamDecl) (θ : TySubst)
    (Ω : GState) (id : LLBCSharp.Ident) :
    substGStateFanoutWith expandRefMut loanOf tps θ (Ω.eraseIdent id) =
      (substGStateFanoutWith expandRefMut loanOf tps θ Ω).erase id := by
  apply LLBCSharp.State.ext
  · intro q
    rw [substGStateFanoutWith_lookupIdent?]
    dsimp only [GState.eraseIdent, GState.lookupIdent?]
    rw [assocErase_lookup]
    change _ = Iris.Std.PartialMap.get? (M := LLBCSharp.StateF)
      (Iris.Std.PartialMap.delete (M := LLBCSharp.StateF)
        (substGStateFanoutWith expandRefMut loanOf tps θ Ω).env id) q
    rw [Iris.Std.LawfulPartialMap.get?_delete (M := LLBCSharp.StateF)]
    by_cases hq : q = id
    · subst hq; simp
    · have hqb : (q == id) = false := beq_false_of_ne hq
      simp only [hqb, Bool.false_eq_true, ↓reduceIte, Ne.symm hq]
      change _ = (substGStateFanoutWith expandRefMut loanOf tps θ Ω) q
      rw [substGStateFanoutWith_lookupIdent?]
      rfl
  · rfl

private theorem mem_of_lookup_eq_some_fanout {α β : Type} [BEq α] [LawfulBEq α]
    {xs : List (α × β)} {k : α} {v : β} (h : xs.lookup k = some v) : (k, v) ∈ xs := by
  induction xs with
  | nil => cases h
  | cons hd tl ih =>
    rcases hd with ⟨k', v'⟩
    simp only [List.lookup] at h
    by_cases heq : k == k'
    · simp only [heq, Option.some.injEq] at h
      have hk := beq_iff_eq.mp heq
      subst hk h
      exact List.mem_cons_self
    · simp only [heq] at h
      exact List.mem_cons_of_mem _ (ih h)

theorem mem_substGRegionAbsFanout?_unpack (expandRefMut : Bool)
    (loanOf : LLBCSharp.SymId → LLBC.Loan) (tps : List TyParamDecl) (θ : TySubst)
    (metaList : List FanoutMeta) {A : GRegionAbs} {Bc : LLBCSharp.RegionAbs}
    (hsub : Bc ∈ substGRegionAbsFanout? expandRefMut loanOf tps θ metaList A) :
    ∃ idx cOpt regs,
      Bc = substGRegionAbsOne expandRefMut loanOf tps θ metaList A idx regs cOpt := by
  dsimp only [substGRegionAbsFanout?] at hsub
  split at hsub
  · cases hsub
  · split at hsub
    · simp only [List.mem_map] at hsub
      rcases hsub with ⟨⟨c, idx⟩, _, rfl⟩
      exact ⟨idx, some c, [c], rfl⟩
    · simp only [List.mem_singleton] at hsub
      exact ⟨0, none, A.fanoutRegions tps θ, hsub⟩

private theorem fanoutMappedProjs_mem_unpack (expandRefMut : Bool)
    (tps : List TyParamDecl) (θ : TySubst) (cOpt : Option LLBC.RegionVar)
    (projs : List GAbsProj) {pc : LLBCSharp.AbsProj}
    (hp : pc ∈ fanoutMappedProjs expandRefMut tps θ cOpt projs) :
    ∃ pg ∈ projs,
      (match cOpt with
        | some c => substGAbsProjAt? tps θ c pg
        | none => substGAbsProjDedup? tps θ pg) = some pc := by
  revert hp
  cases cOpt with
  | some c =>
    intro hp
    dsimp only [fanoutMappedProjs] at hp
    split at hp
    · rw [List.mem_filterMap] at hp
      obtain ⟨pg, hpg, hpm⟩ := hp
      refine ⟨pg, hpg, ?_⟩
      cases pg with
      | projLoans σ τ R | projBorrows σ τ R =>
        dsimp only at hpm
        cases hτ : substGTySym θ τ with
        | refMut ρ τ_in =>
          rw [hτ] at hpm
          dsimp only at hpm
          by_cases hhit : ((List.flatMap (mapRegion tps θ) R).contains c && !τ_in.hasBorrows) = true
          · simp only [hhit, ↓reduceIte] at hpm; cases hpm
          · simp only [hhit, Bool.false_eq_true, ↓reduceIte] at hpm; exact hpm
        | _ => rw [hτ] at hpm; exact hpm
      | pendingProjLoans _ _ _ | pendingProjBorrows _ _ _ => exact hpm
    · rw [List.mem_filterMap] at hp; exact hp
  | none =>
    intro hp
    dsimp only [fanoutMappedProjs] at hp
    split at hp
    · rw [List.mem_filterMap] at hp
      obtain ⟨pg, hpg, hpm⟩ := hp
      refine ⟨pg, hpg, ?_⟩
      cases pg with
      | projLoans σ τ R | projBorrows σ τ R =>
        dsimp only at hpm
        cases hτ : substGTySym θ τ with
        | refMut ρ τ_in =>
          rw [hτ] at hpm
          dsimp only at hpm
          by_cases hhit : (!(List.flatMap (mapRegion tps θ) R).isEmpty && !τ_in.hasBorrows) = true
          · simp only [hhit, ↓reduceIte] at hpm; cases hpm
          · simp only [hhit, Bool.false_eq_true, ↓reduceIte] at hpm; exact hpm
        | _ => rw [hτ] at hpm; exact hpm
      | pendingProjLoans _ _ _ | pendingProjBorrows _ _ _ => exact hpm
    · rw [List.mem_filterMap] at hp; exact hp

private theorem containsSym_substGAbsProjAt?_of_some {tps : List TyParamDecl} {θ : TySubst}
    {c : LLBC.RegionVar} {pg : GAbsProj} {pc : LLBCSharp.AbsProj} {σ : LLBCSharp.SymId}
    (h : substGAbsProjAt? tps θ c pg = some pc)
    (hsym : pc.containsSym σ = true) :
    pg.containsSym σ = true := by
  cases pg <;> dsimp only [substGAbsProjAt?] at h <;> split at h
  · cases h; simpa [LLBCSharp.AbsProj.containsSym, GAbsProj.containsSym] using hsym
  · cases h
  · cases h; simpa [LLBCSharp.AbsProj.containsSym, GAbsProj.containsSym] using hsym
  · cases h
  · cases h; simp [LLBCSharp.AbsProj.containsSym] at hsym
  · cases h
  · cases h; simp [LLBCSharp.AbsProj.containsSym] at hsym
  · cases h

private theorem containsSym_substGAbsProjDedup?_of_some {tps : List TyParamDecl} {θ : TySubst}
    {pg : GAbsProj} {pc : LLBCSharp.AbsProj} {σ : LLBCSharp.SymId}
    (h : substGAbsProjDedup? tps θ pg = some pc)
    (hsym : pc.containsSym σ = true) :
    pg.containsSym σ = true := by
  cases pg <;> dsimp only [substGAbsProjDedup?] at h <;> split at h
  · cases h
  · cases h; simpa [LLBCSharp.AbsProj.containsSym, GAbsProj.containsSym] using hsym
  · cases h
  · cases h; simpa [LLBCSharp.AbsProj.containsSym, GAbsProj.containsSym] using hsym
  · cases h
  · cases h; simp [LLBCSharp.AbsProj.containsSym] at hsym
  · cases h
  · cases h; simp [LLBCSharp.AbsProj.containsSym] at hsym

private theorem fanoutExtraVals_mem_unpack (expandRefMut : Bool)
    (loanOf : LLBCSharp.SymId → LLBC.Loan) (tps : List TyParamDecl) (θ : TySubst)
    (cOpt : Option LLBC.RegionVar) (projs : List GAbsProj) {v : LLBCSharp.Val}
    (hv : v ∈ fanoutExtraVals expandRefMut loanOf tps θ cOpt projs) :
    ∃ s τ_in, v = .borrowMut (loanOf s) (.ignored τ_in) ∨ v = .loanMut (loanOf s) τ_in := by
  revert hv
  cases cOpt with
  | some c =>
    intro hv
    dsimp only [fanoutExtraVals] at hv
    split at hv
    · rw [List.mem_filterMap] at hv
      obtain ⟨p, _, hp⟩ := hv
      cases p with
      | projBorrows s τ R =>
        dsimp only at hp
        cases hτ : substGTySym θ τ with
        | refMut ρ τ_in =>
          rw [hτ] at hp; dsimp only at hp
          by_cases hok : ((List.flatMap (mapRegion tps θ) R).contains c && !τ_in.hasBorrows &&
              LLBCSharp.Ty.containsRegion c (.refMut c τ_in)) = true
          · simp only [hok, ↓reduceIte, Option.some.injEq] at hp; exact ⟨s, τ_in, Or.inl hp.symm⟩
          · simp only [hok, Bool.false_eq_true, ↓reduceIte] at hp; cases hp
        | _ => rw [hτ] at hp; cases hp
      | projLoans s τ R =>
        dsimp only at hp
        cases hτ : substGTySym θ τ with
        | refMut ρ τ_in =>
          rw [hτ] at hp; dsimp only at hp
          by_cases hok : ((List.flatMap (mapRegion tps θ) R).contains c && !τ_in.hasBorrows &&
              LLBCSharp.Ty.containsRegion c (.refMut c τ_in)) = true
          · simp only [hok, ↓reduceIte, Option.some.injEq] at hp; exact ⟨s, τ_in, Or.inr hp.symm⟩
          · simp only [hok, Bool.false_eq_true, ↓reduceIte] at hp; cases hp
        | _ => rw [hτ] at hp; cases hp
      | pendingProjLoans _ _ _ | pendingProjBorrows _ _ _ => cases hp
    · cases hv
  | none =>
    intro hv
    dsimp only [fanoutExtraVals] at hv
    split at hv
    · rw [List.mem_filterMap] at hv
      obtain ⟨p, _, hp⟩ := hv
      cases p with
      | projBorrows s τ R =>
        dsimp only at hp
        cases hτ : substGTySym θ τ with
        | refMut ρ τ_in =>
          rw [hτ] at hp; dsimp only at hp
          by_cases hok : (!(List.flatMap (mapRegion tps θ) R).isEmpty && !τ_in.hasBorrows) = true
          · simp only [hok, ↓reduceIte, Option.some.injEq] at hp; exact ⟨s, τ_in, Or.inl hp.symm⟩
          · simp only [hok, Bool.false_eq_true, ↓reduceIte] at hp; cases hp
        | _ => rw [hτ] at hp; cases hp
      | projLoans s τ R =>
        dsimp only at hp
        cases hτ : substGTySym θ τ with
        | refMut ρ τ_in =>
          rw [hτ] at hp; dsimp only at hp
          by_cases hok : (!(List.flatMap (mapRegion tps θ) R).isEmpty && !τ_in.hasBorrows) = true
          · simp only [hok, ↓reduceIte, Option.some.injEq] at hp; exact ⟨s, τ_in, Or.inr hp.symm⟩
          · simp only [hok, Bool.false_eq_true, ↓reduceIte] at hp; cases hp
        | _ => rw [hτ] at hp; cases hp
      | pendingProjLoans _ _ _ | pendingProjBorrows _ _ _ => cases hp
    · cases hv

private theorem fanoutExtraVals_containsSym_false (expandRefMut : Bool)
    (loanOf : LLBCSharp.SymId → LLBC.Loan) (tps : List TyParamDecl) (θ : TySubst)
    (cOpt : Option LLBC.RegionVar) (projs : List GAbsProj) {v : LLBCSharp.Val}
    (σ : LLBCSharp.SymId) (hv : v ∈ fanoutExtraVals expandRefMut loanOf tps θ cOpt projs) :
    v.containsSym σ = false := by
  obtain ⟨_, _, rfl | rfl⟩ := fanoutExtraVals_mem_unpack expandRefMut loanOf tps θ cOpt projs hv <;> rfl

private theorem fanoutMappedProjs_containsSym (expandRefMut : Bool)
    (tps : List TyParamDecl) (θ : TySubst) (cOpt : Option LLBC.RegionVar)
    (projs : List GAbsProj) {pc : LLBCSharp.AbsProj} {σ : LLBCSharp.SymId}
    (hp : pc ∈ fanoutMappedProjs expandRefMut tps θ cOpt projs)
    (hsym : pc.containsSym σ = true) :
    ∃ pg ∈ projs, pg.containsSym σ = true := by
  obtain ⟨pg, hpg, hpm⟩ := fanoutMappedProjs_mem_unpack expandRefMut tps θ cOpt projs hp
  refine ⟨pg, hpg, ?_⟩
  cases cOpt with
  | some c => exact containsSym_substGAbsProjAt?_of_some hpm hsym
  | none => exact containsSym_substGAbsProjDedup?_of_some hpm hsym

theorem substGStateFanoutWith_freshSym (expandRefMut : Bool)
    (loanOf : LLBCSharp.SymId → LLBC.Loan) (tps : List TyParamDecl) (θ : TySubst)
    {Ω : GState} {σ : LLBCSharp.SymId} (hfresh : Ω.FreshSym σ) :
    (substGStateFanoutWith expandRefMut loanOf tps θ Ω).FreshSym σ := by
  intro hc
  have h1 : Ω.containsSym σ = true := by
    simp only [GState.containsSym, Bool.or_eq_true, List.any_eq_true]
    rcases hc with ⟨id, v, hid, hv⟩ | ⟨Bc, hBc, hsym⟩
    · rw [substGStateFanoutWith_lookupIdent?] at hid
      cases hl : Ω.lookupIdent? id with
      | none => rw [hl] at hid; cases hid
      | some vg =>
        rw [hl] at hid
        simp only [Option.map_some, Option.some.injEq] at hid
        subst hid
        rw [substGValWith_containsSym] at hv
        exact Or.inl ⟨(id, vg), mem_of_lookup_eq_some_fanout hl, hv⟩
    · simp only [substGStateFanoutWith, mem_substGAbsListFanout_iff] at hBc
      rcases hBc with ⟨A, hA, hsub⟩
      obtain ⟨idx, cOpt, regs, rfl⟩ :=
        mem_substGRegionAbsFanout?_unpack expandRefMut loanOf tps θ _ hsub
      simp only [LLBCSharp.RegionAbs.containsSym, LLBCSharp.RegionAbs.containsValsSym,
        LLBCSharp.RegionAbs.containsProjsSym, Bool.or_eq_true, List.any_eq_true] at hsym
      refine Or.inr ⟨A, hA, ?_⟩
      simp only [GRegionAbs.containsSym, Bool.or_eq_true, List.any_eq_true]
      rcases hsym with ⟨v, hv_mem, hv_sym⟩ | ⟨pc, hpc_mem, hpc_sym⟩
      · dsimp only [substGRegionAbsOne] at hv_mem
        rw [List.mem_append] at hv_mem
        rcases hv_mem with hv_map | hv_extra
        · split at hv_map
          · rw [List.mem_map] at hv_map
            obtain ⟨vg, hvg, rfl⟩ := hv_map
            rw [substGValWith_containsSym] at hv_sym
            exact Or.inl ⟨vg, hvg, hv_sym⟩
          · cases hv_map
        · have hno := fanoutExtraVals_containsSym_false expandRefMut loanOf tps θ cOpt A.projs σ hv_extra
          rw [hno] at hv_sym; cases hv_sym
      · dsimp only [substGRegionAbsOne] at hpc_mem
        obtain ⟨pg, hpg, hpg_sym⟩ := fanoutMappedProjs_containsSym expandRefMut tps θ cOpt A.projs hpc_mem hpc_sym
        exact Or.inr ⟨pg, hpg, hpg_sym⟩
  rw [hfresh] at h1
  cases h1

private theorem containsLoan_substGAbsProjAt?_of_some {tps : List TyParamDecl} {θ : TySubst}
    {c : LLBC.RegionVar} {pg : GAbsProj} {pc : LLBCSharp.AbsProj} {ℓ : LLBC.Loan}
    (h : substGAbsProjAt? tps θ c pg = some pc)
    (hln : pc.containsLoan ℓ = true) :
    pg.containsLoan ℓ = true := by
  cases pg <;> dsimp only [substGAbsProjAt?] at h <;> split at h
  · cases h; simp [LLBCSharp.AbsProj.containsLoan] at hln
  · cases h
  · cases h; simp [LLBCSharp.AbsProj.containsLoan] at hln
  · cases h
  · cases h; simpa [LLBCSharp.AbsProj.containsLoan, GAbsProj.containsLoan] using hln
  · cases h
  · cases h; simpa [LLBCSharp.AbsProj.containsLoan, GAbsProj.containsLoan] using hln
  · cases h

private theorem containsLoan_substGAbsProjDedup?_of_some {tps : List TyParamDecl} {θ : TySubst}
    {pg : GAbsProj} {pc : LLBCSharp.AbsProj} {ℓ : LLBC.Loan}
    (h : substGAbsProjDedup? tps θ pg = some pc)
    (hln : pc.containsLoan ℓ = true) :
    pg.containsLoan ℓ = true := by
  cases pg <;> dsimp only [substGAbsProjDedup?] at h <;> split at h
  · cases h
  · cases h; simp [LLBCSharp.AbsProj.containsLoan] at hln
  · cases h
  · cases h; simp [LLBCSharp.AbsProj.containsLoan] at hln
  · cases h
  · cases h; simpa [LLBCSharp.AbsProj.containsLoan, GAbsProj.containsLoan] using hln
  · cases h
  · cases h; simpa [LLBCSharp.AbsProj.containsLoan, GAbsProj.containsLoan] using hln

theorem substGStateFanoutWith_freshLoan (expandRefMut : Bool)
    (loanOf : LLBCSharp.SymId → LLBC.Loan) (tps : List TyParamDecl) (θ : TySubst)
    {Ω : GState} {ℓ : LLBC.Loan}
    (hne : expandRefMut = true → ∀ σ, loanOf σ ≠ ℓ)
    (hfresh : Ω.FreshLoan ℓ) :
    (substGStateFanoutWith expandRefMut loanOf tps θ Ω).FreshLoan ℓ := by
  intro hc
  have h1 : Ω.containsLoan ℓ = true := by
    simp only [GState.containsLoan, Bool.or_eq_true, List.any_eq_true]
    rcases hc with ⟨id, v, hid, hv⟩ | ⟨Bc, hBc, hln⟩
    · rw [substGStateFanoutWith_lookupIdent?] at hid
      cases hl : Ω.lookupIdent? id with
      | none => rw [hl] at hid; cases hid
      | some vg =>
        rw [hl] at hid
        simp only [Option.map_some, Option.some.injEq] at hid
        subst hid
        rw [substGValWith_containsLoan_of_ne expandRefMut loanOf θ ℓ hne] at hv
        exact Or.inl ⟨(id, vg), mem_of_lookup_eq_some_fanout hl, hv⟩
    · simp only [substGStateFanoutWith, mem_substGAbsListFanout_iff] at hBc
      rcases hBc with ⟨A, hA, hsub⟩
      obtain ⟨idx, cOpt, regs, rfl⟩ :=
        mem_substGRegionAbsFanout?_unpack expandRefMut loanOf tps θ _ hsub
      simp only [LLBCSharp.RegionAbs.containsLoan, LLBCSharp.RegionAbs.containsValsLoan,
        LLBCSharp.RegionAbs.containsProjsLoan, Bool.or_eq_true, List.any_eq_true] at hln
      refine Or.inr ⟨A, hA, ?_⟩
      simp only [GRegionAbs.containsLoan, Bool.or_eq_true, List.any_eq_true]
      rcases hln with ⟨v, hv_mem, hv_ln⟩ | ⟨pc, hpc_mem, hpc_ln⟩
      · dsimp only [substGRegionAbsOne] at hv_mem
        rw [List.mem_append] at hv_mem
        rcases hv_mem with hv_map | hv_extra
        · split at hv_map
          · rw [List.mem_map] at hv_map
            obtain ⟨vg, hvg, rfl⟩ := hv_map
            rw [substGValWith_containsLoan_of_ne expandRefMut loanOf θ ℓ hne] at hv_ln
            exact Or.inl ⟨vg, hvg, hv_ln⟩
          · cases hv_map
        · cases he : expandRefMut
          · rw [he] at hv_extra; simp [fanoutExtraVals] at hv_extra
          · obtain ⟨s, τ_in, rfl | rfl⟩ :=
              fanoutExtraVals_mem_unpack expandRefMut loanOf tps θ cOpt A.projs hv_extra
            · simp only [LLBCSharp.Val.containsLoan, Bool.or_false, beq_iff_eq] at hv_ln
              exact absurd hv_ln.symm (hne he s)
            · simp only [LLBCSharp.Val.containsLoan, beq_iff_eq] at hv_ln
              exact absurd hv_ln.symm (hne he s)
      · dsimp only [substGRegionAbsOne] at hpc_mem
        obtain ⟨pg, hpg, hpm⟩ := fanoutMappedProjs_mem_unpack expandRefMut tps θ cOpt A.projs hpc_mem
        refine Or.inr ⟨pg, hpg, ?_⟩
        cases cOpt with
        | some c => exact containsLoan_substGAbsProjAt?_of_some hpm hpc_ln
        | none => exact containsLoan_substGAbsProjDedup?_of_some hpm hpc_ln
  rw [hfresh] at h1
  cases h1

theorem substGStateFanoutWith_not_containsBorrowShrRes (expandRefMut : Bool)
    (loanOf : LLBCSharp.SymId → LLBC.Loan) (tps : List TyParamDecl) (θ : TySubst)
    {Ω : GState} {ℓ : LLBC.Loan} (hno : Ω.containsBorrowShrRes ℓ = false) :
    ¬ (substGStateFanoutWith expandRefMut loanOf tps θ Ω).containsBorrowShrRes ℓ := by
  intro hc
  have h1 : Ω.containsBorrowShrRes ℓ = true := by
    simp only [GState.containsBorrowShrRes, Bool.or_eq_true, List.any_eq_true]
    rcases hc with ⟨id, v, hid, hv⟩ | ⟨Bc, hBc, hres⟩
    · rw [substGStateFanoutWith_lookupIdent?] at hid
      cases hl : Ω.lookupIdent? id with
      | none => rw [hl] at hid; cases hid
      | some vg =>
        rw [hl] at hid
        simp only [Option.map_some, Option.some.injEq] at hid
        subst hid
        rw [substGValWith_containsBorrowShrRes] at hv
        exact Or.inl ⟨(id, vg), mem_of_lookup_eq_some_fanout hl, hv⟩
    · simp only [substGStateFanoutWith, mem_substGAbsListFanout_iff] at hBc
      rcases hBc with ⟨A, hA, hsub⟩
      obtain ⟨idx, cOpt, regs, rfl⟩ :=
        mem_substGRegionAbsFanout?_unpack expandRefMut loanOf tps θ _ hsub
      dsimp only [LLBCSharp.RegionAbs.containsBorrowShrRes, substGRegionAbsOne] at hres
      rw [List.any_eq_true] at hres
      rcases hres with ⟨v, hv_mem, hv_res⟩
      refine Or.inr ⟨A, hA, ?_⟩
      dsimp only [GRegionAbs.containsBorrowShrRes]
      rw [List.any_eq_true]
      rw [List.mem_append] at hv_mem
      rcases hv_mem with hv_map | hv_extra
      · split at hv_map
        · rw [List.mem_map] at hv_map
          obtain ⟨vg, hvg, rfl⟩ := hv_map
          rw [substGValWith_containsBorrowShrRes] at hv_res
          exact ⟨vg, hvg, hv_res⟩
        · cases hv_map
      · obtain ⟨_, _, rfl | rfl⟩ :=
          fanoutExtraVals_mem_unpack expandRefMut loanOf tps θ cOpt A.projs hv_extra <;> cases hv_res
  rw [hno] at h1
  cases h1

theorem substGStateFanout_containsLoanMut (tps : List TyParamDecl) (θ : TySubst)
    {Ω : GState} {ℓ : LLBC.Loan} :
    (substGStateFanout tps θ Ω).containsLoanMut ℓ → Ω.containsLoanMut ℓ = true := by
  intro hc
  dsimp only [LLBCSharp.State.containsLoanMut] at hc
  simp only [GState.containsLoanMut, Bool.or_eq_true, List.any_eq_true]
  rcases hc with ⟨id, v, hid, hv⟩ | ⟨Bc, hBc, hln⟩
  · change (substGStateFanout tps θ Ω) id = some v at hid
    dsimp only [substGStateFanout] at hid
    rw [substGStateFanoutWith_lookupIdent?] at hid
    cases hl : Ω.lookupIdent? id with
    | none => rw [hl] at hid; cases hid
    | some vg =>
      rw [hl] at hid
      simp only [Option.map_some, Option.some.injEq] at hid
      subst hid
      rw [substGValWith_containsLoanMut] at hv
      exact Or.inl ⟨(id, vg), mem_of_lookup_eq_some_fanout hl, hv⟩
  · simp only [substGStateFanout, substGStateFanoutWith, mem_substGAbsListFanout_iff] at hBc
    rcases hBc with ⟨A, hA, hsub⟩
    obtain ⟨idx, cOpt, regs, rfl⟩ :=
      mem_substGRegionAbsFanout?_unpack false (fun _ => 0) tps θ _ hsub
    dsimp only [LLBCSharp.RegionAbs.containsLoanMut, substGRegionAbsOne, fanoutExtraVals] at hln
    simp only [Bool.false_eq_true, ↓reduceIte, List.append_nil, List.any_eq_true] at hln
    rcases hln with ⟨v, hv_mem, hv_ln⟩
    split at hv_mem
    · rw [List.mem_map] at hv_mem
      rcases hv_mem with ⟨vg, hvg, rfl⟩
      rw [substGValWith_containsLoanMut] at hv_ln
      exact Or.inr ⟨A, hA, List.any_eq_true.mpr ⟨vg, hvg, hv_ln⟩⟩
    · cases hv_mem

theorem substGStateFanout_containsBorrowMut (tps : List TyParamDecl) (θ : TySubst)
    {Ω : GState} {ℓ : LLBC.Loan} :
    (substGStateFanout tps θ Ω).containsBorrowMut ℓ → Ω.containsBorrowMut ℓ = true := by
  intro hc
  dsimp only [LLBCSharp.State.containsBorrowMut] at hc
  simp only [GState.containsBorrowMut, Bool.or_eq_true, List.any_eq_true]
  rcases hc with ⟨id, v, hid, hv⟩ | ⟨Bc, hBc, hln⟩
  · change (substGStateFanout tps θ Ω) id = some v at hid
    dsimp only [substGStateFanout] at hid
    rw [substGStateFanoutWith_lookupIdent?] at hid
    cases hl : Ω.lookupIdent? id with
    | none => rw [hl] at hid; cases hid
    | some vg =>
      rw [hl] at hid
      simp only [Option.map_some, Option.some.injEq] at hid
      subst hid
      rw [substGValWith_containsBorrowMut_of_ne false (fun _ => 0) θ ℓ (fun h => by cases h)] at hv
      exact Or.inl ⟨(id, vg), mem_of_lookup_eq_some_fanout hl, hv⟩
  · simp only [substGStateFanout, substGStateFanoutWith, mem_substGAbsListFanout_iff] at hBc
    rcases hBc with ⟨A, hA, hsub⟩
    obtain ⟨idx, cOpt, regs, rfl⟩ :=
      mem_substGRegionAbsFanout?_unpack false (fun _ => 0) tps θ _ hsub
    dsimp only [LLBCSharp.RegionAbs.containsBorrowMut, substGRegionAbsOne, fanoutExtraVals] at hln
    simp only [Bool.false_eq_true, ↓reduceIte, List.append_nil, List.any_eq_true] at hln
    rcases hln with ⟨v, hv_mem, hv_ln⟩
    split at hv_mem
    · rw [List.mem_map] at hv_mem
      rcases hv_mem with ⟨vg, hvg, rfl⟩
      rw [substGValWith_containsBorrowMut_of_ne false (fun _ => 0) θ ℓ (fun h => by cases h)] at hv_ln
      exact Or.inr ⟨A, hA, List.any_eq_true.mpr ⟨vg, hvg, hv_ln⟩⟩
    · cases hv_mem

/-! ## Section 5: Core Commutation Lemmas (`findAbs?`, `removeAbs`, `pushAbsList`, `updateAbs*`, `subst*`) -/

private theorem mkFanoutMeta_map_eq (tps : List TyParamDecl) (θ : TySubst)
    (f : GRegionAbs → GRegionAbs) (As : List GRegionAbs)
    (hf : ∀ A ∈ As, (f A).absId = A.absId ∧ (f A).isImplicit = A.isImplicit ∧ (f A).regions = A.regions) :
    mkFanoutMeta tps θ (As.map f) = mkFanoutMeta tps θ As := by
  induction As with
  | nil => rfl
  | cons A As ih =>
    have hfA := hf A List.mem_cons_self
    have ih' := ih (fun B hB => hf B (List.mem_cons_of_mem A hB))
    have her : (f A).isErased tps θ = A.isErased tps θ := by
      simp [GRegionAbs.isErased, hfA.2.1, hfA.2.2]
    have hfan : (f A).isFannedOut = A.isFannedOut := by
      simp [GRegionAbs.isFannedOut, hfA.2.1, hfA.2.2]
    have hcnt : (f A).fanoutCount tps θ = A.fanoutCount tps θ := by
      simp [GRegionAbs.fanoutCount, her, hfan, GRegionAbs.fanoutRegions, hfA.2.2]
    simp only [mkFanoutMeta, List.map_cons, List.filterMap_cons, her] at ih' ⊢
    cases A.isErased tps θ
    · simp only [Bool.false_eq_true, ↓reduceIte, hfA.1, hfan, hfA.2.2, hcnt]
      exact congrArg (_ :: ·) ih'
    · exact ih'

private theorem find?_eq_filter_head? {α : Type} (p : α → Bool) :
    ∀ xs : List α, xs.find? p = (xs.filter p).head?
  | [] => rfl
  | x :: xs => by
    simp only [List.find?_cons, List.filter_cons]
    cases p x
    · simp only [Bool.false_eq_true, ↓reduceIte, find?_eq_filter_head? p xs]
    · rfl

private theorem list_eq_of_perm_length_le_one {α : Type} :
    ∀ {xs ys : List α}, xs.Perm ys → ys.length ≤ 1 → xs = ys
  | _, [], hp, _ => hp.eq_nil
  | _, [_], hp, _ => hp.eq_singleton
  | _, _ :: _ :: _, _, h => by simp at h

private theorem find?_eq_of_perm_of_unique {α : Type} {p : α → Bool} {xs ys : List α}
    (hp : xs.Perm ys) (huniq : (ys.filter p).length ≤ 1) :
    xs.find? p = ys.find? p := by
  rw [find?_eq_filter_head?, find?_eq_filter_head?,
    list_eq_of_perm_length_le_one (hp.filter p) huniq]

private theorem find?_flatMap_eq_of_unique (expandRefMut : Bool)
    (loanOf : LLBCSharp.SymId → LLBC.Loan) (tps : List TyParamDecl) (θ : TySubst)
    (metaList : List FanoutMeta) {As : List GRegionAbs} {aid : LLBCSharp.AbsId} {A : GRegionAbs}
    (hA : As.find? (fun B => B.absId == aid) = some A)
    (huniq : (As.filter (fun B => B.absId == aid)).length ≤ 1) (idx : Nat) :
    (As.flatMap (substGRegionAbsFanout? expandRefMut loanOf tps θ metaList)).find?
        (fun Bc => Bc.absId == fanoutAbsId aid idx) =
      (substGRegionAbsFanout? expandRefMut loanOf tps θ metaList A).find?
        (fun Bc => Bc.absId == fanoutAbsId aid idx) := by
  induction As with
  | nil => cases hA
  | cons B Bs ih =>
    simp only [List.find?_cons] at hA
    simp only [List.flatMap_cons]
    by_cases hB : B.absId == aid
    · simp only [hB, Option.some.injEq] at hA
      subst hA
      have hnone : ∀ C ∈ Bs, C.absId ≠ B.absId := by
        intro C hC heq
        simp only [List.filter_cons, hB, ↓reduceIte, List.length_cons] at huniq
        have hBm : C.absId == aid := beq_iff_eq.mpr (heq.trans (beq_iff_eq.mp hB))
        have hpos : 0 < (Bs.filter (fun X => X.absId == aid)).length :=
          List.length_pos_of_mem (List.mem_filter.mpr ⟨hC, hBm⟩)
        omega
      have htail : (Bs.flatMap (substGRegionAbsFanout? expandRefMut loanOf tps θ metaList)).find?
          (fun Bc => Bc.absId == fanoutAbsId aid idx) = none := by
        rw [List.find?_eq_none]
        intro Bc hBc
        rw [List.mem_flatMap] at hBc
        rcases hBc with ⟨C, hC, hsub⟩
        obtain ⟨j, _, hBid⟩ := mem_substGRegionAbsFanout?_absId expandRefMut loanOf tps θ metaList hsub
        simp only [beq_iff_eq]
        rw [hBid]
        have hne : C.absId ≠ aid := fun he => hnone C hC (he.trans (beq_iff_eq.mp hB).symm)
        exact fanoutAbsId_ne_of_fst_ne hne
      cases hf : (substGRegionAbsFanout? expandRefMut loanOf tps θ metaList B).find?
          (fun Bc => Bc.absId == fanoutAbsId aid idx) with
      | some Bc => rw [List.find?_append, hf]; rfl
      | none => rw [List.find?_append, hf, htail]; rfl
    · simp only [hB] at hA
      have huniqBs : (Bs.filter (fun C => C.absId == aid)).length ≤ 1 := by
        simpa [List.filter_cons, hB] using huniq
      have hhead : (substGRegionAbsFanout? expandRefMut loanOf tps θ metaList B).find?
          (fun Bc => Bc.absId == fanoutAbsId aid idx) = none := by
        rw [List.find?_eq_none]
        intro Bc hBc
        obtain ⟨j, _, hBid⟩ := mem_substGRegionAbsFanout?_absId expandRefMut loanOf tps θ metaList hBc
        simp only [beq_iff_eq]
        rw [hBid]
        exact fanoutAbsId_ne_of_fst_ne (fun he => hB (beq_iff_eq.mpr he))
      rw [List.find?_append, hhead]
      exact ih hA huniqBs

private theorem find?_substGRegionAbsFanout?_eq_getElem? (expandRefMut : Bool)
    (loanOf : LLBCSharp.SymId → LLBC.Loan) (tps : List TyParamDecl) (θ : TySubst)
    (metaList : List FanoutMeta) {A : GRegionAbs} {idx : Nat} (hidx : idx < A.fanoutCount tps θ) :
    (substGRegionAbsFanout? expandRefMut loanOf tps θ metaList A).find?
        (fun Bc => Bc.absId == fanoutAbsId A.absId idx) =
      (substGRegionAbsFanout? expandRefMut loanOf tps θ metaList A)[idx]? := by
  have hlen : (substGRegionAbsFanout? expandRefMut loanOf tps θ metaList A).length = A.fanoutCount tps θ :=
    substGRegionAbsFanout?_length expandRefMut loanOf tps θ metaList A
  have hid_eq : ∀ (k : Nat) (hk : k < (substGRegionAbsFanout? expandRefMut loanOf tps θ metaList A).length),
      (substGRegionAbsFanout? expandRefMut loanOf tps θ metaList A)[k].absId = fanoutAbsId A.absId k := by
    intro k hk
    have hmap := substGRegionAbsFanout?_map_absId expandRefMut loanOf tps θ metaList A
    have h1 := congrArg (·[k]?) hmap
    have hk' : k < (A.fanoutIds tps θ).length := by
      simpa [GRegionAbs.fanoutIds, hlen] using hk
    simp only [List.getElem?_map, GRegionAbs.fanoutIds, List.getElem?_range (hlen ▸ hk)] at h1
    simp only [List.getElem?_eq_getElem hk, Option.map_some, Option.some.injEq] at h1
    exact h1
  have hnd : ((substGRegionAbsFanout? expandRefMut loanOf tps θ metaList A).map (·.absId)).Nodup := by
    rw [substGRegionAbsFanout?_map_absId]; exact fanoutIds_nodup tps θ A
  have hk_lt : idx < (substGRegionAbsFanout? expandRefMut loanOf tps θ metaList A).length := hlen ▸ hidx
  have hmem : (substGRegionAbsFanout? expandRefMut loanOf tps θ metaList A)[idx] ∈
      substGRegionAbsFanout? expandRefMut loanOf tps θ metaList A := List.getElem_mem hk_lt
  have heq_id := hid_eq idx hk_lt
  cases hfind : (substGRegionAbsFanout? expandRefMut loanOf tps θ metaList A).find?
      (fun Bc => Bc.absId == fanoutAbsId A.absId idx) with
  | none =>
    have hf := (List.find?_eq_none.mp hfind) _ hmem
    simp [heq_id] at hf
  | some Bc =>
    have hBmem := List.mem_of_find?_eq_some hfind
    have hBid : Bc.absId = fanoutAbsId A.absId idx :=
      beq_iff_eq.mp (List.find?_some (p := fun Bc : LLBCSharp.RegionAbs => Bc.absId == fanoutAbsId A.absId idx) hfind)
    have heq_el : Bc = (substGRegionAbsFanout? expandRefMut loanOf tps θ metaList A)[idx] := by
      obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hBmem
      have hjid : (substGRegionAbsFanout? expandRefMut loanOf tps θ metaList A)[j].absId =
          (substGRegionAbsFanout? expandRefMut loanOf tps θ metaList A)[idx].absId :=
        hBid.trans heq_id.symm
      rw [hid_eq j hj, hid_eq idx hk_lt] at hjid
      have hij := (fanoutAbsId_inj hjid).2
      subst hij; rfl
    rw [heq_el, List.getElem?_eq_getElem hk_lt]

theorem substGStateFanoutWith_findAbs?_of_not_erased (expandRefMut : Bool)
    (loanOf : LLBCSharp.SymId → LLBC.Loan) (tps : List TyParamDecl) (θ : TySubst)
    {Ω : GState} {aid : LLBCSharp.AbsId} {A : GRegionAbs}
    (hA : Ω.lookupAbs? aid = some A) (huniq : Ω.UniqueAbsAt aid)
    (_hner : A.isErased tps θ = false) {idx : Nat} (hidx : idx < A.fanoutCount tps θ) :
    (substGStateFanoutWith expandRefMut loanOf tps θ Ω).findAbs? (fanoutAbsId aid idx) =
      (substGRegionAbsFanout? expandRefMut loanOf tps θ (mkFanoutMeta tps θ Ω.abs) A)[idx]? := by
  have hAid : A.absId = aid := beq_iff_eq.mp (List.find?_some (p := fun C : GRegionAbs => C.absId == aid) hA)
  have huniqC : (substGStateFanoutWith expandRefMut loanOf tps θ Ω).UniqueAbsAt (fanoutAbsId aid idx) :=
    substGStateFanoutWith_uniqueAbsAt expandRefMut loanOf tps θ huniq idx
  dsimp only [LLBCSharp.State.UniqueAbsAt] at huniqC
  rw [List.countP_eq_length_filter] at huniqC
  have hperm := substGAbsListFanoutAux_perm_flatMap expandRefMut loanOf tps θ
    (mkFanoutMeta tps θ Ω.abs) Ω.abs
  have huniqF : ((Ω.abs.flatMap (substGRegionAbsFanout? expandRefMut loanOf tps θ (mkFanoutMeta tps θ Ω.abs))).filter
      (fun Bc => Bc.absId == fanoutAbsId aid idx)).length ≤ 1 := by
    rw [← (hperm.filter _).length_eq]; exact huniqC
  dsimp only [LLBCSharp.State.findAbs?, substGStateFanoutWith, substGAbsListFanout]
  rw [find?_eq_of_perm_of_unique hperm huniqF]
  rw [find?_flatMap_eq_of_unique expandRefMut loanOf tps θ (mkFanoutMeta tps θ Ω.abs) hA huniq idx]
  rw [← hAid]
  exact find?_substGRegionAbsFanout?_eq_getElem? expandRefMut loanOf tps θ _ hidx

theorem substGStateFanoutWith_findAbs?_of_erased (expandRefMut : Bool)
    (loanOf : LLBCSharp.SymId → LLBC.Loan) (tps : List TyParamDecl) (θ : TySubst)
    {Ω : GState} {aid : LLBCSharp.AbsId} {A : GRegionAbs}
    (huniq : Ω.UniqueAbsAt aid) (hA : Ω.lookupAbs? aid = some A)
    (her : A.isErased tps θ = true) (idx : Nat) :
    (substGStateFanoutWith expandRefMut loanOf tps θ Ω).findAbs? (fanoutAbsId aid idx) = none := by
  have hperm := substGAbsListFanoutAux_perm_flatMap expandRefMut loanOf tps θ
    (mkFanoutMeta tps θ Ω.abs) Ω.abs
  have huniqC := substGStateFanoutWith_uniqueAbsAt expandRefMut loanOf tps θ huniq idx
  dsimp only [LLBCSharp.State.UniqueAbsAt, substGStateFanoutWith, substGAbsListFanout] at huniqC
  rw [List.countP_eq_length_filter] at huniqC
  have huniqF : ((Ω.abs.flatMap (substGRegionAbsFanout? expandRefMut loanOf tps θ (mkFanoutMeta tps θ Ω.abs))).filter
      (fun Bc => Bc.absId == fanoutAbsId aid idx)).length ≤ 1 := by
    rw [← (hperm.filter _).length_eq]; exact huniqC
  dsimp only [LLBCSharp.State.findAbs?, substGStateFanoutWith, substGAbsListFanout]
  rw [find?_eq_of_perm_of_unique hperm huniqF]
  rw [find?_flatMap_eq_of_unique expandRefMut loanOf tps θ (mkFanoutMeta tps θ Ω.abs) hA huniq idx]
  simp [substGRegionAbsFanout?, her]

theorem substGStateFanoutWith_findAbs?_none_of_fresh (expandRefMut : Bool)
    (loanOf : LLBCSharp.SymId → LLBC.Loan) (tps : List TyParamDecl) (θ : TySubst)
    {Ω : GState} {aid : LLBCSharp.AbsId} (hfresh : Ω.FreshAbsId aid) (idx : Nat) :
    (substGStateFanoutWith expandRefMut loanOf tps θ Ω).findAbs? (fanoutAbsId aid idx) = none := by
  rw [LLBCSharp.State.findAbs?, List.find?_eq_none]
  intro Bc hBc
  simp only [beq_iff_eq]
  intro heq
  exact substGStateFanoutWith_freshAbsId expandRefMut loanOf tps θ hfresh idx ⟨Bc, hBc, heq⟩

private theorem uniqueAbsAt_all_eq {Ω : GState} {aid : LLBCSharp.AbsId} {A : GRegionAbs}
    (hA : Ω.lookupAbs? aid = some A) (huniq : Ω.UniqueAbsAt aid) :
    ∀ B ∈ Ω.abs, B.absId = aid → B = A := by
  intro B hB hEq
  have hmemA : A ∈ Ω.abs := List.mem_of_find?_eq_some hA
  have hAid : A.absId = aid := beq_iff_eq.mp (List.find?_some (p := fun C : GRegionAbs => C.absId == aid) hA)
  by_cases hBA : B = A
  · exact hBA
  · have hlen : (Ω.abs.filter (fun C => C.absId == aid)).length ≤ 1 := huniq
    have h1 : A ∈ Ω.abs.filter (fun C => C.absId == aid) :=
      List.mem_filter.mpr ⟨hmemA, beq_iff_eq.mpr hAid⟩
    have h2 : B ∈ Ω.abs.filter (fun C => C.absId == aid) :=
      List.mem_filter.mpr ⟨hB, beq_iff_eq.mpr hEq⟩
    rcases l_eq : Ω.abs.filter (fun C => C.absId == aid) with _ | ⟨x, xs⟩
    · rw [l_eq] at h1; cases h1
    · rw [l_eq, List.length_cons] at hlen
      have hxs : xs = [] := List.eq_nil_of_length_eq_zero (by omega)
      subst hxs; rw [l_eq] at h1 h2
      simp only [List.mem_singleton] at h1 h2
      exact absurd (h2.trans h1.symm) hBA

private theorem mkFanoutMeta_removeAbs_of_erased (tps : List TyParamDecl) (θ : TySubst)
    {abs : List GRegionAbs} {aid : LLBCSharp.AbsId}
    (hall : ∀ B ∈ abs, B.absId = aid → B.isErased tps θ = true) :
    mkFanoutMeta tps θ (abs.filter (fun B => B.absId != aid)) = mkFanoutMeta tps θ abs := by
  induction abs with
  | nil => rfl
  | cons B Bs ih =>
    have ih' := ih (fun C hC => hall C (List.mem_cons_of_mem B hC))
    simp only [List.filter_cons, mkFanoutMeta] at ih' ⊢
    by_cases hEq : B.absId = aid
    · have her := hall B List.mem_cons_self hEq
      simp only [hEq, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, List.filterMap_cons, her]
      exact ih'
    · have hne : (B.absId != aid) = true := bne_iff_ne.mpr hEq
      simp only [hne, ↓reduceIte, List.filterMap_cons]
      cases hEr : B.isErased tps θ
      · simp only [Bool.false_eq_true, ↓reduceIte]
        exact congrArg (_ :: ·) ih'
      · simp only [↓reduceIte]
        exact ih'

private theorem erased_of_isFanoutPipeMainPair {tps : List TyParamDecl} {θ : TySubst}
    {B₁ B₂ : GRegionAbs} (hp : isFanoutPipeMainPair B₁ B₂ = true) :
    B₁.isErased tps θ = B₂.isErased tps θ := by
  simp only [isFanoutPipeMainPair, GRegionAbs.isFannedOut, Bool.and_eq_true, beq_iff_eq] at hp
  simp only [GRegionAbs.isErased, hp.1.1.1.1.1.1, hp.1.1.1.2.1, hp.1.2]

/-- Non-adjacent `(pipe, main)` pairs never occur inside `xs` (satisfied by `buildGenAbsList`,
    `buildCallAbsList`, and preserved under `filter`/`removeAbs`). -/
def PipePairsAdjacent (xs : List GRegionAbs) : Prop :=
  ∀ i j : Nat, i + 1 < j → ∀ B₁ B₃ : GRegionAbs,
    xs[i]? = some B₁ → xs[j]? = some B₃ → isFanoutPipeMainPair B₁ B₃ = false

private theorem pipePairsAdjacent_tail {B : GRegionAbs} {xs : List GRegionAbs}
    (h : PipePairsAdjacent (B :: xs)) : PipePairsAdjacent xs :=
  fun i j hij B₁ B₃ h1 h3 => h (i + 1) (j + 1) (by omega) B₁ B₃ h1 h3

private theorem pipePairsAdjacent_dropSecond {B₁ B₂ : GRegionAbs} {xs : List GRegionAbs}
    (h : PipePairsAdjacent (B₁ :: B₂ :: xs)) : PipePairsAdjacent (B₁ :: xs) := by
  intro i j hij X Y hX hY
  cases i with
  | zero =>
    cases j with
    | zero => omega
    | succ j' =>
      cases j' with
      | zero => omega
      | succ j'' =>
        dsimp only [List.getElem?_cons_zero] at hX
        exact h 0 (j'' + 3) (by omega) X Y hX hY
  | succ i' =>
    cases j with
    | zero => omega
    | succ j' => exact h (i' + 2) (j' + 2) (by omega) X Y hX hY

private theorem isFanoutPipeMainPair_not_chain {A B C : GRegionAbs}
    (h1 : isFanoutPipeMainPair A B = true) (h2 : isFanoutPipeMainPair B C = true) : False := by
  simp only [isFanoutPipeMainPair, Bool.and_eq_true, Bool.not_eq_true'] at h1 h2
  have hnb : B.isPipe = false := h1.1.1.2
  have hb : B.isPipe = true := h2.1.1.1.1.2
  rw [hnb] at hb
  exact Bool.false_ne_true hb

private theorem pipePairsAdjacent_third {B₁ B₂ : GRegionAbs} {xs : List GRegionAbs}
    (h : PipePairsAdjacent (B₁ :: B₂ :: xs)) :
    ∀ B₃ ∈ xs, isFanoutPipeMainPair B₁ B₃ = false := by
  intro B₃ hB₃
  obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hB₃
  exact h 0 (k + 2) (by omega) B₁ xs[k] rfl (List.getElem?_eq_getElem hk)

private theorem aux_removeAbs_of_erased (expandRefMut : Bool)
    (loanOf : LLBCSharp.SymId → LLBC.Loan) (tps : List TyParamDecl) (θ : TySubst)
    (metaList : List FanoutMeta) (aid : LLBCSharp.AbsId) :
    ∀ (xs : List GRegionAbs),
      (∀ B ∈ xs, B.absId = aid → B.isErased tps θ = true) →
      (∀ B₁ ∈ xs, B₁.absId ≠ aid → B₁.isErased tps θ = false →
        ∀ B₂ ∈ xs, isFanoutPipeMainPair B₁ B₂ = true → B₂.absId ≠ aid) →
      PipePairsAdjacent xs →
      substGAbsListFanoutAux expandRefMut loanOf tps θ metaList (xs.filter (fun B => B.absId != aid)) =
        substGAbsListFanoutAux expandRefMut loanOf tps θ metaList xs
  | [], _, _, _ => rfl
  | [B], hallX, _, _ => by
    simp only [List.filter_cons, List.filter_nil]
    by_cases hEq : B.absId = aid
    · simp [hEq, substGAbsListFanoutAux, substGRegionAbsFanout?, hallX B List.mem_cons_self hEq]
    · simp [bne_iff_ne.mpr hEq, substGAbsListFanoutAux]
  | B₁ :: B₂ :: rest, hallX, hnbX, hadj => by
    have hallR : ∀ C ∈ rest, C.absId = aid → C.isErased tps θ = true :=
      fun C hC => hallX C (List.mem_cons_of_mem B₁ (List.mem_cons_of_mem B₂ hC))
    have hnbR : ∀ C₁ ∈ rest, C₁.absId ≠ aid → C₁.isErased tps θ = false →
        ∀ C₂ ∈ rest, isFanoutPipeMainPair C₁ C₂ = true → C₂.absId ≠ aid :=
      fun C₁ hC₁ hc1 hner C₂ hC₂ =>
        hnbX C₁ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hC₁)) hc1 hner C₂
          (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hC₂))
    have hall2 : ∀ C ∈ B₂ :: rest, C.absId = aid → C.isErased tps θ = true :=
      fun C hC => hallX C (List.mem_cons_of_mem B₁ hC)
    have hnb2 : ∀ C₁ ∈ B₂ :: rest, C₁.absId ≠ aid → C₁.isErased tps θ = false →
        ∀ C₂ ∈ B₂ :: rest, isFanoutPipeMainPair C₁ C₂ = true → C₂.absId ≠ aid :=
      fun C₁ hC₁ hc1 hner C₂ hC₂ =>
        hnbX C₁ (List.mem_cons_of_mem _ hC₁) hc1 hner C₂ (List.mem_cons_of_mem _ hC₂)
    have hadj2 := pipePairsAdjacent_tail hadj
    have hadjR := pipePairsAdjacent_tail hadj2
    have hadj13 := pipePairsAdjacent_dropSecond hadj
    have hno13 := pipePairsAdjacent_third hadj
    by_cases h1 : B₁.absId = aid
    · have her1 := hallX B₁ List.mem_cons_self h1
      have hsub1 : substGRegionAbsFanout? expandRefMut loanOf tps θ metaList B₁ = [] := by
        simp [substGRegionAbsFanout?, her1]
      simp only [List.filter_cons, h1, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
      have ih2 := aux_removeAbs_of_erased expandRefMut loanOf tps θ metaList aid (B₂ :: rest) hall2 hnb2 hadj2
      simp only [List.filter_cons] at ih2
      rw [ih2]
      dsimp only [substGAbsListFanoutAux]
      split
      · rename_i hp
        have her2 : B₂.isErased tps θ = true := (erased_of_isFanoutPipeMainPair hp).symm.trans her1
        have hsub2 : substGRegionAbsFanout? expandRefMut loanOf tps θ metaList B₂ = [] := by
          simp [substGRegionAbsFanout?, her2]
        rw [hsub1, hsub2]; simp only [interleavePairs, List.nil_append]
        symm
        cases rest with
        | nil => simp [substGAbsListFanoutAux, hsub2]
        | cons B₃ rs =>
          dsimp only [substGAbsListFanoutAux]
          split
          · rename_i hp23
            exact False.elim (isFanoutPipeMainPair_not_chain hp hp23)
          · simp [hsub2]
      · simp [hsub1]
    · by_cases h2 : B₂.absId = aid
      · have her2 := hallX B₂ (List.mem_cons_of_mem _ List.mem_cons_self) h2
        have hsub2 : substGRegionAbsFanout? expandRefMut loanOf tps θ metaList B₂ = [] := by
          simp [substGRegionAbsFanout?, her2]
        have hner1 : B₁.isErased tps θ = false ∨ B₁.isErased tps θ = true := by
          cases B₁.isErased tps θ <;> simp
        simp only [List.filter_cons, bne_iff_ne.mpr h1, ↓reduceIte, h2, bne_self_eq_false,
          Bool.false_eq_true]
        have ih1 := aux_removeAbs_of_erased expandRefMut loanOf tps θ metaList aid (B₁ :: rest)
          (fun C hC => by
            simp only [List.mem_cons] at hC
            rcases hC with rfl | hCr
            · exact fun h => absurd h h1
            · exact hallR C hCr)
          (fun C₁ hC₁ hc1 hner C₂ hC₂ => by
            simp only [List.mem_cons] at hC₁ hC₂
            rcases hC₁ with rfl | hCr1 <;> rcases hC₂ with rfl | hCr2
            · exact fun _ => h1
            · exact hnbX C₁ List.mem_cons_self hc1 hner C₂ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hCr2))
            · exact fun _ => h1
            · exact hnbR C₁ hCr1 hc1 hner C₂ hCr2)
          hadj13
        simp only [List.filter_cons, bne_iff_ne.mpr h1, ↓reduceIte] at ih1
        rw [ih1]
        have hrest_eq : substGAbsListFanoutAux expandRefMut loanOf tps θ metaList (B₁ :: rest) =
            substGRegionAbsFanout? expandRefMut loanOf tps θ metaList B₁ ++
            substGAbsListFanoutAux expandRefMut loanOf tps θ metaList rest := by
          cases rest with
          | nil => simp [substGAbsListFanoutAux]
          | cons B₃ rs =>
            dsimp only [substGAbsListFanoutAux]
            rw [hno13 B₃ List.mem_cons_self]
            rfl
        rw [hrest_eq]
        rcases hner1 with hner1 | her1
        · have hp12 : isFanoutPipeMainPair B₁ B₂ = false := by
            cases hp : isFanoutPipeMainPair B₁ B₂
            · rfl
            · exact False.elim (hnbX B₁ List.mem_cons_self h1 hner1 B₂
                (List.mem_cons_of_mem _ List.mem_cons_self) hp h2)
          dsimp only [substGAbsListFanoutAux]
          rw [hp12]; simp only [Bool.false_eq_true, ↓reduceIte]
          cases rest with
          | nil => simp [substGAbsListFanoutAux, hsub2]
          | cons B₃ rs =>
            dsimp only [substGAbsListFanoutAux]
            split
            · rename_i hp23
              have her3 := (erased_of_isFanoutPipeMainPair hp23).symm.trans her2
              have hsub3 : substGRegionAbsFanout? expandRefMut loanOf tps θ metaList B₃ = [] := by
                simp [substGRegionAbsFanout?, her3]
              rw [hsub2, hsub3]; simp only [interleavePairs, List.nil_append]
              cases rs with
              | nil => simp [substGAbsListFanoutAux, hsub3]
              | cons B₄ rs' =>
                dsimp only [substGAbsListFanoutAux]
                split
                · rename_i hp34
                  exact False.elim (isFanoutPipeMainPair_not_chain hp23 hp34)
                · simp [hsub3]
            · simp [hsub2]
        · have hsub1 : substGRegionAbsFanout? expandRefMut loanOf tps θ metaList B₁ = [] := by
            simp [substGRegionAbsFanout?, her1]
          rw [hsub1, List.nil_append]
          symm
          dsimp only [substGAbsListFanoutAux]
          split
          · rw [hsub1, hsub2]; simp only [interleavePairs, List.nil_append]
          · rw [hsub1, List.nil_append]
            cases rest with
            | nil => simp [substGAbsListFanoutAux, hsub2]
            | cons B₃ rs =>
              dsimp only [substGAbsListFanoutAux]
              split
              · rename_i hp23
                have her3 := (erased_of_isFanoutPipeMainPair hp23).symm.trans her2
                have hsub3 : substGRegionAbsFanout? expandRefMut loanOf tps θ metaList B₃ = [] := by
                  simp [substGRegionAbsFanout?, her3]
                rw [hsub2, hsub3]; simp only [interleavePairs, List.nil_append]
                cases rs with
                | nil => simp [substGAbsListFanoutAux, hsub3]
                | cons B₄ rs' =>
                  dsimp only [substGAbsListFanoutAux]
                  split
                  · rename_i hp34
                    exact False.elim (isFanoutPipeMainPair_not_chain hp23 hp34)
                  · simp [hsub3]
              · simp [hsub2]
      · simp only [List.filter_cons, bne_iff_ne.mpr h1, bne_iff_ne.mpr h2, ↓reduceIte]
        dsimp only [substGAbsListFanoutAux]
        have ih2 := aux_removeAbs_of_erased expandRefMut loanOf tps θ metaList aid (B₂ :: rest) hall2 hnb2 hadj2
        simp only [List.filter_cons, bne_iff_ne.mpr h2, ↓reduceIte] at ih2
        split
        · rw [aux_removeAbs_of_erased expandRefMut loanOf tps θ metaList aid rest hallR hnbR hadjR]
        · rw [ih2]
termination_by xs => xs.length

theorem substGStateFanoutWith_removeAbs_of_erased (expandRefMut : Bool)
    (loanOf : LLBCSharp.SymId → LLBC.Loan) (tps : List TyParamDecl) (θ : TySubst)
    {Ω : GState} {aid : LLBCSharp.AbsId} {A : GRegionAbs}
    (hA : Ω.lookupAbs? aid = some A) (huniq : Ω.UniqueAbsAt aid)
    (her : A.isErased tps θ = true)
    (hnoBridge : ∀ B₁ ∈ Ω.abs, B₁.absId ≠ aid → B₁.isErased tps θ = false →
      ∀ B₂ ∈ Ω.abs, isFanoutPipeMainPair B₁ B₂ = true → B₂.absId ≠ aid)
    (hadj : PipePairsAdjacent Ω.abs) :
    substGStateFanoutWith expandRefMut loanOf tps θ (Ω.removeAbs aid) =
      substGStateFanoutWith expandRefMut loanOf tps θ Ω := by
  have hall : ∀ B ∈ Ω.abs, B.absId = aid → B.isErased tps θ = true :=
    fun B hB hEq => uniqueAbsAt_all_eq hA huniq B hB hEq ▸ her
  apply LLBCSharp.State.ext
  · intro id; rfl
  · dsimp only [substGStateFanoutWith, substGAbsListFanout, GState.removeAbs]
    rw [mkFanoutMeta_removeAbs_of_erased tps θ hall]
    exact aux_removeAbs_of_erased expandRefMut loanOf tps θ (mkFanoutMeta tps θ Ω.abs) aid
      Ω.abs hall hnoBridge hadj

private theorem list_map_eq_self_fanout {α : Type} {f : α → α} {xs : List α}
    (h : ∀ x ∈ xs, f x = x) : xs.map f = xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.map_cons, h x List.mem_cons_self,
      ih (fun y hy => h y (List.mem_cons_of_mem x hy))]

private theorem list_flatMap_congr_left_fanout {α β : Type} {f g : α → List β} {xs : List α}
    (h : ∀ x ∈ xs, f x = g x) : xs.flatMap f = xs.flatMap g := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.flatMap_cons, h x List.mem_cons_self,
      ih (fun y hy => h y (List.mem_cons_of_mem x hy))]

private theorem mem_of_mem_zipIdx_fanout {α : Type} {a : α} {k i : Nat} :
    ∀ {xs : List α}, (a, i) ∈ xs.zipIdx k → a ∈ xs
  | [], h => by cases h
  | x :: xs, h => by
    simp only [List.zipIdx_cons, List.mem_cons, Prod.mk.injEq] at h
    rcases h with ⟨rfl, _⟩ | h'
    · exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (mem_of_mem_zipIdx_fanout h')

private theorem mem_mapFanoutTargetIds_fst (metaList : List FanoutMeta)
    (srcFanned : Bool) (srcRegs : List LLBC.RegionVar) (idx : Nat)
    (tid x : LLBCSharp.AbsId)
    (hx : x ∈ mapFanoutTargetIds metaList srcFanned srcRegs idx tid) :
    ∃ j : Nat, x = fanoutAbsId tid j := by
  dsimp only [mapFanoutTargetIds] at hx
  cases hfind : metaList.find? (fun e => e.1 == tid) with
  | none => rw [hfind] at hx; cases hx
  | some entry =>
    rcases entry with ⟨_, dstFanned, dstRegs, cnt⟩
    rw [hfind] at hx
    dsimp only at hx
    split at hx
    · split at hx
      · split at hx
        · simp only [List.mem_singleton] at hx; exact ⟨idx, hx⟩
        · cases hx
      · simp only [List.mem_map] at hx; obtain ⟨j, _, rfl⟩ := hx; exact ⟨j, rfl⟩
    · split at hx
      · simp only [List.mem_singleton] at hx; exact ⟨0, hx⟩
      · cases hx

private theorem interleavePairs_map {α β : Type} (g : α → β) :
    ∀ (xs ys : List α), (interleavePairs xs ys).map g = interleavePairs (xs.map g) (ys.map g)
  | [], ys => by simp [interleavePairs]
  | x :: xs, [] => by simp [interleavePairs]
  | x :: xs, y :: ys => by
    simp only [interleavePairs, List.map_cons, interleavePairs_map g xs ys]

private theorem interleavePairs_filter_drop_fst {α : Type} (p : α → Bool) :
    ∀ (xs ys : List α),
      (∀ x ∈ xs, p x = false) → (∀ y ∈ ys, p y = true) →
      (interleavePairs xs ys).filter p = ys
  | [], ys, _, hy => by simp only [interleavePairs]; exact List.filter_eq_self.mpr hy
  | x :: xs, [], hx, _ => by
    simp only [interleavePairs, List.append_nil]
    exact List.filter_eq_nil_iff.mpr (fun a ha => by rw [hx a ha]; decide)
  | x :: xs, y :: ys, hx, hy => by
    simp only [interleavePairs, List.filter_cons, hx x List.mem_cons_self,
      hy y List.mem_cons_self, Bool.false_eq_true, ↓reduceIte]
    exact congrArg (y :: ·)
      (interleavePairs_filter_drop_fst p xs ys
        (fun a ha => hx a (List.mem_cons_of_mem x ha))
        (fun b hb => hy b (List.mem_cons_of_mem y hb)))

private theorem interleavePairs_filter_keep_all {α : Type} (p : α → Bool) :
    ∀ (xs ys : List α),
      (∀ x ∈ xs, p x = true) → (∀ y ∈ ys, p y = true) →
      (interleavePairs xs ys).filter p = interleavePairs xs ys
  | xs, ys, hx, hy => List.filter_eq_self.mpr (fun z hz => by
    rcases (interleavePairs_perm xs ys).mem_iff.mp hz |> List.mem_append.mp with hzx | hzy
    · exact hx z hzx
    · exact hy z hzy)

theorem fanoutCount_pos_of_not_erased (tps : List TyParamDecl) (θ : TySubst)
    {A : GRegionAbs} (hner : A.isErased tps θ = false) :
    0 < A.fanoutCount tps θ := by
  dsimp only [GRegionAbs.fanoutCount]
  split
  · rename_i her'
    exact absurd her' (by rw [hner]; decide)
  · split
    · rename_i hfan
      have himp : A.isImplicit = true := (Bool.and_eq_true _ _ |>.mp hfan).1
      have hne : (A.regions.flatMap (mapRegion tps θ)).isEmpty = false := by
        dsimp only [GRegionAbs.isErased] at hner
        rw [himp] at hner
        simpa using hner
      cases hreg : A.fanoutRegions tps θ with
      | nil =>
        dsimp only [GRegionAbs.fanoutRegions] at hreg
        have hnil : (A.regions.flatMap (mapRegion tps θ)).isEmpty = true := by
          rw [← flatMap_mapRegionDedup_eraseDups_isEmpty, hreg]; rfl
        rw [hnil] at hne; cases hne
      | cons _ _ => simp
    · simp

theorem substGStateFanoutWith_removeWaitsOnAll_eq_self (expandRefMut : Bool)
    (loanOf : LLBCSharp.SymId → LLBC.Loan) (tps : List TyParamDecl) (θ : TySubst)
    {Ω : GState} {aid : LLBCSharp.AbsId}
    (hnoWaiter : ∀ C ∈ Ω.abs, aid ∉ C.waitsOn) (idx : Nat) :
    (substGStateFanoutWith expandRefMut loanOf tps θ Ω).removeWaitsOnAll (fanoutAbsId aid idx) =
      substGStateFanoutWith expandRefMut loanOf tps θ Ω := by
  apply LLBCSharp.State.ext
  · intro id; rfl
  · dsimp only [LLBCSharp.State.removeWaitsOnAll, substGStateFanoutWith]
    apply list_map_eq_self_fanout
    intro Bc hBc
    rw [mem_substGAbsListFanout_iff] at hBc
    obtain ⟨C, hC, hsub⟩ := hBc
    have hnotMem : fanoutAbsId aid idx ∉ Bc.waitsOn := by
      obtain ⟨_, _, _, rfl⟩ := mem_substGRegionAbsFanout?_unpack expandRefMut loanOf tps θ _ hsub
      dsimp only [substGRegionAbsOne]
      intro hmem
      rw [List.mem_flatMap] at hmem
      rcases hmem with ⟨w, hw, hcid⟩
      have hweq : w = aid := by
        obtain ⟨j, hj⟩ := mem_mapFanoutTargetIds_fst _ C.isFannedOut C.regions _ w (fanoutAbsId aid idx) hcid
        exact (fanoutAbsId_inj hj.symm).1
      exact hnoWaiter C hC (hweq ▸ hw)
    dsimp only [LLBCSharp.RegionAbs.removeWaitsOn]
    congr 1
    exact List.filter_eq_self.mpr (fun w hw => bne_iff_ne.mpr (fun hEq => hnotMem (hEq ▸ hw)))

theorem foldl_removeAbs_eq (S : LLBCSharp.State) (cids : List LLBCSharp.AbsId) :
    cids.foldl LLBCSharp.State.removeAbs S =
      { S with abs := S.abs.filter (fun C => !cids.contains C.absId) } := by
  induction cids generalizing S with
  | nil =>
    rcases S with ⟨env, abs⟩
    simp only [List.foldl_nil, List.contains_nil, Bool.not_false, LLBCSharp.State.mk.injEq, true_and]
    exact (List.filter_eq_self.mpr (fun _ _ => rfl)).symm
  | cons cid rest ih =>
    simp only [List.foldl_cons, ih, LLBCSharp.State.removeAbs]
    rcases S with ⟨env, abs⟩
    simp only [LLBCSharp.State.mk.injEq, true_and]
    rw [List.filter_filter]
    apply List.filter_congr
    intro C _
    simp only [List.contains_cons, Bool.not_or]
    by_cases hrc : C.absId ∈ rest <;> by_cases hcc : C.absId = cid <;>
      simp [hrc, bne, hcc]

private theorem substGRegionAbsFanout?_meta_congr (expandRefMut : Bool)
    (loanOf : LLBCSharp.SymId → LLBC.Loan) (tps : List TyParamDecl) (θ : TySubst)
    {meta₁ meta₂ : List FanoutMeta} {C : GRegionAbs}
    (hw : ∀ w ∈ C.waitsOn, meta₁.find? (fun e => e.1 == w) = meta₂.find? (fun e => e.1 == w))
    (he : ∀ e ∈ C.edgeOutIds, meta₁.find? (fun p => p.1 == e) = meta₂.find? (fun p => p.1 == e)) :
    substGRegionAbsFanout? expandRefMut loanOf tps θ meta₁ C =
      substGRegionAbsFanout? expandRefMut loanOf tps θ meta₂ C := by
  have h1 : ∀ idx, C.waitsOn.flatMap (mapFanoutTargetIds meta₁ C.isFannedOut C.regions idx) =
      C.waitsOn.flatMap (mapFanoutTargetIds meta₂ C.isFannedOut C.regions idx) := by
    intro idx
    apply list_flatMap_congr_left_fanout
    intro w hwC
    simp only [mapFanoutTargetIds, hw w hwC]
  have h2 : ∀ idx, C.edgeOutIds.flatMap (mapFanoutTargetIds meta₁ C.isFannedOut C.regions idx) =
      C.edgeOutIds.flatMap (mapFanoutTargetIds meta₂ C.isFannedOut C.regions idx) := by
    intro idx
    apply list_flatMap_congr_left_fanout
    intro e heC
    simp only [mapFanoutTargetIds, he e heC]
  dsimp only [substGRegionAbsFanout?]
  split
  · rfl
  · split
    · apply List.map_congr_left
      rintro ⟨c, idx⟩ _
      dsimp only [substGRegionAbsOne]
      rw [h1 idx, h2 idx]
    · dsimp only [substGRegionAbsOne]
      rw [h1 0, h2 0]

private theorem mkFanoutMeta_filter_ne (tps : List TyParamDecl) (θ : TySubst)
    (abs : List GRegionAbs) (aid : LLBCSharp.AbsId) :
    ∀ x, x ≠ aid →
      (mkFanoutMeta tps θ (abs.filter (fun B => B.absId != aid))).find? (fun e => e.1 == x) =
        (mkFanoutMeta tps θ abs).find? (fun e => e.1 == x) := by
  intro x hx
  induction abs with
  | nil => rfl
  | cons B Bs ih =>
    simp only [List.filter_cons, mkFanoutMeta, List.filterMap_cons] at ih ⊢
    by_cases hBeq : B.absId = aid
    · simp only [hBeq, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
      cases hEr : B.isErased tps θ
      · have hxb : (aid == x) = false := beq_false_of_ne (Ne.symm hx)
        simp only [Bool.false_eq_true, ↓reduceIte, List.find?_cons, hxb]
        exact ih
      · exact ih
    · have hne : (B.absId != aid) = true := bne_iff_ne.mpr hBeq
      simp only [hne, ↓reduceIte, List.filterMap_cons]
      cases hEr : B.isErased tps θ
      · simp only [Bool.false_eq_true, ↓reduceIte, List.find?_cons]
        cases B.absId == x <;> simp [ih]
      · exact ih

private theorem aux_removeAbs_of_not_erased (expandRefMut : Bool)
    (loanOf : LLBCSharp.SymId → LLBC.Loan) (tps : List TyParamDecl) (θ : TySubst)
    (metaRm metaAll : List FanoutMeta) (aid : LLBCSharp.AbsId)
    (cids : List LLBCSharp.AbsId) :
    ∀ (xs : List GRegionAbs),
      (∀ B ∈ xs, B.absId = aid → ∀ Bc ∈ substGRegionAbsFanout? expandRefMut loanOf tps θ metaAll B,
        cids.contains Bc.absId = true) →
      (∀ C ∈ xs, C.absId ≠ aid →
        ∀ Bc ∈ substGRegionAbsFanout? expandRefMut loanOf tps θ metaAll C,
          cids.contains Bc.absId = false) →
      (∀ C ∈ xs, C.absId ≠ aid →
        substGRegionAbsFanout? expandRefMut loanOf tps θ metaRm C =
          substGRegionAbsFanout? expandRefMut loanOf tps θ metaAll C) →
      (∀ C ∈ xs, C.absId ≠ aid → aid ∉ C.edgeOutIds) →
      PipePairsAdjacent xs →
      substGAbsListFanoutAux expandRefMut loanOf tps θ metaRm (xs.filter (fun B => B.absId != aid)) =
        (substGAbsListFanoutAux expandRefMut loanOf tps θ metaAll xs).filter
          (fun Bc => !cids.contains Bc.absId)
  | [], _, _, _, _, _ => rfl
  | [B], hIn, hOut, hCongr, _, _ => by
    simp only [List.filter_cons, List.filter_nil]
    by_cases hEq : B.absId = aid
    · simp only [hEq, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, substGAbsListFanoutAux]
      symm
      exact List.filter_eq_nil_iff.mpr (fun Bc hBc => by
        have hc := hIn B List.mem_cons_self hEq Bc hBc
        rw [List.contains_iff_mem] at hc
        simpa using hc)
    · simp only [bne_iff_ne.mpr hEq, ↓reduceIte, substGAbsListFanoutAux, hCongr B List.mem_cons_self hEq]
      symm
      exact List.filter_eq_self.mpr (fun Bc hBc => by
        rw [hOut B List.mem_cons_self hEq Bc hBc]; rfl)
  | B₁ :: B₂ :: rest, hIn, hOut, hCongr, hnoEdge, hadj => by
    have hIn2 : ∀ B ∈ B₂ :: rest, B.absId = aid → ∀ Bc ∈ substGRegionAbsFanout? expandRefMut loanOf tps θ metaAll B, cids.contains Bc.absId = true :=
      fun B hB => hIn B (List.mem_cons_of_mem _ hB)
    have hOut2 : ∀ C ∈ B₂ :: rest, C.absId ≠ aid → ∀ Bc ∈ substGRegionAbsFanout? expandRefMut loanOf tps θ metaAll C, cids.contains Bc.absId = false :=
      fun C hC => hOut C (List.mem_cons_of_mem _ hC)
    have hCongr2 : ∀ C ∈ B₂ :: rest, C.absId ≠ aid → substGRegionAbsFanout? expandRefMut loanOf tps θ metaRm C = substGRegionAbsFanout? expandRefMut loanOf tps θ metaAll C :=
      fun C hC => hCongr C (List.mem_cons_of_mem _ hC)
    have hnoEdge2 : ∀ C ∈ B₂ :: rest, C.absId ≠ aid → aid ∉ C.edgeOutIds :=
      fun C hC => hnoEdge C (List.mem_cons_of_mem _ hC)
    have hInR : ∀ B ∈ rest, B.absId = aid → ∀ Bc ∈ substGRegionAbsFanout? expandRefMut loanOf tps θ metaAll B, cids.contains Bc.absId = true :=
      fun B hB => hIn2 B (List.mem_cons_of_mem _ hB)
    have hOutR : ∀ C ∈ rest, C.absId ≠ aid → ∀ Bc ∈ substGRegionAbsFanout? expandRefMut loanOf tps θ metaAll C, cids.contains Bc.absId = false :=
      fun C hC => hOut2 C (List.mem_cons_of_mem _ hC)
    have hCongrR : ∀ C ∈ rest, C.absId ≠ aid → substGRegionAbsFanout? expandRefMut loanOf tps θ metaRm C = substGRegionAbsFanout? expandRefMut loanOf tps θ metaAll C :=
      fun C hC => hCongr2 C (List.mem_cons_of_mem _ hC)
    have hnoEdgeR : ∀ C ∈ rest, C.absId ≠ aid → aid ∉ C.edgeOutIds :=
      fun C hC => hnoEdge2 C (List.mem_cons_of_mem _ hC)
    have hadj2 := pipePairsAdjacent_tail hadj
    have hadjR := pipePairsAdjacent_tail hadj2
    have hadj13 := pipePairsAdjacent_dropSecond hadj
    have hno13 := pipePairsAdjacent_third hadj
    have hdrop : ∀ (X : GRegionAbs) (_xs : List GRegionAbs),
        (∀ Bc ∈ substGRegionAbsFanout? expandRefMut loanOf tps θ metaAll X,
          cids.contains Bc.absId = true) →
        (substGRegionAbsFanout? expandRefMut loanOf tps θ metaAll X).filter
          (fun Bc => !cids.contains Bc.absId) = [] := fun X _ hX =>
      List.filter_eq_nil_iff.mpr (fun Bc hBc => by
        have hc := hX Bc hBc
        rw [List.contains_iff_mem] at hc
        simpa using hc)
    have hkeep : ∀ (X : GRegionAbs) (_xs : List GRegionAbs),
        (∀ Bc ∈ substGRegionAbsFanout? expandRefMut loanOf tps θ metaAll X,
          cids.contains Bc.absId = false) →
        (substGRegionAbsFanout? expandRefMut loanOf tps θ metaAll X).filter
          (fun Bc => !cids.contains Bc.absId) =
          substGRegionAbsFanout? expandRefMut loanOf tps θ metaAll X := fun X _ hX =>
      List.filter_eq_self.mpr (fun Bc hBc => by rw [hX Bc hBc]; rfl)
    by_cases h1 : B₁.absId = aid
    · have ih2 := aux_removeAbs_of_not_erased expandRefMut loanOf tps θ metaRm metaAll aid cids
        (B₂ :: rest) hIn2 hOut2 hCongr2 hnoEdge2 hadj2
      have ihR := aux_removeAbs_of_not_erased expandRefMut loanOf tps θ metaRm metaAll aid cids
        rest hInR hOutR hCongrR hnoEdgeR hadjR
      simp only [List.filter_cons, h1, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte] at ih2 ⊢
      dsimp only [substGAbsListFanoutAux]
      cases hp12 : isFanoutPipeMainPair B₁ B₂
      · simp only [Bool.false_eq_true, ↓reduceIte]
        rw [List.filter_append, ih2, hdrop B₁ rest (hIn B₁ List.mem_cons_self h1), List.nil_append]
      · simp only [↓reduceIte, List.filter_append]
        by_cases h2 : B₂.absId = aid
        · simp only [h2, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte] at ih2 ⊢
          rw [ihR]
          have h12nil : ((interleavePairs
              (substGRegionAbsFanout? expandRefMut loanOf tps θ metaAll B₁)
              (substGRegionAbsFanout? expandRefMut loanOf tps θ metaAll B₂)).filter
              (fun Bc => !cids.contains Bc.absId)) = [] := by
            rw [List.filter_eq_nil_iff]
            intro Bc hBc
            simp only [Bool.not_eq_true']
            rcases (interleavePairs_perm _ _).mem_iff.mp hBc |> List.mem_append.mp with hB1 | hB2
            · intro hf; rw [hIn B₁ List.mem_cons_self h1 Bc hB1] at hf; cases hf
            · intro hf; rw [hIn2 B₂ List.mem_cons_self h2 Bc hB2] at hf; cases hf
          rw [h12nil, List.nil_append]
        · have hb2 : (B₂.absId != aid) = true := bne_iff_ne.mpr h2
          simp only [hb2, ↓reduceIte] at ih2 ⊢
          rw [ih2]
          have hs2 : substGAbsListFanoutAux expandRefMut loanOf tps θ metaAll (B₂ :: rest) =
              substGRegionAbsFanout? expandRefMut loanOf tps θ metaAll B₂ ++
              substGAbsListFanoutAux expandRefMut loanOf tps θ metaAll rest := by
            cases rest with
            | nil => simp [substGAbsListFanoutAux]
            | cons B₃ rs =>
              dsimp only [substGAbsListFanoutAux]
              have hnp23 : isFanoutPipeMainPair B₂ B₃ = false := by
                cases hp23 : isFanoutPipeMainPair B₂ B₃
                · rfl
                · exact False.elim (isFanoutPipeMainPair_not_chain hp12 hp23)
              rw [hnp23]; rfl
          rw [hs2, List.filter_append,
            interleavePairs_filter_drop_fst (fun (Bc : LLBCSharp.RegionAbs) => !cids.contains Bc.absId)
              _ _ (fun Bc hBc => by rw [hIn B₁ List.mem_cons_self h1 Bc hBc]; rfl)
              (fun Bc hBc => by rw [hOut2 B₂ List.mem_cons_self h2 Bc hBc]; rfl),
            hkeep B₂ rest (hOut2 B₂ List.mem_cons_self h2)]
    · by_cases h2 : B₂.absId = aid
      · have ih1 := aux_removeAbs_of_not_erased expandRefMut loanOf tps θ metaRm metaAll aid cids
          (B₁ :: rest)
          (fun B hB => by
            simp only [List.mem_cons] at hB
            rcases hB with rfl | hBr
            · exact fun h => absurd h h1
            · exact hInR B hBr)
          (fun C hC => by
            simp only [List.mem_cons] at hC
            rcases hC with rfl | hCr
            · exact hOut C List.mem_cons_self
            · exact hOutR C hCr)
          (fun C hC => by
            simp only [List.mem_cons] at hC
            rcases hC with rfl | hCr
            · exact hCongr C List.mem_cons_self
            · exact hCongrR C hCr)
          (fun C hC => by
            simp only [List.mem_cons] at hC
            rcases hC with rfl | hCr
            · exact hnoEdge C List.mem_cons_self
            · exact hnoEdgeR C hCr)
          hadj13
        have ihR := aux_removeAbs_of_not_erased expandRefMut loanOf tps θ metaRm metaAll aid cids
          rest hInR hOutR hCongrR hnoEdgeR hadjR
        simp only [List.filter_cons, bne_iff_ne.mpr h1, ↓reduceIte, h2, bne_self_eq_false,
          Bool.false_eq_true] at ih1 ⊢
        rw [ih1]
        have hp12 : isFanoutPipeMainPair B₁ B₂ = false := by
          cases hp : isFanoutPipeMainPair B₁ B₂
          · rfl
          · simp only [isFanoutPipeMainPair, Bool.and_eq_true, List.contains_iff_mem] at hp
            exact False.elim (hnoEdge B₁ List.mem_cons_self h1 (h2 ▸ hp.2))
        have hs1rest : substGAbsListFanoutAux expandRefMut loanOf tps θ metaAll (B₁ :: rest) =
            substGRegionAbsFanout? expandRefMut loanOf tps θ metaAll B₁ ++
            substGAbsListFanoutAux expandRefMut loanOf tps θ metaAll rest := by
          cases rest with
          | nil => simp [substGAbsListFanoutAux]
          | cons B₃ rs =>
            dsimp only [substGAbsListFanoutAux]
            rw [hno13 B₃ List.mem_cons_self]; rfl
        have hs1 := hkeep B₁ rest (hOut B₁ List.mem_cons_self h1)
        rw [hs1rest, List.filter_append, hs1]
        dsimp only [substGAbsListFanoutAux]
        rw [hp12]; simp only [Bool.false_eq_true, ↓reduceIte, List.filter_append, hs1]
        congr 1
        symm
        cases rest with
        | nil =>
          simp only [substGAbsListFanoutAux, List.filter_nil]
          exact hdrop B₂ [] (hIn2 B₂ List.mem_cons_self h2)
        | cons B₃ rs =>
          dsimp only [substGAbsListFanoutAux]
          split
          · rename_i hp23
            have hs3rs : substGAbsListFanoutAux expandRefMut loanOf tps θ metaAll (B₃ :: rs) =
                substGRegionAbsFanout? expandRefMut loanOf tps θ metaAll B₃ ++
                substGAbsListFanoutAux expandRefMut loanOf tps θ metaAll rs := by
              cases rs with
              | nil => simp [substGAbsListFanoutAux]
              | cons B₄ rs' =>
                dsimp only [substGAbsListFanoutAux]
                have hnp34 : isFanoutPipeMainPair B₃ B₄ = false := by
                  cases hp34 : isFanoutPipeMainPair B₃ B₄
                  · rfl
                  · exact False.elim (isFanoutPipeMainPair_not_chain hp23 hp34)
                rw [hnp34]; rfl
            simp only [List.filter_append]
            by_cases h3 : B₃.absId = aid
            · have h23nil : ((interleavePairs
                  (substGRegionAbsFanout? expandRefMut loanOf tps θ metaAll B₂)
                  (substGRegionAbsFanout? expandRefMut loanOf tps θ metaAll B₃)).filter
                  (fun Bc => !cids.contains Bc.absId)) = [] := by
                rw [List.filter_eq_nil_iff]
                intro Bc hBc
                simp only [Bool.not_eq_true']
                rcases (interleavePairs_perm _ _).mem_iff.mp hBc |> List.mem_append.mp with hB2 | hB3
                · intro hf; rw [hIn2 B₂ List.mem_cons_self h2 Bc hB2] at hf; cases hf
                · intro hf; rw [hInR B₃ List.mem_cons_self h3 Bc hB3] at hf; cases hf
              have ihR' := ihR
              simp only [List.filter_cons, h3, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte,
                hs3rs, List.filter_append, hdrop B₃ rs (hInR B₃ List.mem_cons_self h3),
                List.nil_append] at ihR'
              rw [h23nil, List.nil_append, hs3rs, List.filter_append,
                hdrop B₃ rs (hInR B₃ List.mem_cons_self h3), List.nil_append]
            · have ihR' := ihR
              simp only [List.filter_cons, bne_iff_ne.mpr h3, ↓reduceIte, hs3rs,
                List.filter_append, hkeep B₃ rs (hOutR B₃ List.mem_cons_self h3)] at ihR'
              rw [hs3rs, List.filter_append, hkeep B₃ rs (hOutR B₃ List.mem_cons_self h3),
                interleavePairs_filter_drop_fst (fun (Bc : LLBCSharp.RegionAbs) => !cids.contains Bc.absId)
                  _ _ (fun Bc hBc => by rw [hIn2 B₂ List.mem_cons_self h2 Bc hBc]; rfl)
                  (fun Bc hBc => by rw [hOutR B₃ List.mem_cons_self h3 Bc hBc]; rfl)]
          · simp only [List.filter_append, ← ihR, hdrop B₂ (B₃ :: rs) (hIn2 B₂ List.mem_cons_self h2),
              List.nil_append]
      · simp only [List.filter_cons, bne_iff_ne.mpr h1, bne_iff_ne.mpr h2, ↓reduceIte]
        have ih2 := aux_removeAbs_of_not_erased expandRefMut loanOf tps θ metaRm metaAll aid cids
          (B₂ :: rest) hIn2 hOut2 hCongr2 hnoEdge2 hadj2
        have ihR := aux_removeAbs_of_not_erased expandRefMut loanOf tps θ metaRm metaAll aid cids
          rest hInR hOutR hCongrR hnoEdgeR hadjR
        simp only [List.filter_cons, bne_iff_ne.mpr h2, ↓reduceIte] at ih2
        dsimp only [substGAbsListFanoutAux]
        rw [hCongr B₁ List.mem_cons_self h1]
        split
        · rw [hCongr2 B₂ List.mem_cons_self h2, List.filter_append, ihR,
            interleavePairs_filter_keep_all (fun (Bc : LLBCSharp.RegionAbs) => !cids.contains Bc.absId) _ _
              (fun Bc hBc => by rw [hOut B₁ List.mem_cons_self h1 Bc hBc]; rfl)
              (fun Bc hBc => by rw [hOut2 B₂ List.mem_cons_self h2 Bc hBc]; rfl)]
        · rw [List.filter_append, ih2, hkeep B₁ (B₂ :: rest) (hOut B₁ List.mem_cons_self h1)]
termination_by xs => xs.length

theorem substGStateFanoutWith_removeAbs_of_not_erased (expandRefMut : Bool)
    (loanOf : LLBCSharp.SymId → LLBC.Loan) (tps : List TyParamDecl) (θ : TySubst)
    {Ω : GState} {aid : LLBCSharp.AbsId} {A : GRegionAbs}
    (hA : Ω.lookupAbs? aid = some A) (huniq : Ω.UniqueAbsAt aid)
    (hnoEdgeOut : ∀ C ∈ Ω.abs, C.absId ≠ aid → aid ∉ C.edgeOutIds)
    (hnoWaiter : ∀ C ∈ Ω.abs, C.absId ≠ aid → aid ∉ C.waitsOn)
    (hadj : PipePairsAdjacent Ω.abs) :
    substGStateFanoutWith expandRefMut loanOf tps θ (Ω.removeAbs aid) =
      (A.fanoutIds tps θ).foldl LLBCSharp.State.removeAbs
        (substGStateFanoutWith expandRefMut loanOf tps θ Ω) := by
  have hAid : A.absId = aid :=
    beq_iff_eq.mp (List.find?_some (p := fun C : GRegionAbs => C.absId == aid) hA)
  rw [foldl_removeAbs_eq]
  apply LLBCSharp.State.ext
  · intro _; rfl
  · dsimp only [substGStateFanoutWith, substGAbsListFanout, GState.removeAbs]
    apply aux_removeAbs_of_not_erased expandRefMut loanOf tps θ _ _ aid (A.fanoutIds tps θ) Ω.abs
    · intro B hB hBeq Bc hBc
      have hBA : B = A := uniqueAbsAt_all_eq hA huniq B hB hBeq
      subst hBA
      simp only [List.contains_iff_mem, ← substGRegionAbsFanout?_map_absId expandRefMut loanOf tps θ
        (mkFanoutMeta tps θ Ω.abs) B]
      exact List.mem_map_of_mem hBc
    · intro C hC hCne Bc hBc
      obtain ⟨j, _, hBid⟩ :=
        mem_substGRegionAbsFanout?_absId expandRefMut loanOf tps θ (mkFanoutMeta tps θ Ω.abs) hBc
      cases hce : (A.fanoutIds tps θ).contains Bc.absId
      · rfl
      · exfalso
        rw [List.contains_iff_mem] at hce
        simp only [GRegionAbs.fanoutIds, List.mem_map, List.mem_range] at hce
        obtain ⟨k, _, hk⟩ := hce
        exact hCne (hAid ▸ (fanoutAbsId_inj (hk.trans hBid)).1).symm
    · intro C hC hCne
      exact substGRegionAbsFanout?_meta_congr expandRefMut loanOf tps θ
        (fun w hw => mkFanoutMeta_filter_ne tps θ Ω.abs aid w (fun heq => hnoWaiter C hC hCne (heq ▸ hw)))
        (fun e he => mkFanoutMeta_filter_ne tps θ Ω.abs aid e (fun heq => hnoEdgeOut C hC hCne (heq ▸ he)))
    · exact hnoEdgeOut
    · exact hadj

private theorem substGAbsListFanoutAux_append (expandRefMut : Bool)
    (loanOf : LLBCSharp.SymId → LLBC.Loan) (tps : List TyParamDecl) (θ : TySubst)
    (metaList : List FanoutMeta) :
    ∀ (xs ys : List GRegionAbs),
      (∀ B ∈ xs, ∀ C ∈ ys, isFanoutPipeMainPair B C = false) →
      substGAbsListFanoutAux expandRefMut loanOf tps θ metaList (xs ++ ys) =
        substGAbsListFanoutAux expandRefMut loanOf tps θ metaList xs ++
        substGAbsListFanoutAux expandRefMut loanOf tps θ metaList ys
  | [], ys, _ => by simp [substGAbsListFanoutAux]
  | [B], ys, hno => by
    cases ys with
    | nil => simp [substGAbsListFanoutAux]
    | cons C cs =>
      simp only [List.singleton_append, substGAbsListFanoutAux]
      rw [hno B List.mem_cons_self C List.mem_cons_self]
      rfl
  | B₁ :: B₂ :: rest, ys, hno => by
    have hno2 : ∀ B ∈ B₂ :: rest, ∀ C ∈ ys, isFanoutPipeMainPair B C = false :=
      fun B hB => hno B (List.mem_cons_of_mem _ hB)
    have hnoR : ∀ B ∈ rest, ∀ C ∈ ys, isFanoutPipeMainPair B C = false :=
      fun B hB => hno2 B (List.mem_cons_of_mem _ hB)
    simp only [List.cons_append, substGAbsListFanoutAux]
    split
    · rw [substGAbsListFanoutAux_append expandRefMut loanOf tps θ metaList rest ys hnoR, List.append_assoc]
    · rw [← List.cons_append (a := B₂) (as := rest) (bs := ys),
        substGAbsListFanoutAux_append expandRefMut loanOf tps θ metaList (B₂ :: rest) ys hno2,
        List.append_assoc]

private theorem substGAbsListFanoutAux_congr_meta (expandRefMut : Bool)
    (loanOf : LLBCSharp.SymId → LLBC.Loan) (tps : List TyParamDecl) (θ : TySubst)
    (meta₁ meta₂ : List FanoutMeta) :
    ∀ xs : List GRegionAbs,
      (∀ B ∈ xs, substGRegionAbsFanout? expandRefMut loanOf tps θ meta₁ B =
        substGRegionAbsFanout? expandRefMut loanOf tps θ meta₂ B) →
      substGAbsListFanoutAux expandRefMut loanOf tps θ meta₁ xs =
        substGAbsListFanoutAux expandRefMut loanOf tps θ meta₂ xs
  | [], _ => rfl
  | [B], h => h B List.mem_cons_self
  | B₁ :: B₂ :: rest, h => by
    dsimp only [substGAbsListFanoutAux]
    split
    · rw [h B₁ List.mem_cons_self, h B₂ (List.mem_cons_of_mem _ List.mem_cons_self),
        substGAbsListFanoutAux_congr_meta expandRefMut loanOf tps θ meta₁ meta₂ rest
          (fun C hC => h C (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hC)))]
    · rw [h B₁ List.mem_cons_self,
        substGAbsListFanoutAux_congr_meta expandRefMut loanOf tps θ meta₁ meta₂ (B₂ :: rest)
          (fun C hC => h C (List.mem_cons_of_mem _ hC))]
termination_by xs => xs.length

private theorem find?_mkFanoutMeta_append_disj (tps : List TyParamDecl) (θ : TySubst)
    (xs ys : List GRegionAbs) (x : LLBCSharp.AbsId)
    (hx_not_ys : ∀ C ∈ ys, C.absId ≠ x) :
    (mkFanoutMeta tps θ (xs ++ ys)).find? (fun e => e.1 == x) =
      (mkFanoutMeta tps θ xs).find? (fun e => e.1 == x) := by
  simp only [mkFanoutMeta, List.filterMap_append, List.find?_append]
  have hnone : ((ys.filterMap fun A => if A.isErased tps θ then none
      else some (A.absId, A.isFannedOut, A.regions, A.fanoutCount tps θ)).find? (fun e => e.1 == x)) = none := by
    rw [List.find?_eq_none]
    intro e he
    obtain ⟨C, hC, hif⟩ := List.mem_filterMap.mp he
    split at hif <;> simp at hif
    obtain ⟨rfl, _⟩ := hif
    simp [hx_not_ys C hC]
  cases hf : ((xs.filterMap fun A => if A.isErased tps θ then none
      else some (A.absId, A.isFannedOut, A.regions, A.fanoutCount tps θ)).find? (fun e => e.1 == x)) <;>
    simp [hnone]

private theorem find?_mkFanoutMeta_append_right (tps : List TyParamDecl) (θ : TySubst)
    (xs ys : List GRegionAbs) (x : LLBCSharp.AbsId)
    (hx_not_xs : ∀ B ∈ xs, B.absId ≠ x) :
    (mkFanoutMeta tps θ (xs ++ ys)).find? (fun e => e.1 == x) =
      (mkFanoutMeta tps θ ys).find? (fun e => e.1 == x) := by
  have hnone : ((xs.filterMap fun A => if A.isErased tps θ then none
      else some (A.absId, A.isFannedOut, A.regions, A.fanoutCount tps θ)).find? (fun e => e.1 == x)) = none := by
    rw [List.find?_eq_none]
    intro e he
    obtain ⟨B, hB, hif⟩ := List.mem_filterMap.mp he
    split at hif <;> simp at hif
    obtain ⟨rfl, _⟩ := hif
    simp [hx_not_xs B hB]
  dsimp only [mkFanoutMeta]
  rw [List.filterMap_append, List.find?_append, hnone]
  cases ((ys.filterMap fun A => if A.isErased tps θ then none
      else some (A.absId, A.isFannedOut, A.regions, A.fanoutCount tps θ)).find? (fun e => e.1 == x)) <;>
    rfl

theorem substGStateFanoutWith_pushAbsList (expandRefMut : Bool)
    (loanOf : LLBCSharp.SymId → LLBC.Loan) (tps : List TyParamDecl) (θ : TySubst)
    {Ω : GState} {As : List GRegionAbs}
    (hnoW₁ : ∀ B ∈ Ω.abs, ∀ A ∈ As, A.absId ∉ B.waitsOn)
    (hnoE₁ : ∀ B ∈ Ω.abs, ∀ A ∈ As, A.absId ∉ B.edgeOutIds)
    (hnoW₂ : ∀ B ∈ Ω.abs, ∀ A ∈ As, B.absId ∉ A.waitsOn)
    (hnoE₂ : ∀ B ∈ Ω.abs, ∀ A ∈ As, B.absId ∉ A.edgeOutIds)
    (hnoPair : ∀ B ∈ Ω.abs, ∀ A ∈ As, isFanoutPipeMainPair B A = false) :
    substGStateFanoutWith expandRefMut loanOf tps θ (Ω.pushAbsList As) =
      { substGStateFanoutWith expandRefMut loanOf tps θ Ω with
        abs := (substGStateFanoutWith expandRefMut loanOf tps θ Ω).abs ++
               substGAbsListFanout expandRefMut loanOf tps θ As } := by
  apply LLBCSharp.State.ext
  · intro _; rfl
  · dsimp only [substGStateFanoutWith, substGAbsListFanout, GState.pushAbsList]
    rw [substGAbsListFanoutAux_append expandRefMut loanOf tps θ _ Ω.abs As hnoPair]
    congr 1
    · apply substGAbsListFanoutAux_congr_meta
      intro B hB
      exact substGRegionAbsFanout?_meta_congr expandRefMut loanOf tps θ
        (fun w hw => find?_mkFanoutMeta_append_disj tps θ Ω.abs As w (fun A hA heq => hnoW₁ B hB A hA (heq ▸ hw)))
        (fun e he => find?_mkFanoutMeta_append_disj tps θ Ω.abs As e (fun A hA heq => hnoE₁ B hB A hA (heq ▸ he)))
    · apply substGAbsListFanoutAux_congr_meta
      intro A hA
      exact substGRegionAbsFanout?_meta_congr expandRefMut loanOf tps θ
        (fun w hw => find?_mkFanoutMeta_append_right tps θ Ω.abs As w (fun B hB heq => hnoW₂ B hB A hA (heq ▸ hw)))
        (fun e he => find?_mkFanoutMeta_append_right tps θ Ω.abs As e (fun B hB heq => hnoE₂ B hB A hA (heq ▸ he)))

theorem substGStateFanoutWith_pushAbs (expandRefMut : Bool)
    (loanOf : LLBCSharp.SymId → LLBC.Loan) (tps : List TyParamDecl) (θ : TySubst)
    {Ω : GState} {A : GRegionAbs}
    (hnoW₁ : ∀ B ∈ Ω.abs, A.absId ∉ B.waitsOn)
    (hnoE₁ : ∀ B ∈ Ω.abs, A.absId ∉ B.edgeOutIds)
    (hnoW₂ : ∀ B ∈ Ω.abs, B.absId ∉ A.waitsOn)
    (hnoE₂ : ∀ B ∈ Ω.abs, B.absId ∉ A.edgeOutIds)
    (hnoPair : ∀ B ∈ Ω.abs, isFanoutPipeMainPair B A = false) :
    substGStateFanoutWith expandRefMut loanOf tps θ (Ω.pushAbs A) =
      { substGStateFanoutWith expandRefMut loanOf tps θ Ω with
        abs := (substGStateFanoutWith expandRefMut loanOf tps θ Ω).abs ++
               substGAbsListFanout expandRefMut loanOf tps θ [A] } :=
  substGStateFanoutWith_pushAbsList expandRefMut loanOf tps θ
    (fun B hB _ hA => by simp at hA; subst hA; exact hnoW₁ B hB)
    (fun B hB _ hA => by simp at hA; subst hA; exact hnoE₁ B hB)
    (fun B hB _ hA => by simp at hA; subst hA; exact hnoW₂ B hB)
    (fun B hB _ hA => by simp at hA; subst hA; exact hnoE₂ B hB)
    (fun B hB _ hA => by simp at hA; subst hA; exact hnoPair B hB)

private theorem mkFanoutMeta_map_eq_self (tps : List TyParamDecl) (θ : TySubst)
    (f : GRegionAbs → GRegionAbs)
    (hmeta : ∀ B : GRegionAbs, (f B).absId = B.absId ∧
      (f B).isFannedOut = B.isFannedOut ∧ (f B).regions = B.regions ∧
      (f B).isErased tps θ = B.isErased tps θ ∧ (f B).fanoutCount tps θ = B.fanoutCount tps θ) :
    ∀ xs : List GRegionAbs, mkFanoutMeta tps θ (xs.map f) = mkFanoutMeta tps θ xs
  | [] => rfl
  | B :: Bs => by
    obtain ⟨hid, hfan, hreg, her, hcnt⟩ := hmeta B
    simp only [List.map_cons, mkFanoutMeta, List.filterMap_cons, her, hid, hfan, hreg, hcnt]
    cases B.isErased tps θ
    · exact congrArg (_ :: ·) (mkFanoutMeta_map_eq_self tps θ f hmeta Bs)
    · exact mkFanoutMeta_map_eq_self tps θ f hmeta Bs

private theorem substGAbsListFanoutAux_map (expandRefMut : Bool)
    (loanOf : LLBCSharp.SymId → LLBC.Loan) (tps : List TyParamDecl) (θ : TySubst)
    (metaList : List FanoutMeta) (f : GRegionAbs → GRegionAbs)
    (g : LLBCSharp.RegionAbs → LLBCSharp.RegionAbs) :
    ∀ xs : List GRegionAbs,
      (∀ B ∈ xs, substGRegionAbsFanout? expandRefMut loanOf tps θ metaList (f B) =
        (substGRegionAbsFanout? expandRefMut loanOf tps θ metaList B).map g) →
      (∀ B₁ ∈ xs, ∀ B₂ ∈ xs, isFanoutPipeMainPair (f B₁) (f B₂) = isFanoutPipeMainPair B₁ B₂) →
      substGAbsListFanoutAux expandRefMut loanOf tps θ metaList (xs.map f) =
        (substGAbsListFanoutAux expandRefMut loanOf tps θ metaList xs).map g
  | [], _, _ => rfl
  | [B], hsub, _ => hsub B List.mem_cons_self
  | B₁ :: B₂ :: rest, hsub, hpair => by
    simp only [List.map_cons, substGAbsListFanoutAux]
    rw [hpair B₁ List.mem_cons_self B₂ (List.mem_cons_of_mem _ List.mem_cons_self)]
    split
    · rw [List.map_append, interleavePairs_map,
        hsub B₁ List.mem_cons_self, hsub B₂ (List.mem_cons_of_mem _ List.mem_cons_self),
        substGAbsListFanoutAux_map expandRefMut loanOf tps θ metaList f g rest
          (fun C hC => hsub C (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hC)))
          (fun C₁ hC₁ C₂ hC₂ => hpair C₁ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hC₁))
            C₂ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hC₂)))]
    · rw [List.map_append, hsub B₁ List.mem_cons_self]
      exact congrArg (_ ++ ·)
        (substGAbsListFanoutAux_map expandRefMut loanOf tps θ metaList f g (B₂ :: rest)
          (fun C hC => hsub C (List.mem_cons_of_mem _ hC))
          (fun C₁ hC₁ C₂ hC₂ => hpair C₁ (List.mem_cons_of_mem _ hC₁) C₂ (List.mem_cons_of_mem _ hC₂)))
termination_by xs => xs.length

theorem substGStateFanoutWith_updateAbsVals (expandRefMut : Bool)
    (loanOf : LLBCSharp.SymId → LLBC.Loan) (tps : List TyParamDecl) (θ : TySubst)
    {Ω : GState} {aid : LLBCSharp.AbsId} {A : GRegionAbs}
    (hA : Ω.lookupAbs? aid = some A) (huniq : Ω.UniqueAbsAt aid)
    (hner : A.isErased tps θ = false) (vals' : List GVal) :
    ∃ Ac : LLBCSharp.RegionAbs,
      substGRegionAbsFanout? expandRefMut loanOf tps θ (mkFanoutMeta tps θ Ω.abs) A =
        Ac :: (substGRegionAbsFanout? expandRefMut loanOf tps θ (mkFanoutMeta tps θ Ω.abs) A).drop 1 ∧
      substGStateFanoutWith expandRefMut loanOf tps θ (Ω.updateAbsVals aid vals') =
        (substGStateFanoutWith expandRefMut loanOf tps θ Ω).updateAbsVals (fanoutAbsId aid 0)
          (vals'.map (substGValWith expandRefMut loanOf θ) ++
            Ac.vals.drop (A.vals.map (substGValWith expandRefMut loanOf θ)).length) := by
  have hAid : A.absId = aid :=
    beq_iff_eq.mp (List.find?_some (p := fun C : GRegionAbs => C.absId == aid) hA)
  have hpos : 0 < A.fanoutCount tps θ := fanoutCount_pos_of_not_erased tps θ hner
  have hlen : (substGRegionAbsFanout? expandRefMut loanOf tps θ (mkFanoutMeta tps θ Ω.abs) A).length =
      A.fanoutCount tps θ :=
    substGRegionAbsFanout?_length expandRefMut loanOf tps θ (mkFanoutMeta tps θ Ω.abs) A
  cases hsubA : substGRegionAbsFanout? expandRefMut loanOf tps θ (mkFanoutMeta tps θ Ω.abs) A with
  | nil => rw [hsubA] at hlen; simp at hlen; omega
  | cons Ac rest =>
    refine ⟨Ac, rfl, ?_⟩
    let f : GRegionAbs → GRegionAbs := fun B => if B.absId == aid then { B with vals := vals' } else B
    let extra := Ac.vals.drop (A.vals.map (substGValWith expandRefMut loanOf θ)).length
    let g : LLBCSharp.RegionAbs → LLBCSharp.RegionAbs := fun C =>
      if C.absId == fanoutAbsId aid 0 then
        { C with vals := vals'.map (substGValWith expandRefMut loanOf θ) ++ extra }
      else C
    have hmeta : ∀ B : GRegionAbs, (f B).absId = B.absId ∧ (f B).isFannedOut = B.isFannedOut ∧
        (f B).regions = B.regions ∧ (f B).isErased tps θ = B.isErased tps θ ∧
        (f B).fanoutCount tps θ = B.fanoutCount tps θ := by
      intro B; dsimp only [f]; split <;> exact ⟨rfl, rfl, rfl, rfl, rfl⟩
    have hpair : ∀ B₁ B₂ : GRegionAbs, isFanoutPipeMainPair (f B₁) (f B₂) = isFanoutPipeMainPair B₁ B₂ := by
      intro B₁ B₂; dsimp only [f]; split <;> split <;> rfl
    apply LLBCSharp.State.ext
    · intro _; rfl
    · dsimp only [substGStateFanoutWith, substGAbsListFanout, GState.updateAbsVals,
        LLBCSharp.State.updateAbsVals]
      rw [mkFanoutMeta_map_eq_self tps θ f hmeta Ω.abs]
      apply substGAbsListFanoutAux_map expandRefMut loanOf tps θ (mkFanoutMeta tps θ Ω.abs) f g Ω.abs
      · intro B hB
        by_cases hBeq : B.absId = aid
        · have hBA : B = A := uniqueAbsAt_all_eq hA huniq B hB hBeq
          subst hBA
          have hcondB : (B.absId == aid) = true := beq_iff_eq.mpr hAid
          dsimp only [f]
          rw [hcondB]
          simp only [↓reduceIte]
          let B' : GRegionAbs := { B with vals := vals' }
          have her' : B'.isErased tps θ = false := hner
          have hfan' : B'.isFannedOut = B.isFannedOut := rfl
          have hreg' : B'.fanoutRegions tps θ = B.fanoutRegions tps θ := rfl
          have hsub_zip : ∀ (k : Nat) (xs : List LLBC.RegionVar),
              ∀ p ∈ xs.zipIdx k, k ≤ p.2 := by
            intro k xs
            induction xs generalizing k with
            | nil => intro p hp; cases hp
            | cons x xs ih =>
              intro p hp
              simp only [List.zipIdx_cons, List.mem_cons] at hp
              rcases hp with rfl | hp'
              · exact Nat.le_refl k
              · exact Nat.le_of_succ_le (ih (k + 1) p hp')
          have hsub_zip0 : ∀ (cs : List LLBC.RegionVar) (c₀ : LLBC.RegionVar) (idx₀ : Nat)
              (ps : List (LLBC.RegionVar × Nat)),
              cs.zipIdx = (c₀, idx₀) :: ps → idx₀ = 0 ∧ ∀ p ∈ ps, 1 ≤ p.2 := by
            intro cs c₀ idx₀ ps hzip
            cases cs with
            | nil => cases hzip
            | cons hd tl =>
              simp only [List.zipIdx_cons, List.cons.injEq, Prod.mk.injEq] at hzip
              rcases hzip with ⟨⟨_, rfl⟩, rfl⟩
              exact ⟨rfl, hsub_zip 1 tl⟩
          dsimp only [substGRegionAbsFanout?] at hsubA ⊢
          rw [her', hner, hfan', hreg']
          simp only [Bool.false_eq_true, ↓reduceIte]
          rw [hner] at hsubA
          simp only [Bool.false_eq_true, ↓reduceIte] at hsubA
          have hfan_f : ∀ X : GRegionAbs, ({ X with vals := vals' } : GRegionAbs).isFannedOut = X.isFannedOut :=
            fun _ => rfl
          have hfan_aid : ∀ r v p w e i ip np,
              ({ absId := aid, regions := r, vals := v, projs := p, waitsOn := w, edgeOutIds := e,
                 isImplicit := i, isPipe := ip, noPureShr := np } : GRegionAbs).isFannedOut =
              ({ absId := B.absId, regions := r, vals := v, projs := p, waitsOn := w, edgeOutIds := e,
                 isImplicit := i, isPipe := ip, noPureShr := np } : GRegionAbs).isFannedOut :=
            fun _ _ _ _ _ _ _ _ => rfl
          cases hfan : B.isFannedOut
          · simp only [hfan, Bool.false_eq_true, ↓reduceIte] at hsubA ⊢
            simp only [List.cons.injEq] at hsubA
            rcases hsubA with ⟨rfl, _⟩
            simp only [List.map_singleton, List.singleton_inj, g, substGRegionAbsOne, hAid,
              beq_self_eq_true, ↓reduceIte, extra]
            rw [List.drop_left' rfl]
            simp only [hfan_aid]
            rfl
          · simp only [hfan, ↓reduceIte] at hsubA ⊢
            cases hzip : (B.fanoutRegions tps θ).zipIdx with
            | nil => rw [hzip] at hsubA; cases hsubA
            | cons p0 ps =>
              rcases p0 with ⟨c0, idx0⟩
              obtain ⟨rfl, hps_ge⟩ := hsub_zip0 _ _ _ _ hzip
              rw [hzip, List.map_cons, List.cons.injEq] at hsubA
              rcases hsubA with ⟨rfl, _⟩
              simp only [List.map_cons, List.map_map, Function.comp_def, g, substGRegionAbsOne,
                hAid, beq_self_eq_true, ↓reduceIte, List.cons.injEq]
              refine ⟨?_, ?_⟩
              · dsimp only [extra, substGRegionAbsOne]
                simp only [beq_self_eq_true, ↓reduceIte]
                rw [List.drop_left' rfl]
                simp only [hfan_aid]; rfl
              · apply List.map_congr_left
                rintro ⟨c, idx⟩ hp_mem
                have hidx_pos : 1 ≤ idx := hps_ge (c, idx) hp_mem
                have hne0 : (fanoutAbsId aid idx == fanoutAbsId aid 0) = false :=
                  beq_false_of_ne (fanoutAbsId_ne_of_snd_ne (by omega))
                have hidx_ne : (idx == 0) = false := beq_false_of_ne (Nat.ne_of_gt hidx_pos)
                simp only [hidx_ne, Bool.false_eq_true, ↓reduceIte, hne0, hfan_aid]
                rfl
        · have hcond : (B.absId == aid) = false := beq_false_of_ne hBeq
          simp only [f, hcond, Bool.false_eq_true, ↓reduceIte]
          symm
          apply list_map_eq_self_fanout
          intro C hC
          obtain ⟨j, _, hCid⟩ := mem_substGRegionAbsFanout?_absId expandRefMut loanOf tps θ _ hC
          have hne : (C.absId == fanoutAbsId aid 0) = false :=
            beq_false_of_ne (hCid ▸ fanoutAbsId_ne_of_fst_ne hBeq)
          simp only [g, hne, Bool.false_eq_true, ↓reduceIte]
      · intro B₁ _ B₂ _; exact hpair B₁ B₂

theorem substGStateFanoutWith_updateAbsNoPureShr (expandRefMut : Bool)
    (loanOf : LLBCSharp.SymId → LLBC.Loan) (tps : List TyParamDecl) (θ : TySubst)
    {Ω : GState} {aid : LLBCSharp.AbsId} {A : GRegionAbs}
    (hA : Ω.lookupAbs? aid = some A) (huniq : Ω.UniqueAbsAt aid) (b : Bool) :
    substGStateFanoutWith expandRefMut loanOf tps θ (Ω.updateAbsNoPureShr aid b) =
      (A.fanoutIds tps θ).foldl (fun S cid => S.updateAbsNoPureShr cid b)
        (substGStateFanoutWith expandRefMut loanOf tps θ Ω) := by
  have hAid : A.absId = aid :=
    beq_iff_eq.mp (List.find?_some (p := fun C : GRegionAbs => C.absId == aid) hA)
  let cids := A.fanoutIds tps θ
  have hfold : ∀ (ids : List LLBCSharp.AbsId) (S : LLBCSharp.State),
      ids.foldl (fun S cid => S.updateAbsNoPureShr cid b) S =
        { S with abs := S.abs.map (fun C => if ids.contains C.absId then { C with noPureShr := b } else C) } := by
    intro ids
    induction ids with
    | nil => intro S; rcases S with ⟨env, abs⟩; simp
    | cons cid rest ih =>
      intro S
      rw [List.foldl_cons, ih]
      rcases S with ⟨env, abs⟩
      dsimp only [LLBCSharp.State.updateAbsNoPureShr]
      rw [List.map_map]
      congr 1
      apply List.map_congr_left
      intro C _
      simp only [Function.comp_def, List.contains_cons]
      by_cases hrc : rest.contains C.absId <;> by_cases hcc : C.absId == cid <;> simp_all
  rw [hfold]
  let f : GRegionAbs → GRegionAbs := fun B => if B.absId == aid then { B with noPureShr := b } else B
  let g : LLBCSharp.RegionAbs → LLBCSharp.RegionAbs := fun C =>
    if cids.contains C.absId then { C with noPureShr := b } else C
  have hmeta : ∀ B : GRegionAbs, (f B).absId = B.absId ∧ (f B).isFannedOut = B.isFannedOut ∧
      (f B).regions = B.regions ∧ (f B).isErased tps θ = B.isErased tps θ ∧
      (f B).fanoutCount tps θ = B.fanoutCount tps θ := by
    intro B; dsimp only [f]; split <;> exact ⟨rfl, rfl, rfl, rfl, rfl⟩
  apply LLBCSharp.State.ext
  · intro _; rfl
  · dsimp only [substGStateFanoutWith, substGAbsListFanout, GState.updateAbsNoPureShr]
    rw [mkFanoutMeta_map_eq_self tps θ f hmeta Ω.abs]
    apply substGAbsListFanoutAux_map expandRefMut loanOf tps θ (mkFanoutMeta tps θ Ω.abs) f g Ω.abs
    · intro B hB
      by_cases hBeq : B.absId = aid
      · have hBA : B = A := uniqueAbsAt_all_eq hA huniq B hB hBeq
        subst hBA
        have hcondB : (B.absId == aid) = true := beq_iff_eq.mpr hAid
        dsimp only [f]
        rw [hcondB]
        simp only [↓reduceIte]
        let B' : GRegionAbs := { B with noPureShr := b }
        have her' : B'.isErased tps θ = B.isErased tps θ := rfl
        have hfan' : B'.isFannedOut = B.isFannedOut := rfl
        have hreg' : B'.fanoutRegions tps θ = B.fanoutRegions tps θ := rfl
        have hcids : ∀ C ∈ substGRegionAbsFanout? expandRefMut loanOf tps θ (mkFanoutMeta tps θ Ω.abs) B,
            cids.contains C.absId = true := by
          intro C hC
          simp only [cids, List.contains_iff_mem, ← substGRegionAbsFanout?_map_absId expandRefMut loanOf tps θ
            (mkFanoutMeta tps θ Ω.abs) B]
          exact List.mem_map_of_mem hC
        dsimp only [substGRegionAbsFanout?]
        rw [her', hfan', hreg']
        cases hEr : B.isErased tps θ
        · simp only [Bool.false_eq_true, ↓reduceIte]
          cases hFn : B.isFannedOut
          · simp only [Bool.false_eq_true, ↓reduceIte, List.map_singleton, List.singleton_inj]
            have hmemC : substGRegionAbsOne expandRefMut loanOf tps θ (mkFanoutMeta tps θ Ω.abs) B 0
                (B.fanoutRegions tps θ) none ∈
                substGRegionAbsFanout? expandRefMut loanOf tps θ (mkFanoutMeta tps θ Ω.abs) B := by
              simp [substGRegionAbsFanout?, hEr, hFn]
            simp only [g, hcids _ hmemC, ↓reduceIte]; rfl
          · simp only [↓reduceIte, List.map_map]
            apply List.map_congr_left
            rintro ⟨c, idx⟩ hp
            have hmemC : substGRegionAbsOne expandRefMut loanOf tps θ (mkFanoutMeta tps θ Ω.abs) B idx [c] (some c) ∈
                substGRegionAbsFanout? expandRefMut loanOf tps θ (mkFanoutMeta tps θ Ω.abs) B := by
              simp only [substGRegionAbsFanout?, hEr, Bool.false_eq_true, ↓reduceIte, hFn, List.mem_map]
              exact ⟨(c, idx), hp, rfl⟩
            simp only [Function.comp_def, g, hcids _ hmemC, ↓reduceIte]; rfl
        · rfl
      · simp only [f, beq_false_of_ne hBeq, Bool.false_eq_true, ↓reduceIte]
        symm
        apply list_map_eq_self_fanout
        intro C hC
        obtain ⟨j, _, hCid⟩ := mem_substGRegionAbsFanout?_absId expandRefMut loanOf tps θ _ hC
        have hnc : cids.contains C.absId = false := by
          cases hce : cids.contains C.absId
          · rfl
          · exfalso
            rw [List.contains_iff_mem] at hce
            simp only [cids, GRegionAbs.fanoutIds, List.mem_map, List.mem_range] at hce
            obtain ⟨k, _, hk⟩ := hce
            exact hBeq (hAid ▸ (fanoutAbsId_inj (hk.trans hCid)).1).symm
        simp only [g, hnc, Bool.false_eq_true, ↓reduceIte]
    · intro B₁ _ B₂ _; dsimp only [f]; split <;> split <;> rfl

theorem substGStateFanoutWith_resolvePendingLoanProjs_of_noPending (expandRefMut : Bool)
    (loanOf : LLBCSharp.SymId → LLBC.Loan) (tps : List TyParamDecl) (θ : TySubst)
    {Ω : GState} {ℓ : LLBC.Loan} {σ_new : LLBCSharp.SymId}
    (hno : ∀ B ∈ Ω.abs, ∀ τ R, GAbsProj.pendingProjLoans ℓ τ R ∉ B.projs) :
    substGStateFanoutWith expandRefMut loanOf tps θ (Ω.resolvePendingLoanProjs ℓ σ_new) =
      substGStateFanoutWith expandRefMut loanOf tps θ Ω := by
  have hmap : Ω.abs.map (fun B => { B with projs := B.projs.map (GAbsProj.resolvePendingLoan ℓ σ_new) }) = Ω.abs := by
    apply list_map_eq_self_fanout
    intro B hB
    have hp : B.projs.map (GAbsProj.resolvePendingLoan ℓ σ_new) = B.projs := by
      apply list_map_eq_self_fanout
      intro p hp
      cases p with
      | pendingProjLoans ℓ' τ R =>
        have hne : (ℓ' == ℓ) = false := beq_false_of_ne (fun hEq => hno B hB τ R (hEq ▸ hp))
        simp [GAbsProj.resolvePendingLoan, hne]
      | _ => rfl
    simp [hp]
  apply LLBCSharp.State.ext
  · intro _; rfl
  · dsimp only [substGStateFanoutWith, substGAbsListFanout, GState.resolvePendingLoanProjs]
    rw [hmap]

private theorem substGAbsProjAt?_resolvePendingLoan_fanout (tps : List TyParamDecl) (θ : TySubst)
    (c : LLBC.RegionVar) (ℓ : LLBC.Loan) (σ_new : LLBCSharp.SymId) (p : GAbsProj)
    (hpend : ∀ τ R, p = .pendingProjLoans ℓ τ R → c ∈ R.flatMap (mapRegion tps θ)) :
    substGAbsProjAt? tps θ c (p.resolvePendingLoan ℓ σ_new) =
      (substGAbsProjAt? tps θ c p).map (LLBCSharp.AbsProj.resolvePendingLoan ℓ σ_new) := by
  cases p with
  | projLoans _ τ R | projBorrows _ τ R | pendingProjBorrows _ τ R =>
    dsimp only [GAbsProj.resolvePendingLoan, substGAbsProjAt?]
    cases (R.flatMap (mapRegion tps θ)).contains c <;>
      cases LLBCSharp.Ty.containsRegion c (substGTySym θ τ) <;>
      simp [LLBCSharp.AbsProj.resolvePendingLoan]
  | pendingProjLoans ℓ' τ R =>
    dsimp only [GAbsProj.resolvePendingLoan, substGAbsProjAt?]
    by_cases hℓ : ℓ' = ℓ
    · subst hℓ
      have hc : (R.flatMap (mapRegion tps θ)).contains c = true :=
        List.contains_iff_mem.mpr (hpend τ R rfl)
      have hmem : ∃ a ∈ R, c ∈ mapRegion tps θ a := List.mem_flatMap.mp (hpend τ R rfl)
      rw [hc]
      simp [hmem, LLBCSharp.AbsProj.resolvePendingLoan]
    · have hℓf : (ℓ' == ℓ) = false := beq_false_of_ne hℓ
      simp only [hℓf, Bool.false_eq_true, ↓reduceIte]
      cases (R.flatMap (mapRegion tps θ)).contains c <;> simp [LLBCSharp.AbsProj.resolvePendingLoan, hℓf]

private theorem filterMap_resolvePending_projs (tps : List TyParamDecl) (θ : TySubst)
    (ℓ : LLBC.Loan) (σ_new : LLBCSharp.SymId) :
    ∀ ps : List GAbsProj,
      (∀ p ∈ ps, ∀ τ R, p = .pendingProjLoans ℓ τ R → ¬ (R.flatMap (mapRegion tps θ)).isEmpty) →
      (ps.map (GAbsProj.resolvePendingLoan ℓ σ_new)).filterMap (substGAbsProjDedup? tps θ) =
        (ps.filterMap (substGAbsProjDedup? tps θ)).map (LLBCSharp.AbsProj.resolvePendingLoan ℓ σ_new)
  | [], _ => rfl
  | p :: ps, hpend => by
    have ih := filterMap_resolvePending_projs tps θ ℓ σ_new ps
      (fun q hq => hpend q (List.mem_cons_of_mem _ hq))
    simp only [List.map_cons, List.filterMap_cons, ih]
    rw [substGAbsProjDedup?_resolvePendingLoan tps θ ℓ σ_new p (hpend p List.mem_cons_self)]
    cases substGAbsProjDedup? tps θ p <;> simp

private theorem filterMap_resolvePending_projsAt (tps : List TyParamDecl) (θ : TySubst)
    (c : LLBC.RegionVar) (ℓ : LLBC.Loan) (σ_new : LLBCSharp.SymId) :
    ∀ ps : List GAbsProj,
      (∀ p ∈ ps, ∀ τ R, p = .pendingProjLoans ℓ τ R → c ∈ R.flatMap (mapRegion tps θ)) →
      (ps.map (GAbsProj.resolvePendingLoan ℓ σ_new)).filterMap (substGAbsProjAt? tps θ c) =
        (ps.filterMap (substGAbsProjAt? tps θ c)).map (LLBCSharp.AbsProj.resolvePendingLoan ℓ σ_new)
  | [], _ => rfl
  | p :: ps, hpend => by
    have ih := filterMap_resolvePending_projsAt tps θ c ℓ σ_new ps
      (fun q hq => hpend q (List.mem_cons_of_mem _ hq))
    simp only [List.map_cons, List.filterMap_cons, ih]
    rw [substGAbsProjAt?_resolvePendingLoan_fanout tps θ c ℓ σ_new p (hpend p List.mem_cons_self)]
    cases substGAbsProjAt? tps θ c p <;> simp

theorem substGStateFanout_resolvePendingLoanProjs (tps : List TyParamDecl) (θ : TySubst)
    {Ω : GState} {ℓ : LLBC.Loan} {σ_new : LLBCSharp.SymId}
    (hpend : ∀ B ∈ Ω.abs, ∀ τ R, GAbsProj.pendingProjLoans ℓ τ R ∈ B.projs →
      ¬ (R.flatMap (mapRegion tps θ)).isEmpty ∧
      (B.isFannedOut = true → ∀ c ∈ B.fanoutRegions tps θ, c ∈ R.flatMap (mapRegion tps θ))) :
    substGStateFanout tps θ (Ω.resolvePendingLoanProjs ℓ σ_new) =
      (substGStateFanout tps θ Ω).resolvePendingLoanProjs ℓ σ_new := by
  let f : GRegionAbs → GRegionAbs :=
    fun B => { B with projs := B.projs.map (GAbsProj.resolvePendingLoan ℓ σ_new) }
  let g : LLBCSharp.RegionAbs → LLBCSharp.RegionAbs :=
    fun Bc => { Bc with projs := Bc.projs.map (LLBCSharp.AbsProj.resolvePendingLoan ℓ σ_new) }
  have hmeta : ∀ B : GRegionAbs, (f B).absId = B.absId ∧ (f B).isFannedOut = B.isFannedOut ∧
      (f B).regions = B.regions ∧ (f B).isErased tps θ = B.isErased tps θ ∧
      (f B).fanoutCount tps θ = B.fanoutCount tps θ :=
    fun _ => ⟨rfl, rfl, rfl, rfl, rfl⟩
  apply LLBCSharp.State.ext
  · intro _; rfl
  · dsimp only [substGStateFanout, substGStateFanoutWith, substGAbsListFanout,
      GState.resolvePendingLoanProjs, LLBCSharp.State.resolvePendingLoanProjs]
    rw [mkFanoutMeta_map_eq_self tps θ f hmeta Ω.abs]
    apply substGAbsListFanoutAux_map false (fun _ => 0) tps θ (mkFanoutMeta tps θ Ω.abs) f g Ω.abs
    · intro B hB
      have hpendB := hpend B hB
      let B' := f B
      have her' : B'.isErased tps θ = B.isErased tps θ := rfl
      have hfan' : B'.isFannedOut = B.isFannedOut := rfl
      have hreg' : B'.fanoutRegions tps θ = B.fanoutRegions tps θ := rfl
      change substGRegionAbsFanout? false (fun _ => 0) tps θ (mkFanoutMeta tps θ Ω.abs) B' =
        (substGRegionAbsFanout? false (fun _ => 0) tps θ (mkFanoutMeta tps θ Ω.abs) B).map g
      dsimp only [substGRegionAbsFanout?]
      rw [her', hfan', hreg']
      cases hEr : B.isErased tps θ
      · simp only [Bool.false_eq_true, ↓reduceIte]
        cases hFn : B.isFannedOut
        · simp only [Bool.false_eq_true, ↓reduceIte, List.map_singleton, List.singleton_inj,
            g, substGRegionAbsOne, fanoutExtraVals, fanoutMappedProjs]
          rw [filterMap_resolvePending_projs tps θ ℓ σ_new B.projs
            (fun p hp τ R h => (hpendB τ R (h ▸ hp)).1)]
          rfl
        · simp only [↓reduceIte, List.map_map]
          apply List.map_congr_left
          rintro ⟨c, idx⟩ hp_mem
          simp only [Function.comp_def, g, substGRegionAbsOne, fanoutExtraVals, fanoutMappedProjs]
          have hcmem : c ∈ B.fanoutRegions tps θ := mem_of_mem_zipIdx_fanout hp_mem
          rw [filterMap_resolvePending_projsAt tps θ c ℓ σ_new B.projs
            (fun p hp τ R h => (hpendB τ R (h ▸ hp)).2 hFn c hcmem)]
          rfl
      · rfl
    · intro B₁ _ B₂ _; rfl

/-! ## Section 6: Holes, `lookupHole?`, `updateHole?`, & Place Resolution/Read/Update -/

theorem substGHoleFanout_appendStep {h : GHole} (hh : h.isRootedClean = true) (s : GHole) :
    substGHoleFanout (h.appendStep s) = substGValHole (substGHoleFanout h) s := by
  cases h with
  | inVar id h' =>
    dsimp only [GHole.appendStep, substGHoleFanout]
    exact substGValHole_appendStep (.id id) (by simpa [GHole.isRootedClean] using hh) s
  | inAbs aid idx h' =>
    dsimp only [GHole.appendStep, substGHoleFanout]
    exact substGValHole_appendStep (.abs (fanoutAbsId aid 0) idx)
      (by simpa [GHole.isRootedClean] using hh) s
  | _ => cases hh

theorem substGHoleFanout_insideAbs {h : GHole} (hh : h.isRootedClean = true) :
    (substGHoleFanout h).insideAbs = h.insideAbs := by
  cases h with
  | inVar id h' => exact substGHole_insideAbs hh
  | inAbs aid idx h' => exact substGHole_insideAbs (h := .inAbs (fanoutAbsId aid 0) idx h') hh
  | _ => cases hh

theorem substGHoleFanout_insideBorrowedValue {h : GHole} (hh : h.isRootedClean = true) :
    (substGHoleFanout h).insideBorrowedValue = h.insideBorrowedValue := by
  cases h with
  | inVar id h' => exact substGHole_insideBorrowedValue hh
  | inAbs aid idx h' =>
    exact substGHole_insideBorrowedValue (h := .inAbs (fanoutAbsId aid 0) idx h') hh
  | _ => cases hh

theorem substGHoleFanout_insideSharedValue {h : GHole} (hh : h.isRootedClean = true) :
    (substGHoleFanout h).insideSharedValue = h.insideSharedValue := by
  cases h with
  | inVar id h' => exact substGHole_insideSharedValue hh
  | inAbs aid idx h' =>
    exact substGHole_insideSharedValue (h := .inAbs (fanoutAbsId aid 0) idx h') hh
  | _ => cases hh

private theorem substGValHole_absId?_fanout (base : LLBCSharp.Hole) {h : GHole}
    (hh : h.valStepOnly = true) :
    (substGValHole base h).absId? = base.absId? := by
  induction h generalizing base with
  | hole => rfl
  | pairL h _ ih => exact ih (.step base .fst) hh
  | pairR _ h ih => exact ih (.step base .snd) hh
  | sumLeft h _ ih => exact ih (.step base .left) hh
  | sumRight _ h ih => exact ih (.step base .right) hh
  | borrowMut _ h ih => exact ih (.step base .borrowMut) hh
  | loanShr _ h ih => exact ih (.step base .loanShr) hh
  | inVar _ _ | inAbs _ _ _ => cases hh

theorem substGStateFanoutWith_uniqueAbsIn (expandRefMut : Bool)
    (loanOf : LLBCSharp.SymId → LLBC.Loan) (tps : List TyParamDecl) (θ : TySubst)
    {Ω : GState} {h : GHole} (hh : h.isRootedClean = true) (huniq : h.UniqueAbsIn Ω) :
    (substGHoleFanout h).UniqueAbsIn (substGStateFanoutWith expandRefMut loanOf tps θ Ω) := by
  cases h with
  | inVar x h' =>
    have habs : (substGValHole (.id x) h').absId? = none :=
      substGValHole_absId?_fanout (.id x) hh
    simp [LLBCSharp.Hole.UniqueAbsIn, substGHoleFanout, habs]
  | inAbs aid idx h' =>
    have habs : (substGValHole (.abs (fanoutAbsId aid 0) idx) h').absId? =
        some (fanoutAbsId aid 0) :=
      substGValHole_absId?_fanout (.abs (fanoutAbsId aid 0) idx) hh
    have huniqA : Ω.UniqueAbsAt aid := by
      simpa [GHole.UniqueAbsIn, GHole.absId?] using huniq
    simp only [LLBCSharp.Hole.UniqueAbsIn, substGHoleFanout, habs]
    exact substGStateFanoutWith_uniqueAbsAt expandRefMut loanOf tps θ huniqA 0
  | _ => cases hh

private theorem uniqueAbsIn_of_all {Ω : GState} (huniq : ∀ aid, Ω.UniqueAbsAt aid) (h : GHole) :
    h.UniqueAbsIn Ω := by
  dsimp only [GHole.UniqueAbsIn]
  cases h.absId? with
  | none => trivial
  | some aid => exact huniq aid

private theorem substGRegionAbsFanout?_zero_of_not_erased (expandRefMut : Bool)
    (loanOf : LLBCSharp.SymId → LLBC.Loan) (tps : List TyParamDecl) (θ : TySubst)
    {Ω : GState} {aid : LLBCSharp.AbsId} {A : GRegionAbs}
    (hA : Ω.lookupAbs? aid = some A) (huniq : Ω.UniqueAbsAt aid)
    (hner : A.isErased tps θ = false) :
    ∃ Ac : LLBCSharp.RegionAbs,
      (substGStateFanoutWith expandRefMut loanOf tps θ Ω).findAbs? (fanoutAbsId aid 0) = some Ac ∧
      substGRegionAbsFanout? expandRefMut loanOf tps θ (mkFanoutMeta tps θ Ω.abs) A =
        Ac :: (substGRegionAbsFanout? expandRefMut loanOf tps θ (mkFanoutMeta tps θ Ω.abs) A).drop 1 ∧
      ∃ extra : List LLBCSharp.Val,
        Ac.vals = A.vals.map (substGValWith expandRefMut loanOf θ) ++ extra := by
  have hpos : 0 < A.fanoutCount tps θ := fanoutCount_pos_of_not_erased tps θ hner
  have hfind := substGStateFanoutWith_findAbs?_of_not_erased expandRefMut loanOf tps θ hA huniq hner hpos
  have hlen : (substGRegionAbsFanout? expandRefMut loanOf tps θ (mkFanoutMeta tps θ Ω.abs) A).length =
      A.fanoutCount tps θ :=
    substGRegionAbsFanout?_length expandRefMut loanOf tps θ (mkFanoutMeta tps θ Ω.abs) A
  cases hsub : substGRegionAbsFanout? expandRefMut loanOf tps θ (mkFanoutMeta tps θ Ω.abs) A with
  | nil => rw [hsub] at hlen; simp at hlen; omega
  | cons Ac rest =>
    have hvals : ∃ extra : List LLBCSharp.Val,
        Ac.vals = A.vals.map (substGValWith expandRefMut loanOf θ) ++ extra := by
      dsimp only [substGRegionAbsFanout?] at hsub
      rw [hner] at hsub
      simp only [Bool.false_eq_true, ↓reduceIte] at hsub
      cases hfan : A.isFannedOut
      · simp only [hfan, Bool.false_eq_true, ↓reduceIte, List.cons.injEq] at hsub
        rcases hsub with ⟨rfl, _⟩
        exact ⟨_, rfl⟩
      · simp only [hfan, ↓reduceIte] at hsub
        cases hreg : A.fanoutRegions tps θ with
        | nil => rw [hreg] at hsub; cases hsub
        | cons c0 cs =>
          rw [hreg, List.zipIdx_cons, List.map_cons, List.cons.injEq] at hsub
          rcases hsub with ⟨rfl, _⟩
          exact ⟨_, rfl⟩
    refine ⟨Ac, ?_, rfl, hvals⟩
    rw [hsub] at hfind
    exact hfind

private theorem state_lookup_substGValHole_fanout (expandRefMut : Bool)
    (loanOf : LLBCSharp.SymId → LLBC.Loan) (θ : TySubst) (Ωc : LLBCSharp.State) :
    ∀ {h : GHole} {base : LLBCSharp.Hole} {v w : GVal},
      Ωc.lookup base = some (substGValWith expandRefMut loanOf θ v) →
      GHole.lookupVal? v h = some w →
      Ωc.lookup (substGValHole base h) = some (substGValWith expandRefMut loanOf θ w) := by
  intro h
  induction h with
  | hole =>
    intro base v w hbase hlook
    simp only [GHole.lookupVal?, Option.some.injEq] at hlook; subst hlook; exact hbase
  | pairL h _ ih =>
    intro base v w hbase hlook
    cases v with
    | pair v₀ v₁ =>
      exact ih (base := .step base .fst) (v := v₀) (w := w)
        (by simp [LLBCSharp.State.lookup, hbase, substGValWith]) hlook
    | _ => cases hlook
  | pairR _ h ih =>
    intro base v w hbase hlook
    cases v with
    | pair v₀ v₁ =>
      exact ih (base := .step base .snd) (v := v₁) (w := w)
        (by simp [LLBCSharp.State.lookup, hbase, substGValWith]) hlook
    | _ => cases hlook
  | sumLeft h _ ih =>
    intro base v w hbase hlook
    cases v with
    | left v₀ τ₁ =>
      exact ih (base := .step base .left) (v := v₀) (w := w)
        (by simp [LLBCSharp.State.lookup, hbase, substGValWith]) hlook
    | _ => cases hlook
  | sumRight _ h ih =>
    intro base v w hbase hlook
    cases v with
    | right τ₀ v₀ =>
      exact ih (base := .step base .right) (v := v₀) (w := w)
        (by simp [LLBCSharp.State.lookup, hbase, substGValWith]) hlook
    | _ => cases hlook
  | borrowMut _ h ih =>
    intro base v w hbase hlook
    cases v with
    | borrowMut ℓ v₀ =>
      exact ih (base := .step base .borrowMut) (v := v₀) (w := w)
        (by simp [LLBCSharp.State.lookup, hbase, substGValWith]) hlook
    | _ => cases hlook
  | loanShr _ h ih =>
    intro base v w hbase hlook
    cases v with
    | loanShr ℓ v₀ =>
      exact ih (base := .step base .loanShr) (v := v₀) (w := w)
        (by simp [LLBCSharp.State.lookup, hbase, substGValWith]) hlook
    | _ => cases hlook
  | inVar _ _ | inAbs _ _ _ =>
    intro base v w _ hlook
    cases v <;> cases hlook

theorem substGStateFanoutWith_lookupHole? (expandRefMut : Bool)
    (loanOf : LLBCSharp.SymId → LLBC.Loan) (tps : List TyParamDecl) (θ : TySubst)
    {Ω : GState} {h : GHole} {v : GVal}
    (her : ErasedAbsEmptyVals tps θ Ω) (huniq : h.UniqueAbsIn Ω)
    (hlook : Ω.lookupHole? h = some v) :
    (substGStateFanoutWith expandRefMut loanOf tps θ Ω).lookup (substGHoleFanout h) =
      some (substGValWith expandRefMut loanOf θ v) := by
  cases h with
  | inVar id h' =>
    simp only [GState.lookupHole?, Option.bind_eq_some_iff] at hlook
    obtain ⟨v₀, hid, hv₀⟩ := hlook
    apply state_lookup_substGValHole_fanout expandRefMut loanOf θ _ _ hv₀
    simp [LLBCSharp.State.lookup, substGStateFanoutWith_lookupIdent?, hid]
  | inAbs aid idx h' =>
    have hrc := lookupHole?_some_isRootedClean hlook
    simp only [GState.lookupHole?, Option.bind_eq_some_iff] at hlook
    obtain ⟨A, hA, v₀, hv_idx, hv₀⟩ := hlook
    have hAmem : A ∈ Ω.abs := List.mem_of_find?_eq_some hA
    have hner : A.isErased tps θ = false := by
      cases he : A.isErased tps θ
      · rfl
      · have hempty := (her A hAmem he).1; simp [hempty] at hv_idx
    have huniqA : Ω.UniqueAbsAt aid := by
      have hvs : h'.valStepOnly = true := hrc
      simpa [GHole.UniqueAbsIn, GHole.absId?, hvs] using huniq
    obtain ⟨Ac, hfind, _, extra, hvals⟩ :=
      substGRegionAbsFanout?_zero_of_not_erased expandRefMut loanOf tps θ hA huniqA hner
    have hvals_idx : Ac.vals[idx]? = some (substGValWith expandRefMut loanOf θ v₀) := by
      have hlen : idx < (A.vals.map (substGValWith expandRefMut loanOf θ)).length := by
        simpa using (List.getElem?_eq_some_iff.mp hv_idx).1
      rw [hvals, List.getElem?_append_left hlen, List.getElem?_map, hv_idx]; rfl
    apply state_lookup_substGValHole_fanout expandRefMut loanOf θ _ _ hv₀
    simp [LLBCSharp.State.lookup, hfind, hvals_idx]
  | _ => cases hlook

private theorem state_update_substGValHole_fanout (expandRefMut : Bool)
    (loanOf : LLBCSharp.SymId → LLBC.Loan) (θ : TySubst) (Ωc : LLBCSharp.State) :
    ∀ {h : GHole} {base : LLBCSharp.Hole} {v w v' : GVal},
      Ωc.lookup base = some (substGValWith expandRefMut loanOf θ v) →
      GHole.updateVal? v h w = some v' →
      Ωc.update (substGValHole base h) (substGValWith expandRefMut loanOf θ w) =
        Ωc.update base (substGValWith expandRefMut loanOf θ v') := by
  intro h
  induction h with
  | hole =>
    intro base v w v' _ hupd
    simp only [GHole.updateVal?, Option.some.injEq] at hupd; subst hupd; rfl
  | pairL h _ ih =>
    intro base v w v' hbase hupd
    cases v with
    | pair v₀ v₁ =>
      simp only [GHole.updateVal?, Option.map_eq_some_iff] at hupd
      obtain ⟨v₀', hv₀', rfl⟩ := hupd
      have hstep : Ωc.lookup (.step base .fst) = some (substGValWith expandRefMut loanOf θ v₀) := by
        simp [LLBCSharp.State.lookup, hbase, substGValWith]
      rw [substGValHole, ih hstep hv₀']
      simp [LLBCSharp.State.update, hbase, substGValWith]
    | _ => cases hupd
  | pairR _ h ih =>
    intro base v w v' hbase hupd
    cases v with
    | pair v₀ v₁ =>
      simp only [GHole.updateVal?, Option.map_eq_some_iff] at hupd
      obtain ⟨v₁', hv₁', rfl⟩ := hupd
      have hstep : Ωc.lookup (.step base .snd) = some (substGValWith expandRefMut loanOf θ v₁) := by
        simp [LLBCSharp.State.lookup, hbase, substGValWith]
      rw [substGValHole, ih hstep hv₁']
      simp [LLBCSharp.State.update, hbase, substGValWith]
    | _ => cases hupd
  | sumLeft h _ ih =>
    intro base v w v' hbase hupd
    cases v with
    | left v₀ τ₁ =>
      simp only [GHole.updateVal?, Option.map_eq_some_iff] at hupd
      obtain ⟨v₀', hv₀', rfl⟩ := hupd
      have hstep : Ωc.lookup (.step base .left) = some (substGValWith expandRefMut loanOf θ v₀) := by
        simp [LLBCSharp.State.lookup, hbase, substGValWith]
      rw [substGValHole, ih hstep hv₀']
      simp [LLBCSharp.State.update, hbase, substGValWith]
    | _ => cases hupd
  | sumRight _ h ih =>
    intro base v w v' hbase hupd
    cases v with
    | right τ₀ v₀ =>
      simp only [GHole.updateVal?, Option.map_eq_some_iff] at hupd
      obtain ⟨v₀', hv₀', rfl⟩ := hupd
      have hstep : Ωc.lookup (.step base .right) = some (substGValWith expandRefMut loanOf θ v₀) := by
        simp [LLBCSharp.State.lookup, hbase, substGValWith]
      rw [substGValHole, ih hstep hv₀']
      simp [LLBCSharp.State.update, hbase, substGValWith]
    | _ => cases hupd
  | borrowMut _ h ih =>
    intro base v w v' hbase hupd
    cases v with
    | borrowMut ℓ v₀ =>
      simp only [GHole.updateVal?, Option.map_eq_some_iff] at hupd
      obtain ⟨v₀', hv₀', rfl⟩ := hupd
      have hstep : Ωc.lookup (.step base .borrowMut) = some (substGValWith expandRefMut loanOf θ v₀) := by
        simp [LLBCSharp.State.lookup, hbase, substGValWith]
      rw [substGValHole, ih hstep hv₀']
      simp [LLBCSharp.State.update, hbase, substGValWith]
    | _ => cases hupd
  | loanShr _ h ih =>
    intro base v w v' hbase hupd
    cases v with
    | loanShr ℓ v₀ =>
      simp only [GHole.updateVal?, Option.map_eq_some_iff] at hupd
      obtain ⟨v₀', hv₀', rfl⟩ := hupd
      have hstep : Ωc.lookup (.step base .loanShr) = some (substGValWith expandRefMut loanOf θ v₀) := by
        simp [LLBCSharp.State.lookup, hbase, substGValWith]
      rw [substGValHole, ih hstep hv₀']
      simp [LLBCSharp.State.update, hbase, substGValWith]
    | _ => cases hupd
  | inVar _ _ | inAbs _ _ _ =>
    intro base v w v' _ hupd
    cases v <;> cases hupd

private theorem list_set_append_left_fanout {α : Type} {i : Nat} {a : α} :
    ∀ (l₁ l₂ : List α), i < l₁.length → (l₁ ++ l₂).set i a = l₁.set i a ++ l₂
  | [], _, h => absurd h (Nat.not_lt_zero _)
  | _ :: l₁, l₂, h => by
    cases i with
    | zero => rfl
    | succ i =>
      simp only [List.cons_append, List.set_cons_succ, List.cons.injEq, true_and]
      exact list_set_append_left_fanout l₁ l₂ (Nat.lt_of_succ_lt_succ h)

theorem substGStateFanoutWith_updateHole? (expandRefMut : Bool)
    (loanOf : LLBCSharp.SymId → LLBC.Loan) (tps : List TyParamDecl) (θ : TySubst)
    {Ω Ω' : GState} {h : GHole} {w : GVal}
    (her : ErasedAbsEmptyVals tps θ Ω) (huniq : h.UniqueAbsIn Ω)
    (hupd : Ω.updateHole? h w = some Ω') :
    (substGStateFanoutWith expandRefMut loanOf tps θ Ω).update (substGHoleFanout h)
        (substGValWith expandRefMut loanOf θ w) =
      some (substGStateFanoutWith expandRefMut loanOf tps θ Ω') := by
  cases h with
  | inVar id h' =>
    simp only [GState.updateHole?, Option.bind_eq_some_iff, Option.map_eq_some_iff] at hupd
    obtain ⟨v₀, hid, v', hv', rfl⟩ := hupd
    have hbase : (substGStateFanoutWith expandRefMut loanOf tps θ Ω).lookup (.id id) =
        some (substGValWith expandRefMut loanOf θ v₀) := by
      simp [LLBCSharp.State.lookup, substGStateFanoutWith_lookupIdent?, hid]
    rw [substGHoleFanout, state_update_substGValHole_fanout expandRefMut loanOf θ _ hbase hv']
    simp [LLBCSharp.State.update, substGStateFanoutWith_setIdent]
  | inAbs aid idx h' =>
    simp only [GState.updateHole?, Option.bind_eq_some_iff] at hupd
    obtain ⟨A, hA, hrest⟩ := hupd
    split at hrest
    · rename_i hlen
      simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff] at hrest
      obtain ⟨v₀, hv_idx, v', hv', rfl⟩ := hrest
      have hAmem : A ∈ Ω.abs := List.mem_of_find?_eq_some hA
      have hner : A.isErased tps θ = false := by
        cases he : A.isErased tps θ
        · rfl
        · have hempty := (her A hAmem he).1; simp [hempty] at hlen
      have huniqA : Ω.UniqueAbsAt aid := by
        simpa [GHole.UniqueAbsIn, GHole.absId?] using huniq
      obtain ⟨Ac₀, hsubCons, hupdState⟩ :=
        substGStateFanoutWith_updateAbsVals expandRefMut loanOf tps θ hA huniqA hner (A.vals.set idx v')
      obtain ⟨Ac, hfind, hsubCons', extra, hvals⟩ :=
        substGRegionAbsFanout?_zero_of_not_erased expandRefMut loanOf tps θ hA huniqA hner
      have hAcEq : Ac₀ = Ac := (List.cons.injEq _ _ _ _ |>.mp (hsubCons.symm.trans hsubCons')).1
      rw [hAcEq] at hupdState
      have hlenm : idx < (A.vals.map (substGValWith expandRefMut loanOf θ)).length := by
        simpa using hlen
      have hlenAc : idx < Ac.vals.length := by
        rw [hvals, List.length_append]; omega
      have hvals_idx : Ac.vals[idx]? = some (substGValWith expandRefMut loanOf θ v₀) := by
        rw [hvals, List.getElem?_append_left hlenm, List.getElem?_map, hv_idx]; rfl
      have hbase : (substGStateFanoutWith expandRefMut loanOf tps θ Ω).lookup
          (.abs (fanoutAbsId aid 0) idx) = some (substGValWith expandRefMut loanOf θ v₀) := by
        simp [LLBCSharp.State.lookup, hfind, hvals_idx]
      rw [substGHoleFanout, state_update_substGValHole_fanout expandRefMut loanOf θ _ hbase hv']
      simp only [LLBCSharp.State.update, hfind, hlenAc, ↓reduceIte, Option.some.injEq]
      rw [hupdState]
      congr 2
      rw [hvals, list_set_append_left_fanout _ _ hlenm, List.map_set, List.drop_left' rfl]
    · cases hrest
  | _ => cases hupd

mutual
theorem resolvePlaceGen_substFanoutWith (expandRefMut : Bool)
    (loanOf : LLBCSharp.SymId → LLBC.Loan) (tps : List TyParamDecl) (θ : TySubst)
    {Ω : GState} (her : ErasedAbsEmptyVals tps θ Ω) (huniq : ∀ aid, Ω.UniqueAbsAt aid) :
    ∀ {k : LLBCSharp.Cap} {p : GPlace} {h : GHole},
      ResolvePlaceGen Ω k p h →
      LLBCSharp.ResolvePlace (substGStateFanoutWith expandRefMut loanOf tps θ Ω) k
        (substGPlaceSym θ p) (substGHoleFanout h)
  | _, _, _, .base hdom =>
    LLBCSharp.ResolvePlace.base (substGStateFanoutWith_inDom expandRefMut loanOf tps θ hdom)
  | _, _, _, .projPairFst hp hlook => by
    have hlookc := substGStateFanoutWith_lookupHole? expandRefMut loanOf tps θ her
      (uniqueAbsIn_of_all huniq _) hlook
    dsimp only [substGValWith] at hlookc
    rw [substGHoleFanout_appendStep (resolvePlaceInGen_isRootedClean hp)]
    exact LLBCSharp.ResolvePlace.projPairFst
      (resolvePlaceInGen_substFanoutWith expandRefMut loanOf tps θ her huniq hp) hlookc
  | _, .proj p .snd, _, .projPairSnd hp hlook hpair hnoTvar hfst => by
    have hlookc := substGStateFanoutWith_lookupHole? expandRefMut loanOf tps θ her
      (uniqueAbsIn_of_all huniq _) hlook
    dsimp only [substGValWith] at hlookc
    rcases hpair with ⟨τ₀, τ₁, hpt⟩
    have hty := substGPlaceSym_ty θ hnoTvar
    rw [hpt] at hty
    have hs := substGValWith_sizeof_of_sizeEq expandRefMut loanOf θ (sizeEqBool_sound hfst)
    rw [hpt] at hs
    rw [substGHoleFanout_appendStep (resolvePlaceInGen_isRootedClean hp)]
    exact LLBCSharp.ResolvePlace.projPairSnd
      (resolvePlaceInGen_substFanoutWith expandRefMut loanOf tps θ her huniq hp) hlookc
      (by simpa [GTy.projTy, hty, substGTySym_pair, LLBCSharp.Ty.fstSize] using hs)
  | _, _, _, .projSumLeft hp hlook => by
    have hlookc := substGStateFanoutWith_lookupHole? expandRefMut loanOf tps θ her
      (uniqueAbsIn_of_all huniq _) hlook
    dsimp only [substGValWith] at hlookc
    rw [substGHoleFanout_appendStep (resolvePlaceInGen_isRootedClean hp)]
    exact LLBCSharp.ResolvePlace.projSumLeft
      (resolvePlaceInGen_substFanoutWith expandRefMut loanOf tps θ her huniq hp) hlookc
  | _, _, _, .projSumRight hp hlook => by
    have hlookc := substGStateFanoutWith_lookupHole? expandRefMut loanOf tps θ her
      (uniqueAbsIn_of_all huniq _) hlook
    dsimp only [substGValWith] at hlookc
    rw [substGHoleFanout_appendStep (resolvePlaceInGen_isRootedClean hp)]
    exact LLBCSharp.ResolvePlace.projSumRight
      (resolvePlaceInGen_substFanoutWith expandRefMut loanOf tps θ her huniq hp) hlookc
  | _, _, _, .derefMutBorrow hk hp hlook => by
    have hlookc := substGStateFanoutWith_lookupHole? expandRefMut loanOf tps θ her
      (uniqueAbsIn_of_all huniq _) hlook
    dsimp only [substGValWith] at hlookc
    rw [substGHoleFanout_appendStep (resolvePlaceInGen_isRootedClean hp)]
    exact LLBCSharp.ResolvePlace.derefMutBorrow hk
      (resolvePlaceInGen_substFanoutWith expandRefMut loanOf tps θ her huniq hp) hlookc
  | _, _, _, .derefSharedBorrow hp hlook hloan => by
    have hlookc := substGStateFanoutWith_lookupHole? expandRefMut loanOf tps θ her
      (uniqueAbsIn_of_all huniq _) hlook
    have hloanc := substGStateFanoutWith_lookupHole? expandRefMut loanOf tps θ her
      (uniqueAbsIn_of_all huniq _) hloan
    dsimp only [substGValWith] at hlookc hloanc
    exact LLBCSharp.ResolvePlace.derefSharedBorrow
      (resolvePlaceInGen_substFanoutWith expandRefMut loanOf tps θ her huniq hp) hlookc hloanc

theorem resolvePlaceInGen_substFanoutWith (expandRefMut : Bool)
    (loanOf : LLBCSharp.SymId → LLBC.Loan) (tps : List TyParamDecl) (θ : TySubst)
    {Ω : GState} (her : ErasedAbsEmptyVals tps θ Ω) (huniq : ∀ aid, Ω.UniqueAbsAt aid) :
    ∀ {k : LLBCSharp.Cap} {p : GPlace} {h : GHole},
      ResolvePlaceInGen Ω k p h →
      LLBCSharp.ResolvePlaceIn (substGStateFanoutWith expandRefMut loanOf tps θ Ω) k
        (substGPlaceSym θ p) (substGHoleFanout h)
  | _, _, _, .sub hp =>
    LLBCSharp.ResolvePlaceIn.sub
      (resolvePlaceGen_substFanoutWith expandRefMut loanOf tps θ her huniq hp)
  | _, _, _, .sharedLoan hp hlook => by
    have hlookc := substGStateFanoutWith_lookupHole? expandRefMut loanOf tps θ her
      (uniqueAbsIn_of_all huniq _) hlook
    dsimp only [substGValWith] at hlookc
    rw [substGHoleFanout_appendStep (resolvePlaceInGen_isRootedClean hp)]
    exact LLBCSharp.ResolvePlaceIn.sharedLoan
      (resolvePlaceInGen_substFanoutWith expandRefMut loanOf tps θ her huniq hp) hlookc
end

theorem readPlaceGen_substFanoutWith (expandRefMut : Bool)
    (loanOf : LLBCSharp.SymId → LLBC.Loan) (tps : List TyParamDecl) (θ : TySubst)
    {Ω : GState} (her : ErasedAbsEmptyVals tps θ Ω) (huniq : ∀ aid, Ω.UniqueAbsAt aid)
    {k : LLBCSharp.Cap} {p : GPlace} {v : GVal} (hr : ReadPlaceGen Ω k p v) :
    LLBCSharp.ReadPlace (substGStateFanoutWith expandRefMut loanOf tps θ Ω) k
      (substGPlaceSym θ p) (substGValWith expandRefMut loanOf θ v) := by
  rcases hr with ⟨hnoTvar, hres, hlook, hsize⟩
  refine ⟨resolvePlaceGen_substFanoutWith expandRefMut loanOf tps θ her huniq hres,
    substGStateFanoutWith_lookupHole? expandRefMut loanOf tps θ her (uniqueAbsIn_of_all huniq _) hlook, ?_⟩
  rw [substGPlaceSym_ty θ hnoTvar]
  exact substGValWith_sizeof_of_sizeEq expandRefMut loanOf θ (sizeEqBool_sound hsize)

theorem updatePlaceGen_substFanoutWith (expandRefMut : Bool)
    (loanOf : LLBCSharp.SymId → LLBC.Loan) (tps : List TyParamDecl) (θ : TySubst)
    {Ω Ω' : GState} (her : ErasedAbsEmptyVals tps θ Ω) (huniq : ∀ aid, Ω.UniqueAbsAt aid)
    {p : GPlace} {w v_p : GVal} (hu : UpdatePlaceGen Ω p w v_p Ω') :
    ∃ hc : LLBCSharp.Hole,
      LLBCSharp.ResolvePlace (substGStateFanoutWith expandRefMut loanOf tps θ Ω) .mut
        (substGPlaceSym θ p) hc ∧
      (substGStateFanoutWith expandRefMut loanOf tps θ Ω).lookup hc =
        some (substGValWith expandRefMut loanOf θ v_p) ∧
      (substGValWith expandRefMut loanOf θ v_p).canOverwriteInAssign = true ∧
      (substGStateFanoutWith expandRefMut loanOf tps θ Ω).update hc
        (substGValWith expandRefMut loanOf θ w) =
        some (substGStateFanoutWith expandRefMut loanOf tps θ Ω') ∧
      (substGValWith expandRefMut loanOf θ v_p).sizeof = (substGPlaceSym θ p).ty.sizeof ∧
      (substGValWith expandRefMut loanOf θ w).sizeof = (substGPlaceSym θ p).ty.sizeof ∧
      LLBCSharp.EqUpToRegions (substGValWith expandRefMut loanOf θ v_p).ty
        (substGPlaceSym θ p).ty ∧
      LLBCSharp.EqUpToRegions (substGValWith expandRefMut loanOf θ w).ty
        (substGPlaceSym θ p).ty := by
  rcases hu with ⟨hnoTvar, hres, hlook, hoverwrite, hupd, hsize_p, hsize_w, hty_p, hty_w⟩
  rename_i h
  refine ⟨substGHoleFanout h,
    resolvePlaceGen_substFanoutWith expandRefMut loanOf tps θ her huniq hres,
    substGStateFanoutWith_lookupHole? expandRefMut loanOf tps θ her (uniqueAbsIn_of_all huniq _) hlook,
    substGValWith_canOverwriteInAssign expandRefMut loanOf θ hoverwrite,
    substGStateFanoutWith_updateHole? expandRefMut loanOf tps θ her (uniqueAbsIn_of_all huniq _) hupd,
    ?_, ?_, ?_, ?_⟩
  · rw [substGPlaceSym_ty θ hnoTvar]
    exact substGValWith_sizeof_of_sizeEq expandRefMut loanOf θ (sizeEqBool_sound hsize_p)
  · rw [substGPlaceSym_ty θ hnoTvar]
    exact substGValWith_sizeof_of_sizeEq expandRefMut loanOf θ (sizeEqBool_sound hsize_w)
  · rw [substGPlaceSym_ty θ hnoTvar]
    exact LLBCSharp.EqUpToRegions.trans (substGValWith_ty expandRefMut loanOf θ v_p)
      (eqUpToRegions_substGTySym_of_eqUpToRegions hty_p θ)
  · rw [substGPlaceSym_ty θ hnoTvar]
    exact LLBCSharp.EqUpToRegions.trans (substGValWith_ty expandRefMut loanOf θ w)
      (eqUpToRegions_substGTySym_of_eqUpToRegions hty_w θ)

/-! ## Section 7: Fan-Out `'static` Region & Reserved-Borrow Helpers -/

theorem fanoutRegions_static_of_noImpStatic {tps : List TyParamDecl} (θ : TySubst)
    (hnoImpStatic : tps.all (fun tp => tp.implicitRegion != some LLBCSharp.staticRegion) = true)
    {A : GRegionAbs} (hregs : A.regions = [LLBCSharp.staticRegion]) :
    A.fanoutRegions tps θ = [LLBCSharp.staticRegion] := by
  dsimp only [GRegionAbs.fanoutRegions]
  rw [hregs, List.flatMap_cons, List.flatMap_nil, List.append_nil]
  dsimp only [mapRegionDedup]
  rw [mapRegion_staticRegion_of_noImpStatic θ hnoImpStatic]
  rfl

theorem fanoutRegions_containsStatic_false {tps : List TyParamDecl} {θ : TySubst}
    (hnc : ∀ tp ∈ tps, (LLBCSharp.toSymbolicTy (θ tp.id)).containsRegion LLBCSharp.staticRegion = false)
    {A : GRegionAbs} (hns : A.regions.contains LLBCSharp.staticRegion = false) :
    (A.fanoutRegions tps θ).contains LLBCSharp.staticRegion = false := by
  apply Bool.eq_false_iff.mpr
  intro hcont
  have hmem := (GRegionAbs.mem_fanoutRegions_iff.mp (List.contains_iff_mem.mp hcont))
  have hf := flatMap_mapRegion_containsStatic_false hnc hns
  rw [List.contains_iff_mem.mpr hmem] at hf
  cases hf

theorem substGStateFanoutWith_not_containsBorrowRes (expandRefMut : Bool)
    (loanOf : LLBCSharp.SymId → LLBC.Loan) (tps : List TyParamDecl) (θ : TySubst)
    {Ω : GState} {ℓ : LLBC.Loan} (hno : Ω.containsBorrowRes ℓ = false) :
    ¬ (substGStateFanoutWith expandRefMut loanOf tps θ Ω).containsBorrowRes ℓ := by
  intro hc
  have h1 : Ω.containsBorrowRes ℓ = true := by
    simp only [GState.containsBorrowRes, Bool.or_eq_true, List.any_eq_true]
    rcases hc with ⟨id, v, hid, hv⟩ | ⟨Bc, hBc, hres⟩
    · rw [substGStateFanoutWith_lookupIdent?] at hid
      cases hl : Ω.lookupIdent? id with
      | none => rw [hl] at hid; cases hid
      | some vg =>
        rw [hl] at hid
        simp only [Option.map_some, Option.some.injEq] at hid
        subst hid
        rw [substGValWith_containsBorrowRes] at hv
        exact Or.inl ⟨(id, vg), mem_of_lookup_eq_some_fanout hl, hv⟩
    · simp only [substGStateFanoutWith, mem_substGAbsListFanout_iff] at hBc
      rcases hBc with ⟨A, hA, hsub⟩
      obtain ⟨idx, cOpt, regs, rfl⟩ :=
        mem_substGRegionAbsFanout?_unpack expandRefMut loanOf tps θ _ hsub
      dsimp only [LLBCSharp.RegionAbs.containsBorrowRes, substGRegionAbsOne] at hres
      rw [List.any_eq_true] at hres
      rcases hres with ⟨v, hv_mem, hv_res⟩
      refine Or.inr ⟨A, hA, ?_⟩
      dsimp only [GRegionAbs.containsBorrowRes]
      rw [List.any_eq_true]
      rw [List.mem_append] at hv_mem
      rcases hv_mem with hv_map | hv_extra
      · split at hv_map
        · rw [List.mem_map] at hv_map
          obtain ⟨vg, hvg, rfl⟩ := hv_map
          rw [substGValWith_containsBorrowRes] at hv_res
          exact ⟨vg, hvg, hv_res⟩
        · cases hv_map
      · obtain ⟨_, _, rfl | rfl⟩ :=
          fanoutExtraVals_mem_unpack expandRefMut loanOf tps θ cOpt A.projs hv_extra <;> cases hv_res
  rw [hno] at h1
  cases h1

theorem substGHoleFanout_insideStaticAbs_false (expandRefMut : Bool)
    (loanOf : LLBCSharp.SymId → LLBC.Loan) {tps : List TyParamDecl} {θ : TySubst}
    (hnc : ∀ tp ∈ tps, (LLBCSharp.toSymbolicTy (θ tp.id)).containsRegion LLBCSharp.staticRegion = false)
    {Ω : GState} {h : GHole} (hclean : h.isRootedClean = true) (huniq : h.UniqueAbsIn Ω)
    (hns : h.insideStaticAbs Ω = false) :
    (substGHoleFanout h).insideStaticAbs (substGStateFanoutWith expandRefMut loanOf tps θ Ω) = false := by
  cases h with
  | inVar x h' =>
    dsimp only [GHole.isRootedClean] at hclean
    dsimp only [LLBCSharp.Hole.insideStaticAbs, substGHoleFanout]
    rw [substGValHole_absId?_fanout (.id x) hclean]
    rfl
  | inAbs aid idx h' =>
    dsimp only [GHole.isRootedClean, GHole.UniqueAbsIn, GHole.insideStaticAbs, GHole.absId?] at hclean huniq hns
    dsimp only [LLBCSharp.Hole.insideStaticAbs, substGHoleFanout]
    rw [substGValHole_absId?_fanout (.abs (fanoutAbsId aid 0) idx) hclean]
    dsimp only [LLBCSharp.Hole.absId?, Option.bind_some] at hns ⊢
    cases hA : Ω.lookupAbs? aid with
    | none =>
      have hfr : Ω.FreshAbsId aid := by
        dsimp only [GState.FreshAbsId, GState.hasAbsId]
        dsimp only [GState.lookupAbs?] at hA
        rw [List.any_eq_false]
        intro B hB
        exact List.find?_eq_none.mp hA B hB
      rw [substGStateFanoutWith_findAbs?_none_of_fresh expandRefMut loanOf tps θ hfr 0]
    | some A =>
      rw [hA] at hns
      cases her : A.isErased tps θ with
      | true =>
        rw [substGStateFanoutWith_findAbs?_of_erased expandRefMut loanOf tps θ huniq hA her 0]
      | false =>
        have hpos := GRegionAbs.fanoutCount_pos_of_not_erased her
        rw [substGStateFanoutWith_findAbs?_of_not_erased expandRefMut loanOf tps θ hA huniq her hpos]
        cases hopt : (substGRegionAbsFanout? expandRefMut loanOf tps θ (mkFanoutMeta tps θ Ω.abs) A)[0]? with
        | none => rfl
        | some Ac =>
          have hmem : Ac ∈ substGRegionAbsFanout? expandRefMut loanOf tps θ (mkFanoutMeta tps θ Ω.abs) A :=
            List.mem_of_getElem? hopt
          dsimp only [substGRegionAbsFanout?] at hmem
          rw [her] at hmem
          simp only [Bool.false_eq_true, ↓reduceIte] at hmem
          dsimp only [Option.bind_some, LLBCSharp.RegionAbs.isStatic]
          simp only [beq_eq_false_iff_ne]
          intro heq
          split at hmem
          · obtain ⟨⟨c, i⟩, hci, hAc⟩ := List.mem_map.mp hmem
            subst hAc
            dsimp only [substGRegionAbsOne] at heq
            injection heq with hc_eq _
            have hcm : c ∈ A.fanoutRegions tps θ := mem_of_mem_zipIdx_fanout hci
            rw [hc_eq] at hcm
            have hfc := fanoutRegions_containsStatic_false hnc hns
            rw [List.contains_iff_mem.mpr hcm] at hfc
            cases hfc
          · simp only [List.mem_singleton] at hmem
            subst hmem
            dsimp only [substGRegionAbsOne] at heq
            have hfc := fanoutRegions_containsStatic_false hnc hns
            rw [heq] at hfc
            cases hfc
  | _ => cases hclean

theorem substGHoleFanout_insideStaticAbs_imp_true (expandRefMut : Bool)
    (loanOf : LLBCSharp.SymId → LLBC.Loan) {tps : List TyParamDecl} {θ : TySubst}
    (hnc : ∀ tp ∈ tps, (LLBCSharp.toSymbolicTy (θ tp.id)).containsRegion LLBCSharp.staticRegion = false)
    {Ω : GState} {h : GHole} (hclean : h.isRootedClean = true) (huniq : h.UniqueAbsIn Ω)
    (hc : (substGHoleFanout h).insideStaticAbs (substGStateFanoutWith expandRefMut loanOf tps θ Ω) = true) :
    h.insideStaticAbs Ω = true := by
  cases hns : h.insideStaticAbs Ω with
  | true => rfl
  | false =>
    rw [substGHoleFanout_insideStaticAbs_false expandRefMut loanOf hnc hclean huniq hns] at hc
    cases hc

theorem substGHoleFanout_insideStaticAbs_of_lookupAbs? (expandRefMut : Bool)
    (loanOf : LLBCSharp.SymId → LLBC.Loan) {tps : List TyParamDecl} {θ : TySubst}
    (hnoImpStatic : tps.all (fun tp => tp.implicitRegion != some LLBCSharp.staticRegion) = true)
    {Ω : GState} {h : GHole} {A : GRegionAbs}
    (hclean : h.isRootedClean = true)
    (hroot : h.absId? = some A.absId)
    (hA : Ω.lookupAbs? A.absId = some A)
    (huniq : Ω.UniqueAbsAt A.absId)
    (hregs : A.regions = [LLBCSharp.staticRegion])
    (hnotImp : A.isImplicit = false) :
    (substGHoleFanout h).insideStaticAbs (substGStateFanoutWith expandRefMut loanOf tps θ Ω) = true := by
  cases h with
  | inVar _ _ => cases hroot
  | inAbs aid idx h' =>
    dsimp only [GHole.isRootedClean] at hclean
    dsimp only [GHole.absId?] at hroot
    cases Option.some.inj hroot
    have her : A.isErased tps θ = false := by simp [GRegionAbs.isErased, hnotImp]
    have hfanned : A.isFannedOut = false := by simp [GRegionAbs.isFannedOut, hnotImp]
    have hpos := GRegionAbs.fanoutCount_pos_of_not_erased her
    dsimp only [LLBCSharp.Hole.insideStaticAbs, substGHoleFanout]
    rw [substGValHole_absId?_fanout (.abs (fanoutAbsId A.absId 0) idx) hclean]
    dsimp only [LLBCSharp.Hole.absId?, Option.bind_some]
    rw [substGStateFanoutWith_findAbs?_of_not_erased expandRefMut loanOf tps θ hA huniq her hpos]
    dsimp only [substGRegionAbsFanout?]
    rw [her, hfanned]
    simp only [Bool.false_eq_true, ↓reduceIte, List.getElem?_cons_zero,
      LLBCSharp.RegionAbs.isStatic, substGRegionAbsOne,
      fanoutRegions_static_of_noImpStatic θ hnoImpStatic hregs]
    exact beq_self_eq_true _
  | _ => cases hclean

theorem substGAbsListFanout_append_mkStaticOutGAbs (expandRefMut : Bool)
    (loanOf : LLBCSharp.SymId → LLBC.Loan) {tps : List TyParamDecl} (θ : TySubst)
    (hnoImpStatic : tps.all (fun tp => tp.implicitRegion != some LLBCSharp.staticRegion) = true)
    (As : List GRegionAbs) (staticId : LLBCSharp.AbsId) (vals : List GVal)
    (hnoW : ∀ B ∈ As, staticId ∉ B.waitsOn)
    (hnoE : ∀ B ∈ As, staticId ∉ B.edgeOutIds) :
    substGAbsListFanout expandRefMut loanOf tps θ (As ++ mkStaticOutGAbs staticId vals) =
      substGAbsListFanout expandRefMut loanOf tps θ As ++
        LLBCSharp.mkStaticOutAbs (fanoutAbsId staticId 0)
          (vals.map (substGValWith expandRefMut loanOf θ)) := by
  let Ω₀ : GState := { abs := As }
  have hpush := substGStateFanoutWith_pushAbsList expandRefMut loanOf tps θ
    (Ω := Ω₀) (As := mkStaticOutGAbs staticId vals)
    (fun B hB A hA => by obtain ⟨_, rfl⟩ := mem_mkStaticOutGAbs hA; exact hnoW B hB)
    (fun B hB A hA => by obtain ⟨_, rfl⟩ := mem_mkStaticOutGAbs hA; exact hnoE B hB)
    (fun _ _ A hA => by obtain ⟨_, rfl⟩ := mem_mkStaticOutGAbs hA; simp)
    (fun _ _ A hA => by obtain ⟨_, rfl⟩ := mem_mkStaticOutGAbs hA; simp)
    (fun B _ A hA => by
      obtain ⟨_, rfl⟩ := mem_mkStaticOutGAbs hA
      simp [isFanoutPipeMainPair, GRegionAbs.isFannedOut])
  have habs := congrArg LLBCSharp.State.abs hpush
  dsimp only [substGStateFanoutWith, GState.pushAbsList, LLBCSharp.State.pushAbsList, Ω₀] at habs
  rw [habs]
  congr 1
  cases vals with
  | nil => rfl
  | cons v vs =>
    simp only [mkStaticOutGAbs_cons, List.map_cons, LLBCSharp.mkStaticOutAbs_cons,
      substGAbsListFanout, substGAbsListFanoutAux, substGRegionAbsFanout?,
      GRegionAbs.isErased, GRegionAbs.isFannedOut, Bool.false_and, Bool.false_eq_true,
      ↓reduceIte, substGRegionAbsOne, beq_self_eq_true, List.flatMap_nil, List.map_nil,
      fanoutExtraVals, fanoutMappedProjs, List.filterMap_nil,
      fanoutRegions_static_of_noImpStatic θ hnoImpStatic
        (A := { absId := staticId, regions := [LLBCSharp.staticRegion], vals := v :: vs }) rfl]
    cases expandRefMut <;> simp

theorem substGValWith_isShrDropVal_multi (expandRefMut : Bool)
    (loanOf : LLBCSharp.SymId → LLBC.Loan) {tps : List TyParamDecl} {fnRegs : List LLBC.RegionVar}
    {θ : TySubst} (hval : ValidTySubstMulti tps fnRegs θ) {v : GVal}
    (h : v.isShrDropVal tps = true) :
    (substGValWith expandRefMut loanOf θ v).isShrDropVal = true :=
  substGValWith_isShrDropVal_of_tp expandRefMut loanOf tps θ
    (fun _ => substGTySym_hasBorrows_false_multi hval) v h

theorem substGStateFanoutWith_containsLoanShr_of_hasLiveLoanShr (expandRefMut : Bool)
    (loanOf : LLBCSharp.SymId → LLBC.Loan) (tps : List TyParamDecl) (θ : TySubst)
    {Ω : GState} {ℓ : LLBC.Loan} (h : Ω.hasLiveLoanShr ℓ = true) :
    (substGStateFanoutWith expandRefMut loanOf tps θ Ω).containsLoanShr ℓ := by
  simp only [GState.hasLiveLoanShr, Bool.or_eq_true, List.any_eq_true] at h
  rcases h with ⟨id, _, hlook_ln⟩ | ⟨B, hB, hB_ln⟩
  · cases hl : Ω.lookupIdent? id with
    | none => rw [hl] at hlook_ln; cases hlook_ln
    | some w =>
      rw [hl] at hlook_ln
      refine Or.inl ⟨id, substGValWith expandRefMut loanOf θ w, ?_, ?_⟩
      · change (substGStateFanoutWith expandRefMut loanOf tps θ Ω) id = _
        rw [substGStateFanoutWith_lookupIdent?, hl]; rfl
      · rwa [substGValWith_containsLoanShr_eq]
  · simp only [Bool.and_eq_true, Bool.not_eq_true'] at hB_ln
    have hner : B.isErased tps θ = false := by simp [GRegionAbs.isErased, hB_ln.1]
    have hnf : B.isFannedOut = false := by simp [GRegionAbs.isFannedOut, hB_ln.1]
    let Bc := substGRegionAbsOne expandRefMut loanOf tps θ (mkFanoutMeta tps θ Ω.abs)
      B 0 (B.fanoutRegions tps θ) none
    have hBc_mem : Bc ∈ (substGStateFanoutWith expandRefMut loanOf tps θ Ω).abs := by
      dsimp only [substGStateFanoutWith]
      rw [mem_substGAbsListFanout_iff]
      refine ⟨B, hB, ?_⟩
      simp [substGRegionAbsFanout?, hner, hnf, Bc]
    refine Or.inr ⟨Bc, hBc_mem, ?_⟩
    dsimp only [GRegionAbs.containsLoanShr] at hB_ln
    obtain ⟨vg, hvg, hvg_ln⟩ := List.any_eq_true.mp hB_ln.2
    dsimp only [Bc, substGRegionAbsOne, LLBCSharp.RegionAbs.containsLoanShr]
    rw [List.any_eq_true]
    refine ⟨substGValWith expandRefMut loanOf θ vg, ?_, ?_⟩
    · exact List.mem_append_left _ (List.mem_map_of_mem hvg)
    · rwa [substGValWith_containsLoanShr_eq]

end LeanDev.LLBCSharp.Generic
