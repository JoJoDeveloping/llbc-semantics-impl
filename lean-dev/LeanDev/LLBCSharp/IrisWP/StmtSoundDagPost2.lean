import LeanDev.LLBCSharp.IrisWP.StmtSoundDagPost

/-!
# Stage 2b General-DAG Post-Call Installation & Branch-2 Bridge (`StmtSoundDagPost2`)

Completes the post-call half of `callSymbolicDag` soundness (companion to `StmtSoundDagPost`):
1. **Section 1 (`DagBranch2Bridge`):** `funSpecPostNested_to_dag_branch` converting Branch 2
   (`isStage1bNested2Sig = true`) of `funSpecPostNested` into the Branch 3 DAG format
   (`outlEdge := fun _ _ _ => iprop(emp)`).
2. **Section 2 (`DagCallPostAssign`):** `OwnIntermNested.pushAbsList_dag` over `RetOutBundleDag`
   and `call_post_assign_core_dag` producing `branchPostSingleNested`.
3. **Section 3 (`DagCallPostInstall`):** `call_dag_post_install` installing post-call invariants
   from `callArgsDag_extract` + `funSpecPostNested` (both Branch 2 and Branch 3, and both
   `hasMutSignature = true` and `false`) into `BranchPostNested UniversalNestedCtxWF`.
-/

namespace LeanDev.LLBCSharp.IrisWP

open _root_.Iris _root_.Iris.Std _root_.Iris.Algebra _root_.Iris.BI
open _root_.Iris.ProofMode
open LeanDev.LLBCSharp

/-! ## Section 1: Branch-2 → Branch-3 `funSpecPostNested` Bridge -/

section DagBranch2Bridge

variable {hlc : HasLC} {GF : BundledGFunctors} [LLBC.Iris.LLBCGS hlc GF]
  {Eff : LeanDev.ITree.Effect} [LeanDev.ITree.Iris.HasMagicSpecs GF Eff]

omit hlc [LLBC.Iris.LLBCGS hlc GF] Eff [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] in
private theorem ty_flatMut_of_hasMutBorrows_false :
    ∀ {τ : Ty}, τ.hasMutBorrows = Bool.false → τ.nestedMutShapeOk = Bool.true → τ.flatMut = Bool.true := by
  intro τ
  induction τ with
  | bool | int | unit | rawPtr _ => intro _ _; rfl
  | adt _ => intro _ hs; exact hs
  | ref _ _ => intro _ hs; exact hs
  | unsafeCell _ =>
    intro _ hs
    simp only [Ty.nestedMutShapeOk, Bool.not_eq_true'] at hs
    simp [Ty.flatMut, hs]
  | pair _ _ ih₀ ih₁ =>
    intro hnm hs
    simp only [Ty.hasMutBorrows, Bool.or_eq_false_iff] at hnm
    simp only [Ty.nestedMutShapeOk, Bool.and_eq_true] at hs
    simp [Ty.flatMut, ih₀ hnm.1 hs.1, ih₁ hnm.2 hs.2]
  | sum _ _ ih₀ ih₁ =>
    intro hnm hs
    simp only [Ty.hasMutBorrows, Bool.or_eq_false_iff] at hnm
    simp only [Ty.nestedMutShapeOk, Bool.and_eq_true] at hs
    simp [Ty.flatMut, ih₀ hnm.1 hs.1, ih₁ hnm.2 hs.2]
  | refMut _ _ => intro hnm; simp [Ty.hasMutBorrows] at hnm

omit hlc [LLBC.Iris.LLBCGS hlc GF] Eff [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] in
private theorem flatMut_of_noNestedMutInSum_of_not_hasNestedMut :
    ∀ {τ : Ty}, τ.noNestedMutInSum = Bool.true → τ.hasNestedMut = Bool.false →
      τ.nestedMutShapeOk = Bool.true → τ.flatMut = Bool.true
  | .bool, _, _, _ | .int, _, _, _ | .unit, _, _, _ | .rawPtr _, _, _, _ => rfl
  | .unsafeCell τ, _, _, hs => by
    simp only [Ty.nestedMutShapeOk, Bool.not_eq_true'] at hs
    simp [Ty.flatMut, hs]
  | .adt _, _, _, hs => hs
  | .ref _ _, _, _, hs => hs
  | .pair τ₀ τ₁, hns, hnm, hs => by
    simp only [Ty.noNestedMutInSum, Bool.and_eq_true] at hns
    simp only [Ty.hasNestedMut, Bool.or_eq_false_iff] at hnm
    simp only [Ty.nestedMutShapeOk, Bool.and_eq_true] at hs
    simp [Ty.flatMut,
      flatMut_of_noNestedMutInSum_of_not_hasNestedMut hns.1 hnm.1 hs.1,
      flatMut_of_noNestedMutInSum_of_not_hasNestedMut hns.2 hnm.2 hs.2]
  | .sum τ₀ τ₁, hns, _, hs => by
    simp only [Ty.noNestedMutInSum, Bool.and_eq_true, Bool.not_eq_true'] at hns
    simp only [Ty.nestedMutShapeOk, Bool.and_eq_true] at hs
    simp [Ty.flatMut,
      ty_flatMut_of_hasMutBorrows_false hns.1.2 hs.1,
      ty_flatMut_of_hasMutBorrows_false hns.2 hs.2]
  | .refMut _ τ_in, hns, hnm, hs => by
    simp only [Ty.noNestedMutInSum, Bool.and_eq_true, Bool.not_eq_true'] at hns
    simp only [Ty.hasNestedMut, Bool.or_eq_false_iff] at hnm
    dsimp only [Ty.nestedMutShapeOk] at hs
    have hflat_in : τ_in.flatMut = Bool.true :=
      flatMut_of_noNestedMutInSum_of_not_hasNestedMut hns.2 hnm.2 hs
    have hnb : τ_in.hasBorrows = Bool.false := by
      cases hb : τ_in.hasBorrows with
      | false => rfl
      | true => rw [hb, hflat_in] at hnm; simp at hnm
    simp [Ty.flatMut, hnb]

mutual
private theorem llbcTy_hasMutBorrowsIn_false_of_hasBorrows_false (R : List RegionVar)
    (τ : LLBC.Ty) : τ.hasBorrows = Bool.false → τ.hasMutBorrowsIn R = Bool.false :=
  match τ with
  | .bool | .int | .unit | .rawPtr _ => fun _ => rfl
  | .pair τ₀ τ₁ | .sum τ₀ τ₁ => fun h => by
    simp only [LLBC.Ty.hasBorrows, Bool.or_eq_false_iff] at h
    simp [LLBC.Ty.hasMutBorrowsIn,
      llbcTy_hasMutBorrowsIn_false_of_hasBorrows_false R τ₀ h.1,
      llbcTy_hasMutBorrowsIn_false_of_hasBorrows_false R τ₁ h.2]
  | .unsafeCell τ₀ => fun h =>
    llbcTy_hasMutBorrowsIn_false_of_hasBorrows_false R τ₀ h
  | .ref _ _ | .refMut _ _ => fun h => by simp [LLBC.Ty.hasBorrows] at h
  | .adt (.mk _ args _ _ _ rs _) => fun h => by
    dsimp only [LLBC.Ty.hasBorrows, LLBC.AdtSpec.hasBorrows] at h
    rw [Bool.or_eq_false_iff] at h
    dsimp only [LLBC.Ty.hasMutBorrowsIn, LLBC.AdtSpec.hasMutBorrowsIn]
    cases rs with
    | nil =>
      simp [llbcTyList_hasMutBorrowsIn_false_of_hasBorrows_false R args h.2]
    | cons _ _ =>
      have hne := h.1
      simp at hne

private theorem llbcTyList_hasMutBorrowsIn_false_of_hasBorrows_false (R : List RegionVar)
    (τs : LLBC.TyList) : τs.hasBorrows = Bool.false → τs.hasMutBorrowsIn R = Bool.false :=
  match τs with
  | .nil => fun _ => rfl
  | .cons hd tl => fun h => by
    simp only [LLBC.TyList.hasBorrows, Bool.or_eq_false_iff] at h
    simp [LLBC.TyList.hasMutBorrowsIn,
      llbcTy_hasMutBorrowsIn_false_of_hasBorrows_false R hd h.1,
      llbcTyList_hasMutBorrowsIn_false_of_hasBorrows_false R tl h.2]
end

omit hlc [LLBC.Iris.LLBCGS hlc GF] Eff [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] in
private theorem ty_hasMutBorrows_false_of_hasBorrows_false :
    ∀ {τ : Ty}, τ.hasBorrows = Bool.false → τ.hasMutBorrows = Bool.false := by
  intro τ h
  induction τ with
  | bool | int | unit | rawPtr _ => rfl
  | pair _ _ ih₀ ih₁ | sum _ _ ih₀ ih₁ =>
    simp only [Ty.hasBorrows, Bool.or_eq_false_iff] at h
    simp [Ty.hasMutBorrows, ih₀ h.1, ih₁ h.2]
  | unsafeCell _ ih => exact ih h
  | ref _ _ | refMut _ _ => simp [Ty.hasBorrows] at h
  | adt s =>
    dsimp only [Ty.hasBorrows] at h
    rw [LLBC.AdtSpec.hasBorrows_eq, Bool.or_eq_false_iff] at h
    dsimp only [Ty.hasMutBorrows]
    rw [LLBC.AdtSpec.hasMutBorrowsIn_eq]
    cases hrs : s.regionArgs with
    | nil =>
      simp [llbcTyList_hasMutBorrowsIn_false_of_hasBorrows_false _ s.typeArgs h.2]
    | cons _ _ =>
      have hne := h.1
      simp [hrs] at hne

omit hlc [LLBC.Iris.LLBCGS hlc GF] Eff [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] in
private theorem tyMatchesLLBCDag_to_llbc_of_hasMutBorrows_false :
    ∀ {τ : Ty} {v_llbc : LLBC.Val} {hv : DataVal},
      τ.hasMutBorrows = Bool.false → TyMatchesLLBCDag τ v_llbc hv → TyMatchesLLBC τ v_llbc hv
  | _, _, _, _, .plain hnb hp => .plain hnb hp
  | .pair _ _, _, _, hnm, .pair h0 h1 => by
    simp only [Ty.hasMutBorrows, Bool.or_eq_false_iff] at hnm
    exact .pair (tyMatchesLLBCDag_to_llbc_of_hasMutBorrows_false hnm.1 h0)
      (tyMatchesLLBCDag_to_llbc_of_hasMutBorrows_false hnm.2 h1)
  | .sum _ _, _, _, hnm, .left h0 hsz => by
    simp only [Ty.hasMutBorrows, Bool.or_eq_false_iff] at hnm
    exact .left (tyMatchesLLBCDag_to_llbc_of_hasMutBorrows_false hnm.1 h0) hsz
  | .sum _ _, _, _, hnm, .right h1 hsz => by
    simp only [Ty.hasMutBorrows, Bool.or_eq_false_iff] at hnm
    exact .right (tyMatchesLLBCDag_to_llbc_of_hasMutBorrows_false hnm.2 h1) hsz
  | .refMut _ _, _, _, hnm, .mut _ _
  | .refMut _ _, _, _, hnm, .mutProj _ _ _ => by simp [Ty.hasMutBorrows] at hnm
  | _, _, _, _, .shr hnb => .shr hnb
  | _, _, _, _, .shrProj hbor hflat hdt => .shrProj hbor hflat hdt
  | _, _, _, _, .adt hbor heq hmv hlen => .adt hbor heq hmv hlen

omit hlc [LLBC.Iris.LLBCGS hlc GF] Eff [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] in
private theorem tyMatchesLLBCDag_to_llbc_of_noNestedMutInSum :
    ∀ {τ : Ty} {v_llbc : LLBC.Val} {hv : DataVal},
      τ.noNestedMutInSum = Bool.true → TyMatchesLLBCDag τ v_llbc hv → TyMatchesLLBC τ v_llbc hv
  | _, _, _, _, .plain hnb hp => .plain hnb hp
  | .pair _ _, _, _, hns, .pair h0 h1 => by
    simp only [Ty.noNestedMutInSum, Bool.and_eq_true] at hns
    exact .pair (tyMatchesLLBCDag_to_llbc_of_noNestedMutInSum hns.1 h0)
      (tyMatchesLLBCDag_to_llbc_of_noNestedMutInSum hns.2 h1)
  | _, _, _, _, .mut hnb hp => .mut hnb hp
  | _, _, _, _, .shr hnb => .shr hnb
  | .sum _ _, _, _, hns, .left h0 hsz => by
    simp only [Ty.noNestedMutInSum, Bool.and_eq_true, Bool.not_eq_true'] at hns
    exact .left (tyMatchesLLBCDag_to_llbc_of_hasMutBorrows_false hns.1.2 h0) hsz
  | .sum _ _, _, _, hns, .right h1 hsz => by
    simp only [Ty.noNestedMutInSum, Bool.and_eq_true, Bool.not_eq_true'] at hns
    exact .right (tyMatchesLLBCDag_to_llbc_of_hasMutBorrows_false hns.2 h1) hsz
  | _, _, _, _, .adt hbor heq hmv hlen => .adt hbor heq hmv hlen
  | .refMut _ _, _, _, hns, .mutProj hbor hshape hown => by
    simp only [Ty.noNestedMutInSum, Bool.and_eq_true, Bool.not_eq_true'] at hns
    exact .mutProj hbor
      (flatMut_of_noNestedMutInSum_of_not_hasNestedMut hns.2 hns.1 hshape) hown
  | _, _, _, _, .shrProj hbor hflat hdt => .shrProj hbor hflat hdt

omit hlc [LLBC.Iris.LLBCGS hlc GF] Eff [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] in
private theorem collectNestedOuterRegionsDag_eq_nil_of_hasMutBorrows_false (ρ : RegionVar) :
    ∀ {τ : Ty}, τ.hasMutBorrows = Bool.false → τ.collectNestedOuterRegionsDag ρ = [] := by
  intro τ
  induction τ with
  | bool | int | unit | rawPtr _ | adt _ => intro _; rfl
  | pair _ _ ih₀ ih₁ | sum _ _ ih₀ ih₁ =>
    intro h; simp only [Ty.hasMutBorrows, Bool.or_eq_false_iff] at h
    simp [Ty.collectNestedOuterRegionsDag, ih₀ h.1, ih₁ h.2]
  | ref _ _ ih | unsafeCell _ ih =>
    intro h; exact ih h
  | refMut _ _ => intro h; simp [Ty.hasMutBorrows] at h

omit hlc [LLBC.Iris.LLBCGS hlc GF] Eff [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] in
private theorem collectNestedOuterRegions_eq_nil_of_hasMutBorrows_false (ρ : RegionVar) :
    ∀ {τ : Ty}, τ.hasMutBorrows = Bool.false → τ.collectNestedOuterRegions ρ = [] := by
  intro τ
  induction τ with
  | bool | int | unit | rawPtr _ | adt _ => intro _; rfl
  | pair _ _ ih₀ ih₁ | sum _ _ ih₀ ih₁ =>
    intro h; simp only [Ty.hasMutBorrows, Bool.or_eq_false_iff] at h
    simp [Ty.collectNestedOuterRegions, ih₀ h.1, ih₁ h.2]
  | ref _ _ ih | unsafeCell _ ih =>
    intro h; exact ih h
  | refMut _ _ => intro h; simp [Ty.hasMutBorrows] at h

omit hlc [LLBC.Iris.LLBCGS hlc GF] Eff [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] in
private theorem collectNestedOuterRegionsDag_eq_nil_of_flatMut (ρ : RegionVar) :
    ∀ {τ : Ty}, τ.flatMut = Bool.true → τ.collectNestedOuterRegionsDag ρ = [] := by
  intro τ
  induction τ with
  | bool | int | unit | rawPtr _ | adt _ => intro _; rfl
  | pair _ _ ih₀ ih₁ | sum _ _ ih₀ ih₁ =>
    intro h; simp only [Ty.flatMut, Bool.and_eq_true] at h
    simp [Ty.collectNestedOuterRegionsDag, ih₀ h.1, ih₁ h.2]
  | ref _ _ ih => intro h; exact ih h
  | unsafeCell _ =>
    intro h; simp only [Ty.flatMut, Bool.not_eq_true'] at h
    exact collectNestedOuterRegionsDag_eq_nil_of_hasMutBorrows_false ρ
      (ty_hasMutBorrows_false_of_hasBorrows_false h)
  | refMut _ _ ih =>
    intro h; simp only [Ty.flatMut, Bool.not_eq_true'] at h
    simp only [Ty.collectNestedOuterRegionsDag, h, Bool.false_and, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
    exact ih (Ty.flatMut_of_hasBorrows_false h)

omit hlc [LLBC.Iris.LLBCGS hlc GF] Eff [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] in
private theorem collectNestedOuterRegions_eq_nil_of_flatMut (ρ : RegionVar) :
    ∀ {τ : Ty}, τ.flatMut = Bool.true → τ.collectNestedOuterRegions ρ = [] := by
  intro τ
  induction τ with
  | bool | int | unit | rawPtr _ | adt _ => intro _; rfl
  | pair _ _ ih₀ ih₁ | sum _ _ ih₀ ih₁ =>
    intro h; simp only [Ty.flatMut, Bool.and_eq_true] at h
    simp [Ty.collectNestedOuterRegions, ih₀ h.1, ih₁ h.2]
  | ref _ _ ih => intro h; exact ih h
  | unsafeCell _ =>
    intro h; simp only [Ty.flatMut, Bool.not_eq_true'] at h
    exact collectNestedOuterRegions_eq_nil_of_hasMutBorrows_false ρ
      (ty_hasMutBorrows_false_of_hasBorrows_false h)
  | refMut _ _ ih =>
    intro h; simp only [Ty.flatMut, Bool.not_eq_true'] at h
    simp only [Ty.collectNestedOuterRegions, h, Bool.false_and, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
    exact ih (Ty.flatMut_of_hasBorrows_false h)

omit hlc [LLBC.Iris.LLBCGS hlc GF] Eff [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] in
private theorem collectNestedOuterRegionsDag_eq_of_tyMatchesLLBC (ρ : RegionVar) :
    ∀ {τ : Ty} {v_llbc : LLBC.Val} {hv : DataVal},
      τ.noNestedMutInSum = Bool.true → TyMatchesLLBC τ v_llbc hv →
      τ.collectNestedOuterRegionsDag ρ = τ.collectNestedOuterRegions ρ
  | τ₀, _, _, _, .plain hnb _ => by
    rw [collectNestedOuterRegionsDag_eq_nil_of_hasMutBorrows_false ρ (ty_hasMutBorrows_false_of_hasBorrows_false hnb),
      collectNestedOuterRegions_eq_nil_of_hasMutBorrows_false ρ (ty_hasMutBorrows_false_of_hasBorrows_false hnb)]
  | .pair _ _, _, _, hns, .pair h0 h1 => by
    simp only [Ty.noNestedMutInSum, Bool.and_eq_true] at hns
    simp [Ty.collectNestedOuterRegionsDag, Ty.collectNestedOuterRegions,
      collectNestedOuterRegionsDag_eq_of_tyMatchesLLBC ρ hns.1 h0,
      collectNestedOuterRegionsDag_eq_of_tyMatchesLLBC ρ hns.2 h1]
  | .refMut ρ' τ_in, _, _, _, .mut hnb _ => by
    simp [Ty.collectNestedOuterRegionsDag, Ty.collectNestedOuterRegions, hnb,
      collectNestedOuterRegionsDag_eq_nil_of_hasMutBorrows_false ρ (ty_hasMutBorrows_false_of_hasBorrows_false hnb),
      collectNestedOuterRegions_eq_nil_of_hasMutBorrows_false ρ (ty_hasMutBorrows_false_of_hasBorrows_false hnb)]
  | .ref _ τ_in, _, _, _, .shr hnb => by
    dsimp only [Ty.collectNestedOuterRegionsDag, Ty.collectNestedOuterRegions]
    rw [collectNestedOuterRegionsDag_eq_nil_of_hasMutBorrows_false ρ (ty_hasMutBorrows_false_of_hasBorrows_false hnb),
      collectNestedOuterRegions_eq_nil_of_hasMutBorrows_false ρ (ty_hasMutBorrows_false_of_hasBorrows_false hnb)]
  | .sum τ₀ τ₁, _, _, hns, .left _ _ | .sum τ₀ τ₁, _, _, hns, .right _ _ => by
    simp only [Ty.noNestedMutInSum, Bool.and_eq_true, Bool.not_eq_true'] at hns
    simp [Ty.collectNestedOuterRegionsDag, Ty.collectNestedOuterRegions,
      collectNestedOuterRegionsDag_eq_nil_of_hasMutBorrows_false ρ hns.1.2,
      collectNestedOuterRegionsDag_eq_nil_of_hasMutBorrows_false ρ hns.2,
      collectNestedOuterRegions_eq_nil_of_hasMutBorrows_false ρ hns.1.2,
      collectNestedOuterRegions_eq_nil_of_hasMutBorrows_false ρ hns.2]
  | .adt _, _, _, _, .adt _ _ _ _ => rfl
  | .refMut ρ' τ_in, _, _, _, .mutProj hbor hflat _ => by
    dsimp only [Ty.collectNestedOuterRegionsDag, Ty.collectNestedOuterRegions]
    rw [collectNestedOuterRegionsDag_eq_nil_of_flatMut ρ hflat,
      collectNestedOuterRegions_eq_nil_of_flatMut ρ hflat,
      hbor, hflat, Ty.flatMut_imp_nestedMutShapeOk hflat]
  | .ref _ τ_in, _, _, _, .shrProj _ hflat _ => by
    dsimp only [Ty.collectNestedOuterRegionsDag, Ty.collectNestedOuterRegions]
    rw [collectNestedOuterRegionsDag_eq_nil_of_flatMut ρ hflat,
      collectNestedOuterRegions_eq_nil_of_flatMut ρ hflat]

omit hlc [LLBC.Iris.LLBCGS hlc GF] Eff [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] in
private theorem llbcShrLeaves_eq_nil_of_hasRef_false_p2 :
    ∀ {τ : Ty} {v : LLBC.Val} {hv : DataVal}, τ.hasRef = Bool.false → llbcShrLeaves τ v hv = [] := by
  intro τ
  induction τ with
  | bool | int | unit | rawPtr _ | unsafeCell _ | adt _ => intro v hv _; cases v <;> cases hv <;> rfl
  | ref _ _ => intro _ _ h; simp [Ty.hasRef] at h
  | pair _ _ ih₀ ih₁ =>
    intro v hv h; simp only [Ty.hasRef, Bool.or_eq_false_iff] at h
    cases v <;> cases hv <;> try rfl
    simp [llbcShrLeaves, ih₀ h.1, ih₁ h.2]
  | sum _ _ ih₀ ih₁ =>
    intro v hv h; simp only [Ty.hasRef, Bool.or_eq_false_iff] at h
    cases v <;> cases hv <;> try rfl
    · exact ih₀ h.1
    · exact ih₁ h.2
  | refMut _ _ =>
    intro v hv h; dsimp only [Ty.hasRef] at h
    cases v <;> simp [llbcShrLeaves, h]

omit hlc [LLBC.Iris.LLBCGS hlc GF] Eff [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] in
private theorem llbcShrLeavesNested_eq_of_tyMatchesLLBC :
    ∀ {τ : Ty} {v_llbc : LLBC.Val} {hv : DataVal},
      TyMatchesLLBC τ v_llbc hv → llbcShrLeavesNested τ v_llbc hv = llbcShrLeavesDag τ v_llbc hv
  | _, _, _, .plain hnb _ => by
    rw [llbcShrLeavesNested_eq_nil_of_hasBorrows_false hnb, llbcShrLeavesDag_eq_llbcShrLeaves,
      llbcShrLeaves_eq_nil_of_hasRef_false_p2 (Ty.hasRef_eq_false_of_hasBorrows_false hnb)]
  | .pair _ _, _, _, .pair h0 h1 => by
    simp [llbcShrLeavesNested, llbcShrLeavesDag,
      llbcShrLeavesNested_eq_of_tyMatchesLLBC h0,
      llbcShrLeavesNested_eq_of_tyMatchesLLBC h1]
  | .sum _ _, _, _, .left h0 _ => by
    simp [llbcShrLeavesNested, llbcShrLeavesDag, llbcShrLeavesNested_eq_of_tyMatchesLLBC h0]
  | .sum _ _, _, _, .right h1 _ => by
    simp [llbcShrLeavesNested, llbcShrLeavesDag, llbcShrLeavesNested_eq_of_tyMatchesLLBC h1]
  | .ref _ _, _, _, .shr _ | .ref _ _, _, _, .shrProj _ _ _ => rfl
  | .adt _, _, _, .adt _ _ _ _ => rfl
  | .refMut _ τ_in, _, _, .mut hnb _ => by
    simp [llbcShrLeavesNested, llbcShrLeavesDag, hnb, Ty.hasRef_eq_false_of_hasBorrows_false hnb]
  | .refMut _ τ_in, _, _, .mutProj hbor hflat _ => by
    rw [llbcShrLeavesDag_eq_llbcShrLeaves]
    simp only [llbcShrLeavesNested, llbcShrLeaves, hbor, hflat, Bool.and_self, ↓reduceIte]
    cases hr : τ_in.hasRef
    · simp [llbcShrLeaves_eq_nil_of_hasRef_false_p2 hr]
    · simp

omit hlc [LLBC.Iris.LLBCGS hlc GF] Eff [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] in
private theorem dagExtractors_eq_nested_of_tyMatchesLLBC (r : RegionVar) :
    ∀ {τ : Ty} {v_llbc : LLBC.Val} {hv : DataVal},
      TyMatchesLLBC τ v_llbc hv →
      llbcDagPendingLoansAt r τ v_llbc = llbcNestedPendingLoansAt r τ v_llbc ∧
      llbcDagParamMutSlotsAt r τ v_llbc = llbcNestedParamMutSlotsAt r τ v_llbc ∧
      llbcDagAdtShrSlotsAt r τ v_llbc = llbcNestedAdtShrSlotsAt r τ v_llbc
  | τ₀, _, _, .plain hnb _ => by
    clear ‹OwnPlainValTy _ _ _›
    induction τ₀ generalizing ‹LLBC.Val› with
    | bool | int | unit | rawPtr _ | unsafeCell _ | adt _ | sum _ _ =>
      cases ‹LLBC.Val› <;> simp [llbcDagPendingLoansAt, llbcNestedPendingLoansAt,
        llbcDagParamMutSlotsAt, llbcNestedParamMutSlotsAt,
        llbcDagAdtShrSlotsAt, llbcNestedAdtShrSlotsAt]
    | ref _ _ | refMut _ _ => simp [Ty.hasBorrows] at hnb
    | pair _ _ ih₀ ih₁ =>
      simp only [Ty.hasBorrows, Bool.or_eq_false_iff] at hnb
      cases ‹LLBC.Val› with
      | pair a b =>
        have h0 := ih₀ a hnb.1
        have h1 := ih₁ b hnb.2
        simp [llbcDagPendingLoansAt, llbcNestedPendingLoansAt,
          llbcDagParamMutSlotsAt, llbcNestedParamMutSlotsAt,
          llbcDagAdtShrSlotsAt, llbcNestedAdtShrSlotsAt, h0, h1]
      | _ =>
        simp [llbcDagPendingLoansAt, llbcNestedPendingLoansAt,
          llbcDagParamMutSlotsAt, llbcNestedParamMutSlotsAt,
          llbcDagAdtShrSlotsAt, llbcNestedAdtShrSlotsAt]
  | .pair _ _, _, _, .pair h0 h1 => by
    have i0 := dagExtractors_eq_nested_of_tyMatchesLLBC r h0
    have i1 := dagExtractors_eq_nested_of_tyMatchesLLBC r h1
    simp [llbcDagPendingLoansAt, llbcNestedPendingLoansAt,
      llbcDagParamMutSlotsAt, llbcNestedParamMutSlotsAt,
      llbcDagAdtShrSlotsAt, llbcNestedAdtShrSlotsAt, i0, i1]
  | .refMut _ _, _, _, .mut hnb _ => by
    simp [llbcDagPendingLoansAt, llbcNestedPendingLoansAt,
      llbcDagParamMutSlotsAt, llbcNestedParamMutSlotsAt,
      llbcDagAdtShrSlotsAt, llbcNestedAdtShrSlotsAt, hnb]
  | .refMut _ _, _, _, .mutProj hbor hflat _ => by
    simp [llbcDagPendingLoansAt, llbcNestedPendingLoansAt,
      llbcDagParamMutSlotsAt, llbcNestedParamMutSlotsAt,
      llbcDagAdtShrSlotsAt, llbcNestedAdtShrSlotsAt, hbor, hflat,
      Ty.flatMut_imp_nestedMutShapeOk hflat, giveBackDataTyDag?]
  | .ref _ _, _, _, .shr _ | .ref _ _, _, _, .shrProj _ _ _
  | .sum _ _, _, _, .left _ _ | .sum _ _, _, _, .right _ _
  | .adt _, _, _, .adt _ _ _ _ => by
    simp [llbcDagPendingLoansAt, llbcNestedPendingLoansAt,
      llbcDagParamMutSlotsAt, llbcNestedParamMutSlotsAt,
      llbcDagAdtShrSlotsAt, llbcNestedAdtShrSlotsAt]

omit hlc [LLBC.Iris.LLBCGS hlc GF] Eff [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] in
private theorem nestedMutInnerDataTysForOuterDag_eq_of_tyMatchesLLBC (ρ_out ρ_in : RegionVar) :
    ∀ {τ : Ty} {v_llbc : LLBC.Val} {hv : DataVal},
      τ.noNestedMutInSum = Bool.true → TyMatchesLLBC τ v_llbc hv →
      τ.nestedMutInnerDataTysForOuterDag ρ_out ρ_in = τ.nestedMutInnerDataTysForOuter ρ_out ρ_in
  | τ₀, _, _, hns, .plain hnb _ => by
    clear hns ‹OwnPlainValTy _ _ _›
    induction τ₀ with
    | bool | int | unit | rawPtr _ | unsafeCell _ | adt _ | sum _ _ => rfl
    | ref _ _ | refMut _ _ => simp [Ty.hasBorrows] at hnb
    | pair _ _ ih₀ ih₁ =>
      simp only [Ty.hasBorrows, Bool.or_eq_false_iff] at hnb
      simp [Ty.nestedMutInnerDataTysForOuterDag, Ty.nestedMutInnerDataTysForOuter,
        ih₀ hnb.1, ih₁ hnb.2]
  | .pair _ _, _, _, hns, .pair h0 h1 => by
    simp only [Ty.noNestedMutInSum, Bool.and_eq_true] at hns
    simp [Ty.nestedMutInnerDataTysForOuterDag, Ty.nestedMutInnerDataTysForOuter,
      nestedMutInnerDataTysForOuterDag_eq_of_tyMatchesLLBC ρ_out ρ_in hns.1 h0,
      nestedMutInnerDataTysForOuterDag_eq_of_tyMatchesLLBC ρ_out ρ_in hns.2 h1]
  | .refMut _ _, _, _, _, .mut hnb _ => by
    simp [Ty.nestedMutInnerDataTysForOuterDag, Ty.nestedMutInnerDataTysForOuter, hnb]
  | .refMut _ _, _, _, _, .mutProj hbor hflat _ => by
    simp [Ty.nestedMutInnerDataTysForOuterDag, Ty.nestedMutInnerDataTysForOuter,
      hbor, hflat, Ty.flatMut_imp_nestedMutShapeOk hflat, giveBackDataTyDag?]
  | .ref _ _, _, _, _, .shr _ | .ref _ _, _, _, _, .shrProj _ _ _
  | .sum _ _, _, _, _, .left _ _ | .sum _ _, _, _, _, .right _ _
  | .adt _, _, _, _, .adt _ _ _ _ => rfl

private theorem concretePendingProjShrInputs_dag_eq
    (γt : LLBC.ThreadId) (resBor : LLBC.Loan → LLBC.Val → ShrList → IProp GF) (r : RegionVar) :
    ∀ xs, concreteDagPendingProjShrInputs γt resBor r xs =
      concretePendingProjShrInputs γt resBor r xs
  | [] => rfl
  | (ℓ, τ) :: rest => by
    simp only [concreteDagPendingProjShrInputs, concretePendingProjShrInputs,
      mkConcreteDagResCtx, mkConcreteResCtx]
    congr 1
    exact concretePendingProjShrInputs_dag_eq γt resBor r rest

private theorem concretePendingProjShrOutputs_dag_eq
    (γt : LLBC.ThreadId) (E : CoPset) (resLoan : LLBC.Loan → LLBC.Val → ShrList → DataVal → IProp GF)
    (r : RegionVar) :
    ∀ xs, concreteDagPendingProjShrOutputs γt E resLoan r xs =
      concretePendingProjShrOutputs γt E resLoan r xs
  | [] => rfl
  | (ℓ, τ) :: rest => by
    simp only [concreteDagPendingProjShrOutputs, concretePendingProjShrOutputs,
      mkConcreteDagResCtx, mkConcreteResCtx]
    congr 1
    exact concretePendingProjShrOutputs_dag_eq γt E resLoan r rest

private theorem concretePendingProjInputs_dag_eq
    (γt : LLBC.ThreadId) (resBor : LLBC.Loan → LLBC.Val → ShrList → IProp GF) (r : RegionVar) :
    ∀ xs hvs, concreteDagPendingProjInputs γt resBor r xs hvs =
      concretePendingProjInputs γt resBor r xs hvs
  | [], [] => rfl
  | [], _ :: _ => rfl
  | (ℓ, τ) :: rest, hvs => by
    dsimp only [concreteDagPendingProjInputs, concretePendingProjInputs, giveBackDataTyDag?]
    cases giveBackDataTy? [r] τ with
    | none =>
      dsimp only [mkConcreteDagResCtx, mkConcreteResCtx]
      congr 1
      exact concretePendingProjInputs_dag_eq γt resBor r rest hvs
    | some _ =>
      cases hvs with
      | nil => rfl
      | cons hv hvs' =>
        dsimp only [mkConcreteDagResCtx, mkConcreteResCtx]
        congr 1
        exact concretePendingProjInputs_dag_eq γt resBor r rest hvs'

private theorem concretePendingProjOutputs_dag_eq
    (γt : LLBC.ThreadId) (E : CoPset) (resLoan : LLBC.Loan → LLBC.Val → ShrList → DataVal → IProp GF)
    (r : RegionVar) :
    ∀ chvs xs rhvs, concreteDagPendingProjOutputs γt E resLoan r chvs xs rhvs =
      concretePendingProjOutputs γt E resLoan r chvs xs rhvs
  | [], [], [] => rfl
  | [], [], _ :: _ => rfl
  | _ :: _, [], _ => rfl
  | [], (ℓ, τ) :: rest, rhvs => by
    simp only [concreteDagPendingProjOutputs, concretePendingProjOutputs, giveBackDataTyDag?]
    cases giveBackDataTy? [r] τ with
    | none =>
      dsimp only [mkConcreteDagResCtx, mkConcreteResCtx]
      congr 1
      exact concretePendingProjOutputs_dag_eq γt E resLoan r [] rest rhvs
    | some _ => rfl
  | chv :: chvs', (ℓ, τ) :: rest, [] => by
    simp only [concreteDagPendingProjOutputs, concretePendingProjOutputs, giveBackDataTyDag?]
    cases giveBackDataTy? [r] τ with
    | none =>
      dsimp only [mkConcreteDagResCtx, mkConcreteResCtx]
      congr 1
      exact concretePendingProjOutputs_dag_eq γt E resLoan r (chv :: chvs') rest []
    | some _ => rfl
  | chv :: chvs', (ℓ, τ) :: rest, rhv :: rhvs' => by
    simp only [concreteDagPendingProjOutputs, concretePendingProjOutputs, giveBackDataTyDag?]
    cases giveBackDataTy? [r] τ with
    | none =>
      dsimp only [mkConcreteDagResCtx, mkConcreteResCtx]
      congr 1
      exact concretePendingProjOutputs_dag_eq γt E resLoan r (chv :: chvs') rest (rhv :: rhvs')
    | some _ =>
      dsimp only [mkConcreteDagResCtx, mkConcreteResCtx]
      congr 1
      exact concretePendingProjOutputs_dag_eq γt E resLoan r chvs' rest rhvs'

omit hlc [LLBC.Iris.LLBCGS hlc GF] Eff [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] in
private theorem isNestedMutSlot_false_of_noNestedMutUnderRegion_loans (r : RegionVar) :
    ∀ {τ : Ty} {v : LLBC.Val},
      τ.noNestedMutUnderRegion r = Bool.true →
      ∀ p ∈ llbcLoansAt r τ v, isNestedMutSlot p.2 = Bool.false
  | .pair τ₀ τ₁, v, hclean, p, hp => by
    cases v with
    | pair v₀ v₁ =>
      simp only [Ty.noNestedMutUnderRegion, Bool.and_eq_true] at hclean
      simp only [llbcLoansAt, List.mem_append] at hp
      rcases hp with h0 | h1
      · exact isNestedMutSlot_false_of_noNestedMutUnderRegion_loans r hclean.1 p h0
      · exact isNestedMutSlot_false_of_noNestedMutUnderRegion_loans r hclean.2 p h1
    | _ => simp [llbcLoansAt] at hp
  | .refMut ρ' τ_in, v, hclean, p, hp => by
    cases v with
    | borrowMut ℓ_pl _ =>
      dsimp only [llbcLoansAt] at hp
      dsimp only [Ty.noNestedMutUnderRegion] at hclean
      cases heq : (ρ' == r) with
      | false => simp [heq] at hp
      | true =>
        simp only [heq, ↓reduceIte, Bool.not_eq_true'] at hclean
        simp only [heq, ↓reduceIte, List.mem_singleton] at hp
        subst hp
        exact hclean
    | _ => simp [llbcLoansAt] at hp
  | .bool, _, _, _, hp | .int, _, _, _, hp | .unit, _, _, _, hp | .rawPtr _, _, _, _, hp
  | .sum _ _, _, _, _, hp | .ref _ _, _, _, _, hp | .unsafeCell _, _, _, _, hp
  | .adt _, _, _, _, hp => by
    simp [llbcLoansAt] at hp

omit hlc [LLBC.Iris.LLBCGS hlc GF] Eff [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] in
private theorem isNestedMutSlot_false_of_noNestedMutUnderRegion_borrows (r : RegionVar) :
    ∀ {τ : Ty} {v : LLBC.Val},
      τ.noNestedMutUnderRegion r = Bool.true →
      ∀ p ∈ llbcBorrowsOutAtNested r τ v, isNestedMutSlot p.2 = Bool.false
  | .pair τ₀ τ₁, v, hclean, p, hp => by
    cases v with
    | pair v₀ v₁ =>
      simp only [Ty.noNestedMutUnderRegion, Bool.and_eq_true] at hclean
      simp only [llbcBorrowsOutAtNested, List.mem_append] at hp
      rcases hp with h0 | h1
      · exact isNestedMutSlot_false_of_noNestedMutUnderRegion_borrows r hclean.1 p h0
      · exact isNestedMutSlot_false_of_noNestedMutUnderRegion_borrows r hclean.2 p h1
    | _ => simp [llbcBorrowsOutAtNested] at hp
  | .refMut ρ' τ_in, v, hclean, p, hp => by
    cases v with
    | borrowMut ℓ_pl _ =>
      dsimp only [llbcBorrowsOutAtNested] at hp
      dsimp only [Ty.noNestedMutUnderRegion] at hclean
      cases heq : (ρ' == r) with
      | false => simp [heq] at hp
      | true =>
        simp only [heq, ↓reduceIte, Bool.not_eq_true'] at hclean
        simp only [heq, ↓reduceIte, List.mem_singleton] at hp
        subst hp
        exact hclean
    | _ => simp [llbcBorrowsOutAtNested] at hp
  | .bool, _, _, _, hp | .int, _, _, _, hp | .unit, _, _, _, hp | .rawPtr _, _, _, _, hp
  | .sum _ _, _, _, _, hp | .ref _ _, _, _, _, hp | .unsafeCell _, _, _, _, hp
  | .adt _, _, _, _, hp => by
    simp [llbcBorrowsOutAtNested] at hp

omit hlc [LLBC.Iris.LLBCGS hlc GF] Eff [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] in
private theorem isNestedMutSlot_false_of_noNestedMutUnderRegion_borrowsList (r : RegionVar) :
    ∀ {ps : List (Var × Ty)} {vs : List LLBC.Val},
      (∀ τ ∈ ps.map Prod.snd, τ.noNestedMutUnderRegion r = Bool.true) →
      ∀ p ∈ llbcBorrowsOutListAtNested r ps vs, isNestedMutSlot p.2 = Bool.false
  | [], _, _, _, hp => by simp [llbcBorrowsOutListAtNested] at hp
  | _ :: _, [], _, _, hp => by simp [llbcBorrowsOutListAtNested] at hp
  | (_, τ) :: ps, v :: vs, hclean, p, hp => by
    simp only [llbcBorrowsOutListAtNested, List.mem_append] at hp
    rcases hp with h0 | h1
    · exact isNestedMutSlot_false_of_noNestedMutUnderRegion_borrows r
        (hclean τ (by simp)) p h0
    · exact isNestedMutSlot_false_of_noNestedMutUnderRegion_borrowsList r
        (fun τ' hτ' => hclean τ' (by simp [hτ'])) p h1

private theorem absMutLoanInputsNested_elim_no_nested (γt : LLBC.ThreadId) (L : LLBCSharp.Loan → LLBC.Loan) :
    ∀ (loans : List (LLBCSharp.Loan × LLBCSharp.Ty)) (hvs : List DataVal)
      (nestedIns : List (LLBC.Val × ShrList)),
      (∀ p ∈ loans, isNestedMutSlot p.2 = Bool.false) →
      absMutLoanInputsNested (GF := GF) γt L loans hvs nestedIns ⊢
        ⌜nestedIns = [] ∧ hvs.length = loans.length⌝ ∗ absMutLoanInputs (GF := GF) γt L loans hvs
  | [], [], [], _ => by
    dsimp only [absMutLoanInputsNested, absMutLoanInputs]
    iintro H
    isplitl []
    · ipureintro; exact ⟨rfl, rfl⟩
    · iexact H
  | [], [], _ :: _, _ | [], _ :: _, _, _ | _ :: _, [], _, _ => by
    dsimp only [absMutLoanInputsNested]
    iintro %hf
    exact False.elim hf
  | (ℓ, τ) :: rest, hv :: hvs, nestedIns, hno => by
    have hτ : isNestedMutSlot τ = Bool.false := hno (ℓ, τ) (by simp)
    dsimp only [absMutLoanInputsNested, absMutLoanInputs]
    rw [hτ]
    simp only [Bool.false_eq_true, ↓reduceIte]
    iintro ⟨Hhead, Htail⟩
    icases (absMutLoanInputsNested_elim_no_nested γt L rest hvs nestedIns
      (fun p hp => hno p (by simp [hp]))) $$ Htail with ⟨⟨%hnil, %hlen⟩, Htail'⟩
    isplitl []
    · ipureintro; exact ⟨hnil, by simp [hlen]⟩
    · iframe Hhead Htail'

private theorem absNestedLoanResiduals_emp_of_no_nested (ctx : NestedResCtx GF) :
    ∀ (loans : List (LLBCSharp.Loan × LLBCSharp.Ty)) (hvs : List DataVal),
      (∀ p ∈ loans, isNestedMutSlot p.2 = Bool.false) →
      hvs.length = loans.length →
      (emp : IProp GF) ⊢ absNestedLoanResiduals (GF := GF) ctx loans hvs []
  | [], [], _, _ => .rfl
  | (ℓ, τ) :: rest, hv :: hvs, hno, hlen => by
    have hτ : isNestedMutSlot τ = Bool.false := hno (ℓ, τ) (by simp)
    dsimp only [absNestedLoanResiduals]
    rw [hτ]
    simp only [Bool.false_eq_true, ↓reduceIte]
    exact absNestedLoanResiduals_emp_of_no_nested ctx rest hvs
      (fun p hp => hno p (by simp [hp])) (by simpa using hlen)
  | [], _ :: _, _, hlen | _ :: _, [], _, hlen => by simp at hlen

private theorem concreteAbsMutOutputs_to_dag (γt : LLBC.ThreadId)
    (resBor : LLBC.Loan → LLBC.Val → ShrList → IProp GF) :
    ∀ (borrows : List (LLBC.Loan × LLBCSharp.Ty)) (hvs : List DataVal),
      (∀ p ∈ borrows, isNestedMutSlot p.2 = Bool.false) →
      concreteAbsMutOutputs (GF := GF) γt borrows hvs ⊢
        concreteAbsMutOutputsDag (GF := GF) γt resBor borrows hvs
  | [], [], _ => .rfl
  | (ℓ, τ) :: rest, hv :: hvs, hno => by
    have hτ : isNestedMutSlot τ = Bool.false := hno (ℓ, τ) (by simp)
    dsimp only [concreteAbsMutOutputs, concreteAbsMutOutputsDag]
    rw [hτ]
    simp only [Bool.false_eq_true, ↓reduceIte]
    exact BI.sep_mono .rfl (concreteAbsMutOutputs_to_dag γt resBor rest hvs
      (fun p hp => hno p (by simp [hp])))
  | [], _ :: _, _ | _ :: _, [], _ => .rfl

private theorem concreteAbsMutOutputsNested_eq_dag (γt : LLBC.ThreadId)
    (resBor : LLBC.Loan → LLBC.Val → ShrList → IProp GF) :
    ∀ (borrows : List (LLBC.Loan × LLBCSharp.Ty)) (hvs : List DataVal),
      concreteAbsMutOutputsNested (GF := GF) γt resBor borrows hvs =
        concreteAbsMutOutputsDag (GF := GF) γt resBor borrows hvs
  | [], [] => rfl
  | (ℓ, τ) :: rest, hv :: hvs => by
    dsimp only [concreteAbsMutOutputsNested, concreteAbsMutOutputsDag]
    rw [concreteAbsMutOutputsNested_eq_dag γt resBor rest hvs]
  | [], _ :: _ | _ :: _, [] => rfl

private theorem concreteChildEdgesOut_map_zero_iff
    (edge : RegionVar → RegionVar → List DataVal → IProp GF) (r : RegionVar) :
    ∀ (targets : List RegionVar),
      concreteChildEdgesOut edge r (targets.map fun ρ => (ρ, 0)) [] ⊣⊢
        ([∗list] ρ ∈ targets, edge r ρ [])
  | [] => by simp [concreteChildEdgesOut]
  | ρ :: rest => by
    dsimp only [List.map, concreteChildEdgesOut]
    simp only [Nat.zero_le, ↓reduceIte, List.take_nil, List.drop_nil]
    have ih := concreteChildEdgesOut_map_zero_iff edge r rest
    constructor
    · iintro ⟨Hhd, Htl⟩
      iapply BI.BigSepL.bigSepL_cons.mpr
      isplitl [Hhd]; · iexact Hhd
      · iapply ih.mp; iexact Htl
    · iintro H
      icases BI.BigSepL.bigSepL_cons.mp $$ H with ⟨Hhd, Htl⟩
      isplitl [Hhd]; · iexact Hhd
      · iapply ih.mpr; iexact Htl

private theorem ConcreteAbsInterpPipeG_to_dag {γt : LLBC.ThreadId} {E : CoPset}
    {resBor : LLBC.Loan → LLBC.Val → ShrList → IProp GF}
    {resLoan : LLBC.Loan → LLBC.Val → ShrList → DataVal → IProp GF}
    {remAbs : RegionVar → List DataVal → IProp GF}
    {outerChildEdge : RegionVar → RegionVar → List DataVal → IProp GF}
    {remAbsShr : RegionVar → IProp GF}
    {outerChildEdgeShr : RegionVar → RegionVar → IProp GF}
    {r : RegionVar} {pendingLoansIn : List (LLBC.Loan × LLBCSharp.Ty)}
    {outerParents : List (RegionVar × Nat)} {pendingBorrowsOut : List (LLBC.Loan × LLBCSharp.Ty)}
    {remTysLen : Nat} {v_back : BackClosure Eff} {pureShr : Bool} :
    ConcreteAbsInterpPipeG γt E resBor resLoan remAbs outerChildEdge remAbsShr outerChildEdgeShr
      r pendingLoansIn outerParents pendingBorrowsOut remTysLen v_back pureShr ⊢
    ConcreteAbsInterpDagPipeG γt E resBor resLoan remAbs outerChildEdge remAbsShr outerChildEdgeShr
      r pendingLoansIn outerParents pendingBorrowsOut remTysLen v_back pureShr := by
  dsimp only [ConcreteAbsInterpPipeG, ConcreteAbsInterpDagPipeG]
  simp only [giveBackDataTyDag?,
    concretePendingProjShrInputs_dag_eq, concretePendingProjShrOutputs_dag_eq,
    concretePendingProjInputs_dag_eq, concretePendingProjOutputs_dag_eq]
  exact .rfl

private theorem ConcreteAbsInterpMainNestedG_to_dag {γt : LLBC.ThreadId} {E : CoPset}
    {resBor : LLBC.Loan → LLBC.Val → ShrList → IProp GF}
    {resLoan : LLBC.Loan → LLBC.Val → ShrList → DataVal → IProp GF}
    {remAbs : RegionVar → List DataVal → IProp GF}
    {outerChildEdge outlEdge : RegionVar → RegionVar → List DataVal → IProp GF}
    {remAbsShr : RegionVar → IProp GF}
    {outerChildEdgeShr outlEdgeShr : RegionVar → RegionVar → IProp GF}
    {r : RegionVar} {loansIn : List (LLBC.Loan × LLBCSharp.Ty)}
    {projMutIn projShrIn : List (LLBCSharp.Ty × LLBC.Val)}
    {remTysLen : Nat} {borrowsOut : List (LLBC.Loan × LLBCSharp.Ty)}
    {projMutOut projShrOut : List (LLBCSharp.Ty × LLBC.Val)}
    {shrIn shrOut : List (LLBC.Loan × ShrFrac × LLBC.Val)}
    {v_back : BackClosure Eff} {pureShr : Bool}
    (hno_loans : ∀ p ∈ loansIn, isNestedMutSlot p.2 = Bool.false)
    (hno_bor : ∀ p ∈ borrowsOut, isNestedMutSlot p.2 = Bool.false) :
    ConcreteAbsInterpMainNestedG γt E remAbs remAbsShr r loansIn projMutIn projShrIn
      remTysLen borrowsOut projMutOut projShrOut shrIn shrOut v_back pureShr ⊢
    ConcreteAbsInterpDagMainG γt E resBor resLoan remAbs outerChildEdge outlEdge
      remAbsShr outerChildEdgeShr outlEdgeShr r Bool.true
      loansIn projMutIn projShrIn remTysLen []
      borrowsOut projMutOut projShrOut [] [] shrIn shrOut v_back pureShr := by
  dsimp only [ConcreteAbsInterpMainNestedG, ConcreteAbsInterpDagMainG]
  simp only [↓reduceIte, List.map_nil, List.sum_nil, Nat.add_zero]
  refine BI.and_mono ?_ ?_
  · iintro Hshr %hp Hraw Hps HremShr _
    imod Hshr $$ %hp Hraw Hps HremShr with ⟨Hraw', Hps'⟩
    imodintro
    ihave Hnil1 : ([∗list] p ∈ ([] : List (RegionVar × Nat)), outerChildEdgeShr r p.1) $$ []
    · iapply BI.BigSepL.bigSepL_nil.mpr; ipureintro; trivial
    ihave Hnil2 : ([∗list] p ∈ ([] : List (RegionVar × Nat)), outlEdgeShr r p.1) $$ []
    · iapply BI.BigSepL.bigSepL_nil.mpr; ipureintro; trivial
    iframe Hraw' Hps' Hnil1 Hnil2
  · iintro Hfull %mainIns %nestedIns %Φ_panic %Ψ %hlen Hwp Hloans Hpm Hrem HremShr _ _ Hraw Hps
    icases (absMutLoanInputsNested_elim_no_nested γt id loansIn (mainIns.take loansIn.length)
      nestedIns hno_loans) $$ Hloans with ⟨⟨%hnil, %hlen_tk⟩, Hloans'⟩
    subst hnil
    have hpm_eq : (mainIns.drop loansIn.length).take projMutIn.length =
        (mainIns.take (loansIn.length + projMutIn.length)).drop loansIn.length := by
      rw [List.drop_take, Nat.add_sub_cancel_left]
    have hrem_eq : (mainIns.drop (loansIn.length + projMutIn.length)).take remTysLen =
        mainIns.drop (loansIn.length + projMutIn.length) :=
      List.take_of_length_le (by simp [hlen])
    irevert Hpm Hrem
    rw [hpm_eq, hrem_eq]
    iintro Hpm Hrem
    imod Hfull $$ %mainIns %Φ_panic %Ψ %hlen Hwp Hloans' Hpm Hrem HremShr Hraw Hps with
      ⟨%mainOuts, %hlen_out, HΨ, Hbor, HpmOut, HrawOut, HpsOut⟩
    imodintro
    iexists mainOuts
    have hpmOut_eq : (mainOuts.drop borrowsOut.length).take projMutOut.length =
        (mainOuts.drop borrowsOut.length) :=
      List.take_of_length_le (by simp [hlen_out])
    have hnest_nil : (mainOuts.drop (borrowsOut.length + projMutOut.length)).take 0 = [] := rfl
    have houtl_nil : mainOuts.drop (borrowsOut.length + projMutOut.length) = [] := by
      simp [List.drop_eq_nil_iff, hlen_out]
    rw [hpmOut_eq, hnest_nil, houtl_nil]
    dsimp only [concreteChildEdgesOut]
    ihave Hres : absNestedLoanResiduals (mkConcreteDagResCtx resBor resLoan)
        loansIn (mainIns.take loansIn.length) [] $$ []
    · exact absNestedLoanResiduals_emp_of_no_nested _ _ _ hno_loans hlen_tk
    ihave Hbor' : concreteAbsMutOutputsDag γt resBor borrowsOut (mainOuts.take borrowsOut.length) $$ [Hbor]
    · iapply (concreteAbsMutOutputs_to_dag γt resBor _ _ hno_bor) $$ Hbor
    ihave Hnil1 : ([∗list] p ∈ ([] : List (RegionVar × Nat)), outerChildEdgeShr r p.1) $$ []
    · exact BI.BigSepL.bigSepL_nil.mpr
    ihave Hnil2 : ([∗list] p ∈ ([] : List (RegionVar × Nat)), outlEdgeShr r p.1) $$ []
    · exact BI.BigSepL.bigSepL_nil.mpr
    iframe %hlen_out HΨ Hbor' HpmOut Hres Hnil1 Hnil2 HrawOut HpsOut

private theorem ConcreteAbsInterpOuterNestedG_to_dag {γt : LLBC.ThreadId} {E : CoPset}
    {resBor : LLBC.Loan → LLBC.Val → ShrList → IProp GF}
    {resLoan : LLBC.Loan → LLBC.Val → ShrList → DataVal → IProp GF}
    {remAbs : RegionVar → List DataVal → IProp GF}
    {outerChildEdge outlEdge : RegionVar → RegionVar → List DataVal → IProp GF}
    {remAbsShr : RegionVar → IProp GF}
    {outerChildEdgeShr outlEdgeShr : RegionVar → RegionVar → IProp GF}
    {r : RegionVar} {waitingInners : List RegionVar}
    {loansIn : List (LLBC.Loan × LLBCSharp.Ty)}
    {projMutIn projShrIn : List (LLBCSharp.Ty × LLBC.Val)}
    {borrowsOut : List (LLBC.Loan × LLBCSharp.Ty)}
    {projMutOut projShrOut : List (LLBCSharp.Ty × LLBC.Val)}
    {shrIn shrOut : List (LLBC.Loan × ShrFrac × LLBC.Val)}
    {childTysLen : Nat} {nestOutTargets : List (RegionVar × Nat)}
    {v_back : BackClosure Eff} {pureShr : Bool}
    (htarg_fst : nestOutTargets.map Prod.fst = waitingInners)
    (htarg_sum : (nestOutTargets.map Prod.snd).sum = childTysLen)
    (htarg_zero : 2 ≤ waitingInners.length → childTysLen = 0 ∧
      nestOutTargets = waitingInners.map fun ρ => (ρ, 0)) :
    ConcreteAbsInterpOuterNestedG γt E resBor resLoan outerChildEdge outerChildEdgeShr
      r waitingInners loansIn projMutIn projShrIn borrowsOut projMutOut projShrOut
      shrIn shrOut childTysLen v_back pureShr ⊢
    ConcreteAbsInterpDagMainG γt E resBor resLoan remAbs outerChildEdge outlEdge
      remAbsShr outerChildEdgeShr outlEdgeShr r Bool.false
      loansIn projMutIn projShrIn 0 []
      borrowsOut projMutOut projShrOut nestOutTargets [] shrIn shrOut v_back pureShr := by
  dsimp only [ConcreteAbsInterpOuterNestedG, ConcreteAbsInterpDagMainG]
  simp only [Bool.false_eq_true, ↓reduceIte, List.map_nil, List.sum_nil, Nat.add_zero, htarg_sum]
  refine BI.and_mono ?_ ?_
  · iintro Hshr %hp Hraw Hps _ _
    imod Hshr $$ %hp Hraw Hps with ⟨Hraw', Hps', HchShr⟩
    imodintro
    have hchShr_eq : ([∗list] p ∈ nestOutTargets, outerChildEdgeShr r p.1) =
        ([∗list] ρ_in ∈ waitingInners, outerChildEdgeShr r ρ_in) := by
      rw [← htarg_fst, BI.BigSepL.bigSepL_map]
    rw [hchShr_eq]
    iframe Hraw' Hps' HchShr
    iapply BI.BigSepL.bigSepL_nil.mpr
    ipureintro
    trivial
  · iintro Hfull %mainIns %nestedIns %Φ_panic %Ψ %hlen Hwp Hloans Hpm _ _ _ _ Hraw Hps
    have hpm_eq : (mainIns.drop loansIn.length).take projMutIn.length =
        mainIns.drop loansIn.length :=
      List.take_of_length_le (by simp [hlen])
    irevert Hpm
    rw [hpm_eq]
    iintro Hpm
    imod Hfull $$ %mainIns %nestedIns %Φ_panic %Ψ %hlen Hwp Hloans Hpm Hraw Hps with
      ⟨%mainOuts, %hlen_out, HΨ, Hbor, HpmOut, Hres, HchOut, HchShr, HrawOut, HpsOut⟩
    imodintro
    iexists mainOuts
    have hbor_take : mainOuts.take borrowsOut.length =
        (mainOuts.take (borrowsOut.length + projMutOut.length)).take borrowsOut.length := by
      rw [List.take_take, Nat.min_eq_left (Nat.le_add_right _ _)]
    have hpm_take : (mainOuts.drop borrowsOut.length).take projMutOut.length =
        (mainOuts.take (borrowsOut.length + projMutOut.length)).drop borrowsOut.length := by
      rw [List.drop_take, Nat.add_sub_cancel_left]
    have hnest_take : (mainOuts.drop (borrowsOut.length + projMutOut.length)).take childTysLen =
        mainOuts.drop (borrowsOut.length + projMutOut.length) :=
      List.take_of_length_le (by simp [hlen_out])
    have houtl_nil : mainOuts.drop (borrowsOut.length + projMutOut.length + childTysLen) = [] := by
      simp [List.drop_eq_nil_iff, hlen_out]
    irevert Hbor HpmOut
    rw [← hbor_take, concreteAbsMutOutputsNested_eq_dag, ← hpm_take]
    iintro Hbor HpmOut
    have hchShr_eq : ([∗list] p ∈ nestOutTargets, outerChildEdgeShr r p.1) =
        ([∗list] ρ_in ∈ waitingInners, outerChildEdgeShr r ρ_in) := by
      rw [← htarg_fst, BI.BigSepL.bigSepL_map]
    have hchOut_ent :
        ([∗list] ρ_in ∈ waitingInners,
          outerChildEdge r ρ_in (mainOuts.drop (borrowsOut.length + projMutOut.length))) ⊢
        concreteChildEdgesOut outerChildEdge r nestOutTargets
          ((mainOuts.drop (borrowsOut.length + projMutOut.length)).take childTysLen) := by
      rw [hnest_take]
      cases hwi : waitingInners with
      | nil =>
        have hnil : nestOutTargets = [] := by
          cases nestOutTargets with
          | nil => rfl
          | cons _ _ => simp [hwi] at htarg_fst
        rw [hnil]
        have hdrop : mainOuts.drop (borrowsOut.length + projMutOut.length) = [] := by
          simp [List.drop_eq_nil_iff, hlen_out, ← htarg_sum, hnil]
        rw [hdrop]; simp [concreteChildEdgesOut]
      | cons ρ₁ rest =>
        cases rest with
        | nil =>
          have hpair : nestOutTargets = [(ρ₁, childTysLen)] := by
            cases nestOutTargets with
            | nil => simp [hwi] at htarg_fst
            | cons p tl =>
              cases tl with
              | cons _ _ => simp [hwi] at htarg_fst
              | nil =>
                rw [hwi] at htarg_fst
                rcases p with ⟨a, b⟩
                simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
                  Nat.add_zero] at htarg_fst htarg_sum
                cases htarg_fst
                rw [htarg_sum]
          rw [hpair]
          dsimp only [concreteChildEdgesOut]
          have hlen_drop : childTysLen ≤ (mainOuts.drop (borrowsOut.length + projMutOut.length)).length := by
            simp [hlen_out]
          simp only [hlen_drop, ↓reduceIte]
          have htk : (mainOuts.drop (borrowsOut.length + projMutOut.length)).take childTysLen =
              mainOuts.drop (borrowsOut.length + projMutOut.length) :=
            List.take_of_length_le (by simp [hlen_out])
          have hdp : (mainOuts.drop (borrowsOut.length + projMutOut.length)).drop childTysLen = [] := by
            simp [List.drop_eq_nil_iff, hlen_out]
          rw [htk, hdp]; dsimp only [concreteChildEdgesOut]
          iintro H
          icases BI.BigSepL.bigSepL_cons.mp $$ H with ⟨Hhd, _⟩
          isplitl [Hhd]; · iexact Hhd
          · exact .rfl
        | cons ρ₂ rest' =>
          have ⟨hc0, hmap0⟩ := htarg_zero (by simp [hwi])
          have hdrop : mainOuts.drop (borrowsOut.length + projMutOut.length) = [] := by
            simp [List.drop_eq_nil_iff, hlen_out, hc0]
          rw [hdrop, hmap0, ← hwi]
          exact (concreteChildEdgesOut_map_zero_iff outerChildEdge r waitingInners).mpr
    ihave HchOut' : concreteChildEdgesOut outerChildEdge r nestOutTargets
        ((mainOuts.drop (borrowsOut.length + projMutOut.length)).take childTysLen) $$ [HchOut]
    · iapply hchOut_ent $$ HchOut
    rw [hchShr_eq, houtl_nil]
    dsimp only [concreteChildEdgesOut]
    have hres_eq : mkConcreteDagResCtx resBor resLoan = mkConcreteResCtx resBor resLoan := rfl
    rw [hres_eq]
    iframe %hlen_out HΨ Hbor HpmOut Hres HchOut' HchShr HrawOut HpsOut
    iapply BI.BigSepL.bigSepL_nil.mpr
    ipureintro
    trivial

omit hlc [LLBC.Iris.LLBCGS hlc GF] Eff [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] in
private theorem outerChildDataTysAt_eq_nil_of_two_waiting (fd : FunDecl)
    (hws2 : wellShapedNested2Sig fd.regions (fd.params.map Prod.snd) fd.retTy = Bool.true)
    (hret_regs : ∀ ρ ∈ fd.retTy.nonStaticRegions, ρ ∈ fd.regions)
    {r : RegionVar}
    (_hnd_ni : (nestedInnerRegionsOf fd.regions (fd.params.map Prod.snd) fd.retTy).Nodup)
    (hge2 : 2 ≤ ((nestedInnerRegionsOf fd.regions (fd.params.map Prod.snd) fd.retTy).filter
      (fun ρ_in => (outerRegionsOfInnerTys (fd.params.map Prod.snd) fd.retTy ρ_in).contains r)).length)
    (hr_reg : r ∈ fd.regions) :
    fd.outerChildDataTysAt r = [] := by
  let wi := (nestedInnerRegionsOf fd.regions (fd.params.map Prod.snd) fd.retTy).filter
    (fun ρ_in => (outerRegionsOfInnerTys (fd.params.map Prod.snd) fd.retTy ρ_in).contains r)
  change 2 ≤ wi.length at hge2
  cases hwi_eq : wi with
  | nil => rw [hwi_eq] at hge2; simp at hge2
  | cons ρ₁ rest =>
    cases rest with
    | nil => rw [hwi_eq] at hge2; simp at hge2
    | cons ρ₂ _ =>
      have hm1 : ρ₁ ∈ wi := by rw [hwi_eq]; simp
      have hm2 : ρ₂ ∈ wi := by rw [hwi_eq]; simp
      simp only [wi, List.mem_filter, List.contains_eq_mem, decide_eq_true_eq] at hm1 hm2
      have h1 := outActiveParent_unique_dataTys fd hws2 hret_regs hm1.1 hm1.2 hr_reg
      have h2 := outActiveParent_unique_dataTys fd hws2 hret_regs hm2.1 hm2.2 hr_reg
      have hlen_sum :
          (fd.outerChildDataTysAt r).length =
            (wi.map fun ρ_in => (Ty.nestedMutInnerDataTysForOuter r ρ_in fd.retTy).length).sum := by
        change (outerChildDataTysSig fd.regions (fd.params.map Prod.snd) fd.retTy r).length = _
        dsimp only [outerChildDataTysSig]
        change ((wi.flatMap fun ρ_in => Ty.nestedMutInnerDataTysForOuter r ρ_in fd.retTy).length) = _
        rw [List.length_flatMap]
      rw [hwi_eq] at hlen_sum
      simp only [List.map_cons, List.sum_cons, ← h1, ← h2] at hlen_sum
      have hlen0 : (fd.outerChildDataTysAt r).length = 0 := by omega
      exact List.eq_nil_of_length_eq_zero hlen0

omit hlc [LLBC.Iris.LLBCGS hlc GF] Eff [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] in
private theorem wellShapedNested2Sig_unfold_ne_p2 {regions : List RegionVar}
    {paramTys : List Ty} {retTy : Ty}
    (hne : nestedInnerRegionsOf regions paramTys retTy ≠ [])
    (hws : wellShapedNested2Sig regions paramTys retTy = Bool.true) :
    regions.Nodup ∧
    hasSelfNestedMutTys paramTys retTy = Bool.false ∧
    (∀ τ ∈ paramTys, τ.noNestedMutInSum = Bool.true) ∧
    retTy.noNestedMutInSum = Bool.true ∧
    (∀ ρ ∈ nestedInnerRegionsOf regions paramTys retTy,
      (∀ ρ' ∈ outerRegionsOfInnerTys paramTys retTy ρ,
        regions.contains ρ' = Bool.true ∧
        (nestedInnerRegionsOf regions paramTys retTy).contains ρ' = Bool.false) ∧
      ((outerRegionsOfInnerTys paramTys retTy ρ).filter (fun ρ' => regions.contains ρ')).flatMap
        (outerChildDataTysSig regions paramTys retTy) = retTy.nestedMutInnerDataTysAt ρ ∧
      (∀ τ ∈ paramTys, τ.nestedParamInnerClean ρ = Bool.true) ∧
      ((paramTys.flatMap (Ty.nestedMutInnerDataTysAt ρ)).isEmpty = Bool.true ∨
        ∀ τ ∈ paramTys, τ.mayEmitDirectMutProj ρ = Bool.false) ∧
      ((retTy.nestedMutInnerDataTysAt ρ).isEmpty = Bool.true ∨
        retTy.mayEmitDirectMutProj ρ = Bool.false) ∧
      (outerRegionsOfInnerTys paramTys retTy ρ).length ≤ 1) ∧
    retNestedChildMatchesErase regions paramTys retTy = Bool.true := by
  have hne_b : (nestedInnerRegionsOf regions paramTys retTy).isEmpty = Bool.false := by
    cases h : nestedInnerRegionsOf regions paramTys retTy with
    | nil => exact absurd h hne
    | cons _ _ => rfl
  simp only [wellShapedNested2Sig, hne_b, Bool.false_eq_true, ↓reduceIte,
    Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', beq_iff_eq, decide_eq_true_eq,
    List.all_eq_true] at hws
  rcases hws with ⟨⟨⟨⟨⟨hnd, hself⟩, hns_p⟩, hns_r⟩, hper⟩, hret⟩
  refine ⟨hnd, hself, hns_p, hns_r, ?_, hret⟩
  intro ρ hρ
  rcases hper ρ hρ with ⟨⟨⟨⟨⟨ho, hch⟩, hcl⟩, hdm_p⟩, hdm_r⟩, hle⟩
  exact ⟨ho, hch, hcl, hdm_p, hdm_r, hle⟩

omit hlc [LLBC.Iris.LLBCGS hlc GF] [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] in
private theorem pairRegionsWithNestedBacks_mem_region {regions nestedInner : List RegionVar}
    {backs : List (BackClosure Eff)} {entry : RegionVar × Bool × List (BackClosure Eff)}
    (hmem : entry ∈ pairRegionsWithNestedBacks regions nestedInner backs) :
    entry.1 ∈ regions ∧ entry.2.1 = nestedInner.contains entry.1 := by
  induction regions generalizing backs with
  | nil => simp [pairRegionsWithNestedBacks] at hmem
  | cons r rs ih =>
    dsimp only [pairRegionsWithNestedBacks] at hmem
    cases hc : nestedInner.contains r with
    | true =>
      simp only [hc, ↓reduceIte] at hmem
      cases backs with
      | nil => simp at hmem
      | cons b₁ tl =>
        cases tl with
        | nil => simp at hmem
        | cons b₂ rest =>
          simp only [List.mem_cons] at hmem
          rcases hmem with rfl | htail
          · exact ⟨by simp, hc.symm⟩
          · obtain ⟨hr, hcb⟩ := ih htail
            exact ⟨by simp [hr], hcb⟩
    | false =>
      simp only [hc, Bool.false_eq_true, ↓reduceIte] at hmem
      cases backs with
      | nil => simp at hmem
      | cons b₁ rest =>
        simp only [List.mem_cons] at hmem
        rcases hmem with rfl | htail
        · exact ⟨by simp, hc.symm⟩
        · obtain ⟨hr, hcb⟩ := ih htail
          exact ⟨by simp [hr], hcb⟩

omit hlc [LLBC.Iris.LLBCGS hlc GF] [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] in
private theorem pairRegionsWithDagBacks_eq_nested (regions nestedInner : List RegionVar)
    (backs : List (BackClosure Eff)) :
    pairRegionsWithDagBacks regions nestedInner backs =
      pairRegionsWithNestedBacks regions nestedInner backs := by
  induction regions generalizing backs with
  | nil => rfl
  | cons r rs ih =>
    dsimp only [pairRegionsWithDagBacks, pairRegionsWithNestedBacks]
    cases nestedInner.contains r with
    | true =>
      cases backs with
      | nil => rfl
      | cons b₁ tl =>
        cases tl with
        | nil => rfl
        | cons b₂ rest => simp [ih]
    | false =>
      cases backs with
      | nil => rfl
      | cons b₁ rest => simp [ih]

/-- Convert Branch 2 (`isStage1bNested2Sig = Bool.true`) of `funSpecPostNested` into the
    unified Branch 3 DAG representation (`ConcreteAbsInterpDagPipeG` + `ConcreteAbsInterpDagMainG`
    with empty `outlEdge`/`outlEdgeShr`). -/
theorem funSpecPostNested_to_dag_branch {γt : LLBC.ThreadId} {E : CoPset} {prog : Prog}
    {i : FunSpecIdxNested (hlc := hlc) (GF := GF) (Eff := Eff) prog}
    {vs_ret : PL.PLVal} {arg_hvs : List DataVal}
    (hns2 : i.fd.isStage1bNested2Sig = Bool.true)
    (hret_regs : ∀ ρ ∈ i.fd.retTy.nonStaticRegions, ρ ∈ i.fd.regions)
    (hlen_llbcs : i.arg_llbcs.length = i.fd.params.length)
    (hlen_hvs : arg_hvs.length = i.fd.params.length)
    (htm_args : List.Forall₂ (fun τ q => TyMatchesLLBCDag τ q.1 q.2)
      (i.fd.params.map Prod.snd) (i.arg_llbcs.zip arg_hvs)) :
    funSpecPostNested (hlc := hlc) (GF := GF) γt E i (.val vs_ret) ⊢
      let paramTys := i.fd.params.map Prod.snd
      let hasMut := i.fd.hasNonStaticMutSignature
      let nestedInnerDag := nestedInnerRegionsDagOf i.fd.regions paramTys i.fd.retTy
      let outerOfDag := outerRegionsOfInnerDagTys paramTys i.fd.retTy
      let outlChildren := outlivesChildrenFor i.fd.regions nestedInnerDag outerOfDag i.fd.outlives
      iprop(∃ (v_ret_llbc : LLBC.Val) (hv_ret : DataVal)
          (backHVs : List (BackClosure Eff))
          (shrRets : List (RegionVar × LLBC.Loan × PosFrac × LLBC.Val))
          (resBor : LLBC.Loan → LLBC.Val → ShrList → IProp GF)
          (resLoan : LLBC.Loan → LLBC.Val → ShrList → DataVal → IProp GF)
          (remAbs : RegionVar → List DataVal → IProp GF)
          (outerChildEdge : RegionVar → RegionVar → List DataVal → IProp GF)
          (outlEdge : RegionVar → RegionVar → List DataVal → IProp GF)
          (remAbsShr : RegionVar → IProp GF)
          (outerChildEdgeShr : RegionVar → RegionVar → IProp GF)
          (outlEdgeShr : RegionVar → RegionVar → IProp GF),
        ⌜vs_ret.length = i.fd.retTy.sizeof ∧ v_ret_llbc.isLLBC = Bool.true ∧
          v_ret_llbc.hasOuterLoan = Bool.false ∧
          v_ret_llbc.sizeof = i.fd.retTy.sizeof ∧ TyMatchesLLBCDag i.fd.retTy v_ret_llbc hv_ret ∧
          backHVs.length = (if hasMut then i.fd.regions.length + nestedInnerDag.length else 0) ∧
          ShrTokMatch shrRets (llbcShrLeavesDag i.fd.retTy v_ret_llbc hv_ret) ∧
          (∀ ℓ v shr hv₁ hv₂, resLoan ℓ v shr hv₁ ⊢ resLoan ℓ v shr hv₂) ∧
          (∀ ℓ v shr, resBor ℓ v shr ⊢ resBor ℓ v shr ∗ resBor ℓ v shr) ∧
          (∀ ℓ v shr hv, resLoan ℓ v shr hv ⊢ resLoan ℓ v shr hv ∗ resLoan ℓ v shr hv)⌝ ∗
        LLBC.Iris.ownVal γt v_ret_llbc vs_ret ∗
        rawShrTokBag γt (shrRets.map fun x => (x.2.1, x.2.2.1.toShrFrac, x.2.2.2)) ∗
        (|={E}=> i.Ψ_itree (hv_ret, if hasMut then backHVs else [])) ∗
        ([∗list] entry ∈ pairRegionsWithDagBacks i.fd.regions nestedInnerDag
            (if hasMut then backHVs else
              i.fd.regions.flatMap fun r =>
                if nestedInnerDag.contains r then [unitBackITreeNested, unitBackITreeNested]
                else [unitBackITreeNested]),
          let r := entry.1
          let outlInEdges := (outlChildren r).map
            (fun rs => (rs, (i.fd.remEdgeSlotTysFor rs r).length))
          let nestOutTargets := (nestedInnerDag.filter (fun ρ_in => (outerOfDag ρ_in).contains r)).map
            (fun ρ_in => (ρ_in, (i.fd.dagOuterEdgeDataTysAt r ρ_in).length))
          let outlOutTargets := (i.fd.regions.filter (fun rl => (outlChildren rl).contains r)).map
            (fun rl => (rl, (i.fd.remEdgeSlotTysFor r rl).length))
          if entry.2.1 then
            match entry.2.2 with
            | [b_pipe, b_main] =>
                let outerParents := ((outerOfDag r).filter (fun ρ' => i.fd.regions.contains ρ')).map
                  (fun ρ' => (ρ', (i.fd.dagOuterEdgeDataTysAt ρ' r).length))
                iprop(ConcreteAbsInterpDagPipeG γt E resBor resLoan remAbs outerChildEdge
                  remAbsShr outerChildEdgeShr r
                  (llbcDagPendingLoansListAt r i.fd.params i.arg_llbcs)
                  outerParents
                  (llbcDagPendingBorrowsAt r i.fd.retTy v_ret_llbc)
                  (i.fd.remSlotTysFor r).length
                  b_pipe (!i.fd.emitBack && !i.fd.hasNonStaticMutSignature) ∗
                ConcreteAbsInterpDagMainG γt E resBor resLoan remAbs outerChildEdge outlEdge
                  remAbsShr outerChildEdgeShr outlEdgeShr r Bool.true
                  (llbcLoansAt r i.fd.retTy v_ret_llbc)
                  (llbcMutProjSlotsAt r i.fd.retTy v_ret_llbc ++
                    llbcDagRetMutProjSlotsAt r i.fd.retTy v_ret_llbc)
                  (adtShrSlotsAt r i.fd.retTy v_ret_llbc ++
                    llbcDagAdtShrSlotsAt r i.fd.retTy v_ret_llbc)
                  (i.fd.remSlotTysFor r).length
                  outlInEdges
                  (llbcBorrowsOutListAtNested r i.fd.params i.arg_llbcs)
                  (((i.fd.params.zip i.arg_llbcs).flatMap fun q => llbcMutProjSlotsAt r q.1.2 q.2) ++
                    ((i.fd.params.zip i.arg_llbcs).flatMap fun q =>
                      llbcDagParamMutSlotsAt r q.1.2 q.2))
                  ((i.fd.params.zip i.arg_llbcs).flatMap fun q => adtShrSlotsAt r q.1.2 q.2 ++
                    llbcDagAdtShrSlotsAt r q.1.2 q.2)
                  nestOutTargets outlOutTargets
                  (shrTokAt r shrRets) (shrTokAt r i.shrArgs)
                  b_main (!i.fd.emitBack && !i.fd.hasNonStaticMutSignature))
            | _ => iprop(False)
          else
            match entry.2.2 with
            | [b_main] =>
                ConcreteAbsInterpDagMainG γt E resBor resLoan remAbs outerChildEdge outlEdge
                  remAbsShr outerChildEdgeShr outlEdgeShr r Bool.false
                  (llbcLoansAt r i.fd.retTy v_ret_llbc)
                  (llbcMutProjSlotsAt r i.fd.retTy v_ret_llbc)
                  (adtShrSlotsAt r i.fd.retTy v_ret_llbc)
                  0
                  outlInEdges
                  (llbcBorrowsOutListAtNested r i.fd.params i.arg_llbcs)
                  ((i.fd.params.zip i.arg_llbcs).flatMap fun q => llbcMutProjSlotsAt r q.1.2 q.2)
                  ((i.fd.params.zip i.arg_llbcs).flatMap fun q => adtShrSlotsAt r q.1.2 q.2)
                  nestOutTargets outlOutTargets
                  (shrTokAt r shrRets) (shrTokAt r i.shrArgs)
                  b_main (!i.fd.emitBack && !i.fd.hasNonStaticMutSignature)
            | _ => iprop(False))) := by
  have hfl_f : i.fd.isStage1aFlatSig = Bool.false :=
    FunDecl.isStage1aFlatSig_false_of_isStage1bNested2Sig hns2
  have hns2' := hns2
  simp only [FunDecl.isStage1bNested2Sig, Bool.and_eq_true, Bool.not_eq_true',
    beq_iff_eq] at hns2'
  rcases hns2' with ⟨⟨⟨hne_b, hout_nil⟩, hws2⟩, hni_eq⟩
  have hne_ni : nestedInnerRegionsOf i.fd.regions (i.fd.params.map Prod.snd) i.fd.retTy ≠ [] := by
    intro h; rw [h] at hne_b; cases hne_b
  have hout_fd : i.fd.outlives = [] := by simpa [List.isEmpty_iff] using hout_nil
  obtain ⟨hnd_regs, _, hns_p, hns_r, hper, hret_erase⟩ := wellShapedNested2Sig_unfold_ne_p2 hne_ni hws2
  have hret_clean_mem : ∀ r ∈ nestedInnerRegionsOf i.fd.regions (i.fd.params.map Prod.snd) i.fd.retTy,
      (∀ τ ∈ i.fd.params.map Prod.snd, τ.noNestedMutUnderRegion r = Bool.true) ∧
      i.fd.retTy.noNestedMutUnderRegion r = Bool.true := by
    intro r hr
    have hre := hret_erase
    simp only [retNestedChildMatchesErase, List.all_eq_true, Bool.and_eq_true] at hre
    exact ⟨fun τ hτ => (hre r hr).1.1.1.2 τ (by simpa using hτ), (hre r hr).1.2⟩
  have htm_args_llbc :
      List.Forall₂ (fun τ q => TyMatchesLLBC τ q.1 q.2)
        (i.fd.params.map Prod.snd) (i.arg_llbcs.zip arg_hvs) := by
    have go : ∀ {τs : List Ty} {qs : List (LLBC.Val × DataVal)},
        (∀ τ ∈ τs, τ.noNestedMutInSum = Bool.true) →
        List.Forall₂ (fun τ q => TyMatchesLLBCDag τ q.1 q.2) τs qs →
        List.Forall₂ (fun τ q => TyMatchesLLBC τ q.1 q.2) τs qs := by
      intro τs qs hns hf
      induction hf with
      | nil => exact .nil
      | cons hhd _ ih =>
        exact .cons (tyMatchesLLBCDag_to_llbc_of_noNestedMutInSum (hns _ (by simp)) hhd)
          (ih (fun τ hτ => hns τ (by simp [hτ])))
    exact go hns_p htm_args
  dsimp only [funSpecPostNested]
  rw [hfl_f, hns2]
  simp only [Bool.false_eq_true, ↓reduceIte]
  iintro Hpost
  icases Hpost with ⟨%v_ret_llbc, %hv_ret, %backHVs, %shrRets, %resBor, %resLoan,
    %remAbs, %outerChildEdge, %remAbsShr, %outerChildEdgeShr,
    ⟨%hvs_len, %hvret_llbc, %hvret_nool, %hvret_sz, %htm_ret, %hback_len, %hshr_ret,
      %hresLoan_indep, %hresBor_dup, %hresLoan_dup⟩,
    Hown_ret, Hshr_rets, HΨ, Hconc⟩
  have houter_eq : ∀ ρ,
      outerRegionsOfInnerDagTys (i.fd.params.map Prod.snd) i.fd.retTy ρ =
        outerRegionsOfInnerTys (i.fd.params.map Prod.snd) i.fd.retTy ρ := by
    intro ρ
    dsimp only [outerRegionsOfInnerDagTys, outerRegionsOfInnerTys,
      outerRegionsOfInnerDag, outerRegionsOfInner]
    have hret_c := collectNestedOuterRegionsDag_eq_of_tyMatchesLLBC ρ hns_r htm_ret
    have hpar_c :
        ((i.fd.params.map Prod.snd).map (fun τ => ("", τ))).flatMap
          (fun p => p.2.collectNestedOuterRegionsDag ρ) =
        ((i.fd.params.map Prod.snd).map (fun τ => ("", τ))).flatMap
          (fun p => p.2.collectNestedOuterRegions ρ) := by
      have hlen_zip : (i.arg_llbcs.zip arg_hvs).length = (i.fd.params.map Prod.snd).length := by
        simp [hlen_llbcs, hlen_hvs]
      have go : ∀ {τs : List Ty} {qs : List (LLBC.Val × DataVal)},
          (∀ τ ∈ τs, τ.noNestedMutInSum = Bool.true) →
          List.Forall₂ (fun τ q => TyMatchesLLBC τ q.1 q.2) τs qs →
          (τs.map (fun τ => ("", τ))).flatMap (fun p => p.2.collectNestedOuterRegionsDag ρ) =
            (τs.map (fun τ => ("", τ))).flatMap (fun p => p.2.collectNestedOuterRegions ρ) := by
        intro τs qs hns hf
        induction hf with
        | nil => rfl
        | cons hhd _ ih =>
          simp only [List.map_cons, List.flatMap_cons]
          rw [collectNestedOuterRegionsDag_eq_of_tyMatchesLLBC ρ (hns _ (by simp)) hhd,
            ih (fun τ hτ => hns τ (by simp [hτ]))]
      exact go hns_p htm_args_llbc
    simp only [hret_c, hpar_c]
  iexists v_ret_llbc, hv_ret, backHVs, shrRets, resBor, resLoan, remAbs, outerChildEdge,
    (fun _ _ _ => iprop(emp)), remAbsShr, outerChildEdgeShr, (fun _ _ => iprop(emp))
  isplitl []
  · ipureintro
    refine ⟨hvs_len, hvret_llbc, hvret_nool, hvret_sz, htm_ret.to_tyMatchesLLBCDag, ?_, ?_,
      hresLoan_indep, hresBor_dup, hresLoan_dup⟩
    · rw [hni_eq]; exact hback_len
    · rw [← llbcShrLeavesNested_eq_of_tyMatchesLLBC htm_ret]; exact hshr_ret
  iframe Hown_ret Hshr_rets HΨ
  have hpair_eq :
      pairRegionsWithDagBacks i.fd.regions
        (nestedInnerRegionsDagOf i.fd.regions (i.fd.params.map Prod.snd) i.fd.retTy)
        (if i.fd.hasNonStaticMutSignature then backHVs
         else i.fd.regions.flatMap fun r =>
           if (nestedInnerRegionsDagOf i.fd.regions (i.fd.params.map Prod.snd) i.fd.retTy).contains r
           then [unitBackITreeNested, unitBackITreeNested] else [unitBackITreeNested]) =
      pairRegionsWithNestedBacks i.fd.regions
        (nestedInnerRegionsOf i.fd.regions (i.fd.params.map Prod.snd) i.fd.retTy)
        (if i.fd.hasNonStaticMutSignature then backHVs
         else i.fd.regions.flatMap fun r =>
           if (nestedInnerRegionsOf i.fd.regions (i.fd.params.map Prod.snd) i.fd.retTy).contains r
           then [unitBackITreeNested, unitBackITreeNested] else [unitBackITreeNested]) := by
    rw [hni_eq, pairRegionsWithDagBacks_eq_nested]
  rw [hpair_eq]
  have hdagExt_args : ∀ (r : RegionVar),
      llbcDagPendingLoansListAt r i.fd.params i.arg_llbcs =
        llbcNestedPendingLoansListAt r i.fd.params i.arg_llbcs ∧
      (i.fd.params.zip i.arg_llbcs).flatMap (fun q => llbcDagParamMutSlotsAt r q.1.2 q.2) =
        (i.fd.params.zip i.arg_llbcs).flatMap (fun q => llbcNestedParamMutSlotsAt r q.1.2 q.2) ∧
      (i.fd.params.zip i.arg_llbcs).flatMap (fun q => adtShrSlotsAt r q.1.2 q.2 ++ llbcDagAdtShrSlotsAt r q.1.2 q.2) =
        (i.fd.params.zip i.arg_llbcs).flatMap (fun q => adtShrSlotsAt r q.1.2 q.2 ++ llbcNestedAdtShrSlotsAt r q.1.2 q.2) := by
    intro r
    have go : ∀ {ps : List (Var × Ty)} {zs : List (LLBC.Val × DataVal)},
        List.Forall₂ (fun τ q => TyMatchesLLBC τ q.1 q.2) (ps.map Prod.snd) zs →
        llbcDagPendingLoansListAt r ps (zs.map Prod.fst) =
          llbcNestedPendingLoansListAt r ps (zs.map Prod.fst) ∧
        (ps.zip (zs.map Prod.fst)).flatMap (fun q => llbcDagParamMutSlotsAt r q.1.2 q.2) =
          (ps.zip (zs.map Prod.fst)).flatMap (fun q => llbcNestedParamMutSlotsAt r q.1.2 q.2) ∧
        (ps.zip (zs.map Prod.fst)).flatMap (fun q => adtShrSlotsAt r q.1.2 q.2 ++ llbcDagAdtShrSlotsAt r q.1.2 q.2) =
          (ps.zip (zs.map Prod.fst)).flatMap (fun q => adtShrSlotsAt r q.1.2 q.2 ++ llbcNestedAdtShrSlotsAt r q.1.2 q.2) := by
      intro ps zs hf
      induction ps generalizing zs with
      | nil => cases hf; exact ⟨rfl, rfl, rfl⟩
      | cons hd tl ih =>
        cases zs with
        | nil => cases hf
        | cons q qs =>
          cases hf with
          | cons hhd htl =>
            obtain ⟨i1, i2, i3⟩ := ih htl
            have d := dagExtractors_eq_nested_of_tyMatchesLLBC r hhd
            refine ⟨?_, ?_, ?_⟩
            · simp [llbcDagPendingLoansListAt, llbcNestedPendingLoansListAt, d.1, i1]
            · simp [List.zip_cons_cons, List.flatMap_cons, d.2.1, i2]
            · simp [List.zip_cons_cons, List.flatMap_cons, d.2.2, i3]
    have hmap_fst : (i.arg_llbcs.zip arg_hvs).map Prod.fst = i.arg_llbcs :=
      List.map_fst_zip (Nat.le_of_eq (by rw [hlen_llbcs, hlen_hvs]))
    simpa [hmap_fst] using go htm_args_llbc
  have hdagExt_ret : ∀ (r : RegionVar),
      llbcDagPendingBorrowsAt r i.fd.retTy v_ret_llbc =
        llbcNestedPendingBorrowsAt r i.fd.retTy v_ret_llbc ∧
      llbcDagRetMutProjSlotsAt r i.fd.retTy v_ret_llbc =
        llbcNestedRetMutProjSlotsAt r i.fd.retTy v_ret_llbc ∧
      llbcDagAdtShrSlotsAt r i.fd.retTy v_ret_llbc =
        llbcNestedAdtShrSlotsAt r i.fd.retTy v_ret_llbc := fun r =>
    dagExtractors_eq_nested_of_tyMatchesLLBC r htm_ret
  iapply (BI.BigSepL.bigSepL_mono (Φ := _) (Ψ := _) fun {_ entry} hget => ?_) $$ Hconc
  have hmem := List.mem_of_getElem? hget
  obtain ⟨hr_reg, hb_eq⟩ := pairRegionsWithNestedBacks_mem_region hmem
  have houtl_c : outlivesChildrenFor i.fd.regions
      (nestedInnerRegionsDagOf i.fd.regions (i.fd.params.map Prod.snd) i.fd.retTy)
      (outerRegionsOfInnerDagTys (i.fd.params.map Prod.snd) i.fd.retTy) i.fd.outlives entry.1 = [] := by
    simp [outlivesChildrenFor, hout_fd]
  have houtl_t : i.fd.regions.filter (fun rl =>
      (outlivesChildrenFor i.fd.regions
        (nestedInnerRegionsDagOf i.fd.regions (i.fd.params.map Prod.snd) i.fd.retTy)
        (outerRegionsOfInnerDagTys (i.fd.params.map Prod.snd) i.fd.retTy) i.fd.outlives rl).contains entry.1) = [] :=
    List.filter_eq_nil_iff.mpr fun rl _ => by simp [outlivesChildrenFor, hout_fd]
  rw [houtl_c, houtl_t]
  simp only [List.map_nil]
  cases hc : entry.2.1 with
  | true =>
    have hr_ni : entry.1 ∈ nestedInnerRegionsOf i.fd.regions (i.fd.params.map Prod.snd) i.fd.retTy := by
      have : (nestedInnerRegionsOf i.fd.regions (i.fd.params.map Prod.snd) i.fd.retTy).contains entry.1 = Bool.true :=
        hb_eq ▸ hc
      simpa [List.contains_eq_mem] using this
    cases hb : entry.2.2 with
    | nil => exact .rfl
    | cons b_pipe tl =>
      cases tl with
      | nil => exact .rfl
      | cons b_main tl' =>
        cases tl' with
        | cons _ _ => exact .rfl
        | nil =>
          dsimp only
          have houter_p :
              ((outerRegionsOfInnerDagTys (i.fd.params.map Prod.snd) i.fd.retTy entry.1).filter
                (fun ρ' => i.fd.regions.contains ρ')).map
                (fun ρ' => (ρ', (i.fd.dagOuterEdgeDataTysAt ρ' entry.1).length)) =
              ((outerRegionsOfInnerTys (i.fd.params.map Prod.snd) i.fd.retTy entry.1).filter
                (fun ρ' => i.fd.regions.contains ρ')).map
                (fun ρ' => (ρ', (i.fd.outerChildDataTysAt ρ').length)) := by
            rw [houter_eq]
            apply List.map_congr_left
            intro ρ' hρ'
            simp only [List.mem_filter, List.contains_eq_mem, decide_eq_true_eq] at hρ'
            have hact := outActiveParent_unique_dataTys i.fd hws2 hret_regs hr_ni hρ'.1 hρ'.2
            have hdag_eq := nestedMutInnerDataTysForOuterDag_eq_of_tyMatchesLLBC ρ' entry.1 hns_r htm_ret
            change (ρ', (Ty.nestedMutInnerDataTysForOuterDag ρ' entry.1 i.fd.retTy).length) =
              (ρ', (i.fd.outerChildDataTysAt ρ').length)
            rw [hdag_eq, hact]
          have hnest_t : (nestedInnerRegionsDagOf i.fd.regions (i.fd.params.map Prod.snd) i.fd.retTy).filter
              (fun ρ_in => (outerRegionsOfInnerDagTys (i.fd.params.map Prod.snd) i.fd.retTy ρ_in).contains entry.1) = [] := by
            rw [hni_eq]
            refine List.filter_eq_nil_iff.mpr fun ρ_in hρ_in => ?_
            rw [houter_eq]
            have hnf := (hper ρ_in hρ_in).1
            simp only [List.contains_eq_mem, decide_eq_true_eq]
            intro hmem_out
            have hfalse := (hnf entry.1 hmem_out).2
            simp [List.contains_eq_mem] at hfalse
            exact hfalse hr_ni
          rw [houter_p, hnest_t, List.map_nil]
          rw [(hdagExt_args entry.1).1, (hdagExt_args entry.1).2.1, (hdagExt_args entry.1).2.2,
            (hdagExt_ret entry.1).1, (hdagExt_ret entry.1).2.1, (hdagExt_ret entry.1).2.2]
          obtain ⟨hcp, hcr⟩ := hret_clean_mem entry.1 hr_ni
          have hno_l : ∀ p ∈ llbcLoansAt entry.1 i.fd.retTy v_ret_llbc, isNestedMutSlot p.2 = Bool.false :=
            isNestedMutSlot_false_of_noNestedMutUnderRegion_loans entry.1 hcr
          have hno_b : ∀ p ∈ llbcBorrowsOutListAtNested entry.1 i.fd.params i.arg_llbcs,
              isNestedMutSlot p.2 = Bool.false :=
            isNestedMutSlot_false_of_noNestedMutUnderRegion_borrowsList entry.1 hcp
          exact BI.sep_mono ConcreteAbsInterpPipeG_to_dag
            (ConcreteAbsInterpMainNestedG_to_dag hno_l hno_b)
  | false =>
    cases hb : entry.2.2 with
    | nil => exact .rfl
    | cons b_main tl =>
      cases tl with
      | cons _ _ => exact .rfl
      | nil =>
        dsimp only
        let wi := (nestedInnerRegionsOf i.fd.regions (i.fd.params.map Prod.snd) i.fd.retTy).filter
          (fun ρ_in => (outerRegionsOfInnerTys (i.fd.params.map Prod.snd) i.fd.retTy ρ_in).contains entry.1)
        have hwi_eq :
            (nestedInnerRegionsDagOf i.fd.regions (i.fd.params.map Prod.snd) i.fd.retTy).filter
              (fun ρ_in => (outerRegionsOfInnerDagTys (i.fd.params.map Prod.snd) i.fd.retTy ρ_in).contains entry.1) =
            wi := by
          rw [hni_eq]
          apply List.filter_congr
          intro ρ_in _
          rw [houter_eq]
        rw [hwi_eq]
        refine ConcreteAbsInterpOuterNestedG_to_dag (outlEdgeShr := fun _ _ => iprop(emp))
          (htarg_fst := by simp [wi, List.map_map, Function.comp_def, List.contains_eq_mem])
          (htarg_sum := ?_) (htarg_zero := ?_)
        · rw [List.map_map]
          change (wi.map fun ρ_in => (Ty.nestedMutInnerDataTysForOuterDag entry.1 ρ_in i.fd.retTy).length).sum =
            (outerChildDataTysSig i.fd.regions (i.fd.params.map Prod.snd) i.fd.retTy entry.1).length
          dsimp only [outerChildDataTysSig]
          change (wi.map fun ρ_in => (Ty.nestedMutInnerDataTysForOuterDag entry.1 ρ_in i.fd.retTy).length).sum =
            (wi.flatMap fun ρ_in => Ty.nestedMutInnerDataTysForOuter entry.1 ρ_in i.fd.retTy).length
          rw [List.length_flatMap]
          congr 1
          apply List.map_congr_left
          intro ρ_in _
          rw [nestedMutInnerDataTysForOuterDag_eq_of_tyMatchesLLBC entry.1 ρ_in hns_r htm_ret]
        · intro hge2
          have hnd_ni : (nestedInnerRegionsOf i.fd.regions (i.fd.params.map Prod.snd) i.fd.retTy).Nodup :=
            hnd_regs.filter _
          have hnil := outerChildDataTysAt_eq_nil_of_two_waiting i.fd hws2 hret_regs hnd_ni hge2 hr_reg
          refine ⟨by simp [hnil], ?_⟩
          apply List.map_congr_left
          intro ρ_in hρ_in
          simp only [wi, List.mem_filter, List.contains_eq_mem, decide_eq_true_eq] at hρ_in
          have hact := outActiveParent_unique_dataTys i.fd hws2 hret_regs hρ_in.1 hρ_in.2 hr_reg
          have hdag_eq := nestedMutInnerDataTysForOuterDag_eq_of_tyMatchesLLBC entry.1 ρ_in hns_r htm_ret
          change (ρ_in, (Ty.nestedMutInnerDataTysForOuterDag entry.1 ρ_in i.fd.retTy).length) = (ρ_in, 0)
          rw [hdag_eq, ← hact, hnil]; rfl

end DagBranch2Bridge

/-! ## Section 2: General-DAG Call Post-Assignment (`DagCallPostAssign`) -/

section DagCallPostAssign

variable {hlc : HasLC} {GF : BundledGFunctors} [LLBC.Iris.LLBCGS hlc GF]
  {Eff : LeanDev.ITree.Effect} [LeanDev.ITree.Iris.HasMagicSpecs GF Eff]

omit Eff [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] in
private theorem symTyMatchesShr_dataValHasTy_dag :
    ∀ {τ : Ty} {u_pl : LLBC.Val} {hv : DataVal},
      SymTyMatchesShr τ u_pl hv → DataValHasTy hv (eraseTyData τ)
  | _, _, _, .bool b => .litBool b
  | _, _, _, .int n => .litInt n
  | _, _, _, .unit => .litUnit
  | _, _, _, .rawPtr bi off τ => .rawPtr bi off
  | _, _, _, .unsafeCell _ _ => .cellId _
  | _, _, _, @SymTyMatchesShr.adt s s_llbc mv _ heq hmv _ => by
      cases heq with
      | mk hlen _ =>
        exact DataValHasTy.adt rfl (by simpa [LLBC.AdtSpec.model] using hmv)
  | _, _, _, .ref ht => ht
  | _, _, _, .refMut _ _ _ _ ht _ _ => ht
  | _, _, _, .pair h₀ h₁ =>
      .pair (symTyMatchesShr_dataValHasTy_dag h₀) (symTyMatchesShr_dataValHasTy_dag h₁)
  | _, _, _, .left h _ => .inl (symTyMatchesShr_dataValHasTy_dag h)
  | _, _, _, .right h _ => .inr (symTyMatchesShr_dataValHasTy_dag h)

/-- Convert a `RetSymLeafDag` to `RetSymLeafN`. -/
def RetSymLeafDag.toN (s : RetSymLeafDag) : RetSymLeafN :=
  { σ := s.σ, τ := s.τ, hv := s.hv }

/-- Convert a `RetShrLeafDag` to `RetShrLeafN`. -/
def RetShrLeafDag.toN (e : RetShrLeafDag) : RetShrLeafN :=
  { ρ := e.ρ, τ := e.τ, ℓ_out := e.ℓ_out, ℓ_pl := e.ℓ_pl, q := e.q, u_pl := e.u_pl,
    hv := e.hv, isInRet := e.isInRet, v_in := e.v_in, isUnfolded := !e.isFlatShr, σ := e.σ_flat }

theorem retUnfoldedValMatchDag_toN {syms : List RetSymLeafDag} {shrs : List RetShrLeafDag} :
    ∀ {τ : Ty} {v : Val} {u_pl : LLBC.Val} {hv : DataVal},
      RetUnfoldedValMatchDag syms shrs τ v u_pl hv →
      RetUnfoldedValMatch (syms.map RetSymLeafDag.toN) (shrs.map RetShrLeafDag.toN) τ v u_pl hv := by
  intro τ v u_pl hv h
  induction h with
  | sym hnb hunf hm hp hsz =>
    refine .sym hnb hunf ?_ hp hsz
    obtain ⟨s, hs, hseq⟩ := List.mem_map.mp hm
    simp only [Prod.mk.injEq] at hseq
    refine List.mem_map.mpr ⟨s.toN, List.mem_map_of_mem hs, ?_⟩
    simp [RetSymLeafDag.toN, hseq.1, hseq.2.1, hseq.2.2]
  | pair _ _ ih₀ ih₁ => exact .pair ih₀ ih₁
  | borrowShr hm =>
    refine .borrowShr ?_
    obtain ⟨e, he, heq⟩ := List.mem_map.mp hm
    simp only [Prod.mk.injEq] at heq
    refine List.mem_map.mpr ⟨e.toN, List.mem_map_of_mem he, ?_⟩
    simp [RetShrLeafDag.toN, heq]

/-- Override a `SymCtx` with all entries from a list of `RetSymBLeafDag`. -/
def overrideSymCtxDag (S_sym : SymCtx) : List RetSymBLeafDag → SymCtx
  | [] => S_sym
  | b :: bs => (overrideSymCtxDag S_sym bs).put b.σ b.real

theorem overrideSymCtxDag_mem {S_sym : SymCtx} :
    ∀ {bs : List RetSymBLeafDag}, (bs.map RetSymBLeafDag.σ).Nodup →
      ∀ {b : RetSymBLeafDag}, b ∈ bs → overrideSymCtxDag S_sym bs b.σ = some b.real
  | _ :: _, _, _, .head _ => by simp [overrideSymCtxDag, SymCtx.put_self]
  | b₀ :: bs, hnd, b, .tail _ hb => by
    rw [List.map_cons, List.nodup_cons] at hnd
    have hne : b.σ ≠ b₀.σ := fun h => hnd.1 (h ▸ List.mem_map_of_mem hb)
    simp only [overrideSymCtxDag, SymCtx.put_ne _ hne]
    exact overrideSymCtxDag_mem hnd.2 hb

theorem overrideSymCtxDag_not_mem {S_sym : SymCtx} :
    ∀ {bs : List RetSymBLeafDag} {σ : SymId},
      σ ∉ bs.map RetSymBLeafDag.σ → overrideSymCtxDag S_sym bs σ = S_sym σ
  | [], _, _ => rfl
  | b :: bs, σ, hnot => by
    simp only [List.map_cons, List.mem_cons, not_or] at hnot
    simp only [overrideSymCtxDag, SymCtx.put_ne _ hnot.1]
    exact overrideSymCtxDag_not_mem hnot.2

omit Eff [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] in
private theorem rawShrTokBag_symBs_to_symRawShrBagOf_aux_dag {γt : LLBC.ThreadId}
    (b : RetSymBLeafDag) :
    rawShrTokBag (GF := GF) γt (b.shrRets.map fun x => (x.2.1, x.2.2.1.toShrFrac, x.2.2.2)) ⊢
      symRawShrTokBag (GF := GF) γt b.real.shrOrig := by
  cases hreal : b.real with
  | owned lv shrOrig =>
    have hwf := b.real_wf; simp only [hreal] at hwf
    dsimp only [SymReal.shrOrig]
    rw [hwf.2.2.2.1]
    iintro H
    iapply (symRawShrTokBag_iff_rawShrTokBag (GF := GF) _).mpr
    rw [List.map_map]
    dsimp only [Function.comp_def]
    iexact H
  | shared u_pl shrOrig =>
    have hwf := b.real_wf; simp only [hreal] at hwf
    dsimp only [SymReal.shrOrig]
    rw [hwf.2.2.1, hwf.2.2.2.1]
    change rawShrTokBag (GF := GF) γt ([] : List _) ⊢ symRawShrTokBag (GF := GF) γt []
    exact .rfl

omit Eff [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] in
theorem rawShrTokBag_symBs_to_symRawShrBagOf_dag {γt : LLBC.ThreadId} {S_sym : SymCtx} :
    ∀ {bs : List RetSymBLeafDag}, (bs.map RetSymBLeafDag.σ).Nodup →
      rawShrTokBag (GF := GF) γt ((bs.flatMap RetSymBLeafDag.shrRets).map fun x => (x.2.1, x.2.2.1.toShrFrac, x.2.2.2)) ⊢
        symRawShrBagOf (GF := GF) γt (overrideSymCtxDag S_sym bs) (bs.map RetSymBLeafDag.σ)
  | [], _ => by simp [symRawShrBagOf, rawShrTokBag]
  | b :: bs, hnd => by
    rw [List.map_cons, List.nodup_cons] at hnd
    rw [List.flatMap_cons, List.map_append, List.map_cons]
    refine (rawShrTokBag_append _ _).mp.trans ?_
    iintro ⟨Hhd, Htl⟩
    dsimp only [symRawShrBagOf]
    have hget : overrideSymCtxDag S_sym (b :: bs) b.σ = some b.real := by
      simp [overrideSymCtxDag, SymCtx.put_self]
    rw [hget]
    dsimp only
    isplitl [Hhd]
    · iapply (rawShrTokBag_symBs_to_symRawShrBagOf_aux_dag (GF := GF) b) $$ Hhd
    · ihave Hbs := rawShrTokBag_symBs_to_symRawShrBagOf_dag (S_sym := S_sym) hnd.2 $$ Htl
      have hput : overrideSymCtxDag S_sym (b :: bs) = (overrideSymCtxDag S_sym bs).put b.σ b.real := rfl
      rw [hput]
      iapply (symRawShrBagOf_put_ne_nl hnd.1) $$ Hbs

theorem shrFoldNested_ret_add_pool_dag (shrs : List RetShrLeafDag) :
    (shrFoldNested ((shrs.filter RetShrLeafDag.isInRet).map fun e => (e.ρ, e.ℓ_out, e.q.half, e.u_pl))).add
      (shrFoldNested (shrs.map fun e => (e.ρ, e.ℓ_out, if e.isInRet then e.q.half else e.q, e.u_pl))) =
      shrFoldNested (shrs.map fun e => (e.ρ, e.ℓ_out, e.q, e.u_pl)) := by
  have hf : (shrs.map RetShrLeafDag.toN).filter RetShrLeafN.isInRet =
      (shrs.filter RetShrLeafDag.isInRet).map RetShrLeafDag.toN := by
    induction shrs with
    | nil => rfl
    | cons e es ih =>
      simp only [List.map_cons, List.filter_cons]
      have hr : (e.toN).isInRet = e.isInRet := rfl
      rw [hr]
      cases e.isInRet <;> simp [ih]
  have h := shrFoldNested_ret_add_pool (shrs.map RetShrLeafDag.toN)
  rw [hf] at h
  simp only [List.map_map, Function.comp_def] at h
  exact h

omit Eff [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] in
private theorem ownPlainValTy_hasNoLoanShr_of_canUnfoldShared_dag :
    ∀ {τ : Ty} {u_pl : LLBC.Val} {hv : DataVal},
      τ.canUnfoldShared = Bool.true → OwnPlainValTy τ u_pl hv → u_pl.hasNoLoanShr = Bool.true
  | .bool, _, _, _, .bool _ => rfl
  | .int, _, _, _, .int _ => rfl
  | .unit, _, _, _, .unit => rfl
  | .pair _ _, _, _, hunf, .pair h₀ h₁ => by
      simp only [Ty.canUnfoldShared, Bool.and_eq_true] at hunf
      simp [LLBC.Val.hasNoLoanShr,
        ownPlainValTy_hasNoLoanShr_of_canUnfoldShared_dag hunf.1 h₀,
        ownPlainValTy_hasNoLoanShr_of_canUnfoldShared_dag hunf.2 h₁]
  | .rawPtr _, _, _, hunf, _ => by simp [Ty.canUnfoldShared] at hunf
  | .unsafeCell _, _, _, hunf, _ => by simp [Ty.canUnfoldShared] at hunf
  | .adt _, _, _, hunf, _ => by simp [Ty.canUnfoldShared] at hunf
  | .sum _ _, _, _, hunf, _ => by simp [Ty.canUnfoldShared] at hunf
  | .ref _ _, _, _, _, hp => by cases hp
  | .refMut _ _, _, _, _, hp => by cases hp

omit Eff [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] in
private theorem retUnfoldedValMatchDag_llbcHasNoLoanShr {syms : List RetSymLeafDag} {shrs : List RetShrLeafDag} :
    ∀ {τ : Ty} {v : Val} {u_pl : LLBC.Val} {hv : DataVal},
      RetUnfoldedValMatchDag syms shrs τ v u_pl hv → u_pl.hasNoLoanShr = Bool.true
  | _, _, _, _, .sym _ hunf _ hp _ => ownPlainValTy_hasNoLoanShr_of_canUnfoldShared_dag hunf hp
  | _, _, _, _, .pair h₀ h₁ => by
      simp [LLBC.Val.hasNoLoanShr, retUnfoldedValMatchDag_llbcHasNoLoanShr h₀,
        retUnfoldedValMatchDag_llbcHasNoLoanShr h₁]
  | _, _, _, _, .borrowShr _ => rfl

omit Eff [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] in
private theorem retUnfoldedValMatchDag_valProps {syms : List RetSymLeafDag} {shrs : List RetShrLeafDag} :
    ∀ {τ : Ty} {v : Val} {u_pl : LLBC.Val} {hv : DataVal},
      RetUnfoldedValMatchDag syms shrs τ v u_pl hv →
      (∀ ℓ, v.containsLoanShr ℓ = Bool.false) ∧
      (∀ ℓ, v.countLoanMut ℓ = 0) ∧
      v.activeLoansMutData = [] ∧
      v.activeBorrowsMutData = [] ∧
      valAllSymBs v = [] ∧
      (∀ σ τ', valContainsSymBWithTy v σ τ' = Bool.false) ∧
      activeLoanMutTys v = [] := fun h =>
  RetUnfoldedValMatch.valProps (retUnfoldedValMatchDag_toN h)

omit Eff [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] in
private theorem retUnfoldedValMatchDag_valContainsSymWithTy {syms : List RetSymLeafDag} {shrs : List RetShrLeafDag} :
    ∀ {τ : Ty} {v : Val} {u_pl : LLBC.Val} {hv : DataVal},
      RetUnfoldedValMatchDag syms shrs τ v u_pl hv →
      ∀ σ τ', valContainsSymWithTy v σ τ' = Bool.true →
        ∃ s ∈ syms, s.σ = σ ∧ s.τ = τ'
  | _, _, _, _, .sym _ _ hm _ _, σ, τ', hc => by
    simp only [valContainsSymWithTy, Bool.and_eq_true, beq_iff_eq] at hc
    obtain ⟨s, hs, hseq⟩ := List.mem_map.mp hm
    simp only [Prod.mk.injEq] at hseq
    exact ⟨s, hs, hseq.1.trans hc.1, hseq.2.1.trans hc.2⟩
  | _, _, _, _, .pair h₀ h₁, σ, τ', hc => by
    simp only [valContainsSymWithTy, Bool.or_eq_true] at hc
    rcases hc with hc₀ | hc₁
    · exact retUnfoldedValMatchDag_valContainsSymWithTy h₀ σ τ' hc₀
    · exact retUnfoldedValMatchDag_valContainsSymWithTy h₁ σ τ' hc₁
  | _, _, _, _, .borrowShr _, _, _, hc => by simp [valContainsSymWithTy] at hc

omit Eff [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] in
private theorem retUnfoldedValMatchDag_evalValData {Ω : State} {ρ : DataEnv}
    {syms : List RetSymLeafDag} {shrs : List RetShrLeafDag}
    (hsyms : ∀ s ∈ syms, ρ.lookup? (.sym s.σ) = some s.hv)
    (hfsl : ∀ e ∈ shrs, Ω.findSharedLoanVal? e.ℓ_out = some e.v_in)
    (hmatch : ∀ e ∈ shrs, if e.isFlatShr = Bool.false then
        RetUnfoldedValMatchDag syms shrs e.τ e.v_in e.u_pl e.hv
      else e.v_in = Val.mkSym e.σ_flat e.τ ∧ ρ.lookup? (.sym e.σ_flat) = some e.hv) :
    ∀ {τ : Ty} {v : Val} {u_pl : LLBC.Val} {hv : DataVal},
      RetUnfoldedValMatchDag syms shrs τ v u_pl hv →
      EvalValData Ω ρ v (some hv)
  | τ, v, u_pl, hv, hm => by
    cases hm with
    | sym _ _ hm_s _ _ =>
      obtain ⟨s, hs, hseq⟩ := List.mem_map.mp hm_s
      simp only [Prod.mk.injEq] at hseq
      rw [← hseq.1, ← hseq.2.2, ← hsyms s hs]
      exact .sym _ _
    | pair h₀ h₁ =>
      exact .pair (retUnfoldedValMatchDag_evalValData hsyms hfsl hmatch h₀)
        (retUnfoldedValMatchDag_evalValData hsyms hfsl hmatch h₁)
    | @borrowShr ρ₀ τ_in ℓ_out ℓ_pl hv' hm_e =>
      obtain ⟨e, he, heq⟩ := List.mem_map.mp hm_e
      simp only [Prod.mk.injEq] at heq
      have hf := hfsl e he
      rw [heq.1] at hf
      refine .borrowShr _ hf ?_
      have hs := hmatch e he
      by_cases hfl : e.isFlatShr = Bool.false
      · simp only [hfl, ↓reduceIte] at hs
        have hlt : sizeOf e.τ < sizeOf (Ty.ref ρ₀ τ_in) := by
          rw [heq.2.2.2]; exact Nat.lt_add_of_pos_left (by omega)
        rw [← heq.2.2.1]
        exact retUnfoldedValMatchDag_evalValData hsyms hfsl hmatch hs
      · have htr : e.isFlatShr = Bool.true := by cases h : e.isFlatShr <;> simp_all
        simp only [htr] at hs
        rw [hs.1, ← heq.2.2.1, ← hs.2]
        cases hb : e.τ.hasBorrows <;> simp [Val.mkSym, hb]
        · exact .sym _ _
        · exact .symB _ _
termination_by τ => sizeOf τ

omit Eff [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] in
private theorem valLiveAgreeData_mkSym_dag (σ : SymId) (τ : Ty) (dv : DataVal) :
    ValLiveAgreeData (Val.mkSym σ τ) dv dv := by
  cases h : τ.hasBorrows <;> simp [Val.mkSym, h]
  · exact .sym σ τ dv
  · exact .symB σ τ dv

omit Eff [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] in
private theorem dataValHasTy_of_pair_dag {dv : DataVal} {τ₀ τ₁ : Ty}
    (hdt : DataValHasTy dv (eraseTyData (.pair τ₀ τ₁))) :
    ∃ dv₀ dv₁, dv = .pair dv₀ dv₁ ∧
      DataValHasTy dv₀ (eraseTyData τ₀) ∧ DataValHasTy dv₁ (eraseTyData τ₁) := by
  cases hdt with
  | pair h₀ h₁ => exact ⟨_, _, rfl, h₀, h₁⟩

omit Eff [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] in
private theorem valLiveAgreeData_retUnfolded_dag {syms : List RetSymLeafDag} {shrs : List RetShrLeafDag} :
    ∀ {τ : Ty} {v : Val} {u_pl : LLBC.Val} {hv dv : DataVal},
      RetUnfoldedValMatchDag syms shrs τ v u_pl hv →
      DataValHasTy dv (eraseTyData τ) →
      ValLiveAgreeData v dv dv
  | _, _, _, _, dv, .sym _ _ _ _ _, _ => .sym _ _ dv
  | _, _, _, _, dv, .pair h₀ h₁, hdt => by
      obtain ⟨dv₀, dv₁, rfl, hdt₀, hdt₁⟩ := dataValHasTy_of_pair_dag hdt
      exact .pair (valLiveAgreeData_retUnfolded_dag h₀ hdt₀) (valLiveAgreeData_retUnfolded_dag h₁ hdt₁)
  | _, _, _, _, dv, .borrowShr _, _ => .borrowShr _ _ dv

omit Eff [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] in
private theorem valLiveAgreeData_retUnfolded_expandAux_dag (As : List RegionAbs)
    {syms : List RetSymLeafDag} {shrs : List RetShrLeafDag}
    (h_exp : ∀ e ∈ shrs, As.findSome? (fun A => A.vals.findSome? (Val.findSharedLoan? e.ℓ_out)) = some e.v_in)
    (h_match : ∀ e ∈ shrs, if e.isFlatShr = Bool.false then RetUnfoldedValMatchDag syms shrs e.τ e.v_in e.u_pl e.hv
      else e.v_in = Val.mkSym e.σ_flat e.τ) :
    ∀ (fuel : Nat) {τ : Ty} {v : Val} {u_pl : LLBC.Val} {hv dv : DataVal},
      RetUnfoldedValMatchDag syms shrs τ v u_pl hv →
      DataValHasTy dv (eraseTyData τ) →
      ValLiveAgreeData (v.expandShrLoansAux As fuel) dv dv
  | 0, _, _, _, _, _, hm, hdt => by
    rw [Val.expandShrLoansAux_zero]
    exact valLiveAgreeData_retUnfolded_dag hm hdt
  | fuel + 1, _, _, _, _, dv, hm, hdt => by
    induction hm generalizing dv with
    | sym => rw [Val.expandShrLoansAux_sym]; exact .sym _ _ dv
    | pair h₀ h₁ ih₀ ih₁ =>
      obtain ⟨dv₀, dv₁, rfl, hdt₀, hdt₁⟩ := dataValHasTy_of_pair_dag hdt
      rw [Val.expandShrLoansAux_pair]
      exact .pair (ih₀ _ hdt₀) (ih₁ _ hdt₁)
    | borrowShr hm_e =>
      obtain ⟨e, he, heq⟩ := List.mem_map.mp hm_e
      simp only [Prod.mk.injEq] at heq
      have hlookup := h_exp e he
      rw [heq.1] at hlookup
      rw [Val.expandShrLoansAux_borrowShr_of_some hlookup]
      have hm' := h_match e he
      by_cases hflat : e.isFlatShr = Bool.false
      · simp only [hflat, ↓reduceIte] at hm'
        rw [← heq.2.2.2] at hdt
        exact valLiveAgreeData_retUnfolded_expandAux_dag As h_exp h_match fuel hm' hdt
      · have htrue : e.isFlatShr = Bool.true := by cases h : e.isFlatShr <;> simp_all
        simp only [htrue] at hm'
        rw [hm', Val.expandShrLoansAux_mkSym]
        exact valLiveAgreeData_mkSym_dag _ _ _

omit Eff [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] in
private theorem valLiveAgreeData_retUnfolded_expand_dag (As : List RegionAbs)
    {syms : List RetSymLeafDag} {shrs : List RetShrLeafDag}
    (h_exp : ∀ e ∈ shrs, As.findSome? (fun A => A.vals.findSome? (Val.findSharedLoan? e.ℓ_out)) = some e.v_in)
    (h_match : ∀ e ∈ shrs, if e.isFlatShr = Bool.false then RetUnfoldedValMatchDag syms shrs e.τ e.v_in e.u_pl e.hv
      else e.v_in = Val.mkSym e.σ_flat e.τ)
    {τ : Ty} {v : Val} {u_pl : LLBC.Val} {hv dv : DataVal}
    (hm : RetUnfoldedValMatchDag syms shrs τ v u_pl hv)
    (hdt : DataValHasTy dv (eraseTyData τ)) :
    ValLiveAgreeData (v.expandShrLoans As) dv dv := by
  induction hm generalizing dv with
  | sym =>
    simp [Val.expandShrLoans, Val.expandShrLoansStep]; exact .sym _ _ dv
  | pair h₀ h₁ ih₀ ih₁ =>
    obtain ⟨dv₀, dv₁, rfl, hdt₀, hdt₁⟩ := dataValHasTy_of_pair_dag hdt
    simp only [Val.expandShrLoans, Val.expandShrLoansStep]
    exact .pair (ih₀ hdt₀) (ih₁ hdt₁)
  | borrowShr hm_e =>
    obtain ⟨e, he, heq⟩ := List.mem_map.mp hm_e
    simp only [Prod.mk.injEq] at heq
    have hlookup := h_exp e he
    rw [heq.1] at hlookup
    simp only [Val.expandShrLoans, Val.expandShrLoansStep, hlookup]
    have hm' := h_match e he
    by_cases hflat : e.isFlatShr = Bool.false
    · simp only [hflat, ↓reduceIte] at hm'
      rw [← heq.2.2.2] at hdt
      exact valLiveAgreeData_retUnfolded_expandAux_dag As h_exp h_match _ hm' hdt
    · have htrue : e.isFlatShr = Bool.true := by cases h : e.isFlatShr <;> simp_all
      simp only [htrue] at hm'
      rw [hm', Val.expandShrLoansAux_mkSym]
      exact valLiveAgreeData_mkSym_dag _ _ _

omit hlc [LLBC.Iris.LLBCGS hlc GF] Eff [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] in
private theorem optQpAdd_isSome_right_dag :
    ∀ a b : Option ShrFrac, b.isSome = Bool.true → (optQpAdd a b).isSome = Bool.true
  | none, some _, _ => rfl
  | some _, some _, _ => rfl
  | _, none, h => by cases h

omit hlc [LLBC.Iris.LLBCGS hlc GF] Eff [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] in
private theorem optQpAdd_isSome_left_dag :
    ∀ a b : Option ShrFrac, a.isSome = Bool.true → (optQpAdd a b).isSome = Bool.true
  | some _, none, _ => rfl
  | some _, some _, _ => rfl
  | none, _, h => by cases h

omit hlc [LLBC.Iris.LLBCGS hlc GF] Eff [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] in
private theorem pushAbsList_dag_pool_loan
    {f_pool' qTargets : FracMap} {S : ShrCtx} {Ω_n : State} {ρ_n_vars : DataEnv}
    {inShrs : List (RegionVar × Loan × PosFrac × LLBC.Val)}
    {fracsEnv' : Ident → FracMap} {fracsAbsOut : AbsId → FracMap}
    (hftot_S : ∀ ℓ, ((FracMap.add (shrFoldNested inShrs)
      (FracMap.add f_pool' (FracMap.add (foldEnvFrac Ω_n.env fracsEnv')
        (foldAbsFrac Ω_n.abs fracsAbsOut)))) ℓ).isSome = Bool.true → (S ℓ).isSome = Bool.true)
    (hshrloc : ShrCtxLocalEvalAgree qTargets Ω_n ρ_n_vars S)
    (hqt : ∀ ℓ q, qTargets ℓ = some q →
      (Ω_n.containsBorrowShrRes ℓ ∨ (shrFoldNested inShrs ℓ).isSome = Bool.true) ∧
      ¬ Ω_n.containsLoanShr ℓ ∧
      FracMap.add (shrFoldNested inShrs)
        (FracMap.add f_pool' (FracMap.add (foldEnvFrac Ω_n.env fracsEnv')
          (foldAbsFrac Ω_n.abs fracsAbsOut))) ℓ = some q)
    (hin_shr : ∀ x ∈ inShrs, Ω_n.containsLoanShr x.2.1) :
    ∀ ℓ, (f_pool' ℓ).isSome = Bool.true → Ω_n.containsLoan ℓ := by
  intro ℓ hs
  have htot_is : ((FracMap.add (shrFoldNested inShrs)
      (FracMap.add f_pool' (FracMap.add (foldEnvFrac Ω_n.env fracsEnv')
        (foldAbsFrac Ω_n.abs fracsAbsOut)))) ℓ).isSome = Bool.true :=
    optQpAdd_isSome_right_dag _ _ (optQpAdd_isSome_left_dag _ _ hs)
  rcases Option.isSome_iff_exists.mp (hftot_S ℓ htot_is) with ⟨⟨u_pl, hv_s⟩, hSℓ⟩
  cases hq : qTargets ℓ with
  | none =>
    obtain ⟨v_s, hfind, _⟩ := hshrloc ℓ u_pl hv_s hq hSℓ
    exact containsLoan_of_findSharedLoanVal? hfind (Or.inl rfl)
  | some q =>
    rcases (hqt ℓ q hq).1 with hbor | hin
    · exact containsLoan_of_containsBorrowShrRes_state hbor
    · obtain ⟨x, hx, heq_x⟩ := (shrFoldNested_isSome_iff inShrs ℓ).mp hin
      exact State.containsLoan_of_containsLoanShr (heq_x ▸ hin_shr x hx)

private theorem val_containsSym_of_valContainsSymB_dag {v : Val} {σ : SymId}
    (h : valContainsSymB σ v = Bool.true) : v.containsSym σ = Bool.true := by
  induction v with
  | symB σ' _ => exact h
  | lit _ | rawPtr _ _ _ | bot _ | loanMut _ _ | borrowShr _ _ | borrowRes _ _
  | sym _ _ | ignored _ => cases h
  | left _ _ ih | right _ _ ih | borrowMut _ _ ih | loanShr _ _ ih => exact ih h
  | pair _ _ ih₀ ih₁ =>
    simp only [valContainsSymB, Bool.or_eq_true] at h
    simp only [Val.containsSym, Bool.or_eq_true]
    exact h.imp ih₀ ih₁

/-- General-DAG analogue of `OwnIntermNested.pushAbsList_nested` operating on
    `RetShrLeafDag` / `RetSymLeafDag` / `RetSymBLeafDag`. -/
theorem OwnIntermNested.pushAbsList_dag {γt : LLBC.ThreadId} {E : CoPset}
    {L L' : Loan → LLBC.Loan} {S S' : ShrCtx} {S_sym S_sym' : SymCtx}
    {uMap : Unnamed → Option LLBC.Unnamed} {bMap : Var → Option PL.BlockId}
    {ctx ctx' : NestedResCtx GF} {fracsEnv' loanFracsEnv : Ident → FracMap}
    {fracsAbsReq fracsAbsOut fracsReq' fracsOut' : AbsId → FracMap}
    {f_pool' qTargets : FracMap} {ls_pool : List Loan}
    {inSymBs : List SymId} {L_ext : Loan → Option LLBC.Loan} {S_ext : ShrCtx}
    {Ω_n : State} {ρ_n ρ_abs : SemEnv Eff}
    {As : List RegionAbs} {v_out : Val}
    {shrs : List RetShrLeafDag} {syms : List RetSymLeafDag} {symBs : List RetSymBLeafDag}
    {inShrs : List (RegionVar × Loan × PosFrac × LLBC.Val)}
    {newEdges : List (HandoffEdge GF)}
    (hsym_eq : ∀ σ, ¬Ω_n.FreshSym σ → ρ_abs.getVar (VarKey.sym σ) = ρ_n.getVar (VarKey.sym σ))
    (hid_eq : ∀ id v, Ω_n.get? id = some v → v.isBot = Bool.false →
      ρ_abs.getVar (identKey id) = ρ_n.getVar (identKey id))
    (hback_eq : ∀ A ∈ Ω_n.abs, ρ_abs.getBack A.absId = ρ_n.getBack A.absId)
    (hL_old : ∀ ℓ, Ω_n.containsLoan ℓ → L' ℓ = L ℓ)
    (hS_old : ∀ ℓ, Ω_n.containsLoan ℓ → S' ℓ = S ℓ)
    (hS_sym_not : ∀ σ, σ ∉ symBs.map RetSymBLeafDag.σ → S_sym' σ = S_sym σ)
    (hL_shrs : ∀ e ∈ shrs, L' e.ℓ_out = e.ℓ_pl)
    (hS_shrs : ∀ e ∈ shrs, S' e.ℓ_out = some (e.u_pl, e.hv))
    (hS_sym_sb : ∀ b ∈ symBs, S_sym' b.σ = some b.real)
    (hctx_old : ∀ A ∈ Ω_n.abs,
      (∀ ℓ τ, (ℓ, τ) ∈ regionAbsBorrowMutTys A → isNestedMutSlot τ = Bool.true → ctx'.resBor ℓ = ctx.resBor ℓ) ∧
      (∀ ℓ τ R, AbsProj.pendingProjLoans ℓ τ R ∈ A.projs → ctx'.resBor ℓ = ctx.resBor ℓ) ∧
      (∀ ℓ τ, (ℓ, τ) ∈ regionAbsLoanMutTys A → isNestedMutSlot τ = Bool.true → ctx'.resLoan ℓ = ctx.resLoan ℓ) ∧
      (∀ ℓ τ R, AbsProj.pendingProjBorrows ℓ τ R ∈ A.projs →
        ctx'.resLoan ℓ = ctx.resLoan ℓ ∧ ctx'.loanChildSlot? ℓ = ctx.loanChildSlot? ℓ) ∧
      ctx'.consumers A.absId = ctx.consumers A.absId ∧
      (∀ cid, ctx'.edgeChildTys A.absId cid = ctx.edgeChildTys A.absId cid) ∧
      (∀ pid, pid ∈ A.waitsOn → ctx'.edgeChildTys pid A.absId = ctx.edgeChildTys pid A.absId) ∧
      (∀ cid, cid ∈ ctx.consumers A.absId → ∀ v, ctx'.remAbs A.absId cid v = ctx.remAbs A.absId cid v) ∧
      (∀ pid, pid ∈ A.waitsOn → ∀ v, ctx'.remAbs pid A.absId v = ctx.remAbs pid A.absId v) ∧
      (∀ cid, cid ∈ ctx.consumers A.absId → ctx'.remAbsShr A.absId cid = ctx.remAbsShr A.absId cid) ∧
      (∀ pid, pid ∈ A.waitsOn → ctx'.remAbsShr pid A.absId = ctx.remAbsShr pid A.absId))
    (hdag_As : ∀ B ∈ As,
      (ctx'.consumers B.absId).Nodup ∧
      (∀ cid, cid ∈ ctx'.consumers B.absId ↔ ∃ C ∈ As, C.absId = cid ∧ B.absId ∈ C.waitsOn) ∧
      (∀ cid, ctx'.edgeChildTys B.absId cid = B.edgeOutTysFor cid) ∧
      ctx'.consumers B.absId = B.consumers)
    (hΩ_waits : Ω_n.WaitsOnWF)
    (hAs_no_wait_old : ∀ A ∈ Ω_n.abs, ∀ C ∈ As, C.waitsOn.contains A.absId = Bool.false)
    (hnewEdges_wf : HandoffEdgesWF (Ω_n.pushAbsList As) newEdges)
    (hnewEdges_fresh : ∀ e ∈ newEdges, e.prodId ∉ Ω_n.abs.map RegionAbs.absId ∧ e.consId ∉ Ω_n.abs.map RegionAbs.absId)
    (hAs_nd : (As.map RegionAbs.absId).Nodup)
    (hAs_fresh : ∀ A ∈ As, A.absId ∉ Ω_n.abs.map RegionAbs.absId)
    (hsymBs_nd : (symBs.map RetSymBLeafDag.σ).Nodup)
    (hsymBs_fresh : ∀ b ∈ symBs, Ω_n.FreshSym b.σ)
    (hval_exp_perm : (valAllSymBs (v_out.expandShrLoans As)).Perm (symBs.map RetSymBLeafDag.σ))
    (hval_split_perm : (valAllSymBs (v_out.expandShrLoans As)).Perm
      (valAllSymBs v_out ++ As.flatMap (fun A => A.vals.flatMap valAllSymBs)))
    (hAs_projs_some : ∀ A ∈ As, ∀ p ∈ A.projs, p.isPending = Bool.false →
      ∃ sr, S_sym' p.symId = some sr ∧ (p.ty.hasShrBorrows = Bool.false → ShrSpineOK p.ty sr.lv = Bool.true))
    (hreq_old : ∀ B ∈ Ω_n.abs, fracsReq' B.absId = fracsAbsReq B.absId)
    (hout_old : ∀ B ∈ Ω_n.abs, fracsOut' B.absId = fracsAbsOut B.absId)
    (hreq_new : ∀ A ∈ As, ∀ ℓ, optQpLe (fracsReq' A.absId ℓ) (shrFoldNested (shrs.map fun e => (e.ρ, e.ℓ_out, e.q, e.u_pl)) ℓ))
    (hfold_As : foldAbsFrac As fracsOut' = shrFoldNested inShrs)
    (he_fl : ∀ e ∈ shrs, Ω_n.FreshLoan e.ℓ_out)
    (hin_shr : ∀ x ∈ inShrs, Ω_n.containsLoanShr x.2.1)
    (hAs_ls_iff : ∀ ℓ, (∃ A ∈ As, A.containsLoanShr ℓ = Bool.true) ↔ ℓ ∈ shrs.map RetShrLeafDag.ℓ_out)
    (hL_ext_not_As : ∀ ℓ ℓ_pl, L_ext ℓ = some ℓ_pl → ∀ A ∈ As, A.containsLoanMut ℓ = Bool.false)
    (hfsl_mem : ∀ e ∈ shrs, (Ω_n.pushAbsList As).findSharedLoanVal? e.ℓ_out = some e.v_in)
    (hfsl_not : ∀ ℓ, ℓ ∉ shrs.map RetShrLeafDag.ℓ_out → (Ω_n.pushAbsList As).findSharedLoanVal? ℓ = Ω_n.findSharedLoanVal? ℓ)
    (hsyms_get : ∀ s ∈ syms, ρ_abs.getVar (VarKey.sym s.σ) = some s.hv)
    (he_sym : ∀ e ∈ shrs,
      if e.isFlatShr = Bool.false then
        RetUnfoldedValMatchDag syms shrs e.τ e.v_in e.u_pl e.hv
      else
        e.v_in = Val.mkSym e.σ_flat e.τ ∧
        ρ_abs.getVar (VarKey.sym e.σ_flat) = some e.hv ∧
        (if e.τ.hasBorrows = Bool.true then
          SymTyMatchesShr e.τ e.u_pl e.hv ∧ e.τ.hasTopRef = Bool.false ∧
          ∃ b ∈ symBs, b.σ = e.σ_flat ∧ b.τ = e.τ ∧ b.hv = e.hv ∧ b.real = .shared e.u_pl []
        else ShrPlainValTy e.τ e.u_pl e.hv) ∧
        e.u_pl.sizeof = e.τ.sizeof)
    (hshrs_nd : (shrs.map RetShrLeafDag.ℓ_out).Nodup)
    (hS_not : ∀ ℓ, ℓ ∉ shrs.map RetShrLeafDag.ℓ_out → S' ℓ = S ℓ)
    (hL_ext_not : ∀ ℓ ℓ_pl, L_ext ℓ = some ℓ_pl → L' ℓ = L ℓ)
    (hL_ext_not_shrs : ∀ ℓ ℓ_pl, L_ext ℓ = some ℓ_pl → ℓ ∉ shrs.map RetShrLeafDag.ℓ_out) :
    have f_ret := shrFoldNested ((shrs.filter RetShrLeafDag.isInRet).map fun e => (e.ρ, e.ℓ_out, e.q.half, e.u_pl));
    have f_half := shrFoldNested (shrs.map fun e => (e.ρ, e.ℓ_out, if e.isInRet then e.q.half else e.q, e.u_pl));
    have ls_pool' := dedupLoansN (ls_pool ++ shrs.map RetShrLeafDag.ℓ_out);
    ⊢ OwnIntermNested γt E L S S_sym uMap bMap ctx fracsEnv' loanFracsEnv fracsAbsReq fracsAbsOut
        f_pool' (shrFoldNested inShrs) qTargets ls_pool inSymBs L_ext S_ext Ω_n ρ_n -∗
      OwnAbsListNested γt E L' S' S_sym' ρ_abs ctx' fracsReq' fracsOut' As
        (edgesExtraOuts newEdges) (edgesExtraIns newEdges)
        (edgesExtraShrOuts newEdges) (edgesExtraShrIns newEdges) -∗
      rawShrTokBag γt (shrs.map fun e => (e.ℓ_pl, (if e.isInRet then e.q.half else e.q).toShrFrac, e.u_pl)) -∗
      rawShrTokBag γt ((symBs.flatMap RetSymBLeafDag.shrRets).map fun x => (x.2.1, x.2.2.1.toShrFrac, x.2.2.2)) -∗
      symRawShrBagOf γt S_sym' (valAllSymBs v_out) ∗
      OwnIntermNested γt E L' S' S_sym' uMap bMap ctx' fracsEnv' loanFracsEnv fracsReq' fracsOut'
        (f_half.add f_pool') f_ret qTargets ls_pool' (valAllSymBs v_out) L_ext S_ext
        (Ω_n.pushAbsList As) ρ_abs := by
  intro f_ret f_half ls_pool'
  iintro Hint Has Hshrs Hsymbs
  unfold OwnIntermNested
  icases Hint with ⟨%edges_n, ⟨%hp, %hedge_n⟩, Henv, Habs_n, Hpool, Hsym_n⟩
  rcases hp with ⟨hΩ_nd, hΩ_sym_nd, hΩ_sym_some, hΩ_projs_some, hls_nd, hpool_cov, hpool_pos,
    hftot_env, hftot_abs, hqt, hftot_S, hΩ_fsl, hshrloc, hL_ext, hS_ext, hΩ_dag⟩
  have hshrs_not_old : ∀ e ∈ shrs, ¬ Ω_n.containsLoan e.ℓ_out := fun e he hc => he_fl e he hc
  have hAs_sb_sub : ∀ σ ∈ As.flatMap (fun A => A.vals.flatMap valAllSymBs), σ ∈ symBs.map RetSymBLeafDag.σ :=
    fun σ hσ => hval_exp_perm.subset (hval_split_perm.symm.subset (List.mem_append_right _ hσ))
  have hAs_sb_fresh : ∀ σ ∈ As.flatMap (fun A => A.vals.flatMap valAllSymBs), Ω_n.FreshSym σ := by
    intro σ hσ
    obtain ⟨b, hb, rfl⟩ := List.mem_map.mp (hAs_sb_sub σ hσ)
    exact hsymBs_fresh b hb
  have hΩ_not_sb : ∀ σ, Ω_n.containsSym σ → σ ∉ symBs.map RetSymBLeafDag.σ := by
    intro σ hc hm
    obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hm
    exact hsymBs_fresh b hb hc
  have hΩ_val_not_sb : ∀ σ ∈ stateValSymBs Ω_n, σ ∉ symBs.map RetSymBLeafDag.σ := by
    intro σ hσ
    have hcs : Ω_n.containsSym σ := by
      simp only [stateValSymBs, List.mem_append] at hσ
      rcases hσ with henv | habs
      · obtain ⟨⟨id, v⟩, hmem, hsym⟩ := List.mem_flatMap.mp henv
        exact .inl ⟨id, v, (Iris.Std.LawfulFiniteMap.toList_get (M := StateF)).mp hmem,
          val_containsSym_of_mem_valAllSymBs hsym⟩
      · obtain ⟨A, hA, hvals⟩ := List.mem_flatMap.mp habs
        obtain ⟨v, hv, hsym⟩ := List.mem_flatMap.mp hvals
        exact .inr ⟨A, hA, (Bool.or_eq_true _ _).mpr (Or.inl (List.any_eq_true.mpr
          ⟨v, hv, val_containsSym_of_mem_valAllSymBs hsym⟩))⟩
    exact hΩ_not_sb σ hcs
  have hsym_push : (stateValSymBs (Ω_n.pushAbsList As) ++ valAllSymBs v_out).Perm
      (stateValSymBs Ω_n ++ (valAllSymBs v_out ++ As.flatMap (fun A => A.vals.flatMap valAllSymBs))) := by
    have hst : stateValSymBs (Ω_n.pushAbsList As) =
        stateValSymBs Ω_n ++ As.flatMap (fun A => A.vals.flatMap valAllSymBs) := by
      simp [stateValSymBs, State.pushAbsList, List.flatMap_append]
    rw [hst, List.append_assoc]
    exact List.Perm.append_left _ List.perm_append_comm
  have hnd_push : (stateValSymBs (Ω_n.pushAbsList As) ++ valAllSymBs v_out).Nodup := by
    have hnd_old : (stateValSymBs Ω_n).Nodup :=
      (List.nodup_append.mp hΩ_sym_nd).1
    have hnd_new : (valAllSymBs v_out ++ As.flatMap (fun A => A.vals.flatMap valAllSymBs)).Nodup :=
      (hsymBs_nd.perm hval_exp_perm.symm).perm hval_split_perm
    have hnd_both : (stateValSymBs Ω_n ++ (valAllSymBs v_out ++ As.flatMap (fun A => A.vals.flatMap valAllSymBs))).Nodup := by
      refine List.nodup_append.mpr ⟨hnd_old, hnd_new, ?_⟩
      intro σ hσ_old σ' hσ_new h_eq
      subst h_eq
      have hsb := hval_exp_perm.subset (hval_split_perm.symm.subset hσ_new)
      exact hΩ_val_not_sb σ hσ_old hsb
    exact hnd_both.perm hsym_push.symm
  have hS_sym_sbs : ∀ σ ∈ symBs.map RetSymBLeafDag.σ,
      overrideSymCtxDag S_sym symBs σ = S_sym' σ := by
    intro σ hσ
    obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hσ
    rw [overrideSymCtxDag_mem hsymBs_nd hb, hS_sym_sb b hb]
  -- 1. Convert Hsymbs to symRawShrBagOf S_sym' and split into v_out and As.vals
  ihave Hsym_all := rawShrTokBag_symBs_to_symRawShrBagOf_dag (S_sym := S_sym) hsymBs_nd $$ Hsymbs
  ihave Hsym_all' := (symRawShrBagOf_congr_symCtx_nl
      (fun σ hσ => (hS_sym_sbs σ hσ).symm)) $$ Hsym_all
  ihave Hsym_exp := (symRawShrBagOf_perm_nl hval_exp_perm.symm) $$ Hsym_all'
  icases (symRawShrBagOf_split_perm_nl hval_split_perm.symm) $$ Hsym_exp with ⟨Hv_out_sym, HAs_sym⟩
  -- 2. Transport Hsym_n from S_sym to S_sym' and join with HAs_sym
  ihave Hsym_n' := (symRawShrBagOf_congr_symCtx_nl
      (fun σ hσ => hS_sym_not σ (hΩ_val_not_sb σ hσ))) $$ Hsym_n
  have hsym_st_eq : stateValSymBs (Ω_n.pushAbsList As) =
      stateValSymBs Ω_n ++ As.flatMap (fun A => A.vals.flatMap valAllSymBs) := by
    simp [stateValSymBs, State.pushAbsList, List.flatMap_append]
  ihave Hsym_st : symRawShrBagOf γt S_sym' (stateValSymBs (Ω_n.pushAbsList As)) $$ [Hsym_n' HAs_sym]
  · rw [hsym_st_eq]
    iapply (symRawShrBagOf_append _ _).mpr
    iframe Hsym_n' HAs_sym
  -- 3. Convert Hshrs to shrTokBag L' S' f_half (shrs.map ℓ_out) and merge with transported Hpool
  let halfXs := shrs.map fun e => (e.ρ, e.ℓ_out, if e.isInRet then e.q.half else e.q, e.u_pl)
  have hS_half : ∀ x ∈ halfXs, ∃ hv, S' x.2.1 = some (x.2.2.2, hv) := by
    intro x hx
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp hx
    exact ⟨e.hv, hS_shrs e he⟩
  have hraw_map : (shrs.map fun e => (e.ℓ_pl, (if e.isInRet then e.q.half else e.q).toShrFrac, e.u_pl)) =
      (halfXs.map fun x => (L' x.2.1, x.2.2.1.toShrFrac, x.2.2.2)) := by
    simp only [halfXs, List.map_map, Function.comp_def]
    apply List.map_congr_left
    intro e he
    rw [hL_shrs e he]
  have hraw_to_bag : ∀ (xs : List (RegionVar × Loan × PosFrac × LLBC.Val)),
      (∀ x ∈ xs, ∃ hv, S' x.2.1 = some (x.2.2.2, hv)) →
      (∀ x ∈ xs, x.2.1 ∈ shrs.map RetShrLeafDag.ℓ_out) →
      rawShrTokBag (GF := GF) γt (xs.map fun x => (L' x.2.1, x.2.2.1.toShrFrac, x.2.2.2)) ⊢
        shrTokBag (GF := GF) γt L' S' (shrFoldNested xs) (shrs.map RetShrLeafDag.ℓ_out) := by
    intro xs hSxs hcovxs
    induction xs with
    | nil =>
      iintro _
      iapply (shrTokBag_eq_emp_of_none (GF := GF) γt L' S' (shrFoldNested []) (fun _ _ => rfl)).mpr
      ipureintro; trivial
    | cons x xs ih =>
      rw [List.map_cons]
      dsimp only [rawShrTokBag]
      iintro ⟨Hhd, Htl⟩
      ihave Htl_bag := ih (fun y hy => hSxs y (.tail _ hy)) (fun y hy => hcovxs y (.tail _ hy)) $$ Htl
      obtain ⟨hv_x, hSx⟩ := hSxs x (.head _)
      ihave Hhd_opt : optShrTok γt L' S' x.2.1 (some x.2.2.1.toShrFrac) $$ [Hhd]
      · dsimp only [optShrTok, rawShrTok]
        icases Hhd with ⟨%a_pl, Htok, Haddr⟩
        iexists a_pl, x.2.2.2, hv_x
        iframe Htok Haddr
        ipureintro; exact hSx
      ihave Hhd_bag := (shrTokBag_single (hcovxs x (.head _)) hshrs_nd).mpr $$ Hhd_opt
      rw [show shrFoldNested (x :: xs) =
        FracMap.add (FracMap.single x.2.1 x.2.2.1.toShrFrac) (shrFoldNested xs) from rfl]
      iapply (shrTokBag_add (GF := GF) γt L' S' _ _ (shrs.map RetShrLeafDag.ℓ_out)).mpr
      iframe Hhd_bag Htl_bag
  ihave Hbag_half : shrTokBag γt L' S' f_half (shrs.map RetShrLeafDag.ℓ_out) $$ [Hshrs]
  · rw [hraw_map]
    iapply (hraw_to_bag halfXs hS_half (fun x hx => by
      obtain ⟨e, he, rfl⟩ := List.mem_map.mp hx
      exact List.mem_map_of_mem he)) $$ Hshrs
  have hf_pool_cl : ∀ ℓ, (f_pool' ℓ).isSome = Bool.true → Ω_n.containsLoan ℓ :=
    pushAbsList_dag_pool_loan hftot_S hshrloc hqt hin_shr
  ihave Hpool' : shrTokBag γt L' S' f_pool' ls_pool $$ [Hpool]
  · iapply (shrTokBag_congr_loanMap fun ℓ _ hs => (hL_old ℓ (hf_pool_cl ℓ hs)).symm)
    iapply (shrTokBag_congr_shrCtx fun ℓ _ hs => (hS_old ℓ (hf_pool_cl ℓ hs)).symm)
    iexact Hpool
  ihave Hpool_merged : shrTokBag γt L' S' (f_half.add f_pool') ls_pool' $$ [Hpool' Hbag_half]
  · have hadd_comm : FracMap.add f_half f_pool' = FracMap.add f_pool' f_half :=
      FracMap.add_comm f_half f_pool'
    rw [hadd_comm]
    iapply (shrTokBag_merge_nl hls_nd hshrs_nd hpool_cov
      (fun ℓ hℓ => by
        obtain ⟨x, hx, heqx⟩ := (shrFoldNested_isSome_iff halfXs ℓ).mp hℓ
        obtain ⟨e, he, rfl⟩ := List.mem_map.mp hx
        exact heqx ▸ List.mem_map_of_mem he))
    iframe Hpool' Hbag_half
  -- 4. Transport Henv from L, S, S_sym, ρ_n to L', S', S_sym', ρ_abs
  ihave Henv' : ([∗map] id ↦ v ∈ (Ω_n.pushAbsList As).env,
      OwnIdEntry γt L' S' S_sym' ρ_abs.vars uMap bMap fracsEnv' loanFracsEnv id v) $$ [Henv]
  · simp only [State.pushAbsList]
    iapply (BI.BigSepM.bigSepM_mono (M := LLBCSharp.StateF) fun {id v} hget => ?_) $$ Henv
    iintro Hentry
    have hL_id : ∀ ℓ, v.containsLoan ℓ = Bool.true → L' ℓ = L ℓ :=
      fun ℓ hc => hL_old ℓ (.inl ⟨id, v, hget, hc⟩)
    have hS_id : ∀ ℓ, v.containsLoan ℓ = Bool.true → S' ℓ = S ℓ :=
      fun ℓ hc => hS_old ℓ (.inl ⟨id, v, hget, hc⟩)
    have hS_sym_id : ∀ σ, v.containsSym σ = Bool.true → S_sym σ = S_sym' σ :=
      fun σ hc => (hS_sym_not σ (hΩ_not_sb σ (.inl ⟨id, v, hget, hc⟩))).symm
    iapply (OwnIdEntry.congr_env (fun hnb => hid_eq id v hget hnb) (fun σ hσ =>
      (hsym_eq σ (fun hfr => hfr (.inl ⟨id, v, hget, hσ⟩))).symm))
    iapply (OwnIdEntry.congr_symCtx hS_sym_id)
    iapply (OwnIdEntry.congr_shrCtx hS_id)
    iapply (OwnIdEntry.congr_loanMap hL_id)
    iexact Hentry
  -- 5. Transport Habs_n and merge with Has along (edges_n ++ newEdges)
  have hedge_n_old : ∀ e ∈ edges_n, e.prodId ∈ Ω_n.abs.map RegionAbs.absId ∧ e.consId ∈ Ω_n.abs.map RegionAbs.absId := by
    intro e he
    obtain ⟨⟨P, hP, hp⟩, ⟨C, hC, hc, _⟩⟩ := hedge_n e he
    exact ⟨hp ▸ List.mem_map_of_mem hP, hc ▸ List.mem_map_of_mem hC⟩
  have hext_edges_n : ∀ A ∈ Ω_n.abs,
      edgesExtraOuts (edges_n ++ newEdges) A.absId = edgesExtraOuts edges_n A.absId ∧
      edgesExtraIns (edges_n ++ newEdges) A.absId = edgesExtraIns edges_n A.absId ∧
      edgesExtraShrOuts (edges_n ++ newEdges) A.absId = edgesExtraShrOuts edges_n A.absId ∧
      edgesExtraShrIns (edges_n ++ newEdges) A.absId = edgesExtraShrIns edges_n A.absId := by
    intro A hA
    have hm : A.absId ∈ Ω_n.abs.map RegionAbs.absId := List.mem_map_of_mem hA
    have hf0 : List.filter (fun e => e.prodId == A.absId) newEdges = [] :=
      List.filter_eq_nil_iff.mpr fun e he => by
        simp only [beq_iff_eq]; exact fun heq => (hnewEdges_fresh e he).1 (heq ▸ hm)
    have hf1 : List.filter (fun e => e.consId == A.absId) newEdges = [] :=
      List.filter_eq_nil_iff.mpr fun e he => by
        simp only [beq_iff_eq]; exact fun heq => (hnewEdges_fresh e he).2 (heq ▸ hm)
    refine ⟨?_, ?_, ?_, ?_⟩
    · simp only [edgesExtraOuts, List.filter_append, hf0, List.append_nil]
    · simp only [edgesExtraIns, List.filter_append, hf1, List.append_nil]
    · simp only [edgesExtraShrOuts, List.filter_append, hf0, List.append_nil]
    · simp only [edgesExtraShrIns, List.filter_append, hf1, List.append_nil]
  have hext_edges_As : ∀ A ∈ As,
      edgesExtraOuts (edges_n ++ newEdges) A.absId = edgesExtraOuts newEdges A.absId ∧
      edgesExtraIns (edges_n ++ newEdges) A.absId = edgesExtraIns newEdges A.absId ∧
      edgesExtraShrOuts (edges_n ++ newEdges) A.absId = edgesExtraShrOuts newEdges A.absId ∧
      edgesExtraShrIns (edges_n ++ newEdges) A.absId = edgesExtraShrIns newEdges A.absId := by
    intro A hA
    have hnot : A.absId ∉ Ω_n.abs.map RegionAbs.absId := hAs_fresh A hA
    have hf0 : List.filter (fun e => e.prodId == A.absId) edges_n = [] :=
      List.filter_eq_nil_iff.mpr fun e he => by
        simp only [beq_iff_eq]; exact fun heq => hnot (heq ▸ (hedge_n_old e he).1)
    have hf1 : List.filter (fun e => e.consId == A.absId) edges_n = [] :=
      List.filter_eq_nil_iff.mpr fun e he => by
        simp only [beq_iff_eq]; exact fun heq => hnot (heq ▸ (hedge_n_old e he).2)
    refine ⟨?_, ?_, ?_, ?_⟩
    · simp only [edgesExtraOuts, List.filter_append, hf0, List.nil_append]
    · simp only [edgesExtraIns, List.filter_append, hf1, List.nil_append]
    · simp only [edgesExtraShrOuts, List.filter_append, hf0, List.nil_append]
    · simp only [edgesExtraShrIns, List.filter_append, hf1, List.nil_append]
  ihave Habs_n' : OwnAbsListNested γt E L' S' S_sym' ρ_abs ctx' fracsReq' fracsOut' Ω_n.abs
      (edgesExtraOuts (edges_n ++ newEdges)) (edgesExtraIns (edges_n ++ newEdges))
      (edgesExtraShrOuts (edges_n ++ newEdges)) (edgesExtraShrIns (edges_n ++ newEdges)) $$ [Habs_n]
  · iapply (OwnAbsListNested.congr_extra hext_edges_n)
    iapply (OwnAbsListNested.congr_fracs hreq_old hout_old)
    iapply (OwnAbsListNested.congr_ctx_on_stmt
      (fun A hA => (hctx_old A hA).1)
      (fun A hA => (hctx_old A hA).2.1)
      (fun A hA => (hctx_old A hA).2.2.1)
      (fun A hA => (hctx_old A hA).2.2.2.1)
      (fun A hA => (hctx_old A hA).2.2.2.2.1)
      (fun A hA cid _ => (hctx_old A hA).2.2.2.2.2.1 cid)
      (fun A hA pid hp => (hctx_old A hA).2.2.2.2.2.2.1 pid hp)
      (fun A hA cid hc v => (hctx_old A hA).2.2.2.2.2.2.2.1 cid hc v)
      (fun A hA pid hp v => (hctx_old A hA).2.2.2.2.2.2.2.2.1 pid hp v)
      (fun A hA cid hc => (hctx_old A hA).2.2.2.2.2.2.2.2.2.1 cid hc)
      (fun A hA pid hp => (hctx_old A hA).2.2.2.2.2.2.2.2.2.2 pid hp))
    iapply (OwnAbsListNested.congr_env hback_eq)
    iapply (OwnAbsListNested.congr_symCtx (fun A hA σ hσ =>
      hS_sym_not σ (hΩ_not_sb σ (.inr ⟨A, hA, (Bool.or_eq_true _ _).mpr (Or.inr hσ)⟩))))
    iapply (OwnAbsListNested.congr_shrCtx (fun A hA ℓ hℓ => hS_old ℓ (.inr ⟨A, hA, hℓ⟩)))
    iapply (OwnAbsListNested.congr_loanMap (fun A hA ℓ hℓ => hL_old ℓ (.inr ⟨A, hA, hℓ⟩)))
    iexact Habs_n
  ihave Has' := (OwnAbsListNested.congr_extra hext_edges_As) $$ Has
  ihave Habs_all : OwnAbsListNested γt E L' S' S_sym' ρ_abs ctx' fracsReq' fracsOut'
      (Ω_n.pushAbsList As).abs
      (edgesExtraOuts (edges_n ++ newEdges)) (edgesExtraIns (edges_n ++ newEdges))
      (edgesExtraShrOuts (edges_n ++ newEdges)) (edgesExtraShrIns (edges_n ++ newEdges)) $$ [Habs_n' Has']
  · simp only [State.pushAbsList, OwnAbsListNested]
    iapply BI.BigSepL.bigSepL_append.mpr
    iframe Habs_n' Has'
  -- 6. Prove pure invariants for Ω_n.pushAbsList As
  let f_total_n := FracMap.add (shrFoldNested inShrs)
    (FracMap.add f_pool' (FracMap.add (foldEnvFrac Ω_n.env fracsEnv') (foldAbsFrac Ω_n.abs fracsAbsOut)))
  have hshrs_all_def : ∀ ℓ,
      FracMap.add f_ret
        (FracMap.add (f_half.add f_pool')
          (FracMap.add (foldEnvFrac (Ω_n.pushAbsList As).env fracsEnv')
            (foldAbsFrac (Ω_n.pushAbsList As).abs fracsOut'))) ℓ =
      FracMap.add (shrFoldNested (shrs.map fun e => (e.ρ, e.ℓ_out, e.q, e.u_pl))) f_total_n ℓ := by
    intro ℓ
    have hfold_push : foldAbsFrac (Ω_n.pushAbsList As).abs fracsOut' =
        FracMap.add (foldAbsFrac Ω_n.abs fracsAbsOut) (shrFoldNested inShrs) := by
      simp only [State.pushAbsList]
      rw [foldAbsFrac_append_nl, foldAbsFrac_congr_nl hout_old, hfold_As]
    change FracMap.add f_ret
      (FracMap.add (f_half.add f_pool') (FracMap.add (foldEnvFrac Ω_n.env fracsEnv')
        (foldAbsFrac (Ω_n.pushAbsList As).abs fracsOut'))) ℓ = _
    rw [hfold_push]
    simp only [FracMap.add_apply]
    have hret_pool : optQpAdd (f_ret ℓ) (f_half ℓ) =
        shrFoldNested (shrs.map fun e => (e.ρ, e.ℓ_out, e.q, e.u_pl)) ℓ := by
      have h := congrFun (shrFoldNested_ret_add_pool_dag shrs) ℓ
      exact h
    -- Reassociate and commute optQpAdd cleanly
    simp only [f_total_n, FracMap.add_apply]
    rw [← optQpAdd_assoc (f_ret ℓ) (optQpAdd (f_half ℓ) (f_pool' ℓ)) _,
      ← optQpAdd_assoc (f_ret ℓ) (f_half ℓ) (f_pool' ℓ), hret_pool,
      optQpAdd_assoc (shrFoldNested (shrs.map fun e => (e.ρ, e.ℓ_out, e.q, e.u_pl)) ℓ) (f_pool' ℓ) _,
      ← optQpAdd_assoc (foldEnvFrac Ω_n.env fracsEnv' ℓ) (foldAbsFrac Ω_n.abs fracsAbsOut ℓ) (shrFoldNested inShrs ℓ),
      optQpAdd_comm (optQpAdd (foldEnvFrac Ω_n.env fracsEnv' ℓ) (foldAbsFrac Ω_n.abs fracsAbsOut ℓ)) (shrFoldNested inShrs ℓ),
      ← optQpAdd_assoc (f_pool' ℓ) (shrFoldNested inShrs ℓ) _,
      optQpAdd_comm (f_pool' ℓ) (shrFoldNested inShrs ℓ),
      optQpAdd_assoc (shrFoldNested inShrs ℓ) (f_pool' ℓ) _]
  have hshrs_not_mem_of_old : ∀ ℓ, Ω_n.containsLoan ℓ → ℓ ∉ shrs.map RetShrLeafDag.ℓ_out := by
    intro ℓ hℓ hm
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp hm
    exact he_fl e he hℓ
  have hshrs_fold_none : ∀ ℓ, ℓ ∉ shrs.map RetShrLeafDag.ℓ_out →
      shrFoldNested (shrs.map fun e => (e.ρ, e.ℓ_out, e.q, e.u_pl)) ℓ = none := by
    intro ℓ hnot
    cases hf : shrFoldNested (shrs.map fun e => (e.ρ, e.ℓ_out, e.q, e.u_pl)) ℓ with
    | none => rfl
    | some _ =>
      exfalso
      obtain ⟨x, hx, heqx⟩ := (shrFoldNested_isSome_iff (shrs.map fun e => (e.ρ, e.ℓ_out, e.q, e.u_pl)) ℓ).mp
        (by rw [hf]; rfl)
      obtain ⟨e, he, rfl⟩ := List.mem_map.mp hx
      exact hnot (heqx ▸ List.mem_map_of_mem he)
  -- Assemble pure tuple and conclusion
  isplitl [Hv_out_sym]
  · iexact Hv_out_sym
  iexists (edges_n ++ newEdges)
  isplitl []
  · ipureintro
    refine ⟨?_, ?_⟩
    · refine ⟨?_, hnd_push, ?_, ?_, nodup_dedupLoansN _, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · -- absId.Nodup
        simp only [State.pushAbsList, List.map_append]
        exact List.nodup_append.mpr ⟨hΩ_nd, hAs_nd, fun aid ha₁ bid ha₂ h_eq => by
          subst h_eq
          obtain ⟨A, hA, hAid⟩ := List.mem_map.mp ha₂
          subst hAid
          exact hAs_fresh A hA ha₁⟩
      · -- sym_some
        intro σ hσ
        rcases List.mem_append.mp hσ with hst | hv
        · rw [hsym_st_eq] at hst
          rcases List.mem_append.mp hst with h_old | h_as
          · rw [hS_sym_not σ (hΩ_val_not_sb σ h_old)]
            exact hΩ_sym_some σ (List.mem_append_left _ h_old)
          · obtain ⟨b, hb, rfl⟩ := List.mem_map.mp (hAs_sb_sub σ h_as)
            simp [hS_sym_sb b hb]
        · obtain ⟨b, hb, rfl⟩ := List.mem_map.mp (hval_exp_perm.subset (hval_split_perm.symm.subset (List.mem_append_left _ hv)))
          simp [hS_sym_sb b hb]
      · -- projs_some
        intro A hA p hp hpend
        rcases List.mem_append.mp hA with hA_old | hA_as
        · obtain ⟨sr, hsr, hsp⟩ := hΩ_projs_some A hA_old p hp hpend
          have hcs : Ω_n.containsSym p.symId := .inr ⟨A, hA_old, by
            simp only [RegionAbs.containsSym, RegionAbs.containsProjsSym, Bool.or_eq_true, List.any_eq_true]
            right
            refine ⟨p, hp, ?_⟩
            cases p <;> simp [AbsProj.containsSym, AbsProj.symId, AbsProj.isPending,
              AbsProj.isPendingProjLoans, AbsProj.isPendingProjBorrows] at hpend ⊢⟩
          refine ⟨sr, ?_, hsp⟩
          rw [hS_sym_not p.symId (hΩ_not_sb p.symId hcs)]
          exact hsr
        · exact hAs_projs_some A hA_as p hp hpend
      · -- ls_pool' cov
        intro ℓ hℓ
        refine mem_dedupLoansN.mpr ?_
        cases hf1 : f_half ℓ with
        | some _ =>
          obtain ⟨x, hx, heqx⟩ := (shrFoldNested_isSome_iff halfXs ℓ).mp (by
            change (f_half ℓ).isSome = Bool.true; rw [hf1]; rfl)
          obtain ⟨e, he, rfl⟩ := List.mem_map.mp hx
          exact List.mem_append_right _ (heqx ▸ List.mem_map_of_mem he)
        | none =>
          cases hf2 : f_pool' ℓ with
          | some _ => exact List.mem_append_left _ (hpool_cov ℓ (by simp [hf2]))
          | none => simp [FracMap.add_apply, hf1, hf2, optQpAdd] at hℓ
      · -- containsLoanShr -> f_pool' + f_half pos
        intro ℓ hℓ
        have hdisj : Ω_n.containsLoanShr ℓ ∨ ∃ A ∈ As, A.containsLoanShr ℓ = Bool.true := by
          rcases hℓ with ⟨id, v, hget, hsh⟩ | ⟨A, hA, hsh⟩
          · exact Or.inl (.inl ⟨id, v, hget, hsh⟩)
          · rcases List.mem_append.mp hA with hA_old | hA_as
            · exact Or.inl (.inr ⟨A, hA_old, hsh⟩)
            · exact Or.inr ⟨A, hA_as, hsh⟩
        rcases hdisj with h_old | ⟨A, hA, hℓA⟩
        · exact optFracIsPos_add_right (hpool_pos ℓ h_old)
        · obtain ⟨e, he, heq_ℓ⟩ := List.mem_map.mp ((hAs_ls_iff ℓ).mp ⟨A, hA, hℓA⟩)
          subst heq_ℓ
          have hx : (e.ρ, e.ℓ_out, if e.isInRet then e.q.half else e.q, e.u_pl) ∈ halfXs :=
            List.mem_map_of_mem he
          exact optFracIsPos_add_left (shrFoldNested_isPos_of_mem hx)
      · -- f_total = loanFracsEnv
        intro ℓ ⟨id, v, hget, hsh⟩
        rw [hshrs_all_def ℓ]
        have hnot : ℓ ∉ shrs.map RetShrLeafDag.ℓ_out :=
          hshrs_not_mem_of_old ℓ (State.containsLoan_of_containsLoanShr (.inl ⟨id, v, hget, hsh⟩))
        rw [FracMap.add_apply, hshrs_fold_none ℓ hnot, optQpAdd]
        exact hftot_env ℓ ⟨id, v, hget, hsh⟩
      · -- abs req <= f_total
        intro ℓ A hA hsh
        rw [hshrs_all_def ℓ]
        rcases List.mem_append.mp hA with hA_old | hA_as
        · rw [hreq_old A hA_old]
          have hle := hftot_abs ℓ A hA_old hsh
          exact optQpLe_trans hle (optQpLe_add_right _ _)
        · have hle := hreq_new A hA_as ℓ
          exact optQpLe_trans hle (optQpLe_add_left _ _)
      · -- qTargets
        intro ℓ q hq
        have hq' := hqt ℓ q hq
        have hbor : Ω_n.containsBorrowShrRes ℓ := by
          rcases hq'.1 with hb | hin
          · exact hb
          · exfalso; apply hq'.2.1
            obtain ⟨x, hx, heqx⟩ := (shrFoldNested_isSome_iff inShrs ℓ).mp hin
            exact heqx ▸ hin_shr x hx
        have hcl : Ω_n.containsLoan ℓ := containsLoan_of_containsBorrowShrRes_state hbor
        have hnot : ℓ ∉ shrs.map RetShrLeafDag.ℓ_out := hshrs_not_mem_of_old ℓ hcl
        have hbor' : (Ω_n.pushAbsList As).containsBorrowShrRes ℓ := by
          rcases hbor with ⟨id, v, hget, hbr⟩ | ⟨A, hA, hbr⟩
          · exact .inl ⟨id, v, hget, hbr⟩
          · exact .inr ⟨A, List.mem_append_left _ hA, hbr⟩
        refine ⟨Or.inl hbor', ?_, ?_⟩
        · intro hsh
          rcases hsh with ⟨id, v, hget, hs⟩ | ⟨A, hA, hs⟩
          · exact hq'.2.1 (.inl ⟨id, v, hget, hs⟩)
          · rcases List.mem_append.mp hA with hA_old | hA_as
            · exact hq'.2.1 (.inr ⟨A, hA_old, hs⟩)
            · exact hnot ((hAs_ls_iff ℓ).mp ⟨A, hA_as, hs⟩)
        · rw [hshrs_all_def ℓ, FracMap.add_apply, hshrs_fold_none ℓ hnot, optQpAdd]
          exact hq'.2.2
      · -- S' isSome
        intro ℓ hℓ
        rw [hshrs_all_def ℓ, FracMap.add_apply] at hℓ
        by_cases hm : ℓ ∈ shrs.map RetShrLeafDag.ℓ_out
        · obtain ⟨e, he, rfl⟩ := List.mem_map.mp hm
          simp [hS_shrs e he]
        · rw [hshrs_fold_none ℓ hm, optQpAdd] at hℓ
          rw [hS_not ℓ hm]
          exact hftot_S ℓ hℓ
      · -- findSharedLoanVal?
        intro ℓ v_shr hfind
        by_cases hm : ℓ ∈ shrs.map RetShrLeafDag.ℓ_out
        · obtain ⟨e, he, rfl⟩ := List.mem_map.mp hm
          rw [hfsl_mem e he] at hfind; cases hfind
          refine ⟨e.u_pl, e.hv, hS_shrs e he, ?_, ?_⟩
          · have hs := he_sym e he
            by_cases hf : e.isFlatShr = Bool.false
            · simp only [hf, ↓reduceIte] at hs
              exact retUnfoldedValMatchDag_llbcHasNoLoanShr hs
            · have htrue : e.isFlatShr = Bool.true := by
                cases h' : e.isFlatShr
                · exact absurd h' hf
                · rfl
              simp only [htrue] at hs
              have hc := hs.2.2.1
              cases hb : e.τ.hasBorrows
              · simp only [hb] at hc
                exact ShrPlainValTy.hasNoLoanShr hc
              · simp only [hb, ↓reduceIte] at hc
                exact SymTyMatchesShr.hasNoLoanShr hc.1
          · have hs := he_sym e he
            by_cases hf : e.isFlatShr = Bool.false
            · simp only [hf, ↓reduceIte] at hs
              exact RetUnfoldedValMatchDag.to_valMatchesLLBCShr hsyms_get
                (fun e' he' => ⟨hL_shrs e' he', hS_shrs e' he'⟩) hs
            · have htrue : e.isFlatShr = Bool.true := by
                cases h' : e.isFlatShr
                · exact absurd h' hf
                · rfl
              simp only [htrue] at hs
              rcases hs with ⟨hv_eq, hget_σ, hcases, hsz⟩
              rw [hv_eq]
              by_cases hb : e.τ.hasBorrows = Bool.true
              · simp only [hb, ↓reduceIte] at hcases
                rcases hcases with ⟨hstm, htop, b, hb_mem, hb_σ, hb_τ, hb_hv, hb_real⟩
                have hflat_b : b.τ.flatMut = Bool.true := by
                  have hwf := b.real_wf; simp only [hb_real] at hwf; exact hwf.1
                rw [hb_τ] at hflat_b
                have hSb : S_sym' e.σ_flat = some (.shared e.u_pl []) := by
                  rw [← hb_σ, hS_sym_sb b hb_mem, hb_real]
                have hmk : Val.mkSym e.σ_flat e.τ = .symB e.σ_flat e.τ := by
                  simp [Val.mkSym, hb]
                rw [hmk]
                refine ⟨[], ?_, hSb, hstm, ?_, hsz⟩
                · simpa [SemEnv.getVar] using hget_σ
                · rw [symShrLeaves_eq_nil_of_hasTopRef_false_of_flatMut htop hflat_b]
                  simp
              · have hbf : e.τ.hasBorrows = Bool.false := by
                  cases h' : e.τ.hasBorrows
                  · rfl
                  · exact absurd h' hb
                simp only [hbf] at hcases
                have hmk : Val.mkSym e.σ_flat e.τ = .sym e.σ_flat e.τ := by
                  simp [Val.mkSym, hbf]
                rw [hmk]
                refine ⟨?_, hcases, hsz⟩
                simpa [SemEnv.getVar] using hget_σ
        · rw [hfsl_not ℓ hm] at hfind
          obtain ⟨u_pl, hv_s, hSℓ, hno, hvm⟩ := hΩ_fsl ℓ v_shr hfind
          refine ⟨u_pl, hv_s, (hS_not ℓ hm).symm ▸ hSℓ, hno, ?_⟩
          refine ValMatchesLLBCShr.congr_symCtx (fun σ hσ =>
            (hS_sym_not σ (hΩ_not_sb σ (Classical.byContradiction fun hfr =>
              not_freshSym_of_findSharedLoanVal? hfind (val_containsSym_of_valContainsSymB_dag hσ) hfr))).symm) ?_
          refine ValMatchesLLBCShr.congr_env (fun σ hσ =>
            (hsym_eq σ (not_freshSym_of_findSharedLoanVal? hfind hσ)).symm) ?_
          exact ValMatchesLLBCShr.congr_LS
            (fun ℓ' hℓ' => (hL_old ℓ' (containsLoan_of_findSharedLoanVal? hfind (Or.inr hℓ'))).symm)
            (fun ℓ' hℓ' => (hS_old ℓ' (containsLoan_of_findSharedLoanVal? hfind (Or.inr hℓ'))).symm)
            hvm
      · -- ShrCtxLocalEvalAgree
        intro ℓ u_pl hv_s hq hS'
        by_cases hm : ℓ ∈ shrs.map RetShrLeafDag.ℓ_out
        · obtain ⟨e, he, rfl⟩ := List.mem_map.mp hm
          rw [hS_shrs e he] at hS'; cases hS'
          refine ⟨e.v_in, hfsl_mem e he, ?_⟩
          have hs := he_sym e he
          have hmatch' : ∀ e' ∈ shrs, if e'.isFlatShr = Bool.false then
              RetUnfoldedValMatchDag syms shrs e'.τ e'.v_in e'.u_pl e'.hv
            else e'.v_in = Val.mkSym e'.σ_flat e'.τ ∧ ρ_abs.vars.lookup? (.sym e'.σ_flat) = some e'.hv := by
            intro e' he'
            have hs' := he_sym e' he'
            by_cases hf' : e'.isFlatShr = Bool.false
            · simp only [hf', ↓reduceIte] at hs' ⊢; exact hs'
            · have ht' : e'.isFlatShr = Bool.true := by
                cases h' : e'.isFlatShr
                · exact absurd h' hf'
                · rfl
              simp only [ht'] at hs' ⊢; exact ⟨hs'.1, hs'.2.1⟩
          by_cases hf : e.isFlatShr = Bool.false
          · simp only [hf, ↓reduceIte] at hs
            exact retUnfoldedValMatchDag_evalValData hsyms_get hfsl_mem hmatch' hs
          · have htrue : e.isFlatShr = Bool.true := by
              cases h' : e.isFlatShr
              · exact absurd h' hf
              · rfl
            simp only [htrue] at hs
            rw [hs.1, ← hs.2.1]
            cases hb : e.τ.hasBorrows <;> simp [Val.mkSym, hb]
            · exact .sym _ _
            · exact .symB _ _
        · rw [hS_not ℓ hm] at hS'
          obtain ⟨v_shr, hfind, heval⟩ := hshrloc ℓ u_pl hv_s hq hS'
          refine ⟨v_shr, (hfsl_not ℓ hm).symm ▸ hfind, ?_⟩
          have heval1 : EvalValData Ω_n ρ_abs.vars v_shr (some hv_s) :=
            EvalValData.congr_sym heval (fun σ hσ => not_freshSym_of_findSharedLoanVal? hfind hσ)
              (fun σ hnf => (hsym_eq σ hnf).symm)
          exact evalVal_congr_findSharedLoanVal? heval1
            (fun ℓ' hbr => containsBorrowShrRes_of_findSharedLoanVal? hfind hbr)
            (fun ℓ' hbr => hfsl_not ℓ' (hshrs_not_mem_of_old ℓ' (containsLoan_of_containsBorrowShrRes_state hbr)))
      · -- L_ext
        intro ℓ ℓ_pl hLe
        obtain ⟨hnsh, hnmu, hLℓ⟩ := hL_ext ℓ ℓ_pl hLe
        refine ⟨?_, ?_, ?_⟩
        · intro hsh
          rcases hsh with ⟨id, v, hget, hs⟩ | ⟨A, hA, hs⟩
          · exact hnsh (.inl ⟨id, v, hget, hs⟩)
          · rcases List.mem_append.mp hA with hA_old | hA_as
            · exact hnsh (.inr ⟨A, hA_old, hs⟩)
            · exact hL_ext_not_shrs ℓ ℓ_pl hLe ((hAs_ls_iff ℓ).mp ⟨A, hA_as, hs⟩)
        · intro hmu
          rcases hmu with ⟨id, v, hget, hm⟩ | ⟨A, hA, hm⟩
          · exact hnmu (.inl ⟨id, v, hget, hm⟩)
          · rcases List.mem_append.mp hA with hA_old | hA_as
            · exact hnmu (.inr ⟨A, hA_old, hm⟩)
            · exact absurd hm (by simp [hL_ext_not_As ℓ ℓ_pl hLe A hA_as])
        · rw [hL_ext_not ℓ ℓ_pl hLe, hLℓ]
      · -- S_ext
        intro ℓ us hSe
        obtain ⟨hq, hSℓ⟩ := hS_ext ℓ us hSe
        obtain ⟨q, hqq⟩ := Option.isSome_iff_exists.mp hq
        have hbor : Ω_n.containsBorrowShrRes ℓ := by
          rcases (hqt ℓ q hqq).1 with hb | hin
          · exact hb
          · exfalso; exact (hqt ℓ q hqq).2.1 (by
              obtain ⟨x, hx, heqx⟩ := (shrFoldNested_isSome_iff inShrs ℓ).mp hin
              exact heqx ▸ hin_shr x hx)
        have hnot : ℓ ∉ shrs.map RetShrLeafDag.ℓ_out :=
          hshrs_not_mem_of_old ℓ (containsLoan_of_containsBorrowShrRes_state hbor)
        exact ⟨hq, (hS_not ℓ hnot).symm ▸ hSℓ⟩
      · -- DAG coherence
        intro P hP
        rcases List.mem_append.mp hP with hP_old | hP_as
        · obtain ⟨hnd_c, hiff_c, hect_c, hcons_c⟩ := hΩ_dag P hP_old
          have hco := hctx_old P hP_old
          refine ⟨hco.2.2.2.2.1 ▸ hnd_c, fun cid => ?_, fun cid => ?_, hco.2.2.2.2.1.trans hcons_c⟩
          · rw [hco.2.2.2.2.1, hiff_c]
            constructor
            · rintro ⟨C, hC, rfl, hw⟩; exact ⟨C, List.mem_append_left _ hC, rfl, hw⟩
            · rintro ⟨C, hC, rfl, hw⟩
              rcases List.mem_append.mp hC with hC_old | hC_as
              · exact ⟨C, hC_old, rfl, hw⟩
              · exfalso
                have hno := hAs_no_wait_old P hP_old C hC_as
                simp [List.contains_eq_mem] at hno
                exact hno hw
          · rw [hco.2.2.2.2.2.1 cid]; exact hect_c cid
        · obtain ⟨hnd_c, hiff_c, hect_c, hcons_c⟩ := hdag_As P hP_as
          refine ⟨hnd_c, fun cid => ?_, hect_c, hcons_c⟩
          rw [hiff_c]
          constructor
          · rintro ⟨C, hC, rfl, hw⟩; exact ⟨C, List.mem_append_right _ hC, rfl, hw⟩
          · rintro ⟨C, hC, rfl, hw⟩
            rcases List.mem_append.mp hC with hC_old | hC_as
            · exfalso
              obtain ⟨B, hB, hBid⟩ := hΩ_waits.targets_exist C hC_old P.absId hw
              exact hAs_fresh P hP_as (hBid ▸ List.mem_map_of_mem hB)
            · exact ⟨C, hC_as, rfl, hw⟩
    · -- HandoffEdgesWF
      intro e he
      rcases List.mem_append.mp he with he_old | he_new
      · obtain ⟨⟨P, hP, hp⟩, ⟨C, hC, hc, hw⟩⟩ := hedge_n e he_old
        exact ⟨⟨P, List.mem_append_left _ hP, hp⟩, ⟨C, List.mem_append_left _ hC, hc, hw⟩⟩
      · exact hnewEdges_wf e he_new
  iframe Henv' Habs_all Hpool_merged Hsym_st

/-! ### `ProjOutputDag` Pure Properties & `call_post_assign_core_dag` -/

omit Eff [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] in
theorem ProjOutputDag.valHasNoLoanShr_and_noLoanMut {Ω : State} :
    ∀ {τ : Ty} {v : Val} {A : RegionVar → List Val × List AbsProj} {P : RegionVar → List AbsProj},
      ProjOutputDag Ω τ v A P → valHasNoLoanShr v = Bool.true ∧ ∀ ℓ, v.containsLoanMut ℓ = Bool.false
  | _, _, _, _, .symbolic _ _ => ⟨rfl, fun _ => rfl⟩
  | _, _, _, _, .pair h₀ h₁ _ =>
    let ⟨hs₀, hm₀⟩ := ProjOutputDag.valHasNoLoanShr_and_noLoanMut h₀
    let ⟨hs₁, hm₁⟩ := ProjOutputDag.valHasNoLoanShr_and_noLoanMut h₁
    ⟨by simp [valHasNoLoanShr, hs₀, hs₁], fun ℓ => by simp [Val.containsLoanMut, hm₀ ℓ, hm₁ ℓ]⟩
  | _, _, _, _, .shared _ _ _ _ _ => ⟨rfl, fun _ => rfl⟩
  | _, _, _, _, .sharedUnfold _ _ _ _ _ => ⟨rfl, fun _ => rfl⟩
  | _, _, _, _, .mut _ _ _ => ⟨rfl, fun _ => rfl⟩
  | _, _, _, _, .refMutNested _ _ _ _ _ _ => ⟨rfl, fun _ => rfl⟩
  | _, _, _, _, .symProj _ _ _ _ _ => ⟨rfl, fun _ => rfl⟩

omit Eff [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] in
theorem ProjOutputDag.sizeof_eq {Ω : State} :
    ∀ {τ : Ty} {v : Val} {A : RegionVar → List Val × List AbsProj} {P : RegionVar → List AbsProj},
      ProjOutputDag Ω τ v A P → v.sizeof = τ.sizeof
  | _, _, _, _, .symbolic _ _ => rfl
  | _, _, _, _, .pair h₀ h₁ _ => by
    simp [Val.sizeof, Ty.sizeof, ProjOutputDag.sizeof_eq h₀, ProjOutputDag.sizeof_eq h₁]
  | _, _, _, _, .shared _ _ _ _ _ => rfl
  | _, _, _, _, .sharedUnfold _ _ _ _ _ => rfl
  | _, _, _, _, .mut _ _ _ => rfl
  | _, _, _, _, .refMutNested _ _ _ _ _ _ => rfl
  | _, _, _, _, .symProj _ _ _ _ _ => rfl

omit Eff [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] in
theorem projOutputDag_valLiveAgree {Ω : State} :
    ∀ {τ : Ty} {v_out : Val} {A_out : RegionVar → List Val × List AbsProj} {P_out : RegionVar → List AbsProj}
      {v_llbc : LLBC.Val} {dv : DataVal},
      ProjOutputDag Ω τ v_out A_out P_out →
      TyMatchesLLBCDag τ v_llbc dv →
      ValLiveAgreeData v_out dv dv
  | _, _, _, _, _, dv, .symbolic _ _, _ => .sym _ _ dv
  | _, _, _, _, _, dv, .«mut» _ _ _, _ => .borrowMut _ (.sym _ _ dv)
  | _, _, _, _, _, dv, .symProj _ _ _ _ _, _ => .symB _ _ dv
  | _, _, _, _, _, dv, .shared _ _ _ _ _, _ => .borrowShr _ _ dv
  | _, _, _, _, _, dv, .sharedUnfold _ _ _ _ _, _ => .borrowShr _ _ dv
  | _, _, _, _, _, dv, .refMutNested _ _ _ _ _ _, _ => .borrowMut _ (.symB _ _ dv)
  | _, _, _, _, _, _, .pair h₀ h₁ _, htm => by
    obtain ⟨v₀, v₁, hv₀, hv₁, rfl, rfl, hm₀, hm₁⟩ := htm.inv_pair
    exact .pair (projOutputDag_valLiveAgree h₀ hm₀) (projOutputDag_valLiveAgree h₁ hm₁)

omit Eff [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] in
private theorem dataValHasTy_of_projOutputDag_retUnfolded {Ω : State}
    {syms : List RetSymLeafDag} {shrs : List RetShrLeafDag} :
    ∀ {τ_e : Ty} {v : Val} {u_pl : LLBC.Val} {hv' : DataVal}
      {τ_p : Ty} {A_p : RegionVar → List Val × List AbsProj} {P_p : RegionVar → List AbsProj} {hv : DataVal},
      RetUnfoldedValMatchDag syms shrs τ_e v u_pl hv' →
      ProjOutputDag Ω τ_p v A_p P_p →
      τ_p.canUnfoldShared = Bool.true →
      DataValHasTy hv (eraseTyData τ_p) →
      DataValHasTy hv (eraseTyData τ_e)
  | _, _, _, _, _, _, _, _, .sym _ _ _ _ _, hp, _, hty => by
    cases hp with
    | symbolic _ _ => exact hty
  | _, _, _, _, _, _, _, _, .pair h₀ h₁, hp, hunf, hty => by
    cases hp with
    | pair hp₀ hp₁ _ =>
      simp only [Ty.canUnfoldShared, Bool.and_eq_true] at hunf
      cases hty with
      | pair hty₀ hty₁ =>
        exact .pair (dataValHasTy_of_projOutputDag_retUnfolded h₀ hp₀ hunf.1 hty₀)
          (dataValHasTy_of_projOutputDag_retUnfolded h₁ hp₁ hunf.2 hty₁)
  | _, _, _, _, _, _, _, _, .borrowShr _, hp, _, hty => by
    cases hp with
    | shared _ _ _ _ _ => exact hty
    | sharedUnfold _ _ _ _ _ => exact hty

omit Eff [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] in
theorem projOutputDag_expandShrLoans_valLiveAgree {Ω : State} (As : List RegionAbs)
    {syms : List RetSymLeafDag} {shrs : List RetShrLeafDag}
    (h_exp : ∀ e ∈ shrs, As.findSome? (fun A => A.vals.findSome? (Val.findSharedLoan? e.ℓ_out)) = some e.v_in)
    (h_match : ∀ e ∈ shrs,
      if e.isFlatShr = Bool.false then RetUnfoldedValMatchDag syms shrs e.τ e.v_in e.u_pl e.hv
      else e.v_in = Val.mkSym e.σ_flat e.τ) :
    ∀ {τ : Ty} {v_out : Val} {A_out : RegionVar → List Val × List AbsProj} {P_out : RegionVar → List AbsProj}
      {v_llbc : LLBC.Val} {hv : DataVal},
      ProjOutputDag Ω τ v_out A_out P_out →
      TyMatchesLLBCDag τ v_llbc hv →
      (∀ r ℓ w, .loanShr ℓ w ∈ (A_out r).1 → ∃ e ∈ shrs, e.ℓ_out = ℓ ∧ e.v_in = w) →
      ValLiveAgreeData (v_out.expandShrLoans As) hv hv
  | _, _, _, _, _, _, .symbolic _ _, _, _ => by simp [Val.expandShrLoans_sym, ValLiveAgreeData.sym]
  | _, _, _, _, _, _, .«mut» _ _ _, _, _ => by
    simp [Val.expandShrLoans_borrowMut, Val.expandShrLoans_sym,
      ValLiveAgreeData.borrowMut, ValLiveAgreeData.sym]
  | _, _, _, _, _, _, .symProj _ _ _ _ _, _, _ => by
    simp [Val.expandShrLoans_symB, ValLiveAgreeData.symB]
  | _, _, _, _, _, _, .refMutNested _ _ _ _ _ _, _, _ => by
    simp [Val.expandShrLoans_borrowMut, Val.expandShrLoans_symB,
      ValLiveAgreeData.borrowMut, ValLiveAgreeData.symB]
  | _, _, _, _, _, hv, @ProjOutputDag.shared _ ρ₀ τ₀ σ ℓ₀ _ _ _ _ _, _, hshrs => by
    obtain ⟨e, he, hℓ, hw⟩ := hshrs ρ₀ ℓ₀ (Val.mkSym σ τ₀) (by simp)
    subst hℓ
    rw [Val.expandShrLoans_borrowShr_of_some (h_exp e he), hw, Val.expandShrLoansAux_mkSym]
    exact valLiveAgreeData_mkSym_dag σ τ₀ hv
  | _, _, _, _, _, hv, @ProjOutputDag.sharedUnfold _ ρ₀ τ₀ ℓ₀ v_in A_in _ hbor hunf _ hinner _, htm, hshrs => by
    obtain ⟨e, he, hℓ, hw⟩ := hshrs ρ₀ ℓ₀ v_in (by simp)
    subst hℓ
    rw [Val.expandShrLoans_borrowShr_of_some (h_exp e he)]
    have hsm := h_match e he
    cases hfl : e.isFlatShr
    · simp only [hfl] at hsm
      rw [hw] at hsm
      have hty_in : DataValHasTy hv (eraseTyData τ₀) := by
        cases htm with
        | plain hnb _ => cases hnb
        | shr hnb => rw [hnb] at hbor; cases hbor
        | shrProj _ _ hdt => exact hdt
      have hty_e := dataValHasTy_of_projOutputDag_retUnfolded hsm hinner hunf hty_in
      rw [← hw] at hsm
      exact valLiveAgreeData_retUnfolded_expandAux_dag As h_exp h_match _ hsm hty_e
    · simp only [hfl, Bool.true_eq_false, ↓reduceIte] at hsm
      rw [hsm, Val.expandShrLoansAux_mkSym]
      exact valLiveAgreeData_mkSym_dag e.σ_flat e.τ hv
  | _, _, _, _, _, _, .pair h₀ h₁ _, htm, hshrs => by
    obtain ⟨v₀, v₁, hv₀, hv₁, rfl, rfl, hm₀, hm₁⟩ := htm.inv_pair
    rw [Val.expandShrLoans_pair]
    exact .pair
      (projOutputDag_expandShrLoans_valLiveAgree As h_exp h_match h₀ hm₀ fun r ℓ w hw =>
        hshrs r ℓ w (List.mem_append_left _ hw))
      (projOutputDag_expandShrLoans_valLiveAgree As h_exp h_match h₁ hm₁ fun r ℓ w hw =>
        hshrs r ℓ w (List.mem_append_right _ hw))

omit Eff [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] in
private theorem canUnfoldShared_hasTopRef_of_hasBorrows_dag :
    ∀ {τ : Ty}, τ.canUnfoldShared = Bool.true → τ.hasBorrows = Bool.true → τ.hasTopRef = Bool.true
  | .bool, _, hb | .int, _, hb | .unit, _, hb => by simp [Ty.hasBorrows] at hb
  | .pair τ₀ τ₁, hunf, hb => by
    simp only [Ty.canUnfoldShared, Bool.and_eq_true] at hunf
    simp only [Ty.hasBorrows, Bool.or_eq_true] at hb
    simp only [Ty.hasTopRef, Bool.or_eq_true]
    rcases hb with hb₀ | hb₁
    · exact .inl (canUnfoldShared_hasTopRef_of_hasBorrows_dag hunf.1 hb₀)
    · exact .inr (canUnfoldShared_hasTopRef_of_hasBorrows_dag hunf.2 hb₁)
  | .ref _ _, _, _ => rfl
  | .rawPtr _, hunf, _ | .refMut _ _, hunf, _ | .sum _ _, hunf, _
  | .unsafeCell _, hunf, _ | .adt _, hunf, _ => by simp [Ty.canUnfoldShared] at hunf

omit Eff [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] in
private theorem projOutputDag_canUnfoldShared_valAllSymBs_base {Ω : State}
    {regions : List RegionVar} :
    ∀ {τ : Ty} {v : Val} {A : RegionVar → List Val × List AbsProj} {P : RegionVar → List AbsProj},
      ProjOutputDag Ω τ v A P → τ.canUnfoldShared = Bool.true →
      valAllSymBs v = [] ∧ ∀ r ∈ regions, (A r).1.flatMap valAllSymBs = []
  | _, _, _, _, .symbolic _ _, _ => ⟨rfl, fun _ _ => rfl⟩
  | _, _, _, _, .pair h₀ h₁ _, hunf => by
    simp only [Ty.canUnfoldShared, Bool.and_eq_true] at hunf
    obtain ⟨hv₀, ha₀⟩ := projOutputDag_canUnfoldShared_valAllSymBs_base (regions := regions) h₀ hunf.1
    obtain ⟨hv₁, ha₁⟩ := projOutputDag_canUnfoldShared_valAllSymBs_base (regions := regions) h₁ hunf.2
    refine ⟨by simp [valAllSymBs, hv₀, hv₁], fun r hr => ?_⟩
    simp [List.flatMap_append, ha₀ r hr, ha₁ r hr]
  | _, _, _, _, @ProjOutputDag.shared _ ρ₀ τ₀ σ ℓ₀ _ _ _ _ hnoTopRef, hunf => by
    dsimp only [Ty.canUnfoldShared] at hunf
    have hnb : τ₀.hasBorrows = Bool.false := by
      cases htb : τ₀.hasBorrows
      · rfl
      · rw [canUnfoldShared_hasTopRef_of_hasBorrows_dag hunf htb] at hnoTopRef; cases hnoTopRef
    refine ⟨rfl, fun r _ => ?_⟩
    dsimp only; split <;> simp [Val.mkSym, hnb, valAllSymBs]
  | _, _, _, _, @ProjOutputDag.sharedUnfold _ ρ₀ τ₀ ℓ₀ v_in A_in _ _ hunf_in _ hinner _, _ => by
    obtain ⟨hv_in, ha_in⟩ := projOutputDag_canUnfoldShared_valAllSymBs_base (regions := regions) hinner hunf_in
    refine ⟨rfl, fun r hr => ?_⟩
    dsimp only; rw [List.flatMap_append]
    have ha_head : (if r == ρ₀ then [Val.loanShr ℓ₀ v_in] else []).flatMap valAllSymBs = [] := by
      split <;> simp [valAllSymBs, hv_in]
    rw [ha_head, ha_in r hr]; rfl
  | _, _, _, _, .mut _ _ _, hunf => by simp [Ty.canUnfoldShared] at hunf
  | _, _, _, _, .refMutNested _ _ _ _ _ _, hunf => by simp [Ty.canUnfoldShared] at hunf
  | τ_s, _, _, _, .symProj _ _ _ hhead _, hunf => by
    cases τ_s <;> simp_all [Ty.isSymProjHeadDag, Ty.canUnfoldShared]

omit Eff [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] in
private theorem projOutputDag_canUnfoldShared_valAllSymBs_aux {Ω : State}
    {regions : List RegionVar} {As : List RegionAbs} :
    ∀ (fuel : Nat) {τ : Ty} {v : Val} {A : RegionVar → List Val × List AbsProj} {P : RegionVar → List AbsProj},
      ProjOutputDag Ω τ v A P → τ.canUnfoldShared = Bool.true →
      (∀ r ∈ τ.allRegions, r ∈ regions) →
      (∀ r ∈ regions, ∀ ℓ w, .loanShr ℓ w ∈ (A r).1 →
        As.findSome? (fun A => A.vals.findSome? (Val.findSharedLoan? ℓ)) = some w) →
      valAllSymBs (v.expandShrLoansAux As fuel) = []
  | 0, _, _, _, _, h, hunf, _, _ => by
    rw [Val.expandShrLoansAux_zero]
    exact (projOutputDag_canUnfoldShared_valAllSymBs_base (regions := regions) h hunf).1
  | fuel + 1, _, _, _, _, .symbolic _ _, _, _, _ => by
    rw [Val.expandShrLoansAux_sym]; rfl
  | fuel + 1, _, _, _, _, .pair h₀ h₁ _, hunf, hregs, hfsl => by
    simp only [Ty.canUnfoldShared, Bool.and_eq_true] at hunf
    rw [Val.expandShrLoansAux_pair, valAllSymBs,
      projOutputDag_canUnfoldShared_valAllSymBs_aux (fuel + 1) h₀ hunf.1
        (fun r hr => hregs r (by simp [Ty.allRegions, hr]))
        (fun r hr ℓ w hw => hfsl r hr ℓ w (List.mem_append_left _ hw)),
      projOutputDag_canUnfoldShared_valAllSymBs_aux (fuel + 1) h₁ hunf.2
        (fun r hr => hregs r (by simp [Ty.allRegions, hr]))
        (fun r hr ℓ w hw => hfsl r hr ℓ w (List.mem_append_right _ hw))]
    rfl
  | fuel + 1, _, _, _, _, @ProjOutputDag.shared _ ρ₀ τ₀ σ ℓ₀ _ _ _ _ hnoTopRef, hunf, hregs, hfsl => by
    dsimp only [Ty.canUnfoldShared] at hunf
    have hnb : τ₀.hasBorrows = Bool.false := by
      cases htb : τ₀.hasBorrows
      · rfl
      · rw [canUnfoldShared_hasTopRef_of_hasBorrows_dag hunf htb] at hnoTopRef; cases hnoTopRef
    have hρ₀ : ρ₀ ∈ regions := hregs ρ₀ (by simp [Ty.allRegions])
    have hf := hfsl ρ₀ hρ₀ ℓ₀ (Val.mkSym σ τ₀) (by simp)
    rw [Val.expandShrLoansAux_borrowShr_of_some hf, Val.expandShrLoansAux_mkSym]
    simp [Val.mkSym, hnb, valAllSymBs]
  | fuel + 1, _, _, _, _, @ProjOutputDag.sharedUnfold _ ρ₀ τ₀ ℓ₀ v_in A_in _ _ hunf_in _ hinner _, _, hregs, hfsl => by
    have hρ₀ : ρ₀ ∈ regions := hregs ρ₀ (by simp [Ty.allRegions])
    have hf := hfsl ρ₀ hρ₀ ℓ₀ v_in (by simp)
    rw [Val.expandShrLoansAux_borrowShr_of_some hf]
    exact projOutputDag_canUnfoldShared_valAllSymBs_aux fuel hinner hunf_in
      (fun r hr => hregs r (by simp [Ty.allRegions, hr]))
      fun r hr ℓ w hw => hfsl r hr ℓ w (List.mem_append_right _ hw)
  | _, _, _, _, _, .mut _ _ _, hunf, _, _ => by simp [Ty.canUnfoldShared] at hunf
  | _, _, _, _, _, .refMutNested _ _ _ _ _ _, hunf, _, _ => by simp [Ty.canUnfoldShared] at hunf
  | _, τ_s, _, _, _, .symProj _ _ _ hhead _, hunf, _, _ => by
    cases τ_s <;> simp_all [Ty.isSymProjHeadDag, Ty.canUnfoldShared]

omit Eff [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] in
theorem ProjOutputDag.valAllSymBs_expandShrLoans_perm {Ω : State}
    {regions : List RegionVar} {As : List RegionAbs} (hndR : regions.Nodup) :
    ∀ {τ : Ty} {v_out : Val} {A_out : RegionVar → List Val × List AbsProj} {P_out : RegionVar → List AbsProj},
      ProjOutputDag Ω τ v_out A_out P_out →
      (∀ r ∈ τ.allRegions, r ∈ regions) →
      (∀ r ∈ regions, ∀ ℓ w, .loanShr ℓ w ∈ (A_out r).1 →
        As.findSome? (fun A => A.vals.findSome? (Val.findSharedLoan? ℓ)) = some w) →
      (valAllSymBs (v_out.expandShrLoans As)).Perm
        (valAllSymBs v_out ++ regions.flatMap fun r => (A_out r).1.flatMap valAllSymBs)
  | _, _, _, _, .symbolic _ _, _, _ => by
    rw [Val.expandShrLoans_sym]; simp [valAllSymBs]
  | _, _, _, _, .symProj _ _ _ _ _, _, _ => by
    rw [Val.expandShrLoans_symB]; simp only [valAllSymBs]
    rw [List.flatMap_eq_nil_iff.mpr fun _ _ => List.flatMap_eq_nil_iff.mpr fun _ hw => by
      split at hw <;> simp at hw, List.append_nil]
  | _, _, _, _, .«mut» _ _ _, _, _ => by
    rw [Val.expandShrLoans_borrowMut, Val.expandShrLoans_sym]; simp only [valAllSymBs]
    rw [List.flatMap_eq_nil_iff.mpr (fun r _ => by split <;> simp [valAllSymBs]), List.append_nil]
  | _, _, _, _, .refMutNested _ _ _ _ _ _, _, _ => by
    rw [Val.expandShrLoans_borrowMut, Val.expandShrLoans_symB]; simp only [valAllSymBs]
    rw [List.flatMap_eq_nil_iff.mpr (fun r _ => by split <;> simp [valAllSymBs]), List.append_nil]
  | _, _, _, _, @ProjOutputDag.shared _ ρ₀ τ₀ σ ℓ₀ _ _ _ _ _, hregs, hfsl => by
    have hρ₀ : ρ₀ ∈ regions := hregs ρ₀ (by simp [Ty.allRegions])
    have hf : As.findSome? (fun A => A.vals.findSome? (Val.findSharedLoan? ℓ₀)) = some (Val.mkSym σ τ₀) :=
      hfsl ρ₀ hρ₀ ℓ₀ _ (by simp)
    have hflat_eq : ∀ (rs : List RegionVar), rs.Nodup → ρ₀ ∈ rs →
        (rs.flatMap fun r => (if r == ρ₀ then [Val.loanShr ℓ₀ (Val.mkSym σ τ₀)] else []).flatMap valAllSymBs) =
          valAllSymBs (Val.mkSym σ τ₀) := by
      intro rs hnd_rs hmem_rs
      induction rs with
      | nil => cases hmem_rs
      | cons r rs ih =>
        rw [List.nodup_cons] at hnd_rs
        rw [List.flatMap_cons]
        rcases List.mem_cons.mp hmem_rs with rfl | hrs
        · have hnil : (rs.flatMap fun r' =>
              (if r' == ρ₀ then [Val.loanShr ℓ₀ (Val.mkSym σ τ₀)] else []).flatMap valAllSymBs) = [] :=
            List.flatMap_eq_nil_iff.mpr fun r' hr' => by
              have hne : r' ≠ ρ₀ := fun (h : r' = ρ₀) => hnd_rs.1 (h ▸ hr')
              simp [beq_false_of_ne hne]
          simp only [beq_self_eq_true, ↓reduceIte, List.flatMap_cons, List.flatMap_nil, List.append_nil,
            hnil, valAllSymBs]
        · have hne : r ≠ ρ₀ := fun h => hnd_rs.1 (h ▸ hrs)
          simp only [beq_false_of_ne hne, Bool.false_eq_true, ↓reduceIte, List.flatMap_nil, List.nil_append]
          exact ih hnd_rs.2 hrs
    rw [Val.expandShrLoans_borrowShr_of_some hf, Val.expandShrLoansAux_mkSym]
    simp only [hflat_eq regions hndR hρ₀, valAllSymBs, List.nil_append]
    exact List.Perm.refl _
  | _, _, _, _, @ProjOutputDag.sharedUnfold _ ρ₀ τ₀ ℓ₀ v_in A_in _ _ hunf _ hinner _, hregs, hfsl => by
    have hρ₀ : ρ₀ ∈ regions := hregs ρ₀ (by simp [Ty.allRegions])
    have hf := hfsl ρ₀ hρ₀ ℓ₀ v_in (by simp)
    have hlhs : valAllSymBs ((Val.borrowShr ℓ₀ τ₀).expandShrLoans As) = [] := by
      rw [Val.expandShrLoans_borrowShr_of_some hf]
      exact projOutputDag_canUnfoldShared_valAllSymBs_aux (absListLoanShrCount As) hinner hunf
        (fun r hr => hregs r (by simp [Ty.allRegions, hr]))
        fun r hr ℓ w hw => hfsl r hr ℓ w (List.mem_append_right _ hw)
    have hbase := projOutputDag_canUnfoldShared_valAllSymBs_base (regions := regions) hinner hunf
    have hrhs : (regions.flatMap fun r =>
        ((if r == ρ₀ then [Val.loanShr ℓ₀ v_in] else []) ++ (A_in r).1).flatMap valAllSymBs) = [] :=
      List.flatMap_eq_nil_iff.mpr fun r hr => by
        rw [List.flatMap_append]
        have hh : (if r == ρ₀ then [Val.loanShr ℓ₀ v_in] else []).flatMap valAllSymBs = [] := by
          split <;> simp [valAllSymBs, hbase.1]
        rw [hh, hbase.2 r hr]; rfl
    rw [hlhs, valAllSymBs, hrhs, List.nil_append]
  | _, _, _, _, @ProjOutputDag.pair _ _ _ _ _ A₀ A₁ _ _ h₀ h₁ _, hregs, hfsl => by
    have h0 := ProjOutputDag.valAllSymBs_expandShrLoans_perm hndR h₀
      (fun r hr => hregs r (by simp [Ty.allRegions, hr]))
      fun r hr ℓ w hw => hfsl r hr ℓ w (List.mem_append_left _ hw)
    have h1 := ProjOutputDag.valAllSymBs_expandShrLoans_perm hndR h₁
      (fun r hr => hregs r (by simp [Ty.allRegions, hr]))
      fun r hr ℓ w hw => hfsl r hr ℓ w (List.mem_append_right _ hw)
    rw [Val.expandShrLoans_pair]; simp only [valAllSymBs]
    have hcat : (regions.flatMap fun r => ((A₀ r).1 ++ (A₁ r).1).flatMap valAllSymBs).Perm
        ((regions.flatMap fun r => (A₀ r).1.flatMap valAllSymBs) ++
         (regions.flatMap fun r => (A₁ r).1.flatMap valAllSymBs)) := by
      clear h0 h1 hregs hfsl hndR
      induction regions with
      | nil => simp
      | cons r rs ih =>
        simp only [List.flatMap_cons]
        rw [List.flatMap_append]
        refine (List.Perm.append .rfl ih).trans ?_
        exact List.perm_iff_count.mpr fun a => by simp only [List.count_append]; omega
    exact ((h0.append h1).trans (List.perm_iff_count.mpr fun a => by
      simp only [List.count_append]; omega)).trans (List.Perm.append .rfl hcat.symm)

theorem callSymbolicDag_shrs_sym {retTy : Ty} {v_out : Val}
    {A_out : RegionVar → List Val × List AbsProj} {P_out : RegionVar → List AbsProj}
    {v_ret_llbc : LLBC.Val} {hv_ret : DataVal}
    {shrRets : List (RegionVar × LLBC.Loan × PosFrac × LLBC.Val)}
    {muts : List RetMutLeafDag} {shrs : List RetShrLeafDag}
    {syms : List RetSymLeafDag} {symBs : List RetSymBLeafDag}
    {As : List RegionAbs} {ρ_backs ρ_abs : SemEnv Eff}
    (hb : RetOutBundleDag retTy v_out A_out P_out v_ret_llbc hv_ret shrRets muts shrs syms symBs)
    (hfsl_mem : ∀ e ∈ shrs, As.findSome? (fun A => A.vals.findSome? (Val.findSharedLoan? e.ℓ_out)) =
      some e.v_in)
    (hρ_abs_eq : ρ_abs = SemEnv.bindValSyms (v_out.expandShrLoans As) hv_ret ρ_backs) :
    ∀ s ∈ syms, ρ_abs.getVar (.sym s.σ) = some s.hv ∧ DataValHasTy s.hv (eraseTyData s.τ) := by
  have hbind := (hb.bind_syms As ρ_backs.vars hfsl_mem).1
  intro s hs
  have hget : ρ_abs.getVar (.sym s.σ) = some s.hv := by
    rw [hρ_abs_eq]; simp only [SemEnv.getVar, SemEnv.bindValSyms]
    exact hbind s hs
  exact ⟨hget, s.hdt⟩

omit Eff [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] in
private theorem valContainsSym_of_valContainsSymWithTy_dag {w : Val} {σ : SymId} {τ : Ty} :
    valContainsSymWithTy w σ τ = Bool.true → w.containsSym σ = Bool.true := by
  induction w with
  | lit _ | rawPtr _ _ _ | bot _ | ignored _ | loanMut _ _ | borrowShr _ _ | borrowRes _ _ =>
    intro h; cases h
  | sym σ' τ' | symB σ' τ' =>
    intro h; simp only [valContainsSymWithTy, Bool.and_eq_true, beq_iff_eq] at h
    simp [Val.containsSym, h.1]
  | pair _ _ ih₀ ih₁ =>
    intro h; simp only [valContainsSymWithTy, Bool.or_eq_true] at h
    simp only [Val.containsSym, Bool.or_eq_true]
    exact h.imp ih₀ ih₁
  | left _ _ ih | right _ _ ih | borrowMut _ _ ih | loanShr _ _ ih =>
    intro h; exact ih h

theorem callSymbolicDag_abs_sym_wf {Ω_n Ω_abs Ω' : State}
    {regions : List RegionVar} {As : List RegionAbs}
    {A_in A_out : RegionVar → List Val × List AbsProj} {P_out : RegionVar → List AbsProj}
    {v_out v_p : Val} {u : Unnamed} {dest : Place} {h : Hole} {retTy : Ty}
    {v_ret_llbc : LLBC.Val} {hv_ret hv_upd : DataVal}
    {shrRets : List (RegionVar × LLBC.Loan × PosFrac × LLBC.Val)}
    {muts : List RetMutLeafDag} {shrs : List RetShrLeafDag}
    {syms : List RetSymLeafDag} {symBs : List RetSymBLeafDag}
    {ρ_n ρ_backs ρ_abs : SemEnv Eff}
    (habs : Ω_abs = Ω_n.pushAbsList As)
    (hnotAbs : h.insideAbs = Bool.false)
    (hupd : Ω_abs.update h v_out = some Ω')
    (habs_n_wf : ∀ σ τ, (∃ A ∈ Ω_n.abs, ∃ w ∈ A.vals, valContainsSymWithTy w σ τ = Bool.true) →
      ∃ hv, ρ_n.getVar (.sym σ) = some hv ∧ DataValHasTy hv (eraseTyData τ))
    (hρ_abs_nf : ∀ σ, ¬ Ω_n.FreshSym σ → ρ_abs.getVar (.sym σ) = ρ_n.getVar (.sym σ))
    (hb : RetOutBundleDag retTy v_out A_out P_out v_ret_llbc hv_ret shrRets muts shrs syms symBs)
    (hA_in_clean : ∀ r ∈ regions, ∀ w ∈ (A_in r).1, ∀ σ τ, valContainsSymWithTy w σ τ = Bool.false)
    (hAs_shape : ∀ A ∈ As, A.vals = [] ∨ (∃ r, A.vals = (A_out r).1) ∨ ∃ r ∈ regions, A.vals = (A_in r).1 ++ (A_out r).1)
    (hfsl_mem : ∀ e ∈ shrs, As.findSome? (fun A => A.vals.findSome? (Val.findSharedLoan? e.ℓ_out)) =
      some e.v_in)
    (hρ_abs_eq : ρ_abs = SemEnv.bindValSyms (v_out.expandShrLoans As) hv_ret ρ_backs) :
    ∀ σ τ, (∃ A ∈ (Ω'.set (.unnamed u) v_p).abs, ∃ w ∈ A.vals, valContainsSymWithTy w σ τ = Bool.true) →
      ∃ hv, (ρ_abs.setVar (.prog dest.rootVar) hv_upd).getVar (.sym σ) = some hv ∧
        DataValHasTy hv (eraseTyData τ) := by
  have hno_sym_mkSym : ∀ {σ' : SymId} {τ' : Ty} {σ : SymId} {τ : Ty},
      valContainsSymWithTy (Val.mkSym σ' τ') σ τ = Bool.true → σ = σ' ∧ τ = τ' := by
    intro σ' τ' σ τ hc
    have hm : Val.mkSym σ' τ' = if τ'.hasBorrows = Bool.true then .symB σ' τ' else .sym σ' τ' := rfl
    rw [hm] at hc
    cases hbor : τ'.hasBorrows
    · simp only [hbor, Bool.false_eq_true, ↓reduceIte, valContainsSymWithTy, Bool.and_eq_true,
        beq_iff_eq] at hc
      exact ⟨hc.1.symm, hc.2.symm⟩
    · simp only [hbor, ↓reduceIte, valContainsSymWithTy, Bool.and_eq_true, beq_iff_eq] at hc
      exact ⟨hc.1.symm, hc.2.symm⟩
  have hsyms_sym := callSymbolicDag_shrs_sym hb hfsl_mem hρ_abs_eq
  have hsb_bind := (hb.bind_syms As ρ_backs.vars hfsl_mem).2.1
  intro σ τ ⟨A, hA, w, hw, hc⟩
  rw [State.set_abs, State.update_abs_eq_of_not_insideAbs hnotAbs hupd, habs] at hA
  change A ∈ Ω_n.abs ++ As at hA
  rcases List.mem_append.mp hA with hA_n | hA_As
  · have hcs := valContainsSym_of_valContainsSymWithTy_dag hc
    have hnf_n : ¬ Ω_n.FreshSym σ := fun hf => hf (.inr ⟨A, hA_n, by
      simp only [RegionAbs.containsSym, RegionAbs.containsValsSym, Bool.or_eq_true, List.any_eq_true]
      exact .inl ⟨w, hw, hcs⟩⟩)
    obtain ⟨hv, hρ_n, hty⟩ := habs_n_wf σ τ ⟨A, hA_n, w, hw, hc⟩
    exact ⟨hv, by simpa [SemEnv.getVar, SemEnv.setVar] using (hρ_abs_nf σ hnf_n).trans hρ_n, hty⟩
  · have hout_sym : ∀ {r : RegionVar} {w : Val}, w ∈ (A_out r).1 → valContainsSymWithTy w σ τ = Bool.true →
        ∃ hv, (ρ_abs.setVar (.prog dest.rootVar) hv_upd).getVar (.sym σ) = some hv ∧ DataValHasTy hv (eraseTyData τ) := by
      intro r w hw_out hc'
      rcases (hb.mut_in r w).mp hw_out with ⟨e, he, _, rfl⟩ | ⟨m, _, _, rfl⟩
      · cases hfl : e.isFlatShr
        · have hunf := (hb.unf_shr_refs e he hfl).2
          obtain ⟨s, hs, rfl, rfl⟩ := retUnfoldedValMatchDag_valContainsSymWithTy hunf _ _ hc'
          obtain ⟨hget, hty⟩ := hsyms_sym s hs
          exact ⟨s.hv, by simpa [SemEnv.getVar, SemEnv.setVar] using hget, hty⟩
        · have hvin : e.v_in = Val.mkSym e.σ_flat e.τ := e.h_flat_eq hfl
          have hhc : valContainsSymWithTy (Val.mkSym e.σ_flat e.τ) σ τ = Bool.true := hvin ▸ hc'
          obtain ⟨rfl, rfl⟩ := hno_sym_mkSym hhc
          cases hbor : e.τ.hasBorrows
          · obtain ⟨_, s, hs, heq_σ, heq_τ, _⟩ := (hb.flat_shr_refs e he hfl).1 hbor
            obtain ⟨hget, hty⟩ := hsyms_sym s hs
            rw [heq_σ] at hget; rw [heq_τ] at hty
            exact ⟨s.hv, by simpa [SemEnv.getVar, SemEnv.setVar] using hget, hty⟩
          · obtain ⟨hstm, b, hb_mem, heq_σ, heq_τ, heq_hv, _, hb_real⟩ := (hb.flat_shr_refs e he hfl).2 hbor
            have hget : ρ_abs.getVar (.sym b.σ) = some b.hv := by
              rw [hρ_abs_eq]; exact hsb_bind b hb_mem
            rw [heq_σ] at hget
            have hty : DataValHasTy b.hv (eraseTyData e.τ) := by
              rw [heq_hv]; exact symTyMatchesShr_dataValHasTy_dag hstm
            exact ⟨b.hv, by simpa [SemEnv.getVar, SemEnv.setVar] using hget, hty⟩
      · cases hc'
    rcases hAs_shape A hA_As with hnil | ⟨r, hvals⟩ | ⟨r, hr, hvals⟩
    · rw [hnil] at hw; cases hw
    · rw [hvals] at hw; exact hout_sym hw hc
    · rw [hvals] at hw
      rcases List.mem_append.mp hw with hw_in | hw_out
      · rw [hA_in_clean r hr w hw_in σ τ] at hc; cases hc
      · exact hout_sym hw_out hc

omit Eff [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] in
private theorem val_lookup_bot_step_none_dag (τ : Ty) :
    ∀ (vh : ValHole) (δ : ValStep), (Val.bot τ).lookup (vh.step δ) = none
  | .here, δ => by cases δ <;> rfl
  | .step vh' δ', δ => by
    have ih := val_lookup_bot_step_none_dag τ vh' δ'
    cases δ <;> simp [Val.lookup, ih]

/-- DAG analogue of `call_post_assign_core`, installing `As`/`v_out` into
    `OwnIntermNested` and finishing destination assignment to `branchPostSingleNested`. -/
theorem call_post_assign_core_dag
    {γt : LLBC.ThreadId} {st : Iris.Stuckness} {E : CoPset} {env : PL.Iris.VarEnv}
    {bMap : Var → Option PL.BlockId} {qTargets : FracMap}
    {L_ext : Loan → Option LLBC.Loan} {S_ext : ShrCtx} {S_sym_ext : SymCtx}
    {L L' : Loan → LLBC.Loan} {S S' : ShrCtx} {S_sym S_sym' : SymCtx}
    {uMap : Unnamed → Option LLBC.Unnamed} {ctx ctx' : NestedResCtx GF}
    {fracsEnv' loanFracsEnv : Ident → FracMap}
    {fracsAbsReq fracsAbsOut fracsReq' fracsOut' : AbsId → FracMap}
    {f_pool' : FracMap} {ls_pool : List Loan}
    {inSymBs : List SymId}
    {Ω₀ Ω_n Ω_abs Ω' : State} {ρ_n ρ_abs ρ_backs : SemEnv Eff}
    {dest : Place} {h : Hole} {u : Unnamed} {v_out v_p : Val}
    {regions : List RegionVar}
    {As : List RegionAbs}
    {A_in A_out : RegionVar → List Val × List AbsProj} {P_out : RegionVar → List AbsProj}
    {retTy : Ty} {v_ret_llbc : LLBC.Val} {vs_ret : PL.PLVal} {hv_ret dv_p : DataVal}
    {shrRets : List (RegionVar × LLBC.Loan × PosFrac × LLBC.Val)}
    {muts : List RetMutLeafDag} {shrs : List RetShrLeafDag}
    {syms : List RetSymLeafDag} {symBs : List RetSymBLeafDag}
    {inShrs : List (RegionVar × Loan × PosFrac × LLBC.Val)}
    {newEdges : List (HandoffEdge GF)}
    {R : Type} {k : ContITree Eff R} {Φ_panic : IProp GF} {Ψ : R → IProp GF}
    (CtxWF : NestedResCtx GF → Prop) (hCtxWF' : CtxWF ctx')
    (henv : EnvMatchesBMap bMap env)
    (hstep_n : EnvStepRel Ω₀ Ω_n)
    (hρ_backs_prog : ∀ x, ρ_backs.getVar (.prog x) = ρ_n.getVar (.prog x))
    (hρ_backs_sym : ∀ σ, ρ_backs.getVar (.sym σ) = ρ_n.getVar (.sym σ))
    (hρ_backs_anon : ∀ u', ρ_backs.getVar (.anon u') = ρ_n.getVar (.anon u'))
    (hρ_backs_back_old : ∀ A ∈ Ω_n.abs, ρ_backs.getBack A.absId = ρ_n.getBack A.absId)
    (hρ_peek_dest : v_p.isBot = Bool.false →
      ρ_n.getVar (.anon u) = some dv_p ∧
      ∃ hv_r, ρ_n.getVar (.prog dest.rootVar) = some hv_r ∧
        dataValLookup? hv_r (holeToValHole h) = some dv_p)
    (habs_n_wf : ∀ σ τ, (∃ A ∈ Ω_n.abs, ∃ w ∈ A.vals, valContainsSymWithTy w σ τ = Bool.true) →
      ∃ hv, ρ_n.getVar (.sym σ) = some hv ∧ DataValHasTy hv (eraseTyData τ))
    (habs : Ω_abs = Ω_n.pushAbsList As)
    (hres : ResolvePlace Ω_abs .mut dest h) (hlook : Ω_abs.lookup h = some v_p)
    (hoverwrite : v_p.canOverwriteInAssign = Bool.true)
    (hupd : Ω_abs.update h v_out = some Ω') (hfresh : Ω' (.unnamed u) = none)
    (hsize_p : v_p.sizeof = dest.ty.sizeof) (hsize_v : v_out.sizeof = dest.ty.sizeof)
    (hret_llbc_wf : v_ret_llbc.isLLBC = Bool.true ∧ v_ret_llbc.hasOuterLoan = Bool.false ∧
      v_ret_llbc.sizeof = retTy.sizeof ∧ vs_ret.length = retTy.sizeof)
    (htm_ret : TyMatchesLLBCDag retTy v_ret_llbc hv_ret)
    (hpin' : ExtSymCtxPin S_sym_ext S_sym' (Ω'.set (.unnamed u) v_p))
    (hΩ_fin : PartialStateWF (Ω'.set (.unnamed u) v_p))
    (hu_fin : (Ω'.set (.unnamed u) v_p).UniqueLoanShr)
    (hclean_fin : (Ω'.set (.unnamed u) v_p).LoanShrClean)
    (hebor_fin : (Ω'.set (.unnamed u) v_p).EnvBorrowsHaveLoan)
    (hsbor_fin : (Ω'.set (.unnamed u) v_p).SharedLoansBorrowsHaveLoan)
    (hproj_fin : StateProjWF (Ω'.set (.unnamed u) v_p))
    (hwaits_fin : (Ω'.set (.unnamed u) v_p).WaitsOnWF)
    (hpend_fin : (Ω'.set (.unnamed u) v_p).PendingProjWF)
    (hslot_fin : (Ω'.set (.unnamed u) v_p).PendingProjSlotWF)
    (habs_nr_fin : ∀ A ∈ (Ω'.set (.unnamed u) v_p).abs, ∀ w ∈ A.vals, absValNoNestedRef w = Bool.true)
    (hstatic_fin : (Ω'.set (.unnamed u) v_p).StaticRegionsWF)
    (hL_ext_dom_fin : ∀ ℓ ℓ_pl, L_ext ℓ = some ℓ_pl → (Ω'.set (.unnamed u) v_p).containsLoan ℓ)
    (hout : ProjOutputDag Ω_n retTy v_out A_out P_out)
    (hb : RetOutBundleDag retTy v_out A_out P_out v_ret_llbc hv_ret shrRets muts shrs syms symBs)
    (hA_in_clean : ∀ r ∈ regions, ∀ w ∈ (A_in r).1, ∀ σ τ, valContainsSymWithTy w σ τ = Bool.false)
    (hAs_shape : ∀ A ∈ As, A.vals = [] ∨ (∃ r, A.vals = (A_out r).1) ∨ ∃ r ∈ regions, A.vals = (A_in r).1 ++ (A_out r).1)
    (hL_old : ∀ ℓ, Ω_n.containsLoan ℓ → L' ℓ = L ℓ)
    (hS_old : ∀ ℓ, Ω_n.containsLoan ℓ → S' ℓ = S ℓ)
    (hS_not : ∀ ℓ, ℓ ∉ shrs.map RetShrLeafDag.ℓ_out → S' ℓ = S ℓ)
    (hL_shrs : ∀ e ∈ shrs, L' e.ℓ_out = e.ℓ_pl)
    (hS_shrs : ∀ e ∈ shrs, S' e.ℓ_out = some (e.u_pl, e.hv))
    (hS_sym_not : ∀ σ, σ ∉ symBs.map RetSymBLeafDag.σ → S_sym' σ = S_sym σ)
    (hS_sym_sb : ∀ b ∈ symBs, S_sym' b.σ = some b.real)
    (hctx_old : ∀ A ∈ Ω_n.abs,
      (∀ ℓ τ, (ℓ, τ) ∈ regionAbsBorrowMutTys A → isNestedMutSlot τ = Bool.true →
        ctx'.resBor ℓ = ctx.resBor ℓ) ∧
      (∀ ℓ τ R, .pendingProjLoans ℓ τ R ∈ A.projs → ctx'.resBor ℓ = ctx.resBor ℓ) ∧
      (∀ ℓ τ, (ℓ, τ) ∈ regionAbsLoanMutTys A → isNestedMutSlot τ = Bool.true →
        ctx'.resLoan ℓ = ctx.resLoan ℓ) ∧
      (∀ ℓ τ R, .pendingProjBorrows ℓ τ R ∈ A.projs →
        ctx'.resLoan ℓ = ctx.resLoan ℓ ∧ ctx'.loanChildSlot? ℓ = ctx.loanChildSlot? ℓ) ∧
      ctx'.consumers A.absId = ctx.consumers A.absId ∧
      (∀ cid, ctx'.edgeChildTys A.absId cid = ctx.edgeChildTys A.absId cid) ∧
      (∀ pid ∈ A.waitsOn, ctx'.edgeChildTys pid A.absId = ctx.edgeChildTys pid A.absId) ∧
      (∀ cid ∈ ctx.consumers A.absId, ∀ v, ctx'.remAbs A.absId cid v = ctx.remAbs A.absId cid v) ∧
      (∀ pid ∈ A.waitsOn, ∀ v, ctx'.remAbs pid A.absId v = ctx.remAbs pid A.absId v) ∧
      (∀ cid ∈ ctx.consumers A.absId, ctx'.remAbsShr A.absId cid = ctx.remAbsShr A.absId cid) ∧
      (∀ pid ∈ A.waitsOn, ctx'.remAbsShr pid A.absId = ctx.remAbsShr pid A.absId))
    (hdag_As : ∀ B ∈ As,
      (ctx'.consumers B.absId).Nodup ∧
      (∀ cid, cid ∈ ctx'.consumers B.absId ↔ ∃ C ∈ As, C.absId = cid ∧ B.absId ∈ C.waitsOn) ∧
      (∀ cid, ctx'.edgeChildTys B.absId cid = B.edgeOutTysFor cid) ∧
      ctx'.consumers B.absId = B.consumers)
    (hΩ_waits : Ω_n.WaitsOnWF)
    (hAs_no_wait_old : ∀ A ∈ Ω_n.abs, ∀ C ∈ As, C.waitsOn.contains A.absId = Bool.false)
    (hnewEdges_wf : HandoffEdgesWF (Ω_n.pushAbsList As) newEdges)
    (hnewEdges_fresh : ∀ e ∈ newEdges,
      e.prodId ∉ Ω_n.abs.map RegionAbs.absId ∧ e.consId ∉ Ω_n.abs.map RegionAbs.absId)
    (hAs_nd : (As.map RegionAbs.absId).Nodup)
    (hAs_fresh : ∀ A ∈ As, A.absId ∉ Ω_n.abs.map RegionAbs.absId)
    (hsymBs_nd : (symBs.map RetSymBLeafDag.σ).Nodup)
    (hsymBs_fresh : ∀ b ∈ symBs, Ω_n.FreshSym b.σ)
    (hval_exp_perm : (valAllSymBs (v_out.expandShrLoans As)).Perm (symBs.map RetSymBLeafDag.σ))
    (hval_split_perm : (valAllSymBs (v_out.expandShrLoans As)).Perm
      (valAllSymBs v_out ++ As.flatMap (fun A => A.vals.flatMap valAllSymBs)))
    (hAs_projs_some : ∀ A ∈ As, ∀ p ∈ A.projs, p.isPending = Bool.false →
      ∃ sr, S_sym' p.symId = some sr ∧ (p.ty.hasShrBorrows = Bool.false → ShrSpineOK p.ty sr.lv = Bool.true))
    (hreq_old : ∀ B ∈ Ω_n.abs, fracsReq' B.absId = fracsAbsReq B.absId)
    (hout_old : ∀ B ∈ Ω_n.abs, fracsOut' B.absId = fracsAbsOut B.absId)
    (hreq_new : ∀ A ∈ As, ∀ ℓ, optQpLe (fracsReq' A.absId ℓ)
      (shrFoldNested (shrs.map fun e => (e.ρ, e.ℓ_out, e.q, e.u_pl)) ℓ))
    (hfold_As : foldAbsFrac As fracsOut' = shrFoldNested inShrs)
    (he_fl : ∀ e ∈ shrs, Ω_n.FreshLoan e.ℓ_out)
    (hin_shr : ∀ x ∈ inShrs, Ω_n.containsLoanShr x.2.1)
    (hAs_ls_iff : ∀ ℓ, (∃ A ∈ As, A.containsLoanShr ℓ = Bool.true) ↔ ℓ ∈ shrs.map RetShrLeafDag.ℓ_out)
    (hL_ext_not_As : ∀ ℓ ℓ_pl, L_ext ℓ = some ℓ_pl → ∀ A ∈ As, A.containsLoanMut ℓ = Bool.false)
    (hfsl_mem : ∀ e ∈ shrs, (Ω_n.pushAbsList As).findSharedLoanVal? e.ℓ_out = some e.v_in)
    (hfsl_not : ∀ ℓ, ℓ ∉ shrs.map RetShrLeafDag.ℓ_out →
      (Ω_n.pushAbsList As).findSharedLoanVal? ℓ = Ω_n.findSharedLoanVal? ℓ)
    (hshrs_nd : (shrs.map RetShrLeafDag.ℓ_out).Nodup)
    (hL_ext_not : ∀ ℓ ℓ_pl, L_ext ℓ = some ℓ_pl → L' ℓ = L ℓ)
    (hL_ext_not_shrs : ∀ ℓ ℓ_pl, L_ext ℓ = some ℓ_pl → ℓ ∉ shrs.map RetShrLeafDag.ℓ_out)
    (h_exp_fresh : ∀ σ, (v_out.expandShrLoans As).containsSym σ = Bool.true → Ω_n.FreshSym σ)
    (h_exp_bind : ∀ e ∈ shrs, As.findSome? (fun A => A.vals.findSome? (Val.findSharedLoan? e.ℓ_out)) =
      some e.v_in)
    (hρ_abs_eq : ρ_abs = SemEnv.bindValSyms (v_out.expandShrLoans As) hv_ret ρ_backs) :
    let f_ret := shrFoldNested ((shrs.filter RetShrLeafDag.isInRet).map fun e => (e.ρ, e.ℓ_out, e.q.half, e.u_pl))
    OwnIntermNested (GF := GF) γt E L S S_sym uMap bMap ctx fracsEnv' loanFracsEnv fracsAbsReq fracsAbsOut
        f_pool' (shrFoldNested inShrs) qTargets ls_pool inSymBs L_ext S_ext Ω_n ρ_n -∗
      OwnAbsListNested γt E L' S' S_sym' ρ_abs ctx' fracsReq' fracsOut' As
        (edgesExtraOuts newEdges) (edgesExtraIns newEdges)
        (edgesExtraShrOuts newEdges) (edgesExtraShrIns newEdges) -∗
      rawShrTokBag γt (shrs.map fun e => (e.ℓ_pl, (if e.isInRet then e.q.half else e.q).toShrFrac, e.u_pl)) -∗
      rawShrTokBag γt ((symBs.flatMap RetSymBLeafDag.shrRets).map fun x => (x.2.1, x.2.2.1.toShrFrac, x.2.2.2)) -∗
      LLBC.Iris.ownVal γt v_ret_llbc vs_ret -∗
      OwnValFrac γt L' S' ρ_abs.vars f_ret v_out v_ret_llbc hv_ret S_sym' -∗
      LeanDev.ITree.Iris.wpMWith E Φ_panic
        (bindValSymsValITree (v_out.expandShrLoans As) hv_ret
          (fun ρ_sym => LeanDev.ITree.ITree.bind
            (translatePlaceUpdateITree Ω₀ dest (fun _ => .ret hv_ret) ρ_sym)
            fun dv_upd => k (ρ_sym.setVar (.prog dest.rootVar) dv_upd))
          ρ_backs)
        Ψ -∗
      LLBC.Iris.LWP γt
        ((LLBC.Iris.toRuntimePlace env (ofSymbolicPlace dest)).store (.val (.val vs_ret))) st E
        (fun w => branchPostSingleNested CtxWF γt E bMap qTargets L_ext S_ext S_sym_ext
          (Ω'.set (.unnamed u) v_p) k Φ_panic Ψ w) := by
  intro f_ret
  let f_half := shrFoldNested (shrs.map fun e => (e.ρ, e.ℓ_out, if e.isInRet then e.q.half else e.q, e.u_pl))
  iintro Hint Habs_As Hraw_half Hraw_sb Hown_ret Hvf_ret Hwp_k
  have hsym_eq : ∀ σ, Ω_n.containsSym σ → ρ_abs.getVar (.sym σ) = ρ_n.getVar (.sym σ) := by
    intro σ hc
    have hnot : (v_out.expandShrLoans As).containsSym σ = Bool.false := by
      cases hcs : (v_out.expandShrLoans As).containsSym σ with
      | false => rfl
      | true => exact False.elim (h_exp_fresh σ hcs hc)
    rw [hρ_abs_eq, getVar_bindValSyms_sym_of_containsSym_false _ _ _ hnot, hρ_backs_sym]
  have hid_eq : ∀ id v, Ω_n.get? id = some v → v.isBot = Bool.false →
      ρ_abs.getVar (identKey id) = ρ_n.getVar (identKey id) := by
    intro id _ _ _
    cases id with
    | var x => dsimp only [identKey]; rw [hρ_abs_eq, getVar_bindValSyms_prog, hρ_backs_prog]
    | unnamed u' =>
      dsimp only [identKey]
      rw [hρ_abs_eq, getVar_bindValSyms_anon_nl]
      exact hρ_backs_anon u'
  have hback_eq : ∀ A ∈ Ω_n.abs, ρ_abs.getBack A.absId = ρ_n.getBack A.absId := fun A hA => by
    rw [hρ_abs_eq]; exact hρ_backs_back_old A hA
  have hsyms_sym := callSymbolicDag_shrs_sym hb h_exp_bind hρ_abs_eq
  have hsb_bind := (hb.bind_syms As ρ_backs.vars h_exp_bind).2.1
  have he_sym_full : ∀ e ∈ shrs,
      if e.isFlatShr = Bool.false then
        RetUnfoldedValMatchDag syms shrs e.τ e.v_in e.u_pl e.hv
      else
        e.v_in = Val.mkSym e.σ_flat e.τ ∧ ρ_abs.getVar (.sym e.σ_flat) = some e.hv ∧
          (if e.τ.hasBorrows = Bool.true then
            SymTyMatchesShr e.τ e.u_pl e.hv ∧ e.τ.hasTopRef = Bool.false ∧
              ∃ b ∈ symBs, b.σ = e.σ_flat ∧ b.τ = e.τ ∧ b.hv = e.hv ∧ b.real = .shared e.u_pl []
          else ShrPlainValTy e.τ e.u_pl e.hv) ∧ e.u_pl.sizeof = e.τ.sizeof := fun e he => by
    cases hfl : e.isFlatShr
    · simp only [↓reduceIte]; exact (hb.unf_shr_refs e he hfl).2
    · simp only [Bool.true_eq_false, ↓reduceIte]
      have hok := e.h_flat_ok hfl
      refine ⟨e.h_flat_eq hfl, ?_, ?_, hok.2.2.2⟩
      · cases hbor : e.τ.hasBorrows
        · obtain ⟨_, s, hs, heq_σ, _, heq_hv⟩ := (hb.flat_shr_refs e he hfl).1 hbor
          rw [← heq_σ, ← heq_hv]; exact (hsyms_sym s hs).1
        · obtain ⟨_, b, hb_mem, heq_σ, _, heq_hv, _, _⟩ := (hb.flat_shr_refs e he hfl).2 hbor
          rw [← heq_σ, ← heq_hv, hρ_abs_eq]; exact hsb_bind b hb_mem
      · cases hbor : e.τ.hasBorrows
        · simp only [Bool.false_eq_true, ↓reduceIte]
          exact ((hb.flat_shr_refs e he hfl).1 hbor).1
        · simp only [↓reduceIte]
          obtain ⟨hstm, b, hb_mem, heq_σ, heq_τ, heq_hv, _, hb_real⟩ := (hb.flat_shr_refs e he hfl).2 hbor
          exact ⟨hstm, hok.2.2.1, ⟨b, hb_mem, heq_σ, heq_τ, heq_hv, hb_real⟩⟩
  icases OwnIntermNested.pushAbsList_dag (inSymBs := inSymBs) (syms := syms)
      (fun σ hnf => hsym_eq σ (Classical.not_not.mp hnf)) hid_eq hback_eq hL_old hS_old hS_sym_not
      hL_shrs hS_shrs hS_sym_sb hctx_old hdag_As hΩ_waits hAs_no_wait_old hnewEdges_wf hnewEdges_fresh hAs_nd hAs_fresh hsymBs_nd hsymBs_fresh
      hval_exp_perm hval_split_perm hAs_projs_some hreq_old hout_old hreq_new hfold_As
      he_fl hin_shr hAs_ls_iff hL_ext_not_As hfsl_mem hfsl_not (fun s hs => (hsyms_sym s hs).1) he_sym_full hshrs_nd
      hS_not hL_ext_not hL_ext_not_shrs $$ Hint Habs_As Hraw_half Hraw_sb with
    ⟨Hsb_out, Hint_abs⟩
  have hnotAbs : h.insideAbs = Bool.false := ResolvePlace.insideAbs_false_of_ne_imm hres (by decide)
  have hf := resolvePlace_owned_hole_facts hres (by decide)
  have hroot_id : Hole.ofRoot h.root = .id (.var dest.rootVar) := by rw [hf.1]; rfl
  obtain ⟨v_root, hv_root_abs⟩ := ResolvePlace.rootVar_lookup_isSome hres
  have hv_root_n : Ω_n.get? (.var dest.rootVar) = some v_root := by
    rw [habs] at hv_root_abs; exact hv_root_abs
  have hv_look : v_root.lookup (holeToValHole h) = some v_p := by
    have hl := hlook
    rw [State.lookup_eq_root_valLookup, hroot_id] at hl
    change (Ω_abs.get? (.var dest.rootVar)).bind (·.lookup (holeToValHole h)) = some v_p at hl
    rw [hv_root_abs] at hl; exact hl
  have hns_vh : (toLLBCValHole (holeToValHole h)).insideSharedValue = Bool.false := by
    have hns := ResolvePlace.insideSharedValue_false_of_ne_imm hres (by decide)
    rw [toLLBCValHole_insideSharedValue, holeToValHole_insideSharedValue]
    exact hns
  have hlook_root : Ω_abs.lookup (Hole.ofRoot h.root) = some v_root := by
    rw [hroot_id]; exact hv_root_abs
  obtain ⟨w_root, hw_upd, hupd_root⟩ := (State.update_eq_root_valUpdate_of_lookup hlook_root).mp hupd
  have hΩ'_eq : Ω' = Ω_abs.set (.var dest.rootVar) w_root := by
    rw [hroot_id] at hupd_root
    simp only [State.update, State.set, Option.some.injEq] at hupd_root
    exact hupd_root.symm
  have hupd_abs : Ω_abs.update h v_out = some (Ω_abs.set (.var dest.rootVar) w_root) := hΩ'_eq ▸ hupd
  have hu_abs_none : Ω_abs.get? (.unnamed u) = none := by
    have h1 : (Ω_abs.set (.var dest.rootVar) w_root) (.unnamed u) = none := hΩ'_eq ▸ hfresh
    rw [State.set_ne _ _ (fun hh => by cases hh)] at h1
    exact h1
  have hu_fin_none : (Ω_abs.set (.var dest.rootVar) w_root).get? (.unnamed u) = none := hΩ'_eq ▸ hfresh
  have ⟨hv_nosh, hv_lmut⟩ := ProjOutputDag.valHasNoLoanShr_and_noLoanMut hout
  have huniq_abs : Ω_abs.UniqueLoanShr := fun ℓ => by
    have hv_out0 : v_out.countLoanShr ℓ = 0 := val_countLoanShr_eq_zero_of_noLoanShr_nl hv_nosh
    obtain ⟨hf_b, _⟩ := state_update_hole_balance (valHoleAdditive_countLoanShr ℓ)
      hlook hupd (Hole.uniqueAbsIn_of_insideAbs_false hnotAbs)
    obtain ⟨id₀, v₀, v₀', hv₀_g, hΩ'_set, _, hbal⟩ := hf_b hnotAbs
    have hid₀_ne_u : id₀ ≠ .unnamed u := fun heq => by
      subst heq
      have hu_n' : (Ω_abs.set (.unnamed u) v₀') (.unnamed u) = none := hΩ'_set ▸ hfresh
      rw [State.set_self] at hu_n'; cases hu_n'
    have hfin_u : (Ω'.set (.unnamed u) v_p).get? (.unnamed u) = some v_p := State.set_self _ _ _
    have hfin_id₀ : (Ω'.set (.unnamed u) v_p).get? id₀ = some v₀' := by
      rw [State.set_ne _ _ hid₀_ne_u, hΩ'_set, State.set_self]
    have hget_other : ∀ id' v', id' ≠ id₀ → Ω_abs.get? id' = some v' →
        (Ω'.set (.unnamed u) v_p).get? id' = some v' := by
      intro id' v' hne hg'
      have hu' : id' ≠ .unnamed u := fun heq => by subst heq; rw [hu_abs_none] at hg'; cases hg'
      rw [State.set_ne _ _ hu', hΩ'_set, State.set_ne _ _ hne]
      exact hg'
    rcases hu_fin ℓ with ⟨hcnt, hpair, habs_f, hcross⟩
    have hcnt0 := hcnt _ _ hfin_id₀
    have hcntu := hcnt _ _ hfin_u
    have hle_sum : v₀'.countLoanShr ℓ + v_p.countLoanShr ℓ ≤ 1 := by
      by_cases hp0 : v₀'.countLoanShr ℓ = 0
      · omega
      · have hpz := hpair id₀ (.unnamed u) v₀' v_p hid₀_ne_u hfin_id₀ hfin_u (by omega)
        omega
    have hv₀_eq : v₀.countLoanShr ℓ = v₀'.countLoanShr ℓ + v_p.countLoanShr ℓ := by omega
    have habs_eq : (Ω'.set (.unnamed u) v_p).abs = Ω_abs.abs := by
      rw [State.set_abs, hΩ'_set, State.set_abs]
    refine ⟨fun id' v hg => ?_, fun id₁ id₂ v₁ v₂ hne h₁ h₂ hp₁ => ?_, habs_eq ▸ habs_f, ?_⟩
    · by_cases heq : id' = id₀
      · subst heq; rw [hv₀_g] at hg; injection hg with hv; subst hv; omega
      · exact hcnt id' v (hget_other id' v heq hg)
    · by_cases heq₁ : id₁ = id₀
      · rw [heq₁, hv₀_g] at h₁; injection h₁ with hv₁; subst hv₁
        have h₂' := hget_other id₂ v₂ (Ne.symm (heq₁ ▸ hne)) h₂
        have hid₂_ne_u : id₂ ≠ .unnamed u := fun heq => by subst heq; rw [hu_abs_none] at h₂; cases h₂
        by_cases hp_v' : v₀'.countLoanShr ℓ = 0
        · have hp_p : 1 ≤ v_p.countLoanShr ℓ := by omega
          have := hpair (.unnamed u) id₂ v_p v₂ (Ne.symm hid₂_ne_u) hfin_u h₂' hp_p
          omega
        · have := hpair id₀ id₂ v₀' v₂ (heq₁ ▸ hne) hfin_id₀ h₂' (by omega)
          omega
      · have h₁' := hget_other id₁ v₁ heq₁ h₁
        by_cases heq₂ : id₂ = id₀
        · rw [heq₂, hv₀_g] at h₂; injection h₂ with hv₂; subst hv₂
          have h10 : 1 ≤ v₁.countLoanShr ℓ := hp₁
          have h₂a := hpair id₁ id₀ v₁ v₀' (heq₂ ▸ hne) h₁' hfin_id₀ h10
          have hid₁_ne_u : id₁ ≠ .unnamed u := fun heq => by subst heq; rw [hu_abs_none] at h₁; cases h₁
          have h₂b := hpair id₁ (.unnamed u) v₁ v_p hid₁_ne_u h₁' hfin_u h10
          omega
        · exact hpair id₁ id₂ v₁ v₂ hne h₁' (hget_other id₂ v₂ heq₂ h₂) hp₁
    · rintro ⟨⟨id', v, hg, hp⟩, ha⟩
      have ha' : 1 ≤ absSumCnt (Val.countLoanShr ℓ) (Ω'.set (.unnamed u) v_p).abs := habs_eq ▸ ha
      by_cases heq : id' = id₀
      · rw [heq, hv₀_g] at hg; injection hg with hv; subst hv
        by_cases hp' : 1 ≤ v₀'.countLoanShr ℓ
        · exact hcross ⟨⟨id₀, v₀', hfin_id₀, hp'⟩, ha'⟩
        · exact hcross ⟨⟨.unnamed u, v_p, hfin_u, by omega⟩, ha'⟩
      · exact hcross ⟨⟨id', v, hget_other id' v heq hg, hp⟩, ha'⟩
  irevert Hint_abs; rw [← habs]; iintro Hint_abs
  icases OwnIntermNested.move_root_to_unnamed_ag hv_root_abs hu_abs_none $$ Hint_abs with
    ⟨Hid_root, Hclose_ag⟩
  ihave Hid_root' : (∃ bi v_llbc_root hv_root,
      ⌜bMap dest.rootVar = some bi ∧
        (v_root.isBot = Bool.false → ρ_abs.vars.lookup? (.prog dest.rootVar) = some hv_root)⌝ ∗
      (LLBC.Iris.RtLoc.block bi ↦llbc[γt]{Iris.DFrac.own 1} v_llbc_root) ∗
      OwnValLoanFrac γt L' S' ρ_abs.vars (fracsEnv' (.var dest.rootVar)) (loanFracsEnv (.var dest.rootVar))
        v_root v_llbc_root hv_root S_sym') $$ [Hid_root]
  · unfold OwnIdEntry OwnVarEntry LLBC.Iris.pointsToVar; iexact Hid_root
  icases Hid_root' with ⟨%bi, %v_llbc_root, %hv_root, ⟨%hb_bi, %hρ_root_abs⟩, Hpt, Hvlf⟩
  have hρ_tr_prog : ∀ x, ρ_backs.getVar (.prog x) = ρ_abs.vars.lookup? (.prog x) := fun x => by
    change ρ_backs.getVar (.prog x) = ρ_abs.getVar (.prog x)
    rw [hρ_abs_eq, getVar_bindValSyms_prog]
  have hρ_tr_sym : ∀ σ, Ω_n.containsSym σ →
      ρ_backs.getVar (.sym σ) = ρ_abs.vars.lookup? (.sym σ) := fun σ hc => by
    change ρ_backs.getVar (.sym σ) = ρ_abs.getVar (.sym σ)
    rw [hρ_abs_eq, getVar_bindValSyms_sym_of_containsSym_false _ _ _ (by
      cases hcs : (v_out.expandShrLoans As).containsSym σ with
      | false => rfl
      | true => exact False.elim (h_exp_fresh σ hcs hc))]
  ihave %hm_root := OwnValLoanFrac.valMatchesLLBC $$ Hvlf
  obtain ⟨hv_root', hhu_upd, hwp_upd⟩ := callSymbolic_translate_upd_nl (hv_ret := hv_ret)
    hstep_n (habs ▸ hres) hv_root_n hv_look hm_root (fun hnb => hρ_root_abs hnb)
    hρ_tr_prog hρ_tr_sym h_exp_fresh
  have hag_ret : ValLiveAgreeData (v_out.expandShrLoans As) hv_ret hv_ret := by
    refine projOutputDag_expandShrLoans_valLiveAgree As (syms := syms) h_exp_bind (fun e he => ?_) hout htm_ret
      fun r ℓ w hw => ?_
    · cases hfl : e.isFlatShr
      · simp only [↓reduceIte]; exact (hb.unf_shr_refs e he hfl).2
      · simp only [Bool.true_eq_false, ↓reduceIte]; exact e.h_flat_eq hfl
    · rcases (hb.mut_in r _).mp hw with ⟨e, he, _, heq⟩ | ⟨m, _, _, heq⟩
      · cases heq; exact ⟨e, he, rfl, rfl⟩
      · cases heq
  have hcall_eq := callRunContITree_eq Ω₀ dest As v_out k ρ_backs ρ_backs
    hag_ret (fun _ => rfl) (fun _ => rfl) hwp_upd
  rw [hcall_eq]
  let ρ_final := ρ_abs.setVar (.prog dest.rootVar) hv_root'
  have hhu_p : v_p.isBot = Bool.false → dataValLookup? hv_root (holeToValHole h) = some dv_p := by
    intro hnb
    obtain ⟨_, hv_r, hρ_r, hlu⟩ := hρ_peek_dest hnb
    have hv_r_nb : v_root.isBot = Bool.false := by
      cases hv_k : v_root with
      | bot _ =>
        cases hvh : holeToValHole h with
        | here =>
          rw [hv_k, hvh] at hv_look
          simp only [Val.lookup, Option.some.injEq] at hv_look
          subst hv_look; cases hnb
        | step vh' δ => rw [hv_k, hvh, val_lookup_bot_step_none_dag] at hv_look; cases hv_look
      | _ => rfl
    have hρ_a : ρ_abs.getVar (.prog dest.rootVar) = some hv_root := hρ_root_abs hv_r_nb
    have hρ_a' : ρ_abs.getVar (.prog dest.rootVar) = some hv_r := by
      rw [hρ_abs_eq, getVar_bindValSyms_prog, hρ_backs_prog, hρ_r]
    rw [hρ_a'] at hρ_a; cases hρ_a; exact hlu
  have hret_sz_dest : v_ret_llbc.sizeof = dest.ty.sizeof ∧ vs_ret.length = dest.ty.sizeof := by
    have hsz_eq : retTy.sizeof = dest.ty.sizeof := (ProjOutputDag.sizeof_eq hout).symm.trans hsize_v
    exact ⟨hret_llbc_wf.2.2.1.trans hsz_eq, hret_llbc_wf.2.2.2.trans hsz_eq⟩
  iapply LLBC.Iris.ltwp_to_lwp
  imod (LLBC.Iris.llbcThread_pack_anon_ownVal hret_llbc_wf.1) $$ Hown_ret with
    ⟨%u_ret, #Hvc_ret, Hanon_ret⟩
  ihave Hpost : (∀ (uMap' : Unnamed → Option LLBC.Unnamed)
        (fracsEnv' loanFracsEnv' : Ident → FracMap),
      OwnStateNested γt E L' S' S_sym' uMap' bMap ctx' fracsEnv' loanFracsEnv' fracsReq' fracsOut'
          (FracMap.add f_half f_pool') qTargets (dedupLoansN (ls_pool ++ shrs.map RetShrLeafDag.ℓ_out))
          L_ext S_ext ((Ω_abs.set (.var dest.rootVar) w_root).set (.unnamed u) v_p) ρ_final -∗
        branchPostSingleNested CtxWF γt E bMap qTargets L_ext S_ext S_sym_ext
          (Ω'.set (.unnamed u) v_p) k Φ_panic Ψ .unit) $$ [Hwp_k]
  · iintro %uMap' %fracsEnv'' %loanFracsEnv' Hown_fin
    have hρ_final_abs_sym : ∀ σ τ,
        (∃ A ∈ ((Ω_abs.set (.var dest.rootVar) w_root).set (.unnamed u) v_p).abs,
          ∃ w ∈ A.vals, valContainsSymWithTy w σ τ = Bool.true) →
        ∃ hv, ρ_final.getVar (.sym σ) = some hv ∧ DataValHasTy hv (eraseTyData τ) := by
      intro σ τ ⟨A, hA, w, hw, hc⟩
      exact callSymbolicDag_abs_sym_wf habs hnotAbs hupd habs_n_wf
        (fun σ' hnf => hsym_eq σ' (Classical.not_not.mp hnf)) hb hA_in_clean hAs_shape
        h_exp_bind hρ_abs_eq σ τ ⟨A, hΩ'_eq ▸ hA, w, hw, hc⟩
    ihave Hfr_fin : OwnStateNestedBaseFrameAt γt E bMap qTargets L_ext S_ext ctx'
        ((Ω_abs.set (.var dest.rootVar) w_root).set (.unnamed u) v_p) ρ_final S_sym_ext $$ [Hown_fin]
    · unfold OwnStateNestedBaseFrameAt
      iexists L', S', S_sym', uMap', fracsEnv'', loanFracsEnv', fracsReq', fracsOut',
        (FracMap.add f_half f_pool'), (dedupLoansN (ls_pool ++ shrs.map RetShrLeafDag.ℓ_out))
      isplitl []
      · ipureintro; exact hΩ'_eq ▸ hpin'
      · iexact Hown_fin
    icases (NestedReorgBaseWF.of_frame_and_abs_nl (hΩ'_eq ▸ hΩ_fin) (hΩ'_eq ▸ hu_fin)
        (hΩ'_eq ▸ hclean_fin) (hΩ'_eq ▸ hebor_fin) (hΩ'_eq ▸ hsbor_fin) hρ_final_abs_sym
        (hΩ'_eq ▸ hproj_fin) (hΩ'_eq ▸ hwaits_fin) (hΩ'_eq ▸ hpend_fin)
        (hΩ'_eq ▸ hslot_fin) (hΩ'_eq ▸ habs_nr_fin) (hΩ'_eq ▸ hstatic_fin)) $$ Hfr_fin with
      ⟨%hnwf_fin, Hfr_fin⟩
    dsimp only [branchPostSingleNested]
    iright
    iexists ρ_final, ctx'
    isplitl []
    · ipureintro; exact ⟨rfl, hΩ'_eq ▸ hnwf_fin, hCtxWF'⟩
    · isplitl [Hfr_fin]
      · rw [← hΩ'_eq]; iexact Hfr_fin
      · irevert Hwp_k; rw [← hρ_abs_eq]; iintro Hwp_k; iexact Hwp_k
  iapply (stmt_assign_nested_finish (S₁ := { Ω := Ω_abs, ρ := ρ_abs }) (ρ_final := ρ_final)
    hres hlook hupd_abs huniq_abs hv_root_abs hv_look hns_vh hoverwrite
    hv_nosh hv_lmut hw_upd hu_fin_none hsize_p hsize_v hb_bi (henv dest.rootVar bi hb_bi)
    hhu_upd hhu_p
    (fun hnb => by
      dsimp only [ρ_final]
      rw [show (ρ_abs.setVar (.prog dest.rootVar) hv_root').getVar (.anon u) =
          ρ_abs.getVar (.anon u) from by simp [SemEnv.getVar, SemEnv.setVar],
        hρ_abs_eq, getVar_bindValSyms_anon_nl, hρ_backs_anon u]
      exact (hρ_peek_dest hnb).1)
    (by simp [ρ_final, SemEnv.getVar, SemEnv.setVar])
    (fun _ _ => by simp [ρ_final, SemEnv.getVar, SemEnv.setVar])
    (fun _ _ => by simp [ρ_final, SemEnv.getVar, SemEnv.setVar])
    (fun id' u' _ hne _ => by
      cases id' with
      | var x =>
        have hne_x : x ≠ dest.rootVar := fun heq => hne (heq ▸ rfl)
        simp [ρ_final, identKey, SemEnv.getVar, SemEnv.setVar, hne_x]
      | unnamed _ => simp [ρ_final, identKey, SemEnv.getVar, SemEnv.setVar, DataEnv.lookup?_set])
    (fun _ _ => rfl)
    (fun ℓ ℓ_pl hLe => hΩ'_eq ▸ hL_ext_dom_fin ℓ ℓ_pl hLe))
    $$ Hpost Hvc_ret Hanon_ret Hvf_ret Hsb_out Hpt Hvlf Hclose_ag

end DagCallPostAssign

end LeanDev.LLBCSharp.IrisWP




