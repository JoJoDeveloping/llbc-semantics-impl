import LeanDev.LLBCSharp.IrisWP.StmtSoundDag
import LeanDev.LLBCSharp.IrisWP.StmtSoundDagWF
import LeanDev.LLBCSharp.IrisWP.StmtSoundNestedCallFront

/-!
# Stage 2b General-DAG Call Pre-Extraction & Branch-2 Bridge (`StmtSoundDagPre`)

Companion module to `StmtSoundDag`, `StmtSoundDagWF`, and `StmtSoundNestedCallFront`
handling the entire pre-call half of `SymEvalStmtITree.callSymbolicDag` (`CallDagSoundProp`):

1. **Section 1 (`DagPreFunSpecBridge`):** Branch-2 (`isStage1bNested2Sig`) ↔ Branch-3
   (`wellShapedDagSig`, `TyMatchesLLBCDag`, `llbcShrLeavesDag`) adapters and
   `funSpecPreNested_of_dag_pre`, plus `InstSigDag` / `wellShapedDagSig` guard extraction
   (`wsDag_callArgsDag_guards`).
2. **Section 2 (`DagPreCallExtract`):** `call_dag_pre_extract` (pre-call argument extraction via
   `callArgsDag_extract` → `funSpecPreNested`, caller `OwnIntermNested` frame preservation,
   `inBorLoans` borrow-ownership & `PendingProjWF` disjointness, `ps_dir` / `ps_nest` disjointness,
   and `ShrSpineOK`), plus `DagCallPostHook` and `stmt_callSymbolicDag_of_postHook` discharging
   `CallDagSoundProp`.
-/

namespace LeanDev.LLBCSharp.IrisWP

open _root_.Iris _root_.Iris.Std _root_.Iris.Algebra _root_.Iris.BI
open _root_.Iris.ProofMode
open LeanDev.LLBCSharp

/-! ## Section 1: Branch-2 ↔ Branch-3 `funSpecPreNested` Bridge & `wellShapedDagSig` Guards -/

section DagPreFunSpecBridge

variable {hlc : HasLC} {GF : BundledGFunctors} [LLBC.Iris.LLBCGS hlc GF]
  {Eff : LeanDev.ITree.Effect} [LeanDev.ITree.Iris.HasMagicSpecs GF Eff]

omit hlc [LLBC.Iris.LLBCGS hlc GF] Eff [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] in
theorem Ty.nestedMutShapeOk_and_hasNestedMut_false_imp_flatMut :
    ∀ {τ : Ty}, τ.nestedMutShapeOk = Bool.true → τ.hasNestedMut = Bool.false →
      τ.flatMut = Bool.true
  | .bool, _, _ | .int, _, _ | .unit, _, _ | .rawPtr _, _, _ => rfl
  | .unsafeCell _, hsh, _ => hsh
  | .ref _ _, hsh, _ | .adt _, hsh, _ => hsh
  | .pair τ₀ τ₁, hsh, hnm => by
    simp only [Ty.nestedMutShapeOk, Bool.and_eq_true] at hsh
    simp only [Ty.hasNestedMut, Bool.or_eq_false_iff] at hnm
    simp [Ty.flatMut,
      Ty.nestedMutShapeOk_and_hasNestedMut_false_imp_flatMut hsh.1 hnm.1,
      Ty.nestedMutShapeOk_and_hasNestedMut_false_imp_flatMut hsh.2 hnm.2]
  | .sum τ₀ τ₁, hsh, hnm => by
    simp only [Ty.nestedMutShapeOk, Bool.and_eq_true] at hsh
    simp only [Ty.hasNestedMut, Bool.or_eq_false_iff] at hnm
    simp [Ty.flatMut,
      Ty.nestedMutShapeOk_and_hasNestedMut_false_imp_flatMut hsh.1 hnm.1,
      Ty.nestedMutShapeOk_and_hasNestedMut_false_imp_flatMut hsh.2 hnm.2]
  | .refMut _ τ_in, hsh, hnm => by
    dsimp only [Ty.nestedMutShapeOk] at hsh
    simp only [Ty.hasNestedMut, Bool.or_eq_false_iff, Bool.and_eq_false_iff] at hnm
    have hflat_in := Ty.nestedMutShapeOk_and_hasNestedMut_false_imp_flatMut hsh hnm.2
    have hnb : τ_in.hasBorrows = Bool.false := by
      rcases hnm.1 with hb | hf
      · exact hb
      · rw [hf] at hflat_in; cases hflat_in
    simp [Ty.flatMut, hnb]

omit hlc [LLBC.Iris.LLBCGS hlc GF] Eff [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] in
theorem Ty.hasNestedMut_false_and_hasMutBorrows_false_imp_noNestedMutInSum :
    ∀ {τ : Ty}, τ.hasNestedMut = Bool.false → τ.hasMutBorrows = Bool.false →
      τ.noNestedMutInSum = Bool.true
  | .bool, _, _ | .int, _, _ | .unit, _, _ | .rawPtr _, _, _ | .adt _, _, _ => rfl
  | .pair _ _, hnm, hmb => by
    simp only [Ty.hasNestedMut, Bool.or_eq_false_iff] at hnm
    simp only [Ty.hasMutBorrows, Bool.or_eq_false_iff] at hmb
    simp [Ty.noNestedMutInSum,
      Ty.hasNestedMut_false_and_hasMutBorrows_false_imp_noNestedMutInSum hnm.1 hmb.1,
      Ty.hasNestedMut_false_and_hasMutBorrows_false_imp_noNestedMutInSum hnm.2 hmb.2]
  | .sum _ _, hnm, hmb => by
    simp only [Ty.hasNestedMut, Bool.or_eq_false_iff] at hnm
    simp only [Ty.hasMutBorrows, Bool.or_eq_false_iff] at hmb
    simp [Ty.noNestedMutInSum, hnm.1, hnm.2, hmb.1, hmb.2]
  | .ref _ _, hnm, _ => by simp [Ty.noNestedMutInSum, Ty.hasNestedMut] at hnm ⊢; exact hnm
  | .unsafeCell _, hnm, _ => by simp [Ty.noNestedMutInSum, Ty.hasNestedMut] at hnm ⊢; exact hnm
  | .refMut _ _, _, hmb => by simp [Ty.hasMutBorrows] at hmb

omit hlc [LLBC.Iris.LLBCGS hlc GF] Eff [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] in
theorem TyMatchesLLBCDag.to_tyMatchesLLBC_of_noNestedMutInSum :
    ∀ {τ : Ty} {v_llbc : LLBC.Val} {hv : DataVal},
      τ.noNestedMutInSum = Bool.true → TyMatchesLLBCDag τ v_llbc hv → TyMatchesLLBC τ v_llbc hv
  | _, _, _, _, .plain hnb hp => .plain hnb hp
  | .pair _ _, _, _, hns, .pair h0 h1 => by
    simp only [Ty.noNestedMutInSum, Bool.and_eq_true] at hns
    exact .pair (h0.to_tyMatchesLLBC_of_noNestedMutInSum hns.1)
      (h1.to_tyMatchesLLBC_of_noNestedMutInSum hns.2)
  | _, _, _, _, .mut hnb hp => .mut hnb hp
  | _, _, _, _, .shr hnb => .shr hnb
  | .sum _ _, _, _, hns, .left h0 hsz => by
    simp only [Ty.noNestedMutInSum, Bool.and_eq_true, Bool.not_eq_true'] at hns
    have hns0 := Ty.hasNestedMut_false_and_hasMutBorrows_false_imp_noNestedMutInSum hns.1.1.1 hns.1.2
    exact .left (h0.to_tyMatchesLLBC_of_noNestedMutInSum hns0) hsz
  | .sum _ _, _, _, hns, .right h1 hsz => by
    simp only [Ty.noNestedMutInSum, Bool.and_eq_true, Bool.not_eq_true'] at hns
    have hns1 := Ty.hasNestedMut_false_and_hasMutBorrows_false_imp_noNestedMutInSum hns.1.1.2 hns.2
    exact .right (h1.to_tyMatchesLLBC_of_noNestedMutInSum hns1) hsz
  | _, _, _, _, .adt hbor heq hmv hlen => .adt hbor heq hmv hlen
  | .refMut _ τ_in, _, _, hns, .mutProj hbor hshape hown => by
    simp only [Ty.noNestedMutInSum, Bool.and_eq_true, Bool.not_eq_true'] at hns
    exact .mutProj hbor
      (Ty.nestedMutShapeOk_and_hasNestedMut_false_imp_flatMut hshape hns.1) hown
  | _, _, _, _, .shrProj hbor hflat hdt => .shrProj hbor hflat hdt

omit hlc [LLBC.Iris.LLBCGS hlc GF] Eff [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] in
private theorem llbcShrLeavesDag_eq_nil_of_hasRef_false_pre :
    ∀ {τ : Ty} {v : LLBC.Val} {hv : DataVal},
      τ.hasRef = Bool.false → llbcShrLeavesDag τ v hv = []
  | .pair _ _, v, hv, hnr => by
    simp only [Ty.hasRef, Bool.or_eq_false_iff] at hnr
    cases v <;> cases hv <;> simp [llbcShrLeavesDag,
      llbcShrLeavesDag_eq_nil_of_hasRef_false_pre hnr.1,
      llbcShrLeavesDag_eq_nil_of_hasRef_false_pre hnr.2]
  | .sum _ _, v, hv, hnr => by
    simp only [Ty.hasRef, Bool.or_eq_false_iff] at hnr
    cases v <;> cases hv <;> simp [llbcShrLeavesDag,
      llbcShrLeavesDag_eq_nil_of_hasRef_false_pre hnr.1,
      llbcShrLeavesDag_eq_nil_of_hasRef_false_pre hnr.2]
  | .ref _ _, _, _, hnr => by simp [Ty.hasRef] at hnr
  | .refMut _ _, v, hv, hnr => by
    dsimp only [Ty.hasRef] at hnr
    cases v <;> simp [llbcShrLeavesDag, hnr]
  | .bool, v, hv, _ | .int, v, hv, _ | .unit, v, hv, _ | .rawPtr _, v, hv, _
  | .unsafeCell _, v, hv, _ | .adt _, v, hv, _ => by cases v <;> cases hv <;> rfl

omit hlc [LLBC.Iris.LLBCGS hlc GF] Eff [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] in
private theorem llbcShrLeavesNested_eq_nil_of_hasBorrows_false_pre :
    ∀ {τ : Ty} {v : LLBC.Val} {hv : DataVal},
      τ.hasBorrows = Bool.false → llbcShrLeavesNested τ v hv = []
  | .pair _ _, v, hv, hb => by
    simp only [Ty.hasBorrows, Bool.or_eq_false_iff] at hb
    cases v <;> cases hv <;> simp [llbcShrLeavesNested,
      llbcShrLeavesNested_eq_nil_of_hasBorrows_false_pre hb.1,
      llbcShrLeavesNested_eq_nil_of_hasBorrows_false_pre hb.2]
  | .sum _ _, v, hv, hb => by
    simp only [Ty.hasBorrows, Bool.or_eq_false_iff] at hb
    cases v <;> cases hv <;> simp [llbcShrLeavesNested,
      llbcShrLeavesNested_eq_nil_of_hasBorrows_false_pre hb.1,
      llbcShrLeavesNested_eq_nil_of_hasBorrows_false_pre hb.2]
  | .ref _ _, _, _, hb | .refMut _ _, _, _, hb => by simp [Ty.hasBorrows] at hb
  | .bool, v, hv, _ | .int, v, hv, _ | .unit, v, hv, _ | .rawPtr _, v, hv, _
  | .unsafeCell _, v, hv, _ | .adt _, v, hv, _ => by cases v <;> cases hv <;> rfl

omit hlc [LLBC.Iris.LLBCGS hlc GF] Eff [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] in
theorem llbcShrLeavesNested_eq_llbcShrLeavesDag_of_noNestedMutInSum :
    ∀ {τ : Ty} {v_llbc : LLBC.Val} {hv : DataVal},
      τ.noNestedMutInSum = Bool.true → TyMatchesLLBCDag τ v_llbc hv →
      llbcShrLeavesNested τ v_llbc hv = llbcShrLeavesDag τ v_llbc hv
  | .pair _ _, _, _, hns, .pair h0 h1 => by
    simp only [Ty.noNestedMutInSum, Bool.and_eq_true] at hns
    simp only [llbcShrLeavesNested, llbcShrLeavesDag,
      llbcShrLeavesNested_eq_llbcShrLeavesDag_of_noNestedMutInSum hns.1 h0,
      llbcShrLeavesNested_eq_llbcShrLeavesDag_of_noNestedMutInSum hns.2 h1]
  | .sum _ _, _, _, hns, .left h0 _ => by
    simp only [Ty.noNestedMutInSum, Bool.and_eq_true, Bool.not_eq_true'] at hns
    have hns0 := Ty.hasNestedMut_false_and_hasMutBorrows_false_imp_noNestedMutInSum hns.1.1.1 hns.1.2
    simp only [llbcShrLeavesNested, llbcShrLeavesDag]
    exact llbcShrLeavesNested_eq_llbcShrLeavesDag_of_noNestedMutInSum hns0 h0
  | .sum _ _, _, _, hns, .right h1 _ => by
    simp only [Ty.noNestedMutInSum, Bool.and_eq_true, Bool.not_eq_true'] at hns
    have hns1 := Ty.hasNestedMut_false_and_hasMutBorrows_false_imp_noNestedMutInSum hns.1.1.2 hns.2
    simp only [llbcShrLeavesNested, llbcShrLeavesDag]
    exact llbcShrLeavesNested_eq_llbcShrLeavesDag_of_noNestedMutInSum hns1 h1
  | .refMut _ τ_in, .borrowMut _ v_in, hv, _, .mut hnb _ => by
    simp [llbcShrLeavesNested, llbcShrLeavesDag, hnb, Ty.hasRef_eq_false_of_hasBorrows_false hnb]
  | .refMut _ τ_in, .borrowMut _ v_in, hv, hns, .mutProj hbor hshape _ => by
    simp only [Ty.noNestedMutInSum, Bool.and_eq_true, Bool.not_eq_true'] at hns
    have hflat := Ty.nestedMutShapeOk_and_hasNestedMut_false_imp_flatMut hshape hns.1
    dsimp only [llbcShrLeavesNested, llbcShrLeavesDag]
    rw [hbor, hflat]
    simp only [Bool.and_self, ↓reduceIte]
    cases hhr : τ_in.hasRef with
    | true => simp [llbcShrLeavesDag_eq_llbcShrLeaves]
    | false =>
      rw [← llbcShrLeavesDag_eq_llbcShrLeaves, llbcShrLeavesDag_eq_nil_of_hasRef_false_pre hhr]
      rfl
  | _, _, _, _, .plain hnb _ => by
    rw [llbcShrLeavesNested_eq_nil_of_hasBorrows_false hnb,
      llbcShrLeavesDag_eq_nil_of_hasRef_false_pre (Ty.hasRef_eq_false_of_hasBorrows_false hnb)]
  | .ref _ _, .borrowShr _, _, _, .shr _ => rfl
  | .ref _ _, .borrowShr _, _, _, .shrProj _ _ _ => rfl
  | .adt _, .adt _ _ _ _, _, _, .adt _ _ _ _ => rfl

omit hlc [LLBC.Iris.LLBCGS hlc GF] Eff [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] in
theorem forall₂_tyMatchesLLBC_of_dag_noNestedMutInSum :
    ∀ {ps : List (Var × Ty)} {zs : List (LLBC.Val × DataVal)},
      (∀ τ ∈ ps.map Prod.snd, τ.noNestedMutInSum = Bool.true) →
      List.Forall₂ (fun τ v_hv => TyMatchesLLBCDag τ v_hv.1 v_hv.2) (ps.map Prod.snd) zs →
      List.Forall₂ (fun p v_hv => TyMatchesLLBC p.2 v_hv.1 v_hv.2) ps zs
  | [], [], _, .nil => .nil
  | _ :: _, _ :: _, hns, .cons hhd htl =>
    .cons (hhd.to_tyMatchesLLBC_of_noNestedMutInSum (hns _ (by simp)))
      (forall₂_tyMatchesLLBC_of_dag_noNestedMutInSum (fun τ hτ => hns τ (by simp [hτ])) htl)

omit hlc [LLBC.Iris.LLBCGS hlc GF] Eff [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] in
theorem flatMap_llbcShrLeavesNested_eq_dag_of_noNestedMutInSum :
    ∀ {ps : List (Var × Ty)} {zs : List (LLBC.Val × DataVal)},
      (∀ τ ∈ ps.map Prod.snd, τ.noNestedMutInSum = Bool.true) →
      List.Forall₂ (fun τ v_hv => TyMatchesLLBCDag τ v_hv.1 v_hv.2) (ps.map Prod.snd) zs →
      (ps.zip zs).flatMap (fun q => llbcShrLeavesNested q.1.2 q.2.1 q.2.2) =
      ((ps.map Prod.snd).zip zs).flatMap (fun q => llbcShrLeavesDag q.1 q.2.1 q.2.2)
  | [], _, _, .nil => rfl
  | _ :: _, _ :: _, hns, .cons hhd htl => by
    simp only [List.zip_cons_cons, List.flatMap_cons, List.map_cons]
    rw [llbcShrLeavesNested_eq_llbcShrLeavesDag_of_noNestedMutInSum (hns _ (by simp)) hhd,
      flatMap_llbcShrLeavesNested_eq_dag_of_noNestedMutInSum (fun τ hτ => hns τ (by simp [hτ])) htl]

omit hlc [LLBC.Iris.LLBCGS hlc GF] Eff [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] in
theorem forall₂_param_tyMatchesDag_of_map_snd
    {ps : List (Var × Ty)} {zs : List (LLBC.Val × DataVal)}
    (h : List.Forall₂ (fun τ v_hv => TyMatchesLLBCDag τ v_hv.1 v_hv.2) (ps.map Prod.snd) zs) :
    List.Forall₂ (fun p v_hv => TyMatchesLLBCDag p.2 v_hv.1 v_hv.2) ps zs := by
  induction ps generalizing zs with
  | nil => cases h; exact .nil
  | cons p ps ih =>
    cases zs with
    | nil => cases h
    | cons z zs =>
      cases h with
      | cons hhd htl => exact .cons hhd (ih htl)

omit hlc [LLBC.Iris.LLBCGS hlc GF] Eff [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] in
theorem flatMap_dag_leaves_map_snd {α : Type} (f : Ty → LLBC.Val → DataVal → List α) :
    ∀ (ps : List (Var × Ty)) (zs : List (LLBC.Val × DataVal)),
      ((ps.map Prod.snd).zip zs).flatMap (fun q => f q.1 q.2.1 q.2.2) =
      (ps.zip zs).flatMap (fun q => f q.1.2 q.2.1 q.2.2)
  | [], _ => rfl
  | _ :: _, [] => rfl
  | _ :: tl, _ :: ztl => by
    simp only [List.map_cons, List.zip_cons_cons, List.flatMap_cons]
    rw [flatMap_dag_leaves_map_snd f tl ztl]

omit hlc [LLBC.Iris.LLBCGS hlc GF] Eff [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] in
theorem isStage1aFlatSig_false_of_instSigDag {Ω : State} {fd : FunDecl}
    {argVals : List Val} {As : List RegionAbs} {v_out : Val}
    (hinst : InstSigDag Ω fd.regions (fd.params.map Prod.snd) argVals fd.retTy fd.outlives As v_out) :
    fd.isStage1aFlatSig = Bool.false := by
  cases hinst with
  | mk hdag =>
    dsimp only [FunDecl.isStage1aFlatSig]
    cases hni : nestedInnerRegionsDagOf fd.regions (fd.params.map Prod.snd) fd.retTy <;>
      cases ho : fd.outlives
    · exact absurd ⟨hni, ho⟩ hdag
    · simp
    · simp
    · simp

omit hlc [LLBC.Iris.LLBCGS hlc GF] Eff [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] in
private theorem nestedMutInnerDataTysAtDag_eq_nil_of_collectNestedOuterDag_nil {r : RegionVar} :
    ∀ {τ : Ty}, τ.collectNestedOuterRegionsDag r = [] → τ.nestedMutInnerDataTysAtDag r = []
  | .pair τ₀ τ₁, h => by
    have hmem : ∀ x, x ∉ τ₀.collectNestedOuterRegionsDag r ++ τ₁.collectNestedOuterRegionsDag r := by
      intro x hm
      have : x ∈ (τ₀.collectNestedOuterRegionsDag r ++ τ₁.collectNestedOuterRegionsDag r).eraseDups :=
        List.mem_eraseDups.mpr hm
      dsimp only [Ty.collectNestedOuterRegionsDag] at h
      rw [h] at this; cases this
    have h0 : τ₀.collectNestedOuterRegionsDag r = [] :=
      List.eq_nil_iff_forall_not_mem.mpr fun x hx => hmem x (List.mem_append_left _ hx)
    have h1 : τ₁.collectNestedOuterRegionsDag r = [] :=
      List.eq_nil_iff_forall_not_mem.mpr fun x hx => hmem x (List.mem_append_right _ hx)
    simp [Ty.nestedMutInnerDataTysAtDag,
      nestedMutInnerDataTysAtDag_eq_nil_of_collectNestedOuterDag_nil h0,
      nestedMutInnerDataTysAtDag_eq_nil_of_collectNestedOuterDag_nil h1]
  | .refMut ρ' τ_in, h => by
    by_cases hcond : (ρ' != r && τ_in.hasBorrows && τ_in.nestedMutShapeOk && τ_in.containsRegion r) = Bool.true
    · dsimp only [Ty.collectNestedOuterRegionsDag] at h
      rw [hcond] at h
      simp only [↓reduceIte] at h
      have hmem : ρ' ∈ (ρ' :: τ_in.collectNestedOuterRegionsDag r).eraseDups :=
        List.mem_eraseDups.mpr List.mem_cons_self
      rw [h] at hmem; cases hmem
    · simp [Ty.nestedMutInnerDataTysAtDag, hcond]
  | .bool, _ | .int, _ | .unit, _ | .rawPtr _, _ | .sum _ _, _
  | .ref _ _, _ | .unsafeCell _, _ | .adt _, _ => rfl

omit hlc [LLBC.Iris.LLBCGS hlc GF] Eff [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] in
private theorem nestedParamInnerCleanDag_eq_true_of_collectNestedOuterDag_nil {r : RegionVar} :
    ∀ {τ : Ty}, τ.collectNestedOuterRegionsDag r = [] → Ty.nestedParamInnerCleanDag r τ = Bool.true
  | .pair τ₀ τ₁, h => by
    have hmem : ∀ x, x ∉ τ₀.collectNestedOuterRegionsDag r ++ τ₁.collectNestedOuterRegionsDag r := by
      intro x hm
      have : x ∈ (τ₀.collectNestedOuterRegionsDag r ++ τ₁.collectNestedOuterRegionsDag r).eraseDups :=
        List.mem_eraseDups.mpr hm
      dsimp only [Ty.collectNestedOuterRegionsDag] at h
      rw [h] at this; cases this
    have h0 : τ₀.collectNestedOuterRegionsDag r = [] :=
      List.eq_nil_iff_forall_not_mem.mpr fun x hx => hmem x (List.mem_append_left _ hx)
    have h1 : τ₁.collectNestedOuterRegionsDag r = [] :=
      List.eq_nil_iff_forall_not_mem.mpr fun x hx => hmem x (List.mem_append_right _ hx)
    simp [Ty.nestedParamInnerCleanDag,
      nestedParamInnerCleanDag_eq_true_of_collectNestedOuterDag_nil h0,
      nestedParamInnerCleanDag_eq_true_of_collectNestedOuterDag_nil h1]
  | .refMut ρ' τ_in, h => by
    by_cases hcond : (ρ' != r && τ_in.hasBorrows && τ_in.nestedMutShapeOk && τ_in.containsRegion r) = Bool.true
    · dsimp only [Ty.collectNestedOuterRegionsDag] at h
      rw [hcond] at h
      simp only [↓reduceIte] at h
      have hmem : ρ' ∈ (ρ' :: τ_in.collectNestedOuterRegionsDag r).eraseDups :=
        List.mem_eraseDups.mpr List.mem_cons_self
      rw [h] at hmem; cases hmem
    · simp [Ty.nestedParamInnerCleanDag, hcond]
  | .bool, _ | .int, _ | .unit, _ | .rawPtr _, _ | .sum _ _, _
  | .ref _ _, _ | .unsafeCell _, _ | .adt _, _ => rfl

omit hlc [LLBC.Iris.LLBCGS hlc GF] Eff [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] in
private theorem collectNestedOuterRegionsDag_eq_nil_of_not_inner {regions : List RegionVar}
    {paramTys : List Ty} {retTy : Ty} {r : RegionVar}
    (hr : r ∈ regions) (hnr : r ∉ nestedInnerRegionsDagOf regions paramTys retTy) :
    ∀ τ ∈ paramTys, τ.collectNestedOuterRegionsDag r = [] := by
  have hnot : (outerRegionsOfInnerDag (paramTys.map (fun τ => ("", τ))) retTy r).isEmpty = Bool.true := by
    cases he : (outerRegionsOfInnerDag (paramTys.map (fun τ => ("", τ))) retTy r).isEmpty
    · exfalso
      apply hnr
      refine List.mem_filter.mpr ⟨hr, ?_⟩
      simp [isNestedInnerRegionDag, he]
    · rfl
  rw [List.isEmpty_iff] at hnot
  dsimp only [outerRegionsOfInnerDag] at hnot
  intro τ hτ
  cases hlist : τ.collectNestedOuterRegionsDag r with
  | nil => rfl
  | cons x _ =>
    have hx_mem : x ∈ ((paramTys.map (fun τ => ("", τ))).flatMap
        (fun (_, τ) => τ.collectNestedOuterRegionsDag r) ++ retTy.collectNestedOuterRegionsDag r).eraseDups := by
      refine List.mem_eraseDups.mpr (List.mem_append_left _ (List.mem_flatMap.mpr ?_))
      exact ⟨("", τ), List.mem_map.mpr ⟨τ, hτ, rfl⟩, by simp [hlist]⟩
    rw [hnot] at hx_mem
    cases hx_mem

omit hlc [LLBC.Iris.LLBCGS hlc GF] Eff [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] in
theorem wsDag_callArgsDag_guards {regions : List RegionVar} {paramTys : List Ty}
    {retTy : Ty} {outlives : List (RegionVar × RegionVar)}
    (hdag : ¬ (nestedInnerRegionsDagOf regions paramTys retTy = [] ∧ outlives = []))
    (hwsDag : wellShapedDagSig regions paramTys retTy outlives = Bool.true) :
    paramTys.all Ty.noNestedMutInSumDag = Bool.true ∧
    paramTys.all Ty.noDeepAdtShr = Bool.true ∧
    (∀ r ∈ regions, paramTys.flatMap (Ty.nestedMutInnerDataTysAtDag r) = [] ∨
      paramTys.all (fun τ => !τ.mayEmitDirectMutProjDag r) = Bool.true) ∧
    (∀ r ∈ regions, paramTys.all (Ty.nestedParamInnerCleanDag r) = Bool.true) := by
  have hunf := wellShapedDagSig_unfold_ne hdag hwsDag
  have hdeep := wellShapedDagSig_params_noDeepAdtShr hdag hwsDag
  refine ⟨List.all_eq_true.mpr hunf.2.2.1, List.all_eq_true.mpr hdeep, ?_, ?_⟩
  · intro r hr
    by_cases hr_ni : r ∈ nestedInnerRegionsDagOf regions paramTys retTy
    · rcases (hunf.2.2.2.2.2.1 r hr_ni).2.2.2.1 with h_emp | h_all
      · exact .inl (List.isEmpty_iff.mp h_emp)
      · exact .inr (List.all_eq_true.mpr fun τ hτ => by simp [h_all τ hτ])
    · refine .inl (List.flatMap_eq_nil_iff.mpr fun τ hτ => ?_)
      exact nestedMutInnerDataTysAtDag_eq_nil_of_collectNestedOuterDag_nil
        (collectNestedOuterRegionsDag_eq_nil_of_not_inner hr hr_ni τ hτ)
  · intro r hr
    rw [List.all_eq_true]
    by_cases hr_ni : r ∈ nestedInnerRegionsDagOf regions paramTys retTy
    · exact (hunf.2.2.2.2.2.1 r hr_ni).2.2.1
    · intro τ hτ
      exact nestedParamInnerCleanDag_eq_true_of_collectNestedOuterDag_nil
        (collectNestedOuterRegionsDag_eq_nil_of_not_inner hr hr_ni τ hτ)

/-- Assemble `funSpecPreNested γt E fnEnv i` (for either Branch 2 `isStage1bNested2Sig = true`
    or Branch 3 `isStage1bNested2Sig = false`) from Stage 2b DAG extraction facts. -/
theorem funSpecPreNested_of_dag_pre {γt : LLBC.ThreadId} {E : CoPset} {prog : Prog}
    {fnEnv : FnEnv Eff} {i : FunSpecIdxNested (hlc := hlc) (GF := GF) (Eff := Eff) prog}
    {f_sem : FnSem Eff}
    (hfl_f : i.fd.isStage1aFlatSig = Bool.false)
    (hfn_sem : fnEnv i.fnName = some f_sem)
    (hlen_l : i.arg_llbcs.length = i.fd.params.length)
    (hlen_h : i.arg_hvs.length = i.fd.params.length)
    (hwsDag : wellShapedDagSig i.fd.regions (i.fd.params.map Prod.snd) i.fd.retTy i.fd.outlives = Bool.true)
    (htm_dag : List.Forall₂ (fun τ v_hv => TyMatchesLLBCDag τ v_hv.1 v_hv.2)
      (i.fd.params.map Prod.snd) (i.arg_llbcs.zip i.arg_hvs))
    (hsm_dag : ShrTokMatch i.shrArgs
      (((i.fd.params.map Prod.snd).zip (i.arg_llbcs.zip i.arg_hvs)).flatMap
        fun q => llbcShrLeavesDag q.1 q.2.1 q.2.2)) :
    ([∗list] p ∈ i.arg_pls.zip i.arg_llbcs,
      ⌜p.2.isLLBC = Bool.true⌝ ∗ LLBC.Iris.ownVal γt p.2 p.1) ∗
    rawShrTokBag γt (i.shrArgs.map fun x => (x.2.1, x.2.2.1.toShrFrac, x.2.2.2)) ∗
    ▷ LeanDev.ITree.Iris.wpMWith E i.Φ_panic (f_sem i.arg_hvs) i.Ψ_itree ⊢
      funSpecPreNested (hlc := hlc) (GF := GF) γt E fnEnv i := by
  iintro ⟨Hown, Hraw, Hwp⟩
  dsimp only [funSpecPreNested]
  iexists f_sem
  isplitl []
  · ipureintro
    by_cases hisN2 : i.fd.isStage1bNested2Sig = Bool.true
    · have hisN2_un :
          !(nestedInnerRegionsOf i.fd.regions (i.fd.params.map Prod.snd) i.fd.retTy).isEmpty = Bool.true ∧
          wellShapedNested2Sig i.fd.regions (i.fd.params.map Prod.snd) i.fd.retTy = Bool.true := by
        have h' := hisN2
        simp only [FunDecl.isStage1bNested2Sig, Bool.and_eq_true] at h'
        exact ⟨h'.1.1.1, h'.1.2⟩
      have hne_ni : nestedInnerRegionsOf i.fd.regions (i.fd.params.map Prod.snd) i.fd.retTy ≠ [] := by
        intro hnil
        rw [hnil] at hisN2_un
        simp at hisN2_un
      have hns_p := wellShapedNested2Sig_params_noNestedMutInSum hne_ni hisN2_un.2
      refine ⟨hfn_sem, hlen_l, hlen_h, ?_, ?_, ?_⟩
      · simp only [hfl_f, hisN2, Bool.false_eq_true, ↓reduceIte]; exact hisN2_un.2
      · simp only [hfl_f, hisN2, Bool.false_eq_true, ↓reduceIte]
        exact forall₂_tyMatchesLLBC_of_dag_noNestedMutInSum hns_p htm_dag
      · simp only [hfl_f, hisN2, Bool.false_eq_true, ↓reduceIte]
        rw [flatMap_llbcShrLeavesNested_eq_dag_of_noNestedMutInSum hns_p htm_dag]
        exact hsm_dag
    · have hisN2_f : i.fd.isStage1bNested2Sig = Bool.false := Bool.eq_false_iff.mpr hisN2
      refine ⟨hfn_sem, hlen_l, hlen_h, ?_, ?_, ?_⟩
      · simp only [hfl_f, hisN2_f, Bool.false_eq_true, ↓reduceIte]; exact hwsDag
      · simp only [hfl_f, hisN2_f, Bool.false_eq_true, ↓reduceIte]
        exact forall₂_param_tyMatchesDag_of_map_snd htm_dag
      · simp only [hfl_f, hisN2_f, Bool.false_eq_true, ↓reduceIte]
        rw [← flatMap_dag_leaves_map_snd llbcShrLeavesDag]
        exact hsm_dag
  iframe Hown Hraw Hwp

end DagPreFunSpecBridge

/-! ## Section 2: Pre-Call Extraction, Caller Frame, & `CallDagSoundProp` Front-End -/

section DagPreCallExtract

variable {hlc : HasLC} {GF : BundledGFunctors} [LLBC.Iris.LLBCGS hlc GF]
  {Eff : LeanDev.ITree.Effect} [LeanDev.ITree.Iris.HasMagicSpecs GF Eff]

/-! ### Private ITree, `OwnVal`, & `BranchPostNested` helpers -/

section PrivateHelpers

open LeanDev.ITree LeanDev.ITree.Iris

omit hlc [LLBC.Iris.LLBCGS hlc GF] GF [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] in
private theorem applyCallSymbolicDagITree_eq_none_pre {R : Type} (fnEnv : FnEnv Eff) (Ω : State)
    (dest : Place) (fnName : FunName) (args : List Operand) (fd : FunDecl)
    (As : List RegionAbs) (v_out v_p : Val) (u : Unnamed) (k : ContITree Eff R)
    (ρ : SemEnv Eff) (dv_p : DataVal) {argDvs : List DataVal}
    (hp : v_p.isBot = Bool.false → translatePlaceITree Ω dest ρ = ITree.ret dv_p)
    (hargs : EvalArgsListITree Ω args ρ = ITree.ret argDvs)
    (hfn : fnEnv fnName = none) :
    applyCallSymbolicDagITree fnEnv Ω dest fnName args fd As v_out v_p u k ρ = ITree.ub := by
  dsimp only [applyCallSymbolicDagITree]
  cases hbot : v_p.isBot
  · simp only [Bool.false_eq_true, ↓reduceIte, hp hbot, ITree.bind_ret,
      EvalArgsListITree_setVar_anon, hargs, hfn]
  · simp only [↓reduceIte, hargs, ITree.bind_ret, hfn]

omit hlc [LLBC.Iris.LLBCGS hlc GF] GF [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] in
private theorem applyCallSymbolicDagITree_eq_pre {R : Type} (fnEnv : FnEnv Eff) (Ω : State)
    (dest : Place) (fnName : FunName) (args : List Operand) (fd : FunDecl)
    (As : List RegionAbs) (v_out v_p : Val) (u : Unnamed) (k : ContITree Eff R)
    (ρ : SemEnv Eff) (dv_p : DataVal) {argDvs : List DataVal} {fnSem : FnSem Eff}
    (hp : v_p.isBot = Bool.false → translatePlaceITree Ω dest ρ = ITree.ret dv_p)
    (hargs : EvalArgsListITree Ω args ρ = ITree.ret argDvs)
    (hfn : fnEnv fnName = some fnSem) :
    let ρ_anon := if v_p.isBot then ρ else ρ.setVar (.anon u) dv_p
    applyCallSymbolicDagITree fnEnv Ω dest fnName args fd As v_out v_p u k ρ =
      ITree.later (ITree.bind (fnSem argDvs) fun (dv_ret, backs) =>
        let runCont (ρ_backs : SemEnv Eff) : ITree (BaseE ⊕ₑ Eff) R :=
          bindValSymsValITree (v_out.expandShrLoans As) dv_ret
            (fun ρ_sym =>
              ITree.bind (translatePlaceUpdateITree Ω dest (fun _ => .ret dv_ret) ρ_sym)
                fun dv_upd => k (ρ_sym.setVar (.prog dest.rootVar) dv_upd))
            ρ_backs
        if fd.hasNonStaticMutSignature then
          match bindCallBacksDagFor fd As backs ρ_anon with
          | some ρ_backs => runCont ρ_backs
          | none => ITree.panic
        else
          runCont (bindDefaultCallBacks As ρ_anon)) := by
  dsimp only [applyCallSymbolicDagITree]
  cases hbot : v_p.isBot
  · simp only [Bool.false_eq_true, ↓reduceIte, hp hbot, ITree.bind_ret,
      EvalArgsListITree_setVar_anon, hargs, hfn]
    exact ITree.bind_later _ _
  · simp only [↓reduceIte, hargs, ITree.bind_ret, hfn]
    exact ITree.bind_later _ _

omit [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] in
private theorem wpWith_applyCallSymbolicDagITree_none_pre
    (MSpecs : MagicSpecs GF Eff) (M : CoPset) (Φ_panic : IProp GF) {R : Type}
    (fnEnv : FnEnv Eff) (Ω : State) (dest : Place) (fnName : FunName) (args : List Operand)
    (fd : FunDecl) (As : List RegionAbs) (v_out v_p : Val) (u : Unnamed) (k : ContITree Eff R)
    (ρ : SemEnv Eff) (dv_p : DataVal) {argDvs : List DataVal}
    (hp : v_p.isBot = Bool.false → translatePlaceITree Ω dest ρ = ITree.ret dv_p)
    (hargs : EvalArgsListITree Ω args ρ = ITree.ret argDvs)
    (hfn : fnEnv fnName = none) (Φ : R → IProp GF) :
    wpWith MSpecs M Φ_panic
        (applyCallSymbolicDagITree fnEnv Ω dest fnName args fd As v_out v_p u k ρ) Φ =
      iprop(|={M}=> False) := by
  rw [applyCallSymbolicDagITree_eq_none_pre fnEnv Ω dest fnName args fd As v_out v_p u k ρ dv_p hp hargs hfn,
    wpWith_ub]

omit [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] in
private theorem wpWith_applyCallSymbolicDagITree_pre
    (MSpecs : MagicSpecs GF Eff) (M : CoPset) (Φ_panic : IProp GF) {R : Type}
    (fnEnv : FnEnv Eff) (Ω : State) (dest : Place) (fnName : FunName) (args : List Operand)
    (fd : FunDecl) (As : List RegionAbs) (v_out v_p : Val) (u : Unnamed) (k : ContITree Eff R)
    (ρ : SemEnv Eff) (dv_p : DataVal) {argDvs : List DataVal} {fnSem : FnSem Eff}
    (hp : v_p.isBot = Bool.false → translatePlaceITree Ω dest ρ = ITree.ret dv_p)
    (hargs : EvalArgsListITree Ω args ρ = ITree.ret argDvs)
    (hfn : fnEnv fnName = some fnSem) (Φ : R → IProp GF) :
    let ρ_anon := if v_p.isBot then ρ else ρ.setVar (.anon u) dv_p
    wpWith MSpecs M Φ_panic
        (applyCallSymbolicDagITree fnEnv Ω dest fnName args fd As v_out v_p u k ρ) Φ =
      iprop(|={M}=> ▷ wpWith MSpecs M Φ_panic (fnSem argDvs) (fun (dv_ret, backs) =>
        let runCont (ρ_backs : SemEnv Eff) : ITree (BaseE ⊕ₑ Eff) R :=
          bindValSymsValITree (v_out.expandShrLoans As) dv_ret
            (fun ρ_sym =>
              ITree.bind (translatePlaceUpdateITree Ω dest (fun _ => .ret dv_ret) ρ_sym)
                fun dv_upd => k (ρ_sym.setVar (.prog dest.rootVar) dv_upd))
            ρ_backs
        wpWith MSpecs M Φ_panic
          (if fd.hasNonStaticMutSignature then
            match bindCallBacksDagFor fd As backs ρ_anon with
            | some ρ_backs => runCont ρ_backs
            | none => ITree.panic
          else
            runCont (bindDefaultCallBacks As ρ_anon)) Φ)) := by
  rw [applyCallSymbolicDagITree_eq_pre fnEnv Ω dest fnName args fd As v_out v_p u k ρ dv_p hp hargs hfn,
    wpWith_later, wpWith_bind_eq]

omit Eff [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] in
private theorem ownVal_list_add_isLLBC_dag {γt : LLBC.ThreadId} :
    ∀ {pls : List PL.PLVal} {llbcs : List LLBC.Val},
      (∀ v ∈ llbcs, v.isLLBC = Bool.true) →
      ([∗list] p ∈ pls.zip llbcs, LLBC.Iris.ownVal (GF := GF) γt p.2 p.1) ⊢
      ([∗list] p ∈ pls.zip llbcs, ⌜p.2.isLLBC = Bool.true⌝ ∗ LLBC.Iris.ownVal (GF := GF) γt p.2 p.1)
  | [], _, _ | _, [], _ => by
    simp only [List.zip_nil_left, List.zip_nil_right]
    iintro _
    iapply BI.BigSepL.bigSepL_nil.mpr
    ipureintro; trivial
  | pl :: pls, v :: llbcs, hall => by
    simp only [List.zip_cons_cons]
    iintro ⟨Hhd, Htl⟩
    isplitl [Hhd]
    · isplitl []; · ipureintro; exact hall v List.mem_cons_self
      · iexact Hhd
    · iapply (ownVal_list_add_isLLBC_dag (fun w hw => hall w (List.mem_cons_of_mem _ hw)))
      iexact Htl

omit hlc [LLBC.Iris.LLBCGS hlc GF] Eff [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] in
private theorem env_unnamed_none_of_call_upd_dag
    {Ω_n Ω_abs Ω' : State} {As : List RegionAbs} {dest : Place} {h : Hole} {v_out v_p : Val} {u : Unnamed}
    (habs : Ω_abs = Ω_n.pushAbsList As)
    (hres : ResolvePlace Ω_abs .mut dest h)
    (hlook : Ω_abs.lookup h = some v_p)
    (hupd : Ω_abs.update h v_out = some Ω')
    (hfresh : Ω' (.unnamed u) = none) :
    Ω_n (.unnamed u) = none := by
  have hna : h.insideAbs = Bool.false :=
    ResolvePlace.insideAbs_false_of_ne_imm hres (by decide)
  have hroot : h.root = .id (.var dest.rootVar) :=
    (resolvePlace_owned_hole_facts hres (by decide)).1
  obtain ⟨id₀, _, v_root', hr, _, _, _, hΩ'_eq⟩ :=
    id_lookup_update_of_insideAbs_false hna hlook hupd
  rw [hroot] at hr; cases hr
  have hne : (Ident.unnamed u) ≠ Ident.var dest.rootVar := fun hc => by cases hc
  rw [hΩ'_eq] at hfresh
  have hget_abs : Ω_abs (.unnamed u) = none := by
    have hset_eq : (Ω_abs.set (.var dest.rootVar) v_root') (.unnamed u) = Ω_abs (.unnamed u) :=
      Iris.Std.LawfulPartialMap.get?_insert_ne (M := StateF) hne.symm
    rwa [← hset_eq]
  rw [habs] at hget_abs
  simpa [State.pushAbsList, State.get?] using hget_abs

private theorem ownIntermNested_focus_pool_dag {γt : LLBC.ThreadId} {M : CoPset}
    {L : LLBCSharp.Loan → LLBC.Loan} {S : ShrCtx} {S_sym : SymCtx}
    {uMap : LLBCSharp.Unnamed → Option LLBC.Unnamed}
    {bMap : LLBCSharp.Var → Option PL.BlockId}
    {ctx : NestedResCtx GF}
    {fracsEnv loanFracsEnv : LLBCSharp.Ident → FracMap}
    {fracsAbsReq fracsAbsOut : AbsId → FracMap}
    {f_pool f_held qTargets : FracMap} {ls_pool : List LLBCSharp.Loan}
    {symBs_held : List LLBCSharp.SymId}
    {L_ext : LLBCSharp.Loan → Option LLBC.Loan} {S_ext : ShrCtx}
    {Ω : LLBCSharp.State} {ρ : SemEnv Eff} :
    OwnIntermNested (GF := GF) γt M L S S_sym uMap bMap ctx fracsEnv loanFracsEnv fracsAbsReq fracsAbsOut
      f_pool f_held qTargets ls_pool symBs_held L_ext S_ext Ω ρ ⊢
      ⌜ls_pool.Nodup ∧ (∀ ℓ, (f_pool ℓ).isSome = Bool.true → ℓ ∈ ls_pool) ∧
        (∀ ℓ, Ω.containsLoanShr ℓ → optFracIsPos (f_pool ℓ)) ∧
        (∀ ℓ v_shr, Ω.findSharedLoanVal? ℓ = some v_shr →
          ∃ u_pl hv_s, S ℓ = some (u_pl, hv_s) ∧ ValMatchesLLBCShr L S ρ.vars v_shr u_pl hv_s S_sym)⌝ ∗
      shrTokBag γt L S f_pool ls_pool ∗
      (∀ (f_pool' f_held' : FracMap),
        ⌜(∀ ℓ, (f_pool' ℓ).isSome = Bool.true → ℓ ∈ ls_pool) ∧
          (∀ ℓ, Ω.containsLoanShr ℓ → optFracIsPos (f_pool' ℓ)) ∧
          (∀ ℓ, (f_held ℓ).isSome = Bool.true → (f_held' ℓ).isSome = Bool.true) ∧
          FracMap.add f_held' f_pool' = FracMap.add f_held f_pool⌝ -∗
        shrTokBag γt L S f_pool' ls_pool -∗
        OwnIntermNested γt M L S S_sym uMap bMap ctx fracsEnv loanFracsEnv fracsAbsReq fracsAbsOut
          f_pool' f_held' qTargets ls_pool symBs_held L_ext S_ext Ω ρ) := by
  unfold OwnIntermNested
  iintro ⟨%edges, ⟨⟨%hnd, %hsb_nd, %hsb_some, %hproj_some, %hls, %hcov, %hres, %hshr_e, %hshr_a,
      %hqt, %hS, %hval, %hagree, %hLext, %hSext, %hdag⟩, %hedge⟩,
    Henv, Habs, Hpool, Hsb⟩
  isplitl []
  · ipureintro
    exact ⟨hls, hcov, hres, fun ℓ v_shr hf =>
      let ⟨u_pl, hv_s, hSℓ, _, hm⟩ := hval ℓ v_shr hf; ⟨u_pl, hv_s, hSℓ, hm⟩⟩
  isplitl [Hpool]; · iexact Hpool
  iintro %f_pool' %f_held' ⟨%hcov', %hres', %hheld_imp, %hf_eq⟩ Hpool'
  have htot_eq :
      FracMap.add f_held' (FracMap.add f_pool'
        (FracMap.add (foldEnvFrac Ω.env fracsEnv) (foldAbsFrac Ω.abs fracsAbsOut))) =
      FracMap.add f_held (FracMap.add f_pool
        (FracMap.add (foldEnvFrac Ω.env fracsEnv) (foldAbsFrac Ω.abs fracsAbsOut))) := by
    simp only [← FracMap.add_assoc, hf_eq]
  iexists edges; isplitl []
  · ipureintro
    refine ⟨⟨hnd, hsb_nd, hsb_some, hproj_some, hls, hcov', hres',
      fun ℓ hc => by rw [htot_eq]; exact hshr_e ℓ hc,
      fun ℓ A hA hc => by rw [htot_eq]; exact hshr_a ℓ A hA hc,
      fun ℓ q hq => ⟨Or.imp_right (hheld_imp ℓ) (hqt ℓ q hq).1, (hqt ℓ q hq).2.1,
        by rw [htot_eq]; exact (hqt ℓ q hq).2.2⟩,
      fun ℓ hs => hS ℓ (by rw [← htot_eq]; exact hs),
      hval, hagree, hLext, hSext, hdag⟩, hedge⟩
  iframe Henv Habs Hpool' Hsb

private theorem branchPostSingleNested_to_BranchPostNested_dag
    {CtxWF : NestedResCtx GF → Prop} {γt : LLBC.ThreadId} {E : CoPset} {bMap : Var → Option PL.BlockId}
    {qTargets : FracMap} {L_ext : Loan → Option LLBC.Loan} {S_ext : ShrCtx} {S_sym_ext : SymCtx}
    {Ω' : State} {R : Type} {k : ContITree Eff R} {Φ_panic : IProp GF} {Ψ : R → IProp GF} :
    ∀ w,
      branchPostSingleNested CtxWF γt E bMap qTargets L_ext S_ext S_sym_ext Ω' k Φ_panic Ψ w ⊢
      BranchPostNested CtxWF γt E bMap qTargets L_ext S_ext S_sym_ext [(.unit, Ω')] [k] Φ_panic Ψ w := by
  intro w
  dsimp only [branchPostSingleNested, BranchPostNested]
  iintro H
  icases H with (Hpanic | Hunit)
  · ileft; iexact Hpanic
  · iright
    icases Hunit with ⟨%ρ', %ctx', ⟨%hw, %hwf, %hctx⟩, Hst, Hwp⟩
    iexists 0, (by simp), (by simp), ρ', ctx'
    isplitl []
    · ipureintro; exact ⟨hw, by simp, hwf, hctx⟩
    · simp only [List.getElem_cons_zero]
      isplitl [Hst]
      · iexact Hst
      · iexact Hwp

end PrivateHelpers

/-! ### `ProjInputsDag` Borrow-Ownership, Disjointness, & `ShrSpineOK` Helpers -/

omit hlc [LLBC.Iris.LLBCGS hlc GF] Eff [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] in
private theorem canUnfoldShared_isSymProjHeadDag_false :
    ∀ {τ : Ty}, τ.canUnfoldShared = Bool.true → τ.isSymProjHeadDag = Bool.false
  | .bool | .int | .unit | .pair _ _ | .ref _ _ => fun _ => rfl
  | .rawPtr _ | .unsafeCell _ | .refMut _ _ | .sum _ _ | .adt _ => fun h => by
    simp [Ty.canUnfoldShared] at h

omit hlc [LLBC.Iris.LLBCGS hlc GF] Eff [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] in
private theorem projInputDag_projs_eq_nil_of_canUnfoldShared_pre {Ω : State} {r : RegionVar} :
    ∀ {v : Val} {τ : Ty} {dir nest : List Val} {projs pipe : List AbsProj},
      τ.canUnfoldShared = Bool.true →
      ProjInputDag Ω r Bool.false v τ dir nest projs pipe →
      projs = []
  | _, _, _, _, _, _, _, .ignore _ => rfl
  | _, .pair _ _, _, _, _, _, hunf, .pair h₀ h₁ => by
    simp only [Ty.canUnfoldShared, Bool.and_eq_true] at hunf
    rw [projInputDag_projs_eq_nil_of_canUnfoldShared_pre hunf.1 h₀,
      projInputDag_projs_eq_nil_of_canUnfoldShared_pre hunf.2 h₁]; rfl
  | _, .ref _ _, _, _, _, _, _, .shared _ => rfl
  | _, .ref _ _, _, _, _, _, _, .sharedOpaque _ _ _ _ _ => rfl
  | _, .ref _ _, _, _, _, _, _, .sharedNested _ hunf_in _ _ hinner =>
    projInputDag_projs_eq_nil_of_canUnfoldShared_pre hunf_in hinner
  | _, _, _, _, _, _, hunf, .symProj _ _ _ hhead _ => by
    have hf := canUnfoldShared_isSymProjHeadDag_false hunf
    rw [hf] at hhead; cases hhead
  | _, .refMut _ _, _, _, _, _, hunf, _ | _, .sum _ _, _, _, _, _, hunf, _ => by
    simp [Ty.canUnfoldShared] at hunf

omit hlc [LLBC.Iris.LLBCGS hlc GF] Eff [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] in
mutual
private theorem llbcTyList_hasShrBorrows_eq_of_eqUpToRegions_pre :
    ∀ {τs τs' : LLBC.TyList}, LLBC.TyList.EqUpToRegions τs τs' → τs.hasShrBorrows = τs'.hasShrBorrows
  | _, _, .nil => rfl
  | _, _, .cons h₀ h₁ => by
    simp [LLBC.TyList.hasShrBorrows, llbcTy_hasShrBorrows_eq_of_eqUpToRegions_pre h₀,
      llbcTyList_hasShrBorrows_eq_of_eqUpToRegions_pre h₁]

private theorem llbcAdtSpec_hasShrBorrows_eq_of_eqUpToRegions_pre :
    ∀ {s s' : LLBC.AdtSpec}, LLBC.AdtSpec.EqUpToRegions s s' → s.hasShrBorrows = s'.hasShrBorrows
  | _, _, .mk _ hargs => by
    simp [LLBC.AdtSpec.hasShrBorrows, llbcTyList_hasShrBorrows_eq_of_eqUpToRegions_pre hargs]

private theorem llbcTy_hasShrBorrows_eq_of_eqUpToRegions_pre :
    ∀ {τ τ' : LLBC.Ty}, LLBC.Ty.EqUpToRegions τ τ' → τ.hasShrBorrows = τ'.hasShrBorrows
  | _, _, .bool | _, _, .int | _, _, .unit | _, _, .rawPtr _ | _, _, .ref _ _ _ => rfl
  | _, _, .unsafeCell h | _, _, .refMut _ _ h => by
    simp [LLBC.Ty.hasShrBorrows, llbcTy_hasShrBorrows_eq_of_eqUpToRegions_pre h]
  | _, _, .pair h₀ h₁ | _, _, .sum h₀ h₁ => by
    simp [LLBC.Ty.hasShrBorrows, llbcTy_hasShrBorrows_eq_of_eqUpToRegions_pre h₀,
      llbcTy_hasShrBorrows_eq_of_eqUpToRegions_pre h₁]
  | _, _, .adt h_adt => llbcAdtSpec_hasShrBorrows_eq_of_eqUpToRegions_pre h_adt
end

omit hlc [LLBC.Iris.LLBCGS hlc GF] Eff [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] in
private theorem hasShrBorrows_eq_of_eqUpToRegions_pre {τ τ' : Ty} (h : EqUpToRegions τ τ') :
    τ.hasShrBorrows = τ'.hasShrBorrows := by
  induction h with
  | bool | int | unit | rawPtr | ref => rfl
  | unsafeCell _ ih | refMut _ _ _ ih => simp [Ty.hasShrBorrows, ih]
  | pair _ _ ih₀ ih₁ | sum _ _ ih₀ ih₁ => simp [Ty.hasShrBorrows, ih₀, ih₁]
  | adt h_adt => exact llbcAdtSpec_hasShrBorrows_eq_of_eqUpToRegions_pre h_adt

omit hlc [LLBC.Iris.LLBCGS hlc GF] Eff [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] in
private theorem shrSpineOK_eq_of_eqUpToRegions_pre {τ τ' : Ty} (h : EqUpToRegions τ τ') (v : LLBC.Val) :
    ShrSpineOK τ v = ShrSpineOK τ' v := by
  induction h generalizing v with
  | bool | int | unit | rawPtr | unsafeCell | adt | ref | refMut => rfl
  | pair _ _ ih₀ ih₁ =>
    cases v with
    | pair v₀ v₁ => simp [ShrSpineOK, ih₀ v₀, ih₁ v₁]
    | _ => simp [ShrSpineOK]
  | sum _ _ ih₀ ih₁ =>
    cases v with
    | left v₀ _ => exact ih₀ v₀
    | right v₁ _ => exact ih₁ v₁
    | _ => simp [ShrSpineOK]

omit hlc [LLBC.Iris.LLBCGS hlc GF] Eff [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] in
theorem valMatchesLLBCOwn_projInputDag_shrSpine
    {Ω : State} {L : Loan → LLBC.Loan} {S : ShrCtx} {S_sym : SymCtx} {r : RegionVar} :
    ∀ {allowAny : Bool} {v : Val} {τ : Ty} {ρ_arg : DataEnv} {u : LLBC.Val} {hv : DataVal}
      {dir nest : List Val} {projs pipe : List AbsProj},
      ValMatchesLLBCOwn L S ρ_arg v u hv S_sym →
      ProjInputDag Ω r allowAny v τ dir nest projs pipe →
      ∀ p ∈ projs, p.isPending = Bool.false →
        ∃ sr, S_sym p.symId = some sr ∧ (p.ty.hasShrBorrows = Bool.false → ShrSpineOK p.ty sr.lv = Bool.true)
  | _, _, _, _, _, _, _, _, _, _, _, .ignore _, _, hp, _ => False.elim (List.not_mem_nil hp)
  | _, _, _, _, _, _, _, _, _, _, hm, .pair h₀ h₁, p, hp, hnp => by
    rcases hm with ⟨u₀, u₁, hv₀, hv₁, rfl, rfl, hm₀, hm₁⟩
    rcases List.mem_append.mp hp with hp₀ | hp₁
    · exact valMatchesLLBCOwn_projInputDag_shrSpine hm₀ h₀ p hp₀ hnp
    · exact valMatchesLLBCOwn_projInputDag_shrSpine hm₁ h₁ p hp₁ hnp
  | _, _, _, _, _, _, _, _, _, _, hm, .sumLeft hinner _ _, p, hp, hnp => by
    rcases hm with ⟨u₀, _, hv₀, rfl, _, rfl, hm₀⟩
    exact valMatchesLLBCOwn_projInputDag_shrSpine hm₀ hinner p hp hnp
  | _, _, _, _, _, _, _, _, _, _, hm, .sumRight hinner _ _, p, hp, hnp => by
    rcases hm with ⟨u₁, _, hv₁, rfl, _, rfl, hm₁⟩
    exact valMatchesLLBCOwn_projInputDag_shrSpine hm₁ hinner p hp hnp
  | _, _, _, _, _, _, _, _, _, _, _, .shared _, _, hp, _ => False.elim (List.not_mem_nil hp)
  | _, _, _, _, _, _, _, _, _, _, _, .sharedOpaque _ _ _ _ _, _, hp, _ => False.elim (List.not_mem_nil hp)
  | _, _, _, _, _, _, _, _, _, _, _, .sharedNested _ hunf _ _ hinner, p, hp, _ => by
    rw [projInputDag_projs_eq_nil_of_canUnfoldShared_pre hunf hinner] at hp; cases hp
  | _, _, _, _, _, _, _, _, _, _, _, .mut _, _, hp, _ => False.elim (List.not_mem_nil hp)
  | _, _, _, _, _, _, _, _, _, _, hm, .mutNested _ _ _ hinner, p, hp, hnp => by
    rcases hm with ⟨u_in, rfl, hm_in⟩
    split at hp
    · cases hp
    · exact valMatchesLLBCOwn_projInputDag_shrSpine hm_in hinner p hp hnp
  | _, _, _, _, u, hv, _, _, _, _, hm, .symProj _ _ heq _ _, p, hp, _
  | _, _, _, _, u, hv, _, _, _, _, hm, .symProjInner _ _ heq _, p, hp, _ => by
    rcases hm with ⟨shrOrig, _, hS, hty, _⟩
    simp only [List.mem_singleton] at hp; subst hp
    refine ⟨.owned u shrOrig, hS, fun hno => ?_⟩
    dsimp only [AbsProj.ty, SymReal.lv] at hno ⊢
    rw [← shrSpineOK_eq_of_eqUpToRegions_pre heq]
    exact ShrSpineOK_of_SymTyMatchesOwn hty (by rw [hasShrBorrows_eq_of_eqUpToRegions_pre heq]; exact hno)

omit hlc [LLBC.Iris.LLBCGS hlc GF] Eff [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] in
theorem valMatchesLLBCOwn_projInputsDag_shrSpine
    {Ω : State} {L : Loan → LLBC.Loan} {S : ShrCtx} {S_sym : SymCtx} {r : RegionVar} :
    ∀ {vs : List Val} {τs : List Ty} {us : List (LLBC.Val × DataVal)}
      {dir nest : List Val} {projs pipe : List AbsProj},
      (∀ q ∈ vs.zip us, ∃ ρ_arg, ValMatchesLLBCOwn L S ρ_arg q.1 q.2.1 q.2.2 S_sym) →
      vs.length = us.length →
      ProjInputsDag Ω r vs τs dir nest projs pipe →
      ∀ p ∈ projs, p.isPending = Bool.false →
        ∃ sr, S_sym p.symId = some sr ∧ (p.ty.hasShrBorrows = Bool.false → ShrSpineOK p.ty sr.lv = Bool.true)
  | [], [], _, _, _, _, _, _, _, .nil, _, hp, _ => False.elim (List.not_mem_nil hp)
  | _ :: _, _ :: _, [], _, _, _, _, _, hlen, .cons _ _, _, _, _ => by cases hlen
  | v :: vs, τ :: τs, (u, hv) :: us, _, _, _, _, hm, hlen, .cons hh ht, p, hp, hnp => by
    obtain ⟨ρ_arg, hm_hd⟩ := hm (v, (u, hv)) (by simp)
    have hm_tl : ∀ q ∈ vs.zip us, ∃ ρ_arg, ValMatchesLLBCOwn L S ρ_arg q.1 q.2.1 q.2.2 S_sym :=
      fun q hq => hm q (by simp [hq])
    rcases List.mem_append.mp hp with hp_hd | hp_tl
    · exact valMatchesLLBCOwn_projInputDag_shrSpine hm_hd hh p hp_hd hnp
    · exact valMatchesLLBCOwn_projInputsDag_shrSpine hm_tl (by simp at hlen; exact hlen) ht p hp_tl hnp

omit hlc [LLBC.Iris.LLBCGS hlc GF] Eff [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] in
private theorem projInputDag_bm_pipe_eq_nil_of_canUnfoldShared {Ω : State} {r : RegionVar} :
    ∀ {allowAny : Bool} {v : Val} {τ : Ty} {dir nest : List Val} {projs pipe : List AbsProj},
      τ.canUnfoldShared = Bool.true →
      ProjInputDag Ω r allowAny v τ dir nest projs pipe →
      dir.flatMap activeBorrowMutTys = [] ∧ nest.flatMap activeBorrowMutTys = [] ∧ pipe = [] := by
  intro a' v' τ' d' n' p' pi' hu hpi'
  induction hpi' with
  | ignore _ | shared _ | symProj _ _ _ _ _ | symProjInner _ _ _ _ => exact ⟨rfl, rfl, rfl⟩
  | sharedOpaque _ _ _ _ _ => refine ⟨?_, rfl, rfl⟩; split <;> simp [activeBorrowMutTys]
  | pair _ _ ih₀ ih₁ =>
    simp only [Ty.canUnfoldShared, Bool.and_eq_true] at hu
    obtain ⟨d₀, n₀, p₀⟩ := ih₀ hu.1
    obtain ⟨d₁, n₁, p₁⟩ := ih₁ hu.2
    refine ⟨?_, ?_, ?_⟩ <;> simp [List.flatMap_append, d₀, d₁, n₀, n₁, p₀, p₁]
  | sharedNested _ hu' _ _ _ ih_in =>
    obtain ⟨d_in, n_in, p_in⟩ := ih_in hu'
    refine ⟨?_, n_in, p_in⟩
    rw [List.flatMap_append, d_in]
    split <;> simp [activeBorrowMutTys]
  | «mut» _ | mutNested _ _ _ _ | sumLeft _ _ _ | sumRight _ _ _ =>
    simp [Ty.canUnfoldShared] at hu

omit hlc [LLBC.Iris.LLBCGS hlc GF] Eff [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] in
theorem projInputDag_bor_containsBorrowMut {Ω : State} {r : RegionVar} :
    ∀ {allowAny : Bool} {v : Val} {τ : Ty} {dir nest : List Val} {projs pipe : List AbsProj},
      ProjInputDag Ω r allowAny v τ dir nest projs pipe →
      ∀ {ℓ : Loan},
        ((∃ p ∈ (dir ++ nest).flatMap activeBorrowMutTys, p.1 = ℓ) ∨
          (∃ p ∈ pipe, ∃ τ_p R, p = .pendingProjLoans ℓ τ_p R)) →
        1 ≤ v.countBorrowMut ℓ
  | _, _, _, _, _, _, _, .ignore _, _, hmem => by
    rcases hmem with ⟨_, hp, _⟩ | ⟨_, hq, _⟩
    · cases hp
    · cases hq
  | _, _, _, _, _, _, _, .pair h₀ h₁, ℓ, hmem => by
    rcases hmem with ⟨p, hp, hpeq⟩ | ⟨q, hq, τ_p, R, hqeq⟩
    · simp only [List.flatMap_append, List.mem_append] at hp
      rcases hp with (h | h) | (h | h)
      · have := projInputDag_bor_containsBorrowMut h₀ (.inl ⟨p, by simp [h], hpeq⟩)
        simp only [Val.countBorrowMut]; omega
      · have := projInputDag_bor_containsBorrowMut h₁ (.inl ⟨p, by simp [h], hpeq⟩)
        simp only [Val.countBorrowMut]; omega
      · have := projInputDag_bor_containsBorrowMut h₀ (.inl ⟨p, by simp [h], hpeq⟩)
        simp only [Val.countBorrowMut]; omega
      · have := projInputDag_bor_containsBorrowMut h₁ (.inl ⟨p, by simp [h], hpeq⟩)
        simp only [Val.countBorrowMut]; omega
    · simp only [List.mem_append] at hq
      rcases hq with h0 | h1
      · have := projInputDag_bor_containsBorrowMut h₀ (.inr ⟨q, h0, τ_p, R, hqeq⟩)
        simp only [Val.countBorrowMut]; omega
      · have := projInputDag_bor_containsBorrowMut h₁ (.inr ⟨q, h1, τ_p, R, hqeq⟩)
        simp only [Val.countBorrowMut]; omega
  | _, _, _, _, _, _, _, .sumLeft hinner _ _, _, hmem => by
    have := projInputDag_bor_containsBorrowMut hinner hmem
    simp only [Val.countBorrowMut]; exact this
  | _, _, _, _, _, _, _, .sumRight hinner _ _, _, hmem => by
    have := projInputDag_bor_containsBorrowMut hinner hmem
    simp only [Val.countBorrowMut]; exact this
  | _, _, _, _, _, _, _, .shared _, _, hmem => by
    rcases hmem with ⟨_, hp, _⟩ | ⟨_, hq, _⟩
    · simp [activeBorrowMutTys] at hp
    · cases hq
  | _, _, _, _, _, _, _, .sharedOpaque _ _ _ _ _, _, hmem => by
    rcases hmem with ⟨p, hp, _⟩ | ⟨_, hq, _⟩
    · simp only [List.append_nil, List.mem_flatMap] at hp
      rcases hp with ⟨w, hw, hp⟩
      split at hw <;> simp only [List.mem_singleton, List.not_mem_nil] at hw
      subst hw; simp [activeBorrowMutTys] at hp
    · cases hq
  | _, _, _, _, _, _, _, .sharedNested _ hunf _ _ hinner, ℓ, hmem => by
    obtain ⟨hd_nil, hn_nil, hp_nil⟩ := projInputDag_bm_pipe_eq_nil_of_canUnfoldShared hunf hinner
    rcases hmem with ⟨p, hp, hpeq⟩ | ⟨q, hq, τ_p, R, hqeq⟩
    · simp only [List.flatMap_append, List.mem_append] at hp
      rcases hp with (hp1a | hp1b) | hp2
      · simp only [List.mem_flatMap] at hp1a
        rcases hp1a with ⟨w, hw, hwp⟩
        split at hw <;> simp only [List.mem_singleton, List.not_mem_nil] at hw
        subst hw; cases hwp
      · rw [hd_nil] at hp1b; cases hp1b
      · rw [hn_nil] at hp2; cases hp2
    · rw [hp_nil] at hq; cases hq
  | _, _, _, _, _, _, _, .mut _, ℓ, hmem => by
    rcases hmem with ⟨p, hp, hpeq⟩ | ⟨_, hq, _⟩
    · simp only [List.flatMap_append, List.mem_append] at hp
      rcases hp with hp1 | hp2
      · split at hp1 <;> simp [activeBorrowMutTys] at hp1
        rcases hp1 with ⟨rfl, _⟩; subst hpeq; simp [Val.countBorrowMut]
      · split at hp2 <;> simp [activeBorrowMutTys] at hp2
        rcases hp2 with ⟨rfl, _⟩; subst hpeq; simp [Val.countBorrowMut]
    · cases hq
  | _, _, _, _, _, _, _, @ProjInputDag.mutNested _ r _ ℓ' v_in ρ' τ_in _ _ _ _ _ _ _ hinner, ℓ, hmem => by
    rcases hmem with ⟨p, hp, hpeq⟩ | ⟨q, hq, τ_p, R, hqeq⟩
    · simp only [List.flatMap_append, List.mem_append] at hp
      rcases hp with hp1 | hp2
      · split at hp1 <;> simp [activeBorrowMutTys] at hp1
        subst hpeq; rcases hp1 with ⟨rfl, _⟩; simp [Val.countBorrowMut]
      · by_cases hrr : (r == ρ') = Bool.true
        · simp only [hrr, ↓reduceIte] at hp2
          split at hp2 <;> simp [activeBorrowMutTys] at hp2
          subst hpeq; rcases hp2 with ⟨rfl, _⟩; simp [Val.countBorrowMut]
        · have hrf : (r == ρ') = Bool.false := Bool.eq_false_iff.mpr hrr
          simp only [hrf, Bool.false_eq_true, ↓reduceIte] at hp2
          have := projInputDag_bor_containsBorrowMut hinner (.inl ⟨p, hp2, hpeq⟩)
          simp only [Val.countBorrowMut]; omega
    · split at hq <;> simp only [List.mem_singleton, List.not_mem_nil] at hq
      cases hq ▸ hqeq; simp [Val.countBorrowMut]
  | _, _, _, _, _, _, _, .symProj _ _ _ _ _, _, hmem
  | _, _, _, _, _, _, _, .symProjInner _ _ _ _, _, hmem => by
    rcases hmem with ⟨_, hp, _⟩ | ⟨_, hq, _⟩
    · cases hp
    · cases hq

omit hlc [LLBC.Iris.LLBCGS hlc GF] Eff [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] in
theorem projInputsDag_bor_sum_pos {Ω : State} {r : RegionVar} :
    ∀ {vs : List Val} {τs : List Ty} {dir nest : List Val} {projs pipe : List AbsProj},
      ProjInputsDag Ω r vs τs dir nest projs pipe →
      ∀ {ℓ : Loan},
        ((∃ p ∈ (dir ++ nest).flatMap activeBorrowMutTys, p.1 = ℓ) ∨
          (∃ p ∈ pipe, ∃ τ_p R, p = .pendingProjLoans ℓ τ_p R)) →
        1 ≤ (vs.map (Val.countBorrowMut ℓ)).sum
  | [], [], _, _, _, _, .nil, _, hmem => by
    rcases hmem with ⟨_, hp, _⟩ | ⟨_, hq, _⟩
    · cases hp
    · cases hq
  | v :: vs, τ :: τs, _, _, _, _, .cons hh ht, ℓ, hmem => by
    simp only [List.map_cons, List.sum_cons]
    rcases hmem with ⟨p, hp, hpeq⟩ | ⟨q, hq, τ_p, R, hqeq⟩
    · simp only [List.flatMap_append, List.mem_append] at hp
      rcases hp with (h | h) | (h | h)
      · have := projInputDag_bor_containsBorrowMut hh (.inl ⟨p, by simp [h], hpeq⟩)
        omega
      · have := projInputsDag_bor_sum_pos ht (.inl ⟨p, by simp [h], hpeq⟩)
        omega
      · have := projInputDag_bor_containsBorrowMut hh (.inl ⟨p, by simp [h], hpeq⟩)
        omega
      · have := projInputsDag_bor_sum_pos ht (.inl ⟨p, by simp [h], hpeq⟩)
        omega
    · simp only [List.mem_append] at hq
      rcases hq with h0 | h1
      · have := projInputDag_bor_containsBorrowMut hh (.inr ⟨q, h0, τ_p, R, hqeq⟩)
        omega
      · have := projInputsDag_bor_sum_pos ht (.inr ⟨q, h1, τ_p, R, hqeq⟩)
        omega

omit hlc [LLBC.Iris.LLBCGS hlc GF] Eff [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] in
private theorem projInputDag_dir_bm_eq_nil_of_allowAny {Ω : State} {r : RegionVar} :
    ∀ {allowAny : Bool} {v : Val} {τ : Ty} {dir nest : List Val} {projs pipe : List AbsProj},
      allowAny = Bool.true →
      ProjInputDag Ω r allowAny v τ dir nest projs pipe →
      dir.flatMap activeBorrowMutTys = []
  | _, _, _, _, _, _, _, _, .ignore _ => rfl
  | _, _, _, _, _, _, _, ha, .pair h₀ h₁ => by
    rw [List.flatMap_append,
      projInputDag_dir_bm_eq_nil_of_allowAny ha h₀,
      projInputDag_dir_bm_eq_nil_of_allowAny ha h₁]
    rfl
  | _, _, _, _, _, _, _, ha, .sumLeft h _ _ => projInputDag_dir_bm_eq_nil_of_allowAny ha h
  | _, _, _, _, _, _, _, ha, .sumRight h _ _ => projInputDag_dir_bm_eq_nil_of_allowAny ha h
  | _, _, _, _, _, _, _, _, .shared _ => rfl
  | _, _, _, _, _, _, _, _, .sharedOpaque _ _ _ _ _ => by
    split <;> simp [activeBorrowMutTys]
  | _, _, _, _, _, _, _, _, .sharedNested _ hunf _ _ hinner => by
    rw [List.flatMap_append, (projInputDag_bm_pipe_eq_nil_of_canUnfoldShared hunf hinner).1]
    split <;> simp [activeBorrowMutTys]
  | _, _, _, _, _, _, _, ha, .mut _ => by simp [ha]
  | _, _, _, _, _, _, _, ha, .mutNested _ _ _ _ => by simp [ha]
  | _, _, _, _, _, _, _, _, .symProj _ _ _ _ _ | _, _, _, _, _, _, _, _, .symProjInner _ _ _ _ => rfl

omit hlc [LLBC.Iris.LLBCGS hlc GF] Eff [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] in
private theorem projInputDag_nest_bm_of_mut_nested_disj {Ω : State} {r : RegionVar} :
    ∀ {allowAny : Bool} {v : Val} {τ : Ty} {dir nest : List Val} {projs pipe : List AbsProj},
      allowAny = Bool.false →
      ProjInputDag Ω r allowAny v τ dir nest projs pipe →
      ∀ {ℓ : Loan},
        (∃ p ∈ dir.flatMap activeBorrowMutTys, p.1 = ℓ) →
        ∀ {r' dir' nest' projs' pipe'},
          ProjInputDag Ω r' Bool.false v τ dir' nest' projs' pipe' →
          (∀ ℓ', v.countBorrowMut ℓ' ≤ 1) →
          ¬ ∃ p ∈ nest'.flatMap activeBorrowMutTys, p.1 = ℓ
  | _, _, _, _, _, _, _, _, .ignore _, _, ⟨_, hp, _⟩, _, _, _, _, _, _, _ => by cases hp
  | _, _, _, _, _, _, _, _, .shared _, _, ⟨_, hp, _⟩, _, _, _, _, _, _, _ => by
    simp [activeBorrowMutTys] at hp
  | _, _, _, _, _, _, _, _, .sharedOpaque _ _ _ _ _, _, ⟨_, hp, _⟩, _, _, _, _, _, _, _ => by
    split at hp <;> simp [activeBorrowMutTys] at hp
  | _, _, _, _, _, _, _, _, .symProj _ _ _ _ _, _, ⟨_, hp, _⟩, _, _, _, _, _, _, _ => by cases hp
  | _, _, _, _, _, _, _, _, .symProjInner _ _ _ _, _, ⟨_, hp, _⟩, _, _, _, _, _, _, _ => by
    cases hp
  | _, _, _, _, _, _, _, ha, .sharedNested _ hunf _ _ hinner, ℓ, ⟨p, hp, hpeq⟩,
      r', dir', nest', projs', pipe', hpi', hnd => by
    rw [List.flatMap_append, List.mem_append] at hp
    rcases hp with hl | hin
    · split at hl <;> simp [activeBorrowMutTys] at hl
    · rw [(projInputDag_bm_pipe_eq_nil_of_canUnfoldShared hunf hinner).1] at hin; cases hin
  | _, .pair v₀ v₁, _, _, _, _, _, ha, .pair h₀ h₁, ℓ, ⟨p, hp, hpeq⟩,
      r', dir', nest', projs', pipe', hpi', hnd => by
    cases hpi' with
    | ignore _ => intro ⟨_, hq, _⟩; cases hq
    | pair h₀' h₁' =>
      intro ⟨q, hq, hqeq⟩
      simp only [List.flatMap_append, List.mem_append] at hp hq
      have hnd₀ : ∀ ℓ', v₀.countBorrowMut ℓ' ≤ 1 := fun ℓ' => by
        have := hnd ℓ'; simp only [Val.countBorrowMut] at this; omega
      have hnd₁ : ∀ ℓ', v₁.countBorrowMut ℓ' ≤ 1 := fun ℓ' => by
        have := hnd ℓ'; simp only [Val.countBorrowMut] at this; omega
      rcases hp with hp0 | hp1 <;> rcases hq with hq0 | hq1
      · exact projInputDag_nest_bm_of_mut_nested_disj ha h₀ ⟨p, hp0, hpeq⟩ h₀' hnd₀ ⟨q, hq0, hqeq⟩
      · have hc0 := projInputDag_bor_containsBorrowMut h₀ (.inl ⟨p, by simp [hp0], hpeq⟩)
        have hc1 := projInputDag_bor_containsBorrowMut h₁' (.inl ⟨q, by simp [hq1], hqeq⟩)
        have htot := hnd ℓ; simp only [Val.countBorrowMut] at htot; omega
      · have hc0 := projInputDag_bor_containsBorrowMut h₀' (.inl ⟨q, by simp [hq0], hqeq⟩)
        have hc1 := projInputDag_bor_containsBorrowMut h₁ (.inl ⟨p, by simp [hp1], hpeq⟩)
        have htot := hnd ℓ; simp only [Val.countBorrowMut] at htot; omega
      · exact projInputDag_nest_bm_of_mut_nested_disj ha h₁ ⟨p, hp1, hpeq⟩ h₁' hnd₁ ⟨q, hq1, hqeq⟩
  | _, _, _, _, _, _, _, ha, .sumLeft h _ _, ℓ, hp, r', dir', nest', projs', pipe', hpi', hnd => by
    cases hpi' with
    | ignore _ => intro ⟨_, hq, _⟩; cases hq
    | sumLeft h' _ _ =>
      exact projInputDag_nest_bm_of_mut_nested_disj ha h hp h'
        (fun ℓ' => by simpa [Val.countBorrowMut] using hnd ℓ')
  | _, _, _, _, _, _, _, ha, .sumRight h _ _, ℓ, hp, r', dir', nest', projs', pipe', hpi', hnd => by
    cases hpi' with
    | ignore _ => intro ⟨_, hq, _⟩; cases hq
    | sumRight h' _ _ =>
      exact projInputDag_nest_bm_of_mut_nested_disj ha h hp h'
        (fun ℓ' => by simpa [Val.countBorrowMut] using hnd ℓ')
  | _, .borrowMut ℓ₀ _, _, _, _, _, _, ha, .mut _, ℓ, ⟨p, hp, hpeq⟩,
      r', dir', nest', projs', pipe', hpi', hnd => by
    split at hp <;> simp [activeBorrowMutTys] at hp
    cases hpi' with
    | ignore _ => intro ⟨_, hq, _⟩; cases hq
    | «mut» _ => simp
    | mutNested _ _ _ hinner' =>
      intro ⟨q, hq, hqeq⟩
      split at hq
      · cases hq
      · have hc_in := projInputDag_bor_containsBorrowMut hinner' (.inl ⟨q, hq, hqeq⟩)
        have htot := hnd ℓ
        simp only [Val.countBorrowMut] at htot
        rw [hp] at hpeq
        dsimp only at hpeq
        rw [hpeq] at htot
        simp at htot
        omega
  | _, .borrowMut ℓ₀ _, _, _, _, _, _, ha, .mutNested _ _ _ _,
      ℓ, ⟨p, hp, hpeq⟩, r', dir', nest', projs', pipe', hpi', hnd => by
    split at hp <;> simp [activeBorrowMutTys] at hp
    cases hpi' with
    | ignore _ => intro ⟨_, hq, _⟩; cases hq
    | «mut» _ => simp
    | mutNested _ _ _ hinner' =>
      intro ⟨q, hq, hqeq⟩
      split at hq
      · cases hq
      · have hc_in := projInputDag_bor_containsBorrowMut hinner' (.inl ⟨q, hq, hqeq⟩)
        have htot := hnd ℓ
        simp only [Val.countBorrowMut] at htot
        rw [hp] at hpeq
        dsimp only at hpeq
        rw [hpeq] at htot
        simp at htot
        omega

omit hlc [LLBC.Iris.LLBCGS hlc GF] Eff [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] in
theorem projInputsDag_dir_nest_disjoint {Ω : State} {r₁ r₂ : RegionVar} :
    ∀ {vs : List Val} {τs : List Ty}
      {dir₁ nest₁ projs₁ pipe₁ dir₂ nest₂ projs₂ pipe₂},
      ProjInputsDag Ω r₁ vs τs dir₁ nest₁ projs₁ pipe₁ →
      ProjInputsDag Ω r₂ vs τs dir₂ nest₂ projs₂ pipe₂ →
      (∀ ℓ, (vs.map (Val.countBorrowMut ℓ)).sum ≤ 1) →
      ∀ {ℓ : Loan},
        (∃ p ∈ dir₁.flatMap activeBorrowMutTys, p.1 = ℓ) →
        ¬ ∃ p ∈ nest₂.flatMap activeBorrowMutTys, p.1 = ℓ
  | [], [], _, _, _, _, _, _, _, _, .nil, .nil, _, _, ⟨_, hp, _⟩ => by cases hp
  | v :: vs, τ :: τs, _, _, _, _, _, _, _, _, .cons h1t h1tl, .cons h2t h2tl, hnd, ℓ, ⟨p, hp, hpeq⟩ => by
    intro ⟨q, hq, hqeq⟩
    simp only [List.flatMap_append, List.mem_append] at hp hq
    have hnd_hd : ∀ ℓ', v.countBorrowMut ℓ' ≤ 1 := fun ℓ' => by
      have := hnd ℓ'; simp only [List.map_cons, List.sum_cons] at this; omega
    have hnd_tl : ∀ ℓ', (vs.map (Val.countBorrowMut ℓ')).sum ≤ 1 := fun ℓ' => by
      have := hnd ℓ'; simp only [List.map_cons, List.sum_cons] at this; omega
    rcases hp with hp0 | hp1 <;> rcases hq with hq0 | hq1
    · exact projInputDag_nest_bm_of_mut_nested_disj rfl h1t ⟨p, hp0, hpeq⟩ h2t hnd_hd ⟨q, hq0, hqeq⟩
    · have c0 := projInputDag_bor_containsBorrowMut h1t (.inl ⟨p, by simp [hp0], hpeq⟩)
      have c1 := projInputsDag_bor_sum_pos h2tl (.inl ⟨q, by simp [hq1], hqeq⟩)
      have := hnd ℓ; simp only [List.map_cons, List.sum_cons] at this; omega
    · have c0 := projInputDag_bor_containsBorrowMut h2t (.inl ⟨q, by simp [hq0], hqeq⟩)
      have c1 := projInputsDag_bor_sum_pos h1tl (.inl ⟨p, by simp [hp1], hpeq⟩)
      have := hnd ℓ; simp only [List.map_cons, List.sum_cons] at this; omega
    · exact projInputsDag_dir_nest_disjoint h1tl h2tl hnd_tl ⟨p, hp1, hpeq⟩ ⟨q, hq1, hqeq⟩

omit hlc [LLBC.Iris.LLBCGS hlc GF] Eff [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] in
private theorem absSumCnt_mem_eq_zero_pre {cnt : Val → Nat} :
    ∀ {abs : List RegionAbs}, absSumCnt cnt abs = 0 → ∀ A ∈ abs, ∀ w ∈ A.vals, cnt w = 0 := by
  intro abs
  induction abs with
  | nil => intro _ _ hA; cases hA
  | cons B rest ih =>
    intro hsum A hA w hw
    simp only [absSumCnt, List.map_cons, List.sum_cons] at hsum
    have hB : listSumCnt cnt B.vals = 0 := by omega
    have hrest : absSumCnt cnt rest = 0 := by dsimp only [absSumCnt]; omega
    rcases List.mem_cons.mp hA with rfl | hA'
    · clear hsum hrest ih
      have go : ∀ vs : List Val, listSumCnt cnt vs = 0 → ∀ u ∈ vs, cnt u = 0 := by
        intro vs hvs u hu
        induction vs with
        | nil => cases hu
        | cons v vs ihv =>
          simp only [listSumCnt, List.map_cons, List.sum_cons] at hvs
          rcases List.mem_cons.mp hu with rfl | hu'
          · omega
          · exact ihv (by dsimp only [listSumCnt]; omega) hu'
      exact go A.vals hB w hw
    · exact ih hrest A hA' w hw

omit hlc [LLBC.Iris.LLBCGS hlc GF] Eff [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] in
theorem dag_inBorLoans_wf {Ω₀ Ω_n : State} {args : List Operand} {argVals : List Val}
    (hΩ₀ : PartialStateWF Ω₀) (hpend₀ : Ω₀.PendingProjWF)
    (hargs : EvalArgs .llbcSharp Ω₀ args argVals Ω_n)
    {ℓ : Loan} (hpos : 1 ≤ (argVals.map (Val.countBorrowMut ℓ)).sum) :
    IsZeroOf (Val.countBorrowMut ℓ) Ω_n ∧
    ¬ Ω_n.containsLoanShr ℓ ∧
    (∀ A ∈ Ω_n.abs, ∀ τ R, AbsProj.pendingProjLoans ℓ τ R ∉ A.projs) ∧
    (∀ A ∈ Ω_n.abs, ∀ w ∈ A.vals, w.countBorrowMut ℓ = 0) := by
  have hinv := EvalArgs.borrowMut_inv_cw_nl hΩ₀ hargs ℓ
  rcases hinv.1 with ⟨hz, _⟩ | ⟨_, hz0⟩
  · have hpend_n : Ω_n.PendingProjWF := EvalArgs.preserves_pendingProjWF_nl hargs hpend₀
    refine ⟨hz, fun hs => hinv.2 hpos hs, fun A hA τ R hp => ?_,
      absSumCnt_mem_eq_zero_pre hz.2⟩
    obtain ⟨B, hB, hmem, _⟩ := hpend_n.loan_borrow A hA ℓ τ R hp
    have hc := absSumCnt_mem_eq_zero_pre hz.2 B hB (.borrowMut ℓ (.ignored τ)) hmem
    simp [Val.countBorrowMut] at hc
  · omega

/-! ### `call_dag_pre_extract` & `stmt_callSymbolicDag_of_postHook` -/

/-- Pure and Iris pre-call extraction for `callSymbolicDag`:
    starting from evaluated runtime arguments `Hlist` and the caller's focused `OwnIntermNested`
    frame after `evalArgs_lwp_nested_sound`, calls `callArgsDag_extract` and
    `funSpecPreNested_of_dag_pre`, returning:
    - `envInShrs`, `poolInShrs`, `symShrs`, `allShrs`, `f_pool''`, and the `FunSpecIdxNested prog` entry `idx`,
    - `funSpecPreNested γt E fnEnv idx` ready for `ProgFnSpecsNested`,
    - the exact remaining caller-state `OwnIntermNested` frame,
    - and all pure / projection / `inBorLoans` / `ShrSpineOK` invariants needed by post-call installation. -/
theorem call_dag_pre_extract
    {γt : LLBC.ThreadId} {E : CoPset} {prog : Prog} {fnEnv : FnEnv Eff}
    {L : Loan → LLBC.Loan} {S : ShrCtx} {S_sym : SymCtx}
    {uMap : Unnamed → Option LLBC.Unnamed} {bMap : Var → Option PL.BlockId}
    {ctx : NestedResCtx GF}
    {fracsEnv' loanFracsEnv : Ident → FracMap}
    {fracsAbsReq fracsAbsOut : AbsId → FracMap}
    {f_pool' qTargets : FracMap} {ls_pool : List Loan}
    {inSymBs : List SymId}
    {L_ext : Loan → Option LLBC.Loan} {S_ext : ShrCtx}
    {Ω₀ Ω_n : State} {ρ_anon : SemEnv Eff}
    {args : List Operand} {argVals : List Val}
    {fd : FunDecl} {fnName : FunName} {hfn : prog.findFun? fnName = some fd}
    {As : List RegionAbs} {v_out : Val}
    {f_sem : FnSem Eff}
    {arg_fs : List FracMap} {arg_llbcs : List LLBC.Val} {arg_hvs : List DataVal}
    {arg_pls : List PL.PLVal} {u_anons : List Unnamed}
    {Φ_panic : IProp GF} {Ψ_itree : DataVal × List (BackClosure Eff) → IProp GF}
    (hΩ₀ : PartialStateWF Ω₀) (hpend₀ : Ω₀.PendingProjWF)
    (hargs : EvalArgs .llbcSharp Ω₀ args argVals Ω_n)
    (hall_n : Ω_n.AllUniqueAbs) (huniq_n : Ω_n.UniqueLoanShr)
    (hinst : InstSigDag Ω_n fd.regions (fd.params.map Prod.snd) argVals fd.retTy fd.outlives As v_out)
    (hfn_sem : fnEnv fnName = some f_sem)
    (hl1 : arg_fs.length = argVals.length)
    (hl2 : arg_llbcs.length = argVals.length)
    (hl3 : arg_hvs.length = argVals.length)
    (hl4 : arg_pls.length = argVals.length)
    (hl5 : u_anons.length = argVals.length) :
    ([∗list] p ∈ argVals.zip (arg_fs.zip (arg_llbcs.zip (arg_hvs.zip (arg_pls.zip u_anons)))),
      LLBC.Iris.HasValConcretizes p.2.2.1 p.2.2.2.2.1 ∗ (p.2.2.2.2.2 ↦anon[γt] p.2.2.1) ∗
      symRawShrBagOf γt S_sym (valAllSymBs p.1) ∗
      (∃ ρ_arg, OwnValFrac (GF := GF) γt L S ρ_arg p.2.1 p.1 p.2.2.1 p.2.2.2.1 S_sym)) ∗
    OwnIntermNested (GF := GF) γt E L S S_sym uMap bMap ctx fracsEnv' loanFracsEnv fracsAbsReq fracsAbsOut
      f_pool' (arg_fs.foldl FracMap.add FracMap.empty) qTargets ls_pool inSymBs L_ext S_ext Ω_n ρ_anon ∗
    ▷ LeanDev.ITree.Iris.wpMWith E Φ_panic (f_sem arg_hvs) Ψ_itree ⊢
      LLBC.Iris.LUpd γt E (∃ (envInShrs poolInShrs : List (RegionVar × Loan × PosFrac × LLBC.Val))
        (symShrs allShrs : List (RegionVar × LLBC.Loan × PosFrac × LLBC.Val))
        (f_pool'' : FracMap)
        (hlen_pls : arg_pls.length = fd.params.length),
        let idx : FunSpecIdxNested (hlc := hlc) (GF := GF) (Eff := Eff) prog :=
          { fnName := fnName
            fd := fd
            hfd := hfn
            arg_pls := arg_pls
            arg_llbcs := arg_llbcs
            arg_hvs := arg_hvs
            shrArgs := allShrs
            hlen_pls := hlen_pls
            Φ_panic := Φ_panic
            Ψ_itree := Ψ_itree }
        let inShrs := envInShrs ++ poolInShrs
        iprop(⌜fd.params.length = arg_llbcs.length ∧
          arg_hvs.length = fd.params.length ∧
          List.Forall₂ (fun τ q => TyMatchesLLBCDag τ q.1 q.2) (fd.params.map Prod.snd) (arg_llbcs.zip arg_hvs) ∧
          (allShrs.filter (·.1 != staticRegion)).Perm (inShrs.map (fun x => (x.1, L x.2.1, x.2.2)) ++ symShrs) ∧
          (∀ x ∈ inShrs, x.1 ∈ fd.regions ∧ Ω_n.containsLoanShr x.2.1 ∧
            ∃ hv_s, S x.2.1 = some (x.2.2.2, hv_s)) ∧
          (∀ x ∈ symShrs, x.1 ∈ fd.regions) ∧
          (∀ r ps_dir ps_nest projs_in pipe_in,
            ProjInputsDag Ω_n r argVals (fd.params.map Prod.snd) ps_dir ps_nest projs_in pipe_in →
            ∀ p ∈ projs_in, p.isPending = Bool.false →
              ∃ sr, S_sym p.symId = some sr ∧ (p.ty.hasShrBorrows = Bool.false → ShrSpineOK p.ty sr.lv = Bool.true)) ∧
          (∀ r ∈ fd.regions, ∀ ps_dir ps_nest projs_in pipe_in,
            ProjInputsDag Ω_n r argVals (fd.params.map Prod.snd) ps_dir ps_nest projs_in pipe_in →
            ∀ ℓ, ((ps_dir ++ ps_nest).any (Val.containsBorrowShrRes ℓ)) = Bool.true ↔
              ∃ x ∈ inShrs, x.1 = r ∧ x.2.1 = ℓ) ∧
          (∀ r ps_dir ps_nest projs_in pipe_in,
            ProjInputsDag Ω_n r argVals (fd.params.map Prod.snd) ps_dir ps_nest projs_in pipe_in →
            ∀ ℓ, ((∃ p ∈ (ps_dir ++ ps_nest).flatMap activeBorrowMutTys, p.1 = ℓ) ∨
              (∃ p ∈ pipe_in, ∃ τ_p R, p = .pendingProjLoans ℓ τ_p R)) →
              1 ≤ (argVals.map (Val.countBorrowMut ℓ)).sum ∧
              IsZeroOf (Val.countBorrowMut ℓ) Ω_n ∧
              ¬ Ω_n.containsLoanShr ℓ ∧
              (∀ A ∈ Ω_n.abs, ∀ τ R, AbsProj.pendingProjLoans ℓ τ R ∉ A.projs) ∧
              (∀ A ∈ Ω_n.abs, ∀ w ∈ A.vals, w.countBorrowMut ℓ = 0)) ∧
          (∀ r₁ r₂ dir₁ nest₁ projs₁ pipe₁ dir₂ nest₂ projs₂ pipe₂,
            ProjInputsDag Ω_n r₁ argVals (fd.params.map Prod.snd) dir₁ nest₁ projs₁ pipe₁ →
            ProjInputsDag Ω_n r₂ argVals (fd.params.map Prod.snd) dir₂ nest₂ projs₂ pipe₂ →
            ∀ ℓ, (∃ p ∈ dir₁.flatMap activeBorrowMutTys, p.1 = ℓ) →
              ¬ ∃ p ∈ nest₂.flatMap activeBorrowMutTys, p.1 = ℓ) ∧
          (∀ r ∈ fd.regions, ∀ ps_dir ps_nest projs_in pipe_in,
            ProjInputsDag Ω_n r argVals (fd.params.map Prod.snd) ps_dir ps_nest projs_in pipe_in →
            List.Forall₂
              (fun kp sl => kp.1 = L sl.1 ∧ kp.2 = sl.2)
              (llbcBorrowsOutListAtNested r fd.params arg_llbcs)
              (ps_dir.flatMap activeBorrowMutTys) ∧
            ((fd.params.zip arg_llbcs).flatMap fun q => llbcDagPendingLoansAt r q.1.2 q.2) =
              pipe_in.filterMap (fun p => match p with | .pendingProjLoans ℓ τ_in _ => some (L ℓ, τ_in) | _ => none) ∧
            (∀ p ∈ pipe_in, ∃ ℓ τ_in, p = .pendingProjLoans ℓ τ_in [r]) ∧
            ((fd.params.zip arg_llbcs).flatMap fun q => llbcDagParamMutSlotsAt r q.1.2 q.2) =
              ((fd.params.zip (argVals.zip arg_llbcs)).flatMap fun q => llbcDagParamMutSlotsConcrete r q.1.2 q.2.1 q.2.2) ++
              ((fd.params.zip (argVals.zip arg_llbcs)).flatMap fun q => llbcDagParamMutSlotsSym r q.1.2 q.2.1 q.2.2) ∧
            TyFlattenTargetMatchDagList r
              (((fd.params.zip (argVals.zip arg_llbcs)).flatMap fun q =>
                llbcDagParamMutSlotsConcrete r q.1.2 q.2.1 q.2.2).map Prod.fst)
              ((ps_nest.flatMap activeBorrowMutTys).map fun p => eraseTyData p.2) ∧
            TyFlattenTargetMatchDagList r
              ((((fd.params.zip arg_llbcs).flatMap fun q => llbcMutProjSlotsAt r q.1.2 q.2) ++
                ((fd.params.zip (argVals.zip arg_llbcs)).flatMap fun q =>
                  llbcDagParamMutSlotsSym r q.1.2 q.2.1 q.2.2)).map Prod.fst)
              ((projs_in.filterMap AbsProj.projBorrowsSlotData?).map Prod.snd)) ∧
          (∀ r ∈ fd.regions, ∀ ps_dir ps_nest projs_in pipe_in,
            ProjInputsDag Ω_n r argVals (fd.params.map Prod.snd) ps_dir ps_nest projs_in pipe_in →
            ∀ (ctx_cur : NestedResCtx GF),
              (∀ p ∈ ps_nest.flatMap activeBorrowMutTys,
                isNestedMutSlot p.2 = Bool.true → ∀ v shr, (emp : IProp GF) ⊢ ctx_cur.resBor p.1 v shr) →
              ∀ hvs : List DataVal,
                hvs.length =
                  ((fd.params.zip (argVals.zip arg_llbcs)).flatMap fun q =>
                    llbcDagParamMutSlotsConcrete r q.1.2 q.2.1 q.2.2).length →
                concreteProjMut (GF := GF) γt r
                  ((fd.params.zip (argVals.zip arg_llbcs)).flatMap fun q =>
                    llbcDagParamMutSlotsConcrete r q.1.2 q.2.1 q.2.2) hvs ⊢
                  absMutBorrowOutputsNested (GF := GF) γt L ctx_cur
                    (ps_nest.flatMap activeBorrowMutTys)
                    (flattenDataValsToTys
                      (((fd.params.zip (argVals.zip arg_llbcs)).flatMap fun q =>
                        llbcDagParamMutSlotsConcrete r q.1.2 q.2.1 q.2.2).map fun q => giveBackDataTy [r] q.1)
                      ((ps_nest.flatMap activeBorrowMutTys).map fun p => eraseTyData p.2) hvs)) ∧
          (∀ r ∈ fd.regions, ∀ ps_dir ps_nest projs_in pipe_in,
            ProjInputsDag Ω_n r argVals (fd.params.map Prod.snd) ps_dir ps_nest projs_in pipe_in →
            ∀ hvs : List DataVal,
              hvs.length =
                (((fd.params.zip arg_llbcs).flatMap fun q => llbcMutProjSlotsAt r q.1.2 q.2) ++
                 ((fd.params.zip (argVals.zip arg_llbcs)).flatMap fun q =>
                  llbcDagParamMutSlotsSym r q.1.2 q.2.1 q.2.2)).length →
              concreteProjMut (GF := GF) γt r
                (((fd.params.zip arg_llbcs).flatMap fun q => llbcMutProjSlotsAt r q.1.2 q.2) ++
                 ((fd.params.zip (argVals.zip arg_llbcs)).flatMap fun q =>
                  llbcDagParamMutSlotsSym r q.1.2 q.2.1 q.2.2)) hvs ⊢
                absProjMutOutputs (GF := GF) γt S_sym projs_in
                  (flattenDataValsToTys
                    ((((fd.params.zip arg_llbcs).flatMap fun q => llbcMutProjSlotsAt r q.1.2 q.2) ++
                      ((fd.params.zip (argVals.zip arg_llbcs)).flatMap fun q =>
                        llbcDagParamMutSlotsSym r q.1.2 q.2.1 q.2.2)).map fun q => giveBackDataTy [r] q.1)
                    ((projs_in.filterMap AbsProj.projBorrowsSlotData?).map Prod.snd) hvs)) ∧
          (∀ r ps_dir ps_nest projs_in pipe_in,
            ProjInputsDag Ω_n r argVals (fd.params.map Prod.snd) ps_dir ps_nest projs_in pipe_in →
            rawShrTokBag (GF := GF) γt (shrTokAt r symShrs) ∗
              concreteProjShr γt r ((fd.params.zip arg_llbcs).flatMap fun q =>
                adtShrSlotsAt r q.1.2 q.2 ++ llbcDagAdtShrSlotsAt r q.1.2 q.2) ⊢
              absProjShrOutputs γt S_sym projs_in)⌝ ∗
        funSpecPreNested (hlc := hlc) (GF := GF) γt E fnEnv idx ∗
        OwnIntermNested (GF := GF) γt E L S S_sym uMap bMap ctx fracsEnv' loanFracsEnv fracsAbsReq fracsAbsOut
          f_pool'' (shrFoldNested inShrs) qTargets ls_pool inSymBs L_ext S_ext Ω_n ρ_anon)) := by
  iintro ⟨Hlist, Hinterm, Hwp⟩
  icases ownIntermNested_focus_pool_static huniq_n $$ Hinterm with
    ⟨⟨%hpool_nd, %hf_pool_cov, %hshr_pos, %hfind_shr⟩, Hpool, Hclose_pool⟩
  icases (ownValFrac_list_valMatchesLLBC_peek (GF := GF) (γt := γt) (L := L) (S := S) (S_sym := S_sym) _) $$ Hlist with
    ⟨Hlist, %hm_args⟩
  have hin_projs_spine : ∀ r ps_dir ps_nest projs_in pipe_in,
      ProjInputsDag Ω_n r argVals (fd.params.map Prod.snd) ps_dir ps_nest projs_in pipe_in →
      ∀ p ∈ projs_in, p.isPending = Bool.false →
        ∃ sr, S_sym p.symId = some sr ∧ (p.ty.hasShrBorrows = Bool.false → ShrSpineOK p.ty sr.lv = Bool.true) := by
    intro r ps_dir ps_nest projs_in pipe_in hpj p hp hnp
    let us := (arg_llbcs.zip arg_hvs).map fun q => (q.1.stripShrLoans, q.2)
    refine valMatchesLLBCOwn_projInputsDag_shrSpine (L := L) (S := S) (us := us) (fun q hq => ?_)
      (by simp [us, List.length_zip]; omega) hpj p hp hnp
    obtain ⟨k, hk, hqk⟩ := List.getElem_of_mem hq
    have hk1 : k < argVals.length := by simp [List.length_zip, us] at hk; omega
    have hmem_k := List.getElem_mem
      (l := argVals.zip (arg_fs.zip (arg_llbcs.zip (arg_hvs.zip (arg_pls.zip u_anons)))))
      (n := k) (by simp [List.length_zip]; omega)
    obtain ⟨ρ_arg, hvm⟩ := hm_args _ hmem_k
    simp only [List.getElem_zip, List.getElem_map, us] at hqk hvm
    rw [← hqk]
    exact ⟨ρ_arg, hvm⟩
  have hfl_f : fd.isStage1aFlatSig = Bool.false :=
    isStage1aFlatSig_false_of_instSigDag hinst
  cases hinst with
  | @mk _ _ _ _ _ _ _ _ _ hdag _ _ _ _ _ _ htyped _ _ _ _ _ _ _ hwsDag hord _ _ _ _ _ _ _ hnoStaticReg _ _ =>
    obtain ⟨hnsum, hnoDeep, hnoMix, hclean⟩ := wsDag_callArgsDag_guards hdag hwsDag
    have hord_dag : ∀ r ∈ fd.regions,
        nestedArgMutOrderListAuxDag r argVals (fd.params.map Prod.snd) = Bool.true := by
      dsimp only [nestedArgMutOrderOkDag] at hord
      exact fun r hr => List.all_eq_true.mp hord r hr
    have hlen_argVals : argVals.length = (fd.params.map Prod.snd).length :=
      htyped.length_eq
    have hlen_pls : arg_pls.length = fd.params.length := by
      simp only [List.length_map] at hlen_argVals; omega
    have hlen_llbcs : fd.params.length = arg_llbcs.length := by
      simp only [List.length_map] at hlen_argVals; omega
    have hlen_hvs : arg_hvs.length = fd.params.length := by
      simp only [List.length_map] at hlen_argVals; omega
    have hnd_bms : ∀ ℓ, (argVals.map (Val.countBorrowMut ℓ)).sum ≤ 1 := fun ℓ => by
      rcases (EvalArgs.borrowMut_inv_cw_nl hΩ₀ hargs ℓ).1 with ⟨_, hle⟩ | ⟨_, hz⟩ <;> omega
    icases callArgsDag_extract (GF := GF) (γt := γt) (L := L) (S := S) (S_sym := S_sym)
      (Ω := Ω_n) (regions := fd.regions) (ρ_s := ρ_anon.vars)
      hfind_shr hall_n huniq_n hpool_nd htyped hnsum hnoDeep hnoMix hclean hord_dag
      hl1 hl2 hl3 hl4 hl5 hf_pool_cov hshr_pos $$ [Hlist Hpool] with
      ⟨%envInShrs, %poolInShrs, %symShrs, %allShrs, %f_pool'',
        ⟨%htm_args, %hshr_args, %hperm, %hfold_acc, %hf_pool_split, %hf_pool''_cov, %hf_pool''_pos,
          %h_reg_all, %h_inShr_dom, %hin_ok, %hsym_ok⟩,
        Hconcs, Hraw_all, Hpool'', %h_concMut, %h_projMut, %h_projShr⟩
    · iframe Hlist Hpool
    let envInShrs' := envInShrs.filter (fun x => x.1 != staticRegion)
    let poolInShrs' := poolInShrs.filter (fun x => x.1 != staticRegion)
    let inShrs := envInShrs' ++ poolInShrs'
    let dropShrs := (envInShrs ++ poolInShrs).filter (fun x => x.1 == staticRegion)
    have hinShrs_eq : inShrs = (envInShrs ++ poolInShrs).filter (fun x => x.1 != staticRegion) := by
      dsimp only [inShrs, envInShrs', poolInShrs']; rw [← List.filter_append]
    obtain ⟨hpart_shr, hperm_filt, hin_inShrs, hdrop_static, hheld_imp_env, hdom_iff⟩ :=
      shrFoldNested_split_static hnoStaticReg hperm hin_ok hsym_ok
    rw [← hinShrs_eq] at hpart_shr hperm_filt hin_inShrs hheld_imp_env hdom_iff
    have hfold_eq : List.foldl FracMap.add FracMap.empty arg_fs = shrFoldNested envInShrs := by
      rw [hfold_acc FracMap.empty, FracMap.empty_add]
    have hheld_imp : ∀ ℓ, ((arg_fs.foldl FracMap.add FracMap.empty) ℓ).isSome = Bool.true →
        (shrFoldNested inShrs ℓ).isSome = Bool.true ∨ (shrFoldNested dropShrs ℓ).isSome = Bool.true := fun ℓ hs => by
      rw [hfold_eq] at hs; exact hheld_imp_env ℓ hs
    have hsum_pool_eq :
        FracMap.add (FracMap.add (shrFoldNested inShrs) (shrFoldNested dropShrs)) f_pool'' =
          FracMap.add (arg_fs.foldl FracMap.add FracMap.empty) f_pool' := by
      rw [hpart_shr, hfold_eq, shrFoldNested_append, FracMap.add_assoc, ← hf_pool_split]
    have h_inShr_dom_fin : ∀ r ∈ fd.regions, ∀ ps_dir ps_nest projs_in pipe_in,
        ProjInputsDag Ω_n r argVals (fd.params.map Prod.snd) ps_dir ps_nest projs_in pipe_in →
        ∀ ℓ, ((ps_dir ++ ps_nest).any (Val.containsBorrowShrRes ℓ)) = Bool.true ↔
          ∃ x ∈ inShrs, x.1 = r ∧ x.2.1 = ℓ :=
      fun r hr ps_dir ps_nest projs_in pipe_in hpj ℓ =>
        (h_inShr_dom r ps_dir ps_nest projs_in pipe_in hpj ℓ).trans (hdom_iff r hr ℓ)
    ihave Hinterm_fin := Hclose_pool $$ %f_pool'' %(shrFoldNested inShrs) %(shrFoldNested dropShrs)
      %⟨hf_pool''_cov, hf_pool''_pos, hdrop_static, hheld_imp, hsum_pool_eq⟩ Hpool''
    imod (unpack_anon_ownVal_list_nl (GF := GF) (γt := γt) (E := E)
      (hl4.trans hl2.symm) (hl4.trans hl5.symm)) $$ Hconcs with ⟨%hval_llbcs, Hown_args⟩
    iapply LLBC.Iris.LUpd_intro
    iexists envInShrs', poolInShrs', symShrs, allShrs, f_pool'', hlen_pls
    isplitl []
    · ipureintro
      refine ⟨hlen_llbcs, hlen_hvs, htm_args, hperm_filt, hin_inShrs, hsym_ok, hin_projs_spine, h_inShr_dom_fin,
        fun r ps_dir ps_nest projs_in pipe_in hpj ℓ hmem => ?_,
        fun r₁ r₂ dir₁ nest₁ projs₁ pipe₁ dir₂ nest₂ projs₂ pipe₂ h1 h2 ℓ hm =>
          projInputsDag_dir_nest_disjoint h1 h2 hnd_bms hm,
        fun r hr ps_dir ps_nest projs_in pipe_in hpj =>
          h_reg_all r hr ps_dir ps_nest projs_in pipe_in fd.params rfl hpj,
        fun r hr ps_dir ps_nest projs_in pipe_in hpj ctx_cur hres hvs hlen =>
          h_concMut r hr ps_dir ps_nest projs_in pipe_in fd.params rfl hpj ctx_cur hres hvs hlen,
        fun r hr ps_dir ps_nest projs_in pipe_in hpj hvs hlen =>
          h_projMut r hr ps_dir ps_nest projs_in pipe_in fd.params rfl hpj hvs hlen,
        fun r ps_dir ps_nest projs_in pipe_in hpj =>
          h_projShr r ps_dir ps_nest projs_in pipe_in fd.params rfl hpj⟩
      · have hpos := projInputsDag_bor_sum_pos hpj hmem
        exact ⟨hpos, dag_inBorLoans_wf hΩ₀ hpend₀ hargs hpos⟩
    let idx_pre : FunSpecIdxNested (hlc := hlc) (GF := GF) (Eff := Eff) prog :=
      { fnName := fnName, fd := fd, hfd := hfn, arg_pls := arg_pls,
        arg_llbcs := arg_llbcs, arg_hvs := arg_hvs, shrArgs := allShrs,
        hlen_pls := hlen_pls, Φ_panic := Φ_panic, Ψ_itree := Ψ_itree }
    isplitl [Hown_args Hraw_all Hwp]
    · iapply (funSpecPreNested_of_dag_pre (hlc := hlc) (GF := GF) (Eff := Eff) (i := idx_pre)
        hfl_f hfn_sem hlen_llbcs.symm hlen_hvs hwsDag htm_args hshr_args)
      isplitl [Hown_args]
      · iapply (ownVal_list_add_isLLBC_dag hval_llbcs); iexact Hown_args
      · iframe Hraw_all Hwp
    · iexact Hinterm_fin

/-- Post-call installation hook for Stage 2b general DAG calls (`callSymbolicDag`), matching
    `StmtSoundDagPre.stmt_callSymbolicDag_of_postHook` and `StmtSoundNestedDriver.CallDagSoundProp`. -/
def DagCallPostHook (GF : BundledGFunctors) [LLBC.Iris.LLBCGS hlc GF]
    (Eff : LeanDev.ITree.Effect) [LeanDev.ITree.Iris.HasMagicSpecs GF Eff]
    (CtxWF : NestedResCtx GF → Prop) (prog : Prog) : Prop :=
  ∀ {R : Type} {γt : LLBC.ThreadId} {st : Iris.Stuckness} {E : CoPset}
    {env : PL.Iris.VarEnv}
    {bMap : Var → Option PL.BlockId} {qTargets : FracMap}
    {L_ext : Loan → Option LLBC.Loan} {S_ext : ShrCtx} {S_sym_ext : SymCtx}
    {L : Loan → LLBC.Loan} {S : ShrCtx} {S_sym : SymCtx}
    {uMap : Unnamed → Option LLBC.Unnamed} {ctx : NestedResCtx GF}
    {fracsEnv' loanFracsEnv : Ident → FracMap}
    {fracsAbsReq fracsAbsOut : AbsId → FracMap}
    {f_pool'' : FracMap} {ls_pool : List Loan}
    {Ω₀ Ω_n Ω_abs Ω' : State} {ρ₀ ρ_anon : SemEnv Eff}
    {dest : Place} {fnName : FunName} {args : List Operand} {fd : FunDecl}
    {argVals : List Val} {As : List RegionAbs} {v_out v_p : Val} {h : Hole} {u : Unnamed}
    {k : ContITree Eff R}
    {arg_pls : List PL.PLVal} {arg_llbcs : List LLBC.Val} {arg_hvs : List DataVal}
    {vs_ret : PL.PLVal} {dv_p : DataVal}
    {envInShrs poolInShrs : List (RegionVar × Loan × PosFrac × LLBC.Val)}
    {symShrs allShrs : List (RegionVar × LLBC.Loan × PosFrac × LLBC.Val)}
    {Φ_panic : IProp GF} {Ψ : R → IProp GF}
    (hfn : prog.findFun? fnName = some fd)
    (hlen_pls : arg_pls.length = fd.params.length),
    let paramTys := fd.params.map Prod.snd
    let inShrs := envInShrs ++ poolInShrs
    let idx : FunSpecIdxNested (hlc := hlc) (GF := GF) (Eff := Eff) prog :=
      { fnName := fnName
        fd := fd
        hfd := hfn
        arg_pls := arg_pls
        arg_llbcs := arg_llbcs
        arg_hvs := arg_hvs
        shrArgs := allShrs
        hlen_pls := hlen_pls
        Φ_panic := Φ_panic
        Ψ_itree := fun (hv_ret, backs) =>
          let runCont (ρ_backs : SemEnv Eff) : ITree.ITree (ITree.BaseE ⊕ₑ Eff) R :=
            bindValSymsValITree (v_out.expandShrLoans As) hv_ret
              (fun ρ_sym => ITree.ITree.bind
                (translatePlaceUpdateITree Ω₀ dest (fun _ => .ret hv_ret) ρ_sym)
                fun dv_upd => k (ρ_sym.setVar (.prog dest.rootVar) dv_upd))
              ρ_backs
          LeanDev.ITree.Iris.wpMWith E Φ_panic
            (if fd.hasNonStaticMutSignature then
              match bindCallBacksDagFor fd As backs ρ_anon with
              | some ρ_backs => runCont ρ_backs
              | none => ITree.ITree.panic
            else runCont (bindDefaultCallBacks As ρ_anon))
            Ψ }
    ↑LLBC.Iris.syncN ⊆ E →
    (∀ fn fd', prog.findFun? fn = some fd' → fd'.regions.Nodup) →
    CtxWF ctx →
    NestedReorgBaseWF Ω₀ ρ₀ →
    EnvMatchesBMap bMap env →
    EnvStepRel Ω₀ Ω_n →
    (∀ ℓ ℓ_pl, L_ext ℓ = some ℓ_pl → Ω₀.containsLoan ℓ) →
    ExtSymCtxPin S_sym_ext S_sym Ω₀ →
    Ω_n.abs = Ω₀.abs →
    fd.regions.Nodup →
    (∀ τ ∈ paramTys, ∀ ρ ∈ τ.nonStaticRegions, ρ ∈ fd.regions) →
    (∀ ρ ∈ fd.retTy.nonStaticRegions, ρ ∈ fd.regions) →
    (fd.nestedInnerRegionsDag ≠ [] → ∀ τ ∈ paramTys, τ.noRefInRef = Bool.true) →
    (∀ A ∈ As, A.isStatic = Bool.false → ITree.Iris.pureShrM GF Eff = Bool.true → A.noPureShr = Bool.false →
      (!fd.emitBack && !fd.hasNonStaticMutSignature) = Bool.true) →
    EvalArgs .llbcSharp Ω₀ args argVals Ω_n →
    InstSigDag Ω_n fd.regions paramTys argVals fd.retTy fd.outlives As v_out →
    Ω_abs = Ω_n.pushAbsList As →
    ResolvePlace Ω_abs .mut dest h → Ω_abs.lookup h = some v_p →
    v_p.canOverwriteInAssign = Bool.true →
    Ω_abs.update h v_out = some Ω' → Ω' (.unnamed u) = none →
    v_p.sizeof = dest.ty.sizeof → v_out.sizeof = dest.ty.sizeof →
    Ω₀.envTypesPreserved Ω_n = Bool.true →
    EqUpToRegions (stateValTy Ω_abs v_out) dest.ty →
    ((v_p.isBot = Bool.false ∨ ∀ id, h ≠ .id id) → eraseTyData (stateValTy Ω_abs v_p) = eraseTyData dest.ty) →
    (h.insideBorrowedValue = Bool.true → EqUpToRegions v_out.ty v_p.ty) →
    (As.filter (!·.isStatic)).map RegionAbs.childOutTys = fd.callExpectedChildTysDag →
    (As.filter (!·.isStatic)).map (fun A => A.edgeOutTys.map Prod.snd) = fd.callExpectedEdgeTysDag →
    (∀ A ∈ As, A.noPureShr = (if A.isStatic then Bool.false else (fd.hasNonStaticMutSignature || !fd.isPureShrCallee))) →
    (v_p.isBot = Bool.false →
      ρ_anon.getVar (.anon u) = some dv_p ∧
      ∃ hv_r, ρ_anon.getVar (.prog dest.rootVar) = some hv_r ∧
        dataValLookup? hv_r (holeToValHole h) = some dv_p) →
    (∀ x, ρ_anon.getVar (.prog x) = ρ₀.getVar (.prog x)) →
    (∀ σ, ρ_anon.getVar (.sym σ) = ρ₀.getVar (.sym σ)) →
    (∀ u', u' ≠ u → ρ_anon.getVar (.anon u') = ρ₀.getVar (.anon u')) →
    (∀ a, ρ_anon.getBack a = ρ₀.getBack a) →
    fd.params.length = arg_llbcs.length →
    arg_hvs.length = fd.params.length →
    List.Forall₂ (fun τ q => TyMatchesLLBCDag τ q.1 q.2) paramTys (arg_llbcs.zip arg_hvs) →
    (allShrs.filter (·.1 != staticRegion)).Perm (inShrs.map (fun x => (x.1, L x.2.1, x.2.2)) ++ symShrs) →
    (∀ x ∈ inShrs, x.1 ∈ fd.regions ∧ Ω_n.containsLoanShr x.2.1 ∧
      ∃ hv_s, S x.2.1 = some (x.2.2.2, hv_s)) →
    (∀ x ∈ symShrs, x.1 ∈ fd.regions) →
    (∀ r ps_dir ps_nest projs_in pipe_in,
      ProjInputsDag Ω_n r argVals paramTys ps_dir ps_nest projs_in pipe_in →
      ∀ p ∈ projs_in, p.isPending = Bool.false →
        ∃ sr, S_sym p.symId = some sr ∧ (p.ty.hasShrBorrows = Bool.false → ShrSpineOK p.ty sr.lv = Bool.true)) →
    (∀ r ∈ fd.regions, ∀ ps_dir ps_nest projs_in pipe_in,
      ProjInputsDag Ω_n r argVals paramTys ps_dir ps_nest projs_in pipe_in →
      ∀ ℓ, ((ps_dir ++ ps_nest).any (Val.containsBorrowShrRes ℓ)) = Bool.true ↔
        ∃ x ∈ inShrs, x.1 = r ∧ x.2.1 = ℓ) →
    (∀ r ps_dir ps_nest projs_in pipe_in,
      ProjInputsDag Ω_n r argVals paramTys ps_dir ps_nest projs_in pipe_in →
      ∀ ℓ, ((∃ p ∈ (ps_dir ++ ps_nest).flatMap activeBorrowMutTys, p.1 = ℓ) ∨
        (∃ p ∈ pipe_in, ∃ τ_p R, p = .pendingProjLoans ℓ τ_p R)) →
        1 ≤ (argVals.map (Val.countBorrowMut ℓ)).sum ∧
        IsZeroOf (Val.countBorrowMut ℓ) Ω_n ∧
        ¬ Ω_n.containsLoanShr ℓ ∧
        (∀ A ∈ Ω_n.abs, ∀ τ R, AbsProj.pendingProjLoans ℓ τ R ∉ A.projs) ∧
        (∀ A ∈ Ω_n.abs, ∀ w ∈ A.vals, w.countBorrowMut ℓ = 0)) →
    (∀ r₁ r₂ dir₁ nest₁ projs₁ pipe₁ dir₂ nest₂ projs₂ pipe₂,
      ProjInputsDag Ω_n r₁ argVals paramTys dir₁ nest₁ projs₁ pipe₁ →
      ProjInputsDag Ω_n r₂ argVals paramTys dir₂ nest₂ projs₂ pipe₂ →
      ∀ ℓ, (∃ p ∈ dir₁.flatMap activeBorrowMutTys, p.1 = ℓ) →
        ¬ ∃ p ∈ nest₂.flatMap activeBorrowMutTys, p.1 = ℓ) →
    (∀ r ∈ fd.regions, ∀ ps_dir ps_nest projs_in pipe_in,
      ProjInputsDag Ω_n r argVals paramTys ps_dir ps_nest projs_in pipe_in →
      List.Forall₂
        (fun kp sl => kp.1 = L sl.1 ∧ kp.2 = sl.2)
        (llbcBorrowsOutListAtNested r fd.params arg_llbcs)
        (ps_dir.flatMap activeBorrowMutTys) ∧
      ((fd.params.zip arg_llbcs).flatMap fun q => llbcDagPendingLoansAt r q.1.2 q.2) =
        pipe_in.filterMap (fun p => match p with | .pendingProjLoans ℓ τ_in _ => some (L ℓ, τ_in) | _ => none) ∧
      (∀ p ∈ pipe_in, ∃ ℓ τ_in, p = .pendingProjLoans ℓ τ_in [r]) ∧
      ((fd.params.zip arg_llbcs).flatMap fun q => llbcDagParamMutSlotsAt r q.1.2 q.2) =
        ((fd.params.zip (argVals.zip arg_llbcs)).flatMap fun q => llbcDagParamMutSlotsConcrete r q.1.2 q.2.1 q.2.2) ++
        ((fd.params.zip (argVals.zip arg_llbcs)).flatMap fun q => llbcDagParamMutSlotsSym r q.1.2 q.2.1 q.2.2) ∧
      TyFlattenTargetMatchDagList r
        (((fd.params.zip (argVals.zip arg_llbcs)).flatMap fun q =>
          llbcDagParamMutSlotsConcrete r q.1.2 q.2.1 q.2.2).map Prod.fst)
        ((ps_nest.flatMap activeBorrowMutTys).map fun p => eraseTyData p.2) ∧
      TyFlattenTargetMatchDagList r
        ((((fd.params.zip arg_llbcs).flatMap fun q => llbcMutProjSlotsAt r q.1.2 q.2) ++
          ((fd.params.zip (argVals.zip arg_llbcs)).flatMap fun q =>
            llbcDagParamMutSlotsSym r q.1.2 q.2.1 q.2.2)).map Prod.fst)
        ((projs_in.filterMap AbsProj.projBorrowsSlotData?).map Prod.snd)) →
    (∀ r ∈ fd.regions, ∀ ps_dir ps_nest projs_in pipe_in,
      ProjInputsDag Ω_n r argVals paramTys ps_dir ps_nest projs_in pipe_in →
      ∀ (ctx_cur : NestedResCtx GF),
        (∀ p ∈ ps_nest.flatMap activeBorrowMutTys,
          isNestedMutSlot p.2 = Bool.true → ∀ v shr, (emp : IProp GF) ⊢ ctx_cur.resBor p.1 v shr) →
        ∀ hvs : List DataVal,
          hvs.length =
            ((fd.params.zip (argVals.zip arg_llbcs)).flatMap fun q =>
              llbcDagParamMutSlotsConcrete r q.1.2 q.2.1 q.2.2).length →
          concreteProjMut (GF := GF) γt r
            ((fd.params.zip (argVals.zip arg_llbcs)).flatMap fun q =>
              llbcDagParamMutSlotsConcrete r q.1.2 q.2.1 q.2.2) hvs ⊢
            absMutBorrowOutputsNested (GF := GF) γt L ctx_cur
              (ps_nest.flatMap activeBorrowMutTys)
              (flattenDataValsToTys
                (((fd.params.zip (argVals.zip arg_llbcs)).flatMap fun q =>
                  llbcDagParamMutSlotsConcrete r q.1.2 q.2.1 q.2.2).map fun q => giveBackDataTy [r] q.1)
                ((ps_nest.flatMap activeBorrowMutTys).map fun p => eraseTyData p.2) hvs)) →
    (∀ r ∈ fd.regions, ∀ ps_dir ps_nest projs_in pipe_in,
      ProjInputsDag Ω_n r argVals paramTys ps_dir ps_nest projs_in pipe_in →
      ∀ hvs : List DataVal,
        hvs.length =
          (((fd.params.zip arg_llbcs).flatMap fun q => llbcMutProjSlotsAt r q.1.2 q.2) ++
           ((fd.params.zip (argVals.zip arg_llbcs)).flatMap fun q =>
            llbcDagParamMutSlotsSym r q.1.2 q.2.1 q.2.2)).length →
        concreteProjMut (GF := GF) γt r
          (((fd.params.zip arg_llbcs).flatMap fun q => llbcMutProjSlotsAt r q.1.2 q.2) ++
           ((fd.params.zip (argVals.zip arg_llbcs)).flatMap fun q =>
            llbcDagParamMutSlotsSym r q.1.2 q.2.1 q.2.2)) hvs ⊢
          absProjMutOutputs (GF := GF) γt S_sym projs_in
            (flattenDataValsToTys
              ((((fd.params.zip arg_llbcs).flatMap fun q => llbcMutProjSlotsAt r q.1.2 q.2) ++
                ((fd.params.zip (argVals.zip arg_llbcs)).flatMap fun q =>
                  llbcDagParamMutSlotsSym r q.1.2 q.2.1 q.2.2)).map fun q => giveBackDataTy [r] q.1)
              ((projs_in.filterMap AbsProj.projBorrowsSlotData?).map Prod.snd) hvs)) →
    (∀ r ps_dir ps_nest projs_in pipe_in,
      ProjInputsDag Ω_n r argVals paramTys ps_dir ps_nest projs_in pipe_in →
      rawShrTokBag (GF := GF) γt (shrTokAt r symShrs) ∗
        concreteProjShr γt r ((fd.params.zip arg_llbcs).flatMap fun q =>
          adtShrSlotsAt r q.1.2 q.2 ++ llbcDagAdtShrSlotsAt r q.1.2 q.2) ⊢
        absProjShrOutputs γt S_sym projs_in) →
    OwnIntermNested (GF := GF) γt E L S S_sym uMap bMap ctx fracsEnv' loanFracsEnv fracsAbsReq fracsAbsOut
      f_pool'' (shrFoldNested inShrs) qTargets ls_pool (argVals.flatMap valAllSymBs) L_ext S_ext Ω_n ρ_anon -∗
    funSpecPostNested (hlc := hlc) (GF := GF) γt E idx (.val vs_ret) -∗
    LLBC.Iris.LWP γt
      ((LLBC.Iris.toRuntimePlace env (ofSymbolicPlace dest)).store (.val (.val vs_ret))) st E
      (fun w => branchPostSingleNested CtxWF γt E bMap qTargets L_ext S_ext S_sym_ext
        (Ω'.set (.unnamed u) v_p) k Φ_panic Ψ w)

/-- Bridge `DagCallPostHook` directly to `StmtSoundNestedDriver.CallDagSoundProp`:
    executes `evalArgs_lwp_nested_sound` → `wpWith_applyCallSymbolicDagITree` → `call_dag_pre_extract`
    → `ProgFnSpecsNested`, handles panic, and dispatches `.val vs_ret` into `Hdag_post`. -/
theorem stmt_callSymbolicDag_of_postHook
    {CtxWF : NestedResCtx GF → Prop}
    (hprog_wf : ∀ (fn : FunName) (fd : FunDecl), prog.findFun? fn = some fd →
      (∀ p ∈ fd.params, ∀ ρ ∈ p.2.nonStaticRegions, ρ ∈ fd.regions) ∧
      (fd.nestedInnerRegionsDag ≠ [] → ∀ τ ∈ fd.params.map Prod.snd, τ.noRefInRef = Bool.true))
    (Hdag_post : DagCallPostHook GF Eff CtxWF prog) :
    CallDagSoundProp GF Eff CtxWF prog := by
  intro R γt st E fnEnv env bMap qTargets L_ext S_ext S_sym_ext Ω₀ Ω_n Ω_abs Ω'
    dest fnName args fd argVals As v_out v_p h u k
    hsub hnd_prog henv hfn hargs hinst habs hres hlook hoverwrite hupd hfresh
    hsize_p hsize_v henvTys hret_regs heq_out heq_p heq_bor hchild_call hedge_call hnoPureShr
  have hndR : fd.regions.Nodup := hnd_prog fnName fd hfn
  have hpure : ∀ A ∈ As, A.isStatic = Bool.false → ITree.Iris.pureShrM GF Eff = Bool.true → A.noPureShr = Bool.false →
      (!fd.emitBack && !fd.hasNonStaticMutSignature) = Bool.true := fun A hA hns _ hnp => by
    have h1 := hnoPureShr A hA
    simp only [hns, Bool.false_eq_true, ↓reduceIte, hnp] at h1
    have ⟨hmut, h2⟩ := Bool.or_eq_false_iff.mp h1.symm
    rw [Bool.not_eq_false'] at h2
    rw [FunDecl.isPureShrCallee_eq, Bool.and_eq_true] at h2
    simp [h2.2, hmut]
  dsimp only [StmtGoalNested]
  iintro #HfnSpecs %ρ₀ %ctx %Φ_panic %Ψ ⟨%hwf₀, %hctx₀⟩ Hst Hwp
  icases (OwnStateNestedBaseFrameAt.extract_semWF (GF := GF) (Eff := Eff) hwf₀) $$ Hst with
    ⟨%hsemWF₀, Hst⟩
  dsimp only [OwnStateNestedBaseFrameAt]
  icases Hst with ⟨%L, %S, %S_sym, %uMap, %fracsEnv, %loanFracsEnv, %fracsAbsReq, %fracsAbsOut,
    %f_pool, %ls_pool, %hpin₀, Hst⟩
  icases OwnStateNested.keep_pure_dom $$ Hst with ⟨Hst, %hL_ext_dom, _⟩
  ihave Hinterm := OwnStateNested.to_interm $$ Hst
  obtain ⟨ρ_args, heval_env⟩ := EvalArgs.exists_envI (S₀ := { Ω := Ω₀, ρ := ρ₀ }) hargs hsemWF₀
  have hev_props := evalArgsEnvI_props_nl heval_env
  have hstep_n : EnvStepRel Ω₀ Ω_n := hev_props.1
  have habs_n : Ω_n.abs = Ω₀.abs := hev_props.2.1
  have hu_fresh_n : Ω_n (.unnamed u) = none := env_unnamed_none_of_call_upd_dag habs hres hlook hupd hfresh
  icases (callSymbolic_peek_dest_nl henv hstep_n habs hres hlook hoverwrite) $$ Hinterm with
    ⟨Hinterm, %hpeek_raw⟩
  have hpeek : ∃ dv_p : DataVal,
      v_p.isBot = Bool.false →
        translatePlaceITree Ω₀ dest ρ₀ = LeanDev.ITree.ITree.ret dv_p ∧
        ∃ hv_r, ρ₀.getVar (.prog dest.rootVar) = some hv_r ∧
          dataValLookup? hv_r (holeToValHole h) = some dv_p := by
    by_cases hnb : v_p.isBot = Bool.false
    · obtain ⟨dv_p, htr, hv_r, hget, hlu⟩ := hpeek_raw hnb
      exact ⟨dv_p, fun _ => ⟨htr, hv_r, hget, hlu⟩⟩
    · exact ⟨.unit, fun hcon => False.elim (hnb hcon)⟩
  obtain ⟨dv_p, hpeek_dest⟩ := hpeek
  let ρ_anon : SemEnv Eff := if v_p.isBot then ρ₀ else ρ₀.setVar (.anon u) dv_p
  dsimp only [ofSymbolicStmt, LLBC.Iris.toRuntimeStmt, PL.compileStmt, PL.Iris.toRuntimeStmt]
  rw [List.map_map, List.map_map]
  rw [show PL.Iris.toRuntimePlace env (PL.compilePlace (ofSymbolicPlace dest)) =
      LLBC.Iris.toRuntimePlace env (ofSymbolicPlace dest) from rfl,
    show (PL.Iris.toRuntimeOperand env ∘ PL.compileOperand) =
      LLBC.Iris.toRuntimeOperand env from rfl]
  iapply LLBC.Iris.lwp_fupd
  iapply (lwp_call_cps_or_panic_nl (γt := γt) (s := st) (E := E)
    (dest := LLBC.Iris.toRuntimePlace env (ofSymbolicPlace dest)) (fnName := fnName)
    (args := args.map (LLBC.Iris.toRuntimeOperand env ∘ ofSymbolicOperand))
    (Φ := fun w => iprop(|={E}=> BranchPostNested CtxWF γt E bMap qTargets L_ext S_ext S_sym_ext
      [(Outcome.unit, Ω'.set (.unnamed u) v_p)] [k] Φ_panic Ψ w)))
  rw [← List.nil_append (args.map (LLBC.Iris.toRuntimeOperand env ∘ ofSymbolicOperand)),
    ← show PL.Iris.EctxItem.valExprs [] = [] from rfl]
  iapply lwp_call_eval_args
  iapply (evalArgs_lwp_nested_sound (hlc := hlc) (GF := GF) (Eff := Eff)
    (γt := γt) (s := st) (E := E) (env := env) (bMap := bMap) (fnName := fnName)
    (Ω_tr := Ω₀) (ρ_tr := ρ₀) (S_cur := { Ω := Ω₀, ρ := ρ₀ })
    (S_fin := { Ω := Ω_n, ρ := ρ_args })
    henv hwf₀.wf.allUniqueAbs hwf₀.uniqueLoanShr heval_env hwf₀.wf.allUniqueAbs
    hwf₀.uniqueLoanShr hwf₀.loanShrClean hwf₀.sharedLoansBorrowsHaveLoan hsemWF₀
    (EnvStepRel.refl Ω₀) (fun _ => rfl) (fun _ => rfl) (fun _ _ => rfl)) $$ Hinterm
  iintro %arg_llbcs %arg_hvs %arg_pls %u_anons %arg_fs %f_pool' %fracsEnv'
    ⟨%hl1, %hl2, %hl3, %hl4, %hl5, %hf_pool', %hfa_op⟩ Hlist Hinterm_n
  have hargs_itree : EvalArgsListITree Ω₀ args ρ₀ = LeanDev.ITree.ITree.ret arg_hvs :=
    EvalArgsListITree_eq_ret_of_forall2 Ω₀ ρ₀ hfa_op
  cases hfn_sem : fnEnv fnName with
  | none =>
    irevert Hwp
    dsimp only [LeanDev.ITree.Iris.wpMWith]
    rw [wpWith_applyCallSymbolicDagITree_none_pre _ E Φ_panic fnEnv Ω₀ dest fnName args fd As v_out v_p u k
      ρ₀ dv_p (fun hnb => (hpeek_dest hnb).1) hargs_itree hfn_sem Ψ]
    iintro Hwp
    imod Hwp
    iexfalso
    iexact Hwp
  | some f_sem =>
    irevert Hwp
    dsimp only [LeanDev.ITree.Iris.wpMWith]
    rw [wpWith_applyCallSymbolicDagITree_pre _ E Φ_panic fnEnv Ω₀ dest fnName args fd As v_out v_p u k
      ρ₀ dv_p (fun hnb => (hpeek_dest hnb).1) hargs_itree hfn_sem Ψ]
    iintro Hwp
    imod Hwp
    obtain ⟨hall_n, huniq_n, _, _⟩ :=
      hargs.preserves_loanShr hwf₀.wf.allUniqueAbs hwf₀.uniqueLoanShr hwf₀.loanShrClean
    have hρ_anon_prog : ∀ x, ρ_anon.getVar (.prog x) = ρ₀.getVar (.prog x) := fun x => by
      dsimp only [ρ_anon]; split <;> simp [SemEnv.getVar, SemEnv.setVar]
    have hρ_anon_sym : ∀ σ, ρ_anon.getVar (.sym σ) = ρ₀.getVar (.sym σ) := fun σ => by
      dsimp only [ρ_anon]; split <;> simp [SemEnv.getVar, SemEnv.setVar]
    have hρ_anon_anon : ∀ u', u' ≠ u → ρ_anon.getVar (.anon u') = ρ₀.getVar (.anon u') := fun u' hne => by
      dsimp only [ρ_anon]; split
      · rfl
      · simp [SemEnv.getVar, SemEnv.setVar, hne]
    have hρ_anon_back : ∀ a, ρ_anon.getBack a = ρ₀.getBack a := fun a => by
      dsimp only [ρ_anon]; split <;> simp [SemEnv.getBack, SemEnv.setVar]
    have hρ_anon_peek : v_p.isBot = Bool.false →
        ρ_anon.getVar (.anon u) = some dv_p ∧
        ∃ hv_r, ρ_anon.getVar (.prog dest.rootVar) = some hv_r ∧
          dataValLookup? hv_r (holeToValHole h) = some dv_p := by
      intro hnb
      obtain ⟨_, hv_r, hget, hlu⟩ := hpeek_dest hnb
      refine ⟨?_, hv_r, by rw [hρ_anon_prog, hget], hlu⟩
      dsimp only [ρ_anon]; rw [hnb]; simp [SemEnv.getVar, SemEnv.setVar]
    ihave Hinterm_anon := (OwnIntermNested.congr_env
      (ρ' := ρ_anon)
      (fun σ hnf => by
        rw [hρ_anon_sym]
        exact Classical.byContradiction fun hne => by
          obtain ⟨σ', heq, hfr⟩ := hev_props.2.2.2.1 (.sym σ) (Ne.symm hne)
          cases heq
          exact hnf hfr)
      (fun id v hget _ => by
        cases id with
        | var x =>
          dsimp only [identKey]; rw [hρ_anon_prog]
          exact (hev_props.2.2.2.2 (.prog x) (fun _ hc => by cases hc)).symm
        | unnamed u' =>
          have hne_u : u' ≠ u := fun heq => by
            subst heq; rw [hu_fresh_n] at hget; cases hget
          dsimp only [identKey]; rw [hρ_anon_anon u' hne_u]
          exact (hev_props.2.2.2.2 (.anon u') (fun _ hc => by cases hc)).symm)
      (fun A _ => by
        rw [hρ_anon_back]
        exact (hev_props.2.2.1 A.absId).symm)) $$ Hinterm_n
    let Ψ_itree : DataVal × List (BackClosure Eff) → IProp GF := fun (hv_ret, backs) =>
      let runCont (ρ_backs : SemEnv Eff) : ITree.ITree (ITree.BaseE ⊕ₑ Eff) R :=
        bindValSymsValITree (v_out.expandShrLoans As) hv_ret
          (fun ρ_sym => ITree.ITree.bind
            (translatePlaceUpdateITree Ω₀ dest (fun _ => .ret hv_ret) ρ_sym)
            fun dv_upd => k (ρ_sym.setVar (.prog dest.rootVar) dv_upd))
          ρ_backs
      LeanDev.ITree.Iris.wpMWith E Φ_panic
        (if fd.hasNonStaticMutSignature then
          match bindCallBacksDagFor fd As backs ρ_anon with
          | some ρ_backs => runCont ρ_backs
          | none => ITree.ITree.panic
        else runCont (bindDefaultCallBacks As ρ_anon))
        Ψ
    ihave Hpre_upd :=
      call_dag_pre_extract (γt := γt) (E := E) (prog := prog) (fnEnv := fnEnv)
        (L := L) (S := S) (S_sym := S_sym) (uMap := uMap) (bMap := bMap) (ctx := ctx)
        (fracsEnv' := fracsEnv') (loanFracsEnv := loanFracsEnv)
        (fracsAbsReq := fracsAbsReq) (fracsAbsOut := fracsAbsOut)
        (f_pool' := f_pool') (qTargets := qTargets) (ls_pool := ls_pool)
        (inSymBs := [] ++ argVals.flatMap valAllSymBs)
        (L_ext := L_ext) (S_ext := S_ext) (Ω₀ := Ω₀) (Ω_n := Ω_n)
        (ρ_anon := ρ_anon) (Φ_panic := Φ_panic) (Ψ_itree := Ψ_itree)
        (hfn := hfn) hwf₀.wf hwf₀.pendingProjWF hargs hall_n huniq_n hinst hfn_sem
        hl5 hl1 hl2 hl3 hl4 $$ [Hlist Hinterm_anon Hwp]
    · dsimp only [LeanDev.ITree.Iris.wpMWith]
      iframe Hlist Hinterm_anon Hwp
    imod Hpre_upd with
      ⟨%envInShrs, %poolInShrs, %symShrs, %allShrs, %f_pool'', %hlen_pls,
        ⟨%hlen_llbcs, %hlen_hvs, %htm_args, %hperm, %hin_ok, %hsym_ok, %hin_projs_spine, %h_inShr_dom,
          %h_inBor_wf, %h_dir_nest_disj, %h_reg_all, %h_concMut, %h_projMut, %h_projShr⟩,
        Hpre, Hinterm_fin⟩
    irevert Hinterm_fin; rw [List.nil_append]; iintro Hinterm_fin
    let idx : FunSpecIdxNested (hlc := hlc) (GF := GF) (Eff := Eff) prog :=
      { fnName := fnName
        fd := fd
        hfd := hfn
        arg_pls := arg_pls
        arg_llbcs := arg_llbcs
        arg_hvs := arg_hvs
        shrArgs := allShrs
        hlen_pls := hlen_pls
        Φ_panic := Φ_panic
        Ψ_itree := Ψ_itree }
    rw [show ([] ++ arg_pls) = idx.arg_pls from rfl]
    irevert HfnSpecs
    dsimp only [ProgFnSpecsNested, LLBC.Iris.LAllFnSpecs]
    iintro #HfnSpecs
    ihave Hcall := HfnSpecs $$ %idx Hpre
    irevert Hcall; dsimp only [funSpecFnNested, funSpecArgsNested]; iintro Hcall
    iapply LLBC.Iris.lwp_wand $$ Hcall
    · iintro %w_call Hpost
      cases w_call with
      | eff e =>
        cases e with
        | panic =>
          irevert Hpost; dsimp only [funSpecPostNested, idx]; iintro Hpost
          iright
          isplitl []; · ipureintro; rfl
          · imod Hpost; imodintro; dsimp only [BranchPostNested]
            ileft; isplitl []; · ipureintro; rfl
            · iexact Hpost
        | _ =>
          irevert Hpost; dsimp only [funSpecPostNested, idx]; iintro Hpost
          iexfalso; iexact Hpost
      | val vs_ret =>
        ileft
        iexists vs_ret
        isplitl []; · ipureintro; rfl
        iapply LLBC.Iris.lwp_fupd_intro
        iapply (LLBC.Iris.lwp_mono
          (branchPostSingleNested_to_BranchPostNested_dag (CtxWF := CtxWF) (γt := γt) (E := E)
            (bMap := bMap) (qTargets := qTargets) (L_ext := L_ext) (S_ext := S_ext)
            (S_sym_ext := S_sym_ext) (Ω' := Ω'.set (.unnamed u) v_p) (k := k)
            (Φ_panic := Φ_panic) (Ψ := Ψ)))
        iapply (@Hdag_post R γt st E env bMap qTargets L_ext S_ext S_sym_ext
          L S S_sym uMap ctx fracsEnv' loanFracsEnv fracsAbsReq fracsAbsOut
          f_pool'' ls_pool Ω₀ Ω_n Ω_abs Ω' ρ₀ ρ_anon dest fnName args fd argVals As v_out v_p
          h u k arg_pls arg_llbcs arg_hvs vs_ret dv_p envInShrs poolInShrs symShrs allShrs
          Φ_panic Ψ hfn hlen_pls hsub hnd_prog hctx₀ hwf₀ henv hstep_n hL_ext_dom hpin₀
          habs_n hndR
          (fun τ hτ => let ⟨p, hp, hpeq⟩ := List.mem_map.mp hτ; hpeq ▸ (hprog_wf fnName fd hfn).1 p hp)
          hret_regs (hprog_wf fnName fd hfn).2
          hpure hargs hinst habs hres hlook hoverwrite hupd hfresh
          hsize_p hsize_v henvTys heq_out heq_p heq_bor hchild_call hedge_call hnoPureShr
          hρ_anon_peek hρ_anon_prog hρ_anon_sym hρ_anon_anon hρ_anon_back
          hlen_llbcs hlen_hvs htm_args hperm hin_ok hsym_ok hin_projs_spine h_inShr_dom h_inBor_wf
          h_dir_nest_disj h_reg_all h_concMut h_projMut h_projShr) $$ Hinterm_fin Hpost

end DagPreCallExtract

end LeanDev.LLBCSharp.IrisWP
