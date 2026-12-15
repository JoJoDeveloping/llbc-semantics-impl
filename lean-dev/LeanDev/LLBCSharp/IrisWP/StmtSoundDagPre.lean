import LeanDev.LLBCSharp.IrisWP.StmtSoundDag
import LeanDev.LLBCSharp.IrisWP.StmtSoundDagWF
import LeanDev.LLBCSharp.IrisWP.StmtSoundDagPost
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
    ▷ LeanDev.ITree.Iris.wpMWithFail E i.Φ_fail (f_sem i.arg_hvs) i.Ψ_itree ⊢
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

omit Eff [LeanDev.ITree.Iris.HasMagicSpecs GF Eff] in
theorem ownVal_list_add_isLLBC_dag {γt : LLBC.ThreadId} :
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
theorem env_unnamed_none_of_call_upd_dag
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
    {Ω' : State} {R : Type} {k : ContITree Eff R}
    {Φ_fail : LeanDev.ITree.Iris.FailPost GF} {Ψ : R → IProp GF} :
    ∀ w,
      branchPostSingleNested CtxWF γt E bMap qTargets L_ext S_ext S_sym_ext Ω' k Φ_fail Ψ w ⊢
      BranchPostNested CtxWF γt E bMap qTargets L_ext S_ext S_sym_ext [(.unit, Ω')] [k] Φ_fail Ψ w :=
  branchPostSingleNested_to_BranchPostNested_front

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
    {Φ_fail : LeanDev.ITree.Iris.FailPost GF} {Ψ_itree : FnOutcome Eff → IProp GF}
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
    ▷ LeanDev.ITree.Iris.wpMWithFail E Φ_fail (f_sem arg_hvs) Ψ_itree ⊢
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
            Φ_fail := Φ_fail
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
        hlen_pls := hlen_pls, Φ_fail := Φ_fail, Ψ_itree := Ψ_itree }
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
    {Φ_fail : LeanDev.ITree.Iris.FailPost GF} {Ψ : R → IProp GF}
    {Ψ_unw : List (BackClosure Eff) → IProp GF}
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
        Φ_fail := Φ_fail
        Ψ_itree := fun
          | .inl (hv_ret, backs) =>
            LeanDev.ITree.Iris.wpMWithFail E Φ_fail
              (runCallDagOkBranch Ω₀ dest fd As v_out hv_ret backs k ρ_anon) Ψ
          | .inr pbs => Ψ_unw pbs }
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
        (Ω'.set (.unnamed u) v_p) k Φ_fail Ψ w)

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
    dest fnName args onUnwind fd argVals As v_out v_p h u k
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
  iintro #HfnSpecs %ρ₀ %ctx %Φ_fail %Ψ ⟨%hwf₀, %hctx₀⟩ Hst Hwp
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
  dsimp only [ofSymbolicStmt]
  iapply (lwp_call_cps_onUnwind_or_abort_nl (γt := γt) (s := st) (E := E)
    (env := env) (dest := ofSymbolicPlace dest) (fnName := fnName)
    (args := args.map ofSymbolicOperand) (onUnwind := ofSymbolicStmt onUnwind)
    (Φ := BranchPostNested CtxWF γt E bMap qTargets L_ext S_ext S_sym_ext
      [(Outcome.unit, Ω'.set (.unnamed u) v_p)] [k] Φ_fail Ψ))
  rw [List.map_map,
    ← List.nil_append (args.map (LLBC.Iris.toRuntimeOperand env ∘ ofSymbolicOperand)),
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
    dsimp only [LeanDev.ITree.Iris.wpMWithFail]
    rw [wpWithFail_applyCallSymbolicDagITree_none _ E Φ_fail fnEnv Ω₀ dest fnName args fd As v_out v_p u k
      ρ₀ dv_p (fun hnb => (hpeek_dest hnb).1) hargs_itree hfn_sem Ψ]
    iintro Hwp
    imod Hwp
    iexfalso
    iexact Hwp
  | some f_sem =>
    irevert Hwp
    dsimp only [LeanDev.ITree.Iris.wpMWithFail]
    rw [wpWithFail_applyCallSymbolicDagITree _ E Φ_fail fnEnv Ω₀ dest fnName args fd As v_out v_p u k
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
    let Ψ_itree : FnOutcome Eff → IProp GF := fun
      | .inl (hv_ret, backs) =>
        LeanDev.ITree.Iris.wpMWithFail E Φ_fail
          (runCallDagOkBranch Ω₀ dest fd As v_out hv_ret backs k ρ_anon) Ψ
      | .inr _ => iprop(|={E}=> False)
    ihave Hpre_upd :=
      call_dag_pre_extract (γt := γt) (E := E) (prog := prog) (fnEnv := fnEnv)
        (L := L) (S := S) (S_sym := S_sym) (uMap := uMap) (bMap := bMap) (ctx := ctx)
        (fracsEnv' := fracsEnv') (loanFracsEnv := loanFracsEnv)
        (fracsAbsReq := fracsAbsReq) (fracsAbsOut := fracsAbsOut)
        (f_pool' := f_pool') (qTargets := qTargets) (ls_pool := ls_pool)
        (inSymBs := [] ++ argVals.flatMap valAllSymBs)
        (L_ext := L_ext) (S_ext := S_ext) (Ω₀ := Ω₀) (Ω_n := Ω_n)
        (ρ_anon := ρ_anon) (Φ_fail := Φ_fail) (Ψ_itree := Ψ_itree)
        (hfn := hfn) hwf₀.wf hwf₀.pendingProjWF hargs hall_n huniq_n hinst hfn_sem
        hl5 hl1 hl2 hl3 hl4 $$ [Hlist Hinterm_anon Hwp]
    · dsimp only [LeanDev.ITree.Iris.wpMWithFail]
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
        Φ_fail := Φ_fail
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
          icases funSpecPostNested_panic_psi idx $$ Hpost with ⟨%_pbs, HΨ⟩
          imod HΨ
          irevert HΨ; dsimp only [idx, Ψ_itree]; iintro HΨ
          imod HΨ
          iexfalso; iexact HΨ
        | abort =>
          irevert Hpost; dsimp only [funSpecPostNested, idx]; iintro Hpost
          imod Hpost; imodintro
          iright; iright
          isplitl []; · ipureintro; rfl
          · unfold BranchPostNested
            ileft; isplitl []; · ipureintro; rfl
            · iexact Hpost
        | _ =>
          irevert Hpost; dsimp only [funSpecPostNested, idx]; iintro Hpost
          iexfalso; iexact Hpost
      | val vs_ret =>
        imodintro
        ileft
        iexists vs_ret
        isplitl []; · ipureintro; rfl
        iapply (LLBC.Iris.lwp_mono
          (branchPostSingleNested_to_BranchPostNested_cons (CtxWF := CtxWF) (γt := γt) (E := E)
            (bMap := bMap) (qTargets := qTargets) (L_ext := L_ext) (S_ext := S_ext)
            (S_sym_ext := S_sym_ext) (Ω' := Ω'.set (.unnamed u) v_p) (k := k)
            (S_tail := []) (K_tail := []) (Φ_fail := Φ_fail) (Ψ := Ψ)))
        iapply (@Hdag_post R γt st E env bMap qTargets L_ext S_ext S_sym_ext
          L S S_sym uMap ctx fracsEnv' loanFracsEnv fracsAbsReq fracsAbsOut
          f_pool'' ls_pool Ω₀ Ω_n Ω_abs Ω' ρ₀ ρ_anon dest fnName args fd argVals As v_out v_p
          h u k arg_pls arg_llbcs arg_hvs vs_ret dv_p envInShrs poolInShrs symShrs allShrs
          Φ_fail Ψ (fun _ => iprop(|={E}=> False)) hfn hlen_pls hsub hnd_prog hctx₀ hwf₀ henv hstep_n hL_ext_dom hpin₀
          habs_n hndR
          (fun τ hτ => let ⟨p, hp, hpeq⟩ := List.mem_map.mp hτ; hpeq ▸ (hprog_wf fnName fd hfn).1 p hp)
          hret_regs (hprog_wf fnName fd hfn).2
          hpure hargs hinst habs hres hlook hoverwrite hupd hfresh
          hsize_p hsize_v henvTys heq_out heq_p heq_bor hchild_call hedge_call hnoPureShr
          hρ_anon_peek hρ_anon_prog hρ_anon_sym hρ_anon_anon hρ_anon_back
          hlen_llbcs hlen_hvs htm_args hperm hin_ok hsym_ok hin_projs_spine h_inShr_dom h_inBor_wf
          h_dir_nest_disj h_reg_all h_concMut h_projMut h_projShr) $$ Hinterm_fin Hpost

end DagPreCallExtract

/-! ## Section 3: `InstSigDagPanic` Unpacking, Edge Slot Specs, & `bindCallPanicBacksDagAux` -/

section DagPanicUnpackAndBind

open LeanDev.ITree LeanDev.ITree.Iris

theorem instSigDagPanic_unpack {Ω : State} {regions : List RegionVar} {paramTys : List Ty}
    {argVals : List Val} {retTy : Ty} {outlives : List (RegionVar × RegionVar)}
    {As : List RegionAbs}
    (hinst : InstSigDagPanic Ω regions paramTys argVals retTy outlives As) :
    ∃ (A_in : RegionVar → List Val × List AbsProj)
      (A_in_dir A_in_nest : RegionVar → List Val)
      (P_in : RegionVar → List AbsProj)
      (absIds pipeIds : List AbsId)
      (pipeChildTys : RegionVar → List DataTy)
      (outlEdgeTys : RegionVar → RegionVar → List DataTy)
      (noPureShr : Bool),
      ¬ (nestedInnerRegionsDagOf regions paramTys retTy = [] ∧ outlives = []) ∧
      hasSelfNestedMutTys paramTys retTy = Bool.false ∧
      regions.Nodup ∧
      absIds.length = regions.length ∧
      pipeIds.length = (nestedInnerRegionsDagOf regions paramTys retTy).length ∧
      (absIds ++ pipeIds).Nodup ∧
      (∀ id ∈ absIds ++ pipeIds, Ω.FreshAbsId id) ∧
      WellTypedArgsDag Ω regions argVals paramTys ∧
      (∀ ρ ∈ regions, ProjInputsDag Ω ρ argVals paramTys (A_in_dir ρ) (A_in_nest ρ) (A_in ρ).2 (P_in ρ)) ∧
      (∀ ρ ∈ regions, (A_in ρ).1 = A_in_dir ρ ++ A_in_nest ρ) ∧
      (∀ v ∈ argVals, ∀ ℓ, v.containsBorrowShrRes ℓ → ∃ h v_shr, Ω.lookup h = some (.loanShr ℓ v_shr)) ∧
      InstSig.projPartitionOk Ω (regions.flatMap (fun ρ => (A_in ρ).2)) = Bool.true ∧
      wellShapedDagSig regions paramTys retTy outlives = Bool.true ∧
      nestedArgMutOrderOkDag regions argVals paramTys = Bool.true ∧
      regions.contains staticRegion = Bool.false ∧
      paramTys.all Ty.staticShapeOk = Bool.true ∧
      retTy.staticShapeOk = Bool.true ∧
      As = buildDagAbsList regions (nestedInnerRegionsDagOf regions paramTys retTy) absIds pipeIds
        (outerRegionsOfInnerDagTys paramTys retTy) outlives
        (fun _ => []) P_in (fun ρ => (A_in ρ).1) (fun ρ => (A_in ρ).2)
        pipeChildTys (fun _ _ => []) outlEdgeTys noPureShr := by
  cases hinst with
  | @mk A_in A_in_dir A_in_nest P_in absIds pipeIds hdag hself hndReg hlenA hlenP hnd_ids
      hfresh_ids htyped hin_dag hA_in_vals hshrValid hpart_ok hwsDag hord
      pipeChildTys outlEdgeTys noPureShr hnoStaticReg hparamShape hretShape =>
    exact ⟨A_in, A_in_dir, A_in_nest, P_in, absIds, pipeIds, pipeChildTys, outlEdgeTys, noPureShr,
      hdag, hself, hndReg, hlenA, hlenP, hnd_ids, hfresh_ids, htyped, hin_dag, hA_in_vals,
      hshrValid, hpart_ok, hwsDag, hord, hnoStaticReg, hparamShape, hretShape, rfl⟩

theorem InstSigDagPanic.abs_nodup {Ω : State} {regions : List RegionVar} {paramTys : List Ty}
    {argVals : List Val} {retTy : Ty} {outlives : List (RegionVar × RegionVar)}
    {As : List RegionAbs}
    (hinst : InstSigDagPanic Ω regions paramTys argVals retTy outlives As) :
    (As.map RegionAbs.absId).Nodup := by
  obtain ⟨A_in, _, _, P_in, absIds, pipeIds, pipeChildTys, outlEdgeTys, noPureShr,
    _, _, hndR, hlenA, hlenP, hnd_ids, _, _, _, _, _, _, _, _, _, _, _, rfl⟩ :=
    instSigDagPanic_unpack hinst
  exact (buildDagAbsList_nodup_absId regions (nestedInnerRegionsDagOf regions paramTys retTy)
    absIds pipeIds (outerRegionsOfInnerDagTys paramTys retTy) outlives
    (fun _ => []) P_in (fun ρ => (A_in ρ).1) (fun ρ => (A_in ρ).2)
    pipeChildTys (fun _ _ => []) outlEdgeTys noPureShr
    hndR (fun _ h => (List.mem_filter.mp h).1) (hndR.filter _) hlenA hlenP hnd_ids).1

theorem InstSigDagPanic.freshAbs {Ω : State} {regions : List RegionVar} {paramTys : List Ty}
    {argVals : List Val} {retTy : Ty} {outlives : List (RegionVar × RegionVar)}
    {As : List RegionAbs}
    (hinst : InstSigDagPanic Ω regions paramTys argVals retTy outlives As) :
    ∀ A ∈ As, Ω.FreshAbsId A.absId := by
  obtain ⟨A_in, _, _, P_in, absIds, pipeIds, pipeChildTys, outlEdgeTys, noPureShr,
    _, _, hndR, hlenA, hlenP, hnd_ids, hfresh, _, _, _, _, _, _, _, _, _, _, rfl⟩ :=
    instSigDagPanic_unpack hinst
  intro A hA
  exact hfresh A.absId ((buildDagAbsList_nodup_absId regions
    (nestedInnerRegionsDagOf regions paramTys retTy) absIds pipeIds
    (outerRegionsOfInnerDagTys paramTys retTy) outlives
    (fun _ => []) P_in (fun ρ => (A_in ρ).1) (fun ρ => (A_in ρ).2)
    pipeChildTys (fun _ _ => []) outlEdgeTys noPureShr
    hndR (fun _ h => (List.mem_filter.mp h).1) (hndR.filter _) hlenA hlenP hnd_ids).2 A hA)

theorem getBack_bindCallPanicBacksDagAux_not_mem {E : Effect} {fd : FunDecl} :
    ∀ {rs : List RegionVar} {As : List RegionAbs} {bs : List (BackClosure E)}
      {ρ ρ' : SemEnv E} {aid : AbsId},
      bindCallPanicBacksDagAux fd rs As bs ρ = some ρ' →
      aid ∉ As.map RegionAbs.absId →
      ρ'.getBack aid = ρ.getBack aid
  | [], [], [], _, _, _, h, _ => by cases h; rfl
  | r :: rs, As, bs, ρ, ρ', aid, h, hnin => by
    dsimp only [bindCallPanicBacksDagAux] at h
    split at h
    · cases As with
      | nil => cases h
      | cons A_pipe As1 =>
        cases As1 with
        | nil => cases h
        | cons A_main As' =>
          cases bs with
          | nil => cases h
          | cons b_pipe bs1 =>
            cases bs1 with
            | nil => cases h
            | cons b_main bs' =>
              simp only [List.map_cons, List.mem_cons, not_or] at hnin
              rw [getBack_bindCallPanicBacksDagAux_not_mem h hnin.2.2]
              simp [SemEnv.getBack, SemEnv.setBack, hnin.1, hnin.2.1]
    · cases As with
      | nil => cases h
      | cons A As' =>
        cases bs with
        | nil => cases h
        | cons b bs' =>
          simp only [List.map_cons, List.mem_cons, not_or] at hnin
          rw [getBack_bindCallPanicBacksDagAux_not_mem h hnin.2]
          simp [SemEnv.getBack, SemEnv.setBack, hnin.1]
  | [], _ :: _, _, _, _, _, h, _ | [], [], _ :: _, _, _, _, h, _ => by cases h

theorem getBack_bindCallPanicBacksDagFor_of_not_mem {E : Effect} {fd : FunDecl}
    {As : List RegionAbs} {bs : List (BackClosure E)} {ρ ρ' : SemEnv E} {aid : AbsId}
    (h : bindCallPanicBacksDagFor fd As bs ρ = some ρ')
    (hnin : aid ∉ As.map RegionAbs.absId) :
    ρ'.getBack aid = ρ.getBack aid :=
  getBack_bindCallPanicBacksDagAux_not_mem h hnin

theorem bindCallPanicBacksDagAux_exists_of_buildDagAbsList {E : Effect}
    {fd : FunDecl} {absIds pipeIds : List AbsId}
    {outerOf : RegionVar → List RegionVar} {outlives : List (RegionVar × RegionVar)}
    {pipeVals : RegionVar → List Val} {pipeProjs : RegionVar → List AbsProj}
    {mainVals : RegionVar → List Val} {mainProjs : RegionVar → List AbsProj}
    {pipeChildTys : RegionVar → List DataTy}
    {outerEdgeTys outlEdgeTys : RegionVar → RegionVar → List DataTy}
    {noPureShr : Bool}
    (As : List RegionAbs)
    (hAs_eq : As = buildDagAbsList fd.regions fd.nestedInnerRegionsDag absIds pipeIds outerOf outlives
      pipeVals pipeProjs mainVals mainProjs pipeChildTys outerEdgeTys outlEdgeTys noPureShr)
    (backs : List (BackClosure E)) (ρ_in : SemEnv E)
    (hlen_b : backs.length = fd.regions.length +
      (fd.regions.filter (fun r => fd.nestedInnerRegionsDag.contains r)).length) :
    ∃ ρ_out, bindCallPanicBacksDagAux fd fd.regions As backs ρ_in = some ρ_out := by
  let mainPairs := absIds.zip fd.regions
  let pipePairs := pipeIds.zip fd.nestedInnerRegionsDag
  let mkList : List RegionVar → List RegionAbs := fun rs =>
    rs.flatMap fun ρ =>
      let id_main := (lookupDagAbsId? mainPairs ρ).getD 0
      let nestEdgesOut := (fd.nestedInnerRegionsDag.filter (fun r_in => (outerOf r_in).contains ρ)).filterMap fun r_in =>
        (lookupDagAbsId? pipePairs r_in).map fun id_pipe => (id_pipe, outerEdgeTys ρ r_in)
      let outlEdgesOut :=
        (fd.regions.filter (fun r_long =>
          (outlivesChildrenFor fd.regions fd.nestedInnerRegionsDag outerOf outlives r_long).contains ρ)).filterMap
          fun r_long => (lookupDagAbsId? mainPairs r_long).map fun id_long => (id_long, outlEdgeTys ρ r_long)
      let mainWaitsOutl := (outlivesChildrenFor fd.regions fd.nestedInnerRegionsDag outerOf outlives ρ).filterMap
        (lookupDagAbsId? mainPairs)
      if fd.nestedInnerRegionsDag.contains ρ then
        let id_pipe := (lookupDagAbsId? pipePairs ρ).getD 0
        let pipeWaits := ((outerOf ρ).filter (fun ρ' => fd.regions.contains ρ')).filterMap
          (lookupDagAbsId? mainPairs)
        [ { absId := id_pipe, regions := [ρ], vals := pipeVals ρ, projs := pipeProjs ρ,
            waitsOn := pipeWaits, edgeOutTys := [(id_main, pipeChildTys ρ)], noPureShr := noPureShr },
          { absId := id_main, regions := [ρ], vals := mainVals ρ, projs := mainProjs ρ,
            waitsOn := id_pipe :: mainWaitsOutl, edgeOutTys := nestEdgesOut ++ outlEdgesOut, noPureShr := noPureShr } ]
      else
        [ { absId := id_main, regions := [ρ], vals := mainVals ρ, projs := mainProjs ρ,
            waitsOn := mainWaitsOutl, edgeOutTys := nestEdgesOut ++ outlEdgesOut, noPureShr := noPureShr } ]
  have hgo : ∀ (rs : List RegionVar) (bs : List (BackClosure E)) (ρ_cur : SemEnv E),
      bs.length = rs.length + (rs.filter (fun r => fd.nestedInnerRegionsDag.contains r)).length →
      ∃ ρ_out, bindCallPanicBacksDagAux fd rs (mkList rs) bs ρ_cur = some ρ_out := by
    intro rs
    induction rs with
    | nil =>
      intro bs ρ_cur hb
      cases bs with
      | nil => exact ⟨ρ_cur, rfl⟩
      | cons _ _ => simp at hb
    | cons r rs ih =>
      intro bs ρ_cur hb
      by_cases hni : fd.nestedInnerRegionsDag.contains r = Bool.true
      · have hge : 2 ≤ bs.length := by
          simp only [List.length_cons, List.filter_cons, hni, ↓reduceIte] at hb; omega
        rcases bs with _ | ⟨bp, _ | ⟨bm, rest⟩⟩
        · simp at hge
        · simp at hge
        · simp only [bindCallPanicBacksDagAux, mkList, List.flatMap_cons, hni, ↓reduceIte,
            List.cons_append, List.nil_append]
          refine ih rest _ ?_
          simp only [List.length_cons, List.filter_cons, hni, ↓reduceIte] at hb
          omega
      · have hnf : fd.nestedInnerRegionsDag.contains r = Bool.false := Bool.eq_false_iff.mpr hni
        rcases bs with _ | ⟨bm, rest⟩
        · simp only [List.length_cons, List.filter_cons, hnf, Bool.false_eq_true, ↓reduceIte,
            List.length_nil] at hb
          omega
        · simp only [bindCallPanicBacksDagAux, mkList, List.flatMap_cons, hnf, Bool.false_eq_true,
            ↓reduceIte, List.singleton_append]
          refine ih rest _ ?_
          simp only [List.length_cons, List.filter_cons, hnf, Bool.false_eq_true, ↓reduceIte] at hb
          omega
  rw [hAs_eq]
  exact hgo fd.regions backs ρ_in hlen_b

theorem bindCallPanicBacksDagAux_buildDagAbsList_hback {E : Effect}
    {fd : FunDecl} {absIds pipeIds : List AbsId}
    {outerOf : RegionVar → List RegionVar} {outlives : List (RegionVar × RegionVar)}
    {pipeVals : RegionVar → List Val} {pipeProjs : RegionVar → List AbsProj}
    {mainVals : RegionVar → List Val} {mainProjs : RegionVar → List AbsProj}
    {pipeChildTys : RegionVar → List DataTy}
    {outerEdgeTys outlEdgeTys : RegionVar → RegionVar → List DataTy}
    {noPureShr : Bool}
    (hndR : fd.regions.Nodup) (hsub : ∀ r ∈ fd.nestedInnerRegionsDag, r ∈ fd.regions)
    (hndNI : fd.nestedInnerRegionsDag.Nodup)
    (hlenA : absIds.length = fd.regions.length)
    (hlenP : pipeIds.length = fd.nestedInnerRegionsDag.length)
    (hnd_ids : (absIds ++ pipeIds).Nodup) :
    let As := buildDagAbsList fd.regions fd.nestedInnerRegionsDag absIds pipeIds outerOf outlives
      pipeVals pipeProjs mainVals mainProjs pipeChildTys outerEdgeTys outlEdgeTys noPureShr
    ∀ (backs : List (BackClosure E)) (ρ_in ρ_out : SemEnv E),
      backs.length = fd.regions.length +
        (fd.regions.filter (fun r => fd.nestedInnerRegionsDag.contains r)).length →
      bindCallPanicBacksDagAux fd fd.regions As backs ρ_in = some ρ_out →
      ∀ entry ∈ pairRegionsWithDagBacks fd.regions fd.nestedInnerRegionsDag backs,
        let mainPairs := absIds.zip fd.regions
        let pipePairs := pipeIds.zip fd.nestedInnerRegionsDag
        let aid_m := (lookupDagAbsId? mainPairs entry.1).getD 0
        let aid_p := (lookupDagAbsId? pipePairs entry.1).getD 0
        let outlChildren := outlivesChildrenFor fd.regions fd.nestedInnerRegionsDag outerOf outlives
        let nestEdgesOut := (fd.nestedInnerRegionsDag.filter (fun r_in => (outerOf r_in).contains entry.1)).filterMap
          fun r_in => (lookupDagAbsId? pipePairs r_in).map fun id_pipe => (id_pipe, outerEdgeTys entry.1 r_in)
        let outlEdgesOut := (fd.regions.filter (fun r_long => (outlChildren r_long).contains entry.1)).filterMap
          fun r_long => (lookupDagAbsId? mainPairs r_long).map fun id_long => (id_long, outlEdgeTys entry.1 r_long)
        let mainWaitsOutl := (outlChildren entry.1).filterMap (lookupDagAbsId? mainPairs)
        let A_m : RegionAbs :=
          { absId := aid_m, regions := [entry.1], vals := mainVals entry.1, projs := mainProjs entry.1,
            waitsOn := if entry.2.1 then aid_p :: mainWaitsOutl else mainWaitsOutl,
            edgeOutTys := nestEdgesOut ++ outlEdgesOut, noPureShr := noPureShr }
        let srcTys := fd.mainOutDataTysDagPanicAt entry.1
        let tgtTys := A_m.allOutSlotData.map Prod.snd ++ A_m.childOutTys
        if entry.2.1 then
          match entry.2.2 with
          | [bp, bm] =>
              ρ_out.getBack aid_p = some bp ∧
              ρ_out.getBack aid_m = some
                (if srcTys == tgtTys then bm else wrapNestedMainBack srcTys tgtTys bm)
          | _ => False
        else
          match entry.2.2 with
          | [bm] =>
              ρ_out.getBack aid_m = some
                (if srcTys == tgtTys then bm else wrapNestedMainBack srcTys tgtTys bm)
          | _ => False := by
  intro As backs ρ_in ρ_out hlen_b hbind entry hentry
  have hnd_As : (As.map RegionAbs.absId).Nodup :=
    (buildDagAbsList_nodup_absId fd.regions fd.nestedInnerRegionsDag absIds pipeIds outerOf outlives
      pipeVals pipeProjs mainVals mainProjs pipeChildTys outerEdgeTys outlEdgeTys noPureShr
      hndR hsub hndNI hlenA hlenP hnd_ids).1
  let mainPairs := absIds.zip fd.regions
  let pipePairs := pipeIds.zip fd.nestedInnerRegionsDag
  let outlChildren := outlivesChildrenFor fd.regions fd.nestedInnerRegionsDag outerOf outlives
  let mkList : List RegionVar → List RegionAbs := fun rs =>
    rs.flatMap fun ρ =>
      let id_main := (lookupDagAbsId? mainPairs ρ).getD 0
      let nestEdgesOut := (fd.nestedInnerRegionsDag.filter (fun r_in => (outerOf r_in).contains ρ)).filterMap fun r_in =>
        (lookupDagAbsId? pipePairs r_in).map fun id_pipe => (id_pipe, outerEdgeTys ρ r_in)
      let outlEdgesOut :=
        (fd.regions.filter (fun r_long => (outlChildren r_long).contains ρ)).filterMap fun r_long =>
          (lookupDagAbsId? mainPairs r_long).map fun id_long => (id_long, outlEdgeTys ρ r_long)
      let mainWaitsOutl := (outlChildren ρ).filterMap (lookupDagAbsId? mainPairs)
      if fd.nestedInnerRegionsDag.contains ρ then
        let id_pipe := (lookupDagAbsId? pipePairs ρ).getD 0
        let pipeWaits := ((outerOf ρ).filter (fun ρ' => fd.regions.contains ρ')).filterMap
          (lookupDagAbsId? mainPairs)
        [ { absId := id_pipe, regions := [ρ], vals := pipeVals ρ, projs := pipeProjs ρ,
            waitsOn := pipeWaits, edgeOutTys := [(id_main, pipeChildTys ρ)], noPureShr := noPureShr },
          { absId := id_main, regions := [ρ], vals := mainVals ρ, projs := mainProjs ρ,
            waitsOn := id_pipe :: mainWaitsOutl, edgeOutTys := nestEdgesOut ++ outlEdgesOut,
            noPureShr := noPureShr } ]
      else
        [ { absId := id_main, regions := [ρ], vals := mainVals ρ, projs := mainProjs ρ,
            waitsOn := mainWaitsOutl, edgeOutTys := nestEdgesOut ++ outlEdgesOut,
            noPureShr := noPureShr } ]
  have hgo : ∀ (rs : List RegionVar) (bs : List (BackClosure E)) (ρ_cur : SemEnv E),
      ((mkList rs).map RegionAbs.absId).Nodup →
      bs.length = rs.length + (rs.filter (fun r => fd.nestedInnerRegionsDag.contains r)).length →
      bindCallPanicBacksDagAux fd rs (mkList rs) bs ρ_cur = some ρ_out →
      ∀ e ∈ pairRegionsWithDagBacks rs fd.nestedInnerRegionsDag bs,
        let aid_m := (lookupDagAbsId? mainPairs e.1).getD 0
        let aid_p := (lookupDagAbsId? pipePairs e.1).getD 0
        let nestEdgesOut := (fd.nestedInnerRegionsDag.filter (fun r_in => (outerOf r_in).contains e.1)).filterMap
          fun r_in => (lookupDagAbsId? pipePairs r_in).map fun id_pipe => (id_pipe, outerEdgeTys e.1 r_in)
        let outlEdgesOut := (fd.regions.filter (fun r_long => (outlChildren r_long).contains e.1)).filterMap
          fun r_long => (lookupDagAbsId? mainPairs r_long).map fun id_long => (id_long, outlEdgeTys e.1 r_long)
        let mainWaitsOutl := (outlChildren e.1).filterMap (lookupDagAbsId? mainPairs)
        let A_m : RegionAbs :=
          { absId := aid_m, regions := [e.1], vals := mainVals e.1, projs := mainProjs e.1,
            waitsOn := if e.2.1 then aid_p :: mainWaitsOutl else mainWaitsOutl,
            edgeOutTys := nestEdgesOut ++ outlEdgesOut, noPureShr := noPureShr }
        let srcTys := fd.mainOutDataTysDagPanicAt e.1
        let tgtTys := A_m.allOutSlotData.map Prod.snd ++ A_m.childOutTys
        if e.2.1 then
          match e.2.2 with
          | [bp, bm] =>
              ρ_out.getBack aid_p = some bp ∧
              ρ_out.getBack aid_m = some
                (if srcTys == tgtTys then bm else wrapNestedMainBack srcTys tgtTys bm)
          | _ => False
        else
          match e.2.2 with
          | [bm] =>
              ρ_out.getBack aid_m = some
                (if srcTys == tgtTys then bm else wrapNestedMainBack srcTys tgtTys bm)
          | _ => False := by
    intro rs
    induction rs with
    | nil => intro bs _ _ _ _ e he; cases he
    | cons r rs ih =>
      intro bs ρ_cur hnd_r hlen_r hbind_r e he
      by_cases hni : fd.nestedInnerRegionsDag.contains r = Bool.true
      · have hlen_ge : 2 ≤ bs.length := by
          simp only [List.length_cons, List.filter_cons, hni, ↓reduceIte] at hlen_r; omega
        rcases bs with _ | ⟨bp, _ | ⟨bm, rest⟩⟩
        · simp at hlen_ge
        · simp at hlen_ge
        · simp only [mkList, List.flatMap_cons, hni, ↓reduceIte, List.cons_append, List.nil_append,
            List.map_cons] at hnd_r hbind_r
          have hnd_r1 := List.nodup_cons.mp hnd_r
          have hnd_r2 := List.nodup_cons.mp hnd_r1.2
          have hne_pm : (lookupDagAbsId? pipePairs r).getD 0 ≠ (lookupDagAbsId? mainPairs r).getD 0 :=
            fun heq => hnd_r1.1 (heq ▸ List.mem_cons_self)
          have hnin_p : (lookupDagAbsId? pipePairs r).getD 0 ∉ ((mkList rs).map RegionAbs.absId) :=
            fun hm => hnd_r1.1 (List.mem_cons_of_mem _ hm)
          simp only [bindCallPanicBacksDagAux, hni, ↓reduceIte] at hbind_r
          simp only [pairRegionsWithDagBacks, hni, ↓reduceIte, List.mem_cons] at he
          rcases he with rfl | he_tl
          · refine ⟨?_, ?_⟩
            · have hnm := getBack_bindCallPanicBacksDagAux_not_mem hbind_r hnin_p
              simpa [SemEnv.getBack, SemEnv.setBack, hne_pm] using hnm
            · have hnm := getBack_bindCallPanicBacksDagAux_not_mem hbind_r hnd_r2.1
              simpa [SemEnv.getBack, SemEnv.setBack] using hnm
          · exact ih rest _ hnd_r2.2 (by
              simp only [List.length_cons, List.filter_cons, hni, ↓reduceIte] at hlen_r; omega)
              hbind_r e he_tl
      · have hni_f : fd.nestedInnerRegionsDag.contains r = Bool.false := Bool.eq_false_iff.mpr hni
        have hlen_ge : 1 ≤ bs.length := by
          simp only [List.length_cons, List.filter_cons, hni_f, Bool.false_eq_true, ↓reduceIte] at hlen_r; omega
        rcases bs with _ | ⟨bm, rest⟩
        · simp at hlen_ge
        · simp only [mkList, List.flatMap_cons, hni_f, Bool.false_eq_true, ↓reduceIte,
            List.cons_append, List.nil_append, List.map_cons, List.nodup_cons] at hnd_r hbind_r
          simp only [bindCallPanicBacksDagAux, hni_f, Bool.false_eq_true, ↓reduceIte] at hbind_r
          simp only [pairRegionsWithDagBacks, hni_f, Bool.false_eq_true, ↓reduceIte,
            List.mem_cons] at he
          rcases he with rfl | he_tl
          · have hnm := getBack_bindCallPanicBacksDagAux_not_mem hbind_r hnd_r.1
            simpa [SemEnv.getBack, SemEnv.setBack] using hnm
          · exact ih rest _ hnd_r.2 (by
              simp only [List.length_cons, List.filter_cons, hni_f, Bool.false_eq_true, ↓reduceIte] at hlen_r; omega)
              hbind_r e he_tl
  exact hgo fd.regions backs ρ_in hnd_As hlen_b hbind entry hentry

theorem outerRegionsOfInnerDagTys_eq_fd_dp (fd : FunDecl) (r : RegionVar) :
    outerRegionsOfInnerDagTys (fd.params.map Prod.snd) fd.retTy r = fd.outerRegionsOfInnerDag r := by
  simp [FunDecl.outerRegionsOfInnerDag, outerRegionsOfInnerDagTys, outerRegionsOfInnerDag, List.flatMap_map]

private theorem lookupDagAbsId?_exists_of_mem_dp :
    ∀ {xs : List AbsId} {ys : List RegionVar}, xs.length = ys.length →
      ∀ {y : RegionVar}, y ∈ ys → ∃ id, lookupDagAbsId? (xs.zip ys) y = some id
  | [], [], _, _, hy => nomatch hy
  | x :: xs, y₀ :: ys, hlen, y, hy => by
    dsimp only [lookupDagAbsId?]
    rw [List.zip_cons_cons, List.findSome?_cons]
    by_cases heq : (y₀ == y) = Bool.true
    · simp [heq]
    · simp only [heq]
      rcases List.mem_cons.mp hy with rfl | htl
      · simp at heq
      · exact lookupDagAbsId?_exists_of_mem_dp (Nat.succ.inj hlen) htl

theorem buildDagAbsList_edgeOutTys_eq_of_hedge_panic
    {fd : FunDecl} {absIds pipeIds : List AbsId}
    {pipeVals : RegionVar → List Val} {pipeProjs : RegionVar → List AbsProj}
    {mainVals : RegionVar → List Val} {mainProjs : RegionVar → List AbsProj}
    {pipeChildTys : RegionVar → List DataTy}
    {outlEdgeTys : RegionVar → RegionVar → List DataTy}
    {noPureShr : Bool}
    (hlenAbs : absIds.length = fd.regions.length)
    (hlenPipe : pipeIds.length = fd.nestedInnerRegionsDag.length)
    (hedge_panic :
      (buildDagAbsList fd.regions fd.nestedInnerRegionsDag absIds pipeIds
        (outerRegionsOfInnerDagTys (fd.params.map Prod.snd) fd.retTy) fd.outlives
        pipeVals pipeProjs mainVals mainProjs
        pipeChildTys (fun _ _ => []) outlEdgeTys noPureShr).map
        (fun A => A.edgeOutTys.map Prod.snd) =
      fd.callExpectedEdgeTysDagPanic) :
    let outerOf := outerRegionsOfInnerDagTys (fd.params.map Prod.snd) fd.retTy
    let outlChildren := outlivesChildrenFor fd.regions fd.nestedInnerRegionsDag outerOf fd.outlives
    (∀ ρ ∈ fd.nestedInnerRegionsDag, pipeChildTys ρ = fd.remSlotTysPanicFor ρ) ∧
    (∀ ρ ∈ fd.regions, ∀ r_long ∈ fd.regions, ρ ∈ outlChildren r_long →
      outlEdgeTys ρ r_long = fd.remEdgeSlotTysPanicFor ρ r_long) := by
  intro outerOf outlChildren
  have hlk_some : ∀ {xs : List AbsId} {ys : List RegionVar}, xs.length = ys.length →
      ∀ {y : RegionVar}, y ∈ ys → (lookupDagAbsId? (xs.zip ys) y).isSome = Bool.true := by
    intro xs ys hlen y hy
    obtain ⟨id, hlk⟩ := lookupDagAbsId?_exists_of_mem_dp hlen hy
    simp [hlk]
  have hfilt_map : ∀ {α β γ : Type} (l : List α) (opt : α → Option β) (g' : α → γ),
      (∀ a ∈ l, (opt a).isSome = Bool.true) →
      l.filterMap (fun a => (opt a).map (fun _ => g' a)) = l.map g' := by
    intro α β γ l opt g' hsome
    induction l with
    | nil => rfl
    | cons a l ih =>
      have ha := hsome a List.mem_cons_self
      cases hopt : opt a with
      | none => simp [hopt] at ha
      | some _ =>
        simp only [List.filterMap_cons, hopt, Option.map_some, List.map_cons]
        exact congrArg _ (ih fun x hx => hsome x (List.mem_cons_of_mem _ hx))
  have hfm_eq : ∀ {α β : Type} {f' g' : α → List β} {l : List α},
      (∀ x ∈ l, (f' x).length = (g' x).length) → l.flatMap f' = l.flatMap g' →
      ∀ x ∈ l, f' x = g' x := by
    intro α β f' g' l
    induction l with
    | nil => intro _ _ _ hx; cases hx
    | cons x l ih =>
      intro hl heq y hy
      simp only [List.flatMap_cons] at heq
      obtain ⟨h1, h2⟩ := List.append_inj heq (hl x List.mem_cons_self)
      rcases List.mem_cons.mp hy with rfl | hy'
      · exact h1
      · exact ih (fun z hz => hl z (List.mem_cons_of_mem _ hz)) h2 y hy'
  have hmap_mem : ∀ {α β : Type} {f' g' : α → β} {l : List α},
      l.map f' = l.map g' → ∀ a ∈ l, f' a = g' a := by
    intro α β f' g' l h
    induction l with
    | nil => intro _ ha; cases ha
    | cons x l ih =>
      simp only [List.map_cons, List.cons.injEq] at h
      intro a ha
      rcases List.mem_cons.mp ha with rfl | ha'
      · exact h.1
      · exact ih h.2 a ha'
  let nestedInner := fd.nestedInnerRegionsDag
  let f : RegionVar → List (List (List DataTy)) := fun ρ =>
    let nestTys := (nestedInner.filter (fun r_in => (outerOf r_in).contains ρ)).map (fun _ => ([] : List DataTy))
    let outlTys := (fd.regions.filter (fun r_long => (outlChildren r_long).contains ρ)).map (outlEdgeTys ρ)
    if nestedInner.contains ρ then [[pipeChildTys ρ], nestTys ++ outlTys]
    else [nestTys ++ outlTys]
  let g : RegionVar → List (List (List DataTy)) := fun ρ =>
    let nestTys := (nestedInner.filter (fun r_in => (outerOf r_in).contains ρ)).map (fun _ => ([] : List DataTy))
    let outlTys := (fd.regions.filter (fun r_long => (outlChildren r_long).contains ρ)).map
      (fun r_long => fd.remEdgeSlotTysPanicFor ρ r_long)
    if nestedInner.contains ρ then [[fd.remSlotTysPanicFor ρ], nestTys ++ outlTys]
    else [nestTys ++ outlTys]
  have hfg : fd.regions.flatMap f = fd.regions.flatMap g := by
    have hmap :
        (buildDagAbsList fd.regions nestedInner absIds pipeIds outerOf fd.outlives
          pipeVals pipeProjs mainVals mainProjs pipeChildTys (fun _ _ => []) outlEdgeTys noPureShr).map
          (fun A => A.edgeOutTys.map Prod.snd) =
        fd.regions.flatMap f := by
      simp only [buildDagAbsList, List.map_flatMap]
      congr 1; funext ρ
      have hsnd_eq : ∀ {α β γ : Type} (l : List α) (opt : α → Option β) (g' : α → γ),
          (l.filterMap (fun a => (opt a).map (fun b => (b, g' a)))).map Prod.snd =
          l.filterMap (fun a => (opt a).map (fun _ => g' a)) := by
        intro α β γ l opt g'; induction l with
        | nil => rfl
        | cons a l ih => cases hopt : opt a <;> simp [hopt, ih]
      have hnest :
          (nestedInner.filter (fun r_in => (outerOf r_in).contains ρ)).filterMap
            (fun r_in => (lookupDagAbsId? (pipeIds.zip nestedInner) r_in).map (fun _ => ([] : List DataTy))) =
          (nestedInner.filter (fun r_in => (outerOf r_in).contains ρ)).map (fun _ => ([] : List DataTy)) :=
        hfilt_map _ _ _ fun r_in hr_in => hlk_some hlenPipe (List.mem_filter.mp hr_in).1
      have houtl :
          (fd.regions.filter (fun r_long => (outlChildren r_long).contains ρ)).filterMap
            (fun r_long => (lookupDagAbsId? (absIds.zip fd.regions) r_long).map (fun _ => outlEdgeTys ρ r_long)) =
          (fd.regions.filter (fun r_long => (outlChildren r_long).contains ρ)).map (outlEdgeTys ρ) :=
        hfilt_map _ _ _ fun r_long hr_long => hlk_some hlenAbs (List.mem_filter.mp hr_long).1
      dsimp only [f]
      by_cases hni : nestedInner.contains ρ = Bool.true
      · simp only [hni, ↓reduceIte, List.map_cons, List.map_nil, List.map_append]
        rw [hsnd_eq, hnest, hsnd_eq, houtl]
      · have hni_f : nestedInner.contains ρ = Bool.false := Bool.eq_false_iff.mpr hni
        simp only [hni_f, Bool.false_eq_true, ↓reduceIte, List.map_cons, List.map_nil, List.map_append]
        rw [hsnd_eq, hnest, hsnd_eq, houtl]
    rw [← hmap]; exact hedge_panic
  have hlen : ∀ ρ ∈ fd.regions, (f ρ).length = (g ρ).length := fun ρ _ => by
    dsimp only [f, g]; split <;> rfl
  have hper := hfm_eq hlen hfg
  refine ⟨fun ρ hni => ?_, fun ρ hρ r_long hr_long hchild => ?_⟩
  · have hρ := fd.nestedInnerRegionsDag_sub ρ hni
    have heq := hper ρ hρ
    dsimp only [f, g] at heq
    have hc : nestedInner.contains ρ = Bool.true := List.contains_iff_mem.mpr hni
    simp only [hc, ↓reduceIte, List.cons.injEq] at heq
    exact heq.1.1
  · have heq := hper ρ hρ
    dsimp only [f, g] at heq
    have happ :
        (nestedInner.filter (fun r_in => (outerOf r_in).contains ρ)).map (fun _ => ([] : List DataTy)) ++
          (fd.regions.filter (fun r_long => (outlChildren r_long).contains ρ)).map (outlEdgeTys ρ) =
        (nestedInner.filter (fun r_in => (outerOf r_in).contains ρ)).map (fun _ => ([] : List DataTy)) ++
          (fd.regions.filter (fun r_long => (outlChildren r_long).contains ρ)).map (fd.remEdgeSlotTysPanicFor ρ) := by
      by_cases hni : nestedInner.contains ρ = Bool.true
      · simp only [hni, ↓reduceIte, List.cons.injEq] at heq; exact heq.2.1
      · have hnc : nestedInner.contains ρ = Bool.false := Bool.eq_false_iff.mpr hni
        simp only [hnc, Bool.false_eq_true, ↓reduceIte, List.cons.injEq] at heq; exact heq.1
    obtain ⟨_, houtl⟩ := List.append_inj happ (by simp)
    have hmem : r_long ∈ fd.regions.filter (fun r_long => (outlChildren r_long).contains ρ) :=
      List.mem_filter.mpr ⟨hr_long, List.contains_iff_mem.mpr hchild⟩
    exact hmap_mem houtl r_long hmem

theorem dag_A_main_panic_childOutTys_eq
    {fd : FunDecl} {absIds pipeIds : List AbsId}
    {outerOf : RegionVar → List RegionVar} {outlChildren : RegionVar → List RegionVar}
    {mainVals : RegionVar → List Val} {mainProjs : RegionVar → List AbsProj}
    {outlEdgeTys : RegionVar → RegionVar → List DataTy}
    {noPureShr : Bool}
    (houter_eq : outerOf = outerRegionsOfInnerDagTys (fd.params.map Prod.snd) fd.retTy)
    (houtl_eq : outlChildren = outlivesChildrenFor fd.regions fd.nestedInnerRegionsDag outerOf fd.outlives)
    (hlenA : absIds.length = fd.regions.length)
    (hedge_outl : ∀ ρ ∈ fd.regions, ∀ r_long ∈ fd.regions, ρ ∈ outlChildren r_long →
      outlEdgeTys ρ r_long = fd.remEdgeSlotTysPanicFor ρ r_long)
    {r : RegionVar} (hr : r ∈ fd.regions) :
    let nestedInner := fd.nestedInnerRegionsDag
    let mainPairs := absIds.zip fd.regions
    let pipePairs := pipeIds.zip nestedInner
    let id_main := (lookupDagAbsId? mainPairs r).getD 0
    let id_pipe := (lookupDagAbsId? pipePairs r).getD 0
    let nestEdgesOut := (nestedInner.filter (fun r_in => (outerOf r_in).contains r)).filterMap
      fun r_in => (lookupDagAbsId? pipePairs r_in).map fun id_p => (id_p, ([] : List DataTy))
    let outlEdgesOut := (fd.regions.filter (fun r_long => (outlChildren r_long).contains r)).filterMap
      fun r_long => (lookupDagAbsId? mainPairs r_long).map fun id_long => (id_long, outlEdgeTys r r_long)
    let A_main : RegionAbs :=
      { absId := id_main, regions := [r], vals := mainVals r, projs := mainProjs r,
        waitsOn := if nestedInner.contains r then id_pipe :: (outlChildren r).filterMap (lookupDagAbsId? mainPairs)
          else (outlChildren r).filterMap (lookupDagAbsId? mainPairs),
        edgeOutTys := nestEdgesOut ++ outlEdgesOut, noPureShr := noPureShr }
    A_main.childOutTys = fd.outerChildDataTysDagPanicAt r := by
  intro nestedInner mainPairs pipePairs id_main id_pipe nestEdgesOut outlEdgesOut A_main
  subst houter_eq houtl_eq
  have h1 : nestEdgesOut.flatMap Prod.snd = [] := by
    rw [List.flatMap_eq_nil_iff]
    intro p hp
    obtain ⟨r_in, _, hmp⟩ := List.mem_filterMap.mp hp
    cases hlk : lookupDagAbsId? pipePairs r_in with
    | none => simp [hlk] at hmp
    | some id_p => simp only [hlk, Option.map_some, Option.some.injEq] at hmp; subst hmp; rfl
  have hfm_aux : ∀ (L : List RegionVar),
      (∀ rl ∈ L, rl ∈ fd.regions.filter fun r_long =>
        (outlivesChildrenFor fd.regions nestedInner
          (outerRegionsOfInnerDagTys (fd.params.map Prod.snd) fd.retTy) fd.outlives r_long).contains r) →
      ((L.filterMap fun r_long => (lookupDagAbsId? mainPairs r_long).map fun id_long => (id_long, outlEdgeTys r r_long)).flatMap Prod.snd) =
      L.flatMap (fun r_long => fd.remEdgeSlotTysPanicFor r r_long) := by
    intro L hL
    induction L with
    | nil => rfl
    | cons rl rest ih =>
      have hm := List.mem_filter.mp (hL rl List.mem_cons_self)
      obtain ⟨id_l, hlk⟩ := lookupDagAbsId?_exists_of_mem_dp hlenA hm.1
      simp only [List.filterMap_cons, mainPairs, hlk, Option.map_some, List.flatMap_cons,
        hedge_outl r hr rl hm.1 (List.contains_iff_mem.mp hm.2),
        ih fun q hq => hL q (List.mem_cons_of_mem _ hq)]
  dsimp only [RegionAbs.childOutTys, A_main, FunDecl.outerChildDataTysDagPanicAt, nestedInner,
    FunDecl.nestedInnerRegionsDag] at h1 ⊢
  rw [List.flatMap_append, h1, List.nil_append, hfm_aux _ fun _ h => h]
  have hfun : (fun r_long =>
      (outlivesChildrenFor fd.regions (nestedInnerRegionsDagOf fd.regions (fd.params.map Prod.snd) fd.retTy)
        (outerRegionsOfInnerDagTys (fd.params.map Prod.snd) fd.retTy) fd.outlives r_long).contains r) =
      (fun r_long =>
      (outlivesChildrenFor fd.regions (nestedInnerRegionsDagOf fd.regions (fd.params.map Prod.snd) fd.retTy)
        fd.outerRegionsOfInnerDag fd.outlives r_long).contains r) := by
    funext r_long
    have ho : outerRegionsOfInnerDagTys (fd.params.map Prod.snd) fd.retTy = fd.outerRegionsOfInnerDag :=
      funext (outerRegionsOfInnerDagTys_eq_fd_dp fd)
    rw [ho]
  dsimp only [nestedInner, FunDecl.nestedInnerRegionsDag]
  rw [hfun]

end DagPanicUnpackAndBind

/-! ## Section 4: `InstSigDagPanic` Post-Unwind State Well-Formedness & `ExtSymCtxPin` -/

section DagPanicWFAndPin

private theorem foldl_max_ge_dp {α : Type} (f : α → Nat) :
    ∀ (xs : List α) (init : Nat),
      init ≤ xs.foldl (fun m x => max m (f x)) init ∧
      ∀ x ∈ xs, f x ≤ xs.foldl (fun m y => max m (f y)) init
  | [], init => ⟨Nat.le_refl _, fun _ hx => nomatch hx⟩
  | x :: xs, init => by
    obtain ⟨hinit, hmem⟩ := foldl_max_ge_dp f xs (max init (f x))
    refine ⟨Nat.le_trans (Nat.le_max_left _ _) hinit, fun y hy => ?_⟩
    rcases List.mem_cons.mp hy with rfl | htl
    · exact Nat.le_trans (Nat.le_max_right _ _) hinit
    · exact hmem y htl

private theorem lookup_congr_env_of_not_insideAbs_dp {Ω₁ Ω₂ : State} (henv : Ω₂.env = Ω₁.env) :
    ∀ {h : Hole}, h.insideAbs = Bool.false → Ω₂.lookup h = Ω₁.lookup h
  | .id i, _ => by change Ω₂.env.get? i = Ω₁.env.get? i; rw [henv]
  | .abs _ _, hna => by simp [Hole.insideAbs] at hna
  | .step h₀ δ, hna => by
    have hna₀ : h₀.insideAbs = Bool.false := by simpa [Hole.insideAbs] using hna
    have ih := lookup_congr_env_of_not_insideAbs_dp henv hna₀
    cases δ <;> simp only [State.lookup, ih]

private theorem update_congr_env_of_not_insideAbs_dp {Ω₁ Ω₁' Ω₂ : State} (henv : Ω₂.env = Ω₁.env) :
    ∀ {h : Hole} {w : Val}, h.insideAbs = Bool.false →
      Ω₁.update h w = some Ω₁' →
      Ω₂.update h w = some { env := Ω₁'.env, abs := Ω₂.abs }
  | .id i, w, _, hupd => by
    simp only [State.update, State.set, Option.some.injEq] at hupd ⊢
    rw [← hupd, henv]
  | .abs _ _, _, hna, _ => by simp [Hole.insideAbs] at hna
  | .step h₀ δ, w, hna, hupd => by
    have hna₀ : h₀.insideAbs = Bool.false := by simpa [Hole.insideAbs] using hna
    have hlk := lookup_congr_env_of_not_insideAbs_dp henv hna₀
    cases δ <;> simp only [State.update, hlk] at hupd ⊢ <;>
      (split at hupd <;> try contradiction) <;>
      exact update_congr_env_of_not_insideAbs_dp henv hna₀ hupd

private theorem resolvePlace_congr_env_of_ne_imm_dp {Ω₁ Ω₂ : State} (henv : Ω₂.env = Ω₁.env)
    {k : Cap} {p : Place} {h : Hole} (hres : ResolvePlace Ω₁ k p h) (hk : k ≠ .imm) :
    ResolvePlace Ω₂ k p h := by
  have hrec := @ResolvePlace.rec Ω₁
    (fun k p h _ => k ≠ .imm → ResolvePlace Ω₂ k p h)
    (fun k p h _ => k ≠ .imm → ResolvePlaceIn Ω₂ k p h ∧ h.insideAbs = Bool.false)
    (fun {_ x _} hdom _ => .base (by dsimp only [State.inDom] at hdom ⊢; change (Ω₂.env.get? (.var x)).isSome = _; rw [henv]; exact hdom))
    (fun {_ _ _ _ _} _ hlook ih hk' =>
      let ⟨hin, hna⟩ := ih hk'
      .projPairFst hin ((lookup_congr_env_of_not_insideAbs_dp henv hna).trans hlook))
    (fun {_ _ _ _ _} _ hlook hfst ih hk' =>
      let ⟨hin, hna⟩ := ih hk'
      .projPairSnd hin ((lookup_congr_env_of_not_insideAbs_dp henv hna).trans hlook) hfst)
    (fun {_ _ _ _ _} _ hlook ih hk' =>
      let ⟨hin, hna⟩ := ih hk'
      .projSumLeft hin ((lookup_congr_env_of_not_insideAbs_dp henv hna).trans hlook))
    (fun {_ _ _ _ _} _ hlook ih hk' =>
      let ⟨hin, hna⟩ := ih hk'
      .projSumRight hin ((lookup_congr_env_of_not_insideAbs_dp henv hna).trans hlook))
    (fun {_ _ _ _ _} hkc _ hlook ih hk' =>
      let ⟨hin, hna⟩ := ih hk'
      .derefMutBorrow hkc hin ((lookup_congr_env_of_not_insideAbs_dp henv hna).trans hlook))
    (fun _ _ _ _ hk' => False.elim (hk' rfl))
    (fun {_ _ _} hres_sub ih hk' => ⟨.sub (ih hk'), hres_sub.insideAbs_false_of_ne_imm hk'⟩)
    (fun _ _ _ hk' => False.elim (hk' rfl))
  exact hrec hres hk

private theorem atMostOneOf_mono_abs_le_dp {cnt : Val → Nat} {Ω_p Ω_s : State}
    (henv : Ω_p.env = Ω_s.env)
    (hle : absSumCnt cnt Ω_p.abs ≤ absSumCnt cnt Ω_s.abs)
    (hamo : AtMostOneOf cnt Ω_s) : AtMostOneOf cnt Ω_p := by
  have hget : ∀ id v, Ω_p id = some v ↔ Ω_s id = some v := fun id _ => by
    change Ω_p.env.get? id = _ ↔ Ω_s.env.get? id = _; rw [henv]
  exact ⟨fun id v hg => hamo.1 id v ((hget id v).mp hg),
    fun i₁ i₂ v₁ v₂ hne h₁ h₂ hp => hamo.2.1 i₁ i₂ v₁ v₂ hne ((hget i₁ v₁).mp h₁) ((hget i₂ v₂).mp h₂) hp,
    Nat.le_trans hle hamo.2.2.1,
    fun ⟨⟨id, v, hg, hp⟩, ha⟩ => hamo.2.2.2 ⟨⟨id, v, (hget id v).mp hg, hp⟩, Nat.le_trans ha hle⟩⟩

private theorem isZeroOf_mono_abs_le_dp {cnt : Val → Nat} {Ω_p Ω_s : State}
    (henv : Ω_p.env = Ω_s.env)
    (hle : absSumCnt cnt Ω_p.abs ≤ absSumCnt cnt Ω_s.abs)
    (hz : IsZeroOf cnt Ω_s) : IsZeroOf cnt Ω_p :=
  ⟨fun id v hg => hz.1 id v (by change Ω_s.env.get? id = some v; rw [← henv]; exact hg),
   Nat.eq_zero_of_le_zero (by rw [← hz.2]; exact hle)⟩

private theorem val_update_preserves_sym_or_lookup_dp {v : Val} {vh : ValHole} {u w v' : Val}
    (hl : v.lookup vh = some u) (hu : v.update vh w = some v') :
    (∀ σ, valContainsSymB σ v = Bool.true →
      valContainsSymB σ v' = Bool.true ∨ valContainsSymB σ u = Bool.true) ∧
    (∀ σ τ, valContainsSymBWithTy v σ τ = Bool.true →
      valContainsSymBWithTy v' σ τ = Bool.true ∨ valContainsSymBWithTy u σ τ = Bool.true) ∧
    (∀ σ, v.containsSym σ = Bool.true →
      v'.containsSym σ = Bool.true ∨ u.containsSym σ = Bool.true) := by
  induction v generalizing vh v' with
  | pair v₀ v₁ ih₀ ih₁ =>
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, vh', rfl⟩
    · simp only [Val.lookup, Option.some.injEq] at hl; subst hl
      exact ⟨fun _ h => .inr h, fun _ _ h => .inr h, fun _ h => .inr h⟩
    · rw [Val.lookup_prepend] at hl; rw [Val.update_prepend] at hu
      cases δ₀ <;> simp only [Val.lookup, Option.bind, Option.map_eq_some_iff] at hl hu <;>
        try (cases hu; done) <;> try (cases hl; done)
      · obtain ⟨v₀', hu₀, rfl⟩ := hu
        have h0 := ih₀ hl hu₀
        refine ⟨fun σ hc => ?_, fun σ τ hc => ?_, fun σ hc => ?_⟩
        · simp only [valContainsSymB, Bool.or_eq_true] at hc ⊢
          exact hc.elim (fun h => (h0.1 σ h).imp_left .inl) (fun h => .inl (.inr h))
        · simp only [valContainsSymBWithTy, Bool.or_eq_true] at hc ⊢
          exact hc.elim (fun h => (h0.2.1 σ τ h).imp_left .inl) (fun h => .inl (.inr h))
        · simp only [Val.containsSym, Bool.or_eq_true] at hc ⊢
          exact hc.elim (fun h => (h0.2.2 σ h).imp_left .inl) (fun h => .inl (.inr h))
      · obtain ⟨v₁', hu₁, rfl⟩ := hu
        have h1 := ih₁ hl hu₁
        refine ⟨fun σ hc => ?_, fun σ τ hc => ?_, fun σ hc => ?_⟩
        · simp only [valContainsSymB, Bool.or_eq_true] at hc ⊢
          exact hc.elim (fun h => .inl (.inl h)) (fun h => (h1.1 σ h).imp_left .inr)
        · simp only [valContainsSymBWithTy, Bool.or_eq_true] at hc ⊢
          exact hc.elim (fun h => .inl (.inl h)) (fun h => (h1.2.1 σ τ h).imp_left .inr)
        · simp only [Val.containsSym, Bool.or_eq_true] at hc ⊢
          exact hc.elim (fun h => .inl (.inl h)) (fun h => (h1.2.2 σ h).imp_left .inr)
  | left v₀ _ ih | right v₀ _ ih | borrowMut _ v₀ ih | loanShr _ v₀ ih =>
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, vh', rfl⟩
    · simp only [Val.lookup, Option.some.injEq] at hl; subst hl
      exact ⟨fun _ h => .inr h, fun _ _ h => .inr h, fun _ h => .inr h⟩
    · rw [Val.lookup_prepend] at hl; rw [Val.update_prepend] at hu
      cases δ₀ <;> simp only [Val.lookup, Option.bind, Option.map_eq_some_iff] at hl hu <;>
        try (cases hu; done) <;> try (cases hl; done)
      obtain ⟨v₀', hu₀, rfl⟩ := hu
      have h0 := ih hl hu₀
      exact ⟨fun σ hc => by simpa [valContainsSymB] using h0.1 σ hc,
        fun σ τ hc => by simpa [valContainsSymBWithTy] using h0.2.1 σ τ hc,
        fun σ hc => by simpa [Val.containsSym] using h0.2.2 σ hc⟩
  | lit _ | rawPtr _ _ _ | bot _ | loanMut _ _ | borrowShr _ _ | borrowRes _ _
  | sym _ _ | symB _ _ | ignored _ =>
    rcases Hole.ValHole.cases_head vh with rfl | ⟨δ₀, vh', rfl⟩
    · simp only [Val.lookup, Option.some.injEq] at hl; subst hl
      exact ⟨fun _ h => .inr h, fun _ _ h => .inr h, fun _ h => .inr h⟩
    · rw [Val.lookup_prepend] at hl; cases δ₀ <;> simp only [Val.lookup, Option.bind] at hl <;> cases hl

private theorem pendingProjSlotWF_pushAbsList_no_pending_dp {Ω : State} {As : List RegionAbs}
    (hwf : Ω.PendingProjSlotWF) (hno : ∀ A ∈ As, ∀ p ∈ A.projs, p.isPending = Bool.false) :
    (Ω.pushAbsList As).PendingProjSlotWF where
  inSlotNodup A hA := by
    rcases List.mem_append.mp hA with hΩ | hAs
    · exact hwf.inSlotNodup A hΩ
    · have heq : A.pendingProjLoansData = [] := by
        unfold RegionAbs.pendingProjLoansData; rw [List.filterMap_eq_nil_iff]
        intro p hp; have := hno A hAs p hp
        cases p <;> simp_all [AbsProj.isPending, AbsProj.isPendingProjLoans,
          AbsProj.isPendingProjBorrows, AbsProj.pendingProjLoansSlotData?]
      rw [heq]; exact .nil
  outSlotNodup A hA := by
    rcases List.mem_append.mp hA with hΩ | hAs
    · exact hwf.outSlotNodup A hΩ
    · have heq : A.pendingProjBorrowsData = [] := by
        unfold RegionAbs.pendingProjBorrowsData; rw [List.filterMap_eq_nil_iff]
        intro p hp; have := hno A hAs p hp
        cases p <;> simp_all [AbsProj.isPending, AbsProj.isPendingProjLoans,
          AbsProj.isPendingProjBorrows, AbsProj.pendingProjBorrowsSlotData?]
      rw [heq]; exact .nil
  pendRegionsNodup ℓ := by
    simp only [State.pushAbsList, List.flatMap_append]
    have heq : (As.flatMap fun A =>
        (A.projs.filter fun p => p.isPendingProjLoans && p.containsLoan ℓ).flatMap AbsProj.regions) = [] := by
      rw [List.flatMap_eq_nil_iff]; intro A hAs; rw [List.flatMap_eq_nil_iff]; intro p hp
      simp only [List.mem_filter, Bool.and_eq_true] at hp
      have := hno A hAs p hp.1
      cases p <;> simp_all [AbsProj.isPending, AbsProj.isPendingProjLoans]
    rw [heq, List.append_nil]
    exact hwf.pendRegionsNodup ℓ
  loanNoRefInRef A hA ℓ τ R hp := by
    rcases List.mem_append.mp hA with hΩ | hAs
    · exact hwf.loanNoRefInRef A hΩ ℓ τ R hp
    · have := hno A hAs _ hp; simp [AbsProj.isPending, AbsProj.isPendingProjLoans] at this

theorem callSymbolicDagPanic_wf_and_pin {Eff : LeanDev.ITree.Effect}
    {Ω₀ Ω_n Ω_abs Ω' : State} {ρ₀ : SemEnv Eff}
    {fd : FunDecl} {args : List Operand} {argVals : List Val}
    {As_ok As_panic : List RegionAbs} {v_out v_p : Val}
    {dest : Place} {h : Hole} {u : Unnamed}
    {S_sym_ext S_sym : SymCtx}
    (hwf₀ : NestedReorgBaseWF Ω₀ ρ₀)
    (hpin₀ : ExtSymCtxPin S_sym_ext S_sym Ω₀)
    (hargs : EvalArgs .llbcSharp Ω₀ args argVals Ω_n)
    (hinst_ok : InstSigDag Ω_n fd.regions (fd.params.map Prod.snd) argVals fd.retTy fd.outlives As_ok v_out)
    (hinst_panic : InstSigDagPanic Ω_n fd.regions (fd.params.map Prod.snd) argVals fd.retTy fd.outlives As_panic)
    (hparams_regs : ∀ τ ∈ fd.params.map Prod.snd, ∀ ρ ∈ τ.nonStaticRegions, ρ ∈ fd.regions)
    (hret_regs : ∀ ρ ∈ fd.retTy.nonStaticRegions, ρ ∈ fd.regions)
    (hparams_noRef : fd.nestedInnerRegionsDag ≠ [] → ∀ τ ∈ fd.params.map Prod.snd, τ.noRefInRef = Bool.true)
    (habs : Ω_abs = Ω_n.pushAbsList As_ok)
    (hres : ResolvePlace Ω_abs .mut dest h)
    (hlook : Ω_abs.lookup h = some v_p)
    (hupd : Ω_abs.update h v_out = some Ω')
    (hfresh : Ω' (.unnamed u) = none) :
    let Ω_p := Ω_n.pushAbsList As_panic
    PartialStateWF Ω_p ∧ Ω_p.UniqueLoanShr ∧ Ω_p.LoanShrClean ∧
    Ω_p.EnvBorrowsHaveLoan ∧ Ω_p.SharedLoansBorrowsHaveLoan ∧
    StateProjWF Ω_p ∧ Ω_p.WaitsOnWF ∧ Ω_p.PendingProjWF ∧
    Ω_p.PendingProjSlotWF ∧
    (∀ A ∈ Ω_p.abs, ∀ w ∈ A.vals, absValNoNestedRef w = Bool.true) ∧
    Ω_p.StaticRegionsWF ∧
    ExtSymCtxPin S_sym_ext S_sym Ω_p := by
  intro Ω_p
  let paramTys := fd.params.map Prod.snd
  have hΩ_n := EvalArgs.preserves_partialWF_nl hwf₀.wf hargs
  obtain ⟨hall_n, hu_n, hclean_n, _⟩ := hargs.preserves_loanShr hwf₀.wf.allUniqueAbs hwf₀.uniqueLoanShr hwf₀.loanShrClean
  obtain ⟨hebor_n, hsbor_n, _, _⟩ := hargs.preserves_borrowsHaveLoan hwf₀.uniqueLoanShr
    hwf₀.envBorrowsHaveLoan hwf₀.sharedLoansBorrowsHaveLoan
  have hwaits_n := EvalArgs.preserves_waitsOnWF_nl hargs hwf₀.waitsOnWF
  have hpend_n := EvalArgs.preserves_pendingProjWF_nl hargs hwf₀.pendingProjWF
  have habs_n_eq : Ω_n.abs = Ω₀.abs := by
    have hop_abs : ∀ {Ω_a Ω_b : State} {op : Operand} {v : Val},
        EvalOp .llbcSharp Ω_a op v Ω_b → Ω_b.abs = Ω_a.abs := by
      intro _ _ _ _ hop; induction hop with
      | copy _ _ | const _ => rfl
      | sumLeft _ ih0 | sumRight _ ih0 => exact ih0
      | pair _ _ _ ih0 ih1 => exact ih1.trans ih0
      | move hr _ _ hu =>
        exact State.update_abs_eq_of_not_insideAbs (hr.insideAbs_false_of_ne_imm (by decide)) hu
    have hgo : ∀ {Ω_a Ω_b : State} {ops : List Operand} {vs : List Val},
        EvalArgs .llbcSharp Ω_a ops vs Ω_b → Ω_b.abs = Ω_a.abs := by
      intro _ _ _ _ ha; induction ha with
      | nil _ => rfl
      | cons hop _ ih => exact ih.trans (hop_abs hop)
    exact hgo hargs
  obtain ⟨A_in, A_in_dir, A_in_nest, P_in, absIds, pipeIds, pipeChildTys, outlEdgeTys, noPureShr,
    hdag, hself, hndReg, hlenA, hlenP, hnd_ids, hfresh_ids, htyped, hin_dag, hA_in_vals,
    hshrValid, hpart_ok, hwsDag, hord, hnoStaticReg, hparamShape, hretShape, hAs_panic_eq⟩ :=
    instSigDagPanic_unpack hinst_panic
  cases hinst_ok with
  | @mk _ A_out_ok _ _ _ P_out_ok _ _ _ _ _ _ _ _ _ _ _ _ _
      hout_ok _ hdisjOut_ok _ hopaqueRet_ok _ _ _ _ _ _ _ _ _ _ _ =>
  let staticId_s : AbsId :=
    max (Ω_n.abs.foldl (fun m A => max m A.absId) 0) ((absIds ++ pipeIds).foldl (fun m x => max m x) 0) + 1
  have hstaticDisj_s : staticId_s ∉ absIds ++ pipeIds := fun hm => by
    have hle : staticId_s ≤ (absIds ++ pipeIds).foldl (fun m (x : AbsId) => max m x) 0 := by
      simpa using (foldl_max_ge_dp id (absIds ++ pipeIds) 0).2 staticId_s hm
    exact absurd (Nat.le_trans hle (Nat.le_max_right _ _)) (Nat.not_succ_le_self _)
  have hstaticFresh_s : Ω_n.FreshAbsId staticId_s := by
    rintro ⟨A, hA, hAid⟩
    have hle : staticId_s ≤ Ω_n.abs.foldl (fun m B => max m B.absId) 0 := by
      rw [← hAid]; exact (foldl_max_ge_dp RegionAbs.absId Ω_n.abs 0).2 A hA
    exact absurd (Nat.le_trans hle (Nat.le_max_left _ _)) (Nat.not_succ_le_self _)
  let As_synth_mk := buildDagAbsList fd.regions (nestedInnerRegionsDagOf fd.regions paramTys fd.retTy)
    absIds pipeIds (outerRegionsOfInnerDagTys paramTys fd.retTy) fd.outlives
    (fun _ => []) (fun ρ => P_in ρ ++ P_out_ok ρ)
    (fun ρ => (A_in ρ).1 ++ (A_out_ok ρ).1) (fun ρ => (A_in ρ).2 ++ (A_out_ok ρ).2)
    pipeChildTys (fun _ _ => []) outlEdgeTys noPureShr
  let As_synth := As_synth_mk ++ mkStaticOutAbs staticId_s (A_out_ok staticRegion).1
  have hinst_synth : InstSigDag Ω_n fd.regions paramTys argVals fd.retTy fd.outlives As_synth v_out :=
    InstSigDag.mk (A_in := A_in) (A_out := A_out_ok) (A_in_dir := A_in_dir) (A_in_nest := A_in_nest)
      (P_in := P_in) (P_out := P_out_ok) (absIds := absIds) (pipeIds := pipeIds) (v_out := v_out)
      hdag hself hndReg hlenA hlenP hnd_ids hfresh_ids htyped hin_dag hA_in_vals
      hout_ok hshrValid hdisjOut_ok hpart_ok hopaqueRet_ok hwsDag hord
      pipeChildTys (fun _ _ => []) outlEdgeTys noPureShr staticId_s
      hstaticDisj_s hstaticFresh_s hnoStaticReg hparamShape hretShape
  let Ω_s := Ω_n.pushAbsList As_synth
  have henv_s_abs : Ω_s.env = Ω_abs.env := by rw [habs]; rfl
  have hnotAbs : h.insideAbs = Bool.false := hres.insideAbs_false_of_ne_imm (by decide)
  have hres_s : ResolvePlace Ω_s .mut dest h :=
    resolvePlace_congr_env_of_ne_imm_dp henv_s_abs hres (by decide)
  have hlook_s : Ω_s.lookup h = some v_p :=
    (lookup_congr_env_of_not_insideAbs_dp henv_s_abs hnotAbs).trans hlook
  let Ω'_s : State := { env := Ω'.env, abs := Ω_s.abs }
  have hupd_s : Ω_s.update h v_out = some Ω'_s :=
    update_congr_env_of_not_insideAbs_dp henv_s_abs hnotAbs hupd
  have hfresh_s : Ω'_s (.unnamed u) = none := hfresh
  have ⟨hΩ_sfin, _, _, _, _, hproj_sfin, _, _, _, _⟩ :=
    callSymbolicDag_wf hwf₀.wf hwf₀.uniqueLoanShr hwf₀.loanShrClean hwf₀.envBorrowsHaveLoan
      hwf₀.sharedLoansBorrowsHaveLoan hwf₀.projWF hwf₀.waitsOnWF hwf₀.pendingProjWF
      hwf₀.pendingProjSlotWF hwf₀.absNoNestedRef hargs hinst_synth hparams_regs hret_regs
      hparams_noRef rfl hres_s hlook_s hupd_s hfresh_s
  have hpin_sfin : ExtSymCtxPin S_sym_ext S_sym (Ω'_s.set (.unnamed u) v_p) :=
    extSymCtxPin_of_callSymbolicDag hwf₀.wf hargs hinst_synth rfl hres_s hlook_s hupd_s
      hΩ_sfin.allUniqueAbs hpin₀ (fun _ _ => rfl)
  have hargs_bm : ∀ ℓ, (∃ v ∈ argVals, v.containsBorrowMut ℓ = Bool.true) →
      ¬ Ω_n.containsLoanShr ℓ ∧ IsZeroOf (Val.countBorrowMut ℓ) Ω_n ∧
      (argVals.map (Val.countBorrowMut ℓ)).sum ≤ 1 := by
    intro ℓ ⟨v, hv, hvb⟩
    have hpos : 1 ≤ (argVals.map (Val.countBorrowMut ℓ)).sum := by
      have hvp := Val.containsBorrowMut_iff_countBorrowMut_pos.mp hvb
      have hsum_go : ∀ (ys : List Val), v ∈ ys → 1 ≤ (ys.map (Val.countBorrowMut ℓ)).sum := by
        intro ys hmem; induction ys with
        | nil => cases hmem
        | cons x xs ih =>
          simp only [List.map_cons, List.sum_cons]
          rcases List.mem_cons.mp hmem with rfl | htl
          · omega
          · have := ih htl; omega
      exact hsum_go argVals hv
    have hinv := EvalArgs.borrowMut_inv_cw_nl hwf₀.wf hargs ℓ
    rcases hinv.1 with ⟨hz, hle⟩ | ⟨_, hz0⟩
    · exact ⟨fun hs => hinv.2 hpos hs, hz, hle⟩
    · omega
  have hargs_bsr : ∀ ℓ, ∃ τ_ref, IsZeroOf (Val.badLoanShrTy ℓ τ_ref) Ω_n ∧
      IsZeroOf (Val.badBorrowShrResTy ℓ τ_ref) Ω_n ∧
      (∀ v ∈ argVals, v.badBorrowShrResTy ℓ τ_ref = 0) := fun ℓ => by
    obtain ⟨τ_ref, hzl₀, hzb₀⟩ := hwf₀.wf.sharedLoansTyped ℓ
    have hgo : ∀ {Ω_a Ω_b : State} {ops : List Operand} {vs : List Val},
        Ω_a.AllUniqueAbs → EvalArgs .llbcSharp Ω_a ops vs Ω_b →
        IsZeroOf (Val.badLoanShrTy ℓ τ_ref) Ω_a → IsZeroOf (Val.badBorrowShrResTy ℓ τ_ref) Ω_a →
        IsZeroOf (Val.badLoanShrTy ℓ τ_ref) Ω_b ∧ IsZeroOf (Val.badBorrowShrResTy ℓ τ_ref) Ω_b ∧
        (∀ v ∈ vs, v.badBorrowShrResTy ℓ τ_ref = 0) := by
      intro _ _ _ _ hall ha hzl hzb; induction ha with
      | nil _ => exact ⟨hzl, hzb, fun _ hv => nomatch hv⟩
      | cons h0 hrest ih =>
        obtain ⟨hzl₁, hzb₁, _, hvb⟩ := h0.preserves_badShr_zero hall hzl hzb
        obtain ⟨hzl₂, hzb₂, hvs⟩ := ih (h0.preserves_allUniqueAbs hall) hzl₁ hzb₁
        exact ⟨hzl₂, hzb₂, fun v hv => (List.mem_cons.mp hv).elim (fun e => e ▸ hvb) (hvs v)⟩
    exact ⟨τ_ref, hgo hwf₀.wf.allUniqueAbs hargs hzl₀ hzb₀⟩
  have hΩ_s : PartialStateWF Ω_s :=
    InstSigDag.preserves_partialStateWF hinst_synth hret_regs hΩ_n hargs_bm hargs_bsr
  have hu_s : Ω_s.UniqueLoanShr :=
    InstSigDag.preserves_uniqueLoanShr hinst_synth hret_regs hu_n
  have hclean_s : Ω_s.LoanShrClean :=
    InstSigDag.preserves_loanShrClean hinst_synth hret_regs hclean_n
  have habs_nr_s : ∀ A ∈ Ω_s.abs, ∀ w ∈ A.vals, absValNoNestedRef w = Bool.true :=
    InstSigDag.preserves_absNoNestedRef hinst_synth hret_regs
      (fun B hB => hwf₀.absNoNestedRef B (habs_n_eq ▸ hB))
  have hAs_pair : List.Forall₂ (fun A_p A_s =>
      A_p.absId = A_s.absId ∧
      ∃ vals_extra projs_extra,
        A_s.vals = A_p.vals ++ vals_extra ∧
        A_s.projs = A_p.projs ++ projs_extra ∧
        (∀ q ∈ projs_extra, q.isProjBorrows = Bool.false)) As_panic As_synth_mk := by
    rw [hAs_panic_eq]
    let mkStep : (RegionVar → List AbsProj) → (RegionVar → List Val) → (RegionVar → List AbsProj) →
        RegionVar → List RegionAbs := fun pProjs mVals mProjs ρ =>
      let ni := nestedInnerRegionsDagOf fd.regions paramTys fd.retTy
      let oo := outerRegionsOfInnerDagTys paramTys fd.retTy
      let id_main := (lookupDagAbsId? (absIds.zip fd.regions) ρ).getD 0
      let nestEdgesOut := (ni.filter (fun r_in => (oo r_in).contains ρ)).filterMap fun r_in =>
        (lookupDagAbsId? (pipeIds.zip ni) r_in).map fun id_pipe => (id_pipe, ([] : List DataTy))
      let outlEdgesOut := (fd.regions.filter fun r_long =>
        (outlivesChildrenFor fd.regions ni oo fd.outlives r_long).contains ρ).filterMap fun r_long =>
        (lookupDagAbsId? (absIds.zip fd.regions) r_long).map fun id_long => (id_long, outlEdgeTys ρ r_long)
      let mainWaitsOutl := (outlivesChildrenFor fd.regions ni oo fd.outlives ρ).filterMap
        (lookupDagAbsId? (absIds.zip fd.regions))
      if ni.contains ρ then
        let id_pipe := (lookupDagAbsId? (pipeIds.zip ni) ρ).getD 0
        let pipeWaits := ((oo ρ).filter (fun ρ' => fd.regions.contains ρ')).filterMap
          (lookupDagAbsId? (absIds.zip fd.regions))
        [ { absId := id_pipe, regions := [ρ], vals := [], projs := pProjs ρ,
            waitsOn := pipeWaits, edgeOutTys := [(id_main, pipeChildTys ρ)], noPureShr := noPureShr },
          { absId := id_main, regions := [ρ], vals := mVals ρ, projs := mProjs ρ,
            waitsOn := id_pipe :: mainWaitsOutl, edgeOutTys := nestEdgesOut ++ outlEdgesOut, noPureShr := noPureShr } ]
      else
        [ { absId := id_main, regions := [ρ], vals := mVals ρ, projs := mProjs ρ,
            waitsOn := mainWaitsOutl, edgeOutTys := nestEdgesOut ++ outlEdgesOut, noPureShr := noPureShr } ]
    have hout_npb_pipe : ∀ r q, q ∈ P_out_ok r → q.isProjBorrows = Bool.false := fun r q hq => by
      have hp := hout_ok.pendingProjBorrows_only r q hq
      cases q <;> simp [AbsProj.isPendingProjBorrows] at hp <;> rfl
    have hout_npb_main : ∀ r q, q ∈ (A_out_ok r).2 → q.isProjBorrows = Bool.false := fun r q hq => by
      have hgo_pl : ∀ {τ_o v_o A_o P_o}, ProjOutputDag Ω_n τ_o v_o A_o P_o →
          ∀ ρ₀ q₀, q₀ ∈ (A_o ρ₀).2 → q₀.isProjBorrows = Bool.false := by
        intro _ _ _ _ ho; induction ho with
        | symbolic _ _ | shared _ _ _ _ _ | «mut» _ _ _ => intro _ _ h; cases h
        | sharedUnfold _ _ _ _ _ ih => exact ih
        | pair _ _ _ ih₀ ih₁ =>
          intro ρ₀ q₀ h; exact (List.mem_append.mp h).elim (ih₀ ρ₀ q₀) (ih₁ ρ₀ q₀)
        | refMutNested _ _ _ _ _ _ | symProj _ _ _ _ _ =>
          intro ρ₀ q₀ h; dsimp only at h; split at h
          · simp only [List.mem_singleton] at h; subst h; rfl
          · cases h
      exact hgo_pl hout_ok r q hq
    have hgo : ∀ (rs : List RegionVar), List.Forall₂ (fun (A_p A_s : RegionAbs) =>
        A_p.absId = A_s.absId ∧
        ∃ vals_extra projs_extra,
          A_s.vals = A_p.vals ++ vals_extra ∧
          A_s.projs = A_p.projs ++ projs_extra ∧
          (∀ q ∈ projs_extra, q.isProjBorrows = Bool.false))
      (rs.flatMap (mkStep P_in (fun ρ => (A_in ρ).1) (fun ρ => (A_in ρ).2)))
      (rs.flatMap (mkStep (fun ρ => P_in ρ ++ P_out_ok ρ) (fun ρ => (A_in ρ).1 ++ (A_out_ok ρ).1)
        (fun ρ => (A_in ρ).2 ++ (A_out_ok ρ).2))) := by
      intro rs; induction rs with
      | nil => exact .nil
      | cons ρ rs ih =>
        simp only [List.flatMap_cons, mkStep]
        split
        · refine List.Forall₂.append (.cons ⟨rfl, [], P_out_ok ρ, rfl, rfl, hout_npb_pipe ρ⟩
            (.cons ⟨rfl, (A_out_ok ρ).1, (A_out_ok ρ).2, rfl, rfl, hout_npb_main ρ⟩ .nil)) ih
        · exact List.Forall₂.append (.cons ⟨rfl, (A_out_ok ρ).1, (A_out_ok ρ).2, rfl, rfl, hout_npb_main ρ⟩ .nil) ih
    exact hgo fd.regions
  have hAs_sub_vals : ∀ A_p ∈ Ω_p.abs, ∃ A_s ∈ Ω_s.abs,
      A_p.absId = A_s.absId ∧
      (∀ w ∈ A_p.vals, w ∈ A_s.vals) ∧
      ∃ projs_extra, A_s.projs = A_p.projs ++ projs_extra ∧
        (∀ q ∈ projs_extra, q.isProjBorrows = Bool.false) := by
    intro A_p hA_p
    rcases List.mem_append.mp hA_p with hΩ | hAp
    · exact ⟨A_p, List.mem_append_left _ hΩ, rfl, (fun _ h => h), [], by simp, fun _ h => nomatch h⟩
    · have hfa_mem : ∀ {xs ys : List RegionAbs},
          List.Forall₂ (fun (A_p A_s : RegionAbs) =>
            A_p.absId = A_s.absId ∧
            ∃ vals_extra projs_extra,
              A_s.vals = A_p.vals ++ vals_extra ∧
              A_s.projs = A_p.projs ++ projs_extra ∧
              (∀ q ∈ projs_extra, q.isProjBorrows = Bool.false)) xs ys →
          ∀ x ∈ xs, ∃ y ∈ ys, x.absId = y.absId ∧ (∀ w ∈ x.vals, w ∈ y.vals) ∧
            ∃ pe, y.projs = x.projs ++ pe ∧ (∀ q ∈ pe, q.isProjBorrows = Bool.false) := by
        intro xs ys hfa; induction hfa with
        | nil => intro _ hx; nomatch hx
        | @cons a b _ _ hab _ ih =>
          intro x hx
          rcases List.mem_cons.mp hx with rfl | htl
          · obtain ⟨hid, ve, pe, hve, hpe, hnpb⟩ := hab
            exact ⟨b, .head _, hid, (fun w hw => hve ▸ List.mem_append_left _ hw), pe, hpe, hnpb⟩
          · obtain ⟨y, hy, hr⟩ := ih x htl
            exact ⟨y, .tail _ hy, hr⟩
      obtain ⟨A_s, hAs_mk, hr⟩ := hfa_mem hAs_pair A_p hAp
      exact ⟨A_s, List.mem_append_right _ (List.mem_append_left _ hAs_mk), hr⟩
  have habsSum_le : ∀ (cnt : Val → Nat), absSumCnt cnt Ω_p.abs ≤ absSumCnt cnt Ω_s.abs := fun cnt => by
    have h1 : ∀ {xs ys : List Val}, xs = xs → listSumCnt cnt xs ≤ listSumCnt cnt (xs ++ ys) := by
      intro xs ys _; simp only [listSumCnt, List.map_append, List.sum_append]; omega
    have h2 : ∀ {xs ys : List RegionAbs},
        List.Forall₂ (fun (A_p A_s : RegionAbs) =>
          A_p.absId = A_s.absId ∧
          ∃ vals_extra projs_extra,
            A_s.vals = A_p.vals ++ vals_extra ∧
            A_s.projs = A_p.projs ++ projs_extra ∧
            (∀ q ∈ projs_extra, q.isProjBorrows = Bool.false)) xs ys →
        absSumCnt cnt xs ≤ absSumCnt cnt ys := by
      intro xs ys hfa; induction hfa with
      | nil => exact Nat.le_refl _
      | @cons a b _ _ hab _ ih =>
        obtain ⟨_, ve, _, hve, _, _⟩ := hab
        simp only [absSumCnt, List.map_cons, List.sum_cons]
        have hhd : listSumCnt cnt a.vals ≤ listSumCnt cnt b.vals := by rw [hve]; exact h1 rfl
        dsimp only [absSumCnt] at ih; omega
    have hle_mk := h2 hAs_pair
    dsimp only [Ω_p, Ω_s, As_synth, State.pushAbsList, absSumCnt] at hle_mk ⊢
    simp only [List.map_append, List.sum_append]
    omega
  have hall_p : Ω_p.AllUniqueAbs := by
    unfold State.AllUniqueAbs; simp only [Ω_p, State.pushAbsList, List.map_append]
    exact List.nodup_append.mpr ⟨hall_n, InstSigDagPanic.abs_nodup hinst_panic, fun aid h1 bid h2 heq => by
      subst heq
      obtain ⟨A, hA, rfl⟩ := List.mem_map.mp h2
      exact InstSigDagPanic.freshAbs hinst_panic A hA (List.mem_map.mp h1)⟩
  have hnoMix_p : Ω_p.NoMixedLoans := fun ℓ hshr => by
    have hshr_s : Ω_s.containsLoanShr ℓ := by
      rcases hshr with ⟨id, w, hg, hc⟩ | ⟨A, hA, hc⟩
      · exact .inl ⟨id, w, hg, hc⟩
      · obtain ⟨A_s, hAs, _, hsub, _⟩ := hAs_sub_vals A hA
        obtain ⟨w, hw, hcw⟩ := List.any_eq_true.mp hc
        exact .inr ⟨A_s, hAs, List.any_eq_true.mpr ⟨w, hsub w hw, hcw⟩⟩
    obtain ⟨hlm_s, hbm_s⟩ := hΩ_s.noMixedLoans ℓ hshr_s
    refine ⟨fun hlm => hlm_s ?_, fun hbm => hbm_s ?_⟩
    · rcases hlm with ⟨id, w, hg, hc⟩ | ⟨A, hA, hc⟩
      · exact .inl ⟨id, w, hg, hc⟩
      · obtain ⟨A_s, hAs, _, hsub, _⟩ := hAs_sub_vals A hA
        obtain ⟨w, hw, hcw⟩ := List.any_eq_true.mp hc
        exact .inr ⟨A_s, hAs, List.any_eq_true.mpr ⟨w, hsub w hw, hcw⟩⟩
    · rcases hbm with ⟨id, w, hg, hc⟩ | ⟨A, hA, hc⟩
      · exact .inl ⟨id, w, hg, hc⟩
      · obtain ⟨A_s, hAs, _, hsub, _⟩ := hAs_sub_vals A hA
        obtain ⟨w, hw, hcw⟩ := List.any_eq_true.mp hc
        exact .inr ⟨A_s, hAs, List.any_eq_true.mpr ⟨w, hsub w hw, hcw⟩⟩
  have hsym_p : Ω_p.UniqueSym := fun σ => by
    rw [atMostOneSym_iff]
    exact atMostOneOf_mono_abs_le_dp (Ω_s := Ω_s) rfl (habsSum_le _) ((atMostOneSym_iff).mp (hΩ_s.uniqueSym σ))
  have hlm_p : Ω_p.UniqueLoanMut := fun ℓ => by
    rw [atMostOneLoanMut_iff]
    exact atMostOneOf_mono_abs_le_dp (Ω_s := Ω_s) rfl (habsSum_le _) ((atMostOneLoanMut_iff).mp (hΩ_s.uniqueLoanMut ℓ))
  have hbm_p : Ω_p.UniqueBorrowMut := fun ℓ => by
    rw [atMostOneBorrowMut_iff]
    exact atMostOneOf_mono_abs_le_dp (Ω_s := Ω_s) rfl (habsSum_le _) ((atMostOneBorrowMut_iff).mp (hΩ_s.uniqueBorrowMut ℓ))
  have hnstk_p : Ω_p.NoStackedLoanShr :=
    ⟨hΩ_s.noStackedLoanShr.1, fun A hA w hw =>
      let ⟨A_s, hAs, _, hsub, _⟩ := hAs_sub_vals A hA
      hΩ_s.noStackedLoanShr.2 A_s hAs w (hsub w hw)⟩
  have henv_p : Ω_p.EnvIsEnvVal := hΩ_s.envIsEnvVal
  have hshrt_p : Ω_p.SharedLoansTyped := fun ℓ =>
    let ⟨τ_ref, hzl, hzb⟩ := hΩ_s.sharedLoansTyped ℓ
    ⟨τ_ref, isZeroOf_mono_abs_le_dp (Ω_s := Ω_s) rfl (habsSum_le _) hzl,
      isZeroOf_mono_abs_le_dp (Ω_s := Ω_s) rfl (habsSum_le _) hzb⟩
  have hΩ_p : PartialStateWF Ω_p :=
    ⟨hall_p, hnoMix_p, hsym_p, hlm_p, hbm_p, hnstk_p, henv_p, hshrt_p⟩
  have hu_p : Ω_p.UniqueLoanShr := fun ℓ =>
    atMostOneOf_mono_abs_le_dp (Ω_s := Ω_s) rfl (habsSum_le _) (hu_s ℓ)
  have hclean_p : Ω_p.LoanShrClean :=
    isZeroOf_mono_abs_le_dp (Ω_s := Ω_s) rfl (habsSum_le _) hclean_s
  have habs_nr_p : ∀ A ∈ Ω_p.abs, ∀ w ∈ A.vals, absValNoNestedRef w = Bool.true :=
    fun A hA w hw =>
      let ⟨A_s, hAs, _, hsub, _⟩ := hAs_sub_vals A hA
      habs_nr_s A_s hAs w (hsub w hw)
  obtain ⟨hebor_p, hsbor_p, _⟩ := hinst_panic.preserves_borrowsHaveLoan hebor_n hsbor_n
  have hwaits_p : Ω_p.WaitsOnWF := hinst_panic.preserves_waitsOnWF hwaits_n
  have hpend_p : Ω_p.PendingProjWF := hinst_panic.preserves_pendingProjWF hpend_n hparams_regs
  have hslot_n : Ω_n.PendingProjSlotWF := hwf₀.pendingProjSlotWF.of_abs_projs_eq (by rw [habs_n_eq])
  have hslot_p : Ω_p.PendingProjSlotWF := by
    by_cases hni : nestedInnerRegionsDagOf fd.regions paramTys fd.retTy = []
    · refine pendingProjSlotWF_pushAbsList_no_pending_dp hslot_n fun A hA p hp => ?_
      rw [hAs_panic_eq] at hA
      rcases buildDagAbsList_mem_cases hA with ⟨_, _, hmem, _⟩ | ⟨ρ, hρ, rfl⟩
      · rw [hni] at hmem; nomatch hmem
      · exact (hin_dag ρ hρ).main_no_pending p hp
    · exact hinst_panic.preserves_pendingProjSlotWF hpend_n hslot_n (hparams_noRef hni)
        (fun ℓ => by
          by_cases harg : ∃ v ∈ argVals, v.containsBorrowMut ℓ = Bool.true
          · exact (hargs_bm ℓ harg).2.2
          · have hz : (argVals.map (Val.countBorrowMut ℓ)).sum = 0 := by
              have hgo0 : ∀ (ys : List Val), (¬ ∃ v ∈ ys, v.containsBorrowMut ℓ = Bool.true) →
                  (ys.map (Val.countBorrowMut ℓ)).sum = 0 := by
                intro ys hno; induction ys with
                | nil => rfl
                | cons v vs ih =>
                  have hv : v.countBorrowMut ℓ = 0 := by
                    cases hc : v.countBorrowMut ℓ with
                    | zero => rfl
                    | succ k => exact False.elim (hno ⟨v, .head _,
                        Val.containsBorrowMut_iff_countBorrowMut_pos.mpr (by rw [hc]; omega)⟩)
                  simp [hv, ih fun ⟨w, hw, hwb⟩ => hno ⟨w, .tail _ hw, hwb⟩]
              exact hgo0 argVals harg
            simpa [listSumCnt] using (by omega : (argVals.map (Val.countBorrowMut ℓ)).sum ≤ 1))
        (fun ℓ harg B hB => by
          have hz := (hargs_bm ℓ harg).2.1
          exact Bool.eq_false_iff.mpr fun htrue => by
            obtain ⟨w, hw, hwb⟩ := List.any_eq_true.mp htrue
            have h1 := Val.containsBorrowMut_iff_countBorrowMut_pos.mp hwb
            have h2 : w.countBorrowMut ℓ = 0 := by
              have hgo_l : ∀ (ws : List Val), listSumCnt (Val.countBorrowMut ℓ) ws = 0 →
                  w ∈ ws → w.countBorrowMut ℓ = 0 := by
                intro ws hl0 hmw; induction ws with
                | nil => nomatch hmw
                | cons x xs ihx =>
                  simp only [listSumCnt, List.map_cons, List.sum_cons, Nat.add_eq_zero_iff] at hl0
                  exact (List.mem_cons.mp hmw).elim (fun e => e ▸ hl0.1) (ihx hl0.2)
              have hgo_a : ∀ (Bs : List RegionAbs), absSumCnt (Val.countBorrowMut ℓ) Bs = 0 →
                  B ∈ Bs → w.countBorrowMut ℓ = 0 := by
                intro Bs hb0 hmB; induction Bs with
                | nil => nomatch hmB
                | cons C Cs ih =>
                  simp only [absSumCnt, List.map_cons, List.sum_cons, Nat.add_eq_zero_iff] at hb0
                  rcases List.mem_cons.mp hmB with rfl | htl
                  · exact hgo_l B.vals hb0.1 hw
                  · exact ih hb0.2 htl
              exact hgo_a Ω_n.abs hz.2 hB
            omega)
  have hstatic_p : Ω_p.StaticRegionsWF :=
    hinst_panic.preserves_staticRegionsWF (hargs.preserves_staticRegionsWF hwf₀.staticRegionsWF)
  let Ω_sfin := Ω'_s.set (.unnamed u) v_p
  have habs_sfin : Ω_sfin.abs = Ω_s.abs := rfl
  obtain ⟨id₀, v_r, v_r', _, hid₀_s, hvl_r, hvu_r, hΩ'_s_set⟩ :=
    id_lookup_update_of_insideAbs_false hnotAbs hlook_s hupd_s
  have hid₀_ne_u : id₀ ≠ .unnamed u := fun heq => by
    subst heq
    have hf' : (Ω_s.set (.unnamed u) v_r') (.unnamed u) = none := hΩ'_s_set ▸ hfresh_s
    rw [State.set_self] at hf'; nomatch hf'
  have hu_s_none : Ω_s (.unnamed u) = none := by
    have hf' : (Ω_s.set id₀ v_r') (.unnamed u) = none := hΩ'_s_set ▸ hfresh_s
    rw [State.set_ne _ _ (Ne.symm hid₀_ne_u)] at hf'
    exact hf'
  have hval_upd_sym := val_update_preserves_sym_or_lookup_dp hvl_r hvu_r
  have henv_to_sfin : ∀ id v, Ω_p id = some v →
      (id ≠ id₀ ∧ Ω_sfin id = some v) ∨
      (id = id₀ ∧ v = v_r ∧ Ω_sfin id₀ = some v_r' ∧ Ω_sfin (.unnamed u) = some v_p) := by
    intro id v hg
    have hg_s : Ω_s id = some v := hg
    by_cases he : id = id₀
    · subst he; rw [hid₀_s] at hg_s; cases hg_s
      refine .inr ⟨rfl, rfl, ?_, State.set_self _ _ _⟩
      rw [State.set_ne _ _ hid₀_ne_u, hΩ'_s_set, State.set_self]
    · refine .inl ⟨he, ?_⟩
      have hne_u : id ≠ .unnamed u := fun hu => by subst hu; rw [hu_s_none] at hg_s; nomatch hg_s
      rw [State.set_ne _ _ hne_u, hΩ'_s_set, State.set_ne _ _ he]
      exact hg_s
  have hsymB_p_to_sfin : ∀ σ, σ ∈ stateValSymBs Ω_p → σ ∈ stateValSymBs Ω_sfin := by
    intro σ hmem
    rw [mem_stateValSymBs_iff] at hmem ⊢
    rcases hmem with ⟨id, v, hg, hc⟩ | ⟨A, hA, w, hw, hc⟩
    · rcases henv_to_sfin id v hg with ⟨_, hgs⟩ | ⟨rfl, rfl, hgr', hgu⟩
      · exact .inl ⟨id, v, hgs, hc⟩
      · exact (hval_upd_sym.1 σ hc).elim
          (fun hc' => .inl ⟨id, v_r', hgr', hc'⟩)
          (fun hcu => .inl ⟨.unnamed u, v_p, hgu, hcu⟩)
    · obtain ⟨A_s, hAs, _, hsub, _⟩ := hAs_sub_vals A hA
      exact .inr ⟨A_s, habs_sfin ▸ hAs, w, hsub w hw, hc⟩
  have hsymBTy_p_to_sfin : ∀ σ τ, StateSymBType Ω_p σ τ → StateSymBType Ω_sfin σ τ := by
    intro σ τ hst
    rcases hst with ⟨id, v, hg, hc⟩ | ⟨A, hA, w, hw, hc⟩
    · rcases henv_to_sfin id v hg with ⟨_, hgs⟩ | ⟨rfl, rfl, hgr', hgu⟩
      · exact .inl ⟨id, v, hgs, hc⟩
      · exact (hval_upd_sym.2.1 σ τ hc).elim
          (fun hc' => .inl ⟨id, v_r', hgr', hc'⟩)
          (fun hcu => .inl ⟨.unnamed u, v_p, hgu, hcu⟩)
    · obtain ⟨A_s, hAs, _, hsub, _⟩ := hAs_sub_vals A hA
      exact .inr ⟨A_s, habs_sfin ▸ hAs, w, hsub w hw, hc⟩
  have hvalsSym_p_to_sfin : ∀ σ, Ω_p.containsValsSym σ → Ω_sfin.containsValsSym σ := by
    intro σ hcs
    rcases hcs with ⟨id, v, hg, hc⟩ | ⟨A, hA, hc⟩
    · rcases henv_to_sfin id v hg with ⟨_, hgs⟩ | ⟨rfl, rfl, hgr', hgu⟩
      · exact .inl ⟨id, v, hgs, hc⟩
      · exact (hval_upd_sym.2.2 σ hc).elim
          (fun hc' => .inl ⟨id, v_r', hgr', hc'⟩)
          (fun hcu => .inl ⟨.unnamed u, v_p, hgu, hcu⟩)
    · obtain ⟨A_s, hAs, _, hsub, _⟩ := hAs_sub_vals A hA
      obtain ⟨w, hw, hcw⟩ := List.any_eq_true.mp hc
      exact .inr ⟨A_s, habs_sfin ▸ hAs, List.any_eq_true.mpr ⟨w, hsub w hw, hcw⟩⟩
  have hAs_sub_full : ∀ A_p ∈ Ω_p.abs, ∃ B_s ∈ Ω_s.abs,
      ∃ ve pe', B_s.vals = A_p.vals ++ ve ∧ B_s.projs = A_p.projs ++ pe' ∧
        (∀ q ∈ pe', q.isProjBorrows = Bool.false) := by
    intro A_p hA_p
    rcases List.mem_append.mp hA_p with hΩ | hAp
    · exact ⟨A_p, List.mem_append_left _ hΩ, [], [], by simp, by simp, fun _ h => nomatch h⟩
    · have hfa_mem_ve : ∀ {xs ys : List RegionAbs},
          List.Forall₂ (fun (A_p A_s : RegionAbs) =>
            A_p.absId = A_s.absId ∧
            ∃ vals_extra projs_extra,
              A_s.vals = A_p.vals ++ vals_extra ∧
              A_s.projs = A_p.projs ++ projs_extra ∧
              (∀ q ∈ projs_extra, q.isProjBorrows = Bool.false)) xs ys →
          ∀ x ∈ xs, ∃ y ∈ ys, ∃ ve pe',
            y.vals = x.vals ++ ve ∧ y.projs = x.projs ++ pe' ∧
            (∀ q ∈ pe', q.isProjBorrows = Bool.false) := by
        intro xs ys hfa; induction hfa with
        | nil => intro _ hx; nomatch hx
        | @cons a b _ _ hab _ ih =>
          intro x hx; rcases List.mem_cons.mp hx with rfl | htl
          · exact ⟨b, .head _, hab.2⟩
          · obtain ⟨y, hy, hr⟩ := ih x htl; exact ⟨y, .tail _ hy, hr⟩
      obtain ⟨B_s, hBs_mk, hr⟩ := hfa_mem_ve hAs_pair A_p hAp
      exact ⟨B_s, List.mem_append_right _ (List.mem_append_left _ hBs_mk), hr⟩
  have hproj_p : StateProjWF Ω_p := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro A hA
      obtain ⟨B_s, hBs, ve, pe', hve, hpe', _⟩ := hAs_sub_full A hA
      have hnd_Bs := hproj_sfin.inSlotNodup B_s (habs_sfin ▸ hBs)
      have hlm_sub : List.Sublist
          (A.loansMutData.map fun p => (SlotKey.loan p.1, p.2))
          (B_s.loansMutData.map fun p => (SlotKey.loan p.1, p.2)) := by
        dsimp only [RegionAbs.loansMutData]
        rw [hve, List.flatMap_append, List.map_append]
        exact List.sublist_append_left _ _
      have hpl_sub : A.projLoansData.Sublist B_s.projLoansData := by
        dsimp only [RegionAbs.projLoansData]
        rw [hpe', List.filterMap_append]
        exact List.sublist_append_left _ _
      exact (hlm_sub.append hpl_sub).nodup hnd_Bs
    · intro A hA
      obtain ⟨B_s, hBs, ve, pe', hve, hpe', hnpb'⟩ := hAs_sub_full A hA
      have hnd_Bs := hproj_sfin.outSlotNodup B_s (habs_sfin ▸ hBs)
      have hpb_eq : B_s.projBorrowsData = A.projBorrowsData := by
        dsimp only [RegionAbs.projBorrowsData]
        rw [hpe', List.filterMap_append]
        have hnil : pe'.filterMap AbsProj.projBorrowsSlotData? = [] := by
          rw [List.filterMap_eq_nil_iff]; intro q hq
          have h := hnpb' q hq; cases q <;> simp [AbsProj.isProjBorrows, AbsProj.projBorrowsSlotData?] at h ⊢
        rw [hnil, List.append_nil]
      have hbm_sub : List.Sublist
          (A.borrowsMutData.map fun p => (SlotKey.loan p.1, p.2))
          (B_s.borrowsMutData.map fun p => (SlotKey.loan p.1, p.2)) := by
        dsimp only [RegionAbs.borrowsMutData]
        rw [hve, List.flatMap_append, List.map_append]
        exact List.sublist_append_left _ _
      have hout_sub : A.outSlotData.Sublist B_s.outSlotData := by
        dsimp only [RegionAbs.outSlotData]
        rw [hpb_eq]
        exact hbm_sub.append (List.Sublist.refl _)
      exact hout_sub.nodup hnd_Bs
    · intro A hA σ τ R hpb hmem_p
      obtain ⟨A_s, hAs, _, _, pe, hpe, _⟩ := hAs_sub_vals A hA
      have hpb_s : AbsProj.projBorrows σ τ R ∈ A_s.projs := hpe ▸ List.mem_append_left _ hpb
      exact hproj_sfin.noProjBorrowsInValSymBs A_s (habs_sfin ▸ hAs) σ τ R hpb_s (hsymB_p_to_sfin σ hmem_p)
    · intro A hA σ τ hst τ' R hpl
      obtain ⟨A_s, hAs, _, _, pe, hpe, _⟩ := hAs_sub_vals A hA
      have hpl_s : AbsProj.projLoans σ τ' R ∈ A_s.projs := hpe ▸ List.mem_append_left _ hpl
      exact hproj_sfin.projLoansEqUpToRegions A_s (habs_sfin ▸ hAs) σ τ (hsymBTy_p_to_sfin σ τ hst) τ' R hpl_s
    · intro A hA σ τ hst τ' R hpl
      obtain ⟨A_s, hAs, _, _, pe, hpe, _⟩ := hAs_sub_vals A hA
      have hpl_s : AbsProj.projLoans σ τ' R ∈ A_s.projs := hpe ▸ List.mem_append_left _ hpl
      exact hproj_sfin.projLoansRefRegionMatch A_s (habs_sfin ▸ hAs) σ τ (hsymBTy_p_to_sfin σ τ hst) τ' R hpl_s
    · intro σ τ hst
      exact hproj_sfin.noRefInRef σ τ (hsymBTy_p_to_sfin σ τ hst)
    · intro σ
      have hnd_all := hproj_sfin.projLoanRegionsNodup σ
      let f_pl : RegionAbs → List RegionVar := fun A =>
        (A.projs.filter fun p => p.isProjLoans && (p.symId == σ)).flatMap AbsProj.regions
      have hfa_sub : ∀ {xs ys : List RegionAbs},
          List.Forall₂ (fun (A_p A_s : RegionAbs) =>
            A_p.absId = A_s.absId ∧
            ∃ vals_extra projs_extra,
              A_s.vals = A_p.vals ++ vals_extra ∧
              A_s.projs = A_p.projs ++ projs_extra ∧
              (∀ q ∈ projs_extra, q.isProjBorrows = Bool.false)) xs ys →
          List.Sublist (xs.flatMap f_pl) (ys.flatMap f_pl) := by
        intro xs ys hfa; induction hfa with
        | nil => exact .slnil
        | @cons a b _ _ hab _ ih =>
          obtain ⟨_, _, pe, _, hpe, _⟩ := hab
          simp only [List.flatMap_cons]
          have hhd : List.Sublist (f_pl a) (f_pl b) := by
            dsimp only [f_pl]
            rw [hpe, List.filter_append, List.flatMap_append]
            exact List.sublist_append_left _ _
          exact hhd.append ih
      have hsub_all : List.Sublist (Ω_p.abs.flatMap f_pl) (Ω_sfin.abs.flatMap f_pl) := by
        change List.Sublist ((Ω_n.abs ++ As_panic).flatMap f_pl) ((Ω_n.abs ++ (As_synth_mk ++ mkStaticOutAbs staticId_s (A_out_ok staticRegion).1)).flatMap f_pl)
        simp only [List.flatMap_append]
        exact (List.Sublist.refl _).append ((hfa_sub hAs_pair).trans (List.sublist_append_left _ _))
      exact hsub_all.nodup hnd_all
  have hpin_p : ExtSymCtxPin S_sym_ext S_sym Ω_p := by
    intro σ sr hσ_ext
    obtain ⟨⟨A_pb, hA_pb, τ_pb, R_pb, hmem_pb⟩, _, _, hS_σ⟩ := hpin₀ σ sr hσ_ext
    obtain ⟨_, hno_pl_sfin, hno_vals_sfin, _⟩ := hpin_sfin σ sr hσ_ext
    refine ⟨⟨A_pb, List.mem_append_left _ (habs_n_eq ▸ hA_pb), τ_pb, R_pb, hmem_pb⟩, ?_,
      fun hcv => hno_vals_sfin (hvalsSym_p_to_sfin σ hcv), hS_σ⟩
    intro A hA q hq hpl
    obtain ⟨A_s, hAs, _, _, pe, hpe, _⟩ := hAs_sub_vals A hA
    exact hno_pl_sfin A_s (habs_sfin ▸ hAs) q (hpe ▸ List.mem_append_left _ hq) hpl
  exact ⟨hΩ_p, hu_p, hclean_p, hebor_p, hsbor_p, hproj_p, hwaits_p, hpend_p, hslot_p,
    habs_nr_p, hstatic_p, hpin_p⟩

end DagPanicWFAndPin

/-! ## Section 5: DAG Panic Resource Context & Abstraction Builders -/

section DagPanicCtxAndAbs

variable {hlc : HasLC} {GF : BundledGFunctors} [LLBC.Iris.LLBCGS hlc GF]

/-- Panic-unwind resource context extension for Stage 2b DAG calls. -/
def callDagPanicCtxExt (ctx : NestedResCtx GF)
    (resBor : LLBC.Loan → LLBC.Val → ShrList → IProp GF)
    (remAbs : RegionVar → List DataVal → IProp GF)
    (outerChildEdge outlEdge : RegionVar → RegionVar → List DataVal → IProp GF)
    (remAbsShr : RegionVar → IProp GF)
    (outerChildEdgeShr outlEdgeShr : RegionVar → RegionVar → IProp GF)
    (L : Loan → LLBC.Loan)
    (fd : FunDecl) (absIds pipeIds : List AbsId)
    (dirBorLoans nestEmpLoans : List Loan) : NestedResCtx GF :=
  let paramTys := fd.params.map Prod.snd
  let nestedInner := fd.nestedInnerRegionsDag
  let outerOf := outerRegionsOfInnerDagTys paramTys fd.retTy
  let outlChildren := outlivesChildrenFor fd.regions nestedInner outerOf fd.outlives
  let mainPairs := absIds.zip fd.regions
  let pipePairs := pipeIds.zip nestedInner
  { resBor := fun ℓ =>
      if dirBorLoans.contains ℓ then resBor (L ℓ)
      else if nestEmpLoans.contains ℓ then (fun _ _ => iprop(emp))
      else ctx.resBor ℓ
    resLoan := ctx.resLoan
    remAbs := fun aid cid v =>
      match pipePairs.find? (fun p => p.1 == aid) with
      | some (_, r) =>
        if cid == (lookupDagAbsId? mainPairs r |>.getD 0) then remAbs r v else iprop(emp)
      | none =>
        match mainPairs.find? (fun p => p.1 == aid) with
        | some (_, ρ) =>
          match pipePairs.find? (fun p => p.1 == cid) with
          | some (_, r_in) => outerChildEdge ρ r_in v
          | none =>
            match mainPairs.find? (fun p => p.1 == cid) with
            | some (_, r_long) => outlEdge ρ r_long v
            | none => iprop(emp)
        | none => ctx.remAbs aid cid v
    remAbsShr := fun aid cid =>
      match pipePairs.find? (fun p => p.1 == aid) with
      | some (_, r) =>
        if cid == (lookupDagAbsId? mainPairs r |>.getD 0) then remAbsShr r else iprop(emp)
      | none =>
        match mainPairs.find? (fun p => p.1 == aid) with
        | some (_, ρ) =>
          match pipePairs.find? (fun p => p.1 == cid) with
          | some (_, r_in) => outerChildEdgeShr ρ r_in
          | none =>
            match mainPairs.find? (fun p => p.1 == cid) with
            | some (_, r_long) => outlEdgeShr ρ r_long
            | none => iprop(emp)
        | none => ctx.remAbsShr aid cid
    consumers := fun aid =>
      match pipePairs.find? (fun p => p.1 == aid) with
      | some (_, r) => [lookupDagAbsId? mainPairs r |>.getD 0]
      | none =>
        match mainPairs.find? (fun p => p.1 == aid) with
        | some (_, ρ) =>
          ((nestedInner.filter (fun r_in => (outerOf r_in).contains ρ)).filterMap
            (lookupDagAbsId? pipePairs)) ++
          ((fd.regions.filter (fun r_long => (outlChildren r_long).contains ρ)).filterMap
            (lookupDagAbsId? mainPairs))
        | none => ctx.consumers aid
    edgeChildTys := fun aid cid =>
      match pipePairs.find? (fun p => p.1 == aid) with
      | some (_, r) =>
        if cid == (lookupDagAbsId? mainPairs r |>.getD 0) then fd.remSlotTysPanicFor r else []
      | none =>
        match mainPairs.find? (fun p => p.1 == aid) with
        | some (_, ρ) =>
          match pipePairs.find? (fun p => p.1 == cid) with
          | some (_, _) => []
          | none =>
            match mainPairs.find? (fun p => p.1 == cid) with
            | some (_, r_long) =>
              if (outlChildren r_long).contains ρ then fd.remEdgeSlotTysPanicFor ρ r_long else []
            | none => []
        | none => ctx.edgeChildTys aid cid
    loanChildSlot? := ctx.loanChildSlot? }

omit hlc [LLBC.Iris.LLBCGS hlc GF] in
theorem universalNestedCtxWF_callDagPanicCtxExt
    {ctx : NestedResCtx GF} (hWF : UniversalNestedCtxWF ctx)
    {resBor : LLBC.Loan → LLBC.Val → ShrList → IProp GF}
    (remAbs : RegionVar → List DataVal → IProp GF)
    (outerChildEdge outlEdge : RegionVar → RegionVar → List DataVal → IProp GF)
    (remAbsShr : RegionVar → IProp GF)
    (outerChildEdgeShr outlEdgeShr : RegionVar → RegionVar → IProp GF)
    (L : Loan → LLBC.Loan)
    (fd : FunDecl) (absIds pipeIds : List AbsId)
    (dirBorLoans nestEmpLoans : List Loan)
    (hresBor_dup : ∀ ℓ v shr, resBor ℓ v shr ⊢ resBor ℓ v shr ∗ resBor ℓ v shr) :
    UniversalNestedCtxWF (callDagPanicCtxExt ctx resBor remAbs outerChildEdge outlEdge
      remAbsShr outerChildEdgeShr outlEdgeShr L fd absIds pipeIds dirBorLoans nestEmpLoans) := by
  refine ⟨hWF.loanChildSlot_isChildOut, hWF.hresLoan_indep, hWF.hresLoan_dup, ?_⟩
  intro ℓ v shr
  dsimp only [callDagPanicCtxExt]
  by_cases hc : dirBorLoans.contains ℓ = Bool.true
  · simp only [hc, ↓reduceIte]; exact hresBor_dup (L ℓ) v shr
  · by_cases hn : nestEmpLoans.contains ℓ = Bool.true
    · simp only [hc, hn, Bool.false_eq_true, ↓reduceIte]
      iintro _; ipureintro; trivial
    · simp only [hc, hn, Bool.false_eq_true, ↓reduceIte]; exact hWF.hresBor_dup ℓ v shr

omit hlc [LLBC.Iris.LLBCGS hlc GF] in
private theorem find?_zip_fst_none_dp {α β : Type _} [BEq α] [LawfulBEq α] :
    ∀ {xs : List α} {ys : List β} {a : α},
      a ∉ xs → (xs.zip ys).find? (fun p => p.1 == a) = none
  | [], _, _, _ => rfl
  | x :: xs, ys, a, ha => by
    cases ys with
    | nil => rfl
    | cons y ys =>
      have hne : x ≠ a := fun h => ha (h ▸ .head _)
      simp only [List.zip_cons_cons, List.find?_cons, beq_false_of_ne hne]
      exact find?_zip_fst_none_dp fun hm => ha (.tail _ hm)

omit hlc [LLBC.Iris.LLBCGS hlc GF] in
theorem dag_panic_ctx_old
    {Ω₀ Ω_n : State} {args : List Operand} {argVals : List Val}
    {fd : FunDecl} {absIds pipeIds : List AbsId}
    {ctx : NestedResCtx GF}
    {resBor : LLBC.Loan → LLBC.Val → ShrList → IProp GF}
    {remAbs : RegionVar → List DataVal → IProp GF}
    {outerChildEdge outlEdge : RegionVar → RegionVar → List DataVal → IProp GF}
    {remAbsShr : RegionVar → IProp GF}
    {outerChildEdgeShr outlEdgeShr : RegionVar → RegionVar → IProp GF}
    {L : Loan → LLBC.Loan} {dirBorLoans nestEmpLoans : List Loan}
    (hΩ₀ : PartialStateWF Ω₀) (hwaits₀ : Ω₀.WaitsOnWF) (hpend₀ : Ω₀.PendingProjWF)
    (hargs : EvalArgs .llbcSharp Ω₀ args argVals Ω_n)
    (hfresh_ids : ∀ id ∈ absIds ++ pipeIds, Ω_n.FreshAbsId id)
    (hinBor_pos : ∀ ℓ ∈ dirBorLoans ++ nestEmpLoans, 1 ≤ (argVals.map (Val.countBorrowMut ℓ)).sum) :
    let ctx' := callDagPanicCtxExt ctx resBor remAbs outerChildEdge outlEdge
      remAbsShr outerChildEdgeShr outlEdgeShr L fd absIds pipeIds dirBorLoans nestEmpLoans
    ∀ A ∈ Ω_n.abs,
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
      (∀ pid ∈ A.waitsOn, ctx'.remAbsShr pid A.absId = ctx.remAbsShr pid A.absId) := by
  intro ctx' A hA
  have hold := dag_ctx_old (resBor := resBor) (resLoan := fun _ _ _ _ => iprop(emp))
    (remAbs := remAbs) (outerChildEdge := outerChildEdge) (outlEdge := outlEdge)
    (remAbsShr := remAbsShr) (outerChildEdgeShr := outerChildEdgeShr) (outlEdgeShr := outlEdgeShr)
    (L' := L) (fd := fd) (absIds := absIds) (pipeIds := pipeIds)
    (dirBorLoans := dirBorLoans) (nestEmpLoans := nestEmpLoans) (muts := [])
    (ctx := ctx) hΩ₀ hwaits₀ hpend₀ hargs hfresh_ids hinBor_pos (fun _ h => nomatch h) A hA
  have hwaits_n : Ω_n.WaitsOnWF := EvalArgs.preserves_waitsOnWF_nl hargs hwaits₀
  have hnot_aid : A.absId ∉ absIds ++ pipeIds := fun hm => hfresh_ids A.absId hm ⟨A, hA, rfl⟩
  have hec : ∀ aid, aid ∉ absIds ++ pipeIds → ∀ cid, ctx'.edgeChildTys aid cid = ctx.edgeChildTys aid cid := by
    intro aid hnot cid
    have hna : aid ∉ absIds := fun h => hnot (List.mem_append_left _ h)
    have hnp : aid ∉ pipeIds := fun h => hnot (List.mem_append_right _ h)
    dsimp only [ctx', callDagPanicCtxExt]
    rw [find?_zip_fst_none_dp hnp, find?_zip_fst_none_dp hna]
  exact ⟨hold.1, hold.2.1, (fun _ _ _ _ => rfl), (fun _ _ _ _ => ⟨rfl, rfl⟩),
    hold.2.2.2.2.1, hec A.absId hnot_aid,
    (fun pid hpid => hec pid (fun hm => by
      obtain ⟨B, hB, rfl⟩ := hwaits_n.targets_exist A hA pid hpid
      exact hfresh_ids B.absId hm ⟨B, hB, rfl⟩) A.absId),
    hold.2.2.2.2.2.2.2.1, hold.2.2.2.2.2.2.2.2.1,
    hold.2.2.2.2.2.2.2.2.2.1, hold.2.2.2.2.2.2.2.2.2.2⟩

omit hlc [LLBC.Iris.LLBCGS hlc GF] in
private theorem edgeOutTysFor_eq_nil_dp (A : RegionAbs) (cid : AbsId)
    (h : ∀ tys, (cid, tys) ∉ A.edgeOutTys) : A.edgeOutTysFor cid = [] := by
  dsimp only [RegionAbs.edgeOutTysFor]
  cases hf : A.edgeOutTys.find? (fun p => p.1 == cid) with
  | none => rfl
  | some p =>
    rcases p with ⟨c', tys⟩
    have hm := List.mem_of_find?_eq_some hf
    have hc : c' = cid :=
      beq_iff_eq.mp (@List.find?_some _ (fun (p : AbsId × _) => p.1 == cid) _ _ hf)
    exact False.elim (h tys (hc ▸ hm))

omit hlc [LLBC.Iris.LLBCGS hlc GF] in
private theorem zip_inj_fst_of_nodup_snd_dp {α β : Type _} :
    ∀ {xs : List α} {ys : List β} {a₁ a₂ : α} {b : β},
      ys.Nodup → (a₁, b) ∈ xs.zip ys → (a₂, b) ∈ xs.zip ys → a₁ = a₂
  | [], _, _, _, _, _, hm1, _ => nomatch hm1
  | _ :: _, [], _, _, _, _, hm1, _ => nomatch hm1
  | _ :: xs, _ :: ys, _, _, _, hndY, hm1, hm2 => by
    rw [List.nodup_cons] at hndY
    simp only [List.zip_cons_cons, List.mem_cons, Prod.mk.injEq] at hm1 hm2
    rcases hm1 with ⟨rfl, rfl⟩ | ht1 <;> rcases hm2 with ⟨rfl, hby⟩ | ht2
    · rfl
    · exact False.elim (hndY.1 (List.of_mem_zip ht2).2)
    · exact False.elim (hndY.1 (hby ▸ (List.of_mem_zip ht1).2))
    · exact zip_inj_fst_of_nodup_snd_dp hndY.2 ht1 ht2

omit hlc [LLBC.Iris.LLBCGS hlc GF] in
private theorem zip_inj_snd_of_nodup_fst_dp {α β : Type _} :
    ∀ {xs : List α} {ys : List β} {a : α} {b₁ b₂ : β},
      xs.Nodup → (a, b₁) ∈ xs.zip ys → (a, b₂) ∈ xs.zip ys → b₁ = b₂
  | [], _, _, _, _, _, hm1, _ => nomatch hm1
  | _ :: _, [], _, _, _, _, hm1, _ => nomatch hm1
  | _ :: xs, _ :: ys, _, _, _, hndX, hm1, hm2 => by
    rw [List.nodup_cons] at hndX
    simp only [List.zip_cons_cons, List.mem_cons, Prod.mk.injEq] at hm1 hm2
    rcases hm1 with ⟨rfl, rfl⟩ | ht1 <;> rcases hm2 with ⟨hax, rfl⟩ | ht2
    · rfl
    · exact False.elim (hndX.1 (List.of_mem_zip ht2).1)
    · exact False.elim (hndX.1 (hax ▸ (List.of_mem_zip ht1).1))
    · exact zip_inj_snd_of_nodup_fst_dp hndX.2 ht1 ht2

omit hlc [LLBC.Iris.LLBCGS hlc GF] in
theorem dag_panic_hdag_As
    {fd : FunDecl} {absIds pipeIds : List AbsId}
    {pipeVals : RegionVar → List Val} {pipeProjs : RegionVar → List AbsProj}
    {mainVals : RegionVar → List Val} {mainProjs : RegionVar → List AbsProj}
    {pipeChildTys : RegionVar → List DataTy}
    {outlEdgeTys : RegionVar → RegionVar → List DataTy}
    {noPureShr : Bool}
    {ctx : NestedResCtx GF}
    {resBor : LLBC.Loan → LLBC.Val → ShrList → IProp GF}
    {remAbs : RegionVar → List DataVal → IProp GF}
    {outerChildEdge outlEdge : RegionVar → RegionVar → List DataVal → IProp GF}
    {remAbsShr : RegionVar → IProp GF}
    {outerChildEdgeShr outlEdgeShr : RegionVar → RegionVar → IProp GF}
    {L : Loan → LLBC.Loan} {dirBorLoans nestEmpLoans : List Loan}
    (hndR : fd.regions.Nodup)
    (hsub : ∀ r ∈ fd.nestedInnerRegionsDag, r ∈ fd.regions)
    (hndNI : fd.nestedInnerRegionsDag.Nodup)
    (hlenA : absIds.length = fd.regions.length)
    (hlenP : pipeIds.length = fd.nestedInnerRegionsDag.length)
    (hnd_ids : (absIds ++ pipeIds).Nodup)
    (hfinds :
      (∀ r ∈ fd.regions,
        let aid_m := (lookupDagAbsId? (absIds.zip fd.regions) r).getD 0
        (pipeIds.zip fd.nestedInnerRegionsDag).find? (fun p => p.1 == aid_m) = none ∧
        (absIds.zip fd.regions).find? (fun p => p.1 == aid_m) = some (aid_m, r)) ∧
      (∀ r ∈ fd.nestedInnerRegionsDag,
        let aid_p := (lookupDagAbsId? (pipeIds.zip fd.nestedInnerRegionsDag) r).getD 0
        (pipeIds.zip fd.nestedInnerRegionsDag).find? (fun p => p.1 == aid_p) = some (aid_p, r) ∧
        (absIds.zip fd.regions).find? (fun p => p.1 == aid_p) = none))
    (hedge_panic :
      (buildDagAbsList fd.regions fd.nestedInnerRegionsDag absIds pipeIds
        (outerRegionsOfInnerDagTys (fd.params.map Prod.snd) fd.retTy) fd.outlives
        pipeVals pipeProjs mainVals mainProjs
        pipeChildTys (fun _ _ => []) outlEdgeTys noPureShr).map (fun A => A.edgeOutTys.map Prod.snd) =
      fd.callExpectedEdgeTysDagPanic) :
    let outerOf := outerRegionsOfInnerDagTys (fd.params.map Prod.snd) fd.retTy
    let As := buildDagAbsList fd.regions fd.nestedInnerRegionsDag absIds pipeIds
      outerOf fd.outlives pipeVals pipeProjs mainVals mainProjs
      pipeChildTys (fun _ _ => []) outlEdgeTys noPureShr
    let ctx' := callDagPanicCtxExt ctx resBor remAbs outerChildEdge outlEdge
      remAbsShr outerChildEdgeShr outlEdgeShr L fd absIds pipeIds dirBorLoans nestEmpLoans
    ∀ B ∈ As,
      (ctx'.consumers B.absId).Nodup ∧
      (∀ cid, cid ∈ ctx'.consumers B.absId ↔ ∃ C ∈ As, C.absId = cid ∧ B.absId ∈ C.waitsOn) ∧
      (∀ cid, ctx'.edgeChildTys B.absId cid = B.edgeOutTysFor cid) ∧
      ctx'.consumers B.absId = B.consumers := by
  intro outerOf As ctx' B hB
  have hndA : absIds.Nodup := (List.nodup_append.mp hnd_ids).1
  have hndP : pipeIds.Nodup := (List.nodup_append.mp hnd_ids).2.1
  have hdisj := (List.nodup_append.mp hnd_ids).2.2
  have ⟨hpipe_eq, houtl_eq⟩ := buildDagAbsList_edgeOutTys_eq_of_hedge_panic hlenA hlenP hedge_panic
  have hmatch := buildDagAbsList_consumers_match_waitsOn
    (outerOf := outerOf) (outlives := fd.outlives)
    (pipeVals := pipeVals) (pipeProjs := pipeProjs) (mainVals := mainVals) (mainProjs := mainProjs)
    (pipeChildTys := pipeChildTys) (outerEdgeTys := fun _ _ => []) (outlivesEdgeTys := outlEdgeTys)
    (noPureShr := noPureShr) hlenA hlenP hnd_ids hndR hndNI hsub
  have hcons_nd_B : B.consumers.Nodup := buildDagAbsList_consumers_nodup hlenA hlenP hnd_ids hndR hndNI hB
  have hcons_eq : ctx'.consumers B.absId = B.consumers := by
    rcases buildDagAbsList_mem_cases hB with ⟨r, _, hni, rfl⟩ | ⟨ρ, hρ, rfl⟩
    · have hfp := (hfinds.2 r hni).1
      dsimp only [ctx', callDagPanicCtxExt, RegionAbs.consumers]
      rw [hfp]; rfl
    · have hfm := hfinds.1 ρ hρ
      have hmap_nest :
          ((fd.nestedInnerRegionsDag.filter (fun r_in => (outerOf r_in).contains ρ)).filterMap
            (lookupDagAbsId? (pipeIds.zip fd.nestedInnerRegionsDag))) =
          ((fd.nestedInnerRegionsDag.filter (fun r_in => (outerOf r_in).contains ρ)).filterMap fun r_in =>
            (lookupDagAbsId? (pipeIds.zip fd.nestedInnerRegionsDag) r_in).map fun id_pipe =>
              (id_pipe, ([] : List DataTy))).map Prod.fst := by
        induction (fd.nestedInnerRegionsDag.filter (fun r_in => (outerOf r_in).contains ρ)) with
        | nil => rfl
        | cons x xs ih =>
          dsimp only [List.filterMap_cons]
          cases lookupDagAbsId? (pipeIds.zip fd.nestedInnerRegionsDag) x <;> simp [ih]
      have hmap_outl :
          ((fd.regions.filter (fun r_long =>
            (outlivesChildrenFor fd.regions fd.nestedInnerRegionsDag outerOf fd.outlives r_long).contains ρ)).filterMap
            (lookupDagAbsId? (absIds.zip fd.regions))) =
          ((fd.regions.filter (fun r_long =>
            (outlivesChildrenFor fd.regions fd.nestedInnerRegionsDag outerOf fd.outlives r_long).contains ρ)).filterMap
            fun r_long => (lookupDagAbsId? (absIds.zip fd.regions) r_long).map fun id_long =>
              (id_long, outlEdgeTys ρ r_long)).map Prod.fst := by
        induction (fd.regions.filter (fun r_long =>
            (outlivesChildrenFor fd.regions fd.nestedInnerRegionsDag outerOf fd.outlives r_long).contains ρ)) with
        | nil => rfl
        | cons x xs ih =>
          dsimp only [List.filterMap_cons]
          cases lookupDagAbsId? (absIds.zip fd.regions) x <;> simp [ih]
      dsimp only [ctx', callDagPanicCtxExt, RegionAbs.consumers]
      rw [hfm.1, hfm.2, List.map_append, ← hmap_nest, ← hmap_outl]
  have hcons_iff : ∀ cid, cid ∈ ctx'.consumers B.absId ↔ ∃ C ∈ As, C.absId = cid ∧ B.absId ∈ C.waitsOn := by
    intro cid; rw [hcons_eq]
    constructor
    · intro hcid; exact hmatch.1 B hB cid hcid
    · rintro ⟨C, hC, rfl, hCw⟩
      obtain ⟨P, hP, hPid, hmem⟩ := hmatch.2.1 C hC B.absId hCw
      have heq := buildDagAbsList_eq_of_absId hlenA hlenP hnd_ids hndR hndNI hsub hB hP hPid.symm
      exact heq ▸ hmem
  have hedge_eq : ∀ cid, ctx'.edgeChildTys B.absId cid = B.edgeOutTysFor cid := by
    intro cid
    rcases buildDagAbsList_mem_cases hB with ⟨r, hr, hni, hBeq⟩ | ⟨ρ, hρ, hBeq⟩
    · have hid_B : B.absId = (lookupDagAbsId? (pipeIds.zip fd.nestedInnerRegionsDag) r).getD 0 := by rw [hBeq]
      have hfp := (hfinds.2 r hni).1
      have hpipe_et := buildDagAbsList_edgeOutTysFor_pipe hlenA hlenP hnd_ids hndR hndNI hsub hr hni hB hid_B
      dsimp only [ctx', callDagPanicCtxExt]
      rw [← hid_B] at hfp; rw [hfp]
      by_cases hcid : cid = (lookupDagAbsId? (absIds.zip fd.regions) r).getD 0
      · subst hcid; simp [hpipe_et.1, hpipe_eq r hni]
      · simp [beq_false_of_ne hcid, hpipe_et.2 cid hcid]
    · have hid_B : B.absId = (lookupDagAbsId? (absIds.zip fd.regions) ρ).getD 0 := by rw [hBeq]
      have hfm := hfinds.1 ρ hρ
      rw [← hid_B] at hfm
      dsimp only [ctx', callDagPanicCtxExt]
      rw [hfm.1, hfm.2]
      dsimp only
      cases hfp_cid : (pipeIds.zip fd.nestedInnerRegionsDag).find? (fun p => p.1 == cid) with
      | some p_in =>
        rcases p_in with ⟨id_p', r_in⟩
        have hmem_zip := List.mem_of_find?_eq_some hfp_cid
        have heq_id : id_p' = cid :=
          beq_iff_eq.mp (@List.find?_some _ (fun (p : AbsId × _) => p.1 == cid) _ _ hfp_cid)
        rw [heq_id] at hmem_zip
        have hr_in : r_in ∈ fd.nestedInnerRegionsDag := (List.of_mem_zip hmem_zip).2
        have hcid_p : cid ∈ pipeIds := (List.of_mem_zip hmem_zip).1
        by_cases hout : (outerOf r_in).contains ρ = Bool.true
        · have hout_mem := List.contains_iff_mem.mp hout
          have het := buildDagAbsList_edgeOutTysFor_outer_to_pipe hlenA hlenP hnd_ids hndR hndNI hsub
            hρ hr_in hout_mem hB hid_B
          have hlk_eq : (lookupDagAbsId? (pipeIds.zip fd.nestedInnerRegionsDag) r_in).getD 0 = cid :=
            zip_inj_fst_of_nodup_snd_dp hndNI (List.mem_of_find?_eq_some (hfinds.2 r_in hr_in).1) hmem_zip
          rw [hlk_eq] at het; exact het.symm
        · symm; apply edgeOutTysFor_eq_nil_dp; intro tys hmem
          rw [hBeq] at hmem; dsimp only at hmem
          rcases List.mem_append.mp hmem with h1 | h2
          · obtain ⟨r', hr'_f, hmp⟩ := List.mem_filterMap.mp h1
            cases hlk' : lookupDagAbsId? (pipeIds.zip fd.nestedInnerRegionsDag) r' with
            | none => simp [hlk'] at hmp
            | some id' =>
              simp only [hlk', Option.map_some, Option.some.injEq, Prod.mk.injEq] at hmp
              obtain ⟨k, _, hkr, hka⟩ := (lookupDagAbsId?_some_iff hlenP hndNI).mp hlk'
              have hmem_k : (cid, r') ∈ pipeIds.zip fd.nestedInnerRegionsDag := by
                have hk_lt : k < (pipeIds.zip fd.nestedInnerRegionsDag).length := by
                  rw [List.length_zip, hlenP, Nat.min_self]; omega
                have hge : (pipeIds.zip fd.nestedInnerRegionsDag)[k]'hk_lt = (cid, r') := by
                  simp [List.getElem_zip, hka, hkr, hmp.1]
                exact hge ▸ List.getElem_mem hk_lt
              have hreq := zip_inj_snd_of_nodup_fst_dp hndP hmem_k hmem_zip
              subst hreq; exact hout (List.mem_filter.mp hr'_f).2
          · obtain ⟨rl, _, hmp⟩ := List.mem_filterMap.mp h2
            cases hlk' : lookupDagAbsId? (absIds.zip fd.regions) rl with
            | none => simp [hlk'] at hmp
            | some id' =>
              simp only [hlk', Option.map_some, Option.some.injEq, Prod.mk.injEq] at hmp
              obtain ⟨k, _, _, hka⟩ := (lookupDagAbsId?_some_iff hlenA hndR).mp hlk'
              exact hdisj cid (hmp.1 ▸ hka ▸ List.getElem_mem (by omega)) cid hcid_p rfl
      | none =>
        cases hfm_cid : (absIds.zip fd.regions).find? (fun p => p.1 == cid) with
        | some p_l =>
          rcases p_l with ⟨id_l', r_long⟩
          have hmem_zip := List.mem_of_find?_eq_some hfm_cid
          have heq_id : id_l' = cid :=
            beq_iff_eq.mp (@List.find?_some _ (fun (p : AbsId × _) => p.1 == cid) _ _ hfm_cid)
          rw [heq_id] at hmem_zip
          have hr_long : r_long ∈ fd.regions := (List.of_mem_zip hmem_zip).2
          have hcid_a : cid ∈ absIds := (List.of_mem_zip hmem_zip).1
          by_cases houtl : (outlivesChildrenFor fd.regions fd.nestedInnerRegionsDag outerOf fd.outlives r_long).contains ρ = Bool.true
          · dsimp only [outerOf] at houtl ⊢
            simp only [houtl, ↓reduceIte]
            have houtl_mem := List.contains_iff_mem.mp houtl
            have het := buildDagAbsList_edgeOutTysFor_outl hlenA hlenP hnd_ids hndR hndNI hsub
              hρ hr_long houtl_mem hB hid_B
            have hlk_eq : (lookupDagAbsId? (absIds.zip fd.regions) r_long).getD 0 = cid :=
              zip_inj_fst_of_nodup_snd_dp hndR (List.mem_of_find?_eq_some (hfinds.1 r_long hr_long).2) hmem_zip
            rw [hlk_eq] at het
            exact (houtl_eq ρ hρ r_long hr_long houtl_mem).symm.trans het.symm
          · have houtl_f : (outlivesChildrenFor fd.regions fd.nestedInnerRegionsDag outerOf fd.outlives r_long).contains ρ = Bool.false :=
              Bool.eq_false_iff.mpr houtl
            dsimp only [outerOf] at houtl_f ⊢
            simp only [houtl_f, Bool.false_eq_true, ↓reduceIte]
            symm; apply edgeOutTysFor_eq_nil_dp; intro tys hmem
            rw [hBeq] at hmem; dsimp only at hmem
            rcases List.mem_append.mp hmem with h1 | h2
            · obtain ⟨r', _, hmp⟩ := List.mem_filterMap.mp h1
              cases hlk' : lookupDagAbsId? (pipeIds.zip fd.nestedInnerRegionsDag) r' with
              | none => simp [hlk'] at hmp
              | some id' =>
                simp only [hlk', Option.map_some, Option.some.injEq, Prod.mk.injEq] at hmp
                obtain ⟨k, _, _, hka⟩ := (lookupDagAbsId?_some_iff hlenP hndNI).mp hlk'
                exact hdisj cid hcid_a cid (hmp.1 ▸ hka ▸ List.getElem_mem (by omega)) rfl
            · obtain ⟨rl, hrl_f, hmp⟩ := List.mem_filterMap.mp h2
              cases hlk' : lookupDagAbsId? (absIds.zip fd.regions) rl with
              | none => simp [hlk'] at hmp
              | some id' =>
                simp only [hlk', Option.map_some, Option.some.injEq, Prod.mk.injEq] at hmp
                obtain ⟨k, _, hkr, hka⟩ := (lookupDagAbsId?_some_iff hlenA hndR).mp hlk'
                have hmem_k : (cid, rl) ∈ absIds.zip fd.regions := by
                  have hk_lt : k < (absIds.zip fd.regions).length := by
                    rw [List.length_zip, hlenA, Nat.min_self]; omega
                  have hge : (absIds.zip fd.regions)[k]'hk_lt = (cid, rl) := by
                    simp [List.getElem_zip, hka, hkr, hmp.1]
                  exact hge ▸ List.getElem_mem hk_lt
                have hreq := zip_inj_snd_of_nodup_fst_dp hndA hmem_k hmem_zip
                subst hreq; exact houtl (List.mem_filter.mp hrl_f).2
        | none =>
          symm; apply edgeOutTysFor_eq_nil_dp; intro tys hmem
          rw [hBeq] at hmem; dsimp only at hmem
          rcases List.mem_append.mp hmem with h1 | h2
          · obtain ⟨r', _, hmp⟩ := List.mem_filterMap.mp h1
            cases hlk' : lookupDagAbsId? (pipeIds.zip fd.nestedInnerRegionsDag) r' with
            | none => simp [hlk'] at hmp
            | some id' =>
              simp only [hlk', Option.map_some, Option.some.injEq, Prod.mk.injEq] at hmp
              obtain ⟨k, _, hkr, hka⟩ := (lookupDagAbsId?_some_iff hlenP hndNI).mp hlk'
              have hmem_k : (cid, r') ∈ pipeIds.zip fd.nestedInnerRegionsDag := by
                have hk_lt : k < (pipeIds.zip fd.nestedInnerRegionsDag).length := by
                  rw [List.length_zip, hlenP, Nat.min_self]; omega
                have hge : (pipeIds.zip fd.nestedInnerRegionsDag)[k]'hk_lt = (cid, r') := by
                  simp [List.getElem_zip, hka, hkr, hmp.1]
                exact hge ▸ List.getElem_mem hk_lt
              have := List.find?_eq_none.mp hfp_cid (cid, r') hmem_k
              simp at this
          · obtain ⟨rl, _, hmp⟩ := List.mem_filterMap.mp h2
            cases hlk' : lookupDagAbsId? (absIds.zip fd.regions) rl with
            | none => simp [hlk'] at hmp
            | some id' =>
              simp only [hlk', Option.map_some, Option.some.injEq, Prod.mk.injEq] at hmp
              obtain ⟨k, _, hkr, hka⟩ := (lookupDagAbsId?_some_iff hlenA hndR).mp hlk'
              have hmem_k : (cid, rl) ∈ absIds.zip fd.regions := by
                have hk_lt : k < (absIds.zip fd.regions).length := by
                  rw [List.length_zip, hlenA, Nat.min_self]; omega
                have hge : (absIds.zip fd.regions)[k]'hk_lt = (cid, rl) := by
                  simp [List.getElem_zip, hka, hkr, hmp.1]
                exact hge ▸ List.getElem_mem hk_lt
              have := List.find?_eq_none.mp hfm_cid (cid, rl) hmem_k
              simp at this
  exact ⟨hcons_eq ▸ hcons_nd_B, hcons_iff, hedge_eq, hcons_eq⟩

def dagPipePanicAbs (fd : FunDecl) (absIds pipeIds : List AbsId)
    (P_in : RegionVar → List AbsProj) (pipeChildTys : RegionVar → List DataTy)
    (noPureShr : Bool) (r : RegionVar) : RegionAbs :=
  let nestedInner := fd.nestedInnerRegionsDag
  let mainPairs := absIds.zip fd.regions
  let pipePairs := pipeIds.zip nestedInner
  let id_pipe := (lookupDagAbsId? pipePairs r).getD 0
  let id_main := (lookupDagAbsId? mainPairs r).getD 0
  let pipeWaits := ((outerRegionsOfInnerDagTys (fd.params.map Prod.snd) fd.retTy r).filter
    (fun ρ' => fd.regions.contains ρ')).filterMap (lookupDagAbsId? mainPairs)
  { absId := id_pipe, regions := [r], vals := [], projs := P_in r,
    waitsOn := pipeWaits, edgeOutTys := [(id_main, pipeChildTys r)], noPureShr := noPureShr }

def dagMainPanicAbs (fd : FunDecl) (absIds pipeIds : List AbsId)
    (A_in : RegionVar → List Val × List AbsProj)
    (outlEdgeTys : RegionVar → RegionVar → List DataTy)
    (noPureShr : Bool) (r : RegionVar) : RegionAbs :=
  let nestedInner := fd.nestedInnerRegionsDag
  let outerOf := outerRegionsOfInnerDagTys (fd.params.map Prod.snd) fd.retTy
  let outlChildren := outlivesChildrenFor fd.regions nestedInner outerOf fd.outlives
  let mainPairs := absIds.zip fd.regions
  let pipePairs := pipeIds.zip nestedInner
  let id_main := (lookupDagAbsId? mainPairs r).getD 0
  let id_pipe := (lookupDagAbsId? pipePairs r).getD 0
  let mainWaitsOutl := (outlChildren r).filterMap (lookupDagAbsId? mainPairs)
  let nestEdgesOut := (nestedInner.filter (fun r_in => (outerOf r_in).contains r)).filterMap
    fun r_in => (lookupDagAbsId? pipePairs r_in).map fun id_p => (id_p, ([] : List DataTy))
  let outlEdgesOut := (fd.regions.filter (fun r_long => (outlChildren r_long).contains r)).filterMap
    fun r_long => (lookupDagAbsId? mainPairs r_long).map fun id_long => (id_long, outlEdgeTys r r_long)
  { absId := id_main, regions := [r], vals := (A_in r).1,
    projs := (A_in r).2,
    waitsOn := if nestedInner.contains r then id_pipe :: mainWaitsOutl else mainWaitsOutl,
    edgeOutTys := nestEdgesOut ++ outlEdgesOut, noPureShr := noPureShr }

end DagPanicCtxAndAbs

end LeanDev.LLBCSharp.IrisWP
