import LeanDev.LLBCSharp.Generic.SubstGInstSigFanout

/-!
# Multi-Region Fan-Out Substitution for `GInstSig` — Top Companion (`Generic/SubstGInstSigFanoutTop.lean`)

Stage 3b-3 Wave 2 Track 2C continuation of `Generic/SubstGInstSigFanout.lean`:
1. `CallJudgments`: `WellTypedArgGen` → `WellTypedArgDag`, `ProjInputGen` → `ProjInputDag`,
   `ProjOutputGen` → `ProjOutputDag`, and DAG-to-flat bridges (`ProjInputsDag` → `ProjInputs`,
   `ProjOutputDag` → `ProjOutput`).
2. `DagShape`: `collectNestedOuterRegionsDag_subst_eq`, `wellShapedDagSig_subst_multi`,
   `nestedArgMutOrderOkDag_subst_multi`.
3. `TopLowering`: `buildCallAbsList` lowering with `applyNoPureShrFloor`, `gInstSig_substFanout`,
   and `gInstSig_erasedAbsEmptyVals_fanout`.
-/

namespace LeanDev.LLBCSharp.Generic

open LeanDev.LLBCSharp

namespace SubstGInstSigFanout

section CallJudgments

/-- Check that every bare `.tvar α` outside `&mut (.tvar α)` instantiates to a type whose
    borrows (if any) have `isSymProjHeadDag = true`. -/
def tvarSymProjOk (tps : List TyParamDecl) (θ : TySubst) : GTy → Bool
  | .bool | .int | .unit | .rawPtr _ | .adt _ => true
  | .pair τ₀ τ₁ | .sum τ₀ τ₁ => tvarSymProjOk tps θ τ₀ && tvarSymProjOk tps θ τ₁
  | .ref _ τ | .unsafeCell τ => tvarSymProjOk tps θ τ
  | .refMut _ (.tvar _) => true
  | .refMut _ τ => tvarSymProjOk tps θ τ
  | .tvar α =>
    match tps.find? (fun tp => tp.id == α) with
    | some tp =>
      tp.noBorrows ||
      let τs := LLBCSharp.toSymbolicTy (θ tp.id)
      !τs.hasBorrows || τs.isSymProjHeadDag
    | none => true

theorem tvarSymProjOk_isSymProjHeadDag {tps : List TyParamDecl} {fnRegs : List LLBC.RegionVar}
    {θ : TySubst} (hval : ValidTySubstMulti tps fnRegs θ) :
    ∀ (τ : GTy),
      τ.nestedMutShapeOkGen tps = true →
      τ.isSymProjHeadGen = true ∨ (∃ α, τ = .tvar α) →
      tvarSymProjOk tps θ τ = true →
      (substGTySym θ τ).hasBorrows = true →
      (substGTySym θ τ).isSymProjHeadDag = true
  | .adt _, _, _, _, _ => rfl
  | .sum _ _, _, _, _, _ => rfl
  | .tvar α, hsh, _, hok, hb => by
    dsimp only [GTy.nestedMutShapeOkGen] at hsh
    dsimp only [tvarSymProjOk] at hok
    cases hf : tps.find? (·.id == α) with
    | none => simp [hf] at hsh
    | some tp =>
      rw [hf] at hok
      have hmem := List.mem_of_find?_eq_some hf
      have heq : tp.id = α := beq_iff_eq.mp (List.find?_some (p := fun tp : TyParamDecl => tp.id == α) hf)
      have hv := hval tp hmem
      cases hnb : tp.noBorrows
      · simp only [hnb, Bool.false_or, Bool.or_eq_true, Bool.not_eq_true'] at hok
        rcases hok with hno | hhd
        · exfalso; simp only [substGTySym, substGTy, ← heq, hno] at hb; cases hb
        · simpa [substGTySym, substGTy, ← heq] using hhd
      · exfalso
        have hfb := hv.2.2.2.2.2.2.2.2.1 hnb
        simp only [substGTySym, substGTy, ← heq, hfb] at hb; cases hb
  | .bool, _, h, _, _ | .int, _, h, _, _ | .unit, _, h, _, _ | .rawPtr _, _, h, _, _
  | .pair _ _, _, h, _, _ | .ref _ _, _, h, _, _ | .refMut _ _, _, h, _, _ | .unsafeCell _, _, h, _, _ => by
    rcases h with h | ⟨_, h⟩ <;> simp [GTy.isSymProjHeadGen] at h <;> cases h

theorem symProjHeadDag_eq_symProjHead :
    ∀ (τ : LLBCSharp.Ty), τ.isSymProjHeadDag = τ.isSymProjHead
  | .bool | .int | .unit | .rawPtr _ | .pair _ _ | .sum _ _
  | .ref _ _ | .refMut _ _ | .unsafeCell _ | .adt _ => rfl

def noDeepAdtShrGenAt : Nat → GTy → Bool
  | 0, .pair τ₀ τ₁ | 0, .sum τ₀ τ₁ => noDeepAdtShrGenAt 0 τ₀ && noDeepAdtShrGenAt 0 τ₁
  | 0, .refMut _ τ => noDeepAdtShrGenAt 1 τ
  | 0, _ => true
  | 1, .pair τ₀ τ₁ | 1, .sum τ₀ τ₁ => noDeepAdtShrGenAt 1 τ₀ && noDeepAdtShrGenAt 1 τ₁
  | 1, .refMut _ τ => noDeepAdtShrGenAt 2 τ
  | 1, _ => true
  | _ + 2, .pair τ₀ τ₁ | _ + 2, .sum τ₀ τ₁ => noDeepAdtShrGenAt 2 τ₀ && noDeepAdtShrGenAt 2 τ₁
  | _ + 2, .refMut _ τ => noDeepAdtShrGenAt 2 τ
  | _ + 2, .adt s => s.regionBackModels.all Option.isSome
  | _ + 2, _ => true

private def concreteNoDeepAt : Nat → LLBCSharp.Ty → Bool
  | 0, τ => τ.noDeepAdtShr
  | 1, τ => τ.noDeepAdtShrInRefMut
  | _ + 2, τ => τ.noAdtShrRegion

private theorem concreteNoDeepAt_refMut (k : Nat) (ρ : LLBC.RegionVar) (τ : LLBCSharp.Ty) :
    concreteNoDeepAt k (.refMut ρ τ) = concreteNoDeepAt (k + 1) τ := by
  cases k with
  | zero => rfl
  | succ k' => cases k' <;> rfl

private theorem noAdtShrRegion_imp_noDeepInRefMut :
    ∀ {τ : LLBCSharp.Ty}, τ.noAdtShrRegion = true → τ.noDeepAdtShrInRefMut = true
  | .bool, _ | .int, _ | .unit, _ | .rawPtr _, _ | .unsafeCell _, _ | .ref _ _, _ | .adt _, _ => rfl
  | .pair _ _, h | .sum _ _, h => by
    simp only [LLBCSharp.Ty.noAdtShrRegion, Bool.and_eq_true] at h
    simp [LLBCSharp.Ty.noDeepAdtShrInRefMut, noAdtShrRegion_imp_noDeepInRefMut h.1,
      noAdtShrRegion_imp_noDeepInRefMut h.2]
  | .refMut _ _, h => by simpa [LLBCSharp.Ty.noAdtShrRegion, LLBCSharp.Ty.noDeepAdtShrInRefMut] using h

private theorem noDeepAdtShrInRefMut_imp_noDeepAdtShr :
    ∀ {τ : LLBCSharp.Ty}, τ.noDeepAdtShrInRefMut = true → τ.noDeepAdtShr = true
  | .bool, _ | .int, _ | .unit, _ | .rawPtr _, _ | .unsafeCell _, _ | .ref _ _, _ | .adt _, _ => rfl
  | .pair _ _, h | .sum _ _, h => by
    simp only [LLBCSharp.Ty.noDeepAdtShrInRefMut, Bool.and_eq_true] at h
    simp [LLBCSharp.Ty.noDeepAdtShr, noDeepAdtShrInRefMut_imp_noDeepAdtShr h.1,
      noDeepAdtShrInRefMut_imp_noDeepAdtShr h.2]
  | .refMut _ _, h => by
    dsimp only [LLBCSharp.Ty.noDeepAdtShrInRefMut] at h
    dsimp only [LLBCSharp.Ty.noDeepAdtShr]
    exact noAdtShrRegion_imp_noDeepInRefMut h

theorem substGTySym_noDeepAdtShr_multi {tps : List TyParamDecl} {θ : TySubst}
    (hdeep : ∀ tp ∈ tps, (LLBCSharp.toSymbolicTy (θ tp.id)).noAdtShrRegion = true) :
    ∀ (k : Nat) (τ : GTy),
      τ.nestedMutShapeOkGen tps = true →
      noDeepAdtShrGenAt k τ = true →
      concreteNoDeepAt k (substGTySym θ τ) = true
  | k, .bool, _, _ | k, .int, _, _ | k, .unit, _, _ | k, .rawPtr _, _, _ => by
    rcases k with _ | _ | _ <;> rfl
  | k, .unsafeCell _, _, _ | k, .ref _ _, _, _ => by
    rcases k with _ | _ | _ <;> simp [concreteNoDeepAt, substGTySym_unsafeCell, substGTySym_ref,
      LLBCSharp.Ty.noDeepAdtShr, LLBCSharp.Ty.noDeepAdtShrInRefMut, LLBCSharp.Ty.noAdtShrRegion]
  | k, .pair τ₀ τ₁, hsh, hnd | k, .sum τ₀ τ₁, hsh, hnd => by
    simp only [GTy.nestedMutShapeOkGen, Bool.and_eq_true] at hsh
    rcases k with _ | _ | _ <;>
    · simp only [noDeepAdtShrGenAt, Bool.and_eq_true] at hnd
      simp only [concreteNoDeepAt, substGTySym_pair, substGTySym_sum,
        LLBCSharp.Ty.noDeepAdtShr, LLBCSharp.Ty.noDeepAdtShrInRefMut, LLBCSharp.Ty.noAdtShrRegion,
        Bool.and_eq_true]
      exact ⟨substGTySym_noDeepAdtShr_multi hdeep _ τ₀ hsh.1 hnd.1,
        substGTySym_noDeepAdtShr_multi hdeep _ τ₁ hsh.2 hnd.2⟩
  | k, .refMut ρ τ, hsh, hnd => by
    dsimp only [GTy.nestedMutShapeOkGen] at hsh
    rw [substGTySym_refMut, concreteNoDeepAt_refMut]
    rcases k with _ | _ | k'
    · exact substGTySym_noDeepAdtShr_multi hdeep 1 τ hsh hnd
    · exact substGTySym_noDeepAdtShr_multi hdeep 2 τ hsh hnd
    · exact substGTySym_noDeepAdtShr_multi hdeep 2 τ hsh hnd
  | k, .adt s, _, hnd => by
    rcases k with _ | _ | _
    · rfl
    · rfl
    · simp only [noDeepAdtShrGenAt, List.all_eq_true] at hnd
      rcases s with ⟨nm, args, szm1, m, fr, se, sy, cp, rs, bms⟩
      simpa [concreteNoDeepAt, substGTySym, substGTy, substGAdtSpec, LLBCSharp.toSymbolicTy,
        LLBCSharp.Ty.noAdtShrRegion, LLBC.AdtSpec.regionBackModels, GAdtSpec.regionBackModels] using hnd
  | k, .tvar α, hsh, _ => by
    dsimp only [GTy.nestedMutShapeOkGen] at hsh
    cases hf : tps.find? (·.id == α) with
    | none => simp [hf] at hsh
    | some tp =>
      obtain ⟨hmem, rfl⟩ := find_tvar_mem_eq hf
      have ha := hdeep tp hmem
      rcases k with _ | _ | _
      · exact noDeepAdtShrInRefMut_imp_noDeepAdtShr (noAdtShrRegion_imp_noDeepInRefMut ha)
      · exact noAdtShrRegion_imp_noDeepInRefMut ha
      · exact ha

theorem substGVal_ty_of_isPlain {tps : List TyParamDecl} (loanOf : LLBCSharp.SymId → LLBC.Loan) (θ : TySubst) :
    ∀ (v : GVal), v.isPlain tps = true → (substGValWith false loanOf θ v).ty = substGTySym θ v.ty
  | .lit l, _ => by cases l <;> rfl
  | .unit, _ | .sym _ _, _ => rfl
  | .pair v₀ v₁, h => by
    simp only [GVal.isPlain, Bool.and_eq_true] at h
    dsimp only [substGValWith, GVal.ty, LLBCSharp.Val.ty]
    rw [substGTySym_pair]
    erw [substGVal_ty_of_isPlain loanOf θ v₀ h.1, substGVal_ty_of_isPlain loanOf θ v₁ h.2]
  | .left v _, h => by
    simp only [GVal.isPlain] at h
    dsimp only [substGValWith, GVal.ty, LLBCSharp.Val.ty]
    rw [substGTySym_sum]
    erw [substGVal_ty_of_isPlain loanOf θ v h]
  | .right _ v, h => by
    simp only [GVal.isPlain] at h
    dsimp only [substGValWith, GVal.ty, LLBCSharp.Val.ty]
    rw [substGTySym_sum]
    erw [substGVal_ty_of_isPlain loanOf θ v h]
  | .bot _, h | .ignored _, h | .symB _ _, h | .borrowMut _ _, h | .loanMut _ _, h
  | .borrowShr _ _, h | .loanShr _ _, h | .resBorrowMut _ _, h => by cases h

theorem isPlainVal_imp_hasNoBorrows :
    ∀ (v : LLBCSharp.Val), v.isPlainVal = true → v.hasNoBorrows = true
  | .lit _, _ | .rawPtr _ _ _, _ | .sym _ _, _ => rfl
  | .pair v₀ v₁, h => by
    simp only [LLBCSharp.Val.isPlainVal, Bool.and_eq_true] at h
    simp [LLBCSharp.Val.hasNoBorrows, isPlainVal_imp_hasNoBorrows v₀ h.1,
      isPlainVal_imp_hasNoBorrows v₁ h.2]
  | .left v _, h | .right v _, h => isPlainVal_imp_hasNoBorrows v h
  | .bot _, h | .ignored _, h | .symB _ _, h | .borrowMut _ _, h | .loanMut _ _, h
  | .borrowShr _ _, h | .loanShr _ _, h | .borrowRes _ _, h => by cases h

private theorem wellTypedArgDag_hasBorrows_false_plain {Ωc : LLBCSharp.State}
    {regs : List LLBC.RegionVar} :
    ∀ {allowAny : Bool} {v : LLBCSharp.Val} {τ : LLBCSharp.Ty},
      LLBCSharp.WellTypedArgDag Ωc regs allowAny v τ → τ.hasBorrows = false →
      τ.noRawPtrRegions = true →
      v.isPlainVal = true ∧ v.sizeof = τ.sizeof ∧ v.ty = τ
  | _, _, _, .symbolic _ hpl hsz hty, _, _ => ⟨hpl, hsz, hty⟩
  | _, _, _, .pair h₀ h₁, hb, hnr => by
    simp only [LLBCSharp.Ty.hasBorrows, Bool.or_eq_false_iff] at hb
    simp only [LLBCSharp.Ty.noRawPtrRegions, Bool.and_eq_true] at hnr
    have p₀ := wellTypedArgDag_hasBorrows_false_plain h₀ hb.1 hnr.1
    have p₁ := wellTypedArgDag_hasBorrows_false_plain h₁ hb.2 hnr.2
    exact ⟨by simp [LLBCSharp.Val.isPlainVal, p₀.1, p₁.1],
      by simp [LLBCSharp.Val.sizeof, LLBCSharp.Ty.sizeof, p₀.2.1, p₁.2.1],
      by simp [LLBCSharp.Val.ty, p₀.2.2, p₁.2.2]⟩
  | _, _, _, .sumLeft (τ₁' := τ₁') hinner heq₁, hb, hnr => by
    simp only [LLBCSharp.Ty.hasBorrows, Bool.or_eq_false_iff] at hb
    simp only [LLBCSharp.Ty.noRawPtrRegions, Bool.and_eq_true] at hnr
    have p := wellTypedArgDag_hasBorrows_false_plain hinner hb.1 hnr.1
    have h1 := eq_of_eqUpToRegions_of_hasBorrows_false heq₁ hb.2 hnr.2
    subst h1
    exact ⟨p.1, by simp [LLBCSharp.Val.sizeof, LLBCSharp.Ty.sizeof, p.2.1],
      by simp [LLBCSharp.Val.ty, p.2.2]⟩
  | _, _, _, .sumRight (τ₀' := τ₀') hinner heq₀, hb, hnr => by
    simp only [LLBCSharp.Ty.hasBorrows, Bool.or_eq_false_iff] at hb
    simp only [LLBCSharp.Ty.noRawPtrRegions, Bool.and_eq_true] at hnr
    have p := wellTypedArgDag_hasBorrows_false_plain hinner hb.2 hnr.2
    have h0 := eq_of_eqUpToRegions_of_hasBorrows_false heq₀ hb.1 hnr.1
    subst h0
    exact ⟨p.1, by simp [LLBCSharp.Val.sizeof, LLBCSharp.Ty.sizeof, p.2.1],
      by simp [LLBCSharp.Val.ty, p.2.2]⟩
  | _, _, _, .shared _ _ _ _ _ _, hb, _ | _, _, _, .sharedOpaque _ _ _ _ _ _ _ _, hb, _
  | _, _, _, .sharedNested _ _ _ _ _ _, hb, _ | _, _, _, .mut _ _ _ _ _, hb, _
  | _, _, _, .mutNested _ _ _ _ _, hb, _ => by simp [LLBCSharp.Ty.hasBorrows] at hb
  | _, _, _, .symProj hbor _ _ _ _ _ _, hb, _ | _, _, _, .symProjInner hbor _ _ _ _ _, hb, _ => by
    rw [hbor] at hb; cases hb

private theorem uniqueAbsIn_of_all {Ω : GState} (huniq : ∀ aid, Ω.UniqueAbsAt aid) (h : GHole) :
    h.UniqueAbsIn Ω := by
  dsimp only [GHole.UniqueAbsIn]
  cases h.absId? with
  | none => exact trivial
  | some aid => exact huniq aid

theorem wellTypedArgGen_substDagFanout {tps : List TyParamDecl} {fnRegs : List LLBC.RegionVar}
    {θ : TySubst} (hval : ValidTySubstMulti tps fnRegs θ)
    (himp : ∀ tp ∈ tps, tp.noBorrows = false → ∃ r_tp, tp.implicitRegion = some r_tp)
    (himp_none : ∀ tp ∈ tps, tp.noBorrows = true → tp.implicitRegion = none)
    (himp_uniq : ∀ tp ∈ tps, ∀ tp' ∈ tps, tp'.id ≠ tp.id →
      tp.implicitRegion.isSome → tp'.implicitRegion ≠ tp.implicitRegion)
    {Ω : GState} (her : ErasedAbsEmptyVals tps θ Ω) (huniq : ∀ aid, Ω.UniqueAbsAt aid)
    {regions : List LLBC.RegionVar} :
    ∀ {allowAny : Bool} {v : GVal} {τ : GTy},
      WellTypedArgGen tps Ω regions allowAny v τ →
      τ.nestedMutShapeOkGen tps = true →
      τ.noRawPtrRegionsOf tps = true →
      (∀ ρ ∈ τ.allExplicitRegions, ExplicitRegScoped tps θ ρ) →
      (allowAny = false → tvarSymProjOk tps θ τ = true) →
      LLBCSharp.WellTypedArgDag (substGStateFanout tps θ Ω)
        (regions.flatMap (mapRegion tps θ)) allowAny
        (substGValWith false (fun _ => 0) θ v) (substGTySym θ τ) := by
  intro allowAny v τ hw
  induction hw with
  | @symbolic _ v τ hnoBor hplain hsz hty =>
    intro _ _ _ _
    exact .symbolic
      (substGTySym_hasBorrows_false_multi hval hnoBor)
      (substGValWith_isPlainVal_of_isPlain false (fun _ => 0) θ hplain)
      (substGValWith_sizeof_of_sizeEq false (fun _ => 0) θ (sizeEqBool_sound hsz))
      (by rw [substGVal_ty_of_isPlain (fun _ => 0) θ v hplain, hty])
  | pair _ _ ih₀ ih₁ =>
    intro hsh hnr hexp htv
    simp only [GTy.nestedMutShapeOkGen, Bool.and_eq_true] at hsh
    simp only [GTy.noRawPtrRegionsOf, Bool.and_eq_true] at hnr
    simp only [GTy.allExplicitRegions, List.mem_append] at hexp
    exact .pair
      (ih₀ hsh.1 hnr.1 (fun ρ hρ => hexp ρ (.inl hρ)) (fun ha => by
          have := htv ha; simp only [tvarSymProjOk, Bool.and_eq_true] at this; exact this.1))
      (ih₁ hsh.2 hnr.2 (fun ρ hρ => hexp ρ (.inr hρ)) (fun ha => by
          have := htv ha; simp only [tvarSymProjOk, Bool.and_eq_true] at this; exact this.2))
  | sumLeft _ heq₁ ih =>
    intro hsh hnr hexp htv
    simp only [GTy.nestedMutShapeOkGen, Bool.and_eq_true] at hsh
    simp only [GTy.noRawPtrRegionsOf, Bool.and_eq_true] at hnr
    simp only [GTy.allExplicitRegions, List.mem_append] at hexp
    exact .sumLeft
      (ih hsh.1 hnr.1 (fun ρ hρ => hexp ρ (.inl hρ)) (fun ha => by
          have := htv ha; simp only [tvarSymProjOk, Bool.and_eq_true] at this; exact this.1))
      (eqUpToRegions_substGTySym_of_eqUpToRegions heq₁ θ)
  | sumRight _ heq₀ ih =>
    intro hsh hnr hexp htv
    simp only [GTy.nestedMutShapeOkGen, Bool.and_eq_true] at hsh
    simp only [GTy.noRawPtrRegionsOf, Bool.and_eq_true] at hnr
    simp only [GTy.allExplicitRegions, List.mem_append] at hexp
    exact .sumRight
      (ih hsh.2 hnr.2 (fun ρ hρ => hexp ρ (.inr hρ)) (fun ha => by
          have := htv ha; simp only [tvarSymProjOk, Bool.and_eq_true] at this; exact this.2))
      (eqUpToRegions_substGTySym_of_eqUpToRegions heq₀ θ)
  | @shared _ ℓ ρ τ _ _ hmem hnoBor hloan hplain hsz hty =>
    intro _ _ hexp _
    simp only [GTy.allExplicitRegions, List.mem_cons] at hexp
    have hρ := hexp ρ (.inl rfl)
    have hmem' : ρ ∈ regions.flatMap (mapRegion tps θ) :=
      List.mem_flatMap.mpr ⟨ρ, hmem, by rw [hρ.mapRegion_eq]; simp⟩
    have hlook' := substGStateFanoutWith_lookupHole? false (fun _ => 0) tps θ her
      (uniqueAbsIn_of_all huniq _) hloan
    dsimp only [substGValWith, substGTySym_ref]
    exact .shared hmem' (substGTySym_hasBorrows_false_multi hval hnoBor) hlook'
      (substGValWith_isPlainVal_of_isPlain false (fun _ => 0) θ hplain)
      (substGValWith_sizeof_of_sizeEq false (fun _ => 0) θ (sizeEqBool_sound hsz))
      (by erw [substGVal_ty_of_isPlain (fun _ => 0) θ _ hplain, hty])
  | @mutPlain _ ℓ v₀ ρ τ hmem hnoBor hplain hsz hty =>
    intro _ _ hexp _
    simp only [GTy.allExplicitRegions, List.mem_cons] at hexp
    have hρ := hexp ρ (.inl rfl)
    have hmem' : ρ ∈ regions.flatMap (mapRegion tps θ) :=
      List.mem_flatMap.mpr ⟨ρ, hmem, by rw [hρ.mapRegion_eq]; simp⟩
    exact .mut hmem' (substGTySym_hasBorrows_false_multi hval hnoBor)
      (substGValWith_isPlainVal_of_isPlain false (fun _ => 0) θ hplain)
      (substGValWith_sizeof_of_sizeEq false (fun _ => 0) θ (sizeEqBool_sound hsz))
      (by erw [substGVal_ty_of_isPlain (fun _ => 0) θ _ hplain, hty]; rfl)
  | @mutNested _ ℓ v_in ρ' τ_in hmem _ _ hnoSelf _ ih =>
    intro hsh hnr hexp _
    simp only [GTy.nestedMutShapeOkGen] at hsh
    simp only [GTy.noRawPtrRegionsOf] at hnr
    simp only [GTy.allExplicitRegions, List.mem_cons] at hexp
    have hρ' := hexp ρ' (.inl rfl)
    have hmem' : ρ' ∈ regions.flatMap (mapRegion tps θ) :=
      List.mem_flatMap.mpr ⟨ρ', hmem, by rw [hρ'.mapRegion_eq]; simp⟩
    have hinner' := ih hsh hnr (fun ρ hρ => hexp ρ (.inr hρ)) (fun h => by cases h)
    cases hb : (substGTySym θ τ_in).hasBorrows with
    | false =>
      have hp := wellTypedArgDag_hasBorrows_false_plain hinner' hb
        (substGTySym_noRawPtrRegions_multi hval τ_in hnr)
      exact .mut hmem' hb hp.1 hp.2.1 hp.2.2
    | true =>
      have hsh' := substGTySym_nestedMutShapeOk_multi hval τ_in hsh
      have hnoSelf' : (substGTySym θ τ_in).containsRegion ρ' = false := by
        by_cases hc : (substGTySym θ τ_in).containsRegion ρ' = true
        · rw [substGTySym_containsRegion_iff_multi hval himp himp_none himp_uniq hsh
            (fun ρ hρ => (hexp ρ (.inr hρ)).1) ρ'] at hc
          rcases hc with ⟨r, hr, hcr⟩
          rcases containsRegion_imp_scopedReg_multi himp_none τ_in hr (fun ρ hρ => hexp ρ (.inr hρ)) with hre | ⟨tp, htp_m, _, himp_r⟩
          · rw [hre.mapRegion_eq, List.mem_singleton] at hcr; subst hcr; rw [hr] at hnoSelf; cases hnoSelf
          · rw [mapRegion_of_tvar himp_uniq htp_m himp_r] at hcr
            exact False.elim ((hρ'.2 tp htp_m) (by simpa [substGTySym, substGTy] using hcr))
        · exact Bool.eq_false_iff.mpr hc
      exact .mutNested hmem' hb hsh' hnoSelf' hinner'
  | @symProj allowAny σ τ_sv τ _ hflat hregs heq hhead hnoRef _ =>
    intro hsh hnr hexp htv
    dsimp only [substGValWith]
    have heq' := eqUpToRegions_substGTySym_of_eqUpToRegions heq θ
    cases hb : (substGTySym θ τ).hasBorrows with
    | false =>
      have hb_sv : (substGTySym θ τ_sv).hasBorrows = false :=
        (symTy_hasBorrows_of_eqUpToRegions heq').trans hb
      have hsame : substGTySym θ τ_sv = substGTySym θ τ :=
        eq_of_eqUpToRegions_of_hasBorrows_false heq' hb (substGTySym_noRawPtrRegions_multi hval τ hnr)
      rw [hb_sv]; simp only [Bool.false_eq_true, ↓reduceIte, hsame]
      exact .symbolic hb rfl rfl rfl
    | true =>
      have hb_sv : (substGTySym θ τ_sv).hasBorrows = true := by
        cases hb0 : (substGTySym θ τ_sv).hasBorrows
        · rw [(symTy_hasBorrows_of_eqUpToRegions heq').symm.trans hb0] at hb; cases hb
        · rfl
      rw [hb_sv]; simp only [↓reduceIte]
      have hregs' : ∀ c, (substGTySym θ τ).containsRegion c = true → c ∈ regions.flatMap (mapRegion tps θ) := by
        intro c hc
        rw [substGTySym_containsRegion_iff_multi hval himp himp_none himp_uniq hsh
          (fun ρ hρ => (hexp ρ hρ).1) c] at hc
        rcases hc with ⟨r, hr, hcr⟩
        exact List.mem_flatMap.mpr ⟨r, hregs r hr, hcr⟩
      have hnr' := substGTySym_noRefInRef_of_noRefInRefGen_multi hval hnoRef
      have hnp := substGTySym_noRawPtrRegions_multi hval τ hnr
      cases allowAny with
      | true => exact .symProjInner hb (substGTySym_nestedMutShapeOk_multi hval τ hsh) hregs' heq' hnr' hnp
      | false =>
        rcases hhead with h | h
        · cases h
        · exact .symProj hb (substGTySym_flatMut_of_flatMutGen_multi hval hflat) hregs' heq'
            (tvarSymProjOk_isSymProjHeadDag hval τ hsh h (htv rfl) hb) hnr' hnp
  | @staticShared ℓ τ h_loan A v_shr hnoBor hnr hroot hA hregs hnotImp hnoImpStatic hloan hplain hsz hty =>
    intro _ _ _ _
    have hclean := lookupHole?_some_isRootedClean hloan
    have hinStatic_c := substGHoleFanout_insideStaticAbs_of_lookupAbs? false (fun _ => 0) (θ := θ)
      hnoImpStatic hclean hroot hA (huniq A.absId) hregs hnotImp
    have hloan_c := substGStateFanoutWith_lookupHole? false (fun _ => 0) tps θ her
      (uniqueAbsIn_of_all huniq h_loan) hloan
    dsimp only [substGStateFanout, substGValWith] at hinStatic_c hloan_c ⊢
    exact .staticShared
      (substGTySym_hasBorrows_false_multi hval hnoBor)
      hinStatic_c hloan_c
      (substGValWith_isPlainVal_of_isPlain false (fun _ => 0) θ hplain)
      (substGValWith_sizeof_of_sizeEq false (fun _ => 0) θ (sizeEqBool_sound hsz))
      (by erw [substGVal_ty_of_isPlain (fun _ => 0) θ _ hplain, hty])
      (substGTySym_noRawPtrRegions_multi hval τ (noRawPtrRegions_of_hasBorrows_false tps τ hnoBor hnr))
  | @staticMut ℓ v₀ τ A hnoBor hnr hA hregs hnotImp hnoImpStatic hloan hplain hsz hty =>
    intro _ _ _ _
    have hner : A.isErased tps θ = false := by simp [GRegionAbs.isErased, hnotImp]
    have hnf : A.isFannedOut = false := by simp [GRegionAbs.isFannedOut, hnotImp]
    let Ac := substGRegionAbsOne false (fun _ => 0) tps θ (mkFanoutMeta tps θ Ω.abs) A 0 (A.fanoutRegions tps θ) none
    have hAc_mem : Ac ∈ (substGStateFanout tps θ Ω).abs := by
      dsimp only [substGStateFanout, substGStateFanoutWith]
      rw [mem_substGAbsListFanout_iff]
      exact ⟨A, hA, by simp [substGRegionAbsFanout?, hner, hnf, Ac]⟩
    have hAc_st : Ac.isStatic = true := by
      dsimp only [Ac, substGRegionAbsOne, LLBCSharp.RegionAbs.isStatic]
      rw [fanoutRegions_static_of_noImpStatic θ hnoImpStatic hregs]
      exact beq_self_eq_true _
    have hloan_c : LLBCSharp.Val.loanMut ℓ (substGTySym θ τ) ∈ Ac.vals := by
      dsimp only [Ac, substGRegionAbsOne, fanoutExtraVals]
      simp only [beq_self_eq_true, ↓reduceIte]
      exact by simpa [substGValWith] using List.mem_map_of_mem (f := substGValWith false (fun _ => 0) θ) hloan
    exact .staticMut
      (substGTySym_hasBorrows_false_multi hval hnoBor)
      hAc_mem hAc_st hloan_c
      (substGValWith_isPlainVal_of_isPlain false (fun _ => 0) θ hplain)
      (substGValWith_sizeof_of_sizeEq false (fun _ => 0) θ (sizeEqBool_sound hsz))
      (by erw [substGVal_ty_of_isPlain (fun _ => 0) θ _ hplain, hty]; rfl)
      (substGTySym_noRawPtrRegions_multi hval τ (noRawPtrRegions_of_hasBorrows_false tps τ hnoBor hnr))

theorem wellTypedArgsGen_substDagFanout {tps : List TyParamDecl} {fnRegs : List LLBC.RegionVar}
    {θ : TySubst} (hval : ValidTySubstMulti tps fnRegs θ)
    (himp : ∀ tp ∈ tps, tp.noBorrows = false → ∃ r_tp, tp.implicitRegion = some r_tp)
    (himp_none : ∀ tp ∈ tps, tp.noBorrows = true → tp.implicitRegion = none)
    (himp_uniq : ∀ tp ∈ tps, ∀ tp' ∈ tps, tp'.id ≠ tp.id →
      tp.implicitRegion.isSome → tp'.implicitRegion ≠ tp.implicitRegion)
    {Ω : GState} (her : ErasedAbsEmptyVals tps θ Ω) (huniq : ∀ aid, Ω.UniqueAbsAt aid)
    {regions : List LLBC.RegionVar} :
    ∀ {argVals : List GVal} {paramTys : List GTy},
      WellTypedArgsGen tps Ω regions argVals paramTys →
      (∀ τ ∈ paramTys, τ.nestedMutShapeOkGen tps = true) →
      (∀ τ ∈ paramTys, τ.noRawPtrRegionsOf tps = true) →
      (∀ τ ∈ paramTys, ∀ ρ ∈ τ.allExplicitRegions, ExplicitRegScoped tps θ ρ) →
      (∀ τ ∈ paramTys, tvarSymProjOk tps θ τ = true) →
      LLBCSharp.WellTypedArgsDag (substGStateFanout tps θ Ω)
        (regions.flatMap (mapRegion tps θ))
        (argVals.map (substGValWith false (fun _ => 0) θ)) (paramTys.map (substGTySym θ))
  | _, _, .nil, _, _, _, _ => .nil
  | _ :: _, τ :: _, .cons hhead htail, hsh, hnr, hexp, htv =>
    .cons
      (wellTypedArgGen_substDagFanout hval himp himp_none himp_uniq her huniq hhead
        (hsh τ List.mem_cons_self) (hnr τ List.mem_cons_self)
        (hexp τ List.mem_cons_self) (fun _ => htv τ List.mem_cons_self))
      (wellTypedArgsGen_substDagFanout hval himp himp_none himp_uniq her huniq htail
        (fun t ht => hsh t (List.mem_cons_of_mem _ ht))
        (fun t ht => hnr t (List.mem_cons_of_mem _ ht))
        (fun t ht => hexp t (List.mem_cons_of_mem _ ht))
        (fun t ht => htv t (List.mem_cons_of_mem _ ht)))

theorem shrValid_substFanout {tps : List TyParamDecl} {θ : TySubst}
    {Ω : GState} (her : ErasedAbsEmptyVals tps θ Ω) (huniq : ∀ aid, Ω.UniqueAbsAt aid)
    {argVals : List GVal}
    (hshr : ∀ v ∈ argVals, ∀ ℓ, v.containsBorrowShrRes ℓ = true →
      ∃ h v_shr, Ω.lookupHole? h = some (.loanShr ℓ v_shr)) :
    ∀ vc ∈ argVals.map (substGValWith false (fun _ => 0) θ), ∀ ℓ, vc.containsBorrowShrRes ℓ →
      ∃ h v_shr, (substGStateFanout tps θ Ω).lookup h = some (.loanShr ℓ v_shr) := by
  intro vc hvc ℓ hbor
  rw [List.mem_map] at hvc; rcases hvc with ⟨v, hv, rfl⟩
  have hbor_g : v.containsBorrowShrRes ℓ = true := by
    rw [← substGValWith_containsBorrowShrRes false (fun _ => 0) θ ℓ v]; simpa using hbor
  obtain ⟨h, v_shr, hlook⟩ := hshr v hv ℓ hbor_g
  refine ⟨substGHoleFanout h, substGValWith false (fun _ => 0) θ v_shr, ?_⟩
  simpa [substGStateFanout, substGValWith] using substGStateFanoutWith_lookupHole? false (fun _ => 0) tps θ her
    (uniqueAbsIn_of_all huniq h) hlook

private theorem eraseDups_eq_nil_imp {α : Type} [BEq α] [LawfulBEq α] :
    ∀ {xs : List α}, xs.eraseDups = [] → xs = []
  | [], _ => rfl
  | x :: xs, h => by
    have hm : x ∈ (x :: xs).eraseDups := List.mem_eraseDups.mpr List.mem_cons_self
    rw [h] at hm; cases hm

theorem wellTypedArgDag_to_wellTypedArg {Ωc : LLBCSharp.State} {regs : List LLBC.RegionVar} :
    ∀ {v : LLBCSharp.Val} {τ : LLBCSharp.Ty},
      LLBCSharp.WellTypedArgDag Ωc regs false v τ →
      τ.staticShapeOk = true →
      (∀ c ∈ τ.allRegions, c = LLBCSharp.staticRegion ∨ c ∈ regs) →
      (∀ c ∈ regs, LLBCSharp.Ty.collectNestedOuterRegionsDag c τ = []) →
      LLBCSharp.WellTypedArg Ωc regs v τ := by
  have haux : ∀ {allowAny : Bool} {v : LLBCSharp.Val} {τ : LLBCSharp.Ty},
      LLBCSharp.WellTypedArgDag Ωc regs allowAny v τ →
      allowAny = false →
      τ.staticShapeOk = true →
      (∀ c ∈ τ.allRegions, c = LLBCSharp.staticRegion ∨ c ∈ regs) →
      (∀ c ∈ regs, LLBCSharp.Ty.collectNestedOuterRegionsDag c τ = []) →
      LLBCSharp.WellTypedArg Ωc regs v τ := by
    intro allowAny v τ hw
    induction hw with
    | symbolic hnb hp hs ht =>
      intro _ _ _ _; exact .symbolic hnb hp hs ht
    | pair _ _ ih₀ ih₁ =>
      intro ha hst hregs hno
      simp only [LLBCSharp.Ty.staticShapeOk, Bool.and_eq_true] at hst
      exact .pair
        (ih₀ ha hst.1
          (fun c hc => hregs c (by simp [LLBCSharp.Ty.allRegions, hc]))
          (fun c hc => (List.append_eq_nil_iff.mp (eraseDups_eq_nil_imp (hno c hc))).1))
        (ih₁ ha hst.2
          (fun c hc => hregs c (by simp [LLBCSharp.Ty.allRegions, hc]))
          (fun c hc => (List.append_eq_nil_iff.mp (eraseDups_eq_nil_imp (hno c hc))).2))
    | sumLeft _ he ih =>
      intro ha hst hregs hno
      simp only [LLBCSharp.Ty.staticShapeOk, Bool.and_eq_true] at hst
      exact .sumLeft
        (ih ha hst.1.2
          (fun c hc => hregs c (by simp [LLBCSharp.Ty.allRegions, hc]))
          (fun c hc => (List.append_eq_nil_iff.mp (eraseDups_eq_nil_imp (hno c hc))).1)) he
    | sumRight _ he ih =>
      intro ha hst hregs hno
      simp only [LLBCSharp.Ty.staticShapeOk, Bool.and_eq_true] at hst
      exact .sumRight
        (ih ha hst.2
          (fun c hc => hregs c (by simp [LLBCSharp.Ty.allRegions, hc]))
          (fun c hc => (List.append_eq_nil_iff.mp (eraseDups_eq_nil_imp (hno c hc))).2)) he
    | shared hm hnb hl hp hs ht =>
      intro _ _ _ _; exact .shared hm hnb hl hp hs ht
    | sharedOpaque hm hb hf hl heb hes hnr hnt =>
      intro _ _ _ _; exact .sharedOpaque hm hb hf hl heb hes hnr hnt
    | @sharedNested _ _ _ _ τ_in _ _ hm hb hu hl _ heb ih =>
      intro _ hst hregs hno
      have hst_in : τ_in.staticShapeOk = true := by
        dsimp only [LLBCSharp.Ty.staticShapeOk] at hst
        split at hst
        · simp [hb] at hst
        · simp only [Bool.and_eq_true] at hst; exact hst.2
      exact .sharedNested hm hb hu hl
        (ih rfl hst_in (fun c hc => hregs c (by simp [LLBCSharp.Ty.allRegions, hc])) hno) heb
    | «mut» hm hnb hp hs ht =>
      intro _ _ _ _; exact .mut hm hnb hp hs ht
    | @mutNested _ _ _ ρ' τ_in _ hbor hshape hnoSelf _ _ =>
      intro _ hst hregs hno
      exfalso
      have hnot_st : τ_in.containsRegion LLBCSharp.staticRegion = false := by
        dsimp only [LLBCSharp.Ty.staticShapeOk] at hst
        split at hst
        · simp [hbor] at hst
        · simp only [Bool.and_eq_true, Bool.not_eq_true'] at hst; exact hst.1
      cases hreg_eq : τ_in.allRegions with
      | nil => exact symTy_allRegions_ne_nil_of_hasBorrows_true τ_in hbor hreg_eq
      | cons c _ =>
        have hc_mem : c ∈ τ_in.allRegions := by rw [hreg_eq]; exact List.mem_cons_self
        have hc_con : τ_in.containsRegion c = true := (containsRegion_llbc_iff_mem_allRegions τ_in c).mpr hc_mem
        have hc_ne_st : c ≠ LLBCSharp.staticRegion := fun heq => by
          subst heq; rw [hc_con] at hnot_st; cases hnot_st
        have hc_reg : c ∈ regs := (hregs c (by simp [LLBCSharp.Ty.allRegions, hc_mem])).elim
          (fun heq => absurd heq hc_ne_st) id
        have hne : (ρ' != c) = true := by
          rw [bne_iff_ne]; intro heq; subst heq; rw [hc_con] at hnoSelf; cases hnoSelf
        have hcol := hno c hc_reg
        dsimp only [LLBCSharp.Ty.collectNestedOuterRegionsDag] at hcol
        simp only [hne, hbor, hshape, hc_con, Bool.and_self, ↓reduceIte] at hcol
        have hm : ρ' ∈ (ρ' :: τ_in.collectNestedOuterRegionsDag c).eraseDups :=
          List.mem_eraseDups.mpr List.mem_cons_self
        rw [hcol] at hm; cases hm
    | symProj hb hf hr he hh hnr hnp =>
      intro _ _ _ _; exact .symProj hb hf hr he (symProjHeadDag_eq_symProjHead _ ▸ hh) hnr hnp
    | symProjInner _ _ _ _ _ _ =>
      intro ha _ _ _; cases ha
    | staticShared hnb hinStatic hl hp hs ht hnr =>
      intro _ _ _ _; exact .staticShared hnb hinStatic hl hp hs ht hnr
    | staticMut hnb hA hst hl hp hs ht hnr =>
      intro _ _ _ _; exact .staticMut hnb hA hst hl hp hs ht hnr
  intro v τ hw
  exact haux hw rfl

theorem wellTypedArgsDag_to_wellTypedArgs {Ωc : LLBCSharp.State} {regs : List LLBC.RegionVar} :
    ∀ {vs : List LLBCSharp.Val} {τs : List LLBCSharp.Ty},
      LLBCSharp.WellTypedArgsDag Ωc regs vs τs →
      (∀ τ ∈ τs, τ.staticShapeOk = true) →
      (∀ τ ∈ τs, ∀ c ∈ τ.allRegions, c = LLBCSharp.staticRegion ∨ c ∈ regs) →
      (∀ τ ∈ τs, ∀ c ∈ regs, LLBCSharp.Ty.collectNestedOuterRegionsDag c τ = []) →
      LLBCSharp.WellTypedArgs Ωc regs vs τs
  | [], [], .nil, _, _, _ => .nil
  | _ :: _, _ :: _, .cons hh ht, hst, hregs, hno =>
    .cons (wellTypedArgDag_to_wellTypedArg hh (hst _ List.mem_cons_self)
        (hregs _ List.mem_cons_self) (hno _ List.mem_cons_self))
      (wellTypedArgsDag_to_wellTypedArgs ht
        (fun τ hτ => hst τ (List.mem_cons_of_mem _ hτ))
        (fun τ hτ => hregs τ (List.mem_cons_of_mem _ hτ))
        (fun τ hτ => hno τ (List.mem_cons_of_mem _ hτ)))

private theorem giveBackDataTy?_toSymbolicTy_none (R : List LLBC.RegionVar) :
    ∀ τ : LLBC.Ty, LLBCSharp.giveBackDataTyLLBC? R τ = none →
      LLBCSharp.giveBackDataTy? R (LLBCSharp.toSymbolicTy τ) = none
  | .bool, _ | .int, _ | .unit, _ | .rawPtr _, _ | .unsafeCell _, _ | .ref _ _, _ => rfl
  | .refMut ρ τ, h => by
    dsimp only [LLBCSharp.giveBackDataTyLLBC?] at h
    split at h
    · cases h
    · next hne =>
      rw [List.contains_iff_mem] at hne
      simp [LLBCSharp.toSymbolicTy, LLBCSharp.giveBackDataTy?, hne,
        giveBackDataTy?_toSymbolicTy_none R τ h]
  | .pair τ₀ τ₁, h => by
    simp only [LLBCSharp.giveBackDataTyLLBC?] at h
    cases h0 : LLBCSharp.giveBackDataTyLLBC? R τ₀ <;> cases h1 : LLBCSharp.giveBackDataTyLLBC? R τ₁ <;>
      simp [h0, h1, LLBCSharp.combinePairBackTy] at h
    simp [LLBCSharp.toSymbolicTy, LLBCSharp.giveBackDataTy?, LLBCSharp.combinePairBackTy,
      giveBackDataTy?_toSymbolicTy_none R τ₀ h0, giveBackDataTy?_toSymbolicTy_none R τ₁ h1]
  | .sum τ₀ τ₁, h => by
    simp only [LLBCSharp.giveBackDataTyLLBC?] at h
    cases h0 : LLBCSharp.giveBackDataTyLLBC? R τ₀ <;> cases h1 : LLBCSharp.giveBackDataTyLLBC? R τ₁ <;>
      simp [h0, h1] at h
    simp [LLBCSharp.toSymbolicTy, LLBCSharp.giveBackDataTy?,
      giveBackDataTy?_toSymbolicTy_none R τ₀ h0, giveBackDataTy?_toSymbolicTy_none R τ₁ h1]
  | .adt s, h => by simpa [LLBCSharp.toSymbolicTy, LLBCSharp.giveBackDataTy?, LLBCSharp.giveBackDataTyLLBC?] using h

private theorem foldl_regBack_none (c : LLBC.RegionVar) :
    ∀ (nm : LLBC.AdtName) (xs : List (LLBC.RegionVar × Option LLBC.ModelTy)),
      (∀ p ∈ xs, p.2.isSome = true → p.1 ≠ c) →
      xs.foldl (fun acc (p : LLBC.RegionVar × Option LLBC.ModelTy) => match p.2 with
        | some m => if [c].contains p.1 then LLBCSharp.combinePairBackTy acc (some (LLBCSharp.modelTyToBackDataTy nm m)) else acc
        | none => acc) none = none
  | _, [], _ => rfl
  | nm, (ρ, bm) :: xs, h => by
    have h0 := h (ρ, bm) List.mem_cons_self
    have htl := fun p hp => h p (List.mem_cons_of_mem _ hp)
    cases bm with
    | none => exact foldl_regBack_none c nm xs htl
    | some m =>
      have hne : ([c].contains ρ) = false := by simp [h0 rfl]
      simp only [List.foldl_cons, hne, Bool.false_eq_true, ↓reduceIte]
      exact foldl_regBack_none c nm xs htl

mutual
private theorem giveBackDataTyList?_none_of_not_mem (c : LLBC.RegionVar) :
    ∀ (xs : LLBC.TyList), c ∉ xs.allRegions → LLBCSharp.giveBackDataTyList? [c] xs = none
  | .nil, _ => rfl
  | .cons τ τs, h => by
    simp only [LLBC.TyList.allRegions, List.mem_append, not_or] at h
    simp [LLBCSharp.giveBackDataTyList?, LLBCSharp.combinePairBackTy,
      giveBackDataTyLLBC?_none_of_not_mem c τ h.1,
      giveBackDataTyList?_none_of_not_mem c τs h.2]

private theorem giveBackDataTyLLBC?_none_of_not_mem (c : LLBC.RegionVar) :
    ∀ (τ : LLBC.Ty), c ∉ τ.allRegions → LLBCSharp.giveBackDataTyLLBC? [c] τ = none
  | .bool, _ | .int, _ | .unit, _ | .rawPtr _, _ | .unsafeCell _, _ | .ref _ _, _ => rfl
  | .pair τ₀ τ₁, h => by
    simp only [LLBC.Ty.allRegions, List.mem_append, not_or] at h
    simp [LLBCSharp.giveBackDataTyLLBC?, LLBCSharp.combinePairBackTy,
      giveBackDataTyLLBC?_none_of_not_mem c τ₀ h.1,
      giveBackDataTyLLBC?_none_of_not_mem c τ₁ h.2]
  | .sum τ₀ τ₁, h => by
    simp only [LLBC.Ty.allRegions, List.mem_append, not_or] at h
    simp [LLBCSharp.giveBackDataTyLLBC?, giveBackDataTyLLBC?_none_of_not_mem c τ₀ h.1,
      giveBackDataTyLLBC?_none_of_not_mem c τ₁ h.2]
  | .refMut ρ τ, h => by
    simp only [LLBC.Ty.allRegions, List.mem_cons, not_or] at h
    simp [LLBCSharp.giveBackDataTyLLBC?, Ne.symm h.1, giveBackDataTyLLBC?_none_of_not_mem c τ h.2]
  | .adt s, h => by
    rcases s with ⟨nm, args, szm, m, flags, rs, bms⟩
    simp only [LLBC.Ty.allRegions, LLBC.AdtSpec.allRegions, List.mem_append, not_or] at h
    have hfold := foldl_regBack_none c nm (rs.zip bms)
      (fun p hp _ heq => h.1 (heq ▸ (List.of_mem_zip hp).1))
    dsimp only [LLBCSharp.giveBackDataTyLLBC?, LLBCSharp.combineAdtBackTys]
    erw [hfold]
    rw [giveBackDataTyList?_none_of_not_mem c args h.2]
    rfl
end

mutual
private theorem giveBackDataTyList?_none_of_not_hasMut {tps : List TyParamDecl} {fnRegs : List LLBC.RegionVar}
    {θ : TySubst} (hval : ValidTySubstMulti tps fnRegs θ)
    (himp_none : ∀ tp ∈ tps, tp.noBorrows = true → tp.implicitRegion = none)
    (himp_uniq : ∀ tp ∈ tps, ∀ tp' ∈ tps, tp'.id ≠ tp.id →
      tp.implicitRegion.isSome → tp'.implicitRegion ≠ tp.implicitRegion)
    (htp_uniq : ∀ tp₁ ∈ tps, ∀ tp₂ ∈ tps, tp₁.id = tp₂.id → tp₁.implicitRegion = tp₂.implicitRegion)
    {r c : LLBC.RegionVar} (hr : ScopedReg tps θ r) (hc : c ∈ mapRegion tps θ r) :
    ∀ (xs : GTyList), xs.hasMutBorrowsInGen tps [r] = false →
      (∀ ρ ∈ xs.allExplicitRegions, ExplicitRegScoped tps θ ρ) →
      LLBCSharp.giveBackDataTyList? [c] (substGTyList θ xs) = none
  | .nil, _, _ => rfl
  | .cons τ τs, hnm, hexp => by
    simp only [GTyList.hasMutBorrowsInGen, Bool.or_eq_false_iff] at hnm
    simp only [GTyList.allExplicitRegions, List.mem_append] at hexp
    simp [substGTyList, LLBCSharp.giveBackDataTyList?, LLBCSharp.combinePairBackTy,
      giveBackDataTyLLBC?_none_of_not_hasMut hval himp_none himp_uniq htp_uniq hr hc τ hnm.1
        (fun ρ hρ => hexp ρ (.inl hρ)),
      giveBackDataTyList?_none_of_not_hasMut hval himp_none himp_uniq htp_uniq hr hc τs hnm.2
        (fun ρ hρ => hexp ρ (.inr hρ))]

private theorem giveBackDataTyLLBC?_none_of_not_hasMut {tps : List TyParamDecl} {fnRegs : List LLBC.RegionVar}
    {θ : TySubst} (hval : ValidTySubstMulti tps fnRegs θ)
    (himp_none : ∀ tp ∈ tps, tp.noBorrows = true → tp.implicitRegion = none)
    (himp_uniq : ∀ tp ∈ tps, ∀ tp' ∈ tps, tp'.id ≠ tp.id →
      tp.implicitRegion.isSome → tp'.implicitRegion ≠ tp.implicitRegion)
    (htp_uniq : ∀ tp₁ ∈ tps, ∀ tp₂ ∈ tps, tp₁.id = tp₂.id → tp₁.implicitRegion = tp₂.implicitRegion)
    {r c : LLBC.RegionVar} (hr : ScopedReg tps θ r) (hc : c ∈ mapRegion tps θ r) :
    ∀ (τ : GTy), τ.hasMutBorrowsInGen tps [r] = false →
      (∀ ρ ∈ τ.allExplicitRegions, ExplicitRegScoped tps θ ρ) →
      LLBCSharp.giveBackDataTyLLBC? [c] (substGTy θ τ) = none
  | .bool, _, _ | .int, _, _ | .unit, _, _ | .rawPtr _, _, _
  | .unsafeCell _, _, _ | .ref _ _, _, _ => rfl
  | .pair τ₀ τ₁, hnm, hexp => by
    simp only [GTy.hasMutBorrowsInGen, Bool.or_eq_false_iff] at hnm
    simp only [GTy.allExplicitRegions, List.mem_append] at hexp
    simp [substGTy, LLBCSharp.giveBackDataTyLLBC?, LLBCSharp.combinePairBackTy,
      giveBackDataTyLLBC?_none_of_not_hasMut hval himp_none himp_uniq htp_uniq hr hc τ₀ hnm.1
        (fun ρ hρ => hexp ρ (.inl hρ)),
      giveBackDataTyLLBC?_none_of_not_hasMut hval himp_none himp_uniq htp_uniq hr hc τ₁ hnm.2
        (fun ρ hρ => hexp ρ (.inr hρ))]
  | .sum τ₀ τ₁, hnm, hexp => by
    simp only [GTy.hasMutBorrowsInGen, Bool.or_eq_false_iff] at hnm
    simp only [GTy.allExplicitRegions, List.mem_append] at hexp
    simp [substGTy, LLBCSharp.giveBackDataTyLLBC?,
      giveBackDataTyLLBC?_none_of_not_hasMut hval himp_none himp_uniq htp_uniq hr hc τ₀ hnm.1
        (fun ρ hρ => hexp ρ (.inl hρ)),
      giveBackDataTyLLBC?_none_of_not_hasMut hval himp_none himp_uniq htp_uniq hr hc τ₁ hnm.2
        (fun ρ hρ => hexp ρ (.inr hρ))]
  | .refMut ρ τ_in, hnm, hexp => by
    simp only [GTy.hasMutBorrowsInGen, Bool.or_eq_false_iff] at hnm
    simp only [GTy.allExplicitRegions, List.mem_cons] at hexp
    have hρ := hexp ρ (.inl rfl)
    have hne : c ≠ ρ := by
      intro heq
      have heq_r : ρ = r := mapRegion_inj_of_scoped_multi hval himp_uniq htp_uniq (.inl hρ) hr
        (by rw [hρ.mapRegion_eq, heq]; simp) hc
      simp [heq_r] at hnm
    simp [substGTy, LLBCSharp.giveBackDataTyLLBC?, hne.symm,
      giveBackDataTyLLBC?_none_of_not_hasMut hval himp_none himp_uniq htp_uniq hr hc τ_in hnm.2
        (fun ρ' hρ' => hexp ρ' (.inr hρ'))]
  | .adt s, hnm, hexp => by
    rcases s with ⟨nm, args, szm1, m, fr, se, sy, cp, rs, bms⟩
    simp only [GTy.hasMutBorrowsInGen, GAdtSpec.hasMutBorrowsInGen, Bool.or_eq_false_iff,
      List.any_eq_false, List.mem_range] at hnm
    dsimp only [GTy.allExplicitRegions, GAdtSpec.allExplicitRegions, List.mem_append] at hexp
    have hreg : ∀ p ∈ rs.zip bms, p.2.isSome = true → p.1 ≠ c := by
      rintro ⟨ρ, bm⟩ hp hbm heq_c
      rw [List.mem_iff_getElem] at hp
      obtain ⟨idx, hlt, heq_p⟩ := hp
      simp only [List.length_zip] at hlt
      have hlt_rs : idx < rs.length := Nat.lt_of_lt_of_le hlt (Nat.min_le_left _ _)
      have hlt_bm : idx < bms.length := Nat.lt_of_lt_of_le hlt (Nat.min_le_right _ _)
      rw [List.getElem_zip] at heq_p
      have hρ_eq : rs[idx] = c := (congrArg Prod.fst heq_p).trans heq_c
      have hbm_eq : bms[idx] = bm := congrArg Prod.snd heq_p
      have hρ_rs : rs[idx] ∈ rs := List.getElem_mem hlt_rs
      have hρ_sc := hexp rs[idx] (List.mem_append.mpr (Or.inl hρ_rs))
      have heq_r : rs[idx] = r := mapRegion_inj_of_scoped_multi hval himp_uniq htp_uniq (.inl hρ_sc) hr
        (by rw [hρ_sc.mapRegion_eq, hρ_eq]; simp) hc
      cases hm_eq : bm with
      | none => simp [hm_eq] at hbm
      | some m =>
        have hstep := hnm.1 idx hlt_rs
        simp [getElem?_pos, hlt_rs, hlt_bm, hbm_eq, hm_eq, heq_r] at hstep
    have hfold := foldl_regBack_none c nm (rs.zip bms) hreg
    have hargs := giveBackDataTyList?_none_of_not_hasMut hval himp_none himp_uniq htp_uniq hr hc args hnm.2
      (fun ρ hρ => hexp ρ (List.mem_append.mpr (Or.inr hρ)))
    dsimp only [substGTy, substGAdtSpec, LLBCSharp.giveBackDataTyLLBC?, LLBCSharp.combineAdtBackTys]
    erw [hfold]
    rw [hargs]; rfl
  | .tvar α, hnm, _ => by
    dsimp only [GTy.hasMutBorrowsInGen, GTy.containsRegion] at hnm
    cases hf : tps.find? (·.id == α) with
    | none => simp [hf] at hnm
    | some tp =>
      obtain ⟨hmem, rfl⟩ := find_tvar_mem_eq hf
      have hnot_in : c ∉ (LLBCSharp.toSymbolicTy (θ tp.id)).allRegions := by
        intro hc_in
        cases hnb : tp.noBorrows
        · have hno : tp.implicitRegion ≠ some r := by
            cases himp_r : tp.implicitRegion with
            | none => simp
            | some r0 =>
              intro heq; injection heq with heq'; subst heq'
              simp [hf, hnb, himp_r] at hnm
          cases himp_r : tp.implicitRegion with
          | none => simp [hf, hnb, himp_r] at hnm
          | some r0 =>
            have hc_r0 : c ∈ mapRegion tps θ r0 := by
              rw [mapRegion_of_tvar himp_uniq hmem himp_r]; exact hc_in
            have heq := mapRegion_inj_of_scoped_multi hval himp_uniq htp_uniq hr
              (.inr ⟨tp, hmem, hnb, himp_r⟩) hc hc_r0
            exact hno (by rw [heq, himp_r])
        · have hnil := symTy_allRegions_eq_nil_of_hasBorrows_false _ ((hval tp hmem).2.2.2.2.2.2.2.2.1 hnb)
          rw [hnil] at hc_in; cases hc_in
      rw [toSymbolicTy_allRegions_eq_llbc] at hnot_in
      simpa [substGTy] using giveBackDataTyLLBC?_none_of_not_mem c (θ tp.id) hnot_in
end

private theorem projInputDag_eq_nil_of_not_containsRegion {Ωc : LLBCSharp.State} {c : LLBC.RegionVar} :
    ∀ {allowAny : Bool} {v : LLBCSharp.Val} {τ : LLBCSharp.Ty}
      {dir nest : List LLBCSharp.Val} {projs pipe : List LLBCSharp.AbsProj},
      LLBCSharp.ProjInputDag Ωc c allowAny v τ dir nest projs pipe →
      τ.containsRegion c = false →
      dir = [] ∧ nest = [] ∧ projs = [] ∧ pipe = []
  | _, _, _, _, _, _, _, .ignore _, _ => ⟨rfl, rfl, rfl, rfl⟩
  | _, _, _, _, _, _, _, .pair h₀ h₁, hnc => by
    simp only [LLBCSharp.Ty.containsRegion, Bool.or_eq_false_iff] at hnc
    have i₀ := projInputDag_eq_nil_of_not_containsRegion h₀ hnc.1
    have i₁ := projInputDag_eq_nil_of_not_containsRegion h₁ hnc.2
    simp [i₀.1, i₀.2.1, i₀.2.2.1, i₀.2.2.2, i₁.1, i₁.2.1, i₁.2.2.1, i₁.2.2.2]
  | _, _, _, _, _, _, _, .sumLeft hinner _ _, hnc => by
    simp only [LLBCSharp.Ty.containsRegion, Bool.or_eq_false_iff] at hnc
    exact projInputDag_eq_nil_of_not_containsRegion hinner hnc.1
  | _, _, _, _, _, _, _, .sumRight hinner _ _, hnc => by
    simp only [LLBCSharp.Ty.containsRegion, Bool.or_eq_false_iff] at hnc
    exact projInputDag_eq_nil_of_not_containsRegion hinner hnc.2
  | _, _, _, _, _, _, _, .shared _, hnc => by simp [LLBCSharp.Ty.containsRegion] at hnc
  | _, _, _, _, _, _, _, .sharedOpaque hmem _ _ _ _, hnc => by
    simp only [LLBCSharp.Ty.containsRegion, Bool.or_eq_false_iff, beq_eq_false_iff_ne] at hnc
    rcases hmem with rfl | hmem
    · exact absurd rfl hnc.1
    · rw [hmem] at hnc; cases hnc.2
  | _, _, _, _, _, _, _, .sharedNested _ _ _ _ hinner, hnc => by
    simp only [LLBCSharp.Ty.containsRegion, Bool.or_eq_false_iff, beq_eq_false_iff_ne] at hnc
    have i := projInputDag_eq_nil_of_not_containsRegion hinner hnc.2
    simp [hnc.1, i.1, i.2.1, i.2.2.1, i.2.2.2]
  | _, _, _, _, _, _, _, .mut _, hnc => by simp [LLBCSharp.Ty.containsRegion] at hnc
  | _, _, _, _, _, _, _, .mutNested _ _ _ hinner, hnc => by
    simp only [LLBCSharp.Ty.containsRegion, Bool.or_eq_false_iff, beq_eq_false_iff_ne] at hnc
    have i := projInputDag_eq_nil_of_not_containsRegion hinner hnc.2
    simp [hnc.1, hnc.2, i.1, i.2.1, i.2.2.1]
  | _, _, _, _, _, _, _, .symProj hreg _ _ _ _, hnc => by rw [hreg] at hnc; cases hnc
  | _, _, _, _, _, _, _, .symProjInner hreg _ _ _, hnc => by rw [hreg] at hnc; cases hnc

private theorem projInputGen_pipe_nil_of_flatMutGen {tps : List TyParamDecl} {r : LLBC.RegionVar} :
    ∀ {v : GVal} {τ : GTy} {vs : List GVal} {ms ps : List GAbsProj},
      ProjInputGen tps r v τ vs ms ps →
      τ.flatMutGen tps = true →
      ps = []
  | _, _, _, _, _, .ignore _, _ => rfl
  | _, _, _, _, _, .pair h₀ h₁, hf => by
    simp only [GTy.flatMutGen, Bool.and_eq_true] at hf
    simp [projInputGen_pipe_nil_of_flatMutGen h₀ hf.1, projInputGen_pipe_nil_of_flatMutGen h₁ hf.2]
  | _, _, _, _, _, .sumLeft hinner _ _, hf => by
    simp only [GTy.flatMutGen, Bool.and_eq_true] at hf
    exact projInputGen_pipe_nil_of_flatMutGen hinner hf.1
  | _, _, _, _, _, .sumRight hinner _ _, hf => by
    simp only [GTy.flatMutGen, Bool.and_eq_true] at hf
    exact projInputGen_pipe_nil_of_flatMutGen hinner hf.2
  | _, _, _, _, _, .shared _, _ => rfl
  | _, _, _, _, _, .mutPlain _ _, _ => rfl
  | _, _, _, _, _, .mutNested hbor _ _ _, hf => by
    simp only [GTy.flatMutGen, Bool.not_eq_true'] at hf
    rw [hbor] at hf; cases hf
  | _, _, _, _, _, .symProj _ _ _ _, _ => rfl

def noDirectAt (c : LLBC.RegionVar) : LLBCSharp.Ty → Bool
  | .pair τ₀ τ₁ | .sum τ₀ τ₁ => noDirectAt c τ₀ && noDirectAt c τ₁
  | .ref ρ' τ_in => (c != ρ') && noDirectAt c τ_in
  | .refMut ρ' _ => c != ρ'
  | _ => true

def noNestedAt (c : LLBC.RegionVar) : LLBCSharp.Ty → Bool
  | .pair τ₀ τ₁ | .sum τ₀ τ₁ => noNestedAt c τ₀ && noNestedAt c τ₁
  | .refMut ρ' τ_in =>
    !(ρ' != c && τ_in.hasBorrows && τ_in.nestedMutShapeOk && τ_in.containsRegion c) && noNestedAt c τ_in
  | _ => true

def noMutAt (c : LLBC.RegionVar) : LLBCSharp.Ty → Bool
  | .pair τ₀ τ₁ | .sum τ₀ τ₁ => noMutAt c τ₀ && noMutAt c τ₁
  | .refMut ρ' τ_in =>
    (c != ρ') && !(τ_in.hasBorrows && τ_in.nestedMutShapeOk && τ_in.containsRegion c) && noMutAt c τ_in
  | _ => true

def noShrAt (c : LLBC.RegionVar) : LLBCSharp.Ty → Bool
  | .pair τ₀ τ₁ | .sum τ₀ τ₁ => noShrAt c τ₀ && noShrAt c τ₁
  | .ref ρ' τ_in => (c != ρ') && noDirectAt c τ_in
  | _ => true

def noMutOrNestedAt (allowAny : Bool) (c : LLBC.RegionVar) (τ : LLBCSharp.Ty) : Bool :=
  if allowAny then noMutAt c τ else noNestedAt c τ

def noNestBeforeDirDag (allowAny : Bool) (c : LLBC.RegionVar) : LLBCSharp.Ty → Bool
  | .pair τ₀ τ₁ =>
    noNestBeforeDirDag allowAny c τ₀ && noNestBeforeDirDag allowAny c τ₁ &&
      (if allowAny then noMutAt c τ₀ || noShrAt c τ₁ else noNestedAt c τ₀ || noDirectAt c τ₁)
  | .sum τ₀ τ₁ => noNestBeforeDirDag allowAny c τ₀ && noNestBeforeDirDag allowAny c τ₁
  | .refMut _ τ_in => noNestBeforeDirDag true c τ_in
  | _ => true

def noNestBeforeDirDagList (c : LLBC.RegionVar) : List LLBCSharp.Ty → Bool
  | [] => true
  | τ :: τs => noNestBeforeDirDag false c τ && (noNestedAt c τ || τs.all (noDirectAt c)) &&
      noNestBeforeDirDagList c τs

private theorem projInputDag_noDirectAt_dir_nil {Ωc : LLBCSharp.State} {c : LLBC.RegionVar} :
    ∀ {allowAny : Bool} {v : LLBCSharp.Val} {τ : LLBCSharp.Ty}
      {dir nest : List LLBCSharp.Val} {projs pipe : List LLBCSharp.AbsProj},
      LLBCSharp.ProjInputDag Ωc c allowAny v τ dir nest projs pipe →
      noDirectAt c τ = true →
      dir = []
  | _, _, _, _, _, _, _, .ignore _, _ => rfl
  | _, _, _, _, _, _, _, .pair h₀ h₁, hnd => by
    simp only [noDirectAt, Bool.and_eq_true] at hnd
    simp [projInputDag_noDirectAt_dir_nil h₀ hnd.1, projInputDag_noDirectAt_dir_nil h₁ hnd.2]
  | _, _, _, _, _, _, _, .sumLeft hinner _ _, hnd => by
    simp only [noDirectAt, Bool.and_eq_true] at hnd
    exact projInputDag_noDirectAt_dir_nil hinner hnd.1
  | _, _, _, _, _, _, _, .sumRight hinner _ _, hnd => by
    simp only [noDirectAt, Bool.and_eq_true] at hnd
    exact projInputDag_noDirectAt_dir_nil hinner hnd.2
  | _, _, _, _, _, _, _, .shared _, hnd => by simp [noDirectAt] at hnd
  | _, _, _, _, _, _, _, .sharedOpaque _ _ _ _ _, hnd => by
    simp only [noDirectAt, Bool.and_eq_true, bne_iff_ne, ne_eq] at hnd
    simp [beq_false_of_ne hnd.1]
  | _, _, _, _, _, _, _, .sharedNested _ _ _ _ hinner, hnd => by
    simp only [noDirectAt, Bool.and_eq_true, bne_iff_ne, ne_eq] at hnd
    simp only [beq_false_of_ne hnd.1, Bool.false_eq_true, ↓reduceIte, List.nil_append]
    exact projInputDag_noDirectAt_dir_nil hinner hnd.2
  | _, _, _, _, _, _, _, .mut _, hnd => by simp [noDirectAt] at hnd
  | _, _, _, _, _, _, _, .mutNested _ _ _ _, hnd => by
    simp only [noDirectAt, bne_iff_ne, ne_eq] at hnd
    simp [beq_false_of_ne hnd]
  | _, _, _, _, _, _, _, .symProj _ _ _ _ _, _ => rfl
  | _, _, _, _, _, _, _, .symProjInner _ _ _ _, _ => rfl

private theorem projInputDag_allowAny_noShrAt_dir_nil {Ωc : LLBCSharp.State} {c : LLBC.RegionVar} :
    ∀ {v : LLBCSharp.Val} {τ : LLBCSharp.Ty}
      {dir nest : List LLBCSharp.Val} {projs pipe : List LLBCSharp.AbsProj},
      LLBCSharp.ProjInputDag Ωc c true v τ dir nest projs pipe →
      noShrAt c τ = true →
      dir = []
  | _, _, _, _, _, _, .ignore _, _ => rfl
  | _, _, _, _, _, _, .pair h₀ h₁, hns => by
    simp only [noShrAt, Bool.and_eq_true] at hns
    simp [projInputDag_allowAny_noShrAt_dir_nil h₀ hns.1,
      projInputDag_allowAny_noShrAt_dir_nil h₁ hns.2]
  | _, _, _, _, _, _, .sumLeft hinner _ _, hns => by
    simp only [noShrAt, Bool.and_eq_true] at hns
    exact projInputDag_allowAny_noShrAt_dir_nil hinner hns.1
  | _, _, _, _, _, _, .sumRight hinner _ _, hns => by
    simp only [noShrAt, Bool.and_eq_true] at hns
    exact projInputDag_allowAny_noShrAt_dir_nil hinner hns.2
  | _, _, _, _, _, _, .shared _, hns => by simp [noShrAt] at hns
  | _, _, _, _, _, _, .sharedOpaque _ _ _ _ _, hns => by
    simp only [noShrAt, Bool.and_eq_true, bne_iff_ne, ne_eq] at hns
    simp [beq_false_of_ne hns.1]
  | _, _, _, _, _, _, .sharedNested _ _ _ _ hinner, hns => by
    simp only [noShrAt, Bool.and_eq_true, bne_iff_ne, ne_eq] at hns
    simp only [beq_false_of_ne hns.1, Bool.false_eq_true, ↓reduceIte, List.nil_append]
    exact projInputDag_noDirectAt_dir_nil hinner hns.2
  | _, _, _, _, _, _, .mut _, _ => rfl
  | _, _, _, _, _, _, .mutNested _ _ _ _, _ => by simp
  | _, _, _, _, _, _, .symProj _ _ _ _ _, _ => rfl
  | _, _, _, _, _, _, .symProjInner _ _ _ _, _ => rfl

private theorem projInputGen_subst_of_containsRegion_false {tps : List TyParamDecl}
    {fnRegs : List LLBC.RegionVar} {θ : TySubst} (hval : ValidTySubstMulti tps fnRegs θ)
    (himp : ∀ tp ∈ tps, tp.noBorrows = false → ∃ r_tp, tp.implicitRegion = some r_tp)
    (himp_none : ∀ tp ∈ tps, tp.noBorrows = true → tp.implicitRegion = none)
    (himp_uniq : ∀ tp ∈ tps, ∀ tp' ∈ tps, tp'.id ≠ tp.id →
      tp.implicitRegion.isSome → tp'.implicitRegion ≠ tp.implicitRegion)
    (htp_uniq : ∀ tp₁ ∈ tps, ∀ tp₂ ∈ tps, tp₁.id = tp₂.id → tp₁.implicitRegion = tp₂.implicitRegion)
    {r c : LLBC.RegionVar} (hr : ScopedReg tps θ r) (hc : c ∈ mapRegion tps θ r) :
    ∀ {v : GVal} {τ : GTy} {vs : List GVal} {ms ps : List GAbsProj},
      ProjInputGen tps r v τ vs ms ps →
      τ.nestedMutShapeOkGen tps = true →
      (∀ ρ ∈ τ.allExplicitRegions, ExplicitRegScoped tps θ ρ) →
      (substGTySym θ τ).containsRegion c = false →
      vs = [] ∧ ms.filterMap (substGAbsProjAt? tps θ c) = [] ∧
        ps.filterMap (substGAbsProjAt? tps θ c) = []
  | _, _, _, _, _, .ignore _, _, _, _ => ⟨rfl, rfl, rfl⟩
  | _, _, _, _, _, .pair h₀ h₁, hsh, hexp, hnc => by
    simp only [GTy.nestedMutShapeOkGen, Bool.and_eq_true] at hsh
    simp only [GTy.allExplicitRegions, List.mem_append] at hexp
    simp only [substGTySym_pair, LLBCSharp.Ty.containsRegion, Bool.or_eq_false_iff] at hnc
    have i₀ := projInputGen_subst_of_containsRegion_false hval himp himp_none himp_uniq htp_uniq
      hr hc h₀ hsh.1 (fun ρ hρ => hexp ρ (Or.inl hρ)) hnc.1
    have i₁ := projInputGen_subst_of_containsRegion_false hval himp himp_none himp_uniq htp_uniq
      hr hc h₁ hsh.2 (fun ρ hρ => hexp ρ (Or.inr hρ)) hnc.2
    simp [i₀.1, i₀.2.1, i₀.2.2, i₁.1, i₁.2.1, i₁.2.2]
  | _, _, _, _, _, .sumLeft hinner _ _, hsh, hexp, hnc => by
    simp only [GTy.nestedMutShapeOkGen, Bool.and_eq_true] at hsh
    simp only [GTy.allExplicitRegions, List.mem_append] at hexp
    simp only [substGTySym_sum, LLBCSharp.Ty.containsRegion, Bool.or_eq_false_iff] at hnc
    exact projInputGen_subst_of_containsRegion_false hval himp himp_none himp_uniq htp_uniq
      hr hc hinner hsh.1 (fun ρ hρ => hexp ρ (Or.inl hρ)) hnc.1
  | _, _, _, _, _, .sumRight hinner _ _, hsh, hexp, hnc => by
    simp only [GTy.nestedMutShapeOkGen, Bool.and_eq_true] at hsh
    simp only [GTy.allExplicitRegions, List.mem_append] at hexp
    simp only [substGTySym_sum, LLBCSharp.Ty.containsRegion, Bool.or_eq_false_iff] at hnc
    exact projInputGen_subst_of_containsRegion_false hval himp himp_none himp_uniq htp_uniq
      hr hc hinner hsh.2 (fun ρ hρ => hexp ρ (Or.inr hρ)) hnc.2
  | _, _, _, _, _, .shared _, _, hexp, hnc => by
    have hsc := hexp r List.mem_cons_self
    rw [hsc.mapRegion_eq, List.mem_singleton] at hc; subst hc
    simp [substGTySym_ref, LLBCSharp.Ty.containsRegion] at hnc
  | _, _, _, _, _, .mutPlain _ _, _, hexp, hnc => by
    have hsc := hexp r List.mem_cons_self
    rw [hsc.mapRegion_eq, List.mem_singleton] at hc; subst hc
    simp [substGTySym_refMut, LLBCSharp.Ty.containsRegion] at hnc
  | _, .refMut ρ' τ_in, _, _, _, .mutNested _ hflat _ hinner, hsh, hexp, hnc => by
    simp only [GTy.nestedMutShapeOkGen] at hsh
    simp only [GTy.allExplicitRegions, List.mem_cons] at hexp
    simp only [substGTySym_refMut, LLBCSharp.Ty.containsRegion, Bool.or_eq_false_iff,
      beq_eq_false_iff_ne] at hnc
    have hρ' := hexp ρ' (Or.inl rfl)
    have hrne : r ≠ ρ' := fun heq => hnc.1 (by rw [heq, hρ'.mapRegion_eq, List.mem_singleton] at hc; exact hc)
    have ih := projInputGen_subst_of_containsRegion_false hval himp himp_none himp_uniq htp_uniq
      hr hc hinner hsh (fun ρ hρ => hexp ρ (Or.inr hρ)) hnc.2
    have hnr : τ_in.containsRegion tps r = false := by
      cases htr : τ_in.containsRegion tps r with
      | false => rfl
      | true =>
        have hc' := (substGTySym_containsRegion_iff_multi hval himp himp_none himp_uniq hsh
          (fun ρ hρ => (hexp ρ (Or.inr hρ)).1) c).mpr ⟨r, htr, hc⟩
        rw [hc'] at hnc; cases hnc.2
    simp [beq_false_of_ne hrne, hnr, ih.1, ih.2.1]
  | _, τ, _, _, _, .symProj hreg _ _ _, hsh, hexp, hnc => by
    have hc' := (substGTySym_containsRegion_iff_multi hval himp himp_none himp_uniq hsh
      (fun ρ hρ => (hexp ρ hρ).1) c).mpr ⟨r, hreg, hc⟩
    rw [hc'] at hnc; cases hnc

private theorem projInputGen_ignore_subst {tps : List TyParamDecl} {fnRegs : List LLBC.RegionVar}
    {θ : TySubst} (hval : ValidTySubstMulti tps fnRegs θ)
    (himp : ∀ tp ∈ tps, tp.noBorrows = false → ∃ r_tp, tp.implicitRegion = some r_tp)
    (himp_none : ∀ tp ∈ tps, tp.noBorrows = true → tp.implicitRegion = none)
    (himp_uniq : ∀ tp ∈ tps, ∀ tp' ∈ tps, tp'.id ≠ tp.id →
      tp.implicitRegion.isSome → tp'.implicitRegion ≠ tp.implicitRegion)
    (htp_uniq : ∀ tp₁ ∈ tps, ∀ tp₂ ∈ tps, tp₁.id = tp₂.id → tp₁.implicitRegion = tp₂.implicitRegion)
    {r c : LLBC.RegionVar} (hr : ScopedReg tps θ r) (hc : c ∈ mapRegion tps θ r)
    {Ω : GState} {allowAny : Bool} {v : GVal} {τ : GTy}
    (hnoReg : τ.containsRegion tps r = false)
    (hsh : τ.nestedMutShapeOkGen tps = true)
    (hexp : ∀ ρ ∈ τ.allExplicitRegions, ExplicitRegScoped tps θ ρ) :
    ∃ dir nest : List LLBCSharp.Val,
      LLBCSharp.ProjInputDag (substGStateFanout tps θ Ω) c allowAny
        (substGValWith false (fun _ => 0) θ v) (substGTySym θ τ) dir nest [] [] ∧
      (noDirectAt c (substGTySym θ τ) = true → dir = []) ∧
      (noMutOrNestedAt allowAny c (substGTySym θ τ) = true → nest = []) ∧
      (noNestBeforeDirDag allowAny c (substGTySym θ τ) = true → dir ++ nest = []) := by
  have hnc : (substGTySym θ τ).containsRegion c = false := by
    by_cases hm : (substGTySym θ τ).containsRegion c = true
    · rw [substGTySym_containsRegion_iff_multi hval himp himp_none himp_uniq hsh
        (fun ρ hρ => (hexp ρ hρ).1) c] at hm
      obtain ⟨r', hr', hcr'⟩ := hm
      have heq := mapRegion_inj_of_scoped_multi hval himp_uniq htp_uniq hr
        (containsRegion_imp_scopedReg_multi himp_none τ hr' hexp) hc hcr'
      subst heq; rw [hnoReg] at hr'; cases hr'
    · exact Bool.eq_false_iff.mpr hm
  exact ⟨[], [], .ignore hnc, fun _ => rfl, fun _ => rfl, fun _ => rfl⟩

theorem projInputGen_substDagFanout {tps : List TyParamDecl} {fnRegs : List LLBC.RegionVar}
    {θ : TySubst} (hval : ValidTySubstMulti tps fnRegs θ)
    (himp : ∀ tp ∈ tps, tp.noBorrows = false → ∃ r_tp, tp.implicitRegion = some r_tp)
    (himp_none : ∀ tp ∈ tps, tp.noBorrows = true → tp.implicitRegion = none)
    (himp_uniq : ∀ tp ∈ tps, ∀ tp' ∈ tps, tp'.id ≠ tp.id →
      tp.implicitRegion.isSome → tp'.implicitRegion ≠ tp.implicitRegion)
    (htp_uniq : ∀ tp₁ ∈ tps, ∀ tp₂ ∈ tps, tp₁.id = tp₂.id → tp₁.implicitRegion = tp₂.implicitRegion)
    {Ω : GState} {regions : List LLBC.RegionVar}
    (huniq : ∀ aid, Ω.UniqueAbsAt aid) (her : ErasedAbsEmptyVals tps θ Ω)
    {r c : LLBC.RegionVar} (hr : ScopedReg tps θ r) (hc : c ∈ mapRegion tps θ r) :
    ∀ {allowAny : Bool} {v : GVal} {τ : GTy} {vs : List GVal} {m p : List GAbsProj},
      ProjInputGen tps r v τ vs m p →
      WellTypedArgGen tps Ω regions allowAny v τ →
      τ.noRawPtrRegionsOf tps = true →
      τ.nestedMutShapeOkGen tps = true →
      (∀ ρ ∈ τ.allExplicitRegions, ExplicitRegScoped tps θ ρ) →
      (allowAny = false → tvarSymProjOk tps θ τ = true) →
      ∃ dir nest : List LLBCSharp.Val,
        LLBCSharp.ProjInputDag (substGStateFanout tps θ Ω) c allowAny
          (substGValWith false (fun _ => 0) θ v) (substGTySym θ τ)
          dir nest (m.filterMap (substGAbsProjAt? tps θ c)) (p.filterMap (substGAbsProjAt? tps θ c)) ∧
        (noDirectAt c (substGTySym θ τ) = true → dir = []) ∧
        (noMutOrNestedAt allowAny c (substGTySym θ τ) = true → nest = []) ∧
        (noNestBeforeDirDag allowAny c (substGTySym θ τ) = true →
          dir ++ nest = vs.map (substGValWith false (fun _ => 0) θ)) := by
  intro allowAny v τ vs m p h hw
  induction hw generalizing vs m p with
  | @symbolic _ _ τ hnoBor _ _ _ =>
    intro _ hsh hexp _
    have hnb := substGTySym_hasBorrows_false_multi hval hnoBor
    have hnc : (substGTySym θ τ).containsRegion c = false := by
      cases hm : (substGTySym θ τ).containsRegion c with
      | false => rfl
      | true =>
        rw [containsRegion_llbc_iff_mem_allRegions, symTy_allRegions_eq_nil_of_hasBorrows_false _ hnb] at hm
        cases hm
    obtain ⟨hvs, hm, hp⟩ := projInputGen_subst_of_containsRegion_false hval himp himp_none himp_uniq
      htp_uniq hr hc h hsh hexp hnc
    exact ⟨[], [], by simp [hm, hp]; exact .ignore hnc, fun _ => rfl, fun _ => rfl, fun _ => by simp [hvs]⟩
  | @pair allowAny v₀ v₁ τ₀ τ₁ _ _ ih₀ ih₁ =>
    intro hnt hsh hexp htv
    cases h with
    | ignore hnoReg =>
      exact projInputGen_ignore_subst hval himp himp_none himp_uniq htp_uniq hr hc hnoReg hsh hexp
    | pair h₀ h₁ =>
      simp only [GTy.noRawPtrRegionsOf, Bool.and_eq_true] at hnt
      simp only [GTy.nestedMutShapeOkGen, Bool.and_eq_true] at hsh
      simp only [GTy.allExplicitRegions, List.mem_append] at hexp
      have htv0 : allowAny = false → tvarSymProjOk tps θ τ₀ = true := fun ha => by
        have := htv ha; simp only [tvarSymProjOk, Bool.and_eq_true] at this; exact this.1
      have htv1 : allowAny = false → tvarSymProjOk tps θ τ₁ = true := fun ha => by
        have := htv ha; simp only [tvarSymProjOk, Bool.and_eq_true] at this; exact this.2
      obtain ⟨d₀, n₀, hp₀, hd₀, hn₀, hbn₀⟩ := ih₀ h₀ hnt.1 hsh.1 (fun ρ hρ => hexp ρ (Or.inl hρ)) htv0
      obtain ⟨d₁, n₁, hp₁, hd₁, hn₁, hbn₁⟩ := ih₁ h₁ hnt.2 hsh.2 (fun ρ hρ => hexp ρ (Or.inr hρ)) htv1
      refine ⟨d₀ ++ d₁, n₀ ++ n₁, ?_, ?_, ?_, ?_⟩
      · dsimp only [substGValWith]
        rw [List.filterMap_append, List.filterMap_append, substGTySym_pair]
        exact .pair hp₀ hp₁
      · intro h'; simp only [substGTySym_pair, noDirectAt, Bool.and_eq_true] at h'
        simp [hd₀ h'.1, hd₁ h'.2]
      · intro h'; cases allowAny <;>
          simp only [noMutOrNestedAt, ↓reduceIte, Bool.false_eq_true, substGTySym_pair,
            noNestedAt, noMutAt, Bool.and_eq_true] at h' ⊢
        · exact by simp [hn₀ h'.1, hn₁ h'.2]
        · exact by simp [hn₀ h'.1, hn₁ h'.2]
      · intro h'; cases allowAny <;>
          simp only [substGTySym_pair, noNestBeforeDirDag, ↓reduceIte, Bool.false_eq_true,
            Bool.and_eq_true, Bool.or_eq_true] at h'
        · rw [List.map_append, ← hbn₀ h'.1.1, ← hbn₁ h'.1.2]
          rcases h'.2 with hnd | hdr
          · rw [hn₀ hnd]; simp [List.append_assoc]
          · rw [hd₁ hdr]; simp [List.append_assoc]
        · rw [List.map_append, ← hbn₀ h'.1.1, ← hbn₁ h'.1.2]
          rcases h'.2 with hnd | hdr
          · rw [hn₀ hnd]; simp [List.append_assoc]
          · rw [projInputDag_allowAny_noShrAt_dir_nil hp₁ hdr]; simp [List.append_assoc]
  | @sumLeft allowAny _ _ τ₀ τ₁ _ heq₁ ih =>
    intro hnt hsh hexp htv
    cases h with
    | ignore hnoReg =>
      exact projInputGen_ignore_subst hval himp himp_none himp_uniq htp_uniq hr hc hnoReg hsh hexp
    | sumLeft hinner _ hnoMut =>
      simp only [GTy.noRawPtrRegionsOf, Bool.and_eq_true] at hnt
      simp only [GTy.nestedMutShapeOkGen, Bool.and_eq_true] at hsh
      simp only [GTy.allExplicitRegions, List.mem_append] at hexp
      have htv0 : allowAny = false → tvarSymProjOk tps θ τ₀ = true := fun ha => by
        have := htv ha; simp only [tvarSymProjOk, Bool.and_eq_true] at this; exact this.1
      obtain ⟨d, n, hp, hd, hn, hbn⟩ := ih hinner hnt.1 hsh.1 (fun ρ hρ => hexp ρ (Or.inl hρ)) htv0
      have hnm : LLBCSharp.giveBackDataTyDag? [c] (substGTySym θ (.sum τ₀ τ₁)) = none :=
        giveBackDataTy?_toSymbolicTy_none [c] _ (giveBackDataTyLLBC?_none_of_not_hasMut hval himp_none himp_uniq
          htp_uniq hr hc (.sum τ₀ τ₁) (by simpa using hnoMut)
          (fun ρ hρ => hexp ρ (List.mem_append.mp hρ)))
      rw [substGTySym_sum] at hnm ⊢
      refine ⟨d, n, .sumLeft hp (eqUpToRegions_substGTySym_of_eqUpToRegions heq₁ θ) hnm, ?_, ?_, ?_⟩
      · intro h'; simp only [noDirectAt, Bool.and_eq_true] at h'; exact hd h'.1
      · intro h'; cases allowAny <;>
          simp only [noMutOrNestedAt, ↓reduceIte, Bool.false_eq_true, noNestedAt, noMutAt,
            Bool.and_eq_true] at h' ⊢
        · exact hn h'.1
        · exact hn h'.1
      · intro h'; simp only [noNestBeforeDirDag, Bool.and_eq_true] at h'; exact hbn h'.1
  | @sumRight allowAny _ _ τ₀ τ₁ _ heq₀ ih =>
    intro hnt hsh hexp htv
    cases h with
    | ignore hnoReg =>
      exact projInputGen_ignore_subst hval himp himp_none himp_uniq htp_uniq hr hc hnoReg hsh hexp
    | sumRight hinner _ hnoMut =>
      simp only [GTy.noRawPtrRegionsOf, Bool.and_eq_true] at hnt
      simp only [GTy.nestedMutShapeOkGen, Bool.and_eq_true] at hsh
      simp only [GTy.allExplicitRegions, List.mem_append] at hexp
      have htv1 : allowAny = false → tvarSymProjOk tps θ τ₁ = true := fun ha => by
        have := htv ha; simp only [tvarSymProjOk, Bool.and_eq_true] at this; exact this.2
      obtain ⟨d, n, hp, hd, hn, hbn⟩ := ih hinner hnt.2 hsh.2 (fun ρ hρ => hexp ρ (Or.inr hρ)) htv1
      have hnm : LLBCSharp.giveBackDataTyDag? [c] (substGTySym θ (.sum τ₀ τ₁)) = none :=
        giveBackDataTy?_toSymbolicTy_none [c] _ (giveBackDataTyLLBC?_none_of_not_hasMut hval himp_none himp_uniq
          htp_uniq hr hc (.sum τ₀ τ₁) (by simpa using hnoMut)
          (fun ρ hρ => hexp ρ (List.mem_append.mp hρ)))
      rw [substGTySym_sum] at hnm ⊢
      refine ⟨d, n, .sumRight hp (eqUpToRegions_substGTySym_of_eqUpToRegions heq₀ θ) hnm, ?_, ?_, ?_⟩
      · intro h'; simp only [noDirectAt, Bool.and_eq_true] at h'; exact hd h'.2
      · intro h'; cases allowAny <;>
          simp only [noMutOrNestedAt, ↓reduceIte, Bool.false_eq_true, noNestedAt, noMutAt,
            Bool.and_eq_true] at h' ⊢
        · exact hn h'.2
        · exact hn h'.2
      · intro h'; simp only [noNestBeforeDirDag, Bool.and_eq_true] at h'; exact hbn h'.2
  | @shared _ ℓ _ τ _ _ _ _ _ _ _ _ | @staticShared ℓ τ _ _ _ _ _ _ _ _ _ _ _ _ _ _ =>
    intro _ hsh hexp _
    cases h with
    | ignore hnoReg =>
      exact projInputGen_ignore_subst hval himp himp_none himp_uniq htp_uniq hr hc hnoReg hsh hexp
    | shared hnoBor =>
      simp only [GTy.allExplicitRegions, List.mem_cons] at hexp
      rw [(hexp _ (Or.inl rfl)).mapRegion_eq, List.mem_singleton] at hc; subst hc
      exact ⟨[.borrowShr ℓ (substGTySym θ τ)], [],
        .shared (substGTySym_hasBorrows_false_multi hval hnoBor),
        fun h' => by rw [substGTySym_ref, noDirectAt, Bool.and_eq_true, bne_iff_ne] at h'; exact absurd rfl h'.1,
        fun _ => rfl, fun _ => by simp [substGValWith]⟩
  | @mutPlain allowAny ℓ _ _ τ _ hnoBor _ _ _ =>
    intro _ hsh hexp _
    cases h with
    | ignore hnoReg =>
      exact projInputGen_ignore_subst hval himp himp_none himp_uniq htp_uniq hr hc hnoReg hsh hexp
    | mutPlain _ hv =>
      simp only [GTy.allExplicitRegions, List.mem_cons] at hexp
      rw [(hexp _ (Or.inl rfl)).mapRegion_eq, List.mem_singleton] at hc; subst hc
      have hnbv := isPlainVal_imp_hasNoBorrows _ (substGValWith_isPlainVal_of_isPlain false (fun _ => 0) θ hv)
      refine ⟨if allowAny then [] else [.borrowMut ℓ (.ignored (substGTySym θ τ))],
        if allowAny then [.borrowMut ℓ (.ignored (substGTySym θ τ))] else [],
        .mut hnbv, ?_, ?_, ?_⟩
      · intro h'; rw [substGTySym_refMut, noDirectAt, bne_iff_ne] at h'; exact absurd rfl h'
      · cases allowAny <;> intro h'
        · rfl
        · change (noMutAt c (substGTySym θ (.refMut c τ))) = true at h'
          rw [substGTySym_refMut, noMutAt] at h'
          simp only [Bool.and_eq_true, bne_iff_ne] at h'
          exact absurd rfl h'.1.1
      · cases allowAny <;> intro _ <;> simp [substGValWith]
    | mutNested hbor _ _ _ => rw [hbor] at hnoBor; cases hnoBor
  | @staticMut ℓ _ τ _ hnoBor _ _ _ _ _ _ _ _ _ =>
    intro _ hsh hexp _
    cases h with
    | ignore hnoReg =>
      exact projInputGen_ignore_subst hval himp himp_none himp_uniq htp_uniq hr hc hnoReg hsh hexp
    | mutPlain _ hv =>
      simp only [GTy.allExplicitRegions, List.mem_cons] at hexp
      rw [(hexp _ (Or.inl rfl)).mapRegion_eq, List.mem_singleton] at hc; subst hc
      have hnbv := isPlainVal_imp_hasNoBorrows _ (substGValWith_isPlainVal_of_isPlain false (fun _ => 0) θ hv)
      refine ⟨[.borrowMut ℓ (.ignored (substGTySym θ τ))], [],
        LLBCSharp.ProjInputDag.mut (allowAny := false) hnbv, ?_, fun _ => rfl, fun _ => by simp [substGValWith]⟩
      intro h'; rw [substGTySym_refMut, noDirectAt, bne_iff_ne] at h'; exact absurd rfl h'
    | mutNested hbor _ _ _ => rw [hbor] at hnoBor; cases hnoBor
  | @mutNested allowAny ℓ v_in ρ' τ_in _ hbor _ _ hw_in ih =>
    intro hnt hsh hexp _
    cases h with
    | ignore hnoReg =>
      exact projInputGen_ignore_subst hval himp himp_none himp_uniq htp_uniq hr hc hnoReg hsh hexp
    | mutPlain hnb _ => rw [hnb] at hbor; cases hbor
    | mutNested _ hflat hnoSelf hinner =>
      simp only [GTy.noRawPtrRegionsOf] at hnt
      simp only [GTy.nestedMutShapeOkGen] at hsh
      simp only [GTy.allExplicitRegions, List.mem_cons] at hexp
      have hρ' := hexp ρ' (Or.inl rfl)
      have hceq_iff : c = ρ' ↔ r = ρ' :=
        ⟨fun h' => mapRegion_inj_of_scoped_multi hval himp_uniq htp_uniq hr (.inl hρ')
          (h' ▸ hc) (by rw [hρ'.mapRegion_eq]; simp),
         fun h' => by rw [h', hρ'.mapRegion_eq, List.mem_singleton] at hc; exact hc⟩
      cases hb : (substGTySym θ τ_in).hasBorrows with
      | false =>
        by_cases hcp : c = ρ'
        · subst hcp
          have hrp := hceq_iff.mp rfl
          have hw_c := wellTypedArgGen_substDagFanout hval himp himp_none himp_uniq her huniq hw_in
            hsh hnt (fun ρ hρ => hexp ρ (Or.inr hρ)) (fun h => by cases h)
          have hnbv := isPlainVal_imp_hasNoBorrows _
            (wellTypedArgDag_hasBorrows_false_plain hw_c hb (substGTySym_noRawPtrRegions_multi hval τ_in hnt)).1
          refine ⟨if allowAny then [] else [.borrowMut ℓ (.ignored (substGTySym θ τ_in))],
            if allowAny then [.borrowMut ℓ (.ignored (substGTySym θ τ_in))] else [], ?_, ?_, ?_, ?_⟩
          · simpa [hrp, substGTySym_refMut, substGValWith] using LLBCSharp.ProjInputDag.mut (allowAny := allowAny) hnbv
          · intro h'; simp [substGTySym_refMut, noDirectAt] at h'
          · cases allowAny <;> intro h'
            · rfl
            · simp [noMutOrNestedAt, substGTySym_refMut, noMutAt] at h'
          · cases allowAny <;> intro _ <;> simp [hrp, substGValWith]
        · have hrp : r ≠ ρ' := fun heq => hcp (hceq_iff.mpr heq)
          have hnc_in : (substGTySym θ τ_in).containsRegion c = false := by
            cases hm : (substGTySym θ τ_in).containsRegion c with
            | false => rfl
            | true =>
              rw [containsRegion_llbc_iff_mem_allRegions, symTy_allRegions_eq_nil_of_hasBorrows_false _ hb] at hm
              cases hm
          have hnc : (substGTySym θ (.refMut ρ' τ_in)).containsRegion c = false := by
            simp [substGTySym_refMut, LLBCSharp.Ty.containsRegion, hcp, hnc_in]
          have hri := projInputGen_subst_of_containsRegion_false hval himp himp_none himp_uniq
            htp_uniq hr hc hinner hsh (fun ρ hρ => hexp ρ (Or.inr hρ)) hnc_in
          have hnr_in : τ_in.containsRegion tps r = false := by
            cases htc : τ_in.containsRegion tps r with
            | false => rfl
            | true =>
              have hc' := (substGTySym_containsRegion_iff_multi hval himp himp_none himp_uniq hsh
                (fun ρ hρ => (hexp ρ (Or.inr hρ)).1) c).mpr ⟨r, htc, hc⟩
              rw [hc'] at hnc_in; cases hnc_in
          refine ⟨[], [], ?_, fun _ => rfl, fun _ => rfl, fun _ => by simp [hrp, hri.1]⟩
          simpa [hrp, hnr_in, hri.2.1, hri.2.2] using LLBCSharp.ProjInputDag.ignore hnc
      | true =>
        obtain ⟨id, in_n, hp_in, _, _, hbn_in⟩ := ih hinner hnt hsh (fun ρ hρ => hexp ρ (Or.inr hρ)) (fun h => by cases h)
        have hp_nil := projInputGen_pipe_nil_of_flatMutGen hinner hflat
        have hsh_in : (substGTySym θ τ_in).nestedMutShapeOk = true :=
          substGTySym_nestedMutShapeOk_multi hval τ_in (flatMutGen_imp_nestedMutShapeOkGen hflat)
        have hnoSelf' : (substGTySym θ τ_in).containsRegion ρ' = false := by
          by_cases hcr : (substGTySym θ τ_in).containsRegion ρ' = true
          · rw [substGTySym_containsRegion_iff_multi hval himp himp_none himp_uniq hsh
              (fun ρ hρ => (hexp ρ (Or.inr hρ)).1) ρ'] at hcr
            obtain ⟨r', hr', hcr'⟩ := hcr
            have hr'_eq := mapRegion_inj_of_scoped_multi hval himp_uniq htp_uniq
              (containsRegion_imp_scopedReg_multi himp_none τ_in hr' (fun ρ hρ => hexp ρ (Or.inr hρ)))
              (.inl hρ') hcr' (by rw [hρ'.mapRegion_eq]; simp)
            subst hr'_eq; rw [hnoSelf] at hr'; cases hr'
          · exact Bool.eq_false_iff.mpr hcr
        have hcr_iff : (substGTySym θ τ_in).containsRegion c = true ↔ τ_in.containsRegion tps r = true :=
          ⟨fun hc' => by
            rw [substGTySym_containsRegion_iff_multi hval himp himp_none himp_uniq hsh
              (fun ρ hρ => (hexp ρ (Or.inr hρ)).1) c] at hc'
            obtain ⟨r', hr', hcr'⟩ := hc'
            exact (mapRegion_inj_of_scoped_multi hval himp_uniq htp_uniq hr
              (containsRegion_imp_scopedReg_multi himp_none τ_in hr' (fun ρ hρ => hexp ρ (Or.inr hρ))) hc hcr') ▸ hr',
           fun hr' => (substGTySym_containsRegion_iff_multi hval himp himp_none himp_uniq hsh
             (fun ρ hρ => (hexp ρ (Or.inr hρ)).1) c).mpr ⟨r, hr', hc⟩⟩
        by_cases hcp : c = ρ'
        · have hrp := hceq_iff.mp hcp
          refine ⟨if allowAny then [] else [.borrowMut ℓ (.ignored (substGTySym θ τ_in))],
            if allowAny then [.borrowMut ℓ (.ignored (substGTySym θ τ_in))] else [], ?_, ?_, ?_, ?_⟩
          · cases allowAny
            · simpa [hcp, hrp, substGTySym_refMut, substGValWith] using
                LLBCSharp.ProjInputDag.mutNested (allowAny := false) (ℓ := ℓ) hb hsh_in hnoSelf' hp_in
            · simpa [hcp, hrp, substGTySym_refMut, substGValWith] using
                LLBCSharp.ProjInputDag.mutNested (allowAny := true) (ℓ := ℓ) hb hsh_in hnoSelf' hp_in
          · intro h'; simp [substGTySym_refMut, noDirectAt, hcp] at h'
          · cases allowAny <;> intro h'
            · rfl
            · simp [noMutOrNestedAt, substGTySym_refMut, noMutAt, hcp] at h'
          · cases allowAny <;> intro _ <;> simp [hrp, substGValWith]
        · have hrp : r ≠ ρ' := fun heq => hcp (hceq_iff.mpr heq)
          have hcin_bool : (substGTySym θ τ_in).containsRegion c = τ_in.containsRegion tps r :=
            Bool.eq_iff_iff.mpr hcr_iff
          refine ⟨[], id ++ in_n, ?_, fun _ => rfl, ?_, ?_⟩
          · have hmn := LLBCSharp.ProjInputDag.mutNested (allowAny := allowAny) (ℓ := ℓ) hb hsh_in hnoSelf' hp_in
            simp only [hcin_bool] at hmn
            cases htr : τ_in.containsRegion tps r
            · simpa [htr, beq_false_of_ne hcp, beq_false_of_ne hrp, hp_nil, substGValWith] using hmn
            · have hp_eq : [GAbsProj.pendingProjLoans ℓ τ_in [r]].filterMap (substGAbsProjAt? tps θ c) =
                  [LLBCSharp.AbsProj.pendingProjLoans ℓ (substGTySym θ τ_in) [c]] := by
                have hc_τ : (substGTySym θ τ_in).containsRegion c = true := by rw [hcin_bool, htr]
                dsimp only [List.filterMap, substGAbsProjAt?]
                simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil,
                  List.contains_iff_mem.mpr hc, hc_τ, Bool.and_self, ↓reduceIte]
              simp only [hrp, hcp, htr, beq_false_of_ne hcp, beq_false_of_ne hrp, bne_iff_ne, ne_eq,
                not_false_eq_true, Bool.false_and, Bool.and_true, Bool.false_eq_true, ↓reduceIte,
                hp_nil, List.append_nil, substGValWith, substGTySym_refMut] at hmn ⊢
              rw [hp_eq]; exact hmn
          · intro h'; cases allowAny <;>
              simp only [noMutOrNestedAt, ↓reduceIte, Bool.false_eq_true, substGTySym_refMut,
                noNestedAt, noMutAt, Bool.and_eq_true, Bool.not_eq_true'] at h'
            · cases htr : τ_in.containsRegion tps r
              · have rnil := projInputDag_eq_nil_of_not_containsRegion hp_in (by rw [hcin_bool, htr])
                simp [rnil.1, rnil.2.1]
              · simp [Ne.symm hcp, hb, hsh_in, hcin_bool, htr] at h'
            · cases htr : τ_in.containsRegion tps r
              · have rnil := projInputDag_eq_nil_of_not_containsRegion hp_in (by rw [hcin_bool, htr])
                simp [rnil.1, rnil.2.1]
              · simp [hb, hsh_in, hcin_bool, htr] at h'
          · intro h'; simp only [substGTySym_refMut, noNestBeforeDirDag] at h'
            simp [hrp, hbn_in h']
  | @symProj allowAny σ τ_sv τ _ _ _ _ hhead _ _ =>
    intro _ hsh hexp htv
    cases h with
    | ignore hnoReg =>
      exact projInputGen_ignore_subst hval himp himp_none himp_uniq htp_uniq hr hc hnoReg hsh hexp
    | symProj hreg hflat hnoRefInRef heq =>
      have hc' : (substGTySym θ τ).containsRegion c = true :=
        (substGTySym_containsRegion_iff_multi hval himp himp_none himp_uniq hsh
          (fun ρ hρ => (hexp ρ hρ).1) c).mpr ⟨r, hreg, hc⟩
      have hbor : (substGTySym θ τ).hasBorrows = true := by
        cases hb : (substGTySym θ τ).hasBorrows
        · rw [containsRegion_llbc_iff_mem_allRegions, symTy_allRegions_eq_nil_of_hasBorrows_false _ hb] at hc'
          cases hc'
        · rfl
      have heq' := eqUpToRegions_substGTySym_of_eqUpToRegions heq θ
      have hbor_sv : (substGTySym θ τ_sv).hasBorrows = true := by
        cases hb : (substGTySym θ τ_sv).hasBorrows
        · exfalso
          have hnil := symTy_allRegions_eq_nil_of_hasBorrows_false _ hb
          have hlen := heq'.allRegions_length
          rw [hnil, List.length_nil, Eq.comm, List.length_eq_zero_iff] at hlen
          rw [containsRegion_llbc_iff_mem_allRegions, hlen] at hc'; cases hc'
        · rfl
      have hflat' := substGTySym_flatMut_of_flatMutGen_multi hval hflat
      have hnoRef' := substGTySym_noRefInRef_of_noRefInRefGen_multi hval hnoRefInRef
      refine ⟨[], [], ?_, fun _ => rfl, fun _ => rfl, fun _ => rfl⟩
      have hp_eq : [GAbsProj.projBorrows σ τ [r]].filterMap (substGAbsProjAt? tps θ c) =
          [LLBCSharp.AbsProj.projBorrows σ (substGTySym θ τ) [c]] := by
        dsimp only [List.filterMap, substGAbsProjAt?]
        simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil,
          List.contains_iff_mem.mpr hc, hc', Bool.and_self, ↓reduceIte]
      rw [hp_eq]
      cases hallow : allowAny
      · have hhead' : τ.isSymProjHeadGen = true ∨ ∃ α, τ = .tvar α := by
          rcases hhead with h' | h'
          · rw [hallow] at h'; cases h'
          · exact h'
        have hhd := tvarSymProjOk_isSymProjHeadDag hval τ hsh hhead' (htv hallow) hbor
        simpa [substGValWith, hbor_sv] using
          LLBCSharp.ProjInputDag.symProj (allowAny := false) hc' hflat' heq' hhd hnoRef'
      · have hsh_c := substGTySym_nestedMutShapeOk_multi hval τ (flatMutGen_imp_nestedMutShapeOkGen hflat)
        simpa [substGValWith, hbor_sv] using
          LLBCSharp.ProjInputDag.symProjInner hc' hsh_c heq' hnoRef'

theorem projInputsGen_substDagFanout {tps : List TyParamDecl} {fnRegs : List LLBC.RegionVar}
    {θ : TySubst} (hval : ValidTySubstMulti tps fnRegs θ)
    (himp : ∀ tp ∈ tps, tp.noBorrows = false → ∃ r_tp, tp.implicitRegion = some r_tp)
    (himp_none : ∀ tp ∈ tps, tp.noBorrows = true → tp.implicitRegion = none)
    (himp_uniq : ∀ tp ∈ tps, ∀ tp' ∈ tps, tp'.id ≠ tp.id →
      tp.implicitRegion.isSome → tp'.implicitRegion ≠ tp.implicitRegion)
    (htp_uniq : ∀ tp₁ ∈ tps, ∀ tp₂ ∈ tps, tp₁.id = tp₂.id → tp₁.implicitRegion = tp₂.implicitRegion)
    {Ω : GState} {regions : List LLBC.RegionVar}
    (huniq : ∀ aid, Ω.UniqueAbsAt aid) (her : ErasedAbsEmptyVals tps θ Ω)
    {r c : LLBC.RegionVar} (hr : ScopedReg tps θ r) (hc : c ∈ mapRegion tps θ r) :
    ∀ {vs : List GVal} {τs : List GTy} {vs_out : List GVal} {ms ps : List GAbsProj},
      ProjInputsGen tps r vs τs vs_out ms ps →
      WellTypedArgsGen tps Ω regions vs τs →
      (∀ τ ∈ τs, τ.noRawPtrRegionsOf tps = true) →
      (∀ τ ∈ τs, τ.nestedMutShapeOkGen tps = true) →
      (∀ τ ∈ τs, ∀ ρ ∈ τ.allExplicitRegions, ExplicitRegScoped tps θ ρ) →
      (∀ τ ∈ τs, tvarSymProjOk tps θ τ = true) →
      ∃ dirs nests : List LLBCSharp.Val,
        LLBCSharp.ProjInputsDag (substGStateFanout tps θ Ω) c
          (vs.map (substGValWith false (fun _ => 0) θ)) (τs.map (substGTySym θ))
          dirs nests (ms.filterMap (substGAbsProjAt? tps θ c)) (ps.filterMap (substGAbsProjAt? tps θ c)) ∧
        (noNestBeforeDirDagList c (τs.map (substGTySym θ)) = true →
          dirs ++ nests = vs_out.map (substGValWith false (fun _ => 0) θ))
  | [], [], _, _, _, .nil, .nil, _, _, _, _ => ⟨[], [], .nil, fun _ => rfl⟩
  | _ :: _, τ :: τs, _, _, _, .cons hh ht, .cons wh wt, hnt, hsh, hexp, htv => by
    obtain ⟨dh, nh, hph, _, hnh, hbnh⟩ := projInputGen_substDagFanout hval himp himp_none himp_uniq
      htp_uniq huniq her hr hc hh wh (hnt τ List.mem_cons_self) (hsh τ List.mem_cons_self)
      (hexp τ List.mem_cons_self) (fun _ => htv τ List.mem_cons_self)
    obtain ⟨dt, nt, hpt, hbnt⟩ := projInputsGen_substDagFanout hval himp himp_none himp_uniq
      htp_uniq huniq her hr hc ht wt
      (fun τ' hτ' => hnt τ' (List.mem_cons_of_mem _ hτ'))
      (fun τ' hτ' => hsh τ' (List.mem_cons_of_mem _ hτ'))
      (fun τ' hτ' => hexp τ' (List.mem_cons_of_mem _ hτ'))
      (fun τ' hτ' => htv τ' (List.mem_cons_of_mem _ hτ'))
    refine ⟨dh ++ dt, nh ++ nt, ?_, ?_⟩
    · simp only [List.map_cons, List.filterMap_append]; exact .cons hph hpt
    · intro h'; simp only [List.map_cons, noNestBeforeDirDagList, Bool.and_eq_true, Bool.or_eq_true] at h'
      rw [List.map_append, ← hbnh h'.1.1, ← hbnt h'.2]
      rcases h'.1.2 with hnh_c | hdt_c
      · rw [hnh hnh_c]; simp [List.append_assoc]
      · rw [List.all_eq_true] at hdt_c
        have hdt_nil : dt = [] := by
          clear hph hnh hbnh hbnt
          have hgen : ∀ {vs' : List GVal} {τs' : List GTy} {dt' nt' : List LLBCSharp.Val}
              {p' q' : List LLBCSharp.AbsProj},
              LLBCSharp.ProjInputsDag (substGStateFanout tps θ Ω) c
                (vs'.map (substGValWith false (fun _ => 0) θ)) (τs'.map (substGTySym θ))
                dt' nt' p' q' →
              (∀ τ' ∈ τs', noDirectAt c (substGTySym θ τ') = true) → dt' = [] := by
            intro vs' τs'
            induction vs' generalizing τs' with
            | nil =>
              intro dt' nt' p' q' hpi _; cases τs' <;> cases hpi; rfl
            | cons vh vt ihv =>
              intro dt' nt' p' q' hpi hall
              cases τs' with
              | nil => cases hpi
              | cons τh τt =>
                simp only [List.map_cons] at hpi
                cases hpi with
                | cons hhi hti =>
                  have hd1 := projInputDag_noDirectAt_dir_nil hhi (hall τh List.mem_cons_self)
                  have hd2 := ihv hti (fun τ' hτ' => hall τ' (List.mem_cons_of_mem _ hτ'))
                  simp [hd1, hd2]
          exact hgen hpt (fun τ' hτ' => hdt_c _ (List.mem_map.mpr ⟨τ', hτ', rfl⟩))
        rw [hdt_nil]; simp [List.append_assoc]

private theorem collectNestedOuterRegionsDag_nil_pair_sum {xs₀ xs₁ : List LLBC.RegionVar}
    (h : (xs₀ ++ xs₁).eraseDups = []) : xs₀ = [] ∧ xs₁ = [] := by
  have h1 : xs₀ ++ xs₁ = [] := by
    cases h_eq : xs₀ ++ xs₁ with
    | nil => rfl
    | cons a _ =>
      have hm : a ∈ (xs₀ ++ xs₁).eraseDups := List.mem_eraseDups.mpr (by rw [h_eq]; exact List.mem_cons_self)
      rw [h] at hm; cases hm
  exact List.append_eq_nil_iff.mp h1

theorem projInputDag_to_projInput {Ωc : LLBCSharp.State} {c : LLBC.RegionVar}
    {regs : List LLBC.RegionVar} :
    ∀ {v : LLBCSharp.Val} {τ : LLBCSharp.Ty}
      {dir nest : List LLBCSharp.Val} {projs pipe : List LLBCSharp.AbsProj},
      LLBCSharp.ProjInputDag Ωc c false v τ dir nest projs pipe →
      τ.staticShapeOk = true →
      (∀ c', τ.containsRegion c' = true → c' = LLBCSharp.staticRegion ∨ c' ∈ regs) →
      (∀ c' ∈ regs, τ.collectNestedOuterRegionsDag c' = []) →
      LLBCSharp.ProjInput Ωc c v τ dir projs ∧ nest = [] ∧ pipe = []
  | _, _, _, _, _, _, .ignore hno, _, _, _ => ⟨.ignore hno, rfl, rfl⟩
  | _, _, _, _, _, _, .pair h₀ h₁, hst, hregs, hno => by
    simp only [LLBCSharp.Ty.staticShapeOk, Bool.and_eq_true] at hst
    simp only [LLBCSharp.Ty.collectNestedOuterRegionsDag] at hno
    have hno' : ∀ c' ∈ regs, _ := fun c' hc' => collectNestedOuterRegionsDag_nil_pair_sum (hno c' hc')
    have r₀ := projInputDag_to_projInput h₀ hst.1
      (fun c' hc' => hregs c' (by simp [LLBCSharp.Ty.containsRegion, hc'])) (fun c' hc' => (hno' c' hc').1)
    have r₁ := projInputDag_to_projInput h₁ hst.2
      (fun c' hc' => hregs c' (by simp [LLBCSharp.Ty.containsRegion, hc'])) (fun c' hc' => (hno' c' hc').2)
    exact ⟨.pair r₀.1 r₁.1, by simp [r₀.2.1, r₁.2.1], by simp [r₀.2.2, r₁.2.2]⟩
  | _, _, _, _, _, _, .sumLeft hinner heq₁ hnm, hst, hregs, hno => by
    simp only [LLBCSharp.Ty.staticShapeOk, Bool.and_eq_true] at hst
    simp only [LLBCSharp.Ty.collectNestedOuterRegionsDag] at hno
    have r₀ := projInputDag_to_projInput hinner hst.1.2
      (fun c' hc' => hregs c' (by simp [LLBCSharp.Ty.containsRegion, hc']))
      (fun c' hc' => (collectNestedOuterRegionsDag_nil_pair_sum (hno c' hc')).1)
    exact ⟨.sumLeft r₀.1 heq₁ hnm, r₀.2.1, r₀.2.2⟩
  | _, _, _, _, _, _, .sumRight hinner heq₀ hnm, hst, hregs, hno => by
    simp only [LLBCSharp.Ty.staticShapeOk, Bool.and_eq_true] at hst
    simp only [LLBCSharp.Ty.collectNestedOuterRegionsDag] at hno
    have r₁ := projInputDag_to_projInput hinner hst.2
      (fun c' hc' => hregs c' (by simp [LLBCSharp.Ty.containsRegion, hc']))
      (fun c' hc' => (collectNestedOuterRegionsDag_nil_pair_sum (hno c' hc')).2)
    exact ⟨.sumRight r₁.1 heq₀ hnm, r₁.2.1, r₁.2.2⟩
  | _, _, _, _, _, _, .shared hnb, _, _, _ => ⟨.shared hnb, rfl, rfl⟩
  | _, _, _, _, _, _, .sharedOpaque hmem hfl hbor heq hnt, _, _, _ => ⟨.sharedOpaque hmem hfl hbor heq hnt, rfl, rfl⟩
  | _, _, _, _, _, _, .sharedNested (τ_in := τ_in) hbor hunf heq hfind hinner, hst, hregs, hno => by
    have hst_in : τ_in.staticShapeOk = true := by
      dsimp only [LLBCSharp.Ty.staticShapeOk] at hst
      split at hst
      · simp [hbor] at hst
      · simp only [Bool.and_eq_true] at hst; exact hst.2
    have r := projInputDag_to_projInput hinner hst_in
      (fun c' hc' => hregs c' (by simp [LLBCSharp.Ty.containsRegion, hc']))
      (fun c' hc' => hno c' hc')
    exact ⟨.sharedNested hbor hunf heq hfind r.1, r.2.1, r.2.2⟩
  | _, _, _, _, _, _, .mut hnb, _, _, _ => ⟨.mut hnb, rfl, rfl⟩
  | _, _, _, _, _, _, .mutNested (ρ' := ρ') (τ_in := τ_in) hbor hshape hnoSelf _, hst, hregs, hno => by
    exfalso
    have hnot_st : τ_in.containsRegion LLBCSharp.staticRegion = false := by
      dsimp only [LLBCSharp.Ty.staticShapeOk] at hst
      split at hst
      · simp [hbor] at hst
      · simp only [Bool.and_eq_true, Bool.not_eq_true'] at hst; exact hst.1
    cases hreg_eq : τ_in.allRegions with
    | nil => exact symTy_allRegions_ne_nil_of_hasBorrows_true τ_in hbor hreg_eq
    | cons c₀ _ =>
      have hc_mem : c₀ ∈ τ_in.allRegions := by rw [hreg_eq]; exact List.mem_cons_self
      have hc_con : τ_in.containsRegion c₀ = true := (containsRegion_llbc_iff_mem_allRegions τ_in c₀).mpr hc_mem
      have hc_ne_st : c₀ ≠ LLBCSharp.staticRegion := fun heq => by
        subst heq; rw [hc_con] at hnot_st; cases hnot_st
      have hc_reg : c₀ ∈ regs := (hregs c₀ (by simp [LLBCSharp.Ty.containsRegion, hc_con])).elim
        (fun heq => absurd heq hc_ne_st) id
      have hne : (ρ' != c₀) = true := by
        rw [bne_iff_ne]; intro heq; subst heq; rw [hc_con] at hnoSelf; cases hnoSelf
      have hcol := hno c₀ hc_reg
      dsimp only [LLBCSharp.Ty.collectNestedOuterRegionsDag] at hcol
      simp only [hne, hbor, hshape, hc_con, Bool.and_self, ↓reduceIte] at hcol
      have hm : ρ' ∈ (ρ' :: τ_in.collectNestedOuterRegionsDag c₀).eraseDups :=
        List.mem_eraseDups.mpr List.mem_cons_self
      rw [hcol] at hm; cases hm
  | _, _, _, _, _, _, .symProj hreg hflat heq hhead hnr, _, _, _ =>
    ⟨.symProj hreg hflat heq (symProjHeadDag_eq_symProjHead _ ▸ hhead) hnr, rfl, rfl⟩

theorem projInputsDag_to_projInputs {Ωc : LLBCSharp.State} {c : LLBC.RegionVar}
    {regs : List LLBC.RegionVar} :
    ∀ {vs : List LLBCSharp.Val} {τs : List LLBCSharp.Ty}
      {dir nest : List LLBCSharp.Val} {projs pipe : List LLBCSharp.AbsProj},
      LLBCSharp.ProjInputsDag Ωc c vs τs dir nest projs pipe →
      (∀ τ ∈ τs, τ.staticShapeOk = true) →
      (∀ τ ∈ τs, ∀ c', τ.containsRegion c' = true → c' = LLBCSharp.staticRegion ∨ c' ∈ regs) →
      (∀ τ ∈ τs, ∀ c' ∈ regs, τ.collectNestedOuterRegionsDag c' = []) →
      LLBCSharp.ProjInputs Ωc c vs τs dir projs ∧ nest = [] ∧ pipe = []
  | [], [], _, _, _, _, .nil, _, _, _ => ⟨.nil, rfl, rfl⟩
  | _ :: _, τ :: _, _, _, _, _, .cons hh ht, hst, hregs, hno => by
    have rh := projInputDag_to_projInput hh (hst τ List.mem_cons_self)
      (hregs τ List.mem_cons_self) (hno τ List.mem_cons_self)
    have rt := projInputsDag_to_projInputs ht
      (fun τ' hτ' => hst τ' (List.mem_cons_of_mem _ hτ'))
      (fun τ' hτ' => hregs τ' (List.mem_cons_of_mem _ hτ'))
      (fun τ' hτ' => hno τ' (List.mem_cons_of_mem _ hτ'))
    exact ⟨.cons rh.1 rt.1, by simp [rh.2.1, rt.2.1], by simp [rh.2.2, rt.2.2]⟩

private theorem hasBorrows_false_imp_shape :
    ∀ (τ : LLBCSharp.Ty), τ.hasBorrows = false →
      τ.flatMut = true ∧ τ.noRefInRef = true ∧ τ.hasTopRef = false
  | .bool, _ | .int, _ | .unit, _ | .rawPtr _, _ => ⟨rfl, rfl, rfl⟩
  | .pair τ₀ τ₁, h => by
    simp only [LLBCSharp.Ty.hasBorrows, Bool.or_eq_false_iff] at h
    have i₀ := hasBorrows_false_imp_shape τ₀ h.1
    have i₁ := hasBorrows_false_imp_shape τ₁ h.2
    exact ⟨by simp [LLBCSharp.Ty.flatMut, i₀.1, i₁.1],
      by simp [LLBCSharp.Ty.noRefInRef, i₀.2.1, i₁.2.1],
      by simp [LLBCSharp.Ty.hasTopRef, i₀.2.2, i₁.2.2]⟩
  | .sum τ₀ τ₁, h => by
    simp only [LLBCSharp.Ty.hasBorrows, Bool.or_eq_false_iff] at h
    have i₀ := hasBorrows_false_imp_shape τ₀ h.1
    have i₁ := hasBorrows_false_imp_shape τ₁ h.2
    exact ⟨by simp [LLBCSharp.Ty.flatMut, i₀.1, i₁.1],
      by simp [LLBCSharp.Ty.noRefInRef, i₀.2.1, i₁.2.1],
      by simp [LLBCSharp.Ty.hasTopRef, i₀.2.2, i₁.2.2]⟩
  | .ref _ _, h | .refMut _ _, h => by simp [LLBCSharp.Ty.hasBorrows] at h
  | .unsafeCell τ, h => by
    dsimp only [LLBCSharp.Ty.hasBorrows] at h
    have i := hasBorrows_false_imp_shape τ h
    exact ⟨by simp [LLBCSharp.Ty.flatMut, h], by simp [LLBCSharp.Ty.noRefInRef, i.2.1], rfl⟩
  | .adt s, h => by
    dsimp only [LLBCSharp.Ty.hasBorrows] at h
    rw [LLBC.AdtSpec.hasBorrows_eq, Bool.or_eq_false_iff] at h
    refine ⟨?_, rfl, rfl⟩
    dsimp only [LLBCSharp.Ty.flatMut]
    rw [LLBC.AdtSpec.flatMut_eq]; simp [h.2]

private theorem containsSym_substGAbsProjAt?_mem {tps : List TyParamDecl} {θ : TySubst}
    {c : LLBC.RegionVar} {pg : GAbsProj} {pc : LLBCSharp.AbsProj} {σ : LLBCSharp.SymId}
    (h : substGAbsProjAt? tps θ c pg = some pc) (hs : pc.containsSym σ = true) :
    pg.containsSym σ = true := by
  cases pg <;> dsimp only [substGAbsProjAt?] at h <;> split at h
  · cases h; simpa [LLBCSharp.AbsProj.containsSym, GAbsProj.containsSym] using hs
  · cases h
  · cases h; simpa [LLBCSharp.AbsProj.containsSym, GAbsProj.containsSym] using hs
  · cases h
  · cases h; simp [LLBCSharp.AbsProj.containsSym] at hs
  · cases h
  · cases h; simp [LLBCSharp.AbsProj.containsSym] at hs
  · cases h

private theorem containsLoan_substGAbsProjAt?_mem {tps : List TyParamDecl} {θ : TySubst}
    {c : LLBC.RegionVar} {pg : GAbsProj} {pc : LLBCSharp.AbsProj} {ℓ : LLBC.Loan}
    (h : substGAbsProjAt? tps θ c pg = some pc) (hl : pc.containsLoan ℓ = true) :
    pg.containsLoan ℓ = true := by
  cases pg <;> dsimp only [substGAbsProjAt?] at h <;> split at h
  · cases h; simp [LLBCSharp.AbsProj.containsLoan] at hl
  · cases h
  · cases h; simp [LLBCSharp.AbsProj.containsLoan] at hl
  · cases h
  · cases h; simpa [LLBCSharp.AbsProj.containsLoan, GAbsProj.containsLoan] using hl
  · cases h
  · cases h; simpa [LLBCSharp.AbsProj.containsLoan, GAbsProj.containsLoan] using hl
  · cases h

private theorem projOutputGen_scoped_split {tps : List TyParamDecl} {fnRegs : List LLBC.RegionVar}
    {θ : TySubst} (hval : ValidTySubstMulti tps fnRegs θ)
    (himp_uniq : ∀ tp ∈ tps, ∀ tp' ∈ tps, tp'.id ≠ tp.id →
      tp.implicitRegion.isSome → tp'.implicitRegion ≠ tp.implicitRegion)
    (htp_uniq : ∀ tp₁ ∈ tps, ∀ tp₂ ∈ tps, tp₁.id = tp₂.id → tp₁.implicitRegion = tp₂.implicitRegion)
    {Ω : GState} :
    ∀ {τ : GTy} {v : GVal} {A : LLBC.RegionVar → List GVal × List GAbsProj}
      {P M : LLBC.RegionVar → List GAbsProj},
      ProjOutputGen tps Ω τ v A P M →
      (∀ ρ ∈ τ.allExplicitRegions, ExplicitRegScoped tps θ ρ) →
      (∀ r, ExplicitRegScoped tps θ r → P r = [] ∧ M r = []) ∧
      (∀ r, (∃ tp ∈ tps, tp.noBorrows = false ∧ tp.implicitRegion = some r) → A r = ([], []))
  | _, _, _, _, _, .symbolic _ _, _ => ⟨fun _ _ => ⟨rfl, rfl⟩, fun _ _ => rfl⟩
  | _, _, _, _, _, .pair h₀ h₁ _, hexp => by
    simp only [GTy.allExplicitRegions, List.mem_append] at hexp
    have i₀ := projOutputGen_scoped_split hval himp_uniq htp_uniq h₀ (fun ρ hρ => hexp ρ (Or.inl hρ))
    have i₁ := projOutputGen_scoped_split hval himp_uniq htp_uniq h₁ (fun ρ hρ => hexp ρ (Or.inr hρ))
    refine ⟨fun r hr => ?_, fun r hr => ?_⟩
    · simp [(i₀.1 r hr).1, (i₁.1 r hr).1, (i₀.1 r hr).2, (i₁.1 r hr).2]
    · simp [i₀.2 r hr, i₁.2 r hr]
  | .ref ρ _, _, _, _, _, .shared _ _ _, hexp => by
    have hρ := hexp ρ List.mem_cons_self
    refine ⟨fun _ _ => ⟨rfl, rfl⟩, fun r ⟨tp, htp, _, himp_r⟩ => ?_⟩
    have hne : r ≠ ρ := fun heq => by subst heq; exact hρ.1 tp htp himp_r
    simp [beq_false_of_ne hne]
  | .refMut ρ _, _, _, _, _, .mutPlain _ _ _, hexp => by
    have hρ := hexp ρ List.mem_cons_self
    refine ⟨fun _ _ => ⟨rfl, rfl⟩, fun r ⟨tp, htp, _, himp_r⟩ => ?_⟩
    have hne : r ≠ ρ := fun heq => by subst heq; exact hρ.1 tp htp himp_r
    simp [beq_false_of_ne hne]
  | .refMut ρ (.tvar _), _, _, _, _, .mutNestedTvar (r_tp := r_tp) htp hnb hreg _ _ _, hexp => by
    have hρ := hexp ρ List.mem_cons_self
    refine ⟨fun r hr => ?_, fun r ⟨tp', htp', _, himp_r⟩ => ?_⟩
    · have hne : r ≠ r_tp := fun heq => by subst heq; exact hr.1 _ htp hreg
      simp [beq_false_of_ne hne]
    · have hne : r ≠ ρ := fun heq => by subst heq; exact hρ.1 tp' htp' himp_r
      simp [beq_false_of_ne hne]
  | _, _, _, _, _, .symProjTvar (r_tp := r_tp) htp _ hreg _, _ => by
    refine ⟨fun r hr => ?_, fun _ _ => rfl⟩
    have hne : r ≠ r_tp := fun heq => by subst heq; exact hr.1 _ htp hreg
    simp [beq_false_of_ne hne]
  | .adt s, _, _, _, _, .symProjAdt _ _ _, hexp => by
    rcases s with ⟨nm, args, szm1, m, fr, se, sy, cp, rs, bms⟩
    refine ⟨fun _ _ => ⟨rfl, rfl⟩, fun r ⟨tp, htp, _, himp_r⟩ => ?_⟩
    have hnot : rs.contains r = false := by
      cases hc : rs.contains r
      · rfl
      · have hm : r ∈ (GTy.adt (.mk nm args szm1 m fr se sy cp rs bms)).allExplicitRegions :=
          List.mem_append.mpr (Or.inl (List.contains_iff_mem.mp hc))
        exact absurd himp_r ((hexp r hm).1 tp htp)
    have hrn : r ∉ rs := fun hm => by
      rw [← List.contains_iff_mem] at hm
      exact Bool.noConfusion (hm.symm.trans hnot)
    simp only [GAdtSpec.regionArgs, hnot, Bool.false_eq_true, ↓reduceIte]

private theorem gAbsMap_containsSym_pair_left {A₀ A₁ : LLBC.RegionVar → List GVal × List GAbsProj}
    {P₀ P₁ M₀ M₁ : LLBC.RegionVar → List GAbsProj} {σ : LLBCSharp.SymId}
    (h : GAbsMap.containsSym A₀ P₀ M₀ σ) :
    GAbsMap.containsSym (fun r => ((A₀ r).1 ++ (A₁ r).1, (A₀ r).2 ++ (A₁ r).2))
      (fun r => P₀ r ++ P₁ r) (fun r => M₀ r ++ M₁ r) σ := by
  rcases h with ⟨r, h1 | h2 | h3 | h4⟩
  · exact ⟨r, Or.inl (by simp only [List.any_append, Bool.or_eq_true]; exact Or.inl h1)⟩
  · exact ⟨r, Or.inr (Or.inl (by simp only [List.any_append, Bool.or_eq_true]; exact Or.inl h2))⟩
  · exact ⟨r, Or.inr (Or.inr (Or.inl (by simp only [List.any_append, Bool.or_eq_true]; exact Or.inl h3)))⟩
  · exact ⟨r, Or.inr (Or.inr (Or.inr (by simp only [List.any_append, Bool.or_eq_true]; exact Or.inl h4)))⟩

private theorem gAbsMap_containsSym_pair_right {A₀ A₁ : LLBC.RegionVar → List GVal × List GAbsProj}
    {P₀ P₁ M₀ M₁ : LLBC.RegionVar → List GAbsProj} {σ : LLBCSharp.SymId}
    (h : GAbsMap.containsSym A₁ P₁ M₁ σ) :
    GAbsMap.containsSym (fun r => ((A₀ r).1 ++ (A₁ r).1, (A₀ r).2 ++ (A₁ r).2))
      (fun r => P₀ r ++ P₁ r) (fun r => M₀ r ++ M₁ r) σ := by
  rcases h with ⟨r, h1 | h2 | h3 | h4⟩
  · exact ⟨r, Or.inl (by simp only [List.any_append, Bool.or_eq_true]; exact Or.inr h1)⟩
  · exact ⟨r, Or.inr (Or.inl (by simp only [List.any_append, Bool.or_eq_true]; exact Or.inr h2))⟩
  · exact ⟨r, Or.inr (Or.inr (Or.inl (by simp only [List.any_append, Bool.or_eq_true]; exact Or.inr h3)))⟩
  · exact ⟨r, Or.inr (Or.inr (Or.inr (by simp only [List.any_append, Bool.or_eq_true]; exact Or.inr h4)))⟩

private theorem gAbsMap_containsLoan_pair_left {A₀ A₁ : LLBC.RegionVar → List GVal × List GAbsProj}
    {P₀ P₁ M₀ M₁ : LLBC.RegionVar → List GAbsProj} {ℓ : LLBC.Loan}
    (h : GAbsMap.containsLoan A₀ P₀ M₀ ℓ) :
    GAbsMap.containsLoan (fun r => ((A₀ r).1 ++ (A₁ r).1, (A₀ r).2 ++ (A₁ r).2))
      (fun r => P₀ r ++ P₁ r) (fun r => M₀ r ++ M₁ r) ℓ := by
  rcases h with ⟨r, h1 | h2 | h3 | h4⟩
  · exact ⟨r, Or.inl (by simp only [List.any_append, Bool.or_eq_true]; exact Or.inl h1)⟩
  · exact ⟨r, Or.inr (Or.inl (by simp only [List.any_append, Bool.or_eq_true]; exact Or.inl h2))⟩
  · exact ⟨r, Or.inr (Or.inr (Or.inl (by simp only [List.any_append, Bool.or_eq_true]; exact Or.inl h3)))⟩
  · exact ⟨r, Or.inr (Or.inr (Or.inr (by simp only [List.any_append, Bool.or_eq_true]; exact Or.inl h4)))⟩

private theorem gAbsMap_containsLoan_pair_right {A₀ A₁ : LLBC.RegionVar → List GVal × List GAbsProj}
    {P₀ P₁ M₀ M₁ : LLBC.RegionVar → List GAbsProj} {ℓ : LLBC.Loan}
    (h : GAbsMap.containsLoan A₁ P₁ M₁ ℓ) :
    GAbsMap.containsLoan (fun r => ((A₀ r).1 ++ (A₁ r).1, (A₀ r).2 ++ (A₁ r).2))
      (fun r => P₀ r ++ P₁ r) (fun r => M₀ r ++ M₁ r) ℓ := by
  rcases h with ⟨r, h1 | h2 | h3 | h4⟩
  · exact ⟨r, Or.inl (by simp only [List.any_append, Bool.or_eq_true]; exact Or.inr h1)⟩
  · exact ⟨r, Or.inr (Or.inl (by simp only [List.any_append, Bool.or_eq_true]; exact Or.inr h2))⟩
  · exact ⟨r, Or.inr (Or.inr (Or.inl (by simp only [List.any_append, Bool.or_eq_true]; exact Or.inr h3)))⟩
  · exact ⟨r, Or.inr (Or.inr (Or.inr (by simp only [List.any_append, Bool.or_eq_true]; exact Or.inr h4)))⟩

theorem projOutputGen_substDagFanout {tps : List TyParamDecl} {fnRegs : List LLBC.RegionVar}
    {θ : TySubst} (hval : ValidTySubstMulti tps fnRegs θ)
    (himp : ∀ tp ∈ tps, tp.noBorrows = false → ∃ r_tp, tp.implicitRegion = some r_tp)
    (himp_none : ∀ tp ∈ tps, tp.noBorrows = true → tp.implicitRegion = none)
    (himp_uniq : ∀ tp ∈ tps, ∀ tp' ∈ tps, tp'.id ≠ tp.id →
      tp.implicitRegion.isSome → tp'.implicitRegion ≠ tp.implicitRegion)
    (htp_uniq : ∀ tp₁ ∈ tps, ∀ tp₂ ∈ tps, tp₁.id = tp₂.id → tp₁.implicitRegion = tp₂.implicitRegion)
    {Ω : GState} :
    ∀ {τ : GTy} {v : GVal}
      {A : LLBC.RegionVar → List GVal × List GAbsProj}
      {P M : LLBC.RegionVar → List GAbsProj},
      ProjOutputGen tps Ω τ v A P M →
      τ.nestedMutShapeOkGen tps = true →
      (∀ ρ ∈ τ.allExplicitRegions, ExplicitRegScoped tps θ ρ) →
      tvarSymProjOk tps θ τ = true →
      ∃ (A_c : LLBC.RegionVar → List LLBCSharp.Val × List LLBCSharp.AbsProj)
        (P_c : LLBC.RegionVar → List LLBCSharp.AbsProj),
        LLBCSharp.ProjOutputDag (substGStateFanout tps θ Ω) (substGTySym θ τ)
          (substGValWith false (fun _ => 0) θ v) A_c P_c ∧
        (∀ r c, ScopedReg tps θ r → c ∈ mapRegion tps θ r →
          (A_c c).1 = (A r).1.map (substGValWith false (fun _ => 0) θ) ∧
          (A_c c).2 = (A r).2.filterMap (substGAbsProjAt? tps θ c) ++ (M r).filterMap (substGAbsProjAt? tps θ c) ∧
          P_c c = (P r).filterMap (substGAbsProjAt? tps θ c)) ∧
        (∀ σ, (LLBCSharp.AbsMapDag.containsSym A_c σ ∨ LLBCSharp.PipeProjMapDag.containsSym P_c σ) →
          GAbsMap.containsSym A P M σ) ∧
        (∀ ℓ, (LLBCSharp.AbsMapDag.containsLoan A_c ℓ ∨ LLBCSharp.PipeProjMapDag.containsLoan P_c ℓ) →
          GAbsMap.containsLoan A P M ℓ)
  | _, _, _, _, _, .symbolic hnoBor hfresh, _, _, _ => by
    refine ⟨fun _ => ([], []), fun _ => [],
      .symbolic (substGTySym_hasBorrows_false_multi hval hnoBor)
        (substGStateFanoutWith_freshSym false (fun _ => 0) tps θ hfresh),
      fun _ _ _ _ => ⟨rfl, rfl, rfl⟩, fun σ h => ?_, fun ℓ h => ?_⟩
    · rcases h with ⟨c, ⟨w, hw, _⟩ | ⟨p, hp, _⟩⟩ | ⟨c, p, hp, _⟩
      · cases hw
      · cases hp
      · cases hp
    · rcases h with ⟨c, ⟨w, hw, _⟩ | ⟨p, hp, _⟩⟩ | ⟨c, p, hp, _⟩
      · cases hw
      · cases hp
      · cases hp
  | .pair τ₀ τ₁, .pair v₀ v₁, _, _, _, .pair (A₀ := A₀) (A₁ := A₁) (P₀ := P₀) (P₁ := P₁) (M₀ := M₀) (M₁ := M₁) h₀ h₁ hdisj, hsh, hexp, htv => by
    simp only [GTy.nestedMutShapeOkGen, Bool.and_eq_true] at hsh
    simp only [GTy.allExplicitRegions, List.mem_append] at hexp
    simp only [tvarSymProjOk, Bool.and_eq_true] at htv
    obtain ⟨A₀c, P₀c, hp₀, hm₀, hs₀, hl₀⟩ := projOutputGen_substDagFanout hval himp himp_none himp_uniq
      htp_uniq h₀ hsh.1 (fun ρ hρ => hexp ρ (Or.inl hρ)) htv.1
    obtain ⟨A₁c, P₁c, hp₁, hm₁, hs₁, hl₁⟩ := projOutputGen_substDagFanout hval himp himp_none himp_uniq
      htp_uniq h₁ hsh.2 (fun ρ hρ => hexp ρ (Or.inr hρ)) htv.2
    have hdisj_c : LLBCSharp.DisjProjOutputDag
        (substGValWith false (fun _ => 0) θ v₀) A₀c P₀c
        (substGValWith false (fun _ => 0) θ v₁) A₁c P₁c := by
      constructor
      · intro σ hσ
        have hpre : v₀.containsSym σ = true ∨ GAbsMap.containsSym A₀ P₀ M₀ σ := by
          rcases hσ with hv | ha | hp
          · rw [substGValWith_containsSym] at hv; exact Or.inl hv
          · exact Or.inr (hs₀ σ (Or.inl ha))
          · exact Or.inr (hs₀ σ (Or.inr hp))
        have hq := hdisj.2 σ hpre
        refine ⟨by rw [substGValWith_containsSym]; exact hq.1,
          fun ha => hq.2 (hs₁ σ (Or.inl ha)), fun hp => hq.2 (hs₁ σ (Or.inr hp))⟩
      · intro ℓ hℓ
        have hpre : v₀.containsLoan ℓ = true ∨ GAbsMap.containsLoan A₀ P₀ M₀ ℓ := by
          rcases hℓ with hv | ha | hp
          · rw [substGValWith_containsLoan_of_ne false (fun _ => 0) θ ℓ (fun h => by cases h)] at hv
            exact Or.inl hv
          · exact Or.inr (hl₀ ℓ (Or.inl ha))
          · exact Or.inr (hl₀ ℓ (Or.inr hp))
        have hq := hdisj.1 ℓ hpre
        refine ⟨by rw [substGValWith_containsLoan_of_ne false (fun _ => 0) θ ℓ (fun h => by cases h)]; exact hq.1,
          fun ha => hq.2 (hl₁ ℓ (Or.inl ha)), fun hp => hq.2 (hl₁ ℓ (Or.inr hp))⟩
    refine ⟨fun c => ((A₀c c).1 ++ (A₁c c).1, (A₀c c).2 ++ (A₁c c).2), fun c => P₀c c ++ P₁c c,
      ?_, fun r c hr hc => ?_, fun σ h => ?_, fun ℓ h => ?_⟩
    · simpa [substGTySym_pair, substGValWith] using LLBCSharp.ProjOutputDag.pair hp₀ hp₁ hdisj_c
    · obtain ⟨h0a, h0b, h0c⟩ := hm₀ r c hr hc
      obtain ⟨h1a, h1b, h1c⟩ := hm₁ r c hr hc
      have hs0 := projOutputGen_scoped_split hval himp_uniq htp_uniq h₀ (fun ρ hρ => hexp ρ (Or.inl hρ))
      have hs1 := projOutputGen_scoped_split hval himp_uniq htp_uniq h₁ (fun ρ hρ => hexp ρ (Or.inr hρ))
      refine ⟨by simp [List.map_append, h0a, h1a], ?_, by simp [List.filterMap_append, h0c, h1c]⟩
      simp only [List.filterMap_append, h0b, h1b]
      rcases hr with hr_exp | hr_imp
      · simp [(hs0.1 r hr_exp).2, (hs1.1 r hr_exp).2]
      · simp [hs0.2 r hr_imp, hs1.2 r hr_imp]
    · rcases h with ⟨c, ⟨w, hw, hs⟩ | ⟨p, hp, hs⟩⟩ | ⟨c, p, hp, hs⟩
      · rcases List.mem_append.mp hw with hw₀ | hw₁
        · exact gAbsMap_containsSym_pair_left (hs₀ σ (Or.inl ⟨c, Or.inl ⟨w, hw₀, hs⟩⟩))
        · exact gAbsMap_containsSym_pair_right (hs₁ σ (Or.inl ⟨c, Or.inl ⟨w, hw₁, hs⟩⟩))
      · rcases List.mem_append.mp hp with hp₀' | hp₁'
        · exact gAbsMap_containsSym_pair_left (hs₀ σ (Or.inl ⟨c, Or.inr ⟨p, hp₀', hs⟩⟩))
        · exact gAbsMap_containsSym_pair_right (hs₁ σ (Or.inl ⟨c, Or.inr ⟨p, hp₁', hs⟩⟩))
      · rcases List.mem_append.mp hp with hp₀' | hp₁'
        · exact gAbsMap_containsSym_pair_left (hs₀ σ (Or.inr ⟨c, p, hp₀', hs⟩))
        · exact gAbsMap_containsSym_pair_right (hs₁ σ (Or.inr ⟨c, p, hp₁', hs⟩))
    · rcases h with ⟨c, ⟨w, hw, hl⟩ | ⟨p, hp, hl⟩⟩ | ⟨c, p, hp, hl⟩
      · rcases List.mem_append.mp hw with hw₀ | hw₁
        · exact gAbsMap_containsLoan_pair_left (hl₀ ℓ (Or.inl ⟨c, Or.inl ⟨w, hw₀, hl⟩⟩))
        · exact gAbsMap_containsLoan_pair_right (hl₁ ℓ (Or.inl ⟨c, Or.inl ⟨w, hw₁, hl⟩⟩))
      · rcases List.mem_append.mp hp with hp₀' | hp₁'
        · exact gAbsMap_containsLoan_pair_left (hl₀ ℓ (Or.inl ⟨c, Or.inr ⟨p, hp₀', hl⟩⟩))
        · exact gAbsMap_containsLoan_pair_right (hl₁ ℓ (Or.inl ⟨c, Or.inr ⟨p, hp₁', hl⟩⟩))
      · rcases List.mem_append.mp hp with hp₀' | hp₁'
        · exact gAbsMap_containsLoan_pair_left (hl₀ ℓ (Or.inr ⟨c, p, hp₀', hl⟩))
        · exact gAbsMap_containsLoan_pair_right (hl₁ ℓ (Or.inr ⟨c, p, hp₁', hl⟩))
  | .ref ρ τ, _, _, _, _, .shared (σ := σ) (ℓ := ℓ) hnoBor hfreshSym hfreshLoan, _, hexp, _ => by
    have hρ := hexp ρ List.mem_cons_self
    have hnb := substGTySym_hasBorrows_false_multi hval hnoBor
    have hsh_c := hasBorrows_false_imp_shape _ hnb
    have hfs := substGStateFanoutWith_freshSym false (fun _ => 0) tps θ hfreshSym
    have hfl := substGStateFanoutWith_freshLoan false (fun _ => 0) tps θ (fun h => by cases h) hfreshLoan
    refine ⟨fun c => (if c == ρ then [.loanShr ℓ (LLBCSharp.Val.mkSym σ (substGTySym θ τ))] else [], []),
      fun _ => [], ?_, fun r c hr hc => ?_, fun σ' h => ?_, fun ℓ' h => ?_⟩
    · simpa [substGStateFanout, substGTySym_ref, substGValWith] using
        LLBCSharp.ProjOutputDag.shared (ρ := ρ) hsh_c.1 hfs hfl hsh_c.2.1 hsh_c.2.2
    · have hceq : c = ρ ↔ r = ρ :=
        ⟨fun h' => mapRegion_inj_of_scoped_multi hval himp_uniq htp_uniq hr (.inl hρ)
          (h' ▸ hc) (by rw [hρ.mapRegion_eq]; simp),
         fun h' => by rw [h', hρ.mapRegion_eq, List.mem_singleton] at hc; exact hc⟩
      refine ⟨?_, rfl, rfl⟩
      by_cases hcp : c = ρ
      · have hrp := hceq.mp hcp
        simp [hcp, hrp, LLBCSharp.Val.mkSym, hnb, substGValWith]
      · have hrp : r ≠ ρ := fun heq => hcp (hceq.mpr heq)
        simp [beq_false_of_ne hcp, beq_false_of_ne hrp]
    · rcases h with ⟨c, ⟨w, hw, hs⟩ | ⟨p, hp, _⟩⟩ | ⟨c, p, hp, _⟩
      · dsimp only at hw; split at hw
        · rw [List.mem_singleton] at hw; subst hw
          refine ⟨ρ, Or.inl ?_⟩
          simp [LLBCSharp.Val.mkSym, hnb] at hs
          simp [LLBCSharp.Val.containsSym, GVal.containsSym] at hs ⊢; exact hs
        · cases hw
      · cases hp
      · cases hp
    · rcases h with ⟨c, ⟨w, hw, hl⟩ | ⟨p, hp, _⟩⟩ | ⟨c, p, hp, _⟩
      · dsimp only at hw; split at hw
        · rw [List.mem_singleton] at hw; subst hw
          refine ⟨ρ, Or.inl ?_⟩
          simp [LLBCSharp.Val.containsLoan, GVal.containsLoan] at hl ⊢; exact hl
        · cases hw
      · cases hp
      · cases hp
  | .refMut ρ τ, _, _, _, _, .mutPlain (σ := σ) (ℓ := ℓ) hnoBor hfreshSym hfreshLoan, _, hexp, _ => by
    have hρ := hexp ρ List.mem_cons_self
    have hnb := substGTySym_hasBorrows_false_multi hval hnoBor
    have hfs := substGStateFanoutWith_freshSym false (fun _ => 0) tps θ hfreshSym
    have hfl := substGStateFanoutWith_freshLoan false (fun _ => 0) tps θ (fun h => by cases h) hfreshLoan
    refine ⟨fun c => (if c == ρ then [.loanMut ℓ (substGTySym θ τ)] else [], []), fun _ => [],
      ?_, fun r c hr hc => ?_, fun σ' h => ?_, fun ℓ' h => ?_⟩
    · simpa [substGStateFanout, substGTySym_refMut, substGValWith] using
        LLBCSharp.ProjOutputDag.mut (ρ := ρ) hnb hfs hfl
    · have hceq : c = ρ ↔ r = ρ :=
        ⟨fun h' => mapRegion_inj_of_scoped_multi hval himp_uniq htp_uniq hr (.inl hρ)
          (h' ▸ hc) (by rw [hρ.mapRegion_eq]; simp),
         fun h' => by rw [h', hρ.mapRegion_eq, List.mem_singleton] at hc; exact hc⟩
      refine ⟨?_, rfl, rfl⟩
      by_cases hcp : c = ρ
      · have hrp := hceq.mp hcp
        simp [hcp, hrp, substGValWith]
      · have hrp : r ≠ ρ := fun heq => hcp (hceq.mpr heq)
        simp [beq_false_of_ne hcp, beq_false_of_ne hrp]
    · rcases h with ⟨c, ⟨w, hw, hs⟩ | ⟨p, hp, _⟩⟩ | ⟨c, p, hp, _⟩
      · dsimp only at hw; split at hw
        · rw [List.mem_singleton] at hw; subst hw
          simp [LLBCSharp.Val.containsSym] at hs
        · cases hw
      · cases hp
      · cases hp
    · rcases h with ⟨c, ⟨w, hw, hl⟩ | ⟨p, hp, _⟩⟩ | ⟨c, p, hp, _⟩
      · dsimp only at hw; split at hw
        · rw [List.mem_singleton] at hw; subst hw
          refine ⟨ρ, Or.inl ?_⟩
          simp [LLBCSharp.Val.containsLoan, GVal.containsLoan] at hl ⊢; exact hl
        · cases hw
      · cases hp
      · cases hp
  | .refMut ρ _, _, _, _, _, .mutNestedTvar (tp := tp) (r_tp := r_tp) (ℓ := ℓ) (σ := σ)
      htp hnb hreg hnoSelf hfreshSym hfreshLoan, hsh, hexp, _ => by
    have hρ := hexp ρ List.mem_cons_self
    have hfs := substGStateFanoutWith_freshSym false (fun _ => 0) tps θ hfreshSym
    have hfl := substGStateFanoutWith_freshLoan false (fun _ => 0) tps θ (fun h => by cases h) hfreshLoan
    cases hb : (substGTySym θ (.tvar tp.id)).hasBorrows with
    | false =>
      refine ⟨fun c => (if c == ρ then [.loanMut ℓ (substGTySym θ (.tvar tp.id))] else [], []), fun _ => [],
        ?_, fun r c hr hc => ?_, fun σ' h => ?_, fun ℓ' h => ?_⟩
      · simpa [substGStateFanout, substGTySym_refMut, substGValWith, hb] using
          LLBCSharp.ProjOutputDag.mut (ρ := ρ) hb hfs hfl
      · have hceq : c = ρ ↔ r = ρ :=
          ⟨fun h' => mapRegion_inj_of_scoped_multi hval himp_uniq htp_uniq hr (.inl hρ)
            (h' ▸ hc) (by rw [hρ.mapRegion_eq]; simp),
           fun h' => by rw [h', hρ.mapRegion_eq, List.mem_singleton] at hc; exact hc⟩
        have hnc : (substGTySym θ (.tvar tp.id)).containsRegion c = false := by
          cases hm : (substGTySym θ (.tvar tp.id)).containsRegion c
          · rfl
          · rw [containsRegion_llbc_iff_mem_allRegions, symTy_allRegions_eq_nil_of_hasBorrows_false _ hb] at hm
            cases hm
        refine ⟨?_, ?_, ?_⟩
        · by_cases hcp : c = ρ
          · simp [hcp, hceq.mp hcp, substGValWith]
          · simp [beq_false_of_ne hcp, beq_false_of_ne (fun he => hcp (hceq.mpr he))]
        · cases hrr : r == r_tp <;> simp [substGAbsProjAt?, hnc]
        · cases hrr : r == r_tp <;> simp [substGAbsProjAt?, hnc]
      · rcases h with ⟨c, ⟨w, hw, hs⟩ | ⟨p, hp, _⟩⟩ | ⟨c, p, hp, _⟩
        · dsimp only at hw; split at hw
          · rw [List.mem_singleton] at hw; subst hw; simp [LLBCSharp.Val.containsSym] at hs
          · cases hw
        · cases hp
        · cases hp
      · rcases h with ⟨c, ⟨w, hw, hl⟩ | ⟨p, hp, _⟩⟩ | ⟨c, p, hp, _⟩
        · dsimp only at hw; split at hw
          · rw [List.mem_singleton] at hw; subst hw; refine ⟨ρ, Or.inl ?_⟩
            simp [LLBCSharp.Val.containsLoan, GVal.containsLoan] at hl ⊢; exact hl
          · cases hw
        · cases hp
        · cases hp
    | true =>
      have hv := hval tp htp
      have hsh_c := substGTySym_nestedMutShapeOk_multi hval (.tvar tp.id) (by
        dsimp only [GTy.nestedMutShapeOkGen]
        cases hf : tps.find? (·.id == tp.id) with
        | none => exfalso; exact List.find?_eq_none.mp hf tp htp (beq_self_eq_true _)
        | some _ => rfl)
      have hnoSelf' : (substGTySym θ (.tvar tp.id)).containsRegion ρ = false := by
        cases hm : (substGTySym θ (.tvar tp.id)).containsRegion ρ
        · rfl
        · rw [containsRegion_llbc_iff_mem_allRegions] at hm
          exact absurd hm (hρ.2 tp htp)
      refine ⟨fun c => (if c == ρ then [.loanMut ℓ (substGTySym θ (.tvar tp.id))] else [],
          if (substGTySym θ (.tvar tp.id)).containsRegion c then
            [.projLoans σ (substGTySym θ (.tvar tp.id)) [c]] else []),
        fun c => if (substGTySym θ (.tvar tp.id)).containsRegion c then
          [.pendingProjBorrows ℓ (substGTySym θ (.tvar tp.id)) [c]] else [],
        ?_, fun r c hr hc => ?_, fun σ' h => ?_, fun ℓ' h => ?_⟩
      · simpa [substGStateFanout, substGTySym_refMut, substGValWith, hb] using
          LLBCSharp.ProjOutputDag.refMutNested (ρ' := ρ) hb hsh_c hnoSelf' hfl hfs hv.1
      · have hceq_ρ : c = ρ ↔ r = ρ :=
          ⟨fun h' => mapRegion_inj_of_scoped_multi hval himp_uniq htp_uniq hr (.inl hρ)
            (h' ▸ hc) (by rw [hρ.mapRegion_eq]; simp),
           fun h' => by rw [h', hρ.mapRegion_eq, List.mem_singleton] at hc; exact hc⟩
        have hcin_iff : (substGTySym θ (.tvar tp.id)).containsRegion c = true ↔ r = r_tp :=
          ⟨fun hc' => by
            rw [containsRegion_llbc_iff_mem_allRegions] at hc'
            rw [← mapRegion_of_tvar himp_uniq htp hreg] at hc'
            exact mapRegion_inj_of_scoped_multi hval himp_uniq htp_uniq hr
              (.inr ⟨tp, htp, hnb, hreg⟩) hc hc',
           fun hrr => by
            subst hrr
            rw [containsRegion_llbc_iff_mem_allRegions]
            rw [← mapRegion_of_tvar himp_uniq htp hreg]; exact hc⟩
        refine ⟨?_, ?_, ?_⟩
        · by_cases hcp : c = ρ
          · simp [hcp, hceq_ρ.mp hcp, substGValWith]
          · simp [beq_false_of_ne hcp, beq_false_of_ne (fun he => hcp (hceq_ρ.mpr he))]
        · by_cases hrr : r = r_tp
          · have hct := hcin_iff.mpr hrr
            subst hrr
            simp only [hct, ↓reduceIte, beq_self_eq_true, List.filterMap_cons, substGAbsProjAt?,
              List.flatMap_cons, List.flatMap_nil, List.append_nil, List.contains_iff_mem.mpr hc,
              Bool.and_self, List.filterMap_nil, List.nil_append]
          · have hcf : (substGTySym θ (.tvar tp.id)).containsRegion c = false :=
              Bool.eq_false_iff.mpr (fun hm => hrr (hcin_iff.mp hm))
            simp [hcf, beq_false_of_ne hrr]
        · by_cases hrr : r = r_tp
          · have hct := hcin_iff.mpr hrr
            subst hrr
            simp only [hct, ↓reduceIte, beq_self_eq_true, List.filterMap_cons, substGAbsProjAt?,
              List.flatMap_cons, List.flatMap_nil, List.append_nil, List.contains_iff_mem.mpr hc,
              Bool.and_self, List.filterMap_nil]
          · have hcf : (substGTySym θ (.tvar tp.id)).containsRegion c = false :=
              Bool.eq_false_iff.mpr (fun hm => hrr (hcin_iff.mp hm))
            simp [hcf, beq_false_of_ne hrr]
      · rcases h with ⟨c, ⟨w, hw, hs⟩ | ⟨p, hp, hs⟩⟩ | ⟨c, p, hp, hs⟩
        · dsimp only at hw; split at hw
          · rw [List.mem_singleton] at hw; subst hw; simp [LLBCSharp.Val.containsSym] at hs
          · cases hw
        · dsimp only at hp; split at hp
          · rw [List.mem_singleton] at hp; subst hp; refine ⟨r_tp, Or.inr (Or.inr (Or.inr ?_))⟩
            simp [LLBCSharp.AbsProj.containsSym, GAbsProj.containsSym] at hs ⊢; exact hs
          · cases hp
        · dsimp only at hp; split at hp
          · rw [List.mem_singleton] at hp; subst hp; simp [LLBCSharp.AbsProj.containsSym] at hs
          · cases hp
      · rcases h with ⟨c, ⟨w, hw, hl⟩ | ⟨p, hp, hl⟩⟩ | ⟨c, p, hp, hl⟩
        · dsimp only at hw; split at hw
          · rw [List.mem_singleton] at hw; subst hw; refine ⟨ρ, Or.inl ?_⟩
            simp [LLBCSharp.Val.containsLoan, GVal.containsLoan] at hl ⊢; exact hl
          · cases hw
        · dsimp only at hp; split at hp
          · rw [List.mem_singleton] at hp; subst hp; simp [LLBCSharp.AbsProj.containsLoan] at hl
          · cases hp
        · dsimp only at hp; split at hp
          · rw [List.mem_singleton] at hp; subst hp; refine ⟨r_tp, Or.inr (Or.inr (Or.inl ?_))⟩
            simp [LLBCSharp.AbsProj.containsLoan, GAbsProj.containsLoan] at hl ⊢; exact hl
          · cases hp
  | _, _, _, _, _, .symProjTvar (tp := tp) (r_tp := r_tp) (σ := σ) htp hnb hreg hfreshSym, hsh, _, htv => by
    have hfs := substGStateFanoutWith_freshSym false (fun _ => 0) tps θ hfreshSym
    cases hb : (substGTySym θ (.tvar tp.id)).hasBorrows with
    | false =>
      refine ⟨fun _ => ([], []), fun _ => [], ?_, fun r c _ _ => ?_, fun _ h => ?_, fun _ h => ?_⟩
      · simpa [substGStateFanout, substGValWith, hb] using LLBCSharp.ProjOutputDag.symbolic hb hfs
      · have hnc : (substGTySym θ (.tvar tp.id)).containsRegion c = false := by
          cases hm : (substGTySym θ (.tvar tp.id)).containsRegion c
          · rfl
          · rw [containsRegion_llbc_iff_mem_allRegions, symTy_allRegions_eq_nil_of_hasBorrows_false _ hb] at hm
            cases hm
        refine ⟨rfl, ?_, rfl⟩
        cases hrr : r == r_tp <;> simp [substGAbsProjAt?, hnc]
      · rcases h with ⟨_, ⟨_, hw, _⟩ | ⟨_, hp, _⟩⟩ | ⟨_, _, hp, _⟩
        · cases hw
        · cases hp
        · cases hp
      · rcases h with ⟨_, ⟨_, hw, _⟩ | ⟨_, hp, _⟩⟩ | ⟨_, _, hp, _⟩
        · cases hw
        · cases hp
        · cases hp
    | true =>
      have hv := hval tp htp
      have hhd := tvarSymProjOk_isSymProjHeadDag hval (.tvar tp.id) hsh (.inr ⟨tp.id, rfl⟩) htv hb
      refine ⟨fun c => if (substGTySym θ (.tvar tp.id)).containsRegion c then
          ([], [.projLoans σ (substGTySym θ (.tvar tp.id)) [c]]) else ([], []),
        fun _ => [], ?_, fun r c hr hc => ?_, fun σ' h => ?_, fun ℓ h => ?_⟩
      · simpa [substGStateFanout, substGValWith, hb] using
          LLBCSharp.ProjOutputDag.symProj hb hv.2.1 hfs hhd hv.1
      · have hcin_iff : (substGTySym θ (.tvar tp.id)).containsRegion c = true ↔ r = r_tp :=
          ⟨fun hc' => by
            rw [containsRegion_llbc_iff_mem_allRegions] at hc'
            rw [← mapRegion_of_tvar himp_uniq htp hreg] at hc'
            exact mapRegion_inj_of_scoped_multi hval himp_uniq htp_uniq hr
              (.inr ⟨tp, htp, hnb, hreg⟩) hc hc',
           fun hrr => by
            subst hrr
            rw [containsRegion_llbc_iff_mem_allRegions]
            rw [← mapRegion_of_tvar himp_uniq htp hreg]; exact hc⟩
        by_cases hrr : r = r_tp
        · have hct := hcin_iff.mpr hrr
          subst hrr
          refine ⟨by simp [hct], ?_, rfl⟩
          simp only [hct, ↓reduceIte, beq_self_eq_true, List.filterMap_cons, substGAbsProjAt?,
            List.flatMap_cons, List.flatMap_nil, List.append_nil, List.contains_iff_mem.mpr hc,
            Bool.and_self, List.filterMap_nil, List.nil_append]
        · have hcf : (substGTySym θ (.tvar tp.id)).containsRegion c = false :=
            Bool.eq_false_iff.mpr (fun hm => hrr (hcin_iff.mp hm))
          simp [hcf, beq_false_of_ne hrr]
      · rcases h with ⟨c, ⟨_, hw, _⟩ | ⟨p, hp, hs⟩⟩ | ⟨_, _, hp, _⟩
        · dsimp only at hw; split at hw <;> cases hw
        · dsimp only at hp; split at hp
          · rw [List.mem_singleton] at hp; subst hp; refine ⟨r_tp, Or.inr (Or.inr (Or.inr ?_))⟩
            simp [LLBCSharp.AbsProj.containsSym, GAbsProj.containsSym] at hs ⊢; exact hs
          · cases hp
        · cases hp
      · rcases h with ⟨c, ⟨_, hw, _⟩ | ⟨p, hp, hl⟩⟩ | ⟨_, _, hp, _⟩
        · dsimp only at hw; split at hw <;> cases hw
        · dsimp only at hp; split at hp
          · rw [List.mem_singleton] at hp; subst hp; simp [LLBCSharp.AbsProj.containsLoan] at hl
          · cases hp
        · cases hp
  | .adt s, _, _, _, _, .symProjAdt (σ := σ) hbor hregs hfreshSym, hsh, hexp, _ => by
    rcases s with ⟨nm, args, szm1, m, fr, se, sy, cp, rs, bms⟩
    simp only [GTy.nestedMutShapeOkGen, GAdtSpec.typeArgs, Bool.not_eq_true'] at hsh
    dsimp only [GAdtSpec.regionArgs] at hregs
    have hnb_l := substGTyList_hasBorrows_false_multi hval hsh
    have hbor_c : (substGTySym θ (GTy.adt (.mk nm args szm1 m fr se sy cp rs bms))).hasBorrows = true := by
      dsimp only [substGTySym, substGTy, LLBCSharp.toSymbolicTy, LLBCSharp.Ty.hasBorrows]
      rw [LLBC.AdtSpec.hasBorrows_eq, Bool.or_eq_true]
      exact Or.inl (by cases rs with | nil => exact absurd rfl hregs | cons _ _ => rfl)
    have hfl_c : (substGTySym θ (GTy.adt (.mk nm args szm1 m fr se sy cp rs bms))).flatMut = true := by
      dsimp only [substGTySym, substGTy, LLBCSharp.toSymbolicTy, LLBCSharp.Ty.flatMut]
      rw [LLBC.AdtSpec.flatMut_eq]; simp only [substGAdtSpec, Bool.or_eq_true, Bool.not_eq_true']
      exact Or.inl hnb_l
    have hfs := substGStateFanoutWith_freshSym false (fun _ => 0) tps θ hfreshSym
    have hcon_eq : ∀ c, (substGTySym θ (GTy.adt (.mk nm args szm1 m fr se sy cp rs bms))).containsRegion c =
        rs.contains c := by
      intro c
      have heq := containsRegion_llbc_iff_mem_allRegions
        (substGTySym θ (GTy.adt (.mk nm args szm1 m fr se sy cp rs bms))) c
      rw [Bool.eq_iff_iff, heq, List.contains_iff_mem]
      have har : (substGTySym θ (GTy.adt (.mk nm args szm1 m fr se sy cp rs bms))).allRegions = rs := by
        dsimp only [substGTySym, substGTy, substGAdtSpec, LLBCSharp.toSymbolicTy,
          LLBCSharp.Ty.allRegions, LLBC.AdtSpec.allRegions]
        rw [llbcTyList_allRegions_eq_nil_of_hasBorrows_false _ hnb_l]; simp
      rw [har]
    refine ⟨fun c => if (substGTySym θ (GTy.adt (.mk nm args szm1 m fr se sy cp rs bms))).containsRegion c then
        ([], [.projLoans σ (substGTySym θ (GTy.adt (.mk nm args szm1 m fr se sy cp rs bms))) [c]]) else ([], []),
      fun _ => [], ?_, fun r c hr hc => ?_, fun σ' h => ?_, fun ℓ h => ?_⟩
    · simpa [substGStateFanout, substGValWith, hbor_c] using
        LLBCSharp.ProjOutputDag.symProj hbor_c hfl_c hfs rfl rfl
    · have hceq_rs : rs.contains c = true ↔ rs.contains r = true := by
        constructor
        · intro hc'
          have hsc_c := hexp c (List.mem_append.mpr (Or.inl (List.contains_iff_mem.mp hc')))
          have heq := mapRegion_inj_of_scoped_multi hval himp_uniq htp_uniq hr (.inl hsc_c)
            hc (by rw [hsc_c.mapRegion_eq]; simp)
          subst heq; exact hc'
        · intro hr'
          have hsc_r := hexp r (List.mem_append.mpr (Or.inl (List.contains_iff_mem.mp hr')))
          rw [hsc_r.mapRegion_eq, List.mem_singleton] at hc; subst hc; exact hr'
      by_cases hrr : rs.contains r = true
      · have hcr := hceq_rs.mpr hrr
        have hct : (substGTySym θ (GTy.adt (.mk nm args szm1 m fr se sy cp rs bms))).containsRegion c = true := by
          rw [hcon_eq, hcr]
        refine ⟨by simp [hct], ?_, rfl⟩
        simp only [hct, ↓reduceIte, GAdtSpec.regionArgs, hrr, List.filterMap_cons, substGAbsProjAt?,
          List.flatMap_cons, List.flatMap_nil, List.append_nil, List.contains_iff_mem.mpr hc,
          Bool.and_self, List.filterMap_nil]
      · have hrf : rs.contains r = false := Bool.eq_false_iff.mpr hrr
        have hrn : r ∉ rs := fun hm => by
          rw [← List.contains_iff_mem] at hm
          exact Bool.noConfusion (hm.symm.trans hrf)
        have hcf : (substGTySym θ (GTy.adt (.mk nm args szm1 m fr se sy cp rs bms))).containsRegion c = false := by
          rw [hcon_eq]; exact Bool.eq_false_iff.mpr (fun hm => hrr (hceq_rs.mp hm))
        simp [hcf, GAdtSpec.regionArgs, hrn]
    · rcases h with ⟨c, ⟨_, hw, _⟩ | ⟨p, hp, hs⟩⟩ | ⟨_, _, hp, _⟩
      · dsimp only at hw; split at hw <;> cases hw
      · dsimp only at hp; split at hp
        · rw [List.mem_singleton] at hp; subst hp
          rename_i hcon
          rw [hcon_eq] at hcon
          refine ⟨c, Or.inr (Or.inl ?_)⟩
          simp only [GAdtSpec.regionArgs, hcon, ↓reduceIte, List.any_cons, List.any_nil, Bool.or_false]
          simp [LLBCSharp.AbsProj.containsSym, GAbsProj.containsSym] at hs ⊢; exact hs
        · cases hp
      · cases hp
    · rcases h with ⟨c, ⟨_, hw, _⟩ | ⟨p, hp, hl⟩⟩ | ⟨_, _, hp, _⟩
      · dsimp only at hw; split at hw <;> cases hw
      · dsimp only at hp; split at hp
        · rw [List.mem_singleton] at hp; subst hp; simp [LLBCSharp.AbsProj.containsLoan] at hl
        · cases hp
      · cases hp

theorem projOutputDag_to_projOutput {Ωc : LLBCSharp.State} {regs : List LLBC.RegionVar} :
    ∀ {τ : LLBCSharp.Ty} {v : LLBCSharp.Val}
      {A : LLBC.RegionVar → List LLBCSharp.Val × List LLBCSharp.AbsProj}
      {P : LLBC.RegionVar → List LLBCSharp.AbsProj},
      LLBCSharp.ProjOutputDag Ωc τ v A P →
      τ.staticShapeOk = true →
      (∀ c', τ.containsRegion c' = true → c' = LLBCSharp.staticRegion ∨ c' ∈ regs) →
      (∀ c' ∈ regs, τ.collectNestedOuterRegionsDag c' = []) →
      LLBCSharp.ProjOutput Ωc τ v A ∧ ∀ c, P c = []
  | _, _, _, _, .symbolic hnb hf, _, _, _ => ⟨.symbolic hnb hf, fun _ => rfl⟩
  | _, _, _, _, .pair (v₀ := v₀) (v₁ := v₁) (A₀ := A₀) (A₁ := A₁) h₀ h₁ hdisj, hst, hregs, hno => by
    simp only [LLBCSharp.Ty.staticShapeOk, Bool.and_eq_true] at hst
    simp only [LLBCSharp.Ty.collectNestedOuterRegionsDag] at hno
    have r₀ := projOutputDag_to_projOutput h₀ hst.1
      (fun c' hc' => hregs c' (by simp [LLBCSharp.Ty.containsRegion, hc']))
      (fun c' hc' => (collectNestedOuterRegionsDag_nil_pair_sum (hno c' hc')).1)
    have r₁ := projOutputDag_to_projOutput h₁ hst.2
      (fun c' hc' => hregs c' (by simp [LLBCSharp.Ty.containsRegion, hc']))
      (fun c' hc' => (collectNestedOuterRegionsDag_nil_pair_sum (hno c' hc')).2)
    have hdisj' : LLBCSharp.DisjProjOutput v₀ A₀ v₁ A₁ := by
      refine ⟨fun σ hσ => ?_, fun ℓ hℓ => ?_⟩
      · have hq := hdisj.1 σ (by rcases hσ with h | h; exact Or.inl h; exact Or.inr (Or.inl h))
        exact ⟨hq.1, hq.2.1⟩
      · have hq := hdisj.2 ℓ (by rcases hℓ with h | h; exact Or.inl h; exact Or.inr (Or.inl h))
        exact ⟨hq.1, hq.2.1⟩
    exact ⟨.pair r₀.1 r₁.1 hdisj', fun c => by simp [r₀.2 c, r₁.2 c]⟩
  | _, _, _, _, .shared hfl hfs hfln hnr hnt, _, _, _ => ⟨.shared hfl hfs hfln hnr hnt, fun _ => rfl⟩
  | _, _, _, _, .sharedUnfold (τ := τ_in) hbor hunf hfl hinner hdisj, hst, hregs, hno => by
    have hst_in : τ_in.staticShapeOk = true := by
      dsimp only [LLBCSharp.Ty.staticShapeOk] at hst
      split at hst
      · simp [hbor] at hst
      · simp only [Bool.and_eq_true] at hst; exact hst.2
    have r := projOutputDag_to_projOutput hinner hst_in
      (fun c' hc' => hregs c' (by simp [LLBCSharp.Ty.containsRegion, hc'])) (fun c' hc' => hno c' hc')
    exact ⟨.sharedUnfold hbor hunf hfl r.1 ⟨hdisj.1, hdisj.2.1⟩, r.2⟩
  | _, _, _, _, .mut hnb hfs hfl, _, _, _ => ⟨.mut hnb hfs hfl, fun _ => rfl⟩
  | _, _, _, _, .refMutNested (ρ' := ρ') (τ_in := τ_in) hbor hshape hnoSelf _ _ _, hst, hregs, hno => by
    exfalso
    have hnot_st : τ_in.containsRegion LLBCSharp.staticRegion = false := by
      dsimp only [LLBCSharp.Ty.staticShapeOk] at hst
      split at hst
      · simp [hbor] at hst
      · simp only [Bool.and_eq_true, Bool.not_eq_true'] at hst; exact hst.1
    cases hreg_eq : τ_in.allRegions with
    | nil => exact symTy_allRegions_ne_nil_of_hasBorrows_true τ_in hbor hreg_eq
    | cons c₀ _ =>
      have hc_mem : c₀ ∈ τ_in.allRegions := by rw [hreg_eq]; exact List.mem_cons_self
      have hc_con : τ_in.containsRegion c₀ = true := (containsRegion_llbc_iff_mem_allRegions τ_in c₀).mpr hc_mem
      have hc_ne_st : c₀ ≠ LLBCSharp.staticRegion := fun heq => by
        subst heq; rw [hc_con] at hnot_st; cases hnot_st
      have hc_reg : c₀ ∈ regs := (hregs c₀ (by simp [LLBCSharp.Ty.containsRegion, hc_con])).elim
        (fun heq => absurd heq hc_ne_st) id
      have hne : (ρ' != c₀) = true := by
        rw [bne_iff_ne]; intro heq; subst heq; rw [hc_con] at hnoSelf; cases hnoSelf
      have hcol := hno c₀ hc_reg
      dsimp only [LLBCSharp.Ty.collectNestedOuterRegionsDag] at hcol
      simp only [hne, hbor, hshape, hc_con, Bool.and_self, ↓reduceIte] at hcol
      have hm : ρ' ∈ (ρ' :: τ_in.collectNestedOuterRegionsDag c₀).eraseDups :=
        List.mem_eraseDups.mpr List.mem_cons_self
      rw [hcol] at hm; cases hm
  | _, _, _, _, .symProj hbor hflat hfs hhd hnr, _, _, _ =>
    ⟨.symProj hbor hflat hfs (symProjHeadDag_eq_symProjHead _ ▸ hhd) hnr, fun _ => rfl⟩

end CallJudgments

section DagShape

private theorem hasBorrows_false_imp_hasSelfNestedMut_false :
    ∀ {τ : LLBCSharp.Ty}, τ.hasBorrows = false → τ.hasSelfNestedMut = false
  | .bool, _ | .int, _ | .unit, _ | .rawPtr _, _ | .adt _, _ => rfl
  | .pair _ _, h | .sum _ _, h => by
    simp only [LLBCSharp.Ty.hasBorrows, Bool.or_eq_false_iff] at h
    simp [LLBCSharp.Ty.hasSelfNestedMut, hasBorrows_false_imp_hasSelfNestedMut_false h.1,
      hasBorrows_false_imp_hasSelfNestedMut_false h.2]
  | .ref _ _, h | .refMut _ _, h => by simp [LLBCSharp.Ty.hasBorrows] at h
  | .unsafeCell _, h => by
    simp only [LLBCSharp.Ty.hasBorrows] at h
    simpa [LLBCSharp.Ty.hasSelfNestedMut] using hasBorrows_false_imp_hasSelfNestedMut_false h

private theorem flatMut_imp_hasSelfNestedMut_false :
    ∀ {τ : LLBCSharp.Ty}, τ.flatMut = true → τ.hasSelfNestedMut = false
  | .bool => fun _ => rfl
  | .int => fun _ => rfl
  | .unit => fun _ => rfl
  | .rawPtr _ => fun _ => rfl
  | .adt _ => fun _ => rfl
  | .pair τ₀ τ₁ => fun h => by
    simp only [LLBCSharp.Ty.flatMut, Bool.and_eq_true] at h
    simp [LLBCSharp.Ty.hasSelfNestedMut, flatMut_imp_hasSelfNestedMut_false (τ := τ₀) h.1,
      flatMut_imp_hasSelfNestedMut_false (τ := τ₁) h.2]
  | .sum τ₀ τ₁ => fun h => by
    simp only [LLBCSharp.Ty.flatMut, Bool.and_eq_true] at h
    simp [LLBCSharp.Ty.hasSelfNestedMut, flatMut_imp_hasSelfNestedMut_false (τ := τ₀) h.1,
      flatMut_imp_hasSelfNestedMut_false (τ := τ₁) h.2]
  | .ref _ τ₀ => fun h => by
    simpa [LLBCSharp.Ty.flatMut, LLBCSharp.Ty.hasSelfNestedMut] using
      flatMut_imp_hasSelfNestedMut_false (τ := τ₀) h
  | .unsafeCell _ => fun h => by
    simp only [LLBCSharp.Ty.flatMut, Bool.not_eq_true'] at h
    simpa [LLBCSharp.Ty.hasSelfNestedMut] using hasBorrows_false_imp_hasSelfNestedMut_false h
  | .refMut _ _ => fun h => by
    simp only [LLBCSharp.Ty.flatMut, Bool.not_eq_true'] at h
    simp [LLBCSharp.Ty.hasSelfNestedMut, h, hasBorrows_false_imp_hasSelfNestedMut_false h]

private theorem hasBorrows_false_imp_hasNestedMutDag_false :
    ∀ {τ : LLBCSharp.Ty}, τ.hasBorrows = false → τ.hasNestedMutDag = false
  | .bool, _ | .int, _ | .unit, _ | .rawPtr _, _ | .adt _, _ => rfl
  | .pair _ _, h | .sum _ _, h => by
    simp only [LLBCSharp.Ty.hasBorrows, Bool.or_eq_false_iff] at h
    simp [LLBCSharp.Ty.hasNestedMutDag, hasBorrows_false_imp_hasNestedMutDag_false h.1,
      hasBorrows_false_imp_hasNestedMutDag_false h.2]
  | .ref _ _, h | .refMut _ _, h => by simp [LLBCSharp.Ty.hasBorrows] at h
  | .unsafeCell _, h => by
    simp only [LLBCSharp.Ty.hasBorrows] at h
    simpa [LLBCSharp.Ty.hasNestedMutDag] using hasBorrows_false_imp_hasNestedMutDag_false h

private theorem flatMut_imp_hasNestedMutDag_false :
    ∀ {τ : LLBCSharp.Ty}, τ.flatMut = true → τ.hasNestedMutDag = false
  | .bool => fun _ => rfl
  | .int => fun _ => rfl
  | .unit => fun _ => rfl
  | .rawPtr _ => fun _ => rfl
  | .adt _ => fun _ => rfl
  | .pair τ₀ τ₁ => fun h => by
    simp only [LLBCSharp.Ty.flatMut, Bool.and_eq_true] at h
    simp [LLBCSharp.Ty.hasNestedMutDag, flatMut_imp_hasNestedMutDag_false (τ := τ₀) h.1,
      flatMut_imp_hasNestedMutDag_false (τ := τ₁) h.2]
  | .sum τ₀ τ₁ => fun h => by
    simp only [LLBCSharp.Ty.flatMut, Bool.and_eq_true] at h
    simp [LLBCSharp.Ty.hasNestedMutDag, flatMut_imp_hasNestedMutDag_false (τ := τ₀) h.1,
      flatMut_imp_hasNestedMutDag_false (τ := τ₁) h.2]
  | .ref _ τ₀ => fun h => by
    simpa [LLBCSharp.Ty.flatMut, LLBCSharp.Ty.hasNestedMutDag] using
      flatMut_imp_hasNestedMutDag_false (τ := τ₀) h
  | .unsafeCell _ => fun h => by
    simp only [LLBCSharp.Ty.flatMut, Bool.not_eq_true'] at h
    simpa [LLBCSharp.Ty.hasNestedMutDag] using hasBorrows_false_imp_hasNestedMutDag_false h
  | .refMut _ _ => fun h => by
    simp only [LLBCSharp.Ty.flatMut, Bool.not_eq_true'] at h
    simp [LLBCSharp.Ty.hasNestedMutDag, h, hasBorrows_false_imp_hasNestedMutDag_false h]

theorem hasSelfNestedMutGen_subst_multi {tps : List TyParamDecl} {fnRegs : List LLBC.RegionVar}
    {θ : TySubst} (hval : ValidTySubstMulti tps fnRegs θ)
    (himp : ∀ tp ∈ tps, tp.noBorrows = false → ∃ r_tp, tp.implicitRegion = some r_tp)
    (himp_none : ∀ tp ∈ tps, tp.noBorrows = true → tp.implicitRegion = none)
    (himp_uniq : ∀ tp ∈ tps, ∀ tp' ∈ tps, tp'.id ≠ tp.id →
      tp.implicitRegion.isSome → tp'.implicitRegion ≠ tp.implicitRegion)
    (htp_uniq : ∀ tp₁ ∈ tps, ∀ tp₂ ∈ tps, tp₁.id = tp₂.id → tp₁.implicitRegion = tp₂.implicitRegion) :
    ∀ {τ : GTy},
      τ.hasSelfNestedMutGen tps = false →
      τ.nestedMutShapeOkGen tps = true →
      (∀ ρ ∈ τ.allExplicitRegions, ExplicitRegScoped tps θ ρ) →
      (substGTySym θ τ).hasSelfNestedMut = false
  | .bool, _, _, _ | .int, _, _, _ | .unit, _, _, _ | .rawPtr _, _, _, _ | .adt _, _, _, _ => rfl
  | .pair τ₀ τ₁, hs, hsh, hexp => by
    simp only [GTy.hasSelfNestedMutGen, Bool.or_eq_false_iff] at hs
    simp only [GTy.nestedMutShapeOkGen, Bool.and_eq_true] at hsh
    simp only [substGTySym_pair, LLBCSharp.Ty.hasSelfNestedMut, Bool.or_eq_false_iff]
    exact ⟨hasSelfNestedMutGen_subst_multi hval himp himp_none himp_uniq htp_uniq hs.1 hsh.1
        (fun ρ hρ => hexp ρ (List.mem_append.mpr (Or.inl hρ))),
      hasSelfNestedMutGen_subst_multi hval himp himp_none himp_uniq htp_uniq hs.2 hsh.2
        (fun ρ hρ => hexp ρ (List.mem_append.mpr (Or.inr hρ)))⟩
  | .sum τ₀ τ₁, hs, hsh, hexp => by
    simp only [GTy.hasSelfNestedMutGen, Bool.or_eq_false_iff] at hs
    simp only [GTy.nestedMutShapeOkGen, Bool.and_eq_true] at hsh
    simp only [substGTySym_sum, LLBCSharp.Ty.hasSelfNestedMut, Bool.or_eq_false_iff]
    exact ⟨hasSelfNestedMutGen_subst_multi hval himp himp_none himp_uniq htp_uniq hs.1 hsh.1
        (fun ρ hρ => hexp ρ (List.mem_append.mpr (Or.inl hρ))),
      hasSelfNestedMutGen_subst_multi hval himp himp_none himp_uniq htp_uniq hs.2 hsh.2
        (fun ρ hρ => hexp ρ (List.mem_append.mpr (Or.inr hρ)))⟩
  | .ref ρ τ₀, hs, hsh, hexp => by
    have hf := substGTySym_flatMut_of_flatMutGen_multi hval hsh
    simpa [substGTySym_ref, LLBCSharp.Ty.hasSelfNestedMut] using flatMut_imp_hasSelfNestedMut_false hf
  | .unsafeCell τ₀, hs, hsh, hexp => by
    simp only [GTy.nestedMutShapeOkGen, Bool.not_eq_true'] at hsh
    have hb := substGTySym_hasBorrows_false_multi hval hsh
    simpa [substGTySym_unsafeCell, LLBCSharp.Ty.hasSelfNestedMut] using
      hasBorrows_false_imp_hasSelfNestedMut_false hb
  | .refMut ρ τ₀, hs, hsh, hexp => by
    simp only [GTy.hasSelfNestedMutGen, Bool.or_eq_false_iff, Bool.and_eq_false_iff] at hs
    have hρ : ExplicitRegScoped tps θ ρ := hexp ρ List.mem_cons_self
    have hexp₀ : ∀ ρ' ∈ τ₀.allExplicitRegions, ExplicitRegScoped tps θ ρ' :=
      fun ρ' hρ' => hexp ρ' (List.mem_cons_of_mem _ hρ')
    have hsh₀ : τ₀.nestedMutShapeOkGen tps = true := hsh
    have hrec := hasSelfNestedMutGen_subst_multi hval himp himp_none himp_uniq htp_uniq hs.2 hsh₀ hexp₀
    simp only [substGTySym_refMut, LLBCSharp.Ty.hasSelfNestedMut, Bool.or_eq_false_iff,
      Bool.and_eq_false_iff]
    refine ⟨?_, hrec⟩
    rcases hs.1 with hnb | hnc
    · exact Or.inl (substGTySym_hasBorrows_false_multi hval hnb)
    · right
      cases hm : (substGTySym θ τ₀).containsRegion ρ
      · rfl
      · exfalso
        obtain ⟨r', hr', hc'⟩ := (substGTySym_containsRegion_iff_multi hval himp himp_none himp_uniq
          (τ := τ₀) hsh₀ (fun ρ' hρ' tp htp => (hexp₀ ρ' hρ').1 tp htp) ρ).mp hm
        have hsc' := containsRegion_imp_scopedReg_multi himp_none τ₀ hr' hexp₀
        have heq := mapRegion_inj_of_scoped_multi hval himp_uniq htp_uniq (Or.inl hρ) hsc'
          (by rw [hρ.mapRegion_eq]; exact List.mem_cons_self) hc'
        subst heq; rw [hr'] at hnc; cases hnc
  | .tvar α, _, hsh, _ => by
    dsimp only [GTy.nestedMutShapeOkGen] at hsh
    cases hf : tps.find? (·.id == α) with
    | none => simp [hf] at hsh
    | some tp =>
      obtain ⟨hmem, rfl⟩ := find_tvar_mem_eq hf
      simpa [substGTySym, substGTy] using flatMut_imp_hasSelfNestedMut_false (hval tp hmem).2.1

theorem hasSelfNestedMutTys_of_gen {tps : List TyParamDecl} {fnRegs : List LLBC.RegionVar}
    {θ : TySubst} (hval : ValidTySubstMulti tps fnRegs θ)
    (himp : ∀ tp ∈ tps, tp.noBorrows = false → ∃ r_tp, tp.implicitRegion = some r_tp)
    (himp_none : ∀ tp ∈ tps, tp.noBorrows = true → tp.implicitRegion = none)
    (himp_uniq : ∀ tp ∈ tps, ∀ tp' ∈ tps, tp'.id ≠ tp.id →
      tp.implicitRegion.isSome → tp'.implicitRegion ≠ tp.implicitRegion)
    (htp_uniq : ∀ tp₁ ∈ tps, ∀ tp₂ ∈ tps, tp₁.id = tp₂.id → tp₁.implicitRegion = tp₂.implicitRegion)
    {paramTys : List GTy} {retTy : GTy}
    (hp_sh : ∀ τ ∈ paramTys, τ.nestedMutShapeOkGen tps = true) (hr_sh : retTy.nestedMutShapeOkGen tps = true)
    (hp_exp : ∀ τ ∈ paramTys, ∀ ρ ∈ τ.allExplicitRegions, ExplicitRegScoped tps θ ρ)
    (hr_exp : ∀ ρ ∈ retTy.allExplicitRegions, ExplicitRegScoped tps θ ρ)
    (hself : (paramTys.all (fun τ => !τ.hasSelfNestedMutGen tps) && !retTy.hasSelfNestedMutGen tps) = true) :
    LLBCSharp.hasSelfNestedMutTys (paramTys.map (substGTySym θ)) (substGTySym θ retTy) = false := by
  simp only [Bool.and_eq_true, List.all_eq_true, Bool.not_eq_true'] at hself
  simp only [LLBCSharp.hasSelfNestedMutTys, LLBCSharp.hasSelfNestedMut, Bool.or_eq_false_iff]
  refine ⟨?_, hasSelfNestedMutGen_subst_multi hval himp himp_none himp_uniq htp_uniq hself.2 hr_sh hr_exp⟩
  rw [Bool.eq_false_iff]; intro hm
  rw [List.any_eq_true] at hm
  rcases hm with ⟨⟨_, τ_c⟩, hmem, ht⟩
  rcases List.mem_map.mp hmem with ⟨τ_c', hmem', heq⟩
  cases heq
  rcases List.mem_map.mp hmem' with ⟨τ, hτ, rfl⟩
  have hff := hasSelfNestedMutGen_subst_multi hval himp himp_none himp_uniq htp_uniq
    (hself.1 τ hτ) (hp_sh τ hτ) (hp_exp τ hτ)
  dsimp only at ht
  rw [hff] at ht; cases ht

private theorem hasNestedMutGen_false_imp_flatMutGen {tps : List TyParamDecl} :
    ∀ {τ : GTy}, τ.nestedMutShapeOkGen tps = true → τ.hasNestedMutGen tps = false →
      τ.flatMutGen tps = true
  | .bool, _, _ | .int, _, _ | .unit, _, _ | .rawPtr _, _, _ => rfl
  | .pair τ₀ τ₁, hsh, hn | .sum τ₀ τ₁, hsh, hn => by
    simp only [GTy.nestedMutShapeOkGen, Bool.and_eq_true] at hsh
    simp only [GTy.hasNestedMutGen, Bool.or_eq_false_iff] at hn
    simp [GTy.flatMutGen, hasNestedMutGen_false_imp_flatMutGen hsh.1 hn.1,
      hasNestedMutGen_false_imp_flatMutGen hsh.2 hn.2]
  | .ref _ _, hsh, _ | .adt _, hsh, _ | .tvar _, hsh, _ => hsh
  | .unsafeCell _, hsh, _ => hsh
  | .refMut _ τ₀, hsh, hn => by
    simp only [GTy.hasNestedMutGen, Bool.or_eq_false_iff, Bool.and_eq_false_iff] at hn
    have hsh₀ : τ₀.nestedMutShapeOkGen tps = true := hsh
    have hfl := hasNestedMutGen_false_imp_flatMutGen hsh₀ hn.2
    rcases hn.1 with hnb | hnf
    · simpa [GTy.flatMutGen] using hnb
    · rw [hfl] at hnf; cases hnf

theorem hasNestedMutGen_substDag_multi {tps : List TyParamDecl} {fnRegs : List LLBC.RegionVar}
    {θ : TySubst} (hval : ValidTySubstMulti tps fnRegs θ) :
    ∀ {τ : GTy}, τ.nestedMutShapeOkGen tps = true → τ.hasNestedMutGen tps = false →
      (substGTySym θ τ).hasNestedMutDag = false := by
  intro τ hsh hn
  exact flatMut_imp_hasNestedMutDag_false
    (substGTySym_flatMut_of_flatMutGen_multi hval (hasNestedMutGen_false_imp_flatMutGen hsh hn))

mutual
private theorem llbcHasBorrows_false_imp_hasMutBorrowsIn_false_top (R : List LLBC.RegionVar) :
    ∀ (τ : LLBC.Ty), τ.hasBorrows = false → τ.hasMutBorrowsIn R = false
  | .bool, _ | .int, _ | .unit, _ | .rawPtr _, _ => rfl
  | .ref _ _, h | .refMut _ _, h => by simp [LLBC.Ty.hasBorrows] at h
  | .unsafeCell τ₀, h => by
    simpa [LLBC.Ty.hasMutBorrowsIn] using llbcHasBorrows_false_imp_hasMutBorrowsIn_false_top R τ₀ h
  | .pair τ₀ τ₁, h | .sum τ₀ τ₁, h => by
    simp only [LLBC.Ty.hasBorrows, Bool.or_eq_false_iff] at h
    simp [LLBC.Ty.hasMutBorrowsIn, llbcHasBorrows_false_imp_hasMutBorrowsIn_false_top R τ₀ h.1,
      llbcHasBorrows_false_imp_hasMutBorrowsIn_false_top R τ₁ h.2]
  | .adt s, h => by
    have hsz : sizeOf s.typeArgs < 1 + sizeOf s := by
      cases s; simp only [LLBC.AdtSpec.typeArgs, LLBC.AdtSpec.mk.sizeOf_spec]; omega
    dsimp only [LLBC.Ty.hasBorrows] at h
    rw [LLBC.AdtSpec.hasBorrows_eq, Bool.or_eq_false_iff] at h
    have hrs : s.regionArgs = [] := by
      cases hrs_eq : s.regionArgs with
      | nil => rfl
      | cons _ _ => have h1 := h.1; rw [hrs_eq] at h1; cases h1
    have hargs := llbcTyList_hasBorrows_false_imp_hasMutBorrowsIn_false_top R s.typeArgs h.2
    rcases s with ⟨nm, args, szm, m, fl, rs, bms⟩
    have hrs' : rs = [] := hrs
    dsimp only [LLBC.Ty.hasMutBorrowsIn]
    rw [LLBC.AdtSpec.hasMutBorrowsIn_eq]
    simp only [LLBC.AdtSpec.regionArgs, LLBC.AdtSpec.regionBackModels, LLBC.AdtSpec.typeArgs,
      hrs', List.zip_nil_left, List.any_nil, Bool.false_or]
    exact hargs
termination_by τ => sizeOf τ

private theorem llbcTyList_hasBorrows_false_imp_hasMutBorrowsIn_false_top (R : List LLBC.RegionVar) :
    ∀ (l : LLBC.TyList), l.hasBorrows = false → l.hasMutBorrowsIn R = false
  | .nil, _ => rfl
  | .cons a l', hl => by
    simp only [LLBC.TyList.hasBorrows, Bool.or_eq_false_iff] at hl
    simp [LLBC.TyList.hasMutBorrowsIn, llbcHasBorrows_false_imp_hasMutBorrowsIn_false_top R a hl.1,
      llbcTyList_hasBorrows_false_imp_hasMutBorrowsIn_false_top R l' hl.2]
termination_by l => sizeOf l
end

private theorem llbcHasBorrows_false_imp_hasMutBorrows_false_top :
    ∀ (τ : LLBCSharp.Ty), τ.hasBorrows = false → τ.hasMutBorrows = false
  | .bool, _ | .int, _ | .unit, _ | .rawPtr _, _ => rfl
  | .ref _ _, h | .refMut _ _, h => by simp [LLBCSharp.Ty.hasBorrows] at h
  | .unsafeCell τ₀, h => by
    simpa [LLBCSharp.Ty.hasMutBorrows] using llbcHasBorrows_false_imp_hasMutBorrows_false_top τ₀ h
  | .pair τ₀ τ₁, h | .sum τ₀ τ₁, h => by
    simp only [LLBCSharp.Ty.hasBorrows, Bool.or_eq_false_iff] at h
    simp [LLBCSharp.Ty.hasMutBorrows, llbcHasBorrows_false_imp_hasMutBorrows_false_top τ₀ h.1,
      llbcHasBorrows_false_imp_hasMutBorrows_false_top τ₁ h.2]
  | .adt s, h => by
    rcases s with ⟨nm, args, szm, m, fl, rs, bms⟩
    dsimp only [LLBCSharp.Ty.hasBorrows] at h
    rw [LLBC.AdtSpec.hasBorrows_eq, Bool.or_eq_false_iff] at h
    have hrs : rs = [] := by
      cases hrs_eq : rs with
      | nil => rfl
      | cons _ _ => have h1 := h.1; rw [hrs_eq] at h1; cases h1
    dsimp only [LLBCSharp.Ty.hasMutBorrows]
    rw [LLBC.AdtSpec.hasMutBorrowsIn_eq]
    simp only [LLBC.AdtSpec.regionArgs, LLBC.AdtSpec.regionBackModels, LLBC.AdtSpec.typeArgs,
      hrs, List.zip_nil_left, List.any_nil, Bool.false_or]
    exact llbcTyList_hasBorrows_false_imp_hasMutBorrowsIn_false_top _ args h.2

private theorem zip_any_snd_isSome_false_of_range (P : LLBC.RegionVar → Bool)
    {rs : List LLBC.RegionVar} {bms : List (Option LLBC.ModelTy)}
    (hnone : ∀ i < rs.length, match rs[i]?, bms[i]? with | some _, some (some _) => False | _, _ => True) :
    (rs.zip bms).any (fun p => P p.1 && p.2.isSome) = false := by
  rw [Bool.eq_false_iff]; intro hm
  rw [List.any_eq_true] at hm
  obtain ⟨⟨r, bm⟩, hmem, hsome⟩ := hm
  simp only [Bool.and_eq_true] at hsome
  obtain ⟨i, hi, heq⟩ := List.mem_iff_getElem.mp hmem
  have hlen : i < min rs.length bms.length := by simpa [List.length_zip] using hi
  have hget : (rs.zip bms)[i] = (rs[i], bms[i]) := List.getElem_zip
  rw [hget] at heq
  have h2 : bms[i] = bm := congrArg Prod.snd heq
  cases hbm : bm with
  | none => rw [hbm] at hsome; cases hsome.2
  | some m =>
    have hfalse := hnone i (Nat.lt_of_lt_of_le hlen (Nat.min_le_left _ _))
    have hi1 : i < rs.length := Nat.lt_of_lt_of_le hlen (Nat.min_le_left _ _)
    have hi2 : i < bms.length := Nat.lt_of_lt_of_le hlen (Nat.min_le_right _ _)
    rw [List.getElem?_eq_getElem hi1, List.getElem?_eq_getElem hi2, h2, hbm] at hfalse
    cases h : rs[i] <;> simp_all

theorem hasMutBorrows_false_of_hasMutBorrowsInGen_false {tps : List TyParamDecl}
    {fnRegs : List LLBC.RegionVar} {θ : TySubst} (hval : ValidTySubstMulti tps fnRegs θ)
    (himp : ∀ tp ∈ tps, tp.noBorrows = false → ∃ r_tp, tp.implicitRegion = some r_tp) :
    ∀ (τ : GTy) (R : List LLBC.RegionVar),
      (∀ r ∈ τ.allRegionsGen tps, r ∈ R) →
      τ.nestedMutShapeOkGen tps = true →
      τ.hasMutBorrowsInGen tps R = false →
      (substGTySym θ τ).hasMutBorrows = false
  | .bool, _, _, _, _ | .int, _, _, _, _ | .unit, _, _, _, _ | .rawPtr _, _, _, _, _ => rfl
  | .pair τ₀ τ₁, R, hall, hsh, hm | .sum τ₀ τ₁, R, hall, hsh, hm => by
    simp only [GTy.nestedMutShapeOkGen, Bool.and_eq_true] at hsh
    simp only [GTy.hasMutBorrowsInGen, Bool.or_eq_false_iff] at hm
    simp only [substGTySym_pair, substGTySym_sum, LLBCSharp.Ty.hasMutBorrows, Bool.or_eq_false_iff]
    exact ⟨hasMutBorrows_false_of_hasMutBorrowsInGen_false hval himp τ₀ R
        (fun r hr => hall r (List.mem_append.mpr (Or.inl hr))) hsh.1 hm.1,
      hasMutBorrows_false_of_hasMutBorrowsInGen_false hval himp τ₁ R
        (fun r hr => hall r (List.mem_append.mpr (Or.inr hr))) hsh.2 hm.2⟩
  | .ref _ τ₀, R, hall, hsh, hm => by
    simpa [substGTySym_ref, LLBCSharp.Ty.hasMutBorrows] using
      hasMutBorrows_false_of_hasMutBorrowsInGen_false hval himp τ₀ R
        (fun r hr => hall r (List.mem_cons_of_mem _ hr))
        (flatMutGen_imp_nestedMutShapeOkGen hsh) hm
  | .unsafeCell τ₀, R, _, hsh, _ => by
    simp only [GTy.nestedMutShapeOkGen, Bool.not_eq_true'] at hsh
    simpa [substGTySym_unsafeCell, LLBCSharp.Ty.hasMutBorrows] using
      llbcHasBorrows_false_imp_hasMutBorrows_false_top _ (substGTySym_hasBorrows_false_multi hval hsh)
  | .refMut ρ τ₀, R, hall, _, hm => by
    exfalso
    have hmem : R.contains ρ = true := List.contains_iff_mem.mpr (hall ρ List.mem_cons_self)
    dsimp only [GTy.hasMutBorrowsInGen] at hm
    rw [hmem] at hm
    cases hm
  | .adt (.mk nm args szm1 m fr se sy cp rs bms), R, hall, hsh, hm => by
    simp only [GTy.nestedMutShapeOkGen, GAdtSpec.typeArgs, Bool.not_eq_true'] at hsh
    have hb_args := substGTyList_hasBorrows_false_multi hval hsh
    simp only [GTy.hasMutBorrowsInGen, GAdtSpec.hasMutBorrowsInGen, Bool.or_eq_false_iff] at hm
    have hnone : ∀ i < rs.length, match rs[i]?, bms[i]? with | some _, some (some _) => False | _, _ => True := by
      intro i hi
      cases hrs_i : rs[i]? with
      | none => trivial
      | some ρ =>
        cases hbms_i : bms[i]? with
        | none => trivial
        | some obm =>
          cases obm with
          | none => trivial
          | some _ =>
            have hρ_mem : ρ ∈ rs := by
              have hge : rs[i] = ρ := Option.some.inj ((List.getElem?_eq_getElem hi).symm.trans hrs_i)
              rw [← hge]; exact List.getElem_mem hi
            have hρ_R : R.contains ρ = true :=
              List.contains_iff_mem.mpr (hall ρ (List.mem_append.mpr (Or.inl hρ_mem)))
            exfalso
            have htrue : ((List.range rs.length).any fun idx =>
                match rs[idx]?, bms[idx]? with
                | some ρ, some (some _) => R.contains ρ
                | _, _ => false) = true :=
              List.any_eq_true.mpr ⟨i, List.mem_range.mpr hi, by rw [hrs_i, hbms_i]; exact hρ_R⟩
            exact Bool.noConfusion (htrue.symm.trans hm.1)
    dsimp only [substGTySym, substGTy, LLBCSharp.toSymbolicTy, LLBCSharp.Ty.hasMutBorrows, substGAdtSpec]
    rw [LLBC.AdtSpec.hasMutBorrowsIn_eq]
    simp only [LLBC.AdtSpec.regionArgs, LLBC.AdtSpec.regionBackModels, LLBC.AdtSpec.typeArgs,
      zip_any_snd_isSome_false_of_range _ hnone, Bool.false_or]
    exact llbcTyList_hasBorrows_false_imp_hasMutBorrowsIn_false_top _ _ hb_args
  | .tvar α, R, hall, hsh, hm => by
    dsimp only [GTy.nestedMutShapeOkGen] at hsh
    cases hf : tps.find? (·.id == α) with
    | none => simp [hf] at hsh
    | some tp =>
      obtain ⟨hmem, rfl⟩ := find_tvar_mem_eq hf
      dsimp only [GTy.hasMutBorrowsInGen] at hm
      rw [hf] at hm
      cases hnb : tp.noBorrows
      · exfalso
        obtain ⟨r_tp, hreg⟩ := himp tp hmem hnb
        have hr_in : r_tp ∈ (GTy.tvar tp.id).allRegionsGen tps := by
          simp [GTy.allRegionsGen, hf, hnb, hreg]
        have hr_R : R.contains r_tp = true := List.contains_iff_mem.mpr (hall r_tp hr_in)
        simp only [hnb, Bool.false_eq_true, ↓reduceIte, hreg, hr_R] at hm
        cases hm
      · have hfb := (hval tp hmem).2.2.2.2.2.2.2.2.1 hnb
        simpa [substGTySym, substGTy] using llbcHasBorrows_false_imp_hasMutBorrows_false_top _ hfb

theorem noNestedMutInSumGen_substDag_multi {tps : List TyParamDecl} {fnRegs : List LLBC.RegionVar}
    {θ : TySubst} (hval : ValidTySubstMulti tps fnRegs θ)
    (himp : ∀ tp ∈ tps, tp.noBorrows = false → ∃ r_tp, tp.implicitRegion = some r_tp)
    (htvar_ns : ∀ tp ∈ tps, (LLBCSharp.toSymbolicTy (θ tp.id)).noNestedMutInSumDag = true) :
    ∀ {τ : GTy}, τ.nestedMutShapeOkGen tps = true → τ.noNestedMutInSumGen tps = true →
      (substGTySym θ τ).noNestedMutInSumDag = true
  | .bool, _, _ | .int, _, _ | .unit, _, _ | .rawPtr _, _, _ | .adt _, _, _ => rfl
  | .pair τ₀ τ₁, hsh, hns => by
    simp only [GTy.nestedMutShapeOkGen, Bool.and_eq_true] at hsh
    simp only [GTy.noNestedMutInSumGen, Bool.and_eq_true] at hns
    simp [substGTySym_pair, LLBCSharp.Ty.noNestedMutInSumDag,
      noNestedMutInSumGen_substDag_multi hval himp htvar_ns hsh.1 hns.1,
      noNestedMutInSumGen_substDag_multi hval himp htvar_ns hsh.2 hns.2]
  | .sum τ₀ τ₁, hsh, hns => by
    simp only [GTy.nestedMutShapeOkGen, Bool.and_eq_true] at hsh
    simp only [GTy.noNestedMutInSumGen, Bool.and_eq_true, Bool.not_eq_true'] at hns
    have hn₀ := hasNestedMutGen_substDag_multi hval hsh.1 hns.1.1.1
    have hn₁ := hasNestedMutGen_substDag_multi hval hsh.2 hns.1.1.2
    have hm₀ := hasMutBorrows_false_of_hasMutBorrowsInGen_false hval himp τ₀ (τ₀.allRegionsGen tps)
      (fun _ hr => hr) hsh.1 hns.1.2
    have hm₁ := hasMutBorrows_false_of_hasMutBorrowsInGen_false hval himp τ₁ (τ₁.allRegionsGen tps)
      (fun _ hr => hr) hsh.2 hns.2
    simp [substGTySym_sum, LLBCSharp.Ty.noNestedMutInSumDag, hn₀, hn₁, hm₀, hm₁]
  | .ref _ τ₀, hsh, hns => by
    simp only [GTy.noNestedMutInSumGen, Bool.not_eq_true'] at hns
    have hn := hasNestedMutGen_substDag_multi hval (flatMutGen_imp_nestedMutShapeOkGen hsh) hns
    simp [substGTySym_ref, LLBCSharp.Ty.noNestedMutInSumDag, hn]
  | .unsafeCell τ₀, hsh, hns => by
    simp only [GTy.nestedMutShapeOkGen, Bool.not_eq_true'] at hsh
    simp only [GTy.noNestedMutInSumGen, Bool.not_eq_true'] at hns
    have hn := hasBorrows_false_imp_hasNestedMutDag_false (substGTySym_hasBorrows_false_multi hval hsh)
    simp [substGTySym_unsafeCell, LLBCSharp.Ty.noNestedMutInSumDag, hn]
  | .refMut _ τ₀, hsh, hns => by
    simp only [GTy.noNestedMutInSumGen, Bool.and_eq_true, Bool.not_eq_true'] at hns
    have hsh₀ : τ₀.nestedMutShapeOkGen tps = true := hsh
    have hns₀ : τ₀.noNestedMutInSumGen tps = true := hns.2
    have hsh_c := substGTySym_nestedMutShapeOk_multi hval τ₀ hsh₀
    have hns_c := noNestedMutInSumGen_substDag_multi hval himp htvar_ns hsh₀ hns₀
    simp [substGTySym_refMut, LLBCSharp.Ty.noNestedMutInSumDag, hsh_c, hns_c]
  | .tvar α, hsh, _ => by
    dsimp only [GTy.nestedMutShapeOkGen] at hsh
    cases hf : tps.find? (·.id == α) with
    | none => simp [hf] at hsh
    | some tp =>
      obtain ⟨hmem, rfl⟩ := find_tvar_mem_eq hf
      exact htvar_ns tp hmem

theorem collectNestedOuterRegionsDag_eq_nil_of_hasBorrows_false (c : LLBC.RegionVar) :
    ∀ {τ : LLBCSharp.Ty}, τ.hasBorrows = false → τ.collectNestedOuterRegionsDag c = []
  | .bool, _ | .int, _ | .unit, _ | .rawPtr _, _ | .adt _, _ => rfl
  | .ref _ _, h | .refMut _ _, h => by simp [LLBCSharp.Ty.hasBorrows] at h
  | .unsafeCell τ₀, h => by
    simpa [LLBCSharp.Ty.hasBorrows, LLBCSharp.Ty.collectNestedOuterRegionsDag] using
      collectNestedOuterRegionsDag_eq_nil_of_hasBorrows_false c (τ := τ₀) h
  | .pair τ₀ τ₁, h | .sum τ₀ τ₁, h => by
    simp only [LLBCSharp.Ty.hasBorrows, Bool.or_eq_false_iff] at h
    simp [LLBCSharp.Ty.collectNestedOuterRegionsDag,
      collectNestedOuterRegionsDag_eq_nil_of_hasBorrows_false c h.1,
      collectNestedOuterRegionsDag_eq_nil_of_hasBorrows_false c h.2]

theorem collectNestedOuterRegionsDag_eq_nil_of_flatMut (c : LLBC.RegionVar) :
    ∀ {τ : LLBCSharp.Ty}, τ.flatMut = true → τ.collectNestedOuterRegionsDag c = []
  | .bool => fun _ => rfl
  | .int => fun _ => rfl
  | .unit => fun _ => rfl
  | .rawPtr _ => fun _ => rfl
  | .adt _ => fun _ => rfl
  | .pair τ₀ τ₁ => fun h => by
    simp only [LLBCSharp.Ty.flatMut, Bool.and_eq_true] at h
    simp [LLBCSharp.Ty.collectNestedOuterRegionsDag,
      collectNestedOuterRegionsDag_eq_nil_of_flatMut c (τ := τ₀) h.1,
      collectNestedOuterRegionsDag_eq_nil_of_flatMut c (τ := τ₁) h.2]
  | .sum τ₀ τ₁ => fun h => by
    simp only [LLBCSharp.Ty.flatMut, Bool.and_eq_true] at h
    simp [LLBCSharp.Ty.collectNestedOuterRegionsDag,
      collectNestedOuterRegionsDag_eq_nil_of_flatMut c (τ := τ₀) h.1,
      collectNestedOuterRegionsDag_eq_nil_of_flatMut c (τ := τ₁) h.2]
  | .ref _ τ₀ => fun h => by
    simpa [LLBCSharp.Ty.flatMut, LLBCSharp.Ty.collectNestedOuterRegionsDag] using
      collectNestedOuterRegionsDag_eq_nil_of_flatMut c (τ := τ₀) h
  | .unsafeCell _ => fun h => by
    simp only [LLBCSharp.Ty.flatMut, Bool.not_eq_true'] at h
    simpa [LLBCSharp.Ty.collectNestedOuterRegionsDag] using
      collectNestedOuterRegionsDag_eq_nil_of_hasBorrows_false c h
  | .refMut _ _ => fun h => by
    simp only [LLBCSharp.Ty.flatMut, Bool.not_eq_true'] at h
    simp [LLBCSharp.Ty.collectNestedOuterRegionsDag, h,
      collectNestedOuterRegionsDag_eq_nil_of_hasBorrows_false c h]

private theorem collectOuterOf_eq_nil_of_hasBorrowsOf_false {tps : List TyParamDecl} (r : LLBC.RegionVar) :
    ∀ {τ : GTy}, τ.hasBorrowsOf tps = false → τ.collectOuterOf r tps = []
  | .bool => fun _ => rfl
  | .int => fun _ => rfl
  | .unit => fun _ => rfl
  | .rawPtr _ => fun _ => rfl
  | .adt _ => fun _ => rfl
  | .tvar _ => fun _ => rfl
  | .pair τ₀ τ₁ => fun h => by
    simp only [GTy.hasBorrowsOf, Bool.or_eq_false_iff] at h
    simp [GTy.collectOuterOf, collectOuterOf_eq_nil_of_hasBorrowsOf_false r (τ := τ₀) h.1,
      collectOuterOf_eq_nil_of_hasBorrowsOf_false r (τ := τ₁) h.2]
  | .sum τ₀ τ₁ => fun h => by
    simp only [GTy.hasBorrowsOf, Bool.or_eq_false_iff] at h
    simp [GTy.collectOuterOf, collectOuterOf_eq_nil_of_hasBorrowsOf_false r (τ := τ₀) h.1,
      collectOuterOf_eq_nil_of_hasBorrowsOf_false r (τ := τ₁) h.2]
  | .ref _ _ => fun h => by simp [GTy.hasBorrowsOf] at h
  | .refMut _ _ => fun h => by simp [GTy.hasBorrowsOf] at h
  | .unsafeCell τ₀ => fun h => by
    simp only [GTy.hasBorrowsOf] at h
    exact collectOuterOf_eq_nil_of_hasBorrowsOf_false r (τ := τ₀) h

theorem collectNestedOuterRegionsDag_eq_collectOuterOf {tps : List TyParamDecl} {fnRegs : List LLBC.RegionVar}
    {θ : TySubst} (hval : ValidTySubstMulti tps fnRegs θ)
    (himp : ∀ tp ∈ tps, tp.noBorrows = false → ∃ r_tp, tp.implicitRegion = some r_tp)
    (himp_none : ∀ tp ∈ tps, tp.noBorrows = true → tp.implicitRegion = none)
    (himp_uniq : ∀ tp ∈ tps, ∀ tp' ∈ tps, tp'.id ≠ tp.id →
      tp.implicitRegion.isSome → tp'.implicitRegion ≠ tp.implicitRegion)
    (htp_uniq : ∀ tp₁ ∈ tps, ∀ tp₂ ∈ tps, tp₁.id = tp₂.id → tp₁.implicitRegion = tp₂.implicitRegion)
    {r c : LLBC.RegionVar} (hr : ScopedReg tps θ r) (hc : c ∈ mapRegion tps θ r) :
    ∀ {τ : GTy}, τ.nestedMutShapeOkGen tps = true →
      (∀ ρ ∈ τ.allExplicitRegions, ExplicitRegScoped tps θ ρ) →
      (substGTySym θ τ).collectNestedOuterRegionsDag c = τ.collectOuterOf r tps
  | .bool, _, _ | .int, _, _ | .unit, _, _ | .rawPtr _, _, _ | .adt _, _, _ => rfl
  | .pair τ₀ τ₁, hsh, hexp | .sum τ₀ τ₁, hsh, hexp => by
    simp only [GTy.nestedMutShapeOkGen, Bool.and_eq_true] at hsh
    simp only [GTy.allExplicitRegions, List.mem_append] at hexp
    simp [substGTySym_pair, substGTySym_sum, LLBCSharp.Ty.collectNestedOuterRegionsDag, GTy.collectOuterOf,
      collectNestedOuterRegionsDag_eq_collectOuterOf hval himp himp_none himp_uniq htp_uniq hr hc hsh.1
        (fun ρ hρ => hexp ρ (Or.inl hρ)),
      collectNestedOuterRegionsDag_eq_collectOuterOf hval himp himp_none himp_uniq htp_uniq hr hc hsh.2
        (fun ρ hρ => hexp ρ (Or.inr hρ))]
  | .ref _ τ₀, hsh, hexp => by
    have hsh₀ := flatMutGen_imp_nestedMutShapeOkGen hsh
    simpa [substGTySym_ref, LLBCSharp.Ty.collectNestedOuterRegionsDag, GTy.collectOuterOf] using
      collectNestedOuterRegionsDag_eq_collectOuterOf hval himp himp_none himp_uniq htp_uniq hr hc hsh₀
        (fun ρ hρ => hexp ρ (List.mem_cons_of_mem _ hρ))
  | .unsafeCell τ₀, hsh, _ => by
    simp only [GTy.nestedMutShapeOkGen, Bool.not_eq_true'] at hsh
    have hb_c := substGTySym_hasBorrows_false_multi hval hsh
    simp [substGTySym_unsafeCell, LLBCSharp.Ty.collectNestedOuterRegionsDag, GTy.collectOuterOf,
      collectNestedOuterRegionsDag_eq_nil_of_hasBorrows_false c hb_c,
      collectOuterOf_eq_nil_of_hasBorrowsOf_false r hsh]
  | .refMut ρ τ₀, hsh, hexp => by
    have hρ : ExplicitRegScoped tps θ ρ := hexp ρ List.mem_cons_self
    have hexp₀ : ∀ ρ' ∈ τ₀.allExplicitRegions, ExplicitRegScoped tps θ ρ' :=
      fun ρ' hρ' => hexp ρ' (List.mem_cons_of_mem _ hρ')
    have hsh₀ : τ₀.nestedMutShapeOkGen tps = true := hsh
    have ih := collectNestedOuterRegionsDag_eq_collectOuterOf hval himp himp_none himp_uniq htp_uniq
      hr hc hsh₀ hexp₀
    have hsh_c := substGTySym_nestedMutShapeOk_multi hval τ₀ hsh₀
    have hcr_iff : (substGTySym θ τ₀).containsRegion c = true ↔ τ₀.containsRegion tps r = true := by
      rw [substGTySym_containsRegion_iff_multi hval himp himp_none himp_uniq hsh₀
        (fun ρ' hρ' tp htp => (hexp₀ ρ' hρ').1 tp htp) c]
      exact ⟨fun ⟨r', hr', hc'⟩ => by
          have hsc' := containsRegion_imp_scopedReg_multi himp_none τ₀ hr' hexp₀
          rw [mapRegion_inj_of_scoped_multi hval himp_uniq htp_uniq hr hsc' hc hc']; exact hr',
        fun hr' => ⟨r, hr', hc⟩⟩
    have hne_iff : (ρ != c) = (ρ != r) := by
      rw [Bool.eq_iff_iff]; simp only [bne_iff_ne, ne_eq]
      refine not_congr ⟨fun h => ?_, fun h => ?_⟩
      · subst h
        exact mapRegion_inj_of_scoped_multi hval himp_uniq htp_uniq (Or.inl hρ) hr
          (by rw [hρ.mapRegion_eq]; exact List.mem_cons_self) hc
      · subst h; rw [hρ.mapRegion_eq, List.mem_singleton] at hc; exact hc.symm
    dsimp only [substGTySym_refMut, LLBCSharp.Ty.collectNestedOuterRegionsDag, GTy.collectOuterOf]
    rw [ih, hsh_c, Bool.eq_iff_iff.mpr hcr_iff, hne_iff]
    cases hcr : τ₀.containsRegion tps r
    · simp
    · have hc_in : (substGTySym θ τ₀).containsRegion c = true := hcr_iff.mpr hcr
      have hb_c : (substGTySym θ τ₀).hasBorrows = true := by
        cases hb : (substGTySym θ τ₀).hasBorrows
        · rw [containsRegion_llbc_iff_mem_allRegions,
            symTy_allRegions_eq_nil_of_hasBorrows_false _ hb] at hc_in
          cases hc_in
        · rfl
      simp [hb_c]
  | .tvar α, hsh, _ => by
    dsimp only [GTy.nestedMutShapeOkGen] at hsh
    cases hf : tps.find? (·.id == α) with
    | none => simp [hf] at hsh
    | some tp =>
      obtain ⟨hmem, rfl⟩ := find_tvar_mem_eq hf
      simpa [substGTySym, substGTy, GTy.collectOuterOf] using
        collectNestedOuterRegionsDag_eq_nil_of_flatMut c (hval tp hmem).2.1

theorem mem_collectNestedOuterRegions_imp_dag (c : LLBC.RegionVar) :
    ∀ {τ : LLBCSharp.Ty} {ρ' : LLBC.RegionVar},
      ρ' ∈ τ.collectNestedOuterRegions c → ρ' ∈ τ.collectNestedOuterRegionsDag c
  | .bool, _, h | .int, _, h | .unit, _, h | .rawPtr _, _, h | .adt _, _, h => by cases h
  | .pair τ₀ τ₁, ρ', h | .sum τ₀ τ₁, ρ', h => by
    simp only [LLBCSharp.Ty.collectNestedOuterRegions, List.mem_eraseDups, List.mem_append] at h
    simp only [LLBCSharp.Ty.collectNestedOuterRegionsDag, List.mem_eraseDups, List.mem_append]
    rcases h with h | h
    · exact Or.inl (mem_collectNestedOuterRegions_imp_dag c h)
    · exact Or.inr (mem_collectNestedOuterRegions_imp_dag c h)
  | .ref _ τ₀, ρ', h | .unsafeCell τ₀, ρ', h =>
    mem_collectNestedOuterRegions_imp_dag c (τ := τ₀) h
  | .refMut ρ₀ τ_in, ρ', h => by
    dsimp only [LLBCSharp.Ty.collectNestedOuterRegions] at h
    dsimp only [LLBCSharp.Ty.collectNestedOuterRegionsDag]
    split at h
    · next hc =>
      simp only [Bool.and_eq_true] at hc
      have hsh := LLBCSharp.Ty.flatMut_imp_nestedMutShapeOk hc.1.2
      have hc' : (ρ₀ != c && τ_in.hasBorrows && τ_in.nestedMutShapeOk && τ_in.containsRegion c) = true := by
        simp [hc.1.1.1, hc.1.1.2, hsh, hc.2]
      simp only [hc', ↓reduceIte, List.mem_eraseDups, List.mem_cons] at h ⊢
      rcases h with rfl | h
      · exact Or.inl rfl
      · exact Or.inr (mem_collectNestedOuterRegions_imp_dag c h)
    · split
      · rw [List.mem_eraseDups, List.mem_cons]
        exact Or.inr (mem_collectNestedOuterRegions_imp_dag c h)
      · exact mem_collectNestedOuterRegions_imp_dag c h

theorem collectNestedOuterRegionsDag_nil_imp_flat (c : LLBC.RegionVar) {τ : LLBCSharp.Ty}
    (h : τ.collectNestedOuterRegionsDag c = []) : τ.collectNestedOuterRegions c = [] := by
  rw [List.eq_nil_iff_forall_not_mem]
  intro ρ' hm
  have hm' := mem_collectNestedOuterRegions_imp_dag c hm
  rw [h] at hm'; cases hm'

private theorem exists_min_of_ne_nil {α : Type} (rank : α → Nat) :
    ∀ (xs : List α), xs ≠ [] → ∃ m ∈ xs, ∀ y ∈ xs, rank m ≤ rank y
  | [], h => absurd rfl h
  | [x], _ => ⟨x, List.mem_cons_self, fun y hy => by rw [List.mem_singleton.mp hy]; exact Nat.le_refl _⟩
  | x :: a :: xs, _ => by
    obtain ⟨m, hm, hmin⟩ := exists_min_of_ne_nil rank (a :: xs) (by simp)
    by_cases hx : rank x ≤ rank m
    · exact ⟨x, List.mem_cons_self, fun y hy => by
        rcases List.mem_cons.mp hy with rfl | hy'
        · exact Nat.le_refl _
        · exact Nat.le_trans hx (hmin y hy')⟩
    · exact ⟨m, List.mem_cons_of_mem _ hm, fun y hy => by
        rcases List.mem_cons.mp hy with rfl | hy'
        · omega
        · exact hmin y hy'⟩

private theorem length_filter_lt_of_not_mem {α : Type} {p : α → Bool} {m : α} :
    ∀ {xs : List α}, m ∈ xs → p m = false → (xs.filter p).length < xs.length
  | [], hm, _ => by cases hm
  | x :: xs, hm, hpm => by
    rw [List.filter_cons]
    rcases List.mem_cons.mp hm with rfl | hm'
    · rw [hpm]; simp only [Bool.false_eq_true, ↓reduceIte, List.length_cons]
      exact Nat.lt_succ_of_le (List.length_filter_le (p := p) (l := xs))
    · have ih := length_filter_lt_of_not_mem hm' hpm
      cases hp : p x
      · simp only [Bool.false_eq_true, ↓reduceIte, List.length_cons]
        exact Nat.lt_trans ih (Nat.lt_succ_self _)
      · simp only [↓reduceIte, List.length_cons]
        exact Nat.succ_lt_succ ih

theorem mem_peelDagLayers_of_rank (preds : LLBCSharp.DagNode → List LLBCSharp.DagNode)
    (rank : LLBCSharp.DagNode → Nat) :
    ∀ (k : Nat) (rem : List LLBCSharp.DagNode),
      rem.length ≤ k →
      (∀ u ∈ rem, ∀ p ∈ preds u, p ∈ rem → rank p < rank u) →
      ∀ u ∈ rem, ∃ l ∈ LLBCSharp.peelDagLayers preds k rem, u ∈ l
  | 0, rem, hlen, _, u, hu => by
    cases rem with
    | nil => cases hu
    | cons _ _ => simp at hlen
  | k + 1, rem, hlen, hrank, u, hu => by
    cases rem with
    | nil => cases hu
    | cons x xs =>
      let rlist := x :: xs
      obtain ⟨m, hm_rem, hm_min⟩ := exists_min_of_ne_nil rank rlist (by simp)
      have hm_ok : (preds m).all (fun p => !rlist.contains p) = true := by
        rw [List.all_eq_true]
        intro p hp
        rw [Bool.not_eq_true', Bool.eq_false_iff]
        intro hc_mem
        have hp_rem := List.contains_iff_mem.mp hc_mem
        have hlt := hrank m hm_rem p hp hp_rem
        have hle := hm_min p hp_rem
        omega
      let ready := (LLBCSharp.peelDagStep preds rlist).1
      let blocked := (LLBCSharp.peelDagStep preds rlist).2
      have hm_ready : m ∈ ready := List.mem_filter.mpr ⟨hm_rem, hm_ok⟩
      have hready_ne : ready.isEmpty = false := by
        cases hr : ready with
        | nil => rw [hr] at hm_ready; cases hm_ready
        | cons _ _ => rfl
      have hm_not_blk : (preds m).any (fun p => rlist.contains p) = false := by
        rw [Bool.eq_false_iff]
        intro hany
        rw [List.any_eq_true] at hany
        rcases hany with ⟨p, hp, hpr⟩
        have hlt := hrank m hm_rem p hp (List.contains_iff_mem.mp hpr)
        have hle := hm_min p (List.contains_iff_mem.mp hpr)
        omega
      have hblk_lt : blocked.length < rlist.length :=
        length_filter_lt_of_not_mem hm_rem hm_not_blk
      have hblk_le : blocked.length ≤ k := Nat.le_of_lt_succ (Nat.lt_of_lt_of_le hblk_lt hlen)
      have hblk_sub : ∀ w ∈ blocked, w ∈ rlist := fun w hw => (List.mem_filter.mp hw).1
      have hpeel : LLBCSharp.peelDagLayers preds (k + 1) rlist =
          ready :: LLBCSharp.peelDagLayers preds k blocked := by
        dsimp only [LLBCSharp.peelDagLayers]
        simp [rlist, ready, blocked, hready_ne]
      rw [hpeel]
      by_cases hu_ready : (preds u).all (fun p => !rlist.contains p) = true
      · exact ⟨ready, List.mem_cons_self, List.mem_filter.mpr ⟨hu, hu_ready⟩⟩
      · cases hnone : (preds u).any (fun p => rlist.contains p)
        · exfalso
          apply hu_ready
          rw [List.all_eq_true]
          intro p hp
          rw [Bool.not_eq_true']
          apply Bool.eq_false_iff.mpr
          intro hp_rem
          rw [List.any_eq_false] at hnone
          exact (hnone p hp) hp_rem
        · obtain ⟨l, hl, hul⟩ := mem_peelDagLayers_of_rank preds rank k blocked hblk_le
            (fun w hw p hp hpb => hrank w (hblk_sub w hw) p hp (hblk_sub p hpb))
            u (List.mem_filter.mpr ⟨hu, hnone⟩)
          exact ⟨l, List.mem_cons_of_mem _ hl, hul⟩

private theorem giveBackDataTy?_isSome_iff_llbc (R : List LLBC.RegionVar) (θ : TySubst) :
    ∀ (τ : GTy), (LLBCSharp.giveBackDataTy? R (substGTySym θ τ)).isSome =
      (LLBCSharp.giveBackDataTyLLBC? R (substGTy θ τ)).isSome := by
  intro τ
  induction τ with
  | bool | int | unit | rawPtr _ => rfl
  | pair τ₀ τ₁ ih₀ ih₁ =>
    dsimp only [substGTySym_pair, substGTy, LLBCSharp.giveBackDataTy?, LLBCSharp.giveBackDataTyLLBC?]
    cases h0 : LLBCSharp.giveBackDataTy? R (substGTySym θ τ₀) <;>
      cases h1 : LLBCSharp.giveBackDataTy? R (substGTySym θ τ₁) <;>
      cases g0 : LLBCSharp.giveBackDataTyLLBC? R (substGTy θ τ₀) <;>
      cases g1 : LLBCSharp.giveBackDataTyLLBC? R (substGTy θ τ₁) <;>
      simp [h0, g0] at ih₀ <;> simp [h1, g1] at ih₁ <;>
      simp [LLBCSharp.combinePairBackTy]
  | sum τ₀ τ₁ ih₀ ih₁ =>
    dsimp only [substGTySym_sum, substGTy, LLBCSharp.giveBackDataTy?, LLBCSharp.giveBackDataTyLLBC?]
    cases h0 : LLBCSharp.giveBackDataTy? R (substGTySym θ τ₀) <;>
      cases h1 : LLBCSharp.giveBackDataTy? R (substGTySym θ τ₁) <;>
      cases g0 : LLBCSharp.giveBackDataTyLLBC? R (substGTy θ τ₀) <;>
      cases g1 : LLBCSharp.giveBackDataTyLLBC? R (substGTy θ τ₁) <;>
      simp [h0, g0] at ih₀ <;> simp [h1, g1] at ih₁ <;> rfl
  | ref _ _ | unsafeCell _ => rfl
  | refMut ρ τ₀ ih₀ =>
    simp only [substGTySym_refMut, substGTy, LLBCSharp.giveBackDataTy?, LLBCSharp.giveBackDataTyLLBC?]
    split
    · rfl
    · exact ih₀
  | adt s => rfl
  | tvar α =>
    suffices h : ∀ (t : LLBC.Ty), (LLBCSharp.giveBackDataTy? R (LLBCSharp.toSymbolicTy t)).isSome =
        (LLBCSharp.giveBackDataTyLLBC? R t).isSome from h (θ α)
    intro t
    induction t with
    | bool | int | unit | rawPtr _ | unsafeCell _ | ref _ _ => rfl
    | refMut ρ t₀ ih =>
      simp only [LLBCSharp.toSymbolicTy, LLBCSharp.giveBackDataTy?, LLBCSharp.giveBackDataTyLLBC?]
      split
      · rfl
      · exact ih
    | pair a b iha ihb =>
      dsimp only [LLBCSharp.toSymbolicTy, LLBCSharp.giveBackDataTy?, LLBCSharp.giveBackDataTyLLBC?]
      cases h0 : LLBCSharp.giveBackDataTy? R (LLBCSharp.toSymbolicTy a) <;>
        cases h1 : LLBCSharp.giveBackDataTy? R (LLBCSharp.toSymbolicTy b) <;>
        cases g0 : LLBCSharp.giveBackDataTyLLBC? R a <;>
        cases g1 : LLBCSharp.giveBackDataTyLLBC? R b <;>
        simp [h0, g0] at iha <;> simp [h1, g1] at ihb <;>
        simp [LLBCSharp.combinePairBackTy]
    | sum a b iha ihb =>
      dsimp only [LLBCSharp.toSymbolicTy, LLBCSharp.giveBackDataTy?, LLBCSharp.giveBackDataTyLLBC?]
      cases h0 : LLBCSharp.giveBackDataTy? R (LLBCSharp.toSymbolicTy a) <;>
        cases h1 : LLBCSharp.giveBackDataTy? R (LLBCSharp.toSymbolicTy b) <;>
        cases g0 : LLBCSharp.giveBackDataTyLLBC? R a <;>
        cases g1 : LLBCSharp.giveBackDataTyLLBC? R b <;>
        simp [h0, g0] at iha <;> simp [h1, g1] at ihb <;> rfl
    | adt s => rfl

private theorem foldl_adtGTy_isSome_mono (name : LLBC.AdtName) (R : List LLBC.RegionVar) :
    ∀ (xs : List (LLBC.RegionVar × Option LLBC.ModelTy)) (acc : Option GTy),
      acc.isSome = true →
      (xs.foldl (fun acc (ρ, bm) => match bm with
        | some m => if R.contains ρ then combinePairGTy acc (some (modelTyToBackGTy name m)) else acc
        | none => acc) acc).isSome = true
  | [], _, ha => ha
  | (ρ, bm) :: xs, acc, ha => by
    dsimp only [List.foldl_cons]
    refine foldl_adtGTy_isSome_mono name R xs _ ?_
    cases bm with
    | none => exact ha
    | some m =>
      cases hmem : R.contains ρ
      · simp only [Bool.false_eq_true, ↓reduceIte]; exact ha
      · simp only [↓reduceIte]; cases acc <;> rfl

private theorem foldl_adtGTy_isSome_of_mem (name : LLBC.AdtName) (r : LLBC.RegionVar) :
    ∀ (xs : List (LLBC.RegionVar × Option LLBC.ModelTy)) (acc : Option GTy) (m : LLBC.ModelTy),
      (r, some m) ∈ xs →
      (xs.foldl (fun acc (ρ, bm) => match bm with
        | some m => if [r].contains ρ then combinePairGTy acc (some (modelTyToBackGTy name m)) else acc
        | none => acc) acc).isSome = true
  | [], _, _, h => by cases h
  | (ρ, bm) :: xs, acc, m, hm => by
    dsimp only [List.foldl_cons]
    rcases List.mem_cons.mp hm with heq | hm'
    · cases heq
      refine foldl_adtGTy_isSome_mono name [r] xs _ ?_
      have hcon : ([r].contains r) = true := by simp
      rw [hcon]; simp only [↓reduceIte]; cases acc <;> rfl
    · exact foldl_adtGTy_isSome_of_mem name r xs _ m hm'

mutual
private theorem hasBorrowsOf_false_imp_hasMutBorrowsInGen_false_ty {tps : List TyParamDecl}
    (R : List LLBC.RegionVar) :
    ∀ (τ : GTy), τ.hasBorrowsOf tps = false → τ.hasMutBorrowsInGen tps R = false
  | .bool, _ | .int, _ | .unit, _ | .rawPtr _, _ => rfl
  | .pair a b, ha | .sum a b, ha => by
    simp only [GTy.hasBorrowsOf, Bool.or_eq_false_iff] at ha
    simp [GTy.hasMutBorrowsInGen, hasBorrowsOf_false_imp_hasMutBorrowsInGen_false_ty R a ha.1,
      hasBorrowsOf_false_imp_hasMutBorrowsInGen_false_ty R b ha.2]
  | .unsafeCell a, ha => by
    simpa [GTy.hasMutBorrowsInGen] using hasBorrowsOf_false_imp_hasMutBorrowsInGen_false_ty R a ha
  | .ref _ _, ha | .refMut _ _, ha => by simp [GTy.hasBorrowsOf] at ha
  | .adt s, ha => by
    have hsz : sizeOf s.typeArgs < 1 + sizeOf s := by
      cases s; simp only [GAdtSpec.typeArgs, GAdtSpec.mk.sizeOf_spec]; omega
    have hargs_b : s.typeArgs.hasBorrowsOf tps = false := by
      cases s; simp only [GTy.hasBorrowsOf, GAdtSpec.hasBorrowsOf, Bool.or_eq_false_iff] at ha; exact ha.2
    have hargs := hasBorrowsOf_false_imp_hasMutBorrowsInGen_false R s.typeArgs hargs_b
    rcases s with ⟨nm, args, szm1, m, fr, se, sy, cp, rs, bms⟩
    simp only [GTy.hasBorrowsOf, GAdtSpec.hasBorrowsOf, Bool.or_eq_false_iff] at ha
    have hrs : rs = [] := by cases rs <;> simp_all
    dsimp only [GTy.hasMutBorrowsInGen, GAdtSpec.hasMutBorrowsInGen]
    rw [hrs]
    simp only [List.length_nil, List.range_zero, List.any_nil, Bool.false_or]
    exact hargs
  | .tvar α, ha => by
    dsimp only [GTy.hasBorrowsOf] at ha
    dsimp only [GTy.hasMutBorrowsInGen]
    cases hf : tps.find? (·.id == α) <;> simp_all
termination_by τ => sizeOf τ
decreasing_by all_goals (simp_wf; try omega)

private theorem hasBorrowsOf_false_imp_hasMutBorrowsInGen_false {tps : List TyParamDecl}
    (R : List LLBC.RegionVar) :
    ∀ (xs : GTyList), xs.hasBorrowsOf tps = false → xs.hasMutBorrowsInGen tps R = false
  | .nil, _ => rfl
  | .cons τ τs, h => by
    simp only [GTyList.hasBorrowsOf, Bool.or_eq_false_iff] at h
    simp [GTyList.hasMutBorrowsInGen, hasBorrowsOf_false_imp_hasMutBorrowsInGen_false_ty R τ h.1,
      hasBorrowsOf_false_imp_hasMutBorrowsInGen_false R τs h.2]
termination_by xs => sizeOf xs
end

theorem giveBackDataTyDag?_isSome_imp_giveBackGTyGen?_isSome {tps : List TyParamDecl}
    {fnRegs : List LLBC.RegionVar} {θ : TySubst} (hval : ValidTySubstMulti tps fnRegs θ)
    (himp : ∀ tp ∈ tps, tp.noBorrows = false → ∃ r_tp, tp.implicitRegion = some r_tp)
    (himp_none : ∀ tp ∈ tps, tp.noBorrows = true → tp.implicitRegion = none)
    (himp_uniq : ∀ tp ∈ tps, ∀ tp' ∈ tps, tp'.id ≠ tp.id →
      tp.implicitRegion.isSome → tp'.implicitRegion ≠ tp.implicitRegion)
    (htp_uniq : ∀ tp₁ ∈ tps, ∀ tp₂ ∈ tps, tp₁.id = tp₂.id → tp₁.implicitRegion = tp₂.implicitRegion)
    {r c : LLBC.RegionVar} (hr : ScopedReg tps θ r) (hc : c ∈ mapRegion tps θ r) :
    ∀ {τ : GTy},
      τ.nestedMutShapeOkGen tps = true →
      (∀ ρ ∈ τ.allExplicitRegions, ExplicitRegScoped tps θ ρ) →
      (LLBCSharp.giveBackDataTyDag? [c] (substGTySym θ τ)).isSome = true →
      (giveBackGTyGen? tps [r] τ).isSome = true
  | .bool, _, _, h | .int, _, _, h | .unit, _, _, h | .rawPtr _, _, _, h
  | .unsafeCell _, _, _, h | .ref _ _, _, _, h => by cases h
  | .pair τ₀ τ₁, hsh, hexp, h => by
    simp only [GTy.nestedMutShapeOkGen, Bool.and_eq_true] at hsh
    simp only [GTy.allExplicitRegions, List.mem_append] at hexp
    dsimp only [LLBCSharp.giveBackDataTyDag?, substGTySym_pair, LLBCSharp.giveBackDataTy?] at h
    dsimp only [giveBackGTyGen?]
    cases h0 : LLBCSharp.giveBackDataTy? [c] (substGTySym θ τ₀) <;>
      cases h1 : LLBCSharp.giveBackDataTy? [c] (substGTySym θ τ₁) <;>
      simp [h0, h1, LLBCSharp.combinePairBackTy] at h
    · have g1 := giveBackDataTyDag?_isSome_imp_giveBackGTyGen?_isSome hval himp himp_none himp_uniq htp_uniq
        hr hc hsh.2 (fun ρ hρ => hexp ρ (Or.inr hρ)) (by simp [LLBCSharp.giveBackDataTyDag?, h1])
      cases g₀ : giveBackGTyGen? tps [r] τ₀ <;> cases g₁ : giveBackGTyGen? tps [r] τ₁ <;>
        simp [g₁, combinePairGTy] at g1 ⊢
    · have g0 := giveBackDataTyDag?_isSome_imp_giveBackGTyGen?_isSome hval himp himp_none himp_uniq htp_uniq
        hr hc hsh.1 (fun ρ hρ => hexp ρ (Or.inl hρ)) (by simp [LLBCSharp.giveBackDataTyDag?, h0])
      cases g₀ : giveBackGTyGen? tps [r] τ₀ <;> cases g₁ : giveBackGTyGen? tps [r] τ₁ <;>
        simp [g₀, combinePairGTy] at g0 ⊢
    · have g0 := giveBackDataTyDag?_isSome_imp_giveBackGTyGen?_isSome hval himp himp_none himp_uniq htp_uniq
        hr hc hsh.1 (fun ρ hρ => hexp ρ (Or.inl hρ)) (by simp [LLBCSharp.giveBackDataTyDag?, h0])
      cases g₀ : giveBackGTyGen? tps [r] τ₀ <;> cases g₁ : giveBackGTyGen? tps [r] τ₁ <;>
        simp [g₀, combinePairGTy] at g0 ⊢
  | .sum τ₀ τ₁, hsh, hexp, h => by
    simp only [GTy.nestedMutShapeOkGen, Bool.and_eq_true] at hsh
    simp only [GTy.allExplicitRegions, List.mem_append] at hexp
    dsimp only [LLBCSharp.giveBackDataTyDag?, substGTySym_sum, LLBCSharp.giveBackDataTy?] at h
    dsimp only [giveBackGTyGen?]
    cases h0 : LLBCSharp.giveBackDataTy? [c] (substGTySym θ τ₀) <;>
      cases h1 : LLBCSharp.giveBackDataTy? [c] (substGTySym θ τ₁) <;>
      simp [h0, h1] at h
    · have g1 := giveBackDataTyDag?_isSome_imp_giveBackGTyGen?_isSome hval himp himp_none himp_uniq htp_uniq
        hr hc hsh.2 (fun ρ hρ => hexp ρ (Or.inr hρ)) (by simp [LLBCSharp.giveBackDataTyDag?, h1])
      cases g₀ : giveBackGTyGen? tps [r] τ₀ <;> cases g₁ : giveBackGTyGen? tps [r] τ₁ <;> simp_all
    · have g0 := giveBackDataTyDag?_isSome_imp_giveBackGTyGen?_isSome hval himp himp_none himp_uniq htp_uniq
        hr hc hsh.1 (fun ρ hρ => hexp ρ (Or.inl hρ)) (by simp [LLBCSharp.giveBackDataTyDag?, h0])
      cases g₀ : giveBackGTyGen? tps [r] τ₀ <;> cases g₁ : giveBackGTyGen? tps [r] τ₁ <;> simp_all
    · have g0 := giveBackDataTyDag?_isSome_imp_giveBackGTyGen?_isSome hval himp himp_none himp_uniq htp_uniq
        hr hc hsh.1 (fun ρ hρ => hexp ρ (Or.inl hρ)) (by simp [LLBCSharp.giveBackDataTyDag?, h0])
      cases g₀ : giveBackGTyGen? tps [r] τ₀ <;> cases g₁ : giveBackGTyGen? tps [r] τ₁ <;> simp_all
  | .refMut ρ τ₀, hsh, hexp, h => by
    have hρ : ExplicitRegScoped tps θ ρ := hexp ρ List.mem_cons_self
    have heq_mem : ([c].contains ρ) = ([r].contains ρ) := by
      rw [Bool.eq_iff_iff]; simp only [List.contains_iff_mem, List.mem_singleton]
      refine ⟨fun heq => ?_, fun heq => ?_⟩
      · subst heq; exact mapRegion_inj_of_scoped_multi hval himp_uniq htp_uniq (Or.inl hρ) hr
          (by rw [hρ.mapRegion_eq]; exact List.mem_cons_self) hc
      · subst heq; rw [hρ.mapRegion_eq, List.mem_singleton] at hc; exact hc.symm
    dsimp only [LLBCSharp.giveBackDataTyDag?, substGTySym_refMut, LLBCSharp.giveBackDataTy?] at h
    dsimp only [giveBackGTyGen?]
    rw [heq_mem] at h
    cases hmem : [r].contains ρ
    · rw [hmem] at h; simp only [Bool.false_eq_true, ↓reduceIte] at h
      simp only [Bool.false_eq_true, ↓reduceIte]
      exact giveBackDataTyDag?_isSome_imp_giveBackGTyGen?_isSome hval himp himp_none himp_uniq htp_uniq
        hr hc hsh (fun ρ' hρ' => hexp ρ' (List.mem_cons_of_mem _ hρ')) h
    · simp
  | .adt s, hsh, hexp, h => by
    cases hnm : s.hasMutBorrowsInGen tps [r]
    · exfalso
      have hnone := giveBackDataTyLLBC?_none_of_not_hasMut hval himp_none himp_uniq htp_uniq
        hr hc (.adt s) hnm hexp
      dsimp only [LLBCSharp.giveBackDataTyDag?] at h
      rw [giveBackDataTy?_isSome_iff_llbc, hnone] at h; cases h
    · rcases s with ⟨nm, args, szm1, m, fr, se, sy, cp, rs, bms⟩
      simp only [GTy.nestedMutShapeOkGen, GAdtSpec.typeArgs, Bool.not_eq_true'] at hsh
      have hargs_nm := hasBorrowsOf_false_imp_hasMutBorrowsInGen_false [r] args hsh
      simp only [GAdtSpec.hasMutBorrowsInGen, hargs_nm, Bool.or_false, List.any_eq_true,
        List.mem_range] at hnm
      obtain ⟨idx, hi, hmatch⟩ := hnm
      cases hrs_i : rs[idx]? with
      | none => rw [hrs_i] at hmatch; cases hmatch
      | some ρ =>
        cases hbms_i : bms[idx]? with
        | none => rw [hrs_i, hbms_i] at hmatch; cases hmatch
        | some obm =>
          cases obm with
          | none => rw [hrs_i, hbms_i] at hmatch; cases hmatch
          | some m0 =>
            rw [hrs_i, hbms_i] at hmatch
            dsimp only at hmatch
            rw [List.contains_iff_mem, List.mem_singleton] at hmatch
            have hρ_eq : ρ = r := hmatch
            subst hρ_eq
            have hzip_mem : (ρ, some m0) ∈ rs.zip bms := by
              have hlen : idx < min rs.length bms.length := by
                have h2 : idx < bms.length := by
                  cases Nat.lt_or_ge idx bms.length with
                  | inl hlt => exact hlt
                  | inr hge => rw [List.getElem?_eq_none hge] at hbms_i; cases hbms_i
                exact Nat.lt_min.mpr ⟨hi, h2⟩
              have hmem_get := List.getElem_mem (l := rs.zip bms) (n := idx) (by simpa [List.length_zip] using hlen)
              have h1 : rs[idx] = ρ := Option.some.inj ((List.getElem?_eq_getElem hi).symm.trans hrs_i)
              have h2 : bms[idx] = some m0 := Option.some.inj ((List.getElem?_eq_getElem (Nat.lt_of_lt_of_le hlen (Nat.min_le_right _ _))).symm.trans hbms_i)
              rw [List.getElem_zip, h1, h2] at hmem_get
              exact hmem_get
            have hreg := foldl_adtGTy_isSome_of_mem nm ρ (rs.zip bms) none m0 hzip_mem
            dsimp only [giveBackGTyGen?, combineAdtBackGTysGen]
            have hcomb : ∀ (a b : Option GTy), a.isSome = true → (combinePairGTy a b).isSome = true := by
              intro a b ha; cases a with | none => cases ha | some _ => cases b <;> rfl
            exact hcomb _ _ hreg
  | .tvar α, hsh, _, h => by
    dsimp only [GTy.nestedMutShapeOkGen] at hsh
    cases hf : tps.find? (·.id == α) with
    | none => simp [hf] at hsh
    | some tp =>
      obtain ⟨hmem, rfl⟩ := find_tvar_mem_eq hf
      cases hnb : tp.noBorrows
      · obtain ⟨r_tp, hreg⟩ := himp tp hmem hnb
        have hcon : c ∈ (substGTySym θ (.tvar tp.id)).allRegions :=
          Classical.byContradiction fun hnc => by
            have hnc' : c ∉ (θ tp.id).allRegions := by
              rw [← toSymbolicTy_allRegions_eq_llbc]; exact hnc
            have hn := giveBackDataTyLLBC?_none_of_not_mem c (θ tp.id) hnc'
            dsimp only [LLBCSharp.giveBackDataTyDag?] at h
            rw [giveBackDataTy?_isSome_iff_llbc] at h
            have hllbc : LLBCSharp.giveBackDataTyLLBC? [c] (substGTy θ (.tvar tp.id)) = none := hn
            rw [hllbc] at h; cases h
        rw [← mapRegion_of_tvar himp_uniq hmem hreg] at hcon
        have heq_r := mapRegion_inj_of_scoped_multi hval himp_uniq htp_uniq hr
          (Or.inr ⟨tp, hmem, hnb, hreg⟩) hc hcon
        subst heq_r
        simp [giveBackGTyGen?, GTy.hasMutBorrowsInGen, hf, hnb, hreg]
      · have hfb := (hval tp hmem).2.2.2.2.2.2.2.2.1 hnb
        rw [show substGTySym θ (.tvar tp.id) = LLBCSharp.toSymbolicTy (θ tp.id) from rfl,
          LLBCSharp.giveBackDataTyDag?_eq_none_of_hasBorrows_false _ hfb] at h
        cases h

private theorem llbcHasBorrows_false_imp_subHasDag_false (c : LLBC.RegionVar) :
    ∀ (τ : LLBCSharp.Ty) (v : LLBCSharp.Val), τ.hasBorrows = false →
      LLBCSharp.subHasConcreteMutAtDag c v τ = false ∧ LLBCSharp.subHasSymMutAtDag c v τ = false
  | τ, v, h => by
    have hgb := LLBCSharp.giveBackDataTyDag?_eq_none_of_hasBorrows_false [c] h
    cases v with
    | pair v₀ v₁ =>
      cases τ with
      | pair τ₀ τ₁ =>
        simp only [LLBCSharp.Ty.hasBorrows, Bool.or_eq_false_iff] at h
        have i0 := llbcHasBorrows_false_imp_subHasDag_false c τ₀ v₀ h.1
        have i1 := llbcHasBorrows_false_imp_subHasDag_false c τ₁ v₁ h.2
        simp [LLBCSharp.subHasConcreteMutAtDag, LLBCSharp.subHasSymMutAtDag, i0.1, i1.1, i0.2, i1.2]
      | _ => simp [LLBCSharp.subHasConcreteMutAtDag, LLBCSharp.subHasSymMutAtDag, hgb]
    | borrowMut _ w =>
      cases τ with
      | refMut _ _ => simp [LLBCSharp.Ty.hasBorrows] at h
      | _ => simp [LLBCSharp.subHasConcreteMutAtDag, LLBCSharp.subHasSymMutAtDag, hgb]
    | _ => simp [LLBCSharp.subHasConcreteMutAtDag, LLBCSharp.subHasSymMutAtDag, hgb]

private theorem llbcHasBorrows_false_imp_valHasNestedDag_false (c : LLBC.RegionVar) :
    ∀ (τ : LLBCSharp.Ty) (v : LLBCSharp.Val), τ.hasBorrows = false →
      LLBCSharp.valHasConcreteNestedMutAtDag c v τ = false ∧ LLBCSharp.valHasSymNestedMutAtDag c v τ = false ∧
      LLBCSharp.nestedArgMutOrderAuxDag c v τ = true
  | τ, v, h => by
    cases v with
    | pair v₀ v₁ =>
      cases τ with
      | pair τ₀ τ₁ =>
        simp only [LLBCSharp.Ty.hasBorrows, Bool.or_eq_false_iff] at h
        have i0 := llbcHasBorrows_false_imp_valHasNestedDag_false c τ₀ v₀ h.1
        have i1 := llbcHasBorrows_false_imp_valHasNestedDag_false c τ₁ v₁ h.2
        simp [LLBCSharp.valHasConcreteNestedMutAtDag, LLBCSharp.valHasSymNestedMutAtDag,
          LLBCSharp.nestedArgMutOrderAuxDag, i0.1, i1.1, i0.2.1, i1.2.1, i0.2.2, i1.2.2]
      | _ => simp [LLBCSharp.valHasConcreteNestedMutAtDag, LLBCSharp.valHasSymNestedMutAtDag,
          LLBCSharp.nestedArgMutOrderAuxDag]
    | borrowMut _ _ =>
      cases τ with
      | refMut _ _ => simp [LLBCSharp.Ty.hasBorrows] at h
      | _ => simp [LLBCSharp.valHasConcreteNestedMutAtDag, LLBCSharp.valHasSymNestedMutAtDag,
          LLBCSharp.nestedArgMutOrderAuxDag]
    | _ => simp [LLBCSharp.valHasConcreteNestedMutAtDag, LLBCSharp.valHasSymNestedMutAtDag,
        LLBCSharp.nestedArgMutOrderAuxDag]

mutual
private theorem eqUpToRegionsList_subst_hasBorrows_top {θ : TySubst} :
    ∀ (l₁ l₂ : GTyList), l₁.eqUpToRegions l₂ = true →
      (substGTyList θ l₁).hasBorrows = (substGTyList θ l₂).hasBorrows
  | .nil, .nil, _ => rfl
  | .cons a₁ l₁, .cons a₂ l₂, h => by
    simp only [GTyList.eqUpToRegions, Bool.and_eq_true] at h
    have ha : (substGTy θ a₁).hasBorrows = (substGTy θ a₂).hasBorrows := by
      rw [← LLBCSharp.toSymbolicTy_hasBorrows, ← LLBCSharp.toSymbolicTy_hasBorrows]
      exact eqUpToRegions_subst_hasBorrows_top a₁ a₂ h.1
    simp [substGTyList, LLBC.TyList.hasBorrows, ha, eqUpToRegionsList_subst_hasBorrows_top l₁ l₂ h.2]
  | .nil, .cons _ _, h | .cons _ _, .nil, h => by cases h
termination_by l₁ => sizeOf l₁

private theorem eqUpToRegions_subst_hasBorrows_top {θ : TySubst} :
    ∀ (τ₁ τ₂ : GTy), τ₁.eqUpToRegions τ₂ = true →
      (substGTySym θ τ₁).hasBorrows = (substGTySym θ τ₂).hasBorrows
  | .bool, .bool, _ | .int, .int, _ | .unit, .unit, _ | .rawPtr _, .rawPtr _, _ => rfl
  | .ref _ _, .ref _ _, _ | .refMut _ _, .refMut _ _, _ => rfl
  | .unsafeCell a₁, .unsafeCell a₂, h => by
    simp only [GTy.eqUpToRegions] at h
    simp [substGTySym_unsafeCell, LLBCSharp.Ty.hasBorrows, eqUpToRegions_subst_hasBorrows_top a₁ a₂ h]
  | .pair a₁ b₁, .pair a₂ b₂, h => by
    simp only [GTy.eqUpToRegions, Bool.and_eq_true] at h
    simp [substGTySym_pair, LLBCSharp.Ty.hasBorrows,
      eqUpToRegions_subst_hasBorrows_top a₁ a₂ h.1, eqUpToRegions_subst_hasBorrows_top b₁ b₂ h.2]
  | .sum a₁ b₁, .sum a₂ b₂, h => by
    simp only [GTy.eqUpToRegions, Bool.and_eq_true] at h
    simp [substGTySym_sum, LLBCSharp.Ty.hasBorrows,
      eqUpToRegions_subst_hasBorrows_top a₁ a₂ h.1, eqUpToRegions_subst_hasBorrows_top b₁ b₂ h.2]
  | .tvar α, .tvar β, h => by
    simp only [GTy.eqUpToRegions, beq_iff_eq] at h; subst h; rfl
  | .adt s₁, .adt s₂, h => by
    have hsz : sizeOf s₁.typeArgs < 1 + sizeOf s₁ := by
      cases s₁; simp only [GAdtSpec.typeArgs, GAdtSpec.mk.sizeOf_spec]; omega
    have hargs : (substGTyList θ s₁.typeArgs).hasBorrows = (substGTyList θ s₂.typeArgs).hasBorrows := by
      have hl : s₁.typeArgs.eqUpToRegions s₂.typeArgs = true := by
        cases s₁; cases s₂
        simp only [GTy.eqUpToRegions, GAdtSpec.eqUpToRegions, Bool.and_eq_true] at h
        exact h.1.1.1.1.1.1.1.1.2
      exact eqUpToRegionsList_subst_hasBorrows_top s₁.typeArgs s₂.typeArgs hl
    rcases s₁ with ⟨nm₁, args₁, sz₁, m₁, fr₁, se₁, sy₁, cp₁, rs₁, bms₁⟩
    rcases s₂ with ⟨nm₂, args₂, sz₂, m₂, fr₂, se₂, sy₂, cp₂, rs₂, bms₂⟩
    simp only [GTy.eqUpToRegions, GAdtSpec.eqUpToRegions, Bool.and_eq_true, beq_iff_eq] at h
    have hlen : rs₁.isEmpty = rs₂.isEmpty := by cases rs₁ <;> cases rs₂ <;> simp at h ⊢
    dsimp only [GAdtSpec.typeArgs] at hargs
    dsimp only [substGTySym, substGTy, LLBCSharp.toSymbolicTy, LLBCSharp.Ty.hasBorrows, substGAdtSpec]
    rw [LLBC.AdtSpec.hasBorrows_eq, LLBC.AdtSpec.hasBorrows_eq]
    simp only [LLBC.AdtSpec.regionArgs, LLBC.AdtSpec.typeArgs, hlen, hargs]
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
termination_by τ₁ => sizeOf τ₁
decreasing_by all_goals (simp_wf; try omega)
end

private theorem subHasConcreteMutAtDag_imp {tps : List TyParamDecl} {fnRegs : List LLBC.RegionVar}
    {θ : TySubst} (hval : ValidTySubstMulti tps fnRegs θ)
    (himp : ∀ tp ∈ tps, tp.noBorrows = false → ∃ r_tp, tp.implicitRegion = some r_tp)
    (himp_none : ∀ tp ∈ tps, tp.noBorrows = true → tp.implicitRegion = none)
    (himp_uniq : ∀ tp ∈ tps, ∀ tp' ∈ tps, tp'.id ≠ tp.id →
      tp.implicitRegion.isSome → tp'.implicitRegion ≠ tp.implicitRegion)
    (htp_uniq : ∀ tp₁ ∈ tps, ∀ tp₂ ∈ tps, tp₁.id = tp₂.id → tp₁.implicitRegion = tp₂.implicitRegion)
    {sigRegs : List LLBC.RegionVar} (hreg_disj : ∀ r ∈ sigRegs, ExplicitRegScoped tps θ r)
    {r c : LLBC.RegionVar} (hr : r ∈ sigRegs ++ implicitRegsGen tps) (hc : c ∈ mapRegion tps θ r)
    {Ω : GState} :
    ∀ {allowAny : Bool} {v : GVal} {τ : GTy},
      WellTypedArgGen tps Ω (sigRegs ++ implicitRegsGen tps) allowAny v τ →
      τ.nestedMutShapeOkGen tps = true →
      (∀ ρ ∈ τ.allExplicitRegions, ExplicitRegScoped tps θ ρ) →
      LLBCSharp.subHasConcreteMutAtDag c (substGValWith false (fun _ => 0) θ v) (substGTySym θ τ) = true →
      subHasConcreteMutGen tps r v τ = true := by
  intro allowAny v τ hw
  induction hw with
  | @symbolic _ v τ hnoBor _ _ _ =>
    intro _ _ hsub
    have hnb := substGTySym_hasBorrows_false_multi hval hnoBor
    have h0 := (llbcHasBorrows_false_imp_subHasDag_false c (substGTySym θ τ)
      (substGValWith false (fun _ => 0) θ v) hnb).1
    rw [h0] at hsub; cases hsub
  | pair _ _ ih₀ ih₁ =>
    intro hsh hexp hsub
    simp only [GTy.nestedMutShapeOkGen, Bool.and_eq_true] at hsh
    simp only [GTy.allExplicitRegions, List.mem_append] at hexp
    simp only [substGValWith, substGTySym_pair, LLBCSharp.subHasConcreteMutAtDag, Bool.or_eq_true] at hsub
    simp only [subHasConcreteMutGen, Bool.or_eq_true]
    rcases hsub with h | h
    · exact Or.inl (ih₀ hsh.1 (fun ρ hρ => hexp ρ (Or.inl hρ)) h)
    · exact Or.inr (ih₁ hsh.2 (fun ρ hρ => hexp ρ (Or.inr hρ)) h)
  | sumLeft _ _ _ | sumRight _ _ _ =>
    intro hsh hexp hsub
    dsimp only [substGValWith, LLBCSharp.subHasConcreteMutAtDag] at hsub
    dsimp only [subHasConcreteMutGen]
    exact giveBackDataTyDag?_isSome_imp_giveBackGTyGen?_isSome hval himp himp_none himp_uniq htp_uniq
      (scopedReg_of_mem_allRegs hreg_disj hr) hc hsh hexp hsub
  | shared _ _ _ _ _ _ | staticShared _ _ _ _ _ _ _ _ _ _ _ =>
    intro _ _ hsub
    dsimp only [substGValWith, LLBCSharp.subHasConcreteMutAtDag] at hsub; cases hsub
  | @mutPlain _ _ _ ρ _ _ hnoBor _ _ _ =>
    intro _ hexp hsub
    have hρ := hexp ρ List.mem_cons_self
    have hnb := substGTySym_hasBorrows_false_multi hval hnoBor
    dsimp only [substGValWith, substGTySym_refMut, LLBCSharp.subHasConcreteMutAtDag] at hsub
    by_cases hrc : ρ = c
    · subst hrc
      have heq := mapRegion_inj_of_scoped_multi hval himp_uniq htp_uniq
        (.inl hρ) (scopedReg_of_mem_allRegs hreg_disj hr)
        (by rw [hρ.mapRegion_eq]; exact List.mem_cons_self) hc
      subst heq; simp [subHasConcreteMutGen, giveBackGTyGen?]
    · rw [beq_false_of_ne hrc] at hsub
      rw [(llbcHasBorrows_false_imp_subHasDag_false c _ _ hnb).1] at hsub; cases hsub
  | @staticMut _ _ _ _ hnoBor _ _ _ _ _ _ _ _ _ =>
    intro _ hexp hsub
    have hρ := hexp LLBCSharp.staticRegion List.mem_cons_self
    have hnb := substGTySym_hasBorrows_false_multi hval hnoBor
    dsimp only [substGValWith, substGTySym_refMut, LLBCSharp.subHasConcreteMutAtDag] at hsub
    by_cases hrc : LLBCSharp.staticRegion = c
    · subst hrc
      have heq := mapRegion_inj_of_scoped_multi hval himp_uniq htp_uniq
        (.inl hρ) (scopedReg_of_mem_allRegs hreg_disj hr)
        (by rw [hρ.mapRegion_eq]; exact List.mem_cons_self) hc
      subst heq; simp [subHasConcreteMutGen, giveBackGTyGen?]
    · rw [beq_false_of_ne hrc] at hsub
      rw [(llbcHasBorrows_false_imp_subHasDag_false c _ _ hnb).1] at hsub; cases hsub
  | @mutNested _ _ _ ρ τ_in _ _ _ _ _ ih =>
    intro hsh hexp hsub
    have hρ := hexp ρ List.mem_cons_self
    dsimp only [substGValWith, substGTySym_refMut, LLBCSharp.subHasConcreteMutAtDag] at hsub
    by_cases hrc : ρ = c
    · subst hrc
      have heq := mapRegion_inj_of_scoped_multi hval himp_uniq htp_uniq
        (.inl hρ) (scopedReg_of_mem_allRegs hreg_disj hr)
        (by rw [hρ.mapRegion_eq]; exact List.mem_cons_self) hc
      subst heq; simp [subHasConcreteMutGen, giveBackGTyGen?]
    · rw [beq_false_of_ne hrc] at hsub
      have hne_r : ρ ≠ r := fun heq => by
        subst heq; rw [hρ.mapRegion_eq, List.mem_singleton] at hc; exact hrc hc.symm
      have hr' := ih hsh (fun ρ' hρ' => hexp ρ' (List.mem_cons_of_mem _ hρ')) hsub
      have hgb : ∀ {w : GVal} {τw : GTy}, subHasConcreteMutGen tps r w τw = true →
          (giveBackGTyGen? tps [r] τw).isSome = true := by
        intro w τw hw
        induction w generalizing τw with
        | pair w₀ w₁ ih₀ ih₁ =>
          cases τw with
          | pair τw₀ τw₁ =>
            simp only [subHasConcreteMutGen, Bool.or_eq_true] at hw
            cases hw with
            | inl h0 =>
              have g0 := ih₀ h0
              cases g₀v : giveBackGTyGen? tps [r] τw₀ <;> cases g₁v : giveBackGTyGen? tps [r] τw₁ <;>
                simp [giveBackGTyGen?, g₀v, g₁v, combinePairGTy] at g0 ⊢
            | inr h1 =>
              have g1 := ih₁ h1
              cases g₀v : giveBackGTyGen? tps [r] τw₀ <;> cases g₁v : giveBackGTyGen? tps [r] τw₁ <;>
                simp [giveBackGTyGen?, g₀v, g₁v, combinePairGTy] at g1 ⊢
          | _ => exact hw
        | symB _ _ => cases hw
        | _ => exact hw
      have hgb_in := hgb hr'
      dsimp only [subHasConcreteMutGen, giveBackGTyGen?]
      simp [hne_r, hgb_in]
  | @symProj _ σ τ_sv τ _ _ _ heq _ _ _ =>
    intro _ _ hsub
    cases hsv : (substGTySym θ τ_sv).hasBorrows
    · simp only [substGValWith, hsv, Bool.false_eq_true, ↓reduceIte] at hsub
      have hhb_τ : (substGTySym θ τ).hasBorrows = false := by
        rw [← eqUpToRegions_subst_hasBorrows_top τ_sv τ heq, hsv]
      have h0 := (llbcHasBorrows_false_imp_subHasDag_false c (substGTySym θ τ) (.sym σ (substGTySym θ τ_sv)) hhb_τ).1
      rw [h0] at hsub; cases hsub
    · simp only [substGValWith, hsv, ↓reduceIte] at hsub
      cases hsub

private theorem subHasSymMutAtDag_imp {tps : List TyParamDecl} {fnRegs : List LLBC.RegionVar}
    {θ : TySubst} (hval : ValidTySubstMulti tps fnRegs θ)
    (himp : ∀ tp ∈ tps, tp.noBorrows = false → ∃ r_tp, tp.implicitRegion = some r_tp)
    (himp_none : ∀ tp ∈ tps, tp.noBorrows = true → tp.implicitRegion = none)
    (himp_uniq : ∀ tp ∈ tps, ∀ tp' ∈ tps, tp'.id ≠ tp.id →
      tp.implicitRegion.isSome → tp'.implicitRegion ≠ tp.implicitRegion)
    (htp_uniq : ∀ tp₁ ∈ tps, ∀ tp₂ ∈ tps, tp₁.id = tp₂.id → tp₁.implicitRegion = tp₂.implicitRegion)
    {sigRegs : List LLBC.RegionVar} (hreg_disj : ∀ r ∈ sigRegs, ExplicitRegScoped tps θ r)
    {r c : LLBC.RegionVar} (hr : r ∈ sigRegs ++ implicitRegsGen tps) (hc : c ∈ mapRegion tps θ r)
    {Ω : GState} :
    ∀ {allowAny : Bool} {v : GVal} {τ : GTy},
      WellTypedArgGen tps Ω (sigRegs ++ implicitRegsGen tps) allowAny v τ →
      τ.flatMutGen tps = true →
      (∀ ρ ∈ τ.allExplicitRegions, ExplicitRegScoped tps θ ρ) →
      LLBCSharp.subHasSymMutAtDag c (substGValWith false (fun _ => 0) θ v) (substGTySym θ τ) = true →
      subHasSymMutGen tps r v τ = true := by
  intro allowAny v τ hw
  induction hw with
  | @symbolic _ v τ hnoBor _ _ _ =>
    intro _ _ hsub
    have hnb := substGTySym_hasBorrows_false_multi hval hnoBor
    have h0 := (llbcHasBorrows_false_imp_subHasDag_false c (substGTySym θ τ)
      (substGValWith false (fun _ => 0) θ v) hnb).2
    rw [h0] at hsub; cases hsub
  | pair _ _ ih₀ ih₁ =>
    intro hfl hexp hsub
    simp only [GTy.flatMutGen, Bool.and_eq_true] at hfl
    simp only [GTy.allExplicitRegions, List.mem_append] at hexp
    simp only [substGValWith, substGTySym_pair, LLBCSharp.subHasSymMutAtDag, Bool.or_eq_true] at hsub
    simp only [subHasSymMutGen, Bool.or_eq_true]
    rcases hsub with h | h
    · exact Or.inl (ih₀ hfl.1 (fun ρ hρ => hexp ρ (Or.inl hρ)) h)
    · exact Or.inr (ih₁ hfl.2 (fun ρ hρ => hexp ρ (Or.inr hρ)) h)
  | sumLeft _ _ _ | sumRight _ _ _ | shared _ _ _ _ _ _ | staticShared _ _ _ _ _ _ _ _ _ _ _ =>
    intro _ _ hsub
    dsimp only [substGValWith, LLBCSharp.subHasSymMutAtDag] at hsub; cases hsub
  | @mutPlain _ _ w _ τ₀ _ hnoBor _ _ _ | @staticMut _ w τ₀ _ hnoBor _ _ _ _ _ _ _ _ _ =>
    intro _ _ hsub
    have hnb := substGTySym_hasBorrows_false_multi hval hnoBor
    dsimp only [substGValWith, substGTySym_refMut, LLBCSharp.subHasSymMutAtDag] at hsub
    split at hsub
    · cases hsub
    · have h0 := (llbcHasBorrows_false_imp_subHasDag_false c (substGTySym θ τ₀)
        (substGValWith false (fun _ => 0) θ w) hnb).2
      rw [h0] at hsub; cases hsub
  | @mutNested _ _ w _ τ_in _ _ _ _ _ _ =>
    intro hfl _ hsub
    simp only [GTy.flatMutGen, Bool.not_eq_true'] at hfl
    have hnb := substGTySym_hasBorrows_false_multi hval hfl
    dsimp only [substGValWith, substGTySym_refMut, LLBCSharp.subHasSymMutAtDag] at hsub
    split at hsub
    · cases hsub
    · have h0 := (llbcHasBorrows_false_imp_subHasDag_false c (substGTySym θ τ_in)
        (substGValWith false (fun _ => 0) θ w) hnb).2
      rw [h0] at hsub; cases hsub
  | @symProj _ _ τ_sv τ _ hfl _ _ _ _ _ =>
    intro _ hexp hsub
    cases hhb : (substGTySym θ τ_sv).hasBorrows
    · simp only [substGValWith, hhb, Bool.false_eq_true, ↓reduceIte] at hsub
      cases hτ : substGTySym θ τ <;> simp [LLBCSharp.subHasSymMutAtDag] at hsub
    · simp only [substGValWith, hhb, ↓reduceIte] at hsub
      dsimp only [subHasSymMutGen]
      exact giveBackDataTyDag?_isSome_imp_giveBackGTyGen?_isSome hval himp himp_none himp_uniq htp_uniq
        (scopedReg_of_mem_allRegs hreg_disj hr) hc (flatMutGen_imp_nestedMutShapeOkGen hfl) hexp hsub

private theorem valHasConcreteNestedMutAtDag_imp {tps : List TyParamDecl} {fnRegs : List LLBC.RegionVar}
    {θ : TySubst} (hval : ValidTySubstMulti tps fnRegs θ)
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
      LLBCSharp.valHasConcreteNestedMutAtDag c (substGValWith false (fun _ => 0) θ v) (substGTySym θ τ) = true →
      valHasConcreteNestedMutGen tps r v τ = true := by
  intro allowAny v τ hw
  induction hw with
  | @symbolic _ v τ hnoBor _ _ _ =>
    intro _ _ h
    have hnb := substGTySym_hasBorrows_false_multi hval hnoBor
    have h0 := (llbcHasBorrows_false_imp_valHasNestedDag_false c (substGTySym θ τ)
      (substGValWith false (fun _ => 0) θ v) hnb).1
    rw [h0] at h; cases h
  | pair _ _ ih₀ ih₁ =>
    intro hexp hregs h
    simp only [GTy.allExplicitRegions, List.mem_append] at hexp
    simp only [substGValWith, substGTySym_pair, LLBCSharp.valHasConcreteNestedMutAtDag, Bool.or_eq_true] at h
    simp only [valHasConcreteNestedMutGen, Bool.or_eq_true]
    rcases h with h | h
    · exact Or.inl (ih₀ (fun ρ hρ => hexp ρ (Or.inl hρ)) (fun r' h' => hregs r' (by simp [GTy.containsRegion, h'])) h)
    · exact Or.inr (ih₁ (fun ρ hρ => hexp ρ (Or.inr hρ)) (fun r' h' => hregs r' (by simp [GTy.containsRegion, h'])) h)
  | sumLeft _ _ _ | sumRight _ _ _ | shared _ _ _ _ _ _ | staticShared _ _ _ _ _ _ _ _ _ _ _ =>
    intro _ _ h
    dsimp only [substGValWith, LLBCSharp.valHasConcreteNestedMutAtDag] at h; cases h
  | mutPlain _ hnoBor _ _ _ | staticMut hnoBor _ _ _ _ _ _ _ _ _ =>
    intro _ _ h
    have hnb := substGTySym_hasBorrows_false_multi hval hnoBor
    simp only [substGValWith, substGTySym_refMut, LLBCSharp.valHasConcreteNestedMutAtDag, hnb,
      Bool.false_and, Bool.and_false] at h
    cases h
  | @symProj _ _ τ_sv τ _ _ _ _ _ _ _ =>
    intro _ _ h
    cases hsv : (substGTySym θ τ_sv).hasBorrows <;>
      simp only [substGValWith, hsv, ↓reduceIte, Bool.false_eq_true] at h <;>
      cases hτ : substGTySym θ τ <;> simp [LLBCSharp.valHasConcreteNestedMutAtDag] at h
  | @mutNested _ ℓ v_in ρ' τ_in _ hbor hflat _ hinner _ =>
    intro hexp hregs h
    simp only [GTy.allExplicitRegions, List.mem_cons] at hexp
    dsimp only [substGValWith, substGTySym_refMut, LLBCSharp.valHasConcreteNestedMutAtDag] at h
    split at h
    · next hcond =>
      simp only [Bool.and_eq_true, bne_iff_ne, ne_eq] at hcond
      have hρ' := hexp ρ' (Or.inl rfl)
      have hne_r : ρ' ≠ r := fun heq => by
        subst heq; rw [hρ'.mapRegion_eq, List.mem_singleton] at hc; exact hcond.1.1.1 hc.symm
      have hsh_in := flatMutGen_imp_nestedMutShapeOkGen hflat
      have hcr : τ_in.containsRegion tps r = true := by
        have hcr_c := hcond.2
        rw [substGTySym_containsRegion_iff_multi hval himp himp_none himp_uniq hsh_in
          (fun ρ hρ => (hexp ρ (Or.inr hρ)).1) c] at hcr_c
        rcases hcr_c with ⟨r', hr', hcr'⟩
        have hsc' : ScopedReg tps θ r' :=
          (hregs r' (by simp [GTy.containsRegion, hr'])).elim
            (fun hst => hst ▸ scopedReg_staticRegion_multi hval hnoImpStatic)
            (scopedReg_of_mem_allRegs hreg_disj)
        have hreq := mapRegion_inj_of_scoped_multi hval himp_uniq htp_uniq
          hsc' (scopedReg_of_mem_allRegs hreg_disj hr) hcr' hc
        subst hreq; exact hr'
      have hcond_gen : (ρ' != r && τ_in.hasBorrowsOf tps && τ_in.flatMutGen tps && τ_in.containsRegion tps r) = true := by
        simp [hne_r, hbor, hflat, hcr]
      simp only [valHasConcreteNestedMutGen, hcond_gen, ↓reduceIte]
      exact subHasConcreteMutAtDag_imp hval himp himp_none himp_uniq htp_uniq hreg_disj hr hc hinner
        hsh_in (fun ρ hρ => hexp ρ (Or.inr hρ)) h
    · cases h

private theorem valHasSymNestedMutAtDag_imp {tps : List TyParamDecl} {fnRegs : List LLBC.RegionVar}
    {θ : TySubst} (hval : ValidTySubstMulti tps fnRegs θ)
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
      LLBCSharp.valHasSymNestedMutAtDag c (substGValWith false (fun _ => 0) θ v) (substGTySym θ τ) = true →
      valHasSymNestedMutGen tps r v τ = true := by
  intro allowAny v τ hw
  induction hw with
  | @symbolic _ v τ hnoBor _ _ _ =>
    intro _ _ h
    have hnb := substGTySym_hasBorrows_false_multi hval hnoBor
    have h0 := (llbcHasBorrows_false_imp_valHasNestedDag_false c (substGTySym θ τ)
      (substGValWith false (fun _ => 0) θ v) hnb).2.1
    rw [h0] at h; cases h
  | pair _ _ ih₀ ih₁ =>
    intro hexp hregs h
    simp only [GTy.allExplicitRegions, List.mem_append] at hexp
    simp only [substGValWith, substGTySym_pair, LLBCSharp.valHasSymNestedMutAtDag, Bool.or_eq_true] at h
    simp only [valHasSymNestedMutGen, Bool.or_eq_true]
    rcases h with h | h
    · exact Or.inl (ih₀ (fun ρ hρ => hexp ρ (Or.inl hρ)) (fun r' h' => hregs r' (by simp [GTy.containsRegion, h'])) h)
    · exact Or.inr (ih₁ (fun ρ hρ => hexp ρ (Or.inr hρ)) (fun r' h' => hregs r' (by simp [GTy.containsRegion, h'])) h)
  | sumLeft _ _ _ | sumRight _ _ _ | shared _ _ _ _ _ _ | staticShared _ _ _ _ _ _ _ _ _ _ _ =>
    intro _ _ h
    dsimp only [substGValWith, LLBCSharp.valHasSymNestedMutAtDag] at h; cases h
  | mutPlain _ hnoBor _ _ _ | staticMut hnoBor _ _ _ _ _ _ _ _ _ =>
    intro _ _ h
    have hnb := substGTySym_hasBorrows_false_multi hval hnoBor
    simp only [substGValWith, substGTySym_refMut, LLBCSharp.valHasSymNestedMutAtDag, hnb,
      Bool.false_and, Bool.and_false] at h
    cases h
  | @symProj _ _ τ_sv τ _ _ _ _ _ _ _ =>
    intro _ _ h
    cases hsv : (substGTySym θ τ_sv).hasBorrows <;>
      simp only [substGValWith, hsv, ↓reduceIte, Bool.false_eq_true] at h <;>
      cases hτ : substGTySym θ τ <;> simp [LLBCSharp.valHasSymNestedMutAtDag] at h
  | @mutNested _ ℓ v_in ρ' τ_in _ hbor hflat _ hinner _ =>
    intro hexp hregs h
    simp only [GTy.allExplicitRegions, List.mem_cons] at hexp
    dsimp only [substGValWith, substGTySym_refMut, LLBCSharp.valHasSymNestedMutAtDag] at h
    split at h
    · next hcond =>
      simp only [Bool.and_eq_true, bne_iff_ne, ne_eq] at hcond
      have hρ' := hexp ρ' (Or.inl rfl)
      have hne_r : ρ' ≠ r := fun heq => by
        subst heq; rw [hρ'.mapRegion_eq, List.mem_singleton] at hc; exact hcond.1.1.1 hc.symm
      have hsh_in := flatMutGen_imp_nestedMutShapeOkGen hflat
      have hcr : τ_in.containsRegion tps r = true := by
        have hcr_c := hcond.2
        rw [substGTySym_containsRegion_iff_multi hval himp himp_none himp_uniq hsh_in
          (fun ρ hρ => (hexp ρ (Or.inr hρ)).1) c] at hcr_c
        rcases hcr_c with ⟨r', hr', hcr'⟩
        have hsc' : ScopedReg tps θ r' :=
          (hregs r' (by simp [GTy.containsRegion, hr'])).elim
            (fun hst => hst ▸ scopedReg_staticRegion_multi hval hnoImpStatic)
            (scopedReg_of_mem_allRegs hreg_disj)
        have hreq := mapRegion_inj_of_scoped_multi hval himp_uniq htp_uniq
          hsc' (scopedReg_of_mem_allRegs hreg_disj hr) hcr' hc
        subst hreq; exact hr'
      have hcond_gen : (ρ' != r && τ_in.hasBorrowsOf tps && τ_in.flatMutGen tps && τ_in.containsRegion tps r) = true := by
        simp [hne_r, hbor, hflat, hcr]
      simp only [valHasSymNestedMutGen, hcond_gen, ↓reduceIte]
      exact subHasSymMutAtDag_imp hval himp himp_none himp_uniq htp_uniq hreg_disj hr hc hinner
        hflat (fun ρ hρ => hexp ρ (Or.inr hρ)) h
    · cases h

private theorem nestedArgMutOrderAuxDag_subst_multi {tps : List TyParamDecl} {fnRegs : List LLBC.RegionVar}
    {θ : TySubst} (hval : ValidTySubstMulti tps fnRegs θ)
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
      LLBCSharp.nestedArgMutOrderAuxDag c (substGValWith false (fun _ => 0) θ v) (substGTySym θ τ) = true := by
  intro allowAny v τ hw
  induction hw with
  | @symbolic _ v τ hnoBor _ _ _ =>
    intro _ _ _
    exact (llbcHasBorrows_false_imp_valHasNestedDag_false c (substGTySym θ τ)
      (substGValWith false (fun _ => 0) θ v) (substGTySym_hasBorrows_false_multi hval hnoBor)).2.2
  | pair h₀ h₁ ih₀ ih₁ =>
    intro hexp hregs hord
    simp only [GTy.allExplicitRegions, List.mem_append] at hexp
    simp only [nestedArgMutOrderAuxGen, Bool.and_eq_true, Bool.not_eq_true'] at hord
    simp only [substGValWith, substGTySym_pair, LLBCSharp.nestedArgMutOrderAuxDag,
      Bool.and_eq_true, Bool.not_eq_true']
    refine ⟨⟨ih₀ (fun ρ hρ => hexp ρ (Or.inl hρ)) (fun r' h' => hregs r' (by simp [GTy.containsRegion, h'])) hord.1.1,
      ih₁ (fun ρ hρ => hexp ρ (Or.inr hρ)) (fun r' h' => hregs r' (by simp [GTy.containsRegion, h'])) hord.1.2⟩,
      ?_⟩
    rw [Bool.eq_false_iff]
    intro hand
    rw [Bool.and_eq_true] at hand
    have gs0 := valHasSymNestedMutAtDag_imp hval himp himp_none himp_uniq htp_uniq hnoImpStatic hreg_disj hr hc h₀
      (fun ρ hρ => hexp ρ (Or.inl hρ)) (fun r' h' => hregs r' (by simp [GTy.containsRegion, h'])) hand.1
    have gc1 := valHasConcreteNestedMutAtDag_imp hval himp himp_none himp_uniq htp_uniq hnoImpStatic hreg_disj hr hc h₁
      (fun ρ hρ => hexp ρ (Or.inr hρ)) (fun r' h' => hregs r' (by simp [GTy.containsRegion, h'])) hand.2
    rw [gs0, gc1] at hord; cases hord.2
  | sumLeft _ _ _ | sumRight _ _ _ | shared _ _ _ _ _ _ | staticShared _ _ _ _ _ _ _ _ _ _ _ =>
    intro _ _ _; rfl
  | mutPlain _ hnoBor _ _ _ | staticMut hnoBor _ _ _ _ _ _ _ _ _ =>
    intro _ _ _
    have hnb := substGTySym_hasBorrows_false_multi hval hnoBor
    simp [substGValWith, substGTySym_refMut, LLBCSharp.nestedArgMutOrderAuxDag, hnb]
  | @symProj _ _ τ_sv τ _ _ _ _ _ _ _ =>
    intro _ _ _
    cases hsv : (substGTySym θ τ_sv).hasBorrows <;>
      cases hτ : substGTySym θ τ <;>
      simp [substGValWith, hsv, LLBCSharp.nestedArgMutOrderAuxDag]
  | @mutNested _ ℓ v_in ρ' τ_in _ hbor hflat _ hinner _ =>
    intro hexp hregs hord
    simp only [GTy.allExplicitRegions, List.mem_cons] at hexp
    dsimp only [substGValWith, substGTySym_refMut, LLBCSharp.nestedArgMutOrderAuxDag]
    split
    · next hcond =>
      simp only [Bool.and_eq_true, bne_iff_ne, ne_eq] at hcond
      have hρ' := hexp ρ' (Or.inl rfl)
      have hne_r : ρ' ≠ r := fun heq => by
        subst heq; rw [hρ'.mapRegion_eq, List.mem_singleton] at hc; exact hcond.1.1.1 hc.symm
      have hsh_in := flatMutGen_imp_nestedMutShapeOkGen hflat
      have hcr : τ_in.containsRegion tps r = true := by
        have hcr_c := hcond.2
        rw [substGTySym_containsRegion_iff_multi hval himp himp_none himp_uniq hsh_in
          (fun ρ hρ => (hexp ρ (Or.inr hρ)).1) c] at hcr_c
        rcases hcr_c with ⟨r', hr', hcr'⟩
        have hsc' : ScopedReg tps θ r' :=
          (hregs r' (by simp [GTy.containsRegion, hr'])).elim
            (fun hst => hst ▸ scopedReg_staticRegion_multi hval hnoImpStatic)
            (scopedReg_of_mem_allRegs hreg_disj)
        have hreq := mapRegion_inj_of_scoped_multi hval himp_uniq htp_uniq
          hsc' (scopedReg_of_mem_allRegs hreg_disj hr) hcr' hc
        subst hreq; exact hr'
      have hcond_gen : (ρ' != r && τ_in.hasBorrowsOf tps && τ_in.flatMutGen tps && τ_in.containsRegion tps r) = true := by
        simp [hne_r, hbor, hflat, hcr]
      simp only [nestedArgMutOrderAuxGen, hcond_gen, ↓reduceIte, Bool.not_eq_true'] at hord
      rw [Bool.not_eq_true', Bool.eq_false_iff]
      intro hand
      rw [Bool.and_eq_true] at hand
      have gc := subHasConcreteMutAtDag_imp hval himp himp_none himp_uniq htp_uniq hreg_disj hr hc hinner
        hsh_in (fun ρ hρ => hexp ρ (Or.inr hρ)) hand.1
      have gs := subHasSymMutAtDag_imp hval himp himp_none himp_uniq htp_uniq hreg_disj hr hc hinner
        hflat (fun ρ hρ => hexp ρ (Or.inr hρ)) hand.2
      rw [gc, gs] at hord; cases hord
    · rfl

private theorem nestedArgMutOrderListAuxDag_subst_multi {tps : List TyParamDecl} {fnRegs : List LLBC.RegionVar}
    {θ : TySubst} (hval : ValidTySubstMulti tps fnRegs θ)
    (himp : ∀ tp ∈ tps, tp.noBorrows = false → ∃ r_tp, tp.implicitRegion = some r_tp)
    (himp_none : ∀ tp ∈ tps, tp.noBorrows = true → tp.implicitRegion = none)
    (himp_uniq : ∀ tp ∈ tps, ∀ tp' ∈ tps, tp'.id ≠ tp.id →
      tp.implicitRegion.isSome → tp'.implicitRegion ≠ tp.implicitRegion)
    (htp_uniq : ∀ tp₁ ∈ tps, ∀ tp₂ ∈ tps, tp₁.id = tp₂.id → tp₁.implicitRegion = tp₂.implicitRegion)
    (hnoImpStatic : tps.all (fun tp => tp.implicitRegion != some LLBCSharp.staticRegion) = true)
    {sigRegs : List LLBC.RegionVar} (hreg_disj : ∀ r ∈ sigRegs, ExplicitRegScoped tps θ r)
    {r c : LLBC.RegionVar} (hr : r ∈ sigRegs ++ implicitRegsGen tps) (hc : c ∈ mapRegion tps θ r)
    {Ω : GState} :
    ∀ {vs : List GVal} {τs : List GTy},
      WellTypedArgsGen tps Ω (sigRegs ++ implicitRegsGen tps) vs τs →
      (∀ τ ∈ τs, ∀ ρ ∈ τ.allExplicitRegions, ExplicitRegScoped tps θ ρ) →
      (∀ τ ∈ τs, ∀ r', τ.containsRegion tps r' = true → r' = LLBCSharp.staticRegion ∨ r' ∈ sigRegs ++ implicitRegsGen tps) →
      nestedArgMutOrderListGen tps r vs τs = true →
      LLBCSharp.nestedArgMutOrderListAuxDag c
        (vs.map (substGValWith false (fun _ => 0) θ)) (τs.map (substGTySym θ)) = true
  | [], [], .nil, _, _, _ => rfl
  | v :: vs, τ :: τs, .cons hhead htail, hexp, hregs, hlist => by
    simp only [nestedArgMutOrderListGen, Bool.and_eq_true, Bool.not_eq_true'] at hlist
    simp only [List.map_cons, LLBCSharp.nestedArgMutOrderListAuxDag, Bool.and_eq_true, Bool.not_eq_true']
    refine ⟨⟨nestedArgMutOrderAuxDag_subst_multi hval himp himp_none himp_uniq htp_uniq hnoImpStatic hreg_disj hr hc
        hhead (hexp τ List.mem_cons_self) (hregs τ List.mem_cons_self) hlist.1.1, ?_⟩,
      nestedArgMutOrderListAuxDag_subst_multi hval himp himp_none himp_uniq htp_uniq hnoImpStatic hreg_disj hr hc
        htail (fun τ' hτ' => hexp τ' (List.mem_cons_of_mem _ hτ'))
        (fun τ' hτ' => hregs τ' (List.mem_cons_of_mem _ hτ')) hlist.2⟩
    rw [Bool.eq_false_iff]
    intro hand
    rw [Bool.and_eq_true, List.any_eq_true] at hand
    rcases hand with ⟨hsv, ⟨p₀, hp₀_zip, hc₀⟩⟩
    have gv := valHasSymNestedMutAtDag_imp hval himp himp_none himp_uniq htp_uniq hnoImpStatic hreg_disj hr hc hhead
      (hexp τ List.mem_cons_self) (hregs τ List.mem_cons_self) hsv
    rw [gv, Bool.true_and] at hlist
    have hex_any : ∀ {ws : List GVal} {σs : List GTy},
        WellTypedArgsGen tps Ω (sigRegs ++ implicitRegsGen tps) ws σs →
        (∀ τ' ∈ σs, ∀ ρ ∈ τ'.allExplicitRegions, ExplicitRegScoped tps θ ρ) →
        (∀ τ' ∈ σs, ∀ r', τ'.containsRegion tps r' = true → r' = LLBCSharp.staticRegion ∨ r' ∈ sigRegs ++ implicitRegsGen tps) →
        ∀ p ∈ (ws.map (substGValWith false (fun _ => 0) θ)).zip (σs.map (substGTySym θ)),
          LLBCSharp.valHasConcreteNestedMutAtDag c p.1 p.2 = true →
          (ws.zip σs).any (fun q => valHasConcreteNestedMutGen tps r q.1 q.2) = true := by
      intro ws σs hws hexp_w hregs_w p hp_zip hp_conc
      induction hws generalizing p with
      | nil => cases hp_zip
      | cons hh ht ih =>
        simp only [List.map_cons, List.zip_cons_cons, List.mem_cons] at hp_zip
        simp only [List.zip_cons_cons, List.any_cons, Bool.or_eq_true]
        rcases hp_zip with rfl | hp_tl
        · exact Or.inl (valHasConcreteNestedMutAtDag_imp hval himp himp_none himp_uniq htp_uniq hnoImpStatic hreg_disj hr hc
            hh (hexp_w _ List.mem_cons_self) (hregs_w _ List.mem_cons_self) hp_conc)
        · exact Or.inr (ih (fun τ' hτ' => hexp_w τ' (List.mem_cons_of_mem _ hτ'))
            (fun τ' hτ' => hregs_w τ' (List.mem_cons_of_mem _ hτ')) p hp_tl hp_conc)
    have hany := hex_any htail (fun τ' hτ' => hexp τ' (List.mem_cons_of_mem _ hτ'))
      (fun τ' hτ' => hregs τ' (List.mem_cons_of_mem _ hτ')) p₀ hp₀_zip hc₀
    rw [hany] at hlist; cases hlist.1.2

theorem nestedArgMutOrderOkDag_subst_multi {tps : List TyParamDecl} {fnRegs : List LLBC.RegionVar}
    {θ : TySubst} (hval : ValidTySubstMulti tps fnRegs θ)
    (himp : ∀ tp ∈ tps, tp.noBorrows = false → ∃ r_tp, tp.implicitRegion = some r_tp)
    (himp_none : ∀ tp ∈ tps, tp.noBorrows = true → tp.implicitRegion = none)
    (himp_uniq : ∀ tp ∈ tps, ∀ tp' ∈ tps, tp'.id ≠ tp.id →
      tp.implicitRegion.isSome → tp'.implicitRegion ≠ tp.implicitRegion)
    (htp_uniq : ∀ tp₁ ∈ tps, ∀ tp₂ ∈ tps, tp₁.id = tp₂.id → tp₁.implicitRegion = tp₂.implicitRegion)
    (hnoImpStatic : tps.all (fun tp => tp.implicitRegion != some LLBCSharp.staticRegion) = true)
    {sigRegs : List LLBC.RegionVar} (hreg_disj : ∀ r ∈ sigRegs, ExplicitRegScoped tps θ r)
    {Ω : GState} {vs : List GVal} {τs : List GTy}
    (htyped : WellTypedArgsGen tps Ω (sigRegs ++ implicitRegsGen tps) vs τs)
    (hexp : ∀ τ ∈ τs, ∀ ρ ∈ τ.allExplicitRegions, ExplicitRegScoped tps θ ρ)
    (hregs : ∀ τ ∈ τs, ∀ r', τ.containsRegion tps r' = true → r' = LLBCSharp.staticRegion ∨ r' ∈ sigRegs ++ implicitRegsGen tps)
    (hord : nestedArgMutOrderOkGen tps (sigRegs ++ implicitRegsGen tps) vs τs = true) :
    LLBCSharp.nestedArgMutOrderOkDag ((sigRegs ++ implicitRegsGen tps).flatMap (mapRegion tps θ))
      (vs.map (substGValWith false (fun _ => 0) θ)) (τs.map (substGTySym θ)) = true := by
  dsimp only [LLBCSharp.nestedArgMutOrderOkDag]
  rw [List.all_eq_true]
  intro c hc
  rw [List.mem_flatMap] at hc
  rcases hc with ⟨r, hr, hcr⟩
  dsimp only [nestedArgMutOrderOkGen] at hord
  rw [List.all_eq_true] at hord
  exact nestedArgMutOrderListAuxDag_subst_multi hval himp himp_none himp_uniq htp_uniq hnoImpStatic hreg_disj
    hr hcr htyped hexp hregs (hord r hr)

private theorem hasBorrows_false_imp_nestedPairCleanAtDag (c : LLBC.RegionVar) :
    ∀ {τ : LLBCSharp.Ty}, τ.hasBorrows = false → τ.nestedPairCleanAtDag c = true
  | .bool, _ | .int, _ | .unit, _ | .rawPtr _, _ | .adt _, _ => rfl
  | .ref _ _, h | .refMut _ _, h => by simp [LLBCSharp.Ty.hasBorrows] at h
  | .unsafeCell _, _ => rfl
  | .pair τ₀ τ₁, h => by
    simp only [LLBCSharp.Ty.hasBorrows, Bool.or_eq_false_iff] at h
    simp [LLBCSharp.Ty.nestedPairCleanAtDag, hasBorrows_false_imp_nestedPairCleanAtDag c h.1,
      hasBorrows_false_imp_nestedPairCleanAtDag c h.2]
  | .sum τ₀ τ₁, h => by
    have hgb := LLBCSharp.giveBackDataTyDag?_eq_none_of_hasBorrows_false [c] h
    dsimp only [LLBCSharp.Ty.nestedPairCleanAtDag]
    rw [hgb]; rfl

private theorem foldl_adt_none_of_all_none {nm : LLBC.AdtName} {R : List LLBC.RegionVar} :
    ∀ (xs : List (LLBC.RegionVar × Option LLBC.ModelTy)),
      (∀ p ∈ xs, p.2.isSome = false) →
      xs.foldl (fun acc (ρ, bm) =>
        match bm with
        | some m => if R.contains ρ then LLBCSharp.combinePairBackTy acc (some (LLBCSharp.modelTyToBackDataTy nm m)) else acc
        | none => acc) none = none
  | [], _ => rfl
  | (ρ, none) :: xs, h => foldl_adt_none_of_all_none xs (fun p hp => h p (List.mem_cons_of_mem _ hp))
  | (ρ, some _) :: _, h => by have := h (ρ, some _) List.mem_cons_self; cases this

mutual
private theorem llbcHasMutBorrowsIn_mono_aux {R₁ R₂ : List LLBC.RegionVar}
    (hsub : ∀ r ∈ R₁, r ∈ R₂) :
    ∀ (τ : LLBC.Ty), τ.hasMutBorrowsIn R₂ = false → τ.hasMutBorrowsIn R₁ = false
  | .bool, _ | .int, _ | .unit, _ | .rawPtr _, _ => rfl
  | .ref _ τ₀, h | .unsafeCell τ₀, h => llbcHasMutBorrowsIn_mono_aux hsub τ₀ h
  | .pair a b, h | .sum a b, h => by
    simp only [LLBC.Ty.hasMutBorrowsIn, Bool.or_eq_false_iff] at h ⊢
    exact ⟨llbcHasMutBorrowsIn_mono_aux hsub a h.1, llbcHasMutBorrowsIn_mono_aux hsub b h.2⟩
  | .refMut ρ _, h => by
    simp only [LLBC.Ty.hasMutBorrowsIn, Bool.or_eq_false_iff] at h ⊢
    exact ⟨Bool.eq_false_iff.mpr fun hm =>
        Bool.noConfusion ((List.contains_iff_mem.mpr (hsub ρ (List.contains_iff_mem.mp hm))).symm.trans h.1),
      llbcHasMutBorrowsIn_mono_aux hsub _ h.2⟩
  | .adt (.mk nm args szm m fl rs bms), h => by
    have hsz : sizeOf args < 1 + sizeOf (LLBC.AdtSpec.mk nm args szm m fl rs bms) := by
      simp [LLBC.AdtSpec.mk.sizeOf_spec]; omega
    dsimp only [LLBC.Ty.hasMutBorrowsIn] at h ⊢
    rw [LLBC.AdtSpec.hasMutBorrowsIn_eq, Bool.or_eq_false_iff] at h ⊢
    simp only [LLBC.AdtSpec.regionArgs, LLBC.AdtSpec.regionBackModels, LLBC.AdtSpec.typeArgs] at h ⊢
    refine ⟨?_, llbcTyListHasMutBorrowsIn_mono_aux hsub args h.2⟩
    rw [Bool.eq_false_iff]; intro hm; rw [List.any_eq_true] at hm
    obtain ⟨⟨ρ, bm⟩, hmem, hand⟩ := hm
    simp only [Bool.and_eq_true] at hand
    have htrue : (rs.zip bms).any (fun p => R₂.contains p.1 && p.2.isSome) = true :=
      List.any_eq_true.mpr ⟨(ρ, bm), hmem, by
        simp [hsub ρ (List.contains_iff_mem.mp hand.1), hand.2]⟩
    rw [htrue] at h; cases h.1
termination_by τ => sizeOf τ

private theorem llbcTyListHasMutBorrowsIn_mono_aux {R₁ R₂ : List LLBC.RegionVar}
    (hsub : ∀ r ∈ R₁, r ∈ R₂) :
    ∀ (l : LLBC.TyList), l.hasMutBorrowsIn R₂ = false → l.hasMutBorrowsIn R₁ = false
  | .nil, _ => rfl
  | .cons a l', h => by
    simp only [LLBC.TyList.hasMutBorrowsIn, Bool.or_eq_false_iff] at h ⊢
    exact ⟨llbcHasMutBorrowsIn_mono_aux hsub a h.1, llbcTyListHasMutBorrowsIn_mono_aux hsub l' h.2⟩
termination_by l => sizeOf l
end

mutual
private theorem llbcTyList_hasMutBorrows_false_imp_giveBack_none (R : List LLBC.RegionVar) :
    ∀ (l : LLBC.TyList), l.hasMutBorrowsIn l.allRegions = false → LLBCSharp.giveBackDataTyList? R l = none
  | .nil, _ => rfl
  | .cons a l', h => by
    simp only [LLBC.TyList.hasMutBorrowsIn, LLBC.TyList.allRegions, Bool.or_eq_false_iff] at h
    have ha := llbc_hasMutBorrows_false_imp_giveBack_none R a
      (llbcHasMutBorrowsIn_mono_aux (fun r hr => List.mem_append.mpr (Or.inl hr)) a h.1)
    have hl := llbcTyList_hasMutBorrows_false_imp_giveBack_none R l'
      (llbcTyListHasMutBorrowsIn_mono_aux (fun r hr => List.mem_append.mpr (Or.inr hr)) l' h.2)
    simp [LLBCSharp.giveBackDataTyList?, ha, hl, LLBCSharp.combinePairBackTy]
termination_by l => sizeOf l

private theorem llbc_hasMutBorrows_false_imp_giveBack_none (R : List LLBC.RegionVar) :
    ∀ (τ : LLBC.Ty), τ.hasMutBorrowsIn τ.allRegions = false → LLBCSharp.giveBackDataTyLLBC? R τ = none
  | .bool, _ | .int, _ | .unit, _ | .rawPtr _, _ | .ref _ _, _ | .unsafeCell _, _ => rfl
  | .refMut _ _, h => by simp [LLBC.Ty.hasMutBorrowsIn, LLBC.Ty.allRegions] at h
  | .pair a b, h => by
    simp only [LLBC.Ty.hasMutBorrowsIn, LLBC.Ty.allRegions, Bool.or_eq_false_iff] at h
    have ha := llbc_hasMutBorrows_false_imp_giveBack_none R a
      (llbcHasMutBorrowsIn_mono_aux (fun r hr => List.mem_append.mpr (Or.inl hr)) a h.1)
    have hb := llbc_hasMutBorrows_false_imp_giveBack_none R b
      (llbcHasMutBorrowsIn_mono_aux (fun r hr => List.mem_append.mpr (Or.inr hr)) b h.2)
    simp [LLBCSharp.giveBackDataTyLLBC?, ha, hb, LLBCSharp.combinePairBackTy]
  | .sum a b, h => by
    simp only [LLBC.Ty.hasMutBorrowsIn, LLBC.Ty.allRegions, Bool.or_eq_false_iff] at h
    have ha := llbc_hasMutBorrows_false_imp_giveBack_none R a
      (llbcHasMutBorrowsIn_mono_aux (fun r hr => List.mem_append.mpr (Or.inl hr)) a h.1)
    have hb := llbc_hasMutBorrows_false_imp_giveBack_none R b
      (llbcHasMutBorrowsIn_mono_aux (fun r hr => List.mem_append.mpr (Or.inr hr)) b h.2)
    simp [LLBCSharp.giveBackDataTyLLBC?, ha, hb]
  | .adt s, h => by
    have hsz : sizeOf s.typeArgs < 1 + sizeOf s := by
      cases s; simp only [LLBC.AdtSpec.typeArgs, LLBC.AdtSpec.mk.sizeOf_spec]; omega
    have hargs : LLBCSharp.giveBackDataTyList? R s.typeArgs = none := by
      have hsub : ∀ r ∈ s.typeArgs.allRegions, r ∈ (LLBC.Ty.adt s).allRegions := by
        cases s; intro r hr; simp only [LLBC.Ty.allRegions, LLBC.AdtSpec.allRegions_eq,
          LLBC.AdtSpec.typeArgs, List.mem_append]; exact Or.inr hr
      have hm : s.typeArgs.hasMutBorrowsIn s.typeArgs.allRegions = false := by
        refine llbcTyListHasMutBorrowsIn_mono_aux hsub s.typeArgs ?_
        cases s
        simp only [LLBC.Ty.hasMutBorrowsIn, LLBC.Ty.allRegions] at h
        rw [LLBC.AdtSpec.hasMutBorrowsIn_eq, LLBC.AdtSpec.allRegions_eq, Bool.or_eq_false_iff] at h
        exact h.2
      exact llbcTyList_hasMutBorrows_false_imp_giveBack_none R s.typeArgs hm
    rcases s with ⟨nm, args, szm, m, fl, rs, bms⟩
    dsimp only [LLBC.Ty.hasMutBorrowsIn, LLBC.Ty.allRegions] at h
    rw [LLBC.AdtSpec.hasMutBorrowsIn_eq, LLBC.AdtSpec.allRegions_eq, Bool.or_eq_false_iff] at h
    simp only [LLBC.AdtSpec.regionArgs, LLBC.AdtSpec.regionBackModels, LLBC.AdtSpec.typeArgs] at h
    have hnone : ∀ p ∈ rs.zip bms, p.2.isSome = false := by
      intro ⟨ρ, bm⟩ hp
      cases hbm : bm with
      | none => rfl
      | some m0 =>
        exfalso
        have hρ : ρ ∈ rs := (List.of_mem_zip hp).1
        have htrue : (rs.zip bms).any (fun q => (rs ++ args.allRegions).contains q.1 && q.2.isSome) = true :=
          List.any_eq_true.mpr ⟨(ρ, some m0), hbm ▸ hp, by simp [hρ]⟩
        rw [htrue] at h; cases h.1
    dsimp only [LLBCSharp.giveBackDataTyLLBC?, LLBCSharp.combineAdtBackTys]
    erw [foldl_adt_none_of_all_none _ hnone]
    simp only [LLBC.AdtSpec.typeArgs] at hargs
    rw [hargs]; rfl
termination_by τ => sizeOf τ
decreasing_by all_goals (simp_wf; try omega)
end

private theorem symTy_hasMutBorrows_false_imp_giveBackDag_none (R : List LLBC.RegionVar) :
    ∀ {τ : LLBCSharp.Ty}, τ.hasMutBorrows = false → LLBCSharp.giveBackDataTyDag? R τ = none
  | .bool, _ | .int, _ | .unit, _ | .rawPtr _, _ | .ref _ _, _ | .unsafeCell _, _ => rfl
  | .refMut _ _, h => by simp [LLBCSharp.Ty.hasMutBorrows] at h
  | .pair a b, h => by
    simp only [LLBCSharp.Ty.hasMutBorrows, Bool.or_eq_false_iff] at h
    simp [LLBCSharp.giveBackDataTyDag?, LLBCSharp.giveBackDataTy?,
      symTy_hasMutBorrows_false_imp_giveBackDag_none R h.1,
      symTy_hasMutBorrows_false_imp_giveBackDag_none R h.2, LLBCSharp.combinePairBackTy]
  | .sum a b, h => by
    simp only [LLBCSharp.Ty.hasMutBorrows, Bool.or_eq_false_iff] at h
    simp [LLBCSharp.giveBackDataTyDag?, LLBCSharp.giveBackDataTy?,
      symTy_hasMutBorrows_false_imp_giveBackDag_none R h.1,
      symTy_hasMutBorrows_false_imp_giveBackDag_none R h.2]
  | .adt s, h => by
    rcases s with ⟨nm, args, szm, m, fl, rs, bms⟩
    dsimp only [LLBCSharp.Ty.hasMutBorrows] at h
    rw [LLBC.AdtSpec.hasMutBorrowsIn_eq, LLBC.AdtSpec.allRegions_eq, Bool.or_eq_false_iff] at h
    simp only [LLBC.AdtSpec.regionArgs, LLBC.AdtSpec.regionBackModels, LLBC.AdtSpec.typeArgs] at h
    have hnone : ∀ p ∈ rs.zip bms, p.2.isSome = false := by
      intro ⟨ρ, bm⟩ hp
      cases hbm : bm with
      | none => rfl
      | some m0 =>
        exfalso
        have hρ : ρ ∈ rs := (List.of_mem_zip hp).1
        have htrue : (rs.zip bms).any (fun q => (rs ++ args.allRegions).contains q.1 && q.2.isSome) = true :=
          List.any_eq_true.mpr ⟨(ρ, some m0), hbm ▸ hp, by simp [hρ]⟩
        rw [htrue] at h; cases h.1
    have hargs := llbcTyList_hasMutBorrows_false_imp_giveBack_none R args
      (llbcTyListHasMutBorrowsIn_mono_aux (fun r hr => List.mem_append.mpr (Or.inr hr)) args h.2)
    dsimp only [LLBCSharp.giveBackDataTyDag?, LLBCSharp.giveBackDataTy?, LLBCSharp.combineAdtBackTys]
    erw [foldl_adt_none_of_all_none _ hnone]
    rw [hargs]; rfl

private theorem noNestedMutInSumDag_flatMut_imp_nestedPairCleanAtDag (c : LLBC.RegionVar) :
    ∀ {τ : LLBCSharp.Ty}, τ.noNestedMutInSumDag = true → τ.flatMut = true → τ.nestedPairCleanAtDag c = true
  | .bool, _, _ | .int, _, _ | .unit, _, _ | .rawPtr _, _, _
  | .ref _ _, _, _ | .unsafeCell _, _, _ | .adt _, _, _ => rfl
  | .pair a b, hns, hfl => by
    simp only [LLBCSharp.Ty.noNestedMutInSumDag, LLBCSharp.Ty.flatMut, Bool.and_eq_true] at hns hfl
    simp [LLBCSharp.Ty.nestedPairCleanAtDag,
      noNestedMutInSumDag_flatMut_imp_nestedPairCleanAtDag c hns.1 hfl.1,
      noNestedMutInSumDag_flatMut_imp_nestedPairCleanAtDag c hns.2 hfl.2]
  | .refMut _ τ_in, _, hfl => by
    simp only [LLBCSharp.Ty.flatMut, Bool.not_eq_true'] at hfl
    simpa [LLBCSharp.Ty.nestedPairCleanAtDag] using hasBorrows_false_imp_nestedPairCleanAtDag c hfl
  | .sum a b, hns, _ => by
    simp only [LLBCSharp.Ty.noNestedMutInSumDag, Bool.and_eq_true, Bool.not_eq_true'] at hns
    dsimp only [LLBCSharp.Ty.nestedPairCleanAtDag]
    have ha := symTy_hasMutBorrows_false_imp_giveBackDag_none [c] hns.1.2
    have hb := symTy_hasMutBorrows_false_imp_giveBackDag_none [c] hns.2
    simp [LLBCSharp.giveBackDataTyDag?, LLBCSharp.giveBackDataTy?, ha, hb]

private theorem noNestedMutInSumDag_imp_nestedPairCleanAtDag (c : LLBC.RegionVar) :
    ∀ {τ : LLBCSharp.Ty}, τ.noNestedMutInSumDag = true → τ.nestedPairCleanAtDag c = true
  | .bool, _ | .int, _ | .unit, _ | .rawPtr _, _
  | .ref _ _, _ | .unsafeCell _, _ | .adt _, _ => rfl
  | .pair a b, hns => by
    simp only [LLBCSharp.Ty.noNestedMutInSumDag, Bool.and_eq_true] at hns
    simp [LLBCSharp.Ty.nestedPairCleanAtDag,
      noNestedMutInSumDag_imp_nestedPairCleanAtDag c hns.1,
      noNestedMutInSumDag_imp_nestedPairCleanAtDag c hns.2]
  | .refMut _ τ_in, hns => by
    simp only [LLBCSharp.Ty.noNestedMutInSumDag, Bool.and_eq_true] at hns
    simpa [LLBCSharp.Ty.nestedPairCleanAtDag] using
      noNestedMutInSumDag_imp_nestedPairCleanAtDag c hns.2
  | .sum a b, hns => by
    simp only [LLBCSharp.Ty.noNestedMutInSumDag, Bool.and_eq_true, Bool.not_eq_true'] at hns
    dsimp only [LLBCSharp.Ty.nestedPairCleanAtDag]
    have ha := symTy_hasMutBorrows_false_imp_giveBackDag_none [c] hns.1.2
    have hb := symTy_hasMutBorrows_false_imp_giveBackDag_none [c] hns.2
    simp [LLBCSharp.giveBackDataTyDag?, LLBCSharp.giveBackDataTy?, ha, hb]

private theorem noNestedMutInSumDag_imp_nestedParamInnerCleanDag (c : LLBC.RegionVar) :
    ∀ {τ : LLBCSharp.Ty}, τ.noNestedMutInSumDag = true → τ.nestedParamInnerCleanDag c = true
  | .bool, _ | .int, _ | .unit, _ | .rawPtr _, _
  | .ref _ _, _ | .unsafeCell _, _ | .sum _ _, _ | .adt _, _ => rfl
  | .pair a b, hns => by
    simp only [LLBCSharp.Ty.noNestedMutInSumDag, Bool.and_eq_true] at hns
    simp [LLBCSharp.Ty.nestedParamInnerCleanDag,
      noNestedMutInSumDag_imp_nestedParamInnerCleanDag c hns.1,
      noNestedMutInSumDag_imp_nestedParamInnerCleanDag c hns.2]
  | .refMut ρ' τ_in, hns => by
    simp only [LLBCSharp.Ty.noNestedMutInSumDag, Bool.and_eq_true] at hns
    dsimp only [LLBCSharp.Ty.nestedParamInnerCleanDag]
    split
    · exact noNestedMutInSumDag_imp_nestedPairCleanAtDag c hns.2
    · rfl

private theorem exists_mem_allRegionsGen_of_hasBorrowsOf {tps : List TyParamDecl}
    (himp : ∀ tp ∈ tps, tp.noBorrows = false → ∃ r_tp, tp.implicitRegion = some r_tp) :
    ∀ {τ : GTy}, τ.nestedMutShapeOkGen tps = true → τ.hasBorrowsOf tps = true →
      ∃ r, r ∈ τ.allRegionsGen tps
  | .bool, _, h | .int, _, h | .unit, _, h | .rawPtr _, _, h => by cases h
  | .pair a b, hsh, hb | .sum a b, hsh, hb => by
    simp only [GTy.nestedMutShapeOkGen, Bool.and_eq_true] at hsh
    simp only [GTy.hasBorrowsOf, Bool.or_eq_true] at hb
    simp only [GTy.allRegionsGen, List.mem_append]
    rcases hb with hb | hb
    · obtain ⟨r, hr⟩ := exists_mem_allRegionsGen_of_hasBorrowsOf himp hsh.1 hb
      exact ⟨r, Or.inl hr⟩
    · obtain ⟨r, hr⟩ := exists_mem_allRegionsGen_of_hasBorrowsOf himp hsh.2 hb
      exact ⟨r, Or.inr hr⟩
  | .ref ρ _, _, _ | .refMut ρ _, _, _ => ⟨ρ, by simp [GTy.allRegionsGen]⟩
  | .unsafeCell τ₀, hsh, hb => by
    simp only [GTy.nestedMutShapeOkGen, Bool.not_eq_true'] at hsh
    simp only [GTy.hasBorrowsOf] at hb; rw [hsh] at hb; cases hb
  | .adt (.mk _ args _ _ _ _ _ _ rs _), hsh, hb => by
    simp only [GTy.nestedMutShapeOkGen, GAdtSpec.typeArgs, Bool.not_eq_true'] at hsh
    simp only [GTy.hasBorrowsOf, GAdtSpec.hasBorrowsOf, hsh, Bool.or_false] at hb
    cases hrs : rs with
    | nil => rw [hrs] at hb; cases hb
    | cons r _ => exact ⟨r, by simp [GTy.allRegionsGen, GAdtSpec.allRegionsGen]⟩
  | .tvar α, hsh, hb => by
    dsimp only [GTy.nestedMutShapeOkGen] at hsh
    dsimp only [GTy.hasBorrowsOf] at hb
    cases hf : tps.find? (·.id == α) with
    | none => simp [hf] at hsh
    | some tp =>
      rw [hf] at hb
      have hnb : tp.noBorrows = false := by cases h : tp.noBorrows <;> simp_all
      obtain ⟨hmem, rfl⟩ := find_tvar_mem_eq hf
      obtain ⟨r_tp, hreg⟩ := himp tp hmem hnb
      exact ⟨r_tp, by simp [GTy.allRegionsGen, hf, hnb, hreg]⟩

private theorem not_flatMutGen_imp_chain {tps : List TyParamDecl}
    (himp : ∀ tp ∈ tps, tp.noBorrows = false → ∃ r_tp, tp.implicitRegion = some r_tp)
    (himp_none : ∀ tp ∈ tps, tp.noBorrows = true → tp.implicitRegion = none)
    {allRegs : List LLBC.RegionVar} :
    ∀ {σ : GTy},
      σ.nestedMutShapeOkGen tps = true →
      σ.hasSelfNestedMutGen tps = false →
      σ.flatMutGen tps = false →
      (∀ r ∈ σ.allRegionsGen tps, r ∈ allRegs) →
      ∃ ρ₂ ∈ allRegs, ∃ r_σ ∈ allRegs,
        σ.containsRegion tps ρ₂ = true ∧ ρ₂ ∈ σ.collectOuterOf r_σ tps
  | .bool, _, _, hfl, _ | .int, _, _, hfl, _ | .unit, _, _, hfl, _ | .rawPtr _, _, _, hfl, _ => by cases hfl
  | .unsafeCell _, hsh, _, hfl, _ | .adt _, hsh, _, hfl, _ => by
    simp only [GTy.nestedMutShapeOkGen] at hsh
    simp only [GTy.flatMutGen] at hfl
    rw [hsh] at hfl; cases hfl
  | .tvar α, hsh, _, hfl, _ => by
    dsimp only [GTy.nestedMutShapeOkGen] at hsh
    dsimp only [GTy.flatMutGen] at hfl
    cases hf : tps.find? (·.id == α) <;> rw [hf] at hsh hfl <;> cases hsh <;> cases hfl
  | .ref _ τ₀, hsh, hself, hfl, hregs => by
    dsimp only [GTy.nestedMutShapeOkGen] at hsh
    dsimp only [GTy.flatMutGen] at hfl
    have hfl₀ := flatMutGen_imp_nestedMutShapeOkGen (tps := tps) (τ := τ₀)
    rw [hsh] at hfl; cases hfl
  | .pair a b, hsh, hself, hfl, hregs | .sum a b, hsh, hself, hfl, hregs => by
    simp only [GTy.nestedMutShapeOkGen, Bool.and_eq_true] at hsh
    simp only [GTy.hasSelfNestedMutGen, Bool.or_eq_false_iff] at hself
    simp only [GTy.flatMutGen, Bool.and_eq_false_iff] at hfl
    simp only [GTy.allRegionsGen, List.mem_append] at hregs
    rcases hfl with hfl | hfl
    · obtain ⟨ρ₂, hρ₂, r_σ, hr_σ, hcr, hcol⟩ := not_flatMutGen_imp_chain himp himp_none hsh.1 hself.1 hfl
        (fun r hr => hregs r (Or.inl hr))
      exact ⟨ρ₂, hρ₂, r_σ, hr_σ, by simp [GTy.containsRegion, hcr],
        by simp [GTy.collectOuterOf, hcol]⟩
    · obtain ⟨ρ₂, hρ₂, r_σ, hr_σ, hcr, hcol⟩ := not_flatMutGen_imp_chain himp himp_none hsh.2 hself.2 hfl
        (fun r hr => hregs r (Or.inr hr))
      exact ⟨ρ₂, hρ₂, r_σ, hr_σ, by simp [GTy.containsRegion, hcr],
        by simp [GTy.collectOuterOf, hcol]⟩
  | .refMut ρ₂ σ_in, hsh, hself, hfl, hregs => by
    simp only [GTy.nestedMutShapeOkGen] at hsh
    simp only [GTy.hasSelfNestedMutGen, Bool.or_eq_false_iff] at hself
    simp only [GTy.flatMutGen] at hfl
    have hbor : σ_in.hasBorrowsOf tps = true := by cases h : σ_in.hasBorrowsOf tps <;> simp_all
    obtain ⟨r_σ, hr_σ⟩ := exists_mem_allRegionsGen_of_hasBorrowsOf himp hsh hbor
    have hρ₂_mem : ρ₂ ∈ allRegs := hregs ρ₂ (by simp [GTy.allRegionsGen])
    have hr_σ_mem : r_σ ∈ allRegs := hregs r_σ (by simp [GTy.allRegionsGen, hr_σ])
    have hcr_σ : σ_in.containsRegion tps r_σ = true :=
      (containsRegion_gen_iff_mem_allRegionsGen himp_none r_σ σ_in).mpr hr_σ
    have hne : ρ₂ ≠ r_σ := fun heq => by
      subst heq; rw [hbor, Bool.true_and, hcr_σ] at hself; cases hself.1
    refine ⟨ρ₂, hρ₂_mem, r_σ, hr_σ_mem, by simp [GTy.containsRegion], ?_⟩
    simp [GTy.collectOuterOf, hne, hcr_σ]

private theorem flatMutGen_of_nested_ws2 {tps : List TyParamDecl}
    (himp : ∀ tp ∈ tps, tp.noBorrows = false → ∃ r_tp, tp.implicitRegion = some r_tp)
    (himp_none : ∀ tp ∈ tps, tp.noBorrows = true → tp.implicitRegion = none)
    {allRegs : List LLBC.RegionVar} {outerOf : LLBC.RegionVar → List LLBC.RegionVar}
    (hno_chain : ∀ r ∈ allRegs, ∀ ρ' ∈ outerOf r, outerOf ρ' = []) :
    ∀ {τ : GTy},
      τ.nestedMutShapeOkGen tps = true →
      τ.hasSelfNestedMutGen tps = false →
      (∀ r ∈ τ.allRegionsGen tps, r ∈ allRegs) →
      (∀ r, τ.collectOuterOf r tps ⊆ outerOf r) →
      ∀ {ρ' τ_in}, τ = .refMut ρ' τ_in → τ_in.hasBorrowsOf tps = true →
        τ_in.flatMutGen tps = true
  | .refMut ρ' τ_in, hsh, hself, hregs, hsub, _, _, rfl, hbor =>
    Classical.byContradiction fun hnfl => by
      have hfl : τ_in.flatMutGen tps = false := Bool.eq_false_iff.mpr hnfl
      simp only [GTy.nestedMutShapeOkGen] at hsh
      simp only [GTy.hasSelfNestedMutGen, Bool.or_eq_false_iff] at hself
      simp only [GTy.allRegionsGen, List.mem_cons] at hregs
      obtain ⟨ρ₂, hρ₂_mem, r_σ, hr_σ_mem, hcr_σ, hcol_σ⟩ :=
        not_flatMutGen_imp_chain himp himp_none hsh hself.2 hfl (fun r hr => hregs r (Or.inr hr))
      have hρ₂_ne : ρ' ≠ ρ₂ := fun heq => by
        subst heq; rw [hbor, Bool.true_and, hcr_σ] at hself; cases hself.1
      have hρ'_in : ρ' ∈ (GTy.refMut ρ' τ_in).collectOuterOf ρ₂ tps := by
        simp [GTy.collectOuterOf, hρ₂_ne, hcr_σ]
      have hρ₂_col : ρ₂ ∈ (GTy.refMut ρ' τ_in).collectOuterOf r_σ tps := by
        dsimp only [GTy.collectOuterOf]; split <;> simp [List.mem_eraseDups, hcol_σ]
      have hρ₂_out : ρ₂ ∈ outerOf r_σ := hsub r_σ hρ₂_col
      have hemp := hno_chain r_σ hr_σ_mem ρ₂ hρ₂_out
      have hρ'_out : ρ' ∈ outerOf ρ₂ := hsub ρ₂ hρ'_in
      rw [hemp] at hρ'_out; cases hρ'_out
  | .bool, _, _, _, _, _, _, h, _ | .int, _, _, _, _, _, _, h, _ | .unit, _, _, _, _, _, _, h, _
  | .rawPtr _, _, _, _, _, _, _, h, _ | .pair _ _, _, _, _, _, _, _, h, _ | .sum _ _, _, _, _, _, _, _, h, _
  | .ref _ _, _, _, _, _, _, _, h, _ | .unsafeCell _, _, _, _, _, _, _, h, _ | .adt _, _, _, _, _, _, _, h, _
  | .tvar _, _, _, _, _, _, _, h, _ => by cases h

private theorem nestedMutInnerDataTysAtDag_ne_nil_imp_gen {tps : List TyParamDecl} {fnRegs : List LLBC.RegionVar}
    {θ : TySubst} (hval : ValidTySubstMulti tps fnRegs θ)
    (himp : ∀ tp ∈ tps, tp.noBorrows = false → ∃ r_tp, tp.implicitRegion = some r_tp)
    (himp_none : ∀ tp ∈ tps, tp.noBorrows = true → tp.implicitRegion = none)
    (himp_uniq : ∀ tp ∈ tps, ∀ tp' ∈ tps, tp'.id ≠ tp.id →
      tp.implicitRegion.isSome → tp'.implicitRegion ≠ tp.implicitRegion)
    (htp_uniq : ∀ tp₁ ∈ tps, ∀ tp₂ ∈ tps, tp₁.id = tp₂.id → tp₁.implicitRegion = tp₂.implicitRegion)
    {allRegs : List LLBC.RegionVar} {outerOf : LLBC.RegionVar → List LLBC.RegionVar}
    (hno_chain : ∀ r ∈ allRegs, ∀ ρ' ∈ outerOf r, outerOf ρ' = [])
    {r c : LLBC.RegionVar} (hr : ScopedReg tps θ r) (hc : c ∈ mapRegion tps θ r) :
    ∀ {τ : GTy},
      τ.nestedMutShapeOkGen tps = true →
      τ.hasSelfNestedMutGen tps = false →
      (∀ r' ∈ τ.allRegionsGen tps, r' ∈ allRegs) →
      (∀ r', τ.collectOuterOf r' tps ⊆ outerOf r') →
      (∀ ρ ∈ τ.allExplicitRegions, ExplicitRegScoped tps θ ρ) →
      (substGTySym θ τ).nestedMutInnerDataTysAtDag c ≠ [] →
      τ.nestedMutInnerDataTysGen tps r ≠ []
  | .bool, _, _, _, _, _, h | .int, _, _, _, _, _, h | .unit, _, _, _, _, _, h | .rawPtr _, _, _, _, _, _, h
  | .ref _ _, _, _, _, _, _, h | .unsafeCell _, _, _, _, _, _, h | .sum _ _, _, _, _, _, _, h
  | .adt _, _, _, _, _, _, h => by
    simp [substGTySym, substGTy, LLBCSharp.toSymbolicTy, LLBCSharp.Ty.nestedMutInnerDataTysAtDag] at h
  | .tvar α, hsh, _, _, _, _, h => by
    dsimp only [GTy.nestedMutShapeOkGen] at hsh
    cases hf : tps.find? (·.id == α) with
    | none => simp [hf] at hsh
    | some tp =>
      obtain ⟨hmem, rfl⟩ := find_tvar_mem_eq hf
      have hfl := (hval tp hmem).2.1
      have hm : (substGTySym θ (.tvar tp.id)).nestedMutInnerDataTysAtDag c = [] := by
        have : ∀ {t : LLBCSharp.Ty}, t.flatMut = true → t.nestedMutInnerDataTysAtDag c = [] := by
          intro t ht
          induction t with
          | bool | int | unit | rawPtr _ | ref _ _ | unsafeCell _ | sum _ _ | adt _ => rfl
          | pair a b iha ihb =>
            simp only [LLBCSharp.Ty.flatMut, Bool.and_eq_true] at ht
            simp [LLBCSharp.Ty.nestedMutInnerDataTysAtDag, iha ht.1, ihb ht.2]
          | refMut _ s =>
            simp only [LLBCSharp.Ty.flatMut, Bool.not_eq_true'] at ht
            simp [LLBCSharp.Ty.nestedMutInnerDataTysAtDag, ht]
        exact this hfl
      exact absurd hm h
  | .pair a b, hsh, hself, hregs, hsub, hexp, h => by
    simp only [GTy.nestedMutShapeOkGen, Bool.and_eq_true] at hsh
    simp only [GTy.hasSelfNestedMutGen, Bool.or_eq_false_iff] at hself
    simp only [GTy.allRegionsGen, List.mem_append] at hregs
    simp only [GTy.allExplicitRegions, List.mem_append] at hexp
    simp only [substGTySym_pair, LLBCSharp.Ty.nestedMutInnerDataTysAtDag] at h
    simp only [GTy.nestedMutInnerDataTysGen]
    by_cases ha : (substGTySym θ a).nestedMutInnerDataTysAtDag c = []
    · rw [ha, List.nil_append] at h
      have hb := nestedMutInnerDataTysAtDag_ne_nil_imp_gen hval himp himp_none himp_uniq htp_uniq
        hno_chain hr hc hsh.2 hself.2 (fun r' hr' => hregs r' (Or.inr hr'))
        (fun r' x hx => hsub r' (by simp [GTy.collectOuterOf, hx])) (fun ρ hρ => hexp ρ (Or.inr hρ)) h
      intro heq; simp only [List.append_eq_nil_iff] at heq; exact hb heq.2
    · have ha' := nestedMutInnerDataTysAtDag_ne_nil_imp_gen hval himp himp_none himp_uniq htp_uniq
        hno_chain hr hc hsh.1 hself.1 (fun r' hr' => hregs r' (Or.inl hr'))
        (fun r' x hx => hsub r' (by simp [GTy.collectOuterOf, hx])) (fun ρ hρ => hexp ρ (Or.inl hρ)) ha
      intro heq; simp only [List.append_eq_nil_iff] at heq; exact ha' heq.1
  | .refMut ρ' τ_in, hsh, hself, hregs, hsub, hexp, h => by
    simp only [GTy.allExplicitRegions, List.mem_cons] at hexp
    dsimp only [substGTySym_refMut, LLBCSharp.Ty.nestedMutInnerDataTysAtDag] at h
    split at h
    · next hcond =>
      simp only [Bool.and_eq_true, bne_iff_ne, ne_eq] at hcond
      have hρ' := hexp ρ' (Or.inl rfl)
      have hne_r : ρ' ≠ r := fun heq => by
        subst heq; rw [hρ'.mapRegion_eq, List.mem_singleton] at hc; exact hcond.1.1.1 hc.symm
      have hbor : τ_in.hasBorrowsOf tps = true := by
        cases hf : τ_in.hasBorrowsOf tps
        · rw [substGTySym_hasBorrows_false_multi hval hf] at hcond; cases hcond.1.1.2
        · rfl
      have hfl := flatMutGen_of_nested_ws2 himp himp_none hno_chain hsh hself hregs hsub rfl hbor
      have hcr : τ_in.containsRegion tps r = true := by
        have hc_in := hcond.2
        rw [substGTySym_containsRegion_iff_multi hval himp himp_none himp_uniq
          (by simpa [GTy.nestedMutShapeOkGen] using hsh)
          (fun ρ hρ => (hexp ρ (Or.inr hρ)).1) c] at hc_in
        rcases hc_in with ⟨r', hr', hc'⟩
        have hsc' := containsRegion_imp_scopedReg_multi himp_none τ_in hr' (fun ρ hρ => hexp ρ (Or.inr hρ))
        rw [mapRegion_inj_of_scoped_multi hval himp_uniq htp_uniq hr hsc' hc hc']; exact hr'
      have hsome_c : (LLBCSharp.giveBackDataTyDag? [c] (substGTySym θ τ_in)).isSome = true := by
        cases hgb : LLBCSharp.giveBackDataTyDag? [c] (substGTySym θ τ_in)
        · rw [hgb] at h; simp at h
        · rfl
      have hsome_g := giveBackDataTyDag?_isSome_imp_giveBackGTyGen?_isSome hval himp himp_none himp_uniq htp_uniq
        hr hc (τ := τ_in) hsh (fun ρ hρ => hexp ρ (Or.inr hρ)) hsome_c
      dsimp only [GTy.nestedMutInnerDataTysGen]
      have hc_cond : (ρ' != r && τ_in.hasBorrowsOf tps && τ_in.flatMutGen tps && τ_in.containsRegion tps r) = true := by
        simp [hne_r, hbor, hfl, hcr]
      simp [hne_r, hbor, hfl, hcr]
      cases hgb_g : giveBackGTyGen? tps [r] τ_in with
      | none => rw [hgb_g] at hsome_g; cases hsome_g
      | some d => simp
    · exact absurd rfl h

private theorem symTy_giveBackDataTyDag?_none_of_not_contains (c : LLBC.RegionVar) :
    ∀ {τ : LLBCSharp.Ty}, τ.containsRegion c = false → LLBCSharp.giveBackDataTyDag? [c] τ = none
  | .bool, _ | .int, _ | .unit, _ | .rawPtr _, _ | .ref _ _, _ | .unsafeCell _, _ => rfl
  | .refMut ρ τ₀, hc => by
    simp only [LLBCSharp.Ty.containsRegion, Bool.or_eq_false_iff, beq_eq_false_iff_ne] at hc
    simp [LLBCSharp.giveBackDataTyDag?, LLBCSharp.giveBackDataTy?, hc.1.symm,
      symTy_giveBackDataTyDag?_none_of_not_contains c hc.2]
  | .pair a b, hc => by
    simp only [LLBCSharp.Ty.containsRegion, Bool.or_eq_false_iff] at hc
    simp [LLBCSharp.giveBackDataTyDag?, LLBCSharp.giveBackDataTy?,
      symTy_giveBackDataTyDag?_none_of_not_contains c hc.1,
      symTy_giveBackDataTyDag?_none_of_not_contains c hc.2, LLBCSharp.combinePairBackTy]
  | .sum a b, hc => by
    simp only [LLBCSharp.Ty.containsRegion, Bool.or_eq_false_iff] at hc
    simp [LLBCSharp.giveBackDataTyDag?, LLBCSharp.giveBackDataTy?,
      symTy_giveBackDataTyDag?_none_of_not_contains c hc.1,
      symTy_giveBackDataTyDag?_none_of_not_contains c hc.2]
  | .adt s, hc => by
    have hnc : c ∉ (LLBCSharp.Ty.adt s).allRegions := by
      rw [← containsRegion_llbc_iff_mem_allRegions]; simp [hc]
    exact giveBackDataTyLLBC?_none_of_not_mem c (.adt s) (by simpa [LLBCSharp.Ty.allRegions] using hnc)

private theorem mayEmitDirectMutProjDag_imp_hasBorrows_and_contains (c : LLBC.RegionVar) :
    ∀ {τ : LLBCSharp.Ty}, τ.mayEmitDirectMutProjDag c = true →
      τ.hasBorrows = true ∧ τ.containsRegion c = true
  | .bool, h | .int, h | .unit, h | .rawPtr _, h | .ref _ _, h | .refMut _ _, h
  | .unsafeCell _, h => by cases h
  | .pair a b, h => by
    simp only [LLBCSharp.Ty.mayEmitDirectMutProjDag, Bool.or_eq_true] at h
    rcases h with h | h
    · have ih := mayEmitDirectMutProjDag_imp_hasBorrows_and_contains c h
      exact ⟨by simp [LLBCSharp.Ty.hasBorrows, ih.1], by simp [LLBCSharp.Ty.containsRegion, ih.2]⟩
    · have ih := mayEmitDirectMutProjDag_imp_hasBorrows_and_contains c h
      exact ⟨by simp [LLBCSharp.Ty.hasBorrows, ih.1], by simp [LLBCSharp.Ty.containsRegion, ih.2]⟩
  | .sum a b, h => by
    dsimp only [LLBCSharp.Ty.mayEmitDirectMutProjDag] at h
    have hb : (LLBCSharp.Ty.sum a b).hasBorrows = true := by
      cases hb' : (LLBCSharp.Ty.sum a b).hasBorrows
      · rw [LLBCSharp.giveBackDataTyDag?_eq_none_of_hasBorrows_false [c] hb'] at h; cases h
      · rfl
    have hc : (LLBCSharp.Ty.sum a b).containsRegion c = true := by
      cases hc' : (LLBCSharp.Ty.sum a b).containsRegion c
      · rw [symTy_giveBackDataTyDag?_none_of_not_contains c hc'] at h; cases h
      · rfl
    exact ⟨hb, hc⟩
  | .adt s, h => by
    simp only [LLBCSharp.Ty.mayEmitDirectMutProjDag, Bool.and_eq_true] at h
    have hc : (LLBCSharp.Ty.adt s).containsRegion c = true := by
      cases hc' : (LLBCSharp.Ty.adt s).containsRegion c
      · rw [symTy_giveBackDataTyDag?_none_of_not_contains c hc'] at h; cases h.2
      · rfl
    exact ⟨h.1, hc⟩

private theorem mayEmitDirectMutProjDag_imp_gen {tps : List TyParamDecl} {fnRegs : List LLBC.RegionVar}
    {θ : TySubst} (hval : ValidTySubstMulti tps fnRegs θ)
    (himp : ∀ tp ∈ tps, tp.noBorrows = false → ∃ r_tp, tp.implicitRegion = some r_tp)
    (himp_none : ∀ tp ∈ tps, tp.noBorrows = true → tp.implicitRegion = none)
    (himp_uniq : ∀ tp ∈ tps, ∀ tp' ∈ tps, tp'.id ≠ tp.id →
      tp.implicitRegion.isSome → tp'.implicitRegion ≠ tp.implicitRegion)
    (htp_uniq : ∀ tp₁ ∈ tps, ∀ tp₂ ∈ tps, tp₁.id = tp₂.id → tp₁.implicitRegion = tp₂.implicitRegion)
    {r c : LLBC.RegionVar} (hr : ScopedReg tps θ r) (hc : c ∈ mapRegion tps θ r) :
    ∀ {τ : GTy},
      τ.nestedMutShapeOkGen tps = true →
      (∀ ρ ∈ τ.allExplicitRegions, ExplicitRegScoped tps θ ρ) →
      (substGTySym θ τ).mayEmitDirectMutProjDag c = true →
      τ.mayEmitDirectMutProjGen tps r = true
  | .bool, _, _, h | .int, _, _, h | .unit, _, _, h | .rawPtr _, _, _, h
  | .ref _ _, _, _, h | .refMut _ _, _, _, h | .unsafeCell _, _, _, h => by
    simp [substGTySym, substGTy, LLBCSharp.toSymbolicTy, LLBCSharp.Ty.mayEmitDirectMutProjDag] at h
  | .pair a b, hsh, hexp, h => by
    simp only [GTy.nestedMutShapeOkGen, Bool.and_eq_true] at hsh
    simp only [GTy.allExplicitRegions, List.mem_append] at hexp
    simp only [substGTySym_pair, LLBCSharp.Ty.mayEmitDirectMutProjDag, Bool.or_eq_true] at h
    simp only [GTy.mayEmitDirectMutProjGen, Bool.or_eq_true]
    rcases h with ha | hb
    · exact Or.inl (mayEmitDirectMutProjDag_imp_gen hval himp himp_none himp_uniq htp_uniq hr hc hsh.1
        (fun ρ hρ => hexp ρ (Or.inl hρ)) ha)
    · exact Or.inr (mayEmitDirectMutProjDag_imp_gen hval himp himp_none himp_uniq htp_uniq hr hc hsh.2
        (fun ρ hρ => hexp ρ (Or.inr hρ)) hb)
  | .sum a b, hsh, hexp, h =>
    giveBackDataTyDag?_isSome_imp_giveBackGTyGen?_isSome hval himp himp_none himp_uniq htp_uniq
      hr hc hsh hexp (τ := .sum a b) (by simpa [substGTySym_sum, LLBCSharp.Ty.mayEmitDirectMutProjDag] using h)
  | .adt s, hsh, hexp, h => by
    simp only [substGTySym, substGTy, LLBCSharp.toSymbolicTy, LLBCSharp.Ty.mayEmitDirectMutProjDag,
      Bool.and_eq_true] at h
    have hb : (GTy.adt s).hasBorrowsOf tps = true := by
      cases hbor : (GTy.adt s).hasBorrowsOf tps
      · have hzero := substGTySym_hasBorrows_false_multi hval hbor
        simp only [substGTySym, substGTy, LLBCSharp.toSymbolicTy, LLBCSharp.Ty.hasBorrows] at hzero
        rw [hzero] at h; cases h.1
      · rfl
    have hsome := giveBackDataTyDag?_isSome_imp_giveBackGTyGen?_isSome hval himp himp_none himp_uniq htp_uniq
      hr hc (τ := .adt s) hsh hexp (by simpa [substGTySym, substGTy, LLBCSharp.toSymbolicTy] using h.2)
    simp [GTy.mayEmitDirectMutProjGen, hb, hsome]
  | .tvar α, hsh, _, h => by
    dsimp only [GTy.nestedMutShapeOkGen] at hsh
    cases hf : tps.find? (·.id == α) with
    | none => simp [hf] at hsh
    | some tp =>
      obtain ⟨hmem, rfl⟩ := find_tvar_mem_eq hf
      have ⟨hb_c, hc_in⟩ := mayEmitDirectMutProjDag_imp_hasBorrows_and_contains c h
      have hnb : tp.noBorrows = false := by
        cases hnb' : tp.noBorrows
        · rfl
        · have hfb := (hval tp hmem).2.2.2.2.2.2.2.2.1 hnb'
          rw [show substGTySym θ (.tvar tp.id) = LLBCSharp.toSymbolicTy (θ tp.id) from rfl, hfb] at hb_c
          cases hb_c
      obtain ⟨r_tp, hreg⟩ := himp tp hmem hnb
      have hcon : c ∈ mapRegion tps θ r_tp := by
        rw [mapRegion_of_tvar himp_uniq hmem hreg]
        exact (containsRegion_llbc_iff_mem_allRegions (LLBCSharp.toSymbolicTy (θ tp.id)) c).mp hc_in
      have heq_r := mapRegion_inj_of_scoped_multi hval himp_uniq htp_uniq hr
        (Or.inr ⟨tp, hmem, hnb, hreg⟩) hc hcon
      subst heq_r
      simp [GTy.mayEmitDirectMutProjGen, GTy.hasBorrowsOf, GTy.containsRegion, hf, hnb, hreg]

private theorem nestedMutInnerDataTysForOuterDag_eq_at_of_single_outer (ρ₀ c : LLBC.RegionVar) :
    ∀ {τ : LLBCSharp.Ty}, (∀ ρ' ∈ τ.collectNestedOuterRegionsDag c, ρ' = ρ₀) →
      τ.nestedMutInnerDataTysForOuterDag ρ₀ c = τ.nestedMutInnerDataTysAtDag c
  | .bool, _ | .int, _ | .unit, _ | .rawPtr _, _ | .ref _ _, _ | .unsafeCell _, _
  | .sum _ _, _ | .adt _, _ => rfl
  | .pair a b, h => by
    simp only [LLBCSharp.Ty.collectNestedOuterRegionsDag, List.mem_eraseDups, List.mem_append] at h
    simp [LLBCSharp.Ty.nestedMutInnerDataTysForOuterDag, LLBCSharp.Ty.nestedMutInnerDataTysAtDag,
      nestedMutInnerDataTysForOuterDag_eq_at_of_single_outer ρ₀ c (fun ρ' hρ' => h ρ' (Or.inl hρ')),
      nestedMutInnerDataTysForOuterDag_eq_at_of_single_outer ρ₀ c (fun ρ' hρ' => h ρ' (Or.inr hρ'))]
  | .refMut ρ' τ_in, h => by
    dsimp only [LLBCSharp.Ty.nestedMutInnerDataTysForOuterDag, LLBCSharp.Ty.nestedMutInnerDataTysAtDag]
    by_cases hcond : (ρ' != c && τ_in.hasBorrows && τ_in.nestedMutShapeOk && τ_in.containsRegion c) = true
    · have hmem : ρ' ∈ (LLBCSharp.Ty.refMut ρ' τ_in).collectNestedOuterRegionsDag c := by
        dsimp only [LLBCSharp.Ty.collectNestedOuterRegionsDag]
        simp only [hcond, ↓reduceIte, List.mem_eraseDups]
        exact List.mem_cons_self
      have heq : ρ' = ρ₀ := h ρ' hmem
      subst heq
      simp only [Bool.and_eq_true, bne_iff_ne, ne_eq] at hcond
      simp [hcond]
    · have hfalse : (ρ' != c && τ_in.hasBorrows && τ_in.nestedMutShapeOk && τ_in.containsRegion c) = false :=
        Bool.eq_false_iff.mpr hcond
      simp only [Bool.and_eq_false_iff] at hfalse
      rcases hfalse with ((h0 | h0) | h0) | h0 <;> simp [h0]

private theorem nestedRetChildPairsDag_eq_of_single_outer (ρ₀ c : LLBC.RegionVar) :
    ∀ {τ : LLBCSharp.Ty}, τ.nestedChildGiveBackSomeDag c = true →
      (∀ ρ' ∈ τ.collectNestedOuterRegionsDag c, ρ' = ρ₀) →
      τ.nestedRetChildPairsDag c =
        (τ.nestedMutInnerDataTysForOuterDag ρ₀ c).map (fun dty => (ρ₀, dty))
  | .bool, _, _ | .int, _, _ | .unit, _, _ | .rawPtr _, _, _ | .ref _ _, _, _
  | .unsafeCell _, _, _ | .sum _ _, _, _ | .adt _, _, _ => rfl
  | .pair a b, hgb, h => by
    simp only [LLBCSharp.Ty.nestedChildGiveBackSomeDag, Bool.and_eq_true] at hgb
    simp only [LLBCSharp.Ty.collectNestedOuterRegionsDag, List.mem_eraseDups, List.mem_append] at h
    simp [LLBCSharp.Ty.nestedRetChildPairsDag, LLBCSharp.Ty.nestedMutInnerDataTysForOuterDag, List.map_append,
      nestedRetChildPairsDag_eq_of_single_outer ρ₀ c hgb.1 (fun ρ' hρ' => h ρ' (Or.inl hρ')),
      nestedRetChildPairsDag_eq_of_single_outer ρ₀ c hgb.2 (fun ρ' hρ' => h ρ' (Or.inr hρ'))]
  | .refMut ρ' τ_in, _, h => by
    dsimp only [LLBCSharp.Ty.nestedRetChildPairsDag, LLBCSharp.Ty.nestedMutInnerDataTysForOuterDag]
    by_cases hcond : (ρ' != c && τ_in.hasBorrows && τ_in.nestedMutShapeOk && τ_in.containsRegion c) = true
    · have hmem : ρ' ∈ (LLBCSharp.Ty.refMut ρ' τ_in).collectNestedOuterRegionsDag c := by
        dsimp only [LLBCSharp.Ty.collectNestedOuterRegionsDag]
        simp only [hcond, ↓reduceIte, List.mem_eraseDups]
        exact List.mem_cons_self
      have heq : ρ' = ρ₀ := h ρ' hmem
      subst heq
      simp only [hcond, ↓reduceIte]
      simp only [Bool.and_eq_true, bne_iff_ne, ne_eq] at hcond
      cases LLBCSharp.giveBackDataTyDag? [c] τ_in with
      | none => simp [hcond]
      | some dty => simp [hcond]
    · have hfalse : (ρ' != c && τ_in.hasBorrows && τ_in.nestedMutShapeOk && τ_in.containsRegion c) = false :=
        Bool.eq_false_iff.mpr hcond
      simp only [Bool.and_eq_false_iff] at hfalse
      rcases hfalse with ((h0 | h0) | h0) | h0 <;> simp [h0]

mutual
private theorem giveBackGTyListGen?_none_of_hasBorrowsOf_false {tps : List TyParamDecl}
    (R : List LLBC.RegionVar) :
    ∀ (l : GTyList), l.hasBorrowsOf tps = false → giveBackGTyListGen? tps R l = none
  | .nil, _ => rfl
  | .cons a l', h => by
    simp only [GTyList.hasBorrowsOf, Bool.or_eq_false_iff] at h
    simp [giveBackGTyListGen?, giveBackGTyGen?_none_of_hasBorrowsOf_false R a h.1,
      giveBackGTyListGen?_none_of_hasBorrowsOf_false R l' h.2, combinePairGTy]
termination_by l => sizeOf l

private theorem giveBackGTyGen?_none_of_hasBorrowsOf_false {tps : List TyParamDecl}
    (R : List LLBC.RegionVar) :
    ∀ (τ : GTy), τ.hasBorrowsOf tps = false → giveBackGTyGen? tps R τ = none
  | .bool, _ | .int, _ | .unit, _ | .rawPtr _, _ | .unsafeCell _, _ | .ref _ _, _ => rfl
  | .refMut _ _, h => by simp [GTy.hasBorrowsOf] at h
  | .pair a b, h => by
    simp only [GTy.hasBorrowsOf, Bool.or_eq_false_iff] at h
    simp [giveBackGTyGen?, giveBackGTyGen?_none_of_hasBorrowsOf_false R a h.1,
      giveBackGTyGen?_none_of_hasBorrowsOf_false R b h.2, combinePairGTy]
  | .sum a b, h => by
    simp only [GTy.hasBorrowsOf, Bool.or_eq_false_iff] at h
    simp [giveBackGTyGen?, giveBackGTyGen?_none_of_hasBorrowsOf_false R a h.1,
      giveBackGTyGen?_none_of_hasBorrowsOf_false R b h.2]
  | .adt (.mk _ args _ _ _ _ _ _ rs _), h => by
    simp only [GTy.hasBorrowsOf, GAdtSpec.hasBorrowsOf, Bool.or_eq_false_iff] at h
    have hrs : rs = [] := by cases rs <;> simp_all
    simp [giveBackGTyGen?, combineAdtBackGTysGen, hrs,
      giveBackGTyListGen?_none_of_hasBorrowsOf_false R args h.2, combinePairGTy]
  | .tvar α, h => by
    cases hf : tps.find? (·.id == α) with
    | none => simp [GTy.hasBorrowsOf, hf] at h
    | some tp =>
      simp only [GTy.hasBorrowsOf, hf] at h
      have hnb : tp.noBorrows = true := by cases ht : tp.noBorrows <;> simp_all
      simp [giveBackGTyGen?, GTy.hasMutBorrowsInGen, hf, hnb]
termination_by τ => sizeOf τ
end

private theorem foldl_adtGTy_isSome_imp_exists_mem {nm : LLBC.AdtName} {r : LLBC.RegionVar} :
    ∀ (xs : List (LLBC.RegionVar × Option LLBC.ModelTy)) (acc : Option GTy),
      acc = none →
      (xs.foldl (fun acc (ρ', bm) => match bm with
        | some m => if [r].contains ρ' then combinePairGTy acc (some (modelTyToBackGTy nm m)) else acc
        | none => acc) acc).isSome = true →
      ∃ m, (r, some m) ∈ xs
  | [], _, rfl, h => by cases h
  | (ρ', bm) :: xs, _, rfl, h => by
    dsimp only [List.foldl_cons] at h
    cases bm with
    | none =>
      obtain ⟨m, hm⟩ := foldl_adtGTy_isSome_imp_exists_mem xs none rfl h
      exact ⟨m, List.mem_cons_of_mem _ hm⟩
    | some m0 =>
      by_cases hmem : [r].contains ρ'
      · have heq : ρ' = r := List.mem_singleton.mp (List.contains_iff_mem.mp hmem)
        subst heq
        exact ⟨m0, List.mem_cons_self⟩
      · simp only [Bool.eq_false_iff.mpr hmem, Bool.false_eq_true, ↓reduceIte] at h
        obtain ⟨m, hm⟩ := foldl_adtGTy_isSome_imp_exists_mem xs none rfl h
        exact ⟨m, List.mem_cons_of_mem _ hm⟩

private theorem foldl_adt_isSome_mono (nm : LLBC.AdtName) (c : LLBC.RegionVar) :
    ∀ (xs : List (LLBC.RegionVar × Option LLBC.ModelTy)) (acc : Option LLBC.DataTy),
      acc.isSome = true →
      (xs.foldl (fun acc (ρ, bm) => match bm with
        | some m' => if [c].contains ρ then LLBCSharp.combinePairBackTy acc (some (LLBCSharp.modelTyToBackDataTy nm m')) else acc
        | none => acc) acc).isSome = true
  | [], _, ha => ha
  | (ρ, bm) :: xs, acc, ha => by
    dsimp only [List.foldl_cons]
    refine foldl_adt_isSome_mono nm c xs _ ?_
    cases bm with
    | none => exact ha
    | some m' =>
      by_cases hc : [c].contains ρ
      · simp only [hc, ↓reduceIte]; cases acc <;> rfl
      · simp only [Bool.eq_false_iff.mpr hc, Bool.false_eq_true, ↓reduceIte]; exact ha

private theorem foldl_adt_isSome_of_mem (nm : LLBC.AdtName) (c : LLBC.RegionVar) :
    ∀ (xs : List (LLBC.RegionVar × Option LLBC.ModelTy)) (acc : Option LLBC.DataTy) (m : LLBC.ModelTy),
      (c, some m) ∈ xs →
      (xs.foldl (fun acc (ρ, bm) => match bm with
        | some m' => if [c].contains ρ then LLBCSharp.combinePairBackTy acc (some (LLBCSharp.modelTyToBackDataTy nm m')) else acc
        | none => acc) acc).isSome = true
  | [], _, _, h => by cases h
  | (ρ, bm) :: xs, acc, m, h => by
    dsimp only [List.foldl_cons]
    rcases List.mem_cons.mp h with heq | htl
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
      have hc_self : [c].contains c = true := List.contains_iff_mem.mpr List.mem_cons_self
      simp only [hc_self, ↓reduceIte]
      exact foldl_adt_isSome_mono nm c xs _ (by cases acc <;> rfl)
    · exact foldl_adt_isSome_of_mem nm c xs _ m htl

private theorem giveBackGTyGen_isSome_imp_giveBackDataTyDag?_isSome
    {tps : List TyParamDecl} {fnRegs : List LLBC.RegionVar}
    {θ : TySubst} (hval : ValidTySubstMulti tps fnRegs θ)
    (himp : ∀ tp ∈ tps, tp.noBorrows = false → ∃ r_tp, tp.implicitRegion = some r_tp)
    (himp_none : ∀ tp ∈ tps, tp.noBorrows = true → tp.implicitRegion = none)
    (himp_uniq : ∀ tp ∈ tps, ∀ tp' ∈ tps, tp'.id ≠ tp.id →
      tp.implicitRegion.isSome → tp'.implicitRegion ≠ tp.implicitRegion)
    (htp_uniq : ∀ tp₁ ∈ tps, ∀ tp₂ ∈ tps, tp₁.id = tp₂.id → tp₁.implicitRegion = tp₂.implicitRegion)
    {r c : LLBC.RegionVar} (hr : ScopedReg tps θ r) (hc : c ∈ mapRegion tps θ r)
    (htvar_here : ∀ tp ∈ tps, tp.noBorrows = false → tp.implicitRegion = some r →
      ∀ c' ∈ (substGTySym θ (.tvar tp.id)).allRegions,
        LLBCSharp.giveBackDataTy? [c'] (substGTySym θ (.tvar tp.id)) =
          some (LLBCSharp.eraseTyData (substGTySym θ (.tvar tp.id)))) :
    ∀ {τ : GTy},
      τ.flatMutGen tps = true →
      (∀ ρ ∈ τ.allExplicitRegions, ExplicitRegScoped tps θ ρ) →
      (giveBackGTyGen? tps [r] τ).isSome = true →
      (LLBCSharp.giveBackDataTyDag? [c] (substGTySym θ τ)).isSome = true
  | .bool, _, _, h | .int, _, _, h | .unit, _, _, h | .rawPtr _, _, _, h
  | .ref _ _, _, _, h | .unsafeCell _, _, _, h => by cases h
  | .pair a b, hfl, hexp, h => by
    simp only [GTy.flatMutGen, Bool.and_eq_true] at hfl
    simp only [GTy.allExplicitRegions, List.mem_append] at hexp
    dsimp only [giveBackGTyGen?] at h
    dsimp only [substGTySym_pair, LLBCSharp.giveBackDataTyDag?, LLBCSharp.giveBackDataTy?]
    cases ga : giveBackGTyGen? tps [r] a <;> cases gb : giveBackGTyGen? tps [r] b <;>
      simp [ga, gb, combinePairGTy] at h
    · have hb := giveBackGTyGen_isSome_imp_giveBackDataTyDag?_isSome hval himp himp_none himp_uniq htp_uniq
        hr hc htvar_here hfl.2 (fun ρ hρ => hexp ρ (Or.inr hρ)) (by simp [gb])
      cases da : LLBCSharp.giveBackDataTy? [c] (substGTySym θ a) <;>
        cases db : LLBCSharp.giveBackDataTy? [c] (substGTySym θ b) <;>
        simp [LLBCSharp.giveBackDataTyDag?, db] at hb ⊢ <;> rfl
    · have ha := giveBackGTyGen_isSome_imp_giveBackDataTyDag?_isSome hval himp himp_none himp_uniq htp_uniq
        hr hc htvar_here hfl.1 (fun ρ hρ => hexp ρ (Or.inl hρ)) (by simp [ga])
      cases da : LLBCSharp.giveBackDataTy? [c] (substGTySym θ a) <;>
        cases db : LLBCSharp.giveBackDataTy? [c] (substGTySym θ b) <;>
        simp [LLBCSharp.giveBackDataTyDag?, da] at ha ⊢ <;> rfl
    · have ha := giveBackGTyGen_isSome_imp_giveBackDataTyDag?_isSome hval himp himp_none himp_uniq htp_uniq
        hr hc htvar_here hfl.1 (fun ρ hρ => hexp ρ (Or.inl hρ)) (by simp [ga])
      cases da : LLBCSharp.giveBackDataTy? [c] (substGTySym θ a) <;>
        cases db : LLBCSharp.giveBackDataTy? [c] (substGTySym θ b) <;>
        simp [LLBCSharp.giveBackDataTyDag?, da] at ha ⊢ <;> rfl
  | .sum a b, hfl, hexp, h => by
    simp only [GTy.flatMutGen, Bool.and_eq_true] at hfl
    simp only [GTy.allExplicitRegions, List.mem_append] at hexp
    dsimp only [giveBackGTyGen?] at h
    dsimp only [substGTySym_sum, LLBCSharp.giveBackDataTyDag?, LLBCSharp.giveBackDataTy?]
    cases ga : giveBackGTyGen? tps [r] a <;> cases gb : giveBackGTyGen? tps [r] b <;> simp [ga, gb] at h
    · have hb := giveBackGTyGen_isSome_imp_giveBackDataTyDag?_isSome hval himp himp_none himp_uniq htp_uniq
        hr hc htvar_here hfl.2 (fun ρ hρ => hexp ρ (Or.inr hρ)) (by simp [gb])
      cases da : LLBCSharp.giveBackDataTy? [c] (substGTySym θ a) <;>
        cases db : LLBCSharp.giveBackDataTy? [c] (substGTySym θ b) <;>
        simp [LLBCSharp.giveBackDataTyDag?, db] at hb ⊢
    · have ha := giveBackGTyGen_isSome_imp_giveBackDataTyDag?_isSome hval himp himp_none himp_uniq htp_uniq
        hr hc htvar_here hfl.1 (fun ρ hρ => hexp ρ (Or.inl hρ)) (by simp [ga])
      cases da : LLBCSharp.giveBackDataTy? [c] (substGTySym θ a) <;>
        cases db : LLBCSharp.giveBackDataTy? [c] (substGTySym θ b) <;>
        simp [LLBCSharp.giveBackDataTyDag?, da] at ha ⊢
    · have ha := giveBackGTyGen_isSome_imp_giveBackDataTyDag?_isSome hval himp himp_none himp_uniq htp_uniq
        hr hc htvar_here hfl.1 (fun ρ hρ => hexp ρ (Or.inl hρ)) (by simp [ga])
      cases da : LLBCSharp.giveBackDataTy? [c] (substGTySym θ a) <;>
        cases db : LLBCSharp.giveBackDataTy? [c] (substGTySym θ b) <;>
        simp [LLBCSharp.giveBackDataTyDag?, da] at ha ⊢
  | .refMut ρ τ₀, hfl, hexp, h => by
    simp only [GTy.flatMutGen, Bool.not_eq_true'] at hfl
    have hρ := hexp ρ List.mem_cons_self
    dsimp only [giveBackGTyGen?] at h
    cases hmem : [r].contains ρ
    · rw [hmem] at h; simp only [Bool.false_eq_true, ↓reduceIte] at h
      have hnone := giveBackGTyGen?_none_of_hasBorrowsOf_false [r] τ₀ hfl
      rw [hnone] at h; cases h
    · have heq : ρ = r := List.mem_singleton.mp (List.contains_iff_mem.mp hmem)
      subst heq
      rw [hρ.mapRegion_eq, List.mem_singleton] at hc
      subst hc
      simp [substGTySym_refMut, LLBCSharp.giveBackDataTyDag?, LLBCSharp.giveBackDataTy?]
  | .adt (.mk nm args szm m fr se sy cp rs bms), hfl, hexp, h => by
    simp only [GTy.flatMutGen, GAdtSpec.typeArgs, Bool.not_eq_true'] at hfl
    have hargs_none := giveBackGTyListGen?_none_of_hasBorrowsOf_false [r] args hfl
    dsimp only [giveBackGTyGen?, combineAdtBackGTysGen] at h
    rw [hargs_none] at h
    have hreg_some : ((rs.zip bms).foldl (fun acc (x : LLBC.RegionVar × Option LLBC.ModelTy) => match x.2 with
        | some m0 => if [r].contains x.1 then combinePairGTy acc (some (modelTyToBackGTy nm m0)) else acc
        | none => acc) none).isSome = true := by
      cases hf : (rs.zip bms).foldl (fun acc (x : LLBC.RegionVar × Option LLBC.ModelTy) => match x.2 with
          | some m0 => if [r].contains x.1 then combinePairGTy acc (some (modelTyToBackGTy nm m0)) else acc
          | none => acc) none
      · erw [hf] at h; cases h
      · rfl
    obtain ⟨m0, hm0⟩ := foldl_adtGTy_isSome_imp_exists_mem _ _ rfl hreg_some
    have hr_mem : r ∈ rs := (List.of_mem_zip hm0).1
    have hr_exp := hexp r (by simp [GTy.allExplicitRegions, GAdtSpec.allExplicitRegions, hr_mem])
    rw [hr_exp.mapRegion_eq, List.mem_singleton] at hc
    dsimp only [substGTySym, substGTy, LLBCSharp.toSymbolicTy, LLBCSharp.giveBackDataTyDag?,
      LLBCSharp.giveBackDataTy?, substGAdtSpec, LLBCSharp.combineAdtBackTys]
    have hm' := foldl_adt_isSome_of_mem nm r (rs.zip bms) none m0 hm0
    rw [hc]
    cases hf_c : (rs.zip bms).foldl (fun acc (x : LLBC.RegionVar × Option LLBC.ModelTy) => match x.2 with
        | some m' => if [r].contains x.1 then LLBCSharp.combinePairBackTy acc (some (LLBCSharp.modelTyToBackDataTy nm m')) else acc
        | none => acc) none
    · erw [hf_c] at hm'; cases hm'
    · erw [hf_c]; cases LLBCSharp.giveBackDataTyList? [r] (substGTyList θ args) <;> rfl
  | .tvar α, hfl, _, h => by
    dsimp only [GTy.flatMutGen] at hfl
    cases hf : tps.find? (·.id == α) with
    | none => simp [hf] at hfl
    | some tp =>
      obtain ⟨hmem, rfl⟩ := find_tvar_mem_eq hf
      simp only [giveBackGTyGen?, GTy.hasMutBorrowsInGen, hf] at h
      cases hnb : tp.noBorrows
      · obtain ⟨r_tp, hreg⟩ := himp tp hmem hnb
        simp only [hnb, Bool.false_eq_true, ↓reduceIte, hreg] at h
        have heq_r : r_tp = r := by
          cases hm : [r].contains r_tp
          · rw [hm] at h; cases h
          · exact List.mem_singleton.mp (List.contains_iff_mem.mp hm)
        subst heq_r
        have hc_in : c ∈ (substGTySym θ (.tvar tp.id)).allRegions := by
          rw [← mapRegion_of_tvar himp_uniq hmem hreg]; exact hc
        have hgb := htvar_here tp hmem hnb hreg c hc_in
        rw [show LLBCSharp.giveBackDataTyDag? [c] (substGTySym θ (.tvar tp.id)) =
            LLBCSharp.giveBackDataTy? [c] (substGTySym θ (.tvar tp.id)) from
            giveBackDataTyDag?_eq_giveBackDataTy?_of_flatMut [c] (hval tp hmem).2.1, hgb]
        rfl
      · simp [hnb] at h

private theorem retTy_nestedChildGiveBackSomeDag_of_gen
    {tps : List TyParamDecl} {fnRegs : List LLBC.RegionVar}
    {θ : TySubst} (hval : ValidTySubstMulti tps fnRegs θ)
    (himp : ∀ tp ∈ tps, tp.noBorrows = false → ∃ r_tp, tp.implicitRegion = some r_tp)
    (himp_none : ∀ tp ∈ tps, tp.noBorrows = true → tp.implicitRegion = none)
    (himp_uniq : ∀ tp ∈ tps, ∀ tp' ∈ tps, tp'.id ≠ tp.id →
      tp.implicitRegion.isSome → tp'.implicitRegion ≠ tp.implicitRegion)
    (htp_uniq : ∀ tp₁ ∈ tps, ∀ tp₂ ∈ tps, tp₁.id = tp₂.id → tp₁.implicitRegion = tp₂.implicitRegion)
    {allRegs : List LLBC.RegionVar} {outerOf : LLBC.RegionVar → List LLBC.RegionVar}
    (hno_chain : ∀ r ∈ allRegs, ∀ ρ' ∈ outerOf r, outerOf ρ' = [])
    {r c : LLBC.RegionVar} (hr : ScopedReg tps θ r) (hc : c ∈ mapRegion tps θ r) :
    ∀ {τ : GTy},
      τ.nestedMutShapeOkGen tps = true →
      τ.hasSelfNestedMutGen tps = false →
      (∀ r' ∈ τ.allRegionsGen tps, r' ∈ allRegs) →
      (∀ r', τ.collectOuterOf r' tps ⊆ outerOf r') →
      (∀ ρ ∈ τ.allExplicitRegions, ExplicitRegScoped tps θ ρ) →
      τ.nestedChildEraseOkGen tps r = true →
      (τ.nestedMutInnerDataTysGen tps r ≠ [] →
        ∀ tp ∈ tps, tp.noBorrows = false → tp.implicitRegion = some r →
          ∀ c' ∈ (substGTySym θ (.tvar tp.id)).allRegions,
            LLBCSharp.giveBackDataTy? [c'] (substGTySym θ (.tvar tp.id)) =
              some (LLBCSharp.eraseTyData (substGTySym θ (.tvar tp.id)))) →
      (substGTySym θ τ).nestedChildGiveBackSomeDag c = true
  | .bool, _, _, _, _, _, _, _ | .int, _, _, _, _, _, _, _ | .unit, _, _, _, _, _, _, _
  | .rawPtr _, _, _, _, _, _, _, _ | .ref _ _, _, _, _, _, _, _, _
  | .unsafeCell _, _, _, _, _, _, _, _ | .sum _ _, _, _, _, _, _, _, _
  | .adt _, _, _, _, _, _, _, _ => by
    simp [substGTySym, substGTy, LLBCSharp.toSymbolicTy, LLBCSharp.Ty.nestedChildGiveBackSomeDag]
  | .tvar α, hsh, _, _, _, _, _, _ => by
    dsimp only [GTy.nestedMutShapeOkGen] at hsh
    cases hf : tps.find? (·.id == α) with
    | none => simp [hf] at hsh
    | some tp =>
      obtain ⟨hmem, rfl⟩ := find_tvar_mem_eq hf
      have hfl := (hval tp hmem).2.1
      have : ∀ {t : LLBCSharp.Ty}, t.flatMut = true → t.nestedChildGiveBackSomeDag c = true := by
        intro t ht
        induction t with
        | bool | int | unit | rawPtr _ | ref _ _ | unsafeCell _ | sum _ _ | adt _ => rfl
        | pair a b iha ihb =>
          simp only [LLBCSharp.Ty.flatMut, Bool.and_eq_true] at ht
          simp [LLBCSharp.Ty.nestedChildGiveBackSomeDag, iha ht.1, ihb ht.2]
        | refMut _ s =>
          simp only [LLBCSharp.Ty.flatMut, Bool.not_eq_true'] at ht
          simp [LLBCSharp.Ty.nestedChildGiveBackSomeDag, ht]
      exact this hfl
  | .pair a b, hsh, hself, hregs, hsub, hexp, her, htvar => by
    simp only [GTy.nestedMutShapeOkGen, Bool.and_eq_true] at hsh
    simp only [GTy.hasSelfNestedMutGen, Bool.or_eq_false_iff] at hself
    simp only [GTy.allRegionsGen, List.mem_append] at hregs
    simp only [GTy.allExplicitRegions, List.mem_append] at hexp
    simp only [GTy.nestedChildEraseOkGen, Bool.and_eq_true] at her
    simp only [GTy.nestedMutInnerDataTysGen, ne_eq, List.append_eq_nil_iff] at htvar
    simp [substGTySym_pair, LLBCSharp.Ty.nestedChildGiveBackSomeDag,
      retTy_nestedChildGiveBackSomeDag_of_gen hval himp himp_none himp_uniq htp_uniq hno_chain hr hc
        hsh.1 hself.1 (fun r' hr' => hregs r' (Or.inl hr'))
        (fun r' x hx => hsub r' (by simp [GTy.collectOuterOf, hx]))
        (fun ρ hρ => hexp ρ (Or.inl hρ)) her.1 (fun hne => htvar (fun hp => hne hp.1)),
      retTy_nestedChildGiveBackSomeDag_of_gen hval himp himp_none himp_uniq htp_uniq hno_chain hr hc
        hsh.2 hself.2 (fun r' hr' => hregs r' (Or.inr hr'))
        (fun r' x hx => hsub r' (by simp [GTy.collectOuterOf, hx]))
        (fun ρ hρ => hexp ρ (Or.inr hρ)) her.2 (fun hne => htvar (fun hp => hne hp.2))]
  | .refMut ρ' τ_in, hsh, hself, hregs, hsub, hexp, her, htvar => by
    simp only [GTy.allExplicitRegions, List.mem_cons] at hexp
    dsimp only [GTy.nestedChildEraseOkGen] at her
    dsimp only [substGTySym_refMut, LLBCSharp.Ty.nestedChildGiveBackSomeDag]
    split
    · next hcond =>
      simp only [Bool.and_eq_true, bne_iff_ne, ne_eq] at hcond
      have hρ' := hexp ρ' (Or.inl rfl)
      have hne_r : ρ' ≠ r := fun heq => by
        subst heq; rw [hρ'.mapRegion_eq, List.mem_singleton] at hc; exact hcond.1.1.1 hc.symm
      have hbor : τ_in.hasBorrowsOf tps = true := by
        cases hf : τ_in.hasBorrowsOf tps
        · rw [substGTySym_hasBorrows_false_multi hval hf] at hcond; cases hcond.1.1.2
        · rfl
      have hfl := flatMutGen_of_nested_ws2 himp himp_none hno_chain hsh hself hregs hsub rfl hbor
      have hcr : τ_in.containsRegion tps r = true := by
        have hc_in := hcond.2
        rw [substGTySym_containsRegion_iff_multi hval himp himp_none himp_uniq
          (by simpa [GTy.nestedMutShapeOkGen] using hsh)
          (fun ρ hρ => (hexp ρ (Or.inr hρ)).1) c] at hc_in
        rcases hc_in with ⟨r', hr', hc'⟩
        have hsc' := containsRegion_imp_scopedReg_multi himp_none τ_in hr' (fun ρ hρ => hexp ρ (Or.inr hρ))
        rw [mapRegion_inj_of_scoped_multi hval himp_uniq htp_uniq hr hsc' hc hc']; exact hr'
      have hgen_cond : (τ_in.hasBorrowsOf tps && τ_in.flatMutGen tps && τ_in.containsRegion tps r) = true := by
        simp [hbor, hfl, hcr]
      simp only [hgen_cond, ↓reduceIte, beq_iff_eq] at her
      have hsome_g : (giveBackGTyGen? tps [r] τ_in).isSome = true := by simp [her]
      have hne_list : (GTy.refMut ρ' τ_in).nestedMutInnerDataTysGen tps r ≠ [] := by
        simp [GTy.nestedMutInnerDataTysGen, hne_r, hbor, hfl, hcr, her]
      exact (Bool.or_eq_true _ _).mpr (.inr
        (giveBackGTyGen_isSome_imp_giveBackDataTyDag?_isSome hval himp himp_none himp_uniq htp_uniq
          hr hc (htvar hne_list) hfl (fun ρ hρ => hexp ρ (Or.inr hρ)) hsome_g))
    · rfl

private theorem mem_collectOuterOf_imp_allExplicitRegions {r : LLBC.RegionVar} {tps : List TyParamDecl} :
    ∀ {τ : GTy} {ρ : LLBC.RegionVar}, ρ ∈ τ.collectOuterOf r tps → ρ ∈ τ.allExplicitRegions
  | τ, ρ, h => by
    induction τ generalizing ρ with
    | bool | int | unit | rawPtr _ | adt _ | tvar _ => cases h
    | pair a b iha ihb | sum a b iha ihb =>
      simp only [GTy.collectOuterOf, List.mem_eraseDups, List.mem_append] at h
      simp only [GTy.allExplicitRegions, List.mem_append]
      exact h.elim (fun h' => Or.inl (iha ρ h')) (fun h' => Or.inr (ihb ρ h'))
    | ref _ a iha =>
      simp only [GTy.collectOuterOf] at h
      simp only [GTy.allExplicitRegions]
      exact List.mem_cons_of_mem _ (iha ρ h)
    | unsafeCell a iha =>
      simp only [GTy.collectOuterOf] at h
      exact iha ρ h
    | refMut ρ' τ_in ih =>
      dsimp only [GTy.collectOuterOf] at h
      simp only [GTy.allExplicitRegions, List.mem_cons]
      split at h
      · simp only [List.mem_eraseDups, List.mem_cons] at h
        exact h.elim Or.inl (fun h' => Or.inr (ih ρ h'))
      · exact Or.inr (ih ρ h)

mutual
private theorem mem_allRegionsGenList_of_allExplicitRegionsList {tps : List TyParamDecl} :
    ∀ (l : GTyList) {ρ : LLBC.RegionVar}, ρ ∈ l.allExplicitRegions → ρ ∈ l.allRegionsGen tps
  | .nil, _, h => by cases h
  | .cons a l', ρ, h => by
    simp only [GTyList.allExplicitRegions, List.mem_append] at h
    simp only [GTyList.allRegionsGen, List.mem_append]
    exact h.elim (fun h' => Or.inl (mem_allRegionsGen_of_allExplicitRegions h'))
      (fun h' => Or.inr (mem_allRegionsGenList_of_allExplicitRegionsList l' h'))
termination_by l => sizeOf l

private theorem mem_allRegionsGen_of_allExplicitRegions {tps : List TyParamDecl} :
    ∀ {τ : GTy} {ρ : LLBC.RegionVar}, ρ ∈ τ.allExplicitRegions → ρ ∈ τ.allRegionsGen tps
  | .bool, _, h | .int, _, h | .unit, _, h | .rawPtr _, _, h | .tvar _, _, h => by cases h
  | .pair a b, ρ, h | .sum a b, ρ, h => by
    simp only [GTy.allExplicitRegions, List.mem_append] at h
    simp only [GTy.allRegionsGen, List.mem_append]
    exact h.elim (fun h' => Or.inl (mem_allRegionsGen_of_allExplicitRegions h'))
      (fun h' => Or.inr (mem_allRegionsGen_of_allExplicitRegions h'))
  | .ref ρ' a, ρ, h | .refMut ρ' a, ρ, h => by
    simp only [GTy.allExplicitRegions, List.mem_cons] at h
    simp only [GTy.allRegionsGen, List.mem_cons]
    exact h.elim Or.inl (fun h' => Or.inr (mem_allRegionsGen_of_allExplicitRegions h'))
  | .unsafeCell a, ρ, h => by
    simp only [GTy.allRegionsGen]
    exact mem_allRegionsGen_of_allExplicitRegions h
  | .adt s, ρ, h => by
    have hsz : sizeOf s.typeArgs < 1 + sizeOf s := by
      cases hs : s; simp only [GAdtSpec.typeArgs, GAdtSpec.mk.sizeOf_spec]; omega
    have hsplit : ρ ∈ s.regionArgs ∨ ρ ∈ s.typeArgs.allExplicitRegions := by
      cases s; simp only [GTy.allExplicitRegions, GAdtSpec.allExplicitRegions, List.mem_append] at h; exact h
    have hrec : ρ ∈ s.typeArgs.allExplicitRegions → ρ ∈ s.typeArgs.allRegionsGen tps :=
      fun h' => mem_allRegionsGenList_of_allExplicitRegionsList s.typeArgs h'
    cases s
    simp only [GTy.allRegionsGen, GAdtSpec.allRegionsGen, List.mem_append]
    exact hsplit.elim Or.inl (fun h' => Or.inr (hrec h'))
termination_by τ => sizeOf τ
decreasing_by all_goals (simp_wf; try omega)
end

mutual
private theorem mayContainStaticOfList_false_not_containsStatic {tps : List TyParamDecl}
    (hnoImpStatic : tps.all (fun tp => tp.implicitRegion != some LLBCSharp.staticRegion) = true) :
    ∀ (l : GTyList), l.mayContainStaticOf tps = false → l.containsRegion tps LLBCSharp.staticRegion = false
  | .nil, _ => rfl
  | .cons a l', h => by
    simp only [GTyList.mayContainStaticOf, Bool.or_eq_false_iff] at h
    simp [GTyList.containsRegion, mayContainStaticOf_false_not_containsStatic hnoImpStatic a h.1,
      mayContainStaticOfList_false_not_containsStatic hnoImpStatic l' h.2]
termination_by l => sizeOf l

private theorem mayContainStaticOf_false_not_containsStatic {tps : List TyParamDecl}
    (hnoImpStatic : tps.all (fun tp => tp.implicitRegion != some LLBCSharp.staticRegion) = true) :
    ∀ (τ : GTy), τ.mayContainStaticOf tps = false → τ.containsRegion tps LLBCSharp.staticRegion = false
  | .bool, _ | .int, _ | .unit, _ | .rawPtr _, _ => rfl
  | .pair a b, h | .sum a b, h => by
    simp only [GTy.mayContainStaticOf, Bool.or_eq_false_iff] at h
    simp [GTy.containsRegion, mayContainStaticOf_false_not_containsStatic hnoImpStatic a h.1,
      mayContainStaticOf_false_not_containsStatic hnoImpStatic b h.2]
  | .ref ρ a, h | .refMut ρ a, h => by
    simp only [GTy.mayContainStaticOf, Bool.or_eq_false_iff, beq_eq_false_iff_ne] at h
    have hne : (LLBCSharp.staticRegion == ρ) = false := beq_false_of_ne (Ne.symm h.1)
    simp [GTy.containsRegion, hne, mayContainStaticOf_false_not_containsStatic hnoImpStatic a h.2]
  | .unsafeCell a, h => mayContainStaticOf_false_not_containsStatic hnoImpStatic a h
  | .adt (.mk nm args szm m fr se sy cp rs bms), h => by
    have hsz : sizeOf args < 1 + sizeOf (GAdtSpec.mk nm args szm m fr se sy cp rs bms) := by
      simp only [GAdtSpec.mk.sizeOf_spec]; omega
    simp only [GTy.mayContainStaticOf, GAdtSpec.mayContainStaticOf, Bool.or_eq_false_iff] at h
    dsimp only [GTy.containsRegion, GAdtSpec.containsRegion]
    rw [h.1, mayContainStaticOfList_false_not_containsStatic hnoImpStatic args h.2]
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

mutual
private theorem hasBorrowsOfList_false_not_containsRegion {tps : List TyParamDecl}
    (himp_none : ∀ tp ∈ tps, tp.noBorrows = true → tp.implicitRegion = none) (r_in : LLBC.RegionVar) :
    ∀ (l : GTyList), l.hasBorrowsOf tps = false → l.containsRegion tps r_in = false
  | .nil, _ => rfl
  | .cons a l', h => by
    simp only [GTyList.hasBorrowsOf, Bool.or_eq_false_iff] at h
    simp [GTyList.containsRegion, hasBorrowsOf_false_not_containsRegion himp_none r_in a h.1,
      hasBorrowsOfList_false_not_containsRegion himp_none r_in l' h.2]
termination_by l => sizeOf l

private theorem hasBorrowsOf_false_not_containsRegion {tps : List TyParamDecl}
    (himp_none : ∀ tp ∈ tps, tp.noBorrows = true → tp.implicitRegion = none) (r_in : LLBC.RegionVar) :
    ∀ (τ : GTy), τ.hasBorrowsOf tps = false → τ.containsRegion tps r_in = false
  | .bool, _ | .int, _ | .unit, _ | .rawPtr _, _ => rfl
  | .pair a b, h | .sum a b, h => by
    simp only [GTy.hasBorrowsOf, Bool.or_eq_false_iff] at h
    simp [GTy.containsRegion, hasBorrowsOf_false_not_containsRegion himp_none r_in a h.1,
      hasBorrowsOf_false_not_containsRegion himp_none r_in b h.2]
  | .ref _ _, h | .refMut _ _, h => by simp [GTy.hasBorrowsOf] at h
  | .unsafeCell a, h => hasBorrowsOf_false_not_containsRegion himp_none r_in a h
  | .adt (.mk nm args szm m fr se sy cp rs bms), h => by
    have hsz : sizeOf args < 1 + sizeOf (GAdtSpec.mk nm args szm m fr se sy cp rs bms) := by
      simp only [GAdtSpec.mk.sizeOf_spec]; omega
    simp only [GTy.hasBorrowsOf, GAdtSpec.hasBorrowsOf, Bool.or_eq_false_iff, Bool.not_eq_false',
      List.isEmpty_iff] at h
    simp [GTy.containsRegion, GAdtSpec.containsRegion, h.1,
      hasBorrowsOfList_false_not_containsRegion himp_none r_in args h.2]
  | .tvar α, h => by
    dsimp only [GTy.hasBorrowsOf, GTy.containsRegion] at h ⊢
    cases hf : tps.find? (·.id == α) with
    | none => simp [hf] at h
    | some tp =>
      simp only [hf, Bool.not_eq_false'] at h
      simp [himp_none tp (List.mem_of_find?_eq_some hf) h]
termination_by τ => sizeOf τ
decreasing_by all_goals (simp_wf; try omega)
end

private theorem collectOuterOf_staticShapeOkOf_props {tps : List TyParamDecl}
    (himp_none : ∀ tp ∈ tps, tp.noBorrows = true → tp.implicitRegion = none)
    (hnoImpStatic : tps.all (fun tp => tp.implicitRegion != some LLBCSharp.staticRegion) = true) :
    ∀ (τ : GTy), τ.staticShapeOkOf tps = true →
      (∀ r_in, ∀ ρ' ∈ τ.collectOuterOf r_in tps, ρ' ≠ LLBCSharp.staticRegion) ∧
      τ.collectOuterOf LLBCSharp.staticRegion tps = []
  | .bool, _ | .int, _ | .unit, _ | .rawPtr _, _ | .adt _, _ | .tvar _, _ =>
    ⟨fun _ _ h => (by cases h), rfl⟩
  | .pair a b, hst => by
    simp only [GTy.staticShapeOkOf, Bool.and_eq_true] at hst
    have ra := collectOuterOf_staticShapeOkOf_props himp_none hnoImpStatic a hst.1
    have rb := collectOuterOf_staticShapeOkOf_props himp_none hnoImpStatic b hst.2
    refine ⟨fun r_in ρ' h => ?_, by simp [GTy.collectOuterOf, ra.2, rb.2]⟩
    simp only [GTy.collectOuterOf, List.mem_eraseDups, List.mem_append] at h
    exact h.elim (ra.1 r_in ρ') (rb.1 r_in ρ')
  | .sum a b, hst => by
    simp only [GTy.staticShapeOkOf, Bool.and_eq_true] at hst
    have ra := collectOuterOf_staticShapeOkOf_props himp_none hnoImpStatic a hst.1.2
    have rb := collectOuterOf_staticShapeOkOf_props himp_none hnoImpStatic b hst.2
    refine ⟨fun r_in ρ' h => ?_, by simp [GTy.collectOuterOf, ra.2, rb.2]⟩
    simp only [GTy.collectOuterOf, List.mem_eraseDups, List.mem_append] at h
    exact h.elim (ra.1 r_in ρ') (rb.1 r_in ρ')
  | .unsafeCell a, hst => by
    simp only [GTy.staticShapeOkOf, Bool.and_eq_true] at hst
    exact collectOuterOf_staticShapeOkOf_props himp_none hnoImpStatic a hst.2
  | .ref ρ a, hst => by
    dsimp only [GTy.staticShapeOkOf] at hst
    by_cases hρ : (ρ == LLBCSharp.staticRegion) = true
    · rw [hρ] at hst; simp only [↓reduceIte, Bool.and_eq_true, Bool.not_eq_true'] at hst
      exact ⟨fun r_in _ hm => (by rw [GTy.collectOuterOf, collectOuterOf_eq_nil_of_hasBorrowsOf_false r_in hst.1] at hm; cases hm),
        show a.collectOuterOf LLBCSharp.staticRegion tps = [] from
          collectOuterOf_eq_nil_of_hasBorrowsOf_false LLBCSharp.staticRegion hst.1⟩
    · rw [Bool.eq_false_iff.mpr hρ] at hst; simp only [Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at hst
      exact collectOuterOf_staticShapeOkOf_props himp_none hnoImpStatic a hst.2
  | .refMut ρ a, hst => by
    dsimp only [GTy.staticShapeOkOf] at hst
    by_cases hρ : (ρ == LLBCSharp.staticRegion) = true
    · rw [hρ] at hst; simp only [↓reduceIte, Bool.and_eq_true, Bool.not_eq_true'] at hst
      have hnil : ∀ r_in, (GTy.refMut ρ a).collectOuterOf r_in tps = [] := fun r_in => by
        dsimp only [GTy.collectOuterOf]
        rw [hasBorrowsOf_false_not_containsRegion himp_none r_in a hst.1,
          collectOuterOf_eq_nil_of_hasBorrowsOf_false r_in hst.1, Bool.and_false]
        rfl
      exact ⟨fun r_in _ hm => (by rw [hnil r_in] at hm; cases hm), hnil _⟩
    · have hρ_f : (ρ == LLBCSharp.staticRegion) = false := Bool.eq_false_iff.mpr hρ
      have hρ_ne : ρ ≠ LLBCSharp.staticRegion := fun heq => hρ (beq_iff_eq.mpr heq)
      rw [hρ_f] at hst
      simp only [Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, Bool.not_eq_true'] at hst
      have ra := collectOuterOf_staticShapeOkOf_props himp_none hnoImpStatic a hst.2
      refine ⟨fun r_in ρ' hm => ?_, ?_⟩
      · dsimp only [GTy.collectOuterOf] at hm
        split at hm
        · rw [List.mem_eraseDups, List.mem_cons] at hm
          exact hm.elim (fun h => h ▸ hρ_ne) (ra.1 r_in ρ')
        · exact ra.1 r_in ρ' hm
      · dsimp only [GTy.collectOuterOf]
        rw [mayContainStaticOf_false_not_containsStatic hnoImpStatic a hst.1, ra.2, Bool.and_false]
        rfl

theorem wellShapedDagSig_subst_multi {tps : List TyParamDecl} {fnRegs : List LLBC.RegionVar}
    {θ : TySubst} (hval : ValidTySubstMulti tps fnRegs θ)
    (himp : ∀ tp ∈ tps, tp.noBorrows = false → ∃ r_tp, tp.implicitRegion = some r_tp)
    (himp_none : ∀ tp ∈ tps, tp.noBorrows = true → tp.implicitRegion = none)
    (himp_uniq : ∀ tp ∈ tps, ∀ tp' ∈ tps, tp'.id ≠ tp.id →
      tp.implicitRegion.isSome → tp'.implicitRegion ≠ tp.implicitRegion)
    (htp_uniq : ∀ tp₁ ∈ tps, ∀ tp₂ ∈ tps, tp₁.id = tp₂.id → tp₁.implicitRegion = tp₂.implicitRegion)
    (htvar_ns : ∀ tp ∈ tps, (LLBCSharp.toSymbolicTy (θ tp.id)).noNestedMutInSumDag = true)
    (htvar_deep : ∀ tp ∈ tps, (LLBCSharp.toSymbolicTy (θ tp.id)).noAdtShrRegion = true)
    (hnoImpStatic : tps.all (fun tp => tp.implicitRegion != some LLBCSharp.staticRegion) = true)
    {regions : List LLBC.RegionVar} (hreg_disj : ∀ r ∈ regions, ExplicitRegScoped tps θ r)
    {paramTys : List GTy} {retTy : GTy}
    (hp_sh : ∀ τ ∈ paramTys, τ.nestedMutShapeOkGen tps = true)
    (hp_deep : ∀ τ ∈ paramTys, noDeepAdtShrGenAt 0 τ = true)
    (hr_sh : retTy.nestedMutShapeOkGen tps = true)
    (hp_st : ∀ τ ∈ paramTys, τ.staticShapeOkOf tps = true)
    (hr_st : retTy.staticShapeOkOf tps = true)
    (hp_exp : ∀ τ ∈ paramTys, ∀ ρ ∈ τ.allExplicitRegions, ExplicitRegScoped tps θ ρ)
    (hr_exp : ∀ ρ ∈ retTy.allExplicitRegions, ExplicitRegScoped tps θ ρ)
    (hp_regs : ∀ τ ∈ paramTys, ∀ r, τ.containsRegion tps r = true → r = LLBCSharp.staticRegion ∨ r ∈ regions ++ implicitRegsGen tps)
    (hr_regs : ∀ r, retTy.containsRegion tps r = true → r = LLBCSharp.staticRegion ∨ r ∈ regions ++ implicitRegsGen tps)
    (htvar_er : ∀ tp ∈ tps, tp.noBorrows = false → ∀ r_tp ∈ tp.implicitRegion,
      (retTy.nestedMutInnerDataTysGen tps r_tp).isEmpty = false →
      ∀ c ∈ (substGTySym θ (.tvar tp.id)).allRegions,
        LLBCSharp.giveBackDataTy? [c] (substGTySym θ (.tvar tp.id)) =
          some (LLBCSharp.eraseTyData (substGTySym θ (.tvar tp.id))))
    (hself : (paramTys.all (fun τ => !τ.hasSelfNestedMutGen tps) && !retTy.hasSelfNestedMutGen tps) = true)
    (hws2 : wellShapedNested2SigGen tps regions paramTys retTy = true) :
    LLBCSharp.wellShapedDagSig
      ((regions ++ implicitRegsGen tps).flatMap (mapRegionDedup tps θ))
      (paramTys.map (substGTySym θ)) (substGTySym θ retTy) [] = true := by
  let allRegs := regions ++ implicitRegsGen tps
  let regions_c := allRegs.flatMap (mapRegionDedup tps θ)
  let paramTys_c := paramTys.map (substGTySym θ)
  let retTy_c := substGTySym θ retTy
  let outerOf := fun r => ((paramTys.flatMap (GTy.collectOuterOf r tps)) ++ retTy.collectOuterOf r tps).eraseDups
  let nestedInner_g := allRegs.filter (fun r => !(outerOf r).isEmpty)
  let outerOf_c := LLBCSharp.outerRegionsOfInnerDagTys paramTys_c retTy_c
  let nestedInner_c := LLBCSharp.nestedInnerRegionsDagOf regions_c paramTys_c retTy_c
  dsimp only [LLBCSharp.wellShapedDagSig]
  change (if nestedInner_c.isEmpty && ([ ] : List (LLBC.RegionVar × LLBC.RegionVar)).isEmpty then true else _) = true
  cases hni_e : nestedInner_c.isEmpty
  · simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte]
    have hni_ne : nestedInner_c ≠ [] := by
      intro heq; simp [nestedInner_c, heq] at hni_e
    have houter_eq : ∀ r ∈ allRegs, ∀ c ∈ mapRegion tps θ r, outerOf_c c = outerOf r := by
      intro r hr c hc
      have hsc := scopedReg_of_mem_allRegs hreg_disj hr
      dsimp only [outerOf_c, LLBCSharp.outerRegionsOfInnerDagTys, LLBCSharp.outerRegionsOfInnerDag,
        paramTys_c, retTy_c]
      rw [List.map_map, List.flatMap_map]
      have hpf : paramTys.flatMap (fun τ => (substGTySym θ τ).collectNestedOuterRegionsDag c) =
          paramTys.flatMap (fun τ => τ.collectOuterOf r tps) :=
        flatMap_congr_mem _ _ paramTys fun τ hτ =>
          collectNestedOuterRegionsDag_eq_collectOuterOf hval himp himp_none himp_uniq htp_uniq hsc hc
            (hp_sh τ hτ) (hp_exp τ hτ)
      have hrf := collectNestedOuterRegionsDag_eq_collectOuterOf hval himp himp_none himp_uniq htp_uniq
        hsc hc hr_sh hr_exp (τ := retTy)
      dsimp only [Function.comp_def]
      rw [hpf, hrf]
    have hni_g_ne : nestedInner_g ≠ [] := by
      cases hni_c : nestedInner_c with
      | nil => exact absurd hni_c hni_ne
      | cons c₀ _ =>
        have hc₀ : c₀ ∈ nestedInner_c := hni_c ▸ List.mem_cons_self
        have hc₀_reg : c₀ ∈ regions_c := (List.mem_filter.mp hc₀).1
        have hc₀_out : !(outerOf_c c₀).isEmpty = true := by
          simpa [nestedInner_c, LLBCSharp.nestedInnerRegionsDagOf, LLBCSharp.isNestedInnerRegionDag,
            outerOf_c, LLBCSharp.outerRegionsOfInnerDagTys] using (List.mem_filter.mp hc₀).2
        obtain ⟨r₀, hr₀, hcr₀⟩ := List.mem_flatMap.mp hc₀_reg
        rw [houter_eq r₀ hr₀ c₀ (mem_mapRegionDedup_iff.mp hcr₀)] at hc₀_out
        intro hg
        have hr₀_mem : r₀ ∈ nestedInner_g := List.mem_filter.mpr ⟨hr₀, hc₀_out⟩
        rw [hg] at hr₀_mem; cases hr₀_mem
    have hws_un := hws2
    dsimp only [wellShapedNested2SigGen] at hws_un
    change (if nestedInner_g.isEmpty then true else _) = true at hws_un
    have hni_g_e : nestedInner_g.isEmpty = false := by
      cases hni_g_eq : nestedInner_g with
      | nil => exact absurd hni_g_eq hni_g_ne
      | cons _ _ => rfl
    rw [hni_g_e] at hws_un
    simp only [Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at hws_un
    have hall_nd : allRegs.Nodup := of_decide_eq_true hws_un.1.1.1.1.1
    have hp_ns : paramTys.all (GTy.noNestedMutInSumGen tps) = true := hws_un.1.1.2
    have hr_ns : retTy.noNestedMutInSumGen tps = true := hws_un.1.2
    have hself_p : ∀ τ ∈ paramTys, τ.hasSelfNestedMutGen tps = false := by
      have hs' := hself; rw [Bool.and_eq_true, List.all_eq_true] at hs'
      intro τ hτ
      have := hs'.1 τ hτ
      rw [Bool.not_eq_true'] at this; exact this
    have hself_r : retTy.hasSelfNestedMutGen tps = false := by
      have hs' := hself; rw [Bool.and_eq_true] at hs'
      have := hs'.2; rw [Bool.not_eq_true'] at this; exact this
    have hinner_g := List.all_eq_true.mp hws_un.2
    have hno_chain : ∀ r ∈ allRegs, ∀ ρ' ∈ outerOf r, outerOf ρ' = [] := by
      intro r hr ρ' hρ'
      by_cases hre : (outerOf r).isEmpty = true
      · cases hro : outerOf r <;> simp_all
      · have hr_in : r ∈ nestedInner_g := List.mem_filter.mpr ⟨hr, by simp [hre]⟩
        have hgi := hinner_g r hr_in
        simp only [Bool.and_eq_true] at hgi
        have h1 := hgi.1.1.1.1.1.1.1.1.1.1
        rw [List.all_eq_true] at h1
        have h2 := h1 ρ' hρ'
        simp only [Bool.and_eq_true, Bool.not_eq_true', List.contains_iff_mem] at h2
        exact Classical.byContradiction fun hne => by
          have hρ'_in : ρ' ∈ nestedInner_g := List.mem_filter.mpr ⟨h2.1, by cases ho : outerOf ρ' <;> simp_all⟩
          rw [List.contains_iff_mem.mpr hρ'_in] at h2; cases h2.2
    have houter_static : outerOf LLBCSharp.staticRegion = [] := by
      dsimp only [outerOf]
      have hp_nil : paramTys.flatMap (GTy.collectOuterOf LLBCSharp.staticRegion tps) = [] :=
        List.flatMap_eq_nil_iff.mpr fun τ hτ =>
          (collectOuterOf_staticShapeOkOf_props himp_none hnoImpStatic τ (hp_st τ hτ)).2
      have hr_nil : retTy.collectOuterOf LLBCSharp.staticRegion tps = [] :=
        (collectOuterOf_staticShapeOkOf_props himp_none hnoImpStatic retTy hr_st).2
      simp [hp_nil, hr_nil]
    have hno_chain_ext : ∀ r ∈ LLBCSharp.staticRegion :: allRegs, ∀ ρ' ∈ outerOf r, outerOf ρ' = [] := by
      intro r hr ρ' hρ'
      rcases List.mem_cons.mp hr with rfl | hr_all
      · rw [houter_static] at hρ'; cases hρ'
      · exact hno_chain r hr_all ρ' hρ'
    have hsub_p : ∀ τ ∈ paramTys, ∀ r', τ.collectOuterOf r' tps ⊆ outerOf r' := by
      intro τ hτ r' ρ' hρ'
      exact List.mem_eraseDups.mpr (List.mem_append.mpr (Or.inl (List.mem_flatMap.mpr ⟨τ, hτ, hρ'⟩)))
    have hsub_r : ∀ r', retTy.collectOuterOf r' tps ⊆ outerOf r' := by
      intro r' ρ' hρ'
      exact List.mem_eraseDups.mpr (List.mem_append.mpr (Or.inr hρ'))
    have hp_regs' : ∀ τ ∈ paramTys, ∀ r ∈ τ.allRegionsGen tps, r ∈ LLBCSharp.staticRegion :: allRegs := fun τ hτ r hr =>
      List.mem_cons.mpr (hp_regs τ hτ r ((containsRegion_gen_iff_mem_allRegionsGen himp_none r τ).mpr hr))
    have hr_regs' : ∀ r ∈ retTy.allRegionsGen tps, r ∈ LLBCSharp.staticRegion :: allRegs := fun r hr =>
      List.mem_cons.mpr (hr_regs r ((containsRegion_gen_iff_mem_allRegionsGen himp_none r retTy).mpr hr))
    have hall_self : (LLBCSharp.hasSelfNestedMutDagTys paramTys_c retTy_c == false) = true := by
      rw [beq_iff_eq]
      have hs := hasSelfNestedMutTys_of_gen hval himp himp_none himp_uniq htp_uniq hp_sh hr_sh hp_exp hr_exp hself
      dsimp only [LLBCSharp.hasSelfNestedMutDagTys]
      dsimp only [LLBCSharp.hasSelfNestedMutTys, LLBCSharp.hasSelfNestedMut] at hs
      rw [List.map_map] at hs
      simp only [Bool.or_eq_false_iff, List.any_eq_false, List.mem_map, Function.comp_def] at hs ⊢
      exact ⟨fun τc hτc => hs.1 ("", τc) (by
        obtain ⟨τ, hτ, rfl⟩ := List.mem_map.mp hτc; exact ⟨τ, hτ, rfl⟩), hs.2⟩
    have hp_ns_c : paramTys_c.all LLBCSharp.Ty.noNestedMutInSumDag = true := by
      rw [List.all_eq_true] at hp_ns ⊢
      intro τc hτc; obtain ⟨τ, hτ, rfl⟩ := List.mem_map.mp hτc
      exact noNestedMutInSumGen_substDag_multi hval himp htvar_ns (hp_sh τ hτ) (hp_ns τ hτ)
    have hr_ns_c : retTy_c.noNestedMutInSumDag = true :=
      noNestedMutInSumGen_substDag_multi hval himp htvar_ns hr_sh hr_ns
    have hp_deep_c : paramTys_c.all LLBCSharp.Ty.noDeepAdtShr = true := by
      rw [List.all_eq_true]; intro τc hτc; obtain ⟨τ, hτ, rfl⟩ := List.mem_map.mp hτc
      exact substGTySym_noDeepAdtShr_multi htvar_deep 0 τ (hp_sh τ hτ) (hp_deep τ hτ)
    have hnd_c : regions_c.Nodup :=
      flatMap_mapRegionDedup_nodup_multi hval himp_uniq htp_uniq hall_nd (fun r hr => scopedReg_of_mem_allRegs hreg_disj hr)
    have houter_mem_all : ∀ r, ∀ ρ' ∈ outerOf r, ρ' ∈ allRegs := by
      intro r ρ' hρ'
      rw [List.mem_eraseDups, List.mem_append] at hρ'
      rcases hρ' with h1 | h1
      · obtain ⟨τ, hτ, hcol⟩ := List.mem_flatMap.mp h1
        have hne_st := (collectOuterOf_staticShapeOkOf_props himp_none hnoImpStatic τ (hp_st τ hτ)).1 r ρ' hcol
        exact (hp_regs τ hτ ρ' ((containsRegion_gen_iff_mem_allRegionsGen himp_none ρ' τ).mpr
          (mem_allRegionsGen_of_allExplicitRegions (mem_collectOuterOf_imp_allExplicitRegions hcol)))).elim
          (fun h => absurd h hne_st) id
      · have hne_st := (collectOuterOf_staticShapeOkOf_props himp_none hnoImpStatic retTy hr_st).1 r ρ' h1
        exact (hr_regs ρ' ((containsRegion_gen_iff_mem_allRegionsGen himp_none ρ' retTy).mpr
          (mem_allRegionsGen_of_allExplicitRegions (mem_collectOuterOf_imp_allExplicitRegions h1)))).elim
          (fun h => absurd h hne_st) id
    have houter_mem_c : ∀ r ∈ allRegs, ∀ ρ' ∈ outerOf r, ρ' ∈ regions_c := by
      intro r _ ρ' hρ'
      have hρ'_mem : ρ' ∈ allRegs := houter_mem_all r ρ' hρ'
      have hρ'_exp : ExplicitRegScoped tps θ ρ' := by
        rw [List.mem_eraseDups, List.mem_append] at hρ'
        rcases hρ' with h1 | h1
        · obtain ⟨τ, hτ, hcol⟩ := List.mem_flatMap.mp h1
          exact hp_exp τ hτ ρ' (mem_collectOuterOf_imp_allExplicitRegions hcol)
        · exact hr_exp ρ' (mem_collectOuterOf_imp_allExplicitRegions h1)
      exact List.mem_flatMap.mpr ⟨ρ', hρ'_mem, mem_mapRegionDedup_iff.mpr (by rw [hρ'_exp.mapRegion_eq]; exact List.mem_cons_self)⟩
    have hinner_c : nestedInner_c.all (fun ρ =>
        (outerOf_c ρ).all (fun ρ' => regions_c.contains ρ') &&
        (((outerOf_c ρ).filter (fun ρ' => regions_c.contains ρ')).flatMap
          (fun ρ' => retTy_c.nestedMutInnerDataTysForOuterDag ρ' ρ) ==
          retTy_c.nestedMutInnerDataTysAtDag ρ) &&
        paramTys_c.all (LLBCSharp.Ty.nestedParamInnerCleanDag ρ) &&
        ((paramTys_c.flatMap (LLBCSharp.Ty.nestedMutInnerDataTysAtDag ρ)).isEmpty ||
          paramTys_c.all (fun τ => !τ.mayEmitDirectMutProjDag ρ)) &&
        ((retTy_c.nestedMutInnerDataTysAtDag ρ).isEmpty || !retTy_c.mayEmitDirectMutProjDag ρ)) = true := by
      rw [List.all_eq_true]; intro c hc
      have hc_reg : c ∈ regions_c := (List.mem_filter.mp hc).1
      have hc_out : !(outerOf_c c).isEmpty = true := by
        simpa [nestedInner_c, LLBCSharp.nestedInnerRegionsDagOf, LLBCSharp.isNestedInnerRegionDag,
          outerOf_c, LLBCSharp.outerRegionsOfInnerDagTys] using (List.mem_filter.mp hc).2
      obtain ⟨r, hr, hcr⟩ := List.mem_flatMap.mp hc_reg
      have hsc := scopedReg_of_mem_allRegs hreg_disj hr
      have hoc := houter_eq r hr c (mem_mapRegionDedup_iff.mp hcr)
      have hr_in : r ∈ nestedInner_g := List.mem_filter.mpr ⟨hr, by rw [← hoc]; exact hc_out⟩
      have hgi := hinner_g r hr_in
      simp only [Bool.and_eq_true] at hgi ⊢
      rcases hgi with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨_, _⟩, _⟩, hmay_pg⟩, hmay_rg⟩, hlen1_d⟩, _⟩, _⟩, _⟩, _⟩, _⟩
      have hlen1 : (outerOf r).length ≤ 1 := of_decide_eq_true hlen1_d
      have hne_o : outerOf r ≠ [] := by intro h0; rw [hoc, h0] at hc_out; cases hc_out
      obtain ⟨ρ₀, hρ₀⟩ : ∃ ρ₀, outerOf r = [ρ₀] := by
        cases ho : outerOf r with
        | nil => exact absurd ho hne_o
        | cons x tl => cases tl with | nil => exact ⟨x, rfl⟩ | cons _ _ => rw [ho] at hlen1; simp at hlen1
      have hρ₀_c : ρ₀ ∈ regions_c := houter_mem_c r hr ρ₀ (hρ₀ ▸ List.mem_cons_self)
      have hret_s : ∀ ρ' ∈ retTy_c.collectNestedOuterRegionsDag c, ρ' = ρ₀ := by
        intro ρ' hρ'
        have h1 : ρ' ∈ retTy.collectOuterOf r tps := by
          rw [← collectNestedOuterRegionsDag_eq_collectOuterOf hval himp himp_none himp_uniq htp_uniq
            hsc (mem_mapRegionDedup_iff.mp hcr) hr_sh hr_exp]; exact hρ'
        have h2 := hsub_r r h1; rw [hρ₀, List.mem_singleton] at h2; exact h2
      have hc1 : (outerOf_c c).all (fun ρ' => regions_c.contains ρ') = true := by
        rw [hoc, hρ₀, List.all_cons, List.all_nil, Bool.and_true, List.contains_iff_mem]
        exact hρ₀_c
      have hc2 : (((outerOf_c c).filter (fun ρ' => regions_c.contains ρ')).flatMap
          (fun ρ' => retTy_c.nestedMutInnerDataTysForOuterDag ρ' c) ==
          retTy_c.nestedMutInnerDataTysAtDag c) = true := by
        rw [hoc, hρ₀]
        simp only [List.filter_cons, List.contains_iff_mem.mpr hρ₀_c, ↓reduceIte, List.filter_nil,
          List.flatMap_cons, List.flatMap_nil, List.append_nil,
          nestedMutInnerDataTysForOuterDag_eq_at_of_single_outer ρ₀ c hret_s, beq_self_eq_true]
      have hc3 : paramTys_c.all (LLBCSharp.Ty.nestedParamInnerCleanDag c) = true := by
        rw [List.all_eq_true] at hp_ns_c ⊢
        intro τc hτc; exact noNestedMutInSumDag_imp_nestedParamInnerCleanDag c (hp_ns_c τc hτc)
      have hc4 : ((paramTys_c.flatMap (LLBCSharp.Ty.nestedMutInnerDataTysAtDag c)).isEmpty ||
          paramTys_c.all (fun τ => !τ.mayEmitDirectMutProjDag c)) = true := by
        by_cases hpe : (paramTys_c.flatMap (LLBCSharp.Ty.nestedMutInnerDataTysAtDag c)).isEmpty = true
        · rw [hpe]; rfl
        · have hpe_f : (paramTys_c.flatMap (LLBCSharp.Ty.nestedMutInnerDataTysAtDag c)).isEmpty = false :=
            Bool.eq_false_iff.mpr hpe
          have hp_ne_g : (paramTys.flatMap (GTy.nestedMutInnerDataTysGen tps r)).isEmpty = false := by
            cases hfm : paramTys.flatMap (GTy.nestedMutInnerDataTysGen tps r)
            · exfalso; apply hpe; cases hfm_c : paramTys_c.flatMap (LLBCSharp.Ty.nestedMutInnerDataTysAtDag c)
              · rfl
              · have hm_c : _ ∈ paramTys_c.flatMap (LLBCSharp.Ty.nestedMutInnerDataTysAtDag c) :=
                  hfm_c ▸ List.mem_cons_self
                obtain ⟨τc, hτc, hdt⟩ := List.mem_flatMap.mp hm_c
                obtain ⟨τ, hτ, rfl⟩ := List.mem_map.mp hτc
                have hne_τ : (substGTySym θ τ).nestedMutInnerDataTysAtDag c ≠ [] := by
                  intro h0; rw [h0] at hdt; cases hdt
                have hne_g := nestedMutInnerDataTysAtDag_ne_nil_imp_gen hval himp himp_none himp_uniq htp_uniq
                  hno_chain_ext hsc (mem_mapRegionDedup_iff.mp hcr) (hp_sh τ hτ) (hself_p τ hτ) (hp_regs' τ hτ) (hsub_p τ hτ) (hp_exp τ hτ) hne_τ
                cases hg_τ : τ.nestedMutInnerDataTysGen tps r with
                | nil => exact absurd hg_τ hne_g
                | cons d _ =>
                  have hm_g : d ∈ paramTys.flatMap (GTy.nestedMutInnerDataTysGen tps r) :=
                    List.mem_flatMap.mpr ⟨τ, hτ, hg_τ ▸ List.mem_cons_self⟩
                  rw [hfm] at hm_g; cases hm_g
            · rfl
          change ((paramTys.flatMap (GTy.nestedMutInnerDataTysGen tps r)).isEmpty ||
            paramTys.all (fun τ => !τ.mayEmitDirectMutProjGen tps r)) = true at hmay_pg
          rw [hp_ne_g, Bool.false_or, List.all_eq_true] at hmay_pg
          rw [Bool.or_eq_true]
          refine Or.inr (List.all_eq_true.mpr fun τc hτc => ?_)
          obtain ⟨τ, hτ, rfl⟩ := List.mem_map.mp hτc
          rw [Bool.not_eq_true', Bool.eq_false_iff]; intro hm
          have hm_g := mayEmitDirectMutProjDag_imp_gen hval himp himp_none himp_uniq htp_uniq
            hsc (mem_mapRegionDedup_iff.mp hcr) (hp_sh τ hτ) (hp_exp τ hτ) hm
          have hfalse := hmay_pg τ hτ
          rw [hm_g] at hfalse; cases hfalse
      have hc5 : ((retTy_c.nestedMutInnerDataTysAtDag c).isEmpty || !retTy_c.mayEmitDirectMutProjDag c) = true := by
        by_cases hre : (retTy_c.nestedMutInnerDataTysAtDag c).isEmpty = true
        · rw [hre]; rfl
        · have hne_rc : retTy_c.nestedMutInnerDataTysAtDag c ≠ [] := by
            intro h0; apply hre; rw [h0]; rfl
          have hne_rg := nestedMutInnerDataTysAtDag_ne_nil_imp_gen hval himp himp_none himp_uniq htp_uniq
            hno_chain_ext hsc (mem_mapRegionDedup_iff.mp hcr) hr_sh hself_r hr_regs' hsub_r hr_exp hne_rc
          have hrg_e : (retTy.nestedMutInnerDataTysGen tps r).isEmpty = false := by
            cases ho : retTy.nestedMutInnerDataTysGen tps r with
            | nil => exact absurd ho hne_rg
            | cons _ _ => rfl
          change ((retTy.nestedMutInnerDataTysGen tps r).isEmpty ||
            !retTy.mayEmitDirectMutProjGen tps r) = true at hmay_rg
          rw [hrg_e, Bool.false_or] at hmay_rg
          rw [Bool.or_eq_true]
          refine Or.inr ?_
          rw [Bool.not_eq_true', Bool.eq_false_iff]; intro hm
          have hm_g := mayEmitDirectMutProjDag_imp_gen hval himp himp_none himp_uniq htp_uniq
            hsc (mem_mapRegionDedup_iff.mp hcr) hr_sh hr_exp hm
          rw [hm_g] at hmay_rg; cases hmay_rg
      exact ⟨⟨⟨⟨hc1, hc2⟩, hc3⟩, hc4⟩, hc5⟩
    have hret_match : LLBCSharp.retNestedChildMatchesEraseDag regions_c paramTys_c retTy_c = true := by
      dsimp only [LLBCSharp.retNestedChildMatchesEraseDag]
      rw [List.all_eq_true]; intro c hc
      have hc_reg : c ∈ regions_c := (List.mem_filter.mp hc).1
      have hc_out : !(outerOf_c c).isEmpty = true := by
        simpa [nestedInner_c, LLBCSharp.nestedInnerRegionsDagOf, LLBCSharp.isNestedInnerRegionDag,
          outerOf_c, LLBCSharp.outerRegionsOfInnerDagTys] using (List.mem_filter.mp hc).2
      obtain ⟨r, hr, hcr⟩ := List.mem_flatMap.mp hc_reg
      have hsc := scopedReg_of_mem_allRegs hreg_disj hr
      have hoc := houter_eq r hr c (mem_mapRegionDedup_iff.mp hcr)
      have hr_in : r ∈ nestedInner_g := List.mem_filter.mpr ⟨hr, by rw [← hoc]; exact hc_out⟩
      have hgi := hinner_g r hr_in
      simp only [Bool.and_eq_true] at hgi ⊢
      rcases hgi with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨_, _⟩, _⟩, _⟩, _⟩, hlen1_d⟩, _⟩, _⟩, her_g⟩, _⟩, _⟩
      have hgb := retTy_nestedChildGiveBackSomeDag_of_gen hval himp himp_none himp_uniq htp_uniq
        hno_chain_ext hsc (mem_mapRegionDedup_iff.mp hcr) hr_sh hself_r hr_regs' hsub_r hr_exp
        her_g (fun hne tp htp hnb hreg => htvar_er tp htp hnb r hreg (by
          cases hm : retTy.nestedMutInnerDataTysGen tps r with
          | nil => exact absurd hm hne
          | cons _ _ => rfl))
      have hlen1 : (outerOf r).length ≤ 1 := of_decide_eq_true hlen1_d
      have hne_o : outerOf r ≠ [] := by intro h0; rw [hoc, h0] at hc_out; cases hc_out
      obtain ⟨ρ₀, hρ₀⟩ : ∃ ρ₀, outerOf r = [ρ₀] := by
        cases ho : outerOf r with
        | nil => exact absurd ho hne_o
        | cons x tl => cases tl with | nil => exact ⟨x, rfl⟩ | cons _ _ => rw [ho] at hlen1; simp at hlen1
      have hρ₀_c : ρ₀ ∈ regions_c := houter_mem_c r hr ρ₀ (hρ₀ ▸ List.mem_cons_self)
      have hret_s : ∀ ρ' ∈ retTy_c.collectNestedOuterRegionsDag c, ρ' = ρ₀ := by
        intro ρ' hρ'
        have h1 : ρ' ∈ retTy.collectOuterOf r tps := by
          rw [← collectNestedOuterRegionsDag_eq_collectOuterOf hval himp himp_none himp_uniq htp_uniq
            hsc (mem_mapRegionDedup_iff.mp hcr) hr_sh hr_exp]; exact hρ'
        have h2 := hsub_r r h1; rw [hρ₀, List.mem_singleton] at h2; exact h2
      refine ⟨hgb, ?_⟩
      change (retTy_c.nestedRetChildPairsDag c == ((outerOf_c c).filter (fun ρ' => regions_c.contains ρ')).flatMap
        (fun ρ' => (retTy_c.nestedMutInnerDataTysForOuterDag ρ' c).map fun dty => (ρ', dty))) = true
      rw [hoc, hρ₀]
      simp only [List.filter_cons, List.contains_iff_mem.mpr hρ₀_c, ↓reduceIte, List.filter_nil,
        List.flatMap_cons, List.flatMap_nil, List.append_nil]
      erw [nestedRetChildPairsDag_eq_of_single_outer ρ₀ c hgb hret_s]
      exact beq_self_eq_true _
    have hacyc : LLBCSharp.isDagAcyclic regions_c nestedInner_c outerOf_c [] = true := by
      dsimp only [LLBCSharp.isDagAcyclic]
      rw [List.all_eq_true]
      let rank : LLBCSharp.DagNode → Nat := fun u =>
        if u.2 then 1 else if nestedInner_c.contains u.1 then 2 else 0
      intro u hu
      rw [List.any_eq_true]
      obtain ⟨l, hl, hu_l⟩ := mem_peelDagLayers_of_rank
        (LLBCSharp.dagPredsOfNode regions_c nestedInner_c outerOf_c []) rank _ _ (Nat.le_refl _)
        (fun w hw p hp _ => by
        dsimp only [LLBCSharp.dagPredsOfNode] at hp
        cases hw2 : w.2
        · simp only [hw2, Bool.false_eq_true, ↓reduceIte, LLBCSharp.outlivesChildrenFor,
            List.filterMap_nil, List.eraseDups_nil, List.map_nil, List.append_nil] at hp
          by_cases hnu : nestedInner_c.contains w.1 = true
          · simp only [hnu, ↓reduceIte, List.mem_singleton] at hp
            subst hp
            have hmem_w : w.1 ∈ nestedInner_c := List.contains_iff_mem.mp hnu
            simp [rank, hw2, hmem_w]
          · have hnu_f : nestedInner_c.contains w.1 = false := Bool.eq_false_iff.mpr hnu
            simp only [hnu_f, Bool.false_eq_true, ↓reduceIte] at hp; cases hp
        · simp only [hw2, ↓reduceIte, List.mem_map, List.mem_filter] at hp
          rcases hp with ⟨ρ', ⟨hρ'_o, hρ'_r⟩, rfl⟩
          dsimp only [LLBCSharp.dagNodeList] at hw
          rw [List.mem_flatMap] at hw
          obtain ⟨c, hc_reg, hcu⟩ := hw
          have hc_eq : w.1 = c := by
            split at hcu
            · simp only [List.mem_cons] at hcu
              rcases hcu with rfl | hcu'
              · rfl
              · cases hcu' with
                | inl h' => subst h'; rfl
                | inr h' => cases h'
            · simp only [List.mem_singleton] at hcu; subst hcu; rfl
          rw [hc_eq] at hρ'_o
          obtain ⟨r, hr, hcr⟩ := List.mem_flatMap.mp hc_reg
          rw [houter_eq r hr c (mem_mapRegionDedup_iff.mp hcr)] at hρ'_o
          have hρ'_all : ρ' ∈ allRegs := houter_mem_all r ρ' hρ'_o
          have hρ'_exp : ExplicitRegScoped tps θ ρ' := by
            rw [List.mem_eraseDups, List.mem_append] at hρ'_o
            rcases hρ'_o with h1 | h1
            · obtain ⟨τ, hτ, hcol⟩ := List.mem_flatMap.mp h1
              exact hp_exp τ hτ ρ' (mem_collectOuterOf_imp_allExplicitRegions hcol)
            · exact hr_exp ρ' (mem_collectOuterOf_imp_allExplicitRegions h1)
          have hoc_ρ' : outerOf_c ρ' = [] := by
            rw [houter_eq ρ' hρ'_all ρ' (by rw [hρ'_exp.mapRegion_eq]; exact List.mem_cons_self)]
            exact hno_chain r hr ρ' hρ'_o
          have hnot_in : ρ' ∉ nestedInner_c := by
            intro hmem
            have hout := (List.mem_filter.mp hmem).2
            simp only [LLBCSharp.isNestedInnerRegionDag] at hout
            change !(outerOf_c ρ').isEmpty = true at hout
            rw [hoc_ρ'] at hout; cases hout
          simp [rank, hw2, hnot_in]) u hu
      exact ⟨l, hl, List.contains_iff_mem.mpr hu_l⟩
    simp only [Bool.and_eq_true]
    exact ⟨⟨⟨⟨⟨⟨⟨⟨decide_eq_true hnd_c, hall_self⟩, hp_ns_c⟩,
      hp_deep_c⟩, hr_ns_c⟩, rfl⟩, hinner_c⟩, hret_match⟩, hacyc⟩
  · rfl

end DagShape

end SubstGInstSigFanout

end LeanDev.LLBCSharp.Generic
