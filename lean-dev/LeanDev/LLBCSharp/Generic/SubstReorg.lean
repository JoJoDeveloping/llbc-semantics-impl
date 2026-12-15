import LeanDev.LLBCSharp.Generic.SubstCore

/-!
# Generic Expression & Reorganization Simulation (`Generic/SubstReorg.lean`)

Companion module to `Generic/SubstCore.lean` proving substitution simulation from
`Generic/BorrowCheck.lean` (`CopyValGen`, `SharedLoanStepGen`, `EvalOpGen`, `EvalRvalGen`,
`EvalArgsGen`, `ReleaseAbsValsGen`, `ReorgGen`) into the concrete `LLBCSharp` judgments
(`CopyVal`, `SharedLoanStep`, `EvalOp`, `EvalRval`, `EvalArgs`, `ReleaseAbsValsI`,
`ReleaseAbsValsNestedI`, `ReorgCoreI`, `ReorgITreeM`).
-/

namespace LeanDev.LLBCSharp.Generic

open LeanDev.LLBCSharp

/-! ## Section 1: Value/Type Helpers & `ErasedAbsEmptyVals` Preservation -/

private theorem mem_of_find?_eq_some {α : Type} {p : α → Bool} {a : α} :
    ∀ {xs : List α}, xs.find? p = some a → a ∈ xs
  | [], h => by cases h
  | x :: xs, h => by
    simp only [List.find?_cons] at h
    by_cases hx : p x
    · simp only [hx, Option.some.injEq] at h
      subst h; exact List.mem_cons_self
    · have hxf : p x = false := Bool.eq_false_iff.mpr hx
      simp [hxf] at h
      exact List.mem_cons_of_mem x (mem_of_find?_eq_some h)

theorem substGValWith_canTakeMutBor' (expandRefMut : Bool) (loanOf : LLBCSharp.SymId → LLBC.Loan)
    (θ : TySubst) {v : GVal} (h : v.canTakeMutBor = true) :
    (substGValWith expandRefMut loanOf θ v).canTakeMutBor = true :=
  substGValWith_canMove expandRefMut loanOf θ h

theorem substGValWith_canEndMutBor' (expandRefMut : Bool) (loanOf : LLBCSharp.SymId → LLBC.Loan)
    (θ : TySubst) {v : GVal} (h : v.canEndMutBor = true) :
    (substGValWith expandRefMut loanOf θ v).canEndMutBor = true :=
  substGValWith_canEndMutBor expandRefMut loanOf θ h

theorem substGValWith_ne_loanShr (expandRefMut : Bool) (loanOf : LLBCSharp.SymId → LLBC.Loan)
    (θ : TySubst) :
    ∀ {v : GVal}, (∀ ℓ₀ w, v ≠ .loanShr ℓ₀ w) →
      ∀ ℓ₀ w, substGValWith expandRefMut loanOf θ v ≠ .loanShr ℓ₀ w
  | .lit l, _, ℓ₀, w => by cases l <;> simp [substGValWith, LLBCSharp.toSymbolicLit]
  | .unit, _, _, _ | .bot _, _, _, _ | .ignored _, _, _, _ | .pair _ _, _, _, _
  | .left _ _, _, _, _ | .right _ _, _, _, _ | .sym _ _, _, _, _ | .borrowMut _ _, _, _, _
  | .loanMut _ _, _, _, _ | .borrowShr _ _, _, _, _ | .resBorrowMut _ _, _, _, _ => by
    simp [substGValWith]
  | .loanShr ℓ w', hnot, _, _ => False.elim (hnot ℓ w' rfl)
  | .symB σ τ, _, ℓ₀, w => by
    dsimp only [substGValWith]
    cases expandRefMut
    · simp only [Bool.false_eq_true, ↓reduceIte]
      cases (substGTySym θ τ).hasBorrows <;> simp
    · simp only [↓reduceIte]
      cases substGTySym θ τ
      all_goals (dsimp only []; split <;> simp)

theorem substGValWith_hasTopBorrowShrRes (expandRefMut : Bool)
    (loanOf : LLBCSharp.SymId → LLBC.Loan) (θ : TySubst) :
    ∀ v : GVal, (substGValWith expandRefMut loanOf θ v).hasTopBorrowShrRes = v.hasTopBorrowShrResGen
  | .lit l => by cases l <;> rfl
  | .unit | .bot _ | .ignored _ | .sym _ _ | .loanMut _ _ | .loanShr _ _ => rfl
  | .borrowShr _ _ | .resBorrowMut _ _ => rfl
  | .left v _ | .right _ v | .borrowMut _ v => by
    simpa [substGValWith, LLBCSharp.Val.hasTopBorrowShrRes, GVal.hasTopBorrowShrResGen] using
      substGValWith_hasTopBorrowShrRes expandRefMut loanOf θ v
  | .pair v₀ v₁ => by
    simp [substGValWith, LLBCSharp.Val.hasTopBorrowShrRes, GVal.hasTopBorrowShrResGen,
      substGValWith_hasTopBorrowShrRes expandRefMut loanOf θ v₀,
      substGValWith_hasTopBorrowShrRes expandRefMut loanOf θ v₁]
  | .symB σ τ => by
    dsimp only [substGValWith, GVal.hasTopBorrowShrResGen]
    cases expandRefMut
    · simp only [Bool.false_eq_true, ↓reduceIte]
      cases (substGTySym θ τ).hasBorrows <;> rfl
    · simp only [↓reduceIte]
      cases substGTySym θ τ
      all_goals
        first
        | (cases LLBCSharp.Ty.hasBorrows _ <;> rfl)
        | (dsimp only; cases !LLBCSharp.Ty.hasBorrows _ <;> rfl)

theorem substGValWith_hasNoLoans (expandRefMut : Bool) (loanOf : LLBCSharp.SymId → LLBC.Loan)
    (θ : TySubst) :
    ∀ v : GVal, (substGValWith expandRefMut loanOf θ v).hasNoLoans = v.hasNoLoansGen
  | .lit l => by cases l <;> rfl
  | .unit | .bot _ | .borrowShr _ _ | .resBorrowMut _ _ | .sym _ _ | .ignored _
  | .loanMut _ _ | .loanShr _ _ => rfl
  | .left v _ | .right _ v | .borrowMut _ v => by
    simpa [substGValWith, LLBCSharp.Val.hasNoLoans, GVal.hasNoLoansGen] using
      substGValWith_hasNoLoans expandRefMut loanOf θ v
  | .pair v₀ v₁ => by
    simp [substGValWith, LLBCSharp.Val.hasNoLoans, GVal.hasNoLoansGen,
      substGValWith_hasNoLoans expandRefMut loanOf θ v₀,
      substGValWith_hasNoLoans expandRefMut loanOf θ v₁]
  | .symB σ τ => by
    dsimp only [substGValWith, GVal.hasNoLoansGen]
    cases expandRefMut
    · simp only [Bool.false_eq_true, ↓reduceIte]
      cases (substGTySym θ τ).hasBorrows <;> rfl
    · simp only [↓reduceIte]
      cases substGTySym θ τ
      all_goals
        first
        | (cases LLBCSharp.Ty.hasBorrows _ <;> rfl)
        | (dsimp only; cases !LLBCSharp.Ty.hasBorrows _ <;> rfl)

/-- Whether `substGValWith expandRefMut loanOf θ v` has `.ty` strictly equal to `substGTySym θ v.ty`
    (identically `true` when `expandRefMut = false`). -/
def GVal.preservesExactTy (expandRefMut : Bool) (θ : TySubst) : GVal → Bool
  | .pair v₀ v₁ => v₀.preservesExactTy expandRefMut θ && v₁.preservesExactTy expandRefMut θ
  | .left v _ | .right _ v | .borrowMut _ v | .loanShr _ v => v.preservesExactTy expandRefMut θ
  | .symB _ τ =>
    if expandRefMut then
      match substGTySym θ τ with
      | .refMut ρ τ_in => if !τ_in.hasBorrows then ρ == 0 else true
      | _ => true
    else true
  | _ => true

theorem GVal.preservesExactTy_of_false (θ : TySubst) :
    ∀ v : GVal, v.preservesExactTy false θ = true
  | .lit _ | .unit | .bot _ | .ignored _ | .loanMut _ _ | .borrowShr _ _
  | .resBorrowMut _ _ | .sym _ _ | .symB _ _ => rfl
  | .left v _ | .right _ v | .borrowMut _ v | .loanShr _ v =>
    GVal.preservesExactTy_of_false θ v
  | .pair v₀ v₁ => by
    simp [GVal.preservesExactTy, GVal.preservesExactTy_of_false θ v₀,
      GVal.preservesExactTy_of_false θ v₁]

theorem substGValWith_ty_eq (expandRefMut : Bool) (loanOf : LLBCSharp.SymId → LLBC.Loan)
    (θ : TySubst) :
    ∀ v : GVal, v.preservesExactTy expandRefMut θ = true →
      (substGValWith expandRefMut loanOf θ v).ty = substGTySym θ v.ty := by
  intro v
  induction v with
  | lit l => intro _; cases l <;> rfl
  | unit | bot _ | ignored _ | loanMut _ _ | borrowShr _ _ | resBorrowMut _ _ | sym _ _ =>
    intro _; rfl
  | pair v₀ v₁ ih₀ ih₁ =>
    intro h
    simp only [GVal.preservesExactTy, Bool.and_eq_true] at h
    simp [substGValWith, GVal.ty, LLBCSharp.Val.ty, substGTySym_pair, ih₀ h.1, ih₁ h.2]
  | left v τ₁ ih =>
    intro h
    simp [substGValWith, GVal.ty, LLBCSharp.Val.ty, substGTySym_sum, ih h]
  | right τ₀ v ih =>
    intro h
    simp [substGValWith, GVal.ty, LLBCSharp.Val.ty, substGTySym_sum, ih h]
  | borrowMut ℓ v ih =>
    intro h
    simp [substGValWith, GVal.ty, LLBCSharp.Val.ty, substGTySym_refMut, ih h]
  | loanShr ℓ v ih =>
    intro h; exact ih h
  | symB σ τ =>
    intro h
    dsimp only [GVal.preservesExactTy] at h
    dsimp only [substGValWith, GVal.ty]
    cases he : expandRefMut
    · simp only [Bool.false_eq_true, ↓reduceIte]
      cases (substGTySym θ τ).hasBorrows <;> rfl
    · simp only [he, ↓reduceIte] at h ⊢
      cases hτ : substGTySym θ τ with
      | refMut ρ τ_in =>
        rw [hτ] at h
        dsimp only [] at h ⊢
        cases hb : !τ_in.hasBorrows
        · simp [LLBCSharp.Val.ty]
        · simp only [hb, ↓reduceIte, beq_iff_eq] at h
          simp [LLBCSharp.Val.ty, h]
      | bool | int | unit | pair _ _ | sum _ _ | ref _ _ | rawPtr _ | unsafeCell _ | adt _ =>
        dsimp only []
        cases LLBCSharp.Ty.hasBorrows _ <;> rfl

theorem substGVal_ty_eq (θ : TySubst) (v : GVal) :
    (substGVal θ v).ty = substGTySym θ v.ty :=
  substGValWith_ty_eq false (fun _ => 0) θ v (GVal.preservesExactTy_of_false θ v)

private theorem toSymbolicTy_hasBorrows_eq (τ : LLBC.Ty) :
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

mutual
theorem hasExplicitBorrowsGen_list_imp_substGTySym (θ : TySubst) :
    ∀ {τs : GTyList}, τs.hasExplicitBorrowsGen = true →
      LLBC.TyList.hasBorrows (substGTyList θ τs) = true
  | .nil, h => by simp [GTyList.hasExplicitBorrowsGen] at h
  | .cons τ τs, h => by
    simp only [GTyList.hasExplicitBorrowsGen, Bool.or_eq_true] at h
    simp only [substGTyList, LLBC.TyList.hasBorrows, Bool.or_eq_true]
    rcases h with h | h
    · left
      have h1 := hasExplicitBorrowsGen_imp_substGTySym θ h
      simpa [substGTySym, toSymbolicTy_hasBorrows_eq] using h1
    · right
      exact hasExplicitBorrowsGen_list_imp_substGTySym θ h

theorem hasExplicitBorrowsGen_adt_imp_substGTySym (θ : TySubst) :
    ∀ {s : GAdtSpec}, s.hasExplicitBorrowsGen = true →
      (substGAdtSpec θ s).hasBorrows = true
  | .mk _ args _ _ _ _ _ _ rs _, h => by
    simp only [GAdtSpec.hasExplicitBorrowsGen, Bool.or_eq_true, Bool.not_eq_true'] at h
    rw [substGAdtSpec, LLBC.AdtSpec.hasBorrows_eq]
    simp only [LLBC.AdtSpec.regionArgs, LLBC.AdtSpec.typeArgs, Bool.or_eq_true, Bool.not_eq_true']
    rcases h with h | h
    · left; exact h
    · right; exact hasExplicitBorrowsGen_list_imp_substGTySym θ h

theorem hasExplicitBorrowsGen_imp_substGTySym (θ : TySubst) :
    ∀ {τ : GTy}, τ.hasExplicitBorrowsGen = true → (substGTySym θ τ).hasBorrows = true
  | .bool, h | .int, h | .unit, h | .rawPtr _, h | .tvar _, h => by
    simp [GTy.hasExplicitBorrowsGen] at h
  | .pair τ₀ τ₁, h => by
    simp only [GTy.hasExplicitBorrowsGen, Bool.or_eq_true] at h
    rcases h with h | h
    · simp [substGTySym_pair, LLBCSharp.Ty.hasBorrows, hasExplicitBorrowsGen_imp_substGTySym θ h]
    · simp [substGTySym_pair, LLBCSharp.Ty.hasBorrows, hasExplicitBorrowsGen_imp_substGTySym θ h]
  | .sum τ₀ τ₁, h => by
    simp only [GTy.hasExplicitBorrowsGen, Bool.or_eq_true] at h
    rcases h with h | h
    · simp [substGTySym_sum, LLBCSharp.Ty.hasBorrows, hasExplicitBorrowsGen_imp_substGTySym θ h]
    · simp [substGTySym_sum, LLBCSharp.Ty.hasBorrows, hasExplicitBorrowsGen_imp_substGTySym θ h]
  | .ref _ _, _ => by simp [substGTySym_ref, LLBCSharp.Ty.hasBorrows]
  | .refMut _ _, _ => by simp [substGTySym_refMut, LLBCSharp.Ty.hasBorrows]
  | .unsafeCell τ, h => by
    simp only [GTy.hasExplicitBorrowsGen] at h
    simp [substGTySym_unsafeCell, LLBCSharp.Ty.hasBorrows,
      hasExplicitBorrowsGen_imp_substGTySym θ h]
  | .adt s, h => by
    simp only [GTy.hasExplicitBorrowsGen] at h
    have hs := hasExplicitBorrowsGen_adt_imp_substGTySym θ h
    simpa [substGTySym, substGTy, LLBCSharp.toSymbolicTy, LLBCSharp.Ty.hasBorrows] using hs
end

mutual
theorem noRawPtrRegionsGen_list_imp_of_hasBorrows_false (tps : List TyParamDecl) :
    ∀ (τs : GTyList), τs.noRawPtrRegionsGen tps = true → τs.hasBorrowsOf tps = false →
      τs.noRawPtrRegionsOf tps = true
  | .nil => fun _ _ => rfl
  | .cons τ τs => fun hg hb => by
    simp only [GTyList.noRawPtrRegionsGen, Bool.and_eq_true] at hg
    simp only [GTyList.hasBorrowsOf, Bool.or_eq_false_iff] at hb
    simp [GTyList.noRawPtrRegionsOf,
      noRawPtrRegionsGen_imp_of_hasBorrows_false tps τ hg.1 hb.1,
      noRawPtrRegionsGen_list_imp_of_hasBorrows_false tps τs hg.2 hb.2]

theorem noRawPtrRegionsGen_adt_imp_of_hasBorrows_false (tps : List TyParamDecl) :
    ∀ (s : GAdtSpec), s.noRawPtrRegionsGen tps = true → s.hasBorrowsOf tps = false →
      s.noRawPtrRegionsOf tps = true
  | .mk _ args _ _ _ _ _ _ _ _ => fun hg hb => by
    simp only [GAdtSpec.noRawPtrRegionsGen] at hg
    simp only [GAdtSpec.hasBorrowsOf, Bool.or_eq_false_iff] at hb
    exact noRawPtrRegionsGen_list_imp_of_hasBorrows_false tps args hg hb.2

theorem noRawPtrRegionsGen_imp_of_hasBorrows_false (tps : List TyParamDecl) :
    ∀ (τ : GTy), τ.noRawPtrRegionsGen tps = true → τ.hasBorrowsOf tps = false →
      τ.noRawPtrRegionsOf tps = true
  | .bool | .int | .unit => fun _ _ => rfl
  | .pair τ₀ τ₁ => fun hg hb => by
    simp only [GTy.noRawPtrRegionsGen, Bool.and_eq_true] at hg
    simp only [GTy.hasBorrowsOf, Bool.or_eq_false_iff] at hb
    simp [GTy.noRawPtrRegionsOf,
      noRawPtrRegionsGen_imp_of_hasBorrows_false tps τ₀ hg.1 hb.1,
      noRawPtrRegionsGen_imp_of_hasBorrows_false tps τ₁ hg.2 hb.2]
  | .sum τ₀ τ₁ => fun hg hb => by
    simp only [GTy.noRawPtrRegionsGen, Bool.and_eq_true] at hg
    simp only [GTy.hasBorrowsOf, Bool.or_eq_false_iff] at hb
    simp [GTy.noRawPtrRegionsOf,
      noRawPtrRegionsGen_imp_of_hasBorrows_false tps τ₀ hg.1 hb.1,
      noRawPtrRegionsGen_imp_of_hasBorrows_false tps τ₁ hg.2 hb.2]
  | .ref _ _ | .refMut _ _ => fun _ hb => by simp [GTy.hasBorrowsOf] at hb
  | .unsafeCell τ => fun hg hb => by
    simpa [GTy.noRawPtrRegionsOf] using
      noRawPtrRegionsGen_imp_of_hasBorrows_false tps τ hg hb
  | .rawPtr τ => fun hg _ => by
    simp only [GTy.noRawPtrRegionsGen, Bool.and_eq_true, Bool.not_eq_true'] at hg
    simp [GTy.noRawPtrRegionsOf, hg.1,
      noRawPtrRegionsGen_imp_of_hasBorrows_false tps τ hg.2 hg.1]
  | .adt s => fun hg hb => by
    simpa [GTy.noRawPtrRegionsOf] using
      noRawPtrRegionsGen_adt_imp_of_hasBorrows_false tps s hg hb
  | .tvar α => fun _ hb => by
    dsimp only [GTy.hasBorrowsOf] at hb
    dsimp only [GTy.noRawPtrRegionsOf]
    cases hfind : tps.find? (·.id == α) with
    | none => simp [hfind] at hb
    | some _ => rfl
end

theorem substGTySym_noRawPtrRegions_of_gen {tps : List TyParamDecl} {fnRegs : List LLBC.RegionVar}
    {θ : TySubst} (hval : ValidTySubst tps fnRegs θ) (τ : GTy)
    (hg : τ.noRawPtrRegionsGen tps = true) (hb : τ.hasBorrowsOf tps = false) :
    (substGTySym θ τ).noRawPtrRegions = true :=
  substGTySym_noRawPtrRegions hval τ (noRawPtrRegionsGen_imp_of_hasBorrows_false tps τ hg hb)

theorem flatMutGen_eq_flatMutOf (tps : List TyParamDecl) :
    ∀ τ : GTy, τ.flatMutGen tps = τ.flatMutOf tps
  | .bool | .int | .unit | .rawPtr _ | .tvar _ | .adt _ => rfl
  | .pair τ₀ τ₁ | .sum τ₀ τ₁ => by
    simp [GTy.flatMutGen, GTy.flatMutOf, flatMutGen_eq_flatMutOf tps τ₀,
      flatMutGen_eq_flatMutOf tps τ₁]
  | .ref _ τ => by simp [GTy.flatMutGen, GTy.flatMutOf, flatMutGen_eq_flatMutOf tps τ]
  | .refMut _ _ | .unsafeCell _ => rfl

theorem hasTopRefGen_eq_hasTopRefOf (tps : List TyParamDecl) :
    ∀ τ : GTy, τ.hasTopRefGen tps = τ.hasTopRefOf tps
  | .bool | .int | .unit | .rawPtr _ | .ref _ _ | .refMut _ _ | .unsafeCell _ | .adt _ | .tvar _ => rfl
  | .pair τ₀ τ₁ | .sum τ₀ τ₁ => by
    simp [GTy.hasTopRefGen, GTy.hasTopRefOf, hasTopRefGen_eq_hasTopRefOf tps τ₀,
      hasTopRefGen_eq_hasTopRefOf tps τ₁]

theorem noRefInRefGen_eq_noRefInRefOf (tps : List TyParamDecl) :
    ∀ τ : GTy, τ.noRefInRefGen tps = τ.noRefInRefOf tps
  | .bool | .int | .unit | .rawPtr _ | .adt _ | .tvar _ => rfl
  | .pair τ₀ τ₁ | .sum τ₀ τ₁ => by
    simp [GTy.noRefInRefGen, GTy.noRefInRefOf, noRefInRefGen_eq_noRefInRefOf tps τ₀,
      noRefInRefGen_eq_noRefInRefOf tps τ₁]
  | .ref _ τ => by
    simp [GTy.noRefInRefGen, GTy.noRefInRefOf, hasTopRefGen_eq_hasTopRefOf,
      noRefInRefGen_eq_noRefInRefOf tps τ]
  | .refMut _ τ | .unsafeCell τ => by
    simp [GTy.noRefInRefGen, GTy.noRefInRefOf, noRefInRefGen_eq_noRefInRefOf tps τ]

theorem substGTySym_flatMut_of_gen {tps : List TyParamDecl} {fnRegs : List LLBC.RegionVar}
    {θ : TySubst} (hval : ValidTySubst tps fnRegs θ) {τ : GTy}
    (h : τ.flatMutGen tps = true) : (substGTySym θ τ).flatMut = true := by
  rw [flatMutGen_eq_flatMutOf] at h
  exact substGTySym_flatMut hval h

theorem substGTySym_noRefInRef_of_gen {tps : List TyParamDecl} {fnRegs : List LLBC.RegionVar}
    {θ : TySubst} (hval : ValidTySubst tps fnRegs θ) {τ : GTy}
    (h : τ.noRefInRefGen tps = true) : (substGTySym θ τ).noRefInRef = true := by
  rw [noRefInRefGen_eq_noRefInRefOf] at h
  exact substGTySym_noRefInRef hval h

theorem substGTySym_nestedMutShapeOk_of_gen {tps : List TyParamDecl} {fnRegs : List LLBC.RegionVar}
    {θ : TySubst} (hval : ValidTySubst tps fnRegs θ) :
    ∀ {τ : GTy}, τ.nestedMutShapeOkGen tps = true → (substGTySym θ τ).nestedMutShapeOk = true
  | .bool, _ | .int, _ | .unit, _ => rfl
  | .rawPtr _, _ => by simp [substGTySym_rawPtr, LLBCSharp.Ty.nestedMutShapeOk]
  | .pair τ₀ τ₁, h => by
    simp only [GTy.nestedMutShapeOkGen, Bool.and_eq_true] at h
    simp [substGTySym_pair, LLBCSharp.Ty.nestedMutShapeOk,
      substGTySym_nestedMutShapeOk_of_gen hval h.1, substGTySym_nestedMutShapeOk_of_gen hval h.2]
  | .sum τ₀ τ₁, h => by
    simp only [GTy.nestedMutShapeOkGen, Bool.and_eq_true] at h
    simp [substGTySym_sum, LLBCSharp.Ty.nestedMutShapeOk,
      substGTySym_nestedMutShapeOk_of_gen hval h.1, substGTySym_nestedMutShapeOk_of_gen hval h.2]
  | .ref _ τ, h => by
    simp only [GTy.nestedMutShapeOkGen] at h
    simpa [substGTySym_ref, LLBCSharp.Ty.nestedMutShapeOk] using substGTySym_flatMut_of_gen hval h
  | .refMut _ τ, h => by
    simp only [GTy.nestedMutShapeOkGen] at h
    simpa [substGTySym_refMut, LLBCSharp.Ty.nestedMutShapeOk] using
      substGTySym_nestedMutShapeOk_of_gen hval h
  | .unsafeCell τ, h => by
    simp only [GTy.nestedMutShapeOkGen, Bool.not_eq_true'] at h
    simp [substGTySym_unsafeCell, LLBCSharp.Ty.nestedMutShapeOk,
      substGTySym_hasBorrows_false_of_hasBorrowsOf_false hval h]
  | .adt s, h => by
    have hflat : (GTy.adt s).flatMutGen tps = true := h
    exact LLBCSharp.Ty.flatMut_imp_nestedMutShapeOk (substGTySym_flatMut_of_gen hval hflat)
  | .tvar α, h => by
    dsimp only [GTy.nestedMutShapeOkGen] at h
    dsimp only [substGTySym, substGTy]
    cases hfind : tps.find? (fun tp => tp.id == α) with
    | none => simp [hfind] at h
    | some tp =>
      have hmem := mem_of_find?_eq_some hfind
      have hid : tp.id = α := beq_iff_eq.mp (List.find?_some (p := fun tp : TyParamDecl => tp.id == α) hfind)
      rw [← hid]
      exact LLBCSharp.Ty.flatMut_imp_nestedMutShapeOk (hval tp hmem).2.1

mutual
theorem noRawPtrRegionsStrictGen_list_eq_of (tps : List TyParamDecl) :
    ∀ τs : GTyList, τs.noRawPtrRegionsStrictGen tps = τs.noRawPtrRegionsOf tps
  | .nil => rfl
  | .cons τ τs => by
    simp [GTyList.noRawPtrRegionsStrictGen, GTyList.noRawPtrRegionsOf,
      noRawPtrRegionsStrictGen_eq_of tps τ, noRawPtrRegionsStrictGen_list_eq_of tps τs]

theorem noRawPtrRegionsStrictGen_adt_eq_of (tps : List TyParamDecl) :
    ∀ s : GAdtSpec, s.noRawPtrRegionsStrictGen tps = s.noRawPtrRegionsOf tps
  | .mk _ args _ _ _ _ _ _ _ _ =>
    noRawPtrRegionsStrictGen_list_eq_of tps args

theorem noRawPtrRegionsStrictGen_eq_of (tps : List TyParamDecl) :
    ∀ τ : GTy, τ.noRawPtrRegionsStrictGen tps = τ.noRawPtrRegionsOf tps
  | .bool | .int | .unit | .tvar _ => rfl
  | .pair τ₀ τ₁ | .sum τ₀ τ₁ => by
    simp [GTy.noRawPtrRegionsStrictGen, GTy.noRawPtrRegionsOf,
      noRawPtrRegionsStrictGen_eq_of tps τ₀, noRawPtrRegionsStrictGen_eq_of tps τ₁]
  | .ref _ τ | .refMut _ τ | .unsafeCell τ => by
    simp [GTy.noRawPtrRegionsStrictGen, GTy.noRawPtrRegionsOf,
      noRawPtrRegionsStrictGen_eq_of tps τ]
  | .rawPtr τ => by
    simp [GTy.noRawPtrRegionsStrictGen, GTy.noRawPtrRegionsOf,
      noRawPtrRegionsStrictGen_eq_of tps τ]
  | .adt s => noRawPtrRegionsStrictGen_adt_eq_of tps s
end

theorem substGTySym_noRawPtrRegions_of_strictGen {tps : List TyParamDecl} {fnRegs : List LLBC.RegionVar}
    {θ : TySubst} (hval : ValidTySubst tps fnRegs θ) {τ : GTy}
    (h : τ.noRawPtrRegionsStrictGen tps = true) : (substGTySym θ τ).noRawPtrRegions = true := by
  rw [noRawPtrRegionsStrictGen_eq_of] at h
  exact substGTySym_noRawPtrRegions hval τ h

theorem erasedAbsEmptyVals_setIdent (tps : List TyParamDecl) (θ : TySubst)
    {Ω : GState} (her : ErasedAbsEmptyVals tps θ Ω) (id : LLBCSharp.Ident) (w : GVal) :
    ErasedAbsEmptyVals tps θ (Ω.setIdent id w) :=
  her

theorem erasedAbsEmptyVals_removeAbs (tps : List TyParamDecl) (θ : TySubst)
    {Ω : GState} (her : ErasedAbsEmptyVals tps θ Ω) (aid : LLBCSharp.AbsId) :
    ErasedAbsEmptyVals tps θ (Ω.removeAbs aid) := by
  intro A hA hAe
  simp only [GState.removeAbs, List.mem_filter] at hA
  exact her A hA.1 hAe

theorem erasedAbsEmptyVals_resolvePendingLoanProjs (tps : List TyParamDecl) (θ : TySubst)
    {Ω : GState} (her : ErasedAbsEmptyVals tps θ Ω) (ℓ : LLBC.Loan) (σ_new : LLBCSharp.SymId) :
    ErasedAbsEmptyVals tps θ (Ω.resolvePendingLoanProjs ℓ σ_new) := by
  intro A hA hAe
  simp only [GState.resolvePendingLoanProjs, List.mem_map] at hA
  rcases hA with ⟨B, hB, rfl⟩
  have hBe : B.isErased tps θ = true := by
    simpa [GRegionAbs.isErased] using hAe
  obtain ⟨hv, hp⟩ := her B hB hBe
  refine ⟨by simp [hv], ?_⟩
  intro p hp_mem
  simp only [List.mem_map] at hp_mem
  rcases hp_mem with ⟨q, hq, rfl⟩
  have hq_none := hp q hq
  cases q with
  | pendingProjLoans _ _ _ =>
    dsimp only [GAbsProj.resolvePendingLoan]
    split
    · simpa [substGAbsProj?] using hq_none
    · exact hq_none
  | projLoans _ _ _ | projBorrows _ _ _ | pendingProjBorrows _ _ _ => exact hq_none

private theorem eq_of_find?_eq_some_of_uniqueAbsAt {xs : List GRegionAbs} {aid : LLBCSharp.AbsId}
    {A C : GRegionAbs} (huniq : (xs.filter (fun B => B.absId == aid)).length ≤ 1)
    (hfind : xs.find? (fun B => B.absId == aid) = some A)
    (hC : C ∈ xs) (hCid : (C.absId == aid) = true) : C = A := by
  induction xs with
  | nil => cases hfind
  | cons B Bs ih =>
    simp only [List.find?_cons] at hfind
    rcases List.mem_cons.mp hC with rfl | hCBs
    · simp only [hCid, Option.some.injEq] at hfind
      exact hfind
    · by_cases hBid : B.absId == aid
      · simp only [List.filter_cons, hBid, ↓reduceIte, List.length_cons] at huniq
        have hpos : 0 < (Bs.filter (fun X => X.absId == aid)).length :=
          List.length_pos_of_mem (List.mem_filter.mpr ⟨hCBs, hCid⟩)
        omega
      · have hBf : (B.absId == aid) = false := Bool.eq_false_iff.mpr hBid
        simp [hBf] at hfind
        have huniq' : (Bs.filter (fun X => X.absId == aid)).length ≤ 1 := by
          simpa [List.filter_cons, hBf] using huniq
        exact ih huniq' hfind hCBs

theorem erasedAbsEmptyVals_updateHole? (tps : List TyParamDecl) (θ : TySubst)
    {Ω Ω' : GState} (her : ErasedAbsEmptyVals tps θ Ω) {h : GHole} {w : GVal}
    (huniq : h.UniqueAbsIn Ω) (hupd : Ω.updateHole? h w = some Ω') :
    ErasedAbsEmptyVals tps θ Ω' := by
  cases h with
  | inVar id hv =>
    dsimp only [GState.updateHole?] at hupd
    cases hlook : Ω.lookupIdent? id with
    | none => simp [hlook] at hupd
    | some v =>
      simp only [hlook, Option.bind_some] at hupd
      cases hval : hv.updateVal? v w with
      | none => simp [hval] at hupd
      | some v' =>
        simp only [hval, Option.map_some, Option.some.injEq] at hupd
        subst hupd
        exact erasedAbsEmptyVals_setIdent tps θ her id v'
  | inAbs aid idx hv =>
    dsimp only [GState.updateHole?] at hupd
    cases hfind : Ω.lookupAbs? aid with
    | none => simp [hfind] at hupd
    | some A =>
      simp only [hfind, Option.bind_some] at hupd
      by_cases hlt : idx < A.vals.length
      · simp only [hlt, ↓reduceIte] at hupd
        cases hget : A.vals[idx]? with
        | none => simp [hget] at hupd
        | some v =>
          simp only [hget, Option.bind_some] at hupd
          cases hval : hv.updateVal? v w with
          | none => simp [hval] at hupd
          | some v' =>
            simp only [hval, Option.map_some, Option.some.injEq] at hupd
            subst hupd
            intro B hB hBe
            simp only [GState.updateAbsVals, List.mem_map] at hB
            rcases hB with ⟨C, hC, rfl⟩
            by_cases hcid : C.absId == aid
            · have hCe : C.isErased tps θ = true := by
                simpa [GRegionAbs.isErased, hcid] using hBe
              have hCempty := her C hC hCe
              have hCeq : C = A :=
                eq_of_find?_eq_some_of_uniqueAbsAt huniq hfind hC hcid
              subst hCeq
              simp [hCempty] at hget
            · have hcf : (C.absId == aid) = false := Bool.eq_false_iff.mpr hcid
              have hCe : C.isErased tps θ = true := by
                simpa [hcf] using hBe
              simpa [hcf] using her C hC hCe
      · simp [hlt] at hupd
  | _ => simp [GState.updateHole?] at hupd

theorem erasedAbsEmptyVals_updateAbsVals (tps : List TyParamDecl) (θ : TySubst)
    {Ω : GState} (her : ErasedAbsEmptyVals tps θ Ω) {aid : LLBCSharp.AbsId} {A : GRegionAbs}
    (hA : Ω.lookupAbs? aid = some A) (huniq : Ω.UniqueAbsAt aid)
    (hner : A.isErased tps θ = false) (vals' : List GVal) :
    ErasedAbsEmptyVals tps θ (Ω.updateAbsVals aid vals') := by
  intro B hB hBe
  simp only [GState.updateAbsVals, List.mem_map] at hB
  rcases hB with ⟨C, hC, rfl⟩
  by_cases hcid : C.absId == aid
  · have hCeq : C = A := eq_of_find?_eq_some_of_uniqueAbsAt huniq hA hC hcid
    subst hCeq
    have hCe : C.isErased tps θ = true := by simpa [GRegionAbs.isErased, hcid] using hBe
    rw [hner] at hCe; cases hCe
  · have hcf : (C.absId == aid) = false := Bool.eq_false_iff.mpr hcid
    have hCe : C.isErased tps θ = true := by simpa [hcf] using hBe
    simpa [hcf] using her C hC hCe

theorem substGValWith_containsBorrowMut_imp (expandRefMut : Bool)
    (loanOf : LLBCSharp.SymId → LLBC.Loan) (θ : TySubst) {ℓ : LLBC.Loan}
    (hne : expandRefMut = true → ∀ σ, loanOf σ ≠ ℓ) :
    ∀ {v : GVal}, (substGValWith expandRefMut loanOf θ v).containsBorrowMut ℓ = true →
      v.containsBorrowMut ℓ = true := by
  intro v h
  induction v with
  | lit l => cases l <;> simp [substGValWith, LLBCSharp.toSymbolicLit, LLBCSharp.Val.containsBorrowMut] at h
  | unit | bot _ | ignored _ | sym _ _ | loanMut _ _ | borrowShr _ _ | resBorrowMut _ _ =>
    simp [substGValWith, LLBCSharp.Val.containsBorrowMut] at h
  | borrowMut ℓ' w ih =>
    simp only [substGValWith, LLBCSharp.Val.containsBorrowMut, Bool.or_eq_true] at h
    simp only [GVal.containsBorrowMut, Bool.or_eq_true]
    exact h.elim Or.inl (Or.inr ∘ ih)
  | loanShr _ w ih | left w _ ih | right _ w ih =>
    simp only [substGValWith, LLBCSharp.Val.containsBorrowMut] at h
    exact ih h
  | pair v₀ v₁ ih₀ ih₁ =>
    simp only [substGValWith, LLBCSharp.Val.containsBorrowMut, Bool.or_eq_true] at h
    simp only [GVal.containsBorrowMut, Bool.or_eq_true]
    exact h.elim (Or.inl ∘ ih₀) (Or.inr ∘ ih₁)
  | symB σ τ =>
    dsimp only [substGValWith] at h
    cases he : expandRefMut
    · rw [he] at h
      simp only [Bool.false_eq_true, ↓reduceIte] at h
      split at h <;> simp [LLBCSharp.Val.containsBorrowMut] at h
    · rw [he] at h
      simp only [↓reduceIte] at h
      cases hτ : substGTySym θ τ <;> rw [hτ] at h <;> dsimp only [] at h
      all_goals
        split at h
        · simp only [LLBCSharp.Val.containsBorrowMut] at h
          first
          | cases h
          | (have heq : ℓ = loanOf σ := by simpa using h
             exact False.elim (hne he σ heq.symm))
        · simp [LLBCSharp.Val.containsBorrowMut] at h

private theorem mem_of_list_lookup {α β : Type} [BEq α] [LawfulBEq α] {k : α} {v : β} :
    ∀ {xs : List (α × β)}, xs.lookup k = some v → (k, v) ∈ xs
  | [], h => by cases h
  | (a, b) :: xs, h => by
    dsimp only [List.lookup] at h
    cases hka : k == a
    · rw [hka] at h; exact List.mem_cons_of_mem _ (mem_of_list_lookup h)
    · rw [hka] at h; injection h with hb; subst hb
      rw [beq_iff_eq.mp hka]; exact List.mem_cons_self

theorem substGStateWith_not_containsBorrowMut (expandRefMut : Bool)
    (loanOf : LLBCSharp.SymId → LLBC.Loan) (tps : List TyParamDecl) (θ : TySubst)
    {Ω : GState} {ℓ : LLBC.Loan}
    (hne : expandRefMut = true → ∀ σ, loanOf σ ≠ ℓ)
    (hno : Ω.containsBorrowMut ℓ = false) :
    ¬ (substGStateWith expandRefMut loanOf tps θ Ω).containsBorrowMut ℓ := by
  intro hc
  have h1 : Ω.containsBorrowMut ℓ = true := by
    simp only [GState.containsBorrowMut, Bool.or_eq_true, List.any_eq_true]
    rcases hc with ⟨id, v, hid, hv⟩ | ⟨Ac, hAc, hbor⟩
    · rw [substGStateWith_lookupIdent?] at hid
      cases hl : Ω.lookupIdent? id with
      | none => rw [hl] at hid; cases hid
      | some vg =>
        rw [hl] at hid
        simp only [Option.map_some, Option.some.injEq] at hid
        subst hid
        exact Or.inl ⟨(id, vg), mem_of_list_lookup hl,
          substGValWith_containsBorrowMut_imp expandRefMut loanOf θ hne hv⟩
    · simp only [substGStateWith, List.mem_filterMap] at hAc
      obtain ⟨A, hA, hsub⟩ := hAc
      dsimp only [substGRegionAbsWith?] at hsub
      split at hsub
      · cases hsub
      · cases hsub
        simp only [LLBCSharp.RegionAbs.containsBorrowMut, List.any_eq_true] at hbor
        obtain ⟨v, hv_mem, hv_bor⟩ := hbor
        rw [List.mem_append] at hv_mem
        rcases hv_mem with hv_map | hv_extra
        · obtain ⟨vg, hvg, rfl⟩ := List.mem_map.mp hv_map
          exact Or.inr ⟨A, hA, List.any_eq_true.mpr ⟨vg, hvg,
            substGValWith_containsBorrowMut_imp expandRefMut loanOf θ hne hv_bor⟩⟩
        · cases he : expandRefMut
          · rw [he] at hv_extra; cases hv_extra
          · rw [he] at hv_extra
            simp only [↓reduceIte, List.mem_filterMap] at hv_extra
            obtain ⟨p, _, hp_ex⟩ := hv_extra
            cases p with
            | projLoans σ τ R =>
              dsimp only [] at hp_ex
              cases hτ : substGTySym θ τ <;> rw [hτ] at hp_ex <;> try cases hp_ex
              dsimp only [] at hp_ex
              split at hp_ex
              · injection hp_ex with hv_eq; subst hv_eq; cases hv_bor
              · cases hp_ex
            | projBorrows σ τ R =>
              dsimp only [] at hp_ex
              cases hτ : substGTySym θ τ <;> rw [hτ] at hp_ex <;> try cases hp_ex
              dsimp only [] at hp_ex
              split at hp_ex
              · injection hp_ex with hv_eq; subst hv_eq
                have heq : ℓ = loanOf σ := by
                  simpa [LLBCSharp.Val.containsBorrowMut] using hv_bor
                exact False.elim (hne he σ heq.symm)
              · cases hp_ex
            | pendingProjLoans _ _ _ | pendingProjBorrows _ _ _ => cases hp_ex
  rw [hno] at h1; cases h1

/-! ## Section 2: `CopyValGen`, `SharedLoanStepGen`, `EvalOpGen`, `EvalRvalGen`, `EvalArgsGen` -/

theorem copyValGen_substWith (expandRefMut : Bool) (loanOf : LLBCSharp.SymId → LLBC.Loan)
    {tps : List TyParamDecl} {fnRegs : List LLBC.RegionVar} {θ : TySubst}
    (hval : ValidTySubst tps fnRegs θ) {Ω : GState} :
    ∀ {v v' : GVal}, CopyValGen tps Ω v v' →
      LLBCSharp.CopyVal .llbcSharp (substGStateWith expandRefMut loanOf tps θ Ω)
        (substGValWith expandRefMut loanOf θ v) (substGValWith expandRefMut loanOf θ v')
  | _, _, .scalar l => by
    cases l <;> exact LLBCSharp.CopyVal.scalar _
  | _, _, .unit => LLBCSharp.CopyVal.scalar .unit
  | _, _, .sharedBorrow ℓ τ => LLBCSharp.CopyVal.sharedBorrow ℓ (substGTySym θ τ)
  | _, _, .sharedLoan hc =>
    LLBCSharp.CopyVal.sharedLoan (copyValGen_substWith expandRefMut loanOf hval hc)
  | _, _, .sumLeft hc =>
    LLBCSharp.CopyVal.sumLeft (copyValGen_substWith expandRefMut loanOf hval hc)
  | _, _, .sumRight hc =>
    LLBCSharp.CopyVal.sumRight (copyValGen_substWith expandRefMut loanOf hval hc)
  | _, _, .pair h₀ h₁ hdisj =>
    LLBCSharp.CopyVal.pair
      (copyValGen_substWith expandRefMut loanOf hval h₀)
      (copyValGen_substWith expandRefMut loanOf hval h₁)
      (fun σ hσ => by
        rw [substGValWith_containsSym] at hσ ⊢
        exact hdisj σ hσ)
  | _, _, .sym hfresh hcopy =>
    LLBCSharp.CopyVal.sym (Or.inr rfl)
      (substGStateWith_freshSym expandRefMut loanOf tps θ hfresh)
      (substGTySym_isCopy_of_isCopyOf hval hcopy)

theorem sharedLoanStepGen_substWith (expandRefMut : Bool) (loanOf : LLBCSharp.SymId → LLBC.Loan)
    (tps : List TyParamDecl) (θ : TySubst) {Ω : GState} {v v' : GVal} {ℓ : LLBC.Loan}
    (hne : expandRefMut = true → ∀ σ, loanOf σ ≠ ℓ)
    (hs : SharedLoanStepGen Ω v v' ℓ) :
    LLBCSharp.SharedLoanStep (substGStateWith expandRefMut loanOf tps θ Ω)
      (substGValWith expandRefMut loanOf θ v) (substGValWith expandRefMut loanOf θ v') ℓ := by
  cases hs with
  | reuse heq =>
    subst heq
    exact Or.inl ⟨_, rfl, rfl⟩
  | fresh hnot hfresh =>
    exact Or.inr
      ⟨substGValWith_ne_loanShr expandRefMut loanOf θ hnot,
       substGStateWith_freshLoan expandRefMut loanOf tps θ hne hfresh, rfl⟩

theorem evalOpGen_erasedAbsEmptyVals (tps : List TyParamDecl) (θ : TySubst) :
    ∀ {Ω Ω' : GState} {op : GOperand} {v : GVal},
      ErasedAbsEmptyVals tps θ Ω → EvalOpGen tps Ω op v Ω' → ErasedAbsEmptyVals tps θ Ω'
  | _, _, _, _, her, .move _ hres _ _ hupd _ =>
    erasedAbsEmptyVals_updateHole? tps θ her
      (GHole.uniqueAbsIn_of_insideAbs_false _ (resolvePlaceGen_insideAbs_false_of_ne_imm hres (by decide)))
      hupd
  | _, _, _, _, her, .copy _ _ | _, _, _, _, her, .const _ | _, _, _, _, her, .unit => her
  | _, _, _, _, her, .sumLeft he | _, _, _, _, her, .sumRight he =>
    evalOpGen_erasedAbsEmptyVals tps θ her he
  | _, _, _, _, her, .pair h₀ h₁ _ =>
    evalOpGen_erasedAbsEmptyVals tps θ (evalOpGen_erasedAbsEmptyVals tps θ her h₀) h₁

theorem evalOpGen_substWith (expandRefMut : Bool) (loanOf : LLBCSharp.SymId → LLBC.Loan)
    {tps : List TyParamDecl} {fnRegs : List LLBC.RegionVar} {θ : TySubst}
    (hval : ValidTySubst tps fnRegs θ) :
    ∀ {Ω Ω' : GState} {op : GOperand} {v : GVal},
      ErasedAbsEmptyVals tps θ Ω → EvalOpGen tps Ω op v Ω' →
      LLBCSharp.EvalOp .llbcSharp (substGStateWith expandRefMut loanOf tps θ Ω)
        (substGOperandSym θ op) (substGValWith expandRefMut loanOf θ v)
        (substGStateWith expandRefMut loanOf tps θ Ω')
  | Ω, Ω', .move p, _, her, .move hnoTvar hres hlook hvalid hupd hsize => by
    have huniq := GHole.uniqueAbsIn_of_insideAbs_false Ω
      (resolvePlaceGen_insideAbs_false_of_ne_imm hres (by decide))
    have hbot : substGValWith expandRefMut loanOf θ (.bot p.ty) = .bot (substGPlaceSym θ p).ty := by
      simp [substGValWith, substGPlaceSym_ty θ hnoTvar]
    have hupdc := substGStateWith_updateHole? expandRefMut loanOf tps θ her huniq hupd
    rw [hbot] at hupdc
    refine LLBCSharp.EvalOp.move
      (resolvePlaceGen_substWith expandRefMut loanOf tps θ her hres)
      (substGStateWith_lookupHole? expandRefMut loanOf tps θ her hlook)
      (substGValWith_canMove expandRefMut loanOf θ hvalid)
      hupdc ?_
    rw [substGPlaceSym_ty θ hnoTvar]
    exact substGValWith_sizeof_of_sizeEq expandRefMut loanOf θ (sizeEqBool_sound hsize)
  | _, _, _, _, her, .copy hread hcopy =>
    LLBCSharp.EvalOp.copy
      (readPlaceGen_substWith expandRefMut loanOf tps θ her hread)
      (copyValGen_substWith expandRefMut loanOf hval hcopy)
  | _, _, _, _, _, .const l => by
    cases l <;> exact LLBCSharp.EvalOp.const _
  | _, _, _, _, _, .unit => LLBCSharp.EvalOp.const .unit
  | _, _, _, _, her, .sumLeft he =>
    LLBCSharp.EvalOp.sumLeft (evalOpGen_substWith expandRefMut loanOf hval her he)
  | _, _, _, _, her, .sumRight he =>
    LLBCSharp.EvalOp.sumRight (evalOpGen_substWith expandRefMut loanOf hval her he)
  | _, _, _, _, her, .pair h₀ h₁ hdisj => by
    have h₀' := evalOpGen_substWith expandRefMut loanOf hval her h₀
    have her₁ := evalOpGen_erasedAbsEmptyVals tps θ her h₀
    have h₁' := evalOpGen_substWith expandRefMut loanOf hval her₁ h₁
    refine LLBCSharp.EvalOp.pair h₀' h₁' (fun σ hσ hmem => ?_)
    rw [substGValWith_containsSym] at hσ ⊢
    refine hdisj σ hσ (fun id w hlook => ?_)
    have hlookc := hmem id (substGValWith expandRefMut loanOf θ w)
    rw [substGStateWith_lookupIdent?, hlook, Option.map_some] at hlookc
    simpa [substGValWith_containsSym] using hlookc rfl

/-- Fresh-loan disjointness wrt `loanOf` when `expandRefMut = true`. -/
def EvalRvalGen.freshLoansDisj {tps : List TyParamDecl} (loanOf : LLBCSharp.SymId → LLBC.Loan) :
    ∀ {Ω Ω' : GState} {rv : GRval} {v : GVal}, EvalRvalGen tps Ω rv v Ω' → Prop
  | _, _, _, _, .mutBorrow (ℓ := ℓ) _ _ _ _ _ _ _ _ => ∀ σ, loanOf σ ≠ ℓ
  | _, _, _, _, .sharedBorrow (ℓ := ℓ) _ _ _ _ _ _ _ => ∀ σ, loanOf σ ≠ ℓ
  | _, _, _, _, .reservedBorrow (ℓ := ℓ) _ _ _ _ _ _ => ∀ σ, loanOf σ ≠ ℓ
  | _, _, _, _, _ => True

/-- Exact-type preservation side-condition for `sharedBorrow`/`reservedBorrow` when `expandRefMut = true`
    (identically `True` when `expandRefMut = false`). -/
def EvalRvalGen.exactTyForExpand {tps : List TyParamDecl} (expandRefMut : Bool) (θ : TySubst) :
    ∀ {Ω Ω' : GState} {rv : GRval} {v : GVal}, EvalRvalGen tps Ω rv v Ω' → Prop
  | _, _, _, _, .sharedBorrow (v := v) _ _ _ _ _ _ _ =>
    expandRefMut = true → v.preservesExactTy true θ = true
  | _, _, _, _, .reservedBorrow (v := v) _ _ _ _ _ _ =>
    expandRefMut = true → v.preservesExactTy true θ = true
  | _, _, _, _, _ => True

theorem evalRvalGen_erasedAbsEmptyVals (tps : List TyParamDecl) (θ : TySubst) :
    ∀ {Ω Ω' : GState} {rv : GRval} {v : GVal},
      ErasedAbsEmptyVals tps θ Ω → EvalRvalGen tps Ω rv v Ω' → ErasedAbsEmptyVals tps θ Ω'
  | _, _, _, _, her, .op he => evalOpGen_erasedAbsEmptyVals tps θ her he
  | _, _, _, _, her, .mutBorrow _ hres _ _ _ hupd _ _ =>
    erasedAbsEmptyVals_updateHole? tps θ her
      (GHole.uniqueAbsIn_of_insideAbs_false _ (resolvePlaceGen_insideAbs_false_of_ne_imm hres (by decide)))
      hupd
  | _, _, _, _, her, .sharedBorrow _ _ _ _ _ hupd huniq =>
    erasedAbsEmptyVals_updateHole? tps θ her huniq hupd
  | _, _, _, _, her, .reservedBorrow _ hres _ _ _ hupd =>
    erasedAbsEmptyVals_updateHole? tps θ her
      (GHole.uniqueAbsIn_of_insideAbs_false _ (resolvePlaceGen_insideAbs_false_of_ne_imm hres (by decide)))
      hupd
  | _, _, _, _, her, .unOpNeg he | _, _, _, _, her, .unOpNot he =>
    evalOpGen_erasedAbsEmptyVals tps θ her he
  | _, _, _, _, her, .binOpAdd h₀ h₁ | _, _, _, _, her, .binOpSub h₀ h₁
  | _, _, _, _, her, .binOpMul h₀ h₁ | _, _, _, _, her, .binOpLe h₀ h₁
  | _, _, _, _, her, .binOpEq h₀ h₁ =>
    evalOpGen_erasedAbsEmptyVals tps θ (evalOpGen_erasedAbsEmptyVals tps θ her h₀) h₁

theorem evalRvalGen_substWith (expandRefMut : Bool) (loanOf : LLBCSharp.SymId → LLBC.Loan)
    {tps : List TyParamDecl} {fnRegs : List LLBC.RegionVar} {θ : TySubst}
    (hval : ValidTySubst tps fnRegs θ)
    {Ω Ω' : GState} {rv : GRval} {v : GVal} (her : ErasedAbsEmptyVals tps θ Ω)
    (hr : EvalRvalGen tps Ω rv v Ω')
    (hf : expandRefMut = true → hr.freshLoansDisj loanOf)
    (hty : hr.exactTyForExpand expandRefMut θ) :
    LLBCSharp.EvalRval .llbcSharp (substGStateWith expandRefMut loanOf tps θ Ω)
      (substGRvalSym θ rv) (substGValWith expandRefMut loanOf θ v)
      (substGStateWith expandRefMut loanOf tps θ Ω') := by
  cases hr with
  | op he =>
    exact LLBCSharp.EvalRval.op (evalOpGen_substWith expandRefMut loanOf hval her he)
  | mutBorrow _ hres hlook hvalid hfresh hupd hsize htyEq =>
    have huniq := GHole.uniqueAbsIn_of_insideAbs_false Ω
      (resolvePlaceGen_insideAbs_false_of_ne_imm hres (by decide))
    exact LLBCSharp.EvalRval.mutBorrow
      (resolvePlaceGen_substWith expandRefMut loanOf tps θ her hres)
      (substGStateWith_lookupHole? expandRefMut loanOf tps θ her hlook)
      (substGValWith_canTakeMutBor' expandRefMut loanOf θ hvalid)
      (substGStateWith_freshLoan expandRefMut loanOf tps θ hf hfresh)
      (substGStateWith_updateHole? expandRefMut loanOf tps θ her huniq hupd)
      (substGValWith_sizeof_of_sizeEq expandRefMut loanOf θ (sizeEqBool_sound hsize))
      (LLBCSharp.EqUpToRegions.trans (substGValWith_ty expandRefMut loanOf θ _)
        (eqUpToRegions_substGTySym_of_eqUpToRegions htyEq θ))
  | sharedBorrow _ hres hlook hvalid hloan hupd huniq =>
    dsimp only [substGValWith]
    cases expandRefMut
    · rw [← substGValWith_ty_eq false loanOf θ _ (GVal.preservesExactTy_of_false θ _)]
      exact LLBCSharp.EvalRval.sharedBorrow
        (resolvePlaceGen_substWith false loanOf tps θ her hres)
        (substGStateWith_lookupHole? false loanOf tps θ her hlook)
        (substGValWith_canTakeImmBor false loanOf θ hvalid)
        (sharedLoanStepGen_substWith false loanOf tps θ (fun h => by cases h) hloan)
        (substGStateWith_updateHole? false loanOf tps θ her huniq hupd)
        (substGStateWith_uniqueAbsIn false loanOf tps θ
          (resolvePlaceGen_isRootedClean hres) huniq)
    · rw [← substGValWith_ty_eq true loanOf θ _ (hty rfl)]
      exact LLBCSharp.EvalRval.sharedBorrow
        (resolvePlaceGen_substWith true loanOf tps θ her hres)
        (substGStateWith_lookupHole? true loanOf tps θ her hlook)
        (substGValWith_canTakeImmBor true loanOf θ hvalid)
        (sharedLoanStepGen_substWith true loanOf tps θ hf hloan)
        (substGStateWith_updateHole? true loanOf tps θ her huniq hupd)
        (substGStateWith_uniqueAbsIn true loanOf tps θ
          (resolvePlaceGen_isRootedClean hres) huniq)
  | reservedBorrow _ hres hlook hvalid hloan hupd =>
    dsimp only [substGValWith]
    have huniq := GHole.uniqueAbsIn_of_insideAbs_false Ω
      (resolvePlaceGen_insideAbs_false_of_ne_imm hres (by decide))
    cases expandRefMut
    · rw [← substGValWith_ty_eq false loanOf θ _ (GVal.preservesExactTy_of_false θ _)]
      exact LLBCSharp.EvalRval.reservedBorrow
        (resolvePlaceGen_substWith false loanOf tps θ her hres)
        (substGStateWith_lookupHole? false loanOf tps θ her hlook)
        (substGValWith_canTakeImmBor false loanOf θ hvalid)
        (sharedLoanStepGen_substWith false loanOf tps θ (fun h => by cases h) hloan)
        (substGStateWith_updateHole? false loanOf tps θ her huniq hupd)
    · rw [← substGValWith_ty_eq true loanOf θ _ (hty rfl)]
      exact LLBCSharp.EvalRval.reservedBorrow
        (resolvePlaceGen_substWith true loanOf tps θ her hres)
        (substGStateWith_lookupHole? true loanOf tps θ her hlook)
        (substGValWith_canTakeImmBor true loanOf θ hvalid)
        (sharedLoanStepGen_substWith true loanOf tps θ hf hloan)
        (substGStateWith_updateHole? true loanOf tps θ her huniq hupd)
  | unOpNeg he =>
    exact LLBCSharp.EvalRval.unOpNeg (evalOpGen_substWith expandRefMut loanOf hval her he)
  | unOpNot he =>
    exact LLBCSharp.EvalRval.unOpNot (evalOpGen_substWith expandRefMut loanOf hval her he)
  | binOpAdd h₀ h₁ =>
    exact LLBCSharp.EvalRval.binOpAdd
      (evalOpGen_substWith expandRefMut loanOf hval her h₀)
      (evalOpGen_substWith expandRefMut loanOf hval (evalOpGen_erasedAbsEmptyVals tps θ her h₀) h₁)
  | binOpSub h₀ h₁ =>
    exact LLBCSharp.EvalRval.binOpSub
      (evalOpGen_substWith expandRefMut loanOf hval her h₀)
      (evalOpGen_substWith expandRefMut loanOf hval (evalOpGen_erasedAbsEmptyVals tps θ her h₀) h₁)
  | binOpMul h₀ h₁ =>
    exact LLBCSharp.EvalRval.binOpMul
      (evalOpGen_substWith expandRefMut loanOf hval her h₀)
      (evalOpGen_substWith expandRefMut loanOf hval (evalOpGen_erasedAbsEmptyVals tps θ her h₀) h₁)
  | binOpLe h₀ h₁ =>
    exact LLBCSharp.EvalRval.binOpLe
      (evalOpGen_substWith expandRefMut loanOf hval her h₀)
      (evalOpGen_substWith expandRefMut loanOf hval (evalOpGen_erasedAbsEmptyVals tps θ her h₀) h₁)
  | binOpEq h₀ h₁ =>
    exact LLBCSharp.EvalRval.binOpEq
      (evalOpGen_substWith expandRefMut loanOf hval her h₀)
      (evalOpGen_substWith expandRefMut loanOf hval (evalOpGen_erasedAbsEmptyVals tps θ her h₀) h₁)

theorem evalRvalGen_subst {tps : List TyParamDecl} {fnRegs : List LLBC.RegionVar} {θ : TySubst}
    (hval : ValidTySubst tps fnRegs θ) {Ω Ω' : GState} {rv : GRval} {v : GVal}
    (her : ErasedAbsEmptyVals tps θ Ω) (hr : EvalRvalGen tps Ω rv v Ω') :
    LLBCSharp.EvalRval .llbcSharp (substGState tps θ Ω) (substGRvalSym θ rv)
      (substGVal θ v) (substGState tps θ Ω') :=
  evalRvalGen_substWith false (fun _ => 0) hval her hr
    (fun h => by cases h) (by cases hr <;> simp [EvalRvalGen.exactTyForExpand])

theorem evalArgsGen_erasedAbsEmptyVals (tps : List TyParamDecl) (θ : TySubst) :
    ∀ {Ω Ω' : GState} {ops : List GOperand} {vs : List GVal},
      ErasedAbsEmptyVals tps θ Ω → EvalArgsGen tps Ω ops vs Ω' → ErasedAbsEmptyVals tps θ Ω'
  | _, _, _, _, her, .nil _ => her
  | _, _, _, _, her, .cons hhead htail =>
    evalArgsGen_erasedAbsEmptyVals tps θ (evalOpGen_erasedAbsEmptyVals tps θ her hhead) htail

theorem evalArgsGen_substWith (expandRefMut : Bool) (loanOf : LLBCSharp.SymId → LLBC.Loan)
    {tps : List TyParamDecl} {fnRegs : List LLBC.RegionVar} {θ : TySubst}
    (hval : ValidTySubst tps fnRegs θ) :
    ∀ {Ω Ω' : GState} {ops : List GOperand} {vs : List GVal},
      ErasedAbsEmptyVals tps θ Ω → EvalArgsGen tps Ω ops vs Ω' →
      LLBCSharp.EvalArgs .llbcSharp (substGStateWith expandRefMut loanOf tps θ Ω)
        (ops.map (substGOperandSym θ)) (vs.map (substGValWith expandRefMut loanOf θ))
        (substGStateWith expandRefMut loanOf tps θ Ω')
  | _, _, _, _, _, .nil _ => LLBCSharp.EvalArgs.nil _
  | _, _, _, _, her, .cons hhead htail =>
    LLBCSharp.EvalArgs.cons
      (evalOpGen_substWith expandRefMut loanOf hval her hhead)
      (evalArgsGen_substWith expandRefMut loanOf hval
        (evalOpGen_erasedAbsEmptyVals tps θ her hhead) htail)

/-! ## Section 3: `ReleaseAbsValsGen` → `ReleaseAbsValsI` & `ReleaseAbsValsNestedI` -/

theorem substGAbsProj?_resolvePendingLoan_uncond (tps : List TyParamDecl) (θ : TySubst)
    (ℓ : LLBC.Loan) (σ_new : LLBCSharp.SymId) (p : GAbsProj) :
    substGAbsProj? tps θ (p.resolvePendingLoan ℓ σ_new) =
      (substGAbsProj? tps θ p).map (LLBCSharp.AbsProj.resolvePendingLoan ℓ σ_new) := by
  cases p with
  | projLoans _ _ _ | projBorrows _ _ _ | pendingProjBorrows _ _ _ =>
    dsimp only [GAbsProj.resolvePendingLoan, substGAbsProj?]
    split <;> rfl
  | pendingProjLoans ℓ' τ R =>
    dsimp only [GAbsProj.resolvePendingLoan]
    by_cases hℓ : ℓ' == ℓ
    · simp only [hℓ, ↓reduceIte, substGAbsProj?]
      split <;> simp [LLBCSharp.AbsProj.resolvePendingLoan, hℓ]
    · simp only [hℓ, Bool.false_eq_true, ↓reduceIte, substGAbsProj?]
      split <;> simp [LLBCSharp.AbsProj.resolvePendingLoan, hℓ]

private theorem keptIds_resolvePendingLoanProjs (tps : List TyParamDecl) (θ : TySubst)
    (ℓ : LLBC.Loan) (σ_new : LLBCSharp.SymId) (xs : List GRegionAbs) :
    ((xs.map (fun B => { B with projs := B.projs.map (GAbsProj.resolvePendingLoan ℓ σ_new) })).filter
      (fun B => !B.isErased tps θ)).map GRegionAbs.absId =
    (xs.filter (fun B => !B.isErased tps θ)).map GRegionAbs.absId := by
  induction xs with
  | nil => rfl
  | cons B Bs ih =>
    have he : ({ B with projs := B.projs.map (GAbsProj.resolvePendingLoan ℓ σ_new) } : GRegionAbs).isErased tps θ =
        B.isErased tps θ := rfl
    simp only [List.map_cons, List.filter_cons, he]
    cases B.isErased tps θ <;> simp [ih]

private theorem filterMap_substGAbsProj?_resolvePendingLoan_uncond (tps : List TyParamDecl) (θ : TySubst)
    (ℓ : LLBC.Loan) (σ_new : LLBCSharp.SymId) (ps : List GAbsProj) :
    (ps.map (GAbsProj.resolvePendingLoan ℓ σ_new)).filterMap (substGAbsProj? tps θ) =
      (ps.filterMap (substGAbsProj? tps θ)).map (LLBCSharp.AbsProj.resolvePendingLoan ℓ σ_new) := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    simp only [List.map_cons, List.filterMap_cons, substGAbsProj?_resolvePendingLoan_uncond]
    cases substGAbsProj? tps θ p <;> simp [ih]

private theorem filterMap_substGAbsProj?_resolvePendingLoan_of_erasedRegs (tps : List TyParamDecl) (θ : TySubst)
    (ℓ : LLBC.Loan) (σ_new : LLBCSharp.SymId) (ps : List GAbsProj)
    (hpend : ∀ τ R, GAbsProj.pendingProjLoans ℓ τ R ∈ ps → (R.flatMap (mapRegion tps θ)).isEmpty = true) :
    (ps.map (GAbsProj.resolvePendingLoan ℓ σ_new)).filterMap (substGAbsProj? tps θ) =
      ps.filterMap (substGAbsProj? tps θ) := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    have ih' := ih (fun τ R hmem => hpend τ R (List.mem_cons_of_mem p hmem))
    simp only [List.map_cons, List.filterMap_cons]
    cases hp : p with
    | pendingProjLoans ℓ' τ R =>
      by_cases hℓ : ℓ' == ℓ
      · have hℓeq : ℓ' = ℓ := beq_iff_eq.mp hℓ
        subst hℓeq
        have hempty := hpend τ R (hp ▸ List.mem_cons_self)
        simp [GAbsProj.resolvePendingLoan, substGAbsProj?, hempty, ih']
      · simp [GAbsProj.resolvePendingLoan, substGAbsProj?, hℓ, ih']
    | projLoans _ _ _ | projBorrows _ _ _ | pendingProjBorrows _ _ _ =>
      simp [GAbsProj.resolvePendingLoan, substGAbsProj?, ih']

theorem substGState_resolvePendingLoanProjs_uncond (tps : List TyParamDecl) (θ : TySubst)
    (Ω : GState) (ℓ : LLBC.Loan) (σ_new : LLBCSharp.SymId) :
    substGState tps θ (Ω.resolvePendingLoanProjs ℓ σ_new) =
      (substGState tps θ Ω).resolvePendingLoanProjs ℓ σ_new := by
  apply LLBCSharp.State.ext
  · intro id; rfl
  · dsimp only [substGState, substGStateWith, GState.resolvePendingLoanProjs,
      LLBCSharp.State.resolvePendingLoanProjs]
    rw [keptIds_resolvePendingLoanProjs]
    generalize ((Ω.abs.filter (fun B => !B.isErased tps θ)).map GRegionAbs.absId) = keptIds
    induction Ω.abs with
    | nil => rfl
    | cons B Bs ih =>
      simp only [List.map_cons, List.filterMap_cons]
      have he : ({ B with projs := B.projs.map (GAbsProj.resolvePendingLoan ℓ σ_new) } : GRegionAbs).isErased tps θ =
          B.isErased tps θ := rfl
      cases hBe : B.isErased tps θ
      · simp only [substGRegionAbsWith?, he, hBe, Bool.false_eq_true, ↓reduceIte,
          List.map_cons, List.append_nil]
        rw [filterMap_substGAbsProj?_resolvePendingLoan_uncond, ih]
      · simp only [substGRegionAbsWith?, he, hBe, ↓reduceIte]
        exact ih

theorem substGState_resolvePendingLoanProjs_of_erasedRegs (tps : List TyParamDecl) (θ : TySubst)
    {Ω : GState} {ℓ : LLBC.Loan} {σ_new : LLBCSharp.SymId}
    (hpend : ∀ B ∈ Ω.abs, ∀ τ R, GAbsProj.pendingProjLoans ℓ τ R ∈ B.projs →
      (R.flatMap (mapRegion tps θ)).isEmpty = true) :
    substGState tps θ (Ω.resolvePendingLoanProjs ℓ σ_new) = substGState tps θ Ω := by
  apply LLBCSharp.State.ext
  · intro id; rfl
  · dsimp only [substGState, substGStateWith, GState.resolvePendingLoanProjs]
    rw [keptIds_resolvePendingLoanProjs]
    generalize ((Ω.abs.filter (fun B => !B.isErased tps θ)).map GRegionAbs.absId) = keptIds
    rcases Ω with ⟨env, abs, nl, ns, na⟩
    dsimp only at hpend ⊢
    revert hpend
    induction abs with
    | nil => intro _; rfl
    | cons B Bs ih =>
      intro hpend
      have ih' := ih (fun C hC => hpend C (List.mem_cons_of_mem B hC))
      simp only [List.map_cons, List.filterMap_cons]
      have he : ({ B with projs := B.projs.map (GAbsProj.resolvePendingLoan ℓ σ_new) } : GRegionAbs).isErased tps θ =
          B.isErased tps θ := rfl
      cases hBe : B.isErased tps θ
      · simp only [substGRegionAbsWith?, he, hBe, Bool.false_eq_true, ↓reduceIte,
          List.append_nil]
        rw [filterMap_substGAbsProj?_resolvePendingLoan_of_erasedRegs tps θ ℓ σ_new B.projs
          (hpend B List.mem_cons_self), ih']
      · simp only [substGRegionAbsWith?, he, hBe, ↓reduceIte]
        exact ih'

theorem erasedAbsEmptyVals_releaseAbsValsGen (tps : List TyParamDecl) (θ : TySubst) :
    ∀ {Ω Ω' : GState} {vs : List GVal} {rels : List (LLBCSharp.Unnamed × GVal)},
      ErasedAbsEmptyVals tps θ Ω → ReleaseAbsValsGen tps Ω vs Ω' rels → ErasedAbsEmptyVals tps θ Ω'
  | _, _, _, _, her, .nil _ => her
  | _, _, _, _, her, .plain _ hrest => erasedAbsEmptyVals_releaseAbsValsGen tps θ her hrest
  | _, _, _, _, her, .sharedBorrow _ hrest =>
    erasedAbsEmptyVals_releaseAbsValsGen tps θ (erasedAbsEmptyVals_setIdent tps θ her _ _) hrest
  | _, _, _, _, her, .mutBorrow _ _ _ _ _ _ _ hrest =>
    erasedAbsEmptyVals_releaseAbsValsGen tps θ (erasedAbsEmptyVals_setIdent tps θ her _ _) hrest
  | _, _, _, _, her, .mutBorrowPending _ _ _ _ _ _ hrest =>
    erasedAbsEmptyVals_releaseAbsValsGen tps θ
      (erasedAbsEmptyVals_resolvePendingLoanProjs tps θ (erasedAbsEmptyVals_setIdent tps θ her _ _) _ _)
      hrest

/-- `ReleaseAbsValsGen` does not use `.mutBorrowPending`. -/
def ReleaseAbsValsGen.noPending {tps : List TyParamDecl} :
    ∀ {Ω Ω' : GState} {vs : List GVal} {rels : List (LLBCSharp.Unnamed × GVal)},
      ReleaseAbsValsGen tps Ω vs Ω' rels → Prop
  | _, _, _, _, .nil _ => True
  | _, _, _, _, .plain _ hrest => hrest.noPending
  | _, _, _, _, .sharedBorrow _ hrest => hrest.noPending
  | _, _, _, _, .mutBorrow _ _ _ _ _ _ _ hrest => hrest.noPending
  | _, _, _, _, .mutBorrowPending _ _ _ _ _ _ _ => False

theorem releaseAbsValsGen_substWith (expandRefMut : Bool) (loanOf : LLBCSharp.SymId → LLBC.Loan)
    {tps : List TyParamDecl} {fnRegs : List LLBC.RegionVar} {θ : TySubst}
    (hval : ValidTySubst tps fnRegs θ) :
    ∀ {Ω Ω' : GState} {vs : List GVal} {rels : List (LLBCSharp.Unnamed × GVal)}
      (h : ReleaseAbsValsGen tps Ω vs Ω' rels),
      h.noPending →
      ∃ pairs shrPairs,
        ReleaseAbsValsI (substGStateWith expandRefMut loanOf tps θ Ω)
          (vs.map (substGValWith expandRefMut loanOf θ))
          (substGStateWith expandRefMut loanOf tps θ Ω')
          pairs shrPairs
  | _, _, _, _, .nil _, _ => ⟨[], [], LLBCSharp.ReleaseAbsValsI.nil _⟩
  | _, _, _, _, .plain hplain hrest, hnp => by
    obtain ⟨pairs, shrPairs, hrest'⟩ := releaseAbsValsGen_substWith expandRefMut loanOf hval hrest hnp
    exact ⟨pairs, shrPairs, LLBCSharp.ReleaseAbsValsI.plain
      (substGValWith_hasNoLoansOrBorrows_of_hasNoLoansOrBorrows expandRefMut loanOf θ hplain)
      hrest'⟩
  | Ω, _, _, _, .sharedBorrow (ℓ := ℓ) (τ := τ) (u := u) hfresh hrest, hnp => by
    obtain ⟨pairs, shrPairs, hrest'⟩ := releaseAbsValsGen_substWith expandRefMut loanOf hval hrest hnp
    have hfresh' : (substGStateWith expandRefMut loanOf tps θ Ω) (.unnamed u) = none := by
      simp [substGStateWith_lookupIdent?, hfresh]
    rw [substGStateWith_setIdent] at hrest'
    exact ⟨pairs, (u, ℓ, substGTySym θ τ) :: shrPairs,
      LLBCSharp.ReleaseAbsValsI.sharedBorrow hfresh' hrest'⟩
  | Ω, _, _, _, .mutBorrow (ℓ := ℓ) (v' := v') (u := u) (σ := σ) (τ := τ)
      hfreshAnon hfreshSym hnonNested hsize hty hv' hnr hrest, hnp => by
    obtain ⟨pairs, shrPairs, hrest'⟩ := releaseAbsValsGen_substWith expandRefMut loanOf hval hrest hnp
    have hfreshAnon' : (substGStateWith expandRefMut loanOf tps θ Ω) (.unnamed u) = none := by
      simp [substGStateWith_lookupIdent?, hfreshAnon]
    have hfreshSym' := substGStateWith_freshSym expandRefMut loanOf tps θ hfreshSym
    rw [substGStateWith_setIdent] at hrest'
    have hb_false := substGTySym_hasBorrows_false_of_hasBorrowsOf_false hval hnonNested
    have hty_eq := eq_of_eqUpToRegions_of_hasBorrows_false
      (LLBCSharp.EqUpToRegions.trans (substGValWith_ty expandRefMut loanOf θ v')
        (eqUpToRegions_substGTySym_of_eqUpToRegions hty θ))
      hb_false (substGTySym_noRawPtrRegions_of_gen hval τ hnr hnonNested)
    exact ⟨(u, σ, substGTySym θ τ) :: pairs, shrPairs,
      LLBCSharp.ReleaseAbsValsI.mutBorrow hfreshAnon' hfreshSym' hrest'
        (substGValWith_sizeof_of_sizeEq expandRefMut loanOf θ (sizeEqBool_sound hsize))
        hty_eq
        (substGValWith_isPlainOrIgnored_of_isPlainOrIgnored expandRefMut loanOf θ hv')
        (by simp [hb_false])⟩
  | _, _, _, _, .mutBorrowPending _ _ _ _ _ _ _, hnp => False.elim hnp

/-- Freshness condition on `.mutBorrowPending` w.r.t. an enclosing abstraction's `projs` list
    (identically `True` whenever `projs = []`). -/
def ReleaseAbsValsGen.freshForProjs (tps : List TyParamDecl) (θ : TySubst)
    (projs : List GAbsProj) :
    ∀ {Ω Ω' : GState} {vs : List GVal} {rels : List (LLBCSharp.Unnamed × GVal)},
      ReleaseAbsValsGen tps Ω vs Ω' rels → Prop
  | _, _, _, _, .nil _ => True
  | _, _, _, _, .plain _ hrest => hrest.freshForProjs tps θ projs
  | _, _, _, _, .sharedBorrow _ hrest => hrest.freshForProjs tps θ projs
  | _, _, _, _, .mutBorrow _ _ _ _ _ _ _ hrest => hrest.freshForProjs tps θ projs
  | _, _, _, _, .mutBorrowPending (σ_new := σ_new) _ _ _ _ _ _ hrest =>
    ((projs.filterMap (substGAbsProj? tps θ)).any (fun p => p.symId == σ_new)) = false ∧
    hrest.freshForProjs tps θ projs

theorem ReleaseAbsValsGen.freshForProjs_nil (tps : List TyParamDecl) (θ : TySubst) :
    ∀ {Ω Ω' : GState} {vs : List GVal} {rels : List (LLBCSharp.Unnamed × GVal)}
      (h : ReleaseAbsValsGen tps Ω vs Ω' rels),
      h.freshForProjs tps θ []
  | _, _, _, _, .nil _ => trivial
  | _, _, _, _, .plain _ hrest => hrest.freshForProjs_nil tps θ
  | _, _, _, _, .sharedBorrow _ hrest => hrest.freshForProjs_nil tps θ
  | _, _, _, _, .mutBorrow _ _ _ _ _ _ _ hrest => hrest.freshForProjs_nil tps θ
  | _, _, _, _, .mutBorrowPending _ _ _ _ _ _ hrest => by
    dsimp [ReleaseAbsValsGen.freshForProjs]
    exact ⟨rfl, hrest.freshForProjs_nil tps θ⟩

theorem releaseAbsValsGen_subst_nested {tps : List TyParamDecl} {fnRegs : List LLBC.RegionVar}
    {θ : TySubst} (hval : ValidTySubst tps fnRegs θ) (projs : List GAbsProj) :
    ∀ {Ω Ω' : GState} {vs : List GVal} {rels : List (LLBCSharp.Unnamed × GVal)}
      (h : ReleaseAbsValsGen tps Ω vs Ω' rels),
      h.freshForProjs tps θ projs →
      ∃ pairs nestedPairs shrPairs,
        ReleaseAbsValsNestedI (projs.filterMap (substGAbsProj? tps θ))
          (substGState tps θ Ω) (vs.map (substGVal θ)) (substGState tps θ Ω')
          pairs nestedPairs shrPairs
  | _, _, _, _, .nil _, _ => ⟨[], [], [], LLBCSharp.ReleaseAbsValsNestedI.nil _⟩
  | _, _, _, _, .plain hplain hrest, hfp => by
    obtain ⟨pairs, nestedPairs, shrPairs, hrest'⟩ :=
      releaseAbsValsGen_subst_nested hval projs hrest hfp
    exact ⟨pairs, nestedPairs, shrPairs, LLBCSharp.ReleaseAbsValsNestedI.plain
      (substGValWith_hasNoLoansOrBorrows_of_hasNoLoansOrBorrows false (fun _ => 0) θ hplain)
      hrest'⟩
  | Ω, _, _, _, .sharedBorrow (ℓ := ℓ) (τ := τ) (u := u) hfresh hrest, hfp => by
    obtain ⟨pairs, nestedPairs, shrPairs, hrest'⟩ :=
      releaseAbsValsGen_subst_nested hval projs hrest hfp
    have hfresh' : (substGState tps θ Ω) (.unnamed u) = none := by
      simp [substGState, substGStateWith_lookupIdent?, hfresh]
    rw [substGState, substGStateWith_setIdent] at hrest'
    exact ⟨pairs, nestedPairs, (u, ℓ, substGTySym θ τ) :: shrPairs,
      LLBCSharp.ReleaseAbsValsNestedI.sharedBorrow hfresh' hrest'⟩
  | Ω, _, _, _, .mutBorrow (ℓ := ℓ) (v' := v') (u := u) (σ := σ) (τ := τ)
      hfreshAnon hfreshSym hnonNested hsize hty hv' hnr hrest, hfp => by
    obtain ⟨pairs, nestedPairs, shrPairs, hrest'⟩ :=
      releaseAbsValsGen_subst_nested hval projs hrest hfp
    have hfreshAnon' : (substGState tps θ Ω) (.unnamed u) = none := by
      simp [substGState, substGStateWith_lookupIdent?, hfreshAnon]
    have hfreshSym' := substGStateWith_freshSym false (fun _ => 0) tps θ hfreshSym
    rw [substGState, substGStateWith_setIdent] at hrest'
    have hb_false := substGTySym_hasBorrows_false_of_hasBorrowsOf_false hval hnonNested
    have hty_eq := eq_of_eqUpToRegions_of_hasBorrows_false
      (LLBCSharp.EqUpToRegions.trans (substGValWith_ty false (fun _ => 0) θ v')
        (eqUpToRegions_substGTySym_of_eqUpToRegions hty θ))
      hb_false (substGTySym_noRawPtrRegions_of_gen hval τ hnr hnonNested)
    exact ⟨(u, σ, substGTySym θ τ) :: pairs, nestedPairs, shrPairs,
      LLBCSharp.ReleaseAbsValsNestedI.mutBorrow hfreshAnon' hfreshSym' hrest'
        (substGValWith_sizeof_of_sizeEq false (fun _ => 0) θ (sizeEqBool_sound hsize))
        hty_eq
        (substGValWith_isPlainOrIgnored_of_isPlainOrIgnored false (fun _ => 0) θ hv')
        (by simp [hb_false])⟩
  | Ω, Ω', _, _, .mutBorrowPending (ℓ := ℓ) (u := u) (σ_new := σ_new) (τ_in := τ_in)
      _ hshape hnoRef hexpBor hfreshAnon hfreshSym hrest, hfp => by
    dsimp [ReleaseAbsValsGen.freshForProjs] at hfp
    rcases hfp with ⟨hnotInProjs, hrestFP⟩
    obtain ⟨pairs, nestedPairs, shrPairs, hrest'⟩ :=
      releaseAbsValsGen_subst_nested hval projs hrest hrestFP
    have hfreshAnon' : (substGState tps θ Ω) (.unnamed u) = none := by
      simp [substGState, substGStateWith_lookupIdent?, hfreshAnon]
    have hfreshSym' := substGStateWith_freshSym false (fun _ => 0) tps θ hfreshSym
    cases hb : (substGTySym θ τ_in).hasBorrows
    · rcases hexpBor with hexp | hnoPend
      · have htr := hasExplicitBorrowsGen_imp_substGTySym θ hexp
        rw [htr] at hb; cases hb
      · have hnoPend' : ∀ B ∈ (Ω.setIdent (.unnamed u) (.borrowMut ℓ (.symB σ_new τ_in))).abs,
            ∀ τ R, GAbsProj.pendingProjLoans ℓ τ R ∉ B.projs := hnoPend
        rw [substGState, substGStateWith_resolvePendingLoanProjs_of_noPending false (fun _ => 0)
          tps θ hnoPend', substGStateWith_setIdent] at hrest'
        have hval_bm : substGValWith false (fun _ => 0) θ (.borrowMut ℓ (.symB σ_new τ_in)) =
            .borrowMut ℓ (.sym σ_new (substGTySym θ τ_in)) := by
          simp [substGValWith, hb]
        rw [hval_bm] at hrest'
        exact ⟨(u, σ_new, substGTySym θ τ_in) :: pairs, nestedPairs, shrPairs,
          LLBCSharp.ReleaseAbsValsNestedI.mutBorrow hfreshAnon' hfreshSym' hrest'
            rfl rfl rfl (by simp [hb])⟩
    · rw [substGState_resolvePendingLoanProjs_uncond, substGState, substGStateWith_setIdent] at hrest'
      have hval_bm : substGValWith false (fun _ => 0) θ (.borrowMut ℓ (.symB σ_new τ_in)) =
          .borrowMut ℓ (.symB σ_new (substGTySym θ τ_in)) := by
        simp [substGValWith, hb]
      rw [hval_bm] at hrest'
      exact ⟨(u, σ_new, substGTySym θ τ_in) :: pairs,
        (u, ℓ, σ_new, substGTySym θ τ_in) :: nestedPairs, shrPairs,
        LLBCSharp.ReleaseAbsValsNestedI.mutBorrowPending hb
          (substGTySym_nestedMutShapeOk_of_gen hval hshape)
          hfreshAnon' hfreshSym' hrest' hnotInProjs
          (substGTySym_noRefInRef_of_gen hval hnoRef)⟩

theorem releaseAbsValsGen_subst_nested_nil {tps : List TyParamDecl} {fnRegs : List LLBC.RegionVar}
    {θ : TySubst} (hval : ValidTySubst tps fnRegs θ)
    {Ω Ω' : GState} {vs : List GVal} {rels : List (LLBCSharp.Unnamed × GVal)}
    (h : ReleaseAbsValsGen tps Ω vs Ω' rels) :
    ∃ pairs nestedPairs shrPairs,
      ReleaseAbsValsNestedI [] (substGState tps θ Ω) (vs.map (substGVal θ)) (substGState tps θ Ω')
        pairs nestedPairs shrPairs := by
  simpa using releaseAbsValsGen_subst_nested hval [] h (h.freshForProjs_nil tps θ)

private theorem substGAbsProj?_symId_eq_of_not_active {tps : List TyParamDecl} {θ : TySubst}
    {p : GAbsProj} {pc : LLBCSharp.AbsProj}
    (hnoAct : p.isActiveProj = false) (hsub : substGAbsProj? tps θ p = some pc)
    {σ : LLBCSharp.SymId} (hnot : p.containsSym σ = false) :
    (pc.symId == σ) = false := by
  cases p with
  | projLoans _ _ _ | pendingProjLoans _ _ _ | pendingProjBorrows _ _ _ =>
    simp [GAbsProj.isActiveProj] at hnoAct
  | projBorrows σ' τ R =>
    dsimp only [substGAbsProj?] at hsub
    by_cases he : (R.flatMap (mapRegion tps θ)).isEmpty
    · simp [he] at hsub
    · simp only [he, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hsub
      subst hsub
      simp only [GAbsProj.containsSym] at hnot
      by_cases hEq : σ' = σ
      · subst hEq; simp at hnot
      · exact beq_false_of_ne hEq

theorem ReleaseAbsValsGen.freshForProjs_of_freshForProjsGen (tps : List TyParamDecl) (θ : TySubst)
    {projs : List GAbsProj} (hnoAct : projs.any GAbsProj.isActiveProj = false) :
    ∀ {Ω Ω' : GState} {vs : List GVal} {rels : List (LLBCSharp.Unnamed × GVal)}
      (h : ReleaseAbsValsGen tps Ω vs Ω' rels),
      h.freshForProjsGen projs → h.freshForProjs tps θ projs
  | _, _, _, _, .nil _, _ => trivial
  | _, _, _, _, .plain _ hrest, hfp => hrest.freshForProjs_of_freshForProjsGen tps θ hnoAct hfp
  | _, _, _, _, .sharedBorrow _ hrest, hfp => hrest.freshForProjs_of_freshForProjsGen tps θ hnoAct hfp
  | _, _, _, _, .mutBorrow _ _ _ _ _ _ _ hrest, hfp =>
    hrest.freshForProjs_of_freshForProjsGen tps θ hnoAct hfp
  | _, _, _, _, .mutBorrowPending (σ_new := σ_new) _ _ _ _ _ _ hrest, hfp => by
    dsimp [ReleaseAbsValsGen.freshForProjsGen] at hfp
    dsimp [ReleaseAbsValsGen.freshForProjs]
    refine ⟨?_, hrest.freshForProjs_of_freshForProjsGen tps θ hnoAct hfp.2⟩
    rw [Bool.eq_false_iff]
    intro hany
    simp only [List.any_eq_true, List.mem_filterMap] at hany
    rcases hany with ⟨pc, ⟨p, hp, hsub⟩, hsym⟩
    have hnoActP : p.isActiveProj = false := by
      rw [← Bool.not_eq_true]
      intro ha
      have : projs.any GAbsProj.isActiveProj = true := List.any_eq_true.mpr ⟨p, hp, ha⟩
      rw [this] at hnoAct
      cases hnoAct
    have hnotSym : p.containsSym σ_new = false := by
      rw [← Bool.not_eq_true]
      intro hc
      have : projs.any (fun p => p.containsSym σ_new) = true := List.any_eq_true.mpr ⟨p, hp, hc⟩
      rw [this] at hfp
      cases hfp.1
    rw [substGAbsProj?_symId_eq_of_not_active hnoActP hsub hnotSym] at hsym
    cases hsym

private theorem mem_uniqueAbsAt_eq {xs : List GRegionAbs} {aid : LLBCSharp.AbsId}
    {A B : GRegionAbs}
    (hfind : xs.find? (fun C => C.absId == aid) = some A)
    (huniq : (xs.filter (fun C => C.absId == aid)).length ≤ 1)
    (hB : B ∈ xs) (hBid : B.absId = aid) : B = A := by
  induction xs with
  | nil => cases hB
  | cons C Cs ih =>
    simp only [List.find?_cons, List.filter_cons] at hfind huniq
    by_cases hC : C.absId == aid
    · simp only [hC, Option.some.injEq] at hfind
      subst hfind
      rcases List.mem_cons.mp hB with rfl | hBCs
      · rfl
      · simp only [hC, ↓reduceIte, List.length_cons, Nat.succ_le_succ_iff,
          Nat.le_zero, List.length_eq_zero_iff, List.filter_eq_nil_iff] at huniq
        have hfalse := huniq B hBCs
        simp [hBid] at hfalse
    · have hCf : (C.absId == aid) = false := Bool.eq_false_iff.mpr hC
      simp only [hCf, Bool.false_eq_true, ↓reduceIte] at hfind huniq
      rcases List.mem_cons.mp hB with rfl | hBCs
      · simp [hBid] at hCf
      · exact ih hfind huniq hBCs

theorem erasedAbsEmptyVals_removeWaitsOnAll (tps : List TyParamDecl) (θ : TySubst)
    {Ω : GState} (her : ErasedAbsEmptyVals tps θ Ω) (aid : LLBCSharp.AbsId) :
    ErasedAbsEmptyVals tps θ (Ω.removeWaitsOnAll aid) := by
  intro B hB hBer
  simp only [GState.removeWaitsOnAll, List.mem_map] at hB
  rcases hB with ⟨B₀, hB₀, rfl⟩
  have hBer₀ : B₀.isErased tps θ = true := hBer
  rcases her B₀ hB₀ hBer₀ with ⟨hv, hp⟩
  exact ⟨hv, hp⟩

private theorem erasedAbsEmptyVals_updateAbsProjs_sub (tps : List TyParamDecl)
    (θ : TySubst) {Ω : GState} {ancId : LLBCSharp.AbsId} {A_anc : GRegionAbs}
    {projs' : List GAbsProj} (her : ErasedAbsEmptyVals tps θ Ω)
    (hanc : Ω.lookupAbs? ancId = some A_anc) (huniq : Ω.UniqueAbsAt ancId)
    (hsub : ∀ p ∈ projs', p ∈ A_anc.projs) :
    ErasedAbsEmptyVals tps θ (Ω.updateAbsProjs ancId projs') := by
  intro B hB hBer
  simp only [GState.updateAbsProjs, List.mem_map] at hB
  rcases hB with ⟨B₀, hB₀, hBeq⟩
  by_cases hBid : B₀.absId == ancId
  · simp only [hBid, ↓reduceIte] at hBeq
    subst hBeq
    have hB₀_eq := mem_uniqueAbsAt_eq hanc huniq hB₀ (beq_iff_eq.mp hBid)
    subst hB₀_eq
    have hBer₀ : B₀.isErased tps θ = true := hBer
    obtain ⟨hv, hp⟩ := her B₀ hB₀ hBer₀
    exact ⟨hv, fun p hp_mem => hp p (hsub p hp_mem)⟩
  · simp only [hBid, Bool.false_eq_true, ↓reduceIte] at hBeq
    subst hBeq
    exact her B₀ hB₀ hBer

theorem erasedAbsEmptyVals_releaseAbsProjsGen (tps : List TyParamDecl) (θ : TySubst) :
    ∀ {Ω Ω' : GState} {ps : List GAbsProj},
      ErasedAbsEmptyVals tps θ Ω → ReleaseAbsProjsGen tps Ω ps Ω' → ErasedAbsEmptyVals tps θ Ω'
  | _, _, _, her, .nil _ => her
  | Ω, _, _, her, .projBorrows (ancId := ancId) (A_anc := A_anc) hanc huniq hprojs _ _ _ _ _ _ hrest => by
    refine erasedAbsEmptyVals_releaseAbsProjsGen tps θ
      (erasedAbsEmptyVals_updateAbsProjs_sub tps θ her hanc huniq fun p hp => ?_) hrest
    rw [hprojs]
    simp only [List.mem_append, List.mem_singleton] at hp ⊢
    rcases hp with hp | hp
    · exact Or.inl (Or.inl hp)
    · exact Or.inr hp

private theorem keptIds_updateAbsProjs (tps : List TyParamDecl) (θ : TySubst)
    (aid : LLBCSharp.AbsId) (projs' : List GAbsProj) (xs : List GRegionAbs) :
    ((xs.map fun B => if (B.absId == aid) = true then { B with projs := projs' } else B).filter
        (fun B => !B.isErased tps θ)).map GRegionAbs.absId =
      (xs.filter (fun B => !B.isErased tps θ)).map GRegionAbs.absId := by
  induction xs with
  | nil => rfl
  | cons B Bs ih =>
    simp only [List.map_cons]
    by_cases h : B.absId == aid
    · have her : ({ B with projs := projs' } : GRegionAbs).isErased tps θ = B.isErased tps θ := rfl
      simp only [h, ↓reduceIte, List.filter_cons, her]
      cases !B.isErased tps θ <;> simp only [Bool.false_eq_true, ↓reduceIte, List.map_cons, ih]
    · have hf : (B.absId == aid) = false := Bool.eq_false_iff.mpr h
      simp only [hf, Bool.false_eq_true, ↓reduceIte, List.filter_cons]
      cases !B.isErased tps θ <;> simp only [Bool.false_eq_true, ↓reduceIte, List.map_cons, ih]

private theorem substGState_updateAbsProjs (tps : List TyParamDecl) (θ : TySubst)
    {Ω : GState} {aid : LLBCSharp.AbsId} {projs' : List GAbsProj} :
    substGState tps θ (Ω.updateAbsProjs aid projs') =
      (substGState tps θ Ω).updateAbsProjs aid (projs'.filterMap (substGAbsProj? tps θ)) := by
  apply LLBCSharp.State.ext
  · intro id; rfl
  · dsimp only [substGState, substGStateWith, GState.updateAbsProjs, LLBCSharp.State.updateAbsProjs]
    rw [keptIds_updateAbsProjs]
    generalize ((Ω.abs.filter (fun B => !B.isErased tps θ)).map GRegionAbs.absId) = keptIds
    induction Ω.abs with
    | nil => rfl
    | cons B Bs ih =>
      simp only [List.map_cons, List.filterMap_cons]
      by_cases h : B.absId == aid
      · have he : ({ B with projs := projs' } : GRegionAbs).isErased tps θ = B.isErased tps θ := rfl
        simp only [h, ↓reduceIte]
        cases hBe : B.isErased tps θ
        · simp only [substGRegionAbsWith?, he, hBe, Bool.false_eq_true, ↓reduceIte,
            List.map_cons, h, ih]
        · simp only [substGRegionAbsWith?, he, hBe, ↓reduceIte]
          exact ih
      · have hf : (B.absId == aid) = false := Bool.eq_false_iff.mpr h
        simp only [hf, Bool.false_eq_true, ↓reduceIte]
        cases hBe : B.isErased tps θ
        · simp only [substGRegionAbsWith?, hBe, Bool.false_eq_true, ↓reduceIte,
            List.map_cons, hf, ih]
        · simp only [substGRegionAbsWith?, hBe, ↓reduceIte]
          exact ih

private theorem list_map_eq_self_reorg {α : Type} {f : α → α} :
    ∀ {xs : List α}, (∀ x ∈ xs, f x = x) → xs.map f = xs
  | [], _ => rfl
  | x :: xs, h => by
    simp only [List.map_cons, h x List.mem_cons_self,
      list_map_eq_self_reorg (fun y hy => h y (List.mem_cons_of_mem x hy))]

private theorem updateAbsProjs_eq_self_of_projs_eq {Ω : LLBCSharp.State} {aid : LLBCSharp.AbsId}
    {A : LLBCSharp.RegionAbs} {projs' : List LLBCSharp.AbsProj}
    (hfind : Ω.findAbs? aid = some A) (huniq : Ω.UniqueAbsAt aid) (hprojs : A.projs = projs') :
    Ω.updateAbsProjs aid projs' = Ω := by
  apply LLBCSharp.State.ext
  · intro id; rfl
  · rcases Ω with ⟨env, abs⟩
    dsimp only [LLBCSharp.State.updateAbsProjs, LLBCSharp.State.findAbs?,
      LLBCSharp.State.UniqueAbsAt] at hfind huniq ⊢
    induction abs with
    | nil => cases hfind
    | cons B Bs ih =>
      simp only [List.find?_cons, List.countP_cons] at hfind huniq
      simp only [List.map_cons]
      by_cases hB : B.absId == aid
      · simp only [hB, Option.some.injEq] at hfind
        subst hfind
        have hBs : Bs.map (fun C => if C.absId == aid then { C with projs := projs' } else C) = Bs := by
          apply list_map_eq_self_reorg
          intro C hC
          simp only [hB, ↓reduceIte] at huniq
          have hz := List.countP_eq_zero.mp (Nat.le_zero.mp (Nat.succ_le_succ_iff.mp huniq)) C hC
          have hCf : (C.absId == aid) = false := Bool.eq_false_iff.mpr hz
          simp [hCf]
        rw [hBs, hB]
        simp only [↓reduceIte, List.cons.injEq, and_true]
        cases B
        simp only [LLBCSharp.RegionAbs.mk.injEq, true_and, and_true]
        exact hprojs.symm
      · have hBf : (B.absId == aid) = false := Bool.eq_false_iff.mpr hB
        simp only [hBf, Bool.false_eq_true, ↓reduceIte, Nat.add_zero] at hfind huniq ⊢
        rw [ih hfind huniq]

private theorem substGAbsProj?_isProjLoans {tps : List TyParamDecl} {θ : TySubst}
    {p : GAbsProj} {pc : LLBCSharp.AbsProj} {σ : LLBCSharp.SymId}
    (hsub : substGAbsProj? tps θ p = some pc)
    (hl : pc.isProjLoans = true) (hsym : pc.symId = σ) :
    p.isProjLoansGen = true ∧ p.containsSym σ = true := by
  cases p with
  | projLoans σ' τ R =>
    dsimp only [substGAbsProj?] at hsub
    by_cases he : (R.flatMap (mapRegion tps θ)).isEmpty
    · simp [he] at hsub
    · simp only [he, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hsub
      subst hsub
      simp only [LLBCSharp.AbsProj.symId] at hsym
      subst hsym
      simp [GAbsProj.isProjLoansGen, GAbsProj.containsSym]
  | projBorrows σ' τ R =>
    dsimp only [substGAbsProj?] at hsub
    by_cases he : (R.flatMap (mapRegion tps θ)).isEmpty
    · simp [he] at hsub
    · simp only [he, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hsub
      subst hsub; cases hl
  | pendingProjLoans _ _ _ | pendingProjBorrows _ _ _ =>
    dsimp only [substGAbsProj?] at hsub
    split at hsub
    · cases hsub
    · simp only [Option.some.injEq] at hsub
      subst hsub; cases hl

private theorem substGState_updateAbsProjs_of_erased (tps : List TyParamDecl) (θ : TySubst)
    {Ω : GState} {ancId : LLBCSharp.AbsId} {A_anc : GRegionAbs} {projs' : List GAbsProj}
    (hanc : Ω.lookupAbs? ancId = some A_anc) (huniq : Ω.UniqueAbsAt ancId)
    (hAe : A_anc.isErased tps θ = true) :
    substGState tps θ (Ω.updateAbsProjs ancId projs') = substGState tps θ Ω := by
  rw [substGState_updateAbsProjs]
  apply LLBCSharp.State.ext
  · intro id; rfl
  · refine list_map_eq_self_reorg fun Bc hBc => ?_
    simp only [substGState, substGStateWith, List.mem_filterMap] at hBc
    rcases hBc with ⟨B, hB, hsub⟩
    dsimp only [substGRegionAbsWith?] at hsub
    by_cases hBe : B.isErased tps θ
    · simp [hBe] at hsub
    · simp only [hBe, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hsub
      by_cases hEq : Bc.absId == ancId
      · have hid : B.absId = ancId := by subst hsub; exact beq_iff_eq.mp hEq
        have hBeq := mem_uniqueAbsAt_eq hanc huniq hB hid
        subst hBeq
        exact absurd hAe hBe
      · simp [hEq]

private theorem releaseAbsProjsGen_subst_eq_self_of_dropped {tps : List TyParamDecl} {θ : TySubst} :
    ∀ {Ω Ω' : GState} {ps : List GAbsProj},
      (∀ p ∈ ps, substGAbsProj? tps θ p = none) →
      ReleaseAbsProjsGen tps Ω ps Ω' →
      substGState tps θ Ω' = substGState tps θ Ω
  | _, _, _, _, .nil _ => rfl
  | Ω, _, .projBorrows σ τ R :: ps, hall,
      .projBorrows (ancId := ancId) (A_anc := A_anc) (pre := pre) (suf := suf)
        hanc huniq hprojs _ _ hty hregs _ _ hrest => by
    subst hty; subst hregs
    have hnone := hall (.projBorrows σ τ R) List.mem_cons_self
    have hRemp : (R.flatMap (mapRegion tps θ)).isEmpty = true := by
      dsimp only [substGAbsProj?] at hnone
      by_cases he : (R.flatMap (mapRegion tps θ)).isEmpty
      · exact he
      · simp [he] at hnone
    have hloan_none : substGAbsProj? tps θ (.projLoans σ τ R) = none := by
      simp [substGAbsProj?, hRemp]
    have hst_eq : substGState tps θ (Ω.updateAbsProjs ancId (pre ++ suf)) = substGState tps θ Ω := by
      by_cases hAe : A_anc.isErased tps θ
      · exact substGState_updateAbsProjs_of_erased tps θ hanc huniq hAe
      · have hAner : A_anc.isErased tps θ = false := Bool.eq_false_iff.mpr hAe
        have hfind_c := substGStateWith_findAbs?_of_not_erased false (fun _ => 0) tps θ hanc hAner
        dsimp only [] at hfind_c
        cases hsubA : substGRegionAbsWith? false (fun _ => 0) tps θ
            ((Ω.abs.filter (fun B => !B.isErased tps θ)).map GRegionAbs.absId) A_anc with
        | none => simp [substGRegionAbsWith?, hAner] at hsubA
        | some Ac_anc =>
          rw [hsubA] at hfind_c
          have hAc_projs_eq : Ac_anc.projs = A_anc.projs.filterMap (substGAbsProj? tps θ) := by
            simp only [substGRegionAbsWith?, hAner, Bool.false_eq_true, ↓reduceIte,
              Option.some.injEq] at hsubA
            subst hsubA; rfl
          have hprojs_filt : (pre ++ suf).filterMap (substGAbsProj? tps θ) = Ac_anc.projs := by
            rw [hAc_projs_eq, hprojs]; simp [List.filterMap_append, hloan_none]
          rw [substGState_updateAbsProjs, hprojs_filt]
          exact updateAbsProjs_eq_self_of_projs_eq hfind_c
            (substGStateWith_uniqueAbsAt false (fun _ => 0) tps θ huniq) rfl
    rw [releaseAbsProjsGen_subst_eq_self_of_dropped (fun p hp => hall p (List.mem_cons_of_mem _ hp)) hrest, hst_eq]

theorem releaseAbsProjsGen_subst {tps : List TyParamDecl} {fnRegs : List LLBC.RegionVar}
    {θ : TySubst} (hval : ValidTySubst tps fnRegs θ) :
    ∀ {Ω Ω' : GState} {ps : List GAbsProj},
      ErasedAbsEmptyVals tps θ Ω → ReleaseAbsProjsGen tps Ω ps Ω' →
      ∃ links, LLBCSharp.ReleaseAbsProjsI (substGState tps θ Ω)
        (ps.filterMap (substGAbsProj? tps θ)) (substGState tps θ Ω') links
  | _, _, _, _, .nil _ => ⟨[], LLBCSharp.ReleaseAbsProjsI.nil _⟩
  | Ω, Ω', .projBorrows σ τ R :: ps, her,
      .projBorrows (τ' := τ') (R' := R') (ancId := ancId) (A_anc := A_anc) (pre := pre) (suf := suf)
        hanc huniq hprojs huniqSlot huniqLender hty hregs hnr _ hrest => by
    subst hty; subst hregs
    have her₁ : ErasedAbsEmptyVals tps θ (Ω.updateAbsProjs ancId (pre ++ suf)) := by
      refine erasedAbsEmptyVals_updateAbsProjs_sub tps θ her hanc huniq fun p hp => ?_
      rw [hprojs]
      simp only [List.mem_append, List.mem_singleton] at hp ⊢
      rcases hp with hp | hp
      · exact Or.inl (Or.inl hp)
      · exact Or.inr hp
    obtain ⟨links, hrest_c⟩ := releaseAbsProjsGen_subst hval her₁ hrest
    simp only [List.filterMap_cons]
    by_cases hRemp : (R.flatMap (mapRegion tps θ)).isEmpty
    · have hproj_none : substGAbsProj? tps θ (.projBorrows σ τ R) = none := by
        simp [substGAbsProj?, hRemp]
      have hloan_none : substGAbsProj? tps θ (.projLoans σ τ R) = none := by
        simp [substGAbsProj?, hRemp]
      rw [hproj_none]
      dsimp only
      have hst_eq : substGState tps θ (Ω.updateAbsProjs ancId (pre ++ suf)) = substGState tps θ Ω := by
        by_cases hAe : A_anc.isErased tps θ
        · exact substGState_updateAbsProjs_of_erased tps θ hanc huniq hAe
        · have hAner : A_anc.isErased tps θ = false := Bool.eq_false_iff.mpr hAe
          have hfind_c := substGStateWith_findAbs?_of_not_erased false (fun _ => 0) tps θ hanc hAner
          dsimp only [] at hfind_c
          cases hsubA : substGRegionAbsWith? false (fun _ => 0) tps θ
              ((Ω.abs.filter (fun B => !B.isErased tps θ)).map GRegionAbs.absId) A_anc with
          | none => simp [substGRegionAbsWith?, hAner] at hsubA
          | some Ac_anc =>
            rw [hsubA] at hfind_c
            have hAc_projs_eq : Ac_anc.projs = A_anc.projs.filterMap (substGAbsProj? tps θ) := by
              simp only [substGRegionAbsWith?, hAner, Bool.false_eq_true, ↓reduceIte,
                Option.some.injEq] at hsubA
              subst hsubA; rfl
            have hprojs_filt : (pre ++ suf).filterMap (substGAbsProj? tps θ) = Ac_anc.projs := by
              rw [hAc_projs_eq, hprojs]; simp [List.filterMap_append, hloan_none]
            rw [substGState_updateAbsProjs, hprojs_filt]
            exact updateAbsProjs_eq_self_of_projs_eq hfind_c
              (substGStateWith_uniqueAbsAt false (fun _ => 0) tps θ huniq) rfl
      rw [hst_eq] at hrest_c
      exact ⟨links, hrest_c⟩
    · have hAner : A_anc.isErased tps θ = false := by
        rw [← Bool.not_eq_true]
        intro hAe
        have hp_none := (her A_anc (mem_of_find?_eq_some hanc) hAe).2 (.projLoans σ τ R) (by rw [hprojs]; simp)
        simp [substGAbsProj?, hRemp] at hp_none
      have hfind_c := substGStateWith_findAbs?_of_not_erased false (fun _ => 0) tps θ hanc hAner
      dsimp only [] at hfind_c
      cases hsubA : substGRegionAbsWith? false (fun _ => 0) tps θ
          ((Ω.abs.filter (fun B => !B.isErased tps θ)).map GRegionAbs.absId) A_anc with
      | none =>
        dsimp only [substGRegionAbsWith?] at hsubA
        simp [hAner] at hsubA
      | some Ac_anc =>
        rw [hsubA] at hfind_c
        have hAc_projs_eq : Ac_anc.projs = A_anc.projs.filterMap (substGAbsProj? tps θ) := by
          dsimp only [substGRegionAbsWith?] at hsubA
          simp only [hAner, Bool.false_eq_true, ↓reduceIte, Bool.false_eq_true, ↓reduceIte,
            Option.some.injEq] at hsubA
          subst hsubA; rfl
        have huniq_c : (substGState tps θ Ω).UniqueAbsAt ancId :=
          substGStateWith_uniqueAbsAt false (fun _ => 0) tps θ huniq
        have hRempF : (R.flatMap (mapRegion tps θ)).isEmpty = false := Bool.eq_false_iff.mpr hRemp
        let R_c := R.flatMap (mapRegion tps θ)
        let τ_c := substGTySym θ τ
        have hproj_some : substGAbsProj? tps θ (.projBorrows σ τ R) = some (.projBorrows σ τ_c R_c) := by
          simp [substGAbsProj?, hRempF, R_c, τ_c]
        have hloan_some : substGAbsProj? tps θ (.projLoans σ τ R) = some (.projLoans σ τ_c R_c) := by
          simp [substGAbsProj?, hRempF, R_c, τ_c]
        rw [hproj_some]
        dsimp only
        have hAc_projs : Ac_anc.projs =
            pre.filterMap (substGAbsProj? tps θ) ++ [.projLoans σ τ_c R_c] ++
              suf.filterMap (substGAbsProj? tps θ) := by
          rw [hAc_projs_eq, hprojs]
          simp [List.filterMap_append, hloan_some]
        have huniqSlot_c : ∀ pc ∈ pre.filterMap (substGAbsProj? tps θ) ++ suf.filterMap (substGAbsProj? tps θ),
            ¬ (pc.isProjLoans = true ∧ pc.symId = σ ∧ pc.regions = R_c) := by
          intro pc hpc ⟨hl, hsym, _⟩
          rw [← List.filterMap_append, List.mem_filterMap] at hpc
          rcases hpc with ⟨p, hp, hsubp⟩
          exact huniqSlot p hp (substGAbsProj?_isProjLoans hsubp hl hsym)
        have huniqLender_c : ∀ Bc ∈ (substGState tps θ Ω).abs, Bc.absId ≠ ancId →
            ∀ pc ∈ Bc.projs, ¬ (pc.isProjLoans = true ∧ pc.symId = σ ∧ pc.regions = R_c) := by
          intro Bc hBc hBne pc hpc ⟨hl, hsym, _⟩
          simp only [substGState, substGStateWith, List.mem_filterMap] at hBc
          rcases hBc with ⟨B, hB, hsubB⟩
          dsimp only [substGRegionAbsWith?] at hsubB
          by_cases hBe : B.isErased tps θ
          · simp [hBe] at hsubB
          · have hBef : B.isErased tps θ = false := Bool.eq_false_iff.mpr hBe
            simp only [hBef, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hsubB
            subst hsubB
            simp only [List.mem_filterMap] at hpc
            rcases hpc with ⟨p, hp, hsubp⟩
            exact huniqLender B hB hBne p hp (substGAbsProj?_isProjLoans hsubp hl hsym)
        have hmask_c : LLBCSharp.projMaskMatch τ_c R_c τ_c R_c = true :=
          LLBCSharp.projMaskMatch_refl τ_c R_c
        have hnr_c : τ_c.noRawPtrRegions = true :=
          substGTySym_noRawPtrRegions_of_strictGen hval hnr
        rw [substGState_updateAbsProjs, List.filterMap_append] at hrest_c
        cases hd : LLBCSharp.giveBackDataTy? R_c τ_c with
        | some dty =>
          exact ⟨_, LLBCSharp.ReleaseAbsProjsI.projBorrows hfind_c huniq_c hAc_projs
            huniqSlot_c huniqLender_c hmask_c hnr_c hd hd hrest_c⟩
        | none =>
          exact ⟨_, LLBCSharp.ReleaseAbsProjsI.projBorrowsEmpty hfind_c huniq_c hAc_projs
            huniqSlot_c huniqLender_c hmask_c hnr_c hd hd hrest_c⟩

/-! ## Section 4: `ReorgGen` → `ReorgCoreI` & `ReorgITreeM` -/

private theorem substGRegionAbsWith?_absId (expandRefMut : Bool)
    (loanOf : LLBCSharp.SymId → LLBC.Loan) (tps : List TyParamDecl) (θ : TySubst)
    (keptIds : List LLBCSharp.AbsId) (A : GRegionAbs) (Ac : LLBCSharp.RegionAbs)
    (h : substGRegionAbsWith? expandRefMut loanOf tps θ keptIds A = some Ac) :
    Ac.absId = A.absId := by
  dsimp only [substGRegionAbsWith?] at h
  by_cases her : A.isErased tps θ
  · simp [her] at h
  · have herf : A.isErased tps θ = false := Bool.eq_false_iff.mpr her
    simp only [herf, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at h
    subst h; rfl

private theorem substGAbsProj?_noPendingProjBorrows {tps : List TyParamDecl} {θ : TySubst}
    {p : GAbsProj} {pc : LLBCSharp.AbsProj} {ℓ : LLBC.Loan}
    (hsub : substGAbsProj? tps θ p = some pc)
    (hp : pc.isPendingProjBorrows = true) (hl : pc.containsLoan ℓ = true) :
    p = .pendingProjBorrows ℓ p.ty p.regions := by
  cases p with
  | projLoans σ τ R =>
    dsimp only [substGAbsProj?] at hsub
    by_cases he : (R.flatMap (mapRegion tps θ)).isEmpty
    · simp [he] at hsub
    · simp only [he, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hsub
      subst hsub; cases hp
  | projBorrows σ τ R =>
    dsimp only [substGAbsProj?] at hsub
    by_cases he : (R.flatMap (mapRegion tps θ)).isEmpty
    · simp [he] at hsub
    · simp only [he, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hsub
      subst hsub; cases hp
  | pendingProjLoans ℓ' τ R =>
    dsimp only [substGAbsProj?] at hsub
    by_cases he : (R.flatMap (mapRegion tps θ)).isEmpty
    · simp [he] at hsub
    · simp only [he, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hsub
      subst hsub; cases hp
  | pendingProjBorrows ℓ' τ R =>
    dsimp only [substGAbsProj?] at hsub
    by_cases he : (R.flatMap (mapRegion tps θ)).isEmpty
    · simp [he] at hsub
    · simp only [he, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hsub
      subst hsub
      simp only [LLBCSharp.AbsProj.containsLoan, beq_iff_eq] at hl
      subst hl; rfl

private theorem substGRegionAbsWith?_noPendingProjBorrows (expandRefMut : Bool)
    (loanOf : LLBCSharp.SymId → LLBC.Loan) (tps : List TyParamDecl) (θ : TySubst)
    (keptIds : List LLBCSharp.AbsId) {B : GRegionAbs} {Bc : LLBCSharp.RegionAbs} {ℓ : LLBC.Loan}
    (hsub : substGRegionAbsWith? expandRefMut loanOf tps θ keptIds B = some Bc)
    (hno : ∀ p ∈ B.projs, ¬ (p = .pendingProjBorrows ℓ p.ty p.regions)) :
    ∀ pc ∈ Bc.projs, ¬ (pc.isPendingProjBorrows = true ∧ pc.containsLoan ℓ = true) := by
  intro pc hpc ⟨hp, hl⟩
  dsimp only [substGRegionAbsWith?] at hsub
  by_cases her : B.isErased tps θ
  · simp [her] at hsub
  · have herf : B.isErased tps θ = false := Bool.eq_false_iff.mpr her
    simp only [herf, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hsub
    subst hsub
    dsimp only at hpc
    cases expandRefMut
    · simp only [Bool.false_eq_true, ↓reduceIte, List.mem_filterMap] at hpc
      rcases hpc with ⟨p, hpB, hsubp⟩
      exact hno p hpB (substGAbsProj?_noPendingProjBorrows hsubp hp hl)
    · simp only [↓reduceIte, List.mem_filterMap] at hpc
      rcases hpc with ⟨p, hpB, hsubp⟩
      cases p with
      | projLoans _ _ _ | projBorrows _ _ _ =>
        dsimp only [] at hsubp
        split at hsubp
        · split at hsubp
          · cases hsubp
          · exact hno _ hpB (substGAbsProj?_noPendingProjBorrows hsubp hp hl)
        · exact hno _ hpB (substGAbsProj?_noPendingProjBorrows hsubp hp hl)
      | pendingProjLoans _ _ _ | pendingProjBorrows _ _ _ =>
        exact hno _ hpB (substGAbsProj?_noPendingProjBorrows hsubp hp hl)

private theorem substGStateWith_noPendingProjBorrows (expandRefMut : Bool)
    (loanOf : LLBCSharp.SymId → LLBC.Loan) (tps : List TyParamDecl) (θ : TySubst)
    {Ω : GState} {ℓ : LLBC.Loan}
    (hno : ∀ B ∈ Ω.abs, ∀ p ∈ B.projs, ¬ (p = .pendingProjBorrows ℓ p.ty p.regions)) :
    ∀ Bc ∈ (substGStateWith expandRefMut loanOf tps θ Ω).abs,
      ∀ pc ∈ Bc.projs, ¬ (pc.isPendingProjBorrows = true ∧ pc.containsLoan ℓ = true) := by
  intro Bc hBc
  simp only [substGStateWith, List.mem_filterMap] at hBc
  rcases hBc with ⟨B, hB, hsubB⟩
  exact substGRegionAbsWith?_noPendingProjBorrows expandRefMut loanOf tps θ _ hsubB (hno B hB)

private theorem substGStateWith_noWaiter (expandRefMut : Bool)
    (loanOf : LLBCSharp.SymId → LLBC.Loan) (tps : List TyParamDecl) (θ : TySubst)
    {Ω : GState} {aid : LLBCSharp.AbsId}
    (hnoWaiter : ∀ C ∈ Ω.abs, aid ∉ C.waitsOn) :
    ∀ Cc ∈ (substGStateWith expandRefMut loanOf tps θ Ω).abs, aid ∉ Cc.waitsOn := by
  intro Cc hCc hmem
  simp only [substGStateWith, List.mem_filterMap] at hCc
  rcases hCc with ⟨C, hC, hsubC⟩
  dsimp only [substGRegionAbsWith?] at hsubC
  by_cases her : C.isErased tps θ
  · simp [her] at hsubC
  · have herf : C.isErased tps θ = false := Bool.eq_false_iff.mpr her
    simp only [herf, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hsubC
    subst hsubC
    simp only [List.mem_filter] at hmem
    exact hnoWaiter C hC hmem.1

theorem substGRegionAbsWith?_hasNoActiveLoans (expandRefMut : Bool)
    (loanOf : LLBCSharp.SymId → LLBC.Loan) (tps : List TyParamDecl) (θ : TySubst)
    (keptIds : List LLBCSharp.AbsId) {A : GRegionAbs} {Ac : LLBCSharp.RegionAbs}
    (hsub : substGRegionAbsWith? expandRefMut loanOf tps θ keptIds A = some Ac)
    (hnoLoans : A.hasNoActiveLoans = true) (hprojs : A.projs = []) :
    Ac.hasNoActiveLoans = true := by
  have hvalsNoLoans : A.vals.all GVal.hasNoLoansGen = true := by
    simpa [GRegionAbs.hasNoActiveLoans, hprojs] using hnoLoans
  dsimp only [substGRegionAbsWith?] at hsub
  by_cases her : A.isErased tps θ
  · simp [her] at hsub
  · have herf : A.isErased tps θ = false := Bool.eq_false_iff.mpr her
    simp only [herf, Bool.false_eq_true, ↓reduceIte, hprojs, List.filterMap_nil,
      Option.some.injEq] at hsub
    subst hsub
    dsimp only [LLBCSharp.RegionAbs.hasNoActiveLoans, LLBCSharp.RegionAbs.hasNoLoans]
    cases expandRefMut
    · simp only [Bool.false_eq_true, ↓reduceIte, List.append_nil, List.all_nil, Bool.and_true,
        List.all_map]
      simp only [List.all_eq_true] at hvalsNoLoans ⊢
      intro v hv
      simpa [Function.comp_def, substGValWith_hasNoLoans] using hvalsNoLoans v hv
    · simp only [↓reduceIte, List.append_nil, List.all_nil, Bool.and_true,
        List.all_map]
      simp only [List.all_eq_true] at hvalsNoLoans ⊢
      intro v hv
      simpa [Function.comp_def, substGValWith_hasNoLoans] using hvalsNoLoans v hv

private theorem substGAbsProj?_isActiveProj_false {tps : List TyParamDecl} {θ : TySubst}
    {p : GAbsProj} {pc : LLBCSharp.AbsProj}
    (hno : p.isActiveProj = false) (hsub : substGAbsProj? tps θ p = some pc) :
    pc.isActiveProj = false := by
  cases p with
  | projLoans _ _ _ | pendingProjLoans _ _ _ | pendingProjBorrows _ _ _ =>
    simp [GAbsProj.isActiveProj] at hno
  | projBorrows σ τ R =>
    dsimp only [substGAbsProj?] at hsub
    by_cases he : (R.flatMap (mapRegion tps θ)).isEmpty
    · simp [he] at hsub
    · simp only [he, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hsub
      subst hsub; rfl

theorem substGRegionAbs?_hasNoActiveLoans (tps : List TyParamDecl) (θ : TySubst)
    (keptIds : List LLBCSharp.AbsId) {A : GRegionAbs} {Ac : LLBCSharp.RegionAbs}
    (hsub : substGRegionAbs? tps θ keptIds A = some Ac)
    (hnoLoans : A.hasNoActiveLoans = true) :
    Ac.hasNoActiveLoans = true := by
  dsimp only [GRegionAbs.hasNoActiveLoans] at hnoLoans
  rw [Bool.and_eq_true, Bool.not_eq_true'] at hnoLoans
  dsimp only [substGRegionAbs?, substGRegionAbsWith?] at hsub
  by_cases her : A.isErased tps θ
  · simp [her] at hsub
  · have herf : A.isErased tps θ = false := Bool.eq_false_iff.mpr her
    simp only [herf, Bool.false_eq_true, ↓reduceIte, Bool.false_eq_true, ↓reduceIte,
      Option.some.injEq] at hsub
    subst hsub
    dsimp only [LLBCSharp.RegionAbs.hasNoActiveLoans, LLBCSharp.RegionAbs.hasNoLoans]
    simp only [List.append_nil, Bool.and_eq_true, Bool.not_eq_true', List.all_map,
      List.all_eq_true]
    constructor
    · intro v hv
      have hv0 := List.all_eq_true.mp hnoLoans.1 v hv
      simpa [Function.comp_def, substGValWith_hasNoLoans] using hv0
    · intro pc hpc
      simp only [List.mem_filterMap] at hpc
      rcases hpc with ⟨p, hp, hsubp⟩
      have hp0 : p.isActiveProj = false := by
        rw [← Bool.not_eq_true]
        intro hact
        have : A.projs.any GAbsProj.isActiveProj = true := List.any_eq_true.mpr ⟨p, hp, hact⟩
        rw [this] at hnoLoans
        cases hnoLoans.2
      simp [substGAbsProj?_isActiveProj_false hp0 hsubp]

private theorem releaseAbsValsGen_waitsOn_preserves {tps : List TyParamDecl} (aid : LLBCSharp.AbsId) :
    ∀ {Ω Ω' : GState} {vs : List GVal} {rels : List (LLBCSharp.Unnamed × GVal)},
      ReleaseAbsValsGen tps Ω vs Ω' rels →
      (∀ C ∈ Ω.abs, aid ∉ C.waitsOn) → ∀ C ∈ Ω'.abs, aid ∉ C.waitsOn
  | _, _, _, _, .nil _, h => h
  | _, _, _, _, .plain _ hrest, h => releaseAbsValsGen_waitsOn_preserves aid hrest h
  | _, _, _, _, .sharedBorrow _ hrest, h => releaseAbsValsGen_waitsOn_preserves aid hrest h
  | _, _, _, _, .mutBorrow _ _ _ _ _ _ _ hrest, h => releaseAbsValsGen_waitsOn_preserves aid hrest h
  | _, _, _, _, .mutBorrowPending _ _ _ _ _ _ hrest, h =>
    releaseAbsValsGen_waitsOn_preserves aid hrest (fun C hC => by
      simp only [GState.resolvePendingLoanProjs, GState.setIdent, List.mem_map] at hC
      rcases hC with ⟨B, hB, rfl⟩
      exact h B hB)

private theorem updateHole?_preserves_uniqueAbsAt {Ω Ω' : GState} {h : GHole} {w : GVal}
    (hupd : Ω.updateHole? h w = some Ω') (aid : LLBCSharp.AbsId)
    (huniq : Ω.UniqueAbsAt aid) : Ω'.UniqueAbsAt aid := by
  cases h with
  | inVar id hv =>
    dsimp only [GState.updateHole?] at hupd
    cases hlook : Ω.lookupIdent? id with
    | none => simp [hlook] at hupd
    | some v =>
      simp only [hlook, Option.bind_some] at hupd
      cases hval : hv.updateVal? v w with
      | none => simp [hval] at hupd
      | some v' =>
        simp only [hval, Option.map_some, Option.some.injEq] at hupd
        subst hupd; exact huniq
  | inAbs aid' idx hv =>
    dsimp only [GState.updateHole?] at hupd
    cases hfind : Ω.lookupAbs? aid' with
    | none => simp [hfind] at hupd
    | some A =>
      simp only [hfind, Option.bind_some] at hupd
      by_cases hlt : idx < A.vals.length
      · simp only [hlt, ↓reduceIte] at hupd
        cases hget : A.vals[idx]? with
        | none => simp [hget] at hupd
        | some v =>
          simp only [hget, Option.bind_some] at hupd
          cases hval : hv.updateVal? v w with
          | none => simp [hval] at hupd
          | some v' =>
            simp only [hval, Option.map_some, Option.some.injEq] at hupd
            subst hupd
            dsimp only [GState.UniqueAbsAt, GState.updateAbsVals] at huniq ⊢
            rw [← List.countP_eq_length_filter] at huniq ⊢
            rw [List.countP_map]
            have hfn :
                ((fun C : GRegionAbs => C.absId == aid) ∘
                  fun B : GRegionAbs => if B.absId == aid' then { B with vals := A.vals.set idx v' } else B) =
                (fun B : GRegionAbs => B.absId == aid) := by
              funext B
              dsimp only [Function.comp_def]
              by_cases hB : B.absId == aid' <;> simp [hB]
            rw [hfn]
            exact huniq
      · simp [hlt] at hupd
  | _ => simp [GState.updateHole?] at hupd

private theorem updateHole?_preserves_uniqueAbsIn {Ω Ω' : GState} {h h₀ : GHole} {w : GVal}
    (hupd : Ω.updateHole? h w = some Ω') (huniq : h₀.UniqueAbsIn Ω) :
    h₀.UniqueAbsIn Ω' := by
  dsimp only [GHole.UniqueAbsIn] at huniq ⊢
  cases heq : h₀.absId? with
  | none => trivial
  | some aid =>
    rw [heq] at huniq
    exact updateHole?_preserves_uniqueAbsAt hupd aid huniq

private theorem updateGAbsListMulti_preserves_erasedAbsEmptyVals (tps : List TyParamDecl) (θ : TySubst)
    {Ω : GState} {targets : List GSplitPendingTarget} {v_gb : GVal} {τ_in : GTy}
    (her : ErasedAbsEmptyVals tps θ Ω)
    (hpipes : ∀ t ∈ targets, ∃ A_pipe : GRegionAbs,
      Ω.lookupAbs? t.pipeId = some A_pipe ∧ Ω.UniqueAbsAt t.pipeId ∧
      GRegionAbs.isErased tps θ A_pipe = false) :
    ErasedAbsEmptyVals tps θ (updateGAbsListMulti tps Ω targets v_gb τ_in) := by
  intro B hB hBe
  simp only [updateGAbsListMulti, List.mem_map] at hB
  rcases hB with ⟨C, hC, rfl⟩
  cases hfind : targets.find? (fun t => t.pipeId == C.absId) with
  | none =>
    simp only [hfind] at hBe ⊢
    exact her C hC hBe
  | some t =>
    simp only [hfind] at hBe ⊢
    have ht := mem_of_find?_eq_some hfind
    have hid : t.pipeId = C.absId := beq_iff_eq.mp (List.find?_some (p := fun t : GSplitPendingTarget => t.pipeId == C.absId) hfind)
    obtain ⟨A_pipe, hlook, huniq, hner⟩ := hpipes t ht
    have hCeq : C = A_pipe := eq_of_find?_eq_some_of_uniqueAbsAt huniq hlook hC (beq_iff_eq.mpr hid.symm)
    subst hCeq
    have hCe : GRegionAbs.isErased tps θ C = true := by
      simpa [GRegionAbs.isErased] using hBe
    rw [hner] at hCe
    cases hCe

/-- Concrete `SplitPendingTarget` lowering of `GSplitPendingTarget`. -/
def substGSplitPendingTarget (tps : List TyParamDecl) (θ : TySubst)
    (t : GSplitPendingTarget) : LLBCSharp.SplitPendingTarget :=
  { pipeId := t.pipeId
    R_reg := t.R_reg.flatMap (mapRegion tps θ)
    pre_p := t.pre_p.filterMap (substGAbsProj? tps θ)
    suf_p := t.suf_p.filterMap (substGAbsProj? tps θ) }

private theorem substGVal_eq_substGValWith_false (loanOf : LLBCSharp.SymId → LLBC.Loan)
    (θ : TySubst) : ∀ v : GVal, substGValWith false loanOf θ v = substGVal θ v
  | .lit _ | .unit | .bot _ | .ignored _ | .sym _ _ | .symB _ _
  | .loanMut _ _ | .borrowShr _ _ | .resBorrowMut _ _ => rfl
  | .pair v₀ v₁ => by
    simp [substGVal, substGValWith, substGVal_eq_substGValWith_false loanOf θ v₀,
      substGVal_eq_substGValWith_false loanOf θ v₁]
  | .left v _ | .right _ v | .borrowMut _ v | .loanShr _ v => by
    simp [substGVal, substGValWith, substGVal_eq_substGValWith_false loanOf θ v]

private theorem substGRegionAbsWith?_false_eq (loanOf : LLBCSharp.SymId → LLBC.Loan)
    (tps : List TyParamDecl) (θ : TySubst) (keptIds : List LLBCSharp.AbsId) (B : GRegionAbs) :
    substGRegionAbsWith? false loanOf tps θ keptIds B = substGRegionAbs? tps θ keptIds B := by
  dsimp only [substGRegionAbs?, substGRegionAbsWith?]
  cases B.isErased tps θ
  · simp only [Bool.false_eq_true, ↓reduceIte, Option.some.injEq]
    congr 1
    simp [List.map_congr_left (fun v _ => substGVal_eq_substGValWith_false loanOf θ v), substGVal]
  · rfl

private theorem substGState_eq_substGStateWith_false (loanOf : LLBCSharp.SymId → LLBC.Loan)
    (tps : List TyParamDecl) (θ : TySubst) (Ω : GState) :
    substGStateWith false loanOf tps θ Ω = substGState tps θ Ω := by
  apply LLBCSharp.State.ext
  · intro id
    simp only [substGState, substGStateWith_lookupIdent?]
    congr 1; funext v; exact substGVal_eq_substGValWith_false loanOf θ v
  · dsimp only [substGState, substGStateWith]
    generalize ((Ω.abs.filter (fun B => !B.isErased tps θ)).map GRegionAbs.absId) = keptIds
    have hmap : ∀ xs : List GRegionAbs,
        xs.filterMap (substGRegionAbsWith? false loanOf tps θ keptIds) =
          xs.filterMap (substGRegionAbs? tps θ keptIds) := by
      intro xs
      induction xs with
      | nil => rfl
      | cons B Bs ih =>
        simp only [List.filterMap_cons, substGRegionAbsWith?_false_eq]
        cases substGRegionAbs? tps θ keptIds B <;> simp [ih]
    exact hmap Ω.abs

/-- Ending a kept (`A.isErased = false`) abstraction lowers to `ReorgCoreI.endAbstraction`
    (when `expandRefMut = true → hrel.noPending`) or `ReorgCoreI.endAbstractionNested`
    (when `expandRefMut = false`). -/
theorem reorgGen_endAbstraction_substWith_core (expandRefMut : Bool)
    (loanOf : LLBCSharp.SymId → LLBC.Loan) {tps : List TyParamDecl}
    {fnRegs : List LLBC.RegionVar} {θ : TySubst} (hval : ValidTySubst tps fnRegs θ)
    {Ω Ω' : GState} {A : GRegionAbs} {rels : List (LLBCSharp.Unnamed × GVal)}
    (her : ErasedAbsEmptyVals tps θ Ω)
    (hA : Ω.lookupAbs? A.absId = some A)
    (hnoLoans : A.hasNoActiveLoans = true)
    (hwaits : A.waitsOn = [])
    (hnoWaiter : ∀ C ∈ Ω.abs, A.absId ∉ C.waitsOn)
    (hnoEdgeOut : ∀ C ∈ Ω.abs, C.absId ≠ A.absId → A.absId ∉ C.edgeOutIds)
    (hrel : ReleaseAbsValsGen tps (Ω.removeAbs A.absId) A.vals Ω' rels)
    (hprojs : A.projs = [])
    (huniq : Ω.UniqueAbsAt A.absId)
    (hnotStatic : A.regions.contains LLBCSharp.staticRegion = false)
    (hnp : expandRefMut = true → hrel.noPending) :
    LLBCSharp.ReorgCoreI .llbcSharp
      (substGStateWith expandRefMut loanOf tps θ Ω)
      (substGStateWith expandRefMut loanOf tps θ Ω') := by
  by_cases hAe : A.isErased tps θ
  · have hvals : A.vals = [] := (her A (mem_of_find?_eq_some hA) hAe).1
    rw [hvals] at hrel
    cases hrel
    rw [substGStateWith_removeAbs_of_erased expandRefMut loanOf tps θ hA huniq hAe]
    exact LLBCSharp.ReorgCoreI.none
  · have hAner : A.isErased tps θ = false := Bool.eq_false_iff.mpr hAe
    have hfind := substGStateWith_findAbs?_of_not_erased expandRefMut loanOf tps θ hA hAner
    dsimp only [] at hfind
    cases hsubA : substGRegionAbsWith? expandRefMut loanOf tps θ
        ((Ω.abs.filter (fun B => !B.isErased tps θ)).map GRegionAbs.absId) A with
    | none =>
      dsimp only [substGRegionAbsWith?] at hsubA
      simp [hAner] at hsubA
    | some Ac =>
      rw [hsubA] at hfind
      have hAc_id := substGRegionAbsWith?_absId expandRefMut loanOf tps θ _ A Ac hsubA
      have hAc_notStatic : Ac.isStatic = false := by
        dsimp only [substGRegionAbsWith?] at hsubA
        simp only [hAner, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hsubA
        subst hsubA
        dsimp only [LLBCSharp.RegionAbs.isStatic]
        rw [beq_eq_false_iff_ne]
        intro heq
        have hfc := flatMap_mapRegion_containsStatic_false (fun _ htp => hval.not_containsStatic htp) hnotStatic
        rw [heq] at hfc; cases hfc
      have hAc_waits : Ac.waitsOn = [] := by
        dsimp only [substGRegionAbsWith?] at hsubA
        simp only [hAner, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hsubA
        subst hsubA; simp [hwaits]
      have hAc_projs : Ac.projs = [] := by
        dsimp only [substGRegionAbsWith?] at hsubA
        simp only [hAner, Bool.false_eq_true, ↓reduceIte, hprojs, List.filterMap_nil,
          Option.some.injEq] at hsubA
        subst hsubA
        cases expandRefMut <;> simp
      have hAc_vals : Ac.vals = A.vals.map (substGValWith expandRefMut loanOf θ) := by
        dsimp only [substGRegionAbsWith?] at hsubA
        simp only [hAner, Bool.false_eq_true, ↓reduceIte, hprojs, List.filterMap_nil,
          Option.some.injEq] at hsubA
        subst hsubA
        cases expandRefMut <;> simp
      have hAc_noLoans := substGRegionAbsWith?_hasNoActiveLoans expandRefMut loanOf tps θ _ hsubA
        hnoLoans hprojs
      have hnoWaiter_c := substGStateWith_noWaiter expandRefMut loanOf tps θ hnoWaiter
      have huniq_c : (substGStateWith expandRefMut loanOf tps θ Ω).UniqueAbsAt Ac.absId := by
        rw [hAc_id]
        exact substGStateWith_uniqueAbsAt expandRefMut loanOf tps θ huniq
      have hrem := substGStateWith_removeAbs_of_not_erased expandRefMut loanOf tps θ
        hA hAner (fun C hC _ => hnoWaiter C hC) hnoEdgeOut
      cases expandRefMut
      · obtain ⟨pairs, nestedPairs, shrPairs, hrel_c⟩ :=
          releaseAbsValsGen_subst_nested_nil hval hrel
        change ReleaseAbsValsNestedI []
          (substGState tps θ (Ω.removeAbs A.absId))
          (A.vals.map (substGVal θ))
          (substGState tps θ Ω')
          pairs nestedPairs shrPairs at hrel_c
        rw [substGState_eq_substGStateWith_false loanOf tps θ Ω,
            substGState_eq_substGStateWith_false loanOf tps θ Ω']
        rw [substGState_eq_substGStateWith_false loanOf tps θ (Ω.removeAbs A.absId),
            substGState_eq_substGStateWith_false loanOf tps θ Ω] at hrem
        rw [substGState_eq_substGStateWith_false loanOf tps θ Ω] at hfind huniq_c
        rw [hrem, ← hAc_id] at hrel_c
        have hvals_eq : A.vals.map (substGVal θ) = Ac.vals := by
          rw [hAc_vals]
          exact List.map_congr_left (fun v _ => (substGVal_eq_substGValWith_false loanOf θ v).symm)
        rw [hvals_eq, ← hAc_projs] at hrel_c
        have hnoWaiter_rem : ∀ C ∈ (Ω.removeAbs A.absId).abs, A.absId ∉ C.waitsOn := by
          intro C hC
          simp only [GState.removeAbs, List.mem_filter] at hC
          exact hnoWaiter C hC.1
        have hnoWaiter' := releaseAbsValsGen_waitsOn_preserves A.absId hrel hnoWaiter_rem
        have hremWaits := substGStateWith_removeWaitsOnAll_eq_self false (fun _ => 0) tps θ
          (Ω := Ω') (aid := A.absId) hnoWaiter'
        change (substGState tps θ Ω').removeWaitsOnAll A.absId = substGState tps θ Ω' at hremWaits
        rw [← hAc_id] at hfind hremWaits
        rw [← hremWaits]
        exact LLBCSharp.ReorgCoreI.endAbstractionNested (Or.inr rfl) hfind hAc_noLoans hAc_waits
          hrel_c (hAc_projs ▸ LLBCSharp.ReleaseAbsProjsI.nil _) huniq_c hAc_notStatic
      · obtain ⟨pairs, shrPairs, hrel_c⟩ :=
          releaseAbsValsGen_substWith true loanOf hval hrel (hnp rfl)
        rw [hrem, ← hAc_id, ← hAc_vals] at hrel_c
        rw [← hAc_id] at hfind hnoWaiter_c
        exact LLBCSharp.ReorgCoreI.endAbstraction (Or.inr rfl) hfind hAc_noLoans hAc_waits
          hnoWaiter_c hrel_c (hAc_projs ▸ LLBCSharp.ReleaseAbsProjsI.nil _) huniq_c hAc_notStatic

theorem reorgGen_endAbstraction_subst_core {tps : List TyParamDecl}
    {fnRegs : List LLBC.RegionVar} {θ : TySubst} (hval : ValidTySubst tps fnRegs θ)
    {Ω Ω' : GState} {A : GRegionAbs} {rels : List (LLBCSharp.Unnamed × GVal)}
    (her : ErasedAbsEmptyVals tps θ Ω)
    (hA : Ω.lookupAbs? A.absId = some A)
    (hnoLoans : A.hasNoActiveLoans = true)
    (hwaits : A.waitsOn = [])
    (hnoWaiter : ∀ C ∈ Ω.abs, A.absId ∉ C.waitsOn)
    (hnoEdgeOut : ∀ C ∈ Ω.abs, C.absId ≠ A.absId → A.absId ∉ C.edgeOutIds)
    (hrel : ReleaseAbsValsGen tps (Ω.removeAbs A.absId) A.vals Ω' rels)
    (hprojs : A.projs = [])
    (huniq : Ω.UniqueAbsAt A.absId)
    (hnotStatic : A.regions.contains LLBCSharp.staticRegion = false) :
    LLBCSharp.ReorgCoreI .llbcSharp (substGState tps θ Ω) (substGState tps θ Ω') :=
  reorgGen_endAbstraction_substWith_core false (fun _ => 0) hval her hA hnoLoans hwaits hnoWaiter
    hnoEdgeOut hrel hprojs huniq hnotStatic (by intro h; cases h)

private theorem list_filter_comm_reorg {α : Type} (p q : α → Bool) :
    ∀ xs : List α, (xs.filter p).filter q = (xs.filter q).filter p
  | [] => rfl
  | x :: xs => by
    simp only [List.filter_cons]
    cases hp : p x <;> cases hq : q x <;> simp [hp, hq, list_filter_comm_reorg p q xs]

private theorem substGState_removeWaitsOnAll_comm (tps : List TyParamDecl) (θ : TySubst)
    (Ω : GState) (aid : LLBCSharp.AbsId) :
    substGState tps θ (Ω.removeWaitsOnAll aid) = (substGState tps θ Ω).removeWaitsOnAll aid := by
  have hkept : ∀ xs : List GRegionAbs,
      ((xs.map (fun B => { B with waitsOn := B.waitsOn.filter (· != aid) })).filter
          (fun B => !B.isErased tps θ)).map GRegionAbs.absId =
        (xs.filter (fun B => !B.isErased tps θ)).map GRegionAbs.absId := by
    intro xs
    induction xs with
    | nil => rfl
    | cons B Bs ih =>
      have her : ({ B with waitsOn := B.waitsOn.filter (· != aid) } : GRegionAbs).isErased tps θ =
          B.isErased tps θ := rfl
      simp only [List.map_cons, List.filter_cons, her]
      cases !B.isErased tps θ <;> simp [ih]
  apply LLBCSharp.State.ext
  · intro id; rfl
  · dsimp only [substGState, substGStateWith, GState.removeWaitsOnAll, LLBCSharp.State.removeWaitsOnAll]
    rw [hkept]
    generalize ((Ω.abs.filter (fun B => !B.isErased tps θ)).map GRegionAbs.absId) = keptIds
    induction Ω.abs with
    | nil => rfl
    | cons B Bs ih =>
      have her : ({ B with waitsOn := B.waitsOn.filter (· != aid) } : GRegionAbs).isErased tps θ =
          B.isErased tps θ := rfl
      simp only [List.map_cons, List.filterMap_cons]
      cases hBe : B.isErased tps θ
      · simp only [substGRegionAbsWith?, her, hBe, Bool.false_eq_true, ↓reduceIte,
          LLBCSharp.RegionAbs.removeWaitsOn, List.map_cons, list_filter_comm_reorg, ih]
      · simp only [substGRegionAbsWith?, her, hBe, ↓reduceIte]
        exact ih

private theorem list_filter_and_comm_reorg {α : Type} (p q : α → Bool) :
    ∀ xs : List α, xs.filter (fun x => p x && q x) = (xs.filter p).filter q
  | [] => rfl
  | x :: xs => by
    have ih := list_filter_and_comm_reorg p q xs
    by_cases hp : p x <;> by_cases hq : q x <;> simp [hp, hq, ih]

private theorem substGState_removeAbs_of_not_erased (tps : List TyParamDecl) (θ : TySubst)
    {Ω : GState} {aid : LLBCSharp.AbsId} {A : GRegionAbs}
    (_hA : Ω.lookupAbs? aid = some A) (_hner : A.isErased tps θ = false)
    (hnoEdgeOut : ∀ C ∈ Ω.abs, C.absId ≠ aid → aid ∉ C.edgeOutIds) :
    substGState tps θ (Ω.removeAbs aid) = ((substGState tps θ Ω).removeAbs aid).removeWaitsOnAll aid := by
  apply LLBCSharp.State.ext
  · intro id; rfl
  · dsimp only [substGState, substGStateWith, GState.removeAbs, LLBCSharp.State.removeAbs,
      LLBCSharp.State.removeWaitsOnAll]
    have hkept_mem : ∀ xs : List GRegionAbs, ∀ x,
        ((((xs.filter (fun C => C.absId != aid)).filter (fun C => !C.isErased tps θ)).map GRegionAbs.absId).contains x =
          (((xs.filter (fun C => !C.isErased tps θ)).map GRegionAbs.absId).contains x && (x != aid))) := by
      intro xs x
      apply Bool.eq_iff_iff.mpr
      simp only [Bool.and_eq_true, List.contains_iff_mem, List.mem_map, List.mem_filter,
        Bool.not_eq_true', bne_iff_ne]
      constructor
      · rintro ⟨D, ⟨⟨hD, hDne⟩, hDer⟩, rfl⟩
        exact ⟨⟨D, ⟨hD, hDer⟩, rfl⟩, hDne⟩
      · rintro ⟨⟨D, ⟨hD, hDer⟩, rfl⟩, hxne⟩
        exact ⟨D, ⟨⟨hD, hxne⟩, hDer⟩, rfl⟩
    have hkept_mem_Ω := hkept_mem Ω.abs
    clear _hA _hner hkept_mem
    generalize ((Ω.abs.filter (fun C => C.absId != aid)).filter (fun C => !C.isErased tps θ)).map GRegionAbs.absId = keptRm at hkept_mem_Ω ⊢
    generalize (Ω.abs.filter (fun C => !C.isErased tps θ)).map GRegionAbs.absId = keptAll at hkept_mem_Ω ⊢
    rcases Ω with ⟨env, abs⟩
    dsimp only at hnoEdgeOut
    change (abs.filter _).filterMap (substGRegionAbsWith? false (fun _ => 0) tps θ keptRm) =
      ((abs.filterMap (substGRegionAbsWith? false (fun _ => 0) tps θ keptAll)).filter _).map
        (LLBCSharp.RegionAbs.removeWaitsOn aid)
    induction abs with
    | nil => rfl
    | cons B Bs ih =>
      have ih' := ih (fun C hC => hnoEdgeOut C (List.mem_cons_of_mem B hC))
      simp only [List.filter_cons, List.filterMap_cons]
      by_cases hEq : B.absId = aid
      · have hne : (B.absId != aid) = false := by simp [hEq]
        simp only [hne, Bool.false_eq_true, ↓reduceIte]
        cases hsub : substGRegionAbsWith? false (fun _ => 0) tps θ keptAll B with
        | none => exact ih'
        | some Bc =>
          have hid : Bc.absId = B.absId :=
            substGRegionAbsWith?_absId false (fun _ => 0) tps θ keptAll B Bc hsub
          simp only [List.filter_cons, hid, hEq, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
          exact ih'
      · have hne : (B.absId != aid) = true := bne_iff_ne.mpr hEq
        simp only [hne, ↓reduceIte, List.filterMap_cons]
        have hwaits_eq : B.waitsOn.filter (keptRm.contains ·) =
            (B.waitsOn.filter (keptAll.contains ·)).filter (· != aid) := by
          rw [List.filter_congr (fun w _ => hkept_mem_Ω w), list_filter_and_comm_reorg]
        have hedge_eq : B.edgeOutIds.filter (keptRm.contains ·) =
            B.edgeOutIds.filter (keptAll.contains ·) := by
          apply List.filter_congr
          intro w hw
          have hwne : (w != aid) = true := bne_iff_ne.mpr (fun hW => hnoEdgeOut B List.mem_cons_self hEq (hW ▸ hw))
          rw [hkept_mem_Ω w, hwne, Bool.and_true]
        cases hBe : B.isErased tps θ
        · simp only [substGRegionAbsWith?, hBe, Bool.false_eq_true, ↓reduceIte,
            List.filter_cons, bne_iff_ne.mpr hEq, List.map_cons,
            LLBCSharp.RegionAbs.removeWaitsOn, hwaits_eq, hedge_eq, ih']
        · simp only [substGRegionAbsWith?, hBe, ↓reduceIte]
          exact ih'

private theorem substGState_removeAbs_removeWaitsOnAll_of_erased (tps : List TyParamDecl)
    (θ : TySubst) {Ω : GState} {aid : LLBCSharp.AbsId} {A : GRegionAbs}
    (hA : Ω.lookupAbs? aid = some A) (huniq : Ω.UniqueAbsAt aid) (hAe : A.isErased tps θ = true) :
    substGState tps θ ((Ω.removeAbs aid).removeWaitsOnAll aid) = substGState tps θ Ω := by
  rw [substGState_removeWaitsOnAll_comm]
  change (substGStateWith false (fun _ => 0) tps θ (Ω.removeAbs aid)).removeWaitsOnAll aid =
    substGStateWith false (fun _ => 0) tps θ Ω
  rw [substGStateWith_removeAbs_of_erased false (fun _ => 0) tps θ hA huniq hAe]
  apply LLBCSharp.State.ext
  · intro id; rfl
  · dsimp only [LLBCSharp.State.removeWaitsOnAll, substGStateWith]
    have hnotMem : aid ∉ (Ω.abs.filter (fun B => !B.isErased tps θ)).map GRegionAbs.absId := by
      intro hmem
      simp only [List.mem_map, List.mem_filter, Bool.not_eq_true'] at hmem
      rcases hmem with ⟨B, ⟨hB, hBer⟩, hBid⟩
      have hEq := mem_uniqueAbsAt_eq hA huniq hB hBid
      subst hEq
      rw [hAe] at hBer
      cases hBer
    apply list_map_eq_self_reorg
    intro Bc hBc
    simp only [List.mem_filterMap] at hBc
    rcases hBc with ⟨B, hB, hsubB⟩
    dsimp only [substGRegionAbsWith?] at hsubB
    by_cases hBe : B.isErased tps θ
    · simp [hBe] at hsubB
    · have hBef : B.isErased tps θ = false := Bool.eq_false_iff.mpr hBe
      simp only [hBef, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hsubB
      subst hsubB
      dsimp only [LLBCSharp.RegionAbs.removeWaitsOn]
      have hfil : ((B.waitsOn.filter (((Ω.abs.filter (fun C => !C.isErased tps θ)).map GRegionAbs.absId).contains ·)).filter
          (· != aid)) =
          B.waitsOn.filter (((Ω.abs.filter (fun C => !C.isErased tps θ)).map GRegionAbs.absId).contains ·) := by
        apply List.filter_eq_self.mpr
        intro w hw
        simp only [List.mem_filter, List.contains_iff_mem] at hw
        exact bne_iff_ne.mpr (fun hEq => hnotMem (hEq ▸ hw.2))
      rw [hfil]

private theorem state_FreshSym_removeWaitsOnAll_iff (Ω : LLBCSharp.State)
    (aid : LLBCSharp.AbsId) (σ : LLBCSharp.SymId) :
    (Ω.removeWaitsOnAll aid).FreshSym σ ↔ Ω.FreshSym σ := by
  simp only [LLBCSharp.State.FreshSym, LLBCSharp.State.containsSym,
    LLBCSharp.State.removeWaitsOnAll, List.mem_map]
  constructor
  · intro h
    rintro (h1 | ⟨A, hA, hsym⟩)
    · exact h (Or.inl h1)
    · exact h (Or.inr ⟨A.removeWaitsOn aid, ⟨A, hA, rfl⟩, hsym⟩)
  · intro h
    rintro (h1 | ⟨A', ⟨A, hA, rfl⟩, hsym⟩)
    · exact h (Or.inl h1)
    · exact h (Or.inr ⟨A, hA, hsym⟩)

private theorem releaseAbsValsNestedI_lift_removeWaitsOnAll
    {projs : List LLBCSharp.AbsProj} {aid : LLBCSharp.AbsId} :
    ∀ {S Ω_mid' : LLBCSharp.State} {vs : List LLBCSharp.Val}
      {pairs : List (LLBCSharp.Unnamed × LLBCSharp.SymId × LLBCSharp.Ty)}
      {nestedPairs : List (LLBCSharp.Unnamed × LLBC.Loan × LLBCSharp.SymId × LLBCSharp.Ty)}
      {shrPairs : List (LLBCSharp.Unnamed × LLBC.Loan × LLBCSharp.Ty)},
      LLBCSharp.ReleaseAbsValsNestedI projs S vs Ω_mid' pairs nestedPairs shrPairs →
      ∀ {Ω : LLBCSharp.State}, S = Ω.removeWaitsOnAll aid →
        ∃ Ω_mid,
          LLBCSharp.ReleaseAbsValsNestedI projs Ω vs Ω_mid pairs nestedPairs shrPairs ∧
          Ω_mid.removeWaitsOnAll aid = Ω_mid'
  | _, _, _, _, _, _, .nil _, Ω, hEq => ⟨Ω, .nil Ω, hEq.symm⟩
  | _, _, _, _, _, _, .plain hplain hrest, Ω, hEq => by
    obtain ⟨Ω_mid, hrest', hmEq⟩ := releaseAbsValsNestedI_lift_removeWaitsOnAll hrest hEq
    exact ⟨Ω_mid, .plain hplain hrest', hmEq⟩
  | _, _, _, _, _, _, .sharedBorrow (u := u) (ℓ := ℓ) (τ := τ) hfresh hrest, Ω, hEq => by
    have hfresh' : Ω (.unnamed u) = none := by
      rw [hEq] at hfresh; exact hfresh
    have hset : (Ω.removeWaitsOnAll aid).set (.unnamed u) (.borrowShr ℓ τ) =
        (Ω.set (.unnamed u) (.borrowShr ℓ τ)).removeWaitsOnAll aid := rfl
    obtain ⟨Ω_mid, hrest', hmEq⟩ :=
      releaseAbsValsNestedI_lift_removeWaitsOnAll hrest (by rw [hEq, hset])
    exact ⟨Ω_mid, .sharedBorrow hfresh' hrest', hmEq⟩
  | _, _, _, _, _, _, .mutBorrow (u := u) (ℓ := ℓ) (σ := σ) (τ := τ)
      hfreshAnon hfreshSym hrest hsize hty hv' hnonNested, Ω, hEq => by
    have hfreshAnon' : Ω (.unnamed u) = none := by
      rw [hEq] at hfreshAnon; exact hfreshAnon
    have hfreshSym' : Ω.FreshSym σ := by
      rw [hEq, state_FreshSym_removeWaitsOnAll_iff] at hfreshSym; exact hfreshSym
    have hset : (Ω.removeWaitsOnAll aid).set (.unnamed u) (.borrowMut ℓ (.sym σ τ)) =
        (Ω.set (.unnamed u) (.borrowMut ℓ (.sym σ τ))).removeWaitsOnAll aid := rfl
    obtain ⟨Ω_mid, hrest', hmEq⟩ :=
      releaseAbsValsNestedI_lift_removeWaitsOnAll hrest (by rw [hEq, hset])
    exact ⟨Ω_mid, .mutBorrow hfreshAnon' hfreshSym' hrest' hsize hty hv' hnonNested, hmEq⟩
  | _, _, _, _, _, _, .mutBorrowPending (u := u) (ℓ := ℓ) (σ_new := σ_new) (τ_in := τ_in)
      hbor hshape hfreshAnon hfreshSym hrest hnotInProjs hnoRef, Ω, hEq => by
    have hfreshAnon' : Ω (.unnamed u) = none := by
      rw [hEq] at hfreshAnon; exact hfreshAnon
    have hfreshSym' : Ω.FreshSym σ_new := by
      rw [hEq, state_FreshSym_removeWaitsOnAll_iff] at hfreshSym; exact hfreshSym
    have hcomm : ((Ω.removeWaitsOnAll aid).set (.unnamed u) (.borrowMut ℓ (.symB σ_new τ_in))).resolvePendingLoanProjs ℓ σ_new =
        ((Ω.set (.unnamed u) (.borrowMut ℓ (.symB σ_new τ_in))).resolvePendingLoanProjs ℓ σ_new).removeWaitsOnAll aid := by
      apply LLBCSharp.State.ext
      · intro id; rfl
      · simp [LLBCSharp.State.removeWaitsOnAll, LLBCSharp.State.resolvePendingLoanProjs,
          LLBCSharp.State.set, LLBCSharp.RegionAbs.removeWaitsOn, List.map_map, Function.comp_def]
    obtain ⟨Ω_mid, hrest', hmEq⟩ :=
      releaseAbsValsNestedI_lift_removeWaitsOnAll hrest (by rw [hEq, hcomm])
    exact ⟨Ω_mid, .mutBorrowPending hbor hshape hfreshAnon' hfreshSym' hrest' hnotInProjs hnoRef, hmEq⟩

private theorem findAbs?_removeWaitsOnAll_some {Ω : LLBCSharp.State} {aid ancId : LLBCSharp.AbsId}
    {A_anc' : LLBCSharp.RegionAbs} (hfind : (Ω.removeWaitsOnAll aid).findAbs? ancId = some A_anc') :
    ∃ A_anc, Ω.findAbs? ancId = some A_anc ∧ A_anc' = A_anc.removeWaitsOn aid := by
  rcases Ω with ⟨env, abs⟩
  dsimp only [LLBCSharp.State.findAbs?, LLBCSharp.State.removeWaitsOnAll] at hfind ⊢
  induction abs with
  | nil => cases hfind
  | cons B Bs ih =>
    simp only [List.map_cons, List.find?_cons] at hfind ⊢
    change (match B.absId == ancId with
      | true => some (B.removeWaitsOn aid)
      | false => (Bs.map (LLBCSharp.RegionAbs.removeWaitsOn aid)).find? (·.absId == ancId)) = some A_anc' at hfind
    by_cases hB : B.absId == ancId
    · simp only [hB, Option.some.injEq] at hfind ⊢
      exact ⟨B, rfl, hfind.symm⟩
    · have hBf : (B.absId == ancId) = false := Bool.eq_false_iff.mpr hB
      simp only [hBf] at hfind ⊢
      exact ih hfind

private theorem uniqueAbsAt_of_removeWaitsOnAll {Ω : LLBCSharp.State} {aid ancId : LLBCSharp.AbsId}
    (huniq : (Ω.removeWaitsOnAll aid).UniqueAbsAt ancId) : Ω.UniqueAbsAt ancId := by
  have hcnt : ∀ xs : List LLBCSharp.RegionAbs,
      (xs.map (LLBCSharp.RegionAbs.removeWaitsOn aid)).countP (fun B => B.absId == ancId) =
        xs.countP (fun B => B.absId == ancId) := by
    intro xs
    induction xs with
    | nil => rfl
    | cons B Bs ih =>
      have hid : (B.removeWaitsOn aid).absId = B.absId := rfl
      simp only [List.map_cons, List.countP_cons, hid, ih]
  dsimp only [LLBCSharp.State.UniqueAbsAt, LLBCSharp.State.removeWaitsOnAll] at huniq ⊢
  rw [hcnt] at huniq
  exact huniq

private theorem updateAbsProjs_removeWaitsOnAll_comm (Ω : LLBCSharp.State)
    (aid ancId : LLBCSharp.AbsId) (projs' : List LLBCSharp.AbsProj) :
    (Ω.removeWaitsOnAll aid).updateAbsProjs ancId projs' =
      (Ω.updateAbsProjs ancId projs').removeWaitsOnAll aid := by
  apply LLBCSharp.State.ext
  · intro id; rfl
  · dsimp only [LLBCSharp.State.removeWaitsOnAll, LLBCSharp.State.updateAbsProjs]
    simp only [List.map_map, Function.comp_def]
    apply List.map_congr_left
    intro B _
    by_cases hB : B.absId == ancId
    · simp [hB, LLBCSharp.RegionAbs.removeWaitsOn]
    · simp [hB, LLBCSharp.RegionAbs.removeWaitsOn]

private theorem releaseAbsProjsI_lift_removeWaitsOnAll {aid : LLBCSharp.AbsId} :
    ∀ {S Ω_p' : LLBCSharp.State} {ps : List LLBCSharp.AbsProj} {links : List LLBCSharp.ProjReleaseLink},
      LLBCSharp.ReleaseAbsProjsI S ps Ω_p' links →
      ∀ {Ω : LLBCSharp.State}, S = Ω.removeWaitsOnAll aid →
        ∃ Ω_p, LLBCSharp.ReleaseAbsProjsI Ω ps Ω_p links ∧ Ω_p.removeWaitsOnAll aid = Ω_p'
  | _, _, _, _, .nil _, Ω, hEq => ⟨Ω, .nil Ω, hEq.symm⟩
  | _, _, _, _, .projBorrows (σ := σ) (R' := R') (ancId := ancId) (A_anc := A_anc') (pre := pre) (suf := suf)
      hanc huniq hprojs huniqSlot huniqLender hmask hnr hdtyChild hdtyAnc hrest, Ω, hEq => by
    rw [hEq] at hanc huniq huniqLender
    obtain ⟨A_anc, hanc', rfl⟩ := findAbs?_removeWaitsOnAll_some hanc
    have huniq' := uniqueAbsAt_of_removeWaitsOnAll huniq
    have huniqLender' : ∀ B ∈ Ω.abs, B.absId ≠ ancId → ∀ p ∈ B.projs,
        ¬ (p.isProjLoans = true ∧ p.symId = σ ∧ p.regions = R') := by
      intro B hB hBne p hp
      exact huniqLender (B.removeWaitsOn aid)
        (by simp [LLBCSharp.State.removeWaitsOnAll]; exact ⟨B, hB, rfl⟩)
        hBne p hp
    obtain ⟨Ω_p, hrest', hpEq⟩ := releaseAbsProjsI_lift_removeWaitsOnAll hrest
      (by rw [hEq, updateAbsProjs_removeWaitsOnAll_comm])
    have hin₁ : (A_anc.removeWaitsOn aid).inSlotData = A_anc.inSlotData := rfl
    have hin₂ : ({ A_anc.removeWaitsOn aid with projs := pre ++ suf } : LLBCSharp.RegionAbs).inSlotData =
        ({ A_anc with projs := pre ++ suf } : LLBCSharp.RegionAbs).inSlotData := rfl
    rw [hin₁, hin₂]
    exact ⟨Ω_p, .projBorrows hanc' huniq' hprojs huniqSlot huniqLender' hmask hnr hdtyChild hdtyAnc hrest', hpEq⟩
  | _, _, _, _, .projBorrowsEmpty (σ := σ) (R' := R') (ancId := ancId) (A_anc := A_anc') (pre := pre) (suf := suf)
      hanc huniq hprojs huniqSlot huniqLender hmask hnr hdtyChild hdtyAnc hrest, Ω, hEq => by
    rw [hEq] at hanc huniq huniqLender
    obtain ⟨A_anc, hanc', rfl⟩ := findAbs?_removeWaitsOnAll_some hanc
    have huniq' := uniqueAbsAt_of_removeWaitsOnAll huniq
    have huniqLender' : ∀ B ∈ Ω.abs, B.absId ≠ ancId → ∀ p ∈ B.projs,
        ¬ (p.isProjLoans = true ∧ p.symId = σ ∧ p.regions = R') := by
      intro B hB hBne p hp
      exact huniqLender (B.removeWaitsOn aid)
        (by simp [LLBCSharp.State.removeWaitsOnAll]; exact ⟨B, hB, rfl⟩)
        hBne p hp
    obtain ⟨Ω_p, hrest', hpEq⟩ := releaseAbsProjsI_lift_removeWaitsOnAll hrest
      (by rw [hEq, updateAbsProjs_removeWaitsOnAll_comm])
    exact ⟨Ω_p, .projBorrowsEmpty hanc' huniq' hprojs huniqSlot huniqLender' hmask hnr hdtyChild hdtyAnc hrest', hpEq⟩

private theorem removeWaitsOnAll_idempotent (Ω : LLBCSharp.State) (aid : LLBCSharp.AbsId) :
    (Ω.removeWaitsOnAll aid).removeWaitsOnAll aid = Ω.removeWaitsOnAll aid := by
  apply LLBCSharp.State.ext
  · intro id; rfl
  · dsimp only [LLBCSharp.State.removeWaitsOnAll]
    simp only [List.map_map, Function.comp_def]
    apply List.map_congr_left
    intro B _
    simp [LLBCSharp.RegionAbs.removeWaitsOn, List.filter_filter]

theorem reorgGen_endAbstractionNested_subst_core {tps : List TyParamDecl}
    {fnRegs : List LLBC.RegionVar} {θ : TySubst} (hval : ValidTySubst tps fnRegs θ)
    {Ω Ω_mid Ω_p : GState} {A : GRegionAbs} {rels : List (LLBCSharp.Unnamed × GVal)}
    (her : ErasedAbsEmptyVals tps θ Ω)
    (hA : Ω.lookupAbs? A.absId = some A)
    (hnoLoans : A.hasNoActiveLoans = true)
    (hwaits : A.waitsOn = [])
    (hnoEdgeOut : ∀ C ∈ Ω.abs, C.absId ≠ A.absId → A.absId ∉ C.edgeOutIds)
    (hrel : ReleaseAbsValsGen tps (Ω.removeAbs A.absId) A.vals Ω_mid rels)
    (hfreshProjs : hrel.freshForProjsGen A.projs)
    (hrelProjs : ReleaseAbsProjsGen tps Ω_mid A.projs Ω_p)
    (huniq : Ω.UniqueAbsAt A.absId)
    (hnotStatic : A.regions.contains LLBCSharp.staticRegion = false) :
    LLBCSharp.ReorgCoreI .llbcSharp
      (substGState tps θ Ω)
      (substGState tps θ (Ω_p.removeWaitsOnAll A.absId)) := by
  by_cases hAe : A.isErased tps θ
  · have hvp := her A (mem_of_find?_eq_some hA) hAe
    rw [hvp.1] at hrel
    cases hrel
    have hmid_eq : substGState tps θ Ω_p = substGState tps θ (Ω.removeAbs A.absId) :=
      releaseAbsProjsGen_subst_eq_self_of_dropped hvp.2 hrelProjs
    have hrem_eq : substGState tps θ (Ω_p.removeWaitsOnAll A.absId) = substGState tps θ Ω := by
      rw [substGState_removeWaitsOnAll_comm, hmid_eq, ← substGState_removeWaitsOnAll_comm,
        substGState_removeAbs_removeWaitsOnAll_of_erased tps θ hA huniq hAe]
    rw [hrem_eq]
    exact LLBCSharp.ReorgCoreI.none
  · have hAner : A.isErased tps θ = false := Bool.eq_false_iff.mpr hAe
    have hfind := substGStateWith_findAbs?_of_not_erased false (fun _ => 0) tps θ hA hAner
    dsimp only [] at hfind
    cases hsubA : substGRegionAbsWith? false (fun _ => 0) tps θ
        ((Ω.abs.filter (fun B => !B.isErased tps θ)).map GRegionAbs.absId) A with
    | none =>
      dsimp only [substGRegionAbsWith?] at hsubA
      simp [hAner] at hsubA
    | some Ac =>
      rw [hsubA] at hfind
      have hAc_id := substGRegionAbsWith?_absId false (fun _ => 0) tps θ _ A Ac hsubA
      have hAc_notStatic : Ac.isStatic = false := by
        dsimp only [substGRegionAbsWith?] at hsubA
        simp only [hAner, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hsubA
        subst hsubA
        dsimp only [LLBCSharp.RegionAbs.isStatic]
        rw [beq_eq_false_iff_ne]
        intro heq
        have hfc := flatMap_mapRegion_containsStatic_false (fun _ htp => hval.not_containsStatic htp) hnotStatic
        rw [heq] at hfc; cases hfc
      have hAc_waits : Ac.waitsOn = [] := by
        dsimp only [substGRegionAbsWith?] at hsubA
        simp only [hAner, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hsubA
        subst hsubA; simp [hwaits]
      have hAc_projs : Ac.projs = A.projs.filterMap (substGAbsProj? tps θ) := by
        dsimp only [substGRegionAbsWith?] at hsubA
        simp only [hAner, Bool.false_eq_true, ↓reduceIte, Bool.false_eq_true, ↓reduceIte,
          Option.some.injEq] at hsubA
        subst hsubA; rfl
      have hAc_vals : Ac.vals = A.vals.map (substGVal θ) := by
        dsimp only [substGRegionAbsWith?] at hsubA
        simp only [hAner, Bool.false_eq_true, ↓reduceIte, Bool.false_eq_true, ↓reduceIte,
          Option.some.injEq] at hsubA
        subst hsubA
        simp [substGVal_eq_substGValWith_false]
      have hAc_noLoans : Ac.hasNoActiveLoans = true :=
        substGRegionAbs?_hasNoActiveLoans tps θ _ hsubA hnoLoans
      have huniq_c : (substGState tps θ Ω).UniqueAbsAt Ac.absId := by
        rw [hAc_id]
        exact substGStateWith_uniqueAbsAt false (fun _ => 0) tps θ huniq
      have hnoAct : A.projs.any GAbsProj.isActiveProj = false := by
        dsimp only [GRegionAbs.hasNoActiveLoans] at hnoLoans
        rw [Bool.and_eq_true, Bool.not_eq_true'] at hnoLoans
        exact hnoLoans.2
      have hfp := ReleaseAbsValsGen.freshForProjs_of_freshForProjsGen tps θ hnoAct hrel hfreshProjs
      obtain ⟨pairs, nestedPairs, shrPairs, hrel_c⟩ :=
        releaseAbsValsGen_subst_nested hval A.projs hrel hfp
      have hrem_eq := substGState_removeAbs_of_not_erased tps θ hA hAner
        (fun C hC hCne => hnoEdgeOut C hC hCne)
      rw [hrem_eq, ← hAc_projs, ← hAc_vals] at hrel_c
      obtain ⟨Ω_mid_c, hrel_c', hmid_eq⟩ :=
        releaseAbsValsNestedI_lift_removeWaitsOnAll hrel_c rfl
      have her_mid : ErasedAbsEmptyVals tps θ Ω_mid :=
        erasedAbsEmptyVals_releaseAbsValsGen tps θ (erasedAbsEmptyVals_removeAbs tps θ her _) hrel
      obtain ⟨links, hrelProjs_c⟩ := releaseAbsProjsGen_subst hval her_mid hrelProjs
      rw [← hmid_eq, ← hAc_projs] at hrelProjs_c
      obtain ⟨Ω_p_c, hrelProjs_c', hp_eq⟩ :=
        releaseAbsProjsI_lift_removeWaitsOnAll hrelProjs_c rfl
      have hpost_eq : substGState tps θ (Ω_p.removeWaitsOnAll A.absId) =
          Ω_p_c.removeWaitsOnAll Ac.absId := by
        rw [substGState_removeWaitsOnAll_comm, ← hp_eq, hAc_id, removeWaitsOnAll_idempotent]
      rw [hpost_eq]
      rw [← hAc_id] at hfind hrel_c'
      exact LLBCSharp.ReorgCoreI.endAbstractionNested (Or.inr rfl) hfind hAc_noLoans hAc_waits
        hrel_c' hrelProjs_c' huniq_c hAc_notStatic

/-- Concrete `updateAbsListMulti` preserving each abstraction's `noPureShr` flag
    (before `noShrPipeSymB` tainting). -/
def updateAbsListMultiKeepNoPureShr (Ω : LLBCSharp.State)
    (targets : List LLBCSharp.SplitPendingTarget) (v_gb : LLBCSharp.Val) (τ_in : LLBCSharp.Ty) :
    LLBCSharp.State :=
  { Ω with
    abs := Ω.abs.map fun A =>
      match targets.find? (fun t => t.pipeId == A.absId) with
      | some t =>
        let (_, pipeVals, pipeProjs) := LLBCSharp.splitPendingByTyDag t.R_reg v_gb τ_in
        { A with vals := A.vals ++ pipeVals, projs := t.pre_p ++ t.suf_p ++ pipeProjs }
      | none => A }

/-- `noPureShr`-compatibility guard allowing `updateAbsListMultiKeepNoPureShr` to coincide with
    `LLBCSharp.updateAbsListMulti` (each target pipe is either already tainted or receives no
    shared-borrow projection). -/
def ReorgGen.splitPendingTaintOk (tps : List TyParamDecl) (θ : TySubst)
    (Ω₂ : GState) (v_gb : GVal) (targets : List GSplitPendingTarget) : Prop :=
  let targets_c := targets.map (substGSplitPendingTarget tps θ)
  let Ω₂_c := substGState tps θ Ω₂
  let v_gb_c := substGVal θ v_gb
  ∀ A ∈ Ω₂_c.abs, ∀ t, targets_c.find? (fun t => t.pipeId == A.absId) = some t →
    A.noPureShr = true ∨ LLBCSharp.noShrPipeSymB t.R_reg v_gb_c = true

theorem updateAbsListMultiKeepNoPureShr_eq_updateAbsListMulti
    (Ω : LLBCSharp.State) (targets : List LLBCSharp.SplitPendingTarget)
    (v_gb : LLBCSharp.Val) (τ_in : LLBCSharp.Ty)
    (htaint : ∀ A ∈ Ω.abs, ∀ t, targets.find? (fun t => t.pipeId == A.absId) = some t →
      A.noPureShr = true ∨ LLBCSharp.noShrPipeSymB t.R_reg v_gb = true) :
    updateAbsListMultiKeepNoPureShr Ω targets v_gb τ_in =
      LLBCSharp.updateAbsListMulti Ω targets v_gb τ_in := by
  dsimp only [updateAbsListMultiKeepNoPureShr, LLBCSharp.updateAbsListMulti]
  congr 1
  refine List.map_congr_left fun A hA => ?_
  cases hf : targets.find? (fun t => t.pipeId == A.absId) with
  | none => rfl
  | some t =>
    rcases htaint A hA t hf with hnp | hns
    · simp [hnp]
    · simp [hns]

/-- Side-conditions needed for `ReorgGen.splitPendingMutBorrow` (`expandRefMut = false`) to lower
    to `ReorgCoreI.splitPendingMutBorrowMulti` (modulo `noPureShr` tainting, which is guarded by
    `ReorgGen.splitPendingTaintOk`). -/
def ReorgGen.splitPendingValid (tps : List TyParamDecl) (θ : TySubst)
    (Ω₂ : GState) (h_loan : GHole) (ℓ : LLBC.Loan) (τ_in : GTy) (v_gb : GVal)
    (targets : List GSplitPendingTarget) : Prop :=
  let targets_c := targets.map (substGSplitPendingTarget tps θ)
  let R_all_g := targets.flatMap GSplitPendingTarget.R_reg
  let R_all_c := targets_c.flatMap LLBCSharp.SplitPendingTarget.R_reg
  let Ω₂_c := substGState tps θ Ω₂
  let v_gb_c := substGVal θ v_gb
  let τ_in_c := substGTySym θ τ_in
  targets_c.Pairwise (fun t₁ t₂ => t₁.R_reg.Disjoint t₂.R_reg) ∧
  (τ_in_c.hasBorrows = true ∧ τ_in_c.nestedMutShapeOk = true) ∧
  v_gb_c.canSplitPendingMut = true ∧
  substGVal θ (splitPendingByTyGen tps R_all_g v_gb τ_in).1 =
    (splitPendingByTyDag R_all_c v_gb_c τ_in_c).1 ∧
  substGState tps θ (updateGAbsListMulti tps Ω₂ targets v_gb τ_in) =
    updateAbsListMultiKeepNoPureShr Ω₂_c targets_c v_gb_c τ_in_c ∧
  (∀ t ∈ targets, ∃ A_pipe,
    Ω₂.lookupAbs? t.pipeId = some A_pipe ∧
    A_pipe.isErased tps θ = false ∧
    !(t.R_reg.flatMap (mapRegion tps θ)).isEmpty = true ∧
    (match (substGHole h_loan).root with
      | .abs absId _ =>
        (A_pipe.waitsOn.filter ((Ω₂.abs.filter (fun B => !B.isErased tps θ)).map GRegionAbs.absId).contains).contains absId
      | _ => true) = true) ∧
  LLBCSharp.SplitPendingArgOKDag R_all_c v_gb_c τ_in_c = true ∧
  (∀ B ∈ Ω₂_c.abs,
    ∀ p ∈ (match targets_c.find? (fun t => t.pipeId == B.absId) with
      | some t => t.pre_p ++ t.suf_p
      | none => B.projs),
      ¬ (p.isPendingProjBorrows = true ∧
        (p.containsLoan ℓ = true ∨
          ∃ t ∈ targets_c, ∃ ℓ' τ' R',
            LLBCSharp.AbsProj.pendingProjBorrows ℓ' τ' R' ∈ (splitPendingByTyDag t.R_reg v_gb_c τ_in_c).2.2 ∧
            p.containsLoan ℓ' = true))) ∧
  (∀ t ∈ targets_c, LLBCSharp.SplitPendingTargetNoOverlap t.R_reg v_gb_c τ_in_c = true) ∧
  (∀ ℓ_m ∈ LLBCSharp.nestedBorrowMutIds v_gb_c τ_in_c, ∀ B ∈ Ω₂_c.abs, ∀ p ∈ B.projs,
    ¬ (p.isPendingProjLoans = true ∧ p.containsLoan ℓ_m = true))

/-- Concrete lowering of `ReorgGen.splitPendingMutBorrow` (`expandRefMut = false`) into
    `ReorgCoreI.splitPendingMutBorrowMulti`. -/
theorem reorgGen_splitPendingMutBorrow_subst_core (tps : List TyParamDecl) (θ : TySubst)
    {Ω Ω₁ Ω₂ : GState} {h_loan h_borrow : GHole}
    {ℓ : LLBC.Loan} {τ_in : GTy} {v_gb : GVal} {targets : List GSplitPendingTarget}
    (her : ErasedAbsEmptyVals tps θ Ω)
    (htargets_ne : targets ≠ [])
    (htargets_nd : (targets.map GSplitPendingTarget.pipeId).Nodup)
    (hloan : Ω.lookupHole? h_loan = some (.loanMut ℓ τ_in))
    (hloanAbs : h_loan.insideAbs = true)
    (hbor : Ω.lookupHole? h_borrow = some (.borrowMut ℓ v_gb))
    (hnotInBor : h_borrow.insideBorrowedValue = false)
    (hnotInAbs : h_borrow.insideAbs = false)
    (hupd₁ : Ω.updateHole? h_borrow (.bot (.refMut 0 v_gb.ty)) = some Ω₁)
    (hupd₂ : Ω₁.updateHole? h_loan (splitPendingByTyGen tps (targets.flatMap GSplitPendingTarget.R_reg) v_gb τ_in).1 = some Ω₂)
    (hpipes : ∀ t ∈ targets, ∃ A_pipe, Ω₂.lookupAbs? t.pipeId = some A_pipe ∧ Ω₂.UniqueAbsAt t.pipeId ∧
      A_pipe.projs = t.pre_p ++ [.pendingProjBorrows ℓ τ_in t.R_reg] ++ t.suf_p)
    (huniqLoan : h_loan.UniqueAbsIn Ω)
    (hvalid : ReorgGen.splitPendingValid tps θ Ω₂ h_loan ℓ τ_in v_gb targets)
    (htaint : ReorgGen.splitPendingTaintOk tps θ Ω₂ v_gb targets) :
    LLBCSharp.ReorgCoreI .llbcSharp (substGState tps θ Ω)
      (substGState tps θ (updateGAbsListMulti tps Ω₂ targets v_gb τ_in)) := by
  rcases hvalid with
    ⟨hdisj_c, hborTy_c, hcanSplit_c, hsp_outer, hup_eq, hpipes_ex,
      hsplitOK_c, hnoOtherPend_c, hnoOverlap_c, hnoPendNested_c⟩
  have hclean_loan := lookupHole?_some_isRootedClean hloan
  have hclean_bor := lookupHole?_some_isRootedClean hbor
  have huniq_bor : h_borrow.UniqueAbsIn Ω :=
    GHole.uniqueAbsIn_of_insideAbs_false Ω hnotInAbs
  have hupd₁_c := substGStateWith_updateHole? false (fun _ => 0) tps θ her huniq_bor hupd₁
  have hbot : substGValWith false (fun _ => 0) θ (.bot (.refMut 0 v_gb.ty)) =
      .bot (.refMut 0 (substGVal θ v_gb).ty) := by
    simp [substGValWith, substGVal_ty_eq]
  rw [hbot] at hupd₁_c
  have her₁ := erasedAbsEmptyVals_updateHole? tps θ her huniq_bor hupd₁
  have huniq_loan₁ : h_loan.UniqueAbsIn Ω₁ :=
    updateHole?_preserves_uniqueAbsIn hupd₁ huniqLoan
  have hupd₂_c := substGStateWith_updateHole? false (fun _ => 0) tps θ her₁ huniq_loan₁ hupd₂
  change _ = some (substGState tps θ Ω₂) at hupd₂_c
  rw [show substGValWith false (fun _ => 0) θ _ = substGVal θ _ from rfl, hsp_outer] at hupd₂_c
  rw [hup_eq, updateAbsListMultiKeepNoPureShr_eq_updateAbsListMulti _ _ _ _ htaint]
  have hloan_c := substGStateWith_lookupHole? false (fun _ => 0) tps θ her hloan
  have hbor_c := substGStateWith_lookupHole? false (fun _ => 0) tps θ her hbor
  dsimp only [substGValWith] at hloan_c hbor_c
  refine LLBCSharp.ReorgCoreI.splitPendingMutBorrowMulti
    (by simp [htargets_ne])
    (by simpa [List.map_map, Function.comp_def, substGSplitPendingTarget] using htargets_nd)
    hdisj_c hloan_c
    (by simpa [substGHole_insideAbs hclean_loan] using hloanAbs)
    hbor_c
    (by simpa [substGHole_insideBorrowedValue hclean_bor] using hnotInBor)
    (by simpa [substGHole_insideAbs hclean_bor] using hnotInAbs)
    hborTy_c hcanSplit_c hupd₁_c hupd₂_c ?_
    (substGStateWith_uniqueAbsIn false (fun _ => 0) tps θ hclean_loan huniqLoan)
    hsplitOK_c hnoOtherPend_c hnoOverlap_c hnoPendNested_c
  intro tc htc
  simp only [List.mem_map] at htc
  rcases htc with ⟨t, ht, rfl⟩
  obtain ⟨A_pipe, hlookPipe, huniqPipe, hprojsPipe⟩ := hpipes t ht
  obtain ⟨A_pipe', hlookPipe', hnerPipe, hregNE, hwaitsPipe⟩ := hpipes_ex t ht
  have hEqA : A_pipe' = A_pipe := by rw [hlookPipe] at hlookPipe'; cases hlookPipe'; rfl
  subst hEqA
  have hfind_c := substGStateWith_findAbs?_of_not_erased false (fun _ => 0) tps θ hlookPipe hnerPipe
  dsimp only [] at hfind_c
  cases hsubP : substGRegionAbsWith? false (fun _ => 0) tps θ
      ((Ω₂.abs.filter (fun B => !B.isErased tps θ)).map GRegionAbs.absId) A_pipe' with
  | none =>
    dsimp only [substGRegionAbsWith?] at hsubP
    simp [hnerPipe] at hsubP
  | some Ap_c =>
    rw [hsubP] at hfind_c
    refine ⟨Ap_c, hfind_c, substGStateWith_uniqueAbsAt false (fun _ => 0) tps θ huniqPipe, ?_, ?_⟩
    · dsimp only [substGRegionAbsWith?] at hsubP
      simp only [hnerPipe, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hsubP
      subst hsubP
      have hne : (List.flatMap (mapRegion tps θ) t.R_reg).isEmpty = false := by
        simpa using hregNE
      simp only [hprojsPipe, List.filterMap_append, List.filterMap_cons, substGSplitPendingTarget]
      rw [substGAbsProj?]
      simp [hne]
    · dsimp only [substGRegionAbsWith?] at hsubP
      simp only [hnerPipe, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hsubP
      subst hsubP
      exact hwaitsPipe

/-- Residual concrete lowering conditions for `ReorgGen` constructors whose side-conditions
    cannot be expressed purely generically (`expandRefMut = true` loan freshness / `noPending`,
    `preservesExactTy`, or `splitPendingValid`). All other guards are now inside `ReorgGen`. -/
def ReorgGen.validForConcrete (expandRefMut : Bool) (loanOf : LLBCSharp.SymId → LLBC.Loan)
    (tps : List TyParamDecl) (θ : TySubst) :
    ∀ {Ω Ω' : GState}, ReorgGen tps Ω Ω' → Prop
  | _, _, .refl _ => True
  | _, _, .trans h₀₁ h₁₂ =>
    h₀₁.validForConcrete expandRefMut loanOf tps θ ∧
    h₁₂.validForConcrete expandRefMut loanOf tps θ
  | _, _, .endMutBorrow (v := v) _ _ _ _ _ _ _ _ _ _ _ _ _ _ =>
    v.preservesExactTy expandRefMut θ = true
  | _, _, .endShrBorrow _ _ _ _ _ _ => True
  | _, _, .endSharedLoan (h := h) (ℓ := ℓ) _ _ _ _ _ _ _ =>
    h.insideAbs = true → expandRefMut = true → ∀ σ, loanOf σ ≠ ℓ
  | _, _, .activateReserved (ℓ := ℓ) _ _ _ _ _ _ _ _ _ _ _ _ _ =>
    expandRefMut = true → ∀ σ, loanOf σ ≠ ℓ
  | _, _, .endAbstraction _ _ _ _ _ hrel _ _ _ =>
    expandRefMut = true → hrel.noPending
  | _, _, .endAbstractionNested _ _ _ _ _ _ _ _ _ =>
    expandRefMut = false
  | _, _, .splitPendingMutBorrow (Ω₂ := Ω₂) (h_loan := h_loan)
      (ℓ := ℓ) (τ_in := τ_in) (v_gb := v_gb) (targets := targets)
      _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ =>
    expandRefMut = false ∧
    ReorgGen.splitPendingValid tps θ Ω₂ h_loan ℓ τ_in v_gb targets ∧
    ReorgGen.splitPendingTaintOk tps θ Ω₂ v_gb targets
  | _, _, .dropStaticMut .. => True
  | _, _, .dropStaticLoanMut (ℓ := ℓ) .. =>
    expandRefMut = true → ∀ σ, loanOf σ ≠ ℓ
  | _, _, .dropStaticLoanShr .. => False
  | _, _, .freezeStatic (ℓ_leak := ℓ_leak) .. =>
    expandRefMut = true → ∀ σ, loanOf σ ≠ ℓ_leak
  | _, _, .clearStaticAbs .. => True

/-- Pure generic predicate stating that a `ReorgGen` derivation does not use `.splitPendingMutBorrow`. -/
def ReorgGen.noSplitPending {tps : List TyParamDecl} :
    ∀ {Ω Ω' : GState}, ReorgGen tps Ω Ω' → Prop
  | _, _, .refl _ => True
  | _, _, .trans h₀₁ h₁₂ => h₀₁.noSplitPending ∧ h₁₂.noSplitPending
  | _, _, .endMutBorrow _ _ _ _ _ _ _ _ _ _ _ _ _ _ => True
  | _, _, .endShrBorrow _ _ _ _ _ _ => True
  | _, _, .endSharedLoan _ _ _ _ _ _ _ => True
  | _, _, .activateReserved _ _ _ _ _ _ _ _ _ _ _ _ _ => True
  | _, _, .endAbstraction _ _ _ _ _ _ _ _ _ => True
  | _, _, .endAbstractionNested _ _ _ _ _ _ _ _ _ => True
  | _, _, .splitPendingMutBorrow _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => False
  | _, _, .dropStaticMut .. => True
  | _, _, .dropStaticLoanMut .. => True
  | _, _, .dropStaticLoanShr .. => False
  | _, _, .freezeStatic .. => True
  | _, _, .clearStaticAbs .. => True

theorem reorgGen_validForConcrete_of_noSplit (tps : List TyParamDecl) (θ : TySubst) :
    ∀ {Ω Ω' : GState} (h : ReorgGen tps Ω Ω'),
      h.noSplitPending → h.validForConcrete false (fun _ => 0) tps θ
  | _, _, .refl _, _ => trivial
  | _, _, .trans h₀₁ h₁₂, hns => by
    dsimp [ReorgGen.noSplitPending] at hns
    dsimp [ReorgGen.validForConcrete]
    exact ⟨reorgGen_validForConcrete_of_noSplit tps θ h₀₁ hns.1,
      reorgGen_validForConcrete_of_noSplit tps θ h₁₂ hns.2⟩
  | _, _, .endMutBorrow (v := v) _ _ _ _ _ _ _ _ _ _ _ _ _ _, _ =>
    GVal.preservesExactTy_of_false θ v
  | _, _, .endShrBorrow _ _ _ _ _ _, _ => trivial
  | _, _, .endSharedLoan _ _ _ _ _ _ _, _ => fun _ h => by cases h
  | _, _, .activateReserved _ _ _ _ _ _ _ _ _ _ _ _ _, _ => fun h => by cases h
  | _, _, .endAbstraction _ _ _ _ _ _ _ _ _, _ => fun h => by cases h
  | _, _, .endAbstractionNested _ _ _ _ _ _ _ _ _, _ => rfl
  | _, _, .splitPendingMutBorrow _ _ _ _ _ _ _ _ _ _ _ _ _ _ _, hs => False.elim hs
  | _, _, .dropStaticMut .., _ => trivial
  | _, _, .dropStaticLoanMut .., _ => fun h => by cases h
  | _, _, .dropStaticLoanShr .., hs => False.elim hs
  | _, _, .freezeStatic .., _ => fun h => by cases h
  | _, _, .clearStaticAbs .., _ => trivial

theorem reorgGen_erasedAbsEmptyVals (expandRefMut : Bool) (loanOf : LLBCSharp.SymId → LLBC.Loan)
    (tps : List TyParamDecl) (θ : TySubst) :
    ∀ {Ω Ω' : GState} (h : ReorgGen tps Ω Ω'),
      ErasedAbsEmptyVals tps θ Ω → h.validForConcrete expandRefMut loanOf tps θ →
      ErasedAbsEmptyVals tps θ Ω'
  | _, _, .refl _, her, _ => her
  | _, _, .trans h₀₁ h₁₂, her, hvc =>
    reorgGen_erasedAbsEmptyVals expandRefMut loanOf tps θ h₁₂
      (reorgGen_erasedAbsEmptyVals expandRefMut loanOf tps θ h₀₁ her hvc.1) hvc.2
  | Ω, _, .endMutBorrow _ _ _ hnotInAbs _ hupd₁ hupd₂ _ _ _ _ huniq _ _, her, _ => by
    have huniq_b := GHole.uniqueAbsIn_of_insideAbs_false Ω hnotInAbs
    have her₁ := erasedAbsEmptyVals_updateHole? tps θ her huniq_b hupd₁
    exact erasedAbsEmptyVals_updateHole? tps θ her₁ (updateHole?_preserves_uniqueAbsIn hupd₁ huniq) hupd₂
  | Ω, _, .endShrBorrow _ _ _ hnotInAbs _ hupd, her, _ =>
    erasedAbsEmptyVals_updateHole? tps θ her (GHole.uniqueAbsIn_of_insideAbs_false Ω hnotInAbs) hupd
  | _, _, .endSharedLoan _ _ hupd _ _ huniq _, her, _ =>
    erasedAbsEmptyVals_updateHole? tps θ her huniq hupd
  | Ω, _, .activateReserved (Ω₃ := Ω₃) _ _ hloanNotAbs hborNotAbs _ _ _ _ _ hupd₁ hupd₂ _ _, her, _ => by
    have huniq_b := GHole.uniqueAbsIn_of_insideAbs_false Ω hborNotAbs
    have her₃ := erasedAbsEmptyVals_updateHole? tps θ her huniq_b hupd₁
    exact erasedAbsEmptyVals_updateHole? tps θ her₃
      (GHole.uniqueAbsIn_of_insideAbs_false Ω₃ hloanNotAbs) hupd₂
  | _, _, .endAbstraction _ _ _ _ _ hrel _ _ _, her, _ =>
    erasedAbsEmptyVals_releaseAbsValsGen tps θ (erasedAbsEmptyVals_removeAbs tps θ her _) hrel
  | _, _, .endAbstractionNested (A := A) _ _ _ _ hrel _ hrelProjs _ _, her, _ =>
    erasedAbsEmptyVals_removeWaitsOnAll tps θ
      (erasedAbsEmptyVals_releaseAbsProjsGen tps θ
        (erasedAbsEmptyVals_releaseAbsValsGen tps θ (erasedAbsEmptyVals_removeAbs tps θ her _) hrel)
        hrelProjs)
      A.absId
  | Ω, _, .splitPendingMutBorrow _ _ _ _ _ _ _ hnotInAbs _ _ _ hupd₁ hupd₂ hpipes huniqLoan, her, hvc => by
    have huniq_b := GHole.uniqueAbsIn_of_insideAbs_false Ω hnotInAbs
    have her₁ := erasedAbsEmptyVals_updateHole? tps θ her huniq_b hupd₁
    have her₂ := erasedAbsEmptyVals_updateHole? tps θ her₁ (updateHole?_preserves_uniqueAbsIn hupd₁ huniqLoan) hupd₂
    have hpipes_ner := hvc.2.1.2.2.2.2.2.1
    refine updateGAbsListMulti_preserves_erasedAbsEmptyVals tps θ her₂ (fun t ht => ?_)
    obtain ⟨A_pipe, hlook, huniqPipe, _⟩ := hpipes t ht
    obtain ⟨A_pipe', hlook', hner, _, _⟩ := hpipes_ner t ht
    have hEq : A_pipe' = A_pipe := by rw [hlook] at hlook'; cases hlook'; rfl
    subst hEq
    exact ⟨A_pipe', hlook, huniqPipe, hner⟩
  | Ω, _, .dropStaticMut _ _ hnotInAbs _ _ _ _ _ _ _ _ hupd, her, _ =>
    erasedAbsEmptyVals_updateHole? tps θ her (GHole.uniqueAbsIn_of_insideAbs_false Ω hnotInAbs) hupd
  | _, _, .dropStaticLoanMut hA hnotImp _ _ _ _ _ _ huniq, her, _ =>
    erasedAbsEmptyVals_updateAbsVals tps θ her hA huniq
      (by simp [GRegionAbs.isErased, hnotImp]) _
  | _, _, .dropStaticLoanShr hA hnotImp _ _ _ _ _ _ _ huniq _, her, _ =>
    erasedAbsEmptyVals_updateAbsVals tps θ her hA huniq
      (by simp [GRegionAbs.isErased, hnotImp]) _
  | Ω, _, .freezeStatic _ _ hnotInAbs _ _ hupd _ hA hnotImp _ _ _ _ _ _ huniq _ _, her, _ => by
    have her₁ := erasedAbsEmptyVals_updateHole? tps θ her
      (GHole.uniqueAbsIn_of_insideAbs_false Ω hnotInAbs) hupd
    exact erasedAbsEmptyVals_updateAbsVals tps θ her₁ hA huniq
      (by simp [GRegionAbs.isErased, hnotImp]) _
  | _, _, .clearStaticAbs (A := A) _ _ _ _ _ _ _ _ _, her, _ =>
    erasedAbsEmptyVals_removeAbs tps θ her A.absId

theorem reorgGen_substWith_core (expandRefMut : Bool) (loanOf : LLBCSharp.SymId → LLBC.Loan)
    {tps : List TyParamDecl} {fnRegs : List LLBC.RegionVar} {θ : TySubst}
    (hval : ValidTySubst tps fnRegs θ) :
    ∀ {Ω Ω' : GState} (h : ReorgGen tps Ω Ω'),
      ErasedAbsEmptyVals tps θ Ω → h.validForConcrete expandRefMut loanOf tps θ →
      LLBCSharp.ReorgCoreI .llbcSharp
        (substGStateWith expandRefMut loanOf tps θ Ω)
        (substGStateWith expandRefMut loanOf tps θ Ω')
  | _, _, .refl _, _, _ => LLBCSharp.ReorgCoreI.none
  | _, _, .trans h₀₁ h₁₂, her, hvc =>
    LLBCSharp.ReorgCoreI.seq
      (reorgGen_substWith_core expandRefMut loanOf hval h₀₁ her hvc.1)
      (reorgGen_substWith_core expandRefMut loanOf hval h₁₂
        (reorgGen_erasedAbsEmptyVals expandRefMut loanOf tps θ h₀₁ her hvc.1) hvc.2)
  | Ω, _, .endMutBorrow (τ := τ) (v := v)
      hloan hbor hnotInBor hnotInAbs hvalid hupd₁ hupd₂ hsize hty hplain hnr huniq hnoPend hnotStatic,
      her, hvc => by
    have hclean_loan := lookupHole?_some_isRootedClean hloan
    have hclean_bor := lookupHole?_some_isRootedClean hbor
    have huniq_b := GHole.uniqueAbsIn_of_insideAbs_false Ω hnotInAbs
    have hupd₁_c := substGStateWith_updateHole? expandRefMut loanOf tps θ her huniq_b hupd₁
    have hbot : substGValWith expandRefMut loanOf θ (.bot (.refMut 0 v.ty)) =
        .bot (.refMut 0 (substGValWith expandRefMut loanOf θ v).ty) := by
      simp [substGValWith, substGValWith_ty_eq expandRefMut loanOf θ v hvc]
    rw [hbot] at hupd₁_c
    have her₁ := erasedAbsEmptyVals_updateHole? tps θ her huniq_b hupd₁
    have huniq_l₁ := updateHole?_preserves_uniqueAbsIn hupd₁ huniq
    have hupd₂_c := substGStateWith_updateHole? expandRefMut loanOf tps θ her₁ huniq_l₁ hupd₂
    have hloan_c := substGStateWith_lookupHole? expandRefMut loanOf tps θ her hloan
    have hbor_c := substGStateWith_lookupHole? expandRefMut loanOf tps θ her hbor
    dsimp only [substGValWith] at hloan_c hbor_c
    refine LLBCSharp.ReorgCoreI.endMutBorrow hloan_c hbor_c
      (by simpa [substGHole_insideBorrowedValue hclean_bor] using hnotInBor)
      (by simpa [substGHole_insideAbs hclean_bor] using hnotInAbs)
      (substGValWith_canEndMutBor expandRefMut loanOf θ hvalid)
      hupd₁_c hupd₂_c
      (substGValWith_sizeof_of_sizeEq expandRefMut loanOf θ (sizeEqBool_sound hsize))
      ?_
      (substGStateWith_uniqueAbsIn expandRefMut loanOf tps θ hclean_loan huniq)
      ?_
      (substGStateWith_noPendingProjBorrows expandRefMut loanOf tps θ hnoPend)
      ?_
      (substGHole_insideStaticAbs_false expandRefMut loanOf (fun _ htp => hval.not_containsStatic htp)
        hclean_loan huniq hnotStatic)
    · intro hAbs
      rw [substGHole_insideAbs hclean_loan] at hAbs
      exact substGValWith_hasPlainTy expandRefMut loanOf hval (hplain hAbs).1 hty (hplain hAbs).2
        (noRawPtrRegionsGen_imp_of_hasBorrows_false tps τ (hnr hAbs) (hplain hAbs).2)
    · simpa [LLBCSharp.eqUpToRegions_eraseRegions_left_iff] using
        LLBCSharp.EqUpToRegions.trans (substGValWith_ty expandRefMut loanOf θ v)
          (eqUpToRegions_substGTySym_of_eqUpToRegions hty θ)
    · intro hAbs
      rw [substGHole_insideAbs hclean_loan] at hAbs
      simp [substGTySym_hasBorrows_false_of_hasBorrowsOf_false hval (hplain hAbs).2]
  | Ω, _, .endShrBorrow hlook hv hnotInBor hnotInAbs hloan hupd, her, _ => by
    have hclean := lookupHole?_some_isRootedClean hlook
    have huniq := GHole.uniqueAbsIn_of_insideAbs_false Ω hnotInAbs
    have hupd_c := substGStateWith_updateHole? expandRefMut loanOf tps θ her huniq hupd
    have hlook_c := substGStateWith_lookupHole? expandRefMut loanOf tps θ her hlook
    have hloan_c := substGStateWith_lookupHole? expandRefMut loanOf tps θ her hloan
    dsimp only [substGValWith] at hloan_c
    rcases hv with ⟨τ_b, rfl | rfl⟩
    · exact LLBCSharp.ReorgCoreI.endSharedReservedBorrow hlook_c
        ⟨substGTySym θ τ_b, Or.inl rfl⟩
        (by simpa [substGHole_insideBorrowedValue hclean] using hnotInBor)
        (by simpa [substGHole_insideAbs hclean] using hnotInAbs)
        hloan_c hupd_c
    · exact LLBCSharp.ReorgCoreI.endSharedReservedBorrow hlook_c
        ⟨substGTySym θ τ_b, Or.inr rfl⟩
        (by simpa [substGHole_insideBorrowedValue hclean] using hnotInBor)
        (by simpa [substGHole_insideAbs hclean] using hnotInAbs)
        hloan_c hupd_c
  | Ω, Ω', .endSharedLoan hlook hnoBor hupd hfres_abs hnoTopBsr huniq hnotStatic, her, hvc => by
    have hclean := lookupHole?_some_isRootedClean hlook
    have hlook_c := substGStateWith_lookupHole? expandRefMut loanOf tps θ her hlook
    dsimp only [substGValWith] at hlook_c
    refine LLBCSharp.ReorgCoreI.endSharedLoan hlook_c
      (substGStateWith_not_containsBorrowShrRes expandRefMut loanOf tps θ hnoBor)
      (substGStateWith_updateHole? expandRefMut loanOf tps θ her huniq hupd)
      ?_ (substGStateWith_uniqueAbsIn expandRefMut loanOf tps θ hclean huniq) ?_
      (fun hst => by
        rw [substGHole_insideSharedValue hclean]
        exact hnotStatic (substGHole_insideStaticAbs_imp_true expandRefMut loanOf
          (fun _ htp => hval.not_containsStatic htp) hclean huniq hst))
    · intro hAbs
      rw [substGHole_insideAbs hclean] at hAbs
      exact substGStateWith_freshLoan expandRefMut loanOf tps θ (hvc hAbs) (hfres_abs hAbs)
    · intro hAbs
      rw [substGHole_insideAbs hclean] at hAbs
      simpa [substGValWith_hasTopBorrowShrRes] using hnoTopBsr hAbs
  | Ω, _, .activateReserved (Ω₁ := Ω₁) (Ω₃ := Ω₃) (v := v) hloan hbor hloanNotAbs hborNotAbs hvalid hnotInShr
      hclear₁ hclear₂ hnoLoan hupd₁ hupd₂ hsize hty, her, hvc => by
    have hclean_l := lookupHole?_some_isRootedClean hloan
    have hclean_b := lookupHole?_some_isRootedClean hbor
    have huniq_b := GHole.uniqueAbsIn_of_insideAbs_false Ω hborNotAbs
    have hclear₁_c := substGStateWith_updateHole? expandRefMut loanOf tps θ her huniq_b hclear₁
    have her₁ := erasedAbsEmptyVals_updateHole? tps θ her huniq_b hclear₁
    have huniq_l₁ := GHole.uniqueAbsIn_of_insideAbs_false Ω₁ hloanNotAbs
    have hclear₂_c := substGStateWith_updateHole? expandRefMut loanOf tps θ her₁ huniq_l₁ hclear₂
    have hupd₁_c := substGStateWith_updateHole? expandRefMut loanOf tps θ her huniq_b hupd₁
    have her₃ := erasedAbsEmptyVals_updateHole? tps θ her huniq_b hupd₁
    have huniq_l₃ := GHole.uniqueAbsIn_of_insideAbs_false Ω₃ hloanNotAbs
    have hupd₂_c := substGStateWith_updateHole? expandRefMut loanOf tps θ her₃ huniq_l₃ hupd₂
    have hloan_c := substGStateWith_lookupHole? expandRefMut loanOf tps θ her hloan
    have hbor_c := substGStateWith_lookupHole? expandRefMut loanOf tps θ her hbor
    dsimp only [substGValWith] at hloan_c hbor_c hclear₁_c hupd₁_c hupd₂_c
    exact LLBCSharp.ReorgCoreI.activateReserved hloan_c hbor_c
      (by simpa [substGHole_insideAbs hclean_l] using hloanNotAbs)
      (by simpa [substGHole_insideAbs hclean_b] using hborNotAbs)
      (substGValWith_canEndMutBor expandRefMut loanOf θ hvalid)
      (by simpa [substGHole_insideSharedValue hclean_l] using hnotInShr)
      hclear₁_c hclear₂_c
      (substGStateWith_freshLoan expandRefMut loanOf tps θ hvc hnoLoan)
      hupd₁_c hupd₂_c
      (substGValWith_sizeof_of_sizeEq expandRefMut loanOf θ (sizeEqBool_sound hsize))
      (by rw [LLBCSharp.stateValTy_eq, LLBCSharp.eqUpToRegions_eraseRegions_left_iff]
          exact LLBCSharp.EqUpToRegions.trans (substGValWith_ty expandRefMut loanOf θ v)
            (eqUpToRegions_substGTySym_of_eqUpToRegions hty θ))
  | _, _, .endAbstraction hA hnoLoans hwaits hnoWaiter hnoEdgeOut hrel hprojs huniq hnotStatic, her, hvc =>
    reorgGen_endAbstraction_substWith_core expandRefMut loanOf hval her hA hnoLoans hwaits
      hnoWaiter hnoEdgeOut hrel hprojs huniq hnotStatic hvc
  | _, _, .endAbstractionNested hA hnoLoans hwaits hnoEdgeOut hrel hfreshProjs hrelProjs huniq hnotStatic,
      her, hvc => by
    subst hvc
    rw [substGState_eq_substGStateWith_false loanOf tps θ,
        substGState_eq_substGStateWith_false loanOf tps θ]
    exact reorgGen_endAbstractionNested_subst_core hval her hA hnoLoans hwaits hnoEdgeOut
      hrel hfreshProjs hrelProjs huniq hnotStatic
  | _, _, .splitPendingMutBorrow htne hnd _ hloan hloanAbs hbor hnotInBor hnotInAbs _ _ _ hupd₁ hupd₂ hpipes huniqLoan,
      her, hvc => by
    rcases hvc with ⟨heFalse, hspValid, htaint⟩
    subst heFalse
    rw [substGState_eq_substGStateWith_false loanOf tps θ,
        substGState_eq_substGStateWith_false loanOf tps θ]
    exact reorgGen_splitPendingMutBorrow_subst_core tps θ her htne hnd hloan hloanAbs hbor
      hnotInBor hnotInAbs hupd₁ hupd₂ hpipes huniqLoan hspValid htaint
  | Ω, _, .dropStaticMut (v_plain := v_plain) (A := A) (τ := τ) (ℓ := ℓ)
      hlook hnotInBor hnotInAbs hplain hA hnotImp hregs hnoImpStatic hloan hnoBor hnr hupd, her, _ => by
    have hclean := lookupHole?_some_isRootedClean hlook
    have huniq_b := GHole.uniqueAbsIn_of_insideAbs_false Ω hnotInAbs
    have hlook_c := substGStateWith_lookupHole? expandRefMut loanOf tps θ her hlook
    dsimp only [substGValWith] at hlook_c
    have hupd_c := substGStateWith_updateHole? expandRefMut loanOf tps θ her huniq_b hupd
    have hbot : substGValWith expandRefMut loanOf θ (.bot (.refMut 0 v_plain.ty)) =
        .bot (.refMut 0 (substGValWith expandRefMut loanOf θ v_plain).ty) := by
      simp [substGValWith, substGValWith_ty_eq_of_isPlain expandRefMut loanOf θ hplain]
    rw [hbot] at hupd_c
    have hAner : A.isErased tps θ = false := by simp [GRegionAbs.isErased, hnotImp]
    let keptIds := (Ω.abs.filter (fun B => !B.isErased tps θ)).map GRegionAbs.absId
    cases hsubA : substGRegionAbsWith? expandRefMut loanOf tps θ keptIds A with
    | none =>
      dsimp only [substGRegionAbsWith?] at hsubA; simp [hAner] at hsubA
    | some Ac =>
      have hAc_mem : Ac ∈ (substGStateWith expandRefMut loanOf tps θ Ω).abs :=
        List.mem_filterMap.mpr ⟨A, hA, hsubA⟩
      have hAc_static : Ac.isStatic = true := by
        dsimp only [substGRegionAbsWith?] at hsubA
        simp only [hAner, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hsubA
        subst hsubA
        simp [LLBCSharp.RegionAbs.isStatic, hregs,
          mapRegion_staticRegion_of_noImpStatic θ hnoImpStatic]
      have hloan_c : LLBCSharp.Val.loanMut ℓ (substGTySym θ τ) ∈ Ac.vals := by
        dsimp only [substGRegionAbsWith?] at hsubA
        simp only [hAner, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hsubA
        subst hsubA
        exact List.mem_append_left _
          (by simpa [substGValWith] using List.mem_map_of_mem (f := substGValWith expandRefMut loanOf θ) hloan)
      exact LLBCSharp.ReorgCoreI.dropStaticMut hlook_c
        (by simpa [substGHole_insideBorrowedValue hclean] using hnotInBor)
        (by simpa [substGHole_insideAbs hclean] using hnotInAbs)
        (substGValWith_isPlainVal_of_isPlain expandRefMut loanOf θ hplain)
        hAc_mem hAc_static hloan_c
        (substGTySym_hasBorrows_false_of_hasBorrowsOf_false hval hnoBor)
        (substGTySym_noRawPtrRegions hval τ hnr)
        hupd_c
  | Ω, _, .dropStaticLoanMut (A := A) (ℓ := ℓ) (τ := τ) (pre := pre) (suf := suf)
      hA hnotImp hregs hprojs hnoImpStatic hvals hnoBor hfreshLoan huniq, _, hvc => by
    have hAner : A.isErased tps θ = false := by simp [GRegionAbs.isErased, hnotImp]
    obtain ⟨Ac, hsubA, hupd_eq⟩ :=
      substGStateWith_updateAbsVals expandRefMut loanOf tps θ hA huniq hAner (pre ++ suf)
    have hdrop_nil : Ac.vals.drop A.vals.length = [] := by
      dsimp only [substGRegionAbsWith?] at hsubA
      simp only [hAner, Bool.false_eq_true, ↓reduceIte, hprojs, List.filterMap_nil,
        Option.some.injEq] at hsubA
      subst hsubA
      cases expandRefMut <;> simp
    rw [hdrop_nil, List.append_nil, List.map_append] at hupd_eq
    have hAc_id : Ac.absId = A.absId :=
      substGRegionAbsWith?_absId expandRefMut loanOf tps θ _ A Ac hsubA
    have hfind : (substGStateWith expandRefMut loanOf tps θ Ω).findAbs? Ac.absId = some Ac := by
      rw [hAc_id]
      have hf := substGStateWith_findAbs?_of_not_erased expandRefMut loanOf tps θ hA hAner
      dsimp only [] at hf; rwa [hsubA] at hf
    have hAc_static : Ac.isStatic = true := by
      dsimp only [substGRegionAbsWith?] at hsubA
      simp only [hAner, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hsubA
      subst hsubA
      simp [LLBCSharp.RegionAbs.isStatic, hregs,
        mapRegion_staticRegion_of_noImpStatic θ hnoImpStatic]
    have hAc_vals : Ac.vals = pre.map (substGValWith expandRefMut loanOf θ) ++
        [.loanMut ℓ (substGTySym θ τ)] ++ suf.map (substGValWith expandRefMut loanOf θ) := by
      dsimp only [substGRegionAbsWith?] at hsubA
      simp only [hAner, Bool.false_eq_true, ↓reduceIte, hprojs, List.filterMap_nil,
        Option.some.injEq] at hsubA
      subst hsubA
      cases expandRefMut <;> simp [hvals, substGValWith]
    have hfresh_c := substGStateWith_freshLoan expandRefMut loanOf tps θ hvc hfreshLoan
    rw [hupd_eq, ← hAc_id] at hfresh_c
    rw [hupd_eq, ← hAc_id]
    exact LLBCSharp.ReorgCoreI.dropStaticLoanMut hfind hAc_static hAc_vals
      (substGStateWith_not_containsBorrowMut expandRefMut loanOf tps θ hvc hnoBor)
      hfresh_c
      (hAc_id ▸ substGStateWith_uniqueAbsAt expandRefMut loanOf tps θ huniq)
  | _, _, .dropStaticLoanShr .., _, hvc => False.elim hvc
  | Ω, _, .freezeStatic (Ω₁ := Ω₁) (ℓ_leak := ℓ_leak) (ℓ_s := ℓ_s) (v_plain := v_plain)
      (A := A) (τ := τ) (pre := pre) (suf := suf)
      hlook hnotInBor hnotInAbs hplain hty hupd hnoBorMut hA hnotImp hregs hprojs hnoImpStatic
      hvals hnoBor hnr huniq hfreshLeak hnoBorRes, her, hvc => by
    have hclean := lookupHole?_some_isRootedClean hlook
    have huniq_b := GHole.uniqueAbsIn_of_insideAbs_false Ω hnotInAbs
    have hlook_c := substGStateWith_lookupHole? expandRefMut loanOf tps θ her hlook
    dsimp only [substGValWith] at hlook_c
    have hupd_c := substGStateWith_updateHole? expandRefMut loanOf tps θ her huniq_b hupd
    have hbot : substGValWith expandRefMut loanOf θ (.bot (.refMut 0 v_plain.ty)) =
        .bot (.refMut 0 (substGValWith expandRefMut loanOf θ v_plain).ty) := by
      simp [substGValWith, substGValWith_ty_eq_of_isPlain expandRefMut loanOf θ hplain]
    rw [hbot] at hupd_c
    have hAner : A.isErased tps θ = false := by simp [GRegionAbs.isErased, hnotImp]
    obtain ⟨Ac, hsubA, hupd_vals⟩ :=
      substGStateWith_updateAbsVals expandRefMut loanOf tps θ hA huniq hAner
        (pre ++ [.loanShr ℓ_s v_plain] ++ suf)
    obtain ⟨Ac₀, hsubA₀, hupd_vals₀⟩ :=
      substGStateWith_updateAbsVals expandRefMut loanOf tps θ hA huniq hAner (pre ++ suf)
    have hAc₀_eq : Ac₀ = Ac := Option.some.inj (hsubA₀.symm.trans hsubA)
    rw [hAc₀_eq] at hupd_vals₀
    have hdrop_nil : Ac.vals.drop A.vals.length = [] := by
      dsimp only [substGRegionAbsWith?] at hsubA
      simp only [hAner, Bool.false_eq_true, ↓reduceIte, hprojs, List.filterMap_nil,
        Option.some.injEq] at hsubA
      subst hsubA
      cases expandRefMut <;> simp
    rw [hdrop_nil, List.append_nil] at hupd_vals hupd_vals₀
    have hAc_id : Ac.absId = A.absId :=
      substGRegionAbsWith?_absId expandRefMut loanOf tps θ _ A Ac hsubA
    have hfind : (substGStateWith expandRefMut loanOf tps θ Ω₁).findAbs? Ac.absId = some Ac := by
      rw [hAc_id]
      have hf := substGStateWith_findAbs?_of_not_erased expandRefMut loanOf tps θ hA hAner
      dsimp only [] at hf; rwa [hsubA] at hf
    have hAc_static : Ac.isStatic = true := by
      dsimp only [substGRegionAbsWith?] at hsubA
      simp only [hAner, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hsubA
      subst hsubA
      simp [LLBCSharp.RegionAbs.isStatic, hregs,
        mapRegion_staticRegion_of_noImpStatic θ hnoImpStatic]
    have hAc_vals : Ac.vals = pre.map (substGValWith expandRefMut loanOf θ) ++
        [.loanMut ℓ_leak (substGTySym θ τ)] ++ suf.map (substGValWith expandRefMut loanOf θ) := by
      dsimp only [substGRegionAbsWith?] at hsubA
      simp only [hAner, Bool.false_eq_true, ↓reduceIte, hprojs, List.filterMap_nil,
        Option.some.injEq] at hsubA
      subst hsubA
      cases expandRefMut <;> simp [hvals, substGValWith]
    have hfresh_c := substGStateWith_freshLoan expandRefMut loanOf tps θ hvc hfreshLeak
    rw [hupd_vals₀, List.map_append, ← hAc_id] at hfresh_c
    rw [hupd_vals, List.map_append, List.map_append, ← hAc_id]
    dsimp only [List.map, substGValWith]
    exact LLBCSharp.ReorgCoreI.freezeStatic hlook_c
      (by simpa [substGHole_insideBorrowedValue hclean] using hnotInBor)
      (by simpa [substGHole_insideAbs hclean] using hnotInAbs)
      (substGValWith_hasPlainTy expandRefMut loanOf hval hplain hty hnoBor hnr)
      hupd_c
      (substGStateWith_not_containsBorrowMut expandRefMut loanOf tps θ hvc hnoBorMut)
      hfind hAc_static hAc_vals
      (substGTySym_hasBorrows_false_of_hasBorrowsOf_false hval hnoBor)
      (substGTySym_noRawPtrRegions hval τ hnr)
      (hAc_id ▸ substGStateWith_uniqueAbsAt expandRefMut loanOf tps θ huniq)
      hfresh_c
      (substGStateWith_not_containsBorrowRes expandRefMut loanOf tps θ hnoBorRes)
  | Ω, _, .clearStaticAbs (A := A)
      hA hnotImp hregs hnoImpStatic hempty hwaits hnoWaiter hnoEdgeOut huniq, _, _ => by
    have hAner : A.isErased tps θ = false := by simp [GRegionAbs.isErased, hnotImp]
    have hrem := substGStateWith_removeAbs_of_not_erased expandRefMut loanOf tps θ
      hA hAner (fun C hC _ => hnoWaiter C hC) hnoEdgeOut
    cases hsubA : substGRegionAbsWith? expandRefMut loanOf tps θ
        ((Ω.abs.filter (fun B => !B.isErased tps θ)).map GRegionAbs.absId) A with
    | none =>
      dsimp only [substGRegionAbsWith?] at hsubA; simp [hAner] at hsubA
    | some Ac =>
      have hAc_id : Ac.absId = A.absId :=
        substGRegionAbsWith?_absId expandRefMut loanOf tps θ _ A Ac hsubA
      have hfind : (substGStateWith expandRefMut loanOf tps θ Ω).findAbs? Ac.absId = some Ac := by
        rw [hAc_id]
        have hf := substGStateWith_findAbs?_of_not_erased expandRefMut loanOf tps θ hA hAner
        dsimp only [] at hf; rwa [hsubA] at hf
      have hAc_static : Ac.isStatic = true := by
        dsimp only [substGRegionAbsWith?] at hsubA
        simp only [hAner, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hsubA
        subst hsubA
        simp [LLBCSharp.RegionAbs.isStatic, hregs,
          mapRegion_staticRegion_of_noImpStatic θ hnoImpStatic]
      have hAc_empty : Ac.vals = [] ∧ Ac.projs = [] := by
        dsimp only [substGRegionAbsWith?] at hsubA
        simp only [hAner, Bool.false_eq_true, ↓reduceIte, hempty.1, hempty.2,
          List.map_nil, List.filterMap_nil, Option.some.injEq] at hsubA
        subst hsubA
        cases expandRefMut <;> simp
      have hAc_waits : Ac.waitsOn = [] := by
        dsimp only [substGRegionAbsWith?] at hsubA
        simp only [hAner, Bool.false_eq_true, ↓reduceIte, hwaits, List.filter_nil,
          Option.some.injEq] at hsubA
        subst hsubA; rfl
      have hnoWaiter_c : ∀ C ∈ (substGStateWith expandRefMut loanOf tps θ Ω).abs, Ac.absId ∉ C.waitsOn := by
        rw [hAc_id]
        exact substGStateWith_noWaiter expandRefMut loanOf tps θ hnoWaiter
      rw [hrem, ← hAc_id]
      exact LLBCSharp.ReorgCoreI.clearStaticAbs hfind hAc_static hAc_empty hAc_waits hnoWaiter_c
        (hAc_id ▸ substGStateWith_uniqueAbsAt expandRefMut loanOf tps θ huniq)

/-- Nested/DAG specialization (`expandRefMut = false`) of `reorgGen_substWith_core`. -/
theorem reorgGen_subst_core {tps : List TyParamDecl} {fnRegs : List LLBC.RegionVar}
    {θ : TySubst} (hval : ValidTySubst tps fnRegs θ) {Ω Ω' : GState} (h : ReorgGen tps Ω Ω')
    (her : ErasedAbsEmptyVals tps θ Ω)
    (hvc : h.validForConcrete false (fun _ => 0) tps θ) :
    LLBCSharp.ReorgCoreI .llbcSharp (substGState tps θ Ω) (substGState tps θ Ω') :=
  reorgGen_substWith_core false (fun _ => 0) hval h her hvc

/-- Nested/DAG specialization (`expandRefMut = false`) requiring only `h.noSplitPending`
    and `ErasedAbsEmptyVals tps θ Ω` (no `validForConcrete` wrapper). -/
theorem reorgGen_subst_core_of_noSplit {tps : List TyParamDecl} {fnRegs : List LLBC.RegionVar}
    {θ : TySubst} (hval : ValidTySubst tps fnRegs θ) {Ω Ω' : GState} (h : ReorgGen tps Ω Ω')
    (her : ErasedAbsEmptyVals tps θ Ω) (hns : h.noSplitPending) :
    LLBCSharp.ReorgCoreI .llbcSharp (substGState tps θ Ω) (substGState tps θ Ω') :=
  reorgGen_subst_core hval h her (reorgGen_validForConcrete_of_noSplit tps θ h hns)

/-- Lift any `ReorgCoreI` derivation to `ReorgITreeM` given `BindShrReleasesITree` for
    non-empty released shared-borrow lists on `endAbstraction`/`endAbstractionNested`. -/
theorem reorgCoreI_to_reorgITreeM {E : LeanDev.ITree.Effect} {R : Type} {m : LLBCSharp.SymMode}
    (hshr : ∀ (Ω_rem : LLBCSharp.State) (shrPairs : List (LLBCSharp.Unnamed × LLBC.Loan × LLBCSharp.Ty))
      (k' : LLBCSharp.ContITree E R), shrPairs ≠ [] → ∃ k_shr, LLBCSharp.BindShrReleasesITree Ω_rem shrPairs k' k_shr) :
    ∀ {Ω Ω' : LLBCSharp.State}, LLBCSharp.ReorgCoreI m Ω Ω' →
      ∀ (k : LLBCSharp.ContITree E R), ∃ k_out, LLBCSharp.ReorgITreeM m Ω Ω' k k_out
  | _, _, .endMutBorrow hloan hbor hnb hna hv hu₁ hu₂ hs hpa hu hty hnp hnn hnst, k =>
    ⟨_, LLBCSharp.ReorgITreeM.endMutBorrow hloan hbor hnb hna hv hu₁ hu₂ hs hpa hu hty hnp hnn hnst⟩
  | _, _, .endSharedReservedBorrow hlook hv hnb hna hloan hu, k =>
    ⟨k, LLBCSharp.ReorgITreeM.endSharedReservedBorrow hlook hv hnb hna hloan hu⟩
  | _, _, .endSharedLoan hlook hnb hu hfa huq hnt hnst, k =>
    ⟨_, LLBCSharp.ReorgITreeM.endSharedLoan hlook hnb hu hfa huq hnt hnst⟩
  | _, _, .activateReserved hloan hbor hlna hbna hv hns hc₁ hc₂ hnl hu₁ hu₂ hs ht, k =>
    ⟨k, LLBCSharp.ReorgITreeM.activateReserved hloan hbor hlna hbna hv hns hc₁ hc₂ hnl hu₁ hu₂ hs ht⟩
  | _, _, .expandPair hm hlook hf₀ hf₁ hne hu huq, k =>
    ⟨_, LLBCSharp.ReorgITreeM.expandPair hm hlook hf₀ hf₁ hne hu huq⟩
  | _, _, .expandSymPair hm hlook hf₀ hf₁ hne hu huq habs, k =>
    ⟨_, LLBCSharp.ReorgITreeM.expandSymPair hm hlook hf₀ hf₁ hne hu huq habs⟩
  | _, _, .expandSymRefMut hm hlook hnb hfl hf₀ hu huq hown huo hp hmr hno hna, k =>
    ⟨_, LLBCSharp.ReorgITreeM.expandSymRefMut hm hlook hnb hfl hf₀ hu huq hown huo hp hmr hno hna⟩
  | _, _, .expandSymRefMutNested hm hlook hb hs hns hnr hno hfl hf₀ hu huq hown huo hp hmr hnoO hnoR hna, k =>
    ⟨_, LLBCSharp.ReorgITreeM.expandSymRefMutNested hm hlook hb hs hns hnr hno hfl hf₀ hu huq hown huo hp hmr hnoO hnoR hna⟩
  | _, _, .expandSymRef hm hlook hfl hnm hfln hf₀ hu huq hown huo hho habs, k =>
    ⟨_, LLBCSharp.ReorgITreeM.expandSymRef hm hlook hfl hnm hfln hf₀ hu huq hown huo hho habs⟩
  | _, _, .endAbstraction (shrPairs := shrPairs) hm hA hnl hw hnw hrel hrelP huq hnst, k => by
    by_cases hem : shrPairs = []
    · subst hem
      exact ⟨_, LLBCSharp.ReorgITreeM.endAbstraction hm hA hnl hw hnw hrel hrelP
        (LLBCSharp.BindShrReleasesITree.nil k) huq hnst⟩
    · obtain ⟨k_shr, hbind⟩ := hshr _ shrPairs k hem
      exact ⟨_, LLBCSharp.ReorgITreeM.endAbstraction hm hA hnl hw hnw hrel hrelP hbind huq hnst⟩
  | _, _, .endAbstractionNested (shrPairs := shrPairs) hm hA hnl hw hrel hrelP huq hnst, k => by
    by_cases hem : shrPairs = []
    · subst hem
      exact ⟨_, LLBCSharp.ReorgITreeM.endAbstractionNested hm hA hnl hw hrel hrelP
        (LLBCSharp.BindShrReleasesITree.nil k) huq hnst⟩
    · obtain ⟨k_shr, hbind⟩ := hshr _ shrPairs k hem
      exact ⟨_, LLBCSharp.ReorgITreeM.endAbstractionNested hm hA hnl hw hrel hrelP hbind huq hnst⟩
  | _, _, .splitPendingMutBorrow hloan hla hbor hnb hna hbt hv hu₁ hu₂ hp hpd hul hup hsp hno hw, k =>
    ⟨_, LLBCSharp.ReorgITreeM.splitPendingMutBorrow hloan hla hbor hnb hna hbt hv hu₁ hu₂ hp hpd hul hup hsp hno hw⟩
  | _, _, .splitPendingMutBorrowMulti htne htnd htd hloan hla hbor hnb hna hbt hv hu₁ hu₂ hps hul hsp hno htn hnpn, k =>
    ⟨_, LLBCSharp.ReorgITreeM.splitPendingMutBorrowMulti htne htnd htd hloan hla hbor hnb hna hbt hv hu₁ hu₂ hps hul hsp hno htn hnpn⟩
  | _, _, .dropStaticMut hlook hnb hna hp hA hst hln hno hnr hu, k =>
    ⟨k, LLBCSharp.ReorgITreeM.dropStaticMut hlook hnb hna hp hA hst hln hno hnr hu⟩
  | _, _, .dropStaticLoanMut hA hst hv hno hfr huq, k =>
    ⟨k, LLBCSharp.ReorgITreeM.dropStaticLoanMut hA hst hv hno hfr huq⟩
  | _, _, .freezeStatic hlook hnb hna hp hu hnm hA hst hv hno hnr huq hfr hnr', k =>
    ⟨k, LLBCSharp.ReorgITreeM.freezeStatic hlook hnb hna hp hu hnm hA hst hv hno hnr huq hfr hnr'⟩
  | _, _, .clearStaticAbs hA hst hem hw hnw huq, k =>
    ⟨k, LLBCSharp.ReorgITreeM.clearStaticAbs hA hst hem hw hnw huq⟩
  | _, _, .seq h₁ h₂, k => by
    obtain ⟨k₁, h₂'⟩ := reorgCoreI_to_reorgITreeM hshr h₂ k
    obtain ⟨k₂, h₁'⟩ := reorgCoreI_to_reorgITreeM hshr h₁ k₁
    exact ⟨k₂, LLBCSharp.ReorgITreeM.seq h₁' h₂'⟩
  | _, _, .none, k => ⟨k, LLBCSharp.ReorgITreeM.none⟩

/-- Full ITree reorganization simulation for `ReorgGen` into `ReorgITree`. -/
theorem reorgGen_substWith_itree {E : LeanDev.ITree.Effect} {R : Type}
    (expandRefMut : Bool) (loanOf : LLBCSharp.SymId → LLBC.Loan)
    {tps : List TyParamDecl} {fnRegs : List LLBC.RegionVar} {θ : TySubst}
    (hval : ValidTySubst tps fnRegs θ) {Ω Ω' : GState} (h : ReorgGen tps Ω Ω')
    (her : ErasedAbsEmptyVals tps θ Ω) (hvc : h.validForConcrete expandRefMut loanOf tps θ)
    (hshr : ∀ (Ω_rem : LLBCSharp.State) (shrPairs : List (LLBCSharp.Unnamed × LLBC.Loan × LLBCSharp.Ty))
      (k' : LLBCSharp.ContITree E R), shrPairs ≠ [] → ∃ k_shr, LLBCSharp.BindShrReleasesITree Ω_rem shrPairs k' k_shr)
    (k : LLBCSharp.ContITree E R) :
    ∃ k_out, LLBCSharp.ReorgITree (substGStateWith expandRefMut loanOf tps θ Ω)
      (substGStateWith expandRefMut loanOf tps θ Ω') k k_out :=
  reorgCoreI_to_reorgITreeM hshr (reorgGen_substWith_core expandRefMut loanOf hval h her hvc) k

end LeanDev.LLBCSharp.Generic
