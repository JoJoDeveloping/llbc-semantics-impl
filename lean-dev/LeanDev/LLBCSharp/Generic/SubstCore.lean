import LeanDev.LLBCSharp.Generic.BorrowCheck

/-!
# Generic Substitution Coherence & Core Simulation Lemmas (`Generic/SubstCore.lean`)

Establishes substitution coherence and core simulation theorems from `Generic/BorrowCheck.lean`
(`GTy`, `GVal`, `GHole`, `GState`, `ResolvePlaceGen`, `ReadPlaceGen`, `UpdatePlaceGen`,
`CopyValGen`, `SharedLoanStepGen`, `EvalOpGen`, `EvalRvalGen`, `EvalArgsGen`,
`ReleaseAbsValsGen`, `ReorgGen`) into concrete `LLBCSharp` judgments consumed by
`SymEvalStmtITree` (`ResolvePlace`, `ReadPlace`, `CopyVal`, `SharedLoanStep`, `EvalOp`,
`EvalRval`, `EvalArgs`, `ReleaseAbsValsI`, `ReleaseAbsValsNestedI`, `ReorgCoreI`,
`ReorgITreeM`), parameterized over `(expandRefMut : Bool) (loanOf : SymId → Loan)`
to cover both flat bare-`tvar` mode (`expandRefMut = true`, for `id<&'2 mut Int>`) and
nested/DAG mode (`expandRefMut = false`, `loanOf := fun _ => 0`).
-/

namespace LeanDev.LLBCSharp.Generic

open LeanDev.LLBCSharp

/-! ## Section 1: Type & Value Lowering Coherence -/

@[simp]
theorem substGTySym_bool (θ : TySubst) : substGTySym θ .bool = .bool := rfl
@[simp]
theorem substGTySym_int (θ : TySubst) : substGTySym θ .int = .int := rfl
@[simp]
theorem substGTySym_unit (θ : TySubst) : substGTySym θ .unit = .unit := rfl
@[simp]
theorem substGTySym_pair (θ : TySubst) (τ₀ τ₁ : GTy) :
    substGTySym θ (.pair τ₀ τ₁) = .pair (substGTySym θ τ₀) (substGTySym θ τ₁) := rfl
@[simp]
theorem substGTySym_sum (θ : TySubst) (τ₀ τ₁ : GTy) :
    substGTySym θ (.sum τ₀ τ₁) = .sum (substGTySym θ τ₀) (substGTySym θ τ₁) := rfl
@[simp]
theorem substGTySym_ref (θ : TySubst) (ρ : LLBC.RegionVar) (τ : GTy) :
    substGTySym θ (.ref ρ τ) = .ref ρ (substGTySym θ τ) := rfl
@[simp]
theorem substGTySym_refMut (θ : TySubst) (ρ : LLBC.RegionVar) (τ : GTy) :
    substGTySym θ (.refMut ρ τ) = .refMut ρ (substGTySym θ τ) := rfl
@[simp]
theorem substGTySym_rawPtr (θ : TySubst) (τ : GTy) :
    substGTySym θ (.rawPtr τ) = .rawPtr (substGTySym θ τ) := rfl
@[simp]
theorem substGTySym_unsafeCell (θ : TySubst) (τ : GTy) :
    substGTySym θ (.unsafeCell τ) = .unsafeCell (substGTySym θ τ) := rfl

theorem toSymbolicTy_sizeof_eq (τ : LLBC.Ty) :
    (LLBCSharp.toSymbolicTy τ).sizeof = τ.sizeof := by
  induction τ with
  | bool | int | unit | rawPtr _ | ref _ _ | refMut _ _ => rfl
  | pair _ _ ih₀ ih₁ => simp [LLBCSharp.toSymbolicTy, LLBCSharp.Ty.sizeof, LLBC.Ty.sizeof, ih₀, ih₁]
  | sum _ _ ih₀ ih₁ => simp [LLBCSharp.toSymbolicTy, LLBCSharp.Ty.sizeof, LLBC.Ty.sizeof, ih₀, ih₁]
  | unsafeCell _ ih => simp [LLBCSharp.toSymbolicTy, LLBCSharp.Ty.sizeof, LLBC.Ty.sizeof, ih]
  | adt _ => rfl

private theorem toSymbolicTy_isCopy_eq (τ : LLBC.Ty) :
    (LLBCSharp.toSymbolicTy τ).isCopy = τ.isCopy := by
  induction τ with
  | bool | int | unit | rawPtr _ | ref _ _ | refMut _ _ | unsafeCell _ => rfl
  | pair _ _ ih₀ ih₁ => simp [LLBCSharp.toSymbolicTy, LLBCSharp.Ty.isCopy, LLBC.Ty.isCopy, ih₀, ih₁]
  | sum _ _ ih₀ ih₁ => simp [LLBCSharp.toSymbolicTy, LLBCSharp.Ty.isCopy, LLBC.Ty.isCopy, ih₀, ih₁]
  | adt s => cases s; rfl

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

private theorem toSymbolicTy_eqUpToRegions :
    ∀ {τ₁ τ₂ : LLBC.Ty}, LLBC.Ty.EqUpToRegions τ₁ τ₂ →
      LLBCSharp.EqUpToRegions (LLBCSharp.toSymbolicTy τ₁) (LLBCSharp.toSymbolicTy τ₂)
  | _, _, .bool => .bool
  | _, _, .int => .int
  | _, _, .unit => .unit
  | _, _, .pair h₀ h₁ => .pair (toSymbolicTy_eqUpToRegions h₀) (toSymbolicTy_eqUpToRegions h₁)
  | _, _, .sum h₀ h₁ => .sum (toSymbolicTy_eqUpToRegions h₀) (toSymbolicTy_eqUpToRegions h₁)
  | _, _, .ref ρ ρ' h => .ref ρ ρ' (toSymbolicTy_eqUpToRegions h)
  | _, _, .refMut ρ ρ' h => .refMut ρ ρ' (toSymbolicTy_eqUpToRegions h)
  | _, _, .rawPtr h => .rawPtr (toSymbolicTy_eqUpToRegions h)
  | _, _, .unsafeCell h => .unsafeCell (toSymbolicTy_eqUpToRegions h)
  | _, _, .adt h => .adt h

theorem substGTySym_isCopy_of_isCopyOf {tps : List TyParamDecl} {fnRegs : List LLBC.RegionVar}
    {θ : TySubst} (hval : ValidTySubst tps fnRegs θ) :
    ∀ {τ : GTy}, τ.isCopyOf tps = true → (substGTySym θ τ).isCopy = true
  | .bool, _ | .int, _ | .unit, _ | .ref _ _, _ | .rawPtr _, _ => rfl
  | .pair _ _, h => by
    simp only [GTy.isCopyOf, Bool.and_eq_true] at h
    simp [substGTySym_pair, LLBCSharp.Ty.isCopy,
      substGTySym_isCopy_of_isCopyOf hval h.1, substGTySym_isCopy_of_isCopyOf hval h.2]
  | .sum _ _, h => by
    simp only [GTy.isCopyOf, Bool.and_eq_true] at h
    simp [substGTySym_sum, LLBCSharp.Ty.isCopy,
      substGTySym_isCopy_of_isCopyOf hval h.1, substGTySym_isCopy_of_isCopyOf hval h.2]
  | .refMut _ _, h | .unsafeCell _, h | .adt _, h => by simp [GTy.isCopyOf] at h
  | .tvar α, h => by
    dsimp only [GTy.isCopyOf] at h
    cases hfind : tps.find? (·.id == α) with
    | none => rw [hfind] at h; cases h
    | some tp =>
      rw [hfind] at h
      have hmem := List.mem_of_find?_eq_some hfind
      have hbeq : (tp.id == α) = true := List.find?_some (p := fun tp : TyParamDecl => tp.id == α) hfind
      have heq : tp.id = α := beq_iff_eq.mp hbeq
      have hcopy := (hval tp hmem).2.2.2.2.2.1 h
      rw [← heq]
      simpa [substGTySym, substGTy, toSymbolicTy_isCopy_eq] using hcopy

mutual
private theorem substGTyList_hasBorrows_false (θ : TySubst) {tps : List TyParamDecl}
    {fnRegs : List LLBC.RegionVar} (hval : ValidTySubst tps fnRegs θ) :
    ∀ {args : GTyList}, args.hasBorrowsOf tps = false →
      LLBC.TyList.hasBorrows (substGTyList θ args) = false
  | .nil, _ => rfl
  | .cons hd tl, h => by
    simp only [GTyList.hasBorrowsOf, Bool.or_eq_false_iff] at h
    have hhd := substGTySym_hasBorrows_false_of_hasBorrowsOf_false hval h.1
    have htl := substGTyList_hasBorrows_false θ hval h.2
    simp only [substGTyList, LLBC.TyList.hasBorrows, Bool.or_eq_false_iff]
    exact ⟨by simpa [substGTySym, toSymbolicTy_hasBorrows_eq] using hhd, htl⟩

private theorem substGAdtSpec_hasBorrows_false (θ : TySubst) {tps : List TyParamDecl}
    {fnRegs : List LLBC.RegionVar} (hval : ValidTySubst tps fnRegs θ) :
    ∀ {s : GAdtSpec}, s.hasBorrowsOf tps = false →
      (substGAdtSpec θ s).hasBorrows = false
  | .mk nm args szm1 m fr se sy cp rs bms, h => by
    simp only [GAdtSpec.hasBorrowsOf, Bool.or_eq_false_iff, Bool.not_eq_false'] at h
    have hargs := substGTyList_hasBorrows_false θ hval h.2
    rw [substGAdtSpec, LLBC.AdtSpec.hasBorrows_eq]
    simp [LLBC.AdtSpec.regionArgs, LLBC.AdtSpec.typeArgs, List.isEmpty_iff.mp h.1, hargs]

theorem substGTySym_hasBorrows_false_of_hasBorrowsOf_false {tps : List TyParamDecl}
    {fnRegs : List LLBC.RegionVar} {θ : TySubst} (hval : ValidTySubst tps fnRegs θ) :
    ∀ {τ : GTy}, τ.hasBorrowsOf tps = false → (substGTySym θ τ).hasBorrows = false
  | .bool, _ | .int, _ | .unit, _ | .rawPtr _, _ => rfl
  | .pair _ _, h => by
    simp only [GTy.hasBorrowsOf, Bool.or_eq_false_iff] at h
    simp [substGTySym_pair, LLBCSharp.Ty.hasBorrows,
      substGTySym_hasBorrows_false_of_hasBorrowsOf_false hval h.1,
      substGTySym_hasBorrows_false_of_hasBorrowsOf_false hval h.2]
  | .sum _ _, h => by
    simp only [GTy.hasBorrowsOf, Bool.or_eq_false_iff] at h
    simp [substGTySym_sum, LLBCSharp.Ty.hasBorrows,
      substGTySym_hasBorrows_false_of_hasBorrowsOf_false hval h.1,
      substGTySym_hasBorrows_false_of_hasBorrowsOf_false hval h.2]
  | .ref _ _, h | .refMut _ _, h => by simp [GTy.hasBorrowsOf] at h
  | .unsafeCell τ, h => by
    dsimp only [GTy.hasBorrowsOf] at h
    simpa [substGTySym_unsafeCell, LLBCSharp.Ty.hasBorrows] using
      substGTySym_hasBorrows_false_of_hasBorrowsOf_false hval h
  | .adt s, h => by
    dsimp only [GTy.hasBorrowsOf] at h
    simpa [substGTySym, substGTy, LLBCSharp.toSymbolicTy, LLBCSharp.Ty.hasBorrows] using
      substGAdtSpec_hasBorrows_false θ hval h
  | .tvar α, h => by
    dsimp only [GTy.hasBorrowsOf] at h
    cases hfind : tps.find? (·.id == α) with
    | none => rw [hfind] at h; cases h
    | some tp =>
      rw [hfind] at h
      simp only [Bool.not_eq_false'] at h
      have hmem := List.mem_of_find?_eq_some hfind
      have hbeq : (tp.id == α) = true := List.find?_some (p := fun tp : TyParamDecl => tp.id == α) hfind
      have heq : tp.id = α := beq_iff_eq.mp hbeq
      rw [← heq]
      exact (hval tp hmem).2.2.2.2.2.2.2.2.2.1 h
end

private theorem llbcTyFlags_eq_of_llbcEqUpToRegions :
    ∀ {τ₁ τ₂ : LLBC.Ty}, LLBC.Ty.EqUpToRegions τ₁ τ₂ →
      τ₁.sizeof = τ₂.sizeof ∧ llbcTyFlags τ₁ = llbcTyFlags τ₂
  | _, _, .bool | _, _, .int | _, _, .unit => ⟨rfl, rfl⟩
  | _, _, .pair h₀ h₁ => by
    obtain ⟨hs0, hf0⟩ := llbcTyFlags_eq_of_llbcEqUpToRegions h₀
    obtain ⟨hs1, hf1⟩ := llbcTyFlags_eq_of_llbcEqUpToRegions h₁
    simp only [llbcTyFlags, LLBC.AdtFlags.mk.injEq] at hf0 hf1 ⊢
    rcases hf0 with ⟨hf0a, hf0b, hf0c, hf0d⟩
    rcases hf1 with ⟨hf1a, hf1b, hf1c, hf1d⟩
    exact ⟨by simp [LLBC.Ty.sizeof, hs0, hs1],
      by simp [LLBC.Ty.isFreeze, hf0a, hf1a],
      by simp [LLBC.Ty.isSend, hf0b, hf1b],
      by simp [LLBC.Ty.isSync, hf0c, hf1c],
      by simp [LLBC.Ty.isCopy, hf0d, hf1d]⟩
  | _, _, .sum h₀ h₁ => by
    obtain ⟨hs0, hf0⟩ := llbcTyFlags_eq_of_llbcEqUpToRegions h₀
    obtain ⟨hs1, hf1⟩ := llbcTyFlags_eq_of_llbcEqUpToRegions h₁
    simp only [llbcTyFlags, LLBC.AdtFlags.mk.injEq] at hf0 hf1 ⊢
    rcases hf0 with ⟨hf0a, hf0b, hf0c, hf0d⟩
    rcases hf1 with ⟨hf1a, hf1b, hf1c, hf1d⟩
    exact ⟨by simp [LLBC.Ty.sizeof, hs0, hs1],
      by simp [LLBC.Ty.isFreeze, hf0a, hf1a],
      by simp [LLBC.Ty.isSend, hf0b, hf1b],
      by simp [LLBC.Ty.isSync, hf0c, hf1c],
      by simp [LLBC.Ty.isCopy, hf0d, hf1d]⟩
  | _, _, .ref _ _ h => by
    obtain ⟨_, hf⟩ := llbcTyFlags_eq_of_llbcEqUpToRegions h
    simp only [llbcTyFlags, LLBC.AdtFlags.mk.injEq] at hf ⊢
    rcases hf with ⟨_, _, hfc, _⟩
    exact ⟨rfl, rfl, by simp [LLBC.Ty.isSend, hfc], by simp [LLBC.Ty.isSync, hfc], rfl⟩
  | _, _, .refMut _ _ h => by
    obtain ⟨_, hf⟩ := llbcTyFlags_eq_of_llbcEqUpToRegions h
    simp only [llbcTyFlags, LLBC.AdtFlags.mk.injEq] at hf ⊢
    rcases hf with ⟨_, hfb, hfc, _⟩
    exact ⟨rfl, rfl, by simp [LLBC.Ty.isSend, hfb], by simp [LLBC.Ty.isSync, hfc], rfl⟩
  | _, _, .rawPtr _ => ⟨rfl, rfl⟩
  | _, _, .unsafeCell h => by
    obtain ⟨hs, hf⟩ := llbcTyFlags_eq_of_llbcEqUpToRegions h
    simp only [llbcTyFlags, LLBC.AdtFlags.mk.injEq] at hf ⊢
    rcases hf with ⟨_, hfb, _, _⟩
    exact ⟨hs, rfl, by simp [LLBC.Ty.isSend, hfb], rfl, rfl⟩
  | _, _, .adt (.mk _ _) => ⟨rfl, rfl⟩

mutual
private theorem llbcEqUpToRegions_substGTyList (θ : TySubst) :
    ∀ {args₁ args₂ : GTyList}, args₁.eqUpToRegions args₂ = true →
      LLBC.TyList.EqUpToRegions (substGTyList θ args₁) (substGTyList θ args₂)
  | .nil, .nil, _ => .nil
  | .cons _ _, .cons _ _, h => by
    simp only [GTyList.eqUpToRegions, Bool.and_eq_true] at h
    exact .cons (llbcEqUpToRegions_substGTy θ h.1) (llbcEqUpToRegions_substGTyList θ h.2)
  | .nil, .cons _ _, h | .cons _ _, .nil, h => by simp [GTyList.eqUpToRegions] at h

private theorem llbcEqUpToRegions_substGAdtSpec (θ : TySubst) :
    ∀ {s₁ s₂ : GAdtSpec}, s₁.eqUpToRegions s₂ = true →
      LLBC.AdtSpec.EqUpToRegions (substGAdtSpec θ s₁) (substGAdtSpec θ s₂)
  | .mk nm₁ args₁ sz₁ m₁ fr₁ se₁ sy₁ cp₁ rs₁ bms₁,
    .mk nm₂ args₂ sz₂ m₂ fr₂ se₂ sy₂ cp₂ rs₂ bms₂, h => by
    simp only [GAdtSpec.eqUpToRegions, Bool.and_eq_true, beq_iff_eq] at h
    rcases h with ⟨⟨⟨⟨⟨⟨⟨⟨⟨rfl, hargs⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, hrs⟩, rfl⟩
    have hlist := llbcEqUpToRegions_substGTyList θ hargs
    have hmap : ∀ {l₁ l₂ : LLBC.TyList}, LLBC.TyList.EqUpToRegions l₁ l₂ →
        l₁.toList.map LLBC.Ty.sizeof = l₂.toList.map LLBC.Ty.sizeof ∧
        l₁.toList.map llbcTyFlags = l₂.toList.map llbcTyFlags := by
      let rec go : ∀ {l₁ l₂ : LLBC.TyList}, LLBC.TyList.EqUpToRegions l₁ l₂ →
          l₁.toList.map LLBC.Ty.sizeof = l₂.toList.map LLBC.Ty.sizeof ∧
          l₁.toList.map llbcTyFlags = l₂.toList.map llbcTyFlags
        | _, _, .nil => ⟨rfl, rfl⟩
        | _, _, .cons hhd htl => by
          obtain ⟨hsz, hfl⟩ := llbcTyFlags_eq_of_llbcEqUpToRegions hhd
          have ih := go htl
          simp [LLBC.TyList.toList, hsz, hfl, ih.1, ih.2]
      exact @go
    obtain ⟨hsz, hfl⟩ := hmap hlist
    simp only [substGAdtSpec, hsz, hfl]
    exact .mk hrs hlist

private theorem llbcEqUpToRegions_substGTy (θ : TySubst) :
    ∀ {τ₁ τ₂ : GTy}, τ₁.eqUpToRegions τ₂ = true →
      LLBC.Ty.EqUpToRegions (substGTy θ τ₁) (substGTy θ τ₂)
  | .bool, .bool, _ => .bool
  | .int, .int, _ => .int
  | .unit, .unit, _ => .unit
  | .pair _ _, .pair _ _, h => by
    simp only [GTy.eqUpToRegions, Bool.and_eq_true] at h
    exact .pair (llbcEqUpToRegions_substGTy θ h.1) (llbcEqUpToRegions_substGTy θ h.2)
  | .sum _ _, .sum _ _, h => by
    simp only [GTy.eqUpToRegions, Bool.and_eq_true] at h
    exact .sum (llbcEqUpToRegions_substGTy θ h.1) (llbcEqUpToRegions_substGTy θ h.2)
  | .ref ρ _, .ref ρ' _, h => .ref ρ ρ' (llbcEqUpToRegions_substGTy θ h)
  | .refMut ρ _, .refMut ρ' _, h => .refMut ρ ρ' (llbcEqUpToRegions_substGTy θ h)
  | .rawPtr _, .rawPtr _, h => .rawPtr (llbcEqUpToRegions_substGTy θ h)
  | .unsafeCell _, .unsafeCell _, h => .unsafeCell (llbcEqUpToRegions_substGTy θ h)
  | .adt _, .adt _, h => .adt (llbcEqUpToRegions_substGAdtSpec θ h)
  | .tvar α, .tvar β, h => by
    simp only [GTy.eqUpToRegions, beq_iff_eq] at h
    subst h
    exact LLBC.Ty.EqUpToRegions.refl _
  | .bool, .int, h | .bool, .unit, h | .bool, .pair _ _, h | .bool, .sum _ _, h
  | .bool, .ref _ _, h | .bool, .refMut _ _, h | .bool, .rawPtr _, h
  | .bool, .unsafeCell _, h | .bool, .adt _, h | .bool, .tvar _, h
  | .int, .bool, h | .int, .unit, h | .int, .pair _ _, h | .int, .sum _ _, h
  | .int, .ref _ _, h | .int, .refMut _ _, h | .int, .rawPtr _, h
  | .int, .unsafeCell _, h | .int, .adt _, h | .int, .tvar _, h
  | .unit, .bool, h | .unit, .int, h | .unit, .pair _ _, h | .unit, .sum _ _, h
  | .unit, .ref _ _, h | .unit, .refMut _ _, h | .unit, .rawPtr _, h
  | .unit, .unsafeCell _, h | .unit, .adt _, h | .unit, .tvar _, h
  | .pair _ _, .bool, h | .pair _ _, .int, h | .pair _ _, .unit, h | .pair _ _, .sum _ _, h
  | .pair _ _, .ref _ _, h | .pair _ _, .refMut _ _, h | .pair _ _, .rawPtr _, h
  | .pair _ _, .unsafeCell _, h | .pair _ _, .adt _, h | .pair _ _, .tvar _, h
  | .sum _ _, .bool, h | .sum _ _, .int, h | .sum _ _, .unit, h | .sum _ _, .pair _ _, h
  | .sum _ _, .ref _ _, h | .sum _ _, .refMut _ _, h | .sum _ _, .rawPtr _, h
  | .sum _ _, .unsafeCell _, h | .sum _ _, .adt _, h | .sum _ _, .tvar _, h
  | .ref _ _, .bool, h | .ref _ _, .int, h | .ref _ _, .unit, h | .ref _ _, .pair _ _, h
  | .ref _ _, .sum _ _, h | .ref _ _, .refMut _ _, h | .ref _ _, .rawPtr _, h
  | .ref _ _, .unsafeCell _, h | .ref _ _, .adt _, h | .ref _ _, .tvar _, h
  | .refMut _ _, .bool, h | .refMut _ _, .int, h | .refMut _ _, .unit, h | .refMut _ _, .pair _ _, h
  | .refMut _ _, .sum _ _, h | .refMut _ _, .ref _ _, h | .refMut _ _, .rawPtr _, h
  | .refMut _ _, .unsafeCell _, h | .refMut _ _, .adt _, h | .refMut _ _, .tvar _, h
  | .rawPtr _, .bool, h | .rawPtr _, .int, h | .rawPtr _, .unit, h | .rawPtr _, .pair _ _, h
  | .rawPtr _, .sum _ _, h | .rawPtr _, .ref _ _, h | .rawPtr _, .refMut _ _, h
  | .rawPtr _, .unsafeCell _, h | .rawPtr _, .adt _, h | .rawPtr _, .tvar _, h
  | .unsafeCell _, .bool, h | .unsafeCell _, .int, h | .unsafeCell _, .unit, h | .unsafeCell _, .pair _ _, h
  | .unsafeCell _, .sum _ _, h | .unsafeCell _, .ref _ _, h | .unsafeCell _, .refMut _ _, h
  | .unsafeCell _, .rawPtr _, h | .unsafeCell _, .adt _, h | .unsafeCell _, .tvar _, h
  | .adt _, .bool, h | .adt _, .int, h | .adt _, .unit, h | .adt _, .pair _ _, h
  | .adt _, .sum _ _, h | .adt _, .ref _ _, h | .adt _, .refMut _ _, h
  | .adt _, .rawPtr _, h | .adt _, .unsafeCell _, h | .adt _, .tvar _, h
  | .tvar _, .bool, h | .tvar _, .int, h | .tvar _, .unit, h | .tvar _, .pair _ _, h
  | .tvar _, .sum _ _, h | .tvar _, .ref _ _, h | .tvar _, .refMut _ _, h
  | .tvar _, .rawPtr _, h | .tvar _, .unsafeCell _, h | .tvar _, .adt _, h => by
    simp [GTy.eqUpToRegions] at h
end

theorem eqUpToRegions_substGTySym_of_eqUpToRegions {τ₁ τ₂ : GTy}
    (h : τ₁.eqUpToRegions τ₂ = true) (θ : TySubst) :
    LLBCSharp.EqUpToRegions (substGTySym θ τ₁) (substGTySym θ τ₂) :=
  toSymbolicTy_eqUpToRegions (llbcEqUpToRegions_substGTy θ h)

mutual
private theorem llbcListHasNoRegions_of :
    ∀ (l : LLBC.TyList), l.hasBorrows = false → llbcTyListNoRawPtrRegions l = true →
      llbcListHasNoRegions l = true
  | .nil, _, _ => rfl
  | .cons hd tl, hb, hnr => by
    simp only [LLBC.TyList.hasBorrows, Bool.or_eq_false_iff] at hb
    simp only [llbcTyListNoRawPtrRegions, Bool.and_eq_true] at hnr
    simp [llbcListHasNoRegions, llbcHasNoRegions_of hd hb.1 hnr.1,
      llbcListHasNoRegions_of tl hb.2 hnr.2]

private theorem llbcAdtHasNoRegions_of :
    ∀ (s : LLBC.AdtSpec), s.hasBorrows = false → adtSpecNoRawPtrRegions s = true →
      llbcAdtHasNoRegions s = true
  | .mk _ args _ _ _ rs _, hb, hnr => by
    simp only [LLBC.AdtSpec.hasBorrows_eq, LLBC.AdtSpec.regionArgs, LLBC.AdtSpec.typeArgs,
      Bool.or_eq_false_iff, Bool.not_eq_false', List.isEmpty_iff] at hb
    simp only [adtSpecNoRawPtrRegions] at hnr
    simp [llbcAdtHasNoRegions, hb.1, llbcListHasNoRegions_of args hb.2 hnr]

private theorem llbcHasNoRegions_of :
    ∀ (τ : LLBC.Ty), τ.hasBorrows = false → llbcTyNoRawPtrRegions τ = true →
      llbcHasNoRegions τ = true
  | .bool, _, _ | .int, _, _ | .unit, _, _ => rfl
  | .pair τ₀ τ₁, hb, hnr | .sum τ₀ τ₁, hb, hnr => by
    simp only [LLBC.Ty.hasBorrows, Bool.or_eq_false_iff] at hb
    simp only [llbcTyNoRawPtrRegions, Bool.and_eq_true] at hnr
    simp [llbcHasNoRegions, llbcHasNoRegions_of τ₀ hb.1 hnr.1,
      llbcHasNoRegions_of τ₁ hb.2 hnr.2]
  | .ref _ _, hb, _ | .refMut _ _, hb, _ => by simp [LLBC.Ty.hasBorrows] at hb
  | .rawPtr _, _, hnr => hnr
  | .unsafeCell τ₀, hb, hnr => by
    simp only [LLBC.Ty.hasBorrows] at hb
    simp only [llbcTyNoRawPtrRegions] at hnr
    exact llbcHasNoRegions_of τ₀ hb hnr
  | .adt s, hb, hnr => by
    simp only [LLBC.Ty.hasBorrows] at hb
    simp only [llbcTyNoRawPtrRegions] at hnr
    exact llbcAdtHasNoRegions_of s hb hnr
end

private theorem toSymbolicTy_hasNoRegions_eq (τ : LLBC.Ty) :
    (LLBCSharp.toSymbolicTy τ).hasNoRegions = llbcHasNoRegions τ := by
  induction τ with
  | bool | int | unit | ref _ _ | refMut _ _ => rfl
  | pair _ _ ih₀ ih₁ | sum _ _ ih₀ ih₁ =>
    simp [LLBCSharp.toSymbolicTy, LLBCSharp.Ty.hasNoRegions, llbcHasNoRegions, ih₀, ih₁]
  | rawPtr _ ih | unsafeCell _ ih =>
    simpa [LLBCSharp.toSymbolicTy, LLBCSharp.Ty.hasNoRegions, llbcHasNoRegions] using ih
  | adt _ => rfl

private theorem toSymbolicTy_noRawPtrRegions_eq (τ : LLBC.Ty) :
    (LLBCSharp.toSymbolicTy τ).noRawPtrRegions = llbcTyNoRawPtrRegions τ := by
  induction τ with
  | bool | int | unit => rfl
  | pair _ _ ih₀ ih₁ | sum _ _ ih₀ ih₁ =>
    simp [LLBCSharp.toSymbolicTy, LLBCSharp.Ty.noRawPtrRegions, llbcTyNoRawPtrRegions, ih₀, ih₁]
  | ref _ _ ih | refMut _ _ ih | unsafeCell _ ih =>
    simpa [LLBCSharp.toSymbolicTy, LLBCSharp.Ty.noRawPtrRegions, llbcTyNoRawPtrRegions] using ih
  | rawPtr τ₀ =>
    simpa [LLBCSharp.toSymbolicTy, LLBCSharp.Ty.noRawPtrRegions, llbcTyNoRawPtrRegions] using
      toSymbolicTy_hasNoRegions_eq τ₀
  | adt _ => rfl

theorem hasNoRegions_of_hasBorrows_false_of_noRawPtrRegions :
    ∀ (τ : LLBCSharp.Ty), τ.hasBorrows = false → τ.noRawPtrRegions = true → τ.hasNoRegions = true
  | .bool, _, _ | .int, _, _ | .unit, _, _ => rfl
  | .pair τ₀ τ₁, hb, hnr | .sum τ₀ τ₁, hb, hnr => by
    simp only [LLBCSharp.Ty.hasBorrows, Bool.or_eq_false_iff] at hb
    simp only [LLBCSharp.Ty.noRawPtrRegions, Bool.and_eq_true] at hnr
    simp [LLBCSharp.Ty.hasNoRegions,
      hasNoRegions_of_hasBorrows_false_of_noRawPtrRegions τ₀ hb.1 hnr.1,
      hasNoRegions_of_hasBorrows_false_of_noRawPtrRegions τ₁ hb.2 hnr.2]
  | .ref _ _, hb, _ | .refMut _ _, hb, _ => by simp [LLBCSharp.Ty.hasBorrows] at hb
  | .rawPtr _, _, hnr => hnr
  | .unsafeCell τ₀, hb, hnr => by
    simp only [LLBCSharp.Ty.hasBorrows] at hb
    simp only [LLBCSharp.Ty.noRawPtrRegions] at hnr
    exact hasNoRegions_of_hasBorrows_false_of_noRawPtrRegions τ₀ hb hnr
  | .adt s, hb, hnr => by
    simp only [LLBCSharp.Ty.hasBorrows] at hb
    simp only [LLBCSharp.Ty.noRawPtrRegions] at hnr
    exact llbcAdtHasNoRegions_of s hb hnr

mutual
private theorem tyList_eq_of_llbcEqUpToRegions_of_hasNoRegions :
    ∀ {l₁ l₂ : LLBC.TyList}, LLBC.TyList.EqUpToRegions l₁ l₂ →
      llbcListHasNoRegions l₂ = true → l₁ = l₂
  | .nil, .nil, .nil, _ => rfl
  | .cons _ _, .cons _ _, .cons hhd htl, h => by
    simp only [llbcListHasNoRegions, Bool.and_eq_true] at h
    rw [llbcTy_eq_of_llbcEqUpToRegions_of_hasNoRegions hhd h.1,
      tyList_eq_of_llbcEqUpToRegions_of_hasNoRegions htl h.2]

private theorem adtSpec_eq_of_llbcEqUpToRegions_of_hasNoRegions :
    ∀ {s₁ s₂ : LLBC.AdtSpec}, LLBC.AdtSpec.EqUpToRegions s₁ s₂ →
      llbcAdtHasNoRegions s₂ = true → s₁ = s₂
  | .mk _ _ _ _ _ rs₁ _, .mk _ _ _ _ _ rs₂ _, .mk hlen hargs, h => by
    simp only [llbcAdtHasNoRegions, Bool.and_eq_true, List.isEmpty_iff] at h
    have hrs₂ : rs₂ = [] := h.1
    have hrs₁ : rs₁ = [] := List.eq_nil_of_length_eq_zero (hlen.trans (by rw [hrs₂]; rfl))
    have hargs_eq := tyList_eq_of_llbcEqUpToRegions_of_hasNoRegions hargs h.2
    subst hrs₁; subst hrs₂; rw [hargs_eq]

private theorem llbcTy_eq_of_llbcEqUpToRegions_of_hasNoRegions :
    ∀ {τ₁ τ₂ : LLBC.Ty}, LLBC.Ty.EqUpToRegions τ₁ τ₂ →
      llbcHasNoRegions τ₂ = true → τ₁ = τ₂
  | _, _, .bool, _ | _, _, .int, _ | _, _, .unit, _ => rfl
  | _, _, .pair h₀ h₁, h => by
    simp only [llbcHasNoRegions, Bool.and_eq_true] at h
    rw [llbcTy_eq_of_llbcEqUpToRegions_of_hasNoRegions h₀ h.1,
      llbcTy_eq_of_llbcEqUpToRegions_of_hasNoRegions h₁ h.2]
  | _, _, .sum h₀ h₁, h => by
    simp only [llbcHasNoRegions, Bool.and_eq_true] at h
    rw [llbcTy_eq_of_llbcEqUpToRegions_of_hasNoRegions h₀ h.1,
      llbcTy_eq_of_llbcEqUpToRegions_of_hasNoRegions h₁ h.2]
  | _, _, .ref _ _ _, h | _, _, .refMut _ _ _, h => by simp [llbcHasNoRegions] at h
  | _, _, .rawPtr h₀, h => by
    simp only [llbcHasNoRegions] at h
    rw [llbcTy_eq_of_llbcEqUpToRegions_of_hasNoRegions h₀ h]
  | _, _, .unsafeCell h₀, h => by
    simp only [llbcHasNoRegions] at h
    rw [llbcTy_eq_of_llbcEqUpToRegions_of_hasNoRegions h₀ h]
  | _, _, .adt ha, h => by
    simp only [llbcHasNoRegions] at h
    rw [adtSpec_eq_of_llbcEqUpToRegions_of_hasNoRegions ha h]
end

theorem eq_of_eqUpToRegions_of_hasNoRegions :
    ∀ {τ₁ τ₂ : LLBCSharp.Ty}, LLBCSharp.EqUpToRegions τ₁ τ₂ → τ₂.hasNoRegions = true → τ₁ = τ₂
  | _, _, .bool, _ | _, _, .int, _ | _, _, .unit, _ => rfl
  | _, _, .pair h₀ h₁, h => by
    simp only [LLBCSharp.Ty.hasNoRegions, Bool.and_eq_true] at h
    rw [eq_of_eqUpToRegions_of_hasNoRegions h₀ h.1, eq_of_eqUpToRegions_of_hasNoRegions h₁ h.2]
  | _, _, .sum h₀ h₁, h => by
    simp only [LLBCSharp.Ty.hasNoRegions, Bool.and_eq_true] at h
    rw [eq_of_eqUpToRegions_of_hasNoRegions h₀ h.1, eq_of_eqUpToRegions_of_hasNoRegions h₁ h.2]
  | _, _, .ref _ _ _, h | _, _, .refMut _ _ _, h => by simp [LLBCSharp.Ty.hasNoRegions] at h
  | _, _, .rawPtr h₀, h => by
    simp only [LLBCSharp.Ty.hasNoRegions] at h
    rw [eq_of_eqUpToRegions_of_hasNoRegions h₀ h]
  | _, _, .unsafeCell h₀, h => by
    simp only [LLBCSharp.Ty.hasNoRegions] at h
    rw [eq_of_eqUpToRegions_of_hasNoRegions h₀ h]
  | _, _, .adt ha, h => by
    simp only [LLBCSharp.Ty.hasNoRegions] at h
    rw [adtSpec_eq_of_llbcEqUpToRegions_of_hasNoRegions ha h]

theorem eq_of_eqUpToRegions_of_hasBorrows_false {τ₁ τ₂ : LLBCSharp.Ty}
    (heq : LLBCSharp.EqUpToRegions τ₁ τ₂) (hb : τ₂.hasBorrows = false)
    (hnr : τ₂.noRawPtrRegions = true) : τ₁ = τ₂ :=
  eq_of_eqUpToRegions_of_hasNoRegions heq
    (hasNoRegions_of_hasBorrows_false_of_noRawPtrRegions τ₂ hb hnr)

/-- Conservative `flatMut` predicate on `GTy` under `tps`. -/
def GTy.flatMutOf (tps : List TyParamDecl) : GTy → Bool
  | .bool | .int | .unit | .rawPtr _ => true
  | .pair τ₀ τ₁ | .sum τ₀ τ₁ => τ₀.flatMutOf tps && τ₁.flatMutOf tps
  | .ref _ τ => τ.flatMutOf tps
  | .refMut _ τ | .unsafeCell τ => !τ.hasBorrowsOf tps
  | .adt s => !s.typeArgs.hasBorrowsOf tps
  | .tvar α => (tps.find? (·.id == α)).isSome

/-- Conservative `hasTopRef` predicate on `GTy` under `tps`: `.tvar α` is top-ref-free only when `tp.noBorrows = true`. -/
def GTy.hasTopRefOf (tps : List TyParamDecl) : GTy → Bool
  | .pair τ₀ τ₁ | .sum τ₀ τ₁ => τ₀.hasTopRefOf tps || τ₁.hasTopRefOf tps
  | .ref _ _ => true
  | .tvar α => match tps.find? (·.id == α) with
    | some tp => !tp.noBorrows
    | none => true
  | _ => false

/-- Conservative `noRefInRef` predicate on `GTy` under `tps`. -/
def GTy.noRefInRefOf (tps : List TyParamDecl) : GTy → Bool
  | .pair τ₀ τ₁ | .sum τ₀ τ₁ => τ₀.noRefInRefOf tps && τ₁.noRefInRefOf tps
  | .ref _ τ => !τ.hasTopRefOf tps && τ.noRefInRefOf tps
  | .refMut _ τ | .unsafeCell τ => τ.noRefInRefOf tps
  | .tvar α => (tps.find? (·.id == α)).isSome
  | _ => true

private theorem hasTopRef_false_of_hasBorrows_false :
    ∀ {τ : LLBCSharp.Ty}, τ.hasBorrows = false → τ.hasTopRef = false
  | .bool, _ | .int, _ | .unit, _ | .rawPtr _, _ | .refMut _ _, _ | .unsafeCell _, _ | .adt _, _ => rfl
  | .ref _ _, h => by simp [LLBCSharp.Ty.hasBorrows] at h
  | .pair τ₀ τ₁, h | .sum τ₀ τ₁, h => by
    simp only [LLBCSharp.Ty.hasBorrows, Bool.or_eq_false_iff] at h
    simp [LLBCSharp.Ty.hasTopRef, hasTopRef_false_of_hasBorrows_false h.1,
      hasTopRef_false_of_hasBorrows_false h.2]

theorem substGTySym_hasTopRef_false {tps : List TyParamDecl} {fnRegs : List LLBC.RegionVar}
    {θ : TySubst} (hval : ValidTySubst tps fnRegs θ) :
    ∀ {τ : GTy}, τ.hasTopRefOf tps = false → (substGTySym θ τ).hasTopRef = false
  | .bool, _ | .int, _ | .unit, _ | .rawPtr _, _ | .refMut _ _, _ | .unsafeCell _, _ | .adt _, _ => rfl
  | .ref _ _, h => by simp [GTy.hasTopRefOf] at h
  | .pair _ _, h => by
    simp only [GTy.hasTopRefOf, Bool.or_eq_false_iff] at h
    simp [substGTySym_pair, LLBCSharp.Ty.hasTopRef,
      substGTySym_hasTopRef_false hval h.1, substGTySym_hasTopRef_false hval h.2]
  | .sum _ _, h => by
    simp only [GTy.hasTopRefOf, Bool.or_eq_false_iff] at h
    simp [substGTySym_sum, LLBCSharp.Ty.hasTopRef,
      substGTySym_hasTopRef_false hval h.1, substGTySym_hasTopRef_false hval h.2]
  | .tvar α, h => by
    dsimp only [GTy.hasTopRefOf] at h
    cases hfind : tps.find? (·.id == α) with
    | none => rw [hfind] at h; cases h
    | some tp =>
      rw [hfind] at h
      simp only [Bool.not_eq_false'] at h
      have hmem := List.mem_of_find?_eq_some hfind
      have hbeq : (tp.id == α) = true := List.find?_some (p := fun tp : TyParamDecl => tp.id == α) hfind
      have heq : tp.id = α := beq_iff_eq.mp hbeq
      rw [← heq]
      exact hasTopRef_false_of_hasBorrows_false ((hval tp hmem).2.2.2.2.2.2.2.2.2.1 h)

theorem substGTySym_noRefInRef {tps : List TyParamDecl} {fnRegs : List LLBC.RegionVar}
    {θ : TySubst} (hval : ValidTySubst tps fnRegs θ) :
    ∀ {τ : GTy}, τ.noRefInRefOf tps = true → (substGTySym θ τ).noRefInRef = true := by
  intro τ
  induction τ with
  | bool | int | unit | rawPtr _ | adt _ =>
    intro _
    rfl
  | pair τ₀ τ₁ ih₀ ih₁ =>
    intro h
    simp only [GTy.noRefInRefOf, Bool.and_eq_true] at h
    simp [substGTySym_pair, LLBCSharp.Ty.noRefInRef, ih₀ h.1, ih₁ h.2]
  | sum τ₀ τ₁ ih₀ ih₁ =>
    intro h
    simp only [GTy.noRefInRefOf, Bool.and_eq_true] at h
    simp [substGTySym_sum, LLBCSharp.Ty.noRefInRef, ih₀ h.1, ih₁ h.2]
  | ref ρ τ ih =>
    intro h
    simp only [GTy.noRefInRefOf, Bool.and_eq_true, Bool.not_eq_true'] at h
    simp [substGTySym_ref, LLBCSharp.Ty.noRefInRef,
      substGTySym_hasTopRef_false hval h.1, ih h.2]
  | refMut ρ τ ih =>
    intro h
    simpa [GTy.noRefInRefOf, substGTySym_refMut, LLBCSharp.Ty.noRefInRef] using ih h
  | unsafeCell τ ih =>
    intro h
    simpa [GTy.noRefInRefOf, substGTySym_unsafeCell, LLBCSharp.Ty.noRefInRef] using ih h
  | tvar α =>
    intro h
    dsimp only [GTy.noRefInRefOf] at h
    cases hfind : tps.find? (·.id == α) with
    | none => rw [hfind] at h; cases h
    | some tp =>
      have hmem := List.mem_of_find?_eq_some hfind
      have hbeq : (tp.id == α) = true := List.find?_some (p := fun tp : TyParamDecl => tp.id == α) hfind
      have heq : tp.id = α := beq_iff_eq.mp hbeq
      rw [← heq]
      exact (hval tp hmem).1

theorem substGTySym_flatMut {tps : List TyParamDecl} {fnRegs : List LLBC.RegionVar}
    {θ : TySubst} (hval : ValidTySubst tps fnRegs θ) :
    ∀ {τ : GTy}, τ.flatMutOf tps = true → (substGTySym θ τ).flatMut = true := by
  intro τ
  induction τ with
  | bool | int | unit | rawPtr _ =>
    intro _
    rfl
  | pair τ₀ τ₁ ih₀ ih₁ =>
    intro h
    simp only [GTy.flatMutOf, Bool.and_eq_true] at h
    simp [substGTySym_pair, LLBCSharp.Ty.flatMut, ih₀ h.1, ih₁ h.2]
  | sum τ₀ τ₁ ih₀ ih₁ =>
    intro h
    simp only [GTy.flatMutOf, Bool.and_eq_true] at h
    simp [substGTySym_sum, LLBCSharp.Ty.flatMut, ih₀ h.1, ih₁ h.2]
  | ref ρ τ ih =>
    intro h
    simpa [GTy.flatMutOf, substGTySym_ref, LLBCSharp.Ty.flatMut] using ih h
  | refMut ρ τ _ =>
    intro h
    simp only [GTy.flatMutOf, Bool.not_eq_true'] at h
    simp [substGTySym_refMut, LLBCSharp.Ty.flatMut,
      substGTySym_hasBorrows_false_of_hasBorrowsOf_false hval h]
  | unsafeCell τ _ =>
    intro h
    simp only [GTy.flatMutOf, Bool.not_eq_true'] at h
    simp [substGTySym_unsafeCell, LLBCSharp.Ty.flatMut,
      substGTySym_hasBorrows_false_of_hasBorrowsOf_false hval h]
  | adt s =>
    intro h
    cases s with
    | mk nm args szm1 m fr se sy cp rs bms =>
      simp only [GTy.flatMutOf, GAdtSpec.typeArgs, Bool.not_eq_true'] at h
      have hargs := substGTyList_hasBorrows_false θ hval h
      simp only [substGTySym, substGTy, LLBCSharp.toSymbolicTy, LLBCSharp.Ty.flatMut,
        substGAdtSpec, LLBC.AdtSpec.flatMut_eq, LLBC.AdtSpec.typeArgs]
      simp [hargs]
  | tvar α =>
    intro h
    dsimp only [GTy.flatMutOf] at h
    cases hfind : tps.find? (·.id == α) with
    | none => rw [hfind] at h; cases h
    | some tp =>
      have hmem := List.mem_of_find?_eq_some hfind
      have hbeq : (tp.id == α) = true := List.find?_some (p := fun tp : TyParamDecl => tp.id == α) hfind
      have heq : tp.id = α := beq_iff_eq.mp hbeq
      rw [← heq]
      exact (hval tp hmem).2.1

mutual
private theorem substGTyList_noRawPtrRegions {tps : List TyParamDecl} {fnRegs : List LLBC.RegionVar}
    {θ : TySubst} (hval : ValidTySubst tps fnRegs θ) :
    ∀ (l : GTyList), l.noRawPtrRegionsOf tps = true →
      llbcTyListNoRawPtrRegions (substGTyList θ l) = true
  | .nil, _ => rfl
  | .cons hd tl, h => by
    simp only [GTyList.noRawPtrRegionsOf, Bool.and_eq_true] at h
    have hhd := substGTySym_noRawPtrRegions hval hd h.1
    rw [substGTySym, toSymbolicTy_noRawPtrRegions_eq] at hhd
    simp [substGTyList, llbcTyListNoRawPtrRegions, hhd, substGTyList_noRawPtrRegions hval tl h.2]

private theorem substGAdtSpec_noRawPtrRegions {tps : List TyParamDecl} {fnRegs : List LLBC.RegionVar}
    {θ : TySubst} (hval : ValidTySubst tps fnRegs θ) :
    ∀ (s : GAdtSpec), s.noRawPtrRegionsOf tps = true →
      adtSpecNoRawPtrRegions (substGAdtSpec θ s) = true
  | .mk _ args _ _ _ _ _ _ _ _, h => by
    simp only [GAdtSpec.noRawPtrRegionsOf] at h
    simpa [substGAdtSpec, adtSpecNoRawPtrRegions] using substGTyList_noRawPtrRegions hval args h

theorem substGTySym_noRawPtrRegions {tps : List TyParamDecl} {fnRegs : List LLBC.RegionVar}
    {θ : TySubst} (hval : ValidTySubst tps fnRegs θ) :
    ∀ (τ : GTy), τ.noRawPtrRegionsOf tps = true → (substGTySym θ τ).noRawPtrRegions = true
  | .bool, _ | .int, _ | .unit, _ => rfl
  | .pair τ₀ τ₁, h => by
    simp only [GTy.noRawPtrRegionsOf, Bool.and_eq_true] at h
    simp [substGTySym_pair, LLBCSharp.Ty.noRawPtrRegions,
      substGTySym_noRawPtrRegions hval τ₀ h.1, substGTySym_noRawPtrRegions hval τ₁ h.2]
  | .sum τ₀ τ₁, h => by
    simp only [GTy.noRawPtrRegionsOf, Bool.and_eq_true] at h
    simp [substGTySym_sum, LLBCSharp.Ty.noRawPtrRegions,
      substGTySym_noRawPtrRegions hval τ₀ h.1, substGTySym_noRawPtrRegions hval τ₁ h.2]
  | .ref _ τ₀, h => by
    simpa [GTy.noRawPtrRegionsOf, substGTySym_ref, LLBCSharp.Ty.noRawPtrRegions] using
      substGTySym_noRawPtrRegions hval τ₀ h
  | .refMut _ τ₀, h => by
    simpa [GTy.noRawPtrRegionsOf, substGTySym_refMut, LLBCSharp.Ty.noRawPtrRegions] using
      substGTySym_noRawPtrRegions hval τ₀ h
  | .unsafeCell τ₀, h => by
    simpa [GTy.noRawPtrRegionsOf, substGTySym_unsafeCell, LLBCSharp.Ty.noRawPtrRegions] using
      substGTySym_noRawPtrRegions hval τ₀ h
  | .rawPtr τ₀, h => by
    simp only [GTy.noRawPtrRegionsOf, Bool.and_eq_true, Bool.not_eq_true'] at h
    have hb := substGTySym_hasBorrows_false_of_hasBorrowsOf_false hval h.1
    have hnr := substGTySym_noRawPtrRegions hval τ₀ h.2
    simpa [substGTySym_rawPtr, LLBCSharp.Ty.noRawPtrRegions] using
      hasNoRegions_of_hasBorrows_false_of_noRawPtrRegions (substGTySym θ τ₀) hb hnr
  | .adt s, h => by
    simp only [GTy.noRawPtrRegionsOf] at h
    simpa [substGTySym, substGTy, LLBCSharp.toSymbolicTy, LLBCSharp.Ty.noRawPtrRegions] using
      substGAdtSpec_noRawPtrRegions hval s h
  | .tvar α, h => by
    dsimp only [GTy.noRawPtrRegionsOf] at h
    cases hfind : tps.find? (·.id == α) with
    | none => rw [hfind] at h; cases h
    | some tp =>
      have hmem := List.mem_of_find?_eq_some hfind
      have hbeq : (tp.id == α) = true := List.find?_some (p := fun tp : TyParamDecl => tp.id == α) hfind
      have heq : tp.id = α := beq_iff_eq.mp hbeq
      rw [← heq]
      exact (hval tp hmem).2.2.2.1
end

theorem substGValWith_canTakeImmBor (expandRefMut : Bool) (loanOf : LLBCSharp.SymId → LLBC.Loan)
    (θ : TySubst) :
    ∀ {v : GVal}, v.canTakeImmBor = true → (substGValWith expandRefMut loanOf θ v).canTakeImmBor = true := by
  intro v
  induction v with
  | lit _ | unit | borrowShr _ _ | sym _ _ =>
    intro _
    rfl
  | symB _ τ =>
    intro _
    dsimp only [substGValWith]
    cases expandRefMut
    · cases (substGTySym θ τ).hasBorrows <;> rfl
    · cases substGTySym θ τ
      all_goals
        first | (cases LLBCSharp.Ty.hasBorrows _ <;> rfl) | (dsimp only; cases !LLBCSharp.Ty.hasBorrows _ <;> rfl)
  | pair v₀ v₁ ih₀ ih₁ =>
    intro h
    simp only [GVal.canTakeImmBor, Bool.and_eq_true] at h
    simp [substGValWith, LLBCSharp.Val.canTakeImmBor, ih₀ h.1, ih₁ h.2]
  | left v _ ih =>
    intro h
    simpa [GVal.canTakeImmBor, substGValWith, LLBCSharp.Val.canTakeImmBor] using ih h
  | right _ v ih =>
    intro h
    simpa [GVal.canTakeImmBor, substGValWith, LLBCSharp.Val.canTakeImmBor] using ih h
  | borrowMut _ v ih =>
    intro h
    simpa [GVal.canTakeImmBor, substGValWith, LLBCSharp.Val.canTakeImmBor] using ih h
  | loanShr _ v ih =>
    intro h
    simpa [GVal.canTakeImmBor, substGValWith, LLBCSharp.Val.canTakeImmBor] using ih h
  | bot _ | ignored _ | loanMut _ _ | resBorrowMut _ _ =>
    intro h
    simp [GVal.canTakeImmBor] at h

theorem substGVal_canTakeImmBor (θ : TySubst) {v : GVal} (h : v.canTakeImmBor = true) :
    (substGVal θ v).canTakeImmBor = true :=
  substGValWith_canTakeImmBor false (fun _ => 0) θ h

theorem substGValWith_canEndMutBor (expandRefMut : Bool) (loanOf : LLBCSharp.SymId → LLBC.Loan)
    (θ : TySubst) :
    ∀ {v : GVal}, v.canEndMutBor = true → (substGValWith expandRefMut loanOf θ v).canEndMutBor = true := by
  intro v
  induction v with
  | lit _ | unit | bot _ | borrowShr _ _ | sym _ _ =>
    intro _
    rfl
  | symB _ τ =>
    intro _
    dsimp only [substGValWith]
    cases expandRefMut
    · cases (substGTySym θ τ).hasBorrows <;> rfl
    · cases substGTySym θ τ
      all_goals
        first | (cases LLBCSharp.Ty.hasBorrows _ <;> rfl) | (dsimp only; cases !LLBCSharp.Ty.hasBorrows _ <;> rfl)
  | pair v₀ v₁ ih₀ ih₁ =>
    intro h
    simp only [GVal.canEndMutBor, Bool.and_eq_true] at h
    simp [substGValWith, LLBCSharp.Val.canEndMutBor, ih₀ h.1, ih₁ h.2]
  | left v _ ih =>
    intro h
    simpa [GVal.canEndMutBor, substGValWith, LLBCSharp.Val.canEndMutBor] using ih h
  | right _ v ih =>
    intro h
    simpa [GVal.canEndMutBor, substGValWith, LLBCSharp.Val.canEndMutBor] using ih h
  | borrowMut _ v ih =>
    intro h
    simpa [GVal.canEndMutBor, substGValWith, LLBCSharp.Val.canEndMutBor] using ih h
  | ignored _ | loanMut _ _ | loanShr _ _ | resBorrowMut _ _ =>
    intro h
    simp [GVal.canEndMutBor] at h

theorem substGVal_canEndMutBor (θ : TySubst) {v : GVal} (h : v.canEndMutBor = true) :
    (substGVal θ v).canEndMutBor = true :=
  substGValWith_canEndMutBor false (fun _ => 0) θ h

theorem GVal.hasOuterLoan_false_of_canEndMutBor :
    ∀ {v : GVal}, v.canEndMutBor = true → v.hasOuterLoan = false := by
  intro v
  induction v with
  | lit _ | unit | bot _ | ignored _ | sym _ _ | symB _ _ | borrowMut _ _ | borrowShr _ _ =>
    intro _
    rfl
  | pair v₀ v₁ ih₀ ih₁ =>
    intro h
    simp only [GVal.canEndMutBor, Bool.and_eq_true] at h
    simp [GVal.hasOuterLoan, ih₀ h.1, ih₁ h.2]
  | left v _ ih =>
    intro h
    simpa [GVal.hasOuterLoan] using ih h
  | right _ v ih =>
    intro h
    simpa [GVal.hasOuterLoan] using ih h
  | loanMut _ _ | loanShr _ _ | resBorrowMut _ _ =>
    intro h
    simp [GVal.canEndMutBor] at h

theorem substGValWith_canOverwriteInAssign (expandRefMut : Bool) (loanOf : LLBCSharp.SymId → LLBC.Loan)
    (θ : TySubst) {v : GVal} (h : v.canOverwriteInAssign = true) :
    (substGValWith expandRefMut loanOf θ v).canOverwriteInAssign = true := by
  have hol : v.hasOuterLoan = false := GVal.hasOuterLoan_false_of_canEndMutBor h
  simp [LLBCSharp.Val.canOverwriteInAssign, substGValWith_hasOuterLoan expandRefMut loanOf θ v, hol]

theorem substGVal_canOverwriteInAssign (θ : TySubst) {v : GVal} (h : v.canOverwriteInAssign = true) :
    (substGVal θ v).canOverwriteInAssign = true :=
  substGValWith_canOverwriteInAssign false (fun _ => 0) θ h

theorem substGValWith_isPlainVal_of_isPlain (expandRefMut : Bool) (loanOf : LLBCSharp.SymId → LLBC.Loan)
    (θ : TySubst) {tps : List TyParamDecl} :
    ∀ {v : GVal}, v.isPlain tps = true → (substGValWith expandRefMut loanOf θ v).isPlainVal = true := by
  intro v
  induction v with
  | lit _ | unit | sym _ _ =>
    intro _
    rfl
  | pair v₀ v₁ ih₀ ih₁ =>
    intro h
    simp only [GVal.isPlain, Bool.and_eq_true] at h
    simp [substGValWith, LLBCSharp.Val.isPlainVal, ih₀ h.1, ih₁ h.2]
  | left v _ ih =>
    intro h
    simpa [GVal.isPlain, substGValWith, LLBCSharp.Val.isPlainVal] using ih h
  | right _ v ih =>
    intro h
    simpa [GVal.isPlain, substGValWith, LLBCSharp.Val.isPlainVal] using ih h
  | bot _ | ignored _ | symB _ _ | borrowMut _ _ | loanMut _ _
  | borrowShr _ _ | loanShr _ _ | resBorrowMut _ _ =>
    intro h
    simp [GVal.isPlain] at h

theorem substGValWith_isPlainOrIgnored_of_isPlainOrIgnored (expandRefMut : Bool)
    (loanOf : LLBCSharp.SymId → LLBC.Loan) (θ : TySubst) {tps : List TyParamDecl} :
    ∀ {v : GVal}, v.isPlainOrIgnored tps = true →
      (substGValWith expandRefMut loanOf θ v).isPlainOrIgnored = true := by
  intro v
  induction v with
  | ignored _ | lit _ | unit | sym _ _ =>
    intro _
    rfl
  | pair v₀ v₁ _ _ =>
    intro h
    have hp := substGValWith_isPlainVal_of_isPlain expandRefMut loanOf θ h
    simpa [substGValWith, LLBCSharp.Val.isPlainOrIgnored] using hp
  | left v _ _ =>
    intro h
    have hp := substGValWith_isPlainVal_of_isPlain expandRefMut loanOf θ h
    simpa [substGValWith, LLBCSharp.Val.isPlainOrIgnored] using hp
  | right _ v _ =>
    intro h
    have hp := substGValWith_isPlainVal_of_isPlain expandRefMut loanOf θ h
    simpa [substGValWith, LLBCSharp.Val.isPlainOrIgnored] using hp
  | bot _ | symB _ _ | borrowMut _ _ | loanMut _ _
  | borrowShr _ _ | loanShr _ _ | resBorrowMut _ _ =>
    intro h
    simp [GVal.isPlainOrIgnored, GVal.isPlain] at h

theorem substGValWith_hasNoLoansOrBorrows_of_hasNoLoansOrBorrows (expandRefMut : Bool)
    (loanOf : LLBCSharp.SymId → LLBC.Loan) (θ : TySubst) {tps : List TyParamDecl} :
    ∀ {v : GVal}, v.hasNoLoansOrBorrows tps = true →
      (substGValWith expandRefMut loanOf θ v).hasNoLoansOrBorrows = true := by
  intro v
  induction v with
  | lit _ | unit | bot _ | ignored _ | sym _ _ =>
    intro _
    rfl
  | pair v₀ v₁ ih₀ ih₁ =>
    intro h
    simp only [GVal.hasNoLoansOrBorrows, Bool.and_eq_true] at h
    simp [substGValWith, LLBCSharp.Val.hasNoLoansOrBorrows, ih₀ h.1, ih₁ h.2]
  | left v _ ih =>
    intro h
    simpa [GVal.hasNoLoansOrBorrows, substGValWith, LLBCSharp.Val.hasNoLoansOrBorrows] using ih h
  | right _ v ih =>
    intro h
    simpa [GVal.hasNoLoansOrBorrows, substGValWith, LLBCSharp.Val.hasNoLoansOrBorrows] using ih h
  | symB _ _ | borrowMut _ _ | loanMut _ _ | borrowShr _ _
  | loanShr _ _ | resBorrowMut _ _ =>
    intro h
    simp [GVal.hasNoLoansOrBorrows] at h

theorem substGValWith_isBot (expandRefMut : Bool) (loanOf : LLBCSharp.SymId → LLBC.Loan)
    (θ : TySubst) : ∀ v : GVal, (substGValWith expandRefMut loanOf θ v).isBot = v.isBot
  | .lit l => by cases l <;> rfl
  | .unit | .bot _ | .ignored _ | .pair _ _ | .left _ _ | .right _ _ | .sym _ _
  | .borrowMut _ _ | .loanMut _ _ | .borrowShr _ _ | .loanShr _ _ | .resBorrowMut _ _ => rfl
  | .symB _ τ => by
    dsimp only [substGValWith, GVal.isBot]
    cases expandRefMut
    · cases (substGTySym θ τ).hasBorrows <;> rfl
    · cases substGTySym θ τ
      all_goals
        first | (cases LLBCSharp.Ty.hasBorrows _ <;> rfl) | (dsimp only; cases !LLBCSharp.Ty.hasBorrows _ <;> rfl)

theorem substGValWith_hasPlainTy (expandRefMut : Bool) (loanOf : LLBCSharp.SymId → LLBC.Loan)
    {tps : List TyParamDecl} {fnRegs : List LLBC.RegionVar} {θ : TySubst}
    (hval : ValidTySubst tps fnRegs θ) :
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
        (substGTySym_hasBorrows_false_of_hasBorrowsOf_false hval hb.2)
        (substGTySym_noRawPtrRegions hval τ₁ hnr.2)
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
        (substGTySym_hasBorrows_false_of_hasBorrowsOf_false hval hb.1)
        (substGTySym_noRawPtrRegions hval τ₀ hnr.1)
      simp [substGValWith, substGTySym_sum, LLBCSharp.Val.hasPlainTy, h0,
        ih hp heq.2 hb.2 hnr.2]
    | _ => simp [GVal.ty, GTy.eqUpToRegions] at heq
  | sym σ τ' =>
    intro τ _ heq hb hnr
    dsimp only [GVal.ty] at heq
    have hτ := eq_of_eqUpToRegions_of_hasBorrows_false
      (eqUpToRegions_substGTySym_of_eqUpToRegions heq θ)
      (substGTySym_hasBorrows_false_of_hasBorrowsOf_false hval hb)
      (substGTySym_noRawPtrRegions hval τ hnr)
    simp [substGValWith, LLBCSharp.Val.hasPlainTy, hτ]
  | bot _ | ignored _ | symB _ _ | borrowMut _ _ | loanMut _ _
  | borrowShr _ _ | loanShr _ _ | resBorrowMut _ _ =>
    intro τ hp _ _ _
    simp [GVal.isPlain] at hp

theorem substGValWith_containsLoan_of_ne (expandRefMut : Bool) (loanOf : LLBCSharp.SymId → LLBC.Loan)
    (θ : TySubst) (ℓ : LLBC.Loan) (hne : expandRefMut = true → ∀ σ, loanOf σ ≠ ℓ) :
    ∀ {v : GVal}, (substGValWith expandRefMut loanOf θ v).containsLoan ℓ = v.containsLoan ℓ
  | .lit _ | .unit | .bot _ | .ignored _ | .sym _ _ => rfl
  | .loanMut _ _ | .borrowShr _ _ | .resBorrowMut _ _ => rfl
  | .symB σ τ => by
    dsimp only [substGValWith, GVal.containsLoan]
    cases he : expandRefMut
    · cases (substGTySym θ τ).hasBorrows <;> rfl
    · have hneσ : ℓ ≠ loanOf σ := Ne.symm (hne he σ)
      cases substGTySym θ τ
      all_goals
        first
        | (cases LLBCSharp.Ty.hasBorrows _ <;> rfl)
        | (dsimp only; cases !LLBCSharp.Ty.hasBorrows _ <;> simp [LLBCSharp.Val.containsLoan, hneσ])
  | .borrowMut _ v => by
    simp [substGValWith, LLBCSharp.Val.containsLoan, GVal.containsLoan,
      substGValWith_containsLoan_of_ne expandRefMut loanOf θ ℓ hne (v := v)]
  | .loanShr _ v => by
    simp [substGValWith, LLBCSharp.Val.containsLoan, GVal.containsLoan,
      substGValWith_containsLoan_of_ne expandRefMut loanOf θ ℓ hne (v := v)]
  | .pair v₀ v₁ => by
    simp [substGValWith, LLBCSharp.Val.containsLoan, GVal.containsLoan,
      substGValWith_containsLoan_of_ne expandRefMut loanOf θ ℓ hne (v := v₀),
      substGValWith_containsLoan_of_ne expandRefMut loanOf θ ℓ hne (v := v₁)]
  | .left v _ => by
    simpa [substGValWith, LLBCSharp.Val.containsLoan, GVal.containsLoan] using
      substGValWith_containsLoan_of_ne expandRefMut loanOf θ ℓ hne (v := v)
  | .right _ v => by
    simpa [substGValWith, LLBCSharp.Val.containsLoan, GVal.containsLoan] using
      substGValWith_containsLoan_of_ne expandRefMut loanOf θ ℓ hne (v := v)

theorem substGVal_containsLoan (θ : TySubst) (ℓ : LLBC.Loan) (v : GVal) :
    (substGVal θ v).containsLoan ℓ = v.containsLoan ℓ :=
  substGValWith_containsLoan_of_ne false (fun _ => 0) θ ℓ (fun h => by cases h)

theorem substGValWith_containsBorrowShrRes (expandRefMut : Bool)
    (loanOf : LLBCSharp.SymId → LLBC.Loan) (θ : TySubst) (ℓ : LLBC.Loan) :
    ∀ v : GVal, (substGValWith expandRefMut loanOf θ v).containsBorrowShrRes ℓ = v.containsBorrowShrRes ℓ
  | .lit _ | .unit | .bot _ | .ignored _ | .sym _ _ => rfl
  | .loanMut _ _ | .borrowShr _ _ | .resBorrowMut _ _ => rfl
  | .symB _ τ => by
    dsimp only [substGValWith, GVal.containsBorrowShrRes]
    cases expandRefMut
    · cases (substGTySym θ τ).hasBorrows <;> rfl
    · cases substGTySym θ τ
      all_goals
        first | (cases LLBCSharp.Ty.hasBorrows _ <;> rfl) | (dsimp only; cases !LLBCSharp.Ty.hasBorrows _ <;> rfl)
  | .borrowMut _ v => by
    simpa [substGValWith, LLBCSharp.Val.containsBorrowShrRes, GVal.containsBorrowShrRes] using
      substGValWith_containsBorrowShrRes expandRefMut loanOf θ ℓ v
  | .loanShr _ v => by
    simpa [substGValWith, LLBCSharp.Val.containsBorrowShrRes, GVal.containsBorrowShrRes] using
      substGValWith_containsBorrowShrRes expandRefMut loanOf θ ℓ v
  | .pair v₀ v₁ => by
    simp [substGValWith, LLBCSharp.Val.containsBorrowShrRes, GVal.containsBorrowShrRes,
      substGValWith_containsBorrowShrRes expandRefMut loanOf θ ℓ v₀,
      substGValWith_containsBorrowShrRes expandRefMut loanOf θ ℓ v₁]
  | .left v _ => by
    simpa [substGValWith, LLBCSharp.Val.containsBorrowShrRes, GVal.containsBorrowShrRes] using
      substGValWith_containsBorrowShrRes expandRefMut loanOf θ ℓ v
  | .right _ v => by
    simpa [substGValWith, LLBCSharp.Val.containsBorrowShrRes, GVal.containsBorrowShrRes] using
      substGValWith_containsBorrowShrRes expandRefMut loanOf θ ℓ v

theorem substGValWith_containsSym (expandRefMut : Bool) (loanOf : LLBCSharp.SymId → LLBC.Loan)
    (θ : TySubst) (σ : LLBCSharp.SymId) :
    ∀ v : GVal, (substGValWith expandRefMut loanOf θ v).containsSym σ = v.containsSym σ
  | .lit _ | .unit | .bot _ | .ignored _ | .loanMut _ _ | .borrowShr _ _ | .resBorrowMut _ _ => rfl
  | .sym _ _ => rfl
  | .symB _ τ => by
    dsimp only [substGValWith, GVal.containsSym]
    cases expandRefMut
    · cases (substGTySym θ τ).hasBorrows <;> rfl
    · cases substGTySym θ τ
      all_goals
        first | (cases LLBCSharp.Ty.hasBorrows _ <;> rfl) | (dsimp only; cases !LLBCSharp.Ty.hasBorrows _ <;> rfl)
  | .borrowMut _ v => by
    simpa [substGValWith, LLBCSharp.Val.containsSym, GVal.containsSym] using
      substGValWith_containsSym expandRefMut loanOf θ σ v
  | .loanShr _ v => by
    simpa [substGValWith, LLBCSharp.Val.containsSym, GVal.containsSym] using
      substGValWith_containsSym expandRefMut loanOf θ σ v
  | .pair v₀ v₁ => by
    simp [substGValWith, LLBCSharp.Val.containsSym, GVal.containsSym,
      substGValWith_containsSym expandRefMut loanOf θ σ v₀,
      substGValWith_containsSym expandRefMut loanOf θ σ v₁]
  | .left v _ => by
    simpa [substGValWith, LLBCSharp.Val.containsSym, GVal.containsSym] using
      substGValWith_containsSym expandRefMut loanOf θ σ v
  | .right _ v => by
    simpa [substGValWith, LLBCSharp.Val.containsSym, GVal.containsSym] using
      substGValWith_containsSym expandRefMut loanOf θ σ v

theorem substGValWith_stripLoans (expandRefMut : Bool) (loanOf : LLBCSharp.SymId → LLBC.Loan)
    (θ : TySubst) :
    ∀ v : GVal, (substGValWith expandRefMut loanOf θ v).stripLoans =
      substGValWith expandRefMut loanOf θ v.stripLoans
  | .loanShr _ v => substGValWith_stripLoans expandRefMut loanOf θ v
  | .lit l => by cases l <;> rfl
  | .unit | .bot _ | .ignored _ | .pair _ _ | .left _ _ | .right _ _ | .sym _ _
  | .borrowMut _ _ | .loanMut _ _ | .borrowShr _ _ | .resBorrowMut _ _ => rfl
  | .symB _ τ => by
    dsimp only [substGValWith, GVal.stripLoans]
    cases expandRefMut
    · cases (substGTySym θ τ).hasBorrows <;> rfl
    · cases substGTySym θ τ
      all_goals
        first | (cases LLBCSharp.Ty.hasBorrows _ <;> rfl) | (dsimp only; cases !LLBCSharp.Ty.hasBorrows _ <;> rfl)

theorem substGValWith_substLoan (expandRefMut : Bool) (loanOf : LLBCSharp.SymId → LLBC.Loan)
    (θ : TySubst) (ℓ_new ℓ_old : LLBC.Loan) (hne : expandRefMut = true → ∀ σ, loanOf σ ≠ ℓ_old) :
    ∀ v : GVal, substGValWith expandRefMut loanOf θ (v.substLoan ℓ_new ℓ_old) =
      (substGValWith expandRefMut loanOf θ v).substLoan ℓ_new ℓ_old
  | .lit _ | .unit | .bot _ | .ignored _ | .sym _ _ => rfl
  | .loanMut _ _ | .borrowShr _ _ | .resBorrowMut _ _ => rfl
  | .symB σ τ => by
    dsimp only [GVal.substLoan, substGValWith]
    cases he : expandRefMut
    · cases (substGTySym θ τ).hasBorrows <;> rfl
    · have hneσ : (loanOf σ == ℓ_old) = false := beq_false_of_ne (hne he σ)
      cases substGTySym θ τ
      all_goals
        first | (cases LLBCSharp.Ty.hasBorrows _ <;> rfl) | (dsimp only; cases !LLBCSharp.Ty.hasBorrows _ <;> simp [LLBCSharp.Val.substLoan, hneσ])
  | .borrowMut _ v => by
    simp [GVal.substLoan, substGValWith, LLBCSharp.Val.substLoan,
      substGValWith_substLoan expandRefMut loanOf θ ℓ_new ℓ_old hne v]
  | .loanShr _ v => by
    simp [GVal.substLoan, substGValWith, LLBCSharp.Val.substLoan,
      substGValWith_substLoan expandRefMut loanOf θ ℓ_new ℓ_old hne v]
  | .pair v₀ v₁ => by
    simp [GVal.substLoan, substGValWith, LLBCSharp.Val.substLoan,
      substGValWith_substLoan expandRefMut loanOf θ ℓ_new ℓ_old hne v₀,
      substGValWith_substLoan expandRefMut loanOf θ ℓ_new ℓ_old hne v₁]
  | .left v _ => by
    simp [GVal.substLoan, substGValWith, LLBCSharp.Val.substLoan,
      substGValWith_substLoan expandRefMut loanOf θ ℓ_new ℓ_old hne v]
  | .right _ v => by
    simp [GVal.substLoan, substGValWith, LLBCSharp.Val.substLoan,
      substGValWith_substLoan expandRefMut loanOf θ ℓ_new ℓ_old hne v]

/-- Whether `v` contains no `.symB σ_old _` subterm. -/
def GVal.noSymB (σ_old : LLBCSharp.SymId) : GVal → Bool
  | .symB σ _ => σ != σ_old
  | .borrowMut _ v | .loanShr _ v | .left v _ | .right _ v => v.noSymB σ_old
  | .pair v₀ v₁ => v₀.noSymB σ_old && v₁.noSymB σ_old
  | _ => true

/-- Whether every `.symB σ_old τ` subterm of `v` with identifier `σ_old` indeed stays `.symB`
    under `substGValWith expandRefMut loanOf θ`. -/
def GVal.symBorrowsValidFor (expandRefMut : Bool) (θ : TySubst) (σ_old : LLBCSharp.SymId) : GVal → Bool
  | .symB σ τ =>
    if σ == σ_old then
      let τs := substGTySym θ τ
      if expandRefMut then
        match τs with
        | .refMut _ τ_in => τ_in.hasBorrows
        | _ => τs.hasBorrows
      else τs.hasBorrows
    else true
  | .borrowMut _ v | .loanShr _ v | .left v _ | .right _ v => v.symBorrowsValidFor expandRefMut θ σ_old
  | .pair v₀ v₁ => v₀.symBorrowsValidFor expandRefMut θ σ_old && v₁.symBorrowsValidFor expandRefMut θ σ_old
  | _ => true

/-- Whether `.sym σ_old τ` occurs in `v` with type matching `(substGValWith ... w).sizeof`. -/
def GVal.symSizeMatches (expandRefMut : Bool) (loanOf : LLBCSharp.SymId → LLBC.Loan)
    (θ : TySubst) (σ_old : LLBCSharp.SymId) (w : GVal) : GVal → Bool
  | .sym σ τ =>
    if σ == σ_old then (substGValWith expandRefMut loanOf θ w).sizeof == (substGTySym θ τ).sizeof
    else true
  | .borrowMut _ v | .loanShr _ v | .left v _ | .right _ v =>
    GVal.symSizeMatches expandRefMut loanOf θ σ_old w v
  | .pair v₀ v₁ =>
    GVal.symSizeMatches expandRefMut loanOf θ σ_old w v₀ &&
      GVal.symSizeMatches expandRefMut loanOf θ σ_old w v₁
  | _ => true

private theorem substSym_substGValWith_symB_of_ne (expandRefMut : Bool)
    (loanOf : LLBCSharp.SymId → LLBC.Loan) (θ : TySubst) (σ σ_old : LLBCSharp.SymId)
    (τ : GTy) (w' : LLBCSharp.Val) (hσ : (σ == σ_old) = false) :
    LLBCSharp.Val.substSym σ_old w' (substGValWith expandRefMut loanOf θ (.symB σ τ)) =
      substGValWith expandRefMut loanOf θ (.symB σ τ) := by
  dsimp only [substGValWith]
  cases expandRefMut
  · cases (substGTySym θ τ).hasBorrows <;> simp [LLBCSharp.Val.substSym, hσ]
  · cases substGTySym θ τ
    all_goals
      first
      | (dsimp only; cases LLBCSharp.Ty.hasBorrows _ <;> simp [LLBCSharp.Val.substSym, hσ])
      | (dsimp only; cases !LLBCSharp.Ty.hasBorrows _ <;> simp [LLBCSharp.Val.substSym, hσ])

private theorem substSymB_substGValWith_symB_of_ne (expandRefMut : Bool)
    (loanOf : LLBCSharp.SymId → LLBC.Loan) (θ : TySubst) (σ σ_new σ_old : LLBCSharp.SymId)
    (τ : GTy) (hσ : (σ == σ_old) = false) :
    (substGValWith expandRefMut loanOf θ (.symB σ τ)).substSymB σ_new σ_old =
      substGValWith expandRefMut loanOf θ (.symB σ τ) := by
  dsimp only [substGValWith]
  cases expandRefMut
  · cases (substGTySym θ τ).hasBorrows <;> simp [LLBCSharp.Val.substSymB, hσ]
  · cases substGTySym θ τ
    all_goals
      first
      | (dsimp only; cases LLBCSharp.Ty.hasBorrows _ <;> simp [LLBCSharp.Val.substSymB, hσ])
      | (dsimp only; cases !LLBCSharp.Ty.hasBorrows _ <;> simp [LLBCSharp.Val.substSymB, hσ])

theorem substGValWith_substSym (expandRefMut : Bool) (loanOf : LLBCSharp.SymId → LLBC.Loan)
    (θ : TySubst) (σ_old : LLBCSharp.SymId) (w : GVal) :
    ∀ {v : GVal},
      v.noSymB σ_old = true →
      GVal.symSizeMatches expandRefMut loanOf θ σ_old w v = true →
      substGValWith expandRefMut loanOf θ (GVal.substSym σ_old w v) =
        LLBCSharp.Val.substSym σ_old (substGValWith expandRefMut loanOf θ w)
          (substGValWith expandRefMut loanOf θ v) := by
  intro v
  induction v with
  | lit l => intro _ _; cases l <;> rfl
  | unit | bot _ | ignored _ | loanMut _ _ | borrowShr _ _ | resBorrowMut _ _ =>
    intro _ _; rfl
  | sym σ τ =>
    intro _ hsz
    dsimp only [GVal.symSizeMatches] at hsz
    dsimp only [GVal.substSym, substGValWith]
    cases h : (σ == σ_old)
    · simp [substGValWith, LLBCSharp.Val.substSym, h]
    · simp only [h, ↓reduceIte] at hsz
      simp [LLBCSharp.Val.substSym, h, hsz]
  | symB σ τ =>
    intro hv _
    simp only [GVal.noSymB, bne_iff_ne] at hv
    have hσ : (σ == σ_old) = false := beq_false_of_ne hv
    simpa [GVal.substSym, hσ] using
      (substSym_substGValWith_symB_of_ne expandRefMut loanOf θ σ σ_old τ
        (substGValWith expandRefMut loanOf θ w) hσ).symm
  | borrowMut _ v ih =>
    intro hv hsz
    simp [GVal.substSym, substGValWith, LLBCSharp.Val.substSym, ih hv hsz]
  | loanShr _ v ih =>
    intro hv hsz
    simp [GVal.substSym, substGValWith, LLBCSharp.Val.substSym, ih hv hsz]
  | pair v₀ v₁ ih₀ ih₁ =>
    intro hv hsz
    simp only [GVal.noSymB, GVal.symSizeMatches, Bool.and_eq_true] at hv hsz
    simp [GVal.substSym, substGValWith, LLBCSharp.Val.substSym, ih₀ hv.1 hsz.1, ih₁ hv.2 hsz.2]
  | left v _ ih =>
    intro hv hsz
    simp [GVal.substSym, substGValWith, LLBCSharp.Val.substSym, ih hv hsz]
  | right _ v ih =>
    intro hv hsz
    simp [GVal.substSym, substGValWith, LLBCSharp.Val.substSym, ih hv hsz]

theorem substGValWith_substSymB (expandRefMut : Bool) (loanOf : LLBCSharp.SymId → LLBC.Loan)
    (θ : TySubst) (σ_new σ_old : LLBCSharp.SymId) :
    ∀ {v : GVal}, v.symBorrowsValidFor expandRefMut θ σ_old = true →
      substGValWith expandRefMut loanOf θ (v.substSymB σ_new σ_old) =
        (substGValWith expandRefMut loanOf θ v).substSymB σ_new σ_old := by
  intro v
  induction v with
  | lit l => intro _; cases l <;> rfl
  | unit | bot _ | ignored _ | sym _ _ | loanMut _ _ | borrowShr _ _ | resBorrowMut _ _ =>
    intro _; rfl
  | symB σ τ =>
    intro hv
    dsimp only [GVal.symBorrowsValidFor] at hv
    dsimp only [GVal.substSymB]
    cases hσ : (σ == σ_old)
    · simp only [Bool.false_eq_true, ↓reduceIte]
      exact (substSymB_substGValWith_symB_of_ne expandRefMut loanOf θ σ σ_new σ_old τ hσ).symm
    · simp only [hσ, ↓reduceIte] at hv ⊢
      dsimp only [substGValWith]
      cases he : expandRefMut
      · simp only [he, Bool.false_eq_true, ↓reduceIte] at hv ⊢
        simp [hv, LLBCSharp.Val.substSymB, hσ]
      · simp only [he, ↓reduceIte] at hv ⊢
        cases hτ : substGTySym θ τ with
        | refMut ρ τ_in =>
          simp only [hτ] at hv ⊢
          simp [hv, LLBCSharp.Val.substSymB, hσ]
        | _ =>
          simp only [hτ] at hv ⊢
          simp [hv, LLBCSharp.Val.substSymB, hσ]
  | borrowMut _ v ih =>
    intro hv
    simp [GVal.substSymB, substGValWith, LLBCSharp.Val.substSymB, ih hv]
  | loanShr _ v ih =>
    intro hv
    simp [GVal.substSymB, substGValWith, LLBCSharp.Val.substSymB, ih hv]
  | pair v₀ v₁ ih₀ ih₁ =>
    intro hv
    simp only [GVal.symBorrowsValidFor, Bool.and_eq_true] at hv
    simp [GVal.substSymB, substGValWith, LLBCSharp.Val.substSymB, ih₀ hv.1, ih₁ hv.2]
  | left v _ ih =>
    intro hv
    simp [GVal.substSymB, substGValWith, LLBCSharp.Val.substSymB, ih hv]
  | right _ v ih =>
    intro hv
    simp [GVal.substSymB, substGValWith, LLBCSharp.Val.substSymB, ih hv]

theorem substGValWith_containsLoanMut (expandRefMut : Bool)
    (loanOf : LLBCSharp.SymId → LLBC.Loan) (θ : TySubst) (ℓ : LLBC.Loan) :
    ∀ {v : GVal}, (substGValWith expandRefMut loanOf θ v).containsLoanMut ℓ = v.containsLoanMut ℓ := by
  intro v
  induction v with
  | lit _ | unit | bot _ | ignored _ | sym _ _ | loanMut _ _ | borrowShr _ _ | resBorrowMut _ _ =>
    rfl
  | symB _ τ =>
    dsimp only [substGValWith, GVal.containsLoanMut]
    cases expandRefMut
    · cases (substGTySym θ τ).hasBorrows <;> rfl
    · cases substGTySym θ τ
      all_goals
        first
        | (cases LLBCSharp.Ty.hasBorrows _ <;> rfl)
        | (dsimp only; cases !LLBCSharp.Ty.hasBorrows _ <;> rfl)
  | borrowMut _ v ih =>
    simpa [substGValWith, LLBCSharp.Val.containsLoanMut, GVal.containsLoanMut] using ih
  | loanShr _ v ih =>
    simp [substGValWith, LLBCSharp.Val.containsLoanMut, GVal.containsLoanMut, ih]
  | pair v₀ v₁ ih₀ ih₁ =>
    simp [substGValWith, LLBCSharp.Val.containsLoanMut, GVal.containsLoanMut, ih₀, ih₁]
  | left v _ ih =>
    simpa [substGValWith, LLBCSharp.Val.containsLoanMut, GVal.containsLoanMut] using ih
  | right _ v ih =>
    simpa [substGValWith, LLBCSharp.Val.containsLoanMut, GVal.containsLoanMut] using ih

theorem substGVal_containsLoanMut (θ : TySubst) (ℓ : LLBC.Loan) (v : GVal) :
    (substGVal θ v).containsLoanMut ℓ = v.containsLoanMut ℓ :=
  substGValWith_containsLoanMut false (fun _ => 0) θ ℓ

theorem substGValWith_containsBorrowMut_of_ne (expandRefMut : Bool)
    (loanOf : LLBCSharp.SymId → LLBC.Loan) (θ : TySubst) (ℓ : LLBC.Loan)
    (hne : expandRefMut = true → ∀ σ, loanOf σ ≠ ℓ) :
    ∀ {v : GVal}, (substGValWith expandRefMut loanOf θ v).containsBorrowMut ℓ = v.containsBorrowMut ℓ := by
  intro v
  induction v with
  | lit _ | unit | bot _ | ignored _ | sym _ _ | loanMut _ _ | borrowShr _ _ | resBorrowMut _ _ =>
    rfl
  | symB σ τ =>
    dsimp only [substGValWith, GVal.containsBorrowMut]
    cases he : expandRefMut
    · cases (substGTySym θ τ).hasBorrows <;> rfl
    · have hneσ : ℓ ≠ loanOf σ := Ne.symm (hne he σ)
      cases substGTySym θ τ
      all_goals
        first
        | (cases LLBCSharp.Ty.hasBorrows _ <;> rfl)
        | (dsimp only; cases !LLBCSharp.Ty.hasBorrows _ <;> simp [LLBCSharp.Val.containsBorrowMut, hneσ])
  | borrowMut _ v ih =>
    simp [substGValWith, LLBCSharp.Val.containsBorrowMut, GVal.containsBorrowMut, ih]
  | loanShr _ v ih =>
    simpa [substGValWith, LLBCSharp.Val.containsBorrowMut, GVal.containsBorrowMut] using ih
  | pair v₀ v₁ ih₀ ih₁ =>
    simp [substGValWith, LLBCSharp.Val.containsBorrowMut, GVal.containsBorrowMut, ih₀, ih₁]
  | left v _ ih =>
    simpa [substGValWith, LLBCSharp.Val.containsBorrowMut, GVal.containsBorrowMut] using ih
  | right _ v ih =>
    simpa [substGValWith, LLBCSharp.Val.containsBorrowMut, GVal.containsBorrowMut] using ih

theorem substGVal_containsBorrowMut (θ : TySubst) (ℓ : LLBC.Loan) (v : GVal) :
    (substGVal θ v).containsBorrowMut ℓ = v.containsBorrowMut ℓ :=
  substGValWith_containsBorrowMut_of_ne false (fun _ => 0) θ ℓ (fun h => by cases h)

/-- Lower a `GPlace` directly into `LLBCSharp.Place` via `substGPlace` + `toSymbolicPlace`. -/
abbrev substGPlaceSym (θ : TySubst) (p : GPlace) : LLBCSharp.Place :=
  LLBCSharp.toSymbolicPlace (substGPlace θ p)

/-- Lower a `GOperand` directly into `LLBCSharp.Operand`. -/
abbrev substGOperandSym (θ : TySubst) (op : GOperand) : LLBCSharp.Operand :=
  LLBCSharp.toSymbolicOperand (substGOperand θ op)

/-- Lower a `GRval` directly into `LLBCSharp.Rval`. -/
abbrev substGRvalSym (θ : TySubst) (rv : GRval) : LLBCSharp.Rval :=
  LLBCSharp.toSymbolicRval (substGRval θ rv)

/-- Lower a `GStmt` directly into `LLBCSharp.Stmt`. -/
abbrev substGStmtSym (θ : TySubst) (s : GStmt) : LLBCSharp.Stmt :=
  LLBCSharp.toSymbolicStmt (substGStmt θ s)

theorem substGPlaceSym_ty (θ : TySubst) {p : GPlace} (hp : p.noDerefProjTvar = true) :
    (substGPlaceSym θ p).ty = substGTySym θ p.ty := by
  simp only [substGPlaceSym, LLBCSharp.toSymbolicPlace_ty, substGPlace_ty θ hp, substGTySym]

/-! ## Section 2: `GHole` & `GState` Lowering Coherence -/

private theorem mem_of_lookup_eq_some {α β : Type} [BEq α] [LawfulBEq α]
    {k : α} {v : β} : ∀ xs : List (α × β), xs.lookup k = some v → (k, v) ∈ xs
  | [], h => by cases h
  | (k', v') :: rest, h => by
    simp only [List.lookup] at h
    cases hkk : k == k'
    · rw [hkk] at h
      exact List.mem_cons_of_mem _ (mem_of_lookup_eq_some rest h)
    · rw [hkk] at h
      cases h
      rw [beq_iff_eq.mp hkk]
      exact List.mem_cons_self

private theorem list_map_eq_self {α : Type} {f : α → α} :
    ∀ xs : List α, (∀ x ∈ xs, f x = x) → xs.map f = xs
  | [], _ => rfl
  | x :: xs, h => by
    rw [List.map_cons, h x List.mem_cons_self,
      list_map_eq_self xs (fun y hy => h y (List.mem_cons_of_mem x hy))]

theorem assocSet_lookup {α β : Type} [BEq α] [LawfulBEq α]
    (k q : α) (v : β) (xs : List (α × β)) :
    (assocSet k v xs).lookup q = if q == k then some v else xs.lookup q := by
  induction xs with
  | nil =>
    simp only [assocSet, List.lookup]
    cases (q == k) <;> rfl
  | cons hd rest ih =>
    rcases hd with ⟨k', v'⟩
    simp only [assocSet]
    by_cases hk : k' == k
    · have heq : k' = k := beq_iff_eq.mp hk
      subst heq
      simp only [hk, ↓reduceIte, List.lookup]
      cases (q == k') <;> simp
    · have hkf : (k' == k) = false := Bool.eq_false_iff.mpr hk
      simp only [hkf, Bool.false_eq_true, ↓reduceIte, List.lookup]
      cases hqk' : q == k'
      · simp only [ih]
      · have heq : q = k' := beq_iff_eq.mp hqk'
        subst heq
        have hqk : (q == k) = false := beq_false_of_ne (fun h => hk (beq_iff_eq.mpr h))
        simp [hqk]

theorem assocErase_lookup {α β : Type} [BEq α] [LawfulBEq α]
    (k q : α) (xs : List (α × β)) :
    (assocErase k xs).lookup q = if q == k then none else xs.lookup q := by
  induction xs with
  | nil =>
    simp only [assocErase, List.lookup]
    cases (q == k) <;> rfl
  | cons hd rest ih =>
    rcases hd with ⟨k', v'⟩
    simp only [assocErase]
    by_cases hk : k' == k
    · have heq : k' = k := beq_iff_eq.mp hk
      subst heq
      simp only [hk, ↓reduceIte, List.lookup, ih]
      cases (q == k') <;> simp
    · have hkf : (k' == k) = false := Bool.eq_false_iff.mpr hk
      simp only [hkf, Bool.false_eq_true, ↓reduceIte, List.lookup]
      cases hqk' : q == k'
      · simp only [ih]
      · have heq : q = k' := beq_iff_eq.mp hqk'
        subst heq
        have hqk : (q == k) = false := beq_false_of_ne (fun h => hk (beq_iff_eq.mpr h))
        simp [hqk]

/-- Helper matching `substGStateWith`'s environment fold. -/
private def lowerGEnv (expandRefMut : Bool) (loanOf : LLBCSharp.SymId → LLBC.Loan)
    (θ : TySubst) (env : List (LLBCSharp.Ident × GVal)) : LLBCSharp.Env :=
  env.foldr (fun (id, v) m =>
      Iris.Std.PartialMap.insert (M := LLBCSharp.StateF) m id (substGValWith expandRefMut loanOf θ v))
    (Iris.Std.PartialMap.empty (M := LLBCSharp.StateF))

private theorem get?_lowerGEnv (expandRefMut : Bool) (loanOf : LLBCSharp.SymId → LLBC.Loan)
    (θ : TySubst) (env : List (LLBCSharp.Ident × GVal)) (q : LLBCSharp.Ident) :
    Iris.Std.PartialMap.get? (M := LLBCSharp.StateF) (lowerGEnv expandRefMut loanOf θ env) q =
      (env.lookup q).map (substGValWith expandRefMut loanOf θ) := by
  induction env with
  | nil => rfl
  | cons hd rest ih =>
    rcases hd with ⟨k, v⟩
    simp only [lowerGEnv, List.foldr_cons, List.lookup]
    rw [Iris.Std.LawfulPartialMap.get?_insert (M := LLBCSharp.StateF)]
    by_cases hqk : k = q
    · subst hqk
      simp
    · have hqk' : (q == k) = false := beq_false_of_ne (Ne.symm hqk)
      simp only [hqk, ↓reduceIte, hqk']
      exact ih

theorem substGStateWith_lookupIdent? (expandRefMut : Bool) (loanOf : LLBCSharp.SymId → LLBC.Loan)
    (tps : List TyParamDecl) (θ : TySubst) (Ω : GState) (id : LLBCSharp.Ident) :
    (substGStateWith expandRefMut loanOf tps θ Ω) id =
      (Ω.lookupIdent? id).map (substGValWith expandRefMut loanOf θ) := by
  change Iris.Std.PartialMap.get? (M := LLBCSharp.StateF) (lowerGEnv expandRefMut loanOf θ Ω.env) id = _
  exact get?_lowerGEnv expandRefMut loanOf θ Ω.env id

theorem substGState_lookupIdent? (tps : List TyParamDecl) (θ : TySubst) (Ω : GState)
    (id : LLBCSharp.Ident) :
    (substGState tps θ Ω) id = (Ω.lookupIdent? id).map (substGVal θ) :=
  substGStateWith_lookupIdent? false (fun _ => 0) tps θ Ω id

theorem substGStateWith_lookupVar? (expandRefMut : Bool) (loanOf : LLBCSharp.SymId → LLBC.Loan)
    (tps : List TyParamDecl) (θ : TySubst) (Ω : GState) (x : LLBC.Var) :
    (substGStateWith expandRefMut loanOf tps θ Ω) (.var x) =
      (Ω.lookupVar? x).map (substGValWith expandRefMut loanOf θ) :=
  substGStateWith_lookupIdent? expandRefMut loanOf tps θ Ω (.var x)

theorem substGStateWith_inDom (expandRefMut : Bool) (loanOf : LLBCSharp.SymId → LLBC.Loan)
    (tps : List TyParamDecl) (θ : TySubst) {Ω : GState} {x : LLBC.Var} (h : Ω.inDom x) :
    (substGStateWith expandRefMut loanOf tps θ Ω).inDom x := by
  simp only [GState.inDom, GState.lookupVar?, Option.isSome_iff_exists] at h
  obtain ⟨v, hv⟩ := h
  simp only [LLBCSharp.State.inDom, Option.isSome_iff_exists]
  exact ⟨substGValWith expandRefMut loanOf θ v, by simp [substGStateWith_lookupIdent?, hv]⟩

theorem substGStateWith_setIdent (expandRefMut : Bool) (loanOf : LLBCSharp.SymId → LLBC.Loan)
    (tps : List TyParamDecl) (θ : TySubst) (Ω : GState) (id : LLBCSharp.Ident) (w : GVal) :
    substGStateWith expandRefMut loanOf tps θ (Ω.setIdent id w) =
      (substGStateWith expandRefMut loanOf tps θ Ω).set id
        (substGValWith expandRefMut loanOf θ w) := by
  apply LLBCSharp.State.ext
  · intro q
    rw [substGStateWith_lookupIdent?]
    dsimp only [GState.setIdent, GState.lookupIdent?]
    rw [assocSet_lookup]
    by_cases hq : q = id
    · subst hq
      simp
    · have hqb : (q == id) = false := beq_false_of_ne hq
      simp only [hqb, Bool.false_eq_true, ↓reduceIte]
      rw [LLBCSharp.State.set_ne _ _ hq, substGStateWith_lookupIdent?]
      rfl
  · rfl

theorem substGState_setIdent (tps : List TyParamDecl) (θ : TySubst) (Ω : GState)
    (id : LLBCSharp.Ident) (w : GVal) :
    substGState tps θ (Ω.setIdent id w) = (substGState tps θ Ω).set id (substGVal θ w) :=
  substGStateWith_setIdent false (fun _ => 0) tps θ Ω id w

theorem substGStateWith_updateVar (expandRefMut : Bool) (loanOf : LLBCSharp.SymId → LLBC.Loan)
    (tps : List TyParamDecl) (θ : TySubst) (Ω : GState) (x : LLBC.Var) (w : GVal) :
    substGStateWith expandRefMut loanOf tps θ (Ω.updateVar x w) =
      (substGStateWith expandRefMut loanOf tps θ Ω).set (.var x)
        (substGValWith expandRefMut loanOf θ w) :=
  substGStateWith_setIdent expandRefMut loanOf tps θ Ω (.var x) w

theorem substGStateWith_eraseIdent (expandRefMut : Bool) (loanOf : LLBCSharp.SymId → LLBC.Loan)
    (tps : List TyParamDecl) (θ : TySubst) (Ω : GState) (id : LLBCSharp.Ident) :
    substGStateWith expandRefMut loanOf tps θ (Ω.eraseIdent id) =
      (substGStateWith expandRefMut loanOf tps θ Ω).erase id := by
  apply LLBCSharp.State.ext
  · intro q
    rw [substGStateWith_lookupIdent?]
    dsimp only [GState.eraseIdent, GState.lookupIdent?]
    rw [assocErase_lookup]
    change _ = Iris.Std.PartialMap.get? (M := LLBCSharp.StateF)
      (Iris.Std.PartialMap.delete (M := LLBCSharp.StateF) (substGStateWith expandRefMut loanOf tps θ Ω).env id) q
    rw [Iris.Std.LawfulPartialMap.get?_delete (M := LLBCSharp.StateF)]
    by_cases hq : q = id
    · subst hq
      simp
    · have hqb : (q == id) = false := beq_false_of_ne hq
      simp only [hqb, Bool.false_eq_true, ↓reduceIte, Ne.symm hq]
      exact (substGStateWith_lookupIdent? expandRefMut loanOf tps θ Ω q).symm
  · rfl

/-- Every erased implicit abstraction has empty `vals` and `projs`. -/
def ErasedAbsEmptyVals (tps : List TyParamDecl) (θ : TySubst) (Ω : GState) : Prop :=
  ∀ A ∈ Ω.abs, A.isErased tps θ = true →
    A.vals = [] ∧ ∀ p ∈ A.projs, substGAbsProj? tps θ p = none

private theorem find?_filterMap_some {α β : Type} {p : α → Bool} {q : β → Bool}
    {f : α → Option β} {xs : List α} {a : α} {b : β}
    (hf : ∀ x y, f x = some y → q y = p x)
    (hfind : xs.find? p = some a) (hfa : f a = some b) :
    (xs.filterMap f).find? q = some b := by
  induction xs with
  | nil => cases hfind
  | cons hd tl ih =>
    simp only [List.find?_cons] at hfind
    cases hphd : p hd
    · simp only [hphd] at hfind
      cases hvhd : f hd with
      | none =>
        simp only [List.filterMap_cons, hvhd]
        exact ih hfind
      | some y =>
        have hqy : q y = false := by rw [hf hd y hvhd, hphd]
        simp only [List.filterMap_cons, hvhd, List.find?_cons, hqy]
        exact ih hfind
    · simp only [hphd, Option.some.injEq] at hfind
      subst hfind
      have hqb : q b = true := by rw [hf hd b hfa, hphd]
      simp [hfa, hqb]

private theorem find?_filterMap_none_of_unique {α β : Type} {p : α → Bool} {q : β → Bool}
    {f : α → Option β} {xs : List α} {a : α}
    (hf : ∀ x y, f x = some y → q y = p x)
    (huniq : (xs.filter p).length ≤ 1)
    (hfind : xs.find? p = some a) (hfa : f a = none) :
    (xs.filterMap f).find? q = none := by
  induction xs with
  | nil => cases hfind
  | cons hd tl ih =>
    simp only [List.find?_cons] at hfind
    cases hphd : p hd
    · simp only [hphd] at hfind
      have huniq' : (tl.filter p).length ≤ 1 := by
        simpa [List.filter_cons, hphd] using huniq
      cases hvhd : f hd with
      | none =>
        simp only [List.filterMap_cons, hvhd]
        exact ih huniq' hfind
      | some y =>
        have hqy : q y = false := by rw [hf hd y hvhd, hphd]
        simp only [List.filterMap_cons, hvhd, List.find?_cons, hqy]
        exact ih huniq' hfind
    · simp only [hphd, Option.some.injEq] at hfind
      subst hfind
      simp only [List.filter_cons, hphd, ↓reduceIte, List.length_cons] at huniq
      have htl0 : (tl.filter p).length = 0 := by omega
      have htl_none : ∀ x ∈ tl, p x = false := by
        intro x hx
        cases hpx : p x with
        | false => rfl
        | true =>
          have hmem : x ∈ tl.filter p := List.mem_filter.mpr ⟨hx, hpx⟩
          have hpos : 0 < (tl.filter p).length := List.length_pos_of_mem hmem
          omega
      simp only [List.filterMap_cons, hfa]
      apply List.find?_eq_none.mpr
      intro y hy
      rw [List.mem_filterMap] at hy
      obtain ⟨x, hx, hfx⟩ := hy
      rw [hf x y hfx, htl_none x hx]
      decide

private theorem substGRegionAbsWith?_absId (expandRefMut : Bool) (loanOf : LLBCSharp.SymId → LLBC.Loan)
    (tps : List TyParamDecl) (θ : TySubst) (keptIds : List LLBCSharp.AbsId)
    (A : GRegionAbs) (Ac : LLBCSharp.RegionAbs)
    (h : substGRegionAbsWith? expandRefMut loanOf tps θ keptIds A = some Ac) :
    Ac.absId = A.absId := by
  dsimp only [substGRegionAbsWith?] at h
  split at h
  · cases h
  · cases h
    rfl

theorem substGStateWith_findAbs?_of_not_erased (expandRefMut : Bool)
    (loanOf : LLBCSharp.SymId → LLBC.Loan) (tps : List TyParamDecl) (θ : TySubst)
    {Ω : GState} {aid : LLBCSharp.AbsId} {A : GRegionAbs}
    (hA : Ω.lookupAbs? aid = some A) (hner : A.isErased tps θ = false) :
    let keptIds := (Ω.abs.filter (fun B => !B.isErased tps θ)).map GRegionAbs.absId
    (substGStateWith expandRefMut loanOf tps θ Ω).findAbs? aid =
      substGRegionAbsWith? expandRefMut loanOf tps θ keptIds A := by
  intro keptIds
  have hsub : ∃ Ac, substGRegionAbsWith? expandRefMut loanOf tps θ keptIds A = some Ac := by
    simp only [substGRegionAbsWith?, hner, Bool.false_eq_true, ↓reduceIte]
    exact ⟨_, rfl⟩
  obtain ⟨Ac, hAc⟩ := hsub
  rw [hAc]
  dsimp only [GState.lookupAbs?] at hA
  dsimp only [LLBCSharp.State.findAbs?, substGStateWith]
  apply find?_filterMap_some (p := fun B => B.absId == aid) (q := fun Bc => Bc.absId == aid)
    (f := substGRegionAbsWith? expandRefMut loanOf tps θ keptIds) _ hA hAc
  intro x y hxy
  rw [substGRegionAbsWith?_absId expandRefMut loanOf tps θ keptIds x y hxy]

theorem substGStateWith_findAbs?_of_erased (expandRefMut : Bool)
    (loanOf : LLBCSharp.SymId → LLBC.Loan) (tps : List TyParamDecl) (θ : TySubst)
    {Ω : GState} {aid : LLBCSharp.AbsId} {A : GRegionAbs}
    (huniq : Ω.UniqueAbsAt aid) (hA : Ω.lookupAbs? aid = some A)
    (her : A.isErased tps θ = true) :
    (substGStateWith expandRefMut loanOf tps θ Ω).findAbs? aid = none := by
  dsimp only [GState.lookupAbs?] at hA
  dsimp only [GState.UniqueAbsAt] at huniq
  dsimp only [LLBCSharp.State.findAbs?, substGStateWith]
  let keptIds := (Ω.abs.filter (fun B => !B.isErased tps θ)).map GRegionAbs.absId
  have hnone : substGRegionAbsWith? expandRefMut loanOf tps θ keptIds A = none := by
    simp [substGRegionAbsWith?, her]
  apply find?_filterMap_none_of_unique (p := fun B => B.absId == aid)
    (q := fun Bc => Bc.absId == aid) (f := substGRegionAbsWith? expandRefMut loanOf tps θ keptIds)
    _ huniq hA hnone
  intro x y hxy
  rw [substGRegionAbsWith?_absId expandRefMut loanOf tps θ keptIds x y hxy]

private theorem keptIds_updateAbsVals (tps : List TyParamDecl) (θ : TySubst)
    (aid : LLBCSharp.AbsId) (vals' : List GVal) (xs : List GRegionAbs) :
    ((xs.map fun B => if (B.absId == aid) = true then { B with vals := vals' } else B).filter
        (fun B => !B.isErased tps θ)).map GRegionAbs.absId =
      (xs.filter (fun B => !B.isErased tps θ)).map GRegionAbs.absId := by
  induction xs with
  | nil => rfl
  | cons B Bs ih =>
    simp only [List.map_cons]
    by_cases h : B.absId == aid
    · have her : ({ B with vals := vals' } : GRegionAbs).isErased tps θ = B.isErased tps θ := rfl
      simp only [h, ↓reduceIte, List.filter_cons, her]
      cases !B.isErased tps θ <;> simp only [Bool.false_eq_true, ↓reduceIte, List.map_cons, ih]
    · simp only [h, Bool.false_eq_true, ↓reduceIte, List.filter_cons]
      cases !B.isErased tps θ <;> simp only [Bool.false_eq_true, ↓reduceIte, List.map_cons, ih]

private theorem substGRegionAbsWith?_with_vals (tps : List TyParamDecl) (θ : TySubst)
    (keptIds : List LLBCSharp.AbsId) (B : GRegionAbs) (vals' : List GVal)
    (hner : B.isErased tps θ = false) :
    ∃ Bc, substGRegionAbsWith? false (fun _ => 0) tps θ keptIds B = some Bc ∧
      substGRegionAbsWith? false (fun _ => 0) tps θ keptIds { B with vals := vals' } =
        some { Bc with vals := vals'.map (substGVal θ) } := by
  have her : ({ B with vals := vals' } : GRegionAbs).isErased tps θ = false := by
    dsimp only [GRegionAbs.isErased] at hner ⊢; exact hner
  simp [substGRegionAbsWith?, hner, her, substGVal]

theorem substGState_updateAbsVals (tps : List TyParamDecl) (θ : TySubst)
    (Ω : GState) (aid : LLBCSharp.AbsId) (vals' : List GVal) :
    substGState tps θ (Ω.updateAbsVals aid vals') =
      (substGState tps θ Ω).updateAbsVals aid (vals'.map (substGVal θ)) := by
  apply LLBCSharp.State.ext
  · intro id; rfl
  · dsimp only [substGState, substGStateWith, GState.updateAbsVals, LLBCSharp.State.updateAbsVals]
    rw [keptIds_updateAbsVals]
    generalize ((Ω.abs.filter (fun A => !A.isErased tps θ)).map GRegionAbs.absId) = keptIds
    induction Ω.abs with
    | nil => rfl
    | cons B Bs ih =>
      simp only [List.map_cons, List.filterMap_cons]
      by_cases h : B.absId == aid
      · simp only [h, ↓reduceIte]
        have her : ({ B with vals := vals' } : GRegionAbs).isErased tps θ = B.isErased tps θ := rfl
        by_cases hbe : B.isErased tps θ = true
        · have hne : substGRegionAbsWith? false (fun _ => 0) tps θ keptIds { B with vals := vals' } = none := by
            simp [substGRegionAbsWith?, her, hbe]
          have hne' : substGRegionAbsWith? false (fun _ => 0) tps θ keptIds B = none := by
            simp [substGRegionAbsWith?, hbe]
          simp only [hne, hne']
          exact ih
        · have hbe' : B.isErased tps θ = false := Bool.eq_false_iff.mpr hbe
          obtain ⟨Bc, hBc1, hBc2⟩ := substGRegionAbsWith?_with_vals tps θ keptIds B vals' hbe'
          have hid := substGRegionAbsWith?_absId false (fun _ => 0) tps θ keptIds B Bc hBc1
          rw [hBc1, hBc2]
          simp only [List.map_cons, hid, h, ↓reduceIte, ih]
      · simp only [h, Bool.false_eq_true, ↓reduceIte]
        cases hsub : substGRegionAbsWith? false (fun _ => 0) tps θ keptIds B with
        | none => exact ih
        | some Bc =>
          have hid := substGRegionAbsWith?_absId false (fun _ => 0) tps θ keptIds B Bc hsub
          simp only [List.map_cons, hid, h, Bool.false_eq_true, ↓reduceIte]
          exact congrArg (_ :: ·) ih

private theorem list_drop_append_left {α : Type} :
    ∀ (l₁ l₂ : List α), (l₁ ++ l₂).drop l₁.length = l₂
  | [], _ => rfl
  | _ :: l₁, l₂ => by simp [List.drop_succ_cons, list_drop_append_left]

private theorem substGRegionAbsWith?_with_vals_gen (expandRefMut : Bool)
    (loanOf : LLBCSharp.SymId → LLBC.Loan) (tps : List TyParamDecl) (θ : TySubst)
    (keptIds : List LLBCSharp.AbsId) (B : GRegionAbs) (vals' : List GVal)
    (hner : B.isErased tps θ = false) :
    ∃ Bc, substGRegionAbsWith? expandRefMut loanOf tps θ keptIds B = some Bc ∧
      substGRegionAbsWith? expandRefMut loanOf tps θ keptIds { B with vals := vals' } =
        some { Bc with vals := vals'.map (substGValWith expandRefMut loanOf θ) ++ (Bc.vals.drop B.vals.length) } := by
  have her : ({ B with vals := vals' } : GRegionAbs).isErased tps θ = false := by
    dsimp only [GRegionAbs.isErased] at hner ⊢; exact hner
  simp only [substGRegionAbsWith?, hner, her, Bool.false_eq_true, ↓reduceIte]
  refine ⟨_, rfl, ?_⟩
  have hlen : (B.vals.map (substGValWith expandRefMut loanOf θ)).length = B.vals.length :=
    List.length_map _
  dsimp only
  rw [← hlen, list_drop_append_left]

theorem substGStateWith_updateAbsVals (expandRefMut : Bool) (loanOf : LLBCSharp.SymId → LLBC.Loan)
    (tps : List TyParamDecl) (θ : TySubst) {Ω : GState} {aid : LLBCSharp.AbsId} {A : GRegionAbs}
    (hA : Ω.lookupAbs? aid = some A) (huniq : Ω.UniqueAbsAt aid)
    (hner : A.isErased tps θ = false) (vals' : List GVal) :
    let keptIds := (Ω.abs.filter (fun B => !B.isErased tps θ)).map GRegionAbs.absId
    ∃ Ac, substGRegionAbsWith? expandRefMut loanOf tps θ keptIds A = some Ac ∧
      substGStateWith expandRefMut loanOf tps θ (Ω.updateAbsVals aid vals') =
        (substGStateWith expandRefMut loanOf tps θ Ω).updateAbsVals aid
          (vals'.map (substGValWith expandRefMut loanOf θ) ++
            (Ac.vals.drop A.vals.length)) := by
  intro keptIds
  have hsub : ∃ Ac, substGRegionAbsWith? expandRefMut loanOf tps θ keptIds A = some Ac := by
    simp only [substGRegionAbsWith?, hner, Bool.false_eq_true, ↓reduceIte]
    exact ⟨_, rfl⟩
  obtain ⟨Ac, hAc⟩ := hsub
  refine ⟨Ac, hAc, ?_⟩
  apply LLBCSharp.State.ext
  · intro id; rfl
  · dsimp only [substGStateWith, GState.updateAbsVals, LLBCSharp.State.updateAbsVals]
    rw [keptIds_updateAbsVals]
    have hdrop : Ac.vals.drop A.vals.length =
        (if expandRefMut then
          A.projs.filterMap fun
            | .projBorrows σ τ R =>
              let R' := R.flatMap (mapRegion tps θ)
              match substGTySym θ τ with
              | .refMut _ τ_in =>
                if !R'.isEmpty && !τ_in.hasBorrows then some (.borrowMut (loanOf σ) (.ignored τ_in)) else none
              | _ => none
            | .projLoans σ τ R =>
              let R' := R.flatMap (mapRegion tps θ)
              match substGTySym θ τ with
              | .refMut _ τ_in =>
                if !R'.isEmpty && !τ_in.hasBorrows then some (.loanMut (loanOf σ) τ_in) else none
              | _ => none
            | _ => none
        else []) := by
      simp only [substGRegionAbsWith?, hner, Bool.false_eq_true, ↓reduceIte] at hAc
      cases hAc
      have hlen : (A.vals.map (substGValWith expandRefMut loanOf θ)).length = A.vals.length :=
        List.length_map _
      dsimp only
      rw [← hlen, list_drop_append_left]
      rfl
    rw [hdrop]
    clear hAc hdrop Ac
    generalize ((Ω.abs.filter (fun B => !B.isErased tps θ)).map GRegionAbs.absId) = keptIds'
    rcases Ω with ⟨env, abs⟩
    dsimp only [GState.lookupAbs?, GState.UniqueAbsAt] at hA huniq ⊢
    change (List.map _ abs).filterMap (substGRegionAbsWith? expandRefMut loanOf tps θ keptIds') =
      (abs.filterMap (substGRegionAbsWith? expandRefMut loanOf tps θ keptIds')).map _
    revert hA huniq
    induction abs with
    | nil => intro hA; cases hA
    | cons B Bs ih =>
      intro hA huniq
      simp only [List.find?_cons] at hA
      simp only [List.map_cons, List.filterMap_cons]
      by_cases h : B.absId == aid
      · simp only [h, Option.some.injEq] at hA
        subst hA
        have hEq_aid : B.absId = aid := beq_iff_eq.mp h
        have huniq' : ∀ C ∈ Bs, C.absId ≠ B.absId := by
          intro C hC hEq
          have hlen : ((B :: Bs).filter (fun X => X.absId == B.absId)).length ≤ 1 := by
            simpa [hEq_aid] using huniq
          have hc : (B.absId == B.absId) = true := beq_self_eq_true _
          have hC' : (C.absId == B.absId) = true := beq_iff_eq.mpr hEq
          simp only [List.filter_cons, hc, ↓reduceIte, List.length_cons] at hlen
          have hpos : 0 < (Bs.filter (fun X => X.absId == B.absId)).length :=
            List.length_pos_of_mem (List.mem_filter.mpr ⟨hC, hC'⟩)
          omega
        obtain ⟨Bc, hBc1, hBc2⟩ :=
          substGRegionAbsWith?_with_vals_gen expandRefMut loanOf tps θ keptIds' B vals' hner
        have hdrop_B : Bc.vals.drop B.vals.length =
            (if expandRefMut then
              B.projs.filterMap fun
                | .projBorrows σ τ R =>
                  let R' := R.flatMap (mapRegion tps θ)
                  match substGTySym θ τ with
                  | .refMut _ τ_in =>
                    if !R'.isEmpty && !τ_in.hasBorrows then some (.borrowMut (loanOf σ) (.ignored τ_in)) else none
                  | _ => none
                | .projLoans σ τ R =>
                  let R' := R.flatMap (mapRegion tps θ)
                  match substGTySym θ τ with
                  | .refMut _ τ_in =>
                    if !R'.isEmpty && !τ_in.hasBorrows then some (.loanMut (loanOf σ) τ_in) else none
                  | _ => none
                | _ => none
            else []) := by
          simp only [substGRegionAbsWith?, hner, Bool.false_eq_true, ↓reduceIte] at hBc1
          cases hBc1
          have hlen : (B.vals.map (substGValWith expandRefMut loanOf θ)).length = B.vals.length :=
            List.length_map _
          dsimp only
          rw [← hlen, list_drop_append_left]
          rfl
        have htail1 :
            (Bs.map fun C => if (C.absId == B.absId) = true then { C with vals := vals' } else C) = Bs :=
          list_map_eq_self Bs fun C hC => by
            have hne : (C.absId == B.absId) = false := beq_false_of_ne (huniq' C hC)
            simp [hne]
        have htail2 :
            (Bs.filterMap (substGRegionAbsWith? expandRefMut loanOf tps θ keptIds')).map
              (fun Bc' => if (Bc'.absId == B.absId) = true then
                { Bc' with vals := vals'.map (substGValWith expandRefMut loanOf θ) ++ (Bc.vals.drop B.vals.length) } else Bc') =
              Bs.filterMap (substGRegionAbsWith? expandRefMut loanOf tps θ keptIds') :=
          list_map_eq_self _ fun Bc' hBc' => by
            rw [List.mem_filterMap] at hBc'
            obtain ⟨C, hC, hsubC⟩ := hBc'
            rw [substGRegionAbsWith?_absId expandRefMut loanOf tps θ keptIds' C Bc' hsubC]
            have hne : (C.absId == B.absId) = false := beq_false_of_ne (huniq' C hC)
            simp [hne]
        have hid := substGRegionAbsWith?_absId expandRefMut loanOf tps θ keptIds' B Bc hBc1
        rw [ite_eq_left h, hBc2, hBc1]
        dsimp only
        rw [← hEq_aid, htail1, List.map_cons, hid, ite_eq_left (beq_self_eq_true _), ← hdrop_B, htail2]
      · have hbf : (B.absId == aid) = false := Bool.eq_false_iff.mpr h
        simp only [hbf, Bool.false_eq_true, ↓reduceIte] at hA ⊢
        have huniqBs : (Bs.filter (fun C => C.absId == aid)).length ≤ 1 := by
          simpa [List.filter_cons, hbf] using huniq
        have ih' := ih hA huniqBs
        cases hsubB : substGRegionAbsWith? expandRefMut loanOf tps θ keptIds' B with
        | none => exact ih'
        | some Bc =>
          have hid : Bc.absId = B.absId :=
            substGRegionAbsWith?_absId expandRefMut loanOf tps θ keptIds' B Bc hsubB
          simp only [List.map_cons, hid, hbf, Bool.false_eq_true, ↓reduceIte]
          exact congrArg (_ :: ·) ih'

theorem substGStateWith_removeAbs_of_erased (expandRefMut : Bool)
    (loanOf : LLBCSharp.SymId → LLBC.Loan) (tps : List TyParamDecl) (θ : TySubst)
    {Ω : GState} {aid : LLBCSharp.AbsId} {A : GRegionAbs}
    (hA : Ω.lookupAbs? aid = some A) (huniq : Ω.UniqueAbsAt aid)
    (her : A.isErased tps θ = true) :
    substGStateWith expandRefMut loanOf tps θ (Ω.removeAbs aid) =
      substGStateWith expandRefMut loanOf tps θ Ω := by
  have hall : ∀ B ∈ Ω.abs, B.absId = aid → B.isErased tps θ = true := by
    intro B hB hEq
    have hmemA : A ∈ Ω.abs := List.mem_of_find?_eq_some hA
    have hAid : A.absId = aid := beq_iff_eq.mp (List.find?_some (p := fun C : GRegionAbs => C.absId == aid) hA)
    by_cases hBA : B = A
    · subst hBA; exact her
    · have hlen : (Ω.abs.filter (fun C => C.absId == aid)).length ≤ 1 := huniq
      have h1 : A ∈ Ω.abs.filter (fun C => C.absId == aid) :=
        List.mem_filter.mpr ⟨hmemA, beq_iff_eq.mpr hAid⟩
      have h2 : B ∈ Ω.abs.filter (fun C => C.absId == aid) :=
        List.mem_filter.mpr ⟨hB, beq_iff_eq.mpr hEq⟩
      rcases l_eq : Ω.abs.filter (fun C => C.absId == aid) with _ | ⟨x, xs⟩
      · rw [l_eq] at h1; cases h1
      · rw [l_eq, List.length_cons] at hlen
        have hxs : xs = [] := List.eq_nil_of_length_eq_zero (by omega)
        subst hxs
        rw [l_eq] at h1 h2
        simp only [List.mem_singleton] at h1 h2
        exact absurd (h2.trans h1.symm) hBA
  apply LLBCSharp.State.ext
  · intro id; rfl
  · dsimp only [substGStateWith, GState.removeAbs]
    have hkept :
        ((Ω.abs.filter (fun B => B.absId != aid)).filter (fun B => !B.isErased tps θ)).map GRegionAbs.absId =
          (Ω.abs.filter (fun B => !B.isErased tps θ)).map GRegionAbs.absId := by
      congr 1
      rw [List.filter_filter]
      apply List.filter_congr
      intro B hB
      by_cases hEq : B.absId = aid
      · have hner : (!B.isErased tps θ) = false := by simp [hall B hB hEq]
        simp [hEq, hner]
      · have hne : (B.absId != aid) = true := bne_iff_ne.mpr hEq
        simp [hne]
    rw [hkept]
    clear hA huniq her hkept
    generalize ((Ω.abs.filter (fun B => !B.isErased tps θ)).map GRegionAbs.absId) = keptIds
    rcases Ω with ⟨env, abs⟩
    dsimp only at hall ⊢
    induction abs with
    | nil => rfl
    | cons B Bs ih =>
      have hallBs : ∀ C ∈ Bs, C.absId = aid → C.isErased tps θ = true :=
        fun C hC => hall C (List.mem_cons_of_mem B hC)
      simp only [List.filter_cons, List.filterMap_cons]
      by_cases hEq : B.absId = aid
      · have hne : (B.absId != aid) = false := by simp [hEq]
        have hEr : B.isErased tps θ = true := hall B List.mem_cons_self hEq
        simp only [hne, Bool.false_eq_true, ↓reduceIte]
        rw [show substGRegionAbsWith? expandRefMut loanOf tps θ keptIds B = none by
          simp [substGRegionAbsWith?, hEr]]
        exact ih hallBs
      · have hne : (B.absId != aid) = true := bne_iff_ne.mpr hEq
        simp only [hne, ↓reduceIte, List.filterMap_cons]
        cases substGRegionAbsWith? expandRefMut loanOf tps θ keptIds B with
        | none => exact ih hallBs
        | some Bc => exact congrArg (_ :: ·) (ih hallBs)

theorem substGStateWith_removeAbs_of_not_erased (expandRefMut : Bool)
    (loanOf : LLBCSharp.SymId → LLBC.Loan) (tps : List TyParamDecl) (θ : TySubst)
    {Ω : GState} {aid : LLBCSharp.AbsId} {A : GRegionAbs}
    (_hA : Ω.lookupAbs? aid = some A) (_hner : A.isErased tps θ = false)
    (hnoWaiter : ∀ C ∈ Ω.abs, C.absId ≠ aid → aid ∉ C.waitsOn)
    (hnoEdgeOut : ∀ C ∈ Ω.abs, C.absId ≠ aid → aid ∉ C.edgeOutIds) :
    substGStateWith expandRefMut loanOf tps θ (Ω.removeAbs aid) =
      (substGStateWith expandRefMut loanOf tps θ Ω).removeAbs aid := by
  apply LLBCSharp.State.ext
  · intro id; rfl
  · dsimp only [substGStateWith, GState.removeAbs, LLBCSharp.State.removeAbs]
    have hkept_mem : ∀ xs : List GRegionAbs, ∀ x, x ≠ aid →
        ((((xs.filter (fun C => C.absId != aid)).filter (fun C => !C.isErased tps θ)).map GRegionAbs.absId).contains x =
          ((xs.filter (fun C => !C.isErased tps θ)).map GRegionAbs.absId).contains x) := by
      intro xs x hxne
      apply Bool.eq_iff_iff.mpr
      simp only [List.contains_iff_mem, List.mem_map, List.mem_filter, Bool.not_eq_true', bne_iff_ne]
      constructor
      · rintro ⟨D, ⟨⟨hD, _⟩, hDer⟩, hDx⟩
        exact ⟨D, ⟨hD, hDer⟩, hDx⟩
      · rintro ⟨D, ⟨hD, hDer⟩, hDx⟩
        exact ⟨D, ⟨⟨hD, fun hEq => hxne (hDx ▸ hEq)⟩, hDer⟩, hDx⟩
    have hkept_mem_Ω := hkept_mem Ω.abs
    clear _hA _hner hkept_mem
    generalize ((Ω.abs.filter (fun C => C.absId != aid)).filter (fun C => !C.isErased tps θ)).map GRegionAbs.absId = keptRm at hkept_mem_Ω ⊢
    generalize (Ω.abs.filter (fun C => !C.isErased tps θ)).map GRegionAbs.absId = keptAll at hkept_mem_Ω ⊢
    rcases Ω with ⟨env, abs⟩
    dsimp only at hnoWaiter hnoEdgeOut
    change (abs.filter _).filterMap (substGRegionAbsWith? expandRefMut loanOf tps θ keptRm) =
      (abs.filterMap (substGRegionAbsWith? expandRefMut loanOf tps θ keptAll)).filter _
    induction abs with
    | nil => rfl
    | cons B Bs ih =>
      have ih' := ih
        (fun C hC => hnoWaiter C (List.mem_cons_of_mem B hC))
        (fun C hC => hnoEdgeOut C (List.mem_cons_of_mem B hC))
      simp only [List.filter_cons, List.filterMap_cons]
      by_cases hEq : B.absId = aid
      · have hne : (B.absId != aid) = false := by simp [hEq]
        simp only [hne, Bool.false_eq_true, ↓reduceIte]
        cases hsub : substGRegionAbsWith? expandRefMut loanOf tps θ keptAll B with
        | none => exact ih'
        | some Bc =>
          have hid : Bc.absId = B.absId :=
            substGRegionAbsWith?_absId expandRefMut loanOf tps θ keptAll B Bc hsub
          simp only [List.filter_cons, hid, hEq, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
          exact ih'
      · have hne : (B.absId != aid) = true := bne_iff_ne.mpr hEq
        simp only [hne, ↓reduceIte, List.filterMap_cons]
        have hwB : aid ∉ B.waitsOn := hnoWaiter B List.mem_cons_self hEq
        have heB : aid ∉ B.edgeOutIds := hnoEdgeOut B List.mem_cons_self hEq
        have hsameSub : substGRegionAbsWith? expandRefMut loanOf tps θ keptRm B =
            substGRegionAbsWith? expandRefMut loanOf tps θ keptAll B := by
          dsimp only [substGRegionAbsWith?]
          split
          · rfl
          · congr 1
            simp only [LLBCSharp.RegionAbs.mk.injEq, true_and, and_true]
            refine ⟨?_, ?_⟩
            · apply List.filter_congr
              intro w hw
              exact hkept_mem_Ω w (fun h => hwB (h ▸ hw))
            · congr 1
              apply List.filter_congr
              intro w hw
              exact hkept_mem_Ω w (fun h => heB (h ▸ hw))
        rw [hsameSub]
        cases hsub : substGRegionAbsWith? expandRefMut loanOf tps θ keptAll B with
        | none => exact ih'
        | some Bc =>
          have hid : Bc.absId = B.absId :=
            substGRegionAbsWith?_absId expandRefMut loanOf tps θ keptAll B Bc hsub
          simp only [List.filter_cons, hid, hne, ↓reduceIte]
          exact congrArg (_ :: ·) ih'

theorem substGStateWith_removeWaitsOnAll_eq_self (expandRefMut : Bool)
    (loanOf : LLBCSharp.SymId → LLBC.Loan) (tps : List TyParamDecl) (θ : TySubst)
    {Ω : GState} {aid : LLBCSharp.AbsId}
    (hnoWaiter : ∀ C ∈ Ω.abs, aid ∉ C.waitsOn) :
    (substGStateWith expandRefMut loanOf tps θ Ω).removeWaitsOnAll aid =
      substGStateWith expandRefMut loanOf tps θ Ω := by
  apply LLBCSharp.State.ext
  · intro id; rfl
  · dsimp only [LLBCSharp.State.removeWaitsOnAll, substGStateWith]
    apply list_map_eq_self
    intro Bc hBc
    rw [List.mem_filterMap] at hBc
    obtain ⟨C, hC, hsub⟩ := hBc
    have hnotMem : aid ∉ Bc.waitsOn := by
      dsimp only [substGRegionAbsWith?] at hsub
      split at hsub
      · cases hsub
      · cases hsub
        intro hmem
        rw [List.mem_filter] at hmem
        exact hnoWaiter C hC hmem.1
    dsimp only [LLBCSharp.RegionAbs.removeWaitsOn]
    congr 1
    apply List.filter_eq_self.mpr
    intro w hw
    exact bne_iff_ne.mpr (fun hEq => hnotMem (hEq ▸ hw))

theorem substGStateWith_resolvePendingLoanProjs_of_noPending (expandRefMut : Bool)
    (loanOf : LLBCSharp.SymId → LLBC.Loan) (tps : List TyParamDecl) (θ : TySubst)
    {Ω : GState} {ℓ : LLBC.Loan} {σ_new : LLBCSharp.SymId}
    (hno : ∀ B ∈ Ω.abs, ∀ τ R, GAbsProj.pendingProjLoans ℓ τ R ∉ B.projs) :
    substGStateWith expandRefMut loanOf tps θ (Ω.resolvePendingLoanProjs ℓ σ_new) =
      substGStateWith expandRefMut loanOf tps θ Ω := by
  have hmap : Ω.abs.map (fun B => { B with projs := B.projs.map (GAbsProj.resolvePendingLoan ℓ σ_new) }) = Ω.abs := by
    apply list_map_eq_self
    intro B hB
    have hp : B.projs.map (GAbsProj.resolvePendingLoan ℓ σ_new) = B.projs := by
      apply list_map_eq_self
      intro p hp
      cases p with
      | pendingProjLoans ℓ' τ R =>
        have hne : (ℓ' == ℓ) = false := beq_false_of_ne (fun hEq => hno B hB τ R (hEq ▸ hp))
        simp [GAbsProj.resolvePendingLoan, hne]
      | _ => rfl
    simp [hp]
  apply LLBCSharp.State.ext
  · intro id; rfl
  · dsimp only [substGStateWith, GState.resolvePendingLoanProjs]
    rw [hmap]

private theorem substGAbsProj?_resolvePendingLoan (tps : List TyParamDecl) (θ : TySubst)
    (ℓ : LLBC.Loan) (σ_new : LLBCSharp.SymId) (p : GAbsProj)
    (hpend : ∀ τ R, p = .pendingProjLoans ℓ τ R → ¬ (R.flatMap (mapRegion tps θ)).isEmpty) :
    substGAbsProj? tps θ (p.resolvePendingLoan ℓ σ_new) =
      (substGAbsProj? tps θ p).map (LLBCSharp.AbsProj.resolvePendingLoan ℓ σ_new) := by
  cases p with
  | projLoans σ τ R | projBorrows σ τ R | pendingProjBorrows _ τ R =>
    dsimp only [GAbsProj.resolvePendingLoan, substGAbsProj?]
    cases (R.flatMap (mapRegion tps θ)).isEmpty <;> rfl
  | pendingProjLoans ℓ' τ R =>
    dsimp only [GAbsProj.resolvePendingLoan, substGAbsProj?]
    by_cases hℓ : ℓ' = ℓ
    · subst hℓ
      have hne : (R.flatMap (mapRegion tps θ)).isEmpty = false :=
        Bool.eq_false_iff.mpr (hpend τ R rfl)
      simp [hne, LLBCSharp.AbsProj.resolvePendingLoan]
    · have hℓf : (ℓ' == ℓ) = false := beq_false_of_ne hℓ
      simp only [hℓf, Bool.false_eq_true, ↓reduceIte]
      cases (R.flatMap (mapRegion tps θ)).isEmpty <;> simp [LLBCSharp.AbsProj.resolvePendingLoan, hℓf]

theorem substGState_resolvePendingLoanProjs (tps : List TyParamDecl) (θ : TySubst)
    {Ω : GState} {ℓ : LLBC.Loan} {σ_new : LLBCSharp.SymId}
    (hpend : ∀ B ∈ Ω.abs, ∀ τ R, GAbsProj.pendingProjLoans ℓ τ R ∈ B.projs →
      ¬ (R.flatMap (mapRegion tps θ)).isEmpty) :
    substGState tps θ (Ω.resolvePendingLoanProjs ℓ σ_new) =
      (substGState tps θ Ω).resolvePendingLoanProjs ℓ σ_new := by
  apply LLBCSharp.State.ext
  · intro id; rfl
  · dsimp only [substGState, substGStateWith, GState.resolvePendingLoanProjs,
      LLBCSharp.State.resolvePendingLoanProjs]
    have hkept :
        ((Ω.abs.map fun B => { B with projs := B.projs.map (GAbsProj.resolvePendingLoan ℓ σ_new) }).filter
            (fun B => !B.isErased tps θ)).map GRegionAbs.absId =
          (Ω.abs.filter (fun B => !B.isErased tps θ)).map GRegionAbs.absId := by
      clear hpend
      induction Ω.abs with
      | nil => rfl
      | cons B Bs ih =>
        have her : ({ B with projs := B.projs.map (GAbsProj.resolvePendingLoan ℓ σ_new) } : GRegionAbs).isErased tps θ =
            B.isErased tps θ := rfl
        simp only [List.map_cons, List.filter_cons, her]
        cases !B.isErased tps θ <;> simp [List.map_cons, ih]
    rw [hkept]
    clear hkept
    generalize ((Ω.abs.filter (fun B => !B.isErased tps θ)).map GRegionAbs.absId) = keptIds
    rcases Ω with ⟨env, abs⟩
    dsimp only at hpend ⊢
    induction abs with
    | nil => rfl
    | cons B Bs ih =>
      have ih' := ih (fun C hC => hpend C (List.mem_cons_of_mem B hC))
      have her : ({ B with projs := B.projs.map (GAbsProj.resolvePendingLoan ℓ σ_new) } : GRegionAbs).isErased tps θ =
          B.isErased tps θ := rfl
      simp only [List.map_cons, List.filterMap_cons]
      by_cases hbe : B.isErased tps θ = true
      · have h1 : substGRegionAbsWith? false (fun _ => 0) tps θ keptIds
            { B with projs := B.projs.map (GAbsProj.resolvePendingLoan ℓ σ_new) } = none := by
          simp [substGRegionAbsWith?, her, hbe]
        have h2 : substGRegionAbsWith? false (fun _ => 0) tps θ keptIds B = none := by
          simp [substGRegionAbsWith?, hbe]
        simp only [h1, h2]
        exact ih'
      · have hbe' : B.isErased tps θ = false := Bool.eq_false_iff.mpr hbe
        simp only [substGRegionAbsWith?, her, hbe', Bool.false_eq_true, ↓reduceIte,
          List.map_cons, List.append_nil]
        congr 1
        · congr 1
          have hpendB : ∀ τ R, GAbsProj.pendingProjLoans ℓ τ R ∈ B.projs →
              ¬ (R.flatMap (mapRegion tps θ)).isEmpty := hpend B List.mem_cons_self
          clear ih ih' keptIds hbe hbe' her hpend
          revert hpendB
          generalize B.projs = ps0
          intro hpendB
          induction ps0 with
          | nil => rfl
          | cons p ps ihp =>
            have ihp' := ihp (fun τ R hp => hpendB τ R (List.mem_cons_of_mem p hp))
            have h1 := substGAbsProj?_resolvePendingLoan tps θ ℓ σ_new p
              (fun τ R hp => hpendB τ R (by subst hp; exact List.mem_cons_self))
            simp only [List.map_cons, List.filterMap_cons, h1]
            cases substGAbsProj? tps θ p <;> simp [ihp']

theorem substGStateWith_freshSym (expandRefMut : Bool) (loanOf : LLBCSharp.SymId → LLBC.Loan)
    (tps : List TyParamDecl) (θ : TySubst) {Ω : GState} {σ : LLBCSharp.SymId}
    (hfresh : Ω.FreshSym σ) :
    (substGStateWith expandRefMut loanOf tps θ Ω).FreshSym σ := by
  intro hc
  have h1 : Ω.containsSym σ = true := by
    simp only [GState.containsSym, Bool.or_eq_true, List.any_eq_true]
    rcases hc with ⟨id, v, hid, hv⟩ | ⟨Ac, hAc, hsym⟩
    · rw [substGStateWith_lookupIdent?] at hid
      cases hl : Ω.lookupIdent? id with
      | none => rw [hl] at hid; cases hid
      | some vg =>
        rw [hl] at hid
        simp only [Option.map_some, Option.some.injEq] at hid
        subst hid
        rw [substGValWith_containsSym] at hv
        exact Or.inl ⟨(id, vg), mem_of_lookup_eq_some Ω.env hl, hv⟩
    · simp only [substGStateWith, List.mem_filterMap] at hAc
      obtain ⟨A, hA, hsub⟩ := hAc
      dsimp only [substGRegionAbsWith?] at hsub
      split at hsub
      · cases hsub
      · cases hsub
        simp only [LLBCSharp.RegionAbs.containsSym, LLBCSharp.RegionAbs.containsValsSym,
          LLBCSharp.RegionAbs.containsProjsSym, Bool.or_eq_true, List.any_eq_true] at hsym
        refine Or.inr ⟨A, hA, ?_⟩
        simp only [GRegionAbs.containsSym, Bool.or_eq_true, List.any_eq_true]
        rcases hsym with ⟨v, hv_mem, hv_sym⟩ | ⟨p, hp_mem, hp_sym⟩
        · rw [List.mem_append] at hv_mem
          rcases hv_mem with hv_map | hv_extra
          · rw [List.mem_map] at hv_map
            obtain ⟨vg, hvg, rfl⟩ := hv_map
            rw [substGValWith_containsSym] at hv_sym
            exact Or.inl ⟨vg, hvg, hv_sym⟩
          · split at hv_extra
            · rw [List.mem_filterMap] at hv_extra
              obtain ⟨p, _, hp_ex⟩ := hv_extra
              cases p <;> simp at hp_ex
              · split at hp_ex <;> first | cases hp_ex | (split at hp_ex <;> (cases hp_ex <;> simp [LLBCSharp.Val.containsSym] at hv_sym))
              · split at hp_ex <;> first | cases hp_ex | (split at hp_ex <;> (cases hp_ex <;> cases hv_sym))
            · cases hv_extra
        · have hp_fmap : p ∈ A.projs.filterMap (substGAbsProj? tps θ) := by
            split at hp_mem
            · rw [List.mem_filterMap] at hp_mem
              obtain ⟨pg, hpg, hpm⟩ := hp_mem
              refine List.mem_filterMap.mpr ⟨pg, hpg, ?_⟩
              cases pg <;> simp at hpm
              all_goals
                first
                | exact hpm
                | (split at hpm
                   · split at hpm
                     · cases hpm
                     · exact hpm
                   · exact hpm)
            · exact hp_mem
          rw [List.mem_filterMap] at hp_fmap
          obtain ⟨pg, hpg, hpm⟩ := hp_fmap
          refine Or.inr ⟨pg, hpg, ?_⟩
          cases pg <;> dsimp only [substGAbsProj?] at hpm <;> split at hpm
          · cases hpm
          · cases hpm; simpa [LLBCSharp.AbsProj.containsSym, GAbsProj.containsSym] using hp_sym
          · cases hpm
          · cases hpm; simpa [LLBCSharp.AbsProj.containsSym, GAbsProj.containsSym] using hp_sym
          · cases hpm
          · cases hpm; simp [LLBCSharp.AbsProj.containsSym] at hp_sym
          · cases hpm
          · cases hpm; simp [LLBCSharp.AbsProj.containsSym] at hp_sym
  rw [hfresh] at h1
  cases h1

theorem substGStateWith_freshAbsId (expandRefMut : Bool) (loanOf : LLBCSharp.SymId → LLBC.Loan)
    (tps : List TyParamDecl) (θ : TySubst) {Ω : GState} {aid : LLBCSharp.AbsId}
    (hfresh : Ω.FreshAbsId aid) :
    (substGStateWith expandRefMut loanOf tps θ Ω).FreshAbsId aid := by
  intro ⟨Ac, hAc, hEq⟩
  have h1 : Ω.hasAbsId aid = true := by
    simp only [GState.hasAbsId, List.any_eq_true]
    simp only [substGStateWith, List.mem_filterMap] at hAc
    obtain ⟨A, hA, hsub⟩ := hAc
    have hid := substGRegionAbsWith?_absId expandRefMut loanOf tps θ _ A Ac hsub
    exact ⟨A, hA, beq_iff_eq.mpr (hid.symm.trans hEq)⟩
  rw [hfresh] at h1
  cases h1

theorem substGStateWith_freshLoan (expandRefMut : Bool) (loanOf : LLBCSharp.SymId → LLBC.Loan)
    (tps : List TyParamDecl) (θ : TySubst) {Ω : GState} {ℓ : LLBC.Loan}
    (hne : expandRefMut = true → ∀ σ, loanOf σ ≠ ℓ)
    (hfresh : Ω.FreshLoan ℓ) :
    (substGStateWith expandRefMut loanOf tps θ Ω).FreshLoan ℓ := by
  intro hc
  have h1 : Ω.containsLoan ℓ = true := by
    simp only [GState.containsLoan, Bool.or_eq_true, List.any_eq_true]
    rcases hc with ⟨id, v, hid, hv⟩ | ⟨Ac, hAc, hln⟩
    · rw [substGStateWith_lookupIdent?] at hid
      cases hl : Ω.lookupIdent? id with
      | none => rw [hl] at hid; cases hid
      | some vg =>
        rw [hl] at hid
        simp only [Option.map_some, Option.some.injEq] at hid
        subst hid
        rw [substGValWith_containsLoan_of_ne expandRefMut loanOf θ ℓ hne] at hv
        exact Or.inl ⟨(id, vg), mem_of_lookup_eq_some Ω.env hl, hv⟩
    · simp only [substGStateWith, List.mem_filterMap] at hAc
      obtain ⟨A, hA, hsub⟩ := hAc
      dsimp only [substGRegionAbsWith?] at hsub
      split at hsub
      · cases hsub
      · cases hsub
        simp only [LLBCSharp.RegionAbs.containsLoan, LLBCSharp.RegionAbs.containsValsLoan,
          LLBCSharp.RegionAbs.containsProjsLoan, Bool.or_eq_true, List.any_eq_true] at hln
        refine Or.inr ⟨A, hA, ?_⟩
        simp only [GRegionAbs.containsLoan, Bool.or_eq_true, List.any_eq_true]
        rcases hln with ⟨v, hv_mem, hv_ln⟩ | ⟨p, hp_mem, hp_ln⟩
        · rw [List.mem_append] at hv_mem
          rcases hv_mem with hv_map | hv_extra
          · rw [List.mem_map] at hv_map
            obtain ⟨vg, hvg, rfl⟩ := hv_map
            rw [substGValWith_containsLoan_of_ne expandRefMut loanOf θ ℓ hne] at hv_ln
            exact Or.inl ⟨vg, hvg, hv_ln⟩
          · split at hv_extra
            · rename_i he
              have hneσ' : ∀ s, (ℓ == loanOf s) = false := fun s => beq_false_of_ne (Ne.symm (hne he s))
              rw [List.mem_filterMap] at hv_extra
              obtain ⟨p, _, hp_ex⟩ := hv_extra
              cases p <;> simp at hp_ex
              · split at hp_ex <;> first | cases hp_ex | (split at hp_ex <;> (cases hp_ex <;> simp [LLBCSharp.Val.containsLoan, hneσ'] at hv_ln))
              · split at hp_ex <;> first | cases hp_ex | (split at hp_ex <;> (cases hp_ex <;> simp [LLBCSharp.Val.containsLoan, hneσ'] at hv_ln))
            · cases hv_extra
        · have hp_fmap : p ∈ A.projs.filterMap (substGAbsProj? tps θ) := by
            split at hp_mem
            · rw [List.mem_filterMap] at hp_mem
              obtain ⟨pg, hpg, hpm⟩ := hp_mem
              refine List.mem_filterMap.mpr ⟨pg, hpg, ?_⟩
              cases pg <;> simp at hpm
              all_goals
                first
                | exact hpm
                | (split at hpm
                   · split at hpm
                     · cases hpm
                     · exact hpm
                   · exact hpm)
            · exact hp_mem
          rw [List.mem_filterMap] at hp_fmap
          obtain ⟨pg, hpg, hpm⟩ := hp_fmap
          refine Or.inr ⟨pg, hpg, ?_⟩
          cases pg <;> dsimp only [substGAbsProj?] at hpm <;> split at hpm
          · cases hpm
          · cases hpm; simp [LLBCSharp.AbsProj.containsLoan] at hp_ln
          · cases hpm
          · cases hpm; simp [LLBCSharp.AbsProj.containsLoan] at hp_ln
          · cases hpm
          · cases hpm; simpa [LLBCSharp.AbsProj.containsLoan, GAbsProj.containsLoan] using hp_ln
          · cases hpm
          · cases hpm; simpa [LLBCSharp.AbsProj.containsLoan, GAbsProj.containsLoan] using hp_ln
  rw [hfresh] at h1
  cases h1

theorem substGState_freshLoan (tps : List TyParamDecl) (θ : TySubst)
    {Ω : GState} {ℓ : LLBC.Loan} (hfresh : Ω.FreshLoan ℓ) :
    (substGState tps θ Ω).FreshLoan ℓ :=
  substGStateWith_freshLoan false (fun _ => 0) tps θ (fun h => by cases h) hfresh

theorem substGStateWith_not_containsBorrowShrRes (expandRefMut : Bool)
    (loanOf : LLBCSharp.SymId → LLBC.Loan) (tps : List TyParamDecl) (θ : TySubst)
    {Ω : GState} {ℓ : LLBC.Loan} (hno : Ω.containsBorrowShrRes ℓ = false) :
    ¬ (substGStateWith expandRefMut loanOf tps θ Ω).containsBorrowShrRes ℓ := by
  intro hc
  have h1 : Ω.containsBorrowShrRes ℓ = true := by
    simp only [GState.containsBorrowShrRes, Bool.or_eq_true, List.any_eq_true]
    rcases hc with ⟨id, v, hid, hv⟩ | ⟨Ac, hAc, hbor⟩
    · rw [substGStateWith_lookupIdent?] at hid
      cases hl : Ω.lookupIdent? id with
      | none => rw [hl] at hid; cases hid
      | some vg =>
        rw [hl] at hid
        simp only [Option.map_some, Option.some.injEq] at hid
        subst hid
        rw [substGValWith_containsBorrowShrRes] at hv
        exact Or.inl ⟨(id, vg), mem_of_lookup_eq_some Ω.env hl, hv⟩
    · simp only [substGStateWith, List.mem_filterMap] at hAc
      obtain ⟨A, hA, hsub⟩ := hAc
      dsimp only [substGRegionAbsWith?] at hsub
      split at hsub
      · cases hsub
      · cases hsub
        simp only [LLBCSharp.RegionAbs.containsBorrowShrRes, List.any_eq_true] at hbor
        obtain ⟨v, hv_mem, hv_bor⟩ := hbor
        rw [List.mem_append] at hv_mem
        rcases hv_mem with hv_map | hv_extra
        · rw [List.mem_map] at hv_map
          obtain ⟨vg, hvg, rfl⟩ := hv_map
          rw [substGValWith_containsBorrowShrRes] at hv_bor
          exact Or.inr ⟨A, hA, List.any_eq_true.mpr ⟨vg, hvg, hv_bor⟩⟩
        · split at hv_extra
          · rw [List.mem_filterMap] at hv_extra
            obtain ⟨p, _, hp_ex⟩ := hv_extra
            cases p <;> simp at hp_ex
            · split at hp_ex <;> first | cases hp_ex | (split at hp_ex <;> (cases hp_ex <;> cases hv_bor))
            · split at hp_ex <;> first | cases hp_ex | (split at hp_ex <;> (cases hp_ex <;> cases hv_bor))
          · cases hv_extra
  rw [hno] at h1
  cases h1

/-- Whether `h : GHole` consists purely of value-level steps (ending at `.hole`). -/
def GHole.valStepOnly : GHole → Bool
  | .hole => true
  | .pairL h _ | .pairR _ h | .sumLeft h _ | .sumRight _ h
  | .borrowMut _ h | .loanShr _ h => h.valStepOnly
  | .inVar _ _ | .inAbs _ _ _ => false

/-- Whether `h : GHole` has a single root (`.inVar` or `.inAbs`) followed only by value steps. -/
def GHole.isRootedClean : GHole → Bool
  | .inVar _ h | .inAbs _ _ h => h.valStepOnly
  | _ => false

theorem GHole.valStepOnly_appendStep {h s : GHole}
    (hh : h.valStepOnly = true) (hs : s.valStepOnly = true) :
    (h.appendStep s).valStepOnly = true := by
  induction h with
  | hole => exact hs
  | pairL h _ ih | pairR _ h ih | sumLeft h _ ih | sumRight _ h ih
  | borrowMut _ h ih | loanShr _ h ih => exact ih hh
  | inVar _ _ | inAbs _ _ _ => cases hh

theorem GHole.isRootedClean_appendStep {h s : GHole}
    (hh : h.isRootedClean = true) (hs : s.valStepOnly = true) :
    (h.appendStep s).isRootedClean = true := by
  cases h with
  | inVar x h => exact GHole.valStepOnly_appendStep hh hs
  | inAbs aid idx h => exact GHole.valStepOnly_appendStep hh hs
  | _ => cases hh

theorem substGValHole_appendStep (base : LLBCSharp.Hole) {h : GHole}
    (hh : h.valStepOnly = true) (s : GHole) :
    substGValHole base (h.appendStep s) = substGValHole (substGValHole base h) s := by
  induction h generalizing base with
  | hole => rfl
  | pairL h _ ih => exact ih (.step base .fst) hh
  | pairR _ h ih => exact ih (.step base .snd) hh
  | sumLeft h _ ih => exact ih (.step base .left) hh
  | sumRight _ h ih => exact ih (.step base .right) hh
  | borrowMut _ h ih => exact ih (.step base .borrowMut) hh
  | loanShr _ h ih => exact ih (.step base .loanShr) hh
  | inVar _ _ | inAbs _ _ _ => cases hh

theorem substGHole_appendStep {h : GHole} (hh : h.isRootedClean = true) (s : GHole) :
    substGHole (h.appendStep s) = substGValHole (substGHole h) s := by
  cases h with
  | inVar x h' => exact substGValHole_appendStep (.id x) hh s
  | inAbs aid idx h' => exact substGValHole_appendStep (.abs aid idx) hh s
  | _ => cases hh

private theorem substGValHole_insideAbs (base : LLBCSharp.Hole) {h : GHole}
    (hh : h.valStepOnly = true) :
    (substGValHole base h).insideAbs = base.insideAbs := by
  induction h generalizing base with
  | hole => rfl
  | pairL h _ ih => exact ih (.step base .fst) hh
  | pairR _ h ih => exact ih (.step base .snd) hh
  | sumLeft h _ ih => exact ih (.step base .left) hh
  | sumRight _ h ih => exact ih (.step base .right) hh
  | borrowMut _ h ih => exact ih (.step base .borrowMut) hh
  | loanShr _ h ih => exact ih (.step base .loanShr) hh
  | inVar _ _ | inAbs _ _ _ => cases hh

private theorem GHole_insideAbs_eq_false_of_valStepOnly {h : GHole}
    (hh : h.valStepOnly = true) : h.insideAbs = false := by
  induction h with
  | hole => rfl
  | pairL h _ ih | pairR _ h ih | sumLeft h _ ih | sumRight _ h ih
  | borrowMut _ h ih | loanShr _ h ih => exact ih hh
  | inVar _ _ | inAbs _ _ _ => cases hh

theorem substGHole_insideAbs {h : GHole} (hh : h.isRootedClean = true) :
    (substGHole h).insideAbs = h.insideAbs := by
  cases h with
  | inVar x h' =>
    have hf : h'.insideAbs = false := GHole_insideAbs_eq_false_of_valStepOnly hh
    simpa [substGHole, GHole.insideAbs, hf, LLBCSharp.Hole.insideAbs] using
      substGValHole_insideAbs (.id x) hh
  | inAbs aid idx h' =>
    simpa [substGHole, GHole.insideAbs, LLBCSharp.Hole.insideAbs] using
      substGValHole_insideAbs (.abs aid idx) hh
  | _ => cases hh

private theorem substGValHole_insideBorrowedValue (base : LLBCSharp.Hole) {h : GHole}
    (hh : h.valStepOnly = true) :
    (substGValHole base h).insideBorrowedValue = (h.insideBorrowedValue || base.insideBorrowedValue) := by
  induction h generalizing base with
  | hole => rfl
  | pairL h _ ih =>
    simpa [substGValHole, GHole.insideBorrowedValue, LLBCSharp.Hole.insideBorrowedValue, LLBCSharp.ValStep.isBorrowed] using
      ih (.step base .fst) hh
  | pairR _ h ih =>
    simpa [substGValHole, GHole.insideBorrowedValue, LLBCSharp.Hole.insideBorrowedValue, LLBCSharp.ValStep.isBorrowed] using
      ih (.step base .snd) hh
  | sumLeft h _ ih =>
    simpa [substGValHole, GHole.insideBorrowedValue, LLBCSharp.Hole.insideBorrowedValue, LLBCSharp.ValStep.isBorrowed] using
      ih (.step base .left) hh
  | sumRight _ h ih =>
    simpa [substGValHole, GHole.insideBorrowedValue, LLBCSharp.Hole.insideBorrowedValue, LLBCSharp.ValStep.isBorrowed] using
      ih (.step base .right) hh
  | borrowMut _ h ih =>
    simpa [substGValHole, GHole.insideBorrowedValue, LLBCSharp.Hole.insideBorrowedValue, LLBCSharp.ValStep.isBorrowed] using
      ih (.step base .borrowMut) hh
  | loanShr _ h ih =>
    simpa [substGValHole, GHole.insideBorrowedValue, LLBCSharp.Hole.insideBorrowedValue, LLBCSharp.ValStep.isBorrowed] using
      ih (.step base .loanShr) hh
  | inVar _ _ | inAbs _ _ _ => cases hh

theorem substGHole_insideBorrowedValue {h : GHole} (hh : h.isRootedClean = true) :
    (substGHole h).insideBorrowedValue = h.insideBorrowedValue := by
  cases h with
  | inVar x h' =>
    simpa [substGHole, GHole.insideBorrowedValue, LLBCSharp.Hole.insideBorrowedValue] using
      substGValHole_insideBorrowedValue (.id x) hh
  | inAbs aid idx h' =>
    simpa [substGHole, GHole.insideBorrowedValue, LLBCSharp.Hole.insideBorrowedValue] using
      substGValHole_insideBorrowedValue (.abs aid idx) hh
  | _ => cases hh

private theorem substGValHole_insideSharedValue (base : LLBCSharp.Hole) {h : GHole}
    (hh : h.valStepOnly = true) :
    (substGValHole base h).insideSharedValue = (h.insideSharedValue || base.insideSharedValue) := by
  induction h generalizing base with
  | hole => rfl
  | pairL h _ ih =>
    simpa [substGValHole, GHole.insideSharedValue, LLBCSharp.Hole.insideSharedValue, LLBCSharp.ValStep.isShared] using
      ih (.step base .fst) hh
  | pairR _ h ih =>
    simpa [substGValHole, GHole.insideSharedValue, LLBCSharp.Hole.insideSharedValue, LLBCSharp.ValStep.isShared] using
      ih (.step base .snd) hh
  | sumLeft h _ ih =>
    simpa [substGValHole, GHole.insideSharedValue, LLBCSharp.Hole.insideSharedValue, LLBCSharp.ValStep.isShared] using
      ih (.step base .left) hh
  | sumRight _ h ih =>
    simpa [substGValHole, GHole.insideSharedValue, LLBCSharp.Hole.insideSharedValue, LLBCSharp.ValStep.isShared] using
      ih (.step base .right) hh
  | borrowMut _ h ih =>
    simpa [substGValHole, GHole.insideSharedValue, LLBCSharp.Hole.insideSharedValue, LLBCSharp.ValStep.isShared] using
      ih (.step base .borrowMut) hh
  | loanShr _ h ih =>
    simpa [substGValHole, GHole.insideSharedValue, LLBCSharp.Hole.insideSharedValue, LLBCSharp.ValStep.isShared] using
      ih (.step base .loanShr) hh
  | inVar _ _ | inAbs _ _ _ => cases hh

theorem substGHole_insideSharedValue {h : GHole} (hh : h.isRootedClean = true) :
    (substGHole h).insideSharedValue = h.insideSharedValue := by
  cases h with
  | inVar x h' =>
    simpa [substGHole, GHole.insideSharedValue, LLBCSharp.Hole.insideSharedValue] using
      substGValHole_insideSharedValue (.id x) hh
  | inAbs aid idx h' =>
    simpa [substGHole, GHole.insideSharedValue, LLBCSharp.Hole.insideSharedValue] using
      substGValHole_insideSharedValue (.abs aid idx) hh
  | _ => cases hh

private theorem substGValHole_absId? (base : LLBCSharp.Hole) {h : GHole}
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

theorem substGStateWith_uniqueAbsAt (expandRefMut : Bool) (loanOf : LLBCSharp.SymId → LLBC.Loan)
    (tps : List TyParamDecl) (θ : TySubst) {Ω : GState} {aid : LLBCSharp.AbsId}
    (huniq : Ω.UniqueAbsAt aid) :
    (substGStateWith expandRefMut loanOf tps θ Ω).UniqueAbsAt aid := by
  dsimp only [LLBCSharp.State.UniqueAbsAt, substGStateWith]
  dsimp only [GState.UniqueAbsAt] at huniq
  rw [List.countP_eq_length_filter]
  generalize ((Ω.abs.filter (fun A => !A.isErased tps θ)).map GRegionAbs.absId) = keptIds
  have hle : ∀ xs : List GRegionAbs,
      ((xs.filterMap (substGRegionAbsWith? expandRefMut loanOf tps θ keptIds)).filter
        (fun A => A.absId == aid)).length ≤ (xs.filter (fun A => A.absId == aid)).length := by
    intro xs
    induction xs with
    | nil => simp
    | cons B Bs ih =>
      simp only [List.filterMap_cons, List.filter_cons]
      cases hsub : substGRegionAbsWith? expandRefMut loanOf tps θ keptIds B with
      | none =>
        cases B.absId == aid <;> simp <;> omega
      | some Bc =>
        have hid := substGRegionAbsWith?_absId expandRefMut loanOf tps θ keptIds B Bc hsub
        simp only [List.filter_cons, hid]
        cases B.absId == aid <;> simp <;> omega
  exact Nat.le_trans (hle Ω.abs) huniq

theorem substGStateWith_uniqueAbsIn (expandRefMut : Bool) (loanOf : LLBCSharp.SymId → LLBC.Loan)
    (tps : List TyParamDecl) (θ : TySubst) {Ω : GState} {h : GHole}
    (hh : h.isRootedClean = true) (huniq : h.UniqueAbsIn Ω) :
    (substGHole h).UniqueAbsIn (substGStateWith expandRefMut loanOf tps θ Ω) := by
  cases h with
  | inVar x h' =>
    have habs : (substGValHole (.id x) h').absId? = none := substGValHole_absId? (.id x) hh
    simp [LLBCSharp.Hole.UniqueAbsIn, substGHole, habs]
  | inAbs aid idx h' =>
    have habs : (substGValHole (.abs aid idx) h').absId? = some aid :=
      substGValHole_absId? (.abs aid idx) hh
    simp only [LLBCSharp.Hole.UniqueAbsIn, substGHole, habs]
    exact substGStateWith_uniqueAbsAt expandRefMut loanOf tps θ huniq
  | _ => cases hh

private theorem lookupVal?_some_valStepOnly {v w : GVal} {h : GHole}
    (hlook : GHole.lookupVal? v h = some w) : h.valStepOnly = true := by
  induction h generalizing v with
  | hole => rfl
  | pairL h _ ih =>
    cases v <;> simp [GHole.lookupVal?] at hlook
    exact ih hlook
  | pairR _ h ih =>
    cases v <;> simp [GHole.lookupVal?] at hlook
    exact ih hlook
  | sumLeft h _ ih =>
    cases v <;> simp [GHole.lookupVal?] at hlook
    exact ih hlook
  | sumRight _ h ih =>
    cases v <;> simp [GHole.lookupVal?] at hlook
    exact ih hlook
  | borrowMut _ h ih =>
    cases v <;> simp [GHole.lookupVal?] at hlook
    exact ih hlook
  | loanShr _ h ih =>
    cases v <;> simp [GHole.lookupVal?] at hlook
    exact ih hlook
  | inVar _ _ | inAbs _ _ _ => cases v <;> simp [GHole.lookupVal?] at hlook

theorem lookupHole?_some_isRootedClean {Ω : GState} {h : GHole} {v : GVal}
    (hlook : Ω.lookupHole? h = some v) : h.isRootedClean = true := by
  cases h with
  | inVar id h' =>
    simp only [GState.lookupHole?, Option.bind_eq_some_iff] at hlook
    obtain ⟨v₀, _, hv₀⟩ := hlook
    exact lookupVal?_some_valStepOnly hv₀
  | inAbs aid idx h' =>
    simp only [GState.lookupHole?, Option.bind_eq_some_iff] at hlook
    obtain ⟨A, _, v₀, _, hv₀⟩ := hlook
    exact lookupVal?_some_valStepOnly hv₀
  | _ => cases hlook

private theorem updateVal?_some_valStepOnly {v w v' : GVal} {h : GHole}
    (hupd : GHole.updateVal? v h w = some v') : h.valStepOnly = true := by
  induction h generalizing v v' with
  | hole => rfl
  | pairL h _ ih =>
    cases v <;> simp [GHole.updateVal?, Option.map_eq_some_iff] at hupd
    exact ih hupd.choose_spec.1
  | pairR _ h ih =>
    cases v <;> simp [GHole.updateVal?, Option.map_eq_some_iff] at hupd
    exact ih hupd.choose_spec.1
  | sumLeft h _ ih =>
    cases v <;> simp [GHole.updateVal?, Option.map_eq_some_iff] at hupd
    exact ih hupd.choose_spec.1
  | sumRight _ h ih =>
    cases v <;> simp [GHole.updateVal?, Option.map_eq_some_iff] at hupd
    exact ih hupd.choose_spec.1
  | borrowMut _ h ih =>
    cases v <;> simp [GHole.updateVal?, Option.map_eq_some_iff] at hupd
    exact ih hupd.choose_spec.1
  | loanShr _ h ih =>
    cases v <;> simp [GHole.updateVal?, Option.map_eq_some_iff] at hupd
    exact ih hupd.choose_spec.1
  | inVar _ _ | inAbs _ _ _ => cases v <;> simp [GHole.updateVal?] at hupd

private theorem state_lookup_substGValHole (expandRefMut : Bool)
    (loanOf : LLBCSharp.SymId → LLBC.Loan) (θ : TySubst) (Ωc : LLBCSharp.State) :
    ∀ {h : GHole} {base : LLBCSharp.Hole} {v w : GVal},
      Ωc.lookup base = some (substGValWith expandRefMut loanOf θ v) →
      GHole.lookupVal? v h = some w →
      Ωc.lookup (substGValHole base h) = some (substGValWith expandRefMut loanOf θ w) := by
  intro h
  induction h with
  | hole =>
    intro base v w hbase hlook
    simp only [GHole.lookupVal?, Option.some.injEq] at hlook
    subst hlook
    exact hbase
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

theorem substGStateWith_lookupHole? (expandRefMut : Bool) (loanOf : LLBCSharp.SymId → LLBC.Loan)
    (tps : List TyParamDecl) (θ : TySubst) {Ω : GState} {h : GHole} {v : GVal}
    (her : ErasedAbsEmptyVals tps θ Ω) (hlook : Ω.lookupHole? h = some v) :
    (substGStateWith expandRefMut loanOf tps θ Ω).lookup (substGHole h) =
      some (substGValWith expandRefMut loanOf θ v) := by
  cases h with
  | inVar id h' =>
    simp only [GState.lookupHole?, Option.bind_eq_some_iff] at hlook
    obtain ⟨v₀, hid, hv₀⟩ := hlook
    apply state_lookup_substGValHole expandRefMut loanOf θ _ _ hv₀
    simp [LLBCSharp.State.lookup, substGStateWith_lookupIdent?, hid]
  | inAbs aid idx h' =>
    simp only [GState.lookupHole?, Option.bind_eq_some_iff] at hlook
    obtain ⟨A, hA, v₀, hv_idx, hv₀⟩ := hlook
    have hAmem : A ∈ Ω.abs := List.mem_of_find?_eq_some hA
    have hner : A.isErased tps θ = false := by
      cases he : A.isErased tps θ
      · rfl
      · have hempty := (her A hAmem he).1
        simp [hempty] at hv_idx
    have hfind := substGStateWith_findAbs?_of_not_erased expandRefMut loanOf tps θ hA hner
    dsimp only at hfind
    have hsub : ∃ Ac, substGRegionAbsWith? expandRefMut loanOf tps θ
        ((Ω.abs.filter (fun B => !B.isErased tps θ)).map GRegionAbs.absId) A = some Ac := by
      simp only [substGRegionAbsWith?, hner, Bool.false_eq_true, ↓reduceIte]
      exact ⟨_, rfl⟩
    obtain ⟨Ac, hAc⟩ := hsub
    rw [hAc] at hfind
    have hvals_idx : Ac.vals[idx]? = some (substGValWith expandRefMut loanOf θ v₀) := by
      simp only [substGRegionAbsWith?, hner, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hAc
      rw [← hAc]
      have hlen : idx < (A.vals.map (substGValWith expandRefMut loanOf θ)).length := by
        simpa using (List.getElem?_eq_some_iff.mp hv_idx).1
      rw [List.getElem?_append_left hlen, List.getElem?_map, hv_idx]
      rfl
    apply state_lookup_substGValHole expandRefMut loanOf θ _ _ hv₀
    simp [LLBCSharp.State.lookup, hfind, hvals_idx]
  | _ => cases hlook

private theorem state_update_substGValHole (expandRefMut : Bool)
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
    simp only [GHole.updateVal?, Option.some.injEq] at hupd
    subst hupd
    rfl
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

private theorem list_set_append_left {α : Type} {i : Nat} {a : α} :
    ∀ (l₁ l₂ : List α), i < l₁.length → (l₁ ++ l₂).set i a = l₁.set i a ++ l₂
  | [], _, h => absurd h (Nat.not_lt_zero _)
  | _ :: l₁, l₂, h => by
    cases i with
    | zero => rfl
    | succ i =>
      simp only [List.cons_append, List.set_cons_succ, List.cons.injEq, true_and]
      exact list_set_append_left l₁ l₂ (Nat.lt_of_succ_lt_succ h)

theorem substGStateWith_updateHole? (expandRefMut : Bool) (loanOf : LLBCSharp.SymId → LLBC.Loan)
    (tps : List TyParamDecl) (θ : TySubst) {Ω Ω' : GState} {h : GHole} {w : GVal}
    (her : ErasedAbsEmptyVals tps θ Ω) (huniq : h.UniqueAbsIn Ω)
    (hupd : Ω.updateHole? h w = some Ω') :
    (substGStateWith expandRefMut loanOf tps θ Ω).update (substGHole h)
        (substGValWith expandRefMut loanOf θ w) =
      some (substGStateWith expandRefMut loanOf tps θ Ω') := by
  cases h with
  | inVar id h' =>
    simp only [GState.updateHole?, Option.bind_eq_some_iff, Option.map_eq_some_iff] at hupd
    obtain ⟨v₀, hid, v', hv', rfl⟩ := hupd
    have hbase : (substGStateWith expandRefMut loanOf tps θ Ω).lookup (.id id) =
        some (substGValWith expandRefMut loanOf θ v₀) := by
      simp [LLBCSharp.State.lookup, substGStateWith_lookupIdent?, hid]
    rw [substGHole, state_update_substGValHole expandRefMut loanOf θ _ hbase hv']
    simp [LLBCSharp.State.update, substGStateWith_setIdent]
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
        · have hempty := (her A hAmem he).1
          simp [hempty] at hlen
      have huniqA : Ω.UniqueAbsAt aid := by
        simpa [GHole.UniqueAbsIn, GHole.absId?] using huniq
      obtain ⟨Ac, hAc, hupdState⟩ :=
        substGStateWith_updateAbsVals expandRefMut loanOf tps θ hA huniqA hner (A.vals.set idx v')
      have hfind := substGStateWith_findAbs?_of_not_erased expandRefMut loanOf tps θ hA hner
      dsimp only at hfind
      rw [hAc] at hfind
      have hlenAc : idx < Ac.vals.length := by
        simp only [substGRegionAbsWith?, hner, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hAc
        rw [← hAc]
        simp [List.length_append]
        omega
      have hvals_idx : Ac.vals[idx]? = some (substGValWith expandRefMut loanOf θ v₀) := by
        simp only [substGRegionAbsWith?, hner, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hAc
        rw [← hAc]
        have hlen' : idx < (A.vals.map (substGValWith expandRefMut loanOf θ)).length := by simpa using hlen
        rw [List.getElem?_append_left hlen', List.getElem?_map, hv_idx]
        rfl
      have hbase : (substGStateWith expandRefMut loanOf tps θ Ω).lookup (.abs aid idx) =
          some (substGValWith expandRefMut loanOf θ v₀) := by
        simp [LLBCSharp.State.lookup, hfind, hvals_idx]
      rw [substGHole, state_update_substGValHole expandRefMut loanOf θ _ hbase hv']
      simp only [LLBCSharp.State.update, hfind, hlenAc, ↓reduceIte, Option.some.injEq]
      rw [hupdState]
      congr 2
      simp only [substGRegionAbsWith?, hner, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hAc
      rw [← hAc]
      dsimp only
      rw [list_set_append_left _ _ (by simpa using hlen), List.map_set]
      have hlenm : (A.vals.map (substGValWith expandRefMut loanOf θ)).length = A.vals.length :=
        List.length_map _
      rw [← hlenm, list_drop_append_left]
    · cases hrest
  | _ => cases hupd

/-! ## Section 3a: Place Resolution, Read, & Update Simulation -/

theorem GHole.absId?_eq_none_of_insideAbs_false {h : GHole} (hh : h.insideAbs = false) :
    h.absId? = none := by
  cases h <;> simp_all [GHole.insideAbs, GHole.absId?]

theorem GHole.uniqueAbsIn_of_insideAbs_false {h : GHole} (Ω : GState) (hh : h.insideAbs = false) :
    h.UniqueAbsIn Ω := by
  simp [GHole.UniqueAbsIn, GHole.absId?_eq_none_of_insideAbs_false hh]

mutual
theorem resolvePlaceGen_isRootedClean {Ω : GState} :
    ∀ {k : LLBCSharp.Cap} {p : GPlace} {h : GHole},
      ResolvePlaceGen Ω k p h → h.isRootedClean = true
  | _, _, _, .base _ => rfl
  | _, _, _, .projPairFst hp _ =>
    GHole.isRootedClean_appendStep (resolvePlaceInGen_isRootedClean hp) rfl
  | _, _, _, .projPairSnd hp _ _ _ _ =>
    GHole.isRootedClean_appendStep (resolvePlaceInGen_isRootedClean hp) rfl
  | _, _, _, .projSumLeft hp _ =>
    GHole.isRootedClean_appendStep (resolvePlaceInGen_isRootedClean hp) rfl
  | _, _, _, .projSumRight hp _ =>
    GHole.isRootedClean_appendStep (resolvePlaceInGen_isRootedClean hp) rfl
  | _, _, _, .derefMutBorrow _ hp _ =>
    GHole.isRootedClean_appendStep (resolvePlaceInGen_isRootedClean hp) rfl
  | _, _, _, .derefSharedBorrow _ _ hloan =>
    lookupHole?_some_isRootedClean hloan

theorem resolvePlaceInGen_isRootedClean {Ω : GState} :
    ∀ {k : LLBCSharp.Cap} {p : GPlace} {h : GHole},
      ResolvePlaceInGen Ω k p h → h.isRootedClean = true
  | _, _, _, .sub hp => resolvePlaceGen_isRootedClean hp
  | _, _, _, .sharedLoan hp _ =>
    GHole.isRootedClean_appendStep (resolvePlaceInGen_isRootedClean hp) rfl
end

private theorem insideAbs_appendStep_of_valStepOnly {h s : GHole}
    (hh : h.isRootedClean = true) (hs : s.valStepOnly = true) :
    (h.appendStep s).insideAbs = h.insideAbs := by
  rw [← substGHole_insideAbs (GHole.isRootedClean_appendStep hh hs),
    substGHole_appendStep hh, substGValHole_insideAbs _ hs, substGHole_insideAbs hh]

mutual
theorem resolvePlaceGen_insideAbs_false_of_ne_imm {Ω : GState} :
    ∀ {k : LLBCSharp.Cap} {p : GPlace} {h : GHole},
      ResolvePlaceGen Ω k p h → k ≠ .imm → h.insideAbs = false
  | _, _, _, .base _, _ => rfl
  | _, _, _, .projPairFst hp _, hk => by
    rw [insideAbs_appendStep_of_valStepOnly (resolvePlaceInGen_isRootedClean hp) rfl]
    exact resolvePlaceInGen_insideAbs_false_of_ne_imm hp hk
  | _, _, _, .projPairSnd hp _ _ _ _, hk => by
    rw [insideAbs_appendStep_of_valStepOnly (resolvePlaceInGen_isRootedClean hp) rfl]
    exact resolvePlaceInGen_insideAbs_false_of_ne_imm hp hk
  | _, _, _, .projSumLeft hp _, hk => by
    rw [insideAbs_appendStep_of_valStepOnly (resolvePlaceInGen_isRootedClean hp) rfl]
    exact resolvePlaceInGen_insideAbs_false_of_ne_imm hp hk
  | _, _, _, .projSumRight hp _, hk => by
    rw [insideAbs_appendStep_of_valStepOnly (resolvePlaceInGen_isRootedClean hp) rfl]
    exact resolvePlaceInGen_insideAbs_false_of_ne_imm hp hk
  | _, _, _, .derefMutBorrow _ hp _, hk => by
    rw [insideAbs_appendStep_of_valStepOnly (resolvePlaceInGen_isRootedClean hp) rfl]
    exact resolvePlaceInGen_insideAbs_false_of_ne_imm hp hk
  | _, _, _, .derefSharedBorrow _ _ _, hk => False.elim (hk rfl)

theorem resolvePlaceInGen_insideAbs_false_of_ne_imm {Ω : GState} :
    ∀ {k : LLBCSharp.Cap} {p : GPlace} {h : GHole},
      ResolvePlaceInGen Ω k p h → k ≠ .imm → h.insideAbs = false
  | _, _, _, .sub hp, hk => resolvePlaceGen_insideAbs_false_of_ne_imm hp hk
  | _, _, _, .sharedLoan _ _, hk => False.elim (hk rfl)
end

mutual
theorem resolvePlaceGen_substWith (expandRefMut : Bool) (loanOf : LLBCSharp.SymId → LLBC.Loan)
    (tps : List TyParamDecl) (θ : TySubst) {Ω : GState} (her : ErasedAbsEmptyVals tps θ Ω) :
    ∀ {k : LLBCSharp.Cap} {p : GPlace} {h : GHole},
      ResolvePlaceGen Ω k p h →
      LLBCSharp.ResolvePlace (substGStateWith expandRefMut loanOf tps θ Ω) k
        (substGPlaceSym θ p) (substGHole h)
  | _, _, _, .base hdom =>
    LLBCSharp.ResolvePlace.base (substGStateWith_inDom expandRefMut loanOf tps θ hdom)
  | _, _, _, .projPairFst hp hlook => by
    have hlookc := substGStateWith_lookupHole? expandRefMut loanOf tps θ her hlook
    dsimp only [substGValWith] at hlookc
    rw [substGHole_appendStep (resolvePlaceInGen_isRootedClean hp)]
    exact LLBCSharp.ResolvePlace.projPairFst
      (resolvePlaceInGen_substWith expandRefMut loanOf tps θ her hp) hlookc
  | _, .proj p .snd, _, .projPairSnd hp hlook hpair hnoTvar hfst => by
    have hlookc := substGStateWith_lookupHole? expandRefMut loanOf tps θ her hlook
    dsimp only [substGValWith] at hlookc
    rcases hpair with ⟨τ₀, τ₁, hpt⟩
    have hty := substGPlaceSym_ty θ hnoTvar
    rw [hpt] at hty
    have hs := substGValWith_sizeof_of_sizeEq expandRefMut loanOf θ (sizeEqBool_sound hfst)
    rw [hpt] at hs
    rw [substGHole_appendStep (resolvePlaceInGen_isRootedClean hp)]
    exact LLBCSharp.ResolvePlace.projPairSnd
      (resolvePlaceInGen_substWith expandRefMut loanOf tps θ her hp) hlookc
      (by simpa [GTy.projTy, hty, substGTySym_pair, LLBCSharp.Ty.fstSize] using hs)
  | _, _, _, .projSumLeft hp hlook => by
    have hlookc := substGStateWith_lookupHole? expandRefMut loanOf tps θ her hlook
    dsimp only [substGValWith] at hlookc
    rw [substGHole_appendStep (resolvePlaceInGen_isRootedClean hp)]
    exact LLBCSharp.ResolvePlace.projSumLeft
      (resolvePlaceInGen_substWith expandRefMut loanOf tps θ her hp) hlookc
  | _, _, _, .projSumRight hp hlook => by
    have hlookc := substGStateWith_lookupHole? expandRefMut loanOf tps θ her hlook
    dsimp only [substGValWith] at hlookc
    rw [substGHole_appendStep (resolvePlaceInGen_isRootedClean hp)]
    exact LLBCSharp.ResolvePlace.projSumRight
      (resolvePlaceInGen_substWith expandRefMut loanOf tps θ her hp) hlookc
  | _, _, _, .derefMutBorrow hk hp hlook => by
    have hlookc := substGStateWith_lookupHole? expandRefMut loanOf tps θ her hlook
    dsimp only [substGValWith] at hlookc
    rw [substGHole_appendStep (resolvePlaceInGen_isRootedClean hp)]
    exact LLBCSharp.ResolvePlace.derefMutBorrow hk
      (resolvePlaceInGen_substWith expandRefMut loanOf tps θ her hp) hlookc
  | _, _, _, .derefSharedBorrow hp hlook hloan => by
    have hlookc := substGStateWith_lookupHole? expandRefMut loanOf tps θ her hlook
    have hloanc := substGStateWith_lookupHole? expandRefMut loanOf tps θ her hloan
    dsimp only [substGValWith] at hlookc hloanc
    exact LLBCSharp.ResolvePlace.derefSharedBorrow
      (resolvePlaceInGen_substWith expandRefMut loanOf tps θ her hp) hlookc hloanc

theorem resolvePlaceInGen_substWith (expandRefMut : Bool) (loanOf : LLBCSharp.SymId → LLBC.Loan)
    (tps : List TyParamDecl) (θ : TySubst) {Ω : GState} (her : ErasedAbsEmptyVals tps θ Ω) :
    ∀ {k : LLBCSharp.Cap} {p : GPlace} {h : GHole},
      ResolvePlaceInGen Ω k p h →
      LLBCSharp.ResolvePlaceIn (substGStateWith expandRefMut loanOf tps θ Ω) k
        (substGPlaceSym θ p) (substGHole h)
  | _, _, _, .sub hp =>
    LLBCSharp.ResolvePlaceIn.sub (resolvePlaceGen_substWith expandRefMut loanOf tps θ her hp)
  | _, _, _, .sharedLoan hp hlook => by
    have hlookc := substGStateWith_lookupHole? expandRefMut loanOf tps θ her hlook
    dsimp only [substGValWith] at hlookc
    rw [substGHole_appendStep (resolvePlaceInGen_isRootedClean hp)]
    exact LLBCSharp.ResolvePlaceIn.sharedLoan
      (resolvePlaceInGen_substWith expandRefMut loanOf tps θ her hp) hlookc
end

theorem readPlaceGen_substWith (expandRefMut : Bool) (loanOf : LLBCSharp.SymId → LLBC.Loan)
    (tps : List TyParamDecl) (θ : TySubst) {Ω : GState} (her : ErasedAbsEmptyVals tps θ Ω)
    {k : LLBCSharp.Cap} {p : GPlace} {v : GVal} (hr : ReadPlaceGen Ω k p v) :
    LLBCSharp.ReadPlace (substGStateWith expandRefMut loanOf tps θ Ω) k
      (substGPlaceSym θ p) (substGValWith expandRefMut loanOf θ v) := by
  rcases hr with ⟨hnoTvar, hres, hlook, hsize⟩
  refine ⟨resolvePlaceGen_substWith expandRefMut loanOf tps θ her hres,
    substGStateWith_lookupHole? expandRefMut loanOf tps θ her hlook, ?_⟩
  rw [substGPlaceSym_ty θ hnoTvar]
  exact substGValWith_sizeof_of_sizeEq expandRefMut loanOf θ (sizeEqBool_sound hsize)

theorem updatePlaceGen_substWith (expandRefMut : Bool) (loanOf : LLBCSharp.SymId → LLBC.Loan)
    (tps : List TyParamDecl) (θ : TySubst) {Ω Ω' : GState} (her : ErasedAbsEmptyVals tps θ Ω)
    {p : GPlace} {w v_p : GVal} (hu : UpdatePlaceGen Ω p w v_p Ω') :
    ∃ hc : LLBCSharp.Hole,
      LLBCSharp.ResolvePlace (substGStateWith expandRefMut loanOf tps θ Ω) .mut
        (substGPlaceSym θ p) hc ∧
      (substGStateWith expandRefMut loanOf tps θ Ω).lookup hc =
        some (substGValWith expandRefMut loanOf θ v_p) ∧
      (substGValWith expandRefMut loanOf θ v_p).canOverwriteInAssign = true ∧
      (substGStateWith expandRefMut loanOf tps θ Ω).update hc
        (substGValWith expandRefMut loanOf θ w) =
        some (substGStateWith expandRefMut loanOf tps θ Ω') ∧
      (substGValWith expandRefMut loanOf θ v_p).sizeof = (substGPlaceSym θ p).ty.sizeof ∧
      (substGValWith expandRefMut loanOf θ w).sizeof = (substGPlaceSym θ p).ty.sizeof ∧
      LLBCSharp.EqUpToRegions (substGValWith expandRefMut loanOf θ v_p).ty
        (substGPlaceSym θ p).ty ∧
      LLBCSharp.EqUpToRegions (substGValWith expandRefMut loanOf θ w).ty
        (substGPlaceSym θ p).ty := by
  rcases hu with ⟨hnoTvar, hres, hlook, hoverwrite, hupd, hsize_p, hsize_w, hty_p, hty_w⟩
  rename_i h
  have huniq : h.UniqueAbsIn Ω :=
    GHole.uniqueAbsIn_of_insideAbs_false Ω
      (resolvePlaceGen_insideAbs_false_of_ne_imm hres (by decide))
  refine ⟨substGHole h,
    resolvePlaceGen_substWith expandRefMut loanOf tps θ her hres,
    substGStateWith_lookupHole? expandRefMut loanOf tps θ her hlook,
    substGValWith_canOverwriteInAssign expandRefMut loanOf θ hoverwrite,
    substGStateWith_updateHole? expandRefMut loanOf tps θ her huniq hupd, ?_, ?_, ?_, ?_⟩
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

/-! ## Section 6: `'static` Region & Reserved-Borrow Lowering Helpers -/

theorem mapRegion_staticRegion_of_noImpStatic {tps : List TyParamDecl} (θ : TySubst)
    (hnoImpStatic : tps.all (fun tp => tp.implicitRegion != some LLBCSharp.staticRegion) = true) :
    mapRegion tps θ LLBCSharp.staticRegion = [LLBCSharp.staticRegion] := by
  unfold mapRegion
  have hnone : tps.find? (fun tp => tp.implicitRegion == some LLBCSharp.staticRegion) = none := by
    rw [List.find?_eq_none]
    simp only [List.all_eq_true, bne_iff_ne] at hnoImpStatic
    intro tp htp
    simp [hnoImpStatic tp htp]
  rw [hnone]

theorem not_mem_mapRegion_staticRegion_of_ne {tps : List TyParamDecl} {θ : TySubst}
    (hnc : ∀ tp ∈ tps, (LLBCSharp.toSymbolicTy (θ tp.id)).containsRegion LLBCSharp.staticRegion = false)
    {r : LLBC.RegionVar} (hne : r ≠ LLBCSharp.staticRegion) :
    LLBCSharp.staticRegion ∉ mapRegion tps θ r := by
  unfold mapRegion
  cases hf : tps.find? (fun tp => tp.implicitRegion == some r) with
  | none =>
    simp [hne.symm]
  | some tp =>
    intro hmem
    have htp := List.mem_of_find?_eq_some hf
    have hc := (LLBCSharp.Ty.mem_allRegions_iff_containsRegion LLBCSharp.staticRegion _).mp hmem
    dsimp only [substGTySym, substGTy] at hc
    rw [hnc tp htp] at hc
    cases hc

theorem flatMap_mapRegion_containsStatic_false {tps : List TyParamDecl} {θ : TySubst}
    (hnc : ∀ tp ∈ tps, (LLBCSharp.toSymbolicTy (θ tp.id)).containsRegion LLBCSharp.staticRegion = false)
    {R : List LLBC.RegionVar} (hR : R.contains LLBCSharp.staticRegion = false) :
    (R.flatMap (mapRegion tps θ)).contains LLBCSharp.staticRegion = false := by
  apply Bool.eq_false_iff.mpr
  intro hcont
  obtain ⟨r, hr, hmem⟩ := List.mem_flatMap.mp (List.contains_iff_mem.mp hcont)
  have hne : r ≠ LLBCSharp.staticRegion := fun heq => by
    subst heq; rw [List.contains_iff_mem.mpr hr] at hR; cases hR
  exact not_mem_mapRegion_staticRegion_of_ne hnc hne hmem

theorem substGValWith_eq_substGVal_of_isPlain (expandRefMut : Bool)
    (loanOf : LLBCSharp.SymId → LLBC.Loan) {tps : List TyParamDecl} (θ : TySubst) :
    ∀ {v : GVal}, v.isPlain tps = true → substGValWith expandRefMut loanOf θ v = substGVal θ v
  | .lit _, _ | .unit, _ | .sym _ _, _ => rfl
  | .left v τ₁, h => by
    dsimp only [GVal.isPlain] at h
    dsimp only [substGVal, substGValWith]
    rw [substGValWith_eq_substGVal_of_isPlain expandRefMut loanOf θ h]
    rfl
  | .right τ₀ v, h => by
    dsimp only [GVal.isPlain] at h
    dsimp only [substGVal, substGValWith]
    rw [substGValWith_eq_substGVal_of_isPlain expandRefMut loanOf θ h]
    rfl
  | .pair v₀ v₁, h => by
    simp only [GVal.isPlain, Bool.and_eq_true] at h
    dsimp only [substGVal, substGValWith]
    rw [substGValWith_eq_substGVal_of_isPlain expandRefMut loanOf θ h.1,
      substGValWith_eq_substGVal_of_isPlain expandRefMut loanOf θ h.2]
    rfl
  | .bot _, h | .ignored _, h | .symB _ _, h | .borrowMut _ _, h | .loanMut _ _, h
  | .borrowShr _ _, h | .loanShr _ _, h | .resBorrowMut _ _, h => by
    simp [GVal.isPlain] at h

theorem substGValWith_ty_eq_of_isPlain (expandRefMut : Bool)
    (loanOf : LLBCSharp.SymId → LLBC.Loan) {tps : List TyParamDecl} (θ : TySubst)
    {v : GVal} (hplain : v.isPlain tps = true) :
    (substGValWith expandRefMut loanOf θ v).ty = substGTySym θ v.ty := by
  rw [substGValWith_eq_substGVal_of_isPlain expandRefMut loanOf θ hplain]
  exact substGVal_ty θ v

theorem substGValWith_containsBorrowRes (expandRefMut : Bool)
    (loanOf : LLBCSharp.SymId → LLBC.Loan) (θ : TySubst) (ℓ : LLBC.Loan) :
    ∀ v : GVal, (substGValWith expandRefMut loanOf θ v).containsBorrowRes ℓ = v.containsBorrowRes ℓ
  | .lit l => by cases l <;> rfl
  | .unit | .bot _ | .ignored _ | .sym _ _ => rfl
  | .loanMut _ _ | .borrowShr _ _ | .resBorrowMut _ _ => rfl
  | .symB _ τ => by
    dsimp only [substGValWith, GVal.containsBorrowRes]
    cases expandRefMut
    · cases (substGTySym θ τ).hasBorrows <;> rfl
    · cases substGTySym θ τ
      all_goals
        first | (cases LLBCSharp.Ty.hasBorrows _ <;> rfl) | (dsimp only; cases !LLBCSharp.Ty.hasBorrows _ <;> rfl)
  | .borrowMut _ v => by
    simpa [substGValWith, LLBCSharp.Val.containsBorrowRes, GVal.containsBorrowRes] using
      substGValWith_containsBorrowRes expandRefMut loanOf θ ℓ v
  | .loanShr _ v => by
    simpa [substGValWith, LLBCSharp.Val.containsBorrowRes, GVal.containsBorrowRes] using
      substGValWith_containsBorrowRes expandRefMut loanOf θ ℓ v
  | .pair v₀ v₁ => by
    simp [substGValWith, LLBCSharp.Val.containsBorrowRes, GVal.containsBorrowRes,
      substGValWith_containsBorrowRes expandRefMut loanOf θ ℓ v₀,
      substGValWith_containsBorrowRes expandRefMut loanOf θ ℓ v₁]
  | .left v _ => by
    simpa [substGValWith, LLBCSharp.Val.containsBorrowRes, GVal.containsBorrowRes] using
      substGValWith_containsBorrowRes expandRefMut loanOf θ ℓ v
  | .right _ v => by
    simpa [substGValWith, LLBCSharp.Val.containsBorrowRes, GVal.containsBorrowRes] using
      substGValWith_containsBorrowRes expandRefMut loanOf θ ℓ v

theorem substGStateWith_not_containsBorrowRes (expandRefMut : Bool)
    (loanOf : LLBCSharp.SymId → LLBC.Loan) (tps : List TyParamDecl) (θ : TySubst)
    {Ω : GState} {ℓ : LLBC.Loan} (hno : Ω.containsBorrowRes ℓ = false) :
    ¬ (substGStateWith expandRefMut loanOf tps θ Ω).containsBorrowRes ℓ := by
  intro hc
  have h1 : Ω.containsBorrowRes ℓ = true := by
    simp only [GState.containsBorrowRes, Bool.or_eq_true, List.any_eq_true]
    rcases hc with ⟨id, v, hid, hv⟩ | ⟨Ac, hAc, hbor⟩
    · rw [substGStateWith_lookupIdent?] at hid
      cases hl : Ω.lookupIdent? id with
      | none => rw [hl] at hid; cases hid
      | some vg =>
        rw [hl] at hid
        simp only [Option.map_some, Option.some.injEq] at hid
        subst hid
        rw [substGValWith_containsBorrowRes] at hv
        exact Or.inl ⟨(id, vg), mem_of_lookup_eq_some Ω.env hl, hv⟩
    · simp only [substGStateWith, List.mem_filterMap] at hAc
      obtain ⟨A, hA, hsub⟩ := hAc
      dsimp only [substGRegionAbsWith?] at hsub
      split at hsub
      · cases hsub
      · cases hsub
        simp only [LLBCSharp.RegionAbs.containsBorrowRes, List.any_eq_true] at hbor
        obtain ⟨v, hv_mem, hv_bor⟩ := hbor
        rw [List.mem_append] at hv_mem
        rcases hv_mem with hv_map | hv_extra
        · rw [List.mem_map] at hv_map
          obtain ⟨vg, hvg, rfl⟩ := hv_map
          rw [substGValWith_containsBorrowRes] at hv_bor
          exact Or.inr ⟨A, hA, List.any_eq_true.mpr ⟨vg, hvg, hv_bor⟩⟩
        · split at hv_extra
          · rw [List.mem_filterMap] at hv_extra
            obtain ⟨p, _, hp_ex⟩ := hv_extra
            cases p <;> simp at hp_ex
            · split at hp_ex <;> first | cases hp_ex | (split at hp_ex <;> (cases hp_ex <;> cases hv_bor))
            · split at hp_ex <;> first | cases hp_ex | (split at hp_ex <;> (cases hp_ex <;> cases hv_bor))
          · cases hv_extra
  rw [hno] at h1
  cases h1

theorem filterMap_substGRegionAbsWith?_mkStaticOutGAbs (expandRefMut : Bool)
    (loanOf : LLBCSharp.SymId → LLBC.Loan) {tps : List TyParamDecl} (θ : TySubst)
    (keptIds : List LLBCSharp.AbsId)
    (hnoImpStatic : tps.all (fun tp => tp.implicitRegion != some LLBCSharp.staticRegion) = true)
    (id : LLBCSharp.AbsId) (vals : List GVal) :
    (mkStaticOutGAbs id vals).filterMap (substGRegionAbsWith? expandRefMut loanOf tps θ keptIds) =
      LLBCSharp.mkStaticOutAbs id (vals.map (substGValWith expandRefMut loanOf θ)) := by
  cases vals with
  | nil => rfl
  | cons v vs =>
    simp only [mkStaticOutGAbs_cons, List.map_cons, LLBCSharp.mkStaticOutAbs_cons,
      List.filterMap_cons, List.filterMap_nil, substGRegionAbsWith?, GRegionAbs.isErased,
      Bool.false_and, Bool.false_eq_true, ↓reduceIte, List.flatMap_cons, List.flatMap_nil,
      List.append_nil, mapRegion_staticRegion_of_noImpStatic θ hnoImpStatic]
    cases expandRefMut <;> simp

theorem substGHole_insideStaticAbs_false (expandRefMut : Bool)
    (loanOf : LLBCSharp.SymId → LLBC.Loan) {tps : List TyParamDecl} {θ : TySubst}
    (hnc : ∀ tp ∈ tps, (LLBCSharp.toSymbolicTy (θ tp.id)).containsRegion LLBCSharp.staticRegion = false)
    {Ω : GState} {h : GHole} (hclean : h.isRootedClean = true) (huniq : h.UniqueAbsIn Ω)
    (hns : h.insideStaticAbs Ω = false) :
    (substGHole h).insideStaticAbs (substGStateWith expandRefMut loanOf tps θ Ω) = false := by
  cases h with
  | inVar x h' =>
    dsimp only [GHole.isRootedClean] at hclean
    dsimp only [LLBCSharp.Hole.insideStaticAbs, substGHole]
    rw [substGValHole_absId? (.id x) hclean]
    rfl
  | inAbs aid idx h' =>
    dsimp only [GHole.isRootedClean, GHole.UniqueAbsIn, GHole.insideStaticAbs, GHole.absId?] at hclean huniq hns
    dsimp only [LLBCSharp.Hole.insideStaticAbs, substGHole]
    rw [substGValHole_absId? (.abs aid idx) hclean]
    dsimp only [LLBCSharp.Hole.absId?, Option.bind_some] at hns ⊢
    cases hA : Ω.lookupAbs? aid with
    | none =>
      have hnone : (substGStateWith expandRefMut loanOf tps θ Ω).findAbs? aid = none := by
        rw [LLBCSharp.State.findAbs?, List.find?_eq_none]
        intro Ac hAc
        simp only [substGStateWith, List.mem_filterMap] at hAc
        obtain ⟨B, hB, hsub⟩ := hAc
        have hid := substGRegionAbsWith?_absId expandRefMut loanOf tps θ _ B Ac hsub
        rw [hid]
        dsimp only [GState.lookupAbs?] at hA
        exact List.find?_eq_none.mp hA B hB
      simp [hnone]
    | some A =>
      rw [hA] at hns
      cases her : A.isErased tps θ with
      | true =>
        rw [substGStateWith_findAbs?_of_erased expandRefMut loanOf tps θ huniq hA her]
      | false =>
        rw [substGStateWith_findAbs?_of_not_erased expandRefMut loanOf tps θ hA her]
        dsimp only [substGRegionAbsWith?]
        rw [her]
        simp only [Bool.false_eq_true, ↓reduceIte, LLBCSharp.RegionAbs.isStatic, beq_eq_false_iff_ne]
        intro heq
        have hfc := flatMap_mapRegion_containsStatic_false hnc hns
        rw [heq] at hfc
        cases hfc
  | _ => cases hclean

theorem substGHole_insideStaticAbs_imp_true (expandRefMut : Bool)
    (loanOf : LLBCSharp.SymId → LLBC.Loan) {tps : List TyParamDecl} {θ : TySubst}
    (hnc : ∀ tp ∈ tps, (LLBCSharp.toSymbolicTy (θ tp.id)).containsRegion LLBCSharp.staticRegion = false)
    {Ω : GState} {h : GHole} (hclean : h.isRootedClean = true) (huniq : h.UniqueAbsIn Ω)
    (hc : (substGHole h).insideStaticAbs (substGStateWith expandRefMut loanOf tps θ Ω) = true) :
    h.insideStaticAbs Ω = true := by
  cases hns : h.insideStaticAbs Ω with
  | true => rfl
  | false =>
    rw [substGHole_insideStaticAbs_false expandRefMut loanOf hnc hclean huniq hns] at hc
    cases hc

theorem substGHole_insideStaticAbs_of_lookupAbs? (expandRefMut : Bool)
    (loanOf : LLBCSharp.SymId → LLBC.Loan) {tps : List TyParamDecl} {θ : TySubst}
    (hnoImpStatic : tps.all (fun tp => tp.implicitRegion != some LLBCSharp.staticRegion) = true)
    {Ω : GState} {h : GHole} {A : GRegionAbs}
    (hclean : h.isRootedClean = true)
    (hroot : h.absId? = some A.absId)
    (hA : Ω.lookupAbs? A.absId = some A)
    (hregs : A.regions = [LLBCSharp.staticRegion])
    (hnotImp : A.isImplicit = false) :
    (substGHole h).insideStaticAbs (substGStateWith expandRefMut loanOf tps θ Ω) = true := by
  cases h with
  | inVar _ _ => cases hroot
  | inAbs aid idx h' =>
    dsimp only [GHole.isRootedClean] at hclean
    dsimp only [GHole.absId?] at hroot
    cases Option.some.inj hroot
    have her : A.isErased tps θ = false := by simp [GRegionAbs.isErased, hnotImp]
    dsimp only [LLBCSharp.Hole.insideStaticAbs, substGHole]
    rw [substGValHole_absId? (.abs A.absId idx) hclean]
    dsimp only [LLBCSharp.Hole.absId?, Option.bind_some]
    rw [substGStateWith_findAbs?_of_not_erased expandRefMut loanOf tps θ hA her]
    dsimp only [substGRegionAbsWith?]
    rw [her]
    simp only [Bool.false_eq_true, ↓reduceIte, LLBCSharp.RegionAbs.isStatic,
      hregs, List.flatMap_cons, List.flatMap_nil, List.append_nil,
      mapRegion_staticRegion_of_noImpStatic θ hnoImpStatic]
    exact beq_self_eq_true _
  | _ => cases hclean

theorem substGValWith_containsLoanShr_eq (expandRefMut : Bool)
    (loanOf : LLBCSharp.SymId → LLBC.Loan) (θ : TySubst) (ℓ : LLBC.Loan) :
    ∀ (v : GVal), (substGValWith expandRefMut loanOf θ v).containsLoanShr ℓ = v.containsLoanShr ℓ
  | .lit l => by cases l <;> rfl
  | .unit | .bot _ | .ignored _ | .loanMut _ _ | .borrowShr _ _ | .resBorrowMut _ _ | .sym _ _ => rfl
  | .symB _ _ => by
      dsimp only [substGValWith, GVal.containsLoanShr]
      split <;> split <;> try rfl
      all_goals (split <;> rfl)
  | .left v _ | .right _ v | .borrowMut _ v =>
      substGValWith_containsLoanShr_eq expandRefMut loanOf θ ℓ v
  | .loanShr _ v => by
      simp [substGValWith, LLBCSharp.Val.containsLoanShr, GVal.containsLoanShr,
        substGValWith_containsLoanShr_eq expandRefMut loanOf θ ℓ v]
  | .pair v₀ v₁ => by
      simp [substGValWith, LLBCSharp.Val.containsLoanShr, GVal.containsLoanShr,
        substGValWith_containsLoanShr_eq expandRefMut loanOf θ ℓ v₀,
        substGValWith_containsLoanShr_eq expandRefMut loanOf θ ℓ v₁]

theorem substGPlaceSym_staticShapeOk {tps : List TyParamDecl} {fnRegs : List LLBC.RegionVar}
    {θ : TySubst} (hval : ValidTySubst tps fnRegs θ) {p : GPlace}
    (h : p.staticShapeOkGen tps = true) :
    (substGPlaceSym θ p).staticShapeOk = true :=
  toSymbolicPlace_substGPlace_staticShapeOk_of_tp tps θ
    (fun _ => substGTySym_staticShapeOk_of_validTySubst hval) p h

theorem substGOperandSym_staticShapeOk {tps : List TyParamDecl} {fnRegs : List LLBC.RegionVar}
    {θ : TySubst} (hval : ValidTySubst tps fnRegs θ) {o : GOperand}
    (h : o.staticShapeOkGen tps = true) :
    (substGOperandSym θ o).staticShapeOk = true :=
  toSymbolicOperand_substGOperand_staticShapeOk_of_tp tps θ
    (fun _ => substGTySym_staticShapeOk_of_validTySubst hval) o h

theorem substGRvalSym_staticShapeOk {tps : List TyParamDecl} {fnRegs : List LLBC.RegionVar}
    {θ : TySubst} (hval : ValidTySubst tps fnRegs θ) {rv : GRval}
    (h : rv.staticShapeOkGen tps = true) :
    (substGRvalSym θ rv).staticShapeOk = true :=
  toSymbolicRval_substGRval_staticShapeOk_of_tp tps θ
    (fun _ => substGTySym_staticShapeOk_of_validTySubst hval) rv h

theorem substGStmtSym_staticShapeOk {tps : List TyParamDecl} {fnRegs : List LLBC.RegionVar}
    {θ : TySubst} (hval : ValidTySubst tps fnRegs θ) {s : GStmt}
    (h : s.staticShapeOkGen tps = true) :
    (substGStmtSym θ s).staticShapeOk = true :=
  toSymbolicStmt_substGStmt_staticShapeOk_of_tp tps θ
    (fun _ => substGTySym_staticShapeOk_of_validTySubst hval) s h

theorem substGPlaceSym_staticShapeOk_of_validStaticTySubst {tps : List TyParamDecl}
    {θ : TySubst} (hval : ValidStaticTySubst tps θ) {p : GPlace}
    (h : p.staticShapeOkGen tps = true) :
    (substGPlaceSym θ p).staticShapeOk = true :=
  toSymbolicPlace_substGPlace_staticShapeOk_of_tp tps θ
    (fun _ => substGTySym_staticShapeOk_of_validStaticTySubst hval) p h

theorem substGOperandSym_staticShapeOk_of_validStaticTySubst {tps : List TyParamDecl}
    {θ : TySubst} (hval : ValidStaticTySubst tps θ) {o : GOperand}
    (h : o.staticShapeOkGen tps = true) :
    (substGOperandSym θ o).staticShapeOk = true :=
  toSymbolicOperand_substGOperand_staticShapeOk_of_tp tps θ
    (fun _ => substGTySym_staticShapeOk_of_validStaticTySubst hval) o h

theorem substGRvalSym_staticShapeOk_of_validStaticTySubst {tps : List TyParamDecl}
    {θ : TySubst} (hval : ValidStaticTySubst tps θ) {rv : GRval}
    (h : rv.staticShapeOkGen tps = true) :
    (substGRvalSym θ rv).staticShapeOk = true :=
  toSymbolicRval_substGRval_staticShapeOk_of_tp tps θ
    (fun _ => substGTySym_staticShapeOk_of_validStaticTySubst hval) rv h

theorem substGStmtSym_staticShapeOk_of_validStaticTySubst {tps : List TyParamDecl}
    {θ : TySubst} (hval : ValidStaticTySubst tps θ) {s : GStmt}
    (h : s.staticShapeOkGen tps = true) :
    (substGStmtSym θ s).staticShapeOk = true :=
  toSymbolicStmt_substGStmt_staticShapeOk_of_tp tps θ
    (fun _ => substGTySym_staticShapeOk_of_validStaticTySubst hval) s h

theorem substGValWith_isShrDropVal_of_tp (expandRefMut : Bool)
    (loanOf : LLBCSharp.SymId → LLBC.Loan) (tps : List TyParamDecl) (θ : TySubst)
    (hnb : ∀ τ : GTy, τ.hasBorrowsOf tps = false → (substGTySym θ τ).hasBorrows = false) :
    ∀ (v : GVal), v.isShrDropVal tps = true →
      (substGValWith expandRefMut loanOf θ v).isShrDropVal = true
  | .lit l, _ => by cases l <;> rfl
  | .unit, _ | .bot _, _ | .ignored _, _ | .borrowShr _ _, _ | .sym _ _, _ => rfl
  | .symB _ τ, h => by
      simp only [GVal.isShrDropVal, Bool.not_eq_true'] at h
      have hb := hnb τ h
      dsimp only [substGValWith]
      cases expandRefMut
      · simp [hb, LLBCSharp.Val.isShrDropVal]
      · simp only [↓reduceIte]
        cases hτ : substGTySym θ τ with
        | refMut _ _ => simp [hτ, LLBCSharp.Ty.hasBorrows] at hb
        | bool | int | unit | rawPtr _ | pair _ _ | sum _ _ | ref _ _ | unsafeCell _ | adt _ =>
          simp only [hτ] at hb
          simp [hb, LLBCSharp.Val.isShrDropVal]
  | .left v _, h | .right _ v, h =>
      substGValWith_isShrDropVal_of_tp expandRefMut loanOf tps θ hnb v h
  | .pair v₀ v₁, h => by
      simp only [GVal.isShrDropVal, Bool.and_eq_true] at h
      simp [substGValWith, LLBCSharp.Val.isShrDropVal,
        substGValWith_isShrDropVal_of_tp expandRefMut loanOf tps θ hnb v₀ h.1,
        substGValWith_isShrDropVal_of_tp expandRefMut loanOf tps θ hnb v₁ h.2]
  | .loanShr _ _, h | .loanMut _ _, h | .borrowMut _ _, h | .resBorrowMut _ _, h => by cases h

theorem substGValWith_isShrDropVal (expandRefMut : Bool)
    (loanOf : LLBCSharp.SymId → LLBC.Loan) {tps : List TyParamDecl} {fnRegs : List LLBC.RegionVar}
    {θ : TySubst} (hval : ValidTySubst tps fnRegs θ) {v : GVal}
    (h : v.isShrDropVal tps = true) :
    (substGValWith expandRefMut loanOf θ v).isShrDropVal = true :=
  substGValWith_isShrDropVal_of_tp expandRefMut loanOf tps θ
    (fun _ => substGTySym_hasBorrows_false_of_hasBorrowsOf_false hval) v h

theorem substGStateWith_containsLoanShr_of_hasLiveLoanShr (expandRefMut : Bool)
    (loanOf : LLBCSharp.SymId → LLBC.Loan) (tps : List TyParamDecl) (θ : TySubst)
    {Ω : GState} {ℓ : LLBC.Loan} (h : Ω.hasLiveLoanShr ℓ = true) :
    (substGStateWith expandRefMut loanOf tps θ Ω).containsLoanShr ℓ := by
  simp only [GState.hasLiveLoanShr, Bool.or_eq_true, List.any_eq_true] at h
  rcases h with ⟨id, _, hlook_ln⟩ | ⟨B, hB, hB_ln⟩
  · cases hl : Ω.lookupIdent? id with
    | none => rw [hl] at hlook_ln; cases hlook_ln
    | some w =>
      rw [hl] at hlook_ln
      refine Or.inl ⟨id, substGValWith expandRefMut loanOf θ w, ?_, ?_⟩
      · change (substGStateWith expandRefMut loanOf tps θ Ω) id = _
        rw [substGStateWith_lookupIdent?, hl]; rfl
      · rwa [substGValWith_containsLoanShr_eq]
  · simp only [Bool.and_eq_true, Bool.not_eq_true'] at hB_ln
    have hner : B.isErased tps θ = false := by simp [GRegionAbs.isErased, hB_ln.1]
    let keptIds := (Ω.abs.filter (fun C => !C.isErased tps θ)).map GRegionAbs.absId
    cases hsubB : substGRegionAbsWith? expandRefMut loanOf tps θ keptIds B with
    | none =>
      dsimp only [substGRegionAbsWith?] at hsubB; simp [hner] at hsubB
    | some Bc =>
      refine Or.inr ⟨Bc, List.mem_filterMap.mpr ⟨B, hB, hsubB⟩, ?_⟩
      dsimp only [substGRegionAbsWith?] at hsubB
      simp only [hner, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hsubB
      subst hsubB
      dsimp only [GRegionAbs.containsLoanShr] at hB_ln
      obtain ⟨vg, hvg, hvg_ln⟩ := List.any_eq_true.mp hB_ln.2
      dsimp only [LLBCSharp.RegionAbs.containsLoanShr]
      rw [List.any_eq_true]
      refine ⟨substGValWith expandRefMut loanOf θ vg, ?_, ?_⟩
      · exact List.mem_append_left _ (List.mem_map_of_mem hvg)
      · rwa [substGValWith_containsLoanShr_eq]

end LeanDev.LLBCSharp.Generic



