import LeanDev.LLBCSharp.Generic.SubstCore

/-!
# Substitution Preservation for `ToAbsGen`, `MergeAbsGen`, `ProjInputGen`, & `GInstSig` (`Generic/SubstInstSig.lean`)

Proves substitution preservation from `Generic/BorrowCheck.lean` into concrete `LLBCSharp` judgments:
1. `toAbsGen_substWith` / `toAbsGen_subst`: `ToAbsGen` → `LLBCSharp.ToAbs`
2. `mergeAbsGen_substWith` / `mergeAbsGen_subst`: `MergeAbsGen` → `LLBCSharp.MergeAbs`
3. `projInputGen_substWith` / `projInputsGen_substWith`: `ProjInputGen` / `ProjInputsGen` →
   concrete `ProjInput` / `ProjInputs` and `ProjInputNested` / `ProjInputsNested`
4. `gInstSig_substWith` / `gInstSig_subst`: `GInstSig` → `LLBCSharp.InstSig` (covering both
   flat `InstSig.mk` and 2-level nested `InstSig.mkNested` calls such as `guard_deref_mut`).
-/

namespace LeanDev.LLBCSharp.Generic

open LeanDev.LLBCSharp

/-! ## Section 1: Pure Coherence Helpers -/

section PureHelpers

/-- Flat instantiation guard for a concrete type substituting a borrow-bearing `.tvar`
    (scoped under `SubstInstSig` to avoid colliding with `SubstInitFinal`). -/
def SubstInstSig.flatTvarShapeOk (expandRefMut : Bool) (τ : LLBCSharp.Ty) : Bool :=
  !τ.hasBorrows || τ.isSymProjHead ||
  (expandRefMut && match τ with | .refMut _ τ_in => !τ_in.hasBorrows | _ => false)

open SubstInstSig

namespace SubstInstSig

theorem dedupAbsIdsAux_loop_eq (acc xs : List LLBCSharp.AbsId) :
    acc.reverse ++ LLBCSharp.dedupAbsIdsAux acc xs =
      List.eraseDupsBy.loop (· == ·) xs acc := by
  induction xs generalizing acc with
  | nil => simp [LLBCSharp.dedupAbsIdsAux, List.eraseDupsBy.loop]
  | cons a rest ih =>
    simp only [LLBCSharp.dedupAbsIdsAux, List.eraseDupsBy.loop]
    by_cases hmem : a ∈ acc
    · have h1 : acc.contains a = true := List.contains_iff_mem.mpr hmem
      have hany : acc.any (fun b => a == b) = true :=
        List.any_eq_true.mpr ⟨a, hmem, beq_self_eq_true a⟩
      simp only [h1, hany, ↓reduceIte]
      exact ih acc
    · have h1 : acc.contains a = false := Bool.eq_false_iff.mpr fun h => hmem (List.contains_iff_mem.mp h)
      have hany : acc.any (fun b => a == b) = false :=
        Bool.eq_false_iff.mpr fun h => by
          obtain ⟨b, hb, hab⟩ := List.any_eq_true.mp h
          exact hmem ((beq_iff_eq.mp hab) ▸ hb)
      simp only [h1, hany, Bool.false_eq_true, ↓reduceIte]
      simpa [List.reverse_cons, List.append_assoc] using ih (a :: acc)

theorem dedupAbsIdsAux_nil_eq_eraseDups (xs : List LLBCSharp.AbsId) :
    LLBCSharp.dedupAbsIdsAux [] xs = xs.eraseDups :=
  dedupAbsIdsAux_loop_eq [] xs

theorem eraseDups_filter_comm {α : Type _} [BEq α] [LawfulBEq α] (p : α → Bool) (xs : List α) :
    xs.eraseDups.filter p = (xs.filter p).eraseDups := by
  have hloop : ∀ acc : List α,
      (List.eraseDupsBy.loop (· == ·) xs acc).filter p =
        List.eraseDupsBy.loop (· == ·) (xs.filter p) (acc.filter p) := by
    intro acc
    induction xs generalizing acc with
    | nil => simp [List.eraseDupsBy.loop, List.filter_reverse]
    | cons a rest ih =>
      cases hp : p a
      · simp only [List.filter_cons, hp, Bool.false_eq_true, ↓reduceIte, List.eraseDupsBy.loop]
        by_cases hany : acc.any (fun b => a == b) = true
        · simp only [hany]; exact ih acc
        · have hf : acc.any (fun b => a == b) = false := Bool.eq_false_iff.mpr hany
          simp only [hf]
          simpa [hp] using ih (a :: acc)
      · simp only [List.filter_cons, hp, ↓reduceIte, List.eraseDupsBy.loop]
        have hany_eq : (acc.filter p).any (fun x => a == x) = acc.any (fun x => a == x) := by
          apply Bool.eq_iff_iff.mpr
          simp only [List.any_eq_true, List.mem_filter, beq_iff_eq]
          constructor
          · intro ⟨y, ⟨hy, _⟩, hy_eq⟩; exact ⟨y, hy, hy_eq⟩
          · intro ⟨y, hy, hy_eq⟩; exact ⟨y, ⟨hy, by subst hy_eq; exact hp⟩, hy_eq⟩
        by_cases hany : acc.any (fun x => a == x) = true
        · simp only [hany, hany_eq]; exact ih acc
        · have hf : acc.any (fun x => a == x) = false := Bool.eq_false_iff.mpr hany
          have hf' : (acc.filter p).any (fun x => a == x) = false := hany_eq.trans hf
          simp only [hf, hf']
          simpa [hp] using ih (a :: acc)
  exact hloop []

theorem distinctRegions_of_allRegions_singleton {τ : LLBCSharp.Ty} {r : LLBC.RegionVar}
    (h : τ.allRegions = [r]) : τ.distinctRegions = [r] := by
  simp [LLBCSharp.Ty.distinctRegions, h]; rfl

theorem filterMap_substGRegionAbsWith_mem_absId (expandRefMut : Bool)
    (loanOf : LLBCSharp.SymId → LLBC.Loan) (tps : List TyParamDecl) (θ : TySubst)
    (keptIds : List LLBCSharp.AbsId) {As : List GRegionAbs} {aid : LLBCSharp.AbsId}
    (hmem : aid ∈ (As.filterMap (substGRegionAbsWith? expandRefMut loanOf tps θ keptIds)).map
      LLBCSharp.RegionAbs.absId) :
    aid ∈ As.map GRegionAbs.absId := by
  simp only [List.mem_map, List.mem_filterMap] at hmem ⊢
  obtain ⟨A', ⟨A, hA, hsub⟩, rfl⟩ := hmem
  refine ⟨A, hA, ?_⟩
  unfold substGRegionAbsWith? at hsub
  split at hsub <;> cases hsub; rfl

theorem filterMap_substGRegionAbsWith_no_projs (expandRefMut : Bool)
    (loanOf : LLBCSharp.SymId → LLBC.Loan) (tps : List TyParamDecl) (θ : TySubst)
    (keptIds : List LLBCSharp.AbsId) {As : List GRegionAbs}
    (hno : ∀ A ∈ As, A.projs = []) :
    (As.filterMap (substGRegionAbsWith? expandRefMut loanOf tps θ keptIds)).flatMap
      LLBCSharp.RegionAbs.projs = [] := by
  rw [List.eq_nil_iff_forall_not_mem]
  intro p hp
  simp only [List.mem_flatMap, List.mem_filterMap] at hp
  obtain ⟨A', ⟨A, hA, hsub⟩, hpA⟩ := hp
  have hp0 := hno A hA
  unfold substGRegionAbsWith? at hsub
  split at hsub <;> cases hsub
  simp [hp0] at hpA

theorem filterMap_substGRegionAbsWith_flatMap_vals (expandRefMut : Bool)
    (loanOf : LLBCSharp.SymId → LLBC.Loan) (tps : List TyParamDecl) (θ : TySubst)
    (keptIds : List LLBCSharp.AbsId) {As : List GRegionAbs}
    (hkeep : ∀ A ∈ As, A.isImplicit = false ∧ A.projs = []) :
    (As.filterMap (substGRegionAbsWith? expandRefMut loanOf tps θ keptIds)).flatMap
      LLBCSharp.RegionAbs.vals =
      (As.flatMap GRegionAbs.vals).map (substGValWith expandRefMut loanOf θ) := by
  induction As with
  | nil => rfl
  | cons A As ih =>
    have hA := hkeep A List.mem_cons_self
    have hrest := ih (fun B hB => hkeep B (List.mem_cons_of_mem _ hB))
    have hsub : substGRegionAbsWith? expandRefMut loanOf tps θ keptIds A =
        some
          { absId := A.absId
            regions := A.regions.flatMap (mapRegion tps θ)
            vals := A.vals.map (substGValWith expandRefMut loanOf θ)
            projs := []
            waitsOn := A.waitsOn.filter (keptIds.contains ·)
            edgeOutTys := (A.edgeOutIds.filter (keptIds.contains ·)).map (·, [])
            noPureShr := A.noPureShr } := by
      unfold substGRegionAbsWith? GRegionAbs.isErased; simp [hA.1, hA.2]
    rw [List.filterMap_cons, hsub, List.flatMap_cons, hrest, List.flatMap_cons, List.map_append]

theorem toAbsGen_noBorBot_flat (tps : List TyParamDecl) {v : GVal} {As : List GRegionAbs}
    (h : ToAbsGen tps v As) (hno : v.hasNoBorrowsOrBotGen = true) :
    ∀ A ∈ As, A.isImplicit = false ∧ A.projs = [] := by
  induction h with
  | empty _ => intro _ hmem; cases hmem
  | plain _ _ _ => intro A hmem; simp only [List.mem_singleton] at hmem; subst hmem; exact ⟨rfl, rfl⟩
  | sumLeft _ ih | sumRight _ ih => exact ih hno
  | pair _ _ _ ih₀ ih₁ =>
    simp only [GVal.hasNoBorrowsOrBotGen, Bool.and_eq_true] at hno
    intro A hmem
    rcases List.mem_append.mp hmem with h0 | h1
    · exact ih₀ hno.1 A h0
    · exact ih₁ hno.2 A h1
  | sharedBorrow _ _ _ _ | sharedLoan _ _ _ _ | mutLoan _ _ _ _ =>
    intro A hmem; simp only [List.mem_singleton] at hmem; subst hmem; exact ⟨rfl, rfl⟩
  | mutBorrow _ _ _ _ _ _ _ => cases hno
  | symB _ _ _ _ _ _ _ _ => cases hno

theorem substGValWith_hasNoLoansOrBorrows_of_hasNoBorrowsOrBot (expandRefMut : Bool)
    (loanOf : LLBCSharp.SymId → LLBC.Loan) (θ : TySubst) :
    ∀ (v : GVal), v.hasNoBorrowsOrBotGen = true →
      (substGValWith expandRefMut loanOf θ v).hasNoBorrowsOrBot = true ∧
      (substGValWith expandRefMut loanOf θ v).ty = substGTySym θ v.ty
  | .lit l, _ => by cases l <;> exact ⟨rfl, rfl⟩
  | .unit, _ | .loanMut _ _, _ | .sym _ _, _ => ⟨rfl, rfl⟩
  | .left v _, h => by
    obtain ⟨h1, h2⟩ := substGValWith_hasNoLoansOrBorrows_of_hasNoBorrowsOrBot expandRefMut loanOf θ v h
    exact ⟨h1, by simp [substGValWith, LLBCSharp.Val.ty, GVal.ty, h2, substGTySym_sum]⟩
  | .right _ v, h => by
    obtain ⟨h1, h2⟩ := substGValWith_hasNoLoansOrBorrows_of_hasNoBorrowsOrBot expandRefMut loanOf θ v h
    exact ⟨h1, by simp [substGValWith, LLBCSharp.Val.ty, GVal.ty, h2, substGTySym_sum]⟩
  | .loanShr _ v, h =>
    substGValWith_hasNoLoansOrBorrows_of_hasNoBorrowsOrBot expandRefMut loanOf θ v h
  | .pair v₀ v₁, h => by
    simp only [GVal.hasNoBorrowsOrBotGen, Bool.and_eq_true] at h
    obtain ⟨h10, h20⟩ := substGValWith_hasNoLoansOrBorrows_of_hasNoBorrowsOrBot expandRefMut loanOf θ v₀ h.1
    obtain ⟨h11, h21⟩ := substGValWith_hasNoLoansOrBorrows_of_hasNoBorrowsOrBot expandRefMut loanOf θ v₁ h.2
    exact ⟨by simp [substGValWith, LLBCSharp.Val.hasNoBorrowsOrBot, h10, h11],
      by simp [substGValWith, LLBCSharp.Val.ty, GVal.ty, h20, h21, substGTySym_pair]⟩
  | .bot _, h | .borrowMut _ _, h | .borrowShr _ _, h | .resBorrowMut _ _, h
  | .symB _ _, h | .ignored _, h => by cases h

theorem flatMutGen_eq_flatMutOf (tps : List TyParamDecl) :
    ∀ τ : GTy, τ.flatMutGen tps = τ.flatMutOf tps
  | .bool | .int | .unit | .rawPtr _ | .refMut _ _ | .unsafeCell _ | .adt _ | .tvar _ => rfl
  | .pair τ₀ τ₁ => by simp [GTy.flatMutGen, GTy.flatMutOf, flatMutGen_eq_flatMutOf tps τ₀, flatMutGen_eq_flatMutOf tps τ₁]
  | .sum τ₀ τ₁ => by simp [GTy.flatMutGen, GTy.flatMutOf, flatMutGen_eq_flatMutOf tps τ₀, flatMutGen_eq_flatMutOf tps τ₁]
  | .ref _ τ => by simp [GTy.flatMutGen, GTy.flatMutOf, flatMutGen_eq_flatMutOf tps τ]

theorem hasTopRefGen_eq_hasTopRefOf (tps : List TyParamDecl) :
    ∀ τ : GTy, τ.hasTopRefGen tps = τ.hasTopRefOf tps
  | .bool | .int | .unit | .rawPtr _ | .ref _ _ | .refMut _ _ | .unsafeCell _ | .adt _ | .tvar _ => rfl
  | .pair τ₀ τ₁ => by simp [GTy.hasTopRefGen, GTy.hasTopRefOf, hasTopRefGen_eq_hasTopRefOf tps τ₀, hasTopRefGen_eq_hasTopRefOf tps τ₁]
  | .sum τ₀ τ₁ => by simp [GTy.hasTopRefGen, GTy.hasTopRefOf, hasTopRefGen_eq_hasTopRefOf tps τ₀, hasTopRefGen_eq_hasTopRefOf tps τ₁]

theorem noRefInRefGen_eq_noRefInRefOf (tps : List TyParamDecl) :
    ∀ τ : GTy, τ.noRefInRefGen tps = τ.noRefInRefOf tps
  | .bool | .int | .unit | .rawPtr _ | .adt _ | .tvar _ => rfl
  | .pair τ₀ τ₁ => by simp [GTy.noRefInRefGen, GTy.noRefInRefOf, noRefInRefGen_eq_noRefInRefOf tps τ₀, noRefInRefGen_eq_noRefInRefOf tps τ₁]
  | .sum τ₀ τ₁ => by simp [GTy.noRefInRefGen, GTy.noRefInRefOf, noRefInRefGen_eq_noRefInRefOf tps τ₀, noRefInRefGen_eq_noRefInRefOf tps τ₁]
  | .ref _ τ => by simp [GTy.noRefInRefGen, GTy.noRefInRefOf, hasTopRefGen_eq_hasTopRefOf tps τ, noRefInRefGen_eq_noRefInRefOf tps τ]
  | .refMut _ τ => by simp [GTy.noRefInRefGen, GTy.noRefInRefOf, noRefInRefGen_eq_noRefInRefOf tps τ]
  | .unsafeCell τ => by simp [GTy.noRefInRefGen, GTy.noRefInRefOf, noRefInRefGen_eq_noRefInRefOf tps τ]

theorem substGTySym_flatMut_of_flatMutGen {tps : List TyParamDecl} {fnRegs : List LLBC.RegionVar}
    {θ : TySubst} (hval : ValidTySubst tps fnRegs θ) {τ : GTy} (h : τ.flatMutGen tps = true) :
    (substGTySym θ τ).flatMut = true :=
  substGTySym_flatMut hval (flatMutGen_eq_flatMutOf tps τ ▸ h)

theorem substGTySym_noRefInRef_of_noRefInRefGen {tps : List TyParamDecl} {fnRegs : List LLBC.RegionVar}
    {θ : TySubst} (hval : ValidTySubst tps fnRegs θ) {τ : GTy} (h : τ.noRefInRefGen tps = true) :
    (substGTySym θ τ).noRefInRef = true :=
  substGTySym_noRefInRef hval (noRefInRefGen_eq_noRefInRefOf tps τ ▸ h)

mutual
theorem substGTyList_hasBorrows_false_of_hasBorrowsOf_false {tps : List TyParamDecl}
    {fnRegs : List LLBC.RegionVar} {θ : TySubst} (hval : ValidTySubst tps fnRegs θ) :
    ∀ (l : GTyList), l.hasBorrowsOf tps = false → LLBC.TyList.hasBorrows (substGTyList θ l) = false
  | .nil, _ => rfl
  | .cons hd tl, h => by
    simp only [GTyList.hasBorrowsOf, Bool.or_eq_false_iff] at h
    have hhd := substGTySym_hasBorrows_false_of_hasBorrowsOf_false hval h.1
    rw [substGTySym, LLBCSharp.toSymbolicTy_hasBorrows] at hhd
    simp [substGTyList, LLBC.TyList.hasBorrows, hhd,
      substGTyList_hasBorrows_false_of_hasBorrowsOf_false hval tl h.2]
end

theorem substGTySym_isFlatSymForget {tps : List TyParamDecl} {fnRegs : List LLBC.RegionVar}
    {θ : TySubst} (hval : ValidTySubst tps fnRegs θ) :
    ∀ {τ : GTy}, τ.isFlatSymForgetGen tps = true → (substGTySym θ τ).isFlatSymForget = true
  | .bool, _ | .int, _ | .unit, _ | .rawPtr _, _ | .ref _ _, _ | .refMut _ _, _ => rfl
  | .unsafeCell _, h => by cases h
  | .pair τ₀ τ₁, h => by
    simp only [GTy.isFlatSymForgetGen, Bool.and_eq_true] at h
    simp [substGTySym_pair, LLBCSharp.Ty.isFlatSymForget,
      substGTySym_isFlatSymForget hval h.1, substGTySym_isFlatSymForget hval h.2]
  | .sum τ₀ τ₁, h => by
    simp only [GTy.isFlatSymForgetGen, Bool.and_eq_true] at h
    simp [substGTySym_sum, LLBCSharp.Ty.isFlatSymForget,
      substGTySym_isFlatSymForget hval h.1, substGTySym_isFlatSymForget hval h.2]
  | .adt s, h => by
    cases s with
    | mk nm args szm1 m fr se sy cp rs bms =>
      simp only [GTy.isFlatSymForgetGen, GAdtSpec.typeArgs, Bool.not_eq_true'] at h
      simp only [substGTySym, substGTy, LLBCSharp.toSymbolicTy, LLBCSharp.Ty.isFlatSymForget,
        substGAdtSpec, LLBC.AdtSpec.typeArgs]
      simpa using substGTyList_hasBorrows_false_of_hasBorrowsOf_false hval args h
  | .tvar α, h => by
    dsimp only [GTy.isFlatSymForgetGen] at h
    cases hf : tps.find? (·.id == α) with
    | none => rw [hf] at h; cases h
    | some tp =>
      have heq : tp.id = α := beq_iff_eq.mp (List.find?_some (p := fun tp : TyParamDecl => tp.id == α) hf)
      rw [← heq]
      exact (hval tp (List.mem_of_find?_eq_some hf)).2.2.1

theorem mapRegion_of_tvar {tps : List TyParamDecl} {θ : TySubst}
    (himp_uniq : ∀ tp ∈ tps, ∀ tp' ∈ tps, tp'.id ≠ tp.id →
      tp.implicitRegion.isSome → tp'.implicitRegion ≠ tp.implicitRegion)
    {tp : TyParamDecl} {r_tp : LLBC.RegionVar}
    (htp : tp ∈ tps) (hreg : tp.implicitRegion = some r_tp) :
    mapRegion tps θ r_tp = (substGTySym θ (.tvar tp.id)).allRegions := by
  unfold mapRegion
  cases hfind : tps.find? (fun tp' => tp'.implicitRegion == some r_tp) with
  | none =>
    exfalso
    have hne := List.find?_eq_none.mp hfind tp htp
    simp [hreg] at hne
  | some tp' =>
    dsimp only
    have htp' := List.mem_of_find?_eq_some hfind
    have hreg' : tp'.implicitRegion = some r_tp :=
      beq_iff_eq.mp (List.find?_some (p := fun tp' : TyParamDecl => tp'.implicitRegion == some r_tp) hfind)
    by_cases hid : tp'.id = tp.id
    · rw [hid]
    · exfalso
      exact himp_uniq tp htp tp' htp' hid (by simp [hreg]) (by rw [hreg', hreg])

theorem mapRegion_of_not_imp {tps : List TyParamDecl} {θ : TySubst}
    {r : LLBC.RegionVar} (hno : ∀ tp ∈ tps, tp.implicitRegion ≠ some r) :
    mapRegion tps θ r = [r] := by
  unfold mapRegion
  cases hfind : tps.find? (fun tp => tp.implicitRegion == some r) with
  | none => rfl
  | some tp =>
    exfalso
    exact hno tp (List.mem_of_find?_eq_some hfind)
      (beq_iff_eq.mp (List.find?_some (p := fun tp : TyParamDecl => tp.implicitRegion == some r) hfind))

theorem flatMap_mapRegion_of_no_imp {tps : List TyParamDecl} {θ : TySubst}
    {rs : List LLBC.RegionVar} (hno : ∀ r ∈ rs, ∀ tp ∈ tps, tp.implicitRegion ≠ some r) :
    rs.flatMap (mapRegion tps θ) = rs := by
  induction rs with
  | nil => rfl
  | cons r rs ih =>
    rw [List.flatMap_cons, mapRegion_of_not_imp (hno r List.mem_cons_self),
      ih (fun x hx => hno x (List.mem_cons_of_mem _ hx)), List.singleton_append]

theorem toSymbolicTy_allRegions_eq_llbc :
    ∀ τ : LLBC.Ty, (LLBCSharp.toSymbolicTy τ).allRegions = τ.allRegions
  | .bool | .int | .unit | .rawPtr _ => rfl
  | .pair τ₀ τ₁ => by
    simp [LLBCSharp.toSymbolicTy, LLBCSharp.Ty.allRegions, LLBC.Ty.allRegions,
      toSymbolicTy_allRegions_eq_llbc τ₀, toSymbolicTy_allRegions_eq_llbc τ₁]
  | .sum τ₀ τ₁ => by
    simp [LLBCSharp.toSymbolicTy, LLBCSharp.Ty.allRegions, LLBC.Ty.allRegions,
      toSymbolicTy_allRegions_eq_llbc τ₀, toSymbolicTy_allRegions_eq_llbc τ₁]
  | .ref _ τ => by
    simp [LLBCSharp.toSymbolicTy, LLBCSharp.Ty.allRegions, LLBC.Ty.allRegions,
      toSymbolicTy_allRegions_eq_llbc τ]
  | .refMut _ τ => by
    simp [LLBCSharp.toSymbolicTy, LLBCSharp.Ty.allRegions, LLBC.Ty.allRegions,
      toSymbolicTy_allRegions_eq_llbc τ]
  | .unsafeCell τ => toSymbolicTy_allRegions_eq_llbc τ
  | .adt _ => rfl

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

theorem mapRegion_length_le_one {tps : List TyParamDecl} {fnRegs : List LLBC.RegionVar}
    {θ : TySubst} (hval : ValidTySubst tps fnRegs θ) (r : LLBC.RegionVar) :
    (mapRegion tps θ r).length ≤ 1 := by
  unfold mapRegion
  cases hfind : tps.find? (fun tp => tp.implicitRegion == some r) with
  | none => simp
  | some tp => exact (hval tp (List.mem_of_find?_eq_some hfind)).2.2.2.2.1

mutual
theorem substGTyList_allRegions_eq_nil_of_hasBorrowsOf_false {tps : List TyParamDecl}
    {fnRegs : List LLBC.RegionVar} {θ : TySubst} (hval : ValidTySubst tps fnRegs θ) :
    ∀ (l : GTyList), l.hasBorrowsOf tps = false →
      (substGTyList θ l).allRegions = [] ∧ (l.allRegionsGen tps).flatMap (mapRegion tps θ) = []
  | .nil, _ => ⟨rfl, rfl⟩
  | .cons hd tl, h => by
    simp only [GTyList.hasBorrowsOf, Bool.or_eq_false_iff] at h
    have ⟨h1, h2⟩ := substGTySym_allRegions_eq_nil_of_hasBorrowsOf_false hval hd h.1
    have ⟨h3, h4⟩ := substGTyList_allRegions_eq_nil_of_hasBorrowsOf_false hval tl h.2
    rw [substGTySym, toSymbolicTy_allRegions_eq_llbc] at h1
    simp [substGTyList, LLBC.TyList.allRegions, GTyList.allRegionsGen, h1, h2, h3, h4]

theorem substGAdtSpec_allRegions_eq_nil_of_hasBorrowsOf_false {tps : List TyParamDecl}
    {fnRegs : List LLBC.RegionVar} {θ : TySubst} (hval : ValidTySubst tps fnRegs θ) :
    ∀ (s : GAdtSpec), s.hasBorrowsOf tps = false →
      (substGAdtSpec θ s).allRegions = [] ∧ (s.allRegionsGen tps).flatMap (mapRegion tps θ) = []
  | .mk nm args szm1 m fr se sy cp rs bms, h => by
    simp only [GAdtSpec.hasBorrowsOf, Bool.or_eq_false_iff, Bool.not_eq_false'] at h
    have hnil : rs = [] := List.isEmpty_iff.mp h.1
    have ⟨h1, h2⟩ := substGTyList_allRegions_eq_nil_of_hasBorrowsOf_false hval args h.2
    simp only [substGAdtSpec, LLBC.AdtSpec.allRegions_eq, LLBC.AdtSpec.regionArgs, LLBC.AdtSpec.typeArgs,
      GAdtSpec.allRegionsGen, hnil, h1, h2, List.nil_append, and_self]

theorem substGTySym_allRegions_eq_nil_of_hasBorrowsOf_false {tps : List TyParamDecl}
    {fnRegs : List LLBC.RegionVar} {θ : TySubst} (hval : ValidTySubst tps fnRegs θ) :
    ∀ (τ : GTy), τ.hasBorrowsOf tps = false →
      (substGTySym θ τ).allRegions = [] ∧ (τ.allRegionsGen tps).flatMap (mapRegion tps θ) = []
  | .bool, _ | .int, _ | .unit, _ | .rawPtr _, _ => ⟨rfl, rfl⟩
  | .pair τ₀ τ₁, h | .sum τ₀ τ₁, h => by
    simp only [GTy.hasBorrowsOf, Bool.or_eq_false_iff] at h
    have ⟨h1, h2⟩ := substGTySym_allRegions_eq_nil_of_hasBorrowsOf_false hval τ₀ h.1
    have ⟨h3, h4⟩ := substGTySym_allRegions_eq_nil_of_hasBorrowsOf_false hval τ₁ h.2
    simp [substGTySym_pair, substGTySym_sum, LLBCSharp.Ty.allRegions, GTy.allRegionsGen, h1, h2, h3, h4]
  | .ref _ _, h | .refMut _ _, h => by simp [GTy.hasBorrowsOf] at h
  | .unsafeCell τ, h => by
    have ⟨h1, h2⟩ := substGTySym_allRegions_eq_nil_of_hasBorrowsOf_false hval τ h
    simp [substGTySym_unsafeCell, LLBCSharp.Ty.allRegions, GTy.allRegionsGen, h1, h2]
  | .adt s, h => by
    have ⟨h1, h2⟩ := substGAdtSpec_allRegions_eq_nil_of_hasBorrowsOf_false hval s h
    simp only [substGTySym, substGTy, LLBCSharp.toSymbolicTy, LLBCSharp.Ty.allRegions,
      GTy.allRegionsGen]
    exact ⟨h1, h2⟩
  | .tvar α, h => by
    dsimp only [GTy.hasBorrowsOf] at h
    cases hf : tps.find? (·.id == α) with
    | none => rw [hf] at h; cases h
    | some tp =>
      rw [hf] at h
      simp only [Bool.not_eq_false'] at h
      have hmem := List.mem_of_find?_eq_some hf
      have heq : tp.id = α := beq_iff_eq.mp (List.find?_some (p := fun tp : TyParamDecl => tp.id == α) hf)
      subst heq
      have hb := (hval tp hmem).2.2.2.2.2.2.2.2.2.1 h
      have hnil := symTy_allRegions_eq_nil_of_hasBorrows_false _ hb
      simp [substGTySym, substGTy, GTy.allRegionsGen, hf, h, hnil]
end

mutual
theorem symBorrows_allRegions_list_mapped_nil {tps : List TyParamDecl}
    {fnRegs : List LLBC.RegionVar} {θ : TySubst} (hval : ValidTySubst tps fnRegs θ)
    (himp_uniq : ∀ tp ∈ tps, ∀ tp' ∈ tps, tp'.id ≠ tp.id →
      tp.implicitRegion.isSome → tp'.implicitRegion ≠ tp.implicitRegion) :
    ∀ (l : GTyList), (substGTyList θ l).hasBorrows = false →
      ∀ r ∈ l.allRegionsGen tps, mapRegion tps θ r = []
  | .nil, _, _, hr => by cases hr
  | .cons hd tl, hl, r, hr => by
    simp only [substGTyList, LLBC.TyList.hasBorrows, Bool.or_eq_false_iff] at hl
    simp only [GTyList.allRegionsGen, List.mem_append] at hr
    rcases hr with h0 | h1
    · exact symBorrows_allRegions_all_mapped_nil hval himp_uniq hd
        (by simpa [substGTySym, LLBCSharp.toSymbolicTy_hasBorrows] using hl.1) r h0
    · exact symBorrows_allRegions_list_mapped_nil hval himp_uniq tl hl.2 r h1

theorem symBorrows_allRegions_all_mapped_nil {tps : List TyParamDecl}
    {fnRegs : List LLBC.RegionVar} {θ : TySubst} (hval : ValidTySubst tps fnRegs θ)
    (himp_uniq : ∀ tp ∈ tps, ∀ tp' ∈ tps, tp'.id ≠ tp.id →
      tp.implicitRegion.isSome → tp'.implicitRegion ≠ tp.implicitRegion) :
    ∀ (τ : GTy), (substGTySym θ τ).hasBorrows = false →
      ∀ r ∈ τ.allRegionsGen tps, mapRegion tps θ r = []
  | .bool, _, _, hr | .int, _, _, hr | .unit, _, _, hr | .rawPtr _, _, _, hr => by cases hr
  | .pair τ₀ τ₁, hb, r, hr | .sum τ₀ τ₁, hb, r, hr => by
    simp only [substGTySym_pair, substGTySym_sum, LLBCSharp.Ty.hasBorrows, Bool.or_eq_false_iff] at hb
    simp only [GTy.allRegionsGen, List.mem_append] at hr
    rcases hr with hr0 | hr1
    · exact symBorrows_allRegions_all_mapped_nil hval himp_uniq τ₀ hb.1 r hr0
    · exact symBorrows_allRegions_all_mapped_nil hval himp_uniq τ₁ hb.2 r hr1
  | .ref _ _, hb, _, _ | .refMut _ _, hb, _, _ => by simp [LLBCSharp.Ty.hasBorrows] at hb
  | .unsafeCell τ, hb, r, hr => symBorrows_allRegions_all_mapped_nil hval himp_uniq τ hb r hr
  | .adt s, hb, r, hr => by
    cases s with
    | mk nm args szm1 m fr se sy cp rs bms =>
      simp only [substGTySym, substGTy, LLBCSharp.toSymbolicTy, LLBCSharp.Ty.hasBorrows,
        substGAdtSpec, LLBC.AdtSpec.hasBorrows_eq, LLBC.AdtSpec.regionArgs, LLBC.AdtSpec.typeArgs,
        Bool.or_eq_false_iff, Bool.not_eq_false'] at hb
      simp only [GTy.allRegionsGen, GAdtSpec.allRegionsGen, List.mem_append] at hr
      rcases hr with hr0 | hr1
      · cases hrs : rs with
        | nil => simp [hrs] at hr0
        | cons r0 rs0 => simp [hrs] at hb
      · exact symBorrows_allRegions_list_mapped_nil hval himp_uniq args hb.2 r hr1
  | .tvar α, hb, r, hr => by
    dsimp only [GTy.allRegionsGen] at hr
    cases hf : tps.find? (·.id == α) with
    | none => rw [hf] at hr; cases hr
    | some tp =>
      rw [hf] at hr
      have hmem := List.mem_of_find?_eq_some hf
      have heq : tp.id = α := beq_iff_eq.mp (List.find?_some (p := fun tp : TyParamDecl => tp.id == α) hf)
      subst heq
      cases hnb : tp.noBorrows
      · simp [hnb] at hr
        cases himp_tp : tp.implicitRegion with
        | none => rw [himp_tp] at hr; cases hr
        | some r_tp =>
          rw [himp_tp] at hr
          simp only [List.mem_singleton] at hr; subst hr
          rw [mapRegion_of_tvar himp_uniq hmem himp_tp]
          exact symTy_allRegions_eq_nil_of_hasBorrows_false _ hb
      · simp [hnb] at hr
end

theorem filterMap_projBorrows_of_regions (tps : List TyParamDecl) {fnRegs : List LLBC.RegionVar}
    {θ : TySubst} (hval : ValidTySubst tps fnRegs θ) (σ : LLBCSharp.SymId) (τ : GTy)
    (rs : List LLBC.RegionVar) :
    (rs.map (fun r => GAbsProj.projBorrows σ τ [r])).filterMap (substGAbsProj? tps θ) =
      (rs.flatMap (mapRegion tps θ)).map (fun r => LLBCSharp.AbsProj.projBorrows σ (substGTySym θ τ) [r]) := by
  induction rs with
  | nil => rfl
  | cons r rs ih =>
    rw [List.map_cons, List.filterMap_cons, List.flatMap_cons, ih]
    have hlen := mapRegion_length_le_one hval r
    cases hm : mapRegion tps θ r with
    | nil => simp [substGAbsProj?, hm]
    | cons c cs =>
      rw [hm] at hlen
      have hcs : cs = [] := List.eq_nil_of_length_eq_zero (by simp only [List.length_cons] at hlen; omega)
      subst hcs
      simp [substGAbsProj?, hm]

theorem flatMutGen_allRegions_subst {tps : List TyParamDecl} {fnRegs : List LLBC.RegionVar}
    {θ : TySubst} (hval : ValidTySubst tps fnRegs θ)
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
    have ⟨h1, h2⟩ := substGTySym_allRegions_eq_nil_of_hasBorrowsOf_false hval τ hflat
    simp [substGTySym_refMut, LLBCSharp.Ty.allRegions, GTy.allRegionsGen,
      mapRegion_of_not_imp (hexp ρ (Or.inl rfl)), h1, h2]
  | unsafeCell τ _ =>
    simp only [GTy.flatMutGen, Bool.not_eq_true'] at hflat
    have ⟨h1, h2⟩ := substGTySym_allRegions_eq_nil_of_hasBorrowsOf_false hval τ hflat
    simp [substGTySym_unsafeCell, LLBCSharp.Ty.allRegions, GTy.allRegionsGen, h1, h2]
  | adt s =>
    cases s with
    | mk nm args szm1 m fr se sy cp rs bms =>
      simp only [GTy.flatMutGen, GAdtSpec.typeArgs, Bool.not_eq_true'] at hflat
      simp only [GTy.allExplicitRegions, GAdtSpec.allExplicitRegions, List.mem_append] at hexp
      have ⟨h1, h2⟩ := substGTyList_allRegions_eq_nil_of_hasBorrowsOf_false hval args hflat
      have hrs : rs.flatMap (mapRegion tps θ) = rs :=
        flatMap_mapRegion_of_no_imp (fun r hr => hexp r (Or.inl hr))
      simp [substGTySym, substGTy, LLBCSharp.toSymbolicTy, LLBCSharp.Ty.allRegions,
        substGAdtSpec, LLBC.AdtSpec.allRegions, GTy.allRegionsGen, GAdtSpec.allRegionsGen, hrs, h1, h2]
  | tvar α =>
    dsimp only [GTy.flatMutGen] at hflat
    cases hf : tps.find? (·.id == α) with
    | none => rw [hf] at hflat; cases hflat
    | some tp =>
      have hmem := List.mem_of_find?_eq_some hf
      have heq : tp.id = α := beq_iff_eq.mp (List.find?_some (p := fun tp : TyParamDecl => tp.id == α) hf)
      subst heq
      cases hnb : tp.noBorrows
      · obtain ⟨r_tp, hr_tp⟩ := himp tp hmem hnb
        simp [GTy.allRegionsGen, hf, hnb, hr_tp, mapRegion_of_tvar himp_uniq hmem hr_tp]
      · simp [GTy.allRegionsGen, hf, hnb]
        exact symTy_allRegions_eq_nil_of_hasBorrows_false _ ((hval tp hmem).2.2.2.2.2.2.2.2.2.1 hnb)

theorem filter_filter_comm {α : Type _} (p q : α → Bool) :
    ∀ xs : List α, (xs.filter p).filter q = (xs.filter q).filter p
  | [] => rfl
  | x :: xs => by
    cases hp : p x <;> cases hq : q x <;>
      simp [hp, hq, filter_filter_comm p q xs]

theorem eraseDups_flatMap_mapRegion_eq {tps : List TyParamDecl}
    {fnRegs : List LLBC.RegionVar} {θ : TySubst} (hval : ValidTySubst tps fnRegs θ)
    (rs : List LLBC.RegionVar)
    (hdisj : ∀ r₁ ∈ rs, ∀ r₂ ∈ rs, r₁ ≠ r₂ → ∀ c ∈ mapRegion tps θ r₁, c ∉ mapRegion tps θ r₂) :
    rs.eraseDups.flatMap (mapRegion tps θ) = (rs.flatMap (mapRegion tps θ)).eraseDups := by
  have hrev : ∀ acc : List LLBC.RegionVar,
      acc.reverse.flatMap (mapRegion tps θ) = (acc.flatMap (mapRegion tps θ)).reverse := by
    intro acc
    induction acc with
    | nil => rfl
    | cons a as ih =>
      have hlen := mapRegion_length_le_one hval a
      have ha_rev : (mapRegion tps θ a).reverse = mapRegion tps θ a := by
        cases hm : mapRegion tps θ a with
        | nil => rfl
        | cons x xs =>
          rw [hm] at hlen
          have hxs : xs = [] := List.eq_nil_of_length_eq_zero (by simp only [List.length_cons] at hlen; omega)
          subst hxs; rfl
      rw [List.reverse_cons, List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil,
        List.flatMap_cons, List.reverse_append, ih, ha_rev]
  have hloop : ∀ (xs acc : List LLBC.RegionVar),
      (∀ r₁ ∈ xs ++ acc, ∀ r₂ ∈ xs ++ acc, r₁ ≠ r₂ → ∀ c ∈ mapRegion tps θ r₁, c ∉ mapRegion tps θ r₂) →
      (List.eraseDupsBy.loop (· == ·) xs acc).flatMap (mapRegion tps θ) =
        List.eraseDupsBy.loop (· == ·) (xs.flatMap (mapRegion tps θ)) (acc.flatMap (mapRegion tps θ)) := by
    intro xs acc hsub
    induction xs generalizing acc with
    | nil => simp only [List.eraseDupsBy.loop, List.flatMap_nil]; exact hrev acc
    | cons a rest ih =>
      simp only [List.eraseDupsBy.loop, List.flatMap_cons]
      have hsub' : ∀ r₁ ∈ rest ++ acc, ∀ r₂ ∈ rest ++ acc, r₁ ≠ r₂ → ∀ c ∈ mapRegion tps θ r₁, c ∉ mapRegion tps θ r₂ :=
        fun r₁ hr₁ r₂ hr₂ => hsub r₁ (by rcases List.mem_append.mp hr₁ with h | h <;> simp [h])
          r₂ (by rcases List.mem_append.mp hr₂ with h | h <;> simp [h])
      have hsub_cons : ∀ r₁ ∈ rest ++ a :: acc, ∀ r₂ ∈ rest ++ a :: acc, r₁ ≠ r₂ → ∀ c ∈ mapRegion tps θ r₁, c ∉ mapRegion tps θ r₂ :=
        fun r₁ hr₁ r₂ hr₂ => hsub r₁
          (by rcases List.mem_append.mp hr₁ with h | h
              · exact List.mem_append_left _ (List.mem_cons_of_mem _ h)
              · rcases List.mem_cons.mp h with rfl | h
                · exact List.mem_append_left _ List.mem_cons_self
                · exact List.mem_append_right _ h)
          r₂
          (by rcases List.mem_append.mp hr₂ with h | h
              · exact List.mem_append_left _ (List.mem_cons_of_mem _ h)
              · rcases List.mem_cons.mp h with rfl | h
                · exact List.mem_append_left _ List.mem_cons_self
                · exact List.mem_append_right _ h)
      have hlen := mapRegion_length_le_one hval a
      cases hm : mapRegion tps θ a with
      | nil =>
        simp only [List.nil_append]
        by_cases hany : acc.any (fun x => a == x) = true
        · simp only [hany]; exact ih acc hsub'
        · have hf : acc.any (fun x => a == x) = false := Bool.eq_false_iff.mpr hany
          simp only [hf]
          simpa [List.flatMap_cons, hm] using ih (a :: acc) hsub_cons
      | cons c cs =>
        rw [hm] at hlen
        have hcs : cs = [] := List.eq_nil_of_length_eq_zero (by simp only [List.length_cons] at hlen; omega)
        subst hcs
        have hany_eq : (acc.flatMap (mapRegion tps θ)).any (fun x => c == x) = acc.any (fun x => a == x) := by
          apply Bool.eq_iff_iff.mpr
          simp only [List.any_eq_true, List.mem_flatMap, beq_iff_eq]
          constructor
          · intro ⟨x, ⟨b, hb, hx⟩, hcx⟩
            by_cases hab : a = b
            · exact ⟨b, hb, hab⟩
            · exact absurd hx (hsub a (by simp) b (by simp [hb]) hab x (by simp [hm, hcx]))
          · intro ⟨b, hb, hab⟩
            exact ⟨c, ⟨b, hb, by subst hab; simp [hm]⟩, rfl⟩
        simp only [List.singleton_append, List.eraseDupsBy.loop]
        by_cases hany : acc.any (fun x => a == x) = true
        · simp only [hany, hany_eq]; exact ih acc hsub'
        · have hf : acc.any (fun x => a == x) = false := Bool.eq_false_iff.mpr hany
          have hf' : (acc.flatMap (mapRegion tps θ)).any (fun x => c == x) = false := hany_eq.trans hf
          simp only [hf, hf']
          simpa [List.flatMap_cons, hm] using ih (a :: acc) hsub_cons
  exact hloop rs [] (by simpa using hdisj)


theorem mapRegion_disjoint_of_scoped {tps : List TyParamDecl} {fnRegs : List LLBC.RegionVar}
    {θ : TySubst} (hval : ValidTySubst tps fnRegs θ)
    (himp_fn : ∀ tp ∈ tps, ∀ r_tp, tp.implicitRegion = some r_tp → r_tp ∉ fnRegs)
    (himp_uniq : ∀ tp ∈ tps, ∀ tp' ∈ tps, tp'.id ≠ tp.id →
      tp.implicitRegion.isSome → tp'.implicitRegion ≠ tp.implicitRegion)
    (htp_uniq : ∀ tp₁ ∈ tps, ∀ tp₂ ∈ tps, tp₁.id = tp₂.id → tp₁.implicitRegion = tp₂.implicitRegion)
    {rs : List LLBC.RegionVar}
    (hscoped : ∀ r ∈ rs, r ∈ fnRegs ∨ ∃ tp ∈ tps, tp.implicitRegion = some r) :
    ∀ r₁ ∈ rs, ∀ r₂ ∈ rs, r₁ ≠ r₂ → ∀ c ∈ mapRegion tps θ r₁, c ∉ mapRegion tps θ r₂ := by
  intro r₁ hr₁ r₂ hr₂ hne c hc₁ hc₂
  rcases hscoped r₁ hr₁ with hfn₁ | ⟨tp₁, htp₁, himp₁⟩
  · have hm₁ : mapRegion tps θ r₁ = [r₁] := mapRegion_of_not_imp (fun tp htp h => himp_fn tp htp r₁ h hfn₁)
    rw [hm₁, List.mem_singleton] at hc₁; subst hc₁
    rcases hscoped r₂ hr₂ with hfn₂ | ⟨tp₂, htp₂, himp₂⟩
    · have hm₂ : mapRegion tps θ r₂ = [r₂] := mapRegion_of_not_imp (fun tp htp h => himp_fn tp htp r₂ h hfn₂)
      rw [hm₂, List.mem_singleton] at hc₂; exact hne hc₂
    · rw [mapRegion_of_tvar himp_uniq htp₂ himp₂] at hc₂
      exact (hval tp₂ htp₂).2.2.2.2.2.2.2.2.2.2.1 c hc₂ hfn₁
  · rw [mapRegion_of_tvar himp_uniq htp₁ himp₁] at hc₁
    rcases hscoped r₂ hr₂ with hfn₂ | ⟨tp₂, htp₂, himp₂⟩
    · have hm₂ : mapRegion tps θ r₂ = [r₂] := mapRegion_of_not_imp (fun tp htp h => himp_fn tp htp r₂ h hfn₂)
      rw [hm₂, List.mem_singleton] at hc₂; subst hc₂
      exact (hval tp₁ htp₁).2.2.2.2.2.2.2.2.2.2.1 c hc₁ hfn₂
    · rw [mapRegion_of_tvar himp_uniq htp₂ himp₂] at hc₂
      have hne_id : tp₂.id ≠ tp₁.id := fun heq => hne (by
        have heq_imp := htp_uniq tp₂ htp₂ tp₁ htp₁ heq
        rw [himp₁, himp₂] at heq_imp
        exact (Option.some.inj heq_imp).symm)
      exact (hval tp₁ htp₁).2.2.2.2.2.2.2.2.2.2.2.1 tp₂ htp₂ hne_id c hc₁ hc₂


theorem filterMap_nonEmpty_of_flatMap_singleton {tps : List TyParamDecl}
    {fnRegs : List LLBC.RegionVar} {θ : TySubst} (hval : ValidTySubst tps fnRegs θ)
    {α : Type} (x : α) {ρ_c : LLBC.RegionVar} :
    ∀ (rs : List LLBC.RegionVar), rs.flatMap (mapRegion tps θ) = [ρ_c] →
      (rs.filterMap fun r => if !(mapRegion tps θ r).isEmpty then some x else none) = [x]
  | [], h => by simp at h
  | r :: rs, h => by
    rw [List.flatMap_cons] at h
    rw [List.filterMap_cons]
    cases hm : mapRegion tps θ r with
    | nil => simp only [hm, List.nil_append] at h ⊢; exact filterMap_nonEmpty_of_flatMap_singleton hval x rs h
    | cons c cs =>
      have hlen := mapRegion_length_le_one hval r
      rw [hm] at hlen
      have hcs : cs = [] := List.eq_nil_of_length_eq_zero (by simp only [List.length_cons] at hlen; omega)
      subst hcs
      rw [hm] at h
      simp only [List.singleton_append, List.cons.injEq] at h
      have hrest : rs.filterMap (fun r' => if !(mapRegion tps θ r').isEmpty then some x else none) = [] := by
        rw [List.eq_nil_iff_forall_not_mem]
        intro v hv; rw [List.mem_filterMap] at hv
        obtain ⟨r', hr', hv⟩ := hv
        have hem : mapRegion tps θ r' = [] := List.flatMap_eq_nil_iff.mp h.2 r' hr'
        simp [hem] at hv
      simp only [List.isEmpty_cons, Bool.not_false, ↓reduceIte, hrest]

end SubstInstSig
open SubstInstSig

end PureHelpers

open SubstInstSig

/-! ## Section 2: `ToAbsGen` → `LLBCSharp.ToAbs` -/

theorem toAbsGen_substWith (expandRefMut : Bool) (loanOf : LLBCSharp.SymId → LLBC.Loan)
    {tps : List TyParamDecl} {fnRegs : List LLBC.RegionVar} {θ : TySubst}
    (hval : ValidTySubst tps fnRegs θ)
    (himp : ∀ tp ∈ tps, tp.noBorrows = false → ∃ r_tp, tp.implicitRegion = some r_tp)
    (himp_fn : ∀ tp ∈ tps, ∀ r_tp, tp.implicitRegion = some r_tp → r_tp ∉ fnRegs)
    (himp_uniq : ∀ tp ∈ tps, ∀ tp' ∈ tps, tp'.id ≠ tp.id →
      tp.implicitRegion.isSome → tp'.implicitRegion ≠ tp.implicitRegion)
    (keptIds : List LLBCSharp.AbsId)
    {v : GVal} {As : List GRegionAbs} (h : ToAbsGen tps v As)
    (hexp : ∀ A ∈ As, ∀ σ τ r, GAbsProj.projBorrows σ τ [r] ∈ A.projs →
      ∀ r' ∈ τ.allExplicitRegions, r' ∈ fnRegs)
    (hdist : ∀ A ∈ As, ∀ σ τ r, GAbsProj.projBorrows σ τ [r] ∈ A.projs →
      (substGTySym θ τ).distinctRegions = A.regions.flatMap (mapRegion tps θ)) :
    LLBCSharp.ToAbs (substGValWith expandRefMut loanOf θ v)
      (As.filterMap (substGRegionAbsWith? expandRefMut loanOf tps θ keptIds)) := by
  induction h with
  | empty hplain =>
    exact .empty (substGValWith_hasNoLoansOrBorrows_of_hasNoLoansOrBorrows expandRefMut loanOf θ hplain)
  | @plain absId regions v_p hplain hnoStaticReg =>
    have hsub : substGRegionAbsWith? expandRefMut loanOf tps θ keptIds
        { absId := absId, regions := regions, vals := [v_p] } =
        some
          { absId := absId, regions := regions.flatMap (mapRegion tps θ),
            vals := [substGValWith expandRefMut loanOf θ v_p] } := by
      unfold substGRegionAbsWith? GRegionAbs.isErased; simp
    simp only [List.filterMap_cons, hsub, List.filterMap_nil]
    exact .plain absId (regions.flatMap (mapRegion tps θ))
      (substGValWith_isPlainVal_of_isPlain expandRefMut loanOf θ hplain)
      (flatMap_mapRegion_containsStatic_false (fun _ htp => hval.not_containsStatic htp) hnoStaticReg)
  | sumLeft _ ih => exact .sumLeft (ih hexp hdist)
  | sumRight _ ih => exact .sumRight (ih hexp hdist)
  | pair _ _ hdisj ih₀ ih₁ =>
    rw [List.filterMap_append]
    refine .pair (ih₀ (fun A hA => hexp A (List.mem_append_left _ hA))
        (fun A hA => hdist A (List.mem_append_left _ hA)))
      (ih₁ (fun A hA => hexp A (List.mem_append_right _ hA))
        (fun A hA => hdist A (List.mem_append_right _ hA))) ?_
    intro id hid hmem
    exact hdisj id (filterMap_substGRegionAbsWith_mem_absId expandRefMut loanOf tps θ keptIds hid)
      (filterMap_substGRegionAbsWith_mem_absId expandRefMut loanOf tps θ keptIds hmem)
  | sharedBorrow absId regions ℓ τ hnoStaticReg =>
    have hsub : substGRegionAbsWith? expandRefMut loanOf tps θ keptIds
        { absId := absId, regions := regions, vals := [.borrowShr ℓ τ] } =
        some
          { absId := absId, regions := regions.flatMap (mapRegion tps θ),
            vals := [.borrowShr ℓ (substGTySym θ τ)] } := by
      unfold substGRegionAbsWith? GRegionAbs.isErased; simp [substGValWith]
    simp only [List.filterMap_cons, hsub, List.filterMap_nil, substGValWith]
    exact .sharedBorrow absId (regions.flatMap (mapRegion tps θ)) ℓ (substGTySym θ τ)
      (flatMap_mapRegion_containsStatic_false (fun _ htp => hval.not_containsStatic htp) hnoStaticReg)
  | sharedLoan absId regions ℓ v hnoStaticReg =>
    have hsub : substGRegionAbsWith? expandRefMut loanOf tps θ keptIds
        { absId := absId, regions := regions, vals := [.loanShr ℓ v] } =
        some
          { absId := absId, regions := regions.flatMap (mapRegion tps θ),
            vals := [.loanShr ℓ (substGValWith expandRefMut loanOf θ v)] } := by
      unfold substGRegionAbsWith? GRegionAbs.isErased; simp [substGValWith]
    simp only [List.filterMap_cons, hsub, List.filterMap_nil, substGValWith]
    exact .sharedLoan absId (regions.flatMap (mapRegion tps θ)) ℓ (substGValWith expandRefMut loanOf θ v)
      (flatMap_mapRegion_containsStatic_false (fun _ htp => hval.not_containsStatic htp) hnoStaticReg)
  | mutLoan absId regions ℓ τ hnoStaticReg =>
    have hsub : substGRegionAbsWith? expandRefMut loanOf tps θ keptIds
        { absId := absId, regions := regions, vals := [.loanMut ℓ τ] } =
        some
          { absId := absId, regions := regions.flatMap (mapRegion tps θ),
            vals := [.loanMut ℓ (substGTySym θ τ)] } := by
      unfold substGRegionAbsWith? GRegionAbs.isErased; simp [substGValWith]
    simp only [List.filterMap_cons, hsub, List.filterMap_nil, substGValWith]
    exact .mutLoan absId (regions.flatMap (mapRegion tps θ)) ℓ (substGTySym θ τ)
      (flatMap_mapRegion_containsStatic_false (fun _ htp => hval.not_containsStatic htp) hnoStaticReg)
  | @mutBorrow ℓ v As absId regions τ hnoBorBot hinner hnotMem hsize hty hnoStaticReg ih =>
    have hno := toAbsGen_noBorBot_flat tps hinner hnoBorBot
    have ⟨hv_no, hv_ty⟩ := substGValWith_hasNoLoansOrBorrows_of_hasNoBorrowsOrBot expandRefMut loanOf θ v hnoBorBot
    have hprojs_nil := filterMap_substGRegionAbsWith_no_projs expandRefMut loanOf tps θ keptIds (fun A hA => (hno A hA).2)
    have hvals_eq := filterMap_substGRegionAbsWith_flatMap_vals expandRefMut loanOf tps θ keptIds hno
    have hinner' := ih (fun A hA _ _ _ hp => by simp [(hno A hA).2] at hp)
      (fun A hA _ _ _ hp => by simp [(hno A hA).2] at hp)
    have hnotMem' : absId ∉ (As.filterMap (substGRegionAbsWith? expandRefMut loanOf tps θ keptIds)).map
        LLBCSharp.RegionAbs.absId :=
      fun hm => hnotMem (filterMap_substGRegionAbsWith_mem_absId expandRefMut loanOf tps θ keptIds hm)
    have hsub : substGRegionAbsWith? expandRefMut loanOf tps θ keptIds
        { absId := absId, regions := regions,
          vals := .borrowMut ℓ (.ignored τ) :: As.flatMap GRegionAbs.vals,
          projs := As.flatMap GRegionAbs.projs } =
        some
          { absId := absId, regions := regions.flatMap (mapRegion tps θ),
            vals := .borrowMut ℓ (.ignored (substGTySym θ τ)) ::
              (As.filterMap (substGRegionAbsWith? expandRefMut loanOf tps θ keptIds)).flatMap
                LLBCSharp.RegionAbs.vals,
            projs := (As.filterMap (substGRegionAbsWith? expandRefMut loanOf tps θ keptIds)).flatMap
              LLBCSharp.RegionAbs.projs } := by
      have hflatP : As.flatMap GRegionAbs.projs = [] := by
        rw [List.eq_nil_iff_forall_not_mem]
        intro p hp
        obtain ⟨A, hA, hpA⟩ := List.mem_flatMap.mp hp
        simp [(hno A hA).2] at hpA
      rw [hflatP, hprojs_nil, hvals_eq]
      unfold substGRegionAbsWith? GRegionAbs.isErased
      simp [substGValWith]
    simp only [List.filterMap_cons, hsub, List.filterMap_nil, substGValWith]
    have hv_ty' : (substGValWith expandRefMut loanOf θ v).ty = substGTySym θ τ := by rw [hv_ty, hty]
    have hv_sz' : (substGValWith expandRefMut loanOf θ v).sizeof = (substGTySym θ τ).sizeof :=
      substGValWith_sizeof_of_sizeEq expandRefMut loanOf θ (sizeEqBool_sound hsize)
    exact .mutBorrow absId (regions.flatMap (mapRegion tps θ)) hv_no hinner' hnotMem' hv_sz' hv_ty'
      (flatMap_mapRegion_containsStatic_false (fun _ htp => hval.not_containsStatic htp) hnoStaticReg)
  | @symB absId regions σ τ hreg hflat hforget hregs hnoStaticReg hnoStaticTy =>
    have hnoStaticReg_c : (regions.flatMap (mapRegion tps θ)).contains LLBCSharp.staticRegion = false :=
      flatMap_mapRegion_containsStatic_false (fun _ htp => hval.not_containsStatic htp) hnoStaticReg
    have hnoStaticTy_c : (substGTySym θ τ).containsRegion LLBCSharp.staticRegion = false := by
      rcases hnoStaticTy with hnoStaticTy | ⟨tp, htp, rfl⟩
      · exact substGTySym_containsStatic_false_of_tp tps θ
          (fun tp htp => (hval tp htp).2.2.2.2.2.2.2.2.2.1)
          (fun _ htp _ => hval.not_containsStatic htp) τ hnoStaticTy
      · exact hval.not_containsStatic htp
    let A : GRegionAbs :=
      { absId := absId, regions := regions, isImplicit := true,
        projs := regions.map (fun r => .projBorrows σ τ [r]) }
    have hflat' := substGTySym_flatMut_of_flatMutGen hval hflat
    have hforget' := substGTySym_isFlatSymForget hval hforget
    have hexp_not_imp : ∀ r ∈ τ.allExplicitRegions, ∀ tp ∈ tps, tp.implicitRegion ≠ some r := by
      intro r hr tp htp hreq
      obtain ⟨r0, hr0⟩ := List.exists_mem_of_ne_nil _ hreg
      have hr_fn := hexp A List.mem_cons_self σ τ r0 (List.mem_map.mpr ⟨r0, hr0, rfl⟩) r hr
      exact himp_fn tp htp r hreq hr_fn
    have hall_regs := flatMutGen_allRegions_subst hval himp himp_uniq hflat hexp_not_imp
    by_cases hbor : (substGTySym θ τ).hasBorrows = false
    · have hflat_nil : regions.flatMap (mapRegion tps θ) = [] := by
        rw [List.flatMap_eq_nil_iff]
        intro r hr
        rcases hregs with ⟨tp, htp, r_tp, _, hreg_tp, rfl, rfl⟩ | ⟨_, rfl⟩
        · simp only [List.mem_singleton] at hr; subst hr
          rw [mapRegion_of_tvar himp_uniq htp hreg_tp]
          exact symTy_allRegions_eq_nil_of_hasBorrows_false _ hbor
        · rw [List.mem_eraseDups] at hr
          exact symBorrows_allRegions_all_mapped_nil hval himp_uniq τ hbor r hr
      have hsub : substGRegionAbsWith? expandRefMut loanOf tps θ keptIds A = none := by
        unfold substGRegionAbsWith? GRegionAbs.isErased; simp [A, hflat_nil]
      dsimp only [A] at hsub
      simp only [List.filterMap_cons, hsub, List.filterMap_nil, substGValWith]
      cases expandRefMut
      · simp [hbor]; exact .empty (by simp [LLBCSharp.Val.hasNoLoansOrBorrows])
      · simp only [↓reduceIte]
        cases hτs : substGTySym θ τ with
        | refMut _ _ => simp [hτs, LLBCSharp.Ty.hasBorrows] at hbor
        | bool | int | unit | rawPtr _ | pair _ _ | sum _ _ | ref _ _ | unsafeCell _ | adt _ =>
          simp only [hτs] at hbor
          simp [hbor]; exact .empty (by simp [LLBCSharp.Val.hasNoLoansOrBorrows])
    · have hbor_true : (substGTySym θ τ).hasBorrows = true := (Bool.not_eq_false _).mp hbor
      have hregs_ne : regions.flatMap (mapRegion tps θ) ≠ [] := by
        intro hnil
        rcases hregs with ⟨tp, htp, r_tp, _, hreg_tp, rfl, rfl⟩ | ⟨_, rfl⟩
        · simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil] at hnil
          rw [mapRegion_of_tvar himp_uniq htp hreg_tp] at hnil
          exact symTy_allRegions_ne_nil_of_hasBorrows_true _ hbor_true hnil
        · obtain ⟨x, hx⟩ := List.exists_mem_of_ne_nil _ (symTy_allRegions_ne_nil_of_hasBorrows_true _ hbor_true)
          rw [hall_regs, List.mem_flatMap] at hx
          obtain ⟨r, hr, hx_r⟩ := hx
          have hmem : r ∈ (τ.allRegionsGen tps).eraseDups := List.mem_eraseDups.mpr hr
          have he := List.flatMap_eq_nil_iff.mp hnil r hmem
          rw [he] at hx_r; cases hx_r
      have he_false : A.isErased tps θ = false := by
        simp [GRegionAbs.isErased, A, hregs_ne]
      have hdist_eq : (substGTySym θ τ).distinctRegions = regions.flatMap (mapRegion tps θ) := by
        obtain ⟨r0, hr0⟩ := List.exists_mem_of_ne_nil _ hreg
        exact hdist A List.mem_cons_self σ τ r0 (List.mem_map.mpr ⟨r0, hr0, rfl⟩)
      have hunexp : ∀ (b : Bool),
          (∀ ρ_c τ_in, substGTySym θ τ = .refMut ρ_c τ_in → τ_in.hasBorrows = true) →
          substGRegionAbsWith? b loanOf tps θ keptIds A =
            some
              { absId := absId, regions := regions.flatMap (mapRegion tps θ), vals := [],
                projs := (substGTySym θ τ).distinctRegions.map (fun r => .projBorrows σ (substGTySym θ τ) [r]) } := by
        intro b hnoexp
        unfold substGRegionAbsWith?
        simp only [he_false, Bool.false_eq_true, ↓reduceIte]
        cases b
        · simp [A, filterMap_projBorrows_of_regions _ hval, hdist_eq]
        · dsimp only [A]
          simp only [List.map_nil, List.nil_append, ↓reduceIte]
          congr 2
          · rw [List.eq_nil_iff_forall_not_mem]
            intro v hv; rw [List.mem_filterMap] at hv
            obtain ⟨p, hp, hv⟩ := hv; rw [List.mem_map] at hp
            obtain ⟨r, _, rfl⟩ := hp
            cases hτc : substGTySym θ τ with
            | refMut ρ_c τ_in => simp [hτc, hnoexp ρ_c τ_in hτc] at hv
            | bool | int | unit | rawPtr _ | pair _ _ | sum _ _ | ref _ _ | unsafeCell _ | adt _ =>
              simp [hτc] at hv
          · rw [hdist_eq, ← filterMap_projBorrows_of_regions tps hval σ τ regions]
            simp only [List.filterMap_map]
            congr 1; funext r
            dsimp only [Function.comp_def]
            cases hτc : substGTySym θ τ with
            | refMut ρ_c τ_in => simp [hnoexp ρ_c τ_in hτc]
            | bool | int | unit | rawPtr _ | pair _ _ | sum _ _ | ref _ _ | unsafeCell _ | adt _ =>
              simp
      cases hcases : expandRefMut
      · have hsub0 : substGRegionAbsWith? false loanOf tps θ keptIds A =
            some
              { absId := absId, regions := regions.flatMap (mapRegion tps θ), vals := [],
                projs := (substGTySym θ τ).distinctRegions.map (fun r => .projBorrows σ (substGTySym θ τ) [r]) } := by
          unfold substGRegionAbsWith?
          simp [A, he_false, filterMap_projBorrows_of_regions _ hval, hdist_eq]
        dsimp only [A] at hsub0
        simp only [List.filterMap_cons, hsub0, List.filterMap_nil, substGValWith, Bool.false_eq_true,
          ↓reduceIte, hbor_true]
        exact .symB absId (regions.flatMap (mapRegion tps θ)) σ (substGTySym θ τ) hflat' hforget' hnoStaticReg_c hnoStaticTy_c
      · simp only [List.filterMap_cons, substGValWith, ↓reduceIte]
        cases hτs : substGTySym θ τ with
        | refMut ρ_c τ_in =>
          by_cases hbin : τ_in.hasBorrows = false
          · have hall_c : (substGTySym θ τ).allRegions = [ρ_c] := by
              simp [hτs, LLBCSharp.Ty.allRegions, symTy_allRegions_eq_nil_of_hasBorrows_false _ hbin]
            have hdist_c : (substGTySym θ τ).distinctRegions = [ρ_c] :=
              distinctRegions_of_allRegions_singleton hall_c
            have hregs_c : regions.flatMap (mapRegion tps θ) = [ρ_c] := hdist_eq.symm.trans hdist_c
            have hsub : substGRegionAbsWith? true loanOf tps θ keptIds A =
                some { absId := absId, regions := [ρ_c], vals := [.borrowMut (loanOf σ) (.ignored τ_in)], projs := [] } := by
              unfold substGRegionAbsWith?
              simp only [he_false, Bool.false_eq_true, ↓reduceIte]
              dsimp only [A]
              simp only [List.map_nil, List.nil_append, hregs_c]
              congr 2
              · rw [List.filterMap_map]
                refine Eq.trans ?_ (filterMap_nonEmpty_of_flatMap_singleton hval
                  (LLBCSharp.Val.borrowMut (loanOf σ) (.ignored τ_in)) regions hregs_c)
                congr 1; funext r; dsimp only [Function.comp_def]; simp [hτs, hbin]
              · rw [List.eq_nil_iff_forall_not_mem]
                intro q hq; rw [List.mem_filterMap] at hq
                obtain ⟨p, hp, hq⟩ := hq; rw [List.mem_map] at hp
                obtain ⟨r, _, rfl⟩ := hp
                cases hm : mapRegion tps θ r <;> simp [hτs, hm, hbin, substGAbsProj?] at hq
            dsimp only [A] at hsub
            rw [hsub, List.filterMap_nil]
            simp only [hbin]
            have hno_c : (LLBCSharp.Val.sym σ τ_in).hasNoBorrowsOrBot = true := by
              simp [LLBCSharp.Val.hasNoBorrowsOrBot]
            have hto_e : LLBCSharp.ToAbs (.sym σ τ_in) [] :=
              .empty (by simp [LLBCSharp.Val.hasNoLoansOrBorrows])
            exact .mutBorrow absId [ρ_c] hno_c hto_e (by simp) rfl rfl (hregs_c ▸ hnoStaticReg_c)
          · have hbin_true : τ_in.hasBorrows = true := (Bool.not_eq_false _).mp hbin
            have hsub := hunexp true (fun ρ_c' τ_in' hτc => by
              rw [hτs] at hτc; injection hτc with _ h2; subst h2; exact hbin_true)
            dsimp only [A] at hsub
            rw [hsub, List.filterMap_nil]
            dsimp only
            simp only [hbin_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
            rw [← hτs]
            exact .symB absId (regions.flatMap (mapRegion tps θ)) σ (substGTySym θ τ) hflat' hforget' hnoStaticReg_c hnoStaticTy_c
        | _ =>
          have hsub := hunexp true (fun ρ_c τ_in hτc => by simp [hτs] at hτc)
          dsimp only [A] at hsub
          rw [hsub, List.filterMap_nil]
          dsimp only
          rw [← hτs]
          simp only [hbor_true, ↓reduceIte]
          exact .symB absId (regions.flatMap (mapRegion tps θ)) σ (substGTySym θ τ) hflat' hforget' hnoStaticReg_c hnoStaticTy_c

theorem toAbsGen_subst {tps : List TyParamDecl} {fnRegs : List LLBC.RegionVar} {θ : TySubst}
    (hval : ValidTySubst tps fnRegs θ)
    (himp : ∀ tp ∈ tps, tp.noBorrows = false → ∃ r_tp, tp.implicitRegion = some r_tp)
    (himp_fn : ∀ tp ∈ tps, ∀ r_tp, tp.implicitRegion = some r_tp → r_tp ∉ fnRegs)
    (himp_uniq : ∀ tp ∈ tps, ∀ tp' ∈ tps, tp'.id ≠ tp.id →
      tp.implicitRegion.isSome → tp'.implicitRegion ≠ tp.implicitRegion)
    (keptIds : List LLBCSharp.AbsId)
    {v : GVal} {As : List GRegionAbs} (h : ToAbsGen tps v As)
    (hexp : ∀ A ∈ As, ∀ σ τ r, GAbsProj.projBorrows σ τ [r] ∈ A.projs →
      ∀ r' ∈ τ.allExplicitRegions, r' ∈ fnRegs)
    (hdist : ∀ A ∈ As, ∀ σ τ r, GAbsProj.projBorrows σ τ [r] ∈ A.projs →
      (substGTySym θ τ).distinctRegions = A.regions.flatMap (mapRegion tps θ)) :
    LLBCSharp.ToAbs (substGVal θ v) (As.filterMap (substGRegionAbs? tps θ keptIds)) :=
  toAbsGen_substWith false (fun _ => 0) hval himp himp_fn himp_uniq keptIds h hexp hdist

/-! ## Section 3: `MergeAbsGen` → `LLBCSharp.MergeAbs` -/

namespace SubstInstSig

theorem substGRegionAbs?_erased_false {tps : List TyParamDecl} {θ : TySubst}
    {keptIds : List LLBCSharp.AbsId} {A : GRegionAbs} {A' : LLBCSharp.RegionAbs}
    (h : substGRegionAbs? tps θ keptIds A = some A') :
    A.isErased tps θ = false ∧
    A' = {
      absId := A.absId,
      regions := A.regions.flatMap (mapRegion tps θ),
      vals := A.vals.map (substGVal θ),
      projs := A.projs.filterMap (substGAbsProj? tps θ),
      waitsOn := A.waitsOn.filter (fun id => keptIds.contains id),
      edgeOutTys := (A.edgeOutIds.filter (fun id => keptIds.contains id)).map (·, []),
      noPureShr := A.noPureShr } := by
  unfold substGRegionAbs? substGRegionAbsWith? at h
  cases he : A.isErased tps θ <;> simp [he] at h
  subst h
  simp [substGVal]

theorem substGRegionAbs?_with_vals {tps : List TyParamDecl} {θ : TySubst}
    {keptIds : List LLBCSharp.AbsId} {A : GRegionAbs} {A' : LLBCSharp.RegionAbs}
    (h : substGRegionAbs? tps θ keptIds A = some A') (vs : List GVal) :
    substGRegionAbs? tps θ keptIds { A with vals := vs } =
      some { A' with vals := vs.map (substGVal θ) } := by
  obtain ⟨he, rfl⟩ := substGRegionAbs?_erased_false h
  unfold substGRegionAbs? substGRegionAbsWith?
  have he' : ({ A with vals := vs } : GRegionAbs).isErased tps θ = false := by
    simpa [GRegionAbs.isErased] using he
  simp [he', substGVal]

theorem substGRegionAbs?_with_projs {tps : List TyParamDecl} {θ : TySubst}
    {keptIds : List LLBCSharp.AbsId} {A : GRegionAbs} {A' : LLBCSharp.RegionAbs}
    (h : substGRegionAbs? tps θ keptIds A = some A') (ps : List GAbsProj) :
    substGRegionAbs? tps θ keptIds { A with projs := ps } =
      some { A' with projs := ps.filterMap (substGAbsProj? tps θ) } := by
  obtain ⟨he, rfl⟩ := substGRegionAbs?_erased_false h
  unfold substGRegionAbs? substGRegionAbsWith?
  have he' : ({ A with projs := ps } : GRegionAbs).isErased tps θ = false := by
    simpa [GRegionAbs.isErased] using he
  simp [he', substGVal]

end SubstInstSig
open SubstInstSig

theorem mergeAbsGen_subst {tps : List TyParamDecl} {fnRegs : List LLBC.RegionVar} {θ : TySubst}
    (hval : ValidTySubst tps fnRegs θ) (keptIds : List LLBCSharp.AbsId) :
    ∀ {A₀ A₁ A : GRegionAbs} {A₀' A₁' A' : LLBCSharp.RegionAbs},
      MergeAbsGen A₀ A₁ A →
      substGRegionAbs? tps θ keptIds A₀ = some A₀' →
      substGRegionAbs? tps θ keptIds A₁ = some A₁' →
      substGRegionAbs? tps θ keptIds A = some A' →
      (∀ r₁ ∈ A₀.regions ++ A₁.regions, ∀ r₂ ∈ A₀.regions ++ A₁.regions,
        r₁ ≠ r₂ → ∀ c ∈ mapRegion tps θ r₁, c ∉ mapRegion tps θ r₂) →
      (∀ σ τ R, GAbsProj.projLoans σ τ R ∈ A₀.projs → τ.noRawPtrRegionsOf tps = true) →
      (tps.all (fun tp => tp.implicitRegion != some LLBCSharp.staticRegion) = true) →
      LLBCSharp.MergeAbs A₀' A₁' A'
  | A₀, A₁, _, A₀', A₁', A', .union _ _ absId hwaits _ hstatic, h₀, h₁, hA, hdisj, _, hnoImpStatic => by
    obtain ⟨_, rfl⟩ := substGRegionAbs?_erased_false h₀
    obtain ⟨_, rfl⟩ := substGRegionAbs?_erased_false h₁
    obtain ⟨_, rfl⟩ := substGRegionAbs?_erased_false hA
    have hwaits' : A₀.absId ∉ A₁.waitsOn.filter (fun id => keptIds.contains id) ∧
        A₁.absId ∉ A₀.waitsOn.filter (fun id => keptIds.contains id) :=
      ⟨fun hm => hwaits.1 (List.mem_filter.mp hm).1,
       fun hm => hwaits.2 (List.mem_filter.mp hm).1⟩
    have hstatic' :
        ((!(A₀.regions.flatMap (mapRegion tps θ)).contains LLBCSharp.staticRegion &&
          !(A₁.regions.flatMap (mapRegion tps θ)).contains LLBCSharp.staticRegion) ||
         (({ absId := A₀.absId, regions := A₀.regions.flatMap (mapRegion tps θ),
             vals := A₀.vals.map (substGVal θ), projs := A₀.projs.filterMap (substGAbsProj? tps θ),
             waitsOn := A₀.waitsOn.filter (fun id => keptIds.contains id),
             edgeOutTys := (A₀.edgeOutIds.filter (fun id => keptIds.contains id)).map (·, []),
             noPureShr := A₀.noPureShr } : LLBCSharp.RegionAbs).isStatic &&
          ({ absId := A₁.absId, regions := A₁.regions.flatMap (mapRegion tps θ),
             vals := A₁.vals.map (substGVal θ), projs := A₁.projs.filterMap (substGAbsProj? tps θ),
             waitsOn := A₁.waitsOn.filter (fun id => keptIds.contains id),
             edgeOutTys := (A₁.edgeOutIds.filter (fun id => keptIds.contains id)).map (·, []),
             noPureShr := A₁.noPureShr } : LLBCSharp.RegionAbs).isStatic)) = true := by
      simp only [GRegionAbs.isStatic, Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq] at hstatic
      rcases hstatic with ⟨hns₀, hns₁⟩ | ⟨⟨_, hr₀⟩, ⟨_, hr₁⟩⟩
      · have hc₀ := flatMap_mapRegion_containsStatic_false (fun _ htp => hval.not_containsStatic htp) hns₀
        have hc₁ := flatMap_mapRegion_containsStatic_false (fun _ htp => hval.not_containsStatic htp) hns₁
        rw [hc₀, hc₁]; rfl
      · rw [Bool.or_eq_true]; right
        dsimp only [LLBCSharp.RegionAbs.isStatic]
        rw [hr₀, hr₁, List.flatMap_cons, List.flatMap_nil, List.append_nil,
          mapRegion_staticRegion_of_noImpStatic θ hnoImpStatic, beq_self_eq_true]
        rfl
    have hm := LLBCSharp.MergeAbs.union
      { absId := A₀.absId, regions := A₀.regions.flatMap (mapRegion tps θ),
        vals := A₀.vals.map (substGVal θ), projs := A₀.projs.filterMap (substGAbsProj? tps θ),
        waitsOn := A₀.waitsOn.filter (fun id => keptIds.contains id),
        edgeOutTys := (A₀.edgeOutIds.filter (fun id => keptIds.contains id)).map (·, []),
        noPureShr := A₀.noPureShr }
      { absId := A₁.absId, regions := A₁.regions.flatMap (mapRegion tps θ),
        vals := A₁.vals.map (substGVal θ), projs := A₁.projs.filterMap (substGAbsProj? tps θ),
        waitsOn := A₁.waitsOn.filter (fun id => keptIds.contains id),
        edgeOutTys := (A₁.edgeOutIds.filter (fun id => keptIds.contains id)).map (·, []),
        noPureShr := A₁.noPureShr } absId hwaits' hstatic'
    refine Eq.mp ?_ hm
    congr 1
    dsimp only
    congr 1
    · rw [eraseDups_flatMap_mapRegion_eq hval (A₀.regions ++ A₁.regions) hdisj, List.flatMap_append]
    · simp [List.map_append]
    · simp [List.filterMap_append]
    · rw [dedupAbsIdsAux_nil_eq_eraseDups]
      rw [← List.filter_append, ← eraseDups_filter_comm, filter_filter_comm, ← eraseDups_filter_comm]
    · simp [List.filter_append, List.map_append]
  | A₀, A₁, A, A₀', A₁', A', @MergeAbsGen.mutCancel _ _ _ ℓ τ τ' pre₀ suf₀ pre₁ suf₁
      hvals₀ hvals₁ _ hty hmerge, h₀, h₁, hA, hdisj, hnr_tps, hnoImpStatic => by
    obtain ⟨_, h0eq⟩ := substGRegionAbs?_erased_false h₀
    obtain ⟨_, h1eq⟩ := substGRegionAbs?_erased_false h₁
    have hv0' : A₀'.vals = (A₀.vals.map (substGVal θ)) := by subst h0eq; rfl
    have hv1' : A₁'.vals = (A₁.vals.map (substGVal θ)) := by subst h1eq; rfl
    rw [hvals₀] at hv0'
    rw [hvals₁, ← hty] at hv1'
    simp only [List.map_append, List.map_cons, List.map_nil] at hv0' hv1'
    change A₀'.vals = pre₀.map (substGVal θ) ++ [.loanMut ℓ (substGTySym θ τ)] ++ suf₀.map (substGVal θ) at hv0'
    change A₁'.vals = pre₁.map (substGVal θ) ++ [.borrowMut ℓ (.ignored (substGTySym θ τ))] ++ suf₁.map (substGVal θ) at hv1'
    have h0' := substGRegionAbs?_with_vals h₀ (pre₀ ++ suf₀)
    have h1' := substGRegionAbs?_with_vals h₁ (pre₁ ++ suf₁)
    have hsub := mergeAbsGen_subst hval keptIds hmerge h0' h1' hA
      (fun r₁ hr₁ r₂ hr₂ => hdisj r₁ hr₁ r₂ hr₂) hnr_tps hnoImpStatic
    refine LLBCSharp.MergeAbs.mutCancel hv0' hv1' ?_
    simpa [List.map_append] using hsub
  | A₀, A₁, A, A₀', A₁', A', @MergeAbsGen.sharedCancel _ _ _ ℓ τ v pre₁ suf₁ hloan hvals₁ hmerge, h₀, h₁, hA, hdisj, hnr_tps, hnoImpStatic => by
    obtain ⟨_, h0eq⟩ := substGRegionAbs?_erased_false h₀
    obtain ⟨_, h1eq⟩ := substGRegionAbs?_erased_false h₁
    have hloan' : LLBCSharp.Val.loanShr ℓ (substGVal θ v) ∈ A₀'.vals := by
      subst h0eq; exact List.mem_map.mpr ⟨_, hloan, rfl⟩
    have hv1' : A₁'.vals = A₁.vals.map (substGVal θ) := by subst h1eq; rfl
    rw [hvals₁] at hv1'
    simp only [List.map_append, List.map_cons, List.map_nil] at hv1'
    change A₁'.vals = pre₁.map (substGVal θ) ++ [.borrowShr ℓ (substGTySym θ τ)] ++ suf₁.map (substGVal θ) at hv1'
    have h1' := substGRegionAbs?_with_vals h₁ (pre₁ ++ suf₁)
    have hsub := mergeAbsGen_subst hval keptIds hmerge h₀ h1' hA
      (fun r₁ hr₁ r₂ hr₂ => hdisj r₁ hr₁ r₂ hr₂) hnr_tps hnoImpStatic
    refine LLBCSharp.MergeAbs.sharedCancel hloan' hv1' ?_
    simpa [List.map_append] using hsub
  | A₀, A₁, A, A₀', A₁', A', @MergeAbsGen.projCancel _ _ _ σ τ τ' R R' pre₀ suf₀ pre₁ suf₁
      hprojs₀ hprojs₁ _ hty hregs _ hmerge, h₀, h₁, hA, hdisj, hnr_tps, hnoImpStatic => by
    subst hty; subst hregs
    obtain ⟨_, h0eq⟩ := substGRegionAbs?_erased_false h₀
    obtain ⟨_, h1eq⟩ := substGRegionAbs?_erased_false h₁
    have hp0' : A₀'.projs = A₀.projs.filterMap (substGAbsProj? tps θ) := by subst h0eq; rfl
    have hp1' : A₁'.projs = A₁.projs.filterMap (substGAbsProj? tps θ) := by subst h1eq; rfl
    rw [hprojs₀] at hp0'
    rw [hprojs₁] at hp1'
    simp only [List.filterMap_append, List.filterMap_cons, List.filterMap_nil] at hp0' hp1'
    have h0' := substGRegionAbs?_with_projs h₀ (pre₀ ++ suf₀)
    have h1' := substGRegionAbs?_with_projs h₁ (pre₁ ++ suf₁)
    have hnr_sub : ∀ σ₁ τ₁ R₁, GAbsProj.projLoans σ₁ τ₁ R₁ ∈ pre₀ ++ suf₀ → τ₁.noRawPtrRegionsOf tps = true := by
      intro σ₁ τ₁ R₁ hmem
      refine hnr_tps σ₁ τ₁ R₁ (by
        rw [hprojs₀]
        rcases List.mem_append.mp hmem with h | h
        · exact List.mem_append_left suf₀ (List.mem_append_left _ h)
        · exact List.mem_append_right _ h)
    have hsub := mergeAbsGen_subst hval keptIds hmerge h0' h1' hA
      (fun r₁ hr₁ r₂ hr₂ => hdisj r₁ hr₁ r₂ hr₂) hnr_sub hnoImpStatic
    by_cases he : (R.flatMap (mapRegion tps θ)).isEmpty = true
    · have hpl : substGAbsProj? tps θ (.projLoans σ τ R) = none := by
        simp [substGAbsProj?, he]
      have hpb : substGAbsProj? tps θ (.projBorrows σ τ R) = none := by
        simp [substGAbsProj?, he]
      rw [hpl] at hp0'; rw [hpb] at hp1'
      dsimp only at hp0' hp1'
      simp only [List.append_nil] at hp0' hp1'
      have hA0eq : { A₀' with projs := (pre₀ ++ suf₀).filterMap (substGAbsProj? tps θ) } = A₀' :=
        congrArg (fun ps => { A₀' with projs := ps }) (by rw [List.filterMap_append, ← hp0'])
      have hA1eq : { A₁' with projs := (pre₁ ++ suf₁).filterMap (substGAbsProj? tps θ) } = A₁' :=
        congrArg (fun ps => { A₁' with projs := ps }) (by rw [List.filterMap_append, ← hp1'])
      rw [hA0eq, hA1eq] at hsub
      exact hsub
    · have he_f : (R.flatMap (mapRegion tps θ)).isEmpty = false := Bool.eq_false_iff.mpr he
      have hpl : substGAbsProj? tps θ (.projLoans σ τ R) =
          some (.projLoans σ (substGTySym θ τ) (R.flatMap (mapRegion tps θ))) := by
        simp [substGAbsProj?, he_f]
      have hpb : substGAbsProj? tps θ (.projBorrows σ τ R) =
          some (.projBorrows σ (substGTySym θ τ) (R.flatMap (mapRegion tps θ))) := by
        simp [substGAbsProj?, he_f]
      rw [hpl] at hp0'; rw [hpb] at hp1'
      dsimp only at hp0' hp1'
      have hnr_c : (substGTySym θ τ).noRawPtrRegions = true :=
        substGTySym_noRawPtrRegions hval τ (hnr_tps σ τ R (by rw [hprojs₀]; simp))
      refine LLBCSharp.MergeAbs.projCancel hp0' hp1' (LLBCSharp.projMaskMatch_refl _ _) hnr_c ?_
      simpa [List.filterMap_append] using hsub

/-! ## Section 4a: Substitution Helpers for Call Instantiation (`expandRefMut = false`) -/

section CallHelpers

namespace SubstInstSig

theorem substGVal_ty_of_isPlain {tps : List TyParamDecl} (θ : TySubst) :
    ∀ (v : GVal), v.isPlain tps = true → (substGVal θ v).ty = substGTySym θ v.ty
  | .lit l, _ => by cases l <;> rfl
  | .unit, _ | .sym _ _, _ => rfl
  | .pair v₀ v₁, h => by
    simp only [GVal.isPlain, Bool.and_eq_true] at h
    dsimp only [substGVal, substGValWith]
    simp only [GVal.ty, LLBCSharp.Val.ty, substGTySym_pair]
    erw [substGVal_ty_of_isPlain θ v₀ h.1, substGVal_ty_of_isPlain θ v₁ h.2]
  | .left v _, h => by
    simp only [GVal.isPlain] at h
    dsimp only [substGVal, substGValWith]
    simp only [GVal.ty, LLBCSharp.Val.ty, substGTySym_sum]
    erw [substGVal_ty_of_isPlain θ v h]
  | .right _ v, h => by
    simp only [GVal.isPlain] at h
    dsimp only [substGVal, substGValWith]
    simp only [GVal.ty, LLBCSharp.Val.ty, substGTySym_sum]
    erw [substGVal_ty_of_isPlain θ v h]
  | .bot _, h | .ignored _, h | .symB _ _, h | .borrowMut _ _, h | .loanMut _ _, h
  | .borrowShr _ _, h | .loanShr _ _, h | .resBorrowMut _ _, h => by cases h

theorem isPlainVal_imp_hasNoBorrows :
    ∀ (v : LLBCSharp.Val), v.isPlainVal = true → v.hasNoBorrows = true
  | .lit _, _ | .rawPtr _ _ _, _ | .sym _ _, _ => rfl
  | .pair v₀ v₁, h => by
    simp only [LLBCSharp.Val.isPlainVal, Bool.and_eq_true] at h
    simp [LLBCSharp.Val.hasNoBorrows, isPlainVal_imp_hasNoBorrows v₀ h.1,
      isPlainVal_imp_hasNoBorrows v₁ h.2]
  | .left v _, h | .right v _, h =>
    isPlainVal_imp_hasNoBorrows v h
  | .bot _, h | .ignored _, h | .symB _ _, h | .borrowMut _ _, h | .loanMut _ _, h
  | .borrowShr _ _, h | .loanShr _ _, h | .borrowRes _ _, h => by cases h

theorem substGVal_containsLoan_eq (θ : TySubst) (ℓ : LLBC.Loan) :
    ∀ (v : GVal), (substGVal θ v).containsLoan ℓ = v.containsLoan ℓ
  | .lit l => by cases l <;> rfl
  | .unit | .bot _ | .ignored _ | .sym _ _ | .loanMut _ _ | .borrowShr _ _ | .resBorrowMut _ _ => rfl
  | .symB _ τ => by
    dsimp only [substGVal, substGValWith, GVal.containsLoan]
    cases (substGTySym θ τ).hasBorrows <;> rfl
  | .borrowMut ℓ' v | .loanShr ℓ' v => by
    dsimp only [substGVal, substGValWith]
    simp only [GVal.containsLoan, LLBCSharp.Val.containsLoan]
    erw [substGVal_containsLoan_eq θ ℓ v]
  | .pair v₀ v₁ => by
    dsimp only [substGVal, substGValWith]
    simp only [GVal.containsLoan, LLBCSharp.Val.containsLoan]
    erw [substGVal_containsLoan_eq θ ℓ v₀, substGVal_containsLoan_eq θ ℓ v₁]
  | .left v _ | .right _ v => by
    dsimp only [substGVal, substGValWith]
    simp only [GVal.containsLoan, LLBCSharp.Val.containsLoan]
    exact substGVal_containsLoan_eq θ ℓ v

theorem substGVal_containsBorrowShrRes_eq (θ : TySubst) (ℓ : LLBC.Loan) :
    ∀ (v : GVal), (substGVal θ v).containsBorrowShrRes ℓ = v.containsBorrowShrRes ℓ
  | .lit l => by cases l <;> rfl
  | .unit | .bot _ | .ignored _ | .sym _ _ | .loanMut _ _ | .borrowShr _ _ | .resBorrowMut _ _ => rfl
  | .symB _ τ => by
    dsimp only [substGVal, substGValWith, GVal.containsBorrowShrRes]
    cases (substGTySym θ τ).hasBorrows <;> rfl
  | .borrowMut ℓ' v | .loanShr ℓ' v | .left v _ | .right _ v => by
    dsimp only [substGVal, substGValWith]
    simp only [GVal.containsBorrowShrRes, LLBCSharp.Val.containsBorrowShrRes]
    erw [substGVal_containsBorrowShrRes_eq θ ℓ v]
  | .pair v₀ v₁ => by
    dsimp only [substGVal, substGValWith]
    simp only [GVal.containsBorrowShrRes, LLBCSharp.Val.containsBorrowShrRes]
    erw [substGVal_containsBorrowShrRes_eq θ ℓ v₀, substGVal_containsBorrowShrRes_eq θ ℓ v₁]

theorem substGVal_containsSym_eq (θ : TySubst) (σ : LLBCSharp.SymId) :
    ∀ (v : GVal), (substGVal θ v).containsSym σ = v.containsSym σ
  | .lit l => by cases l <;> rfl
  | .unit | .bot _ | .ignored _ | .sym _ _ | .loanMut _ _ | .borrowShr _ _ | .resBorrowMut _ _ => rfl
  | .symB σ' τ => by
    dsimp only [substGVal, substGValWith, GVal.containsSym]
    cases (substGTySym θ τ).hasBorrows <;> rfl
  | .borrowMut _ v | .loanShr _ v | .left v _ | .right _ v => by
    dsimp only [substGVal, substGValWith]
    simp only [GVal.containsSym, LLBCSharp.Val.containsSym]
    exact substGVal_containsSym_eq θ σ v
  | .pair v₀ v₁ => by
    dsimp only [substGVal, substGValWith]
    simp only [GVal.containsSym, LLBCSharp.Val.containsSym]
    erw [substGVal_containsSym_eq θ σ v₀, substGVal_containsSym_eq θ σ v₁]

theorem substGAbsProj?_containsLoan_imp {tps : List TyParamDecl} {θ : TySubst}
    {ℓ : LLBC.Loan} {p : GAbsProj} {pc : LLBCSharp.AbsProj}
    (h : substGAbsProj? tps θ p = some pc) :
    pc.containsLoan ℓ = true → p.containsLoan ℓ = true := by
  cases p <;> dsimp only [substGAbsProj?] at h <;> split at h <;> cases h <;>
    simp [LLBCSharp.AbsProj.containsLoan, GAbsProj.containsLoan]

theorem substGAbsProj?_containsSym_imp {tps : List TyParamDecl} {θ : TySubst}
    {σ : LLBCSharp.SymId} {p : GAbsProj} {pc : LLBCSharp.AbsProj}
    (h : substGAbsProj? tps θ p = some pc) :
    pc.containsSym σ = true → p.containsSym σ = true := by
  cases p <;> dsimp only [substGAbsProj?] at h <;> split at h <;> cases h <;>
    simp [LLBCSharp.AbsProj.containsSym, GAbsProj.containsSym]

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
    have he : rs.isEmpty = rs'.isEmpty := by
      cases rs <;> cases rs' <;> simp_all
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

theorem substGTySym_nestedMutShapeOk_of_gen {tps : List TyParamDecl}
    {fnRegs : List LLBC.RegionVar} {θ : TySubst} (hval : ValidTySubst tps fnRegs θ) :
    ∀ (τ : GTy), τ.nestedMutShapeOkGen tps = true → (substGTySym θ τ).nestedMutShapeOk = true
  | .bool, _ | .int, _ | .unit, _ | .rawPtr _, _ => rfl
  | .pair τ₀ τ₁, h => by
    simp only [GTy.nestedMutShapeOkGen, Bool.and_eq_true] at h
    simp [substGTySym_pair, LLBCSharp.Ty.nestedMutShapeOk,
      substGTySym_nestedMutShapeOk_of_gen hval τ₀ h.1,
      substGTySym_nestedMutShapeOk_of_gen hval τ₁ h.2]
  | .sum τ₀ τ₁, h => by
    simp only [GTy.nestedMutShapeOkGen, Bool.and_eq_true] at h
    simp [substGTySym_sum, LLBCSharp.Ty.nestedMutShapeOk,
      substGTySym_nestedMutShapeOk_of_gen hval τ₀ h.1,
      substGTySym_nestedMutShapeOk_of_gen hval τ₁ h.2]
  | .ref _ τ₀, h => by
    simpa [GTy.nestedMutShapeOkGen, substGTySym_ref, LLBCSharp.Ty.nestedMutShapeOk] using
      substGTySym_flatMut_of_flatMutGen hval h
  | .refMut _ τ₀, h => by
    simpa [GTy.nestedMutShapeOkGen, substGTySym_refMut, LLBCSharp.Ty.nestedMutShapeOk] using
      substGTySym_nestedMutShapeOk_of_gen hval τ₀ h
  | .unsafeCell τ₀, h => by
    simp only [GTy.nestedMutShapeOkGen, Bool.not_eq_true'] at h
    simpa [substGTySym_unsafeCell, LLBCSharp.Ty.nestedMutShapeOk] using
      substGTySym_hasBorrows_false_of_hasBorrowsOf_false hval h
  | .adt (.mk nm args szm1 m fr se sy cp rs bms), h => by
    simp only [GTy.nestedMutShapeOkGen, Bool.not_eq_true'] at h
    have hb := substGTyList_hasBorrows_false_of_hasBorrowsOf_false hval args h
    simp [substGTySym, substGTy, LLBCSharp.toSymbolicTy, LLBCSharp.Ty.nestedMutShapeOk,
      LLBC.AdtSpec.flatMut_eq, LLBC.AdtSpec.typeArgs, substGAdtSpec, hb]
  | .tvar α, h => by
    dsimp only [GTy.nestedMutShapeOkGen] at h
    cases hf : tps.find? (·.id == α) with
    | none => rw [hf] at h; cases h
    | some tp =>
      have hmem := List.mem_of_find?_eq_some hf
      have heq : tp.id = α := beq_iff_eq.mp (List.find?_some (p := fun tp : TyParamDecl => tp.id == α) hf)
      subst heq
      exact LLBCSharp.Ty.flatMut_imp_nestedMutShapeOk (hval tp hmem).2.1

theorem allRegions_substGTyList_of_not_imp {tps : List TyParamDecl}
    {fnRegs : List LLBC.RegionVar} {θ : TySubst} (hval : ValidTySubst tps fnRegs θ) :
    ∀ (l : GTyList), l.hasBorrowsOf tps = false →
      (substGTyList θ l).allRegions = [] ∧ (l.allRegionsGen tps).flatMap (mapRegion tps θ) = [] :=
  fun l h => substGTyList_allRegions_eq_nil_of_hasBorrowsOf_false hval l h

theorem substGTySym_allRegions_eq_flatMap {tps : List TyParamDecl}
    {fnRegs : List LLBC.RegionVar} {θ : TySubst} (hval : ValidTySubst tps fnRegs θ)
    (himp : ∀ tp ∈ tps, tp.noBorrows = false → ∃ r_tp, tp.implicitRegion = some r_tp)
    (himp_uniq : ∀ tp ∈ tps, ∀ tp' ∈ tps, tp'.id ≠ tp.id →
      tp.implicitRegion.isSome → tp'.implicitRegion ≠ tp.implicitRegion) :
    ∀ (τ : GTy), τ.nestedMutShapeOkGen tps = true →
      (∀ r ∈ τ.allExplicitRegions, ∀ tp ∈ tps, tp.implicitRegion ≠ some r) →
      (substGTySym θ τ).allRegions = (τ.allRegionsGen tps).flatMap (mapRegion tps θ)
  | .bool, _, _ | .int, _, _ | .unit, _, _ | .rawPtr _, _, _ => rfl
  | .pair τ₀ τ₁, hn, hexp | .sum τ₀ τ₁, hn, hexp => by
    simp only [GTy.nestedMutShapeOkGen, Bool.and_eq_true] at hn
    have h0 := substGTySym_allRegions_eq_flatMap hval himp himp_uniq τ₀ hn.1
      (fun r hr => hexp r (by simp [GTy.allExplicitRegions, hr]))
    have h1 := substGTySym_allRegions_eq_flatMap hval himp himp_uniq τ₁ hn.2
      (fun r hr => hexp r (by simp [GTy.allExplicitRegions, hr]))
    simp [substGTySym_pair, substGTySym_sum, LLBCSharp.Ty.allRegions, GTy.allRegionsGen,
      List.flatMap_append, h0, h1]
  | .ref ρ τ₀, hn, hexp => by
    dsimp only [GTy.nestedMutShapeOkGen] at hn
    have hflat := flatMutGen_allRegions_subst hval himp himp_uniq hn
      (fun r hr => hexp r (by simp [GTy.allExplicitRegions, hr]))
    have hm : mapRegion tps θ ρ = [ρ] :=
      mapRegion_of_not_imp (hexp ρ (by simp [GTy.allExplicitRegions]))
    simp [substGTySym_ref, LLBCSharp.Ty.allRegions, GTy.allRegionsGen, hm, hflat]
  | .refMut ρ τ₀, hn, hexp => by
    dsimp only [GTy.nestedMutShapeOkGen] at hn
    have h0 := substGTySym_allRegions_eq_flatMap hval himp himp_uniq τ₀ hn
      (fun r hr => hexp r (by simp [GTy.allExplicitRegions, hr]))
    have hm : mapRegion tps θ ρ = [ρ] :=
      mapRegion_of_not_imp (hexp ρ (by simp [GTy.allExplicitRegions]))
    simp [substGTySym_refMut, LLBCSharp.Ty.allRegions, GTy.allRegionsGen, hm, h0]
  | .unsafeCell τ₀, hn, _ => by
    simp only [GTy.nestedMutShapeOkGen, Bool.not_eq_true'] at hn
    have ⟨h1, h2⟩ := substGTySym_allRegions_eq_nil_of_hasBorrowsOf_false hval τ₀ hn
    simp [substGTySym_unsafeCell, LLBCSharp.Ty.allRegions, GTy.allRegionsGen, h1, h2]
  | .adt (.mk nm args szm1 m fr se sy cp rs bms), hn, hexp => by
    simp only [GTy.nestedMutShapeOkGen, Bool.not_eq_true'] at hn
    have ⟨h1, h2⟩ := substGTyList_allRegions_eq_nil_of_hasBorrowsOf_false hval args hn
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
      have hmem := List.mem_of_find?_eq_some hf
      have heq : tp.id = α := beq_iff_eq.mp (List.find?_some (p := fun tp : TyParamDecl => tp.id == α) hf)
      subst heq
      by_cases hnb : tp.noBorrows = true
      · have hb := (hval tp hmem).2.2.2.2.2.2.2.2.2.1 hnb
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

theorem substGTySym_containsRegion_iff {tps : List TyParamDecl} {fnRegs : List LLBC.RegionVar}
    {θ : TySubst} (hval : ValidTySubst tps fnRegs θ)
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
    substGTySym_allRegions_eq_flatMap hval himp himp_uniq τ hn hexp, List.mem_flatMap]
  constructor
  · rintro ⟨r, hr, hc⟩
    exact ⟨r, (containsRegion_gen_iff_mem_allRegionsGen himp_none r τ).mpr hr, hc⟩
  · rintro ⟨r, hr, hc⟩
    exact ⟨r, (containsRegion_gen_iff_mem_allRegionsGen himp_none r τ).mp hr, hc⟩

theorem substGState_pushAbsList {tps : List TyParamDecl} {θ : TySubst}
    (Ω : GState) (newAbs : List GRegionAbs)
    (hno_old : ∀ A ∈ Ω.abs, ∀ B ∈ newAbs, B.absId ∉ A.waitsOn ∧ B.absId ∉ A.edgeOutIds)
    (hno_new : ∀ B ∈ newAbs, ∀ A ∈ Ω.abs, A.absId ∉ B.waitsOn ∧ A.absId ∉ B.edgeOutIds) :
    substGState tps θ (Ω.pushAbsList newAbs) =
      (substGState tps θ Ω).pushAbsList
        (newAbs.filterMap (substGRegionAbs? tps θ ((newAbs.filter (fun B => !B.isErased tps θ)).map GRegionAbs.absId))) := by
  let kOld := (Ω.abs.filter (fun A => !A.isErased tps θ)).map GRegionAbs.absId
  let kNew := (newAbs.filter (fun B => !B.isErased tps θ)).map GRegionAbs.absId
  have hkAll : ((Ω.abs ++ newAbs).filter (fun A => !A.isErased tps θ)).map GRegionAbs.absId = kOld ++ kNew := by
    simp [kOld, kNew, List.filter_append, List.map_append]
  have hfOld : ∀ A ∈ Ω.abs, substGRegionAbs? tps θ (kOld ++ kNew) A = substGRegionAbs? tps θ kOld A := by
    intro A hA
    unfold substGRegionAbs? substGRegionAbsWith?
    cases he : A.isErased tps θ
    · simp only [Bool.false_eq_true, ↓reduceIte]
      have hw : A.waitsOn.filter (fun id => (kOld ++ kNew).contains id) = A.waitsOn.filter (fun id => kOld.contains id) := by
        apply List.filter_congr; intro x hx
        have hnot : x ∉ kNew := by
          intro hm; simp only [kNew, List.mem_map, List.mem_filter] at hm
          obtain ⟨B, ⟨hB, _⟩, rfl⟩ := hm
          exact (hno_old A hA B hB).1 hx
        simp [hnot]
      have hed : A.edgeOutIds.filter (fun id => (kOld ++ kNew).contains id) = A.edgeOutIds.filter (fun id => kOld.contains id) := by
        apply List.filter_congr; intro x hx
        have hnot : x ∉ kNew := by
          intro hm; simp only [kNew, List.mem_map, List.mem_filter] at hm
          obtain ⟨B, ⟨hB, _⟩, rfl⟩ := hm
          exact (hno_old A hA B hB).2 hx
        simp [hnot]
      rw [hw, hed]
    · simp
  have hfNew : ∀ B ∈ newAbs, substGRegionAbs? tps θ (kOld ++ kNew) B = substGRegionAbs? tps θ kNew B := by
    intro B hB
    unfold substGRegionAbs? substGRegionAbsWith?
    cases he : B.isErased tps θ
    · simp only [Bool.false_eq_true, ↓reduceIte]
      have hw : B.waitsOn.filter (fun id => (kOld ++ kNew).contains id) = B.waitsOn.filter (fun id => kNew.contains id) := by
        apply List.filter_congr; intro x hx
        have hnot : x ∉ kOld := by
          intro hm; simp only [kOld, List.mem_map, List.mem_filter] at hm
          obtain ⟨A, ⟨hA, _⟩, rfl⟩ := hm
          exact (hno_new B hB A hA).1 hx
        simp [hnot]
      have hed : B.edgeOutIds.filter (fun id => (kOld ++ kNew).contains id) = B.edgeOutIds.filter (fun id => kNew.contains id) := by
        apply List.filter_congr; intro x hx
        have hnot : x ∉ kOld := by
          intro hm; simp only [kOld, List.mem_map, List.mem_filter] at hm
          obtain ⟨A, ⟨hA, _⟩, rfl⟩ := hm
          exact (hno_new B hB A hA).2 hx
        simp [hnot]
      rw [hw, hed]
    · simp
  have hfm : ∀ {α β : Type _} (f g : α → Option β) (xs : List α),
      (∀ x ∈ xs, f x = g x) → xs.filterMap f = xs.filterMap g := by
    intro α β f g xs hfg
    induction xs with
    | nil => rfl
    | cons x xs ih =>
      rw [List.filterMap_cons, List.filterMap_cons, hfg x List.mem_cons_self]
      cases g x
      · exact ih (fun y hy => hfg y (List.mem_cons_of_mem x hy))
      · dsimp only; congr 1; exact ih (fun y hy => hfg y (List.mem_cons_of_mem x hy))
  simp only [substGState, substGStateWith, GState.pushAbsList, LLBCSharp.State.pushAbsList,
    List.filterMap_append]
  congr 1
  rw [hkAll]
  congr 1
  · exact hfm _ _ _ hfOld
  · exact hfm _ _ _ hfNew

end SubstInstSig
open SubstInstSig

end CallHelpers

open SubstInstSig

/-! ## Section 4b: `WellTypedArgGen`, `ProjInputGen`, `ProjOutputGen` -/

section ArgAndProj

def GVal.noRawPtrRegionsOf (tps : List TyParamDecl) : GVal → Bool
  | .lit _ | .unit => true
  | .pair v₀ v₁ => v₀.noRawPtrRegionsOf tps && v₁.noRawPtrRegionsOf tps
  | .left v τ₁' | .right τ₁' v => v.noRawPtrRegionsOf tps && τ₁'.noRawPtrRegionsOf tps
  | .borrowMut _ v | .loanShr _ v => v.noRawPtrRegionsOf tps
  | .bot τ | .ignored τ | .sym _ τ | .symB _ τ | .loanMut _ τ | .borrowShr _ τ | .resBorrowMut _ τ =>
    τ.noRawPtrRegionsOf tps

namespace SubstInstSig

theorem substGTySym_isSymProjHead {θ : TySubst} :
    ∀ {τ : GTy}, τ.isSymProjHeadGen = true → (substGTySym θ τ).isSymProjHead = true
  | .sum _ _, _ => by simp [substGTySym_sum, LLBCSharp.Ty.isSymProjHead]
  | .adt _, _ => by simp [substGTySym, substGTy, LLBCSharp.toSymbolicTy, LLBCSharp.Ty.isSymProjHead]
  | .bool, h | .int, h | .unit, h | .rawPtr _, h | .pair _ _, h | .ref _ _, h | .refMut _ _, h
  | .unsafeCell _, h | .tvar _, h => by cases h

theorem flatTvarShapeOk_isSymProjHead {tps : List TyParamDecl} {θ : TySubst}
    (hflat_tvar : ∀ tp ∈ tps, SubstInstSig.flatTvarShapeOk false (LLBCSharp.toSymbolicTy (θ tp.id)) = true)
    (α : TyVar) (hbor : (substGTySym θ (.tvar α)).hasBorrows = true)
    (hbound : (tps.find? (·.id == α)).isSome = true) :
    (substGTySym θ (.tvar α)).isSymProjHead = true := by
  cases hf : tps.find? (·.id == α) with
  | none => rw [hf] at hbound; cases hbound
  | some tp =>
    have hmem := List.mem_of_find?_eq_some hf
    have heq : tp.id = α := beq_iff_eq.mp (List.find?_some (p := fun tp : TyParamDecl => tp.id == α) hf)
    subst heq
    have hok := hflat_tvar tp hmem
    simp only [SubstInstSig.flatTvarShapeOk, Bool.false_and, Bool.or_false, Bool.or_eq_true,
      Bool.not_eq_true'] at hok
    rcases hok with hb_f | hsh
    · rw [substGTySym, substGTy] at hbor; rw [hbor] at hb_f; cases hb_f
    · exact hsh

theorem llbcHasBorrows_false_imp_hasNestedMut_false :
    ∀ (τ : LLBCSharp.Ty), τ.hasBorrows = false → τ.hasNestedMut = false
  | .bool, _ | .int, _ | .unit, _ | .rawPtr _, _ | .adt _, _ => rfl
  | .pair τ₀ τ₁, h | .sum τ₀ τ₁, h => by
    simp only [LLBCSharp.Ty.hasBorrows, Bool.or_eq_false_iff] at h
    simp [LLBCSharp.Ty.hasNestedMut, llbcHasBorrows_false_imp_hasNestedMut_false τ₀ h.1,
      llbcHasBorrows_false_imp_hasNestedMut_false τ₁ h.2]
  | .ref _ _, h | .refMut _ _, h => by simp [LLBCSharp.Ty.hasBorrows] at h
  | .unsafeCell τ₀, h => llbcHasBorrows_false_imp_hasNestedMut_false τ₀ h

theorem flatMut_imp_hasNestedMut_false :
    ∀ (τ : LLBCSharp.Ty), τ.flatMut = true → τ.hasNestedMut = false
  | .bool, _ | .int, _ | .unit, _ | .rawPtr _, _ | .adt _, _ => rfl
  | .pair τ₀ τ₁, h | .sum τ₀ τ₁, h => by
    simp only [LLBCSharp.Ty.flatMut, Bool.and_eq_true] at h
    simp [LLBCSharp.Ty.hasNestedMut, flatMut_imp_hasNestedMut_false τ₀ h.1,
      flatMut_imp_hasNestedMut_false τ₁ h.2]
  | .ref _ τ₀, h => flatMut_imp_hasNestedMut_false τ₀ h
  | .refMut _ τ₀, h | .unsafeCell τ₀, h => by
    simp only [LLBCSharp.Ty.flatMut, Bool.not_eq_true'] at h
    simp [LLBCSharp.Ty.hasNestedMut, h, llbcHasBorrows_false_imp_hasNestedMut_false τ₀ h]

end SubstInstSig
open SubstInstSig

theorem wellTypedArgGen_hasBorrows_false_plain {tps : List TyParamDecl} {fnRegs : List LLBC.RegionVar}
    {θ : TySubst} (hval : ValidTySubst tps fnRegs θ) {Ω : GState} {regions : List LLBC.RegionVar} :
    ∀ {allowAny : Bool} {v : GVal} {τ : GTy},
      WellTypedArgGen tps Ω regions allowAny v τ →
      v.noRawPtrRegionsOf tps = true → τ.noRawPtrRegionsOf tps = true →
      (substGTySym θ τ).hasBorrows = false →
      (substGVal θ v).isPlainVal = true ∧
      (substGVal θ v).sizeof = (substGTySym θ τ).sizeof ∧
      (substGVal θ v).ty = substGTySym θ τ := by
  intro allowAny v τ hw
  induction hw with
  | @symbolic _ v τ _ hplain hsz hty =>
    intro _ _ _
    exact ⟨substGValWith_isPlainVal_of_isPlain false (fun _ => 0) θ hplain,
      substGValWith_sizeof_of_sizeEq false (fun _ => 0) θ (sizeEqBool_sound hsz),
      by rw [substGVal_ty_of_isPlain θ v hplain, hty]⟩
  | pair _ _ ih₀ ih₁ =>
    intro hnv hnt hb
    simp only [GVal.noRawPtrRegionsOf, Bool.and_eq_true] at hnv
    simp only [GTy.noRawPtrRegionsOf, Bool.and_eq_true] at hnt
    simp only [substGTySym_pair, LLBCSharp.Ty.hasBorrows, Bool.or_eq_false_iff] at hb
    have r₀ := ih₀ hnv.1 hnt.1 hb.1
    have r₁ := ih₁ hnv.2 hnt.2 hb.2
    refine ⟨by dsimp only [substGVal, substGValWith, LLBCSharp.Val.isPlainVal]; erw [r₀.1, r₁.1]; rfl,
      by dsimp only [substGVal, substGValWith, LLBCSharp.Val.sizeof]; erw [r₀.2.1, r₁.2.1]; simp [substGTySym_pair, LLBCSharp.Ty.sizeof],
      by dsimp only [substGVal, substGValWith, LLBCSharp.Val.ty]; erw [r₀.2.2, r₁.2.2]; simp [substGTySym_pair]⟩
  | @sumLeft _ _ τ₁' τ₀ τ₁ _ heq₁ ih =>
    intro hnv hnt hb
    simp only [GVal.noRawPtrRegionsOf, Bool.and_eq_true] at hnv
    simp only [GTy.noRawPtrRegionsOf, Bool.and_eq_true] at hnt
    simp only [substGTySym_sum, LLBCSharp.Ty.hasBorrows, Bool.or_eq_false_iff] at hb
    have r₀ := ih hnv.1 hnt.1 hb.1
    have heq1' := eqUpToRegions_substGTySym_of_eqUpToRegions heq₁ θ
    have hnr1' := substGTySym_noRawPtrRegions hval τ₁ hnt.2
    have hτ1eq := eq_of_eqUpToRegions_of_hasBorrows_false heq1' hb.2 hnr1'
    have hsz1 : (substGTySym θ τ₁').sizeof = (substGTySym θ τ₁).sizeof := by rw [hτ1eq]
    refine ⟨by dsimp only [substGVal, substGValWith, LLBCSharp.Val.isPlainVal]; exact r₀.1,
      by dsimp only [substGVal, substGValWith, LLBCSharp.Val.sizeof]; erw [r₀.2.1]; simp [LLBCSharp.Ty.sizeof, substGTySym_sum, hsz1],
      by dsimp only [substGVal, substGValWith, LLBCSharp.Val.ty]; erw [r₀.2.2]; simp [substGTySym_sum, hτ1eq]⟩
  | @sumRight _ _ τ₀' τ₀ τ₁ _ heq₀ ih =>
    intro hnv hnt hb
    simp only [GVal.noRawPtrRegionsOf, Bool.and_eq_true] at hnv
    simp only [GTy.noRawPtrRegionsOf, Bool.and_eq_true] at hnt
    simp only [substGTySym_sum, LLBCSharp.Ty.hasBorrows, Bool.or_eq_false_iff] at hb
    have r₁ := ih hnv.1 hnt.2 hb.2
    have heq0' := eqUpToRegions_substGTySym_of_eqUpToRegions heq₀ θ
    have hnr0' := substGTySym_noRawPtrRegions hval τ₀ hnt.1
    have hτ0eq := eq_of_eqUpToRegions_of_hasBorrows_false heq0' hb.1 hnr0'
    have hsz0 : (substGTySym θ τ₀').sizeof = (substGTySym θ τ₀).sizeof := by rw [hτ0eq]
    refine ⟨by dsimp only [substGVal, substGValWith, LLBCSharp.Val.isPlainVal]; exact r₁.1,
      by dsimp only [substGVal, substGValWith, LLBCSharp.Val.sizeof]; erw [r₁.2.1]; simp [LLBCSharp.Ty.sizeof, substGTySym_sum, hsz0],
      by dsimp only [substGVal, substGValWith, LLBCSharp.Val.ty]; erw [r₁.2.2]; simp [substGTySym_sum, hτ0eq]⟩
  | shared _ _ _ _ _ _ | staticShared _ _ _ _ _ _ _ _ _ _ _ =>
    intro _ _ hb
    simp [substGTySym_ref, LLBCSharp.Ty.hasBorrows] at hb
  | mutPlain _ _ _ _ _ | mutNested _ _ _ _ _ | staticMut _ _ _ _ _ _ _ _ _ _ =>
    intro _ _ hb
    simp [substGTySym_refMut, LLBCSharp.Ty.hasBorrows] at hb
  | @symProj _ σ τ_sv τ _ _ _ heq _ _ _ =>
    intro _ hnt hb
    have heq' := eqUpToRegions_substGTySym_of_eqUpToRegions heq θ
    have hnr' := substGTySym_noRawPtrRegions hval τ hnt
    have hτeq := eq_of_eqUpToRegions_of_hasBorrows_false heq' hb hnr'
    dsimp only [substGVal, substGValWith]
    rw [hτeq, hb]
    simp [LLBCSharp.Val.isPlainVal, LLBCSharp.Val.sizeof, LLBCSharp.Val.ty]

namespace SubstInstSig

mutual
theorem noRawPtrRegionsGenList_eq_of {tps : List TyParamDecl} (hne : tps ≠ []) :
    ∀ (l : GTyList), l.noRawPtrRegionsGen tps = l.noRawPtrRegionsOf tps
  | .nil => rfl
  | .cons τ τs => by
    simp [GTyList.noRawPtrRegionsGen, GTyList.noRawPtrRegionsOf,
      noRawPtrRegionsGen_eq_of hne τ, noRawPtrRegionsGenList_eq_of hne τs]

theorem noRawPtrRegionsGenAdt_eq_of {tps : List TyParamDecl} (hne : tps ≠ []) :
    ∀ (s : GAdtSpec), s.noRawPtrRegionsGen tps = s.noRawPtrRegionsOf tps
  | .mk _ args _ _ _ _ _ _ _ _ => noRawPtrRegionsGenList_eq_of hne args

theorem noRawPtrRegionsGen_eq_of {tps : List TyParamDecl} (hne : tps ≠ []) :
    ∀ (τ : GTy), τ.noRawPtrRegionsGen tps = τ.noRawPtrRegionsOf tps
  | .bool | .int | .unit => rfl
  | .pair τ₀ τ₁ | .sum τ₀ τ₁ => by
    simp [GTy.noRawPtrRegionsGen, GTy.noRawPtrRegionsOf,
      noRawPtrRegionsGen_eq_of hne τ₀, noRawPtrRegionsGen_eq_of hne τ₁]
  | .ref _ τ₀ | .refMut _ τ₀ | .unsafeCell τ₀ | .rawPtr τ₀ => by
    simp [GTy.noRawPtrRegionsGen, GTy.noRawPtrRegionsOf, noRawPtrRegionsGen_eq_of hne τ₀]
  | .adt s => noRawPtrRegionsGenAdt_eq_of hne s
  | .tvar α => by
    have hem : tps.isEmpty = false := List.isEmpty_eq_false_iff.mpr hne
    simp [GTy.noRawPtrRegionsGen, GTy.noRawPtrRegionsOf, hem]
end

def ExplicitRegScoped (tps : List TyParamDecl) (θ : TySubst) (r : LLBC.RegionVar) : Prop :=
  (∀ tp ∈ tps, tp.implicitRegion ≠ some r) ∧
  (∀ tp ∈ tps, r ∉ (LLBCSharp.toSymbolicTy (θ tp.id)).allRegions)

theorem ExplicitRegScoped.mapRegion_eq {tps : List TyParamDecl} {θ : TySubst}
    {r : LLBC.RegionVar} (h : ExplicitRegScoped tps θ r) :
    mapRegion tps θ r = [r] :=
  mapRegion_of_not_imp h.1

theorem explicitRegScoped_staticRegion {tps : List TyParamDecl} {fnRegs : List LLBC.RegionVar}
    {θ : TySubst} (hval : ValidTySubst tps fnRegs θ)
    (hnoImpStatic : tps.all (fun tp => tp.implicitRegion != some LLBCSharp.staticRegion) = true) :
    ExplicitRegScoped tps θ LLBCSharp.staticRegion := by
  refine ⟨fun tp htp => ?_, fun tp htp hmem => ?_⟩
  · have h := List.all_eq_true.mp hnoImpStatic tp htp
    simpa [bne_iff_ne] using h
  · have h := (containsRegion_llbc_iff_mem_allRegions _ LLBCSharp.staticRegion).mpr hmem
    rw [hval.not_containsStatic htp] at h; cases h

theorem mapRegion_mem_allRegs {tps : List TyParamDecl} {fnRegs : List LLBC.RegionVar}
    {θ : TySubst} (hval : ValidTySubst tps fnRegs θ)
    {r c : LLBC.RegionVar} (hc : c ∈ mapRegion tps θ r) :
    mapRegion tps θ r = [c] := by
  have hlen := mapRegion_length_le_one hval r
  cases hm : mapRegion tps θ r with
  | nil => rw [hm] at hc; cases hc
  | cons a as =>
    rw [hm] at hlen hc
    have has : as = [] := List.eq_nil_of_length_eq_zero (by simp only [List.length_cons] at hlen; omega)
    subst has
    simp only [List.mem_singleton] at hc
    subst hc
    rfl

theorem mem_implicitRegsGen_iff {tps : List TyParamDecl} {r : LLBC.RegionVar} :
    r ∈ implicitRegsGen tps ↔ ∃ tp ∈ tps, tp.noBorrows = false ∧ tp.implicitRegion = some r := by
  simp only [implicitRegsGen, List.mem_filterMap]
  constructor
  · rintro ⟨tp, htp, hmatch⟩
    cases hnb : tp.noBorrows <;> simp [hnb] at hmatch
    exact ⟨tp, htp, hnb, hmatch⟩
  · rintro ⟨tp, htp, hnb, himp_r⟩
    exact ⟨tp, htp, by simp [hnb, himp_r]⟩

theorem mapRegion_inj_of_allRegs {tps : List TyParamDecl} {fnRegs : List LLBC.RegionVar}
    {θ : TySubst} (hval : ValidTySubst tps fnRegs θ)
    (himp_uniq : ∀ tp ∈ tps, ∀ tp' ∈ tps, tp'.id ≠ tp.id →
      tp.implicitRegion.isSome → tp'.implicitRegion ≠ tp.implicitRegion)
    (htp_uniq : ∀ tp₁ ∈ tps, ∀ tp₂ ∈ tps, tp₁.id = tp₂.id → tp₁.implicitRegion = tp₂.implicitRegion)
    {sigRegs : List LLBC.RegionVar}
    (hreg_disj : ∀ r ∈ sigRegs, ExplicitRegScoped tps θ r) :
    ∀ r₁ ∈ sigRegs ++ implicitRegsGen tps, ∀ r₂ ∈ sigRegs ++ implicitRegsGen tps,
      ∀ c, c ∈ mapRegion tps θ r₁ → c ∈ mapRegion tps θ r₂ → r₁ = r₂ := by
  intro r₁ hr₁ r₂ hr₂ c hc₁ hc₂
  by_cases hne : r₁ = r₂
  · exact hne
  · exfalso
    simp only [List.mem_append, mem_implicitRegsGen_iff] at hr₁ hr₂
    rcases hr₁ with hs₁ | ⟨tp₁, htp₁, _, himp₁⟩
    · rw [(hreg_disj r₁ hs₁).mapRegion_eq, List.mem_singleton] at hc₁
      rcases hr₂ with hs₂ | ⟨tp₂, htp₂, _, himp₂⟩
      · rw [(hreg_disj r₂ hs₂).mapRegion_eq, List.mem_singleton] at hc₂; exact hne (hc₁ ▸ hc₂)
      · rw [mapRegion_of_tvar himp_uniq htp₂ himp₂] at hc₂
        exact (hreg_disj r₁ hs₁).2 tp₂ htp₂ (hc₁ ▸ hc₂)
    · rw [mapRegion_of_tvar himp_uniq htp₁ himp₁] at hc₁
      rcases hr₂ with hs₂ | ⟨tp₂, htp₂, _, himp₂⟩
      · rw [(hreg_disj r₂ hs₂).mapRegion_eq, List.mem_singleton] at hc₂
        exact (hreg_disj r₂ hs₂).2 tp₁ htp₁ (hc₂ ▸ hc₁)
      · rw [mapRegion_of_tvar himp_uniq htp₂ himp₂] at hc₂
        have hne_id : tp₂.id ≠ tp₁.id := fun heq => hne (by
          have h := htp_uniq tp₂ htp₂ tp₁ htp₁ heq
          rw [himp₁, himp₂] at h; exact (Option.some.inj h).symm)
        exact (hval tp₁ htp₁).2.2.2.2.2.2.2.2.2.2.2.1 tp₂ htp₂ hne_id c hc₁ hc₂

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

theorem flatMap_mapRegion_nodup {tps : List TyParamDecl} {fnRegs : List LLBC.RegionVar}
    {θ : TySubst} (hval : ValidTySubst tps fnRegs θ)
    (himp_uniq : ∀ tp ∈ tps, ∀ tp' ∈ tps, tp'.id ≠ tp.id →
      tp.implicitRegion.isSome → tp'.implicitRegion ≠ tp.implicitRegion)
    (htp_uniq : ∀ tp₁ ∈ tps, ∀ tp₂ ∈ tps, tp₁.id = tp₂.id → tp₁.implicitRegion = tp₂.implicitRegion)
    (himp_nd : (implicitRegsGen tps).Nodup)
    {sigRegs : List LLBC.RegionVar} (hsig_nd : sigRegs.Nodup)
    (hreg_disj : ∀ r ∈ sigRegs, ExplicitRegScoped tps θ r) :
    ((sigRegs ++ implicitRegsGen tps).flatMap (mapRegion tps θ)).Nodup := by
  have hall_nd : (sigRegs ++ implicitRegsGen tps).Nodup := by
    rw [List.nodup_append]
    refine ⟨hsig_nd, himp_nd, ?_⟩
    intro r₁ hr₁ r₂ hr₂ heq; subst heq
    rw [mem_implicitRegsGen_iff] at hr₂
    obtain ⟨tp, htp, _, himp_r⟩ := hr₂
    exact (hreg_disj r₁ hr₁).1 tp htp himp_r
  have hinj := mapRegion_inj_of_allRegs hval himp_uniq htp_uniq hreg_disj
  generalize hall_eq : sigRegs ++ implicitRegsGen tps = allRegs at hall_nd hinj
  clear hsig_nd himp_nd hall_eq
  induction allRegs with
  | nil => simp
  | cons x xs ih =>
    simp only [List.nodup_cons] at hall_nd
    rw [List.flatMap_cons, List.nodup_append]
    refine ⟨?_, ih hall_nd.2 (fun r₁ hr₁ r₂ hr₂ => hinj r₁ (by simp [hr₁]) r₂ (by simp [hr₂])), ?_⟩
    · have hlen := mapRegion_length_le_one hval x
      cases hm : mapRegion tps θ x with
      | nil => exact List.nodup_nil
      | cons a as =>
        rw [hm] at hlen
        have has : as = [] := List.eq_nil_of_length_eq_zero (by simp only [List.length_cons] at hlen; omega)
        subst has; simp
    · intro c hc₁ c₂ hc₂ heq; subst heq
      rw [List.mem_flatMap] at hc₂
      obtain ⟨y, hy, hcy⟩ := hc₂
      have heq := hinj x List.mem_cons_self y (List.mem_cons_of_mem x hy) c hc₁ hcy
      subst heq
      exact hall_nd.1 hy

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

theorem foldl_combineAdtBackTys_none {nm : LLBC.AdtName} {c : LLBC.RegionVar} :
    ∀ (pairs : List (LLBC.RegionVar × Option LLBC.ModelTy)),
      (∀ ρ m, (ρ, some m) ∈ pairs → ρ ≠ c) →
      pairs.foldl (fun acc (ρ, bm) => match bm with
        | some m => if [c].contains ρ then LLBCSharp.combinePairBackTy acc (some (LLBCSharp.modelTyToBackDataTy nm m)) else acc
        | none => acc) none = none
  | [], _ => rfl
  | (ρ, none) :: rest, h => foldl_combineAdtBackTys_none rest (fun ρ' m' hm => h ρ' m' (by simp [hm]))
  | (ρ, some m) :: rest, h => by
    have hne : ρ ≠ c := h ρ m List.mem_cons_self
    have hc : ([c].contains ρ) = false := by simp [hne]
    dsimp only [List.foldl_cons]
    rw [hc]
    exact foldl_combineAdtBackTys_none rest (fun ρ' m' hm => h ρ' m' (by simp [hm]))

mutual
theorem giveBackDataTyLLBC_none_of_not_mem_allRegions {c : LLBC.RegionVar} :
    ∀ (τ : LLBC.Ty), c ∉ τ.allRegions → LLBCSharp.giveBackDataTyLLBC? [c] τ = none
  | .bool, _ | .int, _ | .unit, _ | .rawPtr _, _ | .ref _ _, _ | .unsafeCell _, _ => rfl
  | .pair τ₀ τ₁, h => by
    simp only [LLBC.Ty.allRegions, List.mem_append, not_or] at h
    simp [LLBCSharp.giveBackDataTyLLBC?, giveBackDataTyLLBC_none_of_not_mem_allRegions τ₀ h.1,
      giveBackDataTyLLBC_none_of_not_mem_allRegions τ₁ h.2, LLBCSharp.combinePairBackTy]
  | .sum τ₀ τ₁, h => by
    simp only [LLBC.Ty.allRegions, List.mem_append, not_or] at h
    simp [LLBCSharp.giveBackDataTyLLBC?, giveBackDataTyLLBC_none_of_not_mem_allRegions τ₀ h.1,
      giveBackDataTyLLBC_none_of_not_mem_allRegions τ₁ h.2]
  | .refMut ρ τ₀, h => by
    simp only [LLBC.Ty.allRegions, List.mem_cons, not_or] at h
    simp [LLBCSharp.giveBackDataTyLLBC?, Ne.symm h.1,
      giveBackDataTyLLBC_none_of_not_mem_allRegions τ₀ h.2]
  | .adt s, h => by
    rcases s with ⟨nm, args, _, _, _, rs, bms⟩
    simp only [LLBC.Ty.allRegions, LLBC.AdtSpec.allRegions, List.mem_append, not_or] at h
    have hargs := giveBackDataTyList_none_of_not_mem_allRegions args h.2
    have hregBack : (rs.zip bms).foldl (fun acc (ρ, bm) => match bm with
        | some m => if [c].contains ρ then LLBCSharp.combinePairBackTy acc (some (LLBCSharp.modelTyToBackDataTy nm m)) else acc
        | none => acc) none = none := by
      apply foldl_combineAdtBackTys_none
      intro ρ _ hm hceq; subst hceq
      exact h.1 ((List.of_mem_zip hm).1)
    dsimp only [LLBCSharp.giveBackDataTyLLBC?, LLBCSharp.combineAdtBackTys]
    erw [hregBack, hargs]; rfl

theorem giveBackDataTyList_none_of_not_mem_allRegions {c : LLBC.RegionVar} :
    ∀ (l : LLBC.TyList), c ∉ l.allRegions → LLBCSharp.giveBackDataTyList? [c] l = none
  | .nil, _ => rfl
  | .cons τ τs, h => by
    simp only [LLBC.TyList.allRegions, List.mem_append, not_or] at h
    simp [LLBCSharp.giveBackDataTyList?, giveBackDataTyLLBC_none_of_not_mem_allRegions τ h.1,
      giveBackDataTyList_none_of_not_mem_allRegions τs h.2, LLBCSharp.combinePairBackTy]
end

theorem eraseTyData_toSymbolicTy :
    ∀ (τ : LLBC.Ty), LLBCSharp.eraseTyData (LLBCSharp.toSymbolicTy τ) = LLBC.eraseTyDataLLBC τ
  | .bool | .int | .unit | .rawPtr _ | .unsafeCell _ | .adt _ => rfl
  | .ref _ τ₀ | .refMut _ τ₀ => by
    simp [LLBCSharp.toSymbolicTy, LLBC.eraseTyDataLLBC, eraseTyData_toSymbolicTy τ₀]
  | .pair τ₀ τ₁ => by
    simp [LLBCSharp.toSymbolicTy, LLBC.eraseTyDataLLBC,
      eraseTyData_toSymbolicTy τ₀, eraseTyData_toSymbolicTy τ₁]
  | .sum τ₀ τ₁ => by
    simp [LLBCSharp.toSymbolicTy, LLBC.eraseTyDataLLBC,
      eraseTyData_toSymbolicTy τ₀, eraseTyData_toSymbolicTy τ₁]

theorem giveBackDataTy_toSymbolicTy_eq_llbc (R : List LLBC.RegionVar) :
    ∀ (τ : LLBC.Ty), LLBCSharp.giveBackDataTy? R (LLBCSharp.toSymbolicTy τ) = LLBCSharp.giveBackDataTyLLBC? R τ
  | .bool | .int | .unit | .rawPtr _ | .ref _ _ | .unsafeCell _ => rfl
  | .refMut ρ τ₀ => by
    dsimp only [LLBCSharp.toSymbolicTy, LLBCSharp.giveBackDataTy?, LLBCSharp.giveBackDataTyLLBC?]
    cases R.contains ρ <;> simp [giveBackDataTy_toSymbolicTy_eq_llbc R τ₀, eraseTyData_toSymbolicTy]
  | .pair τ₀ τ₁ => by
    simp [LLBCSharp.toSymbolicTy, LLBCSharp.giveBackDataTy?, LLBCSharp.giveBackDataTyLLBC?,
      giveBackDataTy_toSymbolicTy_eq_llbc R τ₀, giveBackDataTy_toSymbolicTy_eq_llbc R τ₁]
  | .sum τ₀ τ₁ => by
    simp [LLBCSharp.toSymbolicTy, LLBCSharp.giveBackDataTy?, LLBCSharp.giveBackDataTyLLBC?,
      giveBackDataTy_toSymbolicTy_eq_llbc R τ₀, giveBackDataTy_toSymbolicTy_eq_llbc R τ₁]
  | .adt _ => rfl

theorem giveBackDataTy_none_of_not_mem_allRegions {c : LLBC.RegionVar} :
    ∀ (τ : LLBCSharp.Ty), c ∉ τ.allRegions → LLBCSharp.giveBackDataTy? [c] τ = none
  | .bool, _ | .int, _ | .unit, _ | .rawPtr _, _ | .ref _ _, _ | .unsafeCell _, _ => rfl
  | .pair τ₀ τ₁, h => by
    simp only [LLBCSharp.Ty.allRegions, List.mem_append, not_or] at h
    simp [LLBCSharp.giveBackDataTy?, giveBackDataTy_none_of_not_mem_allRegions τ₀ h.1,
      giveBackDataTy_none_of_not_mem_allRegions τ₁ h.2, LLBCSharp.combinePairBackTy]
  | .sum τ₀ τ₁, h => by
    simp only [LLBCSharp.Ty.allRegions, List.mem_append, not_or] at h
    simp [LLBCSharp.giveBackDataTy?, giveBackDataTy_none_of_not_mem_allRegions τ₀ h.1,
      giveBackDataTy_none_of_not_mem_allRegions τ₁ h.2]
  | .refMut ρ τ₀, h => by
    simp only [LLBCSharp.Ty.allRegions, List.mem_cons, not_or] at h
    simp [LLBCSharp.giveBackDataTy?, Ne.symm h.1, giveBackDataTy_none_of_not_mem_allRegions τ₀ h.2]
  | .adt s, h => by
    have hll := giveBackDataTyLLBC_none_of_not_mem_allRegions (.adt s)
      (by simpa [LLBC.Ty.allRegions, LLBCSharp.Ty.allRegions] using h)
    simpa [LLBCSharp.giveBackDataTy?, LLBCSharp.giveBackDataTyLLBC?] using hll

mutual
theorem hasMutBorrowsInGen_false_imp_giveBackList_none {tps : List TyParamDecl}
    {fnRegs : List LLBC.RegionVar} {θ : TySubst} (hval : ValidTySubst tps fnRegs θ)
    (himp_uniq : ∀ tp ∈ tps, ∀ tp' ∈ tps, tp'.id ≠ tp.id →
      tp.implicitRegion.isSome → tp'.implicitRegion ≠ tp.implicitRegion)
    (htp_uniq : ∀ tp₁ ∈ tps, ∀ tp₂ ∈ tps, tp₁.id = tp₂.id → tp₁.implicitRegion = tp₂.implicitRegion)
    {sigRegs : List LLBC.RegionVar} (hreg_disj : ∀ r ∈ sigRegs, ExplicitRegScoped tps θ r)
    {r c : LLBC.RegionVar} (hr : r ∈ sigRegs ++ implicitRegsGen tps) (hc : c ∈ mapRegion tps θ r) :
    ∀ (l : GTyList), l.hasMutBorrowsInGen tps [r] = false →
      (∀ ρ ∈ l.allExplicitRegions, ExplicitRegScoped tps θ ρ) →
      LLBCSharp.giveBackDataTyList? [c] (substGTyList θ l) = none
  | .nil, _, _ => by simp [substGTyList, LLBCSharp.giveBackDataTyList?]
  | .cons τ τs, hmut, hexp => by
    simp only [GTyList.hasMutBorrowsInGen, Bool.or_eq_false_iff] at hmut
    simp only [GTyList.allExplicitRegions, List.mem_append] at hexp
    have h0 := hasMutBorrowsInGen_false_imp_giveBack_none hval himp_uniq htp_uniq hreg_disj hr hc τ
      hmut.1 (fun ρ hρ => hexp ρ (Or.inl hρ))
    have h1 := hasMutBorrowsInGen_false_imp_giveBackList_none hval himp_uniq htp_uniq hreg_disj hr hc τs
      hmut.2 (fun ρ hρ => hexp ρ (Or.inr hρ))
    rw [substGTySym] at h0
    dsimp only [substGTyList, LLBCSharp.giveBackDataTyList?]
    rw [← giveBackDataTy_toSymbolicTy_eq_llbc [c], h0, h1]
    rfl

theorem hasMutBorrowsInGen_false_imp_giveBack_none {tps : List TyParamDecl}
    {fnRegs : List LLBC.RegionVar} {θ : TySubst} (hval : ValidTySubst tps fnRegs θ)
    (himp_uniq : ∀ tp ∈ tps, ∀ tp' ∈ tps, tp'.id ≠ tp.id →
      tp.implicitRegion.isSome → tp'.implicitRegion ≠ tp.implicitRegion)
    (htp_uniq : ∀ tp₁ ∈ tps, ∀ tp₂ ∈ tps, tp₁.id = tp₂.id → tp₁.implicitRegion = tp₂.implicitRegion)
    {sigRegs : List LLBC.RegionVar} (hreg_disj : ∀ r ∈ sigRegs, ExplicitRegScoped tps θ r)
    {r c : LLBC.RegionVar} (hr : r ∈ sigRegs ++ implicitRegsGen tps) (hc : c ∈ mapRegion tps θ r) :
    ∀ (τ : GTy), τ.hasMutBorrowsInGen tps [r] = false →
      (∀ ρ ∈ τ.allExplicitRegions, ExplicitRegScoped tps θ ρ) →
      LLBCSharp.giveBackDataTy? [c] (substGTySym θ τ) = none
  | .bool, _, _ | .int, _, _ | .unit, _, _ | .rawPtr _, _, _ => by
    simp [substGTySym, substGTy, LLBCSharp.toSymbolicTy, LLBCSharp.giveBackDataTy?]
  | .pair τ₀ τ₁, hmut, hexp => by
    simp only [GTy.hasMutBorrowsInGen, Bool.or_eq_false_iff] at hmut
    simp only [GTy.allExplicitRegions, List.mem_append] at hexp
    have h0 := hasMutBorrowsInGen_false_imp_giveBack_none hval himp_uniq htp_uniq hreg_disj hr hc τ₀
      hmut.1 (fun ρ hρ => hexp ρ (Or.inl hρ))
    have h1 := hasMutBorrowsInGen_false_imp_giveBack_none hval himp_uniq htp_uniq hreg_disj hr hc τ₁
      hmut.2 (fun ρ hρ => hexp ρ (Or.inr hρ))
    simp [substGTySym_pair, LLBCSharp.giveBackDataTy?, h0, h1, LLBCSharp.combinePairBackTy]
  | .sum τ₀ τ₁, hmut, hexp => by
    simp only [GTy.hasMutBorrowsInGen, Bool.or_eq_false_iff] at hmut
    simp only [GTy.allExplicitRegions, List.mem_append] at hexp
    have h0 := hasMutBorrowsInGen_false_imp_giveBack_none hval himp_uniq htp_uniq hreg_disj hr hc τ₀
      hmut.1 (fun ρ hρ => hexp ρ (Or.inl hρ))
    have h1 := hasMutBorrowsInGen_false_imp_giveBack_none hval himp_uniq htp_uniq hreg_disj hr hc τ₁
      hmut.2 (fun ρ hρ => hexp ρ (Or.inr hρ))
    simp [substGTySym_sum, LLBCSharp.giveBackDataTy?, h0, h1]
  | .ref _ _, _, _ => by simp [substGTySym_ref, LLBCSharp.giveBackDataTy?]
  | .unsafeCell _, _, _ => by simp [substGTySym_unsafeCell, LLBCSharp.giveBackDataTy?]
  | .refMut ρ' τ₀, hmut, hexp => by
    simp only [GTy.hasMutBorrowsInGen, Bool.or_eq_false_iff, List.contains_cons,
      List.contains_nil, Bool.or_false, beq_eq_false_iff_ne, ne_eq] at hmut
    simp only [GTy.allExplicitRegions, List.mem_cons] at hexp
    have hne_c : ρ' ≠ c := fun heq => hmut.1
      (mapRegion_explicit_eq_of_mem himp_uniq hreg_disj (hexp ρ' (Or.inl rfl)) hr (heq ▸ hc)).symm
    have h0 := hasMutBorrowsInGen_false_imp_giveBack_none hval himp_uniq htp_uniq hreg_disj hr hc τ₀
      hmut.2 (fun ρ hρ => hexp ρ (Or.inr hρ))
    simp [substGTySym_refMut, LLBCSharp.giveBackDataTy?, hne_c, h0]
  | .adt s, hmut, hexp => by
    rcases s with ⟨nm, args, sz, mod, fr, se, sy, cp, rs, bms⟩
    simp only [GTy.hasMutBorrowsInGen, GAdtSpec.hasMutBorrowsInGen, Bool.or_eq_false_iff] at hmut
    simp only [GTy.allExplicitRegions, GAdtSpec.allExplicitRegions, List.mem_append] at hexp
    have hargs : LLBCSharp.giveBackDataTyList? [c] (substGTyList θ args) = none :=
      hasMutBorrowsInGen_false_imp_giveBackList_none hval himp_uniq htp_uniq hreg_disj hr hc args
        hmut.2 (fun ρ hρ => hexp ρ (Or.inr hρ))
    have hregBack : (rs.zip bms).foldl (fun acc (ρ, bm) => match bm with
        | some m => if [c].contains ρ then LLBCSharp.combinePairBackTy acc (some (LLBCSharp.modelTyToBackDataTy nm m)) else acc
        | none => acc) none = none := by
      apply foldl_combineAdtBackTys_none
      intro ρ m hm hceq; subst hceq
      obtain ⟨i, hi, hget⟩ := List.mem_iff_getElem.mp hm
      have hi_rs : i < rs.length := Nat.lt_of_lt_of_le (by simpa using hi) (Nat.min_le_left _ _)
      have hi_bms : i < bms.length := Nat.lt_of_lt_of_le (by simpa using hi) (Nat.min_le_right _ _)
      have hrs_i : rs[i]? = some ρ := by rw [List.getElem?_eq_getElem hi_rs]; simpa using congrArg Prod.fst hget
      have hbms_i : bms[i]? = some (some m) := by rw [List.getElem?_eq_getElem hi_bms]; simpa using congrArg Prod.snd hget
      have hρ_rs : ρ ∈ rs := (Option.some.inj (List.getElem?_eq_getElem hi_rs ▸ hrs_i)) ▸ List.getElem_mem hi_rs
      have hr_eq : r = ρ := mapRegion_explicit_eq_of_mem himp_uniq hreg_disj (hexp ρ (Or.inl hρ_rs)) hr hc
      have hfalse := hmut.1
      rw [Bool.eq_false_iff, ne_eq, List.any_eq_true] at hfalse
      apply hfalse
      refine ⟨i, List.mem_range.mpr hi_rs, ?_⟩
      simp [hrs_i, hbms_i, hr_eq]
    dsimp only [substGTySym, substGTy, LLBCSharp.toSymbolicTy, substGAdtSpec,
      LLBCSharp.giveBackDataTy?, LLBCSharp.giveBackDataTyLLBC?, LLBCSharp.combineAdtBackTys]
    erw [hregBack, hargs]
    rfl
  | .tvar α, hmut, _ => by
    dsimp only [GTy.hasMutBorrowsInGen] at hmut
    cases hf : tps.find? (·.id == α) with
    | none => rw [hf] at hmut; cases hmut
    | some tp =>
      have hmem := List.mem_of_find?_eq_some hf
      have heq : tp.id = α := beq_iff_eq.mp (List.find?_some (p := fun tp : TyParamDecl => tp.id == α) hf)
      subst heq
      apply giveBackDataTy_none_of_not_mem_allRegions
      cases hnb : tp.noBorrows
      · cases himp_r : tp.implicitRegion with
        | none => simp [hf, hnb, himp_r] at hmut
        | some r_tp =>
          simp only [hf, hnb, Bool.false_eq_true, ↓reduceIte, himp_r, List.contains_cons,
            List.contains_nil, Bool.or_false, beq_eq_false_iff_ne, ne_eq] at hmut
          intro hc_mem
          have hc_tp : c ∈ mapRegion tps θ r_tp := by
            rw [mapRegion_of_tvar himp_uniq hmem himp_r]
            simpa [substGTySym, substGTy, toSymbolicTy_allRegions_eq_llbc] using hc_mem
          have hrt_mem : r_tp ∈ sigRegs ++ implicitRegsGen tps :=
            List.mem_append.mpr (Or.inr (mem_implicitRegsGen_iff.mpr ⟨tp, hmem, hnb, himp_r⟩))
          have heq_r := mapRegion_inj_of_allRegs hval himp_uniq htp_uniq hreg_disj r hr r_tp hrt_mem c hc hc_tp
          exact hmut heq_r.symm
      · have hnb' : (substGTySym θ (.tvar tp.id)).hasBorrows = false := (hval tp hmem).2.2.2.2.2.2.2.2.2.1 hnb
        rw [symTy_allRegions_eq_nil_of_hasBorrows_false _ hnb']
        exact List.not_mem_nil
end

theorem foldl_combineAdt_isSome_iff {α : Type} (comb : Option α → Option α → Option α)
    (hcomb : ∀ a b, (comb a b).isSome = (a.isSome || b.isSome))
    (R : List LLBC.RegionVar) (g : LLBC.ModelTy → α) :
    ∀ (pairs : List (LLBC.RegionVar × Option LLBC.ModelTy)) (acc : Option α),
      (pairs.foldl (fun acc (ρ, bm) => match bm with
        | some m => if R.contains ρ then comb acc (some (g m)) else acc
        | none => acc) acc).isSome = true ↔
        acc.isSome = true ∨ ∃ ρ m, (ρ, some m) ∈ pairs ∧ R.contains ρ = true := by
  intro pairs
  induction pairs with
  | nil => intro acc; simp
  | cons hd tl ih =>
    intro acc
    rcases hd with ⟨ρ, bm⟩
    cases bm with
    | none =>
      rw [List.foldl_cons]
      simpa using ih acc
    | some m =>
      dsimp only [List.foldl_cons]
      cases hrc : R.contains ρ with
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        rw [ih acc]
        constructor
        · rintro (ha | ⟨ρ', m', hm', hr'⟩)
          · exact Or.inl ha
          · exact Or.inr ⟨ρ', m', List.mem_cons_of_mem _ hm', hr'⟩
        · rintro (ha | ⟨ρ', m', hm', hr'⟩)
          · exact Or.inl ha
          · rw [List.mem_cons] at hm'
            rcases hm' with ⟨rfl, _⟩ | hm'
            · rw [hrc] at hr'; cases hr'
            · exact Or.inr ⟨ρ', m', hm', hr'⟩
      | true =>
        simp only [↓reduceIte]
        rw [ih (comb acc (some (g m))), hcomb]
        simp only [Option.isSome_some, Bool.or_true, true_or, true_iff]
        exact Or.inr ⟨ρ, m, List.mem_cons_self, hrc⟩

theorem giveBackDataTy_isSome_imp_containsRegion {c : LLBC.RegionVar} :
    ∀ (τ : LLBCSharp.Ty), (LLBCSharp.giveBackDataTy? [c] τ).isSome = true → τ.containsRegion c = true
  | .bool, h | .int, h | .unit, h | .rawPtr _, h | .ref _ _, h | .unsafeCell _, h => by
    simp [LLBCSharp.giveBackDataTy?] at h
  | .pair τ₀ τ₁, h => by
    dsimp only [LLBCSharp.giveBackDataTy?] at h
    cases h0 : LLBCSharp.giveBackDataTy? [c] τ₀ <;> cases h1 : LLBCSharp.giveBackDataTy? [c] τ₁ <;>
      rw [h0, h1] at h
    · cases h
    · exact Bool.or_eq_true_iff.mpr (Or.inr (giveBackDataTy_isSome_imp_containsRegion τ₁ (by rw [h1]; rfl)))
    · exact Bool.or_eq_true_iff.mpr (Or.inl (giveBackDataTy_isSome_imp_containsRegion τ₀ (by rw [h0]; rfl)))
    · exact Bool.or_eq_true_iff.mpr (Or.inl (giveBackDataTy_isSome_imp_containsRegion τ₀ (by rw [h0]; rfl)))
  | .sum τ₀ τ₁, h => by
    dsimp only [LLBCSharp.giveBackDataTy?] at h
    cases h0 : LLBCSharp.giveBackDataTy? [c] τ₀ <;> cases h1 : LLBCSharp.giveBackDataTy? [c] τ₁ <;>
      rw [h0, h1] at h
    · cases h
    · exact Bool.or_eq_true_iff.mpr (Or.inr (giveBackDataTy_isSome_imp_containsRegion τ₁ (by rw [h1]; rfl)))
    · exact Bool.or_eq_true_iff.mpr (Or.inl (giveBackDataTy_isSome_imp_containsRegion τ₀ (by rw [h0]; rfl)))
    · exact Bool.or_eq_true_iff.mpr (Or.inl (giveBackDataTy_isSome_imp_containsRegion τ₀ (by rw [h0]; rfl)))
  | .refMut ρ τ₀, h => by
    simp only [LLBCSharp.giveBackDataTy?] at h
    by_cases hcp : ρ = c
    · simp [LLBCSharp.Ty.containsRegion, hcp]
    · have hcf : ([c].contains ρ) = false := by simp [hcp]
      rw [hcf] at h
      exact Bool.or_eq_true_iff.mpr (Or.inr (giveBackDataTy_isSome_imp_containsRegion τ₀ h))
  | .adt s, h => by
    have hnot : c ∈ (LLBCSharp.Ty.adt s).allRegions := by
      by_cases hm : c ∈ (LLBCSharp.Ty.adt s).allRegions
      · exact hm
      · rw [giveBackDataTy_none_of_not_mem_allRegions (.adt s) hm] at h; cases h
    exact (containsRegion_llbc_iff_mem_allRegions (.adt s) c).mpr hnot

mutual
theorem giveBackDataTyList_isSome_imp_gen {tps : List TyParamDecl}
    {fnRegs : List LLBC.RegionVar} {θ : TySubst} (hval : ValidTySubst tps fnRegs θ)
    (himp : ∀ tp ∈ tps, tp.noBorrows = false → ∃ r_tp, tp.implicitRegion = some r_tp)
    (himp_uniq : ∀ tp ∈ tps, ∀ tp' ∈ tps, tp'.id ≠ tp.id →
      tp.implicitRegion.isSome → tp'.implicitRegion ≠ tp.implicitRegion)
    (htp_uniq : ∀ tp₁ ∈ tps, ∀ tp₂ ∈ tps, tp₁.id = tp₂.id → tp₁.implicitRegion = tp₂.implicitRegion)
    {sigRegs : List LLBC.RegionVar} (hreg_disj : ∀ r ∈ sigRegs, ExplicitRegScoped tps θ r)
    {r c : LLBC.RegionVar} (hr : r ∈ sigRegs ++ implicitRegsGen tps) (hc : c ∈ mapRegion tps θ r) :
    ∀ (l : GTyList), (LLBCSharp.giveBackDataTyList? [c] (substGTyList θ l)).isSome = true →
      (∀ ρ ∈ l.allExplicitRegions, ExplicitRegScoped tps θ ρ) →
      (giveBackGTyListGen? tps [r] l).isSome = true
  | .nil, h, _ => by simp [substGTyList, LLBCSharp.giveBackDataTyList?] at h
  | .cons τ τs, h, hexp => by
    simp only [GTyList.allExplicitRegions, List.mem_append] at hexp
    dsimp only [substGTyList, LLBCSharp.giveBackDataTyList?] at h
    rw [← giveBackDataTy_toSymbolicTy_eq_llbc [c], ← substGTySym] at h
    dsimp only [giveBackGTyListGen?]
    cases h0 : LLBCSharp.giveBackDataTy? [c] (substGTySym θ τ) <;>
      cases h1 : LLBCSharp.giveBackDataTyList? [c] (substGTyList θ τs) <;>
      rw [h0, h1] at h
    · cases h
    · have g1 := giveBackDataTyList_isSome_imp_gen hval himp himp_uniq htp_uniq hreg_disj hr hc τs
        (by rw [h1]; rfl) (fun ρ hρ => hexp ρ (Or.inr hρ))
      cases g0v : giveBackGTyGen? tps [r] τ <;> cases g1v : giveBackGTyListGen? tps [r] τs
      · rw [g1v] at g1; cases g1
      · rfl
      · rfl
      · rfl
    · have g0 := giveBackDataTy_isSome_imp_gen hval himp himp_uniq htp_uniq hreg_disj hr hc τ
        (by rw [h0]; rfl) (fun ρ hρ => hexp ρ (Or.inl hρ))
      cases g0v : giveBackGTyGen? tps [r] τ <;> cases g1v : giveBackGTyListGen? tps [r] τs
      · rw [g0v] at g0; cases g0
      · rw [g0v] at g0; cases g0
      · rfl
      · rfl
    · have g0 := giveBackDataTy_isSome_imp_gen hval himp himp_uniq htp_uniq hreg_disj hr hc τ
        (by rw [h0]; rfl) (fun ρ hρ => hexp ρ (Or.inl hρ))
      cases g0v : giveBackGTyGen? tps [r] τ <;> cases g1v : giveBackGTyListGen? tps [r] τs
      · rw [g0v] at g0; cases g0
      · rw [g0v] at g0; cases g0
      · rfl
      · rfl

theorem giveBackDataTy_isSome_imp_gen {tps : List TyParamDecl}
    {fnRegs : List LLBC.RegionVar} {θ : TySubst} (hval : ValidTySubst tps fnRegs θ)
    (himp : ∀ tp ∈ tps, tp.noBorrows = false → ∃ r_tp, tp.implicitRegion = some r_tp)
    (himp_uniq : ∀ tp ∈ tps, ∀ tp' ∈ tps, tp'.id ≠ tp.id →
      tp.implicitRegion.isSome → tp'.implicitRegion ≠ tp.implicitRegion)
    (htp_uniq : ∀ tp₁ ∈ tps, ∀ tp₂ ∈ tps, tp₁.id = tp₂.id → tp₁.implicitRegion = tp₂.implicitRegion)
    {sigRegs : List LLBC.RegionVar} (hreg_disj : ∀ r ∈ sigRegs, ExplicitRegScoped tps θ r)
    {r c : LLBC.RegionVar} (hr : r ∈ sigRegs ++ implicitRegsGen tps) (hc : c ∈ mapRegion tps θ r) :
    ∀ (τ : GTy), (LLBCSharp.giveBackDataTy? [c] (substGTySym θ τ)).isSome = true →
      (∀ ρ ∈ τ.allExplicitRegions, ExplicitRegScoped tps θ ρ) →
      (giveBackGTyGen? tps [r] τ).isSome = true
  | .bool, h, _ | .int, h, _ | .unit, h, _ | .rawPtr _, h, _ | .ref _ _, h, _ | .unsafeCell _, h, _ => by
    simp [substGTySym, substGTy, LLBCSharp.toSymbolicTy, LLBCSharp.giveBackDataTy?] at h
  | .pair τ₀ τ₁, h, hexp => by
    simp only [GTy.allExplicitRegions, List.mem_append] at hexp
    dsimp only [substGTySym_pair, LLBCSharp.giveBackDataTy?] at h
    dsimp only [giveBackGTyGen?]
    cases h0 : LLBCSharp.giveBackDataTy? [c] (substGTySym θ τ₀) <;>
      cases h1 : LLBCSharp.giveBackDataTy? [c] (substGTySym θ τ₁) <;>
      rw [h0, h1] at h
    · cases h
    · have g1 := giveBackDataTy_isSome_imp_gen hval himp himp_uniq htp_uniq hreg_disj hr hc τ₁
        (by rw [h1]; rfl) (fun ρ hρ => hexp ρ (Or.inr hρ))
      cases g0v : giveBackGTyGen? tps [r] τ₀ <;> cases g1v : giveBackGTyGen? tps [r] τ₁
      · rw [g1v] at g1; cases g1
      · rfl
      · rfl
      · rfl
    · have g0 := giveBackDataTy_isSome_imp_gen hval himp himp_uniq htp_uniq hreg_disj hr hc τ₀
        (by rw [h0]; rfl) (fun ρ hρ => hexp ρ (Or.inl hρ))
      cases g0v : giveBackGTyGen? tps [r] τ₀ <;> cases g1v : giveBackGTyGen? tps [r] τ₁
      · rw [g0v] at g0; cases g0
      · rw [g0v] at g0; cases g0
      · rfl
      · rfl
    · have g0 := giveBackDataTy_isSome_imp_gen hval himp himp_uniq htp_uniq hreg_disj hr hc τ₀
        (by rw [h0]; rfl) (fun ρ hρ => hexp ρ (Or.inl hρ))
      cases g0v : giveBackGTyGen? tps [r] τ₀ <;> cases g1v : giveBackGTyGen? tps [r] τ₁
      · rw [g0v] at g0; cases g0
      · rw [g0v] at g0; cases g0
      · rfl
      · rfl
  | .sum τ₀ τ₁, h, hexp => by
    simp only [GTy.allExplicitRegions, List.mem_append] at hexp
    dsimp only [substGTySym_sum, LLBCSharp.giveBackDataTy?] at h
    dsimp only [giveBackGTyGen?]
    cases h0 : LLBCSharp.giveBackDataTy? [c] (substGTySym θ τ₀) <;>
      cases h1 : LLBCSharp.giveBackDataTy? [c] (substGTySym θ τ₁) <;>
      rw [h0, h1] at h
    · cases h
    · have g1 := giveBackDataTy_isSome_imp_gen hval himp himp_uniq htp_uniq hreg_disj hr hc τ₁
        (by rw [h1]; rfl) (fun ρ hρ => hexp ρ (Or.inr hρ))
      cases g0v : giveBackGTyGen? tps [r] τ₀ <;> cases g1v : giveBackGTyGen? tps [r] τ₁
      · rw [g1v] at g1; cases g1
      · rfl
      · rfl
      · rfl
    · have g0 := giveBackDataTy_isSome_imp_gen hval himp himp_uniq htp_uniq hreg_disj hr hc τ₀
        (by rw [h0]; rfl) (fun ρ hρ => hexp ρ (Or.inl hρ))
      cases g0v : giveBackGTyGen? tps [r] τ₀ <;> cases g1v : giveBackGTyGen? tps [r] τ₁
      · rw [g0v] at g0; cases g0
      · rw [g0v] at g0; cases g0
      · rfl
      · rfl
    · have g0 := giveBackDataTy_isSome_imp_gen hval himp himp_uniq htp_uniq hreg_disj hr hc τ₀
        (by rw [h0]; rfl) (fun ρ hρ => hexp ρ (Or.inl hρ))
      cases g0v : giveBackGTyGen? tps [r] τ₀ <;> cases g1v : giveBackGTyGen? tps [r] τ₁
      · rw [g0v] at g0; cases g0
      · rw [g0v] at g0; cases g0
      · rfl
      · rfl
  | .refMut ρ' τ₀, h, hexp => by
    simp only [GTy.allExplicitRegions, List.mem_cons] at hexp
    simp only [substGTySym_refMut, LLBCSharp.giveBackDataTy?] at h
    by_cases hcp : ρ' = c
    · have hreq := mapRegion_explicit_eq_of_mem himp_uniq hreg_disj (hexp ρ' (Or.inl rfl)) hr (hcp ▸ hc)
      simp [giveBackGTyGen?, hreq]
    · have hcf : ([c].contains ρ') = false := by simp [hcp]
      rw [hcf] at h
      have g0 := giveBackDataTy_isSome_imp_gen hval himp himp_uniq htp_uniq hreg_disj hr hc τ₀
        h (fun ρ hρ => hexp ρ (Or.inr hρ))
      dsimp only [giveBackGTyGen?]
      cases [r].contains ρ' <;> simp [g0]
  | .adt s, h, hexp => by
    rcases s with ⟨nm, args, sz, mod, fr, se, sy, cp, rs, bms⟩
    simp only [GTy.allExplicitRegions, GAdtSpec.allExplicitRegions, List.mem_append] at hexp
    dsimp only [substGTySym, substGTy, LLBCSharp.toSymbolicTy, substGAdtSpec,
      LLBCSharp.giveBackDataTy?, LLBCSharp.giveBackDataTyLLBC?, LLBCSharp.combineAdtBackTys] at h
    dsimp only [giveBackGTyGen?, combineAdtBackGTysGen]
    have hcombC : ∀ a b : Option LLBCSharp.DataTy,
        (LLBCSharp.combinePairBackTy a b).isSome = (a.isSome || b.isSome) := by
      intro a b; cases a <;> cases b <;> rfl
    have hcombG : ∀ a b : Option GTy,
        (match a, b with
          | none, none => none
          | some d, none | none, some d => some d
          | some d₀, some d₁ => some (.pair d₀ d₁)).isSome = (a.isSome || b.isSome) := by
      intro a b; cases a <;> cases b <;> rfl
    have hpairC : (LLBCSharp.combinePairBackTy
        ((rs.zip bms).foldl (fun acc (ρ, bm) => match bm with
          | some m => if [c].contains ρ then LLBCSharp.combinePairBackTy acc (some (LLBCSharp.modelTyToBackDataTy nm m)) else acc
          | none => acc) none)
        (LLBCSharp.giveBackDataTyList? [c] (substGTyList θ args))).isSome = true := h
    rw [hcombC, Bool.or_eq_true, foldl_combineAdt_isSome_iff _ hcombC [c] _ (rs.zip bms) none] at hpairC
    have hres : ((rs.zip bms).foldl (fun acc (ρ, bm) => match bm with
          | some m => if [r].contains ρ then
              (match acc, some (modelTyToBackGTy nm m) with
                | none, none => none | some d, none | none, some d => some d | some d₀, some d₁ => some (.pair d₀ d₁))
            else acc
          | none => acc) none).isSome = true ∨
        (giveBackGTyListGen? tps [r] args).isSome = true := by
      rcases hpairC with hfold | harg
      · rcases hfold with hnone | ⟨ρ, m, hmem, hcr⟩
        · cases hnone
        · have hceq : ρ = c := by simpa using hcr
          have hρ : ρ ∈ rs := (List.of_mem_zip hmem).1
          have hreq := mapRegion_explicit_eq_of_mem himp_uniq hreg_disj (hexp ρ (Or.inl hρ)) hr (hceq ▸ hc)
          left
          rw [foldl_combineAdt_isSome_iff _ hcombG [r] (modelTyToBackGTy nm) (rs.zip bms) none]
          exact Or.inr ⟨ρ, m, hmem, by simp [hreq]⟩
      · right
        exact giveBackDataTyList_isSome_imp_gen hval himp himp_uniq htp_uniq hreg_disj hr hc args
          harg (fun ρ hρ => hexp ρ (Or.inr hρ))
    erw [hcombG, Bool.or_eq_true]
    exact hres
  | .tvar α, h, _ => by
    have hc_reg := giveBackDataTy_isSome_imp_containsRegion _ h
    rw [containsRegion_llbc_iff_mem_allRegions] at hc_reg
    dsimp only [giveBackGTyGen?, GTy.hasMutBorrowsInGen]
    rcases Option.eq_none_or_eq_some (tps.find? (·.id == α)) with hf | ⟨tp, hf⟩
    · simp [hf]
    · have hmem := List.mem_of_find?_eq_some hf
      have heq : tp.id = α := beq_iff_eq.mp (List.find?_some (p := fun tp : TyParamDecl => tp.id == α) hf)
      subst heq
      cases hnb : tp.noBorrows
      · obtain ⟨r_tp, himp_r⟩ := himp tp hmem hnb
        have hc_tp : c ∈ mapRegion tps θ r_tp := by
          rw [mapRegion_of_tvar himp_uniq hmem himp_r]
          simpa [substGTySym, substGTy, toSymbolicTy_allRegions_eq_llbc] using hc_reg
        have hrt_mem : r_tp ∈ sigRegs ++ implicitRegsGen tps :=
          List.mem_append.mpr (Or.inr (mem_implicitRegsGen_iff.mpr ⟨tp, hmem, hnb, himp_r⟩))
        have heq_r := mapRegion_inj_of_allRegs hval himp_uniq htp_uniq hreg_disj r hr r_tp hrt_mem c hc hc_tp
        simp [hf, hnb, himp_r, heq_r]
      · have hnb' : (substGTySym θ (.tvar tp.id)).hasBorrows = false := (hval tp hmem).2.2.2.2.2.2.2.2.2.1 hnb
        rw [symTy_allRegions_eq_nil_of_hasBorrows_false _ hnb'] at hc_reg
        cases hc_reg
end

theorem collectNestedOuterRegions_nil_pair_left {c : LLBC.RegionVar} {τ₀ τ₁ : LLBCSharp.Ty}
    (h : (LLBCSharp.Ty.pair τ₀ τ₁).collectNestedOuterRegions c = []) :
    τ₀.collectNestedOuterRegions c = [] ∧ τ₁.collectNestedOuterRegions c = [] := by
  dsimp only [LLBCSharp.Ty.collectNestedOuterRegions] at h
  have hm : ∀ x, x ∉ (τ₀.collectNestedOuterRegions c ++ τ₁.collectNestedOuterRegions c).eraseDups := by
    rw [h]; exact fun _ h' => List.not_mem_nil h'
  constructor <;> rw [List.eq_nil_iff_forall_not_mem] <;> intro x hx
  · exact hm x (List.mem_eraseDups.mpr (List.mem_append.mpr (Or.inl hx)))
  · exact hm x (List.mem_eraseDups.mpr (List.mem_append.mpr (Or.inr hx)))

theorem collectNestedOuterRegions_nil_sum_left {c : LLBC.RegionVar} {τ₀ τ₁ : LLBCSharp.Ty}
    (h : (LLBCSharp.Ty.sum τ₀ τ₁).collectNestedOuterRegions c = []) :
    τ₀.collectNestedOuterRegions c = [] ∧ τ₁.collectNestedOuterRegions c = [] := by
  dsimp only [LLBCSharp.Ty.collectNestedOuterRegions] at h
  have hm : ∀ x, x ∉ (τ₀.collectNestedOuterRegions c ++ τ₁.collectNestedOuterRegions c).eraseDups := by
    rw [h]; exact fun _ h' => List.not_mem_nil h'
  constructor <;> rw [List.eq_nil_iff_forall_not_mem] <;> intro x hx
  · exact hm x (List.mem_eraseDups.mpr (List.mem_append.mpr (Or.inl hx)))
  · exact hm x (List.mem_eraseDups.mpr (List.mem_append.mpr (Or.inr hx)))

theorem collectNestedOuterRegions_nil_refMut {c ρ' : LLBC.RegionVar} {τ_in : LLBCSharp.Ty}
    (h : (LLBCSharp.Ty.refMut ρ' τ_in).collectNestedOuterRegions c = []) :
    (ρ' ≠ c → τ_in.hasBorrows = true → τ_in.flatMut = true → τ_in.containsRegion c = false) ∧
    τ_in.collectNestedOuterRegions c = [] := by
  dsimp only [LLBCSharp.Ty.collectNestedOuterRegions] at h
  by_cases hcond : (ρ' != c && τ_in.hasBorrows && τ_in.flatMut && τ_in.containsRegion c) = true
  · simp only [hcond, ↓reduceIte] at h
    have hm : ρ' ∈ (ρ' :: τ_in.collectNestedOuterRegions c).eraseDups :=
      List.mem_eraseDups.mpr List.mem_cons_self
    rw [h] at hm; cases hm
  · have hcf : (ρ' != c && τ_in.hasBorrows && τ_in.flatMut && τ_in.containsRegion c) = false :=
      Bool.eq_false_iff.mpr hcond
    simp only [hcf, Bool.false_eq_true, ↓reduceIte] at h
    refine ⟨?_, h⟩
    intro hne hb hf
    by_cases hc : τ_in.containsRegion c = true
    · simp [hne, hb, hf, hc] at hcf
    · exact Bool.eq_false_iff.mpr hc

end SubstInstSig
open SubstInstSig

theorem wellTypedArgGen_substNested {tps : List TyParamDecl} {fnRegs : List LLBC.RegionVar}
    {θ : TySubst} (hval : ValidTySubst tps fnRegs θ)
    (himp : ∀ tp ∈ tps, tp.noBorrows = false → ∃ r_tp, tp.implicitRegion = some r_tp)
    (himp_none : ∀ tp ∈ tps, tp.noBorrows = true → tp.implicitRegion = none)
    (himp_uniq : ∀ tp ∈ tps, ∀ tp' ∈ tps, tp'.id ≠ tp.id →
      tp.implicitRegion.isSome → tp'.implicitRegion ≠ tp.implicitRegion)
    (hflat_tvar : ∀ tp ∈ tps, SubstInstSig.flatTvarShapeOk false (LLBCSharp.toSymbolicTy (θ tp.id)) = true)
    {Ω : GState} (her : ErasedAbsEmptyVals tps θ Ω)
    {regions : List LLBC.RegionVar} :
    ∀ {allowAny : Bool} {v : GVal} {τ : GTy},
      WellTypedArgGen tps Ω regions allowAny v τ →
      v.noRawPtrRegionsOf tps = true → τ.noRawPtrRegionsOf tps = true →
      τ.nestedMutShapeOkGen tps = true →
      (∀ ρ ∈ τ.allExplicitRegions, ExplicitRegScoped tps θ ρ) →
      (∀ ρ ∈ regions, ExplicitRegScoped tps θ ρ ∨ ∃ tp ∈ tps, tp.noBorrows = false ∧ tp.implicitRegion = some ρ) →
      LLBCSharp.WellTypedArgNested (substGState tps θ Ω) (regions.flatMap (mapRegion tps θ))
        allowAny (substGVal θ v) (substGTySym θ τ) := by
  intro allowAny v τ hw
  induction hw with
  | @symbolic _ v τ hnoBor hplain hsz hty =>
    intro _ _ _ _ _
    exact .base (.symbolic
      (substGTySym_hasBorrows_false_of_hasBorrowsOf_false hval hnoBor)
      (substGValWith_isPlainVal_of_isPlain false (fun _ => 0) θ hplain)
      (substGValWith_sizeof_of_sizeEq false (fun _ => 0) θ (sizeEqBool_sound hsz))
      (by rw [substGVal_ty_of_isPlain θ v hplain, hty]))
  | pair _ _ ih₀ ih₁ =>
    intro hnv hnt hsh hexp hreg
    simp only [GVal.noRawPtrRegionsOf, Bool.and_eq_true] at hnv
    simp only [GTy.noRawPtrRegionsOf, Bool.and_eq_true] at hnt
    simp only [GTy.nestedMutShapeOkGen, Bool.and_eq_true] at hsh
    simp only [GTy.allExplicitRegions, List.mem_append] at hexp
    exact .pair
      (ih₀ hnv.1 hnt.1 hsh.1 (fun ρ hρ => hexp ρ (Or.inl hρ)) hreg)
      (ih₁ hnv.2 hnt.2 hsh.2 (fun ρ hρ => hexp ρ (Or.inr hρ)) hreg)
  | sumLeft _ heq₁ ih =>
    intro hnv hnt hsh hexp hreg
    simp only [GVal.noRawPtrRegionsOf, Bool.and_eq_true] at hnv
    simp only [GTy.noRawPtrRegionsOf, Bool.and_eq_true] at hnt
    simp only [GTy.nestedMutShapeOkGen, Bool.and_eq_true] at hsh
    simp only [GTy.allExplicitRegions, List.mem_append] at hexp
    exact .sumLeft
      (ih hnv.1 hnt.1 hsh.1 (fun ρ hρ => hexp ρ (Or.inl hρ)) hreg)
      (eqUpToRegions_substGTySym_of_eqUpToRegions heq₁ θ)
  | sumRight _ heq₀ ih =>
    intro hnv hnt hsh hexp hreg
    simp only [GVal.noRawPtrRegionsOf, Bool.and_eq_true] at hnv
    simp only [GTy.noRawPtrRegionsOf, Bool.and_eq_true] at hnt
    simp only [GTy.nestedMutShapeOkGen, Bool.and_eq_true] at hsh
    simp only [GTy.allExplicitRegions, List.mem_append] at hexp
    exact .sumRight
      (ih hnv.1 hnt.2 hsh.2 (fun ρ hρ => hexp ρ (Or.inr hρ)) hreg)
      (eqUpToRegions_substGTySym_of_eqUpToRegions heq₀ θ)
  | @shared _ ℓ ρ τ _ _ hmem hnoBor hloan hplain hsz hty =>
    intro _ _ _ hexp _
    simp only [GTy.allExplicitRegions, List.mem_cons] at hexp
    have hρ := hexp ρ (Or.inl rfl)
    have hmem' : ρ ∈ regions.flatMap (mapRegion tps θ) :=
      List.mem_flatMap.mpr ⟨ρ, hmem, by rw [hρ.mapRegion_eq]; simp⟩
    have hnb' := substGTySym_hasBorrows_false_of_hasBorrowsOf_false hval hnoBor
    have hlook' := substGStateWith_lookupHole? false (fun _ => 0) tps θ her hloan
    dsimp only [substGVal, substGValWith, substGHole] at hlook' ⊢
    exact .base (.shared hmem' hnb' hlook'
      (substGValWith_isPlainVal_of_isPlain false (fun _ => 0) θ hplain)
      (substGValWith_sizeof_of_sizeEq false (fun _ => 0) θ (sizeEqBool_sound hsz))
      (by erw [substGVal_ty_of_isPlain θ _ hplain, hty]))
  | @mutPlain _ ℓ v₀ ρ τ hmem hnoBor hplain hsz hty =>
    intro _ _ _ hexp _
    simp only [GTy.allExplicitRegions, List.mem_cons] at hexp
    have hρ := hexp ρ (Or.inl rfl)
    have hmem' : ρ ∈ regions.flatMap (mapRegion tps θ) :=
      List.mem_flatMap.mpr ⟨ρ, hmem, by rw [hρ.mapRegion_eq]; simp⟩
    exact .base (.mut hmem'
      (substGTySym_hasBorrows_false_of_hasBorrowsOf_false hval hnoBor)
      (substGValWith_isPlainVal_of_isPlain false (fun _ => 0) θ hplain)
      (substGValWith_sizeof_of_sizeEq false (fun _ => 0) θ (sizeEqBool_sound hsz))
      (by erw [substGVal_ty_of_isPlain θ _ hplain, hty]; rfl))
  | @mutNested _ ℓ v_in ρ' τ_in hmem _ hflat hnoSelf hinner ih =>
    intro hnv hnt hsh hexp hreg
    simp only [GVal.noRawPtrRegionsOf] at hnv
    simp only [GTy.noRawPtrRegionsOf] at hnt
    simp only [GTy.nestedMutShapeOkGen] at hsh
    simp only [GTy.allExplicitRegions, List.mem_cons] at hexp
    have hρ' := hexp ρ' (Or.inl rfl)
    have hmem' : ρ' ∈ regions.flatMap (mapRegion tps θ) :=
      List.mem_flatMap.mpr ⟨ρ', hmem, by rw [hρ'.mapRegion_eq]; simp⟩
    cases hb : (substGTySym θ τ_in).hasBorrows with
    | false =>
      have hp := wellTypedArgGen_hasBorrows_false_plain hval hinner hnv hnt hb
      exact .base (.mut hmem' hb hp.1 hp.2.1 hp.2.2)
    | true =>
      have hflat' := substGTySym_flatMut_of_flatMutGen hval hflat
      have hnoSelf' : (substGTySym θ τ_in).containsRegion ρ' = false := by
        by_cases hc : (substGTySym θ τ_in).containsRegion ρ' = true
        · rw [substGTySym_containsRegion_iff hval himp himp_none himp_uniq hsh
            (fun ρ hρ => (hexp ρ (Or.inr hρ)).1) ρ'] at hc
          rcases hc with ⟨r, hr_in, hcr⟩
          have hr_eq : r = ρ' := by
            by_cases hm : ∃ tp ∈ tps, tp.implicitRegion = some r
            · rcases hm with ⟨tp, htp, himp_r⟩
              rw [mapRegion_of_tvar himp_uniq htp himp_r] at hcr
              exact absurd hcr (hρ'.2 tp htp)
            · rw [mapRegion_of_not_imp (fun tp htp h => hm ⟨tp, htp, h⟩), List.mem_singleton] at hcr
              exact hcr.symm
          subst hr_eq; rw [hnoSelf] at hr_in; cases hr_in
        · exact Bool.eq_false_iff.mpr hc
      have hinner' := ih hnv hnt hsh (fun ρ hρ => hexp ρ (Or.inr hρ)) hreg
      exact .mutNested hmem' hb hflat' hnoSelf' hinner'
  | @symProj allowAny σ τ_sv τ _ hflat hregs heq hhead hnoRefInRef _ =>
    intro _ hnt hsh hexp _
    cases hb : (substGTySym θ τ).hasBorrows with
    | false =>
      have heq' := eqUpToRegions_substGTySym_of_eqUpToRegions heq θ
      have hnr' := substGTySym_noRawPtrRegions hval τ hnt
      have hτeq := eq_of_eqUpToRegions_of_hasBorrows_false heq' hb hnr'
      dsimp only [substGVal, substGValWith]
      rw [hτeq, hb]
      exact .base (.symbolic hb rfl rfl rfl)
    | true =>
      have hflat' := substGTySym_flatMut_of_flatMutGen hval hflat
      have heq' := eqUpToRegions_substGTySym_of_eqUpToRegions heq θ
      have hbor_sv : (substGTySym θ τ_sv).hasBorrows = true := (symTy_hasBorrows_of_eqUpToRegions heq').trans hb
      have hnr' := substGTySym_noRawPtrRegions hval τ hnt
      have hnoRef' := substGTySym_noRefInRef_of_noRefInRefGen hval hnoRefInRef
      have hregs' : ∀ c, (substGTySym θ τ).containsRegion c = true → c ∈ regions.flatMap (mapRegion tps θ) := by
        intro c hc
        rw [substGTySym_containsRegion_iff hval himp himp_none himp_uniq hsh (fun ρ hρ => (hexp ρ hρ).1) c] at hc
        rcases hc with ⟨r, hr, hcr⟩
        exact List.mem_flatMap.mpr ⟨r, hregs r hr, hcr⟩
      dsimp only [substGVal, substGValWith]
      rw [hbor_sv]
      cases allowAny with
      | true => exact .symProjInner hb hflat' hregs' heq' hnoRef' hnr'
      | false =>
        have hhead' : (substGTySym θ τ).isSymProjHead = true := by
          rcases hhead with hfl | hsph | ⟨α, rfl⟩
          · cases hfl
          · exact substGTySym_isSymProjHead hsph
          · exact flatTvarShapeOk_isSymProjHead hflat_tvar α hb hflat
        exact .base (.symProj hb hflat' hregs' heq' hhead' hnoRef' hnr')
  | @staticShared ℓ τ h_loan A v_shr hnoBor hnr hroot hA hregs hnotImp hnoImpStatic hloan hplain hsz hty =>
    intro _ _ _ _ _
    have hclean := lookupHole?_some_isRootedClean hloan
    have hinStatic_c := substGHole_insideStaticAbs_of_lookupAbs? false (fun _ => 0) (θ := θ)
      hnoImpStatic hclean hroot hA hregs hnotImp
    have hloan_c := substGStateWith_lookupHole? false (fun _ => 0) tps θ her hloan
    dsimp only [substGState, substGVal, substGValWith] at hinStatic_c hloan_c ⊢
    exact .base (.staticShared
      (substGTySym_hasBorrows_false_of_hasBorrowsOf_false hval hnoBor)
      hinStatic_c hloan_c
      (substGValWith_isPlainVal_of_isPlain false (fun _ => 0) θ hplain)
      (substGValWith_sizeof_of_sizeEq false (fun _ => 0) θ (sizeEqBool_sound hsz))
      (by erw [substGVal_ty_of_isPlain θ _ hplain, hty])
      (substGTySym_noRawPtrRegions hval τ (noRawPtrRegions_of_hasBorrows_false tps τ hnoBor hnr)))
  | @staticMut ℓ v₀ τ A hnoBor hnr hA hregs hnotImp hnoImpStatic hloan hplain hsz hty =>
    intro _ _ _ _ _
    have herA : A.isErased tps θ = false := by simp [GRegionAbs.isErased, hnotImp]
    let keptIds := (Ω.abs.filter (fun B => !B.isErased tps θ)).map GRegionAbs.absId
    let Ac : LLBCSharp.RegionAbs :=
      { absId := A.absId, regions := A.regions.flatMap (mapRegion tps θ),
        vals := A.vals.map (substGVal θ), projs := A.projs.filterMap (substGAbsProj? tps θ),
        waitsOn := A.waitsOn.filter (fun id => keptIds.contains id),
        edgeOutTys := (A.edgeOutIds.filter (fun id => keptIds.contains id)).map (·, []),
        noPureShr := A.noPureShr }
    have hsub : substGRegionAbs? tps θ keptIds A = some Ac := by
      unfold substGRegionAbs? substGRegionAbsWith?
      simp [herA, substGVal, Ac]
    have hAc_mem : Ac ∈ (substGState tps θ Ω).abs :=
      List.mem_filterMap.mpr ⟨A, hA, hsub⟩
    have hAc_static : Ac.isStatic = true := by
      dsimp only [LLBCSharp.RegionAbs.isStatic, Ac]
      rw [hregs, List.flatMap_cons, List.flatMap_nil, List.append_nil,
        mapRegion_staticRegion_of_noImpStatic θ hnoImpStatic]
      exact beq_self_eq_true _
    have hloan_c : .loanMut ℓ (substGTySym θ τ) ∈ Ac.vals :=
      List.mem_map.mpr ⟨.loanMut ℓ τ, hloan, rfl⟩
    exact .base (.staticMut
      (substGTySym_hasBorrows_false_of_hasBorrowsOf_false hval hnoBor)
      hAc_mem hAc_static hloan_c
      (substGValWith_isPlainVal_of_isPlain false (fun _ => 0) θ hplain)
      (substGValWith_sizeof_of_sizeEq false (fun _ => 0) θ (sizeEqBool_sound hsz))
      (by erw [substGVal_ty_of_isPlain θ _ hplain, hty]; rfl)
      (substGTySym_noRawPtrRegions hval τ (noRawPtrRegions_of_hasBorrows_false tps τ hnoBor hnr)))

theorem wellTypedArgsGen_substNested {tps : List TyParamDecl} {fnRegs : List LLBC.RegionVar}
    {θ : TySubst} (hval : ValidTySubst tps fnRegs θ)
    (himp : ∀ tp ∈ tps, tp.noBorrows = false → ∃ r_tp, tp.implicitRegion = some r_tp)
    (himp_none : ∀ tp ∈ tps, tp.noBorrows = true → tp.implicitRegion = none)
    (himp_uniq : ∀ tp ∈ tps, ∀ tp' ∈ tps, tp'.id ≠ tp.id →
      tp.implicitRegion.isSome → tp'.implicitRegion ≠ tp.implicitRegion)
    (hflat_tvar : ∀ tp ∈ tps, SubstInstSig.flatTvarShapeOk false (LLBCSharp.toSymbolicTy (θ tp.id)) = true)
    {Ω : GState} (her : ErasedAbsEmptyVals tps θ Ω)
    {regions : List LLBC.RegionVar} :
    ∀ {vs : List GVal} {τs : List GTy},
      WellTypedArgsGen tps Ω regions vs τs →
      (∀ v ∈ vs, v.noRawPtrRegionsOf tps = true) →
      (∀ τ ∈ τs, τ.noRawPtrRegionsOf tps = true) →
      (∀ τ ∈ τs, τ.nestedMutShapeOkGen tps = true) →
      (∀ τ ∈ τs, ∀ ρ ∈ τ.allExplicitRegions, ExplicitRegScoped tps θ ρ) →
      (∀ ρ ∈ regions, ExplicitRegScoped tps θ ρ ∨ ∃ tp ∈ tps, tp.noBorrows = false ∧ tp.implicitRegion = some ρ) →
      LLBCSharp.WellTypedArgsNested (substGState tps θ Ω) (regions.flatMap (mapRegion tps θ))
        (vs.map (substGVal θ)) (τs.map (substGTySym θ))
  | [], [], .nil, _, _, _, _, _ => .nil
  | v :: _, τ :: _, .cons hh ht, hnv, hnt, hsh, hexp, hreg =>
    .cons
      (wellTypedArgGen_substNested hval himp himp_none himp_uniq hflat_tvar her hh
        (hnv v List.mem_cons_self) (hnt τ List.mem_cons_self) (hsh τ List.mem_cons_self)
        (hexp τ List.mem_cons_self) hreg)
      (wellTypedArgsGen_substNested hval himp himp_none himp_uniq hflat_tvar her ht
        (fun x hx => hnv x (List.mem_cons_of_mem _ hx))
        (fun x hx => hnt x (List.mem_cons_of_mem _ hx))
        (fun x hx => hsh x (List.mem_cons_of_mem _ hx))
        (fun x hx => hexp x (List.mem_cons_of_mem _ hx)) hreg)

theorem wellTypedArgGen_subst {tps : List TyParamDecl} {fnRegs : List LLBC.RegionVar}
    {θ : TySubst} (hval : ValidTySubst tps fnRegs θ)
    (himp : ∀ tp ∈ tps, tp.noBorrows = false → ∃ r_tp, tp.implicitRegion = some r_tp)
    (himp_none : ∀ tp ∈ tps, tp.noBorrows = true → tp.implicitRegion = none)
    (himp_uniq : ∀ tp ∈ tps, ∀ tp' ∈ tps, tp'.id ≠ tp.id →
      tp.implicitRegion.isSome → tp'.implicitRegion ≠ tp.implicitRegion)
    (hflat_tvar : ∀ tp ∈ tps, SubstInstSig.flatTvarShapeOk false (LLBCSharp.toSymbolicTy (θ tp.id)) = true)
    (hnoImpStatic : tps.all (fun tp => tp.implicitRegion != some LLBCSharp.staticRegion) = true)
    {Ω : GState} (her : ErasedAbsEmptyVals tps θ Ω)
    {regions : List LLBC.RegionVar} :
    ∀ {v : GVal} {τ : GTy},
      WellTypedArgGen tps Ω regions false v τ →
      v.noRawPtrRegionsOf tps = true → τ.noRawPtrRegionsOf tps = true →
      τ.nestedMutShapeOkGen tps = true →
      τ.staticShapeOkOf tps = true →
      (∀ ρ ∈ τ.allExplicitRegions, ExplicitRegScoped tps θ ρ) →
      (∀ r, τ.containsRegion tps r = true → r = LLBCSharp.staticRegion ∨ r ∈ regions) →
      (∀ c ∈ regions.flatMap (mapRegion tps θ), (substGTySym θ τ).collectNestedOuterRegions c = []) →
      LLBCSharp.WellTypedArg (substGState tps θ Ω) (regions.flatMap (mapRegion tps θ))
        (substGVal θ v) (substGTySym θ τ) := by
  have haux : ∀ {allowAny : Bool} {v : GVal} {τ : GTy},
      WellTypedArgGen tps Ω regions allowAny v τ →
      allowAny = false →
      v.noRawPtrRegionsOf tps = true → τ.noRawPtrRegionsOf tps = true →
      τ.nestedMutShapeOkGen tps = true →
      τ.staticShapeOkOf tps = true →
      (∀ ρ ∈ τ.allExplicitRegions, ExplicitRegScoped tps θ ρ) →
      (∀ r, τ.containsRegion tps r = true → r = LLBCSharp.staticRegion ∨ r ∈ regions) →
      (∀ c ∈ regions.flatMap (mapRegion tps θ), (substGTySym θ τ).collectNestedOuterRegions c = []) →
      LLBCSharp.WellTypedArg (substGState tps θ Ω) (regions.flatMap (mapRegion tps θ))
        (substGVal θ v) (substGTySym θ τ) := by
    intro allowAny v τ hw
    induction hw with
    | @symbolic _ v τ hnoBor hplain hsz hty =>
      intro _ _ _ _ _ _ _ _
      exact .symbolic
        (substGTySym_hasBorrows_false_of_hasBorrowsOf_false hval hnoBor)
        (substGValWith_isPlainVal_of_isPlain false (fun _ => 0) θ hplain)
        (substGValWith_sizeof_of_sizeEq false (fun _ => 0) θ (sizeEqBool_sound hsz))
        (by rw [substGVal_ty_of_isPlain θ v hplain, hty])
    | pair _ _ ih₀ ih₁ =>
      intro ha hnv hnt hsh hst hexp hregs hcnil
      simp only [GVal.noRawPtrRegionsOf, Bool.and_eq_true] at hnv
      simp only [GTy.noRawPtrRegionsOf, Bool.and_eq_true] at hnt
      simp only [GTy.nestedMutShapeOkGen, Bool.and_eq_true] at hsh
      simp only [GTy.staticShapeOkOf, Bool.and_eq_true] at hst
      simp only [GTy.allExplicitRegions, List.mem_append] at hexp
      exact .pair
        (ih₀ ha hnv.1 hnt.1 hsh.1 hst.1 (fun ρ hρ => hexp ρ (Or.inl hρ))
          (fun r hr => hregs r (by simp [GTy.containsRegion, hr]))
          (fun c hc => (collectNestedOuterRegions_nil_pair_left (by simpa [substGTySym_pair] using hcnil c hc)).1))
        (ih₁ ha hnv.2 hnt.2 hsh.2 hst.2 (fun ρ hρ => hexp ρ (Or.inr hρ))
          (fun r hr => hregs r (by simp [GTy.containsRegion, hr]))
          (fun c hc => (collectNestedOuterRegions_nil_pair_left (by simpa [substGTySym_pair] using hcnil c hc)).2))
    | sumLeft _ heq₁ ih =>
      intro ha hnv hnt hsh hst hexp hregs hcnil
      simp only [GVal.noRawPtrRegionsOf, Bool.and_eq_true] at hnv
      simp only [GTy.noRawPtrRegionsOf, Bool.and_eq_true] at hnt
      simp only [GTy.nestedMutShapeOkGen, Bool.and_eq_true] at hsh
      simp only [GTy.staticShapeOkOf, Bool.and_eq_true] at hst
      simp only [GTy.allExplicitRegions, List.mem_append] at hexp
      exact .sumLeft
        (ih ha hnv.1 hnt.1 hsh.1 hst.1.2 (fun ρ hρ => hexp ρ (Or.inl hρ))
          (fun r hr => hregs r (by simp [GTy.containsRegion, hr]))
          (fun c hc => (collectNestedOuterRegions_nil_sum_left (by simpa [substGTySym_sum] using hcnil c hc)).1))
        (eqUpToRegions_substGTySym_of_eqUpToRegions heq₁ θ)
    | sumRight _ heq₀ ih =>
      intro ha hnv hnt hsh hst hexp hregs hcnil
      simp only [GVal.noRawPtrRegionsOf, Bool.and_eq_true] at hnv
      simp only [GTy.noRawPtrRegionsOf, Bool.and_eq_true] at hnt
      simp only [GTy.nestedMutShapeOkGen, Bool.and_eq_true] at hsh
      simp only [GTy.staticShapeOkOf, Bool.and_eq_true] at hst
      simp only [GTy.allExplicitRegions, List.mem_append] at hexp
      exact .sumRight
        (ih ha hnv.1 hnt.2 hsh.2 hst.2 (fun ρ hρ => hexp ρ (Or.inr hρ))
          (fun r hr => hregs r (by simp [GTy.containsRegion, hr]))
          (fun c hc => (collectNestedOuterRegions_nil_sum_left (by simpa [substGTySym_sum] using hcnil c hc)).2))
        (eqUpToRegions_substGTySym_of_eqUpToRegions heq₀ θ)
    | @shared _ ℓ ρ τ _ _ hmem hnoBor hloan hplain hsz hty =>
      intro _ _ _ _ _ hexp _ _
      simp only [GTy.allExplicitRegions, List.mem_cons] at hexp
      have hρ := hexp ρ (Or.inl rfl)
      have hmem' : ρ ∈ regions.flatMap (mapRegion tps θ) :=
        List.mem_flatMap.mpr ⟨ρ, hmem, by rw [hρ.mapRegion_eq]; simp⟩
      have hnb' := substGTySym_hasBorrows_false_of_hasBorrowsOf_false hval hnoBor
      have hlook' := substGStateWith_lookupHole? false (fun _ => 0) tps θ her hloan
      dsimp only [substGVal, substGValWith, substGHole] at hlook' ⊢
      exact .shared hmem' hnb' hlook'
        (substGValWith_isPlainVal_of_isPlain false (fun _ => 0) θ hplain)
        (substGValWith_sizeof_of_sizeEq false (fun _ => 0) θ (sizeEqBool_sound hsz))
        (by erw [substGVal_ty_of_isPlain θ _ hplain, hty])
    | @mutPlain _ ℓ v₀ ρ τ hmem hnoBor hplain hsz hty =>
      intro _ _ _ _ _ hexp _ _
      simp only [GTy.allExplicitRegions, List.mem_cons] at hexp
      have hρ := hexp ρ (Or.inl rfl)
      have hmem' : ρ ∈ regions.flatMap (mapRegion tps θ) :=
        List.mem_flatMap.mpr ⟨ρ, hmem, by rw [hρ.mapRegion_eq]; simp⟩
      exact .mut hmem'
        (substGTySym_hasBorrows_false_of_hasBorrowsOf_false hval hnoBor)
        (substGValWith_isPlainVal_of_isPlain false (fun _ => 0) θ hplain)
        (substGValWith_sizeof_of_sizeEq false (fun _ => 0) θ (sizeEqBool_sound hsz))
        (by erw [substGVal_ty_of_isPlain θ _ hplain, hty]; rfl)
    | @mutNested _ ℓ v_in ρ' τ_in hmem hbor hflat hnoSelf hinner _ =>
      intro _ hnv hnt hsh hst hexp hregs hcnil
      simp only [GVal.noRawPtrRegionsOf] at hnv
      simp only [GTy.noRawPtrRegionsOf] at hnt
      simp only [GTy.nestedMutShapeOkGen] at hsh
      simp only [GTy.allExplicitRegions, List.mem_cons] at hexp
      have hρ' := hexp ρ' (Or.inl rfl)
      have hmem' : ρ' ∈ regions.flatMap (mapRegion tps θ) :=
        List.mem_flatMap.mpr ⟨ρ', hmem, by rw [hρ'.mapRegion_eq]; simp⟩
      have hmc : τ_in.mayContainStaticOf tps = false := by
        dsimp only [GTy.staticShapeOkOf] at hst
        split at hst
        · simp [hbor] at hst
        · simp only [Bool.and_eq_true, Bool.not_eq_true'] at hst; exact hst.1
      have hnot_st : (substGTySym θ τ_in).containsRegion LLBCSharp.staticRegion = false :=
        substGTySym_containsStatic_false_of_tp tps θ (fun tp htp => (hval tp htp).2.2.2.2.2.2.2.2.2.1)
          (fun _ htp _ => hval.not_containsStatic htp) τ_in hmc
      have hb_false : (substGTySym θ τ_in).hasBorrows = false := by
        cases hb : (substGTySym θ τ_in).hasBorrows
        · rfl
        · exfalso
          have hne_all := symTy_allRegions_ne_nil_of_hasBorrows_true _ hb
          rcases List.exists_cons_of_ne_nil hne_all with ⟨c, cs, hcs⟩
          have hc_all : c ∈ (substGTySym θ τ_in).allRegions := by rw [hcs]; exact List.mem_cons_self
          have hc_ne_st : c ≠ LLBCSharp.staticRegion := fun heq => by
            subst heq
            have htr := (containsRegion_llbc_iff_mem_allRegions (substGTySym θ τ_in) LLBCSharp.staticRegion).mpr hc_all
            rw [htr] at hnot_st; cases hnot_st
          rw [← containsRegion_llbc_iff_mem_allRegions,
            substGTySym_containsRegion_iff hval himp himp_none himp_uniq hsh (fun ρ hρ => (hexp ρ (Or.inr hρ)).1) c] at hc_all
          rcases hc_all with ⟨r, hr, hcr⟩
          have hr_mem : r ∈ regions := by
            rcases hregs r (by simp [GTy.containsRegion, hr]) with rfl | hrm
            · rw [mapRegion_staticRegion_of_noImpStatic θ hnoImpStatic, List.mem_singleton] at hcr
              exact absurd hcr hc_ne_st
            · exact hrm
          have hc_mem : c ∈ regions.flatMap (mapRegion tps θ) := List.mem_flatMap.mpr ⟨r, hr_mem, hcr⟩
          have hne_c : ρ' ≠ c := by
            intro heq; subst heq
            by_cases hm : ∃ tp ∈ tps, tp.implicitRegion = some r
            · rcases hm with ⟨tp, htp, himp_r⟩
              rw [mapRegion_of_tvar himp_uniq htp himp_r] at hcr
              exact hρ'.2 tp htp hcr
            · rw [mapRegion_of_not_imp (fun tp htp h => hm ⟨tp, htp, h⟩), List.mem_singleton] at hcr
              subst hcr; rw [hnoSelf] at hr; cases hr
          have hcol := collectNestedOuterRegions_nil_refMut (by simpa [substGTySym_refMut] using hcnil c hc_mem)
          have hc_false := hcol.1 hne_c hb (substGTySym_flatMut_of_flatMutGen hval hflat)
          have hc_true := (containsRegion_llbc_iff_mem_allRegions (substGTySym θ τ_in) c).mpr
            (by rw [hcs]; exact List.mem_cons_self)
          rw [hc_true] at hc_false; cases hc_false
      have hp := wellTypedArgGen_hasBorrows_false_plain hval hinner hnv hnt hb_false
      exact .mut hmem' hb_false hp.1 hp.2.1 hp.2.2
    | @staticShared ℓ τ h_loan A v_shr hnoBor hnr hroot hA hregs hnotImp hnoImpStatic' hloan hplain hsz hty =>
      intro _ _ _ _ _ _ _ _
      have hclean := lookupHole?_some_isRootedClean hloan
      have hinStatic_c := substGHole_insideStaticAbs_of_lookupAbs? false (fun _ => 0) (θ := θ)
        hnoImpStatic' hclean hroot hA hregs hnotImp
      have hloan_c := substGStateWith_lookupHole? false (fun _ => 0) tps θ her hloan
      dsimp only [substGState, substGVal, substGValWith] at hinStatic_c hloan_c ⊢
      exact .staticShared
        (substGTySym_hasBorrows_false_of_hasBorrowsOf_false hval hnoBor)
        hinStatic_c hloan_c
        (substGValWith_isPlainVal_of_isPlain false (fun _ => 0) θ hplain)
        (substGValWith_sizeof_of_sizeEq false (fun _ => 0) θ (sizeEqBool_sound hsz))
        (by erw [substGVal_ty_of_isPlain θ _ hplain, hty])
        (substGTySym_noRawPtrRegions hval τ (noRawPtrRegions_of_hasBorrows_false tps τ hnoBor hnr))
    | @staticMut ℓ v₀ τ A hnoBor hnr hA hregs hnotImp hnoImpStatic' hloan hplain hsz hty =>
      intro _ _ _ _ _ _ _ _
      have herA : A.isErased tps θ = false := by simp [GRegionAbs.isErased, hnotImp]
      let keptIds := (Ω.abs.filter (fun B => !B.isErased tps θ)).map GRegionAbs.absId
      let Ac : LLBCSharp.RegionAbs :=
        { absId := A.absId, regions := A.regions.flatMap (mapRegion tps θ),
          vals := A.vals.map (substGVal θ), projs := A.projs.filterMap (substGAbsProj? tps θ),
          waitsOn := A.waitsOn.filter (fun id => keptIds.contains id),
          edgeOutTys := (A.edgeOutIds.filter (fun id => keptIds.contains id)).map (·, []),
          noPureShr := A.noPureShr }
      have hsub : substGRegionAbs? tps θ keptIds A = some Ac := by
        unfold substGRegionAbs? substGRegionAbsWith?
        simp [herA, substGVal, Ac]
      have hAc_mem : Ac ∈ (substGState tps θ Ω).abs :=
        List.mem_filterMap.mpr ⟨A, hA, hsub⟩
      have hAc_static : Ac.isStatic = true := by
        dsimp only [LLBCSharp.RegionAbs.isStatic, Ac]
        rw [hregs, List.flatMap_cons, List.flatMap_nil, List.append_nil,
          mapRegion_staticRegion_of_noImpStatic θ hnoImpStatic']
        exact beq_self_eq_true _
      have hloan_c : .loanMut ℓ (substGTySym θ τ) ∈ Ac.vals :=
        List.mem_map.mpr ⟨.loanMut ℓ τ, hloan, rfl⟩
      exact .staticMut
        (substGTySym_hasBorrows_false_of_hasBorrowsOf_false hval hnoBor)
        hAc_mem hAc_static hloan_c
        (substGValWith_isPlainVal_of_isPlain false (fun _ => 0) θ hplain)
        (substGValWith_sizeof_of_sizeEq false (fun _ => 0) θ (sizeEqBool_sound hsz))
        (by erw [substGVal_ty_of_isPlain θ _ hplain, hty]; rfl)
        (substGTySym_noRawPtrRegions hval τ (noRawPtrRegions_of_hasBorrows_false tps τ hnoBor hnr))
    | @symProj allowAny σ τ_sv τ _ hflat hregs heq hhead hnoRefInRef _ =>
      intro ha _ hnt hsh _ hexp _ _
      cases hb : (substGTySym θ τ).hasBorrows with
      | false =>
        have heq' := eqUpToRegions_substGTySym_of_eqUpToRegions heq θ
        have hnr' := substGTySym_noRawPtrRegions hval τ hnt
        have hτeq := eq_of_eqUpToRegions_of_hasBorrows_false heq' hb hnr'
        dsimp only [substGVal, substGValWith]
        rw [hτeq, hb]
        exact .symbolic hb rfl rfl rfl
      | true =>
        have hflat' := substGTySym_flatMut_of_flatMutGen hval hflat
        have heq' := eqUpToRegions_substGTySym_of_eqUpToRegions heq θ
        have hbor_sv : (substGTySym θ τ_sv).hasBorrows = true := (symTy_hasBorrows_of_eqUpToRegions heq').trans hb
        have hnr' := substGTySym_noRawPtrRegions hval τ hnt
        have hnoRef' := substGTySym_noRefInRef_of_noRefInRefGen hval hnoRefInRef
        have hregs' : ∀ c, (substGTySym θ τ).containsRegion c = true → c ∈ regions.flatMap (mapRegion tps θ) := by
          intro c hc
          rw [substGTySym_containsRegion_iff hval himp himp_none himp_uniq hsh (fun ρ hρ => (hexp ρ hρ).1) c] at hc
          rcases hc with ⟨r, hr, hcr⟩
          exact List.mem_flatMap.mpr ⟨r, hregs r hr, hcr⟩
        have hhead' : (substGTySym θ τ).isSymProjHead = true := by
          rcases hhead with hfl | hsph | ⟨α, rfl⟩
          · rw [ha] at hfl; cases hfl
          · exact substGTySym_isSymProjHead hsph
          · exact flatTvarShapeOk_isSymProjHead hflat_tvar α hb hflat
        dsimp only [substGVal, substGValWith]
        rw [hbor_sv]
        exact .symProj hb hflat' hregs' heq' hhead' hnoRef' hnr'
  intro v τ hw
  exact haux hw rfl

theorem wellTypedArgsGen_subst {tps : List TyParamDecl} {fnRegs : List LLBC.RegionVar}
    {θ : TySubst} (hval : ValidTySubst tps fnRegs θ)
    (himp : ∀ tp ∈ tps, tp.noBorrows = false → ∃ r_tp, tp.implicitRegion = some r_tp)
    (himp_none : ∀ tp ∈ tps, tp.noBorrows = true → tp.implicitRegion = none)
    (himp_uniq : ∀ tp ∈ tps, ∀ tp' ∈ tps, tp'.id ≠ tp.id →
      tp.implicitRegion.isSome → tp'.implicitRegion ≠ tp.implicitRegion)
    (hflat_tvar : ∀ tp ∈ tps, SubstInstSig.flatTvarShapeOk false (LLBCSharp.toSymbolicTy (θ tp.id)) = true)
    (hnoImpStatic : tps.all (fun tp => tp.implicitRegion != some LLBCSharp.staticRegion) = true)
    {Ω : GState} (her : ErasedAbsEmptyVals tps θ Ω)
    {regions : List LLBC.RegionVar} :
    ∀ {vs : List GVal} {τs : List GTy},
      WellTypedArgsGen tps Ω regions vs τs →
      (∀ v ∈ vs, v.noRawPtrRegionsOf tps = true) →
      (∀ τ ∈ τs, τ.noRawPtrRegionsOf tps = true) →
      (∀ τ ∈ τs, τ.nestedMutShapeOkGen tps = true) →
      (∀ τ ∈ τs, τ.staticShapeOkOf tps = true) →
      (∀ τ ∈ τs, ∀ ρ ∈ τ.allExplicitRegions, ExplicitRegScoped tps θ ρ) →
      (∀ τ ∈ τs, ∀ r, τ.containsRegion tps r = true → r = LLBCSharp.staticRegion ∨ r ∈ regions) →
      (∀ τ ∈ τs, ∀ c ∈ regions.flatMap (mapRegion tps θ), (substGTySym θ τ).collectNestedOuterRegions c = []) →
      LLBCSharp.WellTypedArgs (substGState tps θ Ω) (regions.flatMap (mapRegion tps θ))
        (vs.map (substGVal θ)) (τs.map (substGTySym θ))
  | [], [], .nil, _, _, _, _, _, _, _ => .nil
  | v :: _, τ :: _, .cons hh ht, hnv, hnt, hsh, hst, hexp, hregs, hcnil =>
    .cons
      (wellTypedArgGen_subst hval himp himp_none himp_uniq hflat_tvar hnoImpStatic her hh
        (hnv v List.mem_cons_self) (hnt τ List.mem_cons_self) (hsh τ List.mem_cons_self)
        (hst τ List.mem_cons_self) (hexp τ List.mem_cons_self) (hregs τ List.mem_cons_self)
        (hcnil τ List.mem_cons_self))
      (wellTypedArgsGen_subst hval himp himp_none himp_uniq hflat_tvar hnoImpStatic her ht
        (fun x hx => hnv x (List.mem_cons_of_mem _ hx))
        (fun x hx => hnt x (List.mem_cons_of_mem _ hx))
        (fun x hx => hsh x (List.mem_cons_of_mem _ hx))
        (fun x hx => hst x (List.mem_cons_of_mem _ hx))
        (fun x hx => hexp x (List.mem_cons_of_mem _ hx))
        (fun x hx => hregs x (List.mem_cons_of_mem _ hx))
        (fun x hx => hcnil x (List.mem_cons_of_mem _ hx)))

namespace SubstInstSig

def noDirectAt (c : LLBC.RegionVar) : LLBCSharp.Ty → Bool
  | .pair τ₀ τ₁ | .sum τ₀ τ₁ => noDirectAt c τ₀ && noDirectAt c τ₁
  | .ref ρ' τ_in => (c != ρ') && noDirectAt c τ_in
  | .refMut ρ' _ => c != ρ'
  | _ => true

def noNestedAt (c : LLBC.RegionVar) : LLBCSharp.Ty → Bool
  | .pair τ₀ τ₁ | .sum τ₀ τ₁ => noNestedAt c τ₀ && noNestedAt c τ₁
  | .refMut ρ' τ_in =>
    !(ρ' != c && τ_in.hasBorrows && τ_in.flatMut && τ_in.containsRegion c) && noNestedAt c τ_in
  | _ => true

def noNestBeforeDir (c : LLBC.RegionVar) : LLBCSharp.Ty → Bool
  | .pair τ₀ τ₁ => noNestBeforeDir c τ₀ && noNestBeforeDir c τ₁ && (noNestedAt c τ₀ || noDirectAt c τ₁)
  | .sum τ₀ τ₁ => noNestBeforeDir c τ₀ && noNestBeforeDir c τ₁
  | .refMut _ τ_in => noNestBeforeDir c τ_in
  | _ => true

def noNestBeforeDirList (c : LLBC.RegionVar) : List LLBCSharp.Ty → Bool
  | [] => true
  | τ :: τs => noNestBeforeDir c τ && (noNestedAt c τ || τs.all (noDirectAt c)) && noNestBeforeDirList c τs

theorem projInput_noDirectAt_vals_nil {Ω : LLBCSharp.State} {c : LLBC.RegionVar} :
    ∀ {v : LLBCSharp.Val} {τ : LLBCSharp.Ty} {vals : List LLBCSharp.Val} {projs : List LLBCSharp.AbsProj},
      LLBCSharp.ProjInput Ω c v τ vals projs → noDirectAt c τ = true → vals = []
  | _, _, _, _, .ignore _, _ => rfl
  | _, _, _, _, .pair h₀ h₁, hnd => by
    simp only [noDirectAt, Bool.and_eq_true] at hnd
    simp [projInput_noDirectAt_vals_nil h₀ hnd.1, projInput_noDirectAt_vals_nil h₁ hnd.2]
  | _, _, _, _, .sumLeft hinner _ _, hnd => by
    simp only [noDirectAt, Bool.and_eq_true] at hnd
    exact projInput_noDirectAt_vals_nil hinner hnd.1
  | _, _, _, _, .sumRight hinner _ _, hnd => by
    simp only [noDirectAt, Bool.and_eq_true] at hnd
    exact projInput_noDirectAt_vals_nil hinner hnd.2
  | _, _, _, _, .shared _, hnd => by simp [noDirectAt] at hnd
  | _, _, _, _, .sharedOpaque _ _ _ _ _, hnd => by
    simp only [noDirectAt, Bool.and_eq_true, bne_iff_ne, ne_eq] at hnd
    simp [hnd.1]
  | _, _, _, _, .sharedNested _ _ _ _ hinner, hnd => by
    simp only [noDirectAt, Bool.and_eq_true, bne_iff_ne, ne_eq] at hnd
    simp [hnd.1, projInput_noDirectAt_vals_nil hinner hnd.2]
  | _, _, _, _, .mut _, hnd => by simp [noDirectAt] at hnd
  | _, _, _, _, .symProj _ _ _ _ _, _ => rfl

theorem list_filterMap_append {α β : Type _} (f : α → Option β) :
    ∀ (xs ys : List α), (xs ++ ys).filterMap f = xs.filterMap f ++ ys.filterMap f
  | [], _ => rfl
  | x :: xs, ys => by
    rw [List.cons_append, List.filterMap_cons, List.filterMap_cons]
    cases f x
    · exact list_filterMap_append f xs ys
    · dsimp only; rw [list_filterMap_append f xs ys]; rfl

theorem projInputGen_subst_of_containsRegion_false {tps : List TyParamDecl}
    {fnRegs : List LLBC.RegionVar} {θ : TySubst} (hval : ValidTySubst tps fnRegs θ)
    (himp : ∀ tp ∈ tps, tp.noBorrows = false → ∃ r_tp, tp.implicitRegion = some r_tp)
    (himp_none : ∀ tp ∈ tps, tp.noBorrows = true → tp.implicitRegion = none)
    (himp_uniq : ∀ tp ∈ tps, ∀ tp' ∈ tps, tp'.id ≠ tp.id →
      tp.implicitRegion.isSome → tp'.implicitRegion ≠ tp.implicitRegion)
    (htp_uniq : ∀ tp₁ ∈ tps, ∀ tp₂ ∈ tps, tp₁.id = tp₂.id → tp₁.implicitRegion = tp₂.implicitRegion)
    {sigRegs : List LLBC.RegionVar} (hreg_disj : ∀ r ∈ sigRegs, ExplicitRegScoped tps θ r)
    {r c : LLBC.RegionVar} (hr : r ∈ sigRegs ++ implicitRegsGen tps) (hc : c ∈ mapRegion tps θ r) :
    ∀ {v : GVal} {τ : GTy} {vs : List GVal} {m p : List GAbsProj},
      ProjInputGen tps r v τ vs m p →
      τ.nestedMutShapeOkGen tps = true →
      (∀ ρ ∈ τ.allExplicitRegions, ExplicitRegScoped tps θ ρ) →
      (substGTySym θ τ).containsRegion c = false →
      vs.map (substGVal θ) = [] ∧ m.filterMap (substGAbsProj? tps θ) = [] ∧ p.filterMap (substGAbsProj? tps θ) = []
  | _, _, _, _, _, .ignore _, _, _, _ => ⟨rfl, rfl, rfl⟩
  | _, _, _, _, _, .pair h₀ h₁, hsh, hexp, hnc => by
    simp only [GTy.nestedMutShapeOkGen, Bool.and_eq_true] at hsh
    simp only [GTy.allExplicitRegions, List.mem_append] at hexp
    simp only [substGTySym_pair, LLBCSharp.Ty.containsRegion, Bool.or_eq_false_iff] at hnc
    have r₀ := projInputGen_subst_of_containsRegion_false hval himp himp_none himp_uniq htp_uniq hreg_disj
      hr hc h₀ hsh.1 (fun ρ hρ => hexp ρ (Or.inl hρ)) hnc.1
    have r₁ := projInputGen_subst_of_containsRegion_false hval himp himp_none himp_uniq htp_uniq hreg_disj
      hr hc h₁ hsh.2 (fun ρ hρ => hexp ρ (Or.inr hρ)) hnc.2
    simp [List.map_append, r₀.1, r₀.2.1, r₀.2.2, r₁.1, r₁.2.1, r₁.2.2]
  | _, _, _, _, _, .sumLeft hinner _ _, hsh, hexp, hnc => by
    simp only [GTy.nestedMutShapeOkGen, Bool.and_eq_true] at hsh
    simp only [GTy.allExplicitRegions, List.mem_append] at hexp
    simp only [substGTySym_sum, LLBCSharp.Ty.containsRegion, Bool.or_eq_false_iff] at hnc
    exact projInputGen_subst_of_containsRegion_false hval himp himp_none himp_uniq htp_uniq hreg_disj
      hr hc hinner hsh.1 (fun ρ hρ => hexp ρ (Or.inl hρ)) hnc.1
  | _, _, _, _, _, .sumRight hinner _ _, hsh, hexp, hnc => by
    simp only [GTy.nestedMutShapeOkGen, Bool.and_eq_true] at hsh
    simp only [GTy.allExplicitRegions, List.mem_append] at hexp
    simp only [substGTySym_sum, LLBCSharp.Ty.containsRegion, Bool.or_eq_false_iff] at hnc
    exact projInputGen_subst_of_containsRegion_false hval himp himp_none himp_uniq htp_uniq hreg_disj
      hr hc hinner hsh.2 (fun ρ hρ => hexp ρ (Or.inr hρ)) hnc.2
  | _, _, _, _, _, .shared _, _, hexp, hnc => by
    simp only [GTy.allExplicitRegions, List.mem_cons] at hexp
    rw [(hexp r (Or.inl rfl)).mapRegion_eq, List.mem_singleton] at hc; subst hc
    simp [substGTySym_ref, LLBCSharp.Ty.containsRegion] at hnc
  | _, _, _, _, _, .mutPlain _ _, _, hexp, hnc => by
    simp only [GTy.allExplicitRegions, List.mem_cons] at hexp
    rw [(hexp r (Or.inl rfl)).mapRegion_eq, List.mem_singleton] at hc; subst hc
    simp [substGTySym_refMut, LLBCSharp.Ty.containsRegion] at hnc
  | _, _, _, _, _, .mutNested (ρ' := ρ') (τ_in := τ_in) _ _ _ hinner, hsh, hexp, hnc => by
    simp only [GTy.nestedMutShapeOkGen] at hsh
    simp only [GTy.allExplicitRegions, List.mem_cons] at hexp
    simp only [substGTySym_refMut, LLBCSharp.Ty.containsRegion, Bool.or_eq_false_iff,
      beq_eq_false_iff_ne, ne_eq] at hnc
    have hne_r : r ≠ ρ' := fun heq => hnc.1 (by
      rw [heq, (hexp ρ' (Or.inl rfl)).mapRegion_eq, List.mem_singleton] at hc; exact hc)
    have hri := projInputGen_subst_of_containsRegion_false hval himp himp_none himp_uniq htp_uniq hreg_disj
      hr hc hinner hsh (fun ρ hρ => hexp ρ (Or.inr hρ)) hnc.2
    have hnr_in : τ_in.containsRegion tps r = false := by
      cases htc : τ_in.containsRegion tps r with
      | false => rfl
      | true =>
        have hc' : (substGTySym θ τ_in).containsRegion c = true :=
          (substGTySym_containsRegion_iff hval himp himp_none himp_uniq hsh
            (fun ρ hρ => (hexp ρ (Or.inr hρ)).1) c).mpr ⟨r, htc, hc⟩
        rw [hc'] at hnc; cases hnc.2
    simp [hne_r, hnr_in, hri.1, hri.2.1]
  | _, _, _, _, _, .symProj hreg _ _ _, hsh, hexp, hnc => by
    have hc' : (substGTySym θ _).containsRegion c = true :=
      (substGTySym_containsRegion_iff hval himp himp_none himp_uniq hsh
        (fun ρ hρ => (hexp ρ hρ).1) c).mpr ⟨r, hreg, hc⟩
    rw [hc'] at hnc; cases hnc

mutual
theorem containsRegion_explicitList_or_imp {tps : List TyParamDecl}
    (himp_none : ∀ tp ∈ tps, tp.noBorrows = true → tp.implicitRegion = none) (r : LLBC.RegionVar) :
    ∀ (l : GTyList), l.containsRegion tps r = true →
      r ∈ l.allExplicitRegions ∨ ∃ tp ∈ tps, tp.noBorrows = false ∧ tp.implicitRegion = some r
  | .nil, h => by simp [GTyList.containsRegion] at h
  | .cons τ τs, h => by
    simp only [GTyList.containsRegion, Bool.or_eq_true] at h
    rcases h with h0 | h1
    · rcases containsRegion_explicit_or_imp himp_none r τ h0 with h' | h'
      · exact Or.inl (by simp [GTyList.allExplicitRegions, h'])
      · exact Or.inr h'
    · rcases containsRegion_explicitList_or_imp himp_none r τs h1 with h' | h'
      · exact Or.inl (by simp [GTyList.allExplicitRegions, h'])
      · exact Or.inr h'

theorem containsRegion_explicitAdt_or_imp {tps : List TyParamDecl}
    (himp_none : ∀ tp ∈ tps, tp.noBorrows = true → tp.implicitRegion = none) (r : LLBC.RegionVar) :
    ∀ (s : GAdtSpec), s.containsRegion tps r = true →
      r ∈ s.allExplicitRegions ∨ ∃ tp ∈ tps, tp.noBorrows = false ∧ tp.implicitRegion = some r
  | .mk _ args _ _ _ _ _ _ rs _, h => by
    simp only [GAdtSpec.containsRegion, Bool.or_eq_true, List.contains_eq_mem, decide_eq_true_eq] at h
    rcases h with h0 | h1
    · exact Or.inl (by simp [GAdtSpec.allExplicitRegions, h0])
    · rcases containsRegion_explicitList_or_imp himp_none r args h1 with h' | h'
      · exact Or.inl (by simp [GAdtSpec.allExplicitRegions, h'])
      · exact Or.inr h'

theorem containsRegion_explicit_or_imp {tps : List TyParamDecl}
    (himp_none : ∀ tp ∈ tps, tp.noBorrows = true → tp.implicitRegion = none) (r : LLBC.RegionVar) :
    ∀ (τ : GTy), τ.containsRegion tps r = true →
      r ∈ τ.allExplicitRegions ∨ ∃ tp ∈ tps, tp.noBorrows = false ∧ tp.implicitRegion = some r
  | .bool, h | .int, h | .unit, h | .rawPtr _, h => by simp [GTy.containsRegion] at h
  | .pair τ₀ τ₁, h | .sum τ₀ τ₁, h => by
    simp only [GTy.containsRegion, Bool.or_eq_true] at h
    rcases h with h0 | h1
    · rcases containsRegion_explicit_or_imp himp_none r τ₀ h0 with h' | h'
      · exact Or.inl (by simp [GTy.allExplicitRegions, h'])
      · exact Or.inr h'
    · rcases containsRegion_explicit_or_imp himp_none r τ₁ h1 with h' | h'
      · exact Or.inl (by simp [GTy.allExplicitRegions, h'])
      · exact Or.inr h'
  | .ref ρ τ₀, h | .refMut ρ τ₀, h => by
    simp only [GTy.containsRegion, Bool.or_eq_true, beq_iff_eq] at h
    rcases h with rfl | h0
    · exact Or.inl (by simp [GTy.allExplicitRegions])
    · rcases containsRegion_explicit_or_imp himp_none r τ₀ h0 with h' | h'
      · exact Or.inl (by simp [GTy.allExplicitRegions, h'])
      · exact Or.inr h'
  | .unsafeCell τ₀, h => containsRegion_explicit_or_imp himp_none r τ₀ h
  | .adt s, h => containsRegion_explicitAdt_or_imp himp_none r s h
  | .tvar α, h => by
    dsimp only [GTy.containsRegion] at h
    rcases Option.eq_none_or_eq_some (tps.find? (·.id == α)) with hf | ⟨tp, hf⟩
    · simp [hf] at h
    · have hmem := List.mem_of_find?_eq_some hf
      cases hnb : tp.noBorrows
      · cases himp_r : tp.implicitRegion with
        | none => simp [hf, himp_r] at h
        | some r_tp =>
          simp only [hf, himp_r, beq_iff_eq] at h
          have hreq : r_tp = r := Option.some.inj h
          subst hreq; exact Or.inr ⟨tp, hmem, hnb, himp_r⟩
      · simp [hf, himp_none tp hmem hnb] at h
end

theorem containsRegion_and_mapRegion_eq {tps : List TyParamDecl} {fnRegs : List LLBC.RegionVar}
    {θ : TySubst} (hval : ValidTySubst tps fnRegs θ)
    (himp_none : ∀ tp ∈ tps, tp.noBorrows = true → tp.implicitRegion = none)
    (himp_uniq : ∀ tp ∈ tps, ∀ tp' ∈ tps, tp'.id ≠ tp.id →
      tp.implicitRegion.isSome → tp'.implicitRegion ≠ tp.implicitRegion)
    (htp_uniq : ∀ tp₁ ∈ tps, ∀ tp₂ ∈ tps, tp₁.id = tp₂.id → tp₁.implicitRegion = tp₂.implicitRegion)
    {sigRegs : List LLBC.RegionVar} (hreg_disj : ∀ r ∈ sigRegs, ExplicitRegScoped tps θ r)
    {τ : GTy} (hexp : ∀ ρ ∈ τ.allExplicitRegions, ExplicitRegScoped tps θ ρ)
    {r r' c : LLBC.RegionVar} (hr : r ∈ sigRegs ++ implicitRegsGen tps) (hc : c ∈ mapRegion tps θ r)
    (hr' : τ.containsRegion tps r' = true) (hcr' : c ∈ mapRegion tps θ r') :
    r' = r := by
  rcases containsRegion_explicit_or_imp himp_none r' τ hr' with hex | himp_ex
  · rw [(hexp r' hex).mapRegion_eq, List.mem_singleton] at hcr'
    exact (mapRegion_explicit_eq_of_mem himp_uniq hreg_disj (hexp r' hex) hr (hcr' ▸ hc)).symm
  · have hm : r' ∈ sigRegs ++ implicitRegsGen tps := List.mem_append.mpr (Or.inr (mem_implicitRegsGen_iff.mpr himp_ex))
    exact mapRegion_inj_of_allRegs hval himp_uniq htp_uniq hreg_disj r' hm r hr c hcr' hc

theorem projInput_containsRegion_false {Ω : LLBCSharp.State} {c : LLBC.RegionVar} :
    ∀ {v : LLBCSharp.Val} {τ : LLBCSharp.Ty} {vals : List LLBCSharp.Val} {projs : List LLBCSharp.AbsProj},
      LLBCSharp.ProjInput Ω c v τ vals projs →
      τ.containsRegion c = false →
      vals = []
  | _, _, _, _, .ignore _, _ => rfl
  | _, _, _, _, .pair h₀ h₁, hnc => by
    simp only [LLBCSharp.Ty.containsRegion, Bool.or_eq_false_iff] at hnc
    simp [projInput_containsRegion_false h₀ hnc.1, projInput_containsRegion_false h₁ hnc.2]
  | _, _, _, _, .sumLeft hinner _ _, hnc => by
    simp only [LLBCSharp.Ty.containsRegion, Bool.or_eq_false_iff] at hnc
    exact projInput_containsRegion_false hinner hnc.1
  | _, _, _, _, .sumRight hinner _ _, hnc => by
    simp only [LLBCSharp.Ty.containsRegion, Bool.or_eq_false_iff] at hnc
    exact projInput_containsRegion_false hinner hnc.2
  | _, _, _, _, .shared _, hnc | _, _, _, _, .«mut» _, hnc => by
    simp [LLBCSharp.Ty.containsRegion] at hnc
  | _, _, _, _, .sharedOpaque hmem _ _ _ _, hnc => by
    simp only [LLBCSharp.Ty.containsRegion, Bool.or_eq_false_iff, beq_eq_false_iff_ne, ne_eq] at hnc
    rcases hmem with rfl | hc <;> simp_all
  | _, _, _, _, .sharedNested _ _ _ _ hinner, hnc => by
    simp only [LLBCSharp.Ty.containsRegion, Bool.or_eq_false_iff, beq_eq_false_iff_ne, ne_eq] at hnc
    simp [beq_false_of_ne hnc.1, projInput_containsRegion_false hinner hnc.2]
  | _, _, _, _, .symProj hreg _ _ _ _, hnc => by rw [hreg] at hnc

theorem projInputNested_containsRegion_false {Ω : LLBCSharp.State} {c : LLBC.RegionVar} :
    ∀ {allowAny : Bool} {v : LLBCSharp.Val} {τ : LLBCSharp.Ty}
      {dir nest : List LLBCSharp.Val} {projs pipe : List LLBCSharp.AbsProj},
      LLBCSharp.ProjInputNested Ω c allowAny v τ dir nest projs pipe →
      τ.containsRegion c = false →
      dir = [] ∧ nest = [] ∧ projs = [] ∧ pipe = []
  | _, _, _, _, _, _, _, .base h, hnc => by
    have hdir := projInput_containsRegion_false h hnc
    have hprojs : ∀ {v τ vals projs}, LLBCSharp.ProjInput Ω c v τ vals projs → τ.containsRegion c = false → projs = [] := by
      intro v τ vals projs hp hnc'
      induction hp with
      | ignore _ | shared _ | «mut» _ | sharedOpaque _ _ _ _ _ => rfl
      | pair _ _ ih₀ ih₁ =>
        simp only [LLBCSharp.Ty.containsRegion, Bool.or_eq_false_iff] at hnc'
        simp [ih₀ hnc'.1, ih₁ hnc'.2]
      | sumLeft _ _ _ ih =>
        simp only [LLBCSharp.Ty.containsRegion, Bool.or_eq_false_iff] at hnc'
        exact ih hnc'.1
      | sumRight _ _ _ ih =>
        simp only [LLBCSharp.Ty.containsRegion, Bool.or_eq_false_iff] at hnc'
        exact ih hnc'.2
      | sharedNested _ _ _ _ _ ih =>
        simp only [LLBCSharp.Ty.containsRegion, Bool.or_eq_false_iff] at hnc'
        exact ih hnc'.2
      | symProj hreg _ _ _ _ => rw [hreg] at hnc'; cases hnc'
    exact ⟨hdir, rfl, hprojs h hnc, rfl⟩
  | _, _, _, _, _, _, _, .pair h₀ h₁, hnc => by
    simp only [LLBCSharp.Ty.containsRegion, Bool.or_eq_false_iff] at hnc
    have r₀ := projInputNested_containsRegion_false h₀ hnc.1
    have r₁ := projInputNested_containsRegion_false h₁ hnc.2
    simp [r₀.1, r₀.2.1, r₀.2.2.1, r₀.2.2.2, r₁.1, r₁.2.1, r₁.2.2.1, r₁.2.2.2]
  | _, _, _, _, _, _, _, .sumLeft hinner _ _, hnc => by
    simp only [LLBCSharp.Ty.containsRegion, Bool.or_eq_false_iff] at hnc
    exact projInputNested_containsRegion_false hinner hnc.1
  | _, _, _, _, _, _, _, .sumRight hinner _ _, hnc => by
    simp only [LLBCSharp.Ty.containsRegion, Bool.or_eq_false_iff] at hnc
    exact projInputNested_containsRegion_false hinner hnc.2
  | _, _, _, _, _, _, _, .mutNested _ _ _ hinner, hnc => by
    simp only [LLBCSharp.Ty.containsRegion, Bool.or_eq_false_iff, beq_eq_false_iff_ne, ne_eq] at hnc
    have r_in := projInputNested_containsRegion_false hinner hnc.2
    simp [beq_false_of_ne hnc.1, hnc.2, r_in.1, r_in.2.1, r_in.2.2.1]
  | _, _, _, _, _, _, _, .symProjInner hreg _ _ _, hnc => by rw [hreg] at hnc; cases hnc

theorem projInputGen_ignore_subst {tps : List TyParamDecl} {fnRegs : List LLBC.RegionVar}
    {θ : TySubst} (hval : ValidTySubst tps fnRegs θ)
    (himp : ∀ tp ∈ tps, tp.noBorrows = false → ∃ r_tp, tp.implicitRegion = some r_tp)
    (himp_none : ∀ tp ∈ tps, tp.noBorrows = true → tp.implicitRegion = none)
    (himp_uniq : ∀ tp ∈ tps, ∀ tp' ∈ tps, tp'.id ≠ tp.id →
      tp.implicitRegion.isSome → tp'.implicitRegion ≠ tp.implicitRegion)
    (htp_uniq : ∀ tp₁ ∈ tps, ∀ tp₂ ∈ tps, tp₁.id = tp₂.id → tp₁.implicitRegion = tp₂.implicitRegion)
    {sigRegs : List LLBC.RegionVar} (hreg_disj : ∀ r ∈ sigRegs, ExplicitRegScoped tps θ r)
    {Ω : GState} {r c : LLBC.RegionVar} (hr : r ∈ sigRegs ++ implicitRegsGen tps) (hc : c ∈ mapRegion tps θ r)
    {allowAny : Bool} {v : GVal} {τ : GTy} (hnoReg : τ.containsRegion tps r = false)
    (hsh : τ.nestedMutShapeOkGen tps = true)
    (hexp : ∀ ρ ∈ τ.allExplicitRegions, ExplicitRegScoped tps θ ρ) :
    ∃ dir nest,
      LLBCSharp.ProjInputNested (substGState tps θ Ω) c allowAny (substGVal θ v) (substGTySym θ τ)
        dir nest ([].filterMap (substGAbsProj? tps θ)) ([].filterMap (substGAbsProj? tps θ)) ∧
      (noDirectAt c (substGTySym θ τ) = true → dir = []) ∧
      (noNestedAt c (substGTySym θ τ) = true → nest = []) ∧
      (noNestBeforeDir c (substGTySym θ τ) = true → dir ++ nest = ([].map (substGVal θ))) := by
  have hnc : (substGTySym θ τ).containsRegion c = false := by
    by_cases hc' : (substGTySym θ τ).containsRegion c = true
    · rw [substGTySym_containsRegion_iff hval himp himp_none himp_uniq hsh
        (fun ρ hρ => (hexp ρ hρ).1) c] at hc'
      rcases hc' with ⟨r', hr', hcr'⟩
      have hneq := containsRegion_and_mapRegion_eq hval himp_none himp_uniq htp_uniq hreg_disj hexp hr hc hr' hcr'
      subst hneq; rw [hnoReg] at hr'; cases hr'
    · exact Bool.eq_false_iff.mpr hc'
  exact ⟨[], [], .base (.ignore hnc), fun _ => rfl, fun _ => rfl, fun _ => rfl⟩

end SubstInstSig
open SubstInstSig

theorem projInputGen_substNested {tps : List TyParamDecl} {fnRegs : List LLBC.RegionVar}
    {θ : TySubst} (hval : ValidTySubst tps fnRegs θ)
    (himp : ∀ tp ∈ tps, tp.noBorrows = false → ∃ r_tp, tp.implicitRegion = some r_tp)
    (himp_none : ∀ tp ∈ tps, tp.noBorrows = true → tp.implicitRegion = none)
    (himp_uniq : ∀ tp ∈ tps, ∀ tp' ∈ tps, tp'.id ≠ tp.id →
      tp.implicitRegion.isSome → tp'.implicitRegion ≠ tp.implicitRegion)
    (htp_uniq : ∀ tp₁ ∈ tps, ∀ tp₂ ∈ tps, tp₁.id = tp₂.id → tp₁.implicitRegion = tp₂.implicitRegion)
    (hflat_tvar : ∀ tp ∈ tps, SubstInstSig.flatTvarShapeOk false (LLBCSharp.toSymbolicTy (θ tp.id)) = true)
    {sigRegs : List LLBC.RegionVar} (hreg_disj : ∀ r ∈ sigRegs, ExplicitRegScoped tps θ r)
    {Ω : GState} {regions : List LLBC.RegionVar}
    {r c : LLBC.RegionVar} (hr : r ∈ sigRegs ++ implicitRegsGen tps) (hc : c ∈ mapRegion tps θ r) :
    ∀ {allowAny : Bool} {v : GVal} {τ : GTy} {vs : List GVal} {m p : List GAbsProj},
      ProjInputGen tps r v τ vs m p →
      WellTypedArgGen tps Ω regions allowAny v τ →
      v.noRawPtrRegionsOf tps = true → τ.noRawPtrRegionsOf tps = true →
      τ.nestedMutShapeOkGen tps = true →
      (∀ ρ ∈ τ.allExplicitRegions, ExplicitRegScoped tps θ ρ) →
      ∃ dir nest,
        LLBCSharp.ProjInputNested (substGState tps θ Ω) c allowAny (substGVal θ v) (substGTySym θ τ)
          dir nest (m.filterMap (substGAbsProj? tps θ)) (p.filterMap (substGAbsProj? tps θ)) ∧
        (noDirectAt c (substGTySym θ τ) = true → dir = []) ∧
        (noNestedAt c (substGTySym θ τ) = true → nest = []) ∧
        (noNestBeforeDir c (substGTySym θ τ) = true → dir ++ nest = vs.map (substGVal θ)) := by
  intro allowAny v τ vs m p h hw
  induction hw generalizing vs m p with
  | @symbolic _ v τ hnoBor _ _ _ =>
    intro _ _ hsh hexp
    have hnb' := substGTySym_hasBorrows_false_of_hasBorrowsOf_false hval hnoBor
    have hnc : (substGTySym θ τ).containsRegion c = false := by
      by_cases hm : (substGTySym θ τ).containsRegion c = true
      · rw [containsRegion_llbc_iff_mem_allRegions, symTy_allRegions_eq_nil_of_hasBorrows_false _ hnb'] at hm; cases hm
      · exact Bool.eq_false_iff.mpr hm
    have hri := projInputGen_subst_of_containsRegion_false hval himp himp_none himp_uniq htp_uniq hreg_disj
      hr hc h hsh hexp hnc
    refine ⟨[], [], ?_, fun _ => rfl, fun _ => rfl, ?_⟩
    · rw [hri.2.1, hri.2.2]; exact .base (.ignore hnc)
    · intro _; simp [hri.1]
  | pair _ _ ih₀ ih₁ =>
    intro hnv hnt hsh hexp
    cases h with
    | ignore hnoReg => exact projInputGen_ignore_subst hval himp himp_none himp_uniq htp_uniq hreg_disj hr hc hnoReg hsh hexp
    | pair h₀ h₁ =>
      simp only [GVal.noRawPtrRegionsOf, Bool.and_eq_true] at hnv
      simp only [GTy.noRawPtrRegionsOf, Bool.and_eq_true] at hnt
      simp only [GTy.nestedMutShapeOkGen, Bool.and_eq_true] at hsh
      simp only [GTy.allExplicitRegions, List.mem_append] at hexp
      obtain ⟨d₀, n₀, hp₀, hd₀, hn₀, hbn₀⟩ := ih₀ h₀ hnv.1 hnt.1 hsh.1 (fun ρ hρ => hexp ρ (Or.inl hρ))
      obtain ⟨d₁, n₁, hp₁, hd₁, hn₁, hbn₁⟩ := ih₁ h₁ hnv.2 hnt.2 hsh.2 (fun ρ hρ => hexp ρ (Or.inr hρ))
      refine ⟨d₀ ++ d₁, n₀ ++ n₁, ?_, ?_, ?_, ?_⟩
      · dsimp only [substGVal, substGValWith]
        rw [list_filterMap_append, list_filterMap_append, substGTySym_pair]
        exact .pair hp₀ hp₁
      · intro h'; simp only [substGTySym_pair, noDirectAt, Bool.and_eq_true] at h'
        simp [hd₀ h'.1, hd₁ h'.2]
      · intro h'; simp only [substGTySym_pair, noNestedAt, Bool.and_eq_true] at h'
        simp [hn₀ h'.1, hn₁ h'.2]
      · intro h'; simp only [substGTySym_pair, noNestBeforeDir, Bool.and_eq_true, Bool.or_eq_true] at h'
        rw [List.map_append, ← hbn₀ h'.1.1, ← hbn₁ h'.1.2]
        rcases h'.2 with hnd | hdr
        · rw [hn₀ hnd]; simp [List.append_assoc]
        · rw [hd₁ hdr]; simp [List.append_assoc]
  | sumLeft _ heq₁ ih =>
    intro hnv hnt hsh hexp
    cases h with
    | ignore hnoReg => exact projInputGen_ignore_subst hval himp himp_none himp_uniq htp_uniq hreg_disj hr hc hnoReg hsh hexp
    | sumLeft hinner _ hnoMut =>
      simp only [GVal.noRawPtrRegionsOf, Bool.and_eq_true] at hnv
      simp only [GTy.noRawPtrRegionsOf, Bool.and_eq_true] at hnt
      simp only [GTy.nestedMutShapeOkGen, Bool.and_eq_true] at hsh
      simp only [GTy.allExplicitRegions, List.mem_append] at hexp
      obtain ⟨d, n, hp, hd, hn, hbn⟩ := ih hinner hnv.1 hnt.1 hsh.1 (fun ρ hρ => hexp ρ (Or.inl hρ))
      have hnoMut' := hasMutBorrowsInGen_false_imp_giveBack_none hval himp_uniq htp_uniq hreg_disj hr hc
        (.sum _ _) (by simpa using hnoMut) (fun ρ hρ => by
          simp only [GTy.allExplicitRegions, List.mem_append] at hρ; exact hexp ρ hρ)
      rw [substGTySym_sum] at hnoMut' ⊢
      refine ⟨d, n, .sumLeft hp (eqUpToRegions_substGTySym_of_eqUpToRegions heq₁ θ) hnoMut', ?_, ?_, ?_⟩
      · intro h'; simp only [noDirectAt, Bool.and_eq_true] at h'; exact hd h'.1
      · intro h'; simp only [noNestedAt, Bool.and_eq_true] at h'; exact hn h'.1
      · intro h'; simp only [noNestBeforeDir, Bool.and_eq_true] at h'; exact hbn h'.1
  | sumRight _ heq₀ ih =>
    intro hnv hnt hsh hexp
    cases h with
    | ignore hnoReg => exact projInputGen_ignore_subst hval himp himp_none himp_uniq htp_uniq hreg_disj hr hc hnoReg hsh hexp
    | sumRight hinner _ hnoMut =>
      simp only [GVal.noRawPtrRegionsOf, Bool.and_eq_true] at hnv
      simp only [GTy.noRawPtrRegionsOf, Bool.and_eq_true] at hnt
      simp only [GTy.nestedMutShapeOkGen, Bool.and_eq_true] at hsh
      simp only [GTy.allExplicitRegions, List.mem_append] at hexp
      obtain ⟨d, n, hp, hd, hn, hbn⟩ := ih hinner hnv.1 hnt.2 hsh.2 (fun ρ hρ => hexp ρ (Or.inr hρ))
      have hnoMut' := hasMutBorrowsInGen_false_imp_giveBack_none hval himp_uniq htp_uniq hreg_disj hr hc
        (.sum _ _) (by simpa using hnoMut) (fun ρ hρ => by
          simp only [GTy.allExplicitRegions, List.mem_append] at hρ; exact hexp ρ hρ)
      rw [substGTySym_sum] at hnoMut' ⊢
      refine ⟨d, n, .sumRight hp (eqUpToRegions_substGTySym_of_eqUpToRegions heq₀ θ) hnoMut', ?_, ?_, ?_⟩
      · intro h'; simp only [noDirectAt, Bool.and_eq_true] at h'; exact hd h'.2
      · intro h'; simp only [noNestedAt, Bool.and_eq_true] at h'; exact hn h'.2
      · intro h'; simp only [noNestBeforeDir, Bool.and_eq_true] at h'; exact hbn h'.2
  | shared _ _ _ _ _ _ | staticShared _ _ _ _ _ _ _ _ _ _ _ =>
    intro _ _ hsh hexp
    cases h with
    | ignore hnoReg => exact projInputGen_ignore_subst hval himp himp_none himp_uniq htp_uniq hreg_disj hr hc hnoReg hsh hexp
    | shared hnoBor =>
      simp only [GTy.allExplicitRegions, List.mem_cons] at hexp
      rw [(hexp _ (Or.inl rfl)).mapRegion_eq, List.mem_singleton] at hc; subst hc
      exact ⟨[.borrowShr _ (substGTySym θ _)], [],
        .base (.shared (substGTySym_hasBorrows_false_of_hasBorrowsOf_false hval hnoBor)),
        fun h' => by rw [substGTySym_ref, noDirectAt, Bool.and_eq_true, bne_iff_ne] at h'; exact absurd rfl h'.1,
        fun _ => rfl, fun _ => by simp [substGVal, substGValWith]⟩
  | mutPlain _ hnoBor _ _ _ | staticMut hnoBor _ _ _ _ _ _ _ _ _ =>
    intro _ _ hsh hexp
    cases h with
    | ignore hnoReg => exact projInputGen_ignore_subst hval himp himp_none himp_uniq htp_uniq hreg_disj hr hc hnoReg hsh hexp
    | mutPlain _ hv =>
      simp only [GTy.allExplicitRegions, List.mem_cons] at hexp
      rw [(hexp _ (Or.inl rfl)).mapRegion_eq, List.mem_singleton] at hc; subst hc
      have hnbv := isPlainVal_imp_hasNoBorrows _ (substGValWith_isPlainVal_of_isPlain false (fun _ => 0) θ hv)
      exact ⟨[.borrowMut _ (.ignored (substGTySym θ _))], [],
        .base (.mut hnbv),
        fun h' => by rw [substGTySym_refMut, noDirectAt, bne_iff_ne] at h'; exact absurd rfl h',
        fun _ => rfl, fun _ => by simp [substGVal, substGValWith]⟩
    | mutNested hbor _ _ _ => rw [hbor] at hnoBor; cases hnoBor
  | @mutNested allowAny ℓ v_in ρ' τ_in _ hbor _ _ hw_in ih =>
    intro hnv hnt hsh hexp
    cases h with
    | ignore hnoReg => exact projInputGen_ignore_subst hval himp himp_none himp_uniq htp_uniq hreg_disj hr hc hnoReg hsh hexp
    | mutPlain hnb _ => rw [hnb] at hbor; cases hbor
    | mutNested _ hflat hnoSelf hinner =>
      simp only [GVal.noRawPtrRegionsOf] at hnv
      simp only [GTy.noRawPtrRegionsOf] at hnt
      simp only [GTy.nestedMutShapeOkGen] at hsh
      simp only [GTy.allExplicitRegions, List.mem_cons] at hexp
      have hρ' := hexp ρ' (Or.inl rfl)
      have hceq_iff : c = ρ' ↔ r = ρ' :=
        ⟨fun h' => mapRegion_explicit_eq_of_mem himp_uniq hreg_disj hρ' hr (h' ▸ hc),
         fun h' => by rw [h', hρ'.mapRegion_eq, List.mem_singleton] at hc; exact hc⟩
      cases hb : (substGTySym θ τ_in).hasBorrows with
      | false =>
        by_cases hcp : c = ρ'
        · subst hcp
          have hrp := hceq_iff.mp rfl
          have hp := wellTypedArgGen_hasBorrows_false_plain hval hw_in hnv hnt hb
          have hnbv := isPlainVal_imp_hasNoBorrows _ hp.1
          refine ⟨[.borrowMut ℓ (.ignored (substGTySym θ τ_in))], [], ?_, ?_, ?_, ?_⟩
          · simpa [hrp, substGTySym_refMut, substGVal, substGValWith] using
              LLBCSharp.ProjInputNested.base (LLBCSharp.ProjInput.mut hnbv)
          · intro h'; simp [substGTySym_refMut, noDirectAt] at h'
          · intro _; rfl
          · intro _; simp [hrp, substGVal, substGValWith]
        · have hrp : r ≠ ρ' := fun heq => hcp (hceq_iff.mpr heq)
          have hnc_in : (substGTySym θ τ_in).containsRegion c = false := by
            by_cases hm : (substGTySym θ τ_in).containsRegion c = true
            · rw [containsRegion_llbc_iff_mem_allRegions, symTy_allRegions_eq_nil_of_hasBorrows_false _ hb] at hm; cases hm
            · exact Bool.eq_false_iff.mpr hm
          have hnc : (substGTySym θ (.refMut ρ' τ_in)).containsRegion c = false := by
            simp [substGTySym_refMut, LLBCSharp.Ty.containsRegion, hcp, hnc_in]
          have hri := projInputGen_subst_of_containsRegion_false hval himp himp_none himp_uniq htp_uniq hreg_disj
            hr hc hinner hsh (fun ρ hρ => hexp ρ (Or.inr hρ)) hnc_in
          have hnr_in : τ_in.containsRegion tps r = false := by
            cases htc : τ_in.containsRegion tps r with
            | false => rfl
            | true =>
              have hc' : (substGTySym θ τ_in).containsRegion c = true :=
                (substGTySym_containsRegion_iff hval himp himp_none himp_uniq hsh
                  (fun ρ hρ => (hexp ρ (Or.inr hρ)).1) c).mpr ⟨r, htc, hc⟩
              rw [hc'] at hnc_in; cases hnc_in
          refine ⟨[], [], ?_, fun _ => rfl, fun _ => rfl, ?_⟩
          · simpa [hrp, hnr_in, hri.2.1, hri.2.2] using LLBCSharp.ProjInputNested.base (LLBCSharp.ProjInput.ignore hnc)
          · intro _; simp [hrp, hri.1]
      | true =>
        obtain ⟨id, in_n, hp_in, _, _, hbn_in⟩ := ih hinner hnv hnt hsh (fun ρ hρ => hexp ρ (Or.inr hρ))
        have hflat' := substGTySym_flatMut_of_flatMutGen hval hflat
        have hnoSelf' : (substGTySym θ τ_in).containsRegion ρ' = false := by
          by_cases hcr : (substGTySym θ τ_in).containsRegion ρ' = true
          · rw [substGTySym_containsRegion_iff hval himp himp_none himp_uniq hsh
              (fun ρ hρ => (hexp ρ (Or.inr hρ)).1) ρ'] at hcr
            rcases hcr with ⟨r', hr', hcr'⟩
            have hr'_eq : r' = ρ' := by
              by_cases hm : ∃ tp ∈ tps, tp.implicitRegion = some r'
              · rcases hm with ⟨tp, htp, himp_r⟩
                rw [mapRegion_of_tvar himp_uniq htp himp_r] at hcr'; exact absurd hcr' (hρ'.2 tp htp)
              · rw [mapRegion_of_not_imp (fun tp htp h' => hm ⟨tp, htp, h'⟩), List.mem_singleton] at hcr'; exact hcr'.symm
            subst hr'_eq; rw [hnoSelf] at hr'; cases hr'
          · exact Bool.eq_false_iff.mpr hcr
        have hcr_iff : (substGTySym θ τ_in).containsRegion c = true ↔ τ_in.containsRegion tps r = true := by
          constructor
          · intro hc'
            rw [substGTySym_containsRegion_iff hval himp himp_none himp_uniq hsh
              (fun ρ hρ => (hexp ρ (Or.inr hρ)).1) c] at hc'
            rcases hc' with ⟨r', hr', hcr'⟩
            have heq := containsRegion_and_mapRegion_eq hval himp_none himp_uniq htp_uniq hreg_disj
              (fun ρ hρ => hexp ρ (Or.inr hρ)) hr hc hr' hcr'
            exact heq ▸ hr'
          · intro hr'
            exact (substGTySym_containsRegion_iff hval himp himp_none himp_uniq hsh
              (fun ρ hρ => (hexp ρ (Or.inr hρ)).1) c).mpr ⟨r, hr', hc⟩
        have hpmap := mapRegion_mem_allRegs hval hc
        by_cases hcp : c = ρ'
        · have hrp := hceq_iff.mp hcp
          refine ⟨[.borrowMut ℓ (.ignored (substGTySym θ τ_in))], [], ?_, ?_, fun _ => rfl, ?_⟩
          · simpa [hcp, hrp, substGTySym_refMut, substGVal, substGValWith] using
              LLBCSharp.ProjInputNested.mutNested hb hflat' hnoSelf' hp_in
          · intro h'; simp [substGTySym_refMut, noDirectAt, hcp] at h'
          · intro _; simp [hrp, substGVal, substGValWith]
        · have hrp : r ≠ ρ' := fun heq => hcp (hceq_iff.mpr heq)
          have hcin_bool : (substGTySym θ τ_in).containsRegion c = τ_in.containsRegion tps r :=
            Bool.eq_iff_iff.mpr hcr_iff
          refine ⟨[], id ++ in_n, ?_, fun _ => rfl, ?_, ?_⟩
          · have hmn := LLBCSharp.ProjInputNested.mutNested (allowAny := allowAny) (ℓ := ℓ) hb hflat' hnoSelf' hp_in
            simp only [hcin_bool] at hmn ⊢
            cases htr : τ_in.containsRegion tps r
            · simp [htr, beq_false_of_ne hcp, beq_false_of_ne hrp, substGVal, substGValWith] at hmn ⊢; exact hmn
            · simp [htr, hcp, hrp, hpmap, substGAbsProj?, substGVal, substGValWith] at hmn ⊢; exact hmn
          · intro h'; simp only [substGTySym_refMut, noNestedAt, Bool.and_eq_true] at h'
            cases htr : τ_in.containsRegion tps r
            · have hnc_in : (substGTySym θ τ_in).containsRegion c = false := by rw [hcin_bool, htr]
              have rnil := projInputNested_containsRegion_false hp_in hnc_in
              simp [rnil.1, rnil.2.1]
            · simp [Ne.symm hcp, hb, hflat', hcin_bool, htr] at h'
          · intro h'; simp only [substGTySym_refMut, noNestBeforeDir] at h'
            simp [hrp, hbn_in h']
  | @symProj allowAny σ τ_sv τ _ _ _ _ hh _ _ =>
    intro _ _ hsh hexp
    cases h with
    | ignore hnoReg => exact projInputGen_ignore_subst hval himp himp_none himp_uniq htp_uniq hreg_disj hr hc hnoReg hsh hexp
    | symProj hreg hflat hnoRefInRef heq =>
      have hc' : (substGTySym θ τ).containsRegion c = true :=
        (substGTySym_containsRegion_iff hval himp himp_none himp_uniq hsh (fun ρ hρ => (hexp ρ hρ).1) c).mpr
          ⟨r, hreg, hc⟩
      have hbor : (substGTySym θ τ).hasBorrows = true := by
        cases hb : (substGTySym θ τ).hasBorrows
        · rw [containsRegion_llbc_iff_mem_allRegions, symTy_allRegions_eq_nil_of_hasBorrows_false _ hb] at hc'; cases hc'
        · rfl
      have hflat' := substGTySym_flatMut_of_flatMutGen hval hflat
      have heq' := eqUpToRegions_substGTySym_of_eqUpToRegions heq θ
      have hbor_sv : (substGTySym θ τ_sv).hasBorrows = true := (symTy_hasBorrows_of_eqUpToRegions heq').trans hbor
      have hnoRef' := substGTySym_noRefInRef_of_noRefInRefGen hval hnoRefInRef
      have hpmap := mapRegion_mem_allRegs hval hc
      have hm' : ([GAbsProj.projBorrows σ τ [r]].filterMap (substGAbsProj? tps θ)) =
          [LLBCSharp.AbsProj.projBorrows σ (substGTySym θ τ) [c]] := by
        simp [substGAbsProj?, hpmap]
      dsimp only [substGVal, substGValWith]; rw [hbor_sv, hm']
      cases allowAny with
      | true => exact ⟨[], [], .symProjInner hc' hflat' heq' hnoRef', fun _ => rfl, fun _ => rfl, fun _ => rfl⟩
      | false =>
        have hhead : (substGTySym θ τ).isSymProjHead = true := by
          rcases hh with hfl | hsph | ⟨α, rfl⟩
          · cases hfl
          · exact substGTySym_isSymProjHead hsph
          · exact flatTvarShapeOk_isSymProjHead hflat_tvar α hbor hflat
        exact ⟨[], [], .base (.symProj hc' hflat' heq' hhead hnoRef'), fun _ => rfl, fun _ => rfl, fun _ => rfl⟩

namespace SubstInstSig

def noDirectAtList (c : LLBC.RegionVar) (τs : List LLBCSharp.Ty) : Bool :=
  τs.all (noDirectAt c)

def noNestedAtList (c : LLBC.RegionVar) (τs : List LLBCSharp.Ty) : Bool :=
  τs.all (noNestedAt c)

end SubstInstSig
open SubstInstSig

theorem projInputsGen_substNested {tps : List TyParamDecl} {fnRegs : List LLBC.RegionVar}
    {θ : TySubst} (hval : ValidTySubst tps fnRegs θ)
    (himp : ∀ tp ∈ tps, tp.noBorrows = false → ∃ r_tp, tp.implicitRegion = some r_tp)
    (himp_none : ∀ tp ∈ tps, tp.noBorrows = true → tp.implicitRegion = none)
    (himp_uniq : ∀ tp ∈ tps, ∀ tp' ∈ tps, tp'.id ≠ tp.id →
      tp.implicitRegion.isSome → tp'.implicitRegion ≠ tp.implicitRegion)
    (htp_uniq : ∀ tp₁ ∈ tps, ∀ tp₂ ∈ tps, tp₁.id = tp₂.id → tp₁.implicitRegion = tp₂.implicitRegion)
    (hflat_tvar : ∀ tp ∈ tps, SubstInstSig.flatTvarShapeOk false (LLBCSharp.toSymbolicTy (θ tp.id)) = true)
    {sigRegs : List LLBC.RegionVar} (hreg_disj : ∀ r ∈ sigRegs, ExplicitRegScoped tps θ r)
    {Ω : GState} {regions : List LLBC.RegionVar}
    {r c : LLBC.RegionVar} (hr : r ∈ sigRegs ++ implicitRegsGen tps) (hc : c ∈ mapRegion tps θ r) :
    ∀ {vs : List GVal} {τs : List GTy} {vs_out : List GVal} {ms ps : List GAbsProj},
      ProjInputsGen tps r vs τs vs_out ms ps →
      WellTypedArgsGen tps Ω regions vs τs →
      (∀ v ∈ vs, v.noRawPtrRegionsOf tps = true) →
      (∀ τ ∈ τs, τ.noRawPtrRegionsOf tps = true) →
      (∀ τ ∈ τs, τ.nestedMutShapeOkGen tps = true) →
      (∀ τ ∈ τs, ∀ ρ ∈ τ.allExplicitRegions, ExplicitRegScoped tps θ ρ) →
      ∃ dirs nests,
        LLBCSharp.ProjInputsNested (substGState tps θ Ω) c (vs.map (substGVal θ)) (τs.map (substGTySym θ))
          dirs nests (ms.filterMap (substGAbsProj? tps θ)) (ps.filterMap (substGAbsProj? tps θ)) ∧
        (noDirectAtList c (τs.map (substGTySym θ)) = true → dirs = []) ∧
        (noNestedAtList c (τs.map (substGTySym θ)) = true → nests = []) ∧
        (noNestBeforeDirList c (τs.map (substGTySym θ)) = true → dirs ++ nests = vs_out.map (substGVal θ))
  | [], [], _, _, _, .nil, .nil, _, _, _, _ =>
    ⟨[], [], .nil, fun _ => rfl, fun _ => rfl, fun _ => rfl⟩
  | v :: vs, τ :: τs, _, _, _, .cons hh ht, .cons wh wt, hnv, hnt, hsh, hexp => by
    obtain ⟨dh, nh, hph, hdh, hnh, hbnh⟩ := projInputGen_substNested hval himp himp_none himp_uniq
      htp_uniq hflat_tvar hreg_disj hr hc hh wh
      (hnv v List.mem_cons_self) (hnt τ List.mem_cons_self) (hsh τ List.mem_cons_self)
      (hexp τ List.mem_cons_self)
    obtain ⟨dt, nt, hpt, hdt, hnt', hbnt⟩ := projInputsGen_substNested hval himp himp_none himp_uniq
      htp_uniq hflat_tvar hreg_disj hr hc ht wt
      (fun x hx => hnv x (List.mem_cons_of_mem _ hx))
      (fun x hx => hnt x (List.mem_cons_of_mem _ hx))
      (fun x hx => hsh x (List.mem_cons_of_mem _ hx))
      (fun x hx => hexp x (List.mem_cons_of_mem _ hx))
    refine ⟨dh ++ dt, nh ++ nt, ?_, ?_, ?_, ?_⟩
    · simp only [List.map_cons, List.filterMap_append]
      exact .cons hph hpt
    · intro h'; simp only [List.map_cons, noDirectAtList, List.all_cons, Bool.and_eq_true] at h'
      simp [hdh h'.1, hdt h'.2]
    · intro h'; simp only [List.map_cons, noNestedAtList, List.all_cons, Bool.and_eq_true] at h'
      simp [hnh h'.1, hnt' h'.2]
    · intro h'; simp only [List.map_cons, noNestBeforeDirList, Bool.and_eq_true, Bool.or_eq_true] at h'
      rw [List.map_append, ← hbnh h'.1.1, ← hbnt h'.2]
      rcases h'.1.2 with hnh_c | hdt_c
      · rw [hnh hnh_c]; simp [List.append_assoc]
      · rw [hdt hdt_c]; simp [List.append_assoc]

namespace SubstInstSig

theorem projInput_of_projInputNested_of_wellTyped {Ω : LLBCSharp.State} {c : LLBC.RegionVar}
    {regions : List LLBC.RegionVar} :
    ∀ {v : LLBCSharp.Val} {τ : LLBCSharp.Ty} {dir nest : List LLBCSharp.Val} {projs pipe : List LLBCSharp.AbsProj},
      LLBCSharp.ProjInputNested Ω c false v τ dir nest projs pipe →
      LLBCSharp.WellTypedArg Ω regions v τ →
      (∀ c' ∈ regions, τ.collectNestedOuterRegions c' = []) →
      LLBCSharp.ProjInput Ω c v τ dir projs ∧ nest = [] ∧ pipe = [] := by
  intro v τ dir nest projs pipe hpn hw hc
  induction hw generalizing dir nest projs pipe with
  | @symbolic _ τ hnb _ _ _ =>
    have hnc : τ.containsRegion c = false := by
      by_cases hm : τ.containsRegion c = true
      · rw [containsRegion_llbc_iff_mem_allRegions, symTy_allRegions_eq_nil_of_hasBorrows_false _ hnb] at hm; cases hm
      · exact Bool.eq_false_iff.mpr hm
    obtain ⟨rfl, rfl, rfl, rfl⟩ := projInputNested_containsRegion_false hpn hnc
    exact ⟨.ignore hnc, rfl, rfl⟩
  | pair _ _ ih₀ ih₁ =>
    cases hpn with
    | base h => exact ⟨h, rfl, rfl⟩
    | pair h₀ h₁ =>
      have hc₀ : ∀ c' ∈ regions, _ := fun c' hc' => (collectNestedOuterRegions_nil_pair_left (hc c' hc')).1
      have hc₁ : ∀ c' ∈ regions, _ := fun c' hc' => (collectNestedOuterRegions_nil_pair_left (hc c' hc')).2
      have r₀ := ih₀ h₀ hc₀
      have r₁ := ih₁ h₁ hc₁
      exact ⟨.pair r₀.1 r₁.1, by simp [r₀.2.1, r₁.2.1], by simp [r₀.2.2, r₁.2.2]⟩
  | sumLeft _ _ ih =>
    cases hpn with
    | base h => exact ⟨h, rfl, rfl⟩
    | sumLeft hinner heq₁ hnm =>
      have hc₀ : ∀ c' ∈ regions, _ := fun c' hc' => (collectNestedOuterRegions_nil_sum_left (hc c' hc')).1
      have r := ih hinner hc₀
      exact ⟨.sumLeft r.1 heq₁ hnm, r.2.1, r.2.2⟩
  | sumRight _ _ ih =>
    cases hpn with
    | base h => exact ⟨h, rfl, rfl⟩
    | sumRight hinner heq₀ hnm =>
      have hc₁ : ∀ c' ∈ regions, _ := fun c' hc' => (collectNestedOuterRegions_nil_sum_left (hc c' hc')).2
      have r := ih hinner hc₁
      exact ⟨.sumRight r.1 heq₀ hnm, r.2.1, r.2.2⟩
  | shared _ _ _ _ _ _ | sharedOpaque _ _ _ _ _ _ _ _ | sharedNested _ _ _ _ _ _ _ | symProj _ _ _ _ _ _ _
  | staticShared _ _ _ _ _ _ _ =>
    cases hpn with
    | base h => exact ⟨h, rfl, rfl⟩
  | «mut» _ hnoBor _ _ _ | staticMut hnoBor _ _ _ _ _ _ _ =>
    cases hpn with
    | base h => exact ⟨h, rfl, rfl⟩
    | mutNested hbor _ _ _ => rw [hbor] at hnoBor; cases hnoBor

end SubstInstSig
open SubstInstSig

theorem projInputGen_subst {tps : List TyParamDecl} {fnRegs : List LLBC.RegionVar}
    {θ : TySubst} (hval : ValidTySubst tps fnRegs θ)
    (himp : ∀ tp ∈ tps, tp.noBorrows = false → ∃ r_tp, tp.implicitRegion = some r_tp)
    (himp_none : ∀ tp ∈ tps, tp.noBorrows = true → tp.implicitRegion = none)
    (himp_uniq : ∀ tp ∈ tps, ∀ tp' ∈ tps, tp'.id ≠ tp.id →
      tp.implicitRegion.isSome → tp'.implicitRegion ≠ tp.implicitRegion)
    (htp_uniq : ∀ tp₁ ∈ tps, ∀ tp₂ ∈ tps, tp₁.id = tp₂.id → tp₁.implicitRegion = tp₂.implicitRegion)
    (hflat_tvar : ∀ tp ∈ tps, SubstInstSig.flatTvarShapeOk false (LLBCSharp.toSymbolicTy (θ tp.id)) = true)
    (hnoImpStatic : tps.all (fun tp => tp.implicitRegion != some LLBCSharp.staticRegion) = true)
    {sigRegs : List LLBC.RegionVar} (hreg_disj : ∀ r ∈ sigRegs, ExplicitRegScoped tps θ r)
    {Ω : GState} (her : ErasedAbsEmptyVals tps θ Ω) {regions : List LLBC.RegionVar}
    (hreg_w : ∀ ρ ∈ regions, ExplicitRegScoped tps θ ρ ∨ ∃ tp ∈ tps, tp.noBorrows = false ∧ tp.implicitRegion = some ρ)
    {r c : LLBC.RegionVar} (hr : r ∈ sigRegs ++ implicitRegsGen tps) (hc : c ∈ mapRegion tps θ r)
    (hc_reg : c ∈ regions.flatMap (mapRegion tps θ))
    {v : GVal} {τ : GTy} {vs : List GVal} {m p : List GAbsProj}
    (h : ProjInputGen tps r v τ vs m p) (hw : WellTypedArgGen tps Ω regions false v τ)
    (hnv : v.noRawPtrRegionsOf tps = true) (hnt : τ.noRawPtrRegionsOf tps = true)
    (hsh : τ.nestedMutShapeOkGen tps = true)
    (hst : τ.staticShapeOkOf tps = true)
    (hexp : ∀ ρ ∈ τ.allExplicitRegions, ExplicitRegScoped tps θ ρ)
    (hregs : ∀ r', τ.containsRegion tps r' = true → r' = LLBCSharp.staticRegion ∨ r' ∈ regions)
    (hcnil : ∀ c' ∈ regions.flatMap (mapRegion tps θ), (substGTySym θ τ).collectNestedOuterRegions c' = []) :
    LLBCSharp.ProjInput (substGState tps θ Ω) c (substGVal θ v) (substGTySym θ τ)
      (vs.map (substGVal θ)) (m.filterMap (substGAbsProj? tps θ)) ∧
    p.filterMap (substGAbsProj? tps θ) = [] := by
  obtain ⟨dir, nest, hpn, _, hn, hbn⟩ := projInputGen_substNested hval himp himp_none himp_uniq
    htp_uniq hflat_tvar hreg_disj hr hc h hw hnv hnt hsh hexp
  have hw' := wellTypedArgGen_subst hval himp himp_none himp_uniq hflat_tvar hnoImpStatic her hw
    hnv hnt hsh hst hexp hregs hcnil
  obtain ⟨hpi, hnest, hpipe⟩ := projInput_of_projInputNested_of_wellTyped hpn hw' hcnil
  have hnb : noNestBeforeDir c (substGTySym θ τ) = true := by
    have ha : ∀ τ₀ : LLBCSharp.Ty, τ₀.collectNestedOuterRegions c = [] →
        τ₀.nestedMutShapeOk = true → noNestedAt c τ₀ = true ∧ noNestBeforeDir c τ₀ = true := by
      intro τ₀
      induction τ₀ with
      | bool | int | unit | rawPtr _ | ref _ _ | unsafeCell _ | adt _ =>
        intro _ _; exact ⟨rfl, rfl⟩
      | pair τ₀ τ₁ ih₀ ih₁ =>
        intro hc₀ hs₀
        simp only [LLBCSharp.Ty.nestedMutShapeOk, Bool.and_eq_true] at hs₀
        have r₀ := ih₀ (collectNestedOuterRegions_nil_pair_left hc₀).1 hs₀.1
        have r₁ := ih₁ (collectNestedOuterRegions_nil_pair_left hc₀).2 hs₀.2
        exact ⟨by simp [noNestedAt, r₀.1, r₁.1], by simp [noNestBeforeDir, r₀.2, r₁.2, r₀.1]⟩
      | sum τ₀ τ₁ ih₀ ih₁ =>
        intro hc₀ hs₀
        simp only [LLBCSharp.Ty.nestedMutShapeOk, Bool.and_eq_true] at hs₀
        have r₀ := ih₀ (collectNestedOuterRegions_nil_sum_left hc₀).1 hs₀.1
        have r₁ := ih₁ (collectNestedOuterRegions_nil_sum_left hc₀).2 hs₀.2
        exact ⟨by simp [noNestedAt, r₀.1, r₁.1], by simp [noNestBeforeDir, r₀.2, r₁.2]⟩
      | refMut ρ' τ_in ih =>
        intro hc₀ hs₀
        simp only [LLBCSharp.Ty.nestedMutShapeOk] at hs₀
        have hc_in : τ_in.collectNestedOuterRegions c = [] :=
          (collectNestedOuterRegions_nil_refMut hc₀).2
        have r_in := ih hc_in hs₀
        have hcond : (ρ' != c && τ_in.hasBorrows && τ_in.flatMut && τ_in.containsRegion c) = false := by
          by_cases hct : τ_in.containsRegion c = true
          · have h1 := (collectNestedOuterRegions_nil_refMut hc₀).1
            by_cases hne : ρ' = c
            · subst hne; simp
            · cases hb : τ_in.hasBorrows
              · simp
              · cases hf : τ_in.flatMut
                · simp
                · rw [h1 hne hb hf] at hct; cases hct
          · simp [Bool.eq_false_iff.mpr hct]
        exact ⟨by simp [noNestedAt, hcond, r_in.1], by simp [noNestBeforeDir, r_in.2]⟩
    have hsh_c : (substGTySym θ τ).nestedMutShapeOk = true := by
      have _ := hreg_w
      clear hpi hnest hpipe hpn hn hbn
      have : ∀ (τ₀ : GTy), τ₀.nestedMutShapeOkGen tps = true → (substGTySym θ τ₀).nestedMutShapeOk = true := by
        intro τ₀
        induction τ₀ with
        | bool | int | unit | rawPtr _ => intro _; rfl
        | pair a b iha ihb =>
          intro h0; simp only [GTy.nestedMutShapeOkGen, Bool.and_eq_true] at h0
          simp [substGTySym_pair, LLBCSharp.Ty.nestedMutShapeOk, iha h0.1, ihb h0.2]
        | sum a b iha ihb =>
          intro h0; simp only [GTy.nestedMutShapeOkGen, Bool.and_eq_true] at h0
          simp [substGTySym_sum, LLBCSharp.Ty.nestedMutShapeOk, iha h0.1, ihb h0.2]
        | ref ρ a =>
          intro h0; simp only [GTy.nestedMutShapeOkGen] at h0
          simp [substGTySym_ref, LLBCSharp.Ty.nestedMutShapeOk, substGTySym_flatMut_of_flatMutGen hval h0]
        | refMut ρ a iha =>
          intro h0; simp only [GTy.nestedMutShapeOkGen] at h0
          simp [substGTySym_refMut, LLBCSharp.Ty.nestedMutShapeOk, iha h0]
        | unsafeCell a =>
          intro h0; simp only [GTy.nestedMutShapeOkGen, Bool.not_eq_true'] at h0
          simp [substGTySym_unsafeCell, LLBCSharp.Ty.nestedMutShapeOk,
            substGTySym_hasBorrows_false_of_hasBorrowsOf_false hval h0]
        | adt s =>
          intro h0; simp only [GTy.nestedMutShapeOkGen, Bool.not_eq_true'] at h0
          have hnb_l := substGTyList_hasBorrows_false_of_hasBorrowsOf_false hval s.typeArgs h0
          have hta : (substGAdtSpec θ s).typeArgs = substGTyList θ s.typeArgs := by cases s; rfl
          dsimp only [substGTySym, substGTy, LLBCSharp.toSymbolicTy, LLBCSharp.Ty.nestedMutShapeOk]
          rw [LLBC.AdtSpec.flatMut_eq, hta]; simp [hnb_l]
        | tvar α =>
          intro h0; simp only [GTy.nestedMutShapeOkGen, Option.isSome_iff_exists] at h0
          rcases h0 with ⟨tp, hfind⟩
          have htp := List.mem_of_find?_eq_some hfind
          have heq : tp.id = α := beq_iff_eq.mp (List.find?_some (p := fun tp : TyParamDecl => tp.id == α) hfind)
          subst heq
          exact LLBCSharp.Ty.flatMut_imp_nestedMutShapeOk (hval tp htp).2.1
      exact this τ hsh
    exact (ha (substGTySym θ τ) (hcnil c hc_reg) hsh_c).2
  have hdv := hbn hnb
  rw [hnest, List.append_nil] at hdv
  rw [hdv] at hpi
  exact ⟨hpi, hpipe⟩

theorem projInputsGen_subst {tps : List TyParamDecl} {fnRegs : List LLBC.RegionVar}
    {θ : TySubst} (hval : ValidTySubst tps fnRegs θ)
    (himp : ∀ tp ∈ tps, tp.noBorrows = false → ∃ r_tp, tp.implicitRegion = some r_tp)
    (himp_none : ∀ tp ∈ tps, tp.noBorrows = true → tp.implicitRegion = none)
    (himp_uniq : ∀ tp ∈ tps, ∀ tp' ∈ tps, tp'.id ≠ tp.id →
      tp.implicitRegion.isSome → tp'.implicitRegion ≠ tp.implicitRegion)
    (htp_uniq : ∀ tp₁ ∈ tps, ∀ tp₂ ∈ tps, tp₁.id = tp₂.id → tp₁.implicitRegion = tp₂.implicitRegion)
    (hflat_tvar : ∀ tp ∈ tps, SubstInstSig.flatTvarShapeOk false (LLBCSharp.toSymbolicTy (θ tp.id)) = true)
    (hnoImpStatic : tps.all (fun tp => tp.implicitRegion != some LLBCSharp.staticRegion) = true)
    {sigRegs : List LLBC.RegionVar} (hreg_disj : ∀ r ∈ sigRegs, ExplicitRegScoped tps θ r)
    {Ω : GState} (her : ErasedAbsEmptyVals tps θ Ω) {regions : List LLBC.RegionVar}
    (hreg_w : ∀ ρ ∈ regions, ExplicitRegScoped tps θ ρ ∨ ∃ tp ∈ tps, tp.noBorrows = false ∧ tp.implicitRegion = some ρ)
    {r c : LLBC.RegionVar} (hr : r ∈ sigRegs ++ implicitRegsGen tps) (hc : c ∈ mapRegion tps θ r)
    (hc_reg : c ∈ regions.flatMap (mapRegion tps θ)) :
    ∀ {vs : List GVal} {τs : List GTy} {vs_out : List GVal} {ms ps : List GAbsProj},
      ProjInputsGen tps r vs τs vs_out ms ps →
      WellTypedArgsGen tps Ω regions vs τs →
      (∀ v ∈ vs, v.noRawPtrRegionsOf tps = true) →
      (∀ τ ∈ τs, τ.noRawPtrRegionsOf tps = true) →
      (∀ τ ∈ τs, τ.nestedMutShapeOkGen tps = true) →
      (∀ τ ∈ τs, τ.staticShapeOkOf tps = true) →
      (∀ τ ∈ τs, ∀ ρ ∈ τ.allExplicitRegions, ExplicitRegScoped tps θ ρ) →
      (∀ τ ∈ τs, ∀ r', τ.containsRegion tps r' = true → r' = LLBCSharp.staticRegion ∨ r' ∈ regions) →
      (∀ τ ∈ τs, ∀ c' ∈ regions.flatMap (mapRegion tps θ), (substGTySym θ τ).collectNestedOuterRegions c' = []) →
      LLBCSharp.ProjInputs (substGState tps θ Ω) c (vs.map (substGVal θ)) (τs.map (substGTySym θ))
        (vs_out.map (substGVal θ)) (ms.filterMap (substGAbsProj? tps θ)) ∧
      ps.filterMap (substGAbsProj? tps θ) = []
  | [], [], _, _, _, .nil, .nil, _, _, _, _, _, _, _ => ⟨.nil, rfl⟩
  | v :: vs, τ :: τs, _, _, _, .cons hh ht, .cons wh wt, hnv, hnt, hsh, hst, hexp, hregs, hcnil => by
    have rh := projInputGen_subst hval himp himp_none himp_uniq htp_uniq hflat_tvar hnoImpStatic hreg_disj her hreg_w hr hc hc_reg hh wh
      (hnv v List.mem_cons_self) (hnt τ List.mem_cons_self) (hsh τ List.mem_cons_self)
      (hst τ List.mem_cons_self) (hexp τ List.mem_cons_self) (hregs τ List.mem_cons_self) (hcnil τ List.mem_cons_self)
    have rt := projInputsGen_subst hval himp himp_none himp_uniq htp_uniq hflat_tvar hnoImpStatic hreg_disj her hreg_w hr hc hc_reg ht wt
      (fun x hx => hnv x (List.mem_cons_of_mem _ hx))
      (fun x hx => hnt x (List.mem_cons_of_mem _ hx))
      (fun x hx => hsh x (List.mem_cons_of_mem _ hx))
      (fun x hx => hst x (List.mem_cons_of_mem _ hx))
      (fun x hx => hexp x (List.mem_cons_of_mem _ hx))
      (fun x hx => hregs x (List.mem_cons_of_mem _ hx))
      (fun x hx => hcnil x (List.mem_cons_of_mem _ hx))
    refine ⟨?_, ?_⟩
    · simp only [List.map_cons, List.map_append, List.filterMap_append]
      exact .cons rh.1 rt.1
    · simp [List.filterMap_append, rh.2, rt.2]

namespace SubstInstSig

theorem llbcHasBorrows_false_imp_flat_noRef_noTop :
    ∀ {τ : LLBCSharp.Ty}, τ.hasBorrows = false →
      τ.flatMut = true ∧ τ.noRefInRef = true ∧ τ.hasTopRef = false
  | .bool, _ | .int, _ | .unit, _ | .rawPtr _, _ => ⟨rfl, rfl, rfl⟩
  | .pair τ₀ τ₁, h | .sum τ₀ τ₁, h => by
    simp only [LLBCSharp.Ty.hasBorrows, Bool.or_eq_false_iff] at h
    have r₀ := llbcHasBorrows_false_imp_flat_noRef_noTop h.1
    have r₁ := llbcHasBorrows_false_imp_flat_noRef_noTop h.2
    exact ⟨by simp [LLBCSharp.Ty.flatMut, r₀.1, r₁.1],
           by simp [LLBCSharp.Ty.noRefInRef, r₀.2.1, r₁.2.1],
           by simp [LLBCSharp.Ty.hasTopRef, r₀.2.2, r₁.2.2]⟩
  | .ref _ _, h | .refMut _ _, h => by simp [LLBCSharp.Ty.hasBorrows] at h
  | .unsafeCell τ₀, h => by
    simp only [LLBCSharp.Ty.hasBorrows] at h
    have r₀ := llbcHasBorrows_false_imp_flat_noRef_noTop h
    exact ⟨by simp [LLBCSharp.Ty.flatMut, h],
           by simp [LLBCSharp.Ty.noRefInRef, r₀.2.1],
           rfl⟩
  | .adt s, h => by
    simp only [LLBCSharp.Ty.hasBorrows, LLBC.AdtSpec.hasBorrows_eq, Bool.or_eq_false_iff] at h
    exact ⟨by simp [LLBCSharp.Ty.flatMut, LLBC.AdtSpec.flatMut_eq, h.2], rfl, rfl⟩

theorem substGTySym_def (θ : TySubst) (τ : GTy) :
    LLBCSharp.toSymbolicTy (substGTy θ τ) = substGTySym θ τ := rfl

theorem disjProjOutputGen_subst {tps : List TyParamDecl} {θ : TySubst}
    {v₀ v₁ : GVal} {A₀ A₁ : LLBC.RegionVar → List GVal × List GAbsProj}
    {P₀ P₁ M₀ M₁ : LLBC.RegionVar → List GAbsProj}
    (hdisj : DisjProjOutputGen v₀ A₀ P₀ M₀ v₁ A₁ P₁ M₁)
    {A₀c A₁c : LLBC.RegionVar → List LLBCSharp.Val × List LLBCSharp.AbsProj}
    {P₀c P₁c : LLBC.RegionVar → List LLBCSharp.AbsProj}
    (hA₀ : ∀ c, (∀ ℓ, (A₀c c).1.any (LLBCSharp.Val.containsLoan ℓ) = true → ∃ r, (A₀ r).1.any (GVal.containsLoan ℓ) = true) ∧
      (∀ ℓ, (A₀c c).2.any (LLBCSharp.AbsProj.containsLoan ℓ) = true → ∃ r, (A₀ r).2.any (GAbsProj.containsLoan ℓ) = true ∨ (M₀ r).any (GAbsProj.containsLoan ℓ) = true) ∧
      (∀ σ, (A₀c c).1.any (LLBCSharp.Val.containsSym σ) = true → ∃ r, (A₀ r).1.any (GVal.containsSym σ) = true) ∧
      (∀ σ, (A₀c c).2.any (LLBCSharp.AbsProj.containsSym σ) = true → ∃ r, (A₀ r).2.any (GAbsProj.containsSym σ) = true ∨ (M₀ r).any (GAbsProj.containsSym σ) = true))
    (hP₀ : ∀ c, (∀ ℓ, (P₀c c).any (LLBCSharp.AbsProj.containsLoan ℓ) = true → ∃ r, (P₀ r).any (GAbsProj.containsLoan ℓ) = true) ∧
      (∀ σ, (P₀c c).any (LLBCSharp.AbsProj.containsSym σ) = true → ∃ r, (P₀ r).any (GAbsProj.containsSym σ) = true))
    (hA₁ : ∀ c, (∀ ℓ, (A₁c c).1.any (LLBCSharp.Val.containsLoan ℓ) = true → ∃ r, (A₁ r).1.any (GVal.containsLoan ℓ) = true) ∧
      (∀ ℓ, (A₁c c).2.any (LLBCSharp.AbsProj.containsLoan ℓ) = true → ∃ r, (A₁ r).2.any (GAbsProj.containsLoan ℓ) = true ∨ (M₁ r).any (GAbsProj.containsLoan ℓ) = true) ∧
      (∀ σ, (A₁c c).1.any (LLBCSharp.Val.containsSym σ) = true → ∃ r, (A₁ r).1.any (GVal.containsSym σ) = true) ∧
      (∀ σ, (A₁c c).2.any (LLBCSharp.AbsProj.containsSym σ) = true → ∃ r, (A₁ r).2.any (GAbsProj.containsSym σ) = true ∨ (M₁ r).any (GAbsProj.containsSym σ) = true))
    (hP₁ : ∀ c, (∀ ℓ, (P₁c c).any (LLBCSharp.AbsProj.containsLoan ℓ) = true → ∃ r, (P₁ r).any (GAbsProj.containsLoan ℓ) = true) ∧
      (∀ σ, (P₁c c).any (LLBCSharp.AbsProj.containsSym σ) = true → ∃ r, (P₁ r).any (GAbsProj.containsSym σ) = true)) :
    LLBCSharp.DisjProjOutputNested (substGVal θ v₀) A₀c P₀c (substGVal θ v₁) A₁c P₁c := by
  have _ := tps
  constructor
  · intro σ hs
    have hs_g : v₀.containsSym σ = true ∨ GAbsMap.containsSym A₀ P₀ M₀ σ := by
      rcases hs with hv | ⟨c, hc | hc⟩ | ⟨c, hc⟩
      · left; rwa [← substGVal_containsSym_eq θ σ v₀]
      · right; obtain ⟨r, hr⟩ := (hA₀ c).2.2.1 σ (List.any_eq_true.mpr hc); exact ⟨r, Or.inl hr⟩
      · right; obtain ⟨r, hr | hr⟩ := (hA₀ c).2.2.2 σ (List.any_eq_true.mpr hc)
        exact ⟨r, Or.inr (Or.inl hr)⟩; exact ⟨r, Or.inr (Or.inr (Or.inr hr))⟩
      · right; obtain ⟨r, hr⟩ := (hP₀ c).2 σ (List.any_eq_true.mpr hc)
        exact ⟨r, Or.inr (Or.inr (Or.inl hr))⟩
    have hnd := hdisj.2 σ hs_g
    refine ⟨(substGVal_containsSym_eq θ σ v₁).symm ▸ hnd.1, ?_, ?_⟩
    · intro ⟨c, hcs⟩
      apply hnd.2
      rcases hcs with hc | hc
      · obtain ⟨r, hr⟩ := (hA₁ c).2.2.1 σ (List.any_eq_true.mpr hc); exact ⟨r, Or.inl hr⟩
      · obtain ⟨r, hr | hr⟩ := (hA₁ c).2.2.2 σ (List.any_eq_true.mpr hc)
        exact ⟨r, Or.inr (Or.inl hr)⟩; exact ⟨r, Or.inr (Or.inr (Or.inr hr))⟩
    · intro ⟨c, hcs⟩
      apply hnd.2
      obtain ⟨r, hr⟩ := (hP₁ c).2 σ (List.any_eq_true.mpr hcs); exact ⟨r, Or.inr (Or.inr (Or.inl hr))⟩
  · intro ℓ hl
    have hl_g : v₀.containsLoan ℓ = true ∨ GAbsMap.containsLoan A₀ P₀ M₀ ℓ := by
      rcases hl with hv | ⟨c, hc | hc⟩ | ⟨c, hc⟩
      · left; rwa [← substGVal_containsLoan_eq θ ℓ v₀]
      · right; obtain ⟨r, hr⟩ := (hA₀ c).1 ℓ (List.any_eq_true.mpr hc); exact ⟨r, Or.inl hr⟩
      · right; obtain ⟨r, hr | hr⟩ := (hA₀ c).2.1 ℓ (List.any_eq_true.mpr hc)
        exact ⟨r, Or.inr (Or.inl hr)⟩; exact ⟨r, Or.inr (Or.inr (Or.inr hr))⟩
      · right; obtain ⟨r, hr⟩ := (hP₀ c).1 ℓ (List.any_eq_true.mpr hc)
        exact ⟨r, Or.inr (Or.inr (Or.inl hr))⟩
    have hnd := hdisj.1 ℓ hl_g
    refine ⟨(substGVal_containsLoan_eq θ ℓ v₁).symm ▸ hnd.1, ?_, ?_⟩
    · intro ⟨c, hcl⟩
      apply hnd.2
      rcases hcl with hc | hc
      · obtain ⟨r, hr⟩ := (hA₁ c).1 ℓ (List.any_eq_true.mpr hc); exact ⟨r, Or.inl hr⟩
      · obtain ⟨r, hr | hr⟩ := (hA₁ c).2.1 ℓ (List.any_eq_true.mpr hc)
        exact ⟨r, Or.inr (Or.inl hr)⟩; exact ⟨r, Or.inr (Or.inr (Or.inr hr))⟩
    · intro ⟨c, hcl⟩
      apply hnd.2
      obtain ⟨r, hr⟩ := (hP₁ c).1 ℓ (List.any_eq_true.mpr hcl); exact ⟨r, Or.inr (Or.inr (Or.inl hr))⟩

theorem substGAdtSpec_fields (θ : TySubst) (s : GAdtSpec) :
    (substGAdtSpec θ s).regionArgs = s.regionArgs ∧
    (substGAdtSpec θ s).typeArgs = substGTyList θ s.typeArgs := by
  cases s; exact ⟨rfl, rfl⟩

theorem mem_allExplicitRegions_adt_of_mem_regionArgs {s : GAdtSpec} {r : LLBC.RegionVar}
    (h : r ∈ s.regionArgs) : r ∈ s.allExplicitRegions := by
  cases s; exact List.mem_append.mpr (Or.inl h)

theorem projOutputGen_A2_mem_explicit {tps : List TyParamDecl} {Ω : GState} :
    ∀ {τ : GTy} {v : GVal} {A : LLBC.RegionVar → List GVal × List GAbsProj}
      {P M : LLBC.RegionVar → List GAbsProj} {r : LLBC.RegionVar},
      ProjOutputGen tps Ω τ v A P M → (A r).2 ≠ [] → r ∈ τ.allExplicitRegions
  | _, _, _, _, _, _, .symbolic _ _, h => absurd rfl h
  | _, _, _, _, _, _, .pair h₀ h₁ _, h => by
    simp only [GTy.allExplicitRegions, List.mem_append]
    obtain ⟨x, hx⟩ := List.exists_mem_of_ne_nil _ h
    rw [List.mem_append] at hx
    rcases hx with hx | hx
    · exact Or.inl (projOutputGen_A2_mem_explicit h₀ (List.ne_nil_of_mem hx))
    · exact Or.inr (projOutputGen_A2_mem_explicit h₁ (List.ne_nil_of_mem hx))
  | _, _, _, _, _, r, .shared _ _ _, h => by simp at h
  | _, _, _, _, _, r, .mutPlain _ _ _, h => by simp at h
  | _, _, _, _, _, r, .mutNestedTvar _ _ _ _ _ _, h => by simp at h
  | _, _, _, _, _, r, .symProjTvar _ _ _ _, h => by simp at h
  | _, _, _, _, _, r, .symProjAdt (s := s) _ _ _, h => by
    simp at h; exact mem_allExplicitRegions_adt_of_mem_regionArgs h

theorem projOutputGen_M_mem_implicit {tps : List TyParamDecl} {Ω : GState} :
    ∀ {τ : GTy} {v : GVal} {A : LLBC.RegionVar → List GVal × List GAbsProj}
      {P M : LLBC.RegionVar → List GAbsProj} {r : LLBC.RegionVar},
      ProjOutputGen tps Ω τ v A P M → M r ≠ [] → ∃ tp ∈ tps, tp.noBorrows = false ∧ tp.implicitRegion = some r
  | _, _, _, _, _, _, .symbolic _ _, h => absurd rfl h
  | _, _, _, _, _, _, .pair h₀ h₁ _, h => by
    obtain ⟨x, hx⟩ := List.exists_mem_of_ne_nil _ h
    rw [List.mem_append] at hx
    rcases hx with hx | hx
    · exact projOutputGen_M_mem_implicit h₀ (List.ne_nil_of_mem hx)
    · exact projOutputGen_M_mem_implicit h₁ (List.ne_nil_of_mem hx)
  | _, _, _, _, _, _, .shared _ _ _, h | _, _, _, _, _, _, .mutPlain _ _ _, h
  | _, _, _, _, _, _, .symProjAdt _ _ _, h => absurd rfl h
  | _, _, _, _, _, r, .mutNestedTvar (tp := tp) (r_tp := r_tp) htp hnb himp_r _ _ _, h => by
    by_cases hr : r = r_tp
    · subst hr; exact ⟨tp, htp, hnb, himp_r⟩
    · simp [beq_false_of_ne hr] at h
  | _, _, _, _, _, r, .symProjTvar (tp := tp) (r_tp := r_tp) htp hnb himp_r _, h => by
    by_cases hr : r = r_tp
    · subst hr; exact ⟨tp, htp, hnb, himp_r⟩
    · simp [beq_false_of_ne hr] at h

end SubstInstSig
open SubstInstSig

theorem projOutputGen_substNested {tps : List TyParamDecl} {fnRegs : List LLBC.RegionVar}
    {θ : TySubst} (hval : ValidTySubst tps fnRegs θ)
    (himp : ∀ tp ∈ tps, tp.noBorrows = false → ∃ r_tp, tp.implicitRegion = some r_tp)
    (himp_none : ∀ tp ∈ tps, tp.noBorrows = true → tp.implicitRegion = none)
    (himp_uniq : ∀ tp ∈ tps, ∀ tp' ∈ tps, tp'.id ≠ tp.id →
      tp.implicitRegion.isSome → tp'.implicitRegion ≠ tp.implicitRegion)
    (htp_uniq : ∀ tp₁ ∈ tps, ∀ tp₂ ∈ tps, tp₁.id = tp₂.id → tp₁.implicitRegion = tp₂.implicitRegion)
    (hflat_tvar : ∀ tp ∈ tps, SubstInstSig.flatTvarShapeOk false (LLBCSharp.toSymbolicTy (θ tp.id)) = true)
    {sigRegs : List LLBC.RegionVar} (hreg_disj : ∀ r ∈ sigRegs, ExplicitRegScoped tps θ r)
    {Ω : GState} :
    ∀ {τ : GTy} {v : GVal}
      {A : LLBC.RegionVar → List GVal × List GAbsProj}
      {P M : LLBC.RegionVar → List GAbsProj},
      ProjOutputGen tps Ω τ v A P M →
      τ.nestedMutShapeOkGen tps = true →
      (∀ ρ ∈ τ.allExplicitRegions, ExplicitRegScoped tps θ ρ) →
      (∀ r', τ.containsRegion tps r' = true → r' ∈ sigRegs ++ implicitRegsGen tps) →
      ∃ (Ac : LLBC.RegionVar → List LLBCSharp.Val × List LLBCSharp.AbsProj)
        (Pc : LLBC.RegionVar → List LLBCSharp.AbsProj),
        LLBCSharp.ProjOutputNested (substGState tps θ Ω) (substGTySym θ τ) (substGVal θ v) Ac Pc ∧
        (∀ r c, r ∈ sigRegs ++ implicitRegsGen tps → c ∈ mapRegion tps θ r →
          (Ac c).1 = (A r).1.map (substGVal θ) ∧
          (Ac c).2 = (A r).2.filterMap (substGAbsProj? tps θ) ++ (M r).filterMap (substGAbsProj? tps θ) ∧
          Pc c = (P r).filterMap (substGAbsProj? tps θ)) ∧
        (∀ r, mapRegion tps θ r = [] →
          (A r).1.map (substGVal θ) = [] ∧ (A r).2.filterMap (substGAbsProj? tps θ) = [] ∧
          (M r).filterMap (substGAbsProj? tps θ) = [] ∧ (P r).filterMap (substGAbsProj? tps θ) = []) ∧
        (∀ c ℓ, (Ac c).1.any (LLBCSharp.Val.containsLoan ℓ) = true → ∃ r, (A r).1.any (GVal.containsLoan ℓ) = true) ∧
        (∀ c ℓ, (Ac c).2.any (LLBCSharp.AbsProj.containsLoan ℓ) = true →
          ∃ r, (A r).2.any (GAbsProj.containsLoan ℓ) = true ∨ (M r).any (GAbsProj.containsLoan ℓ) = true) ∧
        (∀ c σ, (Ac c).1.any (LLBCSharp.Val.containsSym σ) = true → ∃ r, (A r).1.any (GVal.containsSym σ) = true) ∧
        (∀ c σ, (Ac c).2.any (LLBCSharp.AbsProj.containsSym σ) = true →
          ∃ r, (A r).2.any (GAbsProj.containsSym σ) = true ∨ (M r).any (GAbsProj.containsSym σ) = true) ∧
        (∀ c ℓ, (Pc c).any (LLBCSharp.AbsProj.containsLoan ℓ) = true → ∃ r, (P r).any (GAbsProj.containsLoan ℓ) = true) ∧
        (∀ c σ, (Pc c).any (LLBCSharp.AbsProj.containsSym σ) = true → ∃ r, (P r).any (GAbsProj.containsSym σ) = true)
  | τ, _, _, _, _, .symbolic hnoBor hfs, _, _, _ => by
    refine ⟨_, _, .base (.symbolic (substGTySym_hasBorrows_false_of_hasBorrowsOf_false hval hnoBor)
      (substGStateWith_freshSym false (fun _ => 0) tps θ hfs)),
      (fun _ _ _ _ => ⟨rfl, rfl, rfl⟩), (fun _ _ => ⟨rfl, rfl, rfl, rfl⟩),
      (fun _ _ h => nomatch h), (fun _ _ h => nomatch h), (fun _ _ h => nomatch h),
      (fun _ _ h => nomatch h), (fun _ _ h => nomatch h), (fun _ _ h => nomatch h)⟩
  | _, _, _, _, _, .pair (A₁ := A₁) (M₀ := M₀) h₀ h₁ hdisj, hsh, hexp, hregs => by
    simp only [GTy.nestedMutShapeOkGen, Bool.and_eq_true] at hsh
    simp only [GTy.allExplicitRegions, List.mem_append] at hexp
    obtain ⟨A₀c, P₀c, hp₀, hm₀, hn₀, hA₀1, hA₀2, hA₀3, hA₀4, hP₀1, hP₀2⟩ :=
      projOutputGen_substNested hval himp himp_none himp_uniq htp_uniq hflat_tvar hreg_disj h₀ hsh.1
        (fun ρ hρ => hexp ρ (Or.inl hρ)) (fun r' hr' => hregs r' (by simp [GTy.containsRegion, hr']))
    obtain ⟨A₁c, P₁c, hp₁, hm₁, hn₁, hA₁1, hA₁2, hA₁3, hA₁4, hP₁1, hP₁2⟩ :=
      projOutputGen_substNested hval himp himp_none himp_uniq htp_uniq hflat_tvar hreg_disj h₁ hsh.2
        (fun ρ hρ => hexp ρ (Or.inr hρ)) (fun r' hr' => hregs r' (by simp [GTy.containsRegion, hr']))
    have hdisj_c := disjProjOutputGen_subst (tps := tps) (θ := θ) hdisj
      (fun c => ⟨hA₀1 c, hA₀2 c, hA₀3 c, hA₀4 c⟩) (fun c => ⟨hP₀1 c, hP₀2 c⟩)
      (fun c => ⟨hA₁1 c, hA₁2 c, hA₁3 c, hA₁4 c⟩) (fun c => ⟨hP₁1 c, hP₁2 c⟩)
    refine ⟨_, _, .pair hp₀ hp₁ hdisj_c, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro r c hr hc
      have e₀ := hm₀ r c hr hc; have e₁ := hm₁ r c hr hc
      refine ⟨by simp [List.map_append, e₀.1, e₁.1], ?_, by simp [List.filterMap_append, e₀.2.2, e₁.2.2]⟩
      simp only [List.filterMap_append, e₀.2.1, e₁.2.1]
      by_cases hM₀ : (M₀ r).isEmpty
      · have hMnil : M₀ r = [] := List.isEmpty_iff.mp hM₀
        simp [hMnil, List.append_assoc]
      · have hA₁nil : (A₁ r).2 = [] := by
          by_cases hne : (A₁ r).2 = []
          · exact hne
          · exfalso
            have hex := hexp r (Or.inr (projOutputGen_A2_mem_explicit h₁ hne))
            obtain ⟨tp, htp, _, himp_r⟩ := projOutputGen_M_mem_implicit (r := r) h₀ (fun h' => hM₀ (by simp [h']))
            exact hex.1 tp htp himp_r
        simp [hA₁nil, List.append_assoc]
    · intro r hr; have e₀ := hn₀ r hr; have e₁ := hn₁ r hr
      simp [List.map_append, List.filterMap_append, e₀.1, e₀.2.1, e₀.2.2.1, e₀.2.2.2, e₁.1, e₁.2.1, e₁.2.2.1, e₁.2.2.2]
    · intro c ℓ h; simp only [List.any_append, Bool.or_eq_true] at h
      rcases h with h | h
      · obtain ⟨r, hr⟩ := hA₀1 c ℓ h; exact ⟨r, by simp [hr]⟩
      · obtain ⟨r, hr⟩ := hA₁1 c ℓ h; exact ⟨r, by simp [hr]⟩
    · intro c ℓ h; simp only [List.any_append, Bool.or_eq_true] at h
      rcases h with h | h
      · obtain ⟨r, hr | hr⟩ := hA₀2 c ℓ h; exact ⟨r, Or.inl (by simp [hr])⟩; exact ⟨r, Or.inr (by simp [hr])⟩
      · obtain ⟨r, hr | hr⟩ := hA₁2 c ℓ h; exact ⟨r, Or.inl (by simp [hr])⟩; exact ⟨r, Or.inr (by simp [hr])⟩
    · intro c σ h; simp only [List.any_append, Bool.or_eq_true] at h
      rcases h with h | h
      · obtain ⟨r, hr⟩ := hA₀3 c σ h; exact ⟨r, by simp [hr]⟩
      · obtain ⟨r, hr⟩ := hA₁3 c σ h; exact ⟨r, by simp [hr]⟩
    · intro c σ h; simp only [List.any_append, Bool.or_eq_true] at h
      rcases h with h | h
      · obtain ⟨r, hr | hr⟩ := hA₀4 c σ h; exact ⟨r, Or.inl (by simp [hr])⟩; exact ⟨r, Or.inr (by simp [hr])⟩
      · obtain ⟨r, hr | hr⟩ := hA₁4 c σ h; exact ⟨r, Or.inl (by simp [hr])⟩; exact ⟨r, Or.inr (by simp [hr])⟩
    · intro c ℓ h; simp only [List.any_append, Bool.or_eq_true] at h
      rcases h with h | h
      · obtain ⟨r, hr⟩ := hP₀1 c ℓ h; exact ⟨r, by simp [hr]⟩
      · obtain ⟨r, hr⟩ := hP₁1 c ℓ h; exact ⟨r, by simp [hr]⟩
    · intro c σ h; simp only [List.any_append, Bool.or_eq_true] at h
      rcases h with h | h
      · obtain ⟨r, hr⟩ := hP₀2 c σ h; exact ⟨r, by simp [hr]⟩
      · obtain ⟨r, hr⟩ := hP₁2 c σ h; exact ⟨r, by simp [hr]⟩
  | .ref ρ τ₀, _, _, _, _, .shared (σ := σ) (ℓ := ℓ) hnoBor hfs hfl, _, hexp, _ => by
    have hnb' := substGTySym_hasBorrows_false_of_hasBorrowsOf_false hval hnoBor
    have hfnt := llbcHasBorrows_false_imp_flat_noRef_noTop hnb'
    have hfs' := substGStateWith_freshSym false (fun _ => 0) tps θ hfs
    have hfl' := substGState_freshLoan tps θ hfl
    have hρ := hexp ρ (List.mem_cons_self)
    refine ⟨_, _, .base (.shared hfnt.1 hfs' hfl' hfnt.2.1 hfnt.2.2), ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro r c hr hc
      have hiff : c = ρ ↔ r = ρ :=
        ⟨fun h' => mapRegion_explicit_eq_of_mem himp_uniq hreg_disj hρ hr (h' ▸ hc),
         fun h' => by rw [h', hρ.mapRegion_eq, List.mem_singleton] at hc; exact hc⟩
      refine ⟨?_, by simp, by simp⟩
      by_cases hcr : c = ρ
      · have hrr := hiff.mp hcr
        simp [hcr, hrr, LLBCSharp.Val.mkSym, substGTySym_def, hnb', substGVal, substGValWith]
      · have hrr : r ≠ ρ := fun h' => hcr (hiff.mpr h')
        simp [hcr, hrr]
    · intro r hr
      have hne : r ≠ ρ := fun h' => by rw [h', hρ.mapRegion_eq] at hr; cases hr
      simp [hne]
    · intro c ℓ₀ h
      by_cases hcr : c = ρ
      · subst hcr
        simp [substGTySym_def, hnb', LLBCSharp.Val.mkSym, LLBCSharp.Val.containsLoan] at h
        exact ⟨c, by simp [GVal.containsLoan, h]⟩
      · simp [hcr] at h
    · intro c ℓ₀ h; cases h
    · intro c σ₀ h
      by_cases hcr : c = ρ
      · subst hcr
        simp [substGTySym_def, hnb', LLBCSharp.Val.mkSym, LLBCSharp.Val.containsSym] at h
        exact ⟨c, by simp [GVal.containsSym, h]⟩
      · simp [hcr] at h
    · intro c σ₀ h; cases h
    · intro c ℓ₀ h; cases h
    · intro c σ₀ h; cases h
  | .refMut ρ τ₀, _, _, _, _, .mutPlain (σ := σ) (ℓ := ℓ) hnoBor hfs hfl, _, hexp, _ => by
    have hnb' := substGTySym_hasBorrows_false_of_hasBorrowsOf_false hval hnoBor
    have hfs' := substGStateWith_freshSym false (fun _ => 0) tps θ hfs
    have hfl' := substGState_freshLoan tps θ hfl
    have hρ := hexp ρ (List.mem_cons_self)
    refine ⟨_, _, .base (.mut hnb' hfs' hfl'), ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro r c hr hc
      have hiff : c = ρ ↔ r = ρ :=
        ⟨fun h' => mapRegion_explicit_eq_of_mem himp_uniq hreg_disj hρ hr (h' ▸ hc),
         fun h' => by rw [h', hρ.mapRegion_eq, List.mem_singleton] at hc; exact hc⟩
      refine ⟨?_, by simp, by simp⟩
      by_cases hcr : c = ρ
      · have hrr := hiff.mp hcr
        simp [hcr, hrr, substGVal, substGValWith, substGTySym_def]
      · have hrr : r ≠ ρ := fun h' => hcr (hiff.mpr h')
        simp [hcr, hrr]
    · intro r hr
      have hne : r ≠ ρ := fun h' => by rw [h', hρ.mapRegion_eq] at hr; cases hr
      simp [hne]
    · intro c ℓ₀ h
      by_cases hcr : c = ρ
      · subst hcr; simp [LLBCSharp.Val.containsLoan] at h
        exact ⟨c, by simp [GVal.containsLoan, h]⟩
      · simp [hcr] at h
    · intro c ℓ₀ h; cases h
    · intro c σ₀ h
      by_cases hcr : c = ρ
      · subst hcr; simp [LLBCSharp.Val.containsSym] at h
      · simp [hcr] at h
    · intro c σ₀ h; cases h
    · intro c ℓ₀ h; cases h
    · intro c σ₀ h; cases h
  | .refMut ρ _, _, _, _, _, .mutNestedTvar (tp := tp) (r_tp := r_tp) (ℓ := ℓ) (σ := σ) htp hnb himp_r hnoSelf hfs hfl,
      _, hexp, _ => by
    have hfs' := substGStateWith_freshSym false (fun _ => 0) tps θ hfs
    have hfl' := substGState_freshLoan tps θ hfl
    have hρ := hexp ρ (List.mem_cons_self)
    have hflat' := (hval tp htp).2.1
    have hnoRef' := (hval tp htp).1
    have hnoSelf' : (substGTySym θ (.tvar tp.id)).containsRegion ρ = false := by
      by_cases hcr : (substGTySym θ (.tvar tp.id)).containsRegion ρ = true
      · rw [containsRegion_llbc_iff_mem_allRegions] at hcr
        exact absurd (by simpa [substGTySym, substGTy, toSymbolicTy_allRegions_eq_llbc] using hcr) (hρ.2 tp htp)
      · exact Bool.eq_false_iff.mpr hcr
    have hr_tp_mem : r_tp ∈ sigRegs ++ implicitRegsGen tps :=
      List.mem_append.mpr (Or.inr (mem_implicitRegsGen_iff.mpr ⟨tp, htp, hnb, himp_r⟩))
    cases hb : (substGTySym θ (.tvar tp.id)).hasBorrows with
    | false =>
      dsimp only [substGVal, substGValWith]; rw [hb]
      refine ⟨_, _, .base (.mut hb hfs' hfl'), ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · intro r c hr hc
        have hiff : c = ρ ↔ r = ρ :=
          ⟨fun h' => mapRegion_explicit_eq_of_mem himp_uniq hreg_disj hρ hr (h' ▸ hc),
           fun h' => by rw [h', hρ.mapRegion_eq, List.mem_singleton] at hc; exact hc⟩
        have hnr_tp : r ≠ r_tp := by
          intro heq; subst heq
          rw [mapRegion_of_tvar himp_uniq htp himp_r] at hc
          have hnil : (substGTySym θ (.tvar tp.id)).allRegions = [] :=
            symTy_allRegions_eq_nil_of_hasBorrows_false _ hb
          have hc' : c ∈ (substGTySym θ (.tvar tp.id)).allRegions := by
            simpa [substGTySym, substGTy, toSymbolicTy_allRegions_eq_llbc] using hc
          rw [hnil] at hc'; cases hc'
        refine ⟨?_, ?_, ?_⟩
        · by_cases hcr : c = ρ
          · simp [hcr, hiff.mp hcr, substGValWith, substGTySym_def]
          · simp [hcr, beq_false_of_ne (fun h' => hcr (hiff.mpr h'))]
        · simp [hnr_tp]
        · simp [hnr_tp]
      · intro r hr
        have hne_ρ : r ≠ ρ := fun h' => by rw [h', hρ.mapRegion_eq] at hr; cases hr
        by_cases hrt : r = r_tp
        · subst hrt; refine ⟨by simp [hne_ρ], by simp, ?_, ?_⟩ <;>
            · have hnil : (substGTySym θ (.tvar tp.id)).allRegions = [] :=
                symTy_allRegions_eq_nil_of_hasBorrows_false _ hb
              simp [substGAbsProj?, mapRegion_of_tvar himp_uniq htp himp_r, hnil]
        · simp [hne_ρ, hrt]
      · intro c ℓ₀ h
        by_cases hcr : c = ρ
        · subst hcr; simp [LLBCSharp.Val.containsLoan] at h
          exact ⟨c, by simp [GVal.containsLoan, h]⟩
        · simp [hcr] at h
      · intro c ℓ₀ h; cases h
      · intro c σ₀ h
        by_cases hcr : c = ρ
        · subst hcr; simp [LLBCSharp.Val.containsSym] at h
        · simp [hcr] at h
      · intro c σ₀ h; cases h
      · intro c ℓ₀ h; cases h
      · intro c σ₀ h; cases h
    | true =>
      dsimp only [substGVal, substGValWith]; rw [hb]
      have hne_nil := symTy_allRegions_ne_nil_of_hasBorrows_true _ hb
      have hlen_le := (hval tp htp).2.2.2.2.1
      obtain ⟨c_tp, hc_tp_eq⟩ : ∃ c_tp, mapRegion tps θ r_tp = [c_tp] := by
        rw [mapRegion_of_tvar himp_uniq htp himp_r]
        cases hregs_eq : (substGTySym θ (.tvar tp.id)).allRegions with
        | nil =>
          exfalso; apply hne_nil
          simpa [substGTySym, substGTy, toSymbolicTy_allRegions_eq_llbc] using hregs_eq
        | cons a l =>
          cases l with
          | nil => exact ⟨a, by simp⟩
          | cons b l =>
            have : (LLBCSharp.toSymbolicTy (θ tp.id)).allRegions.length ≥ 2 := by
              have hlen : (substGTySym θ (.tvar tp.id)).allRegions.length ≥ 2 := by rw [hregs_eq]; simp
              simpa [substGTySym, substGTy, toSymbolicTy_allRegions_eq_llbc] using hlen
            omega
      have hc_tp_mem : c_tp ∈ mapRegion tps θ r_tp := by rw [hc_tp_eq]; exact List.mem_singleton.mpr rfl
      have hcr_in_iff : ∀ c', (substGTySym θ (.tvar tp.id)).containsRegion c' = true ↔ c' = c_tp := by
        intro c'
        rw [containsRegion_llbc_iff_mem_allRegions]
        have heq_reg : (substGTySym θ (.tvar tp.id)).allRegions = [c_tp] := by
          rw [mapRegion_of_tvar himp_uniq htp himp_r] at hc_tp_eq
          simpa [substGTySym, substGTy, toSymbolicTy_allRegions_eq_llbc] using hc_tp_eq
        rw [heq_reg, List.mem_singleton]
      refine ⟨_, _, .refMutNested hb hflat' hnoSelf' hfl' hfs' hnoRef', ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · intro r c hr hc
        have hiff_ρ : c = ρ ↔ r = ρ :=
          ⟨fun h' => mapRegion_explicit_eq_of_mem himp_uniq hreg_disj hρ hr (h' ▸ hc),
           fun h' => by rw [h', hρ.mapRegion_eq, List.mem_singleton] at hc; exact hc⟩
        have hiff_tp : c = c_tp ↔ r = r_tp :=
          ⟨fun h' => mapRegion_inj_of_allRegs hval himp_uniq htp_uniq hreg_disj r hr r_tp hr_tp_mem c hc (h' ▸ hc_tp_mem),
           fun h' => by rw [h', hc_tp_eq, List.mem_singleton] at hc; exact hc⟩
        refine ⟨?_, ?_, ?_⟩
        · by_cases hcr : c = ρ
          · simp [hcr, hiff_ρ.mp hcr, substGValWith, substGTySym_def]
          · simp [hcr, beq_false_of_ne (fun h' => hcr (hiff_ρ.mpr h'))]
        · by_cases hct : c = c_tp
          · have hrr := hiff_tp.mp hct
            have hpmap := mapRegion_mem_allRegs hval hc
            rw [hrr] at hpmap
            have hc_in : (substGTySym θ (.tvar tp.id)).containsRegion c_tp = true := (hcr_in_iff c_tp).mpr rfl
            simp [hct, hrr, substGTySym_def, hc_in, hpmap, substGAbsProj?]
          · have hrr : r ≠ r_tp := fun h' => hct (hiff_tp.mpr h')
            have hc_in : (substGTySym θ (.tvar tp.id)).containsRegion c = false :=
              Bool.eq_false_iff.mpr fun h' => hct ((hcr_in_iff c).mp h')
            simp [substGTySym_def, hc_in, hrr]
        · by_cases hct : c = c_tp
          · have hrr := hiff_tp.mp hct
            have hpmap := mapRegion_mem_allRegs hval hc
            rw [hrr] at hpmap
            have hc_in : (substGTySym θ (.tvar tp.id)).containsRegion c = true := (hcr_in_iff c).mpr hct
            simp [hrr, substGTySym_def, hc_in, hpmap, substGAbsProj?]
          · have hrr : r ≠ r_tp := fun h' => hct (hiff_tp.mpr h')
            have hc_in : (substGTySym θ (.tvar tp.id)).containsRegion c = false :=
              Bool.eq_false_iff.mpr fun h' => hct ((hcr_in_iff c).mp h')
            simp [substGTySym_def, hc_in, hrr]
      · intro r hr
        have hne_ρ : r ≠ ρ := fun h' => by rw [h', hρ.mapRegion_eq] at hr; cases hr
        have hne_tp : r ≠ r_tp := fun h' => by rw [h', hc_tp_eq] at hr; cases hr
        simp [hne_ρ, hne_tp]
      · intro c ℓ₀ h
        by_cases hcr : c = ρ
        · subst hcr; simp [LLBCSharp.Val.containsLoan] at h
          exact ⟨c, by simp [GVal.containsLoan, h]⟩
        · simp [hcr] at h
      · intro c ℓ₀ h
        cases hct : (substGTySym θ (.tvar tp.id)).containsRegion c <;>
          simp [substGTySym_def, hct, LLBCSharp.AbsProj.containsLoan] at h
      · intro c σ₀ h
        by_cases hcr : c = ρ
        · subst hcr; simp [LLBCSharp.Val.containsSym] at h
        · simp [hcr] at h
      · intro c σ₀ h
        cases hct : (substGTySym θ (.tvar tp.id)).containsRegion c <;>
          simp [substGTySym_def, hct, LLBCSharp.AbsProj.containsSym] at h
        exact ⟨r_tp, Or.inr (by simp [GAbsProj.containsSym, h])⟩
      · intro c ℓ₀ h
        cases hct : (substGTySym θ (.tvar tp.id)).containsRegion c <;>
          simp [substGTySym_def, hct, LLBCSharp.AbsProj.containsLoan] at h
        exact ⟨r_tp, by simp [GAbsProj.containsLoan, h]⟩
      · intro c σ₀ h
        cases hct : (substGTySym θ (.tvar tp.id)).containsRegion c <;>
          simp [substGTySym_def, hct, LLBCSharp.AbsProj.containsSym] at h
  | _, _, _, _, _, .symProjTvar (tp := tp) (r_tp := r_tp) (σ := σ) htp hnb himp_r hfs, _, _, _ => by
    have hfs' := substGStateWith_freshSym false (fun _ => 0) tps θ hfs
    have hr_tp_mem : r_tp ∈ sigRegs ++ implicitRegsGen tps :=
      List.mem_append.mpr (Or.inr (mem_implicitRegsGen_iff.mpr ⟨tp, htp, hnb, himp_r⟩))
    cases hb : (substGTySym θ (.tvar tp.id)).hasBorrows with
    | false =>
      dsimp only [substGVal, substGValWith]; rw [hb]
      refine ⟨_, _, .base (.symbolic hb hfs'), ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · intro r c hr hc
        have hnr_tp : r ≠ r_tp := by
          intro heq; subst heq
          rw [mapRegion_of_tvar himp_uniq htp himp_r] at hc
          have hnil : (substGTySym θ (.tvar tp.id)).allRegions = [] :=
            symTy_allRegions_eq_nil_of_hasBorrows_false _ hb
          have hc' : c ∈ (substGTySym θ (.tvar tp.id)).allRegions := by
            simpa [substGTySym, substGTy, toSymbolicTy_allRegions_eq_llbc] using hc
          rw [hnil] at hc'; cases hc'
        simp [hnr_tp]
      · intro r hr
        by_cases hrt : r = r_tp
        · subst hrt; refine ⟨rfl, rfl, ?_, rfl⟩
          have hnil : (substGTySym θ (.tvar tp.id)).allRegions = [] :=
            symTy_allRegions_eq_nil_of_hasBorrows_false _ hb
          simp [substGAbsProj?, mapRegion_of_tvar himp_uniq htp himp_r, hnil]
        · simp [hrt]
      · intro _ _ h; cases h
      · intro _ _ h; cases h
      · intro _ _ h; cases h
      · intro _ _ h; cases h
      · intro _ _ h; cases h
      · intro _ _ h; cases h
    | true =>
      dsimp only [substGVal, substGValWith]; rw [hb]
      have hflat' := (hval tp htp).2.1
      have hnoRef' := (hval tp htp).1
      have htp_find : (tps.find? (·.id == tp.id)).isSome = true := by
        cases hf : tps.find? (·.id == tp.id) with
        | some _ => rfl
        | none => exact absurd (by simp : (tp.id == tp.id) = true) (List.find?_eq_none.mp hf tp htp)
      have hhead' : (substGTySym θ (.tvar tp.id)).isSymProjHead = true :=
        flatTvarShapeOk_isSymProjHead hflat_tvar tp.id hb htp_find
      have hne_nil := symTy_allRegions_ne_nil_of_hasBorrows_true _ hb
      have hlen_le := (hval tp htp).2.2.2.2.1
      obtain ⟨c_tp, hc_tp_eq⟩ : ∃ c_tp, mapRegion tps θ r_tp = [c_tp] := by
        rw [mapRegion_of_tvar himp_uniq htp himp_r]
        cases hregs_eq : (substGTySym θ (.tvar tp.id)).allRegions with
        | nil =>
          exfalso; apply hne_nil
          simpa [substGTySym, substGTy, toSymbolicTy_allRegions_eq_llbc] using hregs_eq
        | cons a l =>
          cases l with
          | nil => exact ⟨a, by simp⟩
          | cons b l =>
            have : (LLBCSharp.toSymbolicTy (θ tp.id)).allRegions.length ≥ 2 := by
              have hlen : (substGTySym θ (.tvar tp.id)).allRegions.length ≥ 2 := by rw [hregs_eq]; simp
              simpa [substGTySym, substGTy, toSymbolicTy_allRegions_eq_llbc] using hlen
            omega
      have hc_tp_mem : c_tp ∈ mapRegion tps θ r_tp := by rw [hc_tp_eq]; exact List.mem_singleton.mpr rfl
      have hcr_in_iff : ∀ c', (substGTySym θ (.tvar tp.id)).containsRegion c' = true ↔ c' = c_tp := by
        intro c'
        rw [containsRegion_llbc_iff_mem_allRegions]
        have heq_reg : (substGTySym θ (.tvar tp.id)).allRegions = [c_tp] := by
          rw [mapRegion_of_tvar himp_uniq htp himp_r] at hc_tp_eq
          simpa [substGTySym, substGTy, toSymbolicTy_allRegions_eq_llbc] using hc_tp_eq
        rw [heq_reg, List.mem_singleton]
      refine ⟨_, _, .base (.symProj hb hflat' hfs' hhead' hnoRef'), ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · intro r c hr hc
        have hiff_tp : c = c_tp ↔ r = r_tp :=
          ⟨fun h' => mapRegion_inj_of_allRegs hval himp_uniq htp_uniq hreg_disj r hr r_tp hr_tp_mem c hc (h' ▸ hc_tp_mem),
           fun h' => by rw [h', hc_tp_eq, List.mem_singleton] at hc; exact hc⟩
        refine ⟨by cases hcr : (substGTySym θ (.tvar tp.id)).containsRegion c <;> simp, ?_, by simp⟩
        by_cases hct : c = c_tp
        · have hrr := hiff_tp.mp hct
          have hpmap := mapRegion_mem_allRegs hval hc
          rw [hrr] at hpmap
          have hc_in : (substGTySym θ (.tvar tp.id)).containsRegion c = true := (hcr_in_iff c).mpr hct
          simp [hrr, hc_in, hpmap, substGAbsProj?]
        · have hrr : r ≠ r_tp := fun h' => hct (hiff_tp.mpr h')
          have hc_in : (substGTySym θ (.tvar tp.id)).containsRegion c = false :=
            Bool.eq_false_iff.mpr fun h' => hct ((hcr_in_iff c).mp h')
          simp [hc_in, hrr]
      · intro r hr
        have hne_tp : r ≠ r_tp := fun h' => by rw [h', hc_tp_eq] at hr; cases hr
        simp [hne_tp]
      · intro c ℓ₀ h
        cases hct : (substGTySym θ (.tvar tp.id)).containsRegion c <;> simp [hct] at h
      · intro c ℓ₀ h
        cases hct : (substGTySym θ (.tvar tp.id)).containsRegion c <;>
          simp [hct, LLBCSharp.AbsProj.containsLoan] at h
      · intro c σ₀ h
        cases hct : (substGTySym θ (.tvar tp.id)).containsRegion c <;> simp [hct] at h
      · intro c σ₀ h
        cases hct : (substGTySym θ (.tvar tp.id)).containsRegion c <;>
          simp [hct, LLBCSharp.AbsProj.containsSym] at h
        exact ⟨r_tp, Or.inr (by simp [GAbsProj.containsSym, h])⟩
      · intro _ _ h; cases h
      · intro _ _ h; cases h
  | .adt s, _, _, _, _, .symProjAdt (σ := σ) _ hregs_ne hfs, hsh, hexp, _ => by
    simp only [GTy.nestedMutShapeOkGen, Bool.not_eq_true'] at hsh
    have hnb_l := substGTyList_hasBorrows_false_of_hasBorrowsOf_false hval s.typeArgs hsh
    have hfs' := substGStateWith_freshSym false (fun _ => 0) tps θ hfs
    have hsf := substGAdtSpec_fields θ s
    have hbor' : (substGTySym θ (.adt s)).hasBorrows = true := by
      dsimp only [substGTySym, substGTy, LLBCSharp.toSymbolicTy, LLBCSharp.Ty.hasBorrows]
      rw [LLBC.AdtSpec.hasBorrows_eq, hsf.1]; simp [hregs_ne]
    have hflat' : (substGTySym θ (.adt s)).flatMut = true := by
      dsimp only [substGTySym, substGTy, LLBCSharp.toSymbolicTy, LLBCSharp.Ty.flatMut]
      rw [LLBC.AdtSpec.flatMut_eq, hsf.2]; simp [hnb_l]
    have hhead' : (substGTySym θ (.adt s)).isSymProjHead = true := by
      simp [substGTySym, substGTy, LLBCSharp.toSymbolicTy, LLBCSharp.Ty.isSymProjHead]
    have hnoRef' : (substGTySym θ (.adt s)).noRefInRef = true := by
      simp [substGTySym, substGTy, LLBCSharp.toSymbolicTy, LLBCSharp.Ty.noRefInRef]
    have hcr_adt : ∀ c, (substGTySym θ (.adt s)).containsRegion c = s.regionArgs.contains c := by
      intro c
      have hnl : c ∉ (substGTyList θ s.typeArgs).allRegions := by
        rw [llbcTyList_allRegions_eq_nil_of_hasBorrows_false _ hnb_l]
        exact List.not_mem_nil
      have hnc : (substGTyList θ s.typeArgs).containsRegion c = false := by
        by_cases h' : (substGTyList θ s.typeArgs).containsRegion c = true
        · rw [llbcTyList_containsRegion_iff_mem_allRegions] at h'; exact absurd h' hnl
        · exact Bool.eq_false_iff.mpr h'
      dsimp only [substGTySym, substGTy, LLBCSharp.toSymbolicTy, LLBCSharp.Ty.containsRegion]
      rw [LLBC.AdtSpec.containsRegion_eq, hsf.1, hsf.2]
      have hnc' : LLBC.TyList.containsRegion c (substGTyList θ s.typeArgs) = false := hnc
      simp [hnc']
    dsimp only [substGVal, substGValWith]; rw [hbor']
    refine ⟨_, _, .base (.symProj hbor' hflat' hfs' hhead' hnoRef'), ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro r c hr hc
      have hiff_arg : s.regionArgs.contains c = s.regionArgs.contains r := by
        apply Bool.eq_iff_iff.mpr; constructor
        · intro hc_arg
          have hm : c ∈ s.regionArgs := List.contains_iff_mem.mp hc_arg
          have hex_c := hexp c (mem_allExplicitRegions_adt_of_mem_regionArgs hm)
          have heq := mapRegion_explicit_eq_of_mem himp_uniq hreg_disj hex_c hr hc
          exact heq ▸ hc_arg
        · intro hr_arg
          have hm : r ∈ s.regionArgs := List.contains_iff_mem.mp hr_arg
          have hex_r := hexp r (mem_allExplicitRegions_adt_of_mem_regionArgs hm)
          rw [hex_r.mapRegion_eq, List.mem_singleton] at hc
          exact hc ▸ hr_arg
      refine ⟨by cases hcr : (substGTySym θ (.adt s)).containsRegion c <;> simp, ?_, by simp⟩
      rw [hcr_adt, hiff_arg]
      cases hrs : s.regionArgs.contains r
      · simp
      · have hm : r ∈ s.regionArgs := List.contains_iff_mem.mp hrs
        have hex_r := hexp r (mem_allExplicitRegions_adt_of_mem_regionArgs hm)
        rw [hex_r.mapRegion_eq, List.mem_singleton] at hc; subst hc
        simp [hex_r.mapRegion_eq, substGAbsProj?]
    · intro r hr
      have hrs : s.regionArgs.contains r = false := by
        by_cases h' : s.regionArgs.contains r = true
        · have hm : r ∈ s.regionArgs := List.contains_iff_mem.mp h'
          rw [(hexp r (mem_allExplicitRegions_adt_of_mem_regionArgs hm)).mapRegion_eq] at hr; cases hr
        · exact Bool.eq_false_iff.mpr h'
      simp
      intro hm; rw [List.contains_iff_mem.mpr hm] at hrs; cases hrs
    · intro c ℓ₀ h
      cases hcr : (substGTySym θ (.adt s)).containsRegion c <;> simp [hcr] at h
    · intro c ℓ₀ h
      cases hcr : (substGTySym θ (.adt s)).containsRegion c <;>
        simp [hcr, LLBCSharp.AbsProj.containsLoan] at h
    · intro c σ₀ h
      cases hcr : (substGTySym θ (.adt s)).containsRegion c <;> simp [hcr] at h
    · intro c σ₀ h
      cases hcr : (substGTySym θ (.adt s)).containsRegion c <;>
        simp [hcr, LLBCSharp.AbsProj.containsSym] at h
      rw [hcr_adt] at hcr
      exact ⟨c, Or.inl (List.any_eq_true.mpr ⟨GAbsProj.projLoans σ (.adt s) [c],
        by simp [List.contains_iff_mem.mp hcr], by simp [GAbsProj.containsSym, h]⟩)⟩
    · intro _ _ h; cases h
    · intro _ _ h; cases h

namespace SubstInstSig

theorem projOutput_of_projOutputNested_of_nil {Ω : LLBCSharp.State}
    {regions : List LLBC.RegionVar} :
    ∀ {τ : LLBCSharp.Ty} {v : LLBCSharp.Val}
      {A : LLBC.RegionVar → List LLBCSharp.Val × List LLBCSharp.AbsProj}
      {P : LLBC.RegionVar → List LLBCSharp.AbsProj},
      LLBCSharp.ProjOutputNested Ω τ v A P →
      τ.staticShapeOk = true →
      (∀ c ∈ regions, τ.collectNestedOuterRegions c = []) →
      (∀ c, τ.containsRegion c = true → c = LLBCSharp.staticRegion ∨ c ∈ regions) →
      LLBCSharp.ProjOutput Ω τ v A ∧ ∀ c, P c = []
  | _, _, _, _, .base h, _, _, _ => ⟨h, fun _ => rfl⟩
  | _, _, _, _, .pair h₀ h₁ hdisj, hst, hc, hr => by
    simp only [LLBCSharp.Ty.staticShapeOk, Bool.and_eq_true] at hst
    have r₀ := projOutput_of_projOutputNested_of_nil h₀ hst.1
      (fun c hc' => (collectNestedOuterRegions_nil_pair_left (hc c hc')).1)
      (fun c h' => hr c (by simp [LLBCSharp.Ty.containsRegion, h']))
    have r₁ := projOutput_of_projOutputNested_of_nil h₁ hst.2
      (fun c hc' => (collectNestedOuterRegions_nil_pair_left (hc c hc')).2)
      (fun c h' => hr c (by simp [LLBCSharp.Ty.containsRegion, h']))
    refine ⟨.pair r₀.1 r₁.1 ?_, fun c => by simp [r₀.2 c, r₁.2 c]⟩
    refine ⟨fun σ hs => ?_, fun ℓ hl => ?_⟩
    · have hs' := hdisj.1 σ (by rcases hs with hv | ha; exact Or.inl hv; exact Or.inr (Or.inl ha))
      exact ⟨hs'.1, hs'.2.1⟩
    · have hl' := hdisj.2 ℓ (by rcases hl with hv | ha; exact Or.inl hv; exact Or.inr (Or.inl ha))
      exact ⟨hl'.1, hl'.2.1⟩
  | .refMut ρ' τ_in, _, _, _, .refMutNested hbor hflat hnoSelf _ _ _, hst, hc, hr => by
    exfalso
    have hnot_st : τ_in.containsRegion LLBCSharp.staticRegion = false := by
      dsimp only [LLBCSharp.Ty.staticShapeOk] at hst
      split at hst
      · simp [hbor] at hst
      · simp only [Bool.and_eq_true, Bool.not_eq_true'] at hst; exact hst.1
    obtain ⟨c, hcm⟩ := List.exists_mem_of_ne_nil _ (symTy_allRegions_ne_nil_of_hasBorrows_true _ hbor)
    have hcin : τ_in.containsRegion c = true := (containsRegion_llbc_iff_mem_allRegions _ _).mpr hcm
    have hc_ne_st : c ≠ LLBCSharp.staticRegion := fun heq => by
      subst heq; rw [hcin] at hnot_st; cases hnot_st
    have hcmem : c ∈ regions := (hr c (by simp [LLBCSharp.Ty.containsRegion, hcin])).elim
      (fun heq => absurd heq hc_ne_st) id
    have hne : ρ' ≠ c := fun h' => by subst h'; rw [hnoSelf] at hcin; cases hcin
    have h1 := (collectNestedOuterRegions_nil_refMut (hc c hcmem)).1 hne hbor hflat
    rw [h1] at hcin; cases hcin

end SubstInstSig
open SubstInstSig

theorem projOutputGen_subst {tps : List TyParamDecl} {fnRegs : List LLBC.RegionVar}
    {θ : TySubst} (hval : ValidTySubst tps fnRegs θ)
    (himp : ∀ tp ∈ tps, tp.noBorrows = false → ∃ r_tp, tp.implicitRegion = some r_tp)
    (himp_none : ∀ tp ∈ tps, tp.noBorrows = true → tp.implicitRegion = none)
    (himp_uniq : ∀ tp ∈ tps, ∀ tp' ∈ tps, tp'.id ≠ tp.id →
      tp.implicitRegion.isSome → tp'.implicitRegion ≠ tp.implicitRegion)
    (htp_uniq : ∀ tp₁ ∈ tps, ∀ tp₂ ∈ tps, tp₁.id = tp₂.id → tp₁.implicitRegion = tp₂.implicitRegion)
    (hflat_tvar : ∀ tp ∈ tps, SubstInstSig.flatTvarShapeOk false (LLBCSharp.toSymbolicTy (θ tp.id)) = true)
    (hnoImpStatic : tps.all (fun tp => tp.implicitRegion != some LLBCSharp.staticRegion) = true)
    {sigRegs : List LLBC.RegionVar} (hreg_disj : ∀ r ∈ sigRegs, ExplicitRegScoped tps θ r)
    {Ω : GState} {τ : GTy} {v : GVal}
    {A : LLBC.RegionVar → List GVal × List GAbsProj} {P M : LLBC.RegionVar → List GAbsProj}
    (h : ProjOutputGen tps Ω τ v A P M)
    (hsh : τ.nestedMutShapeOkGen tps = true)
    (hst : τ.staticShapeOkOf tps = true)
    (hexp : ∀ ρ ∈ τ.allExplicitRegions, ExplicitRegScoped tps θ ρ)
    (hregs : ∀ r', τ.containsRegion tps r' = true → r' = LLBCSharp.staticRegion ∨ r' ∈ sigRegs ++ implicitRegsGen tps)
    (hcnil : ∀ c ∈ (sigRegs ++ implicitRegsGen tps).flatMap (mapRegion tps θ),
      (substGTySym θ τ).collectNestedOuterRegions c = []) :
    ∃ (Ac : LLBC.RegionVar → List LLBCSharp.Val × List LLBCSharp.AbsProj),
      LLBCSharp.ProjOutput (substGState tps θ Ω) (substGTySym θ τ) (substGVal θ v) Ac ∧
      (∀ r c, r ∈ (LLBCSharp.staticRegion :: sigRegs) ++ implicitRegsGen tps → c ∈ mapRegion tps θ r →
        (Ac c).1 = (A r).1.map (substGVal θ) ∧
        (Ac c).2 = (A r).2.filterMap (substGAbsProj? tps θ) ++ (M r).filterMap (substGAbsProj? tps θ) ∧
        (P r).filterMap (substGAbsProj? tps θ) = []) ∧
      (∀ r, mapRegion tps θ r = [] →
        (A r).1.map (substGVal θ) = [] ∧ (A r).2.filterMap (substGAbsProj? tps θ) = [] ∧
        (M r).filterMap (substGAbsProj? tps θ) = [] ∧ (P r).filterMap (substGAbsProj? tps θ) = []) ∧
      (∀ c ℓ, (Ac c).1.any (LLBCSharp.Val.containsLoan ℓ) = true → ∃ r, (A r).1.any (GVal.containsLoan ℓ) = true) ∧
      (∀ c ℓ, (Ac c).2.any (LLBCSharp.AbsProj.containsLoan ℓ) = true →
        ∃ r, (A r).2.any (GAbsProj.containsLoan ℓ) = true ∨ (M r).any (GAbsProj.containsLoan ℓ) = true) ∧
      (∀ c σ, (Ac c).1.any (LLBCSharp.Val.containsSym σ) = true → ∃ r, (A r).1.any (GVal.containsSym σ) = true) ∧
      (∀ c σ, (Ac c).2.any (LLBCSharp.AbsProj.containsSym σ) = true →
        ∃ r, (A r).2.any (GAbsProj.containsSym σ) = true ∨ (M r).any (GAbsProj.containsSym σ) = true) := by
  have hreg_disj' : ∀ r ∈ LLBCSharp.staticRegion :: sigRegs, ExplicitRegScoped tps θ r := fun r hr =>
    (List.mem_cons.mp hr).elim (fun h' => h' ▸ explicitRegScoped_staticRegion hval hnoImpStatic) (hreg_disj r)
  have hregs' : ∀ r', τ.containsRegion tps r' = true → r' ∈ (LLBCSharp.staticRegion :: sigRegs) ++ implicitRegsGen tps :=
    fun r' hr' => by simpa [List.cons_append] using hregs r' hr'
  obtain ⟨Ac, Pc, hpn, hm, hn, h1, h2, h3, h4, _, _⟩ :=
    projOutputGen_substNested hval himp himp_none himp_uniq htp_uniq hflat_tvar hreg_disj' h hsh hexp hregs'
  have hregs_c : ∀ c, (substGTySym θ τ).containsRegion c = true →
      c = LLBCSharp.staticRegion ∨ c ∈ (sigRegs ++ implicitRegsGen tps).flatMap (mapRegion tps θ) := by
    intro c hc
    rw [substGTySym_containsRegion_iff hval himp himp_none himp_uniq hsh (fun ρ hρ => (hexp ρ hρ).1) c] at hc
    rcases hc with ⟨r', hr', hcr'⟩
    rcases hregs r' hr' with rfl | hrm
    · rw [mapRegion_staticRegion_of_noImpStatic θ hnoImpStatic, List.mem_singleton] at hcr'
      exact Or.inl hcr'
    · exact Or.inr (List.mem_flatMap.mpr ⟨r', hrm, hcr'⟩)
  have hst_c : (substGTySym θ τ).staticShapeOk = true :=
    substGTySym_staticShapeOk_of_validTySubst hval hst
  obtain ⟨hpo, hPnil⟩ := projOutput_of_projOutputNested_of_nil hpn hst_c hcnil hregs_c
  refine ⟨Ac, hpo, fun r c hr hc => ?_, hn, h1, h2, h3, h4⟩
  have hmc := hm r c hr hc
  exact ⟨hmc.1, hmc.2.1, by rw [← hmc.2.2, hPnil c]⟩


end ArgAndProj

open SubstInstSig

section InstSigSubst

namespace SubstInstSig

theorem llbcHasBorrows_false_imp_hasSelfNestedMut_false :
    ∀ {τ : LLBCSharp.Ty}, τ.hasBorrows = false → τ.hasSelfNestedMut = false
  | .bool, _ | .int, _ | .unit, _ | .rawPtr _, _ | .adt _, _ => rfl
  | .pair τ₀ τ₁, h | .sum τ₀ τ₁, h => by
    simp only [LLBCSharp.Ty.hasBorrows, Bool.or_eq_false_iff] at h
    simp [LLBCSharp.Ty.hasSelfNestedMut, llbcHasBorrows_false_imp_hasSelfNestedMut_false h.1,
      llbcHasBorrows_false_imp_hasSelfNestedMut_false h.2]
  | .ref _ _, h | .refMut _ _, h => by simp [LLBCSharp.Ty.hasBorrows] at h
  | .unsafeCell _, h => by
    simp only [LLBCSharp.Ty.hasBorrows] at h
    simp [LLBCSharp.Ty.hasSelfNestedMut, llbcHasBorrows_false_imp_hasSelfNestedMut_false h]

theorem llbcFlatMut_imp_hasSelfNestedMut_false :
    ∀ {τ : LLBCSharp.Ty}, τ.flatMut = true → τ.hasSelfNestedMut = false
  | .bool, _ | .int, _ | .unit, _ | .rawPtr _, _ | .adt _, _ => rfl
  | .pair τ₀ τ₁, h | .sum τ₀ τ₁, h => by
    simp only [LLBCSharp.Ty.flatMut, Bool.and_eq_true] at h
    simp [LLBCSharp.Ty.hasSelfNestedMut, llbcFlatMut_imp_hasSelfNestedMut_false h.1,
      llbcFlatMut_imp_hasSelfNestedMut_false h.2]
  | .ref _ _, h => by
    simp only [LLBCSharp.Ty.flatMut] at h
    simp [LLBCSharp.Ty.hasSelfNestedMut, llbcFlatMut_imp_hasSelfNestedMut_false h]
  | .refMut _ _, h => by
    simp only [LLBCSharp.Ty.flatMut, Bool.not_eq_true'] at h
    simp [LLBCSharp.Ty.hasSelfNestedMut, h, llbcHasBorrows_false_imp_hasSelfNestedMut_false h]
  | .unsafeCell _, h => by
    simp only [LLBCSharp.Ty.flatMut, Bool.not_eq_true'] at h
    simp [LLBCSharp.Ty.hasSelfNestedMut, llbcHasBorrows_false_imp_hasSelfNestedMut_false h]

theorem hasSelfNestedMutGen_subst {tps : List TyParamDecl} {fnRegs : List LLBC.RegionVar}
    {θ : TySubst} (hval : ValidTySubst tps fnRegs θ)
    (himp : ∀ tp ∈ tps, tp.noBorrows = false → ∃ r_tp, tp.implicitRegion = some r_tp)
    (himp_none : ∀ tp ∈ tps, tp.noBorrows = true → tp.implicitRegion = none)
    (himp_uniq : ∀ tp ∈ tps, ∀ tp' ∈ tps, tp'.id ≠ tp.id →
      tp.implicitRegion.isSome → tp'.implicitRegion ≠ tp.implicitRegion) :
    ∀ {τ : GTy},
      τ.hasSelfNestedMutGen tps = false →
      τ.nestedMutShapeOkGen tps = true →
      (∀ ρ ∈ τ.allExplicitRegions, ExplicitRegScoped tps θ ρ) →
      (substGTySym θ τ).hasSelfNestedMut = false
  | .bool, _, _, _ | .int, _, _, _ | .unit, _, _, _ | .rawPtr _, _, _, _ => rfl
  | .pair τ₀ τ₁, hself, hsh, hexp => by
    simp only [GTy.hasSelfNestedMutGen, Bool.or_eq_false_iff] at hself
    simp only [GTy.nestedMutShapeOkGen, Bool.and_eq_true] at hsh
    simp only [GTy.allExplicitRegions, List.mem_append] at hexp
    simp [substGTySym_pair, LLBCSharp.Ty.hasSelfNestedMut,
      hasSelfNestedMutGen_subst hval himp himp_none himp_uniq hself.1 hsh.1 (fun ρ hρ => hexp ρ (Or.inl hρ)),
      hasSelfNestedMutGen_subst hval himp himp_none himp_uniq hself.2 hsh.2 (fun ρ hρ => hexp ρ (Or.inr hρ))]
  | .sum τ₀ τ₁, hself, hsh, hexp => by
    simp only [GTy.hasSelfNestedMutGen, Bool.or_eq_false_iff] at hself
    simp only [GTy.nestedMutShapeOkGen, Bool.and_eq_true] at hsh
    simp only [GTy.allExplicitRegions, List.mem_append] at hexp
    simp [substGTySym_sum, LLBCSharp.Ty.hasSelfNestedMut,
      hasSelfNestedMutGen_subst hval himp himp_none himp_uniq hself.1 hsh.1 (fun ρ hρ => hexp ρ (Or.inl hρ)),
      hasSelfNestedMutGen_subst hval himp himp_none himp_uniq hself.2 hsh.2 (fun ρ hρ => hexp ρ (Or.inr hρ))]
  | .ref _ τ₀, _, hsh, _ => by
    simp only [GTy.nestedMutShapeOkGen] at hsh
    simp [substGTySym_ref, LLBCSharp.Ty.hasSelfNestedMut,
      llbcFlatMut_imp_hasSelfNestedMut_false (substGTySym_flatMut_of_flatMutGen hval hsh)]
  | .refMut ρ' τ_in, hself, hsh, hexp => by
    simp only [GTy.hasSelfNestedMutGen, Bool.or_eq_false_iff, Bool.and_eq_false_iff] at hself
    simp only [GTy.nestedMutShapeOkGen] at hsh
    simp only [GTy.allExplicitRegions, List.mem_cons] at hexp
    have ih := hasSelfNestedMutGen_subst hval himp himp_none himp_uniq hself.2 hsh (fun ρ hρ => hexp ρ (Or.inr hρ))
    simp only [substGTySym_refMut, LLBCSharp.Ty.hasSelfNestedMut, ih, Bool.or_false, Bool.and_eq_false_iff]
    rcases hself.1 with hnb | hnc
    · left; exact substGTySym_hasBorrows_false_of_hasBorrowsOf_false hval hnb
    · cases hb : (substGTySym θ τ_in).hasBorrows
      · exact Or.inl rfl
      · right
        by_cases hc : (substGTySym θ τ_in).containsRegion ρ' = true
        · rw [substGTySym_containsRegion_iff hval himp himp_none himp_uniq hsh
            (fun ρ hρ => (hexp ρ (Or.inr hρ)).1) ρ'] at hc
          rcases hc with ⟨r, hr, hcr⟩
          have hρ' := hexp ρ' (Or.inl rfl)
          have hreq : r = ρ' := by
            by_cases hm : ∃ tp ∈ tps, tp.implicitRegion = some r
            · rcases hm with ⟨tp, htp, himp_r⟩
              rw [mapRegion_of_tvar himp_uniq htp himp_r] at hcr; exact absurd hcr (hρ'.2 tp htp)
            · rw [mapRegion_of_not_imp (fun tp htp h => hm ⟨tp, htp, h⟩), List.mem_singleton] at hcr; exact hcr.symm
          subst hreq; rw [hnc] at hr; cases hr
        · exact Bool.eq_false_iff.mpr hc
  | .unsafeCell τ₀, _, hsh, _ => by
    simp only [GTy.nestedMutShapeOkGen, Bool.not_eq_true'] at hsh
    have hnb' := substGTySym_hasBorrows_false_of_hasBorrowsOf_false hval hsh
    simp [substGTySym_unsafeCell, LLBCSharp.Ty.hasSelfNestedMut, llbcHasBorrows_false_imp_hasSelfNestedMut_false hnb']
  | .adt s, _, _, _ => by
    simp [substGTySym, substGTy, LLBCSharp.toSymbolicTy, LLBCSharp.Ty.hasSelfNestedMut]
  | .tvar α, _, hsh, _ => by
    simp only [GTy.nestedMutShapeOkGen, Option.isSome_iff_exists] at hsh
    rcases hsh with ⟨tp, hfind⟩
    have htp := List.mem_of_find?_eq_some hfind
    have heq : tp.id = α := beq_iff_eq.mp (List.find?_some (p := fun tp : TyParamDecl => tp.id == α) hfind)
    subst heq
    exact llbcFlatMut_imp_hasSelfNestedMut_false (hval tp htp).2.1

end SubstInstSig
open SubstInstSig

end InstSigSubst

open SubstInstSig

end LeanDev.LLBCSharp.Generic
