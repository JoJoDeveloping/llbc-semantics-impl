import LeanDev.LLBCSharp.Generic.SubstReorg

/-!
# Generic State Refinement & Join Simulation (`Generic/SubstStateRel.lean`)

Companion module to `Generic/SubstReorg.lean` proving substitution simulation from
`Generic/BorrowCheck.lean` (`StateRelGen`, `JoinStateGen`, and
`SymEvalStmtGen.postSplitPendingAndClear`) into unmodified concrete `LLBCSharp.StateRelITree`
(and `LLBCSharp.ReorgITree` + `LLBCSharp.StateRelITree` for `postSplitPendingAndClear`).

Decoupled from `Generic/SubstInstSig.lean`: `stateRelGen_substWith`, `stateRelGen_subst`,
`joinStateGen_substWith`, and `joinStateGen_subst` take `ToAbsGen` and `MergeAbsGen` lowering
callbacks (`htoAbs`, `hmerge`) so `Generic/SubstTop.lean` wires `SubstInstSig` without
duplicating proofs.
-/

namespace LeanDev.LLBCSharp.Generic

open LeanDev.LLBCSharp
open LeanDev.ITree (Effect ITree BaseE)

/-! ## Section 1: Core Value, Hole, Type, Region & `ErasedAbsEmptyVals` Helpers -/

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

private theorem pred_of_find?_eq_some {α : Type} (p : α → Bool) {a : α} :
    ∀ {xs : List α}, xs.find? p = some a → p a = true
  | [], h => by cases h
  | x :: xs, h => by
    simp only [List.find?_cons] at h
    by_cases hx : p x
    · simp only [hx, Option.some.injEq] at h
      subst h; exact hx
    · have hxf : p x = false := Bool.eq_false_iff.mpr hx
      simp [hxf] at h
      exact pred_of_find?_eq_some p h

private theorem mem_of_lookup_eq_some {α β : Type} [BEq α] [LawfulBEq α] :
    ∀ (xs : List (α × β)) {k : α} {v : β}, xs.lookup k = some v → (k, v) ∈ xs
  | [], _, _, h => by cases h
  | (k', v') :: rest, k, v, h => by
    simp only [List.lookup] at h
    by_cases hkk : k == k'
    · have heq : k = k' := beq_iff_eq.mp hkk
      subst heq
      simp only [beq_self_eq_true, Option.some.injEq] at h
      subst h
      exact List.mem_cons_self
    · have hkf : (k == k') = false := Bool.eq_false_iff.mpr hkk
      simp only [hkf] at h
      exact List.mem_cons_of_mem _ (mem_of_lookup_eq_some rest h)

theorem beq_false_of_ne {α : Type} [BEq α] [LawfulBEq α] {a b : α} (h : a ≠ b) :
    (a == b) = false := by
  cases hab : a == b
  · rfl
  · exact False.elim (h (beq_iff_eq.mp hab))

private theorem list_map_eq_self {α : Type} (xs : List α) {f : α → α}
    (h : ∀ x ∈ xs, f x = x) : xs.map f = xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.map_cons]
    rw [h x List.mem_cons_self, ih (fun y hy => h y (List.mem_cons_of_mem x hy))]

theorem list_filterMap_congr {α β : Type} (xs : List α) (f g : α → Option β)
    (h : ∀ x ∈ xs, f x = g x) : xs.filterMap f = xs.filterMap g := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.filterMap_cons]
    rw [h x List.mem_cons_self]
    have ih' := ih (fun y hy => h y (List.mem_cons_of_mem x hy))
    cases g x <;> simp [ih']

theorem list_filter_congr {α : Type} (xs : List α) (p q : α → Bool)
    (h : ∀ x ∈ xs, p x = q x) : xs.filter p = xs.filter q := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.filter_cons]
    rw [h x List.mem_cons_self]
    have ih' := ih (fun y hy => h y (List.mem_cons_of_mem x hy))
    cases q x <;> simp [ih']

private theorem holeToITreeState_ne_none_of_not_bot_not_loanMut {E : Effect}
    (Ω : LLBCSharp.State) {h : LLBCSharp.Hole} {v : LLBCSharp.Val}
    (hlook : Ω.lookup h = some v) (hna : h.insideAbs = false)
    (hnb : ∀ τ, v.stripLoans ≠ .bot τ) (hnl : ∀ ℓ τ, v.stripLoans ≠ .loanMut ℓ τ) :
    ∃ f, LLBCSharp.holeToITreeState (E := E) Ω h = some f := by
  obtain ⟨f_eval, heval⟩ := LLBCSharp.evalHoleITree_ne_none (E := E) hna
  unfold LLBCSharp.holeToITreeState
  rw [hlook, Option.map_some]
  cases hs : v.stripLoans with
  | bot τ => exact False.elim (hnb τ hs)
  | loanMut ℓ τ => exact False.elim (hnl ℓ τ hs)
  | sym σ _ | symB σ _ => exact ⟨_, rfl⟩
  | borrowMut _ w =>
    cases w with
    | sym σ _ | symB σ _ => exact ⟨_, rfl⟩
    | lit _ | rawPtr _ _ _ | bot _ | ignored _ | pair _ _ | left _ _ | right _ _
    | borrowMut _ _ | loanMut _ _ | borrowShr _ _ | borrowRes _ _ | loanShr _ _ =>
      exact ⟨f_eval, heval⟩
  | lit _ | rawPtr _ _ _ | ignored _ | pair _ _ | left _ _ | right _ _
  | borrowShr _ _ | borrowRes _ _ | loanShr _ _ =>
    exact ⟨f_eval, heval⟩

private theorem stripLoans_eq_self_of_isPlainVal {v : LLBCSharp.Val}
    (hp : v.isPlainVal = true) : v.stripLoans = v := by
  cases v <;> simp [LLBCSharp.Val.isPlainVal] at hp <;> rfl

private theorem lookup_ne_bot_loanMut_of_isPlainVal {v : LLBCSharp.Val}
    (hp : v.isPlainVal = true) :
    (∀ τ, v.stripLoans ≠ .bot τ) ∧ (∀ ℓ τ, v.stripLoans ≠ .loanMut ℓ τ) := by
  rw [stripLoans_eq_self_of_isPlainVal hp]
  refine ⟨?_, ?_⟩
  · intro τ h; subst h; simp [LLBCSharp.Val.isPlainVal] at hp
  · intro ℓ τ h; subst h; simp [LLBCSharp.Val.isPlainVal] at hp

private theorem stripLoans_eq_self_of_hasOuterLoan_false :
    ∀ {v : LLBCSharp.Val}, v.hasOuterLoan = false → v.stripLoans = v
  | .loanShr _ _, h => by simp [LLBCSharp.Val.hasOuterLoan] at h
  | .lit _, _ | .rawPtr _ _ _, _ | .bot _, _ | .ignored _, _
  | .pair _ _, _ | .left _ _, _ | .right _ _, _ | .sym _ _, _ | .symB _ _, _
  | .borrowMut _ _, _ | .loanMut _ _, _ | .borrowShr _ _, _ | .borrowRes _ _, _ => rfl

private theorem holeToITreeState_moveValue {E : Effect} (expandRefMut : Bool)
    (loanOf : LLBCSharp.SymId → LLBC.Loan) (θ : TySubst)
    (Ω_c : LLBCSharp.State) {h_c : LLBCSharp.Hole} {v : GVal}
    (hlook : Ω_c.lookup h_c = some (substGValWith expandRefMut loanOf θ v))
    (hna : h_c.insideAbs = false)
    (hnoOuter : v.hasOuterLoan = false) (hnb : v.isBot = false) :
    ∃ f, LLBCSharp.holeToITreeState (E := E) Ω_c h_c = some f := by
  have hnoOuter_c : (substGValWith expandRefMut loanOf θ v).hasOuterLoan = false := by
    rw [substGValWith_hasOuterLoan]; exact hnoOuter
  have hst := stripLoans_eq_self_of_hasOuterLoan_false hnoOuter_c
  refine holeToITreeState_ne_none_of_not_bot_not_loanMut Ω_c hlook hna ?_ ?_
  · intro τ heq
    rw [hst] at heq
    have hb : (substGValWith expandRefMut loanOf θ v).isBot = false := by
      rw [substGValWith_isBot]; exact hnb
    rw [heq] at hb; cases hb
  · intro ℓ τ heq
    rw [hst] at heq
    rw [heq] at hnoOuter_c; cases hnoOuter_c

private theorem holeToITreeState_borrowMut {E : Effect}
    (Ω_c : LLBCSharp.State) {h_c : LLBCSharp.Hole} {ℓ : LLBC.Loan} {v_c : LLBCSharp.Val}
    (hlook : Ω_c.lookup h_c = some (.borrowMut ℓ v_c)) (hna : h_c.insideAbs = false) :
    ∃ f, LLBCSharp.holeToITreeState (E := E) Ω_c h_c = some f := by
  refine holeToITreeState_ne_none_of_not_bot_not_loanMut Ω_c hlook hna ?_ ?_
  · intro τ h; simp [LLBCSharp.Val.stripLoans] at h
  · intro ℓ' τ h; simp [LLBCSharp.Val.stripLoans] at h

private theorem gVal_preservesExactTy_of_isPlain (expandRefMut : Bool) (θ : TySubst)
    {tps : List TyParamDecl} :
    ∀ (v : GVal), v.isPlain tps = true → v.preservesExactTy expandRefMut θ = true
  | .lit _, _ | .unit, _ | .sym _ _, _ => rfl
  | .left v _, h | .right _ v, h =>
    gVal_preservesExactTy_of_isPlain expandRefMut θ v h
  | .pair v₀ v₁, h => by
    simp only [GVal.isPlain, Bool.and_eq_true] at h
    simp [GVal.preservesExactTy,
      gVal_preservesExactTy_of_isPlain expandRefMut θ v₀ h.1,
      gVal_preservesExactTy_of_isPlain expandRefMut θ v₁ h.2]
  | .bot _, h | .ignored _, h | .symB _ _, h | .borrowMut _ _, h | .loanMut _ _, h
  | .borrowShr _ _, h | .loanShr _ _, h | .resBorrowMut _ _, h => by
    simp [GVal.isPlain] at h

private theorem substGValWith_ty_of_isPlain (expandRefMut : Bool)
    (loanOf : LLBCSharp.SymId → LLBC.Loan) (θ : TySubst) {tps : List TyParamDecl}
    {v : GVal} {τ : GTy} (hp : v.isPlain tps = true) (h : v.ty = τ) :
    (substGValWith expandRefMut loanOf θ v).ty = substGTySym θ τ := by
  subst h
  exact substGValWith_ty_eq expandRefMut loanOf θ v (gVal_preservesExactTy_of_isPlain expandRefMut θ v hp)

private theorem substGValWith_sizeof_of_isPlain (expandRefMut : Bool)
    (loanOf : LLBCSharp.SymId → LLBC.Loan) (θ : TySubst) {tps : List TyParamDecl}
    {v : GVal} {τ : GTy} (hp : v.isPlain tps = true) (h : v.ty = τ) :
    (substGValWith expandRefMut loanOf θ v).sizeof = (substGTySym θ τ).sizeof := by
  rw [← LLBCSharp.Val.sizeof_ty, substGValWith_ty_of_isPlain expandRefMut loanOf θ hp h]

private theorem find?_implicitRegion_eq_self {tps : List TyParamDecl}
    (himp_uniq : ∀ tp ∈ tps, ∀ tp' ∈ tps, tp'.id ≠ tp.id →
      tp.implicitRegion.isSome → tp'.implicitRegion ≠ tp.implicitRegion)
    {tp tp' : TyParamDecl} {r : LLBC.RegionVar}
    (htp : tp ∈ tps) (hr : tp.implicitRegion = some r)
    (hfind : tps.find? (fun x => x.implicitRegion == some r) = some tp') :
    tp'.id = tp.id := by
  have hmem := mem_of_find?_eq_some hfind
  have hbeq : (tp'.implicitRegion == some r) = true :=
    pred_of_find?_eq_some (fun x : TyParamDecl => x.implicitRegion == some r) hfind
  have hr' : tp'.implicitRegion = some r := beq_iff_eq.mp hbeq
  exact Classical.byContradiction fun hne =>
    himp_uniq tp htp tp' hmem hne (by simp [hr]) (hr'.trans hr.symm)

private theorem mapRegion_of_tp {tps : List TyParamDecl} {θ : TySubst}
    (himp_uniq : ∀ tp ∈ tps, ∀ tp' ∈ tps, tp'.id ≠ tp.id →
      tp.implicitRegion.isSome → tp'.implicitRegion ≠ tp.implicitRegion)
    {tp : TyParamDecl} {r : LLBC.RegionVar}
    (htp : tp ∈ tps) (hr : tp.implicitRegion = some r) :
    mapRegion tps θ r = (substGTySym θ (.tvar tp.id)).allRegions := by
  dsimp only [mapRegion]
  cases hf : tps.find? (fun x => x.implicitRegion == some r) with
  | none =>
    have hnone := List.find?_eq_none.mp hf tp htp
    simp [hr] at hnone
  | some tp' =>
    have hid := find?_implicitRegion_eq_self himp_uniq htp hr hf
    simp [substGTySym, substGTy, hid]

private theorem toSymbolicTy_hasBorrows_eq (τ : LLBC.Ty) :
    (LLBCSharp.toSymbolicTy τ).hasBorrows = τ.hasBorrows := by
  induction τ with
  | bool | int | unit | rawPtr _ | ref _ _ | refMut _ _ => rfl
  | pair _ _ ih₀ ih₁ | sum _ _ ih₀ ih₁ =>
    simp [LLBCSharp.toSymbolicTy, LLBCSharp.Ty.hasBorrows, LLBC.Ty.hasBorrows, ih₀, ih₁]
  | unsafeCell _ ih =>
    simpa [LLBCSharp.toSymbolicTy, LLBCSharp.Ty.hasBorrows, LLBC.Ty.hasBorrows] using ih
  | adt _ => rfl

private theorem substGTySym_adt_hasBorrows_false {s : GAdtSpec} {θ : TySubst}
    (hb : (substGTySym θ (.adt s)).hasBorrows = false) :
    s.regionArgs = [] ∧ (substGTyList θ s.typeArgs).hasBorrows = false := by
  cases s with
  | mk nm args szm1 m fr se sy cp rs bms =>
    dsimp only [substGTySym, substGTy, substGAdtSpec, LLBCSharp.toSymbolicTy,
      LLBCSharp.Ty.hasBorrows] at hb
    simp only [LLBC.AdtSpec.hasBorrows_eq, LLBC.AdtSpec.regionArgs, LLBC.AdtSpec.typeArgs,
      Bool.or_eq_false_iff, Bool.not_eq_false', List.isEmpty_iff] at hb
    exact hb

mutual
private theorem llbcList_hasNoRegions_eq_allRegions_nil :
    ∀ (l : LLBC.TyList), llbcListHasNoRegions l = true → l.allRegions = []
  | .nil, _ => rfl
  | .cons τ₀ τs, h => by
    simp only [llbcListHasNoRegions, Bool.and_eq_true] at h
    simp [LLBC.TyList.allRegions, llbc_hasNoRegions_eq_allRegions_nil τ₀ h.1,
      llbcList_hasNoRegions_eq_allRegions_nil τs h.2]

private theorem llbcAdt_hasNoRegions_eq_allRegions_nil :
    ∀ (s : LLBC.AdtSpec), llbcAdtHasNoRegions s = true → s.allRegions = []
  | .mk _ args _ _ _ rs _, h => by
    simp only [llbcAdtHasNoRegions, Bool.and_eq_true, List.isEmpty_iff] at h
    simp [LLBC.AdtSpec.allRegions, h.1, llbcList_hasNoRegions_eq_allRegions_nil args h.2]

private theorem llbc_hasNoRegions_eq_allRegions_nil :
    ∀ (τ : LLBC.Ty), llbcHasNoRegions τ = true → τ.allRegions = []
  | .bool, _ | .int, _ | .unit, _ | .rawPtr _, _ => rfl
  | .pair τ₀ τ₁, h | .sum τ₀ τ₁, h => by
    simp only [llbcHasNoRegions, Bool.and_eq_true] at h
    simp [LLBC.Ty.allRegions, llbc_hasNoRegions_eq_allRegions_nil τ₀ h.1,
      llbc_hasNoRegions_eq_allRegions_nil τ₁ h.2]
  | .ref _ _, h | .refMut _ _, h => by simp [llbcHasNoRegions] at h
  | .unsafeCell τ₀, h => llbc_hasNoRegions_eq_allRegions_nil τ₀ h
  | .adt s, h => llbcAdt_hasNoRegions_eq_allRegions_nil s h
end

private theorem toSymbolicTy_allRegions_eq (τ : LLBC.Ty) :
    (LLBCSharp.toSymbolicTy τ).allRegions = τ.allRegions := by
  induction τ with
  | bool | int | unit | rawPtr _ => rfl
  | pair _ _ ih₀ ih₁ | sum _ _ ih₀ ih₁ =>
    simp [LLBCSharp.toSymbolicTy, LLBCSharp.Ty.allRegions, LLBC.Ty.allRegions, ih₀, ih₁]
  | ref _ _ ih | refMut _ _ ih =>
    simpa [LLBCSharp.toSymbolicTy, LLBCSharp.Ty.allRegions, LLBC.Ty.allRegions] using ih
  | unsafeCell _ ih =>
    simpa [LLBCSharp.toSymbolicTy, LLBCSharp.Ty.allRegions, LLBC.Ty.allRegions] using ih
  | adt _ => rfl

private theorem llbcSharp_hasNoRegions_eq_allRegions_nil (τ : LLBC.Ty)
    (h : (LLBCSharp.toSymbolicTy τ).hasNoRegions = true) :
    (LLBCSharp.toSymbolicTy τ).allRegions = [] := by
  have h1 : llbcHasNoRegions τ = true := by
    induction τ with
    | bool | int | unit => rfl
    | pair _ _ ih₀ ih₁ | sum _ _ ih₀ ih₁ =>
      simp only [LLBCSharp.toSymbolicTy, LLBCSharp.Ty.hasNoRegions, Bool.and_eq_true] at h
      simp [llbcHasNoRegions, ih₀ h.1, ih₁ h.2]
    | ref _ _ | refMut _ _ => simp [LLBCSharp.toSymbolicTy, LLBCSharp.Ty.hasNoRegions] at h
    | rawPtr _ ih | unsafeCell _ ih =>
      simp only [LLBCSharp.toSymbolicTy, LLBCSharp.Ty.hasNoRegions] at h
      exact ih h
    | adt s => exact h
  rw [toSymbolicTy_allRegions_eq]
  exact llbc_hasNoRegions_eq_allRegions_nil τ h1

mutual
private theorem allRegionsGen_list_mapRegion_empty {tps : List TyParamDecl}
    {fnRegs : List LLBC.RegionVar} {θ : TySubst}
    (hval : ValidTySubst tps fnRegs θ)
    (himp_uniq : ∀ tp ∈ tps, ∀ tp' ∈ tps, tp'.id ≠ tp.id →
      tp.implicitRegion.isSome → tp'.implicitRegion ≠ tp.implicitRegion) :
    ∀ (τs : GTyList), τs.noRawPtrRegionsStrictGen tps = true →
      (substGTyList θ τs).hasBorrows = false →
      ∀ r ∈ τs.allRegionsGen tps, mapRegion tps θ r = []
  | .nil, _, _, r, hr => by cases hr
  | .cons τ τs, hnr, hb, r, hr => by
    simp only [GTyList.noRawPtrRegionsStrictGen, Bool.and_eq_true] at hnr
    simp only [substGTyList, LLBC.TyList.hasBorrows, Bool.or_eq_false_iff] at hb
    simp only [GTyList.allRegionsGen, List.mem_append] at hr
    have hb₀ : (substGTySym θ τ).hasBorrows = false := by
      dsimp only [substGTySym]
      rw [toSymbolicTy_hasBorrows_eq]
      exact hb.1
    rcases hr with hr₀ | hr₁
    · exact allRegionsGen_mapRegion_empty hval himp_uniq τ hnr.1 hb₀ r hr₀
    · exact allRegionsGen_list_mapRegion_empty hval himp_uniq τs hnr.2 hb.2 r hr₁

private theorem allRegionsGen_adt_mapRegion_empty {tps : List TyParamDecl}
    {fnRegs : List LLBC.RegionVar} {θ : TySubst}
    (hval : ValidTySubst tps fnRegs θ)
    (himp_uniq : ∀ tp ∈ tps, ∀ tp' ∈ tps, tp'.id ≠ tp.id →
      tp.implicitRegion.isSome → tp'.implicitRegion ≠ tp.implicitRegion) :
    ∀ (s : GAdtSpec), s.noRawPtrRegionsStrictGen tps = true →
      (substGTySym θ (.adt s)).hasBorrows = false →
      ∀ r ∈ s.allRegionsGen tps, mapRegion tps θ r = []
  | .mk nm args szm1 m fr se sy cp rs bms, hnr, hb, r, hr => by
    obtain ⟨hrs, hargs⟩ := substGTySym_adt_hasBorrows_false hb
    dsimp only [GAdtSpec.noRawPtrRegionsStrictGen] at hnr
    simp only [GAdtSpec.allRegionsGen] at hr
    change r ∈ rs ++ args.allRegionsGen tps at hr
    have hrs' : rs = [] := hrs
    rw [hrs', List.nil_append] at hr
    exact allRegionsGen_list_mapRegion_empty hval himp_uniq args hnr hargs r hr

private theorem allRegionsGen_mapRegion_empty {tps : List TyParamDecl}
    {fnRegs : List LLBC.RegionVar} {θ : TySubst}
    (hval : ValidTySubst tps fnRegs θ)
    (himp_uniq : ∀ tp ∈ tps, ∀ tp' ∈ tps, tp'.id ≠ tp.id →
      tp.implicitRegion.isSome → tp'.implicitRegion ≠ tp.implicitRegion) :
    ∀ (τ : GTy), τ.noRawPtrRegionsStrictGen tps = true →
      (substGTySym θ τ).hasBorrows = false →
      ∀ r ∈ τ.allRegionsGen tps, mapRegion tps θ r = []
  | .bool, _, _, r, hr | .int, _, _, r, hr | .unit, _, _, r, hr | .rawPtr _, _, _, r, hr => by
    cases hr
  | .pair τ₀ τ₁, hnr, hb, r, hr | .sum τ₀ τ₁, hnr, hb, r, hr => by
    simp only [GTy.noRawPtrRegionsStrictGen, Bool.and_eq_true] at hnr
    simp only [substGTySym, substGTy, LLBCSharp.toSymbolicTy, LLBCSharp.Ty.hasBorrows,
      Bool.or_eq_false_iff] at hb
    simp only [GTy.allRegionsGen, List.mem_append] at hr
    rcases hr with hr₀ | hr₁
    · exact allRegionsGen_mapRegion_empty hval himp_uniq τ₀ hnr.1 hb.1 r hr₀
    · exact allRegionsGen_mapRegion_empty hval himp_uniq τ₁ hnr.2 hb.2 r hr₁
  | .ref _ _, _, hb, _, _ => by
    simp [substGTySym, substGTy, LLBCSharp.toSymbolicTy, LLBCSharp.Ty.hasBorrows] at hb
  | .refMut _ _, _, hb, _, _ => by
    simp [substGTySym, substGTy, LLBCSharp.toSymbolicTy, LLBCSharp.Ty.hasBorrows] at hb
  | .unsafeCell τ₀, hnr, hb, r, hr =>
    allRegionsGen_mapRegion_empty hval himp_uniq τ₀ hnr hb r hr
  | .adt s, hnr, hb, r, hr =>
    allRegionsGen_adt_mapRegion_empty hval himp_uniq s hnr hb r hr
  | .tvar α, _, hb, r, hr => by
    dsimp only [GTy.allRegionsGen] at hr
    cases hf : tps.find? (·.id == α) with
    | none => rw [hf] at hr; cases hr
    | some tp =>
      rw [hf] at hr
      have htp : tp ∈ tps := mem_of_find?_eq_some hf
      have hid : tp.id = α := beq_iff_eq.mp
        (pred_of_find?_eq_some (fun x : TyParamDecl => x.id == α) hf)
      cases hnb : tp.noBorrows with
      | true => simp only [hnb, ↓reduceIte] at hr; cases hr
      | false =>
        cases him : tp.implicitRegion with
        | none => simp only [hnb, Bool.false_eq_true, ↓reduceIte, him] at hr; cases hr
        | some r_tp =>
          simp only [hnb, Bool.false_eq_true, ↓reduceIte, him, List.mem_singleton] at hr
          subst hr
          rw [mapRegion_of_tp himp_uniq htp him]
          have hnr_c : (substGTySym θ (.tvar tp.id)).noRawPtrRegions = true := (hval tp htp).2.2.2.1
          have hb' : (substGTySym θ (.tvar tp.id)).hasBorrows = false := by simpa [hid] using hb
          have hnoreg := hasNoRegions_of_hasBorrows_false_of_noRawPtrRegions _ hb' hnr_c
          exact llbcSharp_hasNoRegions_eq_allRegions_nil (θ tp.id) hnoreg
end

private theorem gVal_substSymB_of_noSymB (σ_new σ_old : LLBCSharp.SymId) :
    ∀ (v : GVal), v.noSymB σ_old = true → v.substSymB σ_new σ_old = v := by
  intro v
  induction v with
  | lit _ | unit | bot _ | ignored _ | sym _ _ | loanMut _ _ | borrowShr _ _ | resBorrowMut _ _ =>
    intro _; rfl
  | symB σ τ =>
    intro hv
    simp only [GVal.noSymB, bne_iff_ne] at hv
    simp [GVal.substSymB, beq_false_of_ne hv]
  | borrowMut ℓ v ih =>
    intro hv; exact congrArg (GVal.borrowMut ℓ) (ih hv)
  | loanShr ℓ v ih =>
    intro hv; exact congrArg (GVal.loanShr ℓ) (ih hv)
  | pair v₀ v₁ ih₀ ih₁ =>
    intro hv
    simp only [GVal.noSymB, Bool.and_eq_true] at hv
    simp [GVal.substSymB, ih₀ hv.1, ih₁ hv.2]
  | left v τ₁ ih =>
    intro hv; exact congrArg (fun w => GVal.left w τ₁) (ih hv)
  | right τ₀ v ih =>
    intro hv; exact congrArg (GVal.right τ₀) (ih hv)

private theorem gVal_noSymB_of_not_containsSym (σ : LLBCSharp.SymId) :
    ∀ (v : GVal), v.containsSym σ = false → v.noSymB σ = true := by
  intro v
  induction v with
  | lit _ | unit | bot _ | ignored _ | sym _ _ | loanMut _ _ | borrowShr _ _ | resBorrowMut _ _ =>
    intro _; rfl
  | symB σ' _ =>
    intro h
    simp only [GVal.containsSym] at h
    have hne : σ' ≠ σ := fun heq => by subst heq; simp at h
    simp [GVal.noSymB, hne]
  | borrowMut _ v ih | loanShr _ v ih | left v _ ih | right _ v ih =>
    exact ih
  | pair v₀ v₁ ih₀ ih₁ =>
    intro h
    simp only [GVal.containsSym, Bool.or_eq_false_iff] at h
    simp [GVal.noSymB, ih₀ h.1, ih₁ h.2]

private theorem gAbsProj_substSymB_of_not_containsSym {σ_new σ_old : LLBCSharp.SymId} :
    ∀ {p : GAbsProj}, p.containsSym σ_old = false → p.substSymB σ_new σ_old = p
  | .projLoans σ τ R, h => by
    simp only [GAbsProj.containsSym] at h
    have hne : σ ≠ σ_old := fun heq => by subst heq; simp at h
    simp [GAbsProj.substSymB, beq_false_of_ne hne]
  | .projBorrows σ τ R, h => by
    simp only [GAbsProj.containsSym] at h
    have hne : σ ≠ σ_old := fun heq => by subst heq; simp at h
    simp [GAbsProj.substSymB, beq_false_of_ne hne]
  | .pendingProjLoans _ _ _, _ | .pendingProjBorrows _ _ _, _ => rfl

private theorem gAbsProj_substSymB_regions {σ_new σ_old : LLBCSharp.SymId} :
    ∀ p : GAbsProj, (p.substSymB σ_new σ_old).regions = p.regions
  | .projLoans _ _ _ | .projBorrows _ _ _ => by
    dsimp only [GAbsProj.substSymB]; split <;> rfl
  | .pendingProjLoans _ _ _ | .pendingProjBorrows _ _ _ => rfl

private theorem gAbsProj_substSymB_ty {σ_new σ_old : LLBCSharp.SymId} :
    ∀ p : GAbsProj, (p.substSymB σ_new σ_old).ty = p.ty
  | .projLoans _ _ _ | .projBorrows _ _ _ => by
    dsimp only [GAbsProj.substSymB]; split <;> rfl
  | .pendingProjLoans _ _ _ | .pendingProjBorrows _ _ _ => rfl

private theorem substGValWith_symB_of_hasBorrows_false (expandRefMut : Bool)
    (loanOf : LLBCSharp.SymId → LLBC.Loan) (θ : TySubst) (σ : LLBCSharp.SymId)
    (τ : GTy) (hb : (substGTySym θ τ).hasBorrows = false) :
    substGValWith expandRefMut loanOf θ (.symB σ τ) = .sym σ (substGTySym θ τ) := by
  dsimp only [substGValWith]
  cases expandRefMut
  · simp [hb]
  · simp only [↓reduceIte]
    cases hτ : substGTySym θ τ with
    | refMut _ _ => rw [hτ] at hb; simp [LLBCSharp.Ty.hasBorrows] at hb
    | bool | int | unit | rawPtr _ | pair _ _ | sum _ _ | ref _ _ | unsafeCell _ | adt _ =>
      rw [hτ] at hb
      simp [hb]

private theorem gVal_updateVal?_sym_of_substSymB (expandRefMut : Bool)
    (loanOf : LLBCSharp.SymId → LLBC.Loan) (θ : TySubst)
    (σ_new σ_old : LLBCSharp.SymId) (τ : GTy)
    (hb : (substGTySym θ τ).hasBorrows = false) :
    ∀ (vh : GHole) {v v_bot : GVal},
      GHole.lookupVal? v vh = some (.symB σ_old τ) →
      GHole.updateVal? v vh (.bot τ) = some v_bot →
      v_bot.containsSym σ_old = false →
      ∃ v_sym,
        GHole.updateVal? v vh (.sym σ_new τ) = some v_sym ∧
        substGValWith expandRefMut loanOf θ (v.substSymB σ_new σ_old) =
          substGValWith expandRefMut loanOf θ v_sym := by
  intro vh
  induction vh with
  | hole =>
    intro v _ hlook _ _
    simp only [GHole.lookupVal?, Option.some.injEq] at hlook
    subst hlook
    refine ⟨.sym σ_new τ, rfl, ?_⟩
    simp only [GVal.substSymB, beq_self_eq_true, ↓reduceIte]
    exact substGValWith_symB_of_hasBorrows_false expandRefMut loanOf θ σ_new τ hb
  | pairL vh _ ih =>
    intro v v_bot hlook hupd hns
    cases v with
    | pair v₀ v₁ =>
      dsimp only [GHole.lookupVal?] at hlook
      dsimp only [GHole.updateVal?, Option.map] at hupd
      cases hu : GHole.updateVal? v₀ vh (.bot τ) with
      | none => rw [hu] at hupd; cases hupd
      | some v₀_bot =>
        rw [hu] at hupd; cases hupd
        simp only [GVal.containsSym, Bool.or_eq_false_iff] at hns
        obtain ⟨v₀_sym, hv₀_upd, hv₀_eq⟩ := ih hlook hu hns.1
        have hno₁ := gVal_substSymB_of_noSymB σ_new σ_old v₁ (gVal_noSymB_of_not_containsSym σ_old v₁ hns.2)
        refine ⟨.pair v₀_sym v₁, ?_, ?_⟩
        · simp [GHole.updateVal?, hv₀_upd]
        · simp [GVal.substSymB, substGValWith, hv₀_eq, hno₁]
    | _ => simp [GHole.lookupVal?] at hlook
  | pairR _ vh ih =>
    intro v v_bot hlook hupd hns
    cases v with
    | pair v₀ v₁ =>
      dsimp only [GHole.lookupVal?] at hlook
      dsimp only [GHole.updateVal?, Option.map] at hupd
      cases hu : GHole.updateVal? v₁ vh (.bot τ) with
      | none => rw [hu] at hupd; cases hupd
      | some v₁_bot =>
        rw [hu] at hupd; cases hupd
        simp only [GVal.containsSym, Bool.or_eq_false_iff] at hns
        obtain ⟨v₁_sym, hv₁_upd, hv₁_eq⟩ := ih hlook hu hns.2
        have hno₀ := gVal_substSymB_of_noSymB σ_new σ_old v₀ (gVal_noSymB_of_not_containsSym σ_old v₀ hns.1)
        refine ⟨.pair v₀ v₁_sym, ?_, ?_⟩
        · simp [GHole.updateVal?, hv₁_upd]
        · simp [GVal.substSymB, substGValWith, hv₁_eq, hno₀]
    | _ => simp [GHole.lookupVal?] at hlook
  | sumLeft vh _ ih =>
    intro v v_bot hlook hupd hns
    cases v with
    | left w τ₁ =>
      dsimp only [GHole.lookupVal?] at hlook
      dsimp only [GHole.updateVal?, Option.map] at hupd
      cases hu : GHole.updateVal? w vh (.bot τ) with
      | none => rw [hu] at hupd; cases hupd
      | some w_bot =>
        rw [hu] at hupd; cases hupd
        simp only [GVal.containsSym] at hns
        obtain ⟨w_sym, hw_upd, hw_eq⟩ := ih hlook hu hns
        refine ⟨.left w_sym τ₁, ?_, ?_⟩
        · simp [GHole.updateVal?, hw_upd]
        · simp [GVal.substSymB, substGValWith, hw_eq]
    | _ => simp [GHole.lookupVal?] at hlook
  | sumRight _ vh ih =>
    intro v v_bot hlook hupd hns
    cases v with
    | right τ₀ w =>
      dsimp only [GHole.lookupVal?] at hlook
      dsimp only [GHole.updateVal?, Option.map] at hupd
      cases hu : GHole.updateVal? w vh (.bot τ) with
      | none => rw [hu] at hupd; cases hupd
      | some w_bot =>
        rw [hu] at hupd; cases hupd
        simp only [GVal.containsSym] at hns
        obtain ⟨w_sym, hw_upd, hw_eq⟩ := ih hlook hu hns
        refine ⟨.right τ₀ w_sym, ?_, ?_⟩
        · simp [GHole.updateVal?, hw_upd]
        · simp [GVal.substSymB, substGValWith, hw_eq]
    | _ => simp [GHole.lookupVal?] at hlook
  | borrowMut _ vh ih =>
    intro v v_bot hlook hupd hns
    cases v with
    | borrowMut ℓ w =>
      dsimp only [GHole.lookupVal?] at hlook
      dsimp only [GHole.updateVal?, Option.map] at hupd
      cases hu : GHole.updateVal? w vh (.bot τ) with
      | none => rw [hu] at hupd; cases hupd
      | some w_bot =>
        rw [hu] at hupd; cases hupd
        simp only [GVal.containsSym] at hns
        obtain ⟨w_sym, hw_upd, hw_eq⟩ := ih hlook hu hns
        refine ⟨.borrowMut ℓ w_sym, ?_, ?_⟩
        · simp [GHole.updateVal?, hw_upd]
        · simp [GVal.substSymB, substGValWith, hw_eq]
    | _ => simp [GHole.lookupVal?] at hlook
  | loanShr _ vh ih =>
    intro v v_bot hlook hupd hns
    cases v with
    | loanShr ℓ w =>
      dsimp only [GHole.lookupVal?] at hlook
      dsimp only [GHole.updateVal?, Option.map] at hupd
      cases hu : GHole.updateVal? w vh (.bot τ) with
      | none => rw [hu] at hupd; cases hupd
      | some w_bot =>
        rw [hu] at hupd; cases hupd
        simp only [GVal.containsSym] at hns
        obtain ⟨w_sym, hw_upd, hw_eq⟩ := ih hlook hu hns
        refine ⟨.loanShr ℓ w_sym, ?_, ?_⟩
        · simp [GHole.updateVal?, hw_upd]
        · simp [GVal.substSymB, substGValWith, hw_eq]
    | _ => simp [GHole.lookupVal?] at hlook
  | inVar _ _ | inAbs _ _ _ =>
    intro _ _ hlook; simp [GHole.lookupVal?] at hlook

private theorem symBorrowsValidFor_of_noSymB (expandRefMut : Bool) (θ : TySubst)
    (σ_old : LLBCSharp.SymId) :
    ∀ (v : GVal), v.noSymB σ_old = true → v.symBorrowsValidFor expandRefMut θ σ_old = true := by
  intro v
  induction v with
  | lit _ | unit | bot _ | ignored _ | sym _ _ | loanMut _ _ | borrowShr _ _ | resBorrowMut _ _ =>
    intro _; rfl
  | symB σ _ =>
    intro hv
    simp only [GVal.noSymB, bne_iff_ne] at hv
    simp [GVal.symBorrowsValidFor, beq_false_of_ne hv]
  | borrowMut _ v ih | loanShr _ v ih | left v _ ih | right _ v ih =>
    exact ih
  | pair v₀ v₁ ih₀ ih₁ =>
    intro hv
    simp only [GVal.noSymB, Bool.and_eq_true] at hv
    simp [GVal.symBorrowsValidFor, ih₀ hv.1, ih₁ hv.2]

private theorem symBorrowsValidFor_of_valHole (expandRefMut : Bool) (θ : TySubst)
    (σ_old : LLBCSharp.SymId) (τ : GTy)
    (hkeep : (if expandRefMut then
        match substGTySym θ τ with
        | .refMut _ τ_in => τ_in.hasBorrows
        | _ => (substGTySym θ τ).hasBorrows
      else (substGTySym θ τ).hasBorrows) = true) :
    ∀ (vh : GHole) {v v_bot : GVal},
      GHole.lookupVal? v vh = some (.symB σ_old τ) →
      GHole.updateVal? v vh (.bot τ) = some v_bot →
      v_bot.containsSym σ_old = false →
      v.symBorrowsValidFor expandRefMut θ σ_old = true := by
  intro vh
  induction vh with
  | hole =>
    intro v _ hlook _ _
    simp only [GHole.lookupVal?, Option.some.injEq] at hlook
    subst hlook
    simp only [GVal.symBorrowsValidFor, beq_self_eq_true, ↓reduceIte]
    exact hkeep
  | pairL vh _ ih =>
    intro v v_bot hlook hupd hns
    cases v with
    | pair v₀ v₁ =>
      dsimp only [GHole.lookupVal?] at hlook
      dsimp only [GHole.updateVal?, Option.map] at hupd
      cases hu : GHole.updateVal? v₀ vh (.bot τ) with
      | none => rw [hu] at hupd; cases hupd
      | some v₀_bot =>
        rw [hu] at hupd; cases hupd
        simp only [GVal.containsSym, Bool.or_eq_false_iff] at hns
        have h1 := ih hlook hu hns.1
        have h2 := symBorrowsValidFor_of_noSymB expandRefMut θ σ_old v₁
          (gVal_noSymB_of_not_containsSym σ_old v₁ hns.2)
        simp [GVal.symBorrowsValidFor, h1, h2]
    | _ => simp [GHole.lookupVal?] at hlook
  | pairR _ vh ih =>
    intro v v_bot hlook hupd hns
    cases v with
    | pair v₀ v₁ =>
      dsimp only [GHole.lookupVal?] at hlook
      dsimp only [GHole.updateVal?, Option.map] at hupd
      cases hu : GHole.updateVal? v₁ vh (.bot τ) with
      | none => rw [hu] at hupd; cases hupd
      | some v₁_bot =>
        rw [hu] at hupd; cases hupd
        simp only [GVal.containsSym, Bool.or_eq_false_iff] at hns
        have h1 := symBorrowsValidFor_of_noSymB expandRefMut θ σ_old v₀
          (gVal_noSymB_of_not_containsSym σ_old v₀ hns.1)
        have h2 := ih hlook hu hns.2
        simp [GVal.symBorrowsValidFor, h1, h2]
    | _ => simp [GHole.lookupVal?] at hlook
  | sumLeft vh _ ih =>
    intro v v_bot hlook hupd hns
    cases v with
    | left w _ =>
      simp only [GHole.lookupVal?] at hlook
      dsimp only [GHole.updateVal?, Option.map] at hupd
      cases hu : GHole.updateVal? w vh (.bot τ) with
      | none => rw [hu] at hupd; cases hupd
      | some w_bot =>
        rw [hu] at hupd; cases hupd
        simp only [GVal.containsSym] at hns
        exact ih (v := w) hlook hu hns
    | _ => simp [GHole.lookupVal?] at hlook
  | sumRight _ vh ih =>
    intro v v_bot hlook hupd hns
    cases v with
    | right _ w =>
      simp only [GHole.lookupVal?] at hlook
      dsimp only [GHole.updateVal?, Option.map] at hupd
      cases hu : GHole.updateVal? w vh (.bot τ) with
      | none => rw [hu] at hupd; cases hupd
      | some w_bot =>
        rw [hu] at hupd; cases hupd
        simp only [GVal.containsSym] at hns
        exact ih (v := w) hlook hu hns
    | _ => simp [GHole.lookupVal?] at hlook
  | borrowMut _ vh ih =>
    intro v v_bot hlook hupd hns
    cases v with
    | borrowMut _ w =>
      simp only [GHole.lookupVal?] at hlook
      dsimp only [GHole.updateVal?, Option.map] at hupd
      cases hu : GHole.updateVal? w vh (.bot τ) with
      | none => rw [hu] at hupd; cases hupd
      | some w_bot =>
        rw [hu] at hupd; cases hupd
        simp only [GVal.containsSym] at hns
        exact ih (v := w) hlook hu hns
    | _ => simp [GHole.lookupVal?] at hlook
  | loanShr _ vh ih =>
    intro v v_bot hlook hupd hns
    cases v with
    | loanShr _ w =>
      simp only [GHole.lookupVal?] at hlook
      dsimp only [GHole.updateVal?, Option.map] at hupd
      cases hu : GHole.updateVal? w vh (.bot τ) with
      | none => rw [hu] at hupd; cases hupd
      | some w_bot =>
        rw [hu] at hupd; cases hupd
        simp only [GVal.containsSym] at hns
        exact ih (v := w) hlook hu hns
    | _ => simp [GHole.lookupVal?] at hlook
  | inVar _ _ | inAbs _ _ _ =>
    intro _ _ hlook; simp [GHole.lookupVal?] at hlook

private theorem substGStateWith_pushAbs (expandRefMut : Bool) (loanOf : LLBCSharp.SymId → LLBC.Loan)
    (tps : List TyParamDecl) (θ : TySubst) (Ω : GState) (A : GRegionAbs)
    (hnoWaiter : ∀ B ∈ Ω.abs, A.absId ∉ B.waitsOn)
    (hnoChild : ∀ B ∈ Ω.abs, A.absId ∉ B.edgeOutIds) :
    let keptIds₀ := (Ω.abs.filter (fun B => !B.isErased tps θ)).map GRegionAbs.absId
    let keptIds₁ := keptIds₀ ++ (if A.isErased tps θ then [] else [A.absId])
    substGStateWith expandRefMut loanOf tps θ (Ω.pushAbs A) =
      match substGRegionAbsWith? expandRefMut loanOf tps θ keptIds₁ A with
      | some Ac => (substGStateWith expandRefMut loanOf tps θ Ω).pushAbs Ac
      | none => substGStateWith expandRefMut loanOf tps θ Ω := by
  intro keptIds₀ keptIds₁
  have hkept :
      ((Ω.abs ++ [A]).filter (fun B => !B.isErased tps θ)).map GRegionAbs.absId = keptIds₁ := by
    simp only [List.filter_append, List.map_append, keptIds₁, keptIds₀]
    cases her : A.isErased tps θ <;> simp [her]
  have hmap_eq :
      Ω.abs.filterMap (substGRegionAbsWith? expandRefMut loanOf tps θ keptIds₁) =
        Ω.abs.filterMap (substGRegionAbsWith? expandRefMut loanOf tps θ keptIds₀) := by
    refine list_filterMap_congr Ω.abs _ _ fun B hB => ?_
    dsimp only [substGRegionAbsWith?]
    split
    · rfl
    · congr 2
      · refine list_filter_congr B.waitsOn _ _ fun w hw => ?_
        have hne : w ≠ A.absId := fun heq => by subst heq; exact hnoWaiter B hB hw
        cases her : A.isErased tps θ <;> simp [keptIds₁, her, hne]
      · congr 1
        refine list_filter_congr B.edgeOutIds _ _ fun w hw => ?_
        have hne : w ≠ A.absId := fun heq => by subst heq; exact hnoChild B hB hw
        cases her : A.isErased tps θ <;> simp [keptIds₁, her, hne]
  cases Ω with | mk env abs nextLoan nextSym nextAbs =>
  dsimp only [substGStateWith, GState.pushAbs] at hkept hmap_eq ⊢
  rw [hkept, List.filterMap_append, hmap_eq]
  simp only [List.filterMap_cons, List.filterMap_nil]
  cases hsub : substGRegionAbsWith? expandRefMut loanOf tps θ keptIds₁ A <;>
    simp [LLBCSharp.State.pushAbs, keptIds₀]

private theorem substGStateWith_pushAbsList (expandRefMut : Bool)
    (loanOf : LLBCSharp.SymId → LLBC.Loan) (tps : List TyParamDecl) (θ : TySubst) :
    ∀ (As : List GRegionAbs) (Ω : GState),
      (∀ A ∈ As, ∀ B ∈ Ω.abs, A.absId ∉ B.waitsOn ∧ A.absId ∉ B.edgeOutIds) →
      (∀ A ∈ As, A.waitsOn = [] ∧ A.edgeOutIds = []) →
      (As.map GRegionAbs.absId).Nodup →
      let keptIds := (Ω.abs.filter (fun B => !B.isErased tps θ)).map GRegionAbs.absId
      substGStateWith expandRefMut loanOf tps θ (Ω.pushAbsList As) =
        (substGStateWith expandRefMut loanOf tps θ Ω).pushAbsList
          (As.filterMap (substGRegionAbsWith? expandRefMut loanOf tps θ keptIds)) := by
  intro As
  induction As with
  | nil =>
    intro Ω _ _ _
    simp [GState.pushAbsList, LLBCSharp.State.pushAbsList]
  | cons A As ih =>
    intro Ω hno hwe hnd keptIds
    simp only [List.map_cons, List.nodup_cons] at hnd
    have hnoA := hno A List.mem_cons_self
    have hpush := substGStateWith_pushAbs expandRefMut loanOf tps θ Ω A
      (fun B hB => (hnoA B hB).1) (fun B hB => (hnoA B hB).2)
    have hpush_list : Ω.pushAbsList (A :: As) = (Ω.pushAbs A).pushAbsList As := by
      simp [GState.pushAbsList, GState.pushAbs]
    rw [hpush_list]
    have hno' : ∀ A' ∈ As, ∀ B ∈ (Ω.pushAbs A).abs, A'.absId ∉ B.waitsOn ∧ A'.absId ∉ B.edgeOutIds := by
      intro A' hA' B hB
      simp only [GState.pushAbs, List.mem_append, List.mem_singleton] at hB
      rcases hB with hB | hBA
      · exact hno A' (List.mem_cons_of_mem A hA') B hB
      · have hweA := hwe A List.mem_cons_self
        rw [hBA]; simp [hweA.1, hweA.2]
    have ih' := ih (Ω.pushAbs A) hno' (fun A' hA' => hwe A' (List.mem_cons_of_mem A hA')) hnd.2
    rw [ih', hpush]
    have hweA := hwe A List.mem_cons_self
    have hsub_eq :
        substGRegionAbsWith? expandRefMut loanOf tps θ
          (((Ω.abs.filter (fun B => !B.isErased tps θ)).map GRegionAbs.absId) ++
            if A.isErased tps θ then [] else [A.absId]) A =
          substGRegionAbsWith? expandRefMut loanOf tps θ keptIds A := by
      dsimp only [substGRegionAbsWith?, keptIds]
      split <;> simp [hweA.1, hweA.2]
    have hrest_eq :
        As.filterMap (substGRegionAbsWith? expandRefMut loanOf tps θ
          (((Ω.pushAbs A).abs.filter (fun B => !B.isErased tps θ)).map GRegionAbs.absId)) =
          As.filterMap (substGRegionAbsWith? expandRefMut loanOf tps θ keptIds) := by
      refine list_filterMap_congr As _ _ fun A' hA' => ?_
      have hwe' := hwe A' (List.mem_cons_of_mem A hA')
      dsimp only [substGRegionAbsWith?]
      split <;> simp [hwe'.1, hwe'.2]
    rw [hsub_eq, hrest_eq]
    simp only [List.filterMap_cons]
    cases substGRegionAbsWith? expandRefMut loanOf tps θ keptIds A <;>
      simp [LLBCSharp.State.pushAbsList, LLBCSharp.State.pushAbs]

private theorem substGStateWith_updateAbsNoPureShr (expandRefMut : Bool)
    (loanOf : LLBCSharp.SymId → LLBC.Loan) (tps : List TyParamDecl) (θ : TySubst)
    {Ω : GState} {aid : LLBCSharp.AbsId} {A : GRegionAbs} {b : Bool}
    (hA : Ω.lookupAbs? aid = some A) (huniq : Ω.UniqueAbsAt aid)
    (hner : A.isErased tps θ = false) :
    substGStateWith expandRefMut loanOf tps θ (Ω.updateAbsNoPureShr aid b) =
      (substGStateWith expandRefMut loanOf tps θ Ω).updateAbsNoPureShr aid b := by
  have hkept :
      (((Ω.updateAbsNoPureShr aid b).abs.filter (fun B => !B.isErased tps θ)).map GRegionAbs.absId) =
        ((Ω.abs.filter (fun B => !B.isErased tps θ)).map GRegionAbs.absId) := by
    dsimp only [GState.updateAbsNoPureShr]
    induction Ω.abs with
    | nil => rfl
    | cons B Bs ih =>
      simp only [List.map_cons]
      by_cases h : B.absId == aid
      · have her : ({ B with noPureShr := b } : GRegionAbs).isErased tps θ = B.isErased tps θ := rfl
        simp only [h, ↓reduceIte, List.filter_cons, her]
        cases !B.isErased tps θ <;> simp only [Bool.false_eq_true, ↓reduceIte, List.map_cons, ih]
      · simp only [h, Bool.false_eq_true, ↓reduceIte, List.filter_cons]
        cases !B.isErased tps θ <;> simp only [Bool.false_eq_true, ↓reduceIte, List.map_cons, ih]
  cases Ω with | mk env abs nextLoan nextSym nextAbs =>
  dsimp only [substGStateWith, GState.updateAbsNoPureShr, LLBCSharp.State.updateAbsNoPureShr] at hkept ⊢
  congr 1
  rw [hkept]; clear hkept
  generalize ((abs.filter (fun B => !B.isErased tps θ)).map GRegionAbs.absId) = keptIds'
  dsimp only [GState.lookupAbs?, GState.UniqueAbsAt] at hA huniq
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
        have hlen : ((B :: Bs).filter (fun X => X.absId == aid)).length ≤ 1 := huniq
        rw [← hEq_aid] at hlen
        have hC' : (C.absId == B.absId) = true := beq_iff_eq.mpr hEq
        simp only [List.filter_cons, beq_self_eq_true, ↓reduceIte, List.length_cons] at hlen
        have hpos : 0 < (Bs.filter (fun X => X.absId == B.absId)).length :=
          List.length_pos_of_mem (List.mem_filter.mpr ⟨hC, hC'⟩)
        omega
      have htail1 :
          (Bs.map fun C => if (C.absId == aid) = true then { C with noPureShr := b } else C) = Bs :=
        list_map_eq_self Bs fun C hC => by
          have hne : (C.absId == aid) = false := beq_false_of_ne (by rw [← hEq_aid]; exact huniq' C hC)
          simp [hne]
      have htail2 :
          (Bs.filterMap (substGRegionAbsWith? expandRefMut loanOf tps θ keptIds')).map
            (fun Bc => if (Bc.absId == aid) = true then { Bc with noPureShr := b } else Bc) =
            Bs.filterMap (substGRegionAbsWith? expandRefMut loanOf tps θ keptIds') :=
        list_map_eq_self _ fun Bc hBc => by
          rw [List.mem_filterMap] at hBc
          obtain ⟨C, hC, hsubC⟩ := hBc
          have hid : Bc.absId = C.absId := by
            dsimp only [substGRegionAbsWith?] at hsubC; split at hsubC <;> cases hsubC; rfl
          have hne : (Bc.absId == aid) = false :=
            beq_false_of_ne (by rw [hid, ← hEq_aid]; exact huniq' C hC)
          simp [hne]
      have her1 : ({ B with noPureShr := b } : GRegionAbs).isErased tps θ = false := by
        simpa [GRegionAbs.isErased] using hner
      simp only [h, ↓reduceIte, htail1]
      dsimp only [substGRegionAbsWith?]
      simp only [hner, her1, Bool.false_eq_true, ↓reduceIte, List.map_cons,
        h, htail2]
    · have hbf : (B.absId == aid) = false := Bool.eq_false_iff.mpr h
      simp only [hbf, Bool.false_eq_true, ↓reduceIte] at hA ⊢
      have huniqBs : (Bs.filter (fun C => C.absId == aid)).length ≤ 1 := by
        simpa [List.filter_cons, hbf] using huniq
      have ih' := ih hA huniqBs
      cases hsubB : substGRegionAbsWith? expandRefMut loanOf tps θ keptIds' B with
      | none => exact ih'
      | some Bc =>
        have hid : Bc.absId = B.absId := by
          dsimp only [substGRegionAbsWith?] at hsubB; split at hsubB <;> cases hsubB; rfl
        simp only [List.map_cons, hid, hbf, Bool.false_eq_true, ↓reduceIte]
        exact congrArg (_ :: ·) ih'

private theorem substGStateWith_updateAbsNoPureShr_of_erased (expandRefMut : Bool)
    (loanOf : LLBCSharp.SymId → LLBC.Loan) (tps : List TyParamDecl) (θ : TySubst)
    {Ω : GState} {aid : LLBCSharp.AbsId} {A : GRegionAbs} {b : Bool}
    (hA : Ω.lookupAbs? aid = some A) (huniq : Ω.UniqueAbsAt aid)
    (her : A.isErased tps θ = true) :
    substGStateWith expandRefMut loanOf tps θ (Ω.updateAbsNoPureShr aid b) =
      substGStateWith expandRefMut loanOf tps θ Ω := by
  have hkept :
      (((Ω.updateAbsNoPureShr aid b).abs.filter (fun B => !B.isErased tps θ)).map GRegionAbs.absId) =
        ((Ω.abs.filter (fun B => !B.isErased tps θ)).map GRegionAbs.absId) := by
    dsimp only [GState.updateAbsNoPureShr]
    induction Ω.abs with
    | nil => rfl
    | cons B Bs ih =>
      simp only [List.map_cons]
      by_cases h : B.absId == aid
      · have her' : ({ B with noPureShr := b } : GRegionAbs).isErased tps θ = B.isErased tps θ := rfl
        simp only [h, ↓reduceIte, List.filter_cons, her']
        cases !B.isErased tps θ <;> simp only [Bool.false_eq_true, ↓reduceIte, List.map_cons, ih]
      · simp only [h, Bool.false_eq_true, ↓reduceIte, List.filter_cons]
        cases !B.isErased tps θ <;> simp only [Bool.false_eq_true, ↓reduceIte, List.map_cons, ih]
  cases Ω with | mk env abs nextLoan nextSym nextAbs =>
  dsimp only [substGStateWith, GState.updateAbsNoPureShr] at hkept ⊢
  congr 1
  rw [hkept]; clear hkept
  generalize ((abs.filter (fun B => !B.isErased tps θ)).map GRegionAbs.absId) = keptIds'
  dsimp only [GState.lookupAbs?, GState.UniqueAbsAt] at hA huniq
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
        have hlen : ((B :: Bs).filter (fun X => X.absId == aid)).length ≤ 1 := huniq
        rw [← hEq_aid] at hlen
        have hC' : (C.absId == B.absId) = true := beq_iff_eq.mpr hEq
        simp only [List.filter_cons, beq_self_eq_true, ↓reduceIte, List.length_cons] at hlen
        have hpos : 0 < (Bs.filter (fun X => X.absId == B.absId)).length :=
          List.length_pos_of_mem (List.mem_filter.mpr ⟨hC, hC'⟩)
        omega
      have htail :
          (Bs.map fun C => if (C.absId == aid) = true then { C with noPureShr := b } else C) = Bs :=
        list_map_eq_self Bs fun C hC => by
          have hne : (C.absId == aid) = false := beq_false_of_ne (by rw [← hEq_aid]; exact huniq' C hC)
          simp [hne]
      have her1 : ({ B with noPureShr := b } : GRegionAbs).isErased tps θ = true := by
        simpa [GRegionAbs.isErased] using her
      simp only [h, ↓reduceIte, htail]
      simp [substGRegionAbsWith?, her, her1]
    · have hbf : (B.absId == aid) = false := Bool.eq_false_iff.mpr h
      simp only [hbf, Bool.false_eq_true, ↓reduceIte] at hA ⊢
      have huniqBs : (Bs.filter (fun C => C.absId == aid)).length ≤ 1 := by
        simpa [List.filter_cons, hbf] using huniq
      rw [ih hA huniqBs]

private theorem substGStateWith_updateAbsProjs_of_not_erased (expandRefMut : Bool)
    (loanOf : LLBCSharp.SymId → LLBC.Loan) (tps : List TyParamDecl) (θ : TySubst)
    {Ω : GState} {aid : LLBCSharp.AbsId} {A : GRegionAbs} {projs' : List GAbsProj}
    (hA : Ω.lookupAbs? aid = some A) (huniq : Ω.UniqueAbsAt aid)
    (hner : A.isErased tps θ = false)
    (hnoExtra : expandRefMut = true → ∀ p ∈ projs', match p with
      | .projBorrows _ τ R | .projLoans _ τ R =>
        let R' := R.flatMap (mapRegion tps θ)
        match substGTySym θ τ with
        | .refMut _ τ_in => R'.isEmpty || τ_in.hasBorrows
        | _ => true
      | _ => true)
    (hnoExtraA : expandRefMut = true → ∀ p ∈ A.projs, match p with
      | .projBorrows _ τ R | .projLoans _ τ R =>
        let R' := R.flatMap (mapRegion tps θ)
        match substGTySym θ τ with
        | .refMut _ τ_in => R'.isEmpty || τ_in.hasBorrows
        | _ => true
      | _ => true) :
    substGStateWith expandRefMut loanOf tps θ (Ω.updateAbsProjs aid projs') =
      (substGStateWith expandRefMut loanOf tps θ Ω).updateAbsProjs aid
        (projs'.filterMap (substGAbsProj? tps θ)) := by
  have hkept :
      (((Ω.updateAbsProjs aid projs').abs.filter (fun B => !B.isErased tps θ)).map GRegionAbs.absId) =
        ((Ω.abs.filter (fun B => !B.isErased tps θ)).map GRegionAbs.absId) := by
    dsimp only [GState.updateAbsProjs]
    induction Ω.abs with
    | nil => rfl
    | cons B Bs ih =>
      simp only [List.map_cons]
      by_cases h : B.absId == aid
      · have her' : ({ B with projs := projs' } : GRegionAbs).isErased tps θ = B.isErased tps θ := rfl
        simp only [h, ↓reduceIte, List.filter_cons, her']
        cases !B.isErased tps θ <;> simp only [Bool.false_eq_true, ↓reduceIte, List.map_cons, ih]
      · simp only [h, Bool.false_eq_true, ↓reduceIte, List.filter_cons]
        cases !B.isErased tps θ <;> simp only [Bool.false_eq_true, ↓reduceIte, List.map_cons, ih]
  have extraVals_nil : ∀ (ps : List GAbsProj),
      (expandRefMut = true → ∀ p ∈ ps, match p with
        | .projBorrows _ τ R | .projLoans _ τ R =>
          let R' := R.flatMap (mapRegion tps θ)
          match substGTySym θ τ with
          | .refMut _ τ_in => R'.isEmpty || τ_in.hasBorrows
          | _ => true
        | _ => true) →
      (if expandRefMut then
        ps.filterMap fun
          | .projBorrows σ τ R =>
            match substGTySym θ τ with
            | .refMut _ τ_in =>
              if !(R.flatMap (mapRegion tps θ)).isEmpty && !τ_in.hasBorrows then
                some (LLBCSharp.Val.borrowMut (loanOf σ) (.ignored τ_in))
              else none
            | _ => none
          | .projLoans σ τ R =>
            match substGTySym θ τ with
            | .refMut _ τ_in =>
              if !(R.flatMap (mapRegion tps θ)).isEmpty && !τ_in.hasBorrows then
                some (LLBCSharp.Val.loanMut (loanOf σ) τ_in)
              else none
            | _ => none
          | _ => none
       else []) = [] := by
    intro ps hps
    cases he : expandRefMut
    · rfl
    · simp only [↓reduceIte, List.eq_nil_iff_forall_not_mem, List.mem_filterMap]
      intro v ⟨p, hp, hvp⟩
      have hp' := hps he p hp
      cases p with
      | projBorrows σ τ R | projLoans σ τ R =>
        dsimp only [] at hvp hp'
        cases hτ : substGTySym θ τ with
        | refMut _ τ_in =>
          simp only [hτ] at hvp hp'
          cases hr : (R.flatMap (mapRegion tps θ)).isEmpty <;>
            cases hb : τ_in.hasBorrows <;> simp [hr, hb] at hvp hp'
        | _ => simp [hτ] at hvp
      | pendingProjLoans _ _ _ | pendingProjBorrows _ _ _ => cases hvp
  have mappedProjs_eq : ∀ (ps : List GAbsProj),
      (expandRefMut = true → ∀ p ∈ ps, match p with
        | .projBorrows _ τ R | .projLoans _ τ R =>
          let R' := R.flatMap (mapRegion tps θ)
          match substGTySym θ τ with
          | .refMut _ τ_in => R'.isEmpty || τ_in.hasBorrows
          | _ => true
        | _ => true) →
      (if expandRefMut then
        ps.filterMap fun p =>
          match p with
          | .projBorrows _ τ R =>
            match substGTySym θ τ with
            | .refMut _ τ_in =>
              if !(R.flatMap (mapRegion tps θ)).isEmpty && !τ_in.hasBorrows then none else substGAbsProj? tps θ p
            | _ => substGAbsProj? tps θ p
          | .projLoans _ τ R =>
            match substGTySym θ τ with
            | .refMut _ τ_in =>
              if !(R.flatMap (mapRegion tps θ)).isEmpty && !τ_in.hasBorrows then none else substGAbsProj? tps θ p
            | _ => substGAbsProj? tps θ p
          | _ => substGAbsProj? tps θ p
       else ps.filterMap (substGAbsProj? tps θ)) =
      ps.filterMap (substGAbsProj? tps θ) := by
    intro ps hps
    cases he : expandRefMut
    · rfl
    · simp only [↓reduceIte]
      refine list_filterMap_congr ps _ _ fun p hp => ?_
      have hp' := hps he p hp
      cases p with
      | projBorrows _ τ R | projLoans _ τ R =>
        dsimp only [] at hp' ⊢
        cases hτ : substGTySym θ τ with
        | refMut _ τ_in =>
          simp only [hτ] at hp' ⊢
          cases hr : (R.flatMap (mapRegion tps θ)).isEmpty <;>
            cases hb : τ_in.hasBorrows <;> simp [hr, hb] at hp' ⊢
        | _ => rfl
      | pendingProjLoans _ _ _ | pendingProjBorrows _ _ _ => rfl
  cases Ω with | mk env abs nextLoan nextSym nextAbs =>
  dsimp only [substGStateWith, GState.updateAbsProjs, LLBCSharp.State.updateAbsProjs] at hkept ⊢
  congr 1
  rw [hkept]; clear hkept
  generalize ((abs.filter (fun B => !B.isErased tps θ)).map GRegionAbs.absId) = keptIds'
  dsimp only [GState.lookupAbs?, GState.UniqueAbsAt] at hA huniq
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
        have hlen : ((B :: Bs).filter (fun X => X.absId == aid)).length ≤ 1 := huniq
        rw [← hEq_aid] at hlen
        have hC' : (C.absId == B.absId) = true := beq_iff_eq.mpr hEq
        simp only [List.filter_cons, beq_self_eq_true, ↓reduceIte, List.length_cons] at hlen
        have hpos : 0 < (Bs.filter (fun X => X.absId == B.absId)).length :=
          List.length_pos_of_mem (List.mem_filter.mpr ⟨hC, hC'⟩)
        omega
      have htail1 :
          (Bs.map fun C => if (C.absId == aid) = true then { C with projs := projs' } else C) = Bs :=
        list_map_eq_self Bs fun C hC => by
          have hne : (C.absId == aid) = false := beq_false_of_ne (by rw [← hEq_aid]; exact huniq' C hC)
          simp [hne]
      have htail2 :
          (Bs.filterMap (substGRegionAbsWith? expandRefMut loanOf tps θ keptIds')).map
            (fun Bc => if (Bc.absId == aid) = true then
              { Bc with projs := projs'.filterMap (substGAbsProj? tps θ) } else Bc) =
            Bs.filterMap (substGRegionAbsWith? expandRefMut loanOf tps θ keptIds') :=
        list_map_eq_self _ fun Bc hBc => by
          rw [List.mem_filterMap] at hBc
          obtain ⟨C, hC, hsubC⟩ := hBc
          have hid : Bc.absId = C.absId := by
            dsimp only [substGRegionAbsWith?] at hsubC; split at hsubC <;> cases hsubC; rfl
          have hne : (Bc.absId == aid) = false :=
            beq_false_of_ne (by rw [hid, ← hEq_aid]; exact huniq' C hC)
          simp [hne]
      have her1 : ({ B with projs := projs' } : GRegionAbs).isErased tps θ = false := by
        simpa [GRegionAbs.isErased] using hner
      simp only [h, ↓reduceIte, htail1]
      dsimp only [substGRegionAbsWith?]
      simp only [hner, her1, Bool.false_eq_true, ↓reduceIte, List.map_cons, h, htail2]
      congr 3
      · exact (extraVals_nil _ hnoExtra).trans (extraVals_nil _ hnoExtraA).symm
      · exact mappedProjs_eq _ hnoExtra
    · have hbf : (B.absId == aid) = false := Bool.eq_false_iff.mpr h
      simp only [hbf, Bool.false_eq_true, ↓reduceIte] at hA ⊢
      have huniqBs : (Bs.filter (fun C => C.absId == aid)).length ≤ 1 := by
        simpa [List.filter_cons, hbf] using huniq
      have ih' := ih hA huniqBs
      cases hsubB : substGRegionAbsWith? expandRefMut loanOf tps θ keptIds' B with
      | none => exact ih'
      | some Bc =>
        have hid : Bc.absId = B.absId := by
          dsimp only [substGRegionAbsWith?] at hsubB; split at hsubB <;> cases hsubB; rfl
        simp only [List.map_cons, hid, hbf, Bool.false_eq_true, ↓reduceIte]
        exact congrArg (_ :: ·) ih'

def absPermProjsExpandVals (loanOf : LLBCSharp.SymId → LLBC.Loan)
    (tps : List TyParamDecl) (θ : TySubst) (ps : List GAbsProj) : List LLBCSharp.Val :=
  ps.filterMap fun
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

def absPermProjsExpandProjs (tps : List TyParamDecl) (θ : TySubst)
    (ps : List GAbsProj) : List LLBCSharp.AbsProj :=
  ps.filterMap fun p =>
    match p with
    | .projBorrows _ τ R =>
      let R' := R.flatMap (mapRegion tps θ)
      match substGTySym θ τ with
      | .refMut _ τ_in =>
        if !R'.isEmpty && !τ_in.hasBorrows then none else substGAbsProj? tps θ p
      | _ => substGAbsProj? tps θ p
    | .projLoans _ τ R =>
      let R' := R.flatMap (mapRegion tps θ)
      match substGTySym θ τ with
      | .refMut _ τ_in =>
        if !R'.isEmpty && !τ_in.hasBorrows then none else substGAbsProj? tps θ p
      | _ => substGAbsProj? tps θ p
    | _ => substGAbsProj? tps θ p

private theorem substGStateWith_updateAbsProjs_of_not_erased_expand
    (loanOf : LLBCSharp.SymId → LLBC.Loan) (tps : List TyParamDecl) (θ : TySubst)
    {Ω : GState} {aid : LLBCSharp.AbsId} {A : GRegionAbs} {projs' : List GAbsProj}
    (hA : Ω.lookupAbs? aid = some A) (huniq : Ω.UniqueAbsAt aid)
    (hner : A.isErased tps θ = false) :
    substGStateWith true loanOf tps θ (Ω.updateAbsProjs aid projs') =
      ((substGStateWith true loanOf tps θ Ω).updateAbsVals aid
        (A.vals.map (substGValWith true loanOf θ) ++ absPermProjsExpandVals loanOf tps θ projs')).updateAbsProjs aid
          (absPermProjsExpandProjs tps θ projs') := by
  have hkept :
      (((Ω.updateAbsProjs aid projs').abs.filter (fun B => !B.isErased tps θ)).map GRegionAbs.absId) =
        ((Ω.abs.filter (fun B => !B.isErased tps θ)).map GRegionAbs.absId) := by
    dsimp only [GState.updateAbsProjs]
    induction Ω.abs with
    | nil => rfl
    | cons B Bs ih =>
      simp only [List.map_cons]
      by_cases h : B.absId == aid
      · have her' : ({ B with projs := projs' } : GRegionAbs).isErased tps θ = B.isErased tps θ := rfl
        simp only [h, ↓reduceIte, List.filter_cons, her']
        cases !B.isErased tps θ <;> simp only [Bool.false_eq_true, ↓reduceIte, List.map_cons, ih]
      · simp only [h, Bool.false_eq_true, ↓reduceIte, List.filter_cons]
        cases !B.isErased tps θ <;> simp only [Bool.false_eq_true, ↓reduceIte, List.map_cons, ih]
  cases Ω with | mk env abs nextLoan nextSym nextAbs =>
  dsimp only [substGStateWith, GState.updateAbsProjs, LLBCSharp.State.updateAbsVals,
    LLBCSharp.State.updateAbsProjs] at hkept ⊢
  congr 1
  rw [hkept]; clear hkept
  generalize ((abs.filter (fun B => !B.isErased tps θ)).map GRegionAbs.absId) = keptIds'
  dsimp only [GState.lookupAbs?, GState.UniqueAbsAt] at hA huniq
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
        have hlen : ((B :: Bs).filter (fun X => X.absId == aid)).length ≤ 1 := huniq
        rw [← hEq_aid] at hlen
        have hC' : (C.absId == B.absId) = true := beq_iff_eq.mpr hEq
        simp only [List.filter_cons, beq_self_eq_true, ↓reduceIte, List.length_cons] at hlen
        have hpos : 0 < (Bs.filter (fun X => X.absId == B.absId)).length :=
          List.length_pos_of_mem (List.mem_filter.mpr ⟨hC, hC'⟩)
        omega
      have htail1 :
          (Bs.map fun C => if (C.absId == aid) = true then { C with projs := projs' } else C) = Bs :=
        list_map_eq_self Bs fun C hC => by
          have hne : (C.absId == aid) = false := beq_false_of_ne (by rw [← hEq_aid]; exact huniq' C hC)
          simp [hne]
      have htail2 :
          (Bs.filterMap (substGRegionAbsWith? true loanOf tps θ keptIds')).map
            (fun Bc => if (Bc.absId == aid) = true then
              { Bc with projs := absPermProjsExpandProjs tps θ projs' } else Bc) =
            Bs.filterMap (substGRegionAbsWith? true loanOf tps θ keptIds') :=
        list_map_eq_self _ fun Bc hBc => by
          rw [List.mem_filterMap] at hBc
          obtain ⟨C, hC, hsubC⟩ := hBc
          have hid : Bc.absId = C.absId := by
            dsimp only [substGRegionAbsWith?] at hsubC; split at hsubC <;> cases hsubC; rfl
          have hne : (Bc.absId == aid) = false :=
            beq_false_of_ne (by rw [hid, ← hEq_aid]; exact huniq' C hC)
          simp [hne]
      have htail1_vals :
          ((Bs.filterMap (substGRegionAbsWith? true loanOf tps θ keptIds')).map
            (fun Bc => if (Bc.absId == aid) = true then
              { Bc with vals := B.vals.map (substGValWith true loanOf θ) ++
                absPermProjsExpandVals loanOf tps θ projs' } else Bc)) =
            Bs.filterMap (substGRegionAbsWith? true loanOf tps θ keptIds') :=
        list_map_eq_self _ fun Bc hBc => by
          rw [List.mem_filterMap] at hBc
          obtain ⟨C, hC, hsubC⟩ := hBc
          have hid : Bc.absId = C.absId := by
            dsimp only [substGRegionAbsWith?] at hsubC; split at hsubC <;> cases hsubC; rfl
          have hne : (Bc.absId == aid) = false :=
            beq_false_of_ne (by rw [hid, ← hEq_aid]; exact huniq' C hC)
          simp [hne]
      have her1 : ({ B with projs := projs' } : GRegionAbs).isErased tps θ = false := by
        simpa [GRegionAbs.isErased] using hner
      simp only [h, ↓reduceIte, htail1]
      dsimp only [substGRegionAbsWith?]
      simp only [hner, her1, Bool.false_eq_true, ↓reduceIte, List.map_cons, h, htail1_vals]
      rw [htail2]
      rfl
    · have hbf : (B.absId == aid) = false := Bool.eq_false_iff.mpr h
      simp only [hbf, Bool.false_eq_true, ↓reduceIte] at hA ⊢
      have huniqBs : (Bs.filter (fun C => C.absId == aid)).length ≤ 1 := by
        simpa [List.filter_cons, hbf] using huniq
      have ih' := ih hA huniqBs
      cases hsubB : substGRegionAbsWith? true loanOf tps θ keptIds' B with
      | none => exact ih'
      | some Bc =>
        have hid : Bc.absId = B.absId := by
          dsimp only [substGRegionAbsWith?] at hsubB; split at hsubB <;> cases hsubB; rfl
        simp only [List.map_cons, hid, hbf, Bool.false_eq_true, ↓reduceIte]
        exact congrArg (_ :: ·) ih'

private theorem substGStateWith_updateAbsProjs_of_erased (expandRefMut : Bool)
    (loanOf : LLBCSharp.SymId → LLBC.Loan) (tps : List TyParamDecl) (θ : TySubst)
    {Ω : GState} {aid : LLBCSharp.AbsId} {A : GRegionAbs} {projs' : List GAbsProj}
    (hA : Ω.lookupAbs? aid = some A) (huniq : Ω.UniqueAbsAt aid)
    (her : A.isErased tps θ = true) :
    substGStateWith expandRefMut loanOf tps θ (Ω.updateAbsProjs aid projs') =
      substGStateWith expandRefMut loanOf tps θ Ω := by
  have hkept :
      (((Ω.updateAbsProjs aid projs').abs.filter (fun B => !B.isErased tps θ)).map GRegionAbs.absId) =
        ((Ω.abs.filter (fun B => !B.isErased tps θ)).map GRegionAbs.absId) := by
    dsimp only [GState.updateAbsProjs]
    induction Ω.abs with
    | nil => rfl
    | cons B Bs ih =>
      simp only [List.map_cons]
      by_cases h : B.absId == aid
      · have her' : ({ B with projs := projs' } : GRegionAbs).isErased tps θ = B.isErased tps θ := rfl
        simp only [h, ↓reduceIte, List.filter_cons, her']
        cases !B.isErased tps θ <;> simp only [Bool.false_eq_true, ↓reduceIte, List.map_cons, ih]
      · simp only [h, Bool.false_eq_true, ↓reduceIte, List.filter_cons]
        cases !B.isErased tps θ <;> simp only [Bool.false_eq_true, ↓reduceIte, List.map_cons, ih]
  cases Ω with | mk env abs nextLoan nextSym nextAbs =>
  dsimp only [substGStateWith, GState.updateAbsProjs] at hkept ⊢
  congr 1
  rw [hkept]; clear hkept
  generalize ((abs.filter (fun B => !B.isErased tps θ)).map GRegionAbs.absId) = keptIds'
  dsimp only [GState.lookupAbs?, GState.UniqueAbsAt] at hA huniq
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
        have hlen : ((B :: Bs).filter (fun X => X.absId == aid)).length ≤ 1 := huniq
        rw [← hEq_aid] at hlen
        have hC' : (C.absId == B.absId) = true := beq_iff_eq.mpr hEq
        simp only [List.filter_cons, beq_self_eq_true, ↓reduceIte, List.length_cons] at hlen
        have hpos : 0 < (Bs.filter (fun X => X.absId == B.absId)).length :=
          List.length_pos_of_mem (List.mem_filter.mpr ⟨hC, hC'⟩)
        omega
      have htail :
          (Bs.map fun C => if (C.absId == aid) = true then { C with projs := projs' } else C) = Bs :=
        list_map_eq_self Bs fun C hC => by
          have hne : (C.absId == aid) = false := beq_false_of_ne (by rw [← hEq_aid]; exact huniq' C hC)
          simp [hne]
      have her1 : ({ B with projs := projs' } : GRegionAbs).isErased tps θ = true := by
        simpa [GRegionAbs.isErased] using her
      simp only [h, ↓reduceIte, htail]
      simp [substGRegionAbsWith?, her, her1]
    · have hbf : (B.absId == aid) = false := Bool.eq_false_iff.mpr h
      simp only [hbf, Bool.false_eq_true, ↓reduceIte] at hA ⊢
      have huniqBs : (Bs.filter (fun C => C.absId == aid)).length ≤ 1 := by
        simpa [List.filter_cons, hbf] using huniq
      rw [ih hA huniqBs]

/-! ### `ErasedAbsEmptyVals` Preservation Helpers -/

theorem mem_uniqueAbsAt_eq {Ω : GState} {aid : LLBCSharp.AbsId} {A C : GRegionAbs}
    (hA : Ω.lookupAbs? aid = some A) (huniq : Ω.UniqueAbsAt aid)
    (hC : C ∈ Ω.abs) (hCid : C.absId = aid) : C = A := by
  dsimp only [GState.lookupAbs?] at hA
  dsimp only [GState.UniqueAbsAt] at huniq
  have hAmem : A ∈ Ω.abs := mem_of_find?_eq_some hA
  have hAid : A.absId = aid := beq_iff_eq.mp (pred_of_find?_eq_some (fun X : GRegionAbs => X.absId == aid) hA)
  cases Ω with | mk env abs nextLoan nextSym nextAbs =>
  dsimp only at hA huniq hC hAmem
  induction abs with
  | nil => cases hC
  | cons B Bs ih =>
    simp only [List.find?_cons] at hA
    simp only [List.mem_cons] at hC hAmem
    by_cases hB : B.absId == aid
    · simp only [hB, Option.some.injEq] at hA
      subst hA
      have hlen : ((B :: Bs).filter (fun X => X.absId == aid)).length ≤ 1 := huniq
      simp only [List.filter_cons, hB, ↓reduceIte, List.length_cons] at hlen
      have hBs0 : (Bs.filter (fun X => X.absId == aid)).length = 0 := by omega
      rcases hC with rfl | hCBs
      · rfl
      · have hpos : 0 < (Bs.filter (fun X => X.absId == aid)).length :=
          List.length_pos_of_mem (List.mem_filter.mpr ⟨hCBs, beq_iff_eq.mpr hCid⟩)
        omega
    · have hBf : (B.absId == aid) = false := Bool.eq_false_iff.mpr hB
      simp only [hBf] at hA
      have huniqBs : (Bs.filter (fun X => X.absId == aid)).length ≤ 1 := by
        simpa [List.filter_cons, hBf] using huniq
      rcases hC with rfl | hCBs
      · simp [hCid] at hB
      · rcases hAmem with rfl | hABs
        · simp [hAid] at hB
        · exact ih hA huniqBs hCBs hABs

theorem erasedAbsEmptyVals_pushAbs {tps : List TyParamDecl} {θ : TySubst}
    {Ω : GState} {A : GRegionAbs} (her : ErasedAbsEmptyVals tps θ Ω)
    (hA : A.isErased tps θ = true → A.vals = [] ∧ ∀ p ∈ A.projs, substGAbsProj? tps θ p = none) :
    ErasedAbsEmptyVals tps θ (Ω.pushAbs A) := by
  intro B hB hBer
  simp only [GState.pushAbs, List.mem_append, List.mem_singleton] at hB
  rcases hB with hB | rfl
  · exact her B hB hBer
  · exact hA hBer

theorem erasedAbsEmptyVals_pushAbsList {tps : List TyParamDecl} {θ : TySubst}
    {Ω : GState} {As : List GRegionAbs} (her : ErasedAbsEmptyVals tps θ Ω)
    (hAs : ∀ A ∈ As, A.isErased tps θ = true →
      A.vals = [] ∧ ∀ p ∈ A.projs, substGAbsProj? tps θ p = none) :
    ErasedAbsEmptyVals tps θ (Ω.pushAbsList As) := by
  intro B hB hBer
  simp only [GState.pushAbsList, List.mem_append] at hB
  rcases hB with hB | hB
  · exact her B hB hBer
  · exact hAs B hB hBer

theorem erasedAbsEmptyVals_substSymB {tps : List TyParamDecl} {θ : TySubst}
    {Ω : GState} (σ_new σ_old : LLBCSharp.SymId) (her : ErasedAbsEmptyVals tps θ Ω) :
    ErasedAbsEmptyVals tps θ (Ω.substSymB σ_new σ_old) := by
  intro B hB hBer
  simp only [GState.substSymB, List.mem_map] at hB
  rcases hB with ⟨A, hA, rfl⟩
  have hAer : A.isErased tps θ = true := by simpa [GRegionAbs.substSymB, GRegionAbs.isErased] using hBer
  obtain ⟨hv, hp⟩ := her A hA hAer
  refine ⟨by simp [GRegionAbs.substSymB, hv], ?_⟩
  intro p hp_mem
  simp only [GRegionAbs.substSymB, List.mem_map] at hp_mem
  rcases hp_mem with ⟨q, hq, rfl⟩
  cases q <;> simpa [GAbsProj.substSymB, substGAbsProj?] using hp _ hq

theorem erasedAbsEmptyVals_substLoan {tps : List TyParamDecl} {θ : TySubst}
    {Ω : GState} (ℓ_new ℓ_old : LLBC.Loan) (her : ErasedAbsEmptyVals tps θ Ω) :
    ErasedAbsEmptyVals tps θ (Ω.substLoan ℓ_new ℓ_old) := by
  intro B hB hBer
  simp only [GState.substLoan, List.mem_map] at hB
  rcases hB with ⟨A, hA, rfl⟩
  have hAer : A.isErased tps θ = true := by simpa [GRegionAbs.substLoan, GRegionAbs.isErased] using hBer
  obtain ⟨hv, hp⟩ := her A hA hAer
  refine ⟨by simp [GRegionAbs.substLoan, hv], ?_⟩
  intro p hp_mem
  simp only [GRegionAbs.substLoan, List.mem_map] at hp_mem
  rcases hp_mem with ⟨q, hq, rfl⟩
  cases q <;> simpa [GAbsProj.substLoan, substGAbsProj?] using hp _ hq

theorem erasedAbsEmptyVals_updateAbsProjs {tps : List TyParamDecl} {θ : TySubst}
    {Ω : GState} {A : GRegionAbs} {projs' : List GAbsProj}
    (her : ErasedAbsEmptyVals tps θ Ω)
    (hA : Ω.lookupAbs? A.absId = some A) (huniq : Ω.UniqueAbsAt A.absId)
    (hperm : A.projs.Perm projs') :
    ErasedAbsEmptyVals tps θ (Ω.updateAbsProjs A.absId projs') := by
  intro B hB hBer
  simp only [GState.updateAbsProjs, List.mem_map] at hB
  rcases hB with ⟨C, hC, rfl⟩
  by_cases h : (C.absId == A.absId) = true
  · simp only [h, ↓reduceIte] at hBer ⊢
    have hCer : C.isErased tps θ = true := by simpa [GRegionAbs.isErased] using hBer
    have hCA := mem_uniqueAbsAt_eq hA huniq hC (beq_iff_eq.mp h)
    subst hCA
    obtain ⟨hv, hp⟩ := her C hC hCer
    exact ⟨hv, fun p hp_mem => hp p (hperm.symm.subset hp_mem)⟩
  · have hf : (C.absId == A.absId) = false := Bool.eq_false_iff.mpr h
    simp only [hf, Bool.false_eq_true, ↓reduceIte] at hBer ⊢
    exact her C hC hBer

theorem erasedAbsEmptyVals_updateAbsNoPureShr {tps : List TyParamDecl} {θ : TySubst}
    {Ω : GState} (aid : LLBCSharp.AbsId) (b : Bool)
    (her : ErasedAbsEmptyVals tps θ Ω) :
    ErasedAbsEmptyVals tps θ (Ω.updateAbsNoPureShr aid b) := by
  intro B hB hBer
  simp only [GState.updateAbsNoPureShr, List.mem_map] at hB
  rcases hB with ⟨A, hA, rfl⟩
  by_cases h : (A.absId == aid) = true
  · simp only [h, ↓reduceIte] at hBer ⊢
    have hAer : A.isErased tps θ = true := by simpa [GRegionAbs.isErased] using hBer
    exact her A hA hAer
  · have hf : (A.absId == aid) = false := Bool.eq_false_iff.mpr h
    simp only [hf, Bool.false_eq_true, ↓reduceIte] at hBer ⊢
    exact her A hA hBer

theorem erasedAbsEmptyVals_rewriteWaitsOnAll {tps : List TyParamDecl} {θ : TySubst}
    {Ω : GState} (aid_new aid_old : LLBCSharp.AbsId)
    (her : ErasedAbsEmptyVals tps θ Ω) :
    ErasedAbsEmptyVals tps θ (Ω.rewriteWaitsOnAll aid_new aid_old) := by
  intro B hB hBer
  simp only [GState.rewriteWaitsOnAll, List.mem_map] at hB
  rcases hB with ⟨A, hA, rfl⟩
  have hAer : A.isErased tps θ = true := by simpa [GRegionAbs.isErased] using hBer
  exact her A hA hAer

theorem erasedAbsEmptyVals_updateAbsVals_perm {tps : List TyParamDecl} {θ : TySubst}
    {Ω : GState} {A : GRegionAbs} {vals' : List GVal}
    (her : ErasedAbsEmptyVals tps θ Ω)
    (hA : Ω.lookupAbs? A.absId = some A) (huniq : Ω.UniqueAbsAt A.absId)
    (hperm : A.vals.Perm vals') :
    ErasedAbsEmptyVals tps θ (Ω.updateAbsVals A.absId vals') := by
  intro B hB hBer
  simp only [GState.updateAbsVals, List.mem_map] at hB
  rcases hB with ⟨C, hC, rfl⟩
  by_cases h : (C.absId == A.absId) = true
  · simp only [h, ↓reduceIte] at hBer ⊢
    have hCer : C.isErased tps θ = true := by simpa [GRegionAbs.isErased] using hBer
    have hCA := mem_uniqueAbsAt_eq hA huniq hC (beq_iff_eq.mp h)
    subst hCA
    obtain ⟨hv, hp⟩ := her C hC hCer
    rw [hv] at hperm
    exact ⟨List.Perm.eq_nil hperm.symm, hp⟩
  · have hf : (C.absId == A.absId) = false := Bool.eq_false_iff.mpr h
    simp only [hf, Bool.false_eq_true, ↓reduceIte] at hBer ⊢
    exact her C hC hBer

private theorem list_lookup_map_snd {α β γ : Type} [BEq α] [LawfulBEq α]
    (f : β → γ) (xs : List (α × β)) (k : α) :
    (xs.map (fun p => (p.1, f p.2))).lookup k = (xs.lookup k).map f := by
  induction xs with
  | nil => rfl
  | cons hd tl ih =>
    simp only [List.map_cons, List.lookup]
    cases k == hd.1 <;> simp [ih]

private theorem list_map_filterMap {α β γ : Type} (xs : List α) (f : α → Option β) (g : β → γ) :
    (xs.filterMap f).map g = xs.filterMap (fun x => (f x).map g) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.filterMap_cons]
    cases f x <;> simp [ih]

private theorem substGStateWith_substLoan (expandRefMut : Bool)
    (loanOf : LLBCSharp.SymId → LLBC.Loan) (tps : List TyParamDecl) (θ : TySubst)
    (Ω : GState) (ℓ_new ℓ_old : LLBC.Loan)
    (hne_old : expandRefMut = true → ∀ σ, loanOf σ ≠ ℓ_old)
    (hne_new : expandRefMut = true → ∀ σ, loanOf σ ≠ ℓ_new) :
    substGStateWith expandRefMut loanOf tps θ (Ω.substLoan ℓ_new ℓ_old) =
      (substGStateWith expandRefMut loanOf tps θ Ω).substLoan ℓ_new ℓ_old := by
  apply LLBCSharp.State.ext
  · intro id
    rw [substGStateWith_lookupIdent?, LLBCSharp.State.substLoan_apply, substGStateWith_lookupIdent?]
    dsimp only [GState.substLoan, GState.lookupIdent?]
    rw [list_lookup_map_snd]
    cases Ω.env.lookup id with
    | none => rfl
    | some v =>
      exact congrArg some (substGValWith_substLoan expandRefMut loanOf θ ℓ_new ℓ_old hne_old v)
  · dsimp only [substGStateWith, GState.substLoan, LLBCSharp.State.substLoan]
    have hkept :
        ((Ω.abs.map (GRegionAbs.substLoan ℓ_new ℓ_old)).filter (fun B => !B.isErased tps θ)).map
          GRegionAbs.absId =
          (Ω.abs.filter (fun B => !B.isErased tps θ)).map GRegionAbs.absId := by
      induction Ω.abs with
      | nil => rfl
      | cons B Bs ih =>
        have her : (B.substLoan ℓ_new ℓ_old).isErased tps θ = B.isErased tps θ := rfl
        have hid : (B.substLoan ℓ_new ℓ_old).absId = B.absId := rfl
        simp only [List.map_cons, List.filter_cons, her]
        cases !B.isErased tps θ <;> simp [hid, ih]
    rw [hkept, List.filterMap_map, list_map_filterMap]
    clear hkept
    generalize (Ω.abs.filter (fun B => !B.isErased tps θ)).map GRegionAbs.absId = keptIds
    refine list_filterMap_congr Ω.abs _ _ fun B _ => ?_
    dsimp only [Function.comp_def, substGRegionAbsWith?]
    have her : (B.substLoan ℓ_new ℓ_old).isErased tps θ = B.isErased tps θ := rfl
    rw [her]
    cases herB : B.isErased tps θ
    · simp only [Bool.false_eq_true, ↓reduceIte, Option.map_some]
      congr 1
      dsimp only [LLBCSharp.RegionAbs.substLoan, GRegionAbs.substLoan]
      congr 1
      · simp only [List.map_append, List.map_map]
        congr 1
        · congr 1; funext v
          exact substGValWith_substLoan expandRefMut loanOf θ ℓ_new ℓ_old hne_old v
        · cases he : expandRefMut
          · rfl
          · simp only [↓reduceIte]
            have hne_old' := hne_old he
            have _ := hne_new he
            rw [List.filterMap_map, list_map_filterMap]
            refine list_filterMap_congr B.projs _ _ fun p _ => ?_
            dsimp only [Function.comp_def, GAbsProj.substLoan]
            cases p with
            | projBorrows σ τ R | projLoans σ τ R =>
              dsimp only []
              cases substGTySym θ τ with
              | refMut ρ τ_in =>
                cases !(R.flatMap (mapRegion tps θ)).isEmpty && !τ_in.hasBorrows <;>
                  simp [LLBCSharp.Val.substLoan, beq_false_of_ne (hne_old' σ)]
              | _ => rfl
            | pendingProjLoans _ _ _ | pendingProjBorrows _ _ _ => rfl
      · cases he : expandRefMut
        · simp only [Bool.false_eq_true, ↓reduceIte, List.filterMap_map, list_map_filterMap]
          refine list_filterMap_congr B.projs _ _ fun p _ => ?_
          dsimp only [Function.comp_def, GAbsProj.substLoan, substGAbsProj?]
          cases p with
          | projBorrows _ _ R | projLoans _ _ R =>
            dsimp only []
            cases (R.flatMap (mapRegion tps θ)).isEmpty <;> rfl
          | pendingProjLoans ℓ τ R | pendingProjBorrows ℓ τ R =>
            dsimp only []
            split <;> cases (R.flatMap (mapRegion tps θ)).isEmpty <;> simp [LLBCSharp.AbsProj.substLoan]
        · simp only [↓reduceIte, List.filterMap_map, list_map_filterMap]
          refine list_filterMap_congr B.projs _ _ fun p _ => ?_
          dsimp only [Function.comp_def, GAbsProj.substLoan, substGAbsProj?]
          cases p with
          | projBorrows _ τ R | projLoans _ τ R =>
            dsimp only []
            cases substGTySym θ τ with
            | refMut _ τ_in =>
              cases hem : (R.flatMap (mapRegion tps θ)).isEmpty <;>
                cases htb : τ_in.hasBorrows <;>
                simp [htb, LLBCSharp.AbsProj.substLoan]
            | _ => cases hem : (R.flatMap (mapRegion tps θ)).isEmpty <;> simp [LLBCSharp.AbsProj.substLoan]
          | pendingProjLoans ℓ τ R | pendingProjBorrows ℓ τ R =>
            dsimp only []
            split <;> cases hem : (R.flatMap (mapRegion tps θ)).isEmpty <;> simp [LLBCSharp.AbsProj.substLoan]
    · rfl

private theorem substGValWith_countBorrowMut_of_ne (expandRefMut : Bool)
    (loanOf : LLBCSharp.SymId → LLBC.Loan) (θ : TySubst) (ℓ : LLBC.Loan)
    (hne : expandRefMut = true → ∀ σ, loanOf σ ≠ ℓ) :
    ∀ v : GVal, (substGValWith expandRefMut loanOf θ v).countBorrowMut ℓ = v.countBorrowMut ℓ := by
  intro v
  induction v with
  | lit l => cases l <;> rfl
  | unit | bot _ | ignored _ | sym _ _ | loanMut _ _ | borrowShr _ _ | resBorrowMut _ _ => rfl
  | borrowMut ℓ' v ih =>
    simp [substGValWith, LLBCSharp.Val.countBorrowMut, GVal.countBorrowMut, ih]
  | loanShr _ v ih | left v _ ih | right _ v ih =>
    simpa [substGValWith, LLBCSharp.Val.countBorrowMut, GVal.countBorrowMut] using ih
  | pair v₀ v₁ ih₀ ih₁ =>
    simp [substGValWith, LLBCSharp.Val.countBorrowMut, GVal.countBorrowMut, ih₀, ih₁]
  | symB σ τ =>
    dsimp only [substGValWith, GVal.countBorrowMut]
    cases he : expandRefMut
    · cases (substGTySym θ τ).hasBorrows <;> rfl
    · have hne' : (ℓ == loanOf σ) = false := beq_false_of_ne (hne he σ).symm
      cases substGTySym θ τ
      all_goals
        first
        | (cases LLBCSharp.Ty.hasBorrows _ <;> rfl)
        | (dsimp only; cases !LLBCSharp.Ty.hasBorrows _ <;> simp [LLBCSharp.Val.countBorrowMut, hne'])

private theorem stateValTy_eqUpToRegions {Ω : LLBCSharp.State} {v : GVal} {τ : GTy}
    (expandRefMut : Bool) (loanOf : LLBCSharp.SymId → LLBC.Loan) (θ : TySubst)
    (hty : v.ty.eqUpToRegions τ = true) :
    LLBCSharp.EqUpToRegions (LLBCSharp.stateValTy Ω (substGValWith expandRefMut loanOf θ v))
      (substGTySym θ τ) := by
  simpa [LLBCSharp.eqUpToRegions_eraseRegions_left_iff] using
    LLBCSharp.EqUpToRegions.trans (substGValWith_ty expandRefMut loanOf θ v)
      (eqUpToRegions_substGTySym_of_eqUpToRegions hty θ)

private theorem distinctRegions_of_allRegions_singleton {τ : LLBCSharp.Ty} {r : LLBC.RegionVar}
    (h : τ.allRegions = [r]) : τ.distinctRegions = [r] := by
  simp only [LLBCSharp.Ty.distinctRegions, h]
  rfl

private theorem allRegions_tvar_eq_of_validTySubst {tps : List TyParamDecl}
    {fnRegs : List LLBC.RegionVar} {θ : TySubst} (hval : ValidTySubst tps fnRegs θ)
    {tp : TyParamDecl} (htp : tp ∈ tps) :
    (substGTySym θ (.tvar tp.id)).allRegions = [] ∨
      ∃ c, (substGTySym θ (.tvar tp.id)).allRegions = [c] := by
  have h := hval tp htp
  have hlen := h.2.2.2.2.1
  rcases he : (LLBCSharp.toSymbolicTy (θ tp.id)).allRegions with _ | ⟨c, tl⟩
  · exact Or.inl (by dsimp only [substGTySym, substGTy]; rw [he])
  · cases tl with
    | nil => exact Or.inr ⟨c, by dsimp only [substGTySym, substGTy]; rw [he]⟩
    | cons _ _ => simp [he] at hlen

mutual
private theorem llbcList_allRegions_ne_nil_of_hasBorrows :
    ∀ (l : LLBC.TyList), l.hasBorrows = true → l.allRegions ≠ []
  | .nil, h => by simp [LLBC.TyList.hasBorrows] at h
  | .cons hd tl, h => by
    simp only [LLBC.TyList.hasBorrows, Bool.or_eq_true] at h
    rcases h with hhd | htl
    · intro heq
      simp only [LLBC.TyList.allRegions, List.append_eq_nil_iff] at heq
      exact llbcTy_allRegions_ne_nil_of_hasBorrows hd hhd heq.1
    · intro heq
      simp only [LLBC.TyList.allRegions, List.append_eq_nil_iff] at heq
      exact llbcList_allRegions_ne_nil_of_hasBorrows tl htl heq.2

private theorem llbcAdt_allRegions_ne_nil_of_hasBorrows :
    ∀ (s : LLBC.AdtSpec), s.hasBorrows = true → s.allRegions ≠ []
  | .mk _ args _ _ _ rs _, h => by
    simp only [LLBC.AdtSpec.hasBorrows_eq, LLBC.AdtSpec.regionArgs, LLBC.AdtSpec.typeArgs,
      Bool.or_eq_true, Bool.not_eq_true'] at h
    intro heq
    simp only [LLBC.AdtSpec.allRegions, List.append_eq_nil_iff] at heq
    rcases h with hrs | hargs
    · simp [heq.1] at hrs
    · exact llbcList_allRegions_ne_nil_of_hasBorrows args hargs heq.2

private theorem llbcTy_allRegions_ne_nil_of_hasBorrows :
    ∀ (τ : LLBC.Ty), τ.hasBorrows = true → τ.allRegions ≠ []
  | .bool, h | .int, h | .unit, h | .rawPtr _, h => by simp [LLBC.Ty.hasBorrows] at h
  | .ref _ _, _ | .refMut _ _, _ => by simp [LLBC.Ty.allRegions]
  | .pair τ₀ τ₁, h | .sum τ₀ τ₁, h => by
    simp only [LLBC.Ty.hasBorrows, Bool.or_eq_true] at h
    intro heq
    simp only [LLBC.Ty.allRegions, List.append_eq_nil_iff] at heq
    rcases h with h₀ | h₁
    · exact llbcTy_allRegions_ne_nil_of_hasBorrows τ₀ h₀ heq.1
    · exact llbcTy_allRegions_ne_nil_of_hasBorrows τ₁ h₁ heq.2
  | .unsafeCell τ₀, h => llbcTy_allRegions_ne_nil_of_hasBorrows τ₀ h
  | .adt s, h => llbcAdt_allRegions_ne_nil_of_hasBorrows s h
end

private theorem toSymbolicTy_allRegions_ne_nil_of_hasBorrows {τ : LLBC.Ty}
    (hb : (LLBCSharp.toSymbolicTy τ).hasBorrows = true) :
    (LLBCSharp.toSymbolicTy τ).allRegions ≠ [] := by
  rw [toSymbolicTy_allRegions_eq]
  rw [toSymbolicTy_hasBorrows_eq] at hb
  exact llbcTy_allRegions_ne_nil_of_hasBorrows τ hb

private theorem nodup_map_absId_filterMap (expandRefMut : Bool)
    (loanOf : LLBCSharp.SymId → LLBC.Loan) (tps : List TyParamDecl) (θ : TySubst)
    (keptIds : List LLBCSharp.AbsId) :
    ∀ {As : List GRegionAbs},
      (As.map GRegionAbs.absId).Nodup →
      ((As.filterMap (substGRegionAbsWith? expandRefMut loanOf tps θ keptIds)).map
        LLBCSharp.RegionAbs.absId).Nodup
  | [], _ => .nil
  | A :: As, hnd => by
    simp only [List.map_cons, List.nodup_cons] at hnd
    have ih := nodup_map_absId_filterMap expandRefMut loanOf tps θ keptIds hnd.2
    simp only [List.filterMap_cons]
    cases hsub : substGRegionAbsWith? expandRefMut loanOf tps θ keptIds A with
    | none => exact ih
    | some Ac =>
      have hid : Ac.absId = A.absId := by
        dsimp only [substGRegionAbsWith?] at hsub
        split at hsub
        · cases hsub
        · cases hsub; rfl
      simp only [List.map_cons, List.nodup_cons, hid]
      refine ⟨fun hmem => hnd.1 ?_, ih⟩
      rw [List.mem_map] at hmem
      rcases hmem with ⟨Bc, hBc, hBc_id⟩
      rw [List.mem_filterMap] at hBc
      rcases hBc with ⟨B, hB, hsubB⟩
      have hidB : Bc.absId = B.absId := by
        dsimp only [substGRegionAbsWith?] at hsubB
        split at hsubB
        · cases hsubB
        · cases hsubB; rfl
      exact List.mem_map.mpr ⟨B, hB, hidB.symm.trans hBc_id⟩

private theorem noRawPtrRegionsOf_list_of_strictGen {tps : List TyParamDecl} :
    ∀ (l : GTyList), l.noRawPtrRegionsStrictGen tps = true → l.noRawPtrRegionsOf tps = true
  | .nil, _ => rfl
  | .cons hd tl, h => by
    simp only [GTyList.noRawPtrRegionsStrictGen, Bool.and_eq_true] at h
    simp only [GTyList.noRawPtrRegionsOf, Bool.and_eq_true]
    exact ⟨noRawPtrRegionsOf_of_strictGen hd h.1, noRawPtrRegionsOf_list_of_strictGen tl h.2⟩
where
  noRawPtrRegionsOf_of_strictGen :
      ∀ (τ : GTy), τ.noRawPtrRegionsStrictGen tps = true → τ.noRawPtrRegionsOf tps = true
    | .bool, _ | .int, _ | .unit, _ => rfl
    | .tvar _, h => h
    | .rawPtr _, h => by
      simp only [GTy.noRawPtrRegionsStrictGen, Bool.and_eq_true] at h
      simp only [GTy.noRawPtrRegionsOf, Bool.and_eq_true]
      exact ⟨h.1, noRawPtrRegionsOf_of_strictGen _ h.2⟩
    | .pair τ₀ τ₁, h | .sum τ₀ τ₁, h => by
      simp only [GTy.noRawPtrRegionsStrictGen, Bool.and_eq_true] at h
      simp only [GTy.noRawPtrRegionsOf, Bool.and_eq_true]
      exact ⟨noRawPtrRegionsOf_of_strictGen τ₀ h.1, noRawPtrRegionsOf_of_strictGen τ₁ h.2⟩
    | .ref _ τ, h | .refMut _ τ, h | .unsafeCell τ, h =>
      noRawPtrRegionsOf_of_strictGen τ h
    | .adt (.mk _ args _ _ _ _ _ _ _ _), h =>
      noRawPtrRegionsOf_list_of_strictGen args h

private theorem gTy_noRawPtrRegionsOf_of_strictGen {tps : List TyParamDecl} {τ : GTy}
    (h : τ.noRawPtrRegionsStrictGen tps = true) : τ.noRawPtrRegionsOf tps = true :=
  noRawPtrRegionsOf_list_of_strictGen.noRawPtrRegionsOf_of_strictGen τ h

/-- Computable `SemEnv E` reader for a concrete `Hole` in state `Ω`. -/
def holeReaderITree {E : Effect} (Ω : LLBCSharp.State) (h : LLBCSharp.Hole) :
    SemEnv E → ITree (BaseE ⊕ₑ E) DataVal :=
  match LLBCSharp.holeToITreeState Ω h with
  | some f => f
  | none => fun _ => ITree.ub

private theorem holeOrValITree_holeReaderITree {E : Effect} {Ω : LLBCSharp.State}
    {h : LLBCSharp.Hole} {v : LLBCSharp.Val} {f : SemEnv E → ITree (BaseE ⊕ₑ E) DataVal}
    (hsome : LLBCSharp.holeToITreeState (E := E) Ω h = some f) :
    LLBCSharp.HoleOrValITree (E := E) Ω h v (holeReaderITree (E := E) Ω h) := by
  have hfn : holeReaderITree (E := E) Ω h = f := by simp [holeReaderITree, hsome]
  rw [hfn]
  exact .someHole hsome

private theorem lookupHole?_some_inVar_iff {Ω : GState} {id : LLBCSharp.Ident} {vh : GHole}
    {v : GVal} :
    Ω.lookupHole? (.inVar id vh) = some v ↔
      ∃ v₀, Ω.lookupIdent? id = some v₀ ∧ vh.lookupVal? v₀ = some v := by
  simp [GState.lookupHole?, Option.bind_eq_some_iff]

private theorem updateHole?_inVar_iff {Ω Ω' : GState} {id : LLBCSharp.Ident} {vh : GHole}
    {w : GVal} :
    Ω.updateHole? (.inVar id vh) w = some Ω' ↔
      ∃ v₀ v', Ω.lookupIdent? id = some v₀ ∧ vh.updateVal? v₀ w = some v' ∧
        Ω' = Ω.setIdent id v' := by
  simp only [GState.updateHole?, Option.bind_eq_some_iff, Option.map_eq_some_iff]
  constructor
  · rintro ⟨v₀, hid, v', hupd, rfl⟩; exact ⟨v₀, v', hid, hupd, rfl⟩
  · rintro ⟨v₀, v', hid, hupd, rfl⟩; exact ⟨v₀, hid, v', hupd, rfl⟩

private theorem substGValWith_substLoan_eq_self {expandRefMut : Bool}
    {loanOf : LLBCSharp.SymId → LLBC.Loan} {θ : TySubst} {ℓ_new ℓ_old : LLBC.Loan}
    (hne : expandRefMut = true → ∀ σ, loanOf σ ≠ ℓ_old) :
    ∀ (v : GVal), v.containsLoan ℓ_old = false →
      (substGValWith expandRefMut loanOf θ v).substLoan ℓ_new ℓ_old =
        substGValWith expandRefMut loanOf θ v
  | .lit l, _ => by cases l <;> rfl
  | .unit, _ | .bot _, _ | .ignored _, _ | .sym _ _, _ => rfl
  | .loanMut ℓ _, h | .borrowShr ℓ _, h | .resBorrowMut ℓ _, h => by
    simp only [GVal.containsLoan] at h
    have hne' : (ℓ == ℓ_old) = false := beq_false_of_ne (fun heq => by subst heq; simp at h)
    simp [substGValWith, LLBCSharp.Val.substLoan, hne']
  | .borrowMut ℓ v, h => by
    simp only [GVal.containsLoan, Bool.or_eq_false_iff] at h
    have hne' : (ℓ == ℓ_old) = false := beq_false_of_ne (fun heq => by subst heq; simp at h)
    have ih := substGValWith_substLoan_eq_self (θ := θ) (ℓ_new := ℓ_new) hne v h.2
    simp [substGValWith, LLBCSharp.Val.substLoan, hne', ih]
  | .loanShr ℓ v, h => by
    simp only [GVal.containsLoan, Bool.or_eq_false_iff] at h
    have hne' : (ℓ == ℓ_old) = false := beq_false_of_ne (fun heq => by subst heq; simp at h)
    have ih := substGValWith_substLoan_eq_self (θ := θ) (ℓ_new := ℓ_new) hne v h.2
    simp [substGValWith, LLBCSharp.Val.substLoan, hne', ih]
  | .pair v₀ v₁, h => by
    simp only [GVal.containsLoan, Bool.or_eq_false_iff] at h
    simp [substGValWith, LLBCSharp.Val.substLoan,
      substGValWith_substLoan_eq_self hne v₀ h.1, substGValWith_substLoan_eq_self hne v₁ h.2]
  | .left v _, h | .right _ v, h => by
    simpa [substGValWith, LLBCSharp.Val.substLoan] using substGValWith_substLoan_eq_self hne v h
  | .symB σ τ, _ => by
    dsimp only [substGValWith]
    cases he : expandRefMut
    · cases (substGTySym θ τ).hasBorrows <;> rfl
    · have hne' : (loanOf σ == ℓ_old) = false := beq_false_of_ne (hne he σ)
      cases substGTySym θ τ <;> dsimp only
      all_goals
        first
        | (cases LLBCSharp.Ty.hasBorrows _ <;> rfl)
        | (cases !LLBCSharp.Ty.hasBorrows _ <;> simp [LLBCSharp.Val.substLoan, hne'])

private theorem substGValWith_substLoan_of_noSym_noLoan
    (loanOf : LLBCSharp.SymId → LLBC.Loan) (θ : TySubst) (σ_old : LLBCSharp.SymId)
    (ℓ_new : LLBC.Loan) (hne : ∀ σ, σ ≠ σ_old → loanOf σ ≠ loanOf σ_old) :
    ∀ (v : GVal), v.containsSym σ_old = false → v.containsLoan (loanOf σ_old) = false →
      (substGValWith true loanOf θ v).substLoan ℓ_new (loanOf σ_old) =
        substGValWith true loanOf θ v
  | .lit l, _, _ => by cases l <;> rfl
  | .unit, _, _ | .bot _, _, _ | .ignored _, _, _ | .sym _ _, _, _ => rfl
  | .loanMut ℓ _, _, hl | .borrowShr ℓ _, _, hl | .resBorrowMut ℓ _, _, hl => by
    simp only [GVal.containsLoan] at hl
    have hne' : (ℓ == loanOf σ_old) = false := beq_false_of_ne (fun heq => by subst heq; simp at hl)
    simp [substGValWith, LLBCSharp.Val.substLoan, hne']
  | .borrowMut ℓ v, hs, hl => by
    simp only [GVal.containsSym] at hs
    simp only [GVal.containsLoan, Bool.or_eq_false_iff] at hl
    have hne' : (ℓ == loanOf σ_old) = false := beq_false_of_ne (fun heq => by subst heq; simp at hl)
    have ih := substGValWith_substLoan_of_noSym_noLoan loanOf θ σ_old ℓ_new hne v hs hl.2
    simp [substGValWith, LLBCSharp.Val.substLoan, hne', ih]
  | .loanShr ℓ v, hs, hl => by
    simp only [GVal.containsSym] at hs
    simp only [GVal.containsLoan, Bool.or_eq_false_iff] at hl
    have hne' : (ℓ == loanOf σ_old) = false := beq_false_of_ne (fun heq => by subst heq; simp at hl)
    have ih := substGValWith_substLoan_of_noSym_noLoan loanOf θ σ_old ℓ_new hne v hs hl.2
    simp [substGValWith, LLBCSharp.Val.substLoan, hne', ih]
  | .pair v₀ v₁, hs, hl => by
    simp only [GVal.containsSym, Bool.or_eq_false_iff] at hs
    simp only [GVal.containsLoan, Bool.or_eq_false_iff] at hl
    simp [substGValWith, LLBCSharp.Val.substLoan,
      substGValWith_substLoan_of_noSym_noLoan loanOf θ σ_old ℓ_new hne v₀ hs.1 hl.1,
      substGValWith_substLoan_of_noSym_noLoan loanOf θ σ_old ℓ_new hne v₁ hs.2 hl.2]
  | .left v _, hs, hl | .right _ v, hs, hl => by
    simpa [substGValWith, LLBCSharp.Val.substLoan] using
      substGValWith_substLoan_of_noSym_noLoan loanOf θ σ_old ℓ_new hne v hs hl
  | .symB σ τ, hs, _ => by
    have hσ : σ ≠ σ_old := by
      intro h; subst h; simp [GVal.containsSym] at hs
    have hne' : (loanOf σ == loanOf σ_old) = false := beq_false_of_ne (hne σ hσ)
    dsimp only [substGValWith]
    cases substGTySym θ τ <;> dsimp only
    all_goals
      first
      | (cases LLBCSharp.Ty.hasBorrows _ <;> rfl)
      | (cases !LLBCSharp.Ty.hasBorrows _ <;> simp [LLBCSharp.Val.substLoan, hne'])

private theorem state_update_substGValHole_expand_of_substSymB
    (loanOf : LLBCSharp.SymId → LLBC.Loan) (θ : TySubst)
    (σ_new σ_old : LLBCSharp.SymId) (τ : GTy) (ρ_r : LLBC.RegionVar) (τ_in : LLBCSharp.Ty)
    (hτ : substGTySym θ τ = .refMut ρ_r τ_in) (htb : τ_in.hasBorrows = false)
    (hle : ∀ σ, σ ≠ σ_old → loanOf σ ≠ loanOf σ_old) :
    ∀ (vh : GHole) (base : LLBCSharp.Hole) {v v_bot : GVal} (Ω_c : LLBCSharp.State),
      GHole.lookupVal? v vh = some (.symB σ_old τ) →
      GHole.updateVal? v vh (.bot τ) = some v_bot →
      v_bot.containsSym σ_old = false →
      v_bot.containsLoan (loanOf σ_old) = false →
      Ω_c.lookup base = some ((substGValWith true loanOf θ v).substLoan (loanOf σ_new) (loanOf σ_old)) →
      Ω_c.update (.step (substGValHole base vh) .borrowMut) (.sym σ_new τ_in) =
        Ω_c.update base (substGValWith true loanOf θ (v.substSymB σ_new σ_old)) := by
  intro vh
  induction vh with
  | hole =>
    intro base v v_bot Ω_c hlook hupd hns hnl hbase
    simp only [GHole.lookupVal?, Option.some.injEq] at hlook
    subst hlook
    have hs_old : substGValWith true loanOf θ (.symB σ_old τ) =
        .borrowMut (loanOf σ_old) (.sym σ_old τ_in) := by
      dsimp only [substGValWith]; rw [hτ]; simp [htb]
    have hs_new : substGValWith true loanOf θ (.symB σ_new τ) =
        .borrowMut (loanOf σ_new) (.sym σ_new τ_in) := by
      dsimp only [substGValWith]; rw [hτ]; simp [htb]
    rw [hs_old] at hbase
    simp only [LLBCSharp.Val.substLoan, beq_self_eq_true, ↓reduceIte] at hbase
    simp only [GVal.substSymB, beq_self_eq_true, ↓reduceIte, hs_new, substGValHole]
    dsimp only [LLBCSharp.State.update]; rw [hbase]
  | pairL vh _ ih =>
    intro base v v_bot Ω_c hlook hupd hns hnl hbase
    cases v with
    | pair v₀ v₁ =>
      dsimp only [GHole.updateVal?, Option.map] at hupd
      cases hu : GHole.updateVal? v₀ vh (.bot τ) with
      | none => rw [hu] at hupd; cases hupd
      | some v₀_bot =>
        rw [hu] at hupd; cases hupd
        simp only [GVal.containsSym, Bool.or_eq_false_iff] at hns
        simp only [GVal.containsLoan, Bool.or_eq_false_iff] at hnl
        dsimp only [substGValWith, LLBCSharp.Val.substLoan] at hbase
        have hstep : Ω_c.lookup (.step base .fst) =
            some ((substGValWith true loanOf θ v₀).substLoan (loanOf σ_new) (loanOf σ_old)) := by
          dsimp only [LLBCSharp.State.lookup]; rw [hbase]
        have hno₁_sym := gVal_substSymB_of_noSymB σ_new σ_old v₁
          (gVal_noSymB_of_not_containsSym σ_old v₁ hns.2)
        have hno₁_loan := substGValWith_substLoan_of_noSym_noLoan loanOf θ σ_old (loanOf σ_new)
          hle v₁ hns.2 hnl.2
        rw [substGValHole, ih (.step base .fst) Ω_c hlook hu hns.1 hnl.1 hstep]
        dsimp only [LLBCSharp.State.update]; rw [hbase]
        dsimp only [GVal.substSymB, substGValWith]
        rw [hno₁_sym, hno₁_loan]
    | _ => cases hlook
  | pairR _ vh ih =>
    intro base v v_bot Ω_c hlook hupd hns hnl hbase
    cases v with
    | pair v₀ v₁ =>
      dsimp only [GHole.updateVal?, Option.map] at hupd
      cases hu : GHole.updateVal? v₁ vh (.bot τ) with
      | none => rw [hu] at hupd; cases hupd
      | some v₁_bot =>
        rw [hu] at hupd; cases hupd
        simp only [GVal.containsSym, Bool.or_eq_false_iff] at hns
        simp only [GVal.containsLoan, Bool.or_eq_false_iff] at hnl
        dsimp only [substGValWith, LLBCSharp.Val.substLoan] at hbase
        have hstep : Ω_c.lookup (.step base .snd) =
            some ((substGValWith true loanOf θ v₁).substLoan (loanOf σ_new) (loanOf σ_old)) := by
          dsimp only [LLBCSharp.State.lookup]; rw [hbase]
        have hno₀_sym := gVal_substSymB_of_noSymB σ_new σ_old v₀
          (gVal_noSymB_of_not_containsSym σ_old v₀ hns.1)
        have hno₀_loan := substGValWith_substLoan_of_noSym_noLoan loanOf θ σ_old (loanOf σ_new)
          hle v₀ hns.1 hnl.1
        rw [substGValHole, ih (.step base .snd) Ω_c hlook hu hns.2 hnl.2 hstep]
        dsimp only [LLBCSharp.State.update]; rw [hbase]
        dsimp only [GVal.substSymB, substGValWith]
        rw [hno₀_sym, hno₀_loan]
    | _ => cases hlook
  | sumLeft vh _ ih =>
    intro base v v_bot Ω_c hlook hupd hns hnl hbase
    cases v with
    | left v₀ τ₁ =>
      dsimp only [GHole.updateVal?, Option.map] at hupd
      cases hu : GHole.updateVal? v₀ vh (.bot τ) with
      | none => rw [hu] at hupd; cases hupd
      | some v₀_bot =>
        rw [hu] at hupd; cases hupd
        dsimp only [substGValWith, LLBCSharp.Val.substLoan] at hbase
        have hstep : Ω_c.lookup (.step base .left) =
            some ((substGValWith true loanOf θ v₀).substLoan (loanOf σ_new) (loanOf σ_old)) := by
          dsimp only [LLBCSharp.State.lookup]; rw [hbase]
        rw [substGValHole, ih (.step base .left) Ω_c hlook hu hns hnl hstep]
        dsimp only [LLBCSharp.State.update]; rw [hbase]; rfl
    | _ => cases hlook
  | sumRight _ vh ih =>
    intro base v v_bot Ω_c hlook hupd hns hnl hbase
    cases v with
    | right τ₀ v₁ =>
      dsimp only [GHole.updateVal?, Option.map] at hupd
      cases hu : GHole.updateVal? v₁ vh (.bot τ) with
      | none => rw [hu] at hupd; cases hupd
      | some v₁_bot =>
        rw [hu] at hupd; cases hupd
        dsimp only [substGValWith, LLBCSharp.Val.substLoan] at hbase
        have hstep : Ω_c.lookup (.step base .right) =
            some ((substGValWith true loanOf θ v₁).substLoan (loanOf σ_new) (loanOf σ_old)) := by
          dsimp only [LLBCSharp.State.lookup]; rw [hbase]
        rw [substGValHole, ih (.step base .right) Ω_c hlook hu hns hnl hstep]
        dsimp only [LLBCSharp.State.update]; rw [hbase]; rfl
    | _ => cases hlook
  | borrowMut _ vh ih =>
    intro base v v_bot Ω_c hlook hupd hns hnl hbase
    cases v with
    | borrowMut ℓ v₀ =>
      dsimp only [GHole.updateVal?, Option.map] at hupd
      cases hu : GHole.updateVal? v₀ vh (.bot τ) with
      | none => rw [hu] at hupd; cases hupd
      | some v₀_bot =>
        rw [hu] at hupd; cases hupd
        simp only [GVal.containsLoan, Bool.or_eq_false_iff] at hnl
        have hne' : (ℓ == loanOf σ_old) = false :=
          beq_false_of_ne (fun h => by subst h; simp at hnl)
        dsimp only [substGValWith, LLBCSharp.Val.substLoan] at hbase
        rw [hne'] at hbase
        have hstep : Ω_c.lookup (.step base .borrowMut) =
            some ((substGValWith true loanOf θ v₀).substLoan (loanOf σ_new) (loanOf σ_old)) := by
          change (match Ω_c.lookup base with | some (.borrowMut _ v) => some v | _ => none) = _
          rw [hbase]
        rw [substGValHole, ih (.step base .borrowMut) Ω_c hlook hu hns hnl.2 hstep]
        dsimp only [LLBCSharp.State.update]; rw [hbase]; rfl
    | _ => cases hlook
  | loanShr _ vh ih =>
    intro base v v_bot Ω_c hlook hupd hns hnl hbase
    cases v with
    | loanShr ℓ v₀ =>
      dsimp only [GHole.updateVal?, Option.map] at hupd
      cases hu : GHole.updateVal? v₀ vh (.bot τ) with
      | none => rw [hu] at hupd; cases hupd
      | some v₀_bot =>
        rw [hu] at hupd; cases hupd
        simp only [GVal.containsLoan, Bool.or_eq_false_iff] at hnl
        have hne' : (ℓ == loanOf σ_old) = false :=
          beq_false_of_ne (fun h => by subst h; simp at hnl)
        dsimp only [substGValWith, LLBCSharp.Val.substLoan] at hbase
        rw [hne'] at hbase
        have hstep : Ω_c.lookup (.step base .loanShr) =
            some ((substGValWith true loanOf θ v₀).substLoan (loanOf σ_new) (loanOf σ_old)) := by
          change (match Ω_c.lookup base with | some (.loanShr _ v) => some v | _ => none) = _
          rw [hbase]
        rw [substGValHole, ih (.step base .loanShr) Ω_c hlook hu hns hnl.2 hstep]
        dsimp only [LLBCSharp.State.update]; rw [hbase]; rfl
    | _ => cases hlook
  | inVar _ _ | inAbs _ _ _ =>
    intro base v v_bot Ω_c hlook _ _ _ _
    simp [GHole.lookupVal?] at hlook

private theorem gState_unpack_substSymBAt {Ω : GState}
    {h : GHole} {σ_old : LLBCSharp.SymId} {τ : GTy}
    (hlook : Ω.lookupHole? h = some (.symB σ_old τ)) (hnotInAbs : h.insideAbs = false)
    (hunique : (Ω.updateHole? h (.bot τ)).map (·.hasNoEnvOrValsSym σ_old) = some true) :
    ∃ (id : LLBCSharp.Ident) (vh : GHole) (v₀ v₀_bot : GVal),
      h = .inVar id vh ∧
      Ω.lookupIdent? id = some v₀ ∧
      vh.lookupVal? v₀ = some (.symB σ_old τ) ∧
      vh.updateVal? v₀ (.bot τ) = some v₀_bot ∧
      v₀_bot.containsSym σ_old = false ∧
      (∀ id' w, id' ≠ id → Ω.lookupIdent? id' = some w → w.containsSym σ_old = false) ∧
      (∀ A ∈ Ω.abs, ∀ v ∈ A.vals, v.containsSym σ_old = false) := by
  cases h with
  | inAbs _ _ _ => simp [GHole.insideAbs] at hnotInAbs
  | pairL _ _ | pairR _ _ | sumLeft _ _ | sumRight _ _ | borrowMut _ _ | loanShr _ _ | hole =>
    simp [GState.lookupHole?] at hlook
  | inVar id vh =>
    obtain ⟨v₀, hid, hvh⟩ := lookupHole?_some_inVar_iff.mp hlook
    cases hupd : Ω.updateHole? (.inVar id vh) (.bot τ) with
    | none => rw [hupd] at hunique; cases hunique
    | some Ω_bot =>
      rw [hupd] at hunique
      simp only [Option.map_some, Option.some.injEq] at hunique
      obtain ⟨v₁, v₀_bot, hid₁, hvh_upd, rfl⟩ := updateHole?_inVar_iff.mp hupd
      rw [hid] at hid₁; cases hid₁
      simp only [GState.hasNoEnvOrValsSym, Bool.and_eq_true, List.all_eq_true, Prod.forall] at hunique
      have hbot_mem : (id, v₀_bot) ∈ (Ω.setIdent id v₀_bot).env := by
        have hlk : (Ω.setIdent id v₀_bot).lookupIdent? id = some v₀_bot := by
          dsimp only [GState.setIdent, GState.lookupIdent?]
          rw [assocSet_lookup]; simp
        exact mem_of_lookup_eq_some _ hlk
      refine ⟨id, vh, v₀, v₀_bot, rfl, hid, hvh, hvh_upd, ?_, ?_, ?_⟩
      · have hno := hunique.1 id v₀_bot hbot_mem
        exact Bool.eq_false_iff.mpr fun h => by simp [h] at hno
      · intro id' w hne hid'
        have hnef : (id' == id) = false := beq_false_of_ne hne
        have hlk' : (Ω.setIdent id v₀_bot).lookupIdent? id' = some w := by
          dsimp only [GState.setIdent, GState.lookupIdent?]
          rw [assocSet_lookup, hnef]
          exact hid'
        have hno := hunique.1 id' w (mem_of_lookup_eq_some _ hlk')
        exact Bool.eq_false_iff.mpr fun h => by simp [h] at hno
      · intro A hA v hv
        have hno := hunique.2 A hA v hv
        exact Bool.eq_false_iff.mpr fun h => by simp [h] at hno

private theorem substGStateWith_substSymB_regime1 (expandRefMut : Bool)
    (loanOf : LLBCSharp.SymId → LLBC.Loan) {tps : List TyParamDecl} {fnRegs : List LLBC.RegionVar}
    {θ : TySubst} (hval : ValidTySubst tps fnRegs θ)
    (himp_uniq : ∀ tp ∈ tps, ∀ tp' ∈ tps, tp'.id ≠ tp.id →
      tp.implicitRegion.isSome → tp'.implicitRegion ≠ tp.implicitRegion)
    {Ω : GState} {h : GHole} (σ_new σ_old : LLBCSharp.SymId) {τ : GTy}
    (her : ErasedAbsEmptyVals tps θ Ω)
    (hlook : Ω.lookupHole? h = some (.symB σ_old τ)) (hnotInAbs : h.insideAbs = false)
    (hunique : (Ω.updateHole? h (.bot τ)).map (·.hasNoEnvOrValsSym σ_old) = some true)
    (hprojsTy : ∀ A ∈ Ω.abs, ∀ p ∈ A.projs, p.containsSym σ_old = true →
      A.isImplicit = true ∧ p.ty = τ ∧ ∀ r ∈ p.regions, r ∈ τ.allRegionsGen tps)
    (hnr : τ.noRawPtrRegionsStrictGen tps = true)
    (hb : (substGTySym θ τ).hasBorrows = false) :
    (substGStateWith expandRefMut loanOf tps θ Ω).update (substGHole h)
        (.sym σ_new (substGTySym θ τ)) =
      some (substGStateWith expandRefMut loanOf tps θ (Ω.substSymB σ_new σ_old)) := by
  obtain ⟨id, vh, v₀, v₀_bot, rfl, hid, hvh, hvh_upd, hbot_ns, hother_ns, habs_ns⟩ :=
    gState_unpack_substSymBAt hlook hnotInAbs hunique
  obtain ⟨v₀_sym, hv₀_upd, hv₀_eq⟩ :=
    gVal_updateVal?_sym_of_substSymB expandRefMut loanOf θ σ_new σ_old τ hb vh hvh hvh_upd hbot_ns
  have hupd_g : Ω.updateHole? (.inVar id vh) (.sym σ_new τ) = some (Ω.setIdent id v₀_sym) :=
    updateHole?_inVar_iff.mpr ⟨v₀, v₀_sym, hid, hv₀_upd, rfl⟩
  have hupd_c := substGStateWith_updateHole? expandRefMut loanOf tps θ her
    (GHole.uniqueAbsIn_of_insideAbs_false Ω hnotInAbs) hupd_g
  have hsym_c : substGValWith expandRefMut loanOf θ (.sym σ_new τ) =
      .sym σ_new (substGTySym θ τ) := rfl
  rw [hsym_c] at hupd_c
  rw [hupd_c]
  congr 1
  apply LLBCSharp.State.ext
  · intro id'
    rw [substGStateWith_lookupIdent?, substGStateWith_lookupIdent?]
    dsimp only [GState.substSymB, GState.setIdent, GState.lookupIdent?] at hid ⊢
    rw [list_lookup_map_snd, assocSet_lookup]
    by_cases heq : id' = id
    · subst heq
      simp only [beq_self_eq_true, ↓reduceIte]
      rw [hid]
      dsimp only [Option.map_some]
      rw [hv₀_eq]
    · have hnef : (id' == id) = false := beq_false_of_ne heq
      simp only [hnef, Bool.false_eq_true, ↓reduceIte]
      cases hl' : Ω.env.lookup id' with
      | none => rfl
      | some w =>
        have hns := hother_ns id' w heq hl'
        simp only [Option.map_some]
        rw [gVal_substSymB_of_noSymB σ_new σ_old w (gVal_noSymB_of_not_containsSym σ_old w hns)]
  · dsimp only [substGStateWith, GState.setIdent, GState.substSymB]
    have hkept :
        ((Ω.abs.map (GRegionAbs.substSymB σ_new σ_old)).filter
            (fun B => !B.isErased tps θ)).map GRegionAbs.absId =
          (Ω.abs.filter (fun B => !B.isErased tps θ)).map GRegionAbs.absId := by
      induction Ω.abs with
      | nil => rfl
      | cons B Bs ih =>
        have herB : (B.substSymB σ_new σ_old).isErased tps θ = B.isErased tps θ := rfl
        have hidB : (B.substSymB σ_new σ_old).absId = B.absId := rfl
        simp only [List.map_cons, List.filter_cons, herB]
        cases !B.isErased tps θ <;> simp [hidB, ih]
    rw [hkept, List.filterMap_map]
    refine list_filterMap_congr Ω.abs _ _ fun A hA => ?_
    dsimp only [Function.comp_def, substGRegionAbsWith?]
    have herA : (A.substSymB σ_new σ_old).isErased tps θ = A.isErased tps θ := rfl
    rw [herA]
    cases hAer : A.isErased tps θ
    · simp only [Bool.false_eq_true, ↓reduceIte]
      congr 1
      dsimp only [GRegionAbs.substSymB]
      congr 1
      · simp only [List.map_map]
        congr 1
        · refine List.map_congr_left fun v hv => ?_
          dsimp only [Function.comp_def]
          rw [gVal_substSymB_of_noSymB σ_new σ_old v
            (gVal_noSymB_of_not_containsSym σ_old v (habs_ns A hA v hv))]
        · cases expandRefMut
          · rfl
          · simp only [↓reduceIte, List.filterMap_map]
            refine list_filterMap_congr A.projs _ _ fun p hp => ?_
            dsimp only [Function.comp_def]
            by_cases hc : p.containsSym σ_old
            · obtain ⟨_, hpty, _⟩ := hprojsTy A hA p hp hc
              cases p with
              | projBorrows _ τ_p _ =>
                dsimp only [GAbsProj.ty] at hpty
                dsimp only [GAbsProj.substSymB]
                rw [hpty]
                cases hτ : substGTySym θ τ <;> dsimp only
                all_goals
                  first
                  | (rw [hτ] at hb; simp [LLBCSharp.Ty.hasBorrows] at hb)
                  | rfl
              | projLoans _ τ_p _ =>
                dsimp only [GAbsProj.ty] at hpty
                dsimp only [GAbsProj.substSymB]
                rw [hpty]
                cases hτ : substGTySym θ τ <;> dsimp only
                all_goals
                  first
                  | (rw [hτ] at hb; simp [LLBCSharp.Ty.hasBorrows] at hb)
                  | rfl
              | pendingProjLoans _ _ _ | pendingProjBorrows _ _ _ =>
                simp [GAbsProj.containsSym] at hc
            · rw [gAbsProj_substSymB_of_not_containsSym (σ_new := σ_new) (Bool.eq_false_iff.mpr hc)]
      · cases expandRefMut <;> simp only [Bool.false_eq_true, ↓reduceIte, List.filterMap_map] <;>
        · refine list_filterMap_congr A.projs _ _ fun p hp => ?_
          dsimp only [Function.comp_def]
          by_cases hc : p.containsSym σ_old
          · obtain ⟨_, _, hpregs⟩ := hprojsTy A hA p hp hc
            have hmap_emp : ∀ r ∈ p.regions, mapRegion tps θ r = [] := fun r hr =>
              allRegionsGen_mapRegion_empty hval himp_uniq τ hnr hb r (hpregs r hr)
            have hR_emp : (p.regions.flatMap (mapRegion tps θ)).isEmpty = true := by
              rw [List.isEmpty_iff, List.flatMap_eq_nil_iff]
              exact hmap_emp
            cases p with
            | projBorrows _ _ R | projLoans _ _ R =>
              dsimp only [GAbsProj.regions] at hR_emp
              simp [GAbsProj.substSymB, substGAbsProj?, hR_emp]
            | pendingProjLoans _ _ _ | pendingProjBorrows _ _ _ =>
              simp [GAbsProj.containsSym] at hc
          · rw [gAbsProj_substSymB_of_not_containsSym (σ_new := σ_new) (Bool.eq_false_iff.mpr hc)]
    · rfl

private theorem substGStateWith_substSymB_regime2
    (loanOf : LLBCSharp.SymId → LLBC.Loan) (tps : List TyParamDecl) (θ : TySubst)
    {Ω : GState} {h : GHole} (σ_new σ_old : LLBCSharp.SymId) {τ : GTy}
    {ρ_r : LLBC.RegionVar} {τ_in : LLBCSharp.Ty}
    (hlook : Ω.lookupHole? h = some (.symB σ_old τ)) (hnotInAbs : h.insideAbs = false)
    (hunique : (Ω.updateHole? h (.bot τ)).map (·.hasNoEnvOrValsSym σ_old) = some true)
    (hprojsTy : ∀ A ∈ Ω.abs, ∀ p ∈ A.projs, p.containsSym σ_old = true →
      A.isImplicit = true ∧ p.ty = τ ∧ ∀ r ∈ p.regions, r ∈ τ.allRegionsGen tps)
    (hτ : substGTySym θ τ = .refMut ρ_r τ_in) (htb : τ_in.hasBorrows = false)
    (hle : ∀ σ, σ ≠ σ_old → loanOf σ ≠ loanOf σ_old)
    (hnoLoan : ∀ A ∈ Ω.abs, ∀ v ∈ A.vals, v.containsLoan (loanOf σ_old) = false)
    (hnoLoanProjs : ∀ A ∈ Ω.abs, ∀ p ∈ A.projs, p.containsLoan (loanOf σ_old) = false)
    (hnoLoanEnv : ∀ id' w, id' ≠ (match h with | .inVar id _ => id | _ => .unnamed 0) →
      Ω.lookupIdent? id' = some w → w.containsLoan (loanOf σ_old) = false)
    (hnoLoanBot : ∃ Ω_b, Ω.updateHole? h (.bot τ) = some Ω_b ∧
      ∀ v_b, (match h with | .inVar id _ => Ω_b.lookupIdent? id = some v_b | _ => False) →
        v_b.containsLoan (loanOf σ_old) = false) :
    ((substGStateWith true loanOf tps θ Ω).substLoan (loanOf σ_new) (loanOf σ_old)).update
        (.step (substGHole h) .borrowMut) (.sym σ_new τ_in) =
      some (substGStateWith true loanOf tps θ (Ω.substSymB σ_new σ_old)) := by
  obtain ⟨id, vh, v₀, v₀_bot, rfl, hid, hvh, hvh_upd, hbot_ns, hother_ns, habs_ns⟩ :=
    gState_unpack_substSymBAt hlook hnotInAbs hunique
  obtain ⟨Ω_b, hupd_b, hv_b_nl⟩ := hnoLoanBot
  have hupd_b_eq : Ω.updateHole? (.inVar id vh) (.bot τ) = some (Ω.setIdent id v₀_bot) :=
    updateHole?_inVar_iff.mpr ⟨v₀, v₀_bot, hid, hvh_upd, rfl⟩
  rw [hupd_b_eq] at hupd_b; cases hupd_b
  have hbot_nl : v₀_bot.containsLoan (loanOf σ_old) = false := by
    apply hv_b_nl
    dsimp only [GState.setIdent, GState.lookupIdent?]
    rw [assocSet_lookup]; simp
  have hbase : ((substGStateWith true loanOf tps θ Ω).substLoan (loanOf σ_new) (loanOf σ_old)).lookup (.id id) =
      some ((substGValWith true loanOf θ v₀).substLoan (loanOf σ_new) (loanOf σ_old)) := by
    simp [LLBCSharp.State.lookup, LLBCSharp.State.substLoan_apply, substGStateWith_lookupIdent?, hid]
  rw [substGHole, state_update_substGValHole_expand_of_substSymB loanOf θ σ_new σ_old τ ρ_r τ_in
      hτ htb hle vh (.id id) _ hvh hvh_upd hbot_ns hbot_nl hbase]
  dsimp only [LLBCSharp.State.update]
  refine congrArg some ?_
  apply LLBCSharp.State.ext
  · intro id'
    rw [LLBCSharp.State.set_apply, substGStateWith_lookupIdent?]
    dsimp only [GState.substSymB, GState.lookupIdent?] at hid ⊢
    rw [list_lookup_map_snd]
    by_cases heq : id' = id
    · subst heq
      simp only [beq_self_eq_true, ↓reduceIte]
      rw [hid]; rfl
    · have hnef : (id' == id) = false := beq_false_of_ne heq
      simp only [hnef, Bool.false_eq_true, ↓reduceIte, LLBCSharp.State.substLoan_apply,
        substGStateWith_lookupIdent?]
      dsimp only [GState.lookupIdent?]
      cases hl' : Ω.env.lookup id' with
      | none => rfl
      | some w =>
        have hns := hother_ns id' w heq hl'
        have hnl := hnoLoanEnv id' w heq hl'
        simp only [Option.map_some]
        rw [substGValWith_substLoan_of_noSym_noLoan loanOf θ σ_old (loanOf σ_new) hle w hns hnl,
          gVal_substSymB_of_noSymB σ_new σ_old w (gVal_noSymB_of_not_containsSym σ_old w hns)]
  · dsimp only [LLBCSharp.State.set_abs, LLBCSharp.State.substLoan, substGStateWith, GState.substSymB]
    have hkept :
        ((Ω.abs.map (GRegionAbs.substSymB σ_new σ_old)).filter
            (fun B => !B.isErased tps θ)).map GRegionAbs.absId =
          (Ω.abs.filter (fun B => !B.isErased tps θ)).map GRegionAbs.absId := by
      induction Ω.abs with
      | nil => rfl
      | cons B Bs ih =>
        have herB : (B.substSymB σ_new σ_old).isErased tps θ = B.isErased tps θ := rfl
        have hidB : (B.substSymB σ_new σ_old).absId = B.absId := rfl
        simp only [List.map_cons, List.filter_cons, herB]
        cases !B.isErased tps θ <;> simp [hidB, ih]
    rw [hkept, List.filterMap_map, list_map_filterMap]
    refine list_filterMap_congr Ω.abs _ _ fun A hA => ?_
    dsimp only [Function.comp_def, substGRegionAbsWith?]
    have herA : (A.substSymB σ_new σ_old).isErased tps θ = A.isErased tps θ := rfl
    rw [herA]
    cases hAer : A.isErased tps θ
    · simp only [Bool.false_eq_true, ↓reduceIte, Option.map_some]
      congr 1
      dsimp only [LLBCSharp.RegionAbs.substLoan, GRegionAbs.substSymB]
      congr 1
      · simp only [List.map_append, List.map_map]
        congr 1
        · refine List.map_congr_left fun v hv => ?_
          dsimp only [Function.comp_def]
          have hns := habs_ns A hA v hv
          have hnl := hnoLoan A hA v hv
          rw [substGValWith_substLoan_of_noSym_noLoan loanOf θ σ_old (loanOf σ_new) hle v hns hnl,
            gVal_substSymB_of_noSymB σ_new σ_old v (gVal_noSymB_of_not_containsSym σ_old v hns)]
        · simp only [List.map_filterMap, List.filterMap_map]
          refine list_filterMap_congr A.projs _ _ fun p hp => ?_
          dsimp only [Function.comp_def]
          by_cases hc : p.containsSym σ_old
          · obtain ⟨_, hpty, _⟩ := hprojsTy A hA p hp hc
            cases p with
            | projBorrows σ_p τ_p R_p =>
              dsimp only [GAbsProj.containsSym] at hc
              have hσ : σ_p = σ_old := (beq_iff_eq.mp hc).symm
              subst hσ
              dsimp only [GAbsProj.ty] at hpty
              subst hpty
              dsimp only [GAbsProj.substSymB]
              rw [hτ]; simp only [htb, Bool.not_false, Bool.and_true]
              cases (R_p.flatMap (mapRegion tps θ)).isEmpty <;>
                simp [LLBCSharp.Val.substLoan]
            | projLoans σ_p τ_p R_p =>
              dsimp only [GAbsProj.containsSym] at hc
              have hσ : σ_p = σ_old := (beq_iff_eq.mp hc).symm
              subst hσ
              dsimp only [GAbsProj.ty] at hpty
              subst hpty
              dsimp only [GAbsProj.substSymB]
              rw [hτ]; simp only [htb, Bool.not_false, Bool.and_true]
              cases (R_p.flatMap (mapRegion tps θ)).isEmpty <;>
                simp [LLBCSharp.Val.substLoan]
            | pendingProjLoans _ _ _ | pendingProjBorrows _ _ _ =>
              simp [GAbsProj.containsSym] at hc
          · rw [gAbsProj_substSymB_of_not_containsSym (σ_new := σ_new) (Bool.eq_false_iff.mpr hc)]
            cases p with
            | projBorrows σ_p τ_p R_p =>
              dsimp only [GAbsProj.containsSym] at hc
              have hne' : (loanOf σ_p == loanOf σ_old) = false :=
                beq_false_of_ne (hle σ_p (fun h => by subst h; simp at hc))
              cases substGTySym θ τ_p <;> dsimp only
              all_goals
                first
                | rfl
                | (split <;> simp [LLBCSharp.Val.substLoan, hne'])
            | projLoans σ_p τ_p R_p =>
              dsimp only [GAbsProj.containsSym] at hc
              have hne' : (loanOf σ_p == loanOf σ_old) = false :=
                beq_false_of_ne (hle σ_p (fun h => by subst h; simp at hc))
              cases substGTySym θ τ_p <;> dsimp only
              all_goals
                first
                | rfl
                | (split <;> simp [LLBCSharp.Val.substLoan, hne'])
            | pendingProjLoans _ _ _ | pendingProjBorrows _ _ _ => rfl
      · simp only [List.filterMap_map, list_map_filterMap]
        refine list_filterMap_congr A.projs _ _ fun p hp => ?_
        dsimp only [Function.comp_def]
        by_cases hc : p.containsSym σ_old
        · obtain ⟨_, hpty, _⟩ := hprojsTy A hA p hp hc
          cases p with
          | projBorrows _ τ_p R_p | projLoans _ τ_p R_p =>
            dsimp only [GAbsProj.ty] at hpty
            dsimp only [GAbsProj.substSymB]
            rw [hpty]
            cases hR : (R_p.flatMap (mapRegion tps θ)).isEmpty <;>
              simp [hτ, htb, hR, substGAbsProj?]
          | pendingProjLoans _ _ _ | pendingProjBorrows _ _ _ =>
            simp [GAbsProj.containsSym] at hc
        · rw [gAbsProj_substSymB_of_not_containsSym (σ_new := σ_new) (Bool.eq_false_iff.mpr hc)]
          cases p with
          | projBorrows _ _ R_p | projLoans _ _ R_p =>
            dsimp only [substGAbsProj?]
            split
            · split <;> first | rfl | (split <;> simp [LLBCSharp.AbsProj.substLoan])
            · split <;> simp [LLBCSharp.AbsProj.substLoan]
          | pendingProjLoans ℓ_p _ R_p =>
            have hnl : ℓ_p ≠ loanOf σ_old := fun h => by
              have hnlp := hnoLoanProjs A hA _ hp
              subst h; simp [GAbsProj.containsLoan] at hnlp
            dsimp only [substGAbsProj?]
            split
            · rfl
            · simp [LLBCSharp.AbsProj.substLoan, beq_false_of_ne hnl]
          | pendingProjBorrows ℓ_p _ R_p =>
            have hnl : ℓ_p ≠ loanOf σ_old := fun h => by
              have hnlp := hnoLoanProjs A hA _ hp
              subst h; simp [GAbsProj.containsLoan] at hnlp
            dsimp only [substGAbsProj?]
            split
            · rfl
            · simp [LLBCSharp.AbsProj.substLoan, beq_false_of_ne hnl]
    · rfl

private theorem substGStateWith_substSymB_regime3 (expandRefMut : Bool)
    (loanOf : LLBCSharp.SymId → LLBC.Loan) (tps : List TyParamDecl) (θ : TySubst)
    {Ω : GState} {h : GHole} (σ_new σ_old : LLBCSharp.SymId) {τ : GTy}
    (hlook : Ω.lookupHole? h = some (.symB σ_old τ)) (hnotInAbs : h.insideAbs = false)
    (hunique : (Ω.updateHole? h (.bot τ)).map (·.hasNoEnvOrValsSym σ_old) = some true)
    (hprojsTy : ∀ A ∈ Ω.abs, ∀ p ∈ A.projs, p.containsSym σ_old = true →
      A.isImplicit = true ∧ p.ty = τ ∧ ∀ r ∈ p.regions, r ∈ τ.allRegionsGen tps)
    (hhb : (substGTySym θ τ).hasBorrows = true)
    (hnoExp : expandRefMut = false ∨
      (match substGTySym θ τ with | .refMut _ τ_in => τ_in.hasBorrows | _ => true) = true) :
    substGStateWith expandRefMut loanOf tps θ (Ω.substSymB σ_new σ_old) =
      (substGStateWith expandRefMut loanOf tps θ Ω).substSymB σ_new σ_old := by
  have hnoExp' : (if expandRefMut then
      match substGTySym θ τ with | .refMut _ τ_in => τ_in.hasBorrows | _ => (substGTySym θ τ).hasBorrows
    else (substGTySym θ τ).hasBorrows) = true := by
    cases he : expandRefMut
    · simp [hhb]
    · rcases hnoExp with hf | hm
      · rw [he] at hf; cases hf
      · simp only [↓reduceIte]
        generalize hτeq : substGTySym θ τ = τ_c at hm ⊢
        have hhb' : τ_c.hasBorrows = true := hτeq ▸ hhb
        cases τ_c with
        | refMut _ _ => exact hm
        | _ => exact hhb'
  obtain ⟨id, vh, v₀, v₀_bot, rfl, hid, hvh, hvh_upd, hbot_ns, hother_ns, habs_ns⟩ :=
    gState_unpack_substSymBAt hlook hnotInAbs hunique
  apply LLBCSharp.State.ext
  · intro id'
    rw [substGStateWith_lookupIdent?, LLBCSharp.State.substSymB_apply, substGStateWith_lookupIdent?]
    dsimp only [GState.substSymB, GState.lookupIdent?] at hid ⊢
    rw [list_lookup_map_snd]
    by_cases heq : id' = id
    · subst heq
      rw [hid, Option.map_some, Option.map_some, Option.map_some]
      exact congrArg some (substGValWith_substSymB expandRefMut loanOf θ σ_new σ_old
        (symBorrowsValidFor_of_valHole expandRefMut θ σ_old τ hnoExp' vh hvh hvh_upd hbot_ns))
    · cases hl' : Ω.env.lookup id' with
      | none => rfl
      | some w =>
        have hns := hother_ns id' w heq hl'
        have hno := gVal_noSymB_of_not_containsSym σ_old w hns
        have hsb := symBorrowsValidFor_of_noSymB expandRefMut θ σ_old w hno
        rw [Option.map_some, Option.map_some, Option.map_some]
        exact congrArg some (substGValWith_substSymB expandRefMut loanOf θ σ_new σ_old hsb)
  · dsimp only [substGStateWith, GState.substSymB, LLBCSharp.State.substSymB]
    have hkept :
        ((Ω.abs.map (GRegionAbs.substSymB σ_new σ_old)).filter
            (fun B => !B.isErased tps θ)).map GRegionAbs.absId =
          (Ω.abs.filter (fun B => !B.isErased tps θ)).map GRegionAbs.absId := by
      induction Ω.abs with
      | nil => rfl
      | cons B Bs ih =>
        have herB : (B.substSymB σ_new σ_old).isErased tps θ = B.isErased tps θ := rfl
        have hidB : (B.substSymB σ_new σ_old).absId = B.absId := rfl
        simp only [List.map_cons, List.filter_cons, herB]
        cases !B.isErased tps θ <;> simp [hidB, ih]
    rw [hkept, List.filterMap_map, list_map_filterMap]
    refine list_filterMap_congr Ω.abs _ _ fun A hA => ?_
    dsimp only [Function.comp_def, substGRegionAbsWith?]
    have herA : (A.substSymB σ_new σ_old).isErased tps θ = A.isErased tps θ := rfl
    rw [herA]
    cases hAer : A.isErased tps θ
    · simp only [Bool.false_eq_true, ↓reduceIte, Option.map_some]
      congr 1
      dsimp only [GRegionAbs.substSymB, LLBCSharp.RegionAbs.substSymB]
      congr 1
      · simp only [List.map_append, List.map_map]
        congr 1
        · refine List.map_congr_left fun v hv => ?_
          dsimp only [Function.comp_def]
          have hno := gVal_noSymB_of_not_containsSym σ_old v (habs_ns A hA v hv)
          exact substGValWith_substSymB expandRefMut loanOf θ σ_new σ_old
            (symBorrowsValidFor_of_noSymB expandRefMut θ σ_old v hno)
        · cases he : expandRefMut
          · rfl
          · simp only [↓reduceIte, List.map_filterMap, List.filterMap_map]
            refine list_filterMap_congr A.projs _ _ fun p hp => ?_
            dsimp only [Function.comp_def]
            by_cases hc : p.containsSym σ_old
            · obtain ⟨_, hpty, _⟩ := hprojsTy A hA p hp hc
              cases p with
              | projBorrows _ τ_p _ =>
                dsimp only [GAbsProj.ty] at hpty
                dsimp only [GAbsProj.substSymB]
                rw [hpty]
                cases hτ : substGTySym θ τ with
                | refMut _ τ_in =>
                  have htb : τ_in.hasBorrows = true := by
                    rcases hnoExp with hf | hm
                    · rw [he] at hf; cases hf
                    · simpa [hτ] using hm
                  simp only [htb, Bool.not_true, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
                  rfl
                | _ => rfl
              | projLoans _ τ_p _ =>
                dsimp only [GAbsProj.ty] at hpty
                dsimp only [GAbsProj.substSymB]
                rw [hpty]
                cases hτ : substGTySym θ τ with
                | refMut _ τ_in =>
                  have htb : τ_in.hasBorrows = true := by
                    rcases hnoExp with hf | hm
                    · rw [he] at hf; cases hf
                    · simpa [hτ] using hm
                  simp only [htb, Bool.not_true, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
                  rfl
                | _ => rfl
              | pendingProjLoans _ _ _ | pendingProjBorrows _ _ _ =>
                simp [GAbsProj.containsSym] at hc
            · have hcf : p.containsSym σ_old = false := Bool.eq_false_iff.mpr hc
              rw [gAbsProj_substSymB_of_not_containsSym (σ_new := σ_new) hcf]
              cases p with
              | projBorrows _ τ_p _ | projLoans _ τ_p _ =>
                dsimp only
                cases substGTySym θ τ_p <;> dsimp only
                all_goals
                  first
                  | rfl
                  | (split <;> rfl)
              | pendingProjLoans _ _ _ | pendingProjBorrows _ _ _ => rfl
      · cases he : expandRefMut
        · simp only [Bool.false_eq_true, ↓reduceIte, List.filterMap_map, list_map_filterMap]
          refine list_filterMap_congr A.projs _ _ fun p hp => ?_
          dsimp only [Function.comp_def]
          by_cases hc : p.containsSym σ_old
          · obtain ⟨_, hpty, _⟩ := hprojsTy A hA p hp hc
            cases p with
            | projBorrows σ_p τ_p R_p =>
              dsimp only [GAbsProj.containsSym] at hc
              have hσ : σ_p = σ_old := (beq_iff_eq.mp hc).symm
              subst hσ
              dsimp only [GAbsProj.ty] at hpty
              dsimp only [GAbsProj.substSymB, substGAbsProj?]
              rw [hpty]; split <;> simp [LLBCSharp.AbsProj.substSymB]
            | projLoans σ_p τ_p R_p =>
              dsimp only [GAbsProj.containsSym] at hc
              have hσ : σ_p = σ_old := (beq_iff_eq.mp hc).symm
              subst hσ
              dsimp only [GAbsProj.ty] at hpty
              dsimp only [GAbsProj.substSymB, substGAbsProj?]
              rw [hpty]; split <;> simp [LLBCSharp.AbsProj.substSymB]
            | pendingProjLoans _ _ _ | pendingProjBorrows _ _ _ =>
              simp [GAbsProj.containsSym] at hc
          · have hcf : p.containsSym σ_old = false := Bool.eq_false_iff.mpr hc
            rw [gAbsProj_substSymB_of_not_containsSym (σ_new := σ_new) hcf]
            cases p with
            | projBorrows σ_p _ _ | projLoans σ_p _ _ =>
              dsimp only [GAbsProj.containsSym] at hcf
              have hcf' : (σ_p == σ_old) = false :=
                beq_false_of_ne (fun h => by subst h; simp at hcf)
              dsimp only [substGAbsProj?]
              split <;> simp [LLBCSharp.AbsProj.substSymB, hcf']
            | pendingProjLoans _ _ _ | pendingProjBorrows _ _ _ =>
              dsimp only [substGAbsProj?]
              split <;> rfl
        · simp only [↓reduceIte, List.filterMap_map, list_map_filterMap]
          refine list_filterMap_congr A.projs _ _ fun p hp => ?_
          dsimp only [Function.comp_def]
          by_cases hc : p.containsSym σ_old
          · obtain ⟨_, hpty, _⟩ := hprojsTy A hA p hp hc
            cases p with
            | projBorrows σ_p τ_p R_p =>
              dsimp only [GAbsProj.containsSym] at hc
              have hσ : σ_p = σ_old := (beq_iff_eq.mp hc).symm
              subst hσ
              dsimp only [GAbsProj.ty] at hpty
              dsimp only [GAbsProj.substSymB, substGAbsProj?]
              rw [hpty]
              cases hτ : substGTySym θ τ with
              | refMut _ τ_in =>
                have htb : τ_in.hasBorrows = true := by
                  rcases hnoExp with hf | hm
                  · rw [he] at hf; cases hf
                  · simpa [hτ] using hm
                simp only [htb, Bool.not_true, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
                split <;> simp [LLBCSharp.AbsProj.substSymB]
              | _ => dsimp only; split <;> simp [LLBCSharp.AbsProj.substSymB]
            | projLoans σ_p τ_p R_p =>
              dsimp only [GAbsProj.containsSym] at hc
              have hσ : σ_p = σ_old := (beq_iff_eq.mp hc).symm
              subst hσ
              dsimp only [GAbsProj.ty] at hpty
              dsimp only [GAbsProj.substSymB, substGAbsProj?]
              rw [hpty]
              cases hτ : substGTySym θ τ with
              | refMut _ τ_in =>
                have htb : τ_in.hasBorrows = true := by
                  rcases hnoExp with hf | hm
                  · rw [he] at hf; cases hf
                  · simpa [hτ] using hm
                simp only [htb, Bool.not_true, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
                split <;> simp [LLBCSharp.AbsProj.substSymB]
              | _ => dsimp only; split <;> simp [LLBCSharp.AbsProj.substSymB]
            | pendingProjLoans _ _ _ | pendingProjBorrows _ _ _ =>
              simp [GAbsProj.containsSym] at hc
          · have hcf : p.containsSym σ_old = false := Bool.eq_false_iff.mpr hc
            rw [gAbsProj_substSymB_of_not_containsSym (σ_new := σ_new) hcf]
            cases p with
            | projBorrows σ_p τ_p R_p | projLoans σ_p τ_p R_p =>
              dsimp only [GAbsProj.containsSym] at hcf
              have hcf' : (σ_p == σ_old) = false :=
                beq_false_of_ne (fun h => by subst h; simp at hcf)
              dsimp only [substGAbsProj?]
              split
              · split <;> first | rfl | (split <;> simp [LLBCSharp.AbsProj.substSymB, hcf'])
              · split <;> simp [LLBCSharp.AbsProj.substSymB, hcf']
            | pendingProjLoans _ _ _ | pendingProjBorrows _ _ _ =>
              dsimp only [substGAbsProj?]
              split <;> rfl
    · rfl

/-! ## Section 2: `ToAbsGen` & Non-Merge `StateRelGen` Lowering -/

def holeOrFallbackReaderITree {E : Effect} (Ω : LLBCSharp.State) (h : LLBCSharp.Hole)
    (v : LLBCSharp.Val) : SemEnv E → ITree (BaseE ⊕ₑ E) DataVal :=
  match LLBCSharp.holeToITreeState Ω h with
  | some f => f
  | none =>
    match v with
    | .bot τ => fun _ => .ret (LLBCSharp.defaultDataVal τ)
    | _ => fun _ => ITree.ub

private theorem holeToITreeState_eq_none_of_lookup_notInAbs {E : Effect} {Ω : LLBCSharp.State}
    {h : LLBCSharp.Hole} {v : LLBCSharp.Val}
    (hlook : Ω.lookup h = some v) (hna : h.insideAbs = false) (hno : v.hasOuterLoan = false)
    (hnone : LLBCSharp.holeToITreeState (E := E) Ω h = none) :
    ∃ τ, v = .bot τ := by
  obtain ⟨f_h, hf_h⟩ := LLBCSharp.evalHoleITree_ne_none (E := E) hna
  have hstrip : v.stripLoans = v := by
    cases v <;> simp_all [LLBCSharp.Val.hasOuterLoan, LLBCSharp.Val.stripLoans]
  dsimp only [LLBCSharp.holeToITreeState] at hnone
  rw [hlook, Option.map_some, hstrip] at hnone
  cases hv : v with
  | bot τ => exact ⟨τ, rfl⟩
  | loanMut _ _ => simp [hv, LLBCSharp.Val.hasOuterLoan] at hno
  | sym _ _ | symB _ _ => simp [hv] at hnone
  | borrowMut _ w =>
    cases w <;> simp [hv] at hnone
    all_goals rw [hf_h] at hnone; cases hnone
  | lit _ | rawPtr _ _ _ | pair _ _ | left _ _ | right _ _ | borrowShr _ _ | borrowRes _ _
  | loanShr _ _ | ignored _ =>
    simp only [hv] at hnone
    rw [hf_h] at hnone
    cases hnone

private theorem holeOrValITree_holeOrFallback {E : Effect} {Ω : LLBCSharp.State}
    {h : LLBCSharp.Hole} {v : LLBCSharp.Val}
    (hlook : Ω.lookup h = some v) (hna : h.insideAbs = false) (hno : v.hasOuterLoan = false) :
    LLBCSharp.HoleOrValITree (E := E) Ω h v (holeOrFallbackReaderITree Ω h v) := by
  dsimp only [holeOrFallbackReaderITree]
  cases hs : LLBCSharp.holeToITreeState (E := E) Ω h with
  | some f => exact .someHole hs
  | none =>
    obtain ⟨τ, rfl⟩ := holeToITreeState_eq_none_of_lookup_notInAbs hlook hna hno hs
    exact .noneHole hs (.bot τ)

private theorem substGValWith_hasOuterLoan_of_false (expandRefMut : Bool)
    (loanOf : LLBCSharp.SymId → LLBC.Loan) (θ : TySubst) {v : GVal}
    (h : v.hasOuterLoan = false) :
    (substGValWith expandRefMut loanOf θ v).hasOuterLoan = false := by
  rw [substGValWith_hasOuterLoan expandRefMut loanOf θ v, h]

private theorem mapRegion_length_le_one {tps : List TyParamDecl} {fnRegs : List LLBC.RegionVar}
    {θ : TySubst} (hval : ValidTySubst tps fnRegs θ) (r : LLBC.RegionVar) :
    (mapRegion tps θ r).length ≤ 1 := by
  unfold mapRegion
  cases hfind : tps.find? (fun tp => tp.implicitRegion == some r) with
  | none => simp
  | some tp => exact (hval tp (List.mem_of_find?_eq_some hfind)).2.2.2.2.1

private theorem filterMap_projBorrows_of_regions (tps : List TyParamDecl)
    {fnRegs : List LLBC.RegionVar} {θ : TySubst} (hval : ValidTySubst tps fnRegs θ)
    (σ : LLBCSharp.SymId) (τ : GTy) (rs : List LLBC.RegionVar) :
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

private theorem filterMap_nonEmpty_of_flatMap_singleton {tps : List TyParamDecl}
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

mutual
private theorem llbcList_allRegions_eq_nil_of_hasBorrows_false :
    ∀ (l : LLBC.TyList), l.hasBorrows = false → l.allRegions = []
  | .nil, _ => rfl
  | .cons τ l, h => by
    simp only [LLBC.TyList.hasBorrows, Bool.or_eq_false_iff] at h
    simp [LLBC.TyList.allRegions, llbcTy_allRegions_eq_nil_of_hasBorrows_false τ h.1,
      llbcList_allRegions_eq_nil_of_hasBorrows_false l h.2]

private theorem llbcAdt_allRegions_eq_nil_of_hasBorrows_false :
    ∀ (s : LLBC.AdtSpec), s.hasBorrows = false → s.allRegions = []
  | .mk nm args szm1 m fr rs bms, h => by
    simp only [LLBC.AdtSpec.hasBorrows_eq, LLBC.AdtSpec.regionArgs, LLBC.AdtSpec.typeArgs,
      Bool.or_eq_false_iff, Bool.not_eq_false', List.isEmpty_iff] at h
    simp [LLBC.AdtSpec.allRegions, h.1, llbcList_allRegions_eq_nil_of_hasBorrows_false args h.2]

private theorem llbcTy_allRegions_eq_nil_of_hasBorrows_false :
    ∀ (τ : LLBC.Ty), τ.hasBorrows = false → τ.allRegions = []
  | .bool, _ | .int, _ | .unit, _ | .rawPtr _, _ => rfl
  | .pair τ₀ τ₁, h | .sum τ₀ τ₁, h => by
    simp only [LLBC.Ty.hasBorrows, Bool.or_eq_false_iff] at h
    simp [LLBC.Ty.allRegions, llbcTy_allRegions_eq_nil_of_hasBorrows_false τ₀ h.1,
      llbcTy_allRegions_eq_nil_of_hasBorrows_false τ₁ h.2]
  | .ref _ _, h | .refMut _ _, h => by simp [LLBC.Ty.hasBorrows] at h
  | .unsafeCell τ₀, h => llbcTy_allRegions_eq_nil_of_hasBorrows_false τ₀ h
  | .adt s, h => llbcAdt_allRegions_eq_nil_of_hasBorrows_false s h
end

private theorem toSymbolicTy_allRegions_eq_nil_of_hasBorrows_false (τ : LLBC.Ty)
    (h : (LLBCSharp.toSymbolicTy τ).hasBorrows = false) :
    (LLBCSharp.toSymbolicTy τ).allRegions = [] := by
  rw [toSymbolicTy_hasBorrows_eq] at h
  rw [toSymbolicTy_allRegions_eq]
  exact llbcTy_allRegions_eq_nil_of_hasBorrows_false τ h

private theorem substGTySym_refMut_inner_allRegions_nil {θ : TySubst} {τ : GTy}
    {ρ_c : LLBC.RegionVar} {τ_in : LLBCSharp.Ty}
    (hτ : substGTySym θ τ = .refMut ρ_c τ_in) (hbin : τ_in.hasBorrows = false) :
    τ_in.allRegions = [] := by
  have hsym : ∃ t0 : LLBC.Ty, τ_in = LLBCSharp.toSymbolicTy t0 := by
    rw [substGTySym] at hτ
    cases θ' : substGTy θ τ with
    | refMut _ t0 => rw [θ'] at hτ; simp [LLBCSharp.toSymbolicTy] at hτ; exact ⟨t0, hτ.2.symm⟩
    | _ => rw [θ'] at hτ; simp [LLBCSharp.toSymbolicTy] at hτ
  obtain ⟨t0, rfl⟩ := hsym
  exact toSymbolicTy_allRegions_eq_nil_of_hasBorrows_false t0 hbin

private theorem gVal_hasNoBorrowsOrBotGen_subst (expandRefMut : Bool)
    (loanOf : LLBCSharp.SymId → LLBC.Loan) (θ : TySubst) :
    ∀ (v : GVal), v.hasNoBorrowsOrBotGen = true →
      (substGValWith expandRefMut loanOf θ v).hasNoBorrowsOrBot = true := by
  intro v
  induction v with
  | lit l => intro _; cases l <;> rfl
  | unit | loanMut _ _ | sym _ _ => intro _; rfl
  | left _ _ ih | right _ _ ih | loanShr _ _ ih => exact ih
  | pair _ _ ih₀ ih₁ =>
    intro h
    simp only [GVal.hasNoBorrowsOrBotGen, Bool.and_eq_true] at h
    simp [substGValWith, LLBCSharp.Val.hasNoBorrowsOrBot, ih₀ h.1, ih₁ h.2]
  | bot _ | borrowMut _ _ | borrowShr _ _ | resBorrowMut _ _ | symB _ _ | ignored _ =>
    intro h; simp [GVal.hasNoBorrowsOrBotGen] at h

private theorem gVal_preservesExactTy_of_hasNoBorrowsOrBotGen (expandRefMut : Bool) (θ : TySubst) :
    ∀ (v : GVal), v.hasNoBorrowsOrBotGen = true → v.preservesExactTy expandRefMut θ = true := by
  intro v
  induction v with
  | lit _ | unit | loanMut _ _ | sym _ _ => intro _; rfl
  | left _ _ ih | right _ _ ih | loanShr _ _ ih => exact ih
  | pair _ _ ih₀ ih₁ =>
    intro h
    simp only [GVal.hasNoBorrowsOrBotGen, Bool.and_eq_true] at h
    simp [GVal.preservesExactTy, ih₀ h.1, ih₁ h.2]
  | bot _ | borrowMut _ _ | borrowShr _ _ | resBorrowMut _ _ | symB _ _ | ignored _ =>
    intro h; simp [GVal.hasNoBorrowsOrBotGen] at h

private theorem toAbsGen_mutBorrow_projs_nil {tps : List TyParamDecl} :
    ∀ {v : GVal} {As : List GRegionAbs},
      v.hasNoBorrowsOrBotGen = true → ToAbsGen tps v As →
        ∀ A ∈ As, A.projs = [] ∧ A.isImplicit = false := by
  intro v As hno hta
  induction hta with
  | empty _ => intro A hA; cases hA
  | plain _ _ _ _ => intro A hA; simp only [List.mem_singleton] at hA; subst hA; exact ⟨rfl, rfl⟩
  | sumLeft _ ih => exact ih hno
  | sumRight _ ih => exact ih hno
  | pair _ _ _ ih₀ ih₁ =>
    simp only [GVal.hasNoBorrowsOrBotGen, Bool.and_eq_true] at hno
    intro A hA
    rcases List.mem_append.mp hA with hm | hm
    · exact ih₀ hno.1 A hm
    · exact ih₁ hno.2 A hm
  | sharedLoan _ _ _ _ _ | mutLoan _ _ _ _ _ =>
    intro A hA; simp only [List.mem_singleton] at hA; subst hA; exact ⟨rfl, rfl⟩
  | sharedBorrow _ _ _ _ _ | mutBorrow _ _ _ _ _ _ _ _ | symB _ _ _ _ _ _ _ _ _ _ =>
    simp [GVal.hasNoBorrowsOrBotGen] at hno

theorem toAbsGen_erasedAbsEmptyVals {tps : List TyParamDecl} {θ : TySubst} :
    ∀ {v : GVal} {As : List GRegionAbs}, ToAbsGen tps v As →
      ∀ A ∈ As, A.isErased tps θ = true →
        A.vals = [] ∧ ∀ p ∈ A.projs, substGAbsProj? tps θ p = none
  | _, _, .empty _, A, hA, _ => by cases hA
  | _, _, .plain _ _ _ _, A, hA, her => by
    simp only [List.mem_singleton] at hA; subst hA; simp [GRegionAbs.isErased] at her
  | _, _, .sumLeft hi, A, hA, her => toAbsGen_erasedAbsEmptyVals hi A hA her
  | _, _, .sumRight hi, A, hA, her => toAbsGen_erasedAbsEmptyVals hi A hA her
  | _, _, .pair h₀ h₁ _, A, hA, her => by
    rcases List.mem_append.mp hA with hm | hm
    · exact toAbsGen_erasedAbsEmptyVals h₀ A hm her
    · exact toAbsGen_erasedAbsEmptyVals h₁ A hm her
  | _, _, .sharedBorrow _ _ _ _ _, A, hA, her | _, _, .sharedLoan _ _ _ _ _, A, hA, her
  | _, _, .mutLoan _ _ _ _ _, A, hA, her | _, _, .mutBorrow _ _ _ _ _ _ _ _, A, hA, her => by
    simp only [List.mem_singleton] at hA; subst hA; simp [GRegionAbs.isErased] at her
  | _, _, .symB absId regions σ τ _ _ _ _ _ _, A, hA, her => by
    simp only [List.mem_singleton] at hA; subst hA
    simp only [GRegionAbs.isErased, Bool.true_and, List.isEmpty_iff, List.flatMap_eq_nil_iff] at her
    refine ⟨rfl, ?_⟩
    intro p hp
    rw [List.mem_map] at hp
    rcases hp with ⟨r, hr, rfl⟩
    simp [substGAbsProj?, her r hr]

private theorem gTy_flatMut_subst {tps : List TyParamDecl} {fnRegs : List LLBC.RegionVar}
    {θ : TySubst} (hval : ValidTySubst tps fnRegs θ) :
    ∀ {τ : GTy}, τ.flatMutGen tps = true → (substGTySym θ τ).flatMut = true :=
  substGTySym_flatMut_of_gen hval

private theorem substGTyList_hasBorrows_false_of_nil {tps : List TyParamDecl}
    {fnRegs : List LLBC.RegionVar} {θ : TySubst} (hval : ValidTySubst tps fnRegs θ) :
    ∀ (l : GTyList), l.hasBorrowsOf tps = false → (substGTyList θ l).hasBorrows = false
  | .nil, _ => rfl
  | .cons hd tl, h => by
    simp only [GTyList.hasBorrowsOf, Bool.or_eq_false_iff] at h
    have hhd := substGTySym_hasBorrows_false_of_hasBorrowsOf_false hval h.1
    rw [substGTySym, toSymbolicTy_hasBorrows_eq] at hhd
    simp [substGTyList, LLBC.TyList.hasBorrows, hhd,
      substGTyList_hasBorrows_false_of_nil hval tl h.2]

private theorem gTy_isFlatSymForget_subst {tps : List TyParamDecl} {fnRegs : List LLBC.RegionVar}
    {θ : TySubst} (hval : ValidTySubst tps fnRegs θ) :
    ∀ {τ : GTy}, τ.isFlatSymForgetGen tps = true → (substGTySym θ τ).isFlatSymForget = true
  | .bool, _ | .int, _ | .unit, _ | .rawPtr _, _ | .ref _ _, _ | .refMut _ _, _ => rfl
  | .pair τ₀ τ₁, h => by
    simp only [GTy.isFlatSymForgetGen, Bool.and_eq_true] at h
    simp [substGTySym_pair, LLBCSharp.Ty.isFlatSymForget,
      gTy_isFlatSymForget_subst hval h.1, gTy_isFlatSymForget_subst hval h.2]
  | .sum τ₀ τ₁, h => by
    simp only [GTy.isFlatSymForgetGen, Bool.and_eq_true] at h
    simp [substGTySym_sum, LLBCSharp.Ty.isFlatSymForget,
      gTy_isFlatSymForget_subst hval h.1, gTy_isFlatSymForget_subst hval h.2]
  | .unsafeCell _, h => by simp [GTy.isFlatSymForgetGen] at h
  | .adt s, h => by
    cases s with
    | mk nm args szm1 m fr se sy cp rs bms =>
      simp only [GTy.isFlatSymForgetGen, GAdtSpec.typeArgs, Bool.not_eq_true'] at h
      have hargs := substGTyList_hasBorrows_false_of_nil hval args h
      simp [substGTySym, substGTy, LLBCSharp.toSymbolicTy, LLBCSharp.Ty.isFlatSymForget,
        substGAdtSpec, LLBC.AdtSpec.typeArgs, hargs]
  | .tvar α, h => by
    dsimp only [GTy.isFlatSymForgetGen] at h
    cases hfind : tps.find? (·.id == α) with
    | none => rw [hfind] at h; cases h
    | some tp =>
      have hmem := List.mem_of_find?_eq_some hfind
      have heq : tp.id = α := beq_iff_eq.mp (List.find?_some (p := fun tp : TyParamDecl => tp.id == α) hfind)
      rw [← heq]
      exact (hval tp hmem).2.2.1

/-- Computably synthesize the `SemEnv E` continuation transformation for a `ToAbsGen` derivation
    lowered under `(expandRefMut, loanOf, tps, θ, keptIds)`. -/
def synthToAbsGenITree {E : Effect} {R : Type}
    (expandRefMut : Bool) (loanOf : LLBCSharp.SymId → LLBC.Loan)
    (tps : List TyParamDecl) (θ : TySubst) (keptIds : List LLBCSharp.AbsId)
    (m_u : SemEnv E → ITree (BaseE ⊕ₑ E) DataVal) :
    {v : GVal} → {As : List GRegionAbs} → ToAbsGen tps v As →
      ContITree E R → ContITree E R
  | _, _, .empty _, k => k
  | _, _, .plain absId _ _ _, k =>
    fun ρ => k (ρ.setBack absId (fun _ => .ret []))
  | _, _, .sumLeft hinner, k =>
    synthToAbsGenITree expandRefMut loanOf tps θ keptIds
      (fun ρ => ITree.bind (m_u ρ) (fun | .inl dv' => .ret dv' | _ => ITree.ub))
      hinner k
  | _, _, .sumRight hinner, k =>
    synthToAbsGenITree expandRefMut loanOf tps θ keptIds
      (fun ρ => ITree.bind (m_u ρ) (fun | .inr dv' => .ret dv' | _ => ITree.ub))
      hinner k
  | _, _, .pair h₀ h₁ _, k =>
    let k_r := synthToAbsGenITree expandRefMut loanOf tps θ keptIds
      (fun ρ => ITree.bind (m_u ρ) (fun | .pair _ dv_r => .ret dv_r | _ => ITree.ub))
      h₁ k
    synthToAbsGenITree expandRefMut loanOf tps θ keptIds
      (fun ρ => ITree.bind (m_u ρ) (fun | .pair dv_l _ => .ret dv_l | _ => ITree.ub))
      h₀ k_r
  | _, _, .sharedBorrow absId _ _ _ _, k =>
    fun ρ => k (ρ.setBack absId (fun _ => .ret []))
  | _, _, .sharedLoan absId _ _ v _, k =>
    LLBCSharp.synthesizeToAbsSharedLoanITree m_u (substGValWith expandRefMut loanOf θ v) absId k
  | _, _, .mutLoan absId _ _ _ _, k =>
    fun ρ => k (ρ.setBack absId (fun _ => .ret []))
  | _, _, .mutBorrow (v := v) (As := As) absId _ _ _ _ _ _ _, k =>
    LLBCSharp.synthesizeToAbsMutBorrowITree m_u (substGValWith expandRefMut loanOf θ v)
      (As.filterMap (substGRegionAbsWith? expandRefMut loanOf tps θ keptIds)) absId k
  | _, _, .symB absId _ σ τ _ _ _ _ _ _, k =>
    let τ_c := substGTySym θ τ
    if !τ_c.hasBorrows then k
    else if expandRefMut && (match τ_c with | .refMut _ τ_in => !τ_in.hasBorrows | _ => false) then
      let τ_in := match τ_c with | .refMut _ τ_in => τ_in | _ => .unit
      LLBCSharp.synthesizeToAbsMutBorrowITree m_u (.sym σ τ_in) [] absId k
    else
      LLBCSharp.synthesizeToAbsSymBITree m_u τ_c absId k

mutual
private theorem allRegionsGen_list_mapRegion_nil {tps : List TyParamDecl}
    {fnRegs : List LLBC.RegionVar} {θ : TySubst}
    (hval : ValidTySubst tps fnRegs θ)
    (himp_uniq : ∀ tp ∈ tps, ∀ tp' ∈ tps, tp'.id ≠ tp.id →
      tp.implicitRegion.isSome → tp'.implicitRegion ≠ tp.implicitRegion) :
    ∀ (τs : GTyList), (substGTyList θ τs).hasBorrows = false →
      ∀ r ∈ τs.allRegionsGen tps, mapRegion tps θ r = []
  | .nil, _, r, hr => by cases hr
  | .cons τ τs, hb, r, hr => by
    simp only [substGTyList, LLBC.TyList.hasBorrows, Bool.or_eq_false_iff] at hb
    simp only [GTyList.allRegionsGen, List.mem_append] at hr
    have hb₀ : (substGTySym θ τ).hasBorrows = false := by
      dsimp only [substGTySym]; rw [toSymbolicTy_hasBorrows_eq]; exact hb.1
    rcases hr with hr₀ | hr₁
    · exact allRegionsGen_mapRegion_nil hval himp_uniq τ hb₀ r hr₀
    · exact allRegionsGen_list_mapRegion_nil hval himp_uniq τs hb.2 r hr₁

private theorem allRegionsGen_adt_mapRegion_nil {tps : List TyParamDecl}
    {fnRegs : List LLBC.RegionVar} {θ : TySubst}
    (hval : ValidTySubst tps fnRegs θ)
    (himp_uniq : ∀ tp ∈ tps, ∀ tp' ∈ tps, tp'.id ≠ tp.id →
      tp.implicitRegion.isSome → tp'.implicitRegion ≠ tp.implicitRegion) :
    ∀ (s : GAdtSpec), (substGTySym θ (.adt s)).hasBorrows = false →
      ∀ r ∈ s.allRegionsGen tps, mapRegion tps θ r = []
  | .mk nm args szm1 m fr se sy cp rs bms, hb, r, hr => by
    obtain ⟨hrs, hargs⟩ := substGTySym_adt_hasBorrows_false hb
    simp only [GAdtSpec.allRegionsGen] at hr
    change r ∈ rs ++ args.allRegionsGen tps at hr
    have hrs' : rs = [] := hrs
    rw [hrs', List.nil_append] at hr
    exact allRegionsGen_list_mapRegion_nil hval himp_uniq args hargs r hr

private theorem allRegionsGen_mapRegion_nil {tps : List TyParamDecl}
    {fnRegs : List LLBC.RegionVar} {θ : TySubst}
    (hval : ValidTySubst tps fnRegs θ)
    (himp_uniq : ∀ tp ∈ tps, ∀ tp' ∈ tps, tp'.id ≠ tp.id →
      tp.implicitRegion.isSome → tp'.implicitRegion ≠ tp.implicitRegion) :
    ∀ (τ : GTy), (substGTySym θ τ).hasBorrows = false →
      ∀ r ∈ τ.allRegionsGen tps, mapRegion tps θ r = []
  | .bool, _, r, hr | .int, _, r, hr | .unit, _, r, hr | .rawPtr _, _, r, hr => by cases hr
  | .pair τ₀ τ₁, hb, r, hr | .sum τ₀ τ₁, hb, r, hr => by
    simp only [GTy.allRegionsGen, List.mem_append] at hr
    have hb' : (substGTySym θ τ₀).hasBorrows = false ∧ (substGTySym θ τ₁).hasBorrows = false := by
      cases τ₀ <;> cases τ₁ <;>
        simp_all [substGTySym_pair, substGTySym_sum, LLBCSharp.Ty.hasBorrows]
    rcases hr with hr₀ | hr₁
    · exact allRegionsGen_mapRegion_nil hval himp_uniq τ₀ hb'.1 r hr₀
    · exact allRegionsGen_mapRegion_nil hval himp_uniq τ₁ hb'.2 r hr₁
  | .ref ρ τ₀, hb, r, hr => by
    simp only [GTy.allRegionsGen, List.mem_cons] at hr
    have hb₀ : (substGTySym θ τ₀).hasBorrows = false := by
      simp [substGTySym_ref, LLBCSharp.Ty.hasBorrows] at hb
    rcases hr with rfl | hr₀
    · exfalso
      have hmem : r ∈ (substGTySym θ (.ref r τ₀)).allRegions := by
        simp [substGTySym_ref, LLBCSharp.Ty.allRegions]
      have hsym : ∃ t0 : LLBC.Ty, substGTySym θ (.ref r τ₀) = LLBCSharp.toSymbolicTy t0 :=
        ⟨substGTy θ (.ref r τ₀), rfl⟩
      obtain ⟨t0, ht0⟩ := hsym
      rw [ht0] at hb hmem
      rw [toSymbolicTy_allRegions_eq_nil_of_hasBorrows_false t0 hb] at hmem
      cases hmem
    · exact allRegionsGen_mapRegion_nil hval himp_uniq τ₀ hb₀ r hr₀
  | .refMut _ _, hb, _, _ => by
    simp [substGTySym_refMut, LLBCSharp.Ty.hasBorrows] at hb
  | .unsafeCell τ₀, hb, r, hr => by
    have hb₀ : (substGTySym θ τ₀).hasBorrows = false := by
      simpa [substGTySym_unsafeCell, LLBCSharp.Ty.hasBorrows] using hb
    exact allRegionsGen_mapRegion_nil hval himp_uniq τ₀ hb₀ r hr
  | .adt s, hb, r, hr => allRegionsGen_adt_mapRegion_nil hval himp_uniq s hb r hr
  | .tvar α, hb, r, hr => by
    dsimp only [GTy.allRegionsGen] at hr
    cases hf : tps.find? (·.id == α) with
    | none => rw [hf] at hr; cases hr
    | some tp =>
      rw [hf] at hr
      cases hnb : tp.noBorrows
      · simp only [hnb, Bool.false_eq_true, ↓reduceIte] at hr
        cases himp : tp.implicitRegion with
        | none => rw [himp] at hr; cases hr
        | some r_tp =>
          rw [himp, List.mem_singleton] at hr; subst hr
          have heq : tp.id = α := beq_iff_eq.mp (List.find?_some (p := fun x : TyParamDecl => x.id == α) hf)
          have htp := List.mem_of_find?_eq_some hf
          rw [mapRegion_of_tp himp_uniq htp himp, heq]
          have hsym : ∃ t0 : LLBC.Ty, substGTySym θ (.tvar α) = LLBCSharp.toSymbolicTy t0 :=
            ⟨substGTy θ (.tvar α), rfl⟩
          obtain ⟨t0, ht0⟩ := hsym
          rw [ht0] at hb ⊢
          exact toSymbolicTy_allRegions_eq_nil_of_hasBorrows_false t0 hb
      · simp [hnb] at hr
end

theorem toAbsGen_symB_subst_abs_case {tps : List TyParamDecl}
    {fnRegs : List LLBC.RegionVar} {θ : TySubst}
    (hval : ValidTySubst tps fnRegs θ)
    (himp_uniq : ∀ tp ∈ tps, ∀ tp' ∈ tps, tp'.id ≠ tp.id →
      tp.implicitRegion.isSome → tp'.implicitRegion ≠ tp.implicitRegion)
    {τ : GTy} {regions : List LLBC.RegionVar}
    (hregs : (∃ tp ∈ tps, ∃ r_tp, tp.noBorrows = false ∧ tp.implicitRegion = some r_tp ∧
        τ = .tvar tp.id ∧ regions = [r_tp]) ∨
      (τ.hasBorrowsOf [] = true ∧ regions = (τ.allRegionsGen tps).eraseDups))
    (hbor : (substGTySym θ τ).hasBorrows = false) :
    regions.flatMap (mapRegion tps θ) = [] := by
  rw [List.flatMap_eq_nil_iff]
  intro r hr
  rcases hregs with ⟨tp, htp, r_tp, _, hreg, rfl, rfl⟩ | ⟨_, rfl⟩
  · simp only [List.mem_singleton] at hr; subst hr
    rw [mapRegion_of_tp himp_uniq htp hreg]
    have hsym : ∃ t0 : LLBC.Ty, substGTySym θ (.tvar tp.id) = LLBCSharp.toSymbolicTy t0 :=
      ⟨substGTy θ (.tvar tp.id), rfl⟩
    obtain ⟨t0, ht0⟩ := hsym
    rw [ht0] at hbor ⊢
    exact toSymbolicTy_allRegions_eq_nil_of_hasBorrows_false t0 hbor
  · exact allRegionsGen_mapRegion_nil hval himp_uniq τ hbor r (List.mem_eraseDups.mp hr)

/-- Lower any `ToAbsGen` derivation into `LLBCSharp.ToAbsITree` with the computable
    continuation `synthToAbsGenITree`, using a `ToAbsGen → LLBCSharp.ToAbs` callback for inner
    `mutBorrow` values. -/
theorem toAbsGen_toITree {E : Effect} {R : Type}
    (expandRefMut : Bool) (loanOf : LLBCSharp.SymId → LLBC.Loan)
    {tps : List TyParamDecl} {fnRegs : List LLBC.RegionVar} {θ : TySubst}
    (hval : ValidTySubst tps fnRegs θ)
    (himp_uniq : ∀ tp ∈ tps, ∀ tp' ∈ tps, tp'.id ≠ tp.id →
      tp.implicitRegion.isSome → tp'.implicitRegion ≠ tp.implicitRegion)
    (keptIds : List LLBCSharp.AbsId)
    (htoAbs : ∀ {v : GVal} {As : List GRegionAbs}, ToAbsGen tps v As →
      (∀ A ∈ As, ∀ σ τ r, GAbsProj.projBorrows σ τ [r] ∈ A.projs →
        ∀ r' ∈ τ.allExplicitRegions, r' ∈ fnRegs) →
      (∀ A ∈ As, ∀ σ τ r, GAbsProj.projBorrows σ τ [r] ∈ A.projs →
        (substGTySym θ τ).distinctRegions = A.regions.flatMap (mapRegion tps θ)) →
      LLBCSharp.ToAbs (substGValWith expandRefMut loanOf θ v)
        (As.filterMap (substGRegionAbsWith? expandRefMut loanOf tps θ keptIds)))
    (m_u : SemEnv E → ITree (BaseE ⊕ₑ E) DataVal)
    {v : GVal} {As : List GRegionAbs} (h : ToAbsGen tps v As)
    (hexp : ∀ A ∈ As, ∀ σ τ r, GAbsProj.projBorrows σ τ [r] ∈ A.projs →
      ∀ r' ∈ τ.allExplicitRegions, r' ∈ fnRegs)
    (hdist : ∀ A ∈ As, ∀ σ τ r, GAbsProj.projBorrows σ τ [r] ∈ A.projs →
      (substGTySym θ τ).distinctRegions = A.regions.flatMap (mapRegion tps θ))
    (k : ContITree E R) :
    LLBCSharp.ToAbsITree m_u (substGValWith expandRefMut loanOf θ v)
      (As.filterMap (substGRegionAbsWith? expandRefMut loanOf tps θ keptIds))
      k (synthToAbsGenITree expandRefMut loanOf tps θ keptIds m_u h k) := by
  induction h generalizing m_u k with
  | empty hplain =>
    exact .empty (substGValWith_hasNoLoansOrBorrows_of_hasNoLoansOrBorrows expandRefMut loanOf θ hplain)
  | @plain absId regions v_p hplain hnoStaticReg =>
    have hsub : substGRegionAbsWith? expandRefMut loanOf tps θ keptIds
        { absId := absId, regions := regions, vals := [v_p] } =
        some { absId := absId, regions := regions.flatMap (mapRegion tps θ),
               vals := [substGValWith expandRefMut loanOf θ v_p] } := by
      unfold substGRegionAbsWith? GRegionAbs.isErased; simp
    simp only [List.filterMap_cons, hsub, List.filterMap_nil, synthToAbsGenITree]
    exact .plain absId (regions.flatMap (mapRegion tps θ))
      (substGValWith_isPlainVal_of_isPlain expandRefMut loanOf θ hplain)
      (flatMap_mapRegion_containsStatic_false (fun _ htp => hval.not_containsStatic htp) hnoStaticReg)
  | sumLeft _ ih =>
    exact .sumLeft (ih _ hexp hdist k)
  | sumRight _ ih =>
    exact .sumRight (ih _ hexp hdist k)
  | @pair v₀ v₁ As₀ As₁ h₀ h₁ hdisj ih₀ ih₁ =>
    have hexp₀ : ∀ A ∈ As₀, ∀ σ τ r, GAbsProj.projBorrows σ τ [r] ∈ A.projs →
        ∀ r' ∈ τ.allExplicitRegions, r' ∈ fnRegs :=
      fun A hA => hexp A (List.mem_append.mpr (Or.inl hA))
    have hexp₁ : ∀ A ∈ As₁, ∀ σ τ r, GAbsProj.projBorrows σ τ [r] ∈ A.projs →
        ∀ r' ∈ τ.allExplicitRegions, r' ∈ fnRegs :=
      fun A hA => hexp A (List.mem_append.mpr (Or.inr hA))
    have hdist₀ : ∀ A ∈ As₀, ∀ σ τ r, GAbsProj.projBorrows σ τ [r] ∈ A.projs →
        (substGTySym θ τ).distinctRegions = A.regions.flatMap (mapRegion tps θ) :=
      fun A hA => hdist A (List.mem_append.mpr (Or.inl hA))
    have hdist₁ : ∀ A ∈ As₁, ∀ σ τ r, GAbsProj.projBorrows σ τ [r] ∈ A.projs →
        (substGTySym θ τ).distinctRegions = A.regions.flatMap (mapRegion tps θ) :=
      fun A hA => hdist A (List.mem_append.mpr (Or.inr hA))
    have hdisj_c : ∀ id ∈ (As₀.filterMap (substGRegionAbsWith? expandRefMut loanOf tps θ keptIds)).map
        LLBCSharp.RegionAbs.absId,
        id ∉ (As₁.filterMap (substGRegionAbsWith? expandRefMut loanOf tps θ keptIds)).map
          LLBCSharp.RegionAbs.absId := by
      intro id hmem₀ hmem₁
      rw [List.mem_map] at hmem₀ hmem₁
      obtain ⟨A₀', hA₀', rfl⟩ := hmem₀
      obtain ⟨A₁', hA₁', hid₁⟩ := hmem₁
      rw [List.mem_filterMap] at hA₀' hA₁'
      obtain ⟨A₀, hA₀, hs₀⟩ := hA₀'
      obtain ⟨A₁, hA₁, hs₁⟩ := hA₁'
      dsimp only [substGRegionAbsWith?] at hs₀ hs₁
      split at hs₀
      · cases hs₀
      · split at hs₁
        · cases hs₁
        · cases hs₀; cases hs₁
          dsimp only at hid₁
          exact hdisj A₀.absId (List.mem_map_of_mem hA₀) (hid₁ ▸ List.mem_map_of_mem hA₁)
    rw [List.filterMap_append]
    exact .pair (ih₀ _ hexp₀ hdist₀ _) (ih₁ _ hexp₁ hdist₁ k) hdisj_c
  | sharedBorrow absId regions ℓ τ hnoStaticReg =>
    have hsub : substGRegionAbsWith? expandRefMut loanOf tps θ keptIds
        { absId := absId, regions := regions, vals := [.borrowShr ℓ τ] } =
        some { absId := absId, regions := regions.flatMap (mapRegion tps θ),
               vals := [.borrowShr ℓ (substGTySym θ τ)] } := by
      unfold substGRegionAbsWith? GRegionAbs.isErased; simp [substGValWith]
    simp only [List.filterMap_cons, hsub, List.filterMap_nil, substGValWith, synthToAbsGenITree]
    exact .sharedBorrow absId (regions.flatMap (mapRegion tps θ)) ℓ (substGTySym θ τ)
      (flatMap_mapRegion_containsStatic_false (fun _ htp => hval.not_containsStatic htp) hnoStaticReg)
  | sharedLoan absId regions ℓ v_s hnoStaticReg =>
    have hsub : substGRegionAbsWith? expandRefMut loanOf tps θ keptIds
        { absId := absId, regions := regions, vals := [.loanShr ℓ v_s] } =
        some { absId := absId, regions := regions.flatMap (mapRegion tps θ),
               vals := [.loanShr ℓ (substGValWith expandRefMut loanOf θ v_s)] } := by
      unfold substGRegionAbsWith? GRegionAbs.isErased; simp [substGValWith]
    simp only [List.filterMap_cons, hsub, List.filterMap_nil, substGValWith, synthToAbsGenITree]
    exact .sharedLoan absId (regions.flatMap (mapRegion tps θ)) ℓ
      (substGValWith expandRefMut loanOf θ v_s)
      (flatMap_mapRegion_containsStatic_false (fun _ htp => hval.not_containsStatic htp) hnoStaticReg)
  | mutLoan absId regions ℓ τ hnoStaticReg =>
    have hsub : substGRegionAbsWith? expandRefMut loanOf tps θ keptIds
        { absId := absId, regions := regions, vals := [.loanMut ℓ τ] } =
        some { absId := absId, regions := regions.flatMap (mapRegion tps θ),
               vals := [.loanMut ℓ (substGTySym θ τ)] } := by
      unfold substGRegionAbsWith? GRegionAbs.isErased; simp [substGValWith]
    simp only [List.filterMap_cons, hsub, List.filterMap_nil, substGValWith, synthToAbsGenITree]
    exact .mutLoan absId (regions.flatMap (mapRegion tps θ)) ℓ (substGTySym θ τ)
      (flatMap_mapRegion_containsStatic_false (fun _ htp => hval.not_containsStatic htp) hnoStaticReg)
  | @mutBorrow ℓ v_in As_in absId regions τ hnoBor hinner hnotMem hsize hty hnoStaticReg =>
    have hnil_projs := toAbsGen_mutBorrow_projs_nil hnoBor hinner
    have hexp_in : ∀ A ∈ As_in, ∀ σ τ r, GAbsProj.projBorrows σ τ [r] ∈ A.projs →
        ∀ r' ∈ τ.allExplicitRegions, r' ∈ fnRegs := by
      intro A hA _ _ _ hp; rw [(hnil_projs A hA).1] at hp; cases hp
    have hdist_in : ∀ A ∈ As_in, ∀ σ τ r, GAbsProj.projBorrows σ τ [r] ∈ A.projs →
        (substGTySym θ τ).distinctRegions = A.regions.flatMap (mapRegion tps θ) := by
      intro A hA _ _ _ hp; rw [(hnil_projs A hA).1] at hp; cases hp
    have hinner_c := htoAbs hinner hexp_in hdist_in
    have hprojs_nil : As_in.flatMap GRegionAbs.projs = [] := by
      rw [List.flatMap_eq_nil_iff]; intro A hA; exact (hnil_projs A hA).1
    have hvals_flat_aux : ∀ (L : List GRegionAbs), (∀ A ∈ L, A.projs = [] ∧ A.isImplicit = false) →
        (L.flatMap GRegionAbs.vals).map (substGValWith expandRefMut loanOf θ) =
        (L.filterMap (substGRegionAbsWith? expandRefMut loanOf tps θ keptIds)).flatMap
          LLBCSharp.RegionAbs.vals := by
      intro L hL
      induction L with
      | nil => rfl
      | cons B Bs ihB =>
        have hB := hL B List.mem_cons_self
        have hBs : ∀ A ∈ Bs, A.projs = [] ∧ A.isImplicit = false :=
          fun A hA => hL A (List.mem_cons_of_mem B hA)
        have hBer : B.isErased tps θ = false := by simp [GRegionAbs.isErased, hB.2]
        have hBprojs : B.projs = [] := hB.1
        have hsubB : substGRegionAbsWith? expandRefMut loanOf tps θ keptIds B =
            some { absId := B.absId, regions := B.regions.flatMap (mapRegion tps θ),
                   vals := B.vals.map (substGValWith expandRefMut loanOf θ),
                   projs := [],
                   waitsOn := B.waitsOn.filter (keptIds.contains ·),
                   edgeOutTys := (B.edgeOutIds.filter (keptIds.contains ·)).map (·, []),
                   noPureShr := B.noPureShr } := by
          unfold substGRegionAbsWith?
          simp only [hBer, Bool.false_eq_true, ↓reduceIte, hBprojs]
          cases expandRefMut <;> simp
        simp only [List.flatMap_cons, List.map_append, List.filterMap_cons, hsubB, ihB hBs]
    have hvals_flat := hvals_flat_aux As_in hnil_projs
    have hprojs_c_aux : ∀ (L : List GRegionAbs), (∀ A ∈ L, A.projs = [] ∧ A.isImplicit = false) →
        (L.filterMap (substGRegionAbsWith? expandRefMut loanOf tps θ keptIds)).flatMap
          LLBCSharp.RegionAbs.projs = [] := by
      intro L hL
      induction L with
      | nil => rfl
      | cons B Bs ihB =>
        have hB := hL B List.mem_cons_self
        have hBs : ∀ A ∈ Bs, A.projs = [] ∧ A.isImplicit = false :=
          fun A hA => hL A (List.mem_cons_of_mem B hA)
        have hBer : B.isErased tps θ = false := by simp [GRegionAbs.isErased, hB.2]
        have hBprojs : B.projs = [] := hB.1
        have hsubB : ∃ Bc, substGRegionAbsWith? expandRefMut loanOf tps θ keptIds B = some Bc ∧
            Bc.projs = [] := by
          unfold substGRegionAbsWith?
          simp only [hBer, Bool.false_eq_true, ↓reduceIte, hBprojs]
          cases expandRefMut <;> exact ⟨_, rfl, rfl⟩
        obtain ⟨Bc, hsB, hpB⟩ := hsubB
        simp only [List.filterMap_cons, hsB, List.flatMap_cons, hpB, List.nil_append, ihB hBs]
    have hprojs_c := hprojs_c_aux As_in hnil_projs
    have hsub : substGRegionAbsWith? expandRefMut loanOf tps θ keptIds
        { absId := absId, regions := regions,
          vals := .borrowMut ℓ (.ignored τ) :: As_in.flatMap GRegionAbs.vals,
          projs := As_in.flatMap GRegionAbs.projs } =
        some { absId := absId, regions := regions.flatMap (mapRegion tps θ),
               vals := .borrowMut ℓ (.ignored (substGTySym θ τ)) ::
                 (As_in.filterMap (substGRegionAbsWith? expandRefMut loanOf tps θ keptIds)).flatMap
                   LLBCSharp.RegionAbs.vals,
               projs := (As_in.filterMap (substGRegionAbsWith? expandRefMut loanOf tps θ keptIds)).flatMap
                 LLBCSharp.RegionAbs.projs } := by
      rw [← hvals_flat, hprojs_c]
      unfold substGRegionAbsWith? GRegionAbs.isErased
      simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte, List.map_cons, substGValWith,
        hprojs_nil, List.filterMap_nil, List.filter_nil, List.map_nil, Option.some.injEq]
      cases expandRefMut <;> simp only [Bool.false_eq_true, ↓reduceIte, List.append_nil]
    have hnotMem_c : absId ∉ (As_in.filterMap
        (substGRegionAbsWith? expandRefMut loanOf tps θ keptIds)).map LLBCSharp.RegionAbs.absId := by
      intro hm
      rw [List.mem_map] at hm
      obtain ⟨Ac, hAc, hid⟩ := hm
      rw [List.mem_filterMap] at hAc
      obtain ⟨A, hA, hs⟩ := hAc
      dsimp only [substGRegionAbsWith?] at hs
      split at hs
      · cases hs
      · cases hs
        dsimp only at hid
        exact hnotMem (hid ▸ List.mem_map_of_mem hA)
    have hty_in : (substGValWith expandRefMut loanOf θ v_in).ty = substGTySym θ τ := by
      have := substGValWith_ty_eq expandRefMut loanOf θ v_in
        (gVal_preservesExactTy_of_hasNoBorrowsOrBotGen expandRefMut θ v_in hnoBor)
      rw [hty] at this; exact this
    have hsz_in : (substGValWith expandRefMut loanOf θ v_in).sizeof = (substGTySym θ τ).sizeof :=
      substGValWith_sizeof_of_sizeEq expandRefMut loanOf θ (sizeEqBool_sound hsize)
    simp only [List.filterMap_cons, hsub, List.filterMap_nil, substGValWith, synthToAbsGenITree]
    exact .mutBorrow absId (regions.flatMap (mapRegion tps θ))
      (gVal_hasNoBorrowsOrBotGen_subst expandRefMut loanOf θ v_in hnoBor)
      hinner_c hnotMem_c hsz_in hty_in
      (flatMap_mapRegion_containsStatic_false (fun _ htp => hval.not_containsStatic htp) hnoStaticReg)
  | @symB absId regions σ τ hreg hflat hforget hregs hnoStaticReg hnoStaticTy =>
    have hnoStaticReg_c : (regions.flatMap (mapRegion tps θ)).contains LLBCSharp.staticRegion = false :=
      flatMap_mapRegion_containsStatic_false (fun _ htp => hval.not_containsStatic htp) hnoStaticReg
    have hnoStaticTy_c : (substGTySym θ τ).containsRegion LLBCSharp.staticRegion = false := by
      rcases hnoStaticTy with hnoStaticTy | ⟨tp, htp, rfl⟩
      · exact substGTySym_containsStatic_false_of_tp tps θ (fun tp htp => (hval tp htp).2.2.2.2.2.2.2.2.2.1)
          (fun _ htp _ => hval.not_containsStatic htp) τ hnoStaticTy
      · exact hval.not_containsStatic htp
    let A : GRegionAbs :=
      { absId := absId, regions := regions, isImplicit := true,
        projs := regions.map (fun r => .projBorrows σ τ [r]) }
    by_cases hbor : (substGTySym θ τ).hasBorrows = false
    · have hflat_nil := toAbsGen_symB_subst_abs_case hval himp_uniq hregs hbor
      have hsub : substGRegionAbsWith? expandRefMut loanOf tps θ keptIds A = none := by
        unfold substGRegionAbsWith? GRegionAbs.isErased; simp [A, hflat_nil]
      dsimp only [A] at hsub
      simp only [List.filterMap_cons, hsub, List.filterMap_nil, synthToAbsGenITree, hbor,
        Bool.not_false, ↓reduceIte]
      have hv_eq : substGValWith expandRefMut loanOf θ (.symB σ τ) = .sym σ (substGTySym θ τ) := by
        cases expandRefMut
        · simp [substGValWith, hbor]
        · cases hτc : substGTySym θ τ with
          | refMut _ _ => rw [hτc] at hbor; simp [LLBCSharp.Ty.hasBorrows] at hbor
          | _ => rw [hτc] at hbor; simp [substGValWith, hτc, hbor]
      rw [hv_eq]
      exact .empty (by simp [LLBCSharp.Val.hasNoLoansOrBorrows])
    · have hbor_true : (substGTySym θ τ).hasBorrows = true := (Bool.not_eq_false _).mp hbor
      obtain ⟨r0, hr0⟩ := List.exists_mem_of_ne_nil _ hreg
      have hdist_eq : (substGTySym θ τ).distinctRegions = regions.flatMap (mapRegion tps θ) :=
        hdist A List.mem_cons_self σ τ r0 (List.mem_map.mpr ⟨r0, hr0, rfl⟩)
      have hregs_ne : regions.flatMap (mapRegion tps θ) ≠ [] := by
        rw [← hdist_eq]
        intro heq
        have hne := toSymbolicTy_allRegions_ne_nil_of_hasBorrows (τ := substGTy θ τ) hbor_true
        cases hall : (substGTySym θ τ).allRegions with
        | nil => exact hne hall
        | cons x xs =>
          rw [LLBCSharp.Ty.distinctRegions, hall] at heq
          exact List.cons_ne_nil x _ heq
      have he_false : A.isErased tps θ = false := by simp [GRegionAbs.isErased, A, hregs_ne]
      have hflat_c : (substGTySym θ τ).flatMut = true := gTy_flatMut_subst hval hflat
      have hforget_c : (substGTySym θ τ).isFlatSymForget = true := gTy_isFlatSymForget_subst hval hforget
      cases he : expandRefMut
      · have hsub : substGRegionAbsWith? false loanOf tps θ keptIds A =
            some { absId := absId, regions := regions.flatMap (mapRegion tps θ), vals := [],
                   projs := (substGTySym θ τ).distinctRegions.map (fun r => .projBorrows σ (substGTySym θ τ) [r]) } := by
          unfold substGRegionAbsWith?
          simp [A, he_false, filterMap_projBorrows_of_regions tps hval, hdist_eq]
        dsimp only [A] at hsub
        simp only [List.filterMap_cons, hsub, List.filterMap_nil, synthToAbsGenITree, hbor_true,
          Bool.not_true, Bool.false_and, Bool.false_eq_true, ↓reduceIte, substGValWith]
        exact .symB absId (regions.flatMap (mapRegion tps θ)) σ (substGTySym θ τ) hflat_c hforget_c
          hnoStaticReg_c hnoStaticTy_c
      · cases hτc : substGTySym θ τ with
        | refMut ρ_c τ_in =>
          by_cases hbin : τ_in.hasBorrows = false
          · have hall_c : (substGTySym θ τ).allRegions = [ρ_c] := by
              rw [hτc]
              simp [LLBCSharp.Ty.allRegions, substGTySym_refMut_inner_allRegions_nil hτc hbin]
            have hdist_c : (substGTySym θ τ).distinctRegions = [ρ_c] :=
              distinctRegions_of_allRegions_singleton hall_c
            have hregs_c : regions.flatMap (mapRegion tps θ) = [ρ_c] := hdist_eq.symm.trans hdist_c
            have hsub : substGRegionAbsWith? true loanOf tps θ keptIds A =
                some { absId := absId, regions := [ρ_c],
                       vals := [.borrowMut (loanOf σ) (.ignored τ_in)], projs := [] } := by
              unfold substGRegionAbsWith?
              simp only [he_false, Bool.false_eq_true, ↓reduceIte]
              dsimp only [A]
              simp only [List.map_nil, List.nil_append, hregs_c, Option.some.injEq]
              congr 2
              · simp only [List.filterMap_map]; dsimp only [Function.comp_def]
                simp only [hτc, hbin, Bool.not_false, Bool.and_true, List.flatMap_cons,
                  List.flatMap_nil, List.append_nil]
                exact filterMap_nonEmpty_of_flatMap_singleton hval _ regions hregs_c
              · rw [List.eq_nil_iff_forall_not_mem]
                intro p hp; rw [List.mem_filterMap] at hp
                obtain ⟨q, hq, hp⟩ := hp; rw [List.mem_map] at hq
                obtain ⟨r, hr, rfl⟩ := hq
                cases hr_e : (mapRegion tps θ r).isEmpty
                · simp [hτc, hbin, hr_e] at hp
                · simp [hτc, hbin, hr_e, substGAbsProj?] at hp
            dsimp only [A] at hsub
            simp only [List.filterMap_cons, hsub, List.filterMap_nil, synthToAbsGenITree,
              hbor_true, Bool.not_true]
            simp only [substGValWith, hτc, hbin, Bool.not_false, Bool.and_true, ↓reduceIte]
            exact .mutBorrow absId [ρ_c] (v := .sym σ τ_in) (As := [])
              (by simp [LLBCSharp.Val.hasNoBorrowsOrBot])
              (.empty (by simp [LLBCSharp.Val.hasNoLoansOrBorrows]))
              (by simp) rfl rfl (hregs_c ▸ hnoStaticReg_c)
          · have hbin_t : τ_in.hasBorrows = true := (Bool.not_eq_false _).mp hbin
            have hsub : substGRegionAbsWith? true loanOf tps θ keptIds A =
                some { absId := absId, regions := regions.flatMap (mapRegion tps θ), vals := [],
                       projs := (substGTySym θ τ).distinctRegions.map (fun r => .projBorrows σ (substGTySym θ τ) [r]) } := by
              unfold substGRegionAbsWith?
              simp only [he_false, Bool.false_eq_true, ↓reduceIte]
              dsimp only [A]
              simp only [List.map_nil, List.nil_append, Option.some.injEq]
              congr 2
              · rw [List.eq_nil_iff_forall_not_mem]
                intro v hv; rw [List.mem_filterMap] at hv
                obtain ⟨q, hq, hv⟩ := hv; rw [List.mem_map] at hq
                obtain ⟨r, _, rfl⟩ := hq
                simp [hτc, hbin_t] at hv
              · rw [hdist_eq, ← filterMap_projBorrows_of_regions tps hval σ τ regions]
                simp only [List.filterMap_map]
                congr 1; funext r
                dsimp only [Function.comp_def]
                simp [hτc, hbin_t]
            dsimp only [A] at hsub
            simp only [List.filterMap_cons, hsub, List.filterMap_nil, synthToAbsGenITree,
              hbor_true, Bool.not_true]
            simp only [substGValWith, hτc, hbin_t, Bool.not_true, Bool.and_false, ↓reduceIte]
            simpa [hτc] using
              LLBCSharp.ToAbsITree.symB absId (regions.flatMap (mapRegion tps θ)) σ
                (substGTySym θ τ) hflat_c hforget_c hnoStaticReg_c hnoStaticTy_c
        | bool | int | unit | rawPtr _ | pair _ _ | sum _ _ | ref _ _ | unsafeCell _ | adt _ =>
          have hsub : substGRegionAbsWith? true loanOf tps θ keptIds A =
              some { absId := absId, regions := regions.flatMap (mapRegion tps θ), vals := [],
                     projs := (substGTySym θ τ).distinctRegions.map (fun r => .projBorrows σ (substGTySym θ τ) [r]) } := by
            unfold substGRegionAbsWith?
            simp only [he_false, Bool.false_eq_true, ↓reduceIte]
            dsimp only [A]
            simp only [List.map_nil, List.nil_append, Option.some.injEq]
            congr 2
            · rw [List.eq_nil_iff_forall_not_mem]
              intro v hv; rw [List.mem_filterMap] at hv
              obtain ⟨q, hq, hv⟩ := hv; rw [List.mem_map] at hq
              obtain ⟨r, _, rfl⟩ := hq
              simp [hτc] at hv
            · rw [hdist_eq, ← filterMap_projBorrows_of_regions tps hval σ τ regions]
              simp only [List.filterMap_map]
              congr 1; funext r
              dsimp only [Function.comp_def]
              simp [hτc]
          dsimp only [A] at hsub
          have hbor' := hτc ▸ hbor_true
          simp only [List.filterMap_cons, hsub, List.filterMap_nil, synthToAbsGenITree,
            hbor_true, Bool.not_true]
          simp only [substGValWith, hτc, hbor', ↓reduceIte]
          simpa [hτc] using
            LLBCSharp.ToAbsITree.symB absId (regions.flatMap (mapRegion tps θ)) σ
              (substGTySym θ τ) hflat_c hforget_c hnoStaticReg_c hnoStaticTy_c

theorem stateRelGen_toSymbolic_substWith {E : Effect} {R : Type}
    (expandRefMut : Bool) (loanOf : LLBCSharp.SymId → LLBC.Loan)
    (tps : List TyParamDecl) (θ : TySubst)
    {Ω_l Ω_r : GState} {h : GHole} {v : GVal} {σ : LLBCSharp.SymId} {τ : GTy}
    (her : ErasedAbsEmptyVals tps θ Ω_l)
    (hlook : Ω_l.lookupHole? h = some v) (hnotInAbs : h.insideAbs = false)
    (hplain : v.isPlain tps = true) (hfresh : Ω_l.FreshSym σ)
    (hupd : Ω_l.updateHole? h (.sym σ τ) = some Ω_r)
    (hty : v.ty = τ) (hsize : sizeEqBool v.ty τ = true)
    (huniq : h.UniqueAbsIn Ω_l) (k_r : ContITree E R) :
    LLBCSharp.StateRelITree
      (substGStateWith expandRefMut loanOf tps θ Ω_l)
      (substGStateWith expandRefMut loanOf tps θ Ω_r)
      k_r
      (fun ρ => ITree.bind (holeOrFallbackReaderITree
        (substGStateWith expandRefMut loanOf tps θ Ω_l) (substGHole h)
        (substGValWith expandRefMut loanOf θ v) ρ)
        (fun dv => k_r (ρ.setVar (.sym σ) dv))) := by
  have hclean := lookupHole?_some_isRootedClean hlook
  have hna_c : (substGHole h).insideAbs = false := by
    simpa [substGHole_insideAbs hclean] using hnotInAbs
  have hlook_c := substGStateWith_lookupHole? expandRefMut loanOf tps θ her hlook
  have hplain_c := substGValWith_isPlainVal_of_isPlain expandRefMut loanOf θ hplain
  have hno_c : (substGValWith expandRefMut loanOf θ v).hasOuterLoan = false :=
    substGValWith_hasOuterLoan_of_false expandRefMut loanOf θ
      (GVal.hasOuterLoan_false_of_canEndMutBor (by
        clear hlook hnotInAbs hfresh hupd huniq hclean hna_c hlook_c hplain_c hty hsize
        induction v with
        | lit _ | unit | sym _ _ => rfl
        | pair _ _ ih₀ ih₁ =>
          simp only [GVal.isPlain, Bool.and_eq_true] at hplain
          simp [GVal.canEndMutBor, ih₀ hplain.1, ih₁ hplain.2]
        | left _ _ ih | right _ _ ih => exact ih hplain
        | bot _ | ignored _ | loanMut _ _ | borrowMut _ _ | borrowShr _ _
        | loanShr _ _ | resBorrowMut _ _ | symB _ _ => simp [GVal.isPlain] at hplain))
  have hfresh_c := substGStateWith_freshSym expandRefMut loanOf tps θ hfresh
  have hupd_c := substGStateWith_updateHole? expandRefMut loanOf tps θ her huniq hupd
  have he := holeOrValITree_holeOrFallback (E := E) hlook_c hna_c hno_c
  have hsz_c := substGValWith_sizeof_of_sizeEq expandRefMut loanOf θ (sizeEqBool_sound hsize)
  have hpres : v.preservesExactTy expandRefMut θ = true := by
    clear hlook hnotInAbs hfresh hupd huniq hclean hna_c hlook_c hplain_c hty hsize hno_c hfresh_c hupd_c he hsz_c
    induction v with
    | pair _ _ ih₀ ih₁ =>
      simp only [GVal.isPlain, Bool.and_eq_true] at hplain
      simp [GVal.preservesExactTy, ih₀ hplain.1, ih₁ hplain.2]
    | left _ _ ih | right _ _ ih => exact ih hplain
    | borrowMut _ _ | loanShr _ _ | symB _ _ | bot _ | ignored _
    | loanMut _ _ | borrowShr _ _ | resBorrowMut _ _ => simp [GVal.isPlain] at hplain
    | lit _ | unit | sym _ _ => rfl
  have hty_c : (substGValWith expandRefMut loanOf θ v).ty = substGTySym θ τ := by
    have := substGValWith_ty_eq expandRefMut loanOf θ v hpres
    rw [hty] at this; exact this
  have huniq_c := substGStateWith_uniqueAbsIn expandRefMut loanOf tps θ hclean huniq
  exact .toSymbolic hlook_c hplain_c hfresh_c hupd_c he hsz_c hty_c huniq_c

theorem stateRelGen_moveValue_substWith {E : Effect} {R : Type}
    (expandRefMut : Bool) (loanOf : LLBCSharp.SymId → LLBC.Loan)
    (tps : List TyParamDecl) (θ : TySubst)
    {Ω_l Ω₁ : GState} {h : GHole} {v : GVal} {u : LLBCSharp.Unnamed} {τ : GTy}
    (her : ErasedAbsEmptyVals tps θ Ω_l)
    (hlook : Ω_l.lookupHole? h = some v) (hnoOuter : v.hasOuterLoan = false)
    (hnotInBor : h.insideBorrowedValue = false) (hnotInAbs : h.insideAbs = false)
    (hupd : Ω_l.updateHole? h (.bot τ) = some Ω₁)
    (hfresh : Ω₁.lookupIdent? (.unnamed u) = none)
    (hsize : sizeEqBool v.ty τ = true) (hnotBot : v.isBot = false)
    (hty : v.ty.eqUpToRegions τ = true) (k_r : ContITree E R) :
    LLBCSharp.StateRelITree
      (substGStateWith expandRefMut loanOf tps θ Ω_l)
      (substGStateWith expandRefMut loanOf tps θ (Ω₁.setIdent (.unnamed u) v))
      k_r
      (fun ρ => ITree.bind (holeOrFallbackReaderITree
        (substGStateWith expandRefMut loanOf tps θ Ω_l) (substGHole h)
        (substGValWith expandRefMut loanOf θ v) ρ)
        (fun dv => k_r (ρ.setVar (.anon u) dv))) := by
  have hclean := lookupHole?_some_isRootedClean hlook
  have huniq := GHole.uniqueAbsIn_of_insideAbs_false Ω_l hnotInAbs
  have hna_c : (substGHole h).insideAbs = false := by
    simpa [substGHole_insideAbs hclean] using hnotInAbs
  have hnb_c : (substGHole h).insideBorrowedValue = false := by
    simpa [substGHole_insideBorrowedValue hclean] using hnotInBor
  have hlook_c := substGStateWith_lookupHole? expandRefMut loanOf tps θ her hlook
  have hno_c := substGValWith_hasOuterLoan_of_false expandRefMut loanOf θ hnoOuter
  have hupd_c := substGStateWith_updateHole? expandRefMut loanOf tps θ her huniq hupd
  have hfresh_c : (substGStateWith expandRefMut loanOf tps θ Ω₁) (.unnamed u) = none := by
    rw [substGStateWith_lookupIdent?]; simp [hfresh]
  have he := holeOrValITree_holeOrFallback (E := E) hlook_c hna_c hno_c
  have hsz_c := substGValWith_sizeof_of_sizeEq expandRefMut loanOf θ (sizeEqBool_sound hsize)
  have hnbot_c : (substGValWith expandRefMut loanOf θ v).isBot = false := by
    rw [substGValWith_isBot]; exact hnotBot
  have hty_c := stateValTy_eqUpToRegions (Ω := substGStateWith expandRefMut loanOf tps θ Ω_l)
    expandRefMut loanOf θ hty
  rw [substGStateWith_setIdent]
  exact .moveValue hlook_c hno_c hnb_c hna_c hupd_c hfresh_c he hsz_c hnbot_c hty_c

theorem stateRelGen_reborrowMutBorrow_substWith {E : Effect} {R : Type}
    (expandRefMut : Bool) (loanOf : LLBCSharp.SymId → LLBC.Loan)
    (tps : List TyParamDecl) (θ : TySubst)
    {Ω_l Ω₁ : GState} {h : GHole} {ℓ₀ ℓ₁ : LLBC.Loan} {v : GVal} {τ : GTy} {u : LLBCSharp.Unnamed}
    (her : ErasedAbsEmptyVals tps θ Ω_l)
    (hlook : Ω_l.lookupHole? h = some (.borrowMut ℓ₀ v)) (hfreshLoan : Ω_l.FreshLoan ℓ₁)
    (hupd : Ω_l.updateHole? h (.borrowMut ℓ₁ v) = some Ω₁)
    (hfreshAnon : Ω₁.lookupIdent? (.unnamed u) = none)
    (hsize : sizeEqBool v.ty τ = true) (hty : v.ty.eqUpToRegions τ = true)
    (huniq : h.UniqueAbsIn Ω_l) (hnotInShr : h.insideSharedValue = false)
    (hnotInAbs : h.insideAbs = false)
    (hfreshLoanInj : expandRefMut = true → ∀ σ, loanOf σ ≠ ℓ₁)
    (k_r : ContITree E R) :
    LLBCSharp.StateRelITree
      (substGStateWith expandRefMut loanOf tps θ Ω_l)
      (substGStateWith expandRefMut loanOf tps θ (Ω₁.setIdent (.unnamed u) (.borrowMut ℓ₀ (.loanMut ℓ₁ τ))))
      k_r
      (fun ρ => ITree.bind (holeOrFallbackReaderITree
        (substGStateWith expandRefMut loanOf tps θ Ω_l) (substGHole h)
        (.borrowMut ℓ₀ (substGValWith expandRefMut loanOf θ v)) ρ)
        (fun dv => k_r (ρ.setVar (.anon u) dv))) := by
  have hclean := lookupHole?_some_isRootedClean hlook
  have hna_c : (substGHole h).insideAbs = false := by
    simpa [substGHole_insideAbs hclean] using hnotInAbs
  have hns_c : (substGHole h).insideSharedValue = false := by
    simpa [substGHole_insideSharedValue hclean] using hnotInShr
  have hlook_c := substGStateWith_lookupHole? expandRefMut loanOf tps θ her hlook
  dsimp only [substGValWith] at hlook_c
  have hfreshLoan_c := substGStateWith_freshLoan expandRefMut loanOf tps θ hfreshLoanInj hfreshLoan
  have hupd_c := substGStateWith_updateHole? expandRefMut loanOf tps θ her huniq hupd
  dsimp only [substGValWith] at hupd_c
  have hfreshAnon_c : (substGStateWith expandRefMut loanOf tps θ Ω₁) (.unnamed u) = none := by
    rw [substGStateWith_lookupIdent?]; simp [hfreshAnon]
  obtain ⟨f_v, hf_v⟩ := LLBCSharp.holeToITreeState_ne_none_borrowMut (E := E) hna_c hlook_c
  have he : LLBCSharp.HoleOrValITree (E := E)
      (substGStateWith expandRefMut loanOf tps θ Ω_l) (substGHole h)
      (substGValWith expandRefMut loanOf θ v)
      (holeOrFallbackReaderITree (substGStateWith expandRefMut loanOf tps θ Ω_l) (substGHole h)
        (.borrowMut ℓ₀ (substGValWith expandRefMut loanOf θ v))) := by
    dsimp only [holeOrFallbackReaderITree]; rw [hf_v]; exact .someHole hf_v
  have hsz_c := substGValWith_sizeof_of_sizeEq expandRefMut loanOf θ (sizeEqBool_sound hsize)
  have huniq_c := substGStateWith_uniqueAbsIn expandRefMut loanOf tps θ hclean huniq
  have hty_c := stateValTy_eqUpToRegions (Ω := substGStateWith expandRefMut loanOf tps θ Ω_l)
    expandRefMut loanOf θ hty
  rw [substGStateWith_setIdent]
  exact .reborrowMutBorrow hlook_c hfreshLoan_c hupd_c hfreshAnon_c he hsz_c huniq_c hty_c hns_c hna_c

private theorem gState_updateAbsVals_eq_self {Ω : GState} {A : GRegionAbs}
    (hA : Ω.lookupAbs? A.absId = some A) (huniq : Ω.UniqueAbsAt A.absId) :
    Ω.updateAbsVals A.absId A.vals = Ω := by
  cases Ω with | mk env abs =>
  dsimp only [GState.updateAbsVals]
  congr 1
  dsimp only [GState.lookupAbs?] at hA
  dsimp only [GState.UniqueAbsAt] at huniq
  have hmap_none : ∀ xs : List GRegionAbs, (∀ C ∈ xs, (C.absId == A.absId) = false) →
      xs.map (fun B => if (B.absId == A.absId) = true then { B with vals := A.vals } else B) = xs := by
    intro xs h
    induction xs with
    | nil => rfl
    | cons x xs ih =>
      simp only [List.map_cons, h x List.mem_cons_self, Bool.false_eq_true, ↓reduceIte,
        List.cons.injEq, true_and]
      exact ih fun c hc => h c (List.mem_cons_of_mem x hc)
  induction abs with
  | nil => cases hA
  | cons B Bs ih =>
    dsimp only [List.find?] at hA
    by_cases heq : (B.absId == A.absId) = true
    · rw [heq] at hA; injection hA with hBA; subst hBA
      simp only [List.filter_cons, beq_self_eq_true, ↓reduceIte, List.length_cons] at huniq
      have hlen0 : (Bs.filter (fun A_1 => A_1.absId == B.absId)).length = 0 := by omega
      have hnone : ∀ C ∈ Bs, (C.absId == B.absId) = false := by
        intro C hC
        have hfnil := List.filter_eq_nil_iff.mp (List.eq_nil_of_length_eq_zero hlen0) C hC
        simpa using hfnil
      simp only [List.map_cons, beq_self_eq_true, ↓reduceIte, List.cons.injEq, true_and]
      exact hmap_none Bs hnone
    · simp only [Bool.not_eq_true] at heq
      rw [heq] at hA
      simp only [List.filter_cons, heq, Bool.false_eq_true, ↓reduceIte] at huniq
      simp only [List.map_cons, heq, Bool.false_eq_true, ↓reduceIte, List.cons.injEq, true_and]
      exact ih hA huniq

theorem stateRelGen_absPerm_substWith {E : Effect} {R : Type}
    (expandRefMut : Bool) (loanOf : LLBCSharp.SymId → LLBC.Loan)
    (tps : List TyParamDecl) (θ : TySubst)
    {Ω_l : GState} {A : GRegionAbs} {vals' : List GVal}
    (her : ErasedAbsEmptyVals tps θ Ω_l)
    (hA : Ω_l.lookupAbs? A.absId = some A)
    (hperm : A.vals.Perm vals')
    (huniq : Ω_l.UniqueAbsAt A.absId) (k_r : ContITree E R) :
    LLBCSharp.StateRelITree
      (substGStateWith expandRefMut loanOf tps θ Ω_l)
      (substGStateWith expandRefMut loanOf tps θ (Ω_l.updateAbsVals A.absId vals'))
      k_r
      (match (substGStateWith expandRefMut loanOf tps θ Ω_l).findAbs? A.absId with
        | some A_c =>
          LLBCSharp.synthesizeAbsPermITree A_c
            (vals'.map (substGValWith expandRefMut loanOf θ) ++ A_c.vals.drop A.vals.length) k_r
        | none => k_r) := by
  have hdrop_eq_aux : ∀ (expandRefMut : Bool) (A : GRegionAbs) (A_c : LLBCSharp.RegionAbs)
      (hAer : A.isErased tps θ = false)
      (hsub : substGRegionAbsWith? expandRefMut loanOf tps θ
        ((Ω_l.abs.filter (fun B => !B.isErased tps θ)).map GRegionAbs.absId) A = some A_c),
      A_c.absId = A.absId ∧
      A_c.vals = A.vals.map (substGValWith expandRefMut loanOf θ) ++ A_c.vals.drop A.vals.length ∧
      A_c.vals.drop A.vals.length =
        (if expandRefMut then A.projs.filterMap (fun x => match x with
          | .projBorrows σ τ R => match substGTySym θ τ with
            | .refMut _ τ_in => if !(R.flatMap (mapRegion tps θ)).isEmpty && !τ_in.hasBorrows
                then some (.borrowMut (loanOf σ) (.ignored τ_in)) else none
            | _ => none
          | .projLoans σ τ R => match substGTySym θ τ with
            | .refMut _ τ_in => if !(R.flatMap (mapRegion tps θ)).isEmpty && !τ_in.hasBorrows
                then some (.loanMut (loanOf σ) τ_in) else none
            | _ => none
          | _ => none) else []) := by
    intro b B Bc hBer hsb
    unfold substGRegionAbsWith? at hsb
    simp only [hBer, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hsb
    subst hsb
    exact ⟨rfl, by dsimp only []; rw [List.drop_left' (by simp)], List.drop_left' (by simp)⟩
  cases hAer : A.isErased tps θ
  · have hfind_c := substGStateWith_findAbs?_of_not_erased expandRefMut loanOf tps θ hA hAer
    dsimp only [] at hfind_c
    cases hsub : substGRegionAbsWith? expandRefMut loanOf tps θ
        ((Ω_l.abs.filter (fun B => !B.isErased tps θ)).map GRegionAbs.absId) A with
    | none =>
      unfold substGRegionAbsWith? at hsub; simp [hAer] at hsub
    | some A_c =>
      rw [hsub] at hfind_c
      obtain ⟨hid, hextra, hdrop_eq⟩ := hdrop_eq_aux expandRefMut A A_c hAer hsub
      have hperm_c : A_c.vals.Perm
          (vals'.map (substGValWith expandRefMut loanOf θ) ++ A_c.vals.drop A.vals.length) :=
        (List.Perm.of_eq hextra).trans
          ((hperm.map (substGValWith expandRefMut loanOf θ)).append_right (A_c.vals.drop A.vals.length))
      have huniq_c := substGStateWith_uniqueAbsAt expandRefMut loanOf tps θ huniq
      have hfind_c' : (substGStateWith expandRefMut loanOf tps θ Ω_l).findAbs? A_c.absId = some A_c := by
        rw [hid]; exact hfind_c
      obtain ⟨Ac', hsub', heq_upd'⟩ :=
        substGStateWith_updateAbsVals expandRefMut loanOf tps θ hA huniq hAer vals'
      have hAc_eq : Ac' = A_c := Option.some.inj (hsub'.symm.trans hsub)
      rw [hAc_eq] at heq_upd'
      have heq_upd : substGStateWith expandRefMut loanOf tps θ (Ω_l.updateAbsVals A.absId vals') =
          (substGStateWith expandRefMut loanOf tps θ Ω_l).updateAbsVals A_c.absId
            (vals'.map (substGValWith expandRefMut loanOf θ) ++ A_c.vals.drop A.vals.length) := by
        rw [hid, heq_upd', hdrop_eq]
      rw [heq_upd, hfind_c]
      simpa [hid] using LLBCSharp.StateRelITree.absPerm hfind_c' hperm_c (by rw [hid]; exact huniq_c)
  · have hmemA : A ∈ Ω_l.abs := List.mem_of_find?_eq_some hA
    have hvals_nil : A.vals = [] := (her A hmemA hAer).1
    have hvals'_nil : vals' = [] := by
      rw [hvals_nil] at hperm; exact hperm.nil_eq.symm
    have hfind_c := substGStateWith_findAbs?_of_erased expandRefMut loanOf tps θ huniq hA hAer
    have heq_st : substGStateWith expandRefMut loanOf tps θ (Ω_l.updateAbsVals A.absId vals') =
        substGStateWith expandRefMut loanOf tps θ Ω_l := by
      rw [hvals'_nil, ← hvals_nil, gState_updateAbsVals_eq_self hA huniq]
    rw [heq_st, hfind_c]
    exact LLBCSharp.StateRelITree.refl _ k_r

theorem stateRelGen_absClearValue_substWith {E : Effect} {R : Type}
    (expandRefMut : Bool) (loanOf : LLBCSharp.SymId → LLBC.Loan)
    (tps : List TyParamDecl) (θ : TySubst)
    {Ω_l : GState} {A : GRegionAbs} {v : GVal} {pre suf : List GVal}
    (her : ErasedAbsEmptyVals tps θ Ω_l)
    (hA : Ω_l.lookupAbs? A.absId = some A)
    (hclear : v.hasNoLoansOrBorrows tps = true)
    (hvals : A.vals = pre ++ [v] ++ suf)
    (huniq : Ω_l.UniqueAbsAt A.absId) (k_r : ContITree E R) :
    LLBCSharp.StateRelITree
      (substGStateWith expandRefMut loanOf tps θ Ω_l)
      (substGStateWith expandRefMut loanOf tps θ (Ω_l.updateAbsVals A.absId (pre ++ suf)))
      k_r k_r := by
  have hAer : A.isErased tps θ = false := by
    cases h : A.isErased tps θ
    · rfl
    · exfalso
      have hnil := (her A (List.mem_of_find?_eq_some hA) h).1
      rw [hnil] at hvals; cases pre <;> cases hvals
  have hfind_c := substGStateWith_findAbs?_of_not_erased expandRefMut loanOf tps θ hA hAer
  dsimp only [] at hfind_c
  cases hsub : substGRegionAbsWith? expandRefMut loanOf tps θ
      ((Ω_l.abs.filter (fun B => !B.isErased tps θ)).map GRegionAbs.absId) A with
  | none =>
    unfold substGRegionAbsWith? at hsub; simp [hAer] at hsub
  | some A_c =>
    rw [hsub] at hfind_c
    have hAc_fields : A_c.absId = A.absId ∧
        A_c.vals = A.vals.map (substGValWith expandRefMut loanOf θ) ++ A_c.vals.drop A.vals.length ∧
        A_c.vals.drop A.vals.length =
          (if expandRefMut then A.projs.filterMap (fun x => match x with
            | .projBorrows σ τ R => match substGTySym θ τ with
              | .refMut _ τ_in => if !(R.flatMap (mapRegion tps θ)).isEmpty && !τ_in.hasBorrows
                  then some (.borrowMut (loanOf σ) (.ignored τ_in)) else none
              | _ => none
            | .projLoans σ τ R => match substGTySym θ τ with
              | .refMut _ τ_in => if !(R.flatMap (mapRegion tps θ)).isEmpty && !τ_in.hasBorrows
                  then some (.loanMut (loanOf σ) τ_in) else none
              | _ => none
            | _ => none) else []) := by
      unfold substGRegionAbsWith? at hsub
      simp only [hAer, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hsub
      cases hsub
      exact ⟨rfl, by dsimp only []; rw [List.drop_left' (by simp)], List.drop_left' (by simp)⟩
    obtain ⟨hid, hextra, hdrop_eq⟩ := hAc_fields
    have hmap_vals : A.vals.map (substGValWith expandRefMut loanOf θ) =
        pre.map (substGValWith expandRefMut loanOf θ) ++
          [substGValWith expandRefMut loanOf θ v] ++
          suf.map (substGValWith expandRefMut loanOf θ) := by
      rw [hvals]; simp
    have hAc_vals : A_c.vals =
        pre.map (substGValWith expandRefMut loanOf θ) ++
          [substGValWith expandRefMut loanOf θ v] ++
          (suf.map (substGValWith expandRefMut loanOf θ) ++ A_c.vals.drop A.vals.length) :=
      hextra.trans (by rw [hmap_vals, List.append_assoc, List.append_assoc])
    have hclear_c := substGValWith_hasNoLoansOrBorrows_of_hasNoLoansOrBorrows expandRefMut loanOf θ hclear
    have huniq_c := substGStateWith_uniqueAbsAt expandRefMut loanOf tps θ huniq
    have hfind_c' : (substGStateWith expandRefMut loanOf tps θ Ω_l).findAbs? A_c.absId = some A_c := by
      rw [hid]; exact hfind_c
    obtain ⟨Ac', hsub', heq_upd'⟩ :=
      substGStateWith_updateAbsVals expandRefMut loanOf tps θ hA huniq hAer (pre ++ suf)
    have hAc_eq : Ac' = A_c := Option.some.inj (hsub'.symm.trans hsub)
    rw [hAc_eq] at heq_upd'
    have heq_upd : substGStateWith expandRefMut loanOf tps θ (Ω_l.updateAbsVals A.absId (pre ++ suf)) =
        (substGStateWith expandRefMut loanOf tps θ Ω_l).updateAbsVals A_c.absId
          (pre.map (substGValWith expandRefMut loanOf θ) ++
            (suf.map (substGValWith expandRefMut loanOf θ) ++ A_c.vals.drop A.vals.length)) := by
      rw [hid, heq_upd', hdrop_eq, List.map_append, List.append_assoc]
    rw [heq_upd]
    exact .absClearValue hfind_c' hclear_c hAc_vals (by rw [hid]; exact huniq_c)

theorem stateRelGen_absTaintNoPureShr_substWith {E : Effect} {R : Type}
    (expandRefMut : Bool) (loanOf : LLBCSharp.SymId → LLBC.Loan)
    (tps : List TyParamDecl) (θ : TySubst)
    (hnc : ∀ tp ∈ tps, (LLBCSharp.toSymbolicTy (θ tp.id)).containsRegion LLBCSharp.staticRegion = false)
    {Ω_l : GState} {A : GRegionAbs}
    (hA : Ω_l.lookupAbs? A.absId = some A)
    (hfalse : A.noPureShr = false)
    (hnoPureWaiter : ∀ C ∈ Ω_l.abs, A.absId ∈ C.waitsOn → C.noPureShr = true)
    (huniq : Ω_l.UniqueAbsAt A.absId)
    (hnotStatic : A.regions.contains LLBCSharp.staticRegion = false)
    (k_r : ContITree E R) :
    LLBCSharp.StateRelITree
      (substGStateWith expandRefMut loanOf tps θ Ω_l)
      (substGStateWith expandRefMut loanOf tps θ (Ω_l.updateAbsNoPureShr A.absId true))
      k_r k_r := by
  cases hAer : A.isErased tps θ
  · have hfind_c := substGStateWith_findAbs?_of_not_erased expandRefMut loanOf tps θ hA hAer
    dsimp only [] at hfind_c
    cases hsub : substGRegionAbsWith? expandRefMut loanOf tps θ
        ((Ω_l.abs.filter (fun B => !B.isErased tps θ)).map GRegionAbs.absId) A with
    | none =>
      unfold substGRegionAbsWith? at hsub; simp [hAer] at hsub
    | some A_c =>
      rw [hsub] at hfind_c
      have hid : A_c.absId = A.absId := by
        unfold substGRegionAbsWith? at hsub; simp only [hAer, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hsub
        subst hsub; rfl
      have hfalse_c : A_c.noPureShr = false := by
        unfold substGRegionAbsWith? at hsub
        simp only [hAer, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hsub
        subst hsub; exact hfalse
      have hnotStatic_c : A_c.isStatic = false := by
        unfold substGRegionAbsWith? at hsub
        simp only [hAer, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hsub
        subst hsub
        dsimp only [LLBCSharp.RegionAbs.isStatic]
        rw [beq_eq_false_iff_ne]
        intro heq
        have hfc := flatMap_mapRegion_containsStatic_false hnc hnotStatic
        rw [heq] at hfc; cases hfc
      have hnoPureWaiter_c : ∀ C_c ∈ (substGStateWith expandRefMut loanOf tps θ Ω_l).abs,
          A_c.absId ∈ C_c.waitsOn → C_c.noPureShr = true := by
        intro C_c hC hwait
        dsimp only [substGStateWith] at hC
        rw [List.mem_filterMap] at hC
        obtain ⟨C, hCmem, hsC⟩ := hC
        unfold substGRegionAbsWith? at hsC
        split at hsC
        · cases hsC
        · cases hsC
          exact hnoPureWaiter C hCmem (hid ▸ (List.mem_filter.mp hwait).1)
      have huniq_c := substGStateWith_uniqueAbsAt expandRefMut loanOf tps θ huniq
      have hfind_c' : (substGStateWith expandRefMut loanOf tps θ Ω_l).findAbs? A_c.absId = some A_c := by
        rw [hid]; exact hfind_c
      rw [substGStateWith_updateAbsNoPureShr expandRefMut loanOf tps θ hA huniq hAer, ← hid]
      exact .absTaintNoPureShr hfind_c' hfalse_c (by rw [hid]; exact huniq_c) hnoPureWaiter_c hnotStatic_c
  · rw [substGStateWith_updateAbsNoPureShr_of_erased expandRefMut loanOf tps θ hA huniq hAer]
    exact LLBCSharp.StateRelITree.refl _ k_r

theorem toAbsGen_waits_edgeOut_nil {tps : List TyParamDecl} :
    ∀ {v : GVal} {As : List GRegionAbs}, ToAbsGen tps v As →
      ∀ A ∈ As, A.waitsOn = [] ∧ A.edgeOutIds = [] := by
  intro v As hta
  induction hta with
  | empty _ => intro A hA; cases hA
  | plain _ _ _ _ => intro A hA; simp only [List.mem_singleton] at hA; subst hA; exact ⟨rfl, rfl⟩
  | sumLeft _ ih | sumRight _ ih => exact ih
  | pair _ _ _ ih₀ ih₁ =>
    intro A hA
    rcases List.mem_append.mp hA with h | h
    · exact ih₀ A h
    · exact ih₁ A h
  | sharedBorrow _ _ _ _ _ | sharedLoan _ _ _ _ _ | mutLoan _ _ _ _ _
  | mutBorrow _ _ _ _ _ _ _ _ | symB _ _ _ _ _ _ _ _ _ _ =>
    intro A hA; simp only [List.mem_singleton] at hA; subst hA; exact ⟨rfl, rfl⟩

theorem stateRelGen_toAbs_substWith {E : Effect} {R : Type}
    (expandRefMut : Bool) (loanOf : LLBCSharp.SymId → LLBC.Loan)
    (tps : List TyParamDecl) (fnRegs : List LLBC.RegionVar) (θ : TySubst)
    (hval : ValidTySubst tps fnRegs θ)
    (himp_uniq : ∀ tp ∈ tps, ∀ tp' ∈ tps, tp'.id ≠ tp.id →
      tp.implicitRegion.isSome → tp'.implicitRegion ≠ tp.implicitRegion)
    {Ω_l : GState} {u : LLBCSharp.Unnamed} {v : GVal} {As : List GRegionAbs}
    (hlook : Ω_l.lookupIdent? (.unnamed u) = some v)
    (htoAbs : ToAbsGen tps v As)
    (hnodup : (As.map GRegionAbs.absId).Nodup)
    (hfresh : ∀ A ∈ As, Ω_l.FreshAbsId A.absId)
    (hnoWaiterChild : ∀ A ∈ As, ∀ B ∈ Ω_l.abs, A.absId ∉ B.waitsOn ∧ A.absId ∉ B.edgeOutIds)
    (htoAbs_cb : ∀ {v' As'}, ToAbsGen tps v' As' →
      (∀ A ∈ As', ∀ σ τ r, GAbsProj.projBorrows σ τ [r] ∈ A.projs →
        ∀ r' ∈ τ.allExplicitRegions, r' ∈ fnRegs) →
      (∀ A ∈ As', ∀ σ τ r, GAbsProj.projBorrows σ τ [r] ∈ A.projs →
        (substGTySym θ τ).distinctRegions = A.regions.flatMap (mapRegion tps θ)) →
      LLBCSharp.ToAbs (substGValWith expandRefMut loanOf θ v')
        (As'.filterMap (substGRegionAbsWith? expandRefMut loanOf tps θ
          ((Ω_l.abs.filter (fun B => !B.isErased tps θ)).map GRegionAbs.absId))))
    (hexp : ∀ A ∈ As, ∀ σ τ r, GAbsProj.projBorrows σ τ [r] ∈ A.projs →
      ∀ r' ∈ τ.allExplicitRegions, r' ∈ fnRegs)
    (hdist : ∀ A ∈ As, ∀ σ τ r, GAbsProj.projBorrows σ τ [r] ∈ A.projs →
      (substGTySym θ τ).distinctRegions = A.regions.flatMap (mapRegion tps θ))
    (hnoNested : ∀ Ac ∈ As.filterMap (substGRegionAbsWith? expandRefMut loanOf tps θ
        ((Ω_l.abs.filter (fun B => !B.isErased tps θ)).map GRegionAbs.absId)),
      Ac.vals.all LLBCSharp.Val.noNestedMutSlots = true)
    (k_r : ContITree E R) :
    let keptIds := (Ω_l.abs.filter (fun B => !B.isErased tps θ)).map GRegionAbs.absId
    let m_u : SemEnv E → ITree (BaseE ⊕ₑ E) DataVal := fun ρ =>
      match ρ.getVar (.anon u) with | some dv => .ret dv | none => ITree.ub
    LLBCSharp.StateRelITree
      (substGStateWith expandRefMut loanOf tps θ Ω_l)
      (substGStateWith expandRefMut loanOf tps θ ((Ω_l.eraseIdent (.unnamed u)).pushAbsList As))
      k_r (synthToAbsGenITree expandRefMut loanOf tps θ keptIds m_u htoAbs k_r) := by
  intro keptIds m_u
  have hlook_c : (substGStateWith expandRefMut loanOf tps θ Ω_l) (.unnamed u) =
      some (substGValWith expandRefMut loanOf θ v) := by
    rw [substGStateWith_lookupIdent?, hlook]; rfl
  have htoAbs_itree := toAbsGen_toITree expandRefMut loanOf hval himp_uniq keptIds
    htoAbs_cb m_u htoAbs hexp hdist k_r
  have hnodup_c := nodup_map_absId_filterMap expandRefMut loanOf tps θ keptIds hnodup
  have hfresh_c : ∀ Ac ∈ As.filterMap (substGRegionAbsWith? expandRefMut loanOf tps θ keptIds),
      (substGStateWith expandRefMut loanOf tps θ Ω_l).FreshAbsId Ac.absId := by
    intro Ac hAc
    rw [List.mem_filterMap] at hAc
    obtain ⟨A, hA, hs⟩ := hAc
    have hid : Ac.absId = A.absId := by
      dsimp only [substGRegionAbsWith?] at hs
      split at hs
      · cases hs
      · cases hs; rfl
    rw [hid]
    exact substGStateWith_freshAbsId expandRefMut loanOf tps θ (hfresh A hA)
  have hkept_er : (((Ω_l.eraseIdent (.unnamed u)).abs.filter
      (fun B => !B.isErased tps θ)).map GRegionAbs.absId) = keptIds := rfl
  have hpush_eq : substGStateWith expandRefMut loanOf tps θ ((Ω_l.eraseIdent (.unnamed u)).pushAbsList As) =
      ((substGStateWith expandRefMut loanOf tps θ Ω_l).erase (.unnamed u)).pushAbsList
        (As.filterMap (substGRegionAbsWith? expandRefMut loanOf tps θ keptIds)) := by
    have hwe := toAbsGen_waits_edgeOut_nil htoAbs
    have hpush := substGStateWith_pushAbsList expandRefMut loanOf tps θ As
      (Ω_l.eraseIdent (.unnamed u)) hnoWaiterChild hwe hnodup
    dsimp only at hpush
    rw [hkept_er, substGStateWith_eraseIdent] at hpush
    exact hpush
  rw [hpush_eq]
  exact .toAbs hlook_c htoAbs_itree hnodup_c hfresh_c hnoNested

theorem stateRelGen_toAbsSymB_substWith {E : Effect} {R : Type}
    (expandRefMut : Bool) (loanOf : LLBCSharp.SymId → LLBC.Loan)
    (tps : List TyParamDecl) (fnRegs : List LLBC.RegionVar) (θ : TySubst)
    (hval : ValidTySubst tps fnRegs θ)
    (himp_uniq : ∀ tp ∈ tps, ∀ tp' ∈ tps, tp'.id ≠ tp.id →
      tp.implicitRegion.isSome → tp'.implicitRegion ≠ tp.implicitRegion)
    {Ω_l : GState} {u : LLBCSharp.Unnamed} {σ : LLBCSharp.SymId} {τ : GTy}
    {absId : LLBCSharp.AbsId} {regions : List LLBC.RegionVar}
    (hlook : Ω_l.lookupIdent? (.unnamed u) = some (.symB σ τ))
    (hfresh : Ω_l.FreshAbsId absId)
    (_hreg : regions ≠ [])
    (hflat : τ.flatMutGen tps = true)
    (hforget : τ.isFlatSymForgetGen tps = true)
    (hregs : (∃ tp ∈ tps, ∃ r_tp, tp.noBorrows = false ∧ tp.implicitRegion = some r_tp ∧
        τ = .tvar tp.id ∧ regions = [r_tp]) ∨
      (τ.hasBorrowsOf [] = true ∧ regions = (τ.allRegionsGen tps).eraseDups))
    (hnoStaticReg : regions.contains LLBCSharp.staticRegion = false)
    (hnoStaticTy : τ.mayContainStaticOf tps = false ∨ ∃ tp ∈ tps, τ = .tvar tp.id)
    (hnoWaiterChild : ∀ B ∈ Ω_l.abs, absId ∉ B.waitsOn ∧ absId ∉ B.edgeOutIds)
    (hdist : (substGTySym θ τ).hasBorrows = true →
      (substGTySym θ τ).distinctRegions = regions.flatMap (mapRegion tps θ))
    (k_r : ContITree E R) :
    let Ω_c := substGStateWith expandRefMut loanOf tps θ Ω_l
    let m_u : SemEnv E → ITree (BaseE ⊕ₑ E) DataVal := fun ρ =>
      match ρ.getVar (.anon u) with | some dv => .ret dv | none => ITree.ub
    let k_l := if (substGTySym θ τ).hasBorrows = false then k_r
      else if expandRefMut then
        match substGTySym θ τ with
        | .refMut _ τ_in =>
          if τ_in.hasBorrows = false then LLBCSharp.synthesizeToAbsMutBorrowITree m_u (.sym σ τ_in) [] absId k_r
          else LLBCSharp.synthesizeToAbsSymBITree m_u (substGTySym θ τ) absId k_r
        | _ => LLBCSharp.synthesizeToAbsSymBITree m_u (substGTySym θ τ) absId k_r
      else LLBCSharp.synthesizeToAbsSymBITree m_u (substGTySym θ τ) absId k_r
    LLBCSharp.StateRelITree Ω_c
      (substGStateWith expandRefMut loanOf tps θ
        ((Ω_l.eraseIdent (.unnamed u)).pushAbs
          { absId := absId, regions := regions, isImplicit := true,
            projs := regions.map (fun r => .projBorrows σ τ [r]) }))
      k_r k_l := by
  intro Ω_c m_u k_l
  have hnoStaticReg_c : (regions.flatMap (mapRegion tps θ)).contains LLBCSharp.staticRegion = false :=
    flatMap_mapRegion_containsStatic_false (fun _ htp => hval.not_containsStatic htp) hnoStaticReg
  have hnoStaticTy_c : (substGTySym θ τ).containsRegion LLBCSharp.staticRegion = false := by
    rcases hnoStaticTy with hnoStaticTy | ⟨tp, htp, rfl⟩
    · exact substGTySym_containsStatic_false_of_tp tps θ (fun tp htp => (hval tp htp).2.2.2.2.2.2.2.2.2.1)
        (fun _ htp _ => hval.not_containsStatic htp) τ hnoStaticTy
    · exact hval.not_containsStatic htp
  let A : GRegionAbs :=
    { absId := absId, regions := regions, isImplicit := true,
      projs := regions.map (fun r => .projBorrows σ τ [r]) }
  have hpush_er : substGStateWith expandRefMut loanOf tps θ ((Ω_l.eraseIdent (.unnamed u)).pushAbs A) =
      let keptIds₀ := (Ω_l.abs.filter (fun B => !B.isErased tps θ)).map GRegionAbs.absId
      let keptIds₁ := keptIds₀ ++ (if A.isErased tps θ then [] else [A.absId])
      match substGRegionAbsWith? expandRefMut loanOf tps θ keptIds₁ A with
      | some Ac => (Ω_c.erase (.unnamed u)).pushAbs Ac
      | none => Ω_c.erase (.unnamed u) := by
    have h := substGStateWith_pushAbs expandRefMut loanOf tps θ (Ω_l.eraseIdent (.unnamed u)) A
      (fun B hB => (hnoWaiterChild B hB).1) (fun B hB => (hnoWaiterChild B hB).2)
    dsimp only at h
    rw [substGStateWith_eraseIdent] at h
    exact h
  have hlook_c : Ω_c (.unnamed u) = some (substGValWith expandRefMut loanOf θ (.symB σ τ)) := by
    dsimp only [Ω_c]; rw [substGStateWith_lookupIdent?, hlook]; rfl
  have hfresh_c : Ω_c.FreshAbsId absId := substGStateWith_freshAbsId expandRefMut loanOf tps θ hfresh
  rw [hpush_er]; dsimp only
  by_cases hbor : (substGTySym θ τ).hasBorrows = false
  · have hflat_nil := toAbsGen_symB_subst_abs_case hval himp_uniq hregs hbor
    have hAer : A.isErased tps θ = true := by simp [GRegionAbs.isErased, A, hflat_nil]
    have hsub : substGRegionAbsWith? expandRefMut loanOf tps θ
        ((Ω_l.abs.filter (fun B => !B.isErased tps θ)).map GRegionAbs.absId ++
          if A.isErased tps θ = true then [] else [A.absId]) A = none := by
      unfold substGRegionAbsWith?; simp [hAer]
    rw [hsub]
    have hkl : k_l = k_r := by simp [k_l, hbor]
    have hv_eq : substGValWith expandRefMut loanOf θ (.symB σ τ) = .sym σ (substGTySym θ τ) := by
      cases expandRefMut
      · simp [substGValWith, hbor]
      · cases hτc : substGTySym θ τ with
        | refMut _ _ => rw [hτc] at hbor; simp [LLBCSharp.Ty.hasBorrows] at hbor
        | _ => rw [hτc] at hbor; simp [substGValWith, hτc, hbor]
    rw [hkl]
    have hlook_sym : Ω_c (.unnamed u) = some (.sym σ (substGTySym θ τ)) := by
      rw [← hv_eq]; exact hlook_c
    have hpush_nil : (Ω_c.erase (.unnamed u)).pushAbsList [] = Ω_c.erase (.unnamed u) := by
      apply LLBCSharp.State.ext
      · intro id; rfl
      · simp [LLBCSharp.State.pushAbsList]
    have hres := LLBCSharp.StateRelITree.toAbs (k_r := k_r) (k_l := k_r) hlook_sym
      (.empty (by simp [LLBCSharp.Val.hasNoLoansOrBorrows]))
      (by simp) (fun _ h => by cases h) (fun _ h => by cases h)
    rw [hpush_nil] at hres
    exact hres
  · have hbor_true : (substGTySym θ τ).hasBorrows = true := (Bool.not_eq_false _).mp hbor
    have hdist_eq := hdist hbor_true
    have hregs_ne : regions.flatMap (mapRegion tps θ) ≠ [] := by
      rw [← hdist_eq]
      intro heq
      have hne := toSymbolicTy_allRegions_ne_nil_of_hasBorrows (τ := substGTy θ τ) hbor_true
      cases hall : (substGTySym θ τ).allRegions with
      | nil => exact hne hall
      | cons x xs =>
        rw [LLBCSharp.Ty.distinctRegions, hall] at heq
        exact List.cons_ne_nil x _ heq
    have he_false : A.isErased tps θ = false := by simp [GRegionAbs.isErased, A, hregs_ne]
    have hflat_c : (substGTySym θ τ).flatMut = true := gTy_flatMut_subst hval hflat
    have hforget_c : (substGTySym θ τ).isFlatSymForget = true := gTy_isFlatSymForget_subst hval hforget
    cases he : expandRefMut
    · have hsub : substGRegionAbsWith? false loanOf tps θ
          ((Ω_l.abs.filter (fun B => !B.isErased tps θ)).map GRegionAbs.absId ++
            if A.isErased tps θ = true then [] else [A.absId]) A =
          some { absId := absId, regions := regions.flatMap (mapRegion tps θ), vals := [],
                 projs := (substGTySym θ τ).distinctRegions.map (fun r => .projBorrows σ (substGTySym θ τ) [r]) } := by
        unfold substGRegionAbsWith?
        simp [A, he_false, filterMap_projBorrows_of_regions tps hval, hdist_eq]
      rw [hsub]
      have hkl : k_l = LLBCSharp.synthesizeToAbsSymBITree m_u (substGTySym θ τ) absId k_r := by
        simp [k_l, hbor_true, he]
      rw [hkl]
      have hlook_sb : Ω_c (.unnamed u) = some (.symB σ (substGTySym θ τ)) := by
        have hsub_v : substGValWith false loanOf θ (.symB σ τ) = .symB σ (substGTySym θ τ) := by
          simp [substGValWith, hbor_true]
        rw [← hsub_v]; rw [← he]; exact hlook_c
      have hres := LLBCSharp.StateRelITree.toAbs hlook_sb
        (LLBCSharp.ToAbsITree.symB (m_u := m_u) (k := k_r)
          absId (regions.flatMap (mapRegion tps θ)) σ (substGTySym θ τ) hflat_c hforget_c
          hnoStaticReg_c hnoStaticTy_c)
        (by simp) (fun _ h => by simp only [List.mem_singleton] at h; subst h; exact hfresh_c)
        (fun _ h => by simp only [List.mem_singleton] at h; subst h; rfl)
      simpa [LLBCSharp.State.pushAbsList, LLBCSharp.State.pushAbs] using hres
    · cases hτc : substGTySym θ τ with
      | refMut ρ_c τ_in =>
        by_cases hbin : τ_in.hasBorrows = false
        · have hall_c : (substGTySym θ τ).allRegions = [ρ_c] := by
            rw [hτc]
            simp [LLBCSharp.Ty.allRegions, substGTySym_refMut_inner_allRegions_nil hτc hbin]
          have hdist_c : (substGTySym θ τ).distinctRegions = [ρ_c] :=
            distinctRegions_of_allRegions_singleton hall_c
          have hregs_c : regions.flatMap (mapRegion tps θ) = [ρ_c] := hdist_eq.symm.trans hdist_c
          have hsub : substGRegionAbsWith? true loanOf tps θ
                ((Ω_l.abs.filter (fun B => !B.isErased tps θ)).map GRegionAbs.absId ++
                  if A.isErased tps θ = true then [] else [A.absId]) A =
              some { absId := absId, regions := [ρ_c],
                     vals := [.borrowMut (loanOf σ) (.ignored τ_in)], projs := [] } := by
            unfold substGRegionAbsWith?
            simp only [he_false, Bool.false_eq_true, ↓reduceIte]
            dsimp only [A]
            simp only [List.map_nil, List.nil_append, hregs_c, Option.some.injEq]
            congr 2
            · simp only [List.filterMap_map]; dsimp only [Function.comp_def]
              simp only [hτc, hbin, Bool.not_false, Bool.and_true, List.flatMap_cons,
                List.flatMap_nil, List.append_nil]
              exact filterMap_nonEmpty_of_flatMap_singleton hval _ regions hregs_c
            · rw [List.eq_nil_iff_forall_not_mem]
              intro p hp; rw [List.mem_filterMap] at hp
              obtain ⟨q, hq, hp⟩ := hp; rw [List.mem_map] at hq
              obtain ⟨r, hr, rfl⟩ := hq
              cases hr_e : (mapRegion tps θ r).isEmpty <;> simp [hτc, hbin, hr_e, substGAbsProj?] at hp
          rw [hsub]
          have hkl : k_l = LLBCSharp.synthesizeToAbsMutBorrowITree m_u (.sym σ τ_in) [] absId k_r := by
            simp only [k_l, hbor_true, Bool.true_eq_false, ↓reduceIte, he]
            simp [hτc, hbin]
          rw [hkl]
          have hlook_bm : Ω_c (.unnamed u) = some (.borrowMut (loanOf σ) (.sym σ τ_in)) := by
            simpa [substGValWith, he, hτc, hbin] using hlook_c
          have hres := LLBCSharp.StateRelITree.toAbs hlook_bm
            (LLBCSharp.ToAbsITree.mutBorrow (m_u := m_u) (k := k_r)
              absId [ρ_c] (v := .sym σ τ_in) (As := [])
              (by simp [LLBCSharp.Val.hasNoBorrowsOrBot])
              (.empty (by simp [LLBCSharp.Val.hasNoLoansOrBorrows]))
              (by simp) rfl rfl (hregs_c ▸ hnoStaticReg_c))
            (by simp) (fun _ h => by simp only [List.mem_singleton] at h; subst h; exact hfresh_c)
            (fun _ h => by
              simp only [List.mem_singleton] at h; subst h
              simp [LLBCSharp.Val.noNestedMutSlots, LLBCSharp.Val.ty, hbin])
          simpa [LLBCSharp.State.pushAbsList, LLBCSharp.State.pushAbs] using hres
        · have hbin_t : τ_in.hasBorrows = true := (Bool.not_eq_false _).mp hbin
          have hsub : substGRegionAbsWith? true loanOf tps θ
                ((Ω_l.abs.filter (fun B => !B.isErased tps θ)).map GRegionAbs.absId ++
                  if A.isErased tps θ = true then [] else [A.absId]) A =
              some { absId := absId, regions := regions.flatMap (mapRegion tps θ), vals := [],
                     projs := (substGTySym θ τ).distinctRegions.map (fun r => .projBorrows σ (substGTySym θ τ) [r]) } := by
            unfold substGRegionAbsWith?
            simp only [he_false, Bool.false_eq_true, ↓reduceIte]
            dsimp only [A]
            simp only [List.map_nil, List.nil_append, Option.some.injEq]
            congr 2
            · rw [List.eq_nil_iff_forall_not_mem]
              intro v hv; rw [List.mem_filterMap] at hv
              obtain ⟨q, hq, hv⟩ := hv; rw [List.mem_map] at hq
              obtain ⟨r, _, rfl⟩ := hq; simp [hτc, hbin_t] at hv
            · rw [hdist_eq, ← filterMap_projBorrows_of_regions tps hval σ τ regions]
              simp only [List.filterMap_map]
              congr 1; funext r; dsimp only [Function.comp_def]; simp [hτc, hbin_t]
          rw [hsub]
          have hkl : k_l = LLBCSharp.synthesizeToAbsSymBITree m_u (substGTySym θ τ) absId k_r := by
            simp only [k_l, hbor_true, Bool.true_eq_false, ↓reduceIte, he]
            simp [hτc, hbin_t]
          rw [hkl]
          have hlook_sb : Ω_c (.unnamed u) = some (.symB σ (.refMut ρ_c τ_in)) := by
            simpa [substGValWith, he, hτc, hbin_t] using hlook_c
          have hto := LLBCSharp.ToAbsITree.symB (m_u := m_u) (k := k_r)
            absId (regions.flatMap (mapRegion tps θ)) σ (substGTySym θ τ) hflat_c hforget_c
            hnoStaticReg_c hnoStaticTy_c
          rw [hτc] at hto
          have hres := LLBCSharp.StateRelITree.toAbs hlook_sb hto
            (by simp) (fun _ h => by simp only [List.mem_singleton] at h; subst h; exact hfresh_c)
            (fun _ h => by simp only [List.mem_singleton] at h; subst h; rfl)
          simpa [hτc, LLBCSharp.State.pushAbsList, LLBCSharp.State.pushAbs] using hres
      | bool | int | unit | rawPtr _ | pair _ _ | sum _ _ | ref _ _ | unsafeCell _ | adt _ =>
        have hsub : substGRegionAbsWith? true loanOf tps θ
              ((Ω_l.abs.filter (fun B => !B.isErased tps θ)).map GRegionAbs.absId ++
                if A.isErased tps θ = true then [] else [A.absId]) A =
            some { absId := absId, regions := regions.flatMap (mapRegion tps θ), vals := [],
                   projs := (substGTySym θ τ).distinctRegions.map (fun r => .projBorrows σ (substGTySym θ τ) [r]) } := by
          unfold substGRegionAbsWith?
          simp only [he_false, Bool.false_eq_true, ↓reduceIte]
          dsimp only [A]
          simp only [List.map_nil, List.nil_append, Option.some.injEq]
          congr 2
          · rw [List.eq_nil_iff_forall_not_mem]
            intro v hv; rw [List.mem_filterMap] at hv
            obtain ⟨q, hq, hv⟩ := hv; rw [List.mem_map] at hq
            obtain ⟨r, _, rfl⟩ := hq; simp [hτc] at hv
          · rw [hdist_eq, ← filterMap_projBorrows_of_regions tps hval σ τ regions]
            simp only [List.filterMap_map]
            congr 1; funext r; dsimp only [Function.comp_def]; simp [hτc]
        rw [hsub]
        have hbor' := hτc ▸ hbor_true
        have hkl : k_l = LLBCSharp.synthesizeToAbsSymBITree m_u (substGTySym θ τ) absId k_r := by
          simp only [k_l, hbor_true, Bool.true_eq_false, ↓reduceIte, he]
          simp [hτc]
        rw [hkl]
        have hsub_v : substGValWith true loanOf θ (.symB σ τ) = .symB σ (substGTySym θ τ) := by
          dsimp only [substGValWith]; rw [hτc]; simp [hbor']
        have hlook_sb : Ω_c (.unnamed u) = some (.symB σ (substGTySym θ τ)) := by
          rw [← hsub_v]; rw [← he]; exact hlook_c
        have hres := LLBCSharp.StateRelITree.toAbs hlook_sb
          (LLBCSharp.ToAbsITree.symB (m_u := m_u) (k := k_r)
            absId (regions.flatMap (mapRegion tps θ)) σ (substGTySym θ τ) hflat_c hforget_c
            hnoStaticReg_c hnoStaticTy_c)
          (by simp) (fun _ h => by simp only [List.mem_singleton] at h; subst h; exact hfresh_c)
          (fun _ h => by simp only [List.mem_singleton] at h; subst h; rfl)
        simpa [LLBCSharp.State.pushAbsList, LLBCSharp.State.pushAbs] using hres

private theorem gVal_subst_containsSym_of_lookup_symB (expandRefMut : Bool)
    (loanOf : LLBCSharp.SymId → LLBC.Loan) (θ : TySubst)
    (σ_old : LLBCSharp.SymId) (τ : GTy)
    (hnoExp : (if expandRefMut then
        match substGTySym θ τ with | .refMut _ τ_in => τ_in.hasBorrows | _ => (substGTySym θ τ).hasBorrows
      else (substGTySym θ τ).hasBorrows) = true) :
    ∀ (vh : GHole) (v : GVal), GHole.lookupVal? v vh = some (.symB σ_old τ) →
      (substGValWith expandRefMut loanOf θ v).containsSym σ_old = true := by
  intro vh
  induction vh with
  | hole =>
    intro v hlook
    simp only [GHole.lookupVal?, Option.some.injEq] at hlook; subst hlook
    cases he : expandRefMut
    · rw [he] at hnoExp
      simp only [Bool.false_eq_true, ↓reduceIte] at hnoExp
      simp [substGValWith, hnoExp, LLBCSharp.Val.containsSym]
    · simp only [he, ↓reduceIte] at hnoExp
      dsimp only [substGValWith]
      cases hτ : substGTySym θ τ with
      | refMut _ τ_in =>
        rw [hτ] at hnoExp; simp [hnoExp, LLBCSharp.Val.containsSym]
      | _ =>
        have hb : (substGTySym θ τ).hasBorrows = true := by rw [hτ] at hnoExp ⊢; exact hnoExp
        rw [hτ] at hb; simp [hb, LLBCSharp.Val.containsSym]
  | pairL _ _ ih =>
    intro v hlook; cases v with
    | pair v₀ v₁ =>
      simp only [substGValWith, LLBCSharp.Val.containsSym, Bool.or_eq_true]
      exact Or.inl (ih v₀ hlook)
    | _ => simp [GHole.lookupVal?] at hlook
  | pairR _ _ ih =>
    intro v hlook; cases v with
    | pair v₀ v₁ =>
      simp only [substGValWith, LLBCSharp.Val.containsSym, Bool.or_eq_true]
      exact Or.inr (ih v₁ hlook)
    | _ => simp [GHole.lookupVal?] at hlook
  | sumLeft _ _ ih =>
    intro v hlook; cases v with
    | left v₀ _ => exact ih v₀ hlook
    | _ => simp [GHole.lookupVal?] at hlook
  | sumRight _ _ ih =>
    intro v hlook; cases v with
    | right _ v₀ => exact ih v₀ hlook
    | _ => simp [GHole.lookupVal?] at hlook
  | borrowMut _ _ ih =>
    intro v hlook; cases v with
    | borrowMut _ v₀ => exact ih v₀ hlook
    | _ => simp [GHole.lookupVal?] at hlook
  | loanShr _ _ ih =>
    intro v hlook; cases v with
    | loanShr _ v₀ => exact ih v₀ hlook
    | _ => simp [GHole.lookupVal?] at hlook
  | inVar _ _ _ | inAbs _ _ _ _ => intro _ hlook; unfold GHole.lookupVal? at hlook; cases hlook

private theorem freshSym_substLoan_of_freshSym {Ω : LLBCSharp.State}
    {σ : LLBCSharp.SymId} {ℓ_new ℓ_old : LLBC.Loan} (hfresh : Ω.FreshSym σ) :
    (Ω.substLoan ℓ_new ℓ_old).FreshSym σ := by
  have hval_cs : ∀ (w : LLBCSharp.Val), (w.substLoan ℓ_new ℓ_old).containsSym σ = w.containsSym σ := by
    intro w; induction w with
    | lit _ | rawPtr _ _ _ | bot _ | loanMut _ _ | borrowShr _ _ | borrowRes _ _
    | sym _ _ | symB _ _ | ignored _ => rfl
    | left _ _ ih | right _ _ ih | borrowMut _ _ ih | loanShr _ _ ih => exact ih
    | pair _ _ ih₀ ih₁ => simp [LLBCSharp.Val.substLoan, LLBCSharp.Val.containsSym, ih₀, ih₁]
  have hproj_cs : ∀ (p : LLBCSharp.AbsProj), (p.substLoan ℓ_new ℓ_old).containsSym σ = p.containsSym σ := by
    intro p; cases p <;> rfl
  intro hc
  rcases hc with ⟨id, v, hget, hcs⟩ | ⟨A, hA, hcs⟩
  · rw [LLBCSharp.State.substLoan_apply] at hget
    cases h0 : Ω id with
    | none => rw [h0] at hget; cases hget
    | some v0 =>
      rw [h0] at hget; cases hget
      rw [hval_cs] at hcs
      exact hfresh (Or.inl ⟨id, v0, h0, hcs⟩)
  · dsimp only [LLBCSharp.State.substLoan] at hA
    rw [List.mem_map] at hA
    obtain ⟨A0, hA0, rfl⟩ := hA
    simp only [LLBCSharp.RegionAbs.containsSym, LLBCSharp.RegionAbs.containsValsSym,
      LLBCSharp.RegionAbs.containsProjsSym, LLBCSharp.RegionAbs.substLoan, Bool.or_eq_true,
      List.any_eq_true, List.mem_map] at hcs
    rcases hcs with ⟨v, ⟨v0, hv0, rfl⟩, hv⟩ | ⟨p, ⟨p0, hp0, rfl⟩, hp⟩
    · rw [hval_cs] at hv
      exact hfresh (Or.inr ⟨A0, hA0, by
        simp only [LLBCSharp.RegionAbs.containsSym, LLBCSharp.RegionAbs.containsValsSym,
          Bool.or_eq_true, List.any_eq_true]
        exact Or.inl ⟨v0, hv0, hv⟩⟩)
    · rw [hproj_cs] at hp
      exact hfresh (Or.inr ⟨A0, hA0, by
        simp only [LLBCSharp.RegionAbs.containsSym, LLBCSharp.RegionAbs.containsProjsSym,
          Bool.or_eq_true, List.any_eq_true]
        exact Or.inr ⟨p0, hp0, hp⟩⟩)

private theorem state_lookup_substGValHole_expand_of_substSymB
    (loanOf : LLBCSharp.SymId → LLBC.Loan) (θ : TySubst)
    (σ_new σ_old : LLBCSharp.SymId) (τ : GTy) (ρ_r : LLBC.RegionVar) (τ_in : LLBCSharp.Ty)
    (hτ : substGTySym θ τ = .refMut ρ_r τ_in) (htb : τ_in.hasBorrows = false) :
    ∀ (vh : GHole) (base : LLBCSharp.Hole) {v : GVal} (Ω_c : LLBCSharp.State),
      GHole.lookupVal? v vh = some (.symB σ_old τ) →
      Ω_c.lookup base = some ((substGValWith true loanOf θ v).substLoan (loanOf σ_new) (loanOf σ_old)) →
      Ω_c.lookup (.step (substGValHole base vh) .borrowMut) = some (.sym σ_old τ_in) := by
  intro vh
  induction vh with
  | hole =>
    intro base v Ω_c hlook hbase
    simp only [GHole.lookupVal?, Option.some.injEq] at hlook; subst hlook
    have hs_old : substGValWith true loanOf θ (.symB σ_old τ) =
        .borrowMut (loanOf σ_old) (.sym σ_old τ_in) := by
      dsimp only [substGValWith]; rw [hτ]; simp [htb]
    rw [hs_old] at hbase
    simp only [LLBCSharp.Val.substLoan, beq_self_eq_true, ↓reduceIte] at hbase
    simp only [substGValHole, LLBCSharp.State.lookup]
    rw [hbase]
  | pairL vh _ ih =>
    intro base v Ω_c hlook hbase; cases v with
    | pair v₀ v₁ =>
      dsimp only [substGValWith, LLBCSharp.Val.substLoan] at hbase
      exact ih (.step base .fst) Ω_c hlook (by dsimp only [LLBCSharp.State.lookup]; rw [hbase])
    | _ => simp [GHole.lookupVal?] at hlook
  | pairR _ vh ih =>
    intro base v Ω_c hlook hbase; cases v with
    | pair v₀ v₁ =>
      dsimp only [substGValWith, LLBCSharp.Val.substLoan] at hbase
      exact ih (.step base .snd) Ω_c hlook (by dsimp only [LLBCSharp.State.lookup]; rw [hbase])
    | _ => simp [GHole.lookupVal?] at hlook
  | sumLeft vh _ ih =>
    intro base v Ω_c hlook hbase; cases v with
    | left v₀ _ =>
      dsimp only [substGValWith, LLBCSharp.Val.substLoan] at hbase
      exact ih (.step base .left) Ω_c hlook (by dsimp only [LLBCSharp.State.lookup]; rw [hbase])
    | _ => simp [GHole.lookupVal?] at hlook
  | sumRight _ vh ih =>
    intro base v Ω_c hlook hbase; cases v with
    | right _ v₀ =>
      dsimp only [substGValWith, LLBCSharp.Val.substLoan] at hbase
      exact ih (.step base .right) Ω_c hlook (by dsimp only [LLBCSharp.State.lookup]; rw [hbase])
    | _ => simp [GHole.lookupVal?] at hlook
  | borrowMut _ vh ih =>
    intro base v Ω_c hlook hbase; cases v with
    | borrowMut _ v₀ =>
      dsimp only [substGValWith, LLBCSharp.Val.substLoan] at hbase
      exact ih (.step base .borrowMut) Ω_c hlook (by dsimp only [LLBCSharp.State.lookup]; rw [hbase])
    | _ => simp [GHole.lookupVal?] at hlook
  | loanShr _ vh ih =>
    intro base v Ω_c hlook hbase; cases v with
    | loanShr _ v₀ =>
      dsimp only [substGValWith, LLBCSharp.Val.substLoan] at hbase
      exact ih (.step base .loanShr) Ω_c hlook (by dsimp only [LLBCSharp.State.lookup]; rw [hbase])
    | _ => simp [GHole.lookupVal?] at hlook
  | inVar _ _ _ | inAbs _ _ _ _ => simp [GHole.lookupVal?]

theorem stateRelGen_substSymBAt_substWith {E : Effect} {R : Type}
    (expandRefMut : Bool) (loanOf : LLBCSharp.SymId → LLBC.Loan)
    {tps : List TyParamDecl} {fnRegs : List LLBC.RegionVar} {θ : TySubst}
    (hval : ValidTySubst tps fnRegs θ)
    (himp_uniq : ∀ tp ∈ tps, ∀ tp' ∈ tps, tp'.id ≠ tp.id →
      tp.implicitRegion.isSome → tp'.implicitRegion ≠ tp.implicitRegion)
    {Ω_l : GState} {h : GHole} (σ_new σ_old : LLBCSharp.SymId) {τ : GTy}
    (her : ErasedAbsEmptyVals tps θ Ω_l)
    (hlook : Ω_l.lookupHole? h = some (.symB σ_old τ))
    (hnotInAbs : h.insideAbs = false)
    (hfresh : Ω_l.FreshSym σ_new)
    (hunique : (Ω_l.updateHole? h (.bot τ)).map (·.hasNoEnvOrValsSym σ_old) = some true)
    (hprojsTy : ∀ A ∈ Ω_l.abs, ∀ p ∈ A.projs, p.containsSym σ_old = true →
      A.isImplicit = true ∧ p.ty = τ ∧ ∀ r ∈ p.regions, r ∈ τ.allRegionsGen tps)
    (hnr : τ.noRawPtrRegionsStrictGen tps = true)
    (hreg2 : expandRefMut = true → ∀ ρ_r τ_in, substGTySym θ τ = .refMut ρ_r τ_in →
      τ_in.hasBorrows = false →
      (∀ σ, σ ≠ σ_old → loanOf σ ≠ loanOf σ_old) ∧
      (substGStateWith true loanOf tps θ Ω_l).FreshLoan (loanOf σ_new) ∧
      (substGStateWith true loanOf tps θ Ω_l).ValidSubstLoan (loanOf σ_old) ∧
      (∀ A ∈ Ω_l.abs, ∀ v ∈ A.vals, v.containsLoan (loanOf σ_old) = false) ∧
      (∀ A ∈ Ω_l.abs, ∀ p ∈ A.projs, p.containsLoan (loanOf σ_old) = false) ∧
      (∀ id' w, id' ≠ (match h with | .inVar id _ => id | _ => .unnamed 0) →
        Ω_l.lookupIdent? id' = some w → w.containsLoan (loanOf σ_old) = false) ∧
      (∃ Ω_b, Ω_l.updateHole? h (.bot τ) = some Ω_b ∧
        ∀ v_b, (match h with | .inVar id _ => Ω_b.lookupIdent? id = some v_b | _ => False) →
          v_b.containsLoan (loanOf σ_old) = false))
    (k_r : ContITree E R) :
    let Ω_c := substGStateWith expandRefMut loanOf tps θ Ω_l
    let k_l : ContITree E R := if (substGTySym θ τ).hasBorrows = false then
        fun ρ => ITree.bind
          (holeOrFallbackReaderITree Ω_c (substGHole h) (.sym σ_old (substGTySym θ τ)) ρ)
          (fun dv => k_r (ρ.setVar (.sym σ_new) dv))
      else if expandRefMut then
        match substGTySym θ τ with
        | .refMut _ τ_in =>
          if τ_in.hasBorrows = false then
            fun ρ => ITree.bind
              (holeOrFallbackReaderITree (Ω_c.substLoan (loanOf σ_new) (loanOf σ_old))
                (.step (substGHole h) .borrowMut) (.sym σ_old τ_in) ρ)
              (fun dv => k_r (ρ.setVar (.sym σ_new) dv))
          else fun ρ => match ρ.getVar (.sym σ_old) with
            | some dv => k_r (ρ.setVar (.sym σ_new) dv) | none => k_r ρ
        | _ => fun ρ => match ρ.getVar (.sym σ_old) with
          | some dv => k_r (ρ.setVar (.sym σ_new) dv) | none => k_r ρ
      else fun ρ => match ρ.getVar (.sym σ_old) with
        | some dv => k_r (ρ.setVar (.sym σ_new) dv) | none => k_r ρ
    LLBCSharp.StateRelITree Ω_c
      (substGStateWith expandRefMut loanOf tps θ (Ω_l.substSymB σ_new σ_old)) k_r k_l := by
  intro Ω_c k_l
  have hrc : h.isRootedClean = true := lookupHole?_some_isRootedClean hlook
  have hnotInAbs_c : (substGHole h).insideAbs = false := by
    rw [substGHole_insideAbs hrc]; exact hnotInAbs
  have huniq_c : (substGHole h).UniqueAbsIn Ω_c :=
    substGStateWith_uniqueAbsIn expandRefMut loanOf tps θ hrc
      (GHole.uniqueAbsIn_of_insideAbs_false Ω_l hnotInAbs)
  by_cases hb : (substGTySym θ τ).hasBorrows = false
  · have hlook_c := substGStateWith_lookupHole? expandRefMut loanOf tps θ her hlook
    have hsym_c : substGValWith expandRefMut loanOf θ (.symB σ_old τ) =
        .sym σ_old (substGTySym θ τ) := by
      cases expandRefMut
      · simp [substGValWith, hb]
      · cases hτ : substGTySym θ τ with
        | refMut _ _ => rw [hτ] at hb; simp [LLBCSharp.Ty.hasBorrows] at hb
        | _ => rw [hτ] at hb; simp [substGValWith, hτ, hb]
    rw [hsym_c] at hlook_c
    have hupd_c := substGStateWith_substSymB_regime1 expandRefMut loanOf hval himp_uniq
      σ_new σ_old her hlook hnotInAbs hunique hprojsTy hnr hb
    have hfresh_c := substGStateWith_freshSym expandRefMut loanOf tps θ hfresh
    have hkl : k_l = fun ρ => ITree.bind
        (holeOrFallbackReaderITree Ω_c (substGHole h) (.sym σ_old (substGTySym θ τ)) ρ)
        (fun dv => k_r (ρ.setVar (.sym σ_new) dv)) := by
      simp [k_l, hb]
    rw [hkl]
    exact .toSymbolic hlook_c (by rfl) hfresh_c hupd_c
      (holeOrValITree_holeOrFallback (E := E) hlook_c hnotInAbs_c rfl) rfl rfl huniq_c
  · have hb_t : (substGTySym θ τ).hasBorrows = true := (Bool.not_eq_false _).mp hb
    have hreg3_tac : ∀ (hnoExp : expandRefMut = false ∨
        (match substGTySym θ τ with | .refMut _ τ_in => τ_in.hasBorrows | _ => true) = true),
        LLBCSharp.StateRelITree Ω_c
          (substGStateWith expandRefMut loanOf tps θ (Ω_l.substSymB σ_new σ_old)) k_r
          (fun ρ => match ρ.getVar (.sym σ_old) with
            | some dv => k_r (ρ.setVar (.sym σ_new) dv) | none => k_r ρ) := by
      intro hnoExp
      rw [substGStateWith_substSymB_regime3 expandRefMut loanOf tps θ σ_new σ_old
        hlook hnotInAbs hunique hprojsTy hb_t hnoExp]
      obtain ⟨id, vh, v₀, v₀_bot, rfl, hid, hvh, _, _, _, _⟩ :=
        gState_unpack_substSymBAt hlook hnotInAbs hunique
      have hnoExp' : (if expandRefMut then
          match substGTySym θ τ with | .refMut _ τ_in => τ_in.hasBorrows | _ => (substGTySym θ τ).hasBorrows
        else (substGTySym θ τ).hasBorrows) = true := by
        cases he : expandRefMut
        · simp [hb_t]
        · rcases hnoExp with hf | hm
          · rw [he] at hf; cases hf
          · simp only [↓reduceIte]
            generalize hτeq : substGTySym θ τ = τ_c at hm ⊢
            have hb' : τ_c.hasBorrows = true := hτeq ▸ hb_t
            cases τ_c with | refMut _ _ => exact hm | _ => exact hb'
      have hlook_c : Ω_c id = some (substGValWith expandRefMut loanOf θ v₀) := by
        dsimp only [Ω_c]; rw [substGStateWith_lookupIdent?, hid]; rfl
      have hcs : (substGValWith expandRefMut loanOf θ v₀).containsSym σ_old = true :=
        gVal_subst_containsSym_of_lookup_symB expandRefMut loanOf θ σ_old τ hnoExp' vh v₀ hvh
      have hbound : Ω_c.containsSym σ_old = true :=
        propext ⟨fun _ => rfl, fun _ => Or.inl ⟨id, _, hlook_c, hcs⟩⟩
      have hvals : Ω_c.hasValsSym σ_old = true :=
        LLBCSharp.State.hasValsSym_iff_containsValsSym.mpr (Or.inl ⟨id, _, hlook_c, hcs⟩)
      have hfresh_c := substGStateWith_freshSym expandRefMut loanOf tps θ hfresh
      exact .substSymB hbound hfresh_c hvals
    cases he : expandRefMut
    · subst he
      have hkl : k_l = fun ρ => match ρ.getVar (.sym σ_old) with
          | some dv => k_r (ρ.setVar (.sym σ_new) dv) | none => k_r ρ := by
        simp [k_l, hb_t]
      rw [hkl]
      exact hreg3_tac (Or.inl rfl)
    · subst he
      simp only [k_l, hb_t, Bool.true_eq_false, ↓reduceIte]
      cases hτc : substGTySym θ τ with
      | refMut ρ_r τ_in =>
        by_cases hbin : τ_in.hasBorrows = false
        · obtain ⟨hle, hfresh_loan, hvalid_loan, hnl_abs, hnl_projs, hnl_env, hnl_bot⟩ :=
            hreg2 rfl ρ_r τ_in hτc hbin
          simp only [hbin, ↓reduceIte]
          have hstep1 : LLBCSharp.StateRelITree Ω_c (Ω_c.substLoan (loanOf σ_new) (loanOf σ_old))
              (fun ρ => ITree.bind
                (holeOrFallbackReaderITree (Ω_c.substLoan (loanOf σ_new) (loanOf σ_old))
                  (.step (substGHole h) .borrowMut) (.sym σ_old τ_in) ρ)
                (fun dv => k_r (ρ.setVar (.sym σ_new) dv)))
              (fun ρ => ITree.bind
                (holeOrFallbackReaderITree (Ω_c.substLoan (loanOf σ_new) (loanOf σ_old))
                  (.step (substGHole h) .borrowMut) (.sym σ_old τ_in) ρ)
                (fun dv => k_r (ρ.setVar (.sym σ_new) dv))) :=
            .substLoan hfresh_loan hvalid_loan
          obtain ⟨id, vh, v₀, v₀_bot, rfl, hid, hvh, hvh_upd, hbot_ns, _, _⟩ :=
            gState_unpack_substSymBAt hlook hnotInAbs hunique
          have hbase_c : (Ω_c.substLoan (loanOf σ_new) (loanOf σ_old)).lookup (.id id) =
              some ((substGValWith true loanOf θ v₀).substLoan (loanOf σ_new) (loanOf σ_old)) := by
            simp [LLBCSharp.State.lookup, LLBCSharp.State.substLoan_apply, Ω_c,
              substGStateWith_lookupIdent?, hid]
          have hlook_loan : (Ω_c.substLoan (loanOf σ_new) (loanOf σ_old)).lookup
              (.step (substGHole (.inVar id vh)) .borrowMut) = some (.sym σ_old τ_in) := by
            rw [substGHole]
            exact state_lookup_substGValHole_expand_of_substSymB loanOf θ σ_new σ_old τ ρ_r τ_in
              hτc hbin vh (.id id) _ hvh hbase_c
          have hupd_loan := substGStateWith_substSymB_regime2 loanOf tps θ σ_new σ_old hlook
            hnotInAbs hunique hprojsTy hτc hbin hle hnl_abs hnl_projs hnl_env hnl_bot
          have hfresh_sym := freshSym_substLoan_of_freshSym
            (ℓ_new := loanOf σ_new) (ℓ_old := loanOf σ_old)
            (substGStateWith_freshSym true loanOf tps θ hfresh)
          have hna_step : (LLBCSharp.Hole.step (substGHole (.inVar id vh)) .borrowMut).insideAbs = false := by
            simp [LLBCSharp.Hole.insideAbs, hnotInAbs_c]
          have huniq_step : (LLBCSharp.Hole.step (substGHole (.inVar id vh)) .borrowMut).UniqueAbsIn
              (Ω_c.substLoan (loanOf σ_new) (loanOf σ_old)) := by
            simp [LLBCSharp.Hole.UniqueAbsIn, LLBCSharp.Hole.absId?_eq_none_of_insideAbs_false hna_step]
          have hstep2 := LLBCSharp.StateRelITree.toSymbolic hlook_loan (by rfl) hfresh_sym
            hupd_loan (holeOrValITree_holeOrFallback (E := E) hlook_loan hna_step rfl)
            rfl rfl huniq_step (k_r := k_r)
          exact .trans hstep1 hstep2
        · have hbin_t : τ_in.hasBorrows = true := (Bool.not_eq_false _).mp hbin
          simp only [hbin_t, Bool.true_eq_false, ↓reduceIte]
          exact hreg3_tac (Or.inr (by simp [hτc, hbin_t]))
      | bool | int | unit | rawPtr _ | pair _ _ | sum _ _ | ref _ _ | unsafeCell _ | adt _ =>
        exact hreg3_tac (Or.inr (by simp [hτc]))

theorem stateRelGen_substLoan_substWith {E : Effect} {R : Type}
    (expandRefMut : Bool) (loanOf : LLBCSharp.SymId → LLBC.Loan)
    (tps : List TyParamDecl) (θ : TySubst)
    {Ω_l : GState} (ℓ_new ℓ_old : LLBC.Loan)
    (hfresh : Ω_l.FreshLoan ℓ_new)
    (hne_old : expandRefMut = true → ∀ σ, loanOf σ ≠ ℓ_old)
    (hne_new : expandRefMut = true → ∀ σ, loanOf σ ≠ ℓ_new)
    (hvalid_c : (substGStateWith expandRefMut loanOf tps θ Ω_l).ValidSubstLoan ℓ_old)
    (k_r : ContITree E R) :
    LLBCSharp.StateRelITree
      (substGStateWith expandRefMut loanOf tps θ Ω_l)
      (substGStateWith expandRefMut loanOf tps θ (Ω_l.substLoan ℓ_new ℓ_old))
      k_r k_r := by
  rw [substGStateWith_substLoan expandRefMut loanOf tps θ Ω_l ℓ_new ℓ_old hne_old hne_new]
  exact .substLoan (substGStateWith_freshLoan expandRefMut loanOf tps θ hne_new hfresh) hvalid_c

theorem stateRelGen_absPermProjs_substWith {E : Effect} {R : Type}
    (expandRefMut : Bool) (loanOf : LLBCSharp.SymId → LLBC.Loan)
    (tps : List TyParamDecl) (θ : TySubst)
    {Ω_l : GState} {A : GRegionAbs} {projs' : List GAbsProj}
    (hA : Ω_l.lookupAbs? A.absId = some A)
    (hperm : A.projs.Perm projs')
    (huniq : Ω_l.UniqueAbsAt A.absId)
    (hnoExtra : expandRefMut = true → ∀ p ∈ A.projs, match p with
      | .projBorrows _ τ R | .projLoans _ τ R =>
        let R' := R.flatMap (mapRegion tps θ)
        match substGTySym θ τ with
        | .refMut _ τ_in => R'.isEmpty || τ_in.hasBorrows
        | _ => true
      | _ => true)
    (hpendNodup_c : ∀ A_c, (substGStateWith expandRefMut loanOf tps θ Ω_l).findAbs? A.absId = some A_c →
      A_c.pendingProjLoansData.Nodup ∧ A_c.pendingProjBorrowsData.Nodup)
    (k_r : ContITree E R) :
    LLBCSharp.StateRelITree
      (substGStateWith expandRefMut loanOf tps θ Ω_l)
      (substGStateWith expandRefMut loanOf tps θ (Ω_l.updateAbsProjs A.absId projs'))
      k_r
      (match (substGStateWith expandRefMut loanOf tps θ Ω_l).findAbs? A.absId with
        | some A_c => LLBCSharp.synthesizeAbsPermProjsITree A_c (projs'.filterMap (substGAbsProj? tps θ)) k_r
        | none => k_r) := by
  cases hAer : A.isErased tps θ
  · have hfind_c := substGStateWith_findAbs?_of_not_erased expandRefMut loanOf tps θ hA hAer
    dsimp only [] at hfind_c
    cases hsub : substGRegionAbsWith? expandRefMut loanOf tps θ
        ((Ω_l.abs.filter (fun B => !B.isErased tps θ)).map GRegionAbs.absId) A with
    | none => unfold substGRegionAbsWith? at hsub; simp [hAer] at hsub
    | some A_c =>
      rw [hsub] at hfind_c
      have hid : A_c.absId = A.absId := by
        unfold substGRegionAbsWith? at hsub
        simp only [hAer, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hsub
        subst hsub; rfl
      have hprojs_c : A_c.projs = A.projs.filterMap (substGAbsProj? tps θ) := by
        unfold substGRegionAbsWith? at hsub
        simp only [hAer, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hsub
        subst hsub
        dsimp only []
        cases he : expandRefMut
        · rfl
        · simp only [↓reduceIte]
          refine list_filterMap_congr A.projs _ _ fun p hp => ?_
          have hp_no := hnoExtra he p hp
          cases p with
          | projBorrows _ τ R | projLoans _ τ R =>
            dsimp only at hp_no
            cases hτ : substGTySym θ τ with
            | refMut _ τ_in =>
              rw [hτ] at hp_no
              simp only [Bool.or_eq_true] at hp_no
              rcases hp_no with hemp | hbin
              · simp only [hτ, hemp, Bool.not_true, Bool.false_and, Bool.false_eq_true, ↓reduceIte,
                  substGAbsProj?]
              · simp only [hτ, hbin, Bool.not_true, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
            | _ => simp [hτ]
          | pendingProjLoans _ _ _ | pendingProjBorrows _ _ _ => rfl
      have hnoExtra' : expandRefMut = true → ∀ p ∈ projs', match p with
          | .projBorrows _ τ R | .projLoans _ τ R =>
            let R' := R.flatMap (mapRegion tps θ)
            match substGTySym θ τ with
            | .refMut _ τ_in => R'.isEmpty || τ_in.hasBorrows
            | _ => true
          | _ => true := fun he p hp => hnoExtra he p (hperm.mem_iff.mpr hp)
      have hperm_c : A_c.projs.Perm (projs'.filterMap (substGAbsProj? tps θ)) := by
        rw [hprojs_c]; exact hperm.filterMap _
      have huniq_c := substGStateWith_uniqueAbsAt expandRefMut loanOf tps θ huniq
      have hfind_c' : (substGStateWith expandRefMut loanOf tps θ Ω_l).findAbs? A_c.absId = some A_c := by
        rw [hid]; exact hfind_c
      have heq_upd := substGStateWith_updateAbsProjs_of_not_erased expandRefMut loanOf tps θ hA huniq hAer
        hnoExtra' hnoExtra
      rw [heq_upd, hfind_c]
      simpa [hid] using LLBCSharp.StateRelITree.absPermProjs hfind_c' hperm_c (hpendNodup_c A_c hfind_c)
        (by rw [hid]; exact huniq_c)
  · have hfind_c := substGStateWith_findAbs?_of_erased expandRefMut loanOf tps θ huniq hA hAer
    rw [substGStateWith_updateAbsProjs_of_erased expandRefMut loanOf tps θ hA huniq hAer, hfind_c]
    exact LLBCSharp.StateRelITree.refl _ k_r

/-- Expand-mode (`expandRefMut = true`) variant of `stateRelGen_absPermProjs_substWith`,
    composing `StateRelITree.absPerm` (for permuted `extraVals`) with `StateRelITree.absPermProjs`
    without requiring `hnoExtra`. -/
theorem stateRelGen_absPermProjs_substTrue {E : Effect} {R : Type}
    (loanOf : LLBCSharp.SymId → LLBC.Loan)
    (tps : List TyParamDecl) (θ : TySubst)
    {Ω_l : GState} {A : GRegionAbs} {projs' : List GAbsProj}
    (hA : Ω_l.lookupAbs? A.absId = some A)
    (hperm : A.projs.Perm projs')
    (huniq : Ω_l.UniqueAbsAt A.absId)
    (hpendNodup_c : ∀ A_c, (substGStateWith true loanOf tps θ Ω_l).findAbs? A.absId = some A_c →
      A_c.pendingProjLoansData.Nodup ∧ A_c.pendingProjBorrowsData.Nodup)
    (k_r : ContITree E R) :
    LLBCSharp.StateRelITree
      (substGStateWith true loanOf tps θ Ω_l)
      (substGStateWith true loanOf tps θ (Ω_l.updateAbsProjs A.absId projs'))
      k_r
      (match (substGStateWith true loanOf tps θ Ω_l).findAbs? A.absId with
        | some A_c =>
          let vals_c' := A_c.vals.take A.vals.length ++ absPermProjsExpandVals loanOf tps θ projs'
          LLBCSharp.synthesizeAbsPermITree A_c vals_c'
            (LLBCSharp.synthesizeAbsPermProjsITree { A_c with vals := vals_c' }
              (absPermProjsExpandProjs tps θ projs') k_r)
        | none => k_r) := by
  cases hAer : A.isErased tps θ
  · have hfind_c := substGStateWith_findAbs?_of_not_erased true loanOf tps θ hA hAer
    dsimp only [] at hfind_c
    cases hsub : substGRegionAbsWith? true loanOf tps θ
        ((Ω_l.abs.filter (fun B => !B.isErased tps θ)).map GRegionAbs.absId) A with
    | none => unfold substGRegionAbsWith? at hsub; simp [hAer] at hsub
    | some A_c =>
      rw [hsub] at hfind_c
      have hid : A_c.absId = A.absId := by
        unfold substGRegionAbsWith? at hsub
        simp only [hAer, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hsub
        subst hsub; rfl
      have hAc_fields :
          A_c.vals = A.vals.map (substGValWith true loanOf θ) ++
            absPermProjsExpandVals loanOf tps θ A.projs ∧
          A_c.projs = absPermProjsExpandProjs tps θ A.projs := by
        unfold substGRegionAbsWith? at hsub
        simp only [hAer, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hsub
        subst hsub
        exact ⟨rfl, rfl⟩
      have htake : A_c.vals.take A.vals.length = A.vals.map (substGValWith true loanOf θ) := by
        rw [hAc_fields.1, List.take_left' (by simp)]
      let vals_c' := A.vals.map (substGValWith true loanOf θ) ++
        absPermProjsExpandVals loanOf tps θ projs'
      let projs_c' := absPermProjsExpandProjs tps θ projs'
      have hperm_vals : A_c.vals.Perm vals_c' := by
        rw [hAc_fields.1]
        exact List.Perm.append_left _ (hperm.filterMap _)
      have hperm_projs : A_c.projs.Perm projs_c' := by
        rw [hAc_fields.2]
        exact hperm.filterMap _
      have huniq_c := substGStateWith_uniqueAbsAt true loanOf tps θ huniq
      have hfind_c' : (substGStateWith true loanOf tps θ Ω_l).findAbs? A_c.absId = some A_c := by
        rw [hid]; exact hfind_c
      have hstep1 := LLBCSharp.StateRelITree.absPerm hfind_c' hperm_vals
        (by rw [hid]; exact huniq_c)
        (k_r := LLBCSharp.synthesizeAbsPermProjsITree { A_c with vals := vals_c' } projs_c' k_r)
      let Ω_mid := (substGStateWith true loanOf tps θ Ω_l).updateAbsVals A_c.absId vals_c'
      have hfind_mid : Ω_mid.findAbs? A_c.absId = some { A_c with vals := vals_c' } :=
        LLBCSharp.State.findAbs?_updateAbsVals_self hfind_c' vals_c'
      have huniq_mid : Ω_mid.UniqueAbsAt A_c.absId :=
        (LLBCSharp.State.uniqueAbsAt_updateAbsVals _ _ _ _).mpr (by rw [hid]; exact huniq_c)
      have hpend_mid :
          ({ A_c with vals := vals_c' } : LLBCSharp.RegionAbs).pendingProjLoansData.Nodup ∧
          ({ A_c with vals := vals_c' } : LLBCSharp.RegionAbs).pendingProjBorrowsData.Nodup :=
        hpendNodup_c A_c hfind_c
      have hstep2 := LLBCSharp.StateRelITree.absPermProjs (A := { A_c with vals := vals_c' })
        hfind_mid hperm_projs hpend_mid huniq_mid (k_r := k_r)
      have heq_upd := substGStateWith_updateAbsProjs_of_not_erased_expand (projs' := projs')
        loanOf tps θ hA huniq hAer
      have hcomb := LLBCSharp.StateRelITree.trans hstep1 hstep2
      have hst_eq : (Ω_mid.updateAbsProjs A_c.absId projs_c') =
          ((substGStateWith true loanOf tps θ Ω_l).updateAbsVals A.absId vals_c').updateAbsProjs A.absId projs_c' := by
        dsimp only [Ω_mid]; rw [hid]
      rw [hst_eq] at hcomb
      rw [heq_upd, hfind_c]
      dsimp only []
      rw [htake]
      exact hcomb
  · have hfind_c := substGStateWith_findAbs?_of_erased true loanOf tps θ huniq hA hAer
    rw [substGStateWith_updateAbsProjs_of_erased true loanOf tps θ hA huniq hAer, hfind_c]
    exact LLBCSharp.StateRelITree.refl _ k_r

/-! ## Section 3: `MergeAbs*`, `synthStateRelGenITree`, & `stateRelGen_substWith` -/

/-- Recursive check for `.loanShr ℓ _` anywhere inside a `GVal` (matching `LLBCSharp.Val.containsLoanShr`). -/
def GVal.containsLoanShrRec (ℓ : LLBC.Loan) : GVal → Bool
  | .loanShr ℓ' v => (ℓ == ℓ') || v.containsLoanShrRec ℓ
  | .lit _ | .unit | .bot _ | .ignored _ | .loanMut _ _ | .borrowShr _ _
  | .resBorrowMut _ _ | .sym _ _ | .symB _ _ => false
  | .left v _ | .right _ v | .borrowMut _ v => v.containsLoanShrRec ℓ
  | .pair v₀ v₁ => v₀.containsLoanShrRec ℓ || v₁.containsLoanShrRec ℓ

private theorem substGValWith_containsLoanShr (expandRefMut : Bool)
    (loanOf : LLBCSharp.SymId → LLBC.Loan) (θ : TySubst) (ℓ : LLBC.Loan) :
    ∀ (v : GVal), (substGValWith expandRefMut loanOf θ v).containsLoanShr ℓ = v.containsLoanShrRec ℓ
  | .lit _ | .unit | .bot _ | .ignored _ | .loanMut _ _ | .borrowShr _ _
  | .resBorrowMut _ _ | .sym _ _ => rfl
  | .symB _ τ => by
    dsimp only [substGValWith, GVal.containsLoanShrRec]
    cases expandRefMut
    · cases (substGTySym θ τ).hasBorrows <;> rfl
    · cases substGTySym θ τ
      all_goals
        first
        | (cases LLBCSharp.Ty.hasBorrows _ <;> rfl)
        | (dsimp only; cases !LLBCSharp.Ty.hasBorrows _ <;> rfl)
  | .left v _ | .right _ v | .borrowMut _ v =>
    substGValWith_containsLoanShr expandRefMut loanOf θ ℓ v
  | .loanShr ℓ' v => by
    simp [substGValWith, LLBCSharp.Val.containsLoanShr, GVal.containsLoanShrRec,
      substGValWith_containsLoanShr expandRefMut loanOf θ ℓ v]
  | .pair v₀ v₁ => by
    simp [substGValWith, LLBCSharp.Val.containsLoanShr, GVal.containsLoanShrRec,
      substGValWith_containsLoanShr expandRefMut loanOf θ ℓ v₀,
      substGValWith_containsLoanShr expandRefMut loanOf θ ℓ v₁]

private theorem substGValWith_containsLoanShr_false_of_containsLoanShr_false (expandRefMut : Bool)
    (loanOf : LLBCSharp.SymId → LLBC.Loan) (θ : TySubst) (ℓ : LLBC.Loan) {v : GVal}
    (h : v.containsLoanShrRec ℓ = false) :
    (substGValWith expandRefMut loanOf θ v).containsLoanShr ℓ = false := by
  rw [substGValWith_containsLoanShr]; exact h

private theorem gState_lookupIdent?_of_mem_env_nodup {env : List (LLBCSharp.Ident × GVal)}
    (hnodup : (env.map Prod.fst).Nodup) {id : LLBCSharp.Ident} {v : GVal}
    (hmem : (id, v) ∈ env) :
    env.lookup id = some v := by
  induction env with
  | nil => cases hmem
  | cons hd tl ih =>
    simp only [List.map_cons, List.nodup_cons] at hnodup
    rcases List.mem_cons.mp hmem with rfl | htl
    · simp [List.lookup]
    · have hne : (id == hd.1) = false := by
        apply beq_false_of_ne
        intro heq; apply hnodup.1
        rw [← heq]; exact List.mem_map.mpr ⟨(id, v), htl, rfl⟩
      simp [List.lookup, hne, ih hnodup.2 htl]

private theorem sum_countBorrowMut_eq_zero_of_all_zero {ℓ : LLBC.Loan} {l : List LLBCSharp.Val}
    (h : ∀ v ∈ l, v.countBorrowMut ℓ = 0) :
    (l.map (LLBCSharp.Val.countBorrowMut ℓ)).sum = 0 := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    simp [h x List.mem_cons_self, ih (fun y hy => h y (List.mem_cons_of_mem x hy))]

theorem substGStateWith_validSubstLoan (expandRefMut : Bool)
    (loanOf : LLBCSharp.SymId → LLBC.Loan) (tps : List TyParamDecl) (θ : TySubst)
    {Ω : GState} {ℓ : LLBC.Loan}
    (hnodup : (Ω.env.map Prod.fst).Nodup)
    (her : ErasedAbsEmptyVals tps θ Ω)
    (hvalid : Ω.ValidSubstLoan ℓ)
    (hne : expandRefMut = true → ∀ σ, loanOf σ ≠ ℓ)
    (hnoNested : Ω.containsLoanMut ℓ = true →
      (Ω.env.all (fun p => !p.2.containsLoanShrRec ℓ) = true ∧
        Ω.abs.all (fun A => A.vals.all (fun v => !v.containsLoanShrRec ℓ)) = true) ∨
      (substGStateWith expandRefMut loanOf tps θ Ω).ValidSubstLoan ℓ) :
    (substGStateWith expandRefMut loanOf tps θ Ω).ValidSubstLoan ℓ := by
  have hmut_iff : (substGStateWith expandRefMut loanOf tps θ Ω).containsLoanMut ℓ ↔
      Ω.containsLoanMut ℓ = true := by
    constructor
    · rintro (⟨id, vc, hget, hcm⟩ | ⟨Ac, hAc, hcm⟩)
      · rw [substGStateWith_lookupIdent?] at hget
        cases hl : Ω.lookupIdent? id with
        | none => rw [hl] at hget; cases hget
        | some v =>
          rw [hl] at hget; cases hget
          rw [substGValWith_containsLoanMut] at hcm
          exact Bool.or_eq_true _ _ |>.mpr (Or.inl (List.any_eq_true.mpr ⟨(id, v), mem_of_lookup_eq_some _ hl, hcm⟩))
      · dsimp only [substGStateWith] at hAc
        rw [List.mem_filterMap] at hAc
        obtain ⟨A, hA, hs⟩ := hAc
        simp only [LLBCSharp.RegionAbs.containsLoanMut, List.any_eq_true] at hcm
        obtain ⟨vc, hvc, hcm⟩ := hcm
        dsimp only [substGRegionAbsWith?] at hs
        split at hs
        · cases hs
        · cases hs
          dsimp only at hvc
          rw [List.mem_append] at hvc
          rcases hvc with hv | hv
          · rw [List.mem_map] at hv
            obtain ⟨v, hv, rfl⟩ := hv
            rw [substGValWith_containsLoanMut] at hcm
            exact Bool.or_eq_true _ _ |>.mpr (Or.inr (List.any_eq_true.mpr
              ⟨A, hA, List.any_eq_true.mpr ⟨v, hv, hcm⟩⟩))
          · exfalso
            cases expandRefMut
            · cases hv
            · simp only [↓reduceIte, List.mem_filterMap] at hv
              obtain ⟨p, _, hp⟩ := hv
              cases p with
              | projBorrows _ τ R =>
                dsimp only at hp
                cases hτ : substGTySym θ τ <;> simp [hτ] at hp
                rcases hp with ⟨_, rfl⟩
                simp [LLBCSharp.Val.containsLoanMut] at hcm
              | projLoans σ τ R =>
                dsimp only at hp
                cases hτ : substGTySym θ τ <;> simp [hτ] at hp
                rcases hp with ⟨_, rfl⟩
                simp only [LLBCSharp.Val.containsLoanMut, beq_iff_eq] at hcm
                exact absurd hcm.symm (hne rfl σ)
              | pendingProjLoans _ _ _ | pendingProjBorrows _ _ _ => cases hp
    · intro hm
      simp only [GState.containsLoanMut, Bool.or_eq_true, List.any_eq_true] at hm
      rcases hm with ⟨⟨id, v⟩, hmem, hcm⟩ | ⟨A, hA, hAm⟩
      · have hlk : Ω.lookupIdent? id = some v := gState_lookupIdent?_of_mem_env_nodup hnodup hmem
        have hget : (substGStateWith expandRefMut loanOf tps θ Ω) id =
            some (substGValWith expandRefMut loanOf θ v) := by
          rw [substGStateWith_lookupIdent?, hlk]; rfl
        exact Or.inl ⟨id, _, hget, by rw [substGValWith_containsLoanMut]; exact hcm⟩
      · simp only [GRegionAbs.containsLoanMut, List.any_eq_true] at hAm
        obtain ⟨v, hv, hcm⟩ := hAm
        have hner : A.isErased tps θ = false := by
          cases h : A.isErased tps θ
          · rfl
          · exfalso; rw [(her A hA h).1] at hv; cases hv
        cases hs : substGRegionAbsWith? expandRefMut loanOf tps θ
            ((Ω.abs.filter (fun B => !B.isErased tps θ)).map GRegionAbs.absId) A with
        | none => unfold substGRegionAbsWith? at hs; simp [hner] at hs
        | some Ac =>
          refine Or.inr ⟨Ac, ?_, ?_⟩
          · dsimp only [substGStateWith]
            exact List.mem_filterMap.mpr ⟨A, hA, hs⟩
          · unfold substGRegionAbsWith? at hs
            simp only [hner, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hs
            subst hs
            simp only [LLBCSharp.RegionAbs.containsLoanMut, List.any_eq_true]
            exact ⟨substGValWith expandRefMut loanOf θ v,
              List.mem_append.mpr (Or.inl (List.mem_map_of_mem hv)),
              by rw [substGValWith_containsLoanMut]; exact hcm⟩
  rcases hvalid with ⟨hlm, hamo, hnshr, hnbsr⟩ | ⟨hshr, hnlm, hnbm⟩
  · rcases hnoNested hlm with ⟨hno_env, hno_abs⟩ | hvc
    · refine Or.inl ⟨hmut_iff.mpr hlm, ?_, ?_,
          substGStateWith_not_containsBorrowShrRes expandRefMut loanOf tps θ hnbsr⟩
      · -- AtMostOneBorrowMut
        have hcbm_eq : ∀ (v : GVal), (substGValWith expandRefMut loanOf θ v).containsBorrowMut ℓ = v.containsBorrowMut ℓ :=
          fun _ => substGValWith_containsBorrowMut_of_ne expandRefMut loanOf θ ℓ hne
        have hcnt_eq : ∀ (v : GVal), (substGValWith expandRefMut loanOf θ v).countBorrowMut ℓ = v.countBorrowMut ℓ :=
          fun v => substGValWith_countBorrowMut_of_ne expandRefMut loanOf θ ℓ hne v
        have hsum_abs : (substGStateWith expandRefMut loanOf tps θ Ω).absCountBorrowMut ℓ ≤ Ω.absCountBorrowMut ℓ := by
          dsimp only [LLBCSharp.State.absCountBorrowMut, GState.absCountBorrowMut, substGStateWith]
          generalize ((Ω.abs.filter (fun B => !B.isErased tps θ)).map GRegionAbs.absId) = keptIds
          induction Ω.abs with
          | nil => simp
          | cons A As ih =>
            simp only [List.filterMap_cons, List.map_cons, List.sum_cons]
            cases hs : substGRegionAbsWith? expandRefMut loanOf tps θ keptIds A with
            | none => dsimp only; omega
            | some Ac =>
              simp only [List.map_cons, List.sum_cons]
              have hle_A : Ac.countBorrowMut ℓ ≤ A.countBorrowMut ℓ := by
                unfold substGRegionAbsWith? at hs
                split at hs
                · cases hs
                · cases hs
                  dsimp only [LLBCSharp.RegionAbs.countBorrowMut, GRegionAbs.countBorrowMut]
                  rw [List.map_append, List.sum_append, List.map_map]
                  have hm_eq : (A.vals.map (LLBCSharp.Val.countBorrowMut ℓ ∘ substGValWith expandRefMut loanOf θ)) =
                      A.vals.map (GVal.countBorrowMut ℓ) := by
                    congr 1; funext v; exact hcnt_eq v
                  rw [hm_eq]
                  cases he : expandRefMut
                  · simp
                  · simp only [↓reduceIte]
                    let extra := A.projs.filterMap (fun
                      | GAbsProj.projBorrows σ τ R =>
                        let R' := R.flatMap (mapRegion tps θ)
                        match substGTySym θ τ with
                        | .refMut _ τ_in =>
                          if !R'.isEmpty && !τ_in.hasBorrows then
                            some (LLBCSharp.Val.borrowMut (loanOf σ) (.ignored τ_in))
                          else none
                        | _ => none
                      | GAbsProj.projLoans σ τ R =>
                        let R' := R.flatMap (mapRegion tps θ)
                        match substGTySym θ τ with
                        | .refMut _ τ_in =>
                          if !R'.isEmpty && !τ_in.hasBorrows then
                            some (LLBCSharp.Val.loanMut (loanOf σ) τ_in)
                          else none
                        | _ => none
                      | _ => none)
                    have hall0 : ∀ vc ∈ extra, vc.countBorrowMut ℓ = 0 := by
                      intro vc hvc
                      dsimp only [extra] at hvc
                      rw [List.mem_filterMap] at hvc
                      obtain ⟨p, _, hp⟩ := hvc
                      have hneσ : ∀ σ, loanOf σ ≠ ℓ := hne he
                      cases p with
                      | projBorrows σ τ R =>
                        dsimp only at hp
                        cases hτ : substGTySym θ τ <;> simp [hτ] at hp
                        rcases hp with ⟨_, rfl⟩
                        simp [LLBCSharp.Val.countBorrowMut, Ne.symm (hneσ σ)]
                      | projLoans σ τ R =>
                        dsimp only at hp
                        cases hτ : substGTySym θ τ <;> simp [hτ] at hp
                        rcases hp with ⟨_, rfl⟩
                        rfl
                      | pendingProjLoans _ _ _ | pendingProjBorrows _ _ _ => cases hp
                    have hsum0 : (extra.map (LLBCSharp.Val.countBorrowMut ℓ)).sum = 0 :=
                      sum_countBorrowMut_eq_zero_of_all_zero hall0
                    change _ + (extra.map (LLBCSharp.Val.countBorrowMut ℓ)).sum ≤ _
                    rw [hsum0]; omega
              omega
        refine ⟨?_, ?_, Nat.le_trans hsum_abs hamo.2.2.1, ?_⟩
        · intro id vc hget
          rw [substGStateWith_lookupIdent?] at hget
          cases hl : Ω.lookupIdent? id with
          | none => rw [hl] at hget; cases hget
          | some v => rw [hl] at hget; cases hget; rw [hcnt_eq]; exact hamo.1 id v hl
        · intro id₁ id₂ vc₁ vc₂ hne_id h1 h2 hc1
          rw [substGStateWith_lookupIdent?] at h1 h2
          cases hl1 : Ω.lookupIdent? id₁ with
          | none => rw [hl1] at h1; cases h1
          | some v₁ =>
            cases hl2 : Ω.lookupIdent? id₂ with
            | none => rw [hl2] at h2; cases h2
            | some v₂ =>
              rw [hl1] at h1; rw [hl2] at h2; cases h1; cases h2
              rw [hcbm_eq] at hc1 ⊢
              exact hamo.2.1 id₁ id₂ v₁ v₂ hne_id hl1 hl2 hc1
        · rintro ⟨⟨id, vc, hget, hcm⟩, hge⟩
          rw [substGStateWith_lookupIdent?] at hget
          cases hl : Ω.lookupIdent? id with
          | none => rw [hl] at hget; cases hget
          | some v =>
            rw [hl] at hget; cases hget
            rw [hcbm_eq] at hcm
            exact hamo.2.2.2 ⟨⟨id, v, hl, hcm⟩, Nat.le_trans hge hsum_abs⟩
      · -- ¬ containsLoanShr
        rintro (⟨id, vc, hget, hcs⟩ | ⟨Ac, hAc, hcs⟩)
        · rw [substGStateWith_lookupIdent?] at hget
          cases hl : Ω.lookupIdent? id with
          | none => rw [hl] at hget; cases hget
          | some v =>
            rw [hl] at hget; cases hget
            rw [substGValWith_containsLoanShr] at hcs
            have hf := List.all_eq_true.mp hno_env (id, v) (mem_of_lookup_eq_some _ hl)
            simp [hcs] at hf
        · dsimp only [substGStateWith] at hAc
          rw [List.mem_filterMap] at hAc
          obtain ⟨A, hA, hs⟩ := hAc
          simp only [LLBCSharp.RegionAbs.containsLoanShr, List.any_eq_true] at hcs
          obtain ⟨vc, hvc, hcs⟩ := hcs
          dsimp only [substGRegionAbsWith?] at hs
          split at hs
          · cases hs
          · cases hs
            dsimp only at hvc
            rw [List.mem_append] at hvc
            rcases hvc with hv | hv
            · rw [List.mem_map] at hv
              obtain ⟨v, hv, rfl⟩ := hv
              rw [substGValWith_containsLoanShr] at hcs
              have hf := List.all_eq_true.mp (List.all_eq_true.mp hno_abs A hA) v hv
              simp [hcs] at hf
            · cases expandRefMut
              · cases hv
              · simp only [↓reduceIte, List.mem_filterMap] at hv
                obtain ⟨p, _, hp⟩ := hv
                cases p with
                | projBorrows _ τ R | projLoans _ τ R =>
                  dsimp only at hp
                  cases hτ : substGTySym θ τ <;> simp [hτ] at hp
                  rcases hp with ⟨_, rfl⟩
                  simp [LLBCSharp.Val.containsLoanShr] at hcs
                | pendingProjLoans _ _ _ | pendingProjBorrows _ _ _ => cases hp
    · exact hvc
  · -- Shared loan branch
    refine Or.inr ⟨?_, fun h => absurd (hmut_iff.mp h) (by simp [hnlm]), ?_⟩
    · simp only [GState.containsLoanShr, Bool.or_eq_true, List.any_eq_true] at hshr
      rcases hshr with ⟨⟨id, v⟩, hmem, htp⟩ | ⟨A, hA, hAs⟩
      · have hget : (substGStateWith expandRefMut loanOf tps θ Ω) id =
            some (substGValWith expandRefMut loanOf θ v) := by
          rw [substGStateWith_lookupIdent?]
          dsimp only [GState.lookupIdent?]
          rw [gState_lookupIdent?_of_mem_env_nodup hnodup hmem]; rfl
        exact Or.inl ⟨id, _, hget, (substGValWith_containsLoanShr_eq expandRefMut loanOf θ ℓ v).trans htp⟩
      · simp only [GRegionAbs.containsLoanShr, List.any_eq_true] at hAs
        obtain ⟨v, hv, htp⟩ := hAs
        have hner : A.isErased tps θ = false := by
          cases h : A.isErased tps θ
          · rfl
          · exfalso; rw [(her A hA h).1] at hv; cases hv
        cases hs : substGRegionAbsWith? expandRefMut loanOf tps θ
            ((Ω.abs.filter (fun B => !B.isErased tps θ)).map GRegionAbs.absId) A with
        | none => unfold substGRegionAbsWith? at hs; simp [hner] at hs
        | some Ac =>
          refine Or.inr ⟨Ac, List.mem_filterMap.mpr ⟨A, hA, hs⟩, ?_⟩
          unfold substGRegionAbsWith? at hs
          simp only [hner, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hs
          subst hs
          simp only [LLBCSharp.RegionAbs.containsLoanShr, List.any_eq_true]
          exact ⟨substGValWith expandRefMut loanOf θ v,
            List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨v, hv, rfl⟩)),
            (substGValWith_containsLoanShr_eq expandRefMut loanOf θ ℓ v).trans htp⟩
    · rintro (⟨id, vc, hget, hbm⟩ | ⟨Ac, hAc, hbm⟩)
      · rw [substGStateWith_lookupIdent?] at hget
        cases hl : Ω.lookupIdent? id with
        | none => rw [hl] at hget; cases hget
        | some v =>
          rw [hl] at hget; cases hget
          rw [substGValWith_containsBorrowMut_of_ne expandRefMut loanOf θ ℓ hne] at hbm
          have hbot : Ω.containsBorrowMut ℓ = true :=
            Bool.or_eq_true _ _ |>.mpr (Or.inl (List.any_eq_true.mpr ⟨(id, v), mem_of_lookup_eq_some _ hl, hbm⟩))
          rw [hbot] at hnbm; cases hnbm
      · dsimp only [substGStateWith] at hAc
        rw [List.mem_filterMap] at hAc
        obtain ⟨A, hA, hs⟩ := hAc
        simp only [LLBCSharp.RegionAbs.containsBorrowMut, List.any_eq_true] at hbm
        obtain ⟨vc, hvc, hbm⟩ := hbm
        unfold substGRegionAbsWith? at hs
        split at hs
        · cases hs
        · cases hs
          dsimp only at hvc
          rw [List.mem_append] at hvc
          rcases hvc with hv | hv
          · rw [List.mem_map] at hv
            obtain ⟨v, hv, rfl⟩ := hv
            rw [substGValWith_containsBorrowMut_of_ne expandRefMut loanOf θ ℓ hne] at hbm
            have hbot : Ω.containsBorrowMut ℓ = true :=
              Bool.or_eq_true _ _ |>.mpr (Or.inr (List.any_eq_true.mpr
                ⟨A, hA, List.any_eq_true.mpr ⟨v, hv, hbm⟩⟩))
            rw [hbot] at hnbm; cases hnbm
          · cases expandRefMut
            · cases hv
            · simp only [↓reduceIte, List.mem_filterMap] at hv
              obtain ⟨p, _, hp⟩ := hv
              cases p with
              | projBorrows σ τ R | projLoans σ τ R =>
                dsimp only at hp
                cases hτ : substGTySym θ τ <;> simp [hτ] at hp
                rcases hp with ⟨_, rfl⟩
                have hne_l := hne rfl σ
                simp [LLBCSharp.Val.containsBorrowMut, beq_false_of_ne hne_l.symm] at hbm
              | pendingProjLoans _ _ _ | pendingProjBorrows _ _ _ => cases hp

theorem mergeAbsGen_invariants :
    ∀ {A₀ A₁ A : GRegionAbs}, MergeAbsGen A₀ A₁ A →
      A.isImplicit = A₀.isImplicit ∧ A₀.isImplicit = A₁.isImplicit ∧
      (∀ r, r ∈ A.regions ↔ r ∈ A₀.regions ∨ r ∈ A₁.regions) ∧
      (∀ v ∈ A.vals, v ∈ A₀.vals ∨ v ∈ A₁.vals) ∧
      (∀ p ∈ A.projs, p ∈ A₀.projs ∨ p ∈ A₁.projs) ∧
      (∀ w ∈ A.waitsOn, (w ∈ A₀.waitsOn ∨ w ∈ A₁.waitsOn) ∧ w ≠ A₀.absId ∧ w ≠ A₁.absId ∧ w ≠ A.absId) ∧
      (∀ e ∈ A.edgeOutIds, e ∈ A₀.edgeOutIds ∨ e ∈ A₁.edgeOutIds) := by
  intro A₀ A₁ A h
  induction h with
  | union A₀ A₁ absId _ hsame _ =>
    refine ⟨hsame.1 ▸ rfl, hsame.1, ?_, ?_, ?_, ?_, ?_⟩
    · intro r; simp only [List.mem_eraseDups, List.mem_append]
    · intro v hv; exact List.mem_append.mp hv
    · intro p hp; exact List.mem_append.mp hp
    · intro w hw
      simp only [List.mem_filter, List.mem_eraseDups, List.mem_append, Bool.and_eq_true, bne_iff_ne] at hw
      exact ⟨hw.1, hw.2.1.1, hw.2.1.2, hw.2.2⟩
    · intro e he; exact List.mem_append.mp he
  | mutCancel h0 h1 _ _ _ ih =>
    obtain ⟨hi, his, hr, hv, hp, hw, he⟩ := ih
    refine ⟨hi, his, hr, ?_, hp, hw, he⟩
    intro v hv'
    rcases hv v hv' with h | h
    · rw [h0]; simp only [List.mem_append] at h ⊢
      rcases h with h | h <;> simp_all
    · rw [h1]; simp only [List.mem_append] at h ⊢
      rcases h with h | h <;> simp_all
  | sharedCancel _ h1 _ ih =>
    obtain ⟨hi, his, hr, hv, hp, hw, he⟩ := ih
    refine ⟨hi, his, hr, ?_, hp, hw, he⟩
    intro v hv'
    rcases hv v hv' with h | h
    · exact Or.inl h
    · rw [h1]; simp only [List.mem_append] at h ⊢
      rcases h with h | h <;> simp_all
  | projCancel h0 h1 _ _ _ _ _ ih =>
    obtain ⟨hi, his, hr, hv, hp, hw, he⟩ := ih
    refine ⟨hi, his, hr, hv, ?_, hw, he⟩
    intro p hp'
    rcases hp p hp' with h | h
    · rw [h0]; simp only [List.mem_append] at h ⊢
      rcases h with h | h <;> simp_all
    · rw [h1]; simp only [List.mem_append] at h ⊢
      rcases h with h | h <;> simp_all

theorem mergeAbsGen_erased_of_both_erased {tps : List TyParamDecl} {θ : TySubst}
    {A₀ A₁ A : GRegionAbs} (hm : MergeAbsGen A₀ A₁ A)
    (he₀ : A₀.isErased tps θ = true) (he₁ : A₁.isErased tps θ = true) :
    A.isErased tps θ = true := by
  obtain ⟨hi, _, hr, _⟩ := mergeAbsGen_invariants hm
  simp only [GRegionAbs.isErased, Bool.and_eq_true, List.isEmpty_iff, List.flatMap_eq_nil_iff] at he₀ he₁ ⊢
  refine ⟨hi ▸ he₀.1, fun r hrm => ?_⟩
  rcases (hr r).mp hrm with h0 | h1
  · exact he₀.2 r h0
  · exact he₁.2 r h1

theorem mergeAbsGen_not_erased_of_not_erased {tps : List TyParamDecl} {θ : TySubst}
    {A₀ A₁ A : GRegionAbs} (hm : MergeAbsGen A₀ A₁ A)
    (hne₀ : A₀.isErased tps θ = false) :
    A.isErased tps θ = false := by
  obtain ⟨hi, _, hr, _⟩ := mergeAbsGen_invariants hm
  cases hi0 : A₀.isImplicit
  · simp [GRegionAbs.isErased, hi, hi0]
  · have hne_reg : ¬ (A₀.regions.flatMap (mapRegion tps θ) = []) := by
      intro h; simp [GRegionAbs.isErased, hi0, h] at hne₀
    cases heA : A.isErased tps θ
    · rfl
    · exfalso
      simp only [GRegionAbs.isErased, hi, hi0, Bool.true_and, List.isEmpty_iff,
        List.flatMap_eq_nil_iff] at heA
      exact hne_reg (List.flatMap_eq_nil_iff.mpr fun r hr0 => heA r ((hr r).mpr (Or.inl hr0)))

/-- Residual concrete lowering conditions for `MergeAbs*` steps of `StateRelGen`. -/
def MergeConcreteValid (expandRefMut : Bool) (loanOf : LLBCSharp.SymId → LLBC.Loan)
    (tps : List TyParamDecl) (θ : TySubst)
    (Ω_l : GState) (A₀ A₁ A_out : GRegionAbs) (isWaits isParentChild : Bool) : Prop :=
  (isWaits = true ∨ isParentChild = true → ∀ B ∈ Ω_l.abs, B.waitsOn.Nodup) ∧
  ((A₀.isErased tps θ = true ∧ A₁.isErased tps θ = true) ∨
  (A₀.isErased tps θ = false ∧ A₁.isErased tps θ = false ∧
    (∀ B ∈ Ω_l.abs, B.absId ≠ A₀.absId → B.absId ≠ A₁.absId →
      A₀.absId ∉ B.edgeOutIds ∧ A₁.absId ∉ B.edgeOutIds) ∧
    (∀ B ∈ Ω_l.abs, A_out.absId ∉ B.waitsOn ∧ A_out.absId ∉ B.edgeOutIds) ∧
    (∀ r₁ ∈ A₀.regions ++ A₁.regions, ∀ r₂ ∈ A₀.regions ++ A₁.regions,
      r₁ ≠ r₂ → ∀ c ∈ mapRegion tps θ r₁, c ∉ mapRegion tps θ r₂) ∧
    (∀ σ τ R, GAbsProj.projLoans σ τ R ∈ A₀.projs → τ.noRawPtrRegionsOf tps = true) ∧
    (isParentChild = true → A₀.absId ∉ A₀.edgeOutIds ∧ A₁.absId ∉ A₀.edgeOutIds ∧
      A_out.absId ∉ A₀.edgeOutIds) ∧
    (let Ω_c := substGStateWith expandRefMut loanOf tps θ Ω_l
     let keptIds := (((Ω_l.removeAbs A₀.absId).removeAbs A₁.absId).abs.filter
       (fun B => !B.isErased tps θ)).map GRegionAbs.absId ++ [A_out.absId]
     match Ω_c.findAbs? A₀.absId, Ω_c.findAbs? A₁.absId,
           substGRegionAbsWith? expandRefMut loanOf tps θ keptIds A_out with
     | some A₀_c, some A₁_c, some A_c =>
       let Ω_rem := (Ω_c.removeAbs A₀_c.absId).removeAbs A₁_c.absId
       let A_final := if isParentChild then { A_c with edgeOutTys := A₀_c.edgeOutTys } else A_c
       (∀ ℓ, A₁_c.containsBorrowShrRes ℓ = true → A_final.containsBorrowShrRes ℓ = false →
         ¬ Ω_rem.containsLoanShr ℓ) ∧
       (∀ ℓ, A₀_c.containsLoanMut ℓ = true → A_final.containsLoanMut ℓ = false →
         Ω_rem.FreshLoan ℓ ∧ A_final.containsLoan ℓ = false) ∧
       (∀ ℓ, A₀_c.containsLoanMut ℓ = true → A₁_c.containsBorrowMut ℓ = true →
         A_final.containsLoanMut ℓ = false) ∧
       (∀ σ τ₀ τ₁ R₀ R₁, .projLoans σ τ₀ R₀ ∈ A₀_c.projs → .projBorrows σ τ₁ R₁ ∈ A₁_c.projs →
         .projLoans σ τ₀ R₀ ∉ A_final.projs ∧ .projBorrows σ τ₁ R₁ ∉ A_final.projs) ∧
       (∀ p ∈ A₀_c.projBorrowsData, ∀ q ∈ A₁_c.projBorrowsData, p.1 ≠ q.1) ∧
       A₀_c.uniqProjCancel A₁_c = true ∧
       (∀ ℓ τ R, (∃ C ∈ Ω_c.abs, .pendingProjLoans ℓ τ R ∈ C.projs) →
         (.borrowMut ℓ (.ignored τ) ∈ A₀_c.vals ∨ .borrowMut ℓ (.ignored τ) ∈ A₁_c.vals) →
         .borrowMut ℓ (.ignored τ) ∈ A_final.vals) ∧
       (∀ ℓ τ R, (∃ C ∈ Ω_c.abs, .pendingProjBorrows ℓ τ R ∈ C.projs) →
         (A₀_c.containsLoanMut ℓ = true ∨ A₁_c.containsLoanMut ℓ = true) →
         A_final.containsLoanMut ℓ = true) ∧
       (isWaits = true →
         (∀ p ∈ A₀_c.pendingProjLoansData, ∀ q ∈ A₁_c.pendingProjLoansData, p.1 ≠ q.1) ∧
         (∀ p ∈ A₀_c.pendingProjBorrowsData, ∀ q ∈ A₁_c.pendingProjBorrowsData, p.1 ≠ q.1) ∧
         Ω_c.waitsReachable A₀_c.absId A₁_c.absId = false ∧
         Ω_c.waitsReachable A₁_c.absId A₀_c.absId = false) ∧
       (isParentChild = true →
         Ω_c.waitsReachable A₁_c.absId A₀_c.absId = false) ∧
       (expandRefMut = true → ∀ p ∈ A₀_c.projs ++ A₁_c.projs, p.isPending = false)
     | _, _, _ => False)))

theorem substGRegionAbsWith?_keptIds_congr (expandRefMut : Bool)
    (loanOf : LLBCSharp.SymId → LLBC.Loan) (tps : List TyParamDecl) (θ : TySubst)
    (k₁ k₂ : List LLBCSharp.AbsId) (A : GRegionAbs)
    (hw : ∀ w ∈ A.waitsOn, k₁.contains w = k₂.contains w)
    (he : ∀ e ∈ A.edgeOutIds, k₁.contains e = k₂.contains e) :
    substGRegionAbsWith? expandRefMut loanOf tps θ k₁ A =
      substGRegionAbsWith? expandRefMut loanOf tps θ k₂ A := by
  unfold substGRegionAbsWith?
  split
  · rfl
  · simp only [Option.some.injEq]
    congr 1
    · exact list_filter_congr A.waitsOn _ _ hw
    · congr 1; exact list_filter_congr A.edgeOutIds _ _ he

private theorem list_filter_filter_length_le {α : Type _} (p q : α → Bool) (l : List α) :
    ((l.filter p).filter q).length ≤ (l.filter q).length := by
  induction l with
  | nil => exact Nat.le.refl
  | cons x xs ih =>
    rw [List.filter_cons]
    cases hp : p x
    · simp only [Bool.false_eq_true, ↓reduceIte]
      rw [List.filter_cons]
      cases hq : q x
      · simp only [Bool.false_eq_true, ↓reduceIte]; exact ih
      · simp only [↓reduceIte, List.length_cons]; exact Nat.le_trans ih (Nat.le_succ _)
    · simp only [↓reduceIte]
      rw [List.filter_cons, List.filter_cons]
      cases hq : q x
      · simp only [Bool.false_eq_true, ↓reduceIte]; exact ih
      · simp only [↓reduceIte, List.length_cons]; exact Nat.succ_le_succ ih

theorem substGStateWith_mergeAbs_erased_eq (expandRefMut : Bool)
    (loanOf : LLBCSharp.SymId → LLBC.Loan) (tps : List TyParamDecl) (θ : TySubst)
    {Ω_l : GState} {A₀ A₁ A : GRegionAbs}
    (hA₀ : Ω_l.lookupAbs? A₀.absId = some A₀) (hA₁ : Ω_l.lookupAbs? A₁.absId = some A₁)
    (huniq₀ : Ω_l.UniqueAbsAt A₀.absId) (huniq₁ : Ω_l.UniqueAbsAt A₁.absId)
    (hne : A₀.absId ≠ A₁.absId)
    (he₀ : A₀.isErased tps θ = true) (he₁ : A₁.isErased tps θ = true) (heA : A.isErased tps θ = true)
    (hnoWaiterA : ∀ B ∈ Ω_l.abs, A.absId ∉ B.waitsOn ∧ A.absId ∉ B.edgeOutIds) :
    substGStateWith expandRefMut loanOf tps θ (((Ω_l.removeAbs A₀.absId).removeAbs A₁.absId).pushAbs A) =
      substGStateWith expandRefMut loanOf tps θ Ω_l := by
  have huniq₁' : (Ω_l.removeAbs A₀.absId).UniqueAbsAt A₁.absId := by
    dsimp only [GState.UniqueAbsAt, GState.removeAbs] at huniq₁ ⊢
    exact Nat.le_trans (list_filter_filter_length_le _ _ Ω_l.abs) huniq₁
  have hA₁' : (Ω_l.removeAbs A₀.absId).lookupAbs? A₁.absId = some A₁ := by
    dsimp only [GState.lookupAbs?, GState.removeAbs] at hA₁ ⊢
    have hneq : ∀ B : GRegionAbs, (B.absId == A₁.absId) = true → (B.absId != A₀.absId) = true := fun B hB =>
      bne_iff_ne.mpr (fun h => hne (h.symm.trans (beq_iff_eq.mp hB)))
    clear huniq₀ huniq₁ huniq₁' hnoWaiterA hA₀
    generalize Ω_l.abs = xs at hA₁ ⊢
    induction xs with
    | nil => cases hA₁
    | cons B Bs ih =>
      rw [List.find?_cons] at hA₁
      cases hb1 : B.absId == A₁.absId
      · rw [hb1] at hA₁
        simp only [List.filter_cons]
        cases hb0 : B.absId != A₀.absId
        · simp only [Bool.false_eq_true, ↓reduceIte]; exact ih hA₁
        · simp only [↓reduceIte, List.find?_cons, hb1]; exact ih hA₁
      · have hb0 := hneq B hb1
        rw [hb1] at hA₁
        simp only [List.filter_cons, hb0, ↓reduceIte, List.find?_cons, hb1]
        exact hA₁
  have hpush : substGStateWith expandRefMut loanOf tps θ
      (((Ω_l.removeAbs A₀.absId).removeAbs A₁.absId).pushAbs A) =
      substGStateWith expandRefMut loanOf tps θ ((Ω_l.removeAbs A₀.absId).removeAbs A₁.absId) := by
    have h := substGStateWith_pushAbs expandRefMut loanOf tps θ
      ((Ω_l.removeAbs A₀.absId).removeAbs A₁.absId) A
      (fun B hB => (hnoWaiterA B (List.mem_filter.mp (List.mem_filter.mp hB).1).1).1)
      (fun B hB => (hnoWaiterA B (List.mem_filter.mp (List.mem_filter.mp hB).1).1).2)
    dsimp only at h
    have hsub : ∀ ks, substGRegionAbsWith? expandRefMut loanOf tps θ ks A = none := by
      intro ks; unfold substGRegionAbsWith?; simp [heA]
    rw [hsub] at h; exact h
  rw [hpush, substGStateWith_removeAbs_of_erased expandRefMut loanOf tps θ hA₁' huniq₁' he₁,
    substGStateWith_removeAbs_of_erased expandRefMut loanOf tps θ hA₀ huniq₀ he₀]

theorem substGStateWith_mergeAbs_eq (expandRefMut : Bool)
    (loanOf : LLBCSharp.SymId → LLBC.Loan) (tps : List TyParamDecl) (θ : TySubst)
    {Ω_l : GState} {A₀ A₁ A : GRegionAbs} {A_c : LLBCSharp.RegionAbs}
    (hA₀ : Ω_l.lookupAbs? A₀.absId = some A₀) (hA₁ : Ω_l.lookupAbs? A₁.absId = some A₁)
    (huniq₁ : Ω_l.UniqueAbsAt A₁.absId)
    (hne : A₀.absId ≠ A₁.absId)
    (hner₀ : A₀.isErased tps θ = false) (hner₁ : A₁.isErased tps θ = false) (hnerA : A.isErased tps θ = false)
    (hwaits₁ : A₁.waitsOn = []) (hchild₁ : A₁.edgeOutIds = [])
    (hnoWaiter : ∀ C ∈ Ω_l.abs, C.absId ≠ A₀.absId → C.absId ≠ A₁.absId →
      A₀.absId ∉ C.waitsOn ∧ A₁.absId ∉ C.waitsOn)
    (hnoEdgeOut : ∀ C ∈ Ω_l.abs, C.absId ≠ A₀.absId → C.absId ≠ A₁.absId →
      A₀.absId ∉ C.edgeOutIds ∧ A₁.absId ∉ C.edgeOutIds)
    (hnoWaiterChildA : ∀ B ∈ Ω_l.abs, A.absId ∉ B.waitsOn ∧ A.absId ∉ B.edgeOutIds)
    (hsubA : substGRegionAbsWith? expandRefMut loanOf tps θ
      ((((Ω_l.removeAbs A₀.absId).removeAbs A₁.absId).abs.filter
        (fun B => !B.isErased tps θ)).map GRegionAbs.absId ++ [A.absId]) A = some A_c) :
    substGStateWith expandRefMut loanOf tps θ (((Ω_l.removeAbs A₀.absId).removeAbs A₁.absId).pushAbs A) =
      (((substGStateWith expandRefMut loanOf tps θ Ω_l).removeAbs A₀.absId).removeAbs A₁.absId).pushAbs A_c := by
  have hpush := substGStateWith_pushAbs expandRefMut loanOf tps θ
    ((Ω_l.removeAbs A₀.absId).removeAbs A₁.absId) A
    (fun B hB => (hnoWaiterChildA B (List.mem_filter.mp (List.mem_filter.mp hB).1).1).1)
    (fun B hB => (hnoWaiterChildA B (List.mem_filter.mp (List.mem_filter.mp hB).1).1).2)
  dsimp only at hpush
  simp only [hnerA, Bool.false_eq_true, ↓reduceIte, hsubA] at hpush
  have hA₁' : (Ω_l.removeAbs A₀.absId).lookupAbs? A₁.absId = some A₁ := by
    dsimp only [GState.lookupAbs?, GState.removeAbs] at hA₁ ⊢
    have hneq : ∀ B : GRegionAbs, (B.absId == A₁.absId) = true → (B.absId != A₀.absId) = true := fun B hB =>
      bne_iff_ne.mpr (fun h => hne (h.symm.trans (beq_iff_eq.mp hB)))
    clear hpush hsubA hnoWaiter hnoEdgeOut hnoWaiterChildA hA₀ huniq₁ hwaits₁ hchild₁
    generalize Ω_l.abs = xs at hA₁ ⊢
    induction xs with
    | nil => cases hA₁
    | cons B Bs ih =>
      rw [List.find?_cons] at hA₁
      cases hb1 : B.absId == A₁.absId
      · rw [hb1] at hA₁
        simp only [List.filter_cons]
        cases hb0 : B.absId != A₀.absId
        · simp only [Bool.false_eq_true, ↓reduceIte]; exact ih hA₁
        · simp only [↓reduceIte, List.find?_cons, hb1]; exact ih hA₁
      · have hb0 := hneq B hb1
        rw [hb1] at hA₁
        simp only [List.filter_cons, hb0, ↓reduceIte, List.find?_cons, hb1]
        exact hA₁
  have hrem₁ := substGStateWith_removeAbs_of_not_erased expandRefMut loanOf tps θ hA₁' hner₁
    (fun C hC hne1 => (hnoWaiter C (List.mem_filter.mp hC).1 (bne_iff_ne.mp (List.mem_filter.mp hC).2) hne1).2)
    (fun C hC hne1 => (hnoEdgeOut C (List.mem_filter.mp hC).1 (bne_iff_ne.mp (List.mem_filter.mp hC).2) hne1).2)
  have hrem₀ := substGStateWith_removeAbs_of_not_erased expandRefMut loanOf tps θ hA₀ hner₀
    (fun C hC hne0 => by
      by_cases hne1 : C.absId = A₁.absId
      · have hCA₁ := mem_uniqueAbsAt_eq hA₁ huniq₁ hC hne1
        rw [hCA₁, hwaits₁]; simp
      · exact (hnoWaiter C hC hne0 hne1).1)
    (fun C hC hne0 => by
      by_cases hne1 : C.absId = A₁.absId
      · have hCA₁ := mem_uniqueAbsAt_eq hA₁ huniq₁ hC hne1
        rw [hCA₁, hchild₁]; simp
      · exact (hnoEdgeOut C hC hne0 hne1).1)
  rw [hpush, hrem₁, hrem₀]

private theorem list_eraseDupsBy_loop_filter_eq {α : Type _} [BEq α] [LawfulBEq α]
    (p : α → Bool) (ys bs : List α)
    (hnd : (ys.filter p).Nodup)
    (hdisj : ∀ a ∈ ys, p a = true → a ∉ bs) :
    (List.eraseDupsBy.loop (· == ·) ys bs).filter p = bs.reverse.filter p ++ ys.filter p := by
  induction ys generalizing bs with
  | nil => simp [List.eraseDupsBy.loop]
  | cons a ys ih =>
    simp only [List.eraseDupsBy.loop, List.filter_cons]
    cases hpa : p a
    · simp only [Bool.false_eq_true, ↓reduceIte]
      have hnd' : (ys.filter p).Nodup := by
        simpa [List.filter_cons, hpa] using hnd
      have hdisj' : ∀ b ∈ ys, p b = true → b ∉ bs := fun b hb hpb =>
        hdisj b (List.mem_cons_of_mem a hb) hpb
      cases hmem : bs.any (a == ·)
      · have hdisj'' : ∀ b ∈ ys, p b = true → b ∉ a :: bs := by
          intro b hb hpb hm
          rcases List.mem_cons.mp hm with rfl | hbs
          · simp [hpb] at hpa
          · exact hdisj' b hb hpb hbs
        rw [ih (a :: bs) hnd' hdisj'']
        simp [List.reverse_cons, List.filter_append, hpa]
      · exact ih bs hnd' hdisj'
    · simp only [↓reduceIte]
      have hna : a ∉ bs := hdisj a List.mem_cons_self hpa
      have hany : bs.any (a == ·) = false := Bool.eq_false_iff.mpr fun h => by
        obtain ⟨b, hbs, heq⟩ := List.any_eq_true.mp h
        rw [beq_iff_eq] at heq; subst heq; exact hna hbs
      simp only [hany]
      have hnd_cons : (a :: ys.filter p).Nodup := by
        simpa [List.filter_cons, hpa] using hnd
      have hnd' : (ys.filter p).Nodup := (List.nodup_cons.mp hnd_cons).2
      have hna_ys : a ∉ ys.filter p := (List.nodup_cons.mp hnd_cons).1
      have hdisj'' : ∀ b ∈ ys, p b = true → b ∉ a :: bs := by
        intro b hb hpb hm
        rcases List.mem_cons.mp hm with rfl | hbs
        · exact hna_ys (List.mem_filter.mpr ⟨hb, hpb⟩)
        · exact hdisj b (List.mem_cons_of_mem a hb) hpb hbs
      rw [ih (a :: bs) hnd' hdisj'']
      simp [List.reverse_cons, List.filter_append, hpa]

private theorem list_eraseDups_filter_eq {α : Type _} [BEq α] [LawfulBEq α]
    (p : α → Bool) {xs : List α} (hnd : (xs.filter p).Nodup) :
    xs.eraseDups.filter p = xs.filter p := by
  unfold List.eraseDups List.eraseDupsBy
  simpa using list_eraseDupsBy_loop_filter_eq p xs [] hnd (fun _ _ _ => List.not_mem_nil)

private theorem list_filter_true {α : Type _} (l : List α) :
    l.filter (fun _ => true) = l := by
  induction l with
  | nil => rfl
  | cons x xs ih => simp [ih]

theorem list_eraseDups_eq_self_of_nodup {α : Type _} [BEq α] [LawfulBEq α]
    {xs : List α} (hnd : xs.Nodup) :
    xs.eraseDups = xs := by
  have hnd' : (xs.filter (fun _ : α => true)).Nodup := by rw [list_filter_true]; exact hnd
  have h := list_eraseDups_filter_eq (fun _ : α => true) hnd'
  rw [list_filter_true, list_filter_true] at h
  exact h

private theorem filter_rewriteWaits_eq (a_new a_old : LLBCSharp.AbsId) (p : LLBCSharp.AbsId → Bool)
    (h_old : p a_old = false) (h_new : p a_new = false) (ws : List LLBCSharp.AbsId) :
    (ws.map (fun w => if w == a_old then a_new else w)).filter p = ws.filter p := by
  induction ws with
  | nil => rfl
  | cons w ws ih =>
    rw [List.map_cons, List.filter_cons, List.filter_cons]
    by_cases hw : w = a_old
    · subst hw; rw [beq_self_eq_true w]; simp only [↓reduceIte, h_new, h_old, Bool.false_eq_true]; exact ih
    · have hne : (w == a_old) = false := beq_false_of_ne hw
      rw [hne]; simp only [Bool.false_eq_true, ↓reduceIte]
      cases hpw : p w
      · simp only [Bool.false_eq_true, ↓reduceIte]; exact ih
      · simp only [↓reduceIte, ih]

def rewriteWaitsOnAbs (aid_new aid_old : LLBCSharp.AbsId) (A : GRegionAbs) : GRegionAbs :=
  { A with waitsOn := (A.waitsOn.map (fun w => if w == aid_old then aid_new else w)).eraseDups }

theorem substGStateWith_mergeAbsWaits_erased_eq (expandRefMut : Bool)
    (loanOf : LLBCSharp.SymId → LLBC.Loan) (tps : List TyParamDecl) (θ : TySubst)
    {Ω_l : GState} {A₀ A₁ A_push : GRegionAbs}
    (hA₀ : Ω_l.lookupAbs? A₀.absId = some A₀) (hA₁ : Ω_l.lookupAbs? A₁.absId = some A₁)
    (huniq₀ : Ω_l.UniqueAbsAt A₀.absId) (huniq₁ : Ω_l.UniqueAbsAt A₁.absId)
    (hfreshAbs : ((Ω_l.removeAbs A₀.absId).removeAbs A₁.absId).FreshAbsId A_push.absId)
    (hndW : ∀ B ∈ Ω_l.abs, B.waitsOn.Nodup)
    (he₀ : A₀.isErased tps θ = true) (he₁ : A₁.isErased tps θ = true) (heP : A_push.isErased tps θ = true) :
    substGStateWith expandRefMut loanOf tps θ
        (((((Ω_l.removeAbs A₀.absId).removeAbs A₁.absId).rewriteWaitsOnAll A_push.absId A₀.absId).rewriteWaitsOnAll
          A_push.absId A₁.absId).pushAbs A_push) =
      substGStateWith expandRefMut loanOf tps θ Ω_l := by
  apply LLBCSharp.State.ext
  · intro id; rfl
  · dsimp only [substGStateWith, GState.pushAbs, GState.rewriteWaitsOnAll, GState.removeAbs]
    let keptIds_l := (Ω_l.abs.filter (fun B => !B.isErased tps θ)).map GRegionAbs.absId
    let keptIds_r :=
      (((((Ω_l.abs.filter (·.absId != A₀.absId)).filter (·.absId != A₁.absId)).map
        (rewriteWaitsOnAbs A_push.absId A₀.absId)).map
        (rewriteWaitsOnAbs A_push.absId A₁.absId) ++ [A_push]).filter
        (fun B => !B.isErased tps θ)).map GRegionAbs.absId
    have hall_A₀ : ∀ B ∈ Ω_l.abs, B.absId = A₀.absId → B.isErased tps θ = true := fun B hB hEq => by
      have hB' := mem_uniqueAbsAt_eq hA₀ huniq₀ hB hEq; rw [hB']; exact he₀
    have hall_A₁ : ∀ B ∈ Ω_l.abs, B.absId = A₁.absId → B.isErased tps θ = true := fun B hB hEq => by
      have hB' := mem_uniqueAbsAt_eq hA₁ huniq₁ hB hEq; rw [hB']; exact he₁
    have hkept_eq : keptIds_r = keptIds_l := by
      dsimp only [keptIds_r, keptIds_l]
      rw [List.filter_append, List.map_append]
      have hdropP : ([A_push].filter (fun B => !B.isErased tps θ)).map GRegionAbs.absId = [] := by
        simp [heP]
      rw [hdropP, List.append_nil, List.filter_map, List.map_map, List.filter_map, List.map_map]
      have hkept_aux : ∀ (xs : List GRegionAbs),
          (∀ B ∈ xs, B.absId = A₀.absId → B.isErased tps θ = true) →
          (∀ B ∈ xs, B.absId = A₁.absId → B.isErased tps θ = true) →
          List.map (GRegionAbs.absId ∘ rewriteWaitsOnAbs A_push.absId A₁.absId ∘ rewriteWaitsOnAbs A_push.absId A₀.absId)
            (List.filter (fun B => !B.isErased tps θ)
              (List.filter (·.absId != A₁.absId) (List.filter (·.absId != A₀.absId) xs))) =
          List.map GRegionAbs.absId (List.filter (fun B => !B.isErased tps θ) xs) := by
        intro xs h0 h1
        induction xs with
        | nil => rfl
        | cons B Bs ih =>
          have hih := ih (fun C hC => h0 C (List.mem_cons_of_mem B hC))
            (fun C hC => h1 C (List.mem_cons_of_mem B hC))
          by_cases hB0 : B.absId = A₀.absId
          · have hBe := h0 B List.mem_cons_self hB0
            have h0f : (B.absId != A₀.absId) = false := by simp [hB0]
            rw [List.filter_cons, h0f]; simp only [Bool.false_eq_true, ↓reduceIte]
            rw [List.filter_cons, hBe]; simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
            exact hih
          · by_cases hB1 : B.absId = A₁.absId
            · have hBe := h1 B List.mem_cons_self hB1
              have h0t : (B.absId != A₀.absId) = true := bne_iff_ne.mpr hB0
              have h1f : (B.absId != A₁.absId) = false := by simp [hB1]
              rw [List.filter_cons, h0t]; simp only [↓reduceIte]
              rw [List.filter_cons, h1f]; simp only [Bool.false_eq_true, ↓reduceIte]
              rw [List.filter_cons, hBe]; simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
              exact hih
            · have h0t : (B.absId != A₀.absId) = true := bne_iff_ne.mpr hB0
              have h1t : (B.absId != A₁.absId) = true := bne_iff_ne.mpr hB1
              rw [List.filter_cons, h0t]; simp only [↓reduceIte]
              rw [List.filter_cons, h1t]; simp only [↓reduceIte]
              rw [List.filter_cons, List.filter_cons]
              cases hBe : !B.isErased tps θ
              · simp only [Bool.false_eq_true, ↓reduceIte]; exact hih
              · simp only [↓reduceIte, List.map_cons]; exact congrArg (_ :: ·) hih
      have hres := hkept_aux Ω_l.abs hall_A₀ hall_A₁
      simp only [Function.comp_def] at hres ⊢
      exact hres
    change (((((Ω_l.abs.filter (·.absId != A₀.absId)).filter (·.absId != A₁.absId)).map
      (rewriteWaitsOnAbs A_push.absId A₀.absId)).map
      (rewriteWaitsOnAbs A_push.absId A₁.absId) ++ [A_push]).filterMap
      (substGRegionAbsWith? expandRefMut loanOf tps θ keptIds_r)) =
      Ω_l.abs.filterMap (substGRegionAbsWith? expandRefMut loanOf tps θ keptIds_l)
    rw [hkept_eq, List.filterMap_append]
    have hnoneP : [A_push].filterMap (substGRegionAbsWith? expandRefMut loanOf tps θ keptIds_l) = [] := by
      simp [substGRegionAbsWith?, heP]
    rw [hnoneP, List.append_nil, List.filterMap_map, List.filterMap_map]
    have hnotin0 : A₀.absId ∉ keptIds_l := by
      intro hm; rw [List.mem_map] at hm; obtain ⟨B, hBf, hBid⟩ := hm
      rw [List.mem_filter] at hBf
      have := hall_A₀ B hBf.1 hBid; simp [this] at hBf
    have hnotin1 : A₁.absId ∉ keptIds_l := by
      intro hm; rw [List.mem_map] at hm; obtain ⟨B, hBf, hBid⟩ := hm
      rw [List.mem_filter] at hBf
      have := hall_A₁ B hBf.1 hBid; simp [this] at hBf
    have hnotinP : A_push.absId ∉ keptIds_l := by
      intro hm; rw [List.mem_map] at hm; obtain ⟨B, hBf, hBid⟩ := hm
      rw [List.mem_filter] at hBf
      by_cases hB0 : B.absId = A₀.absId
      · have := hall_A₀ B hBf.1 hB0; simp [this] at hBf
      · by_cases hB1 : B.absId = A₁.absId
        · have := hall_A₁ B hBf.1 hB1; simp [this] at hBf
        · have hbot : ((Ω_l.removeAbs A₀.absId).removeAbs A₁.absId).hasAbsId A_push.absId = true := by
            simp only [GState.hasAbsId, GState.removeAbs, List.any_eq_true, List.mem_filter,
              bne_iff_ne, beq_iff_eq]
            exact ⟨B, ⟨⟨hBf.1, hB0⟩, hB1⟩, hBid⟩
          dsimp only [GState.FreshAbsId] at hfreshAbs
          rw [hbot] at hfreshAbs; cases hfreshAbs
    have hfl0 : keptIds_l.contains A₀.absId = false := Bool.eq_false_iff.mpr fun h => hnotin0 (List.contains_iff_mem.mp h)
    have hfl1 : keptIds_l.contains A₁.absId = false := Bool.eq_false_iff.mpr fun h => hnotin1 (List.contains_iff_mem.mp h)
    have hfp : keptIds_l.contains A_push.absId = false := Bool.eq_false_iff.mpr fun h => hnotinP (List.contains_iff_mem.mp h)
    have hsub_rew : ∀ B ∈ Ω_l.abs,
        substGRegionAbsWith? expandRefMut loanOf tps θ keptIds_l
          (rewriteWaitsOnAbs A_push.absId A₁.absId (rewriteWaitsOnAbs A_push.absId A₀.absId B)) =
        substGRegionAbsWith? expandRefMut loanOf tps θ keptIds_l B := by
      intro B hB
      unfold substGRegionAbsWith?
      have her_eq : (rewriteWaitsOnAbs A_push.absId A₁.absId (rewriteWaitsOnAbs A_push.absId A₀.absId B)).isErased tps θ =
          B.isErased tps θ := rfl
      rw [her_eq]
      cases hBer : B.isErased tps θ
      · simp only [Bool.false_eq_true, ↓reduceIte, Option.some.injEq]
        congr 1
        dsimp only [rewriteWaitsOnAbs]
        have hnd0 : ((B.waitsOn.map (fun w => if w == A₀.absId then A_push.absId else w)).filter
            keptIds_l.contains).Nodup := by
          rw [filter_rewriteWaits_eq _ _ keptIds_l.contains hfl0 hfp]
          exact (hndW B hB).filter _
        have hnd1 : (((B.waitsOn.map (fun w => if w == A₀.absId then A_push.absId else w)).eraseDups.map
            (fun w => if w == A₁.absId then A_push.absId else w)).filter keptIds_l.contains).Nodup := by
          rw [filter_rewriteWaits_eq _ _ keptIds_l.contains hfl1 hfp, list_eraseDups_filter_eq _ hnd0,
            filter_rewriteWaits_eq _ _ keptIds_l.contains hfl0 hfp]
          exact (hndW B hB).filter _
        rw [list_eraseDups_filter_eq _ hnd1, filter_rewriteWaits_eq _ _ keptIds_l.contains hfl1 hfp,
          list_eraseDups_filter_eq _ hnd0, filter_rewriteWaits_eq _ _ keptIds_l.contains hfl0 hfp]
      · rfl
    clear hkept_eq hnoneP
    suffices hmain : ∀ (xs : List GRegionAbs),
        (∀ B ∈ xs, B.absId = A₀.absId → B.isErased tps θ = true) →
        (∀ B ∈ xs, B.absId = A₁.absId → B.isErased tps θ = true) →
        (∀ B ∈ xs, substGRegionAbsWith? expandRefMut loanOf tps θ keptIds_l
            (rewriteWaitsOnAbs A_push.absId A₁.absId (rewriteWaitsOnAbs A_push.absId A₀.absId B)) =
          substGRegionAbsWith? expandRefMut loanOf tps θ keptIds_l B) →
        List.filterMap (substGRegionAbsWith? expandRefMut loanOf tps θ keptIds_l ∘
            rewriteWaitsOnAbs A_push.absId A₁.absId ∘ rewriteWaitsOnAbs A_push.absId A₀.absId)
          (List.filter (·.absId != A₁.absId) (List.filter (·.absId != A₀.absId) xs)) =
        List.filterMap (substGRegionAbsWith? expandRefMut loanOf tps θ keptIds_l) xs by
      simpa [List.filterMap_map, Function.comp_def] using hmain Ω_l.abs hall_A₀ hall_A₁ hsub_rew
    intro xs h0 h1 hsr
    induction xs with
    | nil => rfl
    | cons B Bs ih =>
      have hih := ih (fun C hC => h0 C (List.mem_cons_of_mem B hC))
        (fun C hC => h1 C (List.mem_cons_of_mem B hC))
        (fun C hC => hsr C (List.mem_cons_of_mem B hC))
      by_cases hB0 : B.absId = A₀.absId
      · have hBe := h0 B List.mem_cons_self hB0
        have hn : substGRegionAbsWith? expandRefMut loanOf tps θ keptIds_l B = none := by
          unfold substGRegionAbsWith?; simp [hBe]
        have h0f : (B.absId != A₀.absId) = false := by simp [hB0]
        rw [List.filter_cons, h0f]; simp only [Bool.false_eq_true, ↓reduceIte]
        rw [List.filterMap_cons, hn]; exact hih
      · by_cases hB1 : B.absId = A₁.absId
        · have hBe := h1 B List.mem_cons_self hB1
          have hn : substGRegionAbsWith? expandRefMut loanOf tps θ keptIds_l B = none := by
            unfold substGRegionAbsWith?; simp [hBe]
          have h0t : (B.absId != A₀.absId) = true := bne_iff_ne.mpr hB0
          have h1f : (B.absId != A₁.absId) = false := by simp [hB1]
          rw [List.filter_cons, h0t]; simp only [↓reduceIte]
          rw [List.filter_cons, h1f]; simp only [Bool.false_eq_true, ↓reduceIte]
          rw [List.filterMap_cons, hn]; exact hih
        · have h0t : (B.absId != A₀.absId) = true := bne_iff_ne.mpr hB0
          have h1t : (B.absId != A₁.absId) = true := bne_iff_ne.mpr hB1
          rw [List.filter_cons, h0t]; simp only [↓reduceIte]
          rw [List.filter_cons, h1t]; simp only [↓reduceIte]
          rw [List.filterMap_cons, List.filterMap_cons]
          dsimp only [Function.comp_def]
          rw [hsr B List.mem_cons_self]
          cases substGRegionAbsWith? expandRefMut loanOf tps θ keptIds_l B with
          | none => exact hih
          | some _ => exact congrArg (_ :: ·) hih

